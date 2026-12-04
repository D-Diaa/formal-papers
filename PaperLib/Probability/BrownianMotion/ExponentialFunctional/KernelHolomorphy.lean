module

public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Kernel
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.Complex.Conformal.NormalFamilies
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Complex Moment Entirety and Holomorphy of Dufresne's Kernel Integral

This module establishes, solely under standard Lean axioms, the analytic prerequisites for
analytic continuation of Dufresne's complex moment identity for Yor's exponential functional
`expBrownianFunctional μ B t`:

1. **Entirety of complex exponential moments**: for every standard Brownian motion
   `IsBrownianReal B P`, drift `μ : ℝ`, and positive horizon `0 < t`, the complex power
   `ω ↦ ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r` is `P`-integrable for every `r : ℂ`,
   and the complex moment function
   `r ↦ ∫ ω, ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r ∂P` is entire on `ℂ`.
2. **Integrability and holomorphy of Dufresne's Gaussian-weighted kernel integral**: using a
   singularity-free factorization of `dufresneKernel μ r y` valid across `r = -1` on the open
   half-plane `{r : ℂ | -3 / 2 < r.re}`, we obtain locally uniform exponential bounds in `y > 0`,
   prove Lebesgue integrability of
   `y ↦ (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) * dufresneKernel μ r y`
   on `Ioi 0` for every `r : ℂ` with `-3 / 2 < r.re`, and prove holomorphy of the resulting
   parametric integral on `{r : ℂ | -3 / 2 < r.re}`.

## Main declarations

* `PaperLib.ProbabilityTheory.IsBrownianReal.integrable_cpow_two_mul_expBrownianFunctional_all`:
  `P`-integrability of `ω ↦ ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r` for every `r : ℂ`.
* `IsBrownianReal.differentiable_integral_cpow_two_mul_expBrownianFunctional`
  (in `PaperLib.ProbabilityTheory`):
  entirety of `r ↦ ∫ ω, ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r ∂P` on `ℂ`.
* `PaperLib.ProbabilityTheory.integrableOn_dufresneKernel_of_re_gt`:
  Lebesgue integrability of Dufresne's Gaussian-weighted kernel integrand on `Ioi 0` for
  `-3 / 2 < r.re`.
* `PaperLib.ProbabilityTheory.differentiableOn_integral_dufresneKernel`:
  holomorphy of Dufresne's Gaussian-weighted kernel integral on `{r : ℂ | -3 / 2 < r.re}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Nat

namespace PaperLib.ProbabilityTheory

/-! ### Part A: Integrability and entirety of complex exponential moments -/

section ComplexMoments

private lemma abs_log_le_add_inv {x : ℝ} (hx : 0 < x) : |Real.log x| ≤ x + x⁻¹ := by
  have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  have h2 : -Real.log x ≤ x⁻¹ - 1 := by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  exact abs_le.mpr ⟨by linarith [inv_nonneg.mpr hx.le], by linarith [inv_nonneg.mpr hx.le]⟩

private lemma rpow_le_add_rpow_of_mem_Icc {x a b p : ℝ} (hx : 0 < x) (ha : a ≤ p) (hb : p ≤ b) :
    x ^ p ≤ x ^ a + x ^ b := by
  rcases le_total x 1 with hx1 | hx1
  · linarith [Real.rpow_le_rpow_of_exponent_ge hx hx1 ha, Real.rpow_pos_of_pos hx b]
  · linarith [Real.rpow_le_rpow_of_exponent_le hx1 hb, Real.rpow_pos_of_pos hx a]

private lemma integrable_rpow_two_mul_expBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) (p : ℝ) :
    Integrable (fun ω ↦ (2 * expBrownianFunctional μ B t ω) ^ p) P := by
  refine ((hB.integrable_rpow_expBrownianFunctional μ ht p).const_mul ((2 : ℝ) ^ p)).congr
    (Eventually.of_forall fun ω ↦
      (Real.mul_rpow zero_le_two (expBrownianFunctional_nonneg μ B t ω)).symm)

/-- For every standard Brownian motion `hB : IsBrownianReal B P`, drift `μ : ℝ`, positive horizon
`0 < t`, and arbitrary complex exponent `r : ℂ`, the complex power
`ω ↦ ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r` is `P`-integrable. -/
theorem IsBrownianReal.integrable_cpow_two_mul_expBrownianFunctional_all
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) (r : ℂ) :
    Integrable (fun ω ↦ ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r) P := by
  have hmeas_exp : AEMeasurable
      (fun ω ↦ Complex.exp (((Real.log (2 * expBrownianFunctional μ B t ω) : ℝ) : ℂ) * r)) P :=
    Complex.measurable_exp.comp_aemeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable
        (Real.measurable_log.comp_aemeasurable
          ((hB.aemeasurable_expBrownianFunctional μ t).const_mul 2))).mul_const r)
  have haemeas : AEMeasurable
      (fun ω ↦ ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r) P := by
    refine hmeas_exp.congr ?_
    filter_upwards [hB.ae_pos_expBrownianFunctional μ ht] with ω hpos
    have hx : 0 < 2 * expBrownianFunctional μ B t ω := mul_pos zero_lt_two hpos
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]
  refine (integrable_rpow_two_mul_expBrownianFunctional hB μ ht r.re).mono'
    haemeas.aestronglyMeasurable ?_
  filter_upwards [hB.ae_pos_expBrownianFunctional μ ht] with ω hpos
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos zero_lt_two hpos)]

/-- For every standard Brownian motion `hB : IsBrownianReal B P`, drift `μ : ℝ`, and positive
horizon `0 < t`, the complex moment function
`r ↦ ∫ ω, ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r ∂P` is entire on `ℂ`. -/
theorem IsBrownianReal.differentiable_integral_cpow_two_mul_expBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    Differentiable ℂ
      (fun r : ℂ ↦ ∫ ω, ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r ∂P) := by
  intro r₀
  let X : Ω → ℝ := fun ω ↦ 2 * expBrownianFunctional μ B t ω
  let F : ℂ → Ω → ℂ := fun r ω ↦ ((X ω : ℝ) : ℂ) ^ r
  let F' : ℂ → Ω → ℂ := fun r ω ↦ ((X ω : ℝ) : ℂ) ^ r * Complex.log ((X ω : ℝ) : ℂ)
  let bound : Ω → ℝ := fun ω ↦
    2 * (X ω) ^ r₀.re + (X ω) ^ (r₀.re - 2) + (X ω) ^ (r₀.re + 2)
  have hX_pos : ∀ᵐ ω ∂P, 0 < X ω :=
    (hB.ae_pos_expBrownianFunctional μ ht).mono fun _ h ↦ mul_pos zero_lt_two h
  have hF_meas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (F r) P :=
    Eventually.of_forall fun r ↦
      (IsBrownianReal.integrable_cpow_two_mul_expBrownianFunctional_all hB μ ht
        r).aestronglyMeasurable
  have hF_int : Integrable (F r₀) P :=
    IsBrownianReal.integrable_cpow_two_mul_expBrownianFunctional_all hB μ ht r₀
  have hF'_meas : AEStronglyMeasurable (F' r₀) P :=
    hF_int.aestronglyMeasurable.mul
      (Complex.measurable_log.comp_aemeasurable
        (Complex.measurable_ofReal.comp_aemeasurable
          ((hB.aemeasurable_expBrownianFunctional μ t).const_mul 2))).aestronglyMeasurable
  have hbound_int : Integrable bound P :=
    (((integrable_rpow_two_mul_expBrownianFunctional hB μ ht r₀.re).const_mul 2).add
      (integrable_rpow_two_mul_expBrownianFunctional hB μ ht (r₀.re - 2))).add
      (integrable_rpow_two_mul_expBrownianFunctional hB μ ht (r₀.re + 2))
  have h_bound : ∀ᵐ ω ∂P, ∀ r ∈ Metric.ball r₀ 1, ‖F' r ω‖ ≤ bound ω := by
    filter_upwards [hX_pos] with ω hx r hr
    have hdist : |r.re - r₀.re| < 1 :=
      (show |r.re - r₀.re| ≤ ‖r - r₀‖ by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (r - r₀)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hr)
    have hlog_norm : ‖Complex.log ((X ω : ℝ) : ℂ)‖ = |Real.log (X ω)| := by
      rw [← Complex.ofReal_log hx.le, Complex.norm_real, Real.norm_eq_abs]
    have hpow_le : (X ω) ^ r.re ≤ (X ω) ^ (r₀.re - 1) + (X ω) ^ (r₀.re + 1) :=
      rpow_le_add_rpow_of_mem_Icc hx (by linarith [(abs_le.mp hdist.le).1])
        (by linarith [(abs_le.mp hdist.le).2])
    have h1 : (X ω) ^ (r₀.re - 1) * X ω = (X ω) ^ r₀.re := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    have h2 : (X ω) ^ (r₀.re - 1) * (X ω)⁻¹ = (X ω) ^ (r₀.re - 2) := by
      rw [← Real.rpow_neg_one (X ω), ← Real.rpow_add hx]; congr 1; ring
    have h3 : (X ω) ^ (r₀.re + 1) * X ω = (X ω) ^ (r₀.re + 2) := by
      rw [← Real.rpow_add_one hx.ne']; congr 1; ring
    have h4 : (X ω) ^ (r₀.re + 1) * (X ω)⁻¹ = (X ω) ^ r₀.re := by
      rw [← Real.rpow_neg_one (X ω), ← Real.rpow_add hx]; congr 1; ring
    dsimp only [F']
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hlog_norm]
    calc
      (X ω) ^ r.re * |Real.log (X ω)|
          ≤ ((X ω) ^ (r₀.re - 1) + (X ω) ^ (r₀.re + 1)) * (X ω + (X ω)⁻¹) :=
        mul_le_mul hpow_le (abs_log_le_add_inv hx) (abs_nonneg _)
          (add_nonneg (Real.rpow_pos_of_pos hx _).le (Real.rpow_pos_of_pos hx _).le)
      _ = (X ω) ^ (r₀.re - 1) * X ω + (X ω) ^ (r₀.re - 1) * (X ω)⁻¹ +
            (X ω) ^ (r₀.re + 1) * X ω + (X ω) ^ (r₀.re + 1) * (X ω)⁻¹ := by ring
      _ = bound ω := by rw [h1, h2, h3, h4]; dsimp [bound]; ring
  have h_diff : ∀ᵐ ω ∂P, ∀ r ∈ Metric.ball r₀ 1, HasDerivAt (fun z ↦ F z ω) (F' r ω) r := by
    filter_upwards [hX_pos] with ω hx r _
    simpa [F, F'] using (hasDerivAt_id r).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int
    h_diff).2.differentiableAt

end ComplexMoments

/-! ### Part B: Singularity-free representation, bounds, integrability, and holomorphy of RHS -/

section KernelHolomorphy

private lemma hasSum_ordinaryHypergeometric_complex (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * z ^ n)
      (ordinaryHypergeometric a b c z) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a b c).radius :=
    Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b c)
      (by simpa [Metric.mem_eball, edist_dist] using ENNReal.ofReal_lt_one.mpr hz)
  refine ((ordinaryHypergeometricSeries ℂ a b c).hasSum hmem).congr_fun fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

private def dufresneSeriesTerm (μ : ℝ) (r : ℂ) (z : ℝ) (m : ℕ) : ℂ :=
  (1 / 2 : ℂ) * (((m + 1)! : ℂ)⁻¹ *
    (ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) + 2 * r + 1) *
    (ascPochhammer ℂ m).eval (2 + r) *
    ((ascPochhammer ℂ m).eval (3 + 2 * r))⁻¹) * (z : ℂ) ^ (m + 1)

private def dufresneSeries (μ : ℝ) (r : ℂ) (z : ℝ) : ℂ :=
  1 + ∑' m : ℕ, dufresneSeriesTerm μ r z m

private def dufresneKernelSmooth (μ : ℝ) (r : ℂ) (y : ℝ) : ℂ :=
  2 * (Complex.Gamma (r + 2) / Complex.Gamma (2 * r + 3)) *
    Complex.exp (-((μ : ℂ) * (y : ℂ))) *
    ((1 - Real.exp (-2 * y) : ℝ) : ℂ) ^ (1 + 2 * r) *
    dufresneSeries μ r (1 - Real.exp (-2 * y))

private lemma one_sub_exp_neg_two_mul_mem_Ioo {y : ℝ} (hy : 0 < y) :
    1 - Real.exp (-2 * y) ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), by linarith [Real.exp_pos (-2 * y)]⟩

private lemma re_ge_of_mem_closedBall {r r₀ : ℂ} {R : ℝ} (hr : r ∈ Metric.closedBall r₀ R) :
    r₀.re - R ≤ r.re := by
  have h1 : |r.re - r₀.re| ≤ ‖r - r₀‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (r - r₀)
  have h2 : ‖r - r₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hr
  linarith [(neg_le_abs _).trans (h1.trans h2)]

private lemma eval_ascPochhammer_succ_left_complex (m : ℕ) (w : ℂ) :
    (ascPochhammer ℂ (m + 1)).eval w = w * (ascPochhammer ℂ m).eval (w + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

private lemma eval_ascPochhammer_succ_left_real (m : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (m + 1)).eval x = x * (ascPochhammer ℝ m).eval (x + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

private lemma differentiable_eval_ascPochhammer (m : ℕ) :
    Differentiable ℂ (fun w : ℂ ↦ (ascPochhammer ℂ m).eval w) := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp_rw [ascPochhammer_succ_eval]
    exact ih.mul (differentiable_id.add (differentiable_const _))

private lemma ascPochhammer_eval_nonneg_real (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (ascPochhammer ℝ m).eval a := by
  induction m with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)

private lemma norm_ascPochhammer_eval_le_real (m : ℕ) {w : ℂ} {B : ℝ}
    (hw : ∀ k : ℕ, ‖w + (k : ℂ)‖ ≤ B + (k : ℝ)) :
    ‖(ascPochhammer ℂ m).eval w‖ ≤ (ascPochhammer ℝ m).eval B := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    exact mul_le_mul ih (hw k) (norm_nonneg _) ((norm_nonneg _).trans ih)

private lemma ascPochhammer_eval_pos_and_le_norm_real (m : ℕ) {w : ℂ} {B : ℝ}
    (hB : 0 < B) (hw : ∀ k : ℕ, B + (k : ℝ) ≤ ‖w + (k : ℂ)‖) :
    0 < (ascPochhammer ℝ m).eval B ∧
      (ascPochhammer ℝ m).eval B ≤ ‖(ascPochhammer ℂ m).eval w‖ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    exact ⟨mul_pos ih.1 (by positivity),
      mul_le_mul ih.2 (hw k) (by positivity) (ih.1.le.trans ih.2)⟩

private lemma ascPochhammer_eval_mono_real (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (ascPochhammer ℝ m).eval a ≤ (ascPochhammer ℝ m).eval b := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity)
      ((ascPochhammer_eval_nonneg_real k ha).trans ih)

private lemma ascPochhammer_eval_one_eq_factorial (m : ℕ) :
    (ascPochhammer ℝ m).eval 1 = (m ! : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma min_mul_sq_factorial_le_ascPochhammer_mul_succ_factorial {c₀ : ℝ} (hc₀ : 0 < c₀)
    (m : ℕ) :
    min c₀ 1 * ((m ! : ℝ) ^ 2) ≤ (ascPochhammer ℝ m).eval c₀ * ((m + 1)! : ℝ) := by
  cases m with
  | zero => simp
  | succ k =>
    have hpoch_ge : c₀ * (k ! : ℝ) ≤ (ascPochhammer ℝ (k + 1)).eval c₀ := by
      rw [eval_ascPochhammer_succ_left_real]
      have hge := ascPochhammer_eval_mono_real k zero_le_one (by linarith : (1 : ℝ) ≤ c₀ + 1)
      rw [ascPochhammer_eval_one_eq_factorial] at hge
      exact mul_le_mul_of_nonneg_left hge hc₀.le
    have hfact_sq : ((k + 1)! : ℝ) ^ 2 ≤ (k ! : ℝ) * ((k + 2)! : ℝ) := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast
      nlinarith [sq_nonneg (k ! : ℝ), Nat.cast_nonneg (α := ℝ) k]
    calc
      min c₀ 1 * (((k + 1)! : ℝ) ^ 2)
          ≤ c₀ * ((k ! : ℝ) * ((k + 2)! : ℝ)) :=
        mul_le_mul (min_le_left c₀ 1) hfact_sq (sq_nonneg _) hc₀.le
      _ = (c₀ * (k ! : ℝ)) * ((k + 2)! : ℝ) := by ring
      _ ≤ (ascPochhammer ℝ (k + 1)).eval c₀ * ((k + 2)! : ℝ) :=
        mul_le_mul_of_nonneg_right hpoch_ge (Nat.cast_nonneg _)

private lemma ascPochhammer_mul_le_ascPochhammer_mul_factorial (M m : ℕ) :
    (ascPochhammer ℝ m).eval ((M : ℝ) + 1) * (ascPochhammer ℝ m).eval (M : ℝ) ≤
      (ascPochhammer ℝ m).eval ((M ^ 2 + 2 * M + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
  let N : ℕ := M ^ 2 + 2 * M + 1
  change (ascPochhammer ℝ m).eval ((M : ℝ) + 1) * (ascPochhammer ℝ m).eval (M : ℝ) ≤
    (ascPochhammer ℝ m).eval (N : ℝ) * (m ! : ℝ)
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep : (((M : ℝ) + 1 + (k : ℝ)) * ((M : ℝ) + (k : ℝ))) ≤
        ((N : ℝ) + (k : ℝ)) * ((k : ℝ) + 1) := by
      have hN : (N : ℝ) = (M : ℝ) ^ 2 + 2 * (M : ℝ) + 1 := by dsimp [N]; push_cast; ring
      rw [hN]; nlinarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) k]
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      Nat.factorial_succ]
    have hfact_cast : (((k + 1) * k ! : ℕ) : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by push_cast; ring
    rw [hfact_cast]
    calc
      ((ascPochhammer ℝ k).eval ((M : ℝ) + 1) * ((M : ℝ) + 1 + (k : ℝ))) *
          ((ascPochhammer ℝ k).eval (M : ℝ) * ((M : ℝ) + (k : ℝ)))
          = ((ascPochhammer ℝ k).eval ((M : ℝ) + 1) * (ascPochhammer ℝ k).eval (M : ℝ)) *
              (((M : ℝ) + 1 + (k : ℝ)) * ((M : ℝ) + (k : ℝ))) := by ring
      _ ≤ ((ascPochhammer ℝ k).eval (N : ℝ) * (k ! : ℝ)) *
            (((N : ℝ) + (k : ℝ)) * ((k : ℝ) + 1)) :=
          mul_le_mul ih hstep (by positivity)
            (mul_nonneg (ascPochhammer_eval_nonneg_real k (Nat.cast_nonneg N)) (Nat.cast_nonneg _))
      _ = ((ascPochhammer ℝ k).eval (N : ℝ) * ((N : ℝ) + (k : ℝ))) *
            (((k : ℝ) + 1) * (k ! : ℝ)) := by ring

private lemma hasSum_ascPochhammer_div_factorial_mul_pow {N : ℕ} (hN : 0 < N)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun m : ℕ ↦ (ascPochhammer ℝ m).eval (N : ℝ) / (m ! : ℝ) * z ^ m)
      ((1 - z) ^ (-(N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hne : ∀ k : ℕ, (N : ℝ) ≠ -(k : ℝ) := fun k h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine (Real.hasSum_negBinom hNpos hz0 hz1).congr_fun fun m ↦ ?_
  rw [← div_div, Real.Gamma_add_nat_div_Gamma_eq (N : ℝ) hne]

private lemma dufresneKernel_eq_smooth_of_ne_neg_one (μ : ℝ) {r : ℂ} (hr : r ≠ -1)
    {y : ℝ} (hy : 0 < y) :
    dufresneKernel μ r y = dufresneKernelSmooth μ r y := by
  let z : ℝ := 1 - Real.exp (-2 * y)
  have hz : z ∈ Ioo (0 : ℝ) 1 := one_sub_exp_neg_two_mul_mem_Ioo hy
  have hzC : ‖(z : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz.1]; exact hz.2
  have hr1 : r + 1 ≠ 0 := fun h ↦ hr (by linear_combination h)
  have h2r1 : (2 : ℂ) * (r + 1) ≠ 0 := mul_ne_zero two_ne_zero hr1
  have hGamma : Complex.Gamma (r + 1) / Complex.Gamma (2 * r + 2) =
      2 * (Complex.Gamma (r + 2) / Complex.Gamma (2 * r + 3)) := by
    have h1 : Complex.Gamma (r + 2) = (r + 1) * Complex.Gamma (r + 1) := by
      simpa [add_assoc, one_add_one_eq_two] using Complex.Gamma_add_one (r + 1) hr1
    have h2 : Complex.Gamma (2 * r + 3) = (2 * (r + 1)) * Complex.Gamma (2 * r + 2) := by
      have hfac : (2 : ℂ) * r + 2 = 2 * (r + 1) := by ring
      have h2r2 : 2 * r + 2 ≠ 0 := by rw [hfac]; exact h2r1
      have hrec := Complex.Gamma_add_one (2 * r + 2) h2r2
      have harg : (2 : ℂ) * r + 2 + 1 = 2 * r + 3 := by ring
      rw [harg] at hrec
      rw [hrec, hfac]
    rw [h1, h2, ← mul_div_assoc, ← mul_assoc, mul_div_mul_left _ _ h2r1]
  have hF : ordinaryHypergeometric ((μ : ℂ) + 2 * r + 1) (1 + r) (2 + 2 * r) (z : ℂ) =
      dufresneSeries μ r z := by
    have hsum := hasSum_ordinaryHypergeometric_complex ((μ : ℂ) + 2 * r + 1) (1 + r) (2 + 2 * r) hzC
    have hshift := (hasSum_nat_add_iff' 1).mpr hsum
    simp only [Finset.range_one, Finset.sum_singleton, ordinaryHypergeometricCoefficient,
      Nat.factorial_zero, Nat.cast_one, inv_one, ascPochhammer_zero, Polynomial.eval_one,
      mul_one, pow_zero] at hshift
    have hcongr : HasSum (fun m : ℕ ↦ dufresneSeriesTerm μ r z m)
        (ordinaryHypergeometric ((μ : ℂ) + 2 * r + 1) (1 + r) (2 + 2 * r) (z : ℂ) - 1) := by
      refine hshift.congr_fun fun m ↦ ?_
      dsimp only [dufresneSeriesTerm]
      have hb : (ascPochhammer ℂ (m + 1)).eval (1 + r) =
          (1 + r) * (ascPochhammer ℂ m).eval (2 + r) := by
        rw [eval_ascPochhammer_succ_left_complex]; congr 2; ring
      have hc : (ascPochhammer ℂ (m + 1)).eval (2 + 2 * r) =
          (2 * (1 + r)) * (ascPochhammer ℂ m).eval (3 + 2 * r) := by
        have h21 : (2 : ℂ) + 2 * r = 2 * (1 + r) := by ring
        rw [eval_ascPochhammer_succ_left_complex, h21]; congr 2; ring
      have h1r : (1 : ℂ) + r ≠ 0 := by simpa [add_comm] using hr1
      rw [hb, hc, mul_inv, mul_inv]
      symm
      calc
        (((m + 1)! : ℂ)⁻¹ * (ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) + 2 * r + 1) *
            ((1 + r) * (ascPochhammer ℂ m).eval (2 + r)) *
            ((2 : ℂ)⁻¹ * (1 + r)⁻¹ * ((ascPochhammer ℂ m).eval (3 + 2 * r))⁻¹)) *
            (z : ℂ) ^ (m + 1)
            = ((1 + r) * (1 + r)⁻¹) * ((2 : ℂ)⁻¹ * (((m + 1)! : ℂ)⁻¹ *
                (ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) + 2 * r + 1) *
                (ascPochhammer ℂ m).eval (2 + r) *
                ((ascPochhammer ℂ m).eval (3 + 2 * r))⁻¹)) * (z : ℂ) ^ (m + 1) := by ring
        _ = (1 / 2 : ℂ) * (((m + 1)! : ℂ)⁻¹ *
              (ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) + 2 * r + 1) *
              (ascPochhammer ℂ m).eval (2 + r) *
              ((ascPochhammer ℂ m).eval (3 + 2 * r))⁻¹) * (z : ℂ) ^ (m + 1) := by
            rw [mul_inv_cancel₀ h1r, one_mul, one_div]
    rw [dufresneSeries, hcongr.tsum_eq, add_sub_cancel]
  rw [dufresneKernel_of_ne_neg_one μ hr y, dufresneKernelSmooth, hGamma, hF]

private lemma dufresneSeriesTerm_uniform_bound (μ : ℝ) {r₀ : ℂ} {R : ℝ}
    (hR : -3 / 2 < r₀.re - R) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 0 < N ∧
      ∀ {r : ℂ}, r ∈ Metric.closedBall r₀ R → ∀ {z : ℝ}, z ∈ Ioo (0 : ℝ) 1 → ∀ m : ℕ,
        ‖dufresneSeriesTerm μ r z m‖ ≤
          C * ((ascPochhammer ℝ m).eval (N : ℝ) / (m ! : ℝ) * z ^ m) := by
  let a₀ : ℝ := r₀.re - R
  have hc₀ : 0 < 3 + 2 * a₀ := by dsimp [a₀]; linarith
  let c₀ : ℝ := 3 + 2 * a₀
  let M : ℕ := max 1 (Nat.ceil (|μ| + 2 * (‖r₀‖ + max R 0) + 2))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let N : ℕ := M ^ 2 + 2 * M + 1
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hmin_pos : 0 < min c₀ 1 := lt_min hc₀ zero_lt_one
  let C : ℝ := (M : ℝ) / (2 * min c₀ 1)
  refine ⟨C, N, div_pos hM_pos (by positivity), hN_pos, fun {r} hr {z} hz m ↦ ?_⟩
  have hr_norm : ‖r‖ ≤ ‖r₀‖ + max R 0 := by
    have h1 : ‖r‖ ≤ ‖r₀‖ + ‖r - r₀‖ := by simpa [add_sub_cancel] using norm_add_le r₀ (r - r₀)
    have h2 : ‖r - r₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hr
    linarith [le_max_left R 0]
  have hr_re : a₀ ≤ r.re := re_ge_of_mem_closedBall hr
  have hM_ge : |μ| + 2 * (‖r₀‖ + max R 0) + 2 ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hpoch1 : ‖(ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) + 2 * r + 1)‖ ≤
      (M : ℝ) * (ascPochhammer ℝ m).eval ((M : ℝ) + 1) := by
    rw [← eval_ascPochhammer_succ_left_real m (M : ℝ)]
    refine norm_ascPochhammer_eval_le_real (m + 1) fun k ↦ ?_
    calc
      ‖(μ : ℂ) + 2 * r + 1 + (k : ℂ)‖
          ≤ ‖(μ : ℂ)‖ + ‖(2 : ℂ) * r‖ + ‖(1 : ℂ)‖ + ‖(k : ℂ)‖ := by
        linarith [norm_add_le ((μ : ℂ) + 2 * r + 1) (k : ℂ),
          norm_add_le ((μ : ℂ) + 2 * r) 1, norm_add_le (μ : ℂ) (2 * r)]
      _ = |μ| + 2 * ‖r‖ + 1 + (k : ℝ) := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (M : ℝ) + (k : ℝ) := by linarith
  have hpoch2 : ‖(ascPochhammer ℂ m).eval (2 + r)‖ ≤ (ascPochhammer ℝ m).eval (M : ℝ) := by
    refine norm_ascPochhammer_eval_le_real m fun k ↦ ?_
    calc
      ‖2 + r + (k : ℂ)‖ ≤ ‖(2 : ℂ)‖ + ‖r‖ + ‖(k : ℂ)‖ := by
        linarith [norm_add_le (2 + r) (k : ℂ), norm_add_le (2 : ℂ) r]
      _ = 2 + ‖r‖ + (k : ℝ) := by simp
      _ ≤ (M : ℝ) + (k : ℝ) := by
        linarith [abs_nonneg μ, norm_nonneg r₀, le_max_right R 0]
  have hpoch3 := ascPochhammer_eval_pos_and_le_norm_real m hc₀ (w := 3 + 2 * r) fun k ↦ by
    have hre_k : (3 + 2 * r + (k : ℂ)).re = 3 + 2 * r.re + (k : ℝ) := by
      simp [Complex.add_re, Complex.mul_re]
    calc
      c₀ + (k : ℝ) ≤ 3 + 2 * r.re + (k : ℝ) := by dsimp [c₀]; linarith
      _ = (3 + 2 * r + (k : ℂ)).re := hre_k.symm
      _ ≤ ‖3 + 2 * r + (k : ℂ)‖ := Complex.re_le_norm _
  have hden_pos : 0 < min c₀ 1 * ((m ! : ℝ) ^ 2) := by
    have hm : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
    positivity
  have hden2_pos : 0 < ((m + 1)! : ℝ) * ‖(ascPochhammer ℂ m).eval (3 + 2 * r)‖ :=
    mul_pos (Nat.cast_pos.mpr (m + 1).factorial_pos) (hpoch3.1.trans_le hpoch3.2)
  have hden_cmp : min c₀ 1 * ((m ! : ℝ) ^ 2) ≤
      ((m + 1)! : ℝ) * ‖(ascPochhammer ℂ m).eval (3 + 2 * r)‖ :=
    (min_mul_sq_factorial_le_ascPochhammer_mul_succ_factorial hc₀ m).trans <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hpoch3.2 (Nat.cast_nonneg _)
  have hnum_comb :
      ‖(ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) + 2 * r + 1)‖ *
        ‖(ascPochhammer ℂ m).eval (2 + r)‖ ≤
      (M : ℝ) * ((ascPochhammer ℝ m).eval (N : ℝ) * (m ! : ℝ)) := by
    calc
      ‖(ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) + 2 * r + 1)‖ *
          ‖(ascPochhammer ℂ m).eval (2 + r)‖
          ≤ ((M : ℝ) * (ascPochhammer ℝ m).eval ((M : ℝ) + 1)) *
              (ascPochhammer ℝ m).eval (M : ℝ) :=
        mul_le_mul hpoch1 hpoch2 (norm_nonneg _) ((norm_nonneg _).trans hpoch1)
      _ = (M : ℝ) * ((ascPochhammer ℝ m).eval ((M : ℝ) + 1) *
            (ascPochhammer ℝ m).eval (M : ℝ)) := by ring
      _ ≤ (M : ℝ) * ((ascPochhammer ℝ m).eval (N : ℝ) * (m ! : ℝ)) :=
        mul_le_mul_of_nonneg_left (ascPochhammer_mul_le_ascPochhammer_mul_factorial M m) hM_pos.le
  have hquot_le := div_le_div₀
    ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hnum_comb) hnum_comb hden_pos hden_cmp
  have hterm_norm : ‖dufresneSeriesTerm μ r z m‖ =
      (1 / 2) * (‖(ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) + 2 * r + 1)‖ *
        ‖(ascPochhammer ℂ m).eval (2 + r)‖ /
        (((m + 1)! : ℝ) * ‖(ascPochhammer ℂ m).eval (3 + 2 * r)‖)) * z ^ (m + 1) := by
    dsimp only [dufresneSeriesTerm]
    simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_inv, Complex.norm_natCast,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz.1]
    ring
  rw [hterm_norm]
  calc
    (1 / 2) * (‖(ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) + 2 * r + 1)‖ *
        ‖(ascPochhammer ℂ m).eval (2 + r)‖ /
        (((m + 1)! : ℝ) * ‖(ascPochhammer ℂ m).eval (3 + 2 * r)‖)) * z ^ (m + 1)
        ≤ (1 / 2) * ((M : ℝ) * ((ascPochhammer ℝ m).eval (N : ℝ) * (m ! : ℝ)) /
            (min c₀ 1 * ((m ! : ℝ) ^ 2))) * z ^ m := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hquot_le (by positivity))
        (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hz.1.le m) hz.2.le)
        (pow_nonneg hz.1.le _) ?_
      have h0 := (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hden2_pos.le).trans
        hquot_le
      positivity
    _ = C * ((ascPochhammer ℝ m).eval (N : ℝ) / (m ! : ℝ) * z ^ m) := by
      have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      dsimp only [C]; field_simp [hm_ne, hmin_pos.ne']

private lemma differentiableOn_dufresneSeries (μ : ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    DifferentiableOn ℂ (fun r : ℂ ↦ dufresneSeries μ r z) {r : ℂ | -3 / 2 < r.re} := by
  intro r₀ hr₀
  have hr₀' : -3 / 2 < r₀.re := hr₀
  let δ : ℝ := (r₀.re + 3 / 2) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hR : -3 / 2 < r₀.re - δ := by dsimp [δ]; linarith
  obtain ⟨C, N, _, hN_pos, hbound⟩ := dufresneSeriesTerm_uniform_bound μ hR
  have hsum_u : Summable (fun m : ℕ ↦ C * ((ascPochhammer ℝ m).eval (N : ℝ) / (m ! : ℝ) * z ^ m)) :=
    ((hasSum_ascPochhammer_div_factorial_mul_pow hN_pos hz.1.le hz.2).summable).mul_left C
  have hterm_diff : ∀ m : ℕ, DifferentiableOn ℂ (fun r : ℂ ↦ dufresneSeriesTerm μ r z m)
      (Metric.ball r₀ δ) := by
    intro m r hr
    have hre : -3 / 2 < r.re :=
      hR.trans_le (re_ge_of_mem_closedBall (Metric.ball_subset_closedBall hr))
    have hden_ne : (ascPochhammer ℂ m).eval (3 + 2 * r) ≠ 0 := by
      have hpos := ascPochhammer_eval_pos_and_le_norm_real m (B := 3 + 2 * r.re) (by linarith)
        (w := 3 + 2 * r) fun k ↦ by
          have hre_k : (3 + 2 * r + (k : ℂ)).re = 3 + 2 * r.re + (k : ℝ) := by
            simp [Complex.add_re, Complex.mul_re]
          rw [← hre_k]; exact Complex.re_le_norm _
      exact norm_pos_iff.mp (hpos.1.trans_le hpos.2)
    have hp1 : DifferentiableAt ℂ
        (fun w : ℂ ↦ (ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) + 2 * w + 1)) r :=
      (differentiable_eval_ascPochhammer (m + 1)).differentiableAt.comp r
        (((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).add
          (differentiableAt_const _))
    have hp2 : DifferentiableAt ℂ (fun w : ℂ ↦ (ascPochhammer ℂ m).eval (2 + w)) r :=
      (differentiable_eval_ascPochhammer m).differentiableAt.comp r
        ((differentiableAt_const _).add differentiableAt_id)
    have hp3 : DifferentiableAt ℂ (fun w : ℂ ↦ (ascPochhammer ℂ m).eval (3 + 2 * w)) r :=
      (differentiable_eval_ascPochhammer m).differentiableAt.comp r
        ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
    exact (((differentiableAt_const _).mul
      ((((differentiableAt_const _).mul hp1).mul hp2).mul (hp3.inv hden_ne))).mul
        (differentiableAt_const _)).differentiableWithinAt
  have htsum_diff : DifferentiableOn ℂ
      (fun r : ℂ ↦ ∑' m : ℕ, dufresneSeriesTerm μ r z m) (Metric.ball r₀ δ) :=
    Complex.differentiableOn_tsum_of_summable_norm hsum_u hterm_diff Metric.isOpen_ball
      fun m r hr ↦ hbound (Metric.ball_subset_closedBall hr) hz m
  exact ((differentiableAt_const (1 : ℂ)).add
    (htsum_diff.differentiableAt (Metric.ball_mem_nhds r₀ hδ_pos))).differentiableWithinAt

private lemma differentiableAt_gamma_ratio {r : ℂ} (hr : -3 / 2 < r.re) :
    DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + 2) / Complex.Gamma (2 * w + 3)) r := by
  have hG1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + 2)) r := by
    have hne : ∀ m : ℕ, r + 2 ≠ -(m : ℂ) := by
      intro m h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.re_ofNat, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Complex.differentiableAt_Gamma (r + 2) hne).comp r
      (differentiableAt_id.add (differentiableAt_const _))
  have hG2 : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (2 * w + 3))⁻¹) r :=
    (Complex.differentiable_one_div_Gamma.differentiableAt).comp r
      (((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const _))
  simp_rw [div_eq_mul_inv]
  exact hG1.mul hG2

private lemma differentiableOn_dufresneKernelSmooth (μ : ℝ) {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (fun r : ℂ ↦ dufresneKernelSmooth μ r y) {r : ℂ | -3 / 2 < r.re} := by
  let z : ℝ := 1 - Real.exp (-2 * y)
  have hz : z ∈ Ioo (0 : ℝ) 1 := one_sub_exp_neg_two_mul_mem_Ioo hy
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.1.ne'
  have hU_open : IsOpen {r : ℂ | -3 / 2 < r.re} := isOpen_lt continuous_const Complex.continuous_re
  intro r₀ hr₀
  have hcpow : DifferentiableAt ℂ (fun r : ℂ ↦ (z : ℂ) ^ (1 + 2 * r)) r₀ :=
    ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).const_cpow
      (Or.inl hzC)
  have hser : DifferentiableAt ℂ (fun r : ℂ ↦ dufresneSeries μ r z) r₀ :=
    (differentiableOn_dufresneSeries μ hz).differentiableAt (hU_open.mem_nhds hr₀)
  exact (((((differentiableAt_const _).mul (differentiableAt_gamma_ratio hr₀)).mul
    (differentiableAt_const _)).mul hcpow).mul hser).differentiableWithinAt

private lemma dufresneKernel_eq_smooth (μ : ℝ) {r : ℂ} (hr : -3 / 2 < r.re) {y : ℝ} (hy : 0 < y) :
    dufresneKernel μ r y = dufresneKernelSmooth μ r y := by
  rcases eq_or_ne r (-1) with rfl | hne
  · have hU_open : IsOpen {w : ℂ | -3 / 2 < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (-1 : ℂ) ∈ {w : ℂ | -3 / 2 < w.re} := by norm_num
    have hcont1 : ContinuousAt (fun w : ℂ ↦ dufresneKernel μ w y) (-1) :=
      continuousAt_dufresneKernel_neg_one μ hy
    have hcont2 : ContinuousAt (fun w : ℂ ↦ dufresneKernelSmooth μ w y) (-1) :=
      ((differentiableOn_dufresneKernelSmooth μ hy).differentiableAt
        (hU_open.mem_nhds hmem)).continuousAt
    have h1 : Tendsto (fun w : ℂ ↦ dufresneKernel μ w y) (𝓝[≠] (-1))
        (𝓝 (dufresneKernel μ (-1) y)) :=
      hcont1.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w : ℂ ↦ dufresneKernel μ w y) (𝓝[≠] (-1))
        (𝓝 (dufresneKernelSmooth μ (-1) y)) := by
      refine (hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (dufresneKernel_eq_smooth_of_ne_neg_one μ hw hy).symm
    exact tendsto_nhds_unique h1 h2
  · exact dufresneKernel_eq_smooth_of_ne_neg_one μ hne hy

private lemma differentiableOn_dufresneKernel (μ : ℝ) {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (fun r : ℂ ↦ dufresneKernel μ r y) {r : ℂ | -3 / 2 < r.re} :=
  (differentiableOn_dufresneKernelSmooth μ hy).congr fun _ hr ↦ dufresneKernel_eq_smooth μ hr hy

private lemma linear_le_one_sub_exp_neg_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - Real.exp (-2)) * y ≤ 1 - Real.exp (-2 * y) := by
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-2 : ℝ)) (by linarith : 0 ≤ 1 - y)
    hy0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : y * (-2) = -2 * y := by ring
  rw [harg] at hconv; linarith

private lemma integrableOn_dominating_kernel_bound {t : ℝ≥0} (ht : 0 < t) (K : ℝ) {α : ℝ}
    (hα_gt : -2 < α) (hα_le : α ≤ 0) :
    IntegrableOn
      (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * (t : ℝ)) + K * y) *
        (1 - Real.exp (-2 * y)) ^ α) (Ioi 0) volume := by
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  let B : ℝ → ℝ := fun y ↦
    y * Real.exp (-y ^ 2 / (2 * (t : ℝ)) + K * y) * (1 - Real.exp (-2 * y)) ^ α
  have hcont : ContinuousOn B (Ioi 0) :=
    ((by fun_prop : Continuous fun y : ℝ ↦
      y * Real.exp (-y ^ 2 / (2 * (t : ℝ)) + K * y)).continuousOn).mul
      (((by fun_prop : Continuous fun y : ℝ ↦ 1 - Real.exp (-2 * y)).continuousOn).rpow_const
        fun y hy ↦ Or.inl (one_sub_exp_neg_two_mul_mem_Ioo hy).1.ne')
  have hc_pos : 0 < 1 - Real.exp (-2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hIoc : IntegrableOn B (Ioc 0 1) volume := by
    have hbase : IntegrableOn (fun y : ℝ ↦ y ^ (1 + α)) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine (hbase.const_mul (Real.exp |K| * (1 - Real.exp (-2)) ^ α)).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hz_pos : 0 < 1 - Real.exp (-2 * y) := (one_sub_exp_neg_two_mul_mem_Ioo hy.1).1
    have hrpow_le : (1 - Real.exp (-2 * y)) ^ α ≤ (1 - Real.exp (-2)) ^ α * y ^ α := by
      rw [← Real.mul_rpow hc_pos.le hy.1.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hc_pos hy.1)
        (linear_le_one_sub_exp_neg_two_mul hy.1.le hy.2) hα_le
    have hexp_le : Real.exp (-y ^ 2 / (2 * (t : ℝ)) + K * y) ≤ Real.exp |K| := by
      apply Real.exp_le_exp.mpr
      have hsq : -y ^ 2 / (2 * (t : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y)) (by positivity)
      have hKy : K * y ≤ |K| := by
        calc K * y ≤ |K| * y := mul_le_mul_of_nonneg_right (le_abs_self K) hy.1.le
          _ ≤ |K| * 1 := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg K)
          _ = |K| := mul_one _
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hy.1.le (Real.exp_pos _).le)
      (Real.rpow_pos_of_pos hz_pos α).le)]
    have hy_pow : y * y ^ α = y ^ (1 + α) := by
      rw [mul_comm, ← Real.rpow_add_one hy.1.ne', add_comm]
    calc
      B y ≤ y * Real.exp |K| * ((1 - Real.exp (-2)) ^ α * y ^ α) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hy.1.le) hrpow_le
          (Real.rpow_pos_of_pos hz_pos α).le (mul_nonneg hy.1.le (Real.exp_pos _).le)
      _ = (Real.exp |K| * (1 - Real.exp (-2)) ^ α) * (y * y ^ α) := by ring
      _ = (Real.exp |K| * (1 - Real.exp (-2)) ^ α) * y ^ (1 + α) := by rw [hy_pow]
  have hIoi : IntegrableOn B (Ioi 1) volume := by
    let c : ℝ := (K + 1) * (t : ℝ)
    let Cg : ℝ := Real.exp ((K + 1) ^ 2 * (t : ℝ) / 2) * (1 - Real.exp (-2)) ^ α
    have hgauss : Integrable (fun y : ℝ ↦ Real.exp (-(1 / (2 * (t : ℝ))) * (y - c) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * (t : ℝ)))).comp_sub_right c
    refine ((hgauss.const_mul Cg).integrableOn).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hz_ge : 1 - Real.exp (-2) ≤ 1 - Real.exp (-2 * y) := by
      linarith [Real.exp_le_exp.mpr (by linarith [mem_Ioi.mp hy] : -2 * y ≤ -2)]
    have hsq_eq : -y ^ 2 / (2 * (t : ℝ)) + (K + 1) * y =
        (K + 1) ^ 2 * (t : ℝ) / 2 + -(1 / (2 * (t : ℝ))) * (y - c) ^ 2 := by
      dsimp only [c]; field_simp [htR.ne']; ring
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hy0.le (Real.exp_pos _).le)
      (Real.rpow_pos_of_pos (one_sub_exp_neg_two_mul_mem_Ioo hy0).1 α).le)]
    calc
      B y ≤ (Real.exp y * Real.exp (-y ^ 2 / (2 * (t : ℝ)) + K * y)) * (1 - Real.exp (-2)) ^ α :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp y])
            (Real.exp_pos _).le)
          (Real.rpow_le_rpow_of_nonpos hc_pos hz_ge hα_le)
          (Real.rpow_pos_of_pos (one_sub_exp_neg_two_mul_mem_Ioo hy0).1 α).le
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (-y ^ 2 / (2 * (t : ℝ)) + (K + 1) * y) * (1 - Real.exp (-2)) ^ α := by
        rw [← Real.exp_add]; congr 2; ring
      _ = Cg * Real.exp (-(1 / (2 * (t : ℝ))) * (y - c) ^ 2) := by
        rw [hsq_eq, Real.exp_add]; dsimp only [Cg]; ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi

private lemma exists_uniform_integrable_bound_dufresneIntegrand
    (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) {r₀ : ℂ} {R : ℝ} (hR : -3 / 2 < r₀.re - R) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) volume ∧
      ∀ r ∈ Metric.closedBall r₀ R, ∀ y ∈ Ioi (0 : ℝ),
        ‖(y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
          dufresneKernel μ r y‖ ≤ B y := by
  let a₀ : ℝ := r₀.re - R
  obtain ⟨C_S, N, hCS_pos, hN_pos, hterm_bound⟩ := dufresneSeriesTerm_uniform_bound μ hR
  have hGamma_cont : ContinuousOn
      (fun r : ℂ ↦ 2 * (Complex.Gamma (r + 2) / Complex.Gamma (2 * r + 3)))
      (Metric.closedBall r₀ R) := fun r hr ↦
    ((differentiableAt_const (2 : ℂ)).mul
      (differentiableAt_gamma_ratio (hR.trans_le (re_ge_of_mem_closedBall hr)))).continuousAt
      |>.continuousWithinAt
  obtain ⟨C_Γ, hC_Γ⟩ := (isCompact_closedBall r₀ R).exists_bound_of_continuousOn hGamma_cont
  let C_Γ' : ℝ := max C_Γ 0
  let C : ℝ := C_Γ' * (1 + C_S)
  let K : ℝ := |μ| + 2 * (N : ℝ)
  let α : ℝ := min 0 (1 + 2 * a₀)
  let B : ℝ → ℝ := fun y ↦
    C * (y * Real.exp (-y ^ 2 / (2 * (t : ℝ)) + K * y) * (1 - Real.exp (-2 * y)) ^ α)
  refine ⟨B, (integrableOn_dominating_kernel_bound ht K
    (lt_min (by norm_num) (by dsimp [a₀]; linarith)) (min_le_left _ _)).const_mul C, ?_⟩
  intro r hr y hy
  have hy_pos : 0 < y := mem_Ioi.mp hy
  have hr_re : a₀ ≤ r.re := re_ge_of_mem_closedBall hr
  have hrU : -3 / 2 < r.re := hR.trans_le hr_re
  let z : ℝ := 1 - Real.exp (-2 * y)
  have hz : z ∈ Ioo (0 : ℝ) 1 := one_sub_exp_neg_two_mul_mem_Ioo hy_pos
  rw [dufresneKernel_eq_smooth μ hrU hy_pos, dufresneKernelSmooth]
  have hG_le : ‖2 * (Complex.Gamma (r + 2) / Complex.Gamma (2 * r + 3))‖ ≤ C_Γ' :=
    (hC_Γ r hr).trans (le_max_left _ _)
  have hexp_gauss : ‖Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ)))‖ =
      Real.exp (-y ^ 2 / (2 * (t : ℝ))) := by
    have hcast : -(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ)) = ((-y ^ 2 / (2 * (t : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_exp_ofReal]
  have hexp_mu : ‖Complex.exp (-((μ : ℂ) * (y : ℂ)))‖ ≤ Real.exp (|μ| * y) := by
    have hcast : -((μ : ℂ) * (y : ℂ)) = ((-(μ * y) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_exp_ofReal]
    exact Real.exp_le_exp.mpr (by nlinarith [neg_le_abs μ])
  have hcpow_le : ‖(z : ℂ) ^ (1 + 2 * r)‖ ≤ z ^ α := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hz.1]
    have hre : (1 + 2 * r).re = 1 + 2 * r.re := by simp [Complex.add_re, Complex.mul_re]
    rw [hre]
    exact Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le
      ((min_le_right 0 (1 + 2 * a₀)).trans (by linarith))
  have hser_le : ‖dufresneSeries μ r z‖ ≤ (1 + C_S) * Real.exp (2 * (N : ℝ) * y) := by
    have hsum_maj :=
      (hasSum_ascPochhammer_div_factorial_mul_pow hN_pos hz.1.le hz.2).mul_left C_S
    have htsum_le : ‖∑' m : ℕ, dufresneSeriesTerm μ r z m‖ ≤ C_S * (1 - z) ^ (-(N : ℝ)) := by
      have hsumm_norm : Summable (fun m : ℕ ↦ ‖dufresneSeriesTerm μ r z m‖) :=
        hsum_maj.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hterm_bound hr hz m)
      calc
        ‖∑' m : ℕ, dufresneSeriesTerm μ r z m‖
            ≤ ∑' m : ℕ, ‖dufresneSeriesTerm μ r z m‖ := norm_tsum_le_tsum_norm hsumm_norm
        _ ≤ ∑' m : ℕ, C_S * ((ascPochhammer ℝ m).eval (N : ℝ) / (m ! : ℝ) * z ^ m) :=
          hsumm_norm.tsum_le_tsum (fun m ↦ hterm_bound hr hz m) hsum_maj.summable
        _ = C_S * (1 - z) ^ (-(N : ℝ)) := hsum_maj.tsum_eq
    have h1z : (1 - z) ^ (-(N : ℝ)) = Real.exp (2 * (N : ℝ) * y) := by
      have hz_sub : 1 - z = Real.exp (-2 * y) := by dsimp [z]; ring
      rw [hz_sub, ← Real.exp_mul]; congr 1; ring
    have hexp_ge : 1 ≤ Real.exp (2 * (N : ℝ) * y) := Real.one_le_exp (by positivity)
    calc
      ‖dufresneSeries μ r z‖
          ≤ ‖(1 : ℂ)‖ + ‖∑' m : ℕ, dufresneSeriesTerm μ r z m‖ := norm_add_le _ _
      _ ≤ 1 + C_S * Real.exp (2 * (N : ℝ) * y) := by rw [norm_one, ← h1z]; linarith
      _ ≤ (1 + C_S) * Real.exp (2 * (N : ℝ) * y) := by nlinarith
  have hprod_norm :
      ‖(y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
        (2 * (Complex.Gamma (r + 2) / Complex.Gamma (2 * r + 3)) *
          Complex.exp (-((μ : ℂ) * (y : ℂ))) * (z : ℂ) ^ (1 + 2 * r) *
          dufresneSeries μ r z)‖ =
      y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) *
        (‖2 * (Complex.Gamma (r + 2) / Complex.Gamma (2 * r + 3))‖ *
          ‖Complex.exp (-((μ : ℂ) * (y : ℂ)))‖ * ‖(z : ℂ) ^ (1 + 2 * r)‖ *
          ‖dufresneSeries μ r z‖) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos, hexp_gauss]
  rw [hprod_norm]
  have hstep1 :
      ‖2 * (Complex.Gamma (r + 2) / Complex.Gamma (2 * r + 3))‖ *
          ‖Complex.exp (-((μ : ℂ) * (y : ℂ)))‖ * ‖(z : ℂ) ^ (1 + 2 * r)‖ *
          ‖dufresneSeries μ r z‖ ≤
      C_Γ' * Real.exp (|μ| * y) * z ^ α * ((1 + C_S) * Real.exp (2 * (N : ℝ) * y)) := by
    have hCG' : 0 ≤ C_Γ' := le_max_right _ _
    exact mul_le_mul
      (mul_le_mul (mul_le_mul hG_le hexp_mu (norm_nonneg _) hCG') hcpow_le (norm_nonneg _)
        (mul_nonneg hCG' (Real.exp_pos _).le))
      hser_le (norm_nonneg _)
      (mul_nonneg (mul_nonneg hCG' (Real.exp_pos _).le) (Real.rpow_pos_of_pos hz.1 α).le)
  have hexp_comb : Real.exp (-y ^ 2 / (2 * (t : ℝ))) * Real.exp (|μ| * y) *
      Real.exp (2 * (N : ℝ) * y) = Real.exp (-y ^ 2 / (2 * (t : ℝ)) + K * y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [K]; ring
  calc
    y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) *
        (‖2 * (Complex.Gamma (r + 2) / Complex.Gamma (2 * r + 3))‖ *
          ‖Complex.exp (-((μ : ℂ) * (y : ℂ)))‖ * ‖(z : ℂ) ^ (1 + 2 * r)‖ *
          ‖dufresneSeries μ r z‖)
        ≤ y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) *
            (C_Γ' * Real.exp (|μ| * y) * z ^ α * ((1 + C_S) * Real.exp (2 * (N : ℝ) * y))) :=
      mul_le_mul_of_nonneg_left hstep1 (mul_nonneg hy_pos.le (Real.exp_pos _).le)
    _ = C_Γ' * (1 + C_S) * (y * (Real.exp (-y ^ 2 / (2 * (t : ℝ))) * Real.exp (|μ| * y) *
          Real.exp (2 * (N : ℝ) * y)) * z ^ α) := by ring
    _ = B y := by rw [hexp_comb]

private lemma aestronglyMeasurable_dufresneIntegrand (μ : ℝ) (t : ℝ≥0) {r : ℂ}
    (hr : -3 / 2 < r.re) :
    AEStronglyMeasurable
      (fun y : ℝ ↦ (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
        dufresneKernel μ r y) (volume.restrict (Ioi 0)) := by
  let δ : ℝ := (r.re + 3 / 2) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hR : -3 / 2 < r.re - δ := by dsimp [δ]; linarith
  obtain ⟨C_S, N, _, hN_pos, hterm_bound⟩ := dufresneSeriesTerm_uniform_bound μ hR
  have htsum_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ ∑' m : ℕ, dufresneSeriesTerm μ r (1 - Real.exp (-2 * y)) m)
      (volume.restrict (Ioi 0)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n y ↦ ∑ m ∈ Finset.range n, dufresneSeriesTerm μ r (1 - Real.exp (-2 * y)) m)
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun m _ ↦
        (by dsimp only [dufresneSeriesTerm]; fun_prop : Continuous fun y : ℝ ↦
          dufresneSeriesTerm μ r (1 - Real.exp (-2 * y)) m).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hz : 1 - Real.exp (-2 * y) ∈ Ioo (0 : ℝ) 1 :=
      one_sub_exp_neg_two_mul_mem_Ioo (mem_Ioi.mp hy)
    have hsum_maj :=
      ((hasSum_ascPochhammer_div_factorial_mul_pow hN_pos hz.1.le hz.2).summable).mul_left C_S
    exact (Summable.of_norm (hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun m ↦ hterm_bound (Metric.mem_closedBall_self hδ_pos.le) hz m)).hasSum.tendsto_sum_nat
  have hser_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ dufresneSeries μ r (1 - Real.exp (-2 * y))) (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_const (b := (1 : ℂ))).add htsum_meas
  have hcpow_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ ((1 - Real.exp (-2 * y) : ℝ) : ℂ) ^ (1 + 2 * r)) (volume.restrict (Ioi 0)) :=
    (((Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun y : ℝ ↦ 1 - Real.exp (-2 * y))).continuousOn).cpow_const
      fun y hy ↦ Complex.ofReal_mem_slitPlane.mpr
        (one_sub_exp_neg_two_mul_mem_Ioo hy).1).aestronglyMeasurable measurableSet_Ioi
  have hpref_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
        (2 * (Complex.Gamma (r + 2) / Complex.Gamma (2 * r + 3)) *
          Complex.exp (-((μ : ℂ) * (y : ℂ))))) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous fun y : ℝ ↦
      (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
        (2 * (Complex.Gamma (r + 2) / Complex.Gamma (2 * r + 3)) *
          Complex.exp (-((μ : ℂ) * (y : ℂ))))).aestronglyMeasurable
  refine ((hpref_meas.mul hcpow_meas).mul hser_meas).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [dufresneKernel_eq_smooth μ hr (mem_Ioi.mp hy)]
  dsimp only [Pi.mul_apply, dufresneKernelSmooth]; ring

/-- For every drift `μ : ℝ`, positive horizon `0 < t`, and complex exponent `r : ℂ` with
`-3 / 2 < r.re`, Dufresne's Gaussian-weighted kernel integrand
`y ↦ (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) * dufresneKernel μ r y`
is Lebesgue integrable on `Ioi 0`. -/
theorem integrableOn_dufresneKernel_of_re_gt
    (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) {r : ℂ} (hr : -3 / 2 < r.re) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) *
      Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) * dufresneKernel μ r y)
      (Ioi 0) volume := by
  let R : ℝ := (r.re + 3 / 2) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR : -3 / 2 < r.re - R := by dsimp [R]; linarith
  obtain ⟨B, hB_int, hB_le⟩ := exists_uniform_integrable_bound_dufresneIntegrand μ ht hR
  refine hB_int.mono' (aestronglyMeasurable_dufresneIntegrand μ t hr) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact hB_le r (Metric.mem_closedBall_self hR_pos.le) y hy

/-- For every drift `μ : ℝ` and positive horizon `0 < t`, Dufresne's Gaussian-weighted kernel
integral `r ↦ ∫ y in Ioi (0 : ℝ), (y : ℂ) * exp(-y² / (2 t)) * dufresneKernel μ r y`
is holomorphic on the open half-plane `{r : ℂ | -3 / 2 < r.re}`. -/
theorem differentiableOn_integral_dufresneKernel
    (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    DifferentiableOn ℂ
      (fun r : ℂ ↦ ∫ y in Ioi (0 : ℝ), (y : ℂ) *
        Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) * dufresneKernel μ r y)
      {r : ℂ | -3 / 2 < r.re} := by
  let U : Set ℂ := {r : ℂ | -3 / 2 < r.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F : ℂ → ℝ → ℂ := fun r y ↦
    (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) * dufresneKernel μ r y
  let F' : ℂ → ℝ → ℂ := fun r y ↦ deriv (fun w : ℂ ↦ F w y) r
  intro r₀ hr₀
  have hr₀' : -3 / 2 < r₀.re := hr₀
  let δ : ℝ := (r₀.re + 3 / 2) / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have h2δ : -3 / 2 < r₀.re - 2 * δ := by dsimp [δ]; linarith
  have hball_sub : Metric.closedBall r₀ (2 * δ) ⊆ U := fun r hr ↦
    h2δ.trans_le (re_ge_of_mem_closedBall hr)
  obtain ⟨B, hB_int, hB_le⟩ := exists_uniform_integrable_bound_dufresneIntegrand μ ht h2δ
  have hF_diff : ∀ y ∈ Ioi (0 : ℝ), DifferentiableOn ℂ (fun w : ℂ ↦ F w y) U := fun y hy ↦
    (differentiableOn_const _).mul (differentiableOn_dufresneKernel μ (mem_Ioi.mp hy))
  have hF_meas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (F r) (volume.restrict (Ioi 0)) := by
    filter_upwards [hU_open.mem_nhds hr₀] with r hr
    exact aestronglyMeasurable_dufresneIntegrand μ t hr
  have hF_int : Integrable (F r₀) (volume.restrict (Ioi 0)) :=
    integrableOn_dufresneKernel_of_re_gt μ ht hr₀
  have hF'_meas : AEStronglyMeasurable (F' r₀) (volume.restrict (Ioi 0)) := by
    let h_seq : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hh_ne : ∀ n : ℕ, h_seq n ≠ 0 := fun n ↦
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    have hh_tendsto : Tendsto h_seq atTop (𝓝 (0 : ℂ)) := by
      have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (Complex.continuous_ofReal.tendsto 0).comp hr
    have hmem_ev : ∀ᶠ n : ℕ in atTop, r₀ + h_seq n ∈ U :=
      (by simpa using tendsto_const_nhds.add hh_tendsto :
        Tendsto (fun n : ℕ ↦ r₀ + h_seq n) atTop (𝓝 r₀)).eventually (hU_open.mem_nhds hr₀)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hmem_ev
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k y ↦ (h_seq (k + N₀))⁻¹ * (F (r₀ + h_seq (k + N₀)) y - F r₀ y))
      (fun k ↦ aestronglyMeasurable_const.mul
        ((aestronglyMeasurable_dufresneIntegrand μ t (hN₀ (k + N₀) (Nat.le_add_left N₀ k))).sub
          (aestronglyMeasurable_dufresneIntegrand μ t hr₀))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hderiv : HasDerivAt (fun w : ℂ ↦ F w y) (F' r₀ y) r₀ :=
      ((hF_diff y hy).differentiableAt (hU_open.mem_nhds hr₀)).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at hderiv
    have hsub_tend : Tendsto (fun k : ℕ ↦ r₀ + h_seq (k + N₀)) atTop (𝓝[≠] r₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using tendsto_const_nhds.add (hh_tendsto.comp (tendsto_add_atTop_nat N₀)),
        Eventually.of_forall fun k ↦ by simp [hh_ne]⟩
    refine (hderiv.comp hsub_tend).congr fun k ↦ ?_
    simp [slope_def_field, div_eq_inv_mul]
  have h_bound : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      ∀ r ∈ Metric.ball r₀ δ, ‖F' r y‖ ≤ B y / δ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy r hr
    exact TauCeti.norm_deriv_le_of_forall_mem_closedBall_two_mul_norm_le
      (hF_diff y hy) hδ_pos hball_sub (fun w hw ↦ hB_le w hw y hy) hr
  have h_diff : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      ∀ r ∈ Metric.ball r₀ δ, HasDerivAt (fun w ↦ F w y) (F' r y) r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy r hr
    have hrU : r ∈ U := hball_sub (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith : δ ≤ 2 * δ) hr))
    exact ((hF_diff y hy).differentiableAt (hU_open.mem_nhds hrU)).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r₀ hδ_pos) hF_meas hF_int hF'_meas h_bound
    (hB_int.div_const δ) h_diff).2.differentiableAt.differentiableWithinAt

end KernelHolomorphy

end PaperLib.ProbabilityTheory
