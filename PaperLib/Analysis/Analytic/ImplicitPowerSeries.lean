module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Analysis.Complex.ImplicitFunction
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.MeasureTheory.Integral.Torus.Basic
import TauCeti.NumberTheory.Transcendental.Lindemann.Theorem

/-!
# Multivariate Analytic Implicit Power Series, Cauchy Bounds, and Algebraicity

This module develops the local analytic implicit function theorem in multivariate power series
around `(0, 0)` and `(0, y₀)` over `ℂ`, together with Cauchy coefficient bounds, algebraicity
propagation for polynomial and algebraic equations, and concrete witnesses.

## Main declarations

* `Complex.mvSeriesEval`, `Complex.bivarSeriesEval`
* `Complex.summable_bivarSeries_of_norm_le`, `Complex.differentiableOn_bivarSeriesEval`,
  `Complex.differentiableAt_bivarSeriesEval_zero`, `Complex.analyticAt_bivarSeriesEval_zero`,
  `Complex.fderiv_bivarSeriesEval_zero_inr`, `Complex.fderiv_bivarSeriesEval_zero_inr_apply`,
  `Complex.isInvertible_fderiv_bivarSeriesEval_zero_inr`
* `Complex.exists_mvPowerSeries_implicit_zero`, `Complex.exists_mvPowerSeries_implicit_shifted`,
  `Complex.exists_mvPowerSeries_implicit_polynomial`
* `Complex.exists_mvPowerSeries_implicit_sqrt_two`, `Complex.expLinearCoeff`,
  `Complex.summable_norm_expLinearCoeff`, `Complex.bivarSeriesEval_expLinearCoeff`,
  `Complex.exists_rational_entire_implicit_transcendental`
-/

@[expose] public section

open Filter Finset Metric Set Topology
open scoped Real

namespace Complex

/-! ### Section 1: Evaluation, Convergence, and Holomorphy of Bivariate Series -/

section BivarSeries

/-- Evaluation of a multivariate formal power series `A : (Fin r → ℕ) → ℂ` at `x : Fin r → ℂ`. -/
noncomputable def mvSeriesEval {r : ℕ} (A : (Fin r → ℕ) → ℂ) (x : Fin r → ℂ) : ℂ :=
  ∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i

/-- Definitional unfolding of `Complex.mvSeriesEval`. -/
theorem mvSeriesEval_def {r : ℕ} (A : (Fin r → ℕ) → ℂ) (x : Fin r → ℂ) :
    mvSeriesEval A x = ∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i := rfl

/-- Evaluating the zero multivariate series yields `0`. -/
@[simp, grind =]
theorem mvSeriesEval_zero_fun {r : ℕ} (x : Fin r → ℂ) :
    mvSeriesEval (0 : (Fin r → ℕ) → ℂ) x = 0 := by simp [mvSeriesEval]

/-- Evaluating a multivariate series at `0 : Fin r → ℂ` yields `A 0`. -/
@[simp, grind =]
theorem mvSeriesEval_zero_point {r : ℕ} (A : (Fin r → ℕ) → ℂ) :
    mvSeriesEval A 0 = A 0 := by
  rw [mvSeriesEval]; have hterm (τ : Fin r → ℕ) :
      A τ * (∏ i : Fin r, (0 : Fin r → ℂ) i ^ τ i) = if τ = 0 then A 0 else 0 := by
    by_cases hτ : τ = 0
    · subst hτ; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hτ; have hi0 : τ i ≠ 0 := hi
      rw [ite_eq_right hτ, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi0]), mul_zero]
  simp_rw [hterm]; exact tsum_ite_eq 0 (fun _ ↦ A 0)

/-- Evaluation of a bivariate formal power series `a : (Fin r → ℕ) × ℕ → ℂ` at `(x, y)`. -/
noncomputable def bivarSeriesEval {r : ℕ} (a : (Fin r → ℕ) × ℕ → ℂ)
    (x : Fin r → ℂ) (y : ℂ) : ℂ :=
  ∑' p : (Fin r → ℕ) × ℕ, a p * (∏ i, x i ^ p.1 i) * y ^ p.2

/-- Definitional unfolding of `Complex.bivarSeriesEval`. -/
theorem bivarSeriesEval_def {r : ℕ} (a : (Fin r → ℕ) × ℕ → ℂ) (x : Fin r → ℂ) (y : ℂ) :
    bivarSeriesEval a x y = ∑' p : (Fin r → ℕ) × ℕ, a p * (∏ i, x i ^ p.1 i) * y ^ p.2 := rfl

/-- Evaluating the zero bivariate series yields `0`. -/
@[simp, grind =]
theorem bivarSeriesEval_zero_fun {r : ℕ} (x : Fin r → ℂ) (y : ℂ) :
    bivarSeriesEval (0 : (Fin r → ℕ) × ℕ → ℂ) x y = 0 := by simp [bivarSeriesEval]

/-- Evaluating a bivariate series at `(0, 0)` yields `a (0, 0)`. -/
@[simp, grind =]
theorem bivarSeriesEval_zero_point {r : ℕ} (a : (Fin r → ℕ) × ℕ → ℂ) :
    bivarSeriesEval a 0 0 = a (0, 0) := by
  rw [bivarSeriesEval]; have hterm (p : (Fin r → ℕ) × ℕ) :
      a p * (∏ i : Fin r, (0 : Fin r → ℂ) i ^ p.1 i) * (0 : ℂ) ^ p.2 =
        if p = (0, 0) then a (0, 0) else 0 := by
    by_cases hp : p = (0, 0)
    · subst hp; simp
    · rw [ite_eq_right hp]
      rcases ne_or_eq p.1 0 with h1 | h1
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp h1; have hi0 : p.1 i ≠ 0 := hi
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi0]), mul_zero, zero_mul]
      · have h2 : p.2 ≠ 0 := fun h2 ↦ hp (Prod.ext h1 h2); simp [h2]
  simp_rw [hterm]; exact tsum_ite_eq (0, 0) (fun _ ↦ a (0, 0))

/-- Evaluating a bivariate series at `x = 0` collapses to the one-variable series in `y`. -/
theorem bivarSeriesEval_zero_left {r : ℕ} (a : (Fin r → ℕ) × ℕ → ℂ) (y : ℂ) :
    bivarSeriesEval a 0 y = ∑' k : ℕ, a (0, k) * y ^ k := by
  rw [bivarSeriesEval]; have hinj : Function.Injective (fun k : ℕ ↦ ((0 : Fin r → ℕ), k)) :=
    fun _ _ h ↦ (Prod.mk.inj h).2
  refine (hinj.tsum_eq ?_).symm.trans (by simp)
  rintro ⟨τ, k⟩ hmem; simp only [Function.mem_support, ne_eq] at hmem
  by_contra hnot; apply hmem
  have hτ : τ ≠ 0 := fun hτ0 ↦ hnot ⟨k, by simp [hτ0]⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hτ; have hi0 : τ i ≠ 0 := hi
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi0]), mul_zero, zero_mul]

/-- Evaluating a bivariate series at `y = 0` collapses to the multivariate series in `x`. -/
theorem bivarSeriesEval_zero_right {r : ℕ} (a : (Fin r → ℕ) × ℕ → ℂ) (x : Fin r → ℂ) :
    bivarSeriesEval a x 0 = ∑' τ : Fin r → ℕ, a (τ, 0) * ∏ i, x i ^ τ i := by
  rw [bivarSeriesEval]; have hinj : Function.Injective (fun τ : Fin r → ℕ ↦ (τ, (0 : ℕ))) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  refine (hinj.tsum_eq ?_).symm.trans (by simp)
  rintro ⟨τ, k⟩ hmem; simp only [Function.mem_support, ne_eq] at hmem
  by_contra hnot; apply hmem
  have hk : k ≠ 0 := fun hk0 ↦ hnot ⟨τ, by simp [hk0]⟩; simp [hk]

/-- Summability of a bivariate series and its norm series on
`{ (x, y) | ∑ i, ‖x i‖ ≤ R₁ ∧ ‖y‖ ≤ R₂ }`. -/
theorem summable_bivarSeries_of_norm_le {r : ℕ} {a : (Fin r → ℕ) × ℕ → ℂ} {R₁ R₂ : ℝ}
    (hconv : ∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ R₁ → ‖y‖ ≤ R₂ →
      Summable fun p : (Fin r → ℕ) × ℕ ↦ ‖a p * (∏ i, x i ^ p.1 i) * y ^ p.2‖)
    {x : Fin r → ℂ} {y : ℂ} (hx : (∑ i, ‖x i‖) ≤ R₁) (hy : ‖y‖ ≤ R₂) :
    Summable (fun p : (Fin r → ℕ) × ℕ ↦ ‖a p * (∏ i, x i ^ p.1 i) * y ^ p.2‖) ∧
      Summable (fun p : (Fin r → ℕ) × ℕ ↦ a p * (∏ i, x i ^ p.1 i) * y ^ p.2) :=
  let hs := hconv x y hx hy; ⟨hs, hs.of_norm⟩

private lemma norm_bivar_term_le {r : ℕ} (a : (Fin r → ℕ) × ℕ → ℂ)
    {x : Fin r → ℂ} {y : ℂ} {w : Fin r → ℝ} {s : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ w i) (hy : ‖y‖ ≤ s) (p : (Fin r → ℕ) × ℕ) :
    ‖a p * (∏ i, x i ^ p.1 i) * y ^ p.2‖ ≤ ‖a p * (∏ i, (w i : ℂ) ^ p.1 i) * (s : ℂ) ^ p.2‖ := by
  have hw0 (i : Fin r) : 0 ≤ w i := (norm_nonneg (x i)).trans (hx i)
  have hs0 : 0 ≤ s := (norm_nonneg y).trans hy
  simp only [norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hw0 _), abs_of_nonneg hs0]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦
    pow_nonneg (norm_nonneg _) _) fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hx i) _)
    (norm_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) hy _) (pow_nonneg (norm_nonneg _) _)
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw0 i) _))

/-- A convergent bivariate formal power series is holomorphic (`DifferentiableOn ℂ`) on
`{ z : (Fin r → ℂ) × ℂ | (∑ i, ‖z.1 i‖) < R₁ ∧ ‖z.2‖ < R₂ }`. -/
theorem differentiableOn_bivarSeriesEval {r : ℕ} {a : (Fin r → ℕ) × ℕ → ℂ} {R₁ R₂ : ℝ}
    (hconv : ∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ R₁ → ‖y‖ ≤ R₂ →
      Summable fun p : (Fin r → ℕ) × ℕ ↦ ‖a p * (∏ i, x i ^ p.1 i) * y ^ p.2‖) :
    DifferentiableOn ℂ (fun z : (Fin r → ℂ) × ℂ ↦ bivarSeriesEval a z.1 z.2)
      {z : (Fin r → ℂ) × ℂ | (∑ i, ‖z.1 i‖) < R₁ ∧ ‖z.2‖ < R₂} := by
  intro z₀ hz₀; let δ₁ : ℝ := (R₁ - ∑ i, ‖z₀.1 i‖) / ((r : ℝ) + 1)
  have hδ₁ : 0 < δ₁ := div_pos (sub_pos.mpr hz₀.1) (by positivity)
  let w : Fin r → ℝ := fun i ↦ ‖z₀.1 i‖ + δ₁; have hw_sum : (∑ i : Fin r, ‖(w i : ℂ)‖) ≤ R₁ := by
    have hr_le : (r : ℝ) * δ₁ ≤ R₁ - ∑ i, ‖z₀.1 i‖ :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ₁.le).trans_eq
        (by dsimp [δ₁]; field_simp)
    calc ∑ i : Fin r, ‖(w i : ℂ)‖ = ∑ i : Fin r, w i := Finset.sum_congr rfl fun i _ ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) hδ₁)]
      _ = (∑ i, ‖z₀.1 i‖) + (r : ℝ) * δ₁ := by simp [w, Finset.sum_add_distrib]
      _ ≤ R₁ := by linarith
  have hu : Summable fun p ↦ ‖a p * (∏ i, (w i : ℂ) ^ p.1 i) * (R₂ : ℂ) ^ p.2‖ :=
    hconv (fun i ↦ (w i : ℂ)) (R₂ : ℂ) hw_sum (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg z₀.2).trans hz₀.2.le)])
  let W : Set ((Fin r → ℂ) × ℂ) := {z | (∀ i : Fin r, ‖z.1 i‖ < w i) ∧ ‖z.2‖ < R₂}
  have hW_open : IsOpen W := by
    have h1 : IsOpen {x : Fin r → ℂ | ∀ i : Fin r, ‖x i‖ < w i} := by
      rw [show {x : Fin r → ℂ | ∀ i : Fin r, ‖x i‖ < w i} =
          Set.univ.pi fun i ↦ Metric.ball (0 : ℂ) (w i) from by ext x; simp [dist_zero_right]]
      exact isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_ball
    exact (h1.preimage continuous_fst).inter
      ((isOpen_lt continuous_norm continuous_const).preimage continuous_snd)
  exact ((tendstoUniformlyOn_tsum hu (fun p z hz ↦ by
    have hz' : (∀ i : Fin r, ‖z.1 i‖ < w i) ∧ ‖z.2‖ < R₂ := hz
    exact norm_bivar_term_le a (fun i ↦ (hz'.1 i).le) hz'.2.le p)).differentiableOn
    (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun p _ z _ ↦
      DifferentiableAt.differentiableWithinAt (by fun_prop)) hW_open).differentiableAt
    (hW_open.mem_nhds ⟨fun i ↦ lt_add_of_pos_right _ hδ₁, hz₀.2⟩) |>.differentiableWithinAt

/-- A convergent bivariate formal power series is complex differentiable near `(0, 0)`. -/
theorem differentiableAt_bivarSeriesEval_zero {r : ℕ} {a : (Fin r → ℕ) × ℕ → ℂ} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hconv : ∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ R₁ → ‖y‖ ≤ R₂ →
      Summable fun p : (Fin r → ℕ) × ℕ ↦ ‖a p * (∏ i, x i ^ p.1 i) * y ^ p.2‖) :
    ∀ᶠ z in 𝓝 ((0 : Fin r → ℂ), (0 : ℂ)),
      DifferentiableAt ℂ (fun w : (Fin r → ℂ) × ℂ ↦ bivarSeriesEval a w.1 w.2) z := by
  let U : Set ((Fin r → ℂ) × ℂ) := {z | (∑ i, ‖z.1 i‖) < R₁ ∧ ‖z.2‖ < R₂}
  have hU_open : IsOpen U := ((isOpen_lt (by fun_prop : Continuous fun x : Fin r → ℂ ↦
    ∑ i, ‖x i‖) continuous_const).preimage continuous_fst).inter
    ((isOpen_lt continuous_norm continuous_const).preimage continuous_snd)
  filter_upwards [hU_open.mem_nhds (by simp [U, hR₁, hR₂])] with z hz
  exact (differentiableOn_bivarSeriesEval hconv).differentiableAt (hU_open.mem_nhds hz)

/-- A convergent bivariate formal power series is analytic at `(0, 0)`. -/
theorem analyticAt_bivarSeriesEval_zero {r : ℕ} {a : (Fin r → ℕ) × ℕ → ℂ} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hconv : ∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ R₁ → ‖y‖ ≤ R₂ →
      Summable fun p : (Fin r → ℕ) × ℕ ↦ ‖a p * (∏ i, x i ^ p.1 i) * y ^ p.2‖) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × ℂ ↦ bivarSeriesEval a w.1 w.2) (0, 0) :=
  DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {z | DifferentiableAt ℂ (fun w : (Fin r → ℂ) × ℂ ↦ bivarSeriesEval a w.1 w.2) z})
    (fun _ hz ↦ hz.differentiableWithinAt) (differentiableAt_bivarSeriesEval_zero hR₁ hR₂ hconv)

private lemma hasDerivAt_tsum_pow_zero {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : Summable fun n : ℕ ↦ ‖c n * (R : ℂ) ^ n‖) :
    HasDerivAt (fun t : ℂ ↦ ∑' n : ℕ, c n * t ^ n) (c 1) 0 := by
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) R) :
      ‖c n * w ^ n‖ ≤ ‖c n * (R : ℂ) ^ n‖ := by
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    gcongr
  have hdiffOn := Complex.differentiableOn_tsum_of_summable_norm hc
    (fun n ↦ ((differentiable_const _).mul (differentiable_id.pow n)).differentiableOn)
    Metric.isOpen_ball hbound
  have hsum := Complex.hasSum_deriv_of_summable_norm hc
    (fun n ↦ ((differentiable_const _).mul (differentiable_id.pow n)).differentiableOn)
    Metric.isOpen_ball hbound (Metric.mem_ball_self hR)
  have hterm (n : ℕ) : deriv (fun w : ℂ ↦ c n * w ^ n) 0 = if n = 1 then c 1 else 0 := by
    rw [((hasDerivAt_pow n (0 : ℂ)).const_mul (c n)).deriv]; rcases n with _ | _ | k <;> simp
  simp_rw [hterm] at hsum; rw [← (hasSum_ite_eq 1 (c 1)).unique hsum |>.symm]
  exact (hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hR))).hasDerivAt

/-- The partial Fréchet derivative of `bivarSeriesEval a` at `(0, 0)` along the second coordinate
is multiplication by `a (0, 1)`. -/
theorem fderiv_bivarSeriesEval_zero_inr_apply {r : ℕ} {a : (Fin r → ℕ) × ℕ → ℂ} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hconv : ∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ R₁ → ‖y‖ ≤ R₂ →
      Summable fun p : (Fin r → ℕ) × ℕ ↦ ‖a p * (∏ i, x i ^ p.1 i) * y ^ p.2‖)
    (w : ℂ) :
    fderiv ℂ (fun z : (Fin r → ℂ) × ℂ ↦ bivarSeriesEval a z.1 z.2) (0, 0) (0, w) =
      a (0, 1) * w := by
  have hdiff := (differentiableAt_bivarSeriesEval_zero hR₁ hR₂ hconv).self_of_nhds
  have hslice_chain : HasDerivAt (fun y : ℂ ↦ bivarSeriesEval a 0 y)
      (fderiv ℂ (fun z : (Fin r → ℂ) × ℂ ↦ bivarSeriesEval a z.1 z.2) (0, 0) (0, 1)) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℂ) (0 : Fin r → ℂ)).prodMk (hasDerivAt_id 0))
  have hconv0 : Summable fun k : ℕ ↦ ‖a (0, k) * (R₂ : ℂ) ^ k‖ := by
    have h0 := hconv 0 (R₂ : ℂ) (by simp [hR₁.le])
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₂])
    have hinj : Function.Injective (fun k : ℕ ↦ ((0 : Fin r → ℕ), k)) :=
      fun _ _ h ↦ (Prod.mk.inj h).2
    simpa only [Function.comp_def, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      mul_one] using h0.comp_injective hinj
  have h1 := hslice_chain.unique (by
    simpa only [bivarSeriesEval_zero_left] using hasDerivAt_tsum_pow_zero hR₂ hconv0)
  calc fderiv ℂ (fun z : (Fin r → ℂ) × ℂ ↦ bivarSeriesEval a z.1 z.2) (0, 0) (0, w)
      = fderiv ℂ (fun z : (Fin r → ℂ) × ℂ ↦ bivarSeriesEval a z.1 z.2) (0, 0) (w • (0, 1)) := by
        simp [Prod.smul_mk]
    _ = w • fderiv ℂ (fun z : (Fin r → ℂ) × ℂ ↦ bivarSeriesEval a z.1 z.2) (0, 0) (0, 1) :=
        ContinuousLinearMap.map_smul _ _ _
    _ = a (0, 1) * w := by rw [h1, smul_eq_mul, mul_comm]

/-- Operator-level formulation of `fderiv_bivarSeriesEval_zero_inr_apply`. -/
theorem fderiv_bivarSeriesEval_zero_inr {r : ℕ} {a : (Fin r → ℕ) × ℕ → ℂ} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hconv : ∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ R₁ → ‖y‖ ≤ R₂ →
      Summable fun p : (Fin r → ℕ) × ℕ ↦ ‖a p * (∏ i, x i ^ p.1 i) * y ^ p.2‖) :
    fderiv ℂ (fun z : (Fin r → ℂ) × ℂ ↦ bivarSeriesEval a z.1 z.2) (0, 0) ∘L
        ContinuousLinearMap.inr ℂ (Fin r → ℂ) ℂ = a (0, 1) • ContinuousLinearMap.id ℂ ℂ :=
  ContinuousLinearMap.ext fun w ↦ by
    simpa [ContinuousLinearMap.inr_apply, smul_eq_mul] using
      fderiv_bivarSeriesEval_zero_inr_apply hR₁ hR₂ hconv w

/-- When `a (0, 1) ≠ 0`, the partial derivative in the `y`-direction of `bivarSeriesEval a` at
`(0, 0)` is an invertible continuous linear map `ℂ →L[ℂ] ℂ`. -/
theorem isInvertible_fderiv_bivarSeriesEval_zero_inr {r : ℕ} {a : (Fin r → ℕ) × ℕ → ℂ}
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hconv : ∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ R₁ → ‖y‖ ≤ R₂ →
      Summable fun p : (Fin r → ℕ) × ℕ ↦ ‖a p * (∏ i, x i ^ p.1 i) * y ^ p.2‖)
    (ha01 : a (0, 1) ≠ 0) :
    (fderiv ℂ (fun z : (Fin r → ℂ) × ℂ ↦ bivarSeriesEval a z.1 z.2) (0, 0) ∘L
      ContinuousLinearMap.inr ℂ (Fin r → ℂ) ℂ).IsInvertible := by
  rw [fderiv_bivarSeriesEval_zero_inr hR₁ hR₂ hconv]; refine ⟨{
    toFun := fun w ↦ a (0, 1) * w, invFun := fun w ↦ (a (0, 1))⁻¹ * w
    map_add' := fun _ _ ↦ by ring
    map_smul' := fun c x ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring
    left_inv := fun w ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ ha01, one_mul]
    right_inv := fun w ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ ha01, one_mul]
    continuous_toFun := by fun_prop, continuous_invFun := by fun_prop },
    ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul]⟩

end BivarSeries

/-! ### Section 2: Finite Truncations, Torus Orthogonality, and Algebraicity Recursion -/

section TruncationHelpers

private def degLe (r N : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.range (N + 1)).filter fun τ ↦ ∑ i, τ i ≤ N

private lemma mem_degLe_iff {r N : ℕ} {τ : Fin r → ℕ} : τ ∈ degLe r N ↔ ∑ i, τ i ≤ N := by
  simp only [degLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h), h⟩⟩

private def pairsLe (r N : ℕ) : Finset ((Fin r → ℕ) × ℕ) :=
  (degLe r N ×ˢ Finset.range (N + 1)).filter fun p ↦ (∑ i, p.1 i) + p.2 ≤ N

private lemma mem_pairsLe_iff {r N : ℕ} {p : (Fin r → ℕ) × ℕ} :
    p ∈ pairsLe r N ↔ (∑ i, p.1 i) + p.2 ≤ N := by
  simp only [pairsLe, Finset.mem_filter, Finset.mem_product, mem_degLe_iff, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩

private def mpDeg {r : ℕ} (μ : Fin r →₀ ℕ) : ℕ := ∑ i, μ i

private lemma mpDeg_add {r : ℕ} (μ ν : Fin r →₀ ℕ) : mpDeg (μ + ν) = mpDeg μ + mpDeg ν := by
  simp [mpDeg, Finset.sum_add_distrib]

private lemma min_mpDeg_mul {r : ℕ} {R : Type*} [CommSemiring R]
    {p q : MvPolynomial (Fin r) R} {d₁ d₂ d : ℕ} (hd : d ≤ d₁ + d₂)
    (hp : ∀ μ ∈ p.support, d₁ ≤ mpDeg μ) (hq : ∀ ν ∈ q.support, d₂ ≤ mpDeg ν) :
    ∀ ξ ∈ (p * q).support, d ≤ mpDeg ξ := by classical
  intro ξ hξ; obtain ⟨μ, hμ, ν, hν, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hξ)
  rw [mpDeg_add]; exact hd.trans (Nat.add_le_add (hp μ hμ) (hq ν hν))

private lemma min_mpDeg_pow {r : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin r) R} {d : ℕ} (hp : ∀ μ ∈ p.support, d ≤ mpDeg μ) (k : ℕ) :
    ∀ ξ ∈ (p ^ k).support, k * d ≤ mpDeg ξ := by
  induction k with
  | zero =>
    intro ξ hξ; rw [pow_zero] at hξ; have h0 : ξ = 0 := by
      classical
      by_cases hnt : Nontrivial R
      · simpa using hξ
      · rw [not_nontrivial_iff_subsingleton] at hnt
        exact False.elim ((MvPolynomial.mem_support_iff.mp hξ) (Subsingleton.elim _ _))
    simp [h0, mpDeg]
  | succ k ih =>
    intro ξ hξ; rw [Nat.succ_mul]; rw [pow_succ] at hξ; exact min_mpDeg_mul le_rfl ih hp ξ hξ

private lemma min_mpDeg_sum {r : ℕ} {R ι : Type*} [CommSemiring R]
    {s : Finset ι} {f : ι → MvPolynomial (Fin r) R} {d : ℕ}
    (hf : ∀ i ∈ s, ∀ μ ∈ (f i).support, d ≤ mpDeg μ) :
    ∀ ξ ∈ (∑ i ∈ s, f i).support, d ≤ mpDeg ξ := by classical
  intro ξ hξ
  obtain ⟨i, hi, hξi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum (s := s) (f := f) hξ)
  exact hf i hi ξ hξi

private lemma coeff_eq_zero_of_lt_min_mpDeg {r : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin r) R} {N : ℕ} (hp : ∀ μ ∈ p.support, N < mpDeg μ)
    {μ₀ : Fin r →₀ ℕ} (hμ₀ : mpDeg μ₀ ≤ N) : p.coeff μ₀ = 0 :=
  MvPolynomial.notMem_support_iff.mp fun hmem ↦ absurd (hp μ₀ hmem) (not_lt.mpr hμ₀)

private lemma poly_coeff_eq_zero_of_scale_bound {c : ℕ → ℂ} {D N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖∑ d ∈ Finset.range (D + 1), c d * u ^ d‖ ≤ M * ‖u‖ ^ (N + 1)) :
    ∀ d, d ≤ D → d ≤ N → c d = 0 := by
  intro d hdD hdN; induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_contra hcd; have hcd_pos : 0 < ‖c d‖ := norm_pos_iff.mpr hcd
    let K : ℝ := M + ∑ j ∈ Finset.range (D + 1), ‖c j‖; let ε : ℝ := min 1 (‖c d‖ / (2 * (K + 1)))
    have hK : 0 ≤ K := add_nonneg hM (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hε_pos : 0 < ε := lt_min one_pos (div_pos hcd_pos (by positivity))
    have hε_le_one : ε ≤ 1 := min_le_left _ _; have hsum_bd := hb (ε : ℂ) (by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos] using hε_le_one)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos] at hsum_bd
    have hIco : ∑ j ∈ Finset.range (D + 1), c j * (ε : ℂ) ^ j = (ε : ℂ) ^ d *
        (c d + ∑ j ∈ Finset.Ico (d + 1) (D + 1), c j * (ε : ℂ) ^ (j - d)) := by
      have h1 : ∑ j ∈ Finset.range (D + 1), c j * (ε : ℂ) ^ j =
          ∑ j ∈ Finset.Ico d (D + 1), c j * (ε : ℂ) ^ j := by
        rw [Finset.range_eq_Ico]; refine (Finset.sum_subset (Finset.Ico_subset_Ico_left
          (Nat.zero_le d)) fun j hj hnot ↦ ?_).symm
        rw [Finset.mem_Ico] at hj hnot; rw [ih j (by omega) (by omega) (by omega), zero_mul]
      rw [h1, Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hdD), mul_add, Finset.mul_sum]
      refine congr_arg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [mul_left_comm, ← pow_add,
        Nat.add_sub_of_le (Nat.le_of_succ_le (Finset.mem_Ico.mp hj).1)]
    rw [hIco, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos,
      show M * ε ^ (N + 1) = ε ^ d * (M * ε ^ (N + 1 - d)) by
        rw [← mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega)]] at hsum_bd
    have hdiv := le_of_mul_le_mul_left hsum_bd (pow_pos hε_pos d)
    have htail : ‖∑ j ∈ Finset.Ico (d + 1) (D + 1), c j * (ε : ℂ) ^ (j - d)‖ ≤
        ε * ∑ j ∈ Finset.range (D + 1), ‖c j‖ := by
      calc ‖∑ j ∈ Finset.Ico (d + 1) (D + 1), c j * (ε : ℂ) ^ (j - d)‖
          ≤ ∑ j ∈ Finset.Ico (d + 1) (D + 1), ‖c j‖ * ε ^ (j - d) := (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos])
        _ ≤ ∑ j ∈ Finset.Ico (d + 1) (D + 1), ‖c j‖ * ε := Finset.sum_le_sum fun j hj ↦ by
            have h1 := (Finset.mem_Ico.mp hj).1; gcongr
            exact pow_le_of_le_one hε_pos.le hε_le_one (by omega)
        _ ≤ ∑ j ∈ Finset.range (D + 1), ‖c j‖ * ε := by
            rw [Finset.range_eq_Ico]; exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_left (Nat.zero_le _)) fun _ _ _ ↦ by positivity
        _ = ε * ∑ j ∈ Finset.range (D + 1), ‖c j‖ := by rw [← Finset.sum_mul, mul_comm]
    have hcd_le : ‖c d‖ ≤ ‖c d + ∑ j ∈ Finset.Ico (d + 1) (D + 1), c j * (ε : ℂ) ^ (j - d)‖ +
        ‖∑ j ∈ Finset.Ico (d + 1) (D + 1), c j * (ε : ℂ) ^ (j - d)‖ := by
      simpa using norm_sub_le (c d + ∑ j ∈ Finset.Ico (d + 1) (D + 1), c j * (ε : ℂ) ^ (j - d))
        (∑ j ∈ Finset.Ico (d + 1) (D + 1), c j * (ε : ℂ) ^ (j - d))
    have hhead : M * ε ^ (N + 1 - d) ≤ M * ε := by
      gcongr; exact pow_le_of_le_one hε_pos.le hε_le_one (by omega)
    have hbound : ε * (K + 1) ≤ ‖c d‖ / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
    have hfinal : ‖c d‖ ≤ ε * K := by dsimp [K]; linarith
    have hK_le : ε * K ≤ ε * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le; linarith

private lemma finsupp_prod_pow {r : ℕ} (β : Fin r → ℕ) (v : Fin r → ℂ) :
    (Finsupp.equivFunOnFinite.symm β).prod (fun i e ↦ v i ^ e) = ∏ i, v i ^ β i := by
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]; rfl

private lemma prod_smul_norm_le {r : ℕ} (u : ℂ) {z : Fin r → ℂ} {R : ℝ}
    (hz : ∀ i, ‖z i‖ ≤ R) (τ : Fin r → ℕ) :
    ∏ i, ‖(u • z) i‖ ^ τ i ≤ ‖u‖ ^ (∑ i, τ i) * R ^ (∑ i, τ i) := by
  rw [← mul_pow, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  gcongr; rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)

private lemma mvPoly_coeff_eq_zero_of_eval_scale_bound {r : ℕ}
    (Q : MvPolynomial (Fin r) ℂ) {t : ℝ} (ht : 0 < t) {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ (z : Fin r → ℂ) (u : ℂ), z ∈ Metric.closedBall 0 t → ‖u‖ ≤ 1 →
      ‖MvPolynomial.eval (u • z) Q‖ ≤ M * ‖u‖ ^ (N + 1)) :
    ∀ τ : Fin r → ℕ, ∑ i, τ i ≤ N → Q.coeff (Finsupp.equivFunOnFinite.symm τ) = 0 := by classical
  let D : ℕ := Q.support.sup (mpDeg (r := r))
  have hdeg_eval (z : Fin r → ℂ) (hz : z ∈ Metric.closedBall 0 t) : ∀ d ≤ D, d ≤ N →
      ∑ μ ∈ Q.support.filter (fun μ ↦ mpDeg μ = d), Q.coeff μ * ∏ i : Fin r, z i ^ μ i = 0 := by
    let c : ℕ → ℂ := fun d ↦
      ∑ μ ∈ Q.support.filter (fun μ ↦ mpDeg μ = d), Q.coeff μ * ∏ i : Fin r, z i ^ μ i
    refine poly_coeff_eq_zero_of_scale_bound hM fun u hu ↦ ?_
    have heq : MvPolynomial.eval (u • z) Q = ∑ d ∈ Finset.range (D + 1), c d * u ^ d := by
      rw [MvPolynomial.eval_eq']
      have hterm (μ : Fin r →₀ ℕ) : Q.coeff μ * ∏ i : Fin r, (u • z) i ^ μ i =
          (Q.coeff μ * ∏ i : Fin r, z i ^ μ i) * u ^ mpDeg μ := by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum]; dsimp [mpDeg]; ring
      simp_rw [hterm]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (D + 1)) (g := mpDeg (r := r))
        (fun μ hμ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := mpDeg) hμ)))]
      refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun μ hμ ↦ by rw [(Finset.mem_filter.mp hμ).2]
    rw [← heq]; exact hb z u hz hu
  intro τ hτ
  by_cases hmem : Finsupp.equivFunOnFinite.symm τ ∈ Q.support
  · let d : ℕ := ∑ i, τ i
    have hvanish (θ : Fin r → ℝ) : ∑ μ ∈ Q.support.filter (fun μ ↦ mpDeg μ = d),
        Q.coeff μ * ∏ i : Fin r, torusMap 0 (fun _ ↦ t) θ i ^ μ i = 0 := by
      refine hdeg_eval (torusMap 0 (fun _ ↦ t) θ) ?_ d (Finset.le_sup (f := mpDeg) hmem) hτ
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg ht.le]
      exact fun i ↦ by simpa [sub_zero] using (TauCeti.norm_torusMap_apply_sub_center
        (c := (0 : Fin r → ℂ)) (R := fun _ : Fin r ↦ t) θ i ht.le).le
    have hint_zero : (∯ z in T(0, fun _ ↦ t), (∏ i : Fin r, z i ^ (τ i + 1))⁻¹ *
        ∑ μ ∈ Q.support.filter (fun μ ↦ mpDeg μ = d), Q.coeff μ * ∏ i : Fin r, z i ^ μ i) = 0 := by
      rw [torusIntegral]; simp [hvanish]
    have hint_term (μ : Fin r →₀ ℕ) : TorusIntegrable (fun z : Fin r → ℂ ↦
        (∏ i : Fin r, z i ^ (τ i + 1))⁻¹ * (Q.coeff μ * ∏ i : Fin r, z i ^ μ i)) 0 (fun _ ↦ t) := by
      refine Continuous.integrableOn_Icc (Continuous.mul (Continuous.inv₀ (by fun_prop)
        fun θ hprod ↦ ?_) (Continuous.mul continuous_const (by fun_prop)))
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod; have h1 := congrArg norm hi
      rw [norm_pow, norm_zero, show ‖torusMap 0 (fun _ ↦ t) θ i‖ = t by
        simpa [sub_zero] using TauCeti.norm_torusMap_apply_sub_center
          (c := (0 : Fin r → ℂ)) (R := fun _ : Fin r ↦ t) θ i ht.le] at h1
      exact pow_ne_zero _ ht.ne' h1
    have hsplit_int : (∯ z in T(0, fun _ ↦ t), (∏ i : Fin r, z i ^ (τ i + 1))⁻¹ *
          ∑ μ ∈ Q.support.filter (fun μ ↦ mpDeg μ = d), Q.coeff μ * ∏ i : Fin r, z i ^ μ i) =
        ∑ μ ∈ Q.support.filter (fun μ ↦ mpDeg μ = d),
          Q.coeff μ * (∯ z in T(0, fun _ ↦ t), ∏ i : Fin r, z i ^ μ i / z i ^ (τ i + 1)) := by
      simp_rw [Finset.mul_sum]; rw [TauCeti.torusIntegral_finsetSum _ fun μ _ ↦ hint_term μ]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [show (fun z : Fin r → ℂ ↦ (∏ i : Fin r, z i ^ (τ i + 1))⁻¹ * (Q.coeff μ *
          ∏ i : Fin r, z i ^ μ i)) = fun z : Fin r → ℂ ↦
          (∏ i : Fin r, z i ^ μ i / z i ^ (τ i + 1)) • Q.coeff μ by
        ext z; simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
          smul_eq_mul]; ring, TauCeti.torusIntegral_smul_const, smul_eq_mul, mul_comm]
    rw [hsplit_int] at hint_zero; let fs := Q.support.filter (fun μ ↦ mpDeg μ = d)
    let fn : (Fin r →₀ ℕ) → ℂ := fun μ ↦
      Q.coeff μ * if (μ : Fin r → ℕ) = τ then (2 * π * I : ℂ) ^ r else 0
    change (∑ μ ∈ fs, Q.coeff μ *
        (∯ z in T(0, fun _ ↦ t), ∏ i : Fin r, z i ^ μ i / z i ^ (τ i + 1))) = 0 at hint_zero
    rw [Finset.sum_congr rfl fun μ _ ↦ congrArg (Q.coeff μ * ·)
      (TauCeti.torusIntegral_prod_pow_div_pow τ (fun i ↦ μ i) (fun _ ↦ ht))] at hint_zero
    have heq_sum : ∑ μ ∈ fs, fn μ =
        Q.coeff (Finsupp.equivFunOnFinite.symm τ) * (2 * π * I : ℂ) ^ r := by
      rw [← Finset.add_sum_erase fs fn (Finset.mem_filter.mpr ⟨hmem, rfl⟩)]
      have hhead : fn (Finsupp.equivFunOnFinite.symm τ) =
          Q.coeff (Finsupp.equivFunOnFinite.symm τ) * (2 * π * I : ℂ) ^ r := by simp [fn]
      have htail : ∑ μ ∈ fs.erase (Finsupp.equivFunOnFinite.symm τ), fn μ = 0 :=
        Finset.sum_eq_zero fun μ hμ ↦ by
          have hne : (μ : Fin r → ℕ) ≠ τ := fun heq ↦
            (Finset.mem_erase.mp hμ).1 (Finsupp.ext fun i ↦ congrFun heq i)
          simp [fn, hne]
      rw [hhead, htail, add_zero]
    change ∑ μ ∈ fs, fn μ = 0 at hint_zero; rw [heq_sum, mul_eq_zero] at hint_zero
    exact hint_zero.resolve_right (pow_ne_zero r two_pi_I_ne_zero)
  · exact MvPolynomial.notMem_support_iff.mp hmem

private lemma implicit_coeff_isAlgebraic {r : ℕ} {a : (Fin r → ℕ) × ℕ → ℂ}
    {A : (Fin r → ℕ) → ℂ} (hA0 : A 0 = 0) (ha01 : a (0, 1) ≠ 0)
    (halg : ∀ p : (Fin r → ℕ) × ℕ, IsAlgebraic ℚ (a p))
    (hrec : ∀ N : ℕ, 1 ≤ N →
      let P_N : MvPolynomial (Fin r) ℂ := ∑ β ∈ (degLe r N).erase 0,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (A β)
      let Q_N : MvPolynomial (Fin r) ℂ := ∑ p ∈ pairsLe r N,
        MvPolynomial.C (a p) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.1) 1 *
          P_N ^ p.2
      ∀ τ : Fin r → ℕ, ∑ i, τ i ≤ N → Q_N.coeff (Finsupp.equivFunOnFinite.symm τ) = 0) :
    ∀ τ : Fin r → ℕ, IsAlgebraic ℚ (A τ) := by classical
  let S := Subalgebra.algebraicClosure ℚ ℂ
  have hN : ∀ N : ℕ, ∀ τ : Fin r → ℕ, ∑ i, τ i = N → IsAlgebraic ℚ (A τ) := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro τ hτN; by_cases hτ0 : τ = 0
      · rw [hτ0, hA0]; exact isAlgebraic_zero
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hτ0; have hi₀' : τ i₀ ≠ 0 := hi₀
        have hN1 : 1 ≤ N := hτN ▸ (Nat.pos_of_ne_zero hi₀').trans_le
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
        let P_N : MvPolynomial (Fin r) ℂ := ∑ β ∈ (degLe r N).erase 0,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (A β)
        let P_prev : MvPolynomial (Fin r) ℂ := ∑ β ∈ (degLe r (N - 1)).erase 0,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (A β)
        let Q_N : MvPolynomial (Fin r) ℂ := ∑ p ∈ pairsLe r N,
          MvPolynomial.C (a p) *
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.1) 1 * P_N ^ p.2
        have hQ0 : Q_N.coeff (Finsupp.equivFunOnFinite.symm τ) = 0 := hrec N hN1 τ hτN.le
        have hdeg_pos (M : ℕ) : ∀ μ ∈ (∑ β ∈ (degLe r M).erase 0,
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (A β)).support,
            1 ≤ mpDeg μ := min_mpDeg_sum (R := ℂ) (d := 1) fun β hβ μ hμ ↦ by
          obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
          obtain ⟨i, hi⟩ := Function.ne_iff.mp (Finset.mem_erase.mp hβ).1; have hi0 : β i ≠ 0 := hi
          exact (Nat.pos_of_ne_zero hi0).trans_le
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        have hsub_eq : P_N - P_prev = ∑ β ∈ (degLe r N).erase 0 \ (degLe r (N - 1)).erase 0,
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (A β) := by
          dsimp only [P_N, P_prev]; rw [sub_eq_iff_eq_add]
          exact (Finset.sum_sdiff (f := fun β ↦ MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm β) (A β)) fun β hβ ↦ by
              rw [Finset.mem_erase, mem_degLe_iff] at hβ ⊢
              exact ⟨hβ.1, hβ.2.trans (Nat.sub_le N 1)⟩).symm
        have hdeg_diff : ∀ μ ∈ (P_N - P_prev).support, N ≤ mpDeg μ := by
          rw [hsub_eq]; refine min_mpDeg_sum (R := ℂ) (d := N) fun β hβ μ hμ ↦ ?_
          rw [Finset.mem_sdiff, Finset.mem_erase, mem_degLe_iff, Finset.mem_erase,
            mem_degLe_iff] at hβ
          obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
          change N ≤ ∑ i, β i; rcases hβ with ⟨⟨hβ0, _⟩, hnot⟩
          have hlt : ¬ (∑ i, β i ≤ N - 1) := fun h ↦ hnot ⟨hβ0, h⟩; omega
        have hterm_eq : ∀ p ∈ (pairsLe r N).erase (0, 1),
            (MvPolynomial.C (a p) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.1) 1 *
                P_N ^ p.2).coeff (Finsupp.equivFunOnFinite.symm τ) =
              (MvPolynomial.C (a p) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.1) 1 *
                P_prev ^ p.2).coeff (Finsupp.equivFunOnFinite.symm τ) := by
          rintro ⟨α, k⟩ hp; have hpne : (α, k) ≠ (0, 1) := (Finset.mem_erase.mp hp).1
          rcases k with _ | _ | k
          · simp
          · obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hpne (Prod.ext h rfl))
            have hi0 : α i ≠ 0 := hi; have hα1 : 1 ≤ ∑ j, α j := (Nat.pos_of_ne_zero hi0).trans_le
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
            rw [pow_one, pow_one, ← sub_eq_zero, ← MvPolynomial.coeff_sub, ← mul_sub, mul_assoc]
            refine coeff_eq_zero_of_lt_min_mpDeg ?_ (by change ∑ i, τ i ≤ N; exact hτN.le)
            refine min_mpDeg_mul (d := N + 1) (d₁ := 0) (d₂ := N + 1) (Nat.le_add_left _ 0)
              (fun _ _ ↦ Nat.zero_le _) (min_mpDeg_mul (d := N + 1) (d₁ := 1) (d₂ := N)
                (Nat.add_comm 1 N ▸ le_rfl) (fun μ hμ ↦ by
                  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
                  exact hα1) hdeg_diff)
          · rw [← sub_eq_zero, ← MvPolynomial.coeff_sub, ← mul_sub, mul_assoc]
            refine coeff_eq_zero_of_lt_min_mpDeg ?_ (by change ∑ i, τ i ≤ N; exact hτN.le)
            refine min_mpDeg_mul (d := N + 1) (d₁ := 0) (d₂ := N + 1) (Nat.le_add_left _ 0)
              (fun _ _ ↦ Nat.zero_le _) (min_mpDeg_mul (d := N + 1) (d₁ := 0) (d₂ := N + 1)
                (Nat.le_add_left _ 0) (fun _ _ ↦ Nat.zero_le _) ?_)
            rw [(geom_sum₂_mul P_N P_prev (k + 2)).symm]
            refine min_mpDeg_mul (d := N + 1) (d₁ := 1) (d₂ := N) (Nat.add_comm 1 N ▸ le_rfl)
              (min_mpDeg_sum (R := ℂ) (d := 1) fun j hj μ hμ ↦ ?_) hdeg_diff
            have hj_le : j < k + 2 := Finset.mem_range.mp hj
            have hsum1 : 1 ≤ j * 1 + (k + 2 - 1 - j) * 1 := by
              rw [mul_one, mul_one, show j + (k + 2 - 1 - j) = k + 1 by omega]
              exact Nat.le_add_left 1 k
            exact min_mpDeg_mul (d := 1) hsum1 (min_mpDeg_pow (hdeg_pos N) j)
              (min_mpDeg_pow (hdeg_pos (N - 1)) (k + 2 - 1 - j)) μ hμ
        have h01_mem : ((0 : Fin r → ℕ), 1) ∈ pairsLe r N := by
          rw [mem_pairsLe_iff]; simpa using hN1
        have hsplit : Q_N = MvPolynomial.C (a (0, 1)) * P_N +
            ∑ p ∈ (pairsLe r N).erase (0, 1), MvPolynomial.C (a p) *
              MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.1) 1 * P_N ^ p.2 := by
          dsimp [Q_N]; rw [← Finset.add_sum_erase _ _ h01_mem,
            show Finsupp.equivFunOnFinite.symm (0, 1).1 = (0 : Fin r →₀ ℕ) from
              Finsupp.ext fun _ ↦ rfl, ← MvPolynomial.one_def, mul_one, pow_one]
        rw [hsplit, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum] at hQ0
        have hhead : (MvPolynomial.C (a (0, 1)) * P_N).coeff (Finsupp.equivFunOnFinite.symm τ) =
            a (0, 1) * A τ := by
          rw [MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum,
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hτ0, mem_degLe_iff.mpr hτN.le⟩),
            MvPolynomial.coeff_monomial, ite_eq_left rfl, Finset.sum_eq_zero fun β hβ ↦ by
              rw [MvPolynomial.coeff_monomial, ite_eq_right fun heq ↦
                (Finset.mem_erase.mp hβ).1 (Finsupp.equivFunOnFinite.symm.injective heq)], add_zero]
        rw [hhead, Finset.sum_congr rfl hterm_eq] at hQ0
        have haτ : A τ = (a (0, 1))⁻¹ * (-∑ p ∈ (pairsLe r N).erase (0, 1),
            (MvPolynomial.C (a p) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.1) 1 *
              P_prev ^ p.2).coeff (Finsupp.equivFunOnFinite.symm τ)) := by
          rw [← eq_neg_of_add_eq_zero_left hQ0, ← mul_assoc, inv_mul_cancel₀ ha01, one_mul]
        let P_prevS : MvPolynomial (Fin r) S := ((degLe r (N - 1)).erase 0).attach.sum fun ⟨β, hβ⟩ ↦
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) ⟨A β,
            (Subalgebra.mem_algebraicClosure ℚ ℂ).mpr (ih (∑ i, β i)
              (by have h := mem_degLe_iff.mp (Finset.mem_erase.mp hβ).2; omega) β rfl)⟩
        have hP_prev_alg : MvPolynomial.map S.subtype P_prevS = P_prev := by
          simp only [P_prevS, P_prev, map_sum, MvPolynomial.map_monomial]
          exact Finset.sum_attach _ fun β ↦ MvPolynomial.monomial _ (A β)
        let restS : MvPolynomial (Fin r) S := ∑ p ∈ (pairsLe r N).erase (0, 1),
          MvPolynomial.C ⟨a p, (Subalgebra.mem_algebraicClosure ℚ ℂ).mpr (halg p)⟩ *
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.1) 1 * P_prevS ^ p.2
        have hmap : MvPolynomial.map S.subtype restS = ∑ p ∈ (pairsLe r N).erase (0, 1),
            MvPolynomial.C (a p) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.1) 1 *
              P_prev ^ p.2 := by simp only [restS, map_sum, map_mul, map_pow, MvPolynomial.map_C,
            MvPolynomial.map_monomial, map_one, hP_prev_alg]; rfl
        have hrest_eq : ∑ p ∈ (pairsLe r N).erase (0, 1),
            (MvPolynomial.C (a p) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.1) 1 *
              P_prev ^ p.2).coeff (Finsupp.equivFunOnFinite.symm τ) =
            (restS.coeff (Finsupp.equivFunOnFinite.symm τ) : ℂ) := by
          rw [← MvPolynomial.coeff_sum, ← hmap, MvPolynomial.coeff_map]; rfl
        rw [haτ, hrest_eq]; exact ((halg (0, 1)).inv).mul (restS.coeff _).2.neg
  exact fun τ ↦ hN (∑ i, τ i) τ rfl

private lemma tsum_compl_scale_bound {α : Type*} (s : Finset α) {f : α → ℂ} {g : α → ℝ}
    {u : ℂ} {N : ℕ} (hg : Summable g) (hg0 : ∀ a, 0 ≤ g a)
    (hf : Summable fun a ↦ ‖f a‖) (hbd : ∀ a ∉ s, ‖f a‖ ≤ ‖u‖ ^ (N + 1) * g a) :
    ‖∑' a : {a : α // a ∉ s}, f a.1‖ ≤ ‖u‖ ^ (N + 1) * ∑' a, g a := by
  have hsub_f := hf.subtype (fun a ↦ a ∉ s); have hsub_g := hg.subtype (fun a ↦ a ∉ s)
  calc ‖∑' a : {a : α // a ∉ s}, f a.1‖ ≤ ∑' a : {a : α // a ∉ s}, ‖f a.1‖ :=
        norm_tsum_le_tsum_norm hsub_f
    _ ≤ ∑' a : {a : α // a ∉ s}, ‖u‖ ^ (N + 1) * g a.1 :=
        hsub_f.tsum_le_tsum (fun a ↦ hbd a.1 a.2) (hsub_g.mul_left _)
    _ = ‖u‖ ^ (N + 1) * ∑' a : {a : α // a ∉ s}, g a.1 := tsum_mul_left
    _ ≤ ‖u‖ ^ (N + 1) * ∑' a, g a := by
        gcongr; exact hsub_g.tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
          (fun _ _ ↦ hg0 _) (fun _ ↦ le_rfl) hg

private lemma implicit_poly_trunc_coeff_zero {r : ℕ} {a : (Fin r → ℕ) × ℕ → ℂ}
    {R₁ R₂ s : ℝ} (hs : 0 < s) (hR₂ : 0 < R₂) (hrs : (r : ℝ) * (2 * s) ≤ R₁)
    (hconv : ∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ R₁ → ‖y‖ ≤ R₂ →
      Summable fun p : (Fin r → ℕ) × ℕ ↦ ‖a p * (∏ i, x i ^ p.1 i) * y ^ p.2‖)
    {φ : (Fin r → ℂ) → ℂ} {A : (Fin r → ℕ) → ℂ}
    (hA0 : A 0 = 0) (hA_cauchy : ∀ τ : Fin r → ℕ, ‖A τ‖ ≤ (2 * s)⁻¹ ^ (∑ i, τ i))
    (hA_hasSum : ∀ x : Fin r → ℂ, (∀ i, ‖x i‖ < 2 * s) →
      HasSum (fun τ : Fin r → ℕ ↦ A τ * ∏ i, x i ^ τ i) (φ x))
    (hG_zero : ∀ x : Fin r → ℂ, (∀ i, ‖x i‖ ≤ s) → bivarSeriesEval a x (φ x) = 0) :
    ∀ N : ℕ, 1 ≤ N →
      let P_N : MvPolynomial (Fin r) ℂ := ∑ β ∈ (degLe r N).erase 0,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (A β)
      let Q_N : MvPolynomial (Fin r) ℂ := ∑ p ∈ pairsLe r N,
        MvPolynomial.C (a p) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.1) 1 *
          P_N ^ p.2
      ∀ τ : Fin r → ℕ, ∑ i, τ i ≤ N → Q_N.coeff (Finsupp.equivFunOnFinite.symm τ) = 0 := by
  let C₀ : ℝ := ∑' τ : Fin r → ℕ, ‖A τ‖ * s ^ (∑ i, τ i)
  have hC₀_sum : Summable fun τ : Fin r → ℕ ↦ ‖A τ‖ * s ^ (∑ i, τ i) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun τ ↦ by
      calc ‖A τ‖ * s ^ (∑ i, τ i) ≤ (2 * s)⁻¹ ^ (∑ i, τ i) * s ^ (∑ i, τ i) := by
            gcongr; exact hA_cauchy τ
        _ = ∏ _i : Fin r, (1 / 2 : ℝ) ^ τ _i := by
            rw [← mul_pow, mul_comm, ← div_eq_mul_inv, Finset.prod_pow_eq_pow_sum]
            congr 1; field_simp)
      (TauCeti.hasSum_prod_geometric_of_norm_lt_one (r := fun _ : Fin r ↦ (1 / 2 : ℝ))
        (fun _ ↦ by norm_num)).summable
  have hC₀_nn : 0 ≤ C₀ := tsum_nonneg fun _ ↦ by positivity
  let t : ℝ := min s (s * R₂ / (C₀ + 1))
  have ht_pos : 0 < t := lt_min hs (by positivity); have ht_le_s : t ≤ s := min_le_left _ _
  have hC₀_t : (t / s) * C₀ ≤ R₂ := by
    calc (t / s) * C₀ ≤ ((s * R₂ / (C₀ + 1)) / s) * C₀ := by gcongr; exact min_le_right _ _
      _ = R₂ * (C₀ / (C₀ + 1)) := by field_simp
      _ ≤ R₂ * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) hR₂.le
      _ = R₂ := mul_one R₂
  have hrt_le_R₁ : (r : ℝ) * t ≤ R₁ :=
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans hrs
  let B₁ : ℝ := ∑' p : (Fin r → ℕ) × ℕ, ‖a p * (∏ i, (t : ℂ) ^ p.1 i) * (R₂ : ℂ) ^ p.2‖
  have hB₁_sum : Summable fun p : (Fin r → ℕ) × ℕ ↦
      ‖a p * (∏ i, (t : ℂ) ^ p.1 i) * (R₂ : ℂ) ^ p.2‖ :=
    hconv (fun _ ↦ (t : ℂ)) (R₂ : ℂ)
      (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos] using hrt_le_R₁)
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₂])
  intro N _; let P_N : MvPolynomial (Fin r) ℂ := ∑ β ∈ (degLe r N).erase 0,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (A β)
  let Q_N : MvPolynomial (Fin r) ℂ := ∑ p ∈ pairsLe r N,
    MvPolynomial.C (a p) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.1) 1 * P_N ^ p.2
  let M_N : ℝ := B₁ + ∑ p ∈ pairsLe r N,
    ‖a p‖ * t ^ (∑ i, p.1 i) * (p.2 : ℝ) * (max C₀ R₂) ^ (p.2 - 1) * C₀
  have hM_N : 0 ≤ M_N :=
    add_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine mvPoly_coeff_eq_zero_of_eval_scale_bound Q_N ht_pos hM_N fun z u hz hu ↦ ?_
  have hzi (i : Fin r) : ‖z i‖ ≤ t :=
    (norm_le_pi_norm z i).trans (by rw [Metric.mem_closedBall, dist_zero_right] at hz; exact hz)
  have huz_coord (i : Fin r) : ‖(u • z) i‖ ≤ t := by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul hu (hzi i) (norm_nonneg _) zero_le_one).trans_eq (one_mul t)
  have huz_hasSum := hA_hasSum (u • z) fun i ↦ by linarith [huz_coord i]
  have huz_summable : Summable fun τ : Fin r → ℕ ↦ ‖A τ * ∏ i, (u • z) i ^ τ i‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun τ ↦ by
      rw [norm_mul, norm_prod, ← Finset.prod_pow_eq_pow_sum]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((huz_coord i).trans ht_le_s) _)
        (norm_nonneg _)) hC₀_sum
  have hφ_scale : ‖φ (u • z)‖ ≤ ‖u‖ * R₂ := by
    rw [← huz_hasSum.tsum_eq]; have hterm_bd (τ : Fin r → ℕ) :
        ‖A τ * ∏ i, (u • z) i ^ τ i‖ ≤ (‖u‖ * (t / s)) * (‖A τ‖ * s ^ (∑ i, τ i)) := by
      by_cases hτ0 : τ = 0
      · rw [hτ0, hA0, zero_mul, norm_zero]; positivity
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hτ0; have hi0' : τ i₀ ≠ 0 := hi₀
        have hdeg1 : ∑ i, τ i ≠ 0 := Nat.ne_of_gt ((Nat.pos_of_ne_zero hi0').trans_le
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)))
        calc ‖A τ * ∏ i, (u • z) i ^ τ i‖ = ‖A τ‖ * ∏ i, ‖(u • z) i‖ ^ τ i := by
              simp only [norm_mul, norm_prod, norm_pow]
          _ ≤ ‖A τ‖ * (‖u‖ ^ (∑ i, τ i) * t ^ (∑ i, τ i)) :=
              mul_le_mul_of_nonneg_left (prod_smul_norm_le u hzi τ) (norm_nonneg _)
          _ = ‖A τ‖ * ‖u‖ ^ (∑ i, τ i) * ((t / s) ^ (∑ i, τ i) * s ^ (∑ i, τ i)) := by
              rw [show t ^ (∑ i, τ i) = (t / s) ^ (∑ i, τ i) * s ^ (∑ i, τ i) by
                rw [← mul_pow, div_mul_cancel₀ t hs.ne'], ← mul_assoc]
          _ ≤ ‖A τ‖ * ‖u‖ * ((t / s) * s ^ (∑ i, τ i)) := by
              gcongr
              · exact pow_le_of_le_one (norm_nonneg _) hu hdeg1
              · exact pow_le_of_le_one (div_nonneg ht_pos.le hs.le) ((div_le_one hs).mpr ht_le_s)
                  hdeg1
          _ = (‖u‖ * (t / s)) * (‖A τ‖ * s ^ (∑ i, τ i)) := by ring
    exact (norm_tsum_le_tsum_norm huz_summable).trans ((huz_summable.tsum_le_tsum hterm_bd
      (hC₀_sum.mul_left _)).trans (by rw [tsum_mul_left, mul_assoc]; gcongr))
  have hφ_le_R₂ : ‖φ (u • z)‖ ≤ R₂ :=
    hφ_scale.trans (by simpa using mul_le_mul_of_nonneg_right hu hR₂.le)
  have hP_eval : MvPolynomial.eval (u • z) P_N = ∑ τ ∈ degLe r N, A τ * ∏ i, (u • z) i ^ τ i := by
    simp only [P_N, map_sum, MvPolynomial.eval_monomial]
    rw [← Finset.add_sum_erase _ _ (mem_degLe_iff.mpr
      (show ∑ i, (0 : Fin r → ℕ) i ≤ N by simp)),
      show A 0 * ∏ i : Fin r, (u • z) i ^ (0 : Fin r → ℕ) i = 0 by rw [hA0, zero_mul], zero_add]
    exact Finset.sum_congr rfl fun β _ ↦ congrArg (A β * ·) (finsupp_prod_pow β (u • z))
  have hP_norm : ‖MvPolynomial.eval (u • z) P_N‖ ≤ C₀ := by
    rw [hP_eval]; refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun τ _ ↦ ?_).trans
      (hC₀_sum.sum_le_tsum (degLe r N) fun _ _ ↦ by positivity))
    rw [norm_mul, norm_prod, ← Finset.prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((huz_coord i).trans ht_le_s) _)
      (norm_nonneg _)
  have hφ_sub_P : ‖φ (u • z) - MvPolynomial.eval (u • z) P_N‖ ≤ ‖u‖ ^ (N + 1) * C₀ := by
    rw [hP_eval, ← huz_hasSum.tsum_eq, show (∑' τ : Fin r → ℕ, A τ * ∏ i, (u • z) i ^ τ i) -
        ∑ τ ∈ degLe r N, A τ * ∏ i, (u • z) i ^ τ i =
      ∑' τ : {τ : Fin r → ℕ // τ ∉ degLe r N}, A τ.1 * ∏ i, (u • z) i ^ τ.1 i by
        rw [← huz_summable.of_norm.sum_add_tsum_subtype_compl (degLe r N), add_sub_cancel_left]]
    refine tsum_compl_scale_bound (degLe r N) hC₀_sum (fun _ ↦ by positivity) huz_summable
      fun τ hτ ↦ ?_
    have hdeg : N + 1 ≤ ∑ i, τ i := by rw [mem_degLe_iff] at hτ; omega
    calc ‖A τ * ∏ i, (u • z) i ^ τ i‖ = ‖A τ‖ * ∏ i, ‖(u • z) i‖ ^ τ i := by
          simp only [norm_mul, norm_prod, norm_pow]
      _ ≤ ‖A τ‖ * (‖u‖ ^ (∑ i, τ i) * s ^ (∑ i, τ i)) := mul_le_mul_of_nonneg_left
          (prod_smul_norm_le u (fun i ↦ (hzi i).trans ht_le_s) τ) (norm_nonneg _)
      _ = ‖u‖ ^ (∑ i, τ i) * (‖A τ‖ * s ^ (∑ i, τ i)) := by ring
      _ ≤ ‖u‖ ^ (N + 1) * (‖A τ‖ * s ^ (∑ i, τ i)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hu hdeg) (by positivity)
  have hconv_uz := hconv (u • z) (φ (u • z))
    ((Finset.sum_le_sum fun i _ ↦ huz_coord i).trans (by simpa using hrt_le_R₁)) hφ_le_R₂
  have hG_split := hconv_uz.of_norm.sum_add_tsum_subtype_compl (pairsLe r N)
  have hG0 := hG_zero (u • z) fun i ↦ (huz_coord i).trans ht_le_s
  dsimp only [bivarSeriesEval] at hG0; rw [hG0] at hG_split
  have hQ_eval : MvPolynomial.eval (u • z) Q_N =
      (∑ p ∈ pairsLe r N, a p * (∏ i, (u • z) i ^ p.1 i) *
        ((MvPolynomial.eval (u • z) P_N) ^ p.2 - (φ (u • z)) ^ p.2)) -
      ∑' p : {p : (Fin r → ℕ) × ℕ // p ∉ pairsLe r N},
        a p.1 * (∏ i, (u • z) i ^ p.1.1 i) * (φ (u • z)) ^ p.1.2 := by
    have hQ_sum : MvPolynomial.eval (u • z) Q_N = ∑ p ∈ pairsLe r N,
        a p * (∏ i, (u • z) i ^ p.1 i) * (MvPolynomial.eval (u • z) P_N) ^ p.2 := by
      simp only [Q_N, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_monomial, one_mul]
      exact Finset.sum_congr rfl fun p _ ↦
        congrArg (fun x ↦ a p * x * _) (finsupp_prod_pow p.1 (u • z))
    rw [show ∑ p ∈ pairsLe r N, a p * (∏ i, (u • z) i ^ p.1 i) *
          ((MvPolynomial.eval (u • z) P_N) ^ p.2 - (φ (u • z)) ^ p.2) =
        MvPolynomial.eval (u • z) Q_N -
          ∑ p ∈ pairsLe r N, a p * (∏ i, (u • z) i ^ p.1 i) * (φ (u • z)) ^ p.2 by
      simp only [hQ_sum, mul_sub, Finset.sum_sub_distrib], sub_sub, hG_split, sub_zero]
  rw [hQ_eval]; have hpiece1 : ‖∑ p ∈ pairsLe r N, a p * (∏ i, (u • z) i ^ p.1 i) *
        ((MvPolynomial.eval (u • z) P_N) ^ p.2 - (φ (u • z)) ^ p.2)‖ ≤
      (∑ p ∈ pairsLe r N, ‖a p‖ * t ^ (∑ i, p.1 i) * (p.2 : ℝ) * (max C₀ R₂) ^ (p.2 - 1) * C₀) *
        ‖u‖ ^ (N + 1) := by
    rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    have hpow_diff : ‖(MvPolynomial.eval (u • z) P_N) ^ p.2 - (φ (u • z)) ^ p.2‖ ≤
        (p.2 : ℝ) * (max C₀ R₂) ^ (p.2 - 1) * (‖u‖ ^ (N + 1) * C₀) := by
      rw [← geom_sum₂_mul]; refine (norm_mul_le _ _).trans (mul_le_mul ?_
        (by simpa only [norm_sub_rev] using hφ_sub_P) (norm_nonneg _) (by positivity))
      calc ‖∑ j ∈ Finset.range p.2,
              (MvPolynomial.eval (u • z) P_N) ^ j * (φ (u • z)) ^ (p.2 - 1 - j)‖
          ≤ ∑ j ∈ Finset.range p.2, (max C₀ R₂) ^ j * (max C₀ R₂) ^ (p.2 - 1 - j) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul, norm_pow, norm_pow]; exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
                  (hP_norm.trans (le_max_left _ _)) _)
                (pow_le_pow_left₀ (norm_nonneg _) (hφ_le_R₂.trans (le_max_right _ _)) _)
                (by positivity) (by positivity))
        _ = ∑ _j ∈ Finset.range p.2, (max C₀ R₂) ^ (p.2 - 1) := Finset.sum_congr rfl fun j hj ↦ by
            rw [← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))]
        _ = (p.2 : ℝ) * (max C₀ R₂) ^ (p.2 - 1) := by simp [nsmul_eq_mul]
    have hprod_t : ‖∏ i : Fin r, (u • z) i ^ p.1 i‖ ≤ t ^ (∑ i, p.1 i) := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun i _ ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (huz_coord i) _
    calc ‖a p * (∏ i, (u • z) i ^ p.1 i) *
            ((MvPolynomial.eval (u • z) P_N) ^ p.2 - (φ (u • z)) ^ p.2)‖
        = ‖a p‖ * ‖∏ i, (u • z) i ^ p.1 i‖ *
            ‖(MvPolynomial.eval (u • z) P_N) ^ p.2 - (φ (u • z)) ^ p.2‖ := by simp only [norm_mul]
      _ ≤ ‖a p‖ * t ^ (∑ i, p.1 i) *
            ((p.2 : ℝ) * (max C₀ R₂) ^ (p.2 - 1) * (‖u‖ ^ (N + 1) * C₀)) := by gcongr
      _ = ‖a p‖ * t ^ (∑ i, p.1 i) * (p.2 : ℝ) * (max C₀ R₂) ^ (p.2 - 1) * C₀ *
            ‖u‖ ^ (N + 1) := by ring
  have hpiece2 : ‖∑' p : {p : (Fin r → ℕ) × ℕ // p ∉ pairsLe r N},
        a p.1 * (∏ i, (u • z) i ^ p.1.1 i) * (φ (u • z)) ^ p.1.2‖ ≤ B₁ * ‖u‖ ^ (N + 1) := by
    rw [mul_comm]; refine tsum_compl_scale_bound (pairsLe r N) hB₁_sum
      (fun _ ↦ norm_nonneg _) hconv_uz fun p hp ↦ ?_
    have hdeg : N + 1 ≤ (∑ i, p.1 i) + p.2 := by rw [mem_pairsLe_iff] at hp; omega
    calc ‖a p * (∏ i, (u • z) i ^ p.1 i) * (φ (u • z)) ^ p.2‖
        = ‖a p‖ * (∏ i, ‖(u • z) i‖ ^ p.1 i) * ‖φ (u • z)‖ ^ p.2 := by
          simp only [norm_mul, norm_prod, norm_pow]
      _ ≤ ‖a p‖ * (‖u‖ ^ (∑ i, p.1 i) * t ^ (∑ i, p.1 i)) * (‖u‖ * R₂) ^ p.2 := by
          gcongr; exact prod_smul_norm_le u hzi p.1
      _ = ‖u‖ ^ ((∑ i, p.1 i) + p.2) * (‖a p‖ * t ^ (∑ i, p.1 i) * R₂ ^ p.2) := by
          rw [mul_pow, pow_add]; ring
      _ ≤ ‖u‖ ^ (N + 1) * (‖a p‖ * t ^ (∑ i, p.1 i) * R₂ ^ p.2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hu hdeg) (by positivity)
      _ = ‖u‖ ^ (N + 1) * ‖a p * (∏ i, (t : ℂ) ^ p.1 i) * (R₂ : ℂ) ^ p.2‖ := by
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos ht_pos, abs_of_pos hR₂, Finset.prod_pow_eq_pow_sum]
  exact (norm_sub_le _ _).trans ((add_le_add hpiece1 hpiece2).trans_eq (by dsimp [M_N]; ring))

end TruncationHelpers

/-! ### Section 3: Multivariate Analytic Implicit Power Series Theorems -/

section ImplicitTheorems

/-- **Unshifted multivariate analytic implicit function theorem.** Let
`F(x, y) = ∑' p, a p * (∏ i, x i ^ p.1 i) * y ^ p.2` converge absolutely on
`∑ i, ‖x i‖ ≤ R₁`, `‖y‖ ≤ R₂` (`R₁, R₂ > 0`) with `a (0, 0) = 0` and `a (0, 1) ≠ 0`. Then there
exist `r₀, r₁, δ, lam > 0` (`r₁ ≤ r₀ ≤ R₁`, `δ ≤ R₂`) and coefficients `A : (Fin r → ℕ) → ℂ`
with `A 0 = 0` such that:
* `∑' τ, A τ * ∏ i, x i ^ τ i` converges absolutely for `∑ i, ‖x i‖ ≤ r₀` with norm `≤ R₂` and
  solves `F(x, f x) = 0`;
* for `∑ i, ‖x i‖ ≤ r₁` and `‖y‖ ≤ δ`, `F(x, y) = 0 ↔ y = f x`;
* `‖A τ‖ ≤ lam ^ (∑ i, τ i)` for all `τ ≠ 0`;
* if every `a p` is algebraic over `ℚ`, then every `A τ` is algebraic over `ℚ`. -/
theorem exists_mvPowerSeries_implicit_zero {r : ℕ}
    {a : (Fin r → ℕ) × ℕ → ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hconv : ∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ R₁ → ‖y‖ ≤ R₂ →
      Summable fun p : (Fin r → ℕ) × ℕ ↦ ‖a p * (∏ i, x i ^ p.1 i) * y ^ p.2‖)
    (ha00 : a (0, 0) = 0) (ha01 : a (0, 1) ≠ 0) :
    ∃ (r₀ r₁ δ lam : ℝ) (A : (Fin r → ℕ) → ℂ),
      0 < r₀ ∧ r₀ ≤ R₁ ∧ 0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < δ ∧ δ ≤ R₂ ∧ 0 < lam ∧
      A 0 = 0 ∧
      (∀ x : Fin r → ℂ, (∑ i, ‖x i‖) ≤ r₀ →
        Summable fun τ : Fin r → ℕ ↦ ‖A τ * ∏ i, x i ^ τ i‖) ∧
      (∀ x : Fin r → ℂ, (∑ i, ‖x i‖) ≤ r₀ →
        ‖∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i‖ ≤ R₂ ∧
        ∑' p : (Fin r → ℕ) × ℕ,
          a p * (∏ i, x i ^ p.1 i) * (∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i) ^ p.2 = 0) ∧
      (∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ r₁ → ‖y‖ ≤ δ →
        ((∑' p : (Fin r → ℕ) × ℕ, a p * (∏ i, x i ^ p.1 i) * y ^ p.2 = 0) ↔
          y = ∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i)) ∧
      (∀ τ : Fin r → ℕ, τ ≠ 0 → ‖A τ‖ ≤ lam ^ (∑ i, τ i)) ∧
      ((∀ p : (Fin r → ℕ) × ℕ, IsAlgebraic ℚ (a p)) →
        ∀ τ : Fin r → ℕ, IsAlgebraic ℚ (A τ)) := by
  let G : (Fin r → ℂ) × ℂ → ℂ := fun z ↦ bivarSeriesEval a z.1 z.2
  have hG00 : bivarSeriesEval a 0 0 = 0 := by rw [bivarSeriesEval_zero_point, ha00]
  obtain ⟨ψ, hψan, hψ0, hψsol, hψiff⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt
      (differentiableAt_bivarSeriesEval_zero hR₁ hR₂ hconv)
      (isInvertible_fderiv_bivarSeriesEval_zero_inr hR₁ hR₂ hconv ha01)
  change ∀ᶠ p in 𝓝 ((0 : Fin r → ℂ), bivarSeriesEval a 0 0), AnalyticAt ℂ ψ p at hψan
  change ψ ((0 : Fin r → ℂ), bivarSeriesEval a 0 0) = 0 at hψ0
  change ∀ᶠ p in 𝓝 ((0 : Fin r → ℂ), bivarSeriesEval a 0 0), G (p.1, ψ p) = p.2 at hψsol
  change ∀ᶠ q in 𝓝 (((0 : Fin r → ℂ), (0 : ℂ)), bivarSeriesEval a 0 0),
    G q.1 = q.2 ↔ ψ (q.1.1, q.2) = q.1.2 at hψiff
  rw [hG00] at hψan hψ0 hψsol hψiff
  let φ : (Fin r → ℂ) → ℂ := fun x ↦ ψ (x, 0); have hφ0 : φ 0 = 0 := hψ0
  have hφ_nhds : ∀ᶠ x in 𝓝 (0 : Fin r → ℂ),
      AnalyticAt ℂ φ x ∧ G (x, φ x) = 0 ∧ ‖φ x‖ ≤ min (R₂ / 2) 1 := by
    have ht : Tendsto (fun x : Fin r → ℂ ↦ (x, (0 : ℂ))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hφc : ContinuousAt φ 0 := hψan.self_of_nhds.continuousAt.comp_of_eq
      (continuous_id.prodMk continuous_const).continuousAt rfl
    filter_upwards [ht.eventually hψan, ht.eventually hψsol, hφc.tendsto (Metric.closedBall_mem_nhds
      (φ 0) (lt_min (half_pos hR₂) one_pos))] with x hx1 hx2 hx3
    exact ⟨hx1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl, hx2,
      by simpa [hφ0, dist_zero_right] using hx3⟩
  obtain ⟨ρ₁, hρ₁, hφ_ball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hφ_nhds
  obtain ⟨ρ₂, hρ₂, hiff_ball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hψiff
  let s : ℝ := min (ρ₁ / 2) (R₁ / (4 * ((r : ℝ) + 1)))
  have hs_pos : 0 < s := lt_min (half_pos hρ₁) (by positivity)
  have h2s_le_ρ₁ : 2 * s ≤ ρ₁ := by linarith [min_le_left (ρ₁ / 2) (R₁ / (4 * ((r : ℝ) + 1)))]
  have hrs_le_R₁ : (r : ℝ) * (2 * s) ≤ R₁ := by
    have h2s : 2 * s ≤ R₁ / (2 * ((r : ℝ) + 1)) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) two_pos.le).trans_eq (by field_simp; norm_num)
    calc (r : ℝ) * (2 * s) ≤ (r : ℝ) * (R₁ / (2 * ((r : ℝ) + 1))) := by gcongr
      _ = ((r : ℝ) / ((r : ℝ) + 1)) * (R₁ / 2) := by field_simp
      _ ≤ 1 * (R₁ / 2) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)) (half_pos hR₁).le
      _ ≤ R₁ := by linarith
  have hs_le_R₁ : s ≤ R₁ :=
    (min_le_right _ _).trans (div_le_self hR₁.le (by linarith [Nat.cast_nonneg (α := ℝ) r]))
  let A : (Fin r → ℕ) → ℂ := fun τ ↦ (2 * π * I : ℂ)⁻¹ ^ r •
    ∯ z in T(0, fun _ ↦ 2 * s), (∏ i : Fin r, (z i) ^ (τ i + 1))⁻¹ • φ z
  have hpi_eq : Metric.closedBall (0 : Fin r → ℂ) (2 * s) =
      Set.univ.pi fun _ : Fin r ↦ Metric.closedBall 0 (2 * s) :=
    _root_.closedBall_pi 0 (by positivity)
  have hφ_cont : ContinuousOn φ (Set.univ.pi fun _ : Fin r ↦ Metric.closedBall 0 (2 * s)) := by
    rw [← hpi_eq]; exact fun x hx ↦
      (hφ_ball (Metric.closedBall_subset_closedBall h2s_le_ρ₁ hx)).1.continuousAt.continuousWithinAt
  have hφ_sep : ∀ z ∈ Set.univ.pi (fun _ : Fin r ↦ Metric.closedBall (0 : ℂ) (2 * s)),
      ∀ i : Fin r, z i ∈ Metric.ball 0 (2 * s) →
      DifferentiableAt ℂ (fun w ↦ φ (Function.update z i w)) (z i) := by
    intro z hz i _; rw [← hpi_eq] at hz
    have hdz := (hφ_ball (Metric.closedBall_subset_closedBall h2s_le_ρ₁ hz)).1.differentiableAt
    have hdiff_up : DifferentiableAt ℂ (fun w ↦ Function.update z i w) (z i) := by
      refine differentiableAt_pi.mpr fun j ↦ ?_
      by_cases hij : j = i
      · subst hij; simp
      · simp [Function.update_of_ne hij]
    rw [← Function.update_eq_self i z] at hdz
    simpa [Function.comp_def] using hdz.comp (z i) hdiff_up
  have hA_hasSum (x : Fin r → ℂ) (hx : ∀ i, ‖x i‖ < 2 * s) :
      HasSum (fun τ : Fin r → ℕ ↦ A τ * ∏ i, x i ^ τ i) (φ x) := by
    have h := hφ_cont.hasSum_torusIntegral_cauchyCoeff hφ_sep hx
    simp only [smul_eq_mul, sub_zero] at h
    have hx0 : (fun _ : Fin r ↦ (0 : ℂ)) + x = x := zero_add x
    rw [hx0] at h; exact h.congr_fun fun τ ↦ mul_comm _ _
  have hA0 : A 0 = 0 := by
    have h0 := hA_hasSum 0 fun _ ↦ by simpa using mul_pos two_pos hs_pos
    have hterm (τ : Fin r → ℕ) :
        A τ * (∏ i : Fin r, (0 : Fin r → ℂ) i ^ τ i) = if τ = 0 then A 0 else 0 := by
      by_cases hτ : τ = 0
      · subst hτ; simp
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hτ; have hi0 : τ i ≠ 0 := hi
        rw [ite_eq_right hτ, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi0]), mul_zero]
    simp_rw [hterm] at h0; rw [← h0.unique (hasSum_ite_eq 0 (A 0)), hφ0]
  have hφ_bd_sphere : ∀ z ∈ Set.univ.pi (fun _ : Fin r ↦ Metric.sphere (0 : ℂ) (2 * s)),
      ‖φ z‖ ≤ 1 := fun z hz ↦ (hφ_ball (Metric.closedBall_subset_closedBall h2s_le_ρ₁ (by
    rw [hpi_eq]; exact fun i _ ↦ Metric.sphere_subset_closedBall (hz i trivial)))).2.2.trans
    (min_le_right _ _)
  have hA_cauchy (τ : Fin r → ℕ) : ‖A τ‖ ≤ (2 * s)⁻¹ ^ (∑ i, τ i) := by
    simpa [A, sub_zero, one_mul, Finset.prod_pow_eq_pow_sum] using
      TauCeti.norm_torusIntegral_cauchyCoeff_le (c := (0 : Fin r → ℂ)) (R := fun _ ↦ 2 * s)
        (fun _ ↦ mul_pos two_pos hs_pos) hφ_bd_sphere τ
  let r₀ : ℝ := s; let r₁ : ℝ := min r₀ ρ₂; let δ₀ : ℝ := min (R₂ / 2) ρ₂
  have hsum_norm_A (x : Fin r → ℂ) (hx : (∑ i, ‖x i‖) ≤ r₀) :
      Summable fun τ : Fin r → ℕ ↦ ‖A τ * ∏ i, x i ^ τ i‖ := by
    have hx_half (i : Fin r) : ‖‖x i‖ / (2 * s)‖ < 1 := by
      have hxi := (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)).trans hx
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (by positivity)),
        div_lt_one (by positivity)]; linarith
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_)
      (TauCeti.hasSum_prod_geometric_of_norm_lt_one hx_half).summable
    rw [norm_mul, norm_prod]
    calc ‖A τ‖ * ∏ i, ‖x i ^ τ i‖ ≤ (2 * s)⁻¹ ^ (∑ i, τ i) * ∏ i, ‖x i‖ ^ τ i :=
          mul_le_mul (hA_cauchy τ) (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            fun i _ ↦ by rw [norm_pow]) (by positivity) (by positivity)
      _ = ∏ i, (‖x i‖ / (2 * s)) ^ τ i := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [div_eq_mul_inv, mul_pow, mul_comm]
  have hφ_eq_tsum (x : Fin r → ℂ) (hx : (∑ i, ‖x i‖) ≤ r₀) :
      φ x = ∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i := (hA_hasSum x fun i ↦ by
    linarith [(Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j))
      (Finset.mem_univ i)).trans hx]).tsum_eq.symm
  have hφ_mem_ball (x : Fin r → ℂ) (hx : ∀ i, ‖x i‖ ≤ s) :
      x ∈ Metric.closedBall (0 : Fin r → ℂ) ρ₁ :=
    Metric.closedBall_subset_closedBall h2s_le_ρ₁ (by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      exact fun i ↦ by linarith [hx i])
  refine ⟨r₀, r₁, δ₀, (2 * s)⁻¹, A, hs_pos, hs_le_R₁, lt_min hs_pos hρ₂, min_le_left _ _,
    lt_min (half_pos hR₂) hρ₂, (min_le_left _ _).trans (half_le_self hR₂.le), by positivity, hA0,
    hsum_norm_A, ?_, ?_, fun τ _ ↦ hA_cauchy τ, ?_⟩
  · intro x hx; rw [← hφ_eq_tsum x hx]
    have hbx := hφ_ball (hφ_mem_ball x fun i ↦
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)).trans hx)
    exact ⟨hbx.2.2.trans ((min_le_left _ _).trans (half_le_self hR₂.le)), hbx.2.1⟩
  · intro x y hx hy; rw [← hφ_eq_tsum x (hx.trans (min_le_left _ _))]
    have hx_norm : ‖x‖ ≤ ρ₂ := (pi_norm_le_iff_of_nonneg hρ₂.le).mpr fun i ↦
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)).trans
        (hx.trans (min_le_right _ _))
    have hiff := hiff_ball (show ((x, y), (0 : ℂ)) ∈
        Metric.closedBall (((0 : Fin r → ℂ), (0 : ℂ)), (0 : ℂ)) ρ₂ by
      simp only [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, norm_zero, max_le_iff]
      exact ⟨⟨hx_norm, hy.trans (min_le_right _ _)⟩, hρ₂.le⟩)
    dsimp only [G, bivarSeriesEval, φ] at hiff ⊢; rw [hiff, eq_comm]
  · intro halg; exact implicit_coeff_isAlgebraic hA0 ha01 halg
      (implicit_poly_trunc_coeff_zero hs_pos hR₂ hrs_le_R₁ hconv hA0 hA_cauchy hA_hasSum
        fun x hx ↦ (hφ_ball (hφ_mem_ball x hx)).2.1)

/-- **Shifted multivariate analytic implicit function theorem.** Let
`F(x, y) = ∑' p, a p * (∏ i, x i ^ p.1 i) * (y - y₀) ^ p.2` converge absolutely on
`∑ i, ‖x i‖ ≤ R₁`, `‖y - y₀‖ ≤ R₂` (`R₁, R₂ > 0`) with `a (0, 0) = 0` and `a (0, 1) ≠ 0`. Then
there exist `r₀, r₁, δ, lam > 0` (`r₁ ≤ r₀ ≤ R₁`, `δ ≤ R₂`) and coefficients `A : (Fin r → ℕ) → ℂ`
with `A 0 = y₀` such that:
* `∑' τ, A τ * ∏ i, x i ^ τ i` converges absolutely for `∑ i, ‖x i‖ ≤ r₀`, splits as
  `y₀ + ∑' (τ : {τ // τ ≠ 0}), A τ.1 * ∏ i, x i ^ τ.1 i`, satisfies `‖f x - y₀‖ ≤ R₂`, and solves
  `F(x, f x) = 0`;
* for `∑ i, ‖x i‖ ≤ r₁` and `‖y - y₀‖ ≤ δ`, `F(x, y) = 0 ↔ y = f x`;
* `‖A τ‖ ≤ lam ^ (∑ i, τ i)` for all `τ ≠ 0`;
* if `y₀` and every `a p` are algebraic over `ℚ`, then every `A τ` is algebraic over `ℚ`. -/
theorem exists_mvPowerSeries_implicit_shifted {r : ℕ}
    {a : (Fin r → ℕ) × ℕ → ℂ} {y₀ : ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hconv : ∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ R₁ → ‖y - y₀‖ ≤ R₂ →
      Summable fun p : (Fin r → ℕ) × ℕ ↦ ‖a p * (∏ i, x i ^ p.1 i) * (y - y₀) ^ p.2‖)
    (ha00 : a (0, 0) = 0) (ha01 : a (0, 1) ≠ 0) :
    ∃ (r₀ r₁ δ lam : ℝ) (A : (Fin r → ℕ) → ℂ),
      0 < r₀ ∧ r₀ ≤ R₁ ∧ 0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < δ ∧ δ ≤ R₂ ∧ 0 < lam ∧ A 0 = y₀ ∧
      (∀ x : Fin r → ℂ, (∑ i, ‖x i‖) ≤ r₀ →
        Summable fun τ : Fin r → ℕ ↦ ‖A τ * ∏ i, x i ^ τ i‖) ∧
      (∀ x : Fin r → ℂ, (∑ i, ‖x i‖) ≤ r₀ →
        (∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i =
          y₀ + ∑' τ : {τ : Fin r → ℕ // τ ≠ 0}, A τ.1 * ∏ i, x i ^ τ.1 i) ∧
        ‖(∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i) - y₀‖ ≤ R₂ ∧
        ∑' p : (Fin r → ℕ) × ℕ, a p * (∏ i, x i ^ p.1 i) *
          ((∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i) - y₀) ^ p.2 = 0) ∧
      (∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ r₁ → ‖y - y₀‖ ≤ δ →
        ((∑' p : (Fin r → ℕ) × ℕ, a p * (∏ i, x i ^ p.1 i) * (y - y₀) ^ p.2 = 0) ↔
          y = ∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i)) ∧
      (∀ τ : Fin r → ℕ, τ ≠ 0 → ‖A τ‖ ≤ lam ^ (∑ i, τ i)) ∧
      (IsAlgebraic ℚ y₀ → (∀ p : (Fin r → ℕ) × ℕ, IsAlgebraic ℚ (a p)) →
        ∀ τ : Fin r → ℕ, IsAlgebraic ℚ (A τ)) := by
  have hconv0 : ∀ (x : Fin r → ℂ) (w : ℂ), (∑ i, ‖x i‖) ≤ R₁ → ‖w‖ ≤ R₂ →
      Summable fun p : (Fin r → ℕ) × ℕ ↦ ‖a p * (∏ i, x i ^ p.1 i) * w ^ p.2‖ := fun x w hx hw ↦ by
    simpa only [add_sub_cancel_left] using hconv x (y₀ + w) hx (by simpa using hw)
  obtain ⟨r₀, r₁, δ, lam, B, hr₀, hr₀R₁, hr₁, hr₁₀, hδ, hδR₂, hlam, hB0, hconvB, hsolB,
    huniqB, hbdB, halgB⟩ := exists_mvPowerSeries_implicit_zero hR₁ hR₂ hconv0 ha00 ha01
  let A : (Fin r → ℕ) → ℂ := fun τ ↦ if τ = 0 then y₀ else B τ
  have hshift (x : Fin r → ℂ) (hB : Summable fun τ : Fin r → ℕ ↦ ‖B τ * ∏ i, x i ^ τ i‖) :
      Summable (fun τ : Fin r → ℕ ↦ ‖A τ * ∏ i, x i ^ τ i‖) ∧
        (∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i =
          y₀ + ∑' τ : Fin r → ℕ, B τ * ∏ i, x i ^ τ i) := by
    have hs0 : Summable fun τ : Fin r → ℕ ↦ if τ = 0 then y₀ else (0 : ℂ) :=
      summable_of_ne_finset_zero (s := {0}) fun τ hτ ↦ by rw [Finset.mem_singleton] at hτ; simp [hτ]
    have hs0n : Summable fun τ : Fin r → ℕ ↦ if τ = 0 then ‖y₀‖ else (0 : ℝ) :=
      summable_of_ne_finset_zero (s := {0}) fun τ hτ ↦ by rw [Finset.mem_singleton] at hτ; simp [hτ]
    have hA_eq (τ : Fin r → ℕ) :
        A τ * ∏ i, x i ^ τ i = (if τ = 0 then y₀ else 0) + B τ * ∏ i, x i ^ τ i := by
      by_cases hτ : τ = 0 <;> simp [A, hτ, hB0]
    have hAn : Summable fun τ : Fin r → ℕ ↦ ‖A τ * ∏ i, x i ^ τ i‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun τ ↦ by
        rw [hA_eq τ]; refine (norm_add_le _ _).trans_eq ?_; by_cases hτ : τ = 0 <;> simp [hτ])
        (hs0n.add hB)
    exact ⟨hAn, by rw [tsum_congr hA_eq, hs0.tsum_add hB.of_norm, tsum_ite_eq 0 (fun _ ↦ y₀)]⟩
  refine ⟨r₀, r₁, δ, lam, A, hr₀, hr₀R₁, hr₁, hr₁₀, hδ, hδR₂, hlam, by simp [A],
    fun x hx ↦ (hshift x (hconvB x hx)).1, ?_, ?_, fun τ hτ ↦ by simpa [A, hτ] using hbdB τ hτ,
    fun hy₀ halg τ ↦ by by_cases hτ : τ = 0 <;> simp [A, hτ, hy₀, halgB halg τ]⟩
  · intro x hx; obtain ⟨hAnorm, hadd⟩ := hshift x (hconvB x hx)
    have hsub_ne : (∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i) =
        y₀ + ∑' τ : {τ : Fin r → ℕ // τ ≠ 0}, A τ.1 * ∏ i, x i ^ τ.1 i := by
      have hsub := hAnorm.of_norm.sum_add_tsum_subtype_compl ({0} : Finset (Fin r → ℕ))
      rw [Finset.sum_singleton] at hsub
      let e : {τ : Fin r → ℕ // τ ∉ ({0} : Finset (Fin r → ℕ))} ≃ {τ : Fin r → ℕ // τ ≠ 0} :=
        ⟨fun τ ↦ ⟨τ.1, by simpa using τ.2⟩, fun τ ↦ ⟨τ.1, by simpa using τ.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      have he := e.tsum_eq fun τ : {τ : Fin r → ℕ // τ ≠ 0} ↦ A τ.1 * ∏ i, x i ^ τ.1 i
      change ∑' τ : {τ : Fin r → ℕ // τ ∉ ({0} : Finset (Fin r → ℕ))}, A τ.1 * ∏ i, x i ^ τ.1 i =
        ∑' τ : {τ : Fin r → ℕ // τ ≠ 0}, A τ.1 * ∏ i, x i ^ τ.1 i at he
      rw [← hsub, show A 0 * ∏ i : Fin r, x i ^ (0 : Fin r → ℕ) i = y₀ by simp [A], he]
    rw [show (∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i) - y₀ =
      ∑' τ : Fin r → ℕ, B τ * ∏ i, x i ^ τ i by rw [hadd, add_sub_cancel_left]]
    exact ⟨hsub_ne, hsolB x hx⟩
  · intro x y hx hy
    rw [(hshift x (hconvB x (hx.trans hr₁₀))).2, huniqB x (y - y₀) hx hy]
    constructor <;> intro h <;> linear_combination h

private lemma mvPoly_eval_zero {r : ℕ} (p : MvPolynomial (Fin r) ℂ) :
    MvPolynomial.eval (0 : Fin r → ℂ) p = p.coeff 0 := by
  rw [MvPolynomial.eval_eq', Finset.sum_eq_single 0]
  · simp
  · intro μ _ hμ0; obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hμ0
    have hzero : (0 : Fin r → ℂ) i ^ μ i = 0 := by have hi0 : μ i ≠ 0 := hi; simp [hi0]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
  · intro h0; simp [MvPolynomial.notMem_support_iff.mp h0]

/-- **Polynomial specialization of the multivariate analytic implicit function theorem.** -/
theorem exists_mvPowerSeries_implicit_polynomial {r : ℕ}
    (P : Polynomial (MvPolynomial (Fin r) ℂ)) (y₀ : ℂ)
    (h0 : (P.map (MvPolynomial.eval 0)).eval y₀ = 0)
    (h1 : (P.map (MvPolynomial.eval 0)).derivative.eval y₀ ≠ 0) :
    ∃ (r₀ r₁ δ lam : ℝ) (A : (Fin r → ℕ) → ℂ),
      0 < r₀ ∧ 0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < δ ∧ 0 < lam ∧ A 0 = y₀ ∧
      (∀ x : Fin r → ℂ, (∑ i, ‖x i‖) ≤ r₀ →
        Summable fun τ : Fin r → ℕ ↦ ‖A τ * ∏ i, x i ^ τ i‖) ∧
      (∀ x : Fin r → ℂ, (∑ i, ‖x i‖) ≤ r₀ →
        (P.map (MvPolynomial.eval x)).eval (∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i) = 0) ∧
      (∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ r₁ → ‖y - y₀‖ ≤ δ →
        ((P.map (MvPolynomial.eval x)).eval y = 0 ↔ y = ∑' τ : Fin r → ℕ, A τ * ∏ i, x i ^ τ i)) ∧
      (∀ τ : Fin r → ℕ, τ ≠ 0 → ‖A τ‖ ≤ lam ^ (∑ i, τ i)) ∧
      ((∀ (i : ℕ) (τ : Fin r →₀ ℕ), IsAlgebraic ℚ ((P.coeff i).coeff τ)) →
        IsAlgebraic ℚ y₀ → ∀ τ : Fin r → ℕ, IsAlgebraic ℚ (A τ)) := by
  classical
  let Q : Polynomial (MvPolynomial (Fin r) ℂ) :=
    P.comp (Polynomial.C (MvPolynomial.C y₀) + Polynomial.X)
  let a : (Fin r → ℕ) × ℕ → ℂ := fun p ↦ (Q.coeff p.2).coeff (Finsupp.equivFunOnFinite.symm p.1)
  let D : ℕ :=
    (Finset.range (Q.natDegree + 1)).sup fun k ↦ (Q.coeff k).support.sup (mpDeg (r := r))
  have ha_supp : ∀ p ∉ degLe r D ×ˢ Finset.range (Q.natDegree + 1), a p = 0 := by
    intro p hp; rw [Finset.mem_product, mem_degLe_iff, Finset.mem_range, not_and_or] at hp
    by_contra hne
    have hk_le : p.2 < Q.natDegree + 1 :=
      Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero fun hz ↦ by simp [a, hz] at hne)
    exact hp.elim (· <| (Finset.le_sup (f := mpDeg) (MvPolynomial.mem_support_iff.mpr hne)).trans
      (Finset.le_sup (f := fun k ↦ (Q.coeff k).support.sup (mpDeg (r := r)))
        (Finset.mem_range.mpr hk_le))) (· hk_le)
  have hconv : ∀ (x : Fin r → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ 1 → ‖y - y₀‖ ≤ 1 →
      Summable fun p : (Fin r → ℕ) × ℕ ↦
        ‖a p * (∏ i, x i ^ p.1 i) * (y - y₀) ^ p.2‖ := fun x y _ _ ↦
    summable_of_ne_finset_zero (s := degLe r D ×ˢ Finset.range (Q.natDegree + 1)) fun p hp ↦ by
      simp [ha_supp p hp]
  have heval_eq (x : Fin r → ℂ) (y : ℂ) :
      (∑' p : (Fin r → ℕ) × ℕ, a p * (∏ i, x i ^ p.1 i) * (y - y₀) ^ p.2) =
        (P.map (MvPolynomial.eval x)).eval y := by
    rw [tsum_eq_sum (s := degLe r D ×ˢ Finset.range (Q.natDegree + 1)) (fun p hp ↦ by
      simp [ha_supp p hp]), Finset.sum_product_right]
    have hinner (k : ℕ) (hk : k ∈ Finset.range (Q.natDegree + 1)) :
        (∑ τ ∈ degLe r D, a (τ, k) * (∏ i, x i ^ τ i) * (y - y₀) ^ k) =
          MvPolynomial.eval x (Q.coeff k) * (y - y₀) ^ k := by
      rw [← Finset.sum_mul]; congr 1; rw [MvPolynomial.eval_eq']
      have hsub : (Q.coeff k).support.map Finsupp.equivFunOnFinite.toEmbedding ⊆ degLe r D := by
        intro τ hτ; obtain ⟨μ, hμ, rfl⟩ := Finset.mem_map.mp hτ
        exact mem_degLe_iff.mpr ((Finset.le_sup (f := mpDeg) hμ).trans
          (Finset.le_sup (f := fun j ↦ (Q.coeff j).support.sup (mpDeg (r := r))) hk))
      rw [← Finset.sum_subset hsub (fun τ _ hnot ↦ by
        simp [a, MvPolynomial.notMem_support_iff.mp fun hm ↦
          hnot (Finset.mem_map.mpr ⟨_, hm, Equiv.apply_symm_apply _ _⟩)]), Finset.sum_map]
      exact Finset.sum_congr rfl fun μ _ ↦ by
        dsimp [a]; exact congrArg (· * ∏ i, x i ^ μ i)
          (congrArg (Q.coeff k).coeff (Equiv.symm_apply_apply _ μ))
    rw [Finset.sum_congr rfl hinner]; have hQ_map : Q.map (MvPolynomial.eval x) =
        (P.map (MvPolynomial.eval x)).comp (Polynomial.C y₀ + Polynomial.X) := by
      simp only [Q, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
        MvPolynomial.eval_C]
    rw [show (P.map (MvPolynomial.eval x)).eval y = (Q.map (MvPolynomial.eval x)).eval (y - y₀) by
      rw [hQ_map, Polynomial.eval_comp]; simp,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_map]
  let Rpoly : Polynomial ℂ := (P.map (MvPolynomial.eval 0)).comp (Polynomial.C y₀ + Polynomial.X)
  have hQ0_map : Q.map (MvPolynomial.eval 0) = Rpoly := by
    simp only [Q, Rpoly, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_X, MvPolynomial.eval_C]
  have ha0_coeff (k : ℕ) : a (0, k) = Rpoly.coeff k := by
    dsimp [a]; rw [show Finsupp.equivFunOnFinite.symm (0 : Fin r → ℕ) = (0 : Fin r →₀ ℕ) from
      Finsupp.ext fun _ ↦ rfl, ← mvPoly_eval_zero, ← hQ0_map, Polynomial.coeff_map]
  have ha00 : a (0, 0) = 0 := by
    rw [ha0_coeff 0, Polynomial.coeff_zero_eq_eval_zero]; simpa [Rpoly] using h0
  have ha01 : a (0, 1) ≠ 0 := by
    rw [ha0_coeff 1, show Rpoly.coeff 1 = Rpoly.derivative.coeff 0 by
      simpa using (Polynomial.coeff_derivative Rpoly 0).symm, Polynomial.coeff_zero_eq_eval_zero,
      show Rpoly.derivative = (P.map (MvPolynomial.eval 0)).derivative.comp
        (Polynomial.C y₀ + Polynomial.X) by simp [Rpoly, Polynomial.derivative_comp],
      Polynomial.eval_comp]; simpa using h1
  obtain ⟨r₀, r₁, δ, lam, A, hr₀, _, hr₁, hr₁₀, hδ, _, hlam, hA0, hconvA, hsolA,
    huniqA, hbdA, halgA⟩ := exists_mvPowerSeries_implicit_shifted one_pos one_pos hconv ha00 ha01
  refine ⟨r₀, r₁, δ, lam, A, hr₀, hr₁, hr₁₀, hδ, hlam, hA0, hconvA,
    fun x hx ↦ by rw [← heval_eq]; exact (hsolA x hx).2.2,
    fun x y hx hy ↦ by rw [← heval_eq]; exact huniqA x y hx hy, hbdA, ?_⟩
  intro halgP hy₀; let S := Subalgebra.algebraicClosure ℚ ℂ
  let PS : Polynomial (MvPolynomial (Fin r) S) := ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (∑ τ ∈ (P.coeff i).support, MvPolynomial.monomial τ
      ⟨(P.coeff i).coeff τ, (Subalgebra.mem_algebraicClosure ℚ ℂ).mpr (halgP i τ)⟩) *
      Polynomial.X ^ i
  have hPS_map : PS.map (MvPolynomial.map S.subtype) = P := by
    have hterm (i : ℕ) : MvPolynomial.map S.subtype (∑ τ ∈ (P.coeff i).support,
        MvPolynomial.monomial τ ⟨(P.coeff i).coeff τ,
          (Subalgebra.mem_algebraicClosure ℚ ℂ).mpr (halgP i τ)⟩) = P.coeff i := by
      rw [map_sum]; refine (Finset.sum_congr rfl fun τ _ ↦ ?_).trans
        (MvPolynomial.as_sum (p := P.coeff i)).symm
      rw [MvPolynomial.map_monomial]; rfl
    simp only [PS, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    simp_rw [hterm]; exact (Polynomial.as_sum_range_C_mul_X_pow P).symm
  let QS : Polynomial (MvPolynomial (Fin r) S) := PS.comp (Polynomial.C
    (MvPolynomial.C ⟨y₀, (Subalgebra.mem_algebraicClosure ℚ ℂ).mpr hy₀⟩) + Polynomial.X)
  have hQS_map : QS.map (MvPolynomial.map S.subtype) = Q := by
    dsimp only [QS, Q]; rw [Polynomial.map_comp, hPS_map]
    simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, MvPolynomial.map_C]; rfl
  exact halgA hy₀ fun p ↦ by
    have heq : a p = ((QS.coeff p.2).coeff (Finsupp.equivFunOnFinite.symm p.1) : ℂ) := by
      dsimp [a]; rw [← hQS_map, Polynomial.coeff_map, MvPolynomial.coeff_map]; rfl
    rw [heq]; exact ((QS.coeff p.2).coeff (Finsupp.equivFunOnFinite.symm p.1)).2

end ImplicitTheorems

/-! ### Section 4: Positive Algebraic Witness and Transcendence Counterexample -/

section Witnesses

/-- **Positive algebraic witness (`y^2 - 2 + x = 0` near `(0, √2)`).** -/
theorem exists_mvPowerSeries_implicit_sqrt_two :
    ∃ (r₀ r₁ δ lam : ℝ) (A : (Fin 1 → ℕ) → ℂ),
      0 < r₀ ∧ 0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < δ ∧ 0 < lam ∧
      A 0 = (Real.sqrt 2 : ℂ) ∧
      (∀ x : Fin 1 → ℂ, (∑ i, ‖x i‖) ≤ r₀ →
        Summable fun τ : Fin 1 → ℕ ↦ ‖A τ * ∏ i, x i ^ τ i‖) ∧
      (∀ x : Fin 1 → ℂ, (∑ i, ‖x i‖) ≤ r₀ →
        (∑' τ : Fin 1 → ℕ, A τ * ∏ i, x i ^ τ i) ^ 2 - 2 + x 0 = 0) ∧
      (∀ (x : Fin 1 → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ r₁ → ‖y - (Real.sqrt 2 : ℂ)‖ ≤ δ →
        (y ^ 2 - 2 + x 0 = 0 ↔ y = ∑' τ : Fin 1 → ℕ, A τ * ∏ i, x i ^ τ i)) ∧
      (∀ τ : Fin 1 → ℕ, τ ≠ 0 → ‖A τ‖ ≤ lam ^ (∑ i, τ i)) ∧
      (∀ τ : Fin 1 → ℕ, IsAlgebraic ℚ (A τ)) := by
  let P : Polynomial (MvPolynomial (Fin 1) ℂ) :=
    Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0 - 2)
  let y₀ : ℂ := (Real.sqrt 2 : ℂ)
  have hPmap (x : Fin 1 → ℂ) (y : ℂ) : (P.map (MvPolynomial.eval x)).eval y = y ^ 2 - 2 + x 0 := by
    dsimp [P]; simp; ring
  have h0 : (P.map (MvPolynomial.eval 0)).eval y₀ = 0 := by
    rw [hPmap]; simp only [Pi.zero_apply, add_zero, sub_eq_zero, y₀]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1 : (P.map (MvPolynomial.eval 0)).derivative.eval y₀ ≠ 0 := by
    have hPd : P.map (MvPolynomial.eval 0) = Polynomial.X ^ 2 - Polynomial.C 2 := by
      ext n; rcases n with _ | _ | _ | n <;> simp [P, map_ofNat]
    rw [hPd, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_C]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, sub_zero,
      Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff, y₀]
    exact ⟨by norm_num, Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'⟩
  obtain ⟨r₀, r₁, δ, lam, A, hr₀, hr₁, hr₁₀, hδ, hlam, hA0, hconvA, hsolA, huniqA, hbdA, halgA⟩ :=
    exists_mvPowerSeries_implicit_polynomial P y₀ h0 h1
  have halgP : ∀ (i : ℕ) (τ : Fin 1 →₀ ℕ), IsAlgebraic ℚ ((P.coeff i).coeff τ) := by
    classical
    intro i τ; let P_int : Polynomial (MvPolynomial (Fin 1) ℤ) :=
      Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0 - 2)
    rw [show (P.coeff i).coeff τ = ((P_int.coeff i).coeff τ : ℂ) by
      rw [show P = P_int.map (MvPolynomial.map (Int.castRingHom ℂ)) by
        dsimp only [P, P_int]; simp, Polynomial.coeff_map, MvPolynomial.coeff_map]; rfl]
    exact isAlgebraic_intCast _
  have hy₀_alg : IsAlgebraic ℚ y₀ := ⟨Polynomial.X ^ 2 - Polynomial.C 2, fun h ↦ by
    have hc := congrArg (fun q : Polynomial ℚ ↦ q.coeff 2) h; simp at hc, by
    rw [Polynomial.aeval_def]; simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, map_ofNat, y₀]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩
  refine ⟨r₀, r₁, δ, lam, A, hr₀, hr₁, hr₁₀, hδ, hlam, hA0, hconvA,
    fun x hx ↦ by simpa only [hPmap] using hsolA x hx,
    fun x y hx hy ↦ by simpa only [hPmap] using huniqA x y hx hy, hbdA, halgA halgP hy₀_alg⟩

/-- Bivariate Taylor coefficients of `x₀ + (y - 1) * exp y` expanded around `(0, 0)`. -/
noncomputable def expLinearCoeff : (Fin 1 → ℕ) × ℕ → ℂ
  | (τ, k) => if τ = (fun _ ↦ 1) ∧ k = 0 then 1 else if τ = 0 then
    match k with | 0 => -1 | m + 1 => (m.factorial : ℂ)⁻¹ - ((m + 1).factorial : ℂ)⁻¹ else 0

/-- Definitional unfolding of `Complex.expLinearCoeff`. -/
theorem expLinearCoeff_def (p : (Fin 1 → ℕ) × ℕ) :
    expLinearCoeff p = if p.1 = (fun _ ↦ 1) ∧ p.2 = 0 then 1 else if p.1 = 0 then
      match p.2 with | 0 => -1 | m + 1 => (m.factorial : ℂ)⁻¹ - ((m + 1).factorial : ℂ)⁻¹
    else 0 := by rcases p with ⟨τ, k⟩; rfl

/-- Every coefficient of `Complex.expLinearCoeff` is rational and hence algebraic over `ℚ`. -/
theorem isAlgebraic_expLinearCoeff (p : (Fin 1 → ℕ) × ℕ) : IsAlgebraic ℚ (expLinearCoeff p) := by
  rcases p with ⟨τ, k⟩; rw [expLinearCoeff_def]; split_ifs with h1 h2
  · exact isAlgebraic_one
  · cases k with
    | zero => exact isAlgebraic_one.neg
    | succ m => exact (isAlgebraic_natCast _).inv.sub (isAlgebraic_natCast _).inv
  · exact isAlgebraic_zero

private lemma fin1_zero_ne_one : (0 : Fin 1 → ℕ) ≠ (fun _ : Fin 1 ↦ 1) :=
  fun h ↦ zero_ne_one (congrFun h 0)

private lemma hasSum_exp_div (z : ℂ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable z).hasSum

private lemma summable_norm_exp_div (z : ℂ) : Summable fun k : ℕ ↦ ‖z ^ k / (k.factorial : ℂ)‖ := by
  simpa [NormedSpace.expSeries_apply_eq_div] using NormedSpace.norm_expSeries_summable_of_mem_ball z
    ((NormedSpace.expSeries_radius_eq_top ℂ ℂ).symm ▸ edist_lt_top _ _)

private lemma fin1_twoBranch_summable_norm {c : (Fin 1 → ℕ) × ℕ → ℂ} {x : Fin 1 → ℂ} {w : ℂ}
    (hc1 : c ((fun _ ↦ 1), 0) = 1)
    (hc_other : ∀ τ k, ¬ (τ = (fun _ ↦ 1) ∧ k = 0) → τ ≠ 0 → c (τ, k) = 0)
    (hk : Summable fun k : ℕ ↦ ‖c (0, k) * w ^ k‖) :
    Summable fun p : (Fin 1 → ℕ) × ℕ ↦ ‖c p * (∏ i, x i ^ p.1 i) * w ^ p.2‖ := by
  have hinj : Function.Injective (fun k : ℕ ↦ ((0 : Fin 1 → ℕ), k)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have h0_sum : Summable fun p : (Fin 1 → ℕ) × ℕ ↦
      if p.1 = 0 then ‖c (0, p.2) * w ^ p.2‖ else 0 := by
    rw [← hinj.summable_iff (f := fun p : (Fin 1 → ℕ) × ℕ ↦
        if p.1 = 0 then ‖c (0, p.2) * w ^ p.2‖ else 0)]
    · rw [show (fun p : (Fin 1 → ℕ) × ℕ ↦ if p.1 = 0 then ‖c (0, p.2) * w ^ p.2‖ else 0) ∘
          (fun k : ℕ ↦ ((0 : Fin 1 → ℕ), k)) = fun k ↦ ‖c (0, k) * w ^ k‖ from
        funext fun _ ↦ ite_eq_left rfl]; exact hk
    · rintro ⟨τ, k⟩ hnot; have hτ : τ ≠ 0 := fun hτ0 ↦ hnot ⟨k, by simp [hτ0]⟩; simp [hτ]
  have h1_sum : Summable fun p : (Fin 1 → ℕ) × ℕ ↦
      if p = ((fun _ : Fin 1 ↦ 1), (0 : ℕ)) then ‖x 0‖ else 0 :=
    summable_of_ne_finset_zero (s := {((fun _ : Fin 1 ↦ 1), (0 : ℕ))}) fun p hp ↦ by
      rw [Finset.mem_singleton] at hp; simp [hp]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨τ, k⟩ ↦ ?_) (h1_sum.add h0_sum)
  by_cases h1 : τ = (fun _ ↦ 1) ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := h1; simp [hc1, fin1_zero_ne_one.symm]
  · by_cases h0 : τ = 0
    · subst h0; simp [show ((0 : Fin 1 → ℕ), k) ≠ ((fun _ : Fin 1 ↦ 1), 0) from fun h ↦
        fin1_zero_ne_one (Prod.mk.inj h).1]
    · rw [hc_other τ k h1 h0, zero_mul, zero_mul, norm_zero]; positivity

private lemma fin1_twoBranch_tsum {c : (Fin 1 → ℕ) × ℕ → ℂ} {x : Fin 1 → ℂ} {w S : ℂ}
    (hc1 : c ((fun _ ↦ 1), 0) = 1)
    (hc_other : ∀ τ k, ¬ (τ = (fun _ ↦ 1) ∧ k = 0) → τ ≠ 0 → c (τ, k) = 0)
    (hk : HasSum (fun k : ℕ ↦ c (0, k) * w ^ k) S) :
    (∑' p : (Fin 1 → ℕ) × ℕ, c p * (∏ i, x i ^ p.1 i) * w ^ p.2) = x 0 + S := by
  have hinj : Function.Injective (fun k : ℕ ↦ ((0 : Fin 1 → ℕ), k)) := fun _ _ h ↦ (Prod.mk.inj h).2
  let g₁ : (Fin 1 → ℕ) × ℕ → ℂ := fun p ↦ if p = ((fun _ : Fin 1 ↦ 1), (0 : ℕ)) then x 0 else 0
  let g₂ : (Fin 1 → ℕ) × ℕ → ℂ := fun p ↦ if p.1 = 0 then c (0, p.2) * w ^ p.2 else 0
  have hg₁_sum : Summable g₁ :=
    summable_of_ne_finset_zero (s := {((fun _ : Fin 1 ↦ 1), (0 : ℕ))}) fun p hp ↦ by
      rw [Finset.mem_singleton] at hp; simp [g₁, hp]
  have hg₂_sum : Summable g₂ := by
    rw [← hinj.summable_iff (f := g₂)]
    · rw [show g₂ ∘ (fun k : ℕ ↦ ((0 : Fin 1 → ℕ), k)) = fun k ↦ c (0, k) * w ^ k from
        funext fun _ ↦ ite_eq_left rfl]; exact hk.summable
    · rintro ⟨τ, k⟩ hnot; have hτ : τ ≠ 0 := fun hτ0 ↦ hnot ⟨k, by simp [hτ0]⟩; simp [g₂, hτ]
  have hg_eq (p : (Fin 1 → ℕ) × ℕ) : c p * (∏ i, x i ^ p.1 i) * w ^ p.2 = g₁ p + g₂ p := by
    rcases p with ⟨τ, k⟩; by_cases h1 : τ = (fun _ ↦ 1) ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := h1; simp [g₁, g₂, hc1, fin1_zero_ne_one.symm, Finset.univ_unique]
    · by_cases h0 : τ = 0
      · subst h0; simp [g₁, g₂, show ((0 : Fin 1 → ℕ), k) ≠ ((fun _ : Fin 1 ↦ 1), 0) from fun h ↦
          fin1_zero_ne_one (Prod.mk.inj h).1]
      · simp [g₁, g₂, hc_other τ k h1 h0, h0, show (τ, k) ≠ ((fun _ : Fin 1 ↦ 1), 0) from fun h ↦
          h1 ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩]
  simp_rw [hg_eq]
  rw [hg₁_sum.tsum_add hg₂_sum, tsum_ite_eq ((fun _ : Fin 1 ↦ 1), (0 : ℕ)) (fun _ ↦ x 0)]
  have h2 := hinj.tsum_eq (f := g₂) (by
    rintro ⟨τ, k⟩ hp; simp only [Function.mem_support, ne_eq] at hp
    by_contra hnot; apply hp; have hτ : τ ≠ 0 := fun hτ0 ↦ hnot ⟨k, by simp [hτ0]⟩; simp [g₂, hτ])
  rw [← h2]; simp [g₂, hk.tsum_eq]

/-- The bivariate series `expLinearCoeff` is absolutely summable everywhere on `(Fin 1 → ℂ) × ℂ`. -/
theorem summable_norm_expLinearCoeff (x : Fin 1 → ℂ) (y : ℂ) :
    Summable fun p : (Fin 1 → ℕ) × ℕ ↦ ‖expLinearCoeff p * (∏ i, x i ^ p.1 i) * y ^ p.2‖ := by
  have hk_sum : Summable fun k : ℕ ↦ ‖expLinearCoeff (0, k) * y ^ k‖ := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((summable_norm_exp_div y).mul_left ‖y‖).add
        ((summable_nat_add_iff 1).mpr (summable_norm_exp_div y)))
    simp only [expLinearCoeff_def, fin1_zero_ne_one, false_and, ↓reduceIte]
    rw [show (((k.factorial : ℂ)⁻¹ - ((k + 1).factorial : ℂ)⁻¹) * y ^ (k + 1)) =
      y * (y ^ k / (k.factorial : ℂ)) - y ^ (k + 1) / ((k + 1).factorial : ℂ) by
        rw [div_eq_mul_inv, div_eq_mul_inv, pow_succ']; ring]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
  exact fin1_twoBranch_summable_norm (by simp [expLinearCoeff_def])
    (fun τ k h1 h0 ↦ by simp [expLinearCoeff_def, h1, h0]) hk_sum

/-- The bivariate series `expLinearCoeff` is entire and evaluates to `x 0 + (y - 1) * exp y`
everywhere on `(Fin 1 → ℂ) × ℂ`. -/
@[simp, grind =]
theorem bivarSeriesEval_expLinearCoeff (x : Fin 1 → ℂ) (y : ℂ) :
    bivarSeriesEval expLinearCoeff x y = x 0 + (y - 1) * Complex.exp y := by
  have hk_sum : HasSum (fun k : ℕ ↦ expLinearCoeff (0, k) * y ^ k) ((y - 1) * Complex.exp y) := by
    have hshift : HasSum (fun k : ℕ ↦ y ^ (k + 1) / ((k + 1).factorial : ℂ))
        (Complex.exp y - 1) := by simpa [Finset.sum_range_one] using
        (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ y ^ k / (k.factorial : ℂ))).mpr (hasSum_exp_div y)
    have hzero : HasSum (fun k : ℕ ↦ if k = 0 then (-1 : ℂ) else
        y * (y ^ (k - 1) / ((k - 1).factorial : ℂ)) - y ^ k / (k.factorial : ℂ))
        ((y - 1) * Complex.exp y) := by
      rw [← hasSum_nat_add_iff' 1]; have heq_rhs :
          (y - 1) * Complex.exp y - (-1 : ℂ) = y * Complex.exp y - (Complex.exp y - 1) := by ring
      simpa [Finset.sum_range_one, heq_rhs] using ((hasSum_exp_div y).mul_left y).sub hshift
    refine hzero.congr_fun fun k ↦ ?_
    cases k with
    | zero => simp [expLinearCoeff_def, fin1_zero_ne_one]
    | succ m =>
      simp only [expLinearCoeff_def, fin1_zero_ne_one, ↓reduceIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      rw [div_eq_mul_inv, div_eq_mul_inv, pow_succ']; ring
  rw [bivarSeriesEval_def]; exact fin1_twoBranch_tsum (by simp [expLinearCoeff_def])
    (fun τ k h1 h0 ↦ by simp [expLinearCoeff_def, h1, h0]) hk_sum

private lemma transcendental_exp_one : Transcendental ℚ (Complex.exp 1) := by
  intro halg; let K := integralClosure ℚ ℂ; let u : Fin 2 → K := ![0, 1]
  have hlin := TauCeti.linearIndependent_exp u fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [u]
  let g : Fin 2 → K := ![⟨Complex.exp 1, isAlgebraic_iff_isIntegral.mp halg⟩, -1]
  have hg : ∑ i : Fin 2, g i • Complex.exp (u i : ℂ) = 0 := by
    simp only [Fin.sum_univ_two, Algebra.smul_def]; simp [g, u]
  have h0 := (linearIndependent_iff'.mp hlin) Finset.univ g hg 1 (Finset.mem_univ 1)
  have hneg : (-1 : K) = 0 := by simp [g] at h0
  exact one_ne_zero (neg_eq_zero.mp hneg)

/-- **Transcendence counterexample (`x + (y - 1) * exp y = 0` at `y₀ = 1`).** -/
theorem exists_rational_entire_implicit_transcendental :
    (∀ p : (Fin 1 → ℕ) × ℕ, IsAlgebraic ℚ (expLinearCoeff p)) ∧
    (∀ (x : Fin 1 → ℂ) (y : ℂ),
      Summable fun p : (Fin 1 → ℕ) × ℕ ↦ ‖expLinearCoeff p * (∏ i, x i ^ p.1 i) * y ^ p.2‖) ∧
    (∃ (r₀ r₁ δ lam : ℝ) (A : (Fin 1 → ℕ) → ℂ),
      0 < r₀ ∧ 0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < δ ∧ 0 < lam ∧ A 0 = 1 ∧
      (∀ x : Fin 1 → ℂ, (∑ i, ‖x i‖) ≤ r₀ →
        Summable fun τ : Fin 1 → ℕ ↦ ‖A τ * ∏ i, x i ^ τ i‖) ∧
      (∀ x : Fin 1 → ℂ, (∑ i, ‖x i‖) ≤ r₀ →
        bivarSeriesEval expLinearCoeff x (∑' τ : Fin 1 → ℕ, A τ * ∏ i, x i ^ τ i) = 0) ∧
      (∀ (x : Fin 1 → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ r₁ → ‖y - 1‖ ≤ δ →
        (bivarSeriesEval expLinearCoeff x y = 0 ↔
          y = ∑' τ : Fin 1 → ℕ, A τ * ∏ i, x i ^ τ i)) ∧
      (∀ τ : Fin 1 → ℕ, τ ≠ 0 → ‖A τ‖ ≤ lam ^ (∑ i, τ i)) ∧
      A (fun _ ↦ 1) = -(Complex.exp 1)⁻¹ ∧ Transcendental ℚ (A (fun _ ↦ 1))) ∧
    (∀ (A' : (Fin 1 → ℕ) → ℂ) (r' : ℝ), 0 < r' → A' 0 = 1 →
      (∀ x : Fin 1 → ℂ, (∑ i, ‖x i‖) ≤ r' →
        Summable fun τ : Fin 1 → ℕ ↦ ‖A' τ * ∏ i, x i ^ τ i‖) →
      (∀ x : Fin 1 → ℂ, (∑ i, ‖x i‖) ≤ r' →
        bivarSeriesEval expLinearCoeff x (∑' τ : Fin 1 → ℕ, A' τ * ∏ i, x i ^ τ i) = 0) →
      A' (fun _ ↦ 1) = -(Complex.exp 1)⁻¹ ∧ Transcendental ℚ (A' (fun _ ↦ 1))) := by
  have htrans_neg_inv : Transcendental ℚ (-(Complex.exp 1)⁻¹) := fun h ↦
    transcendental_exp_one (IsAlgebraic.inv_iff.mp (by simpa using h.neg))
  have huniv : ∀ (A' : (Fin 1 → ℕ) → ℂ) (r' : ℝ), 0 < r' → A' 0 = 1 →
      (∀ x : Fin 1 → ℂ, (∑ i, ‖x i‖) ≤ r' →
        Summable fun τ : Fin 1 → ℕ ↦ ‖A' τ * ∏ i, x i ^ τ i‖) →
      (∀ x : Fin 1 → ℂ, (∑ i, ‖x i‖) ≤ r' →
        bivarSeriesEval expLinearCoeff x (∑' τ : Fin 1 → ℕ, A' τ * ∏ i, x i ^ τ i) = 0) →
      A' (fun _ ↦ 1) = -(Complex.exp 1)⁻¹ ∧ Transcendental ℚ (A' (fun _ ↦ 1)) := by
    intro A' r' hr' hA'0 hconvA' hsolA'; let e : ℕ ≃ (Fin 1 → ℕ) :=
      ⟨fun n _ ↦ n, fun τ ↦ τ 0, fun _ ↦ rfl, fun τ ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]⟩
    let c : ℕ → ℂ := fun n ↦ A' (e n)
    have hc_conv : Summable fun n : ℕ ↦ ‖c n * (r' : ℂ) ^ n‖ := by
      simpa [c, e, Function.comp_def] using e.summable_iff.mpr (hconvA' (fun _ ↦ (r' : ℂ)) (by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr', le_refl]))
    let g : ℂ → ℂ := fun t ↦ ∑' n : ℕ, c n * t ^ n
    have hg_eq (t : ℂ) : g t = ∑' τ : Fin 1 → ℕ, A' τ * ∏ i, (fun _ : Fin 1 ↦ t) i ^ τ i :=
      Eq.trans (tsum_congr fun n ↦ by dsimp [c, e]; simp)
        (e.tsum_eq fun τ ↦ A' τ * ∏ i : Fin 1, (fun _ : Fin 1 ↦ t) i ^ τ i)
    have hg0 : g 0 = 1 := by
      rw [hg_eq]; have h := mvSeriesEval_zero_point A'
      rw [mvSeriesEval_def] at h; simpa [hA'0] using h
    have hdg : HasDerivAt g (A' (fun _ ↦ 1)) 0 := hasDerivAt_tsum_pow_zero hr' hc_conv
    have hzero_nhds : (fun t : ℂ ↦ t + (g t - 1) * Complex.exp (g t)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [Metric.ball_mem_nhds 0 hr'] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      have hs := hsolA' (fun _ ↦ t) (by simpa using ht.le)
      rwa [bivarSeriesEval_expLinearCoeff, ← hg_eq t] at hs
    have hd_prod : HasDerivAt (fun t : ℂ ↦ t + (g t - 1) * Complex.exp (g t))
        (1 + (A' (fun _ ↦ 1) * Complex.exp (g 0) +
          (g 0 - 1) * (Complex.exp (g 0) * A' (fun _ ↦ 1)))) 0 :=
      (hasDerivAt_id 0).add ((hdg.sub_const 1).mul ((Complex.hasDerivAt_exp (g 0)).comp 0 hdg))
    have heq0 := hd_prod.unique ((hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq hzero_nhds)
    rw [hg0, sub_self, zero_mul, add_zero] at heq0
    have hval : A' (fun _ ↦ 1) = -(Complex.exp 1)⁻¹ := by
      have h1 : A' (fun _ ↦ 1) * Complex.exp 1 = -1 := eq_neg_of_add_eq_zero_right heq0
      calc A' (fun _ ↦ 1) = (A' (fun _ ↦ 1) * Complex.exp 1) * (Complex.exp 1)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero 1), mul_one]
        _ = -(Complex.exp 1)⁻¹ := by rw [h1]; ring
    exact ⟨hval, hval ▸ htrans_neg_inv⟩
  let a_shift : (Fin 1 → ℕ) × ℕ → ℂ := fun p ↦ if p.1 = (fun _ ↦ 1) ∧ p.2 = 0 then 1
    else if p.1 = 0 then match p.2 with | 0 => 0 | m + 1 => Complex.exp 1 / (m.factorial : ℂ) else 0
  have ha00 : a_shift (0, 0) = 0 := by simp [a_shift, fin1_zero_ne_one]
  have ha01 : a_shift (0, 1) ≠ 0 := by simp [a_shift, fin1_zero_ne_one, Complex.exp_ne_zero]
  have hshift_conv : ∀ (x : Fin 1 → ℂ) (y : ℂ), (∑ i, ‖x i‖) ≤ 1 → ‖y - 1‖ ≤ 1 →
      Summable fun p : (Fin 1 → ℕ) × ℕ ↦ ‖a_shift p * (∏ i, x i ^ p.1 i) * (y - 1) ^ p.2‖ :=
    fun x y _ _ ↦ fin1_twoBranch_summable_norm (by simp [a_shift])
      (fun τ k h1 h0 ↦ by simp [a_shift, h1, h0]) (by
        rw [← summable_nat_add_iff 1]; refine (((summable_norm_exp_div (y - 1)).mul_left
          ‖Complex.exp 1‖).mul_left ‖y - 1‖).congr fun k ↦ ?_
        simp only [a_shift, fin1_zero_ne_one, false_and, ↓reduceIte, ← norm_mul]
        congr 1; rw [div_eq_mul_inv, div_eq_mul_inv, pow_succ']; ring)
  have hshift_eval (x : Fin 1 → ℂ) (y : ℂ) :
      (∑' p : (Fin 1 → ℕ) × ℕ, a_shift p * (∏ i, x i ^ p.1 i) * (y - 1) ^ p.2) =
        bivarSeriesEval expLinearCoeff x y := by
    rw [bivarSeriesEval_expLinearCoeff]
    refine fin1_twoBranch_tsum (by simp [a_shift]) (fun τ k h1 h0 ↦ by simp [a_shift, h1, h0]) ?_
    have h1 : HasSum (fun k : ℕ ↦ a_shift (0, k + 1) * (y - 1) ^ (k + 1))
        ((y - 1) * Complex.exp 1 * Complex.exp (y - 1)) :=
      ((hasSum_exp_div (y - 1)).mul_left ((y - 1) * Complex.exp 1)).congr_fun fun k ↦ by
        simp only [a_shift, fin1_zero_ne_one, false_and, ↓reduceIte]; rw [pow_succ']; ring
    rw [← hasSum_nat_add_iff' (f := fun k ↦ a_shift (0, k) * (y - 1) ^ k) 1]
    simpa [ha00, mul_assoc, ← Complex.exp_add, add_sub_cancel] using h1
  obtain ⟨r₀, r₁, δ, lam, A, hr₀, _, hr₁, hr₁₀, hδ, _, hlam, hA0, hconvA, hsolA,
    huniqA, hbdA, _⟩ := exists_mvPowerSeries_implicit_shifted one_pos one_pos hshift_conv ha00 ha01
  have hsol_exp : ∀ x : Fin 1 → ℂ, (∑ i, ‖x i‖) ≤ r₀ →
      bivarSeriesEval expLinearCoeff x (∑' τ : Fin 1 → ℕ, A τ * ∏ i, x i ^ τ i) = 0 :=
    fun x hx ↦ by rw [← hshift_eval]; exact (hsolA x hx).2.2
  obtain ⟨hvalA, htransA⟩ := huniv A r₀ hr₀ hA0 hconvA hsol_exp
  refine ⟨isAlgebraic_expLinearCoeff, summable_norm_expLinearCoeff,
    ⟨r₀, r₁, δ, lam, A, hr₀, hr₁, hr₁₀, hδ, hlam, hA0, hconvA, hsol_exp, ?_, hbdA,
      hvalA, htransA⟩, huniv⟩
  intro x y hx hy; simpa only [← hshift_eval x y] using huniqA x y hx hy

end Witnesses

end Complex
