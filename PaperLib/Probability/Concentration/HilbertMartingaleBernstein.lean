module

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Pinelis Hyperbolic-Cosine Martingale Bennett, Bernstein, and Quantile Inequalities

Dimension-free exponential concentration inequalities for discrete-time martingales and adapted
martingale-difference sums taking values in an arbitrary real Hilbert space `H` (without any
finite-dimensionality assumption), via Pinelis's smooth hyperbolic-cosine radial potential
`Φ(λ, δ, x) = cosh (λ * √(‖x‖ ^ 2 + δ ^ 2))`:

1. **Smooth hyperbolic-cosine radial Taylor bound** (`ProbabilityTheory`):
   - `ProbabilityTheory.cosh_mul_sqrt_norm_add_sq_le` and
     `ProbabilityTheory.cosh_mul_sqrt_norm_add_sq_le_bennettPhi`: along `t ↦ x + t • y`, the
     second derivative of `t ↦ Φ(λ, δ, x + t • y)` is bounded above by
     `λ ^ 2 * cosh (λ * √(‖x‖ ^ 2 + δ ^ 2)) * exp (t * λ * ‖y‖) * ‖y‖ ^ 2`, which integrates
     against `(1 - t)` to the Bennett remainder `Φ(λ, δ, x) * bennettPhi (λ * ‖y‖)` and the
     quadratic majorant `(bennettPhi (λ * b) / b ^ 2) * Φ(λ, δ, x) * ‖y‖ ^ 2` for `‖y‖ ≤ b`.
2. **Conditional inner-product orthogonality** (`MeasureTheory`):
   - `MeasureTheory.condExp_inner_eq_zero_of_condExp_eq_zero`: for bounded `m`-strongly measurable
     `c : Ω → H` and integrable `D : Ω → H` with `μ[D | m] =ᵐ[μ] 0`,
     `μ[fun ω ↦ ⟪c ω, D ω⟫_ℝ | m] =ᵐ[μ] 0`.
3. **Maximal Hilbert-space martingale Bennett, Bernstein, and quantile inequalities**
   (`MeasureTheory` and `MeasureTheory.Martingale`):
   - Exponential tilt bound
     `MeasureTheory.Martingale.measureReal_exists_le_norm_sub_zero_ge_le_exp_bennettPhi`
     via the hyperbolic-cosine exponential supermartingale and Ville's optional-stopping inequality
     with `δ → 0+`.
   - Maximal Bennett bound
     `MeasureTheory.Martingale.measureReal_exists_le_norm_sub_zero_ge_le_bennett`, maximal
     Bernstein bound `MeasureTheory.Martingale.measureReal_exists_le_norm_sub_zero_ge_le_bernstein`
     (covering `b = 0` and `V = 0` via limiting `b' → b+`, `V' → V+`), and maximal quantile bounds
     `MeasureTheory.Martingale.measureReal_exists_le_norm_sub_zero_gt_sqrt_add_le` and
     `MeasureTheory.Martingale.measureReal_exists_le_norm_sub_zero_gt_sqrt_add_le_of_condExp`.
   - Adapted martingale-difference partial-sum inequalities
     `MeasureTheory.measureReal_exists_sum_range_norm_gt_sqrt_add_le`,
     `MeasureTheory.measureReal_norm_sum_range_gt_sqrt_add_le`,
     `MeasureTheory.measureReal_exists_sum_range_norm_gt_sqrt_add_le_of_envelope`,
     `MeasureTheory.measureReal_norm_sum_range_gt_sqrt_add_le_of_envelope`,
     `MeasureTheory.measureReal_exists_sum_range_norm_ge_le_bennett`,
     `MeasureTheory.measureReal_exists_sum_range_norm_ge_le_bernstein`, and
     `MeasureTheory.measureReal_norm_sum_range_ge_le_bernstein`.
4. **Non-vacuity witness**:
   - `MeasureTheory.exists_nontrivial_hilbert_martingale_bernstein_witness` on
     `EuclideanSpace ℝ (Fin 2)` driven by independent `TauCeti.Probability.rademacherMeasure`
     increments, with strictly positive crossing probability and strictly nontrivial tail bound
     `< 1`.

## Main declarations

- `ProbabilityTheory.cosh_mul_sqrt_norm_add_sq_le`
- `ProbabilityTheory.cosh_mul_sqrt_norm_add_sq_le_bennettPhi`
- `MeasureTheory.condExp_inner_eq_zero_of_condExp_eq_zero`
- `MeasureTheory.Martingale.measureReal_exists_le_norm_sub_zero_ge_le_exp_bennettPhi`
- `MeasureTheory.Martingale.measureReal_exists_le_norm_sub_zero_ge_le_bennett`
- `MeasureTheory.Martingale.measureReal_exists_le_norm_sub_zero_ge_le_bernstein`
- `MeasureTheory.Martingale.measureReal_exists_le_norm_sub_zero_gt_sqrt_add_le`
- `MeasureTheory.Martingale.measureReal_exists_le_norm_sub_zero_gt_sqrt_add_le_of_condExp`
- `MeasureTheory.measureReal_exists_sum_range_norm_gt_sqrt_add_le`
- `MeasureTheory.measureReal_norm_sum_range_gt_sqrt_add_le`
- `MeasureTheory.measureReal_exists_sum_range_norm_gt_sqrt_add_le_of_envelope`
- `MeasureTheory.measureReal_norm_sum_range_gt_sqrt_add_le_of_envelope`
- `MeasureTheory.measureReal_exists_sum_range_norm_ge_le_bennett`
- `MeasureTheory.measureReal_exists_sum_range_norm_ge_le_bernstein`
- `MeasureTheory.measureReal_norm_sum_range_ge_le_bernstein`
- `MeasureTheory.exists_nontrivial_hilbert_martingale_bernstein_witness`
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Smooth Hyperbolic-Cosine Radial Taylor Bound -/

section HyperbolicRadial

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) :
    Real.sinh u ≤ u * Real.cosh u := by
  let f : ℝ → ℝ := fun z ↦ z * Real.cosh z - Real.sinh z
  have hf_deriv : ∀ z : ℝ, HasDerivAt f (z * Real.sinh z) z := fun z ↦ by
    have h1 := ((hasDerivAt_id' z).fun_mul (Real.hasDerivAt_cosh z)).fun_sub
      (Real.hasDerivAt_sinh z)
    convert h1 using 1
    ring
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ ↦ (hf_deriv z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hf_deriv z).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro z hz
    rw [(hf_deriv z).deriv]
    exact mul_nonneg (le_of_lt hz) (Real.sinh_nonneg_iff.mpr (le_of_lt hz))
  have h0 : f 0 ≤ f u := hf_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  dsimp only [f] at h0
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h0
  linarith

private lemma cosh_add_le_cosh_mul_exp {u v : ℝ} (hv : 0 ≤ v) :
    Real.cosh (u + v) ≤ Real.cosh u * Real.exp v := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have hexp_le : Real.exp (-v) ≤ Real.exp v := Real.exp_le_exp.mpr (by linarith)
  have hmul : Real.exp (-u) * Real.exp (-v) ≤ Real.exp (-u) * Real.exp v :=
    mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
  have h1 : Real.exp (u + v) = Real.exp u * Real.exp v := Real.exp_add u v
  have h2 : Real.exp (-(u + v)) = Real.exp (-u) * Real.exp (-v) := by
    rw [show -(u + v) = -u + -v by ring, Real.exp_add]
  linarith

private lemma exp_div_two_le_cosh (u : ℝ) : Real.exp u / 2 ≤ Real.cosh u := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-u)]

variable {H : Type*} [NormedAddCommGroup H]

private def pinelisRadius (δ : ℝ) (x : H) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + δ ^ 2)

private def pinelisCosh (lam δ : ℝ) (x : H) : ℝ :=
  Real.cosh (lam * pinelisRadius δ x)

private lemma pinelisRadius_pos {δ : ℝ} (hδ : 0 < δ) (x : H) :
    0 < pinelisRadius δ x :=
  Real.sqrt_pos.mpr (by positivity)

private lemma norm_le_pinelisRadius (δ : ℝ) (x : H) :
    ‖x‖ ≤ pinelisRadius δ x := by
  refine Real.le_sqrt_of_sq_le ?_
  linarith [sq_nonneg δ]

private lemma continuous_pinelisRadius (δ : ℝ) :
    Continuous (pinelisRadius δ : H → ℝ) :=
  ((continuous_norm.pow 2).add continuous_const).sqrt

private lemma continuous_pinelisCosh (lam δ : ℝ) :
    Continuous (pinelisCosh lam δ : H → ℝ) :=
  Real.continuous_cosh.comp (continuous_const.mul (continuous_pinelisRadius δ))

variable [InnerProductSpace ℝ H]

private def pinelisGradCosh (lam δ : ℝ) (x : H) : H :=
  (lam * Real.sinh (lam * pinelisRadius δ x) / pinelisRadius δ x) • x

private lemma continuous_pinelisGradCosh (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (pinelisGradCosh lam δ : H → H) := by
  have hcoeff : Continuous fun x : H ↦
      lam * Real.sinh (lam * pinelisRadius δ x) / pinelisRadius δ x :=
    (continuous_const.mul (Real.continuous_sinh.comp
      (continuous_const.mul (continuous_pinelisRadius δ)))).div
      (continuous_pinelisRadius δ) (fun x ↦ (pinelisRadius_pos hδ x).ne')
  exact hcoeff.smul continuous_id

private lemma norm_pinelisGradCosh_le {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (x : H) :
    ‖pinelisGradCosh lam δ x‖ ≤ lam * Real.sinh (lam * pinelisRadius δ x) := by
  have hr_pos : 0 < pinelisRadius δ x := pinelisRadius_pos hδ x
  have hsinh_nn : 0 ≤ Real.sinh (lam * pinelisRadius δ x) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hlam hr_pos.le)
  have hcoeff_nn : 0 ≤ lam * Real.sinh (lam * pinelisRadius δ x) / pinelisRadius δ x :=
    div_nonneg (mul_nonneg hlam hsinh_nn) hr_pos.le
  rw [pinelisGradCosh, norm_smul, Real.norm_of_nonneg hcoeff_nn, div_mul_eq_mul_div,
    mul_div_assoc]
  exact mul_le_of_le_one_right (mul_nonneg hlam hsinh_nn)
    ((div_le_one hr_pos).mpr (norm_le_pinelisRadius δ x))

/-- **Pinelis hyperbolic-cosine radial Taylor bound**: for `lam ≥ 0`, `δ > 0`, and any `x, y : H`
in a real inner-product space,
`cosh (lam * √(‖x + y‖ ^ 2 + δ ^ 2)) ≤ cosh (lam * √(‖x‖ ^ 2 + δ ^ 2)) +`
`⟪grad, y⟫_ℝ + cosh (lam * √(‖x‖ ^ 2 + δ ^ 2)) * bennettPhi (lam * ‖y‖)`. -/
theorem cosh_mul_sqrt_norm_add_sq_le {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (x y : H) :
    Real.cosh (lam * Real.sqrt (‖x + y‖ ^ 2 + δ ^ 2)) ≤
      Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) +
        ⟪(lam * Real.sinh (lam * Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) /
          Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) • x, y⟫_ℝ +
        Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) * bennettPhi (lam * ‖y‖) := by
  let a : ℝ := ‖x‖ ^ 2 + δ ^ 2
  let c : ℝ := ⟪x, y⟫_ℝ
  let d : ℝ := ‖y‖ ^ 2
  let q : ℝ → ℝ := fun t ↦ a + 2 * c * t + d * t ^ 2
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (q t)
  let u : ℝ → ℝ := fun t ↦ c + d * t
  have hq_eq (t : ℝ) : ‖x + t • y‖ ^ 2 + δ ^ 2 = q t := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    dsimp only [q, a, c, d]
    ring
  have hq_pos (t : ℝ) : 0 < q t := by rw [← hq_eq t]; positivity
  have hr_pos (t : ℝ) : 0 < r t := Real.sqrt_pos.mpr (hq_pos t)
  have hr_sq (t : ℝ) : r t ^ 2 = q t := Real.sq_sqrt (hq_pos t).le
  have hq_deriv (t : ℝ) : HasDerivAt q (2 * u t) t := by
    have hq' : q = fun s ↦ (a + 2 * c * s) + d * (s * s) := by
      ext s; dsimp only [q]; ring
    have hlin := (hasDerivAt_const t a).fun_add ((hasDerivAt_id' t).const_mul (2 * c))
    have hsq := ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).const_mul d
    rw [hq']
    convert hlin.fun_add hsq using 1
    dsimp only [u]; ring
  have hr_deriv (t : ℝ) : HasDerivAt r (u t / r t) t := by
    have hcomp := (hq_deriv t).sqrt (hq_pos t).ne'
    convert hcomp using 1
    dsimp only [r]
    field_simp [(hr_pos t).ne']
  have hu_deriv (t : ℝ) : HasDerivAt u d t := by
    have h1 := (hasDerivAt_const t c).fun_add ((hasDerivAt_id' t).const_mul d)
    convert h1 using 1
    ring
  have hratio_deriv (t : ℝ) :
      HasDerivAt (fun s ↦ u s / r s) ((d * q t - u t ^ 2) / r t ^ 3) t := by
    have hdiv := (hu_deriv t).fun_div (hr_deriv t) (hr_pos t).ne'
    convert hdiv using 1
    have hrt : r t ≠ 0 := (hr_pos t).ne'
    rw [← hr_sq t]
    field_simp [hrt]
  let g : ℝ → ℝ := fun t ↦ Real.cosh (lam * r t)
  let g' : ℝ → ℝ := fun t ↦ lam * Real.sinh (lam * r t) * (u t / r t)
  let g'' : ℝ → ℝ := fun t ↦
    lam ^ 2 * Real.cosh (lam * r t) * (u t / r t) ^ 2 +
      lam * Real.sinh (lam * r t) * ((d * q t - u t ^ 2) / r t ^ 3)
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
    have hcomp := ((hr_deriv t).const_mul lam).cosh
    convert hcomp using 1
    dsimp only [g']
    ring
  have hg'_deriv (t : ℝ) : HasDerivAt g' (g'' t) t := by
    have hsinh := (((hr_deriv t).const_mul lam).sinh).const_mul lam
    convert hsinh.fun_mul (hratio_deriv t) using 1
    dsimp only [g'']
    ring
  let Haux : ℝ → ℝ := fun t ↦ (1 - t) * g' t + g t
  have hH_deriv (t : ℝ) : HasDerivAt Haux ((1 - t) * g'' t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    convert (h1.fun_mul (hg'_deriv t)).fun_add (hg_deriv t) using 1
    ring
  have hg''_cont : Continuous (fun t ↦ (1 - t) * g'' t) := by
    have hq_cont : Continuous q := by dsimp only [q]; fun_prop
    have hr_cont : Continuous r := hq_cont.sqrt
    have hu_cont : Continuous u := by dsimp only [u]; fun_prop
    have hratio_cont : Continuous (fun t ↦ u t / r t) :=
      hu_cont.div hr_cont (fun t ↦ (hr_pos t).ne')
    have h2_cont : Continuous (fun t ↦ (d * q t - u t ^ 2) / r t ^ 3) :=
      ((continuous_const.mul hq_cont).sub (hu_cont.pow 2)).div
        (hr_cont.pow 3) (fun t ↦ pow_ne_zero 3 (hr_pos t).ne')
    have hg''c : Continuous g'' :=
      ((continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul hr_cont))).mul
        (hratio_cont.pow 2)).add
        ((continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul hr_cont))).mul
          h2_cont)
    exact (continuous_const.sub continuous_id).mul hg''c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hH_deriv t) (hg''_cont.intervalIntegrable 0 1)
  have hnum_nn (t : ℝ) : 0 ≤ d * q t - u t ^ 2 := by
    have hcs : c ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      have h1 : |c| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      nlinarith [abs_nonneg c, sq_abs c, norm_nonneg x, norm_nonneg y]
    have halg : d * q t - u t ^ 2 = (‖x‖ ^ 2 * ‖y‖ ^ 2 - c ^ 2) + δ ^ 2 * d := by
      dsimp only [q, u, a, d]
      ring
    rw [halg]
    nlinarith [sq_nonneg δ, show 0 ≤ d from sq_nonneg ‖y‖]
  have hr''_nn (t : ℝ) : 0 ≤ (d * q t - u t ^ 2) / r t ^ 3 :=
    div_nonneg (hnum_nn t) (pow_nonneg (hr_pos t).le 3)
  have hrad_id (t : ℝ) :
      (u t / r t) ^ 2 + r t * ((d * q t - u t ^ 2) / r t ^ 3) = d := by
    have hrt : r t ≠ 0 := (hr_pos t).ne'
    rw [← hr_sq t]
    field_simp [hrt]
    ring
  have hg''_le (t : ℝ) (ht : 0 ≤ t) :
      g'' t ≤ lam ^ 2 * Real.cosh (lam * r 0) * Real.exp (t * (lam * ‖y‖)) * d := by
    have hsinh : Real.sinh (lam * r t) ≤ lam * r t * Real.cosh (lam * r t) :=
      sinh_le_mul_cosh (mul_nonneg hlam (hr_pos t).le)
    have hg''1 : g'' t ≤ lam ^ 2 * Real.cosh (lam * r t) * d := by
      have hterm : lam * Real.sinh (lam * r t) * ((d * q t - u t ^ 2) / r t ^ 3) ≤
          lam ^ 2 * Real.cosh (lam * r t) * (r t * ((d * q t - u t ^ 2) / r t ^ 3)) := by
        have hmul := mul_le_mul_of_nonneg_left hsinh (mul_nonneg hlam (hr''_nn t))
        linarith only [hmul]
      calc g'' t
          ≤ lam ^ 2 * Real.cosh (lam * r t) * (u t / r t) ^ 2 +
              lam ^ 2 * Real.cosh (lam * r t) * (r t * ((d * q t - u t ^ 2) / r t ^ 3)) := by
            dsimp only [g'']
            linarith only [hterm]
        _ = lam ^ 2 * Real.cosh (lam * r t) *
              ((u t / r t) ^ 2 + r t * ((d * q t - u t ^ 2) / r t ^ 3)) := by ring
        _ = lam ^ 2 * Real.cosh (lam * r t) * d := by rw [hrad_id t]
    have hr_le : r t ≤ r 0 + t * ‖y‖ := by
      have hc_le : c ≤ r 0 * ‖y‖ := by
        have h1 : c ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
        have hxr : ‖x‖ ≤ r 0 := by
          refine Real.le_sqrt_of_sq_le ?_
          dsimp only [q, a]
          nlinarith [sq_nonneg δ]
        exact h1.trans (mul_le_mul_of_nonneg_right hxr (norm_nonneg y))
      have hdiff : (r 0 + t * ‖y‖) ^ 2 - q t = 2 * t * (r 0 * ‖y‖ - c) := by
        have h0 : r 0 ^ 2 = a := by
          rw [hr_sq 0]
          dsimp only [q]
          ring
        dsimp only [q, d]
        linear_combination h0
      have hqt : q t ≤ (r 0 + t * ‖y‖) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg zero_le_two ht) (sub_nonneg.mpr hc_le)]
      exact (Real.sqrt_le_sqrt hqt).trans_eq
        (Real.sqrt_sq (by linarith [(hr_pos 0).le, mul_nonneg ht (norm_nonneg y)]))
    have hcosh_le : Real.cosh (lam * r t) ≤
        Real.cosh (lam * r 0) * Real.exp (t * (lam * ‖y‖)) := by
      have harg_le : lam * r t ≤ lam * r 0 + t * (lam * ‖y‖) := by
        nlinarith [mul_le_mul_of_nonneg_left hr_le hlam]
      have h1 : Real.cosh (lam * r t) ≤ Real.cosh (lam * r 0 + t * (lam * ‖y‖)) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam (hr_pos t).le),
          abs_of_nonneg (by positivity)]
        exact harg_le
      exact h1.trans (cosh_add_le_cosh_mul_exp (by positivity))
    calc g'' t ≤ lam ^ 2 * Real.cosh (lam * r t) * d := hg''1
      _ ≤ lam ^ 2 * (Real.cosh (lam * r 0) * Real.exp (t * (lam * ‖y‖))) * d := by
          gcongr
      _ = lam ^ 2 * Real.cosh (lam * r 0) * Real.exp (t * (lam * ‖y‖)) * d := by ring
  have hint_le : ∫ t in (0 : ℝ)..1, (1 - t) * g'' t ≤
      Real.cosh (lam * r 0) * bennettPhi (lam * ‖y‖) := by
    have hrhs_cont : Continuous fun t : ℝ ↦
        Real.cosh (lam * r 0) * ((lam * ‖y‖) ^ 2 * ((1 - t) * Real.exp (t * (lam * ‖y‖)))) := by
      fun_prop
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hg''_cont.intervalIntegrable 0 1) (hrhs_cont.intervalIntegrable 0 1) fun t ht ↦ ?_
    · refine hmono.trans_eq ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← bennettPhi_eq_sq_mul_intervalIntegral (lam * ‖y‖)]
    · have ht0 : 0 ≤ t := ht.1
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      calc (1 - t) * g'' t
          ≤ (1 - t) * (lam ^ 2 * Real.cosh (lam * r 0) * Real.exp (t * (lam * ‖y‖)) * d) :=
            mul_le_mul_of_nonneg_left (hg''_le t ht0) h1t
        _ = Real.cosh (lam * r 0) *
              ((lam * ‖y‖) ^ 2 * ((1 - t) * Real.exp (t * (lam * ‖y‖)))) := by
            dsimp only [d]; ring
  have hg1 : g 1 = Real.cosh (lam * Real.sqrt (‖x + y‖ ^ 2 + δ ^ 2)) := by
    dsimp only [g, r]
    rw [← hq_eq 1, one_smul]
  have hg0 : g 0 = Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) := by
    dsimp only [g, r]
    rw [← hq_eq 0, zero_smul, add_zero]
  have hg'0 : g' 0 = ⟪(lam * Real.sinh (lam * Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) /
      Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) • x, y⟫_ℝ := by
    have hr0 : r 0 = Real.sqrt (‖x‖ ^ 2 + δ ^ 2) := by
      dsimp only [r]
      rw [← hq_eq 0, zero_smul, add_zero]
    rw [real_inner_smul_left]
    dsimp only [g', u]
    rw [hr0]
    simp only [mul_zero, add_zero, c]
    ring
  have hsub : Haux 1 - Haux 0 = g 1 - g 0 - g' 0 := by
    dsimp only [Haux]
    ring
  rw [hftc, hsub] at hint_le
  have hr0_eq : r 0 = Real.sqrt (‖x‖ ^ 2 + δ ^ 2) := by
    dsimp only [r]
    rw [← hq_eq 0, zero_smul, add_zero]
  rw [hg1, hg0, hg'0, hr0_eq] at hint_le
  linarith

/-- Quadratic Bennett remainder bound for `x ↦ cosh (lam * √(‖x‖ ^ 2 + δ ^ 2))` when `‖y‖ ≤ b`:
for `lam ≥ 0`, `δ > 0`, `b > 0`, and `‖y‖ ≤ b`,
`cosh (lam * √(‖x + y‖ ^ 2 + δ ^ 2)) ≤ cosh (lam * √(‖x‖ ^ 2 + δ ^ 2)) + ⟪grad, y⟫_ℝ +`
`(bennettPhi (lam * b) / b ^ 2) * cosh (lam * √(‖x‖ ^ 2 + δ ^ 2)) * ‖y‖ ^ 2`. -/
theorem cosh_mul_sqrt_norm_add_sq_le_bennettPhi {lam δ b : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (hb : 0 < b) (x : H) {y : H} (hy : ‖y‖ ≤ b) :
    Real.cosh (lam * Real.sqrt (‖x + y‖ ^ 2 + δ ^ 2)) ≤
      Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) +
        ⟪(lam * Real.sinh (lam * Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) /
          Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) • x, y⟫_ℝ +
        (bennettPhi (lam * b) / b ^ 2) *
          Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) * ‖y‖ ^ 2 := by
  have h1 := cosh_mul_sqrt_norm_add_sq_le hlam hδ x y
  have h2 := bennettPhi_mul_le_div_sq_mul_bennettPhi hb hlam hy
  have hmul := mul_le_mul_of_nonneg_left h2
    (Real.cosh_pos (lam * Real.sqrt (‖x‖ ^ 2 + δ ^ 2))).le
  have halg : Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) *
      ((‖y‖ ^ 2 / b ^ 2) * bennettPhi (lam * b)) =
      (bennettPhi (lam * b) / b ^ 2) *
        Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) * ‖y‖ ^ 2 := by ring
  linarith

end HyperbolicRadial

end ProbabilityTheory

namespace MeasureTheory

/-! ### 2. Conditional Inner-Product Orthogonality -/

section CondExpInner

/-- Conditional orthogonality of a bounded `m`-strongly measurable Hilbert-space vector field `c`
against an integrable random vector `D` satisfying `μ[D | m] =ᵐ[μ] 0`:
`μ[fun ω ↦ ⟪c ω, D ω⟫_ℝ | m] =ᵐ[μ] 0`. -/
theorem condExp_inner_eq_zero_of_condExp_eq_zero {Ω H : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hm : m ≤ m0) {c D : Ω → H} (hc : StronglyMeasurable[m] c) {C : ℝ}
    (hc_bd : ∀ᵐ ω ∂μ, ‖c ω‖ ≤ C) (hD_int : Integrable D μ) (hD_cond : μ[D | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ⟪c ω, D ω⟫_ℝ | m] =ᵐ[μ] 0 := by
  have hinner_int : Integrable (fun ω ↦ (innerSL ℝ) (c ω) (D ω)) μ := by
    refine (hD_int.norm.const_mul C).mono'
      (((hc.mono hm).aestronglyMeasurable).inner hD_int.aestronglyMeasurable) ?_
    filter_upwards [hc_bd] with ω hω
    change |⟪c ω, D ω⟫_ℝ| ≤ C * ‖D ω‖
    exact (abs_real_inner_le_norm (c ω) (D ω)).trans
      (mul_le_mul_of_nonneg_right hω (norm_nonneg (D ω)))
  have hpull : μ[fun ω ↦ ⟪c ω, D ω⟫_ℝ | m] =ᵐ[μ] fun ω ↦ ⟪c ω, μ[D | m] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hc hinner_int hD_int
  filter_upwards [hpull, hD_cond] with ω hp hz
  rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]

end CondExpInner

/-! ### 3. Pinelis Exponential Supermartingale and Maximal Inequalities -/

section HilbertMartingaleConcentration

private lemma ae_norm_sub_zero_le_of_increment_le {Ω H : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup H] {M : ℕ → Ω → H} {b : ℝ} {R : ℕ}
    (hb : ∀ k < R, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b) :
    ∀ m ≤ R, ∀ᵐ ω ∂μ, ‖M m ω - M 0 ω‖ ≤ (m : ℝ) * b := fun m hm ↦ by
  induction m with
  | zero => exact .of_forall fun ω ↦ by simp
  | succ j ih =>
    filter_upwards [ih (by omega), hb j (by omega)] with ω h1 h2
    push_cast
    have htri : ‖M (j + 1) ω - M 0 ω‖ ≤ ‖M j ω - M 0 ω‖ + ‖M (j + 1) ω - M j ω‖ := by
      simpa only [sub_add_sub_cancel'] using norm_add_le (M j ω - M 0 ω) (M (j + 1) ω - M j ω)
    linarith

private lemma pinelis_supermartingale_tilt_bound {Ω H : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → H} (hM : Martingale M ℱ μ)
    {v : ℕ → Ω → ℝ} {b V lam δ t : ℝ} {R : ℕ} (hb0 : 0 < b) (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (ht : 0 ≤ t)
    (hb : ∀ k < R, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b)
    (hv_sm : ∀ k < R, StronglyMeasurable[ℱ k] (v k))
    (hv_nn : ∀ k < R, ∀ ω, 0 ≤ v k ω)
    (hv_le : ∀ k < R, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤ v k ω)
    (hsumV : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range R, v k ω ≤ V) :
    μ.real {ω | ∃ k ≤ R, t ≤ ‖M k ω - M 0 ω‖} ≤
      2 * Real.cosh (lam * δ) * Real.exp (-lam * t + (bennettPhi (lam * b) / b ^ 2) * V) := by
  set ψ : ℝ := bennettPhi (lam * b) / b ^ 2
  have hψ_nn : 0 ≤ ψ := div_nonneg (bennettPhi_nonneg _) (sq_nonneg b)
  let A : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range (min k R), v j ω
  have hA_sm (k : ℕ) : StronglyMeasurable[ℱ k] (A k) :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hv_sm j (lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_right k R))).mono
        (ℱ.mono (le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_left k R))))
  have hA_nn (k : ℕ) (ω : Ω) : 0 ≤ A k ω := Finset.sum_nonneg fun j hj ↦
    hv_nn j (lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_right k R)) ω
  let Z : ℕ → Ω → ℝ := fun k ω ↦
    Real.exp (-ψ * A k ω) * pinelisCosh lam δ (M (min k R) ω - M 0 ω)
  have hZ_nn (k : ℕ) (ω : Ω) : 0 ≤ Z k ω :=
    mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  have hX_sm (k : ℕ) : StronglyMeasurable[ℱ k] (fun ω ↦ M (min k R) ω - M 0 ω) :=
    ((hM.stronglyAdapted (min k R)).mono (ℱ.mono (min_le_left k R))).sub
      ((hM.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le k)))
  have hZ_sm (k : ℕ) : StronglyMeasurable[ℱ k] (Z k) :=
    (Real.continuous_exp.comp_stronglyMeasurable ((hA_sm k).const_mul (-ψ))).mul
      ((continuous_pinelisCosh lam δ).comp_stronglyMeasurable (hX_sm k))
  have hZ_int (k : ℕ) : Integrable (Z k) μ := by
    let B : ℝ := Real.cosh (lam * Real.sqrt (((min k R : ℕ) * b) ^ 2 + δ ^ 2))
    refine Integrable.of_bound ((hZ_sm k).mono (ℱ.le k)).aestronglyMeasurable B ?_
    filter_upwards [ae_norm_sub_zero_le_of_increment_le hb (min k R) (min_le_right k R)]
      with ω hω
    have hnorm_le : ‖M (min k R) ω - M 0 ω‖ ^ 2 ≤ ((min k R : ℕ) * b) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hω 2
    have hrad_le : pinelisRadius δ (M (min k R) ω - M 0 ω) ≤
        Real.sqrt (((min k R : ℕ) * b) ^ 2 + δ ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add hnorm_le le_rfl)
    have hcosh_le : pinelisCosh lam δ (M (min k R) ω - M 0 ω) ≤ B := by
      dsimp only [pinelisCosh, B]
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam (pinelisRadius_pos hδ _).le),
        abs_of_nonneg (mul_nonneg hlam (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left hrad_le hlam
    have hexp_le : Real.exp (-ψ * A k ω) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hψ_nn) (hA_nn k ω))
    rw [Real.norm_of_nonneg (hZ_nn k ω)]
    calc Real.exp (-ψ * A k ω) * pinelisCosh lam δ (M (min k R) ω - M 0 ω)
        ≤ 1 * B := mul_le_mul hexp_le hcosh_le (Real.cosh_pos _).le zero_le_one
      _ = B := one_mul B
  have hZ_super : Supermartingale Z ℱ μ := by
    refine supermartingale_nat hZ_sm hZ_int fun k ↦ ?_
    by_cases hkR : k < R
    · have hmin1 : min (k + 1) R = k + 1 := min_eq_left hkR
      have hmin0 : min k R = k := min_eq_left hkR.le
      let Δ : Ω → H := fun ω ↦ M (k + 1) ω - M k ω
      let X : Ω → H := fun ω ↦ M k ω - M 0 ω
      let W : Ω → ℝ := fun ω ↦ Real.exp (-ψ * A (k + 1) ω)
      have hW_nn (ω : Ω) : 0 ≤ W ω := (Real.exp_pos _).le
      have hW_le (ω : Ω) : W ω ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hψ_nn) (hA_nn (k + 1) ω))
      have hW_sm : StronglyMeasurable[ℱ k] W := by
        have hA1_sm : StronglyMeasurable[ℱ k] (A (k + 1)) := by
          have : A (k + 1) = A k + v k := by
            ext ω; simp only [A, hmin1, hmin0, Pi.add_apply, Finset.sum_range_succ]
          rw [this]
          exact (hA_sm k).add (hv_sm k hkR)
        exact Real.continuous_exp.comp_stronglyMeasurable (hA1_sm.const_mul (-ψ))
      have hXk_sm : StronglyMeasurable[ℱ k] X := by
        simpa only [hmin0] using hX_sm k
      have hXk_bd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ (k : ℝ) * b :=
        ae_norm_sub_zero_le_of_increment_le hb k hkR.le
      let MPhi : ℝ := Real.cosh (lam * Real.sqrt (((k : ℝ) * b) ^ 2 + δ ^ 2))
      have hPhi_le : ∀ᵐ ω ∂μ, pinelisCosh lam δ (X ω) ≤ MPhi := by
        filter_upwards [hXk_bd] with ω hω
        dsimp only [pinelisCosh, MPhi]
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam (pinelisRadius_pos hδ _).le),
          abs_of_nonneg (mul_nonneg hlam (Real.sqrt_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hω 2) le_rfl)) hlam
      let T1 : Ω → ℝ := fun ω ↦ W ω * pinelisCosh lam δ (X ω)
      let c2 : Ω → H := fun ω ↦ W ω • pinelisGradCosh lam δ (X ω)
      let T2 : Ω → ℝ := fun ω ↦ ⟪c2 ω, Δ ω⟫_ℝ
      let c3 : Ω → ℝ := fun ω ↦ W ω * ψ * pinelisCosh lam δ (X ω)
      let T3 : Ω → ℝ := fun ω ↦ c3 ω * ‖Δ ω‖ ^ 2
      have hT1_sm : StronglyMeasurable[ℱ k] T1 :=
        hW_sm.mul ((continuous_pinelisCosh lam δ).comp_stronglyMeasurable hXk_sm)
      have hT1_int : Integrable T1 μ := by
        refine Integrable.of_bound ((hT1_sm.mono (ℱ.le k)).aestronglyMeasurable) MPhi ?_
        filter_upwards [hPhi_le] with ω hω
        change ‖W ω * pinelisCosh lam δ (X ω)‖ ≤ MPhi
        dsimp only [pinelisCosh]
        rw [Real.norm_of_nonneg
          (mul_nonneg (hW_nn ω) (Real.cosh_pos (lam * pinelisRadius δ (X ω))).le)]
        exact (mul_le_mul (hW_le ω) hω (Real.cosh_pos _).le zero_le_one).trans_eq (one_mul _)
      have hc2_sm : StronglyMeasurable[ℱ k] c2 :=
        hW_sm.smul ((continuous_pinelisGradCosh lam hδ).comp_stronglyMeasurable hXk_sm)
      have hc2_bd : ∀ᵐ ω ∂μ,
          ‖c2 ω‖ ≤ lam * Real.sinh (lam * Real.sqrt (((k : ℝ) * b) ^ 2 + δ ^ 2)) := by
        filter_upwards [hXk_bd] with ω hω
        have hr_le : pinelisRadius δ (X ω) ≤ Real.sqrt (((k : ℝ) * b) ^ 2 + δ ^ 2) :=
          Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hω 2) le_rfl)
        have hsinh_le : Real.sinh (lam * pinelisRadius δ (X ω)) ≤
            Real.sinh (lam * Real.sqrt (((k : ℝ) * b) ^ 2 + δ ^ 2)) :=
          Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hr_le hlam)
        rw [show c2 ω = W ω • pinelisGradCosh lam δ (X ω) from rfl, norm_smul,
          Real.norm_of_nonneg (hW_nn ω)]
        calc W ω * ‖pinelisGradCosh lam δ (X ω)‖
            ≤ 1 * (lam * Real.sinh (lam * pinelisRadius δ (X ω))) :=
              mul_le_mul (hW_le ω) (norm_pinelisGradCosh_le hlam hδ (X ω))
                (norm_nonneg _) zero_le_one
          _ ≤ lam * Real.sinh (lam * Real.sqrt (((k : ℝ) * b) ^ 2 + δ ^ 2)) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hsinh_le hlam
      have hΔ_int : Integrable Δ μ := (hM.integrable (k + 1)).sub (hM.integrable k)
      have hΔ_cond : μ[Δ | ℱ k] =ᵐ[μ] 0 := by
        have hMk_eq :=
          condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyAdapted k) (hM.integrable k)
        filter_upwards [condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k),
          hM.condExp_ae_eq (Nat.le_succ k)] with ω hsub h1
        change μ[M (k + 1) - M k | ℱ k] ω = 0
        rw [hsub, Pi.sub_apply, h1, hMk_eq, sub_self]
      have hT2_int : Integrable T2 μ := by
        refine (hΔ_int.norm.const_mul
          (lam * Real.sinh (lam * Real.sqrt (((k : ℝ) * b) ^ 2 + δ ^ 2)))).mono'
          (((hc2_sm.mono (ℱ.le k)).aestronglyMeasurable).inner hΔ_int.aestronglyMeasurable) ?_
        filter_upwards [hc2_bd] with ω hω
        change |⟪c2 ω, Δ ω⟫_ℝ| ≤ _
        exact (abs_real_inner_le_norm (c2 ω) (Δ ω)).trans
          (mul_le_mul_of_nonneg_right hω (norm_nonneg (Δ ω)))
      have hT2_cond : μ[T2 | ℱ k] =ᵐ[μ] 0 :=
        condExp_inner_eq_zero_of_condExp_eq_zero (ℱ.le k) hc2_sm hc2_bd hΔ_int hΔ_cond
      have hc3_sm : StronglyMeasurable[ℱ k] c3 :=
        (hW_sm.mul_const ψ).mul ((continuous_pinelisCosh lam δ).comp_stronglyMeasurable hXk_sm)
      have hΔ2_int : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) μ := by
        have hΔ_sm : StronglyMeasurable Δ := ((hM.stronglyAdapted (k + 1)).mono
          (ℱ.le (k + 1))).sub ((hM.stronglyAdapted k).mono (ℱ.le k))
        refine Integrable.of_bound (hΔ_sm.norm.pow 2).aestronglyMeasurable (b ^ 2) ?_
        filter_upwards [hb k hkR] with ω hω
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hω 2
      have hT3_int : Integrable T3 μ := by
        have hT3_sm : AEStronglyMeasurable T3 μ :=
          ((hc3_sm.mono (ℱ.le k)).aestronglyMeasurable).mul hΔ2_int.aestronglyMeasurable
        refine Integrable.of_bound hT3_sm (ψ * MPhi * b ^ 2) ?_
        filter_upwards [hPhi_le, hb k hkR] with ω hωPhi hωb
        have hc3_nn : 0 ≤ c3 ω := mul_nonneg (mul_nonneg (hW_nn ω) hψ_nn) (Real.cosh_pos _).le
        rw [Real.norm_of_nonneg (mul_nonneg hc3_nn (sq_nonneg _))]
        have hc3_le : c3 ω ≤ ψ * MPhi := by
          dsimp only [c3]
          calc W ω * ψ * pinelisCosh lam δ (X ω)
              ≤ 1 * ψ * MPhi := mul_le_mul (mul_le_mul_of_nonneg_right (hW_le ω) hψ_nn)
                  hωPhi (Real.cosh_pos _).le (mul_nonneg zero_le_one hψ_nn)
            _ = ψ * MPhi := by rw [one_mul]
        exact mul_le_mul hc3_le (pow_le_pow_left₀ (norm_nonneg _) hωb 2) (sq_nonneg _)
          (mul_nonneg hψ_nn (Real.cosh_pos _).le)
      have hpt : ∀ᵐ ω ∂μ, Z (k + 1) ω ≤ T1 ω + T2 ω + T3 ω := by
        filter_upwards [hb k hkR] with ω hω
        have hstep := cosh_mul_sqrt_norm_add_sq_le_bennettPhi hlam hδ hb0 (X ω) hω
        have hXadd : X ω + Δ ω = M (min (k + 1) R) ω - M 0 ω := by
          rw [hmin1]; dsimp only [X, Δ]; abel
        have hZ1 : Z (k + 1) ω = W ω * Real.cosh (lam * Real.sqrt (‖X ω + Δ ω‖ ^ 2 + δ ^ 2)) := by
          simp only [Z, W, hXadd, pinelisCosh, pinelisRadius]
        rw [hZ1]
        have hmul := mul_le_mul_of_nonneg_left hstep (hW_nn ω)
        have hrew : W ω * (Real.cosh (lam * Real.sqrt (‖X ω‖ ^ 2 + δ ^ 2)) +
            ⟪(lam * Real.sinh (lam * Real.sqrt (‖X ω‖ ^ 2 + δ ^ 2)) /
              Real.sqrt (‖X ω‖ ^ 2 + δ ^ 2)) • X ω, Δ ω⟫_ℝ +
            (bennettPhi (lam * b) / b ^ 2) *
              Real.cosh (lam * Real.sqrt (‖X ω‖ ^ 2 + δ ^ 2)) * ‖Δ ω‖ ^ 2) =
            T1 ω + T2 ω + T3 ω := by
          dsimp only [T1, T2, c2, T3, c3, ψ, pinelisCosh, pinelisGradCosh, pinelisRadius]
          simp_rw [real_inner_smul_left]
          ring
        exact hmul.trans_eq hrew
      have hcond_le := condExp_mono (m := ℱ k) (hZ_int (k + 1))
        ((hT1_int.add hT2_int).add hT3_int) hpt
      have hT1_cond : μ[T1 | ℱ k] = T1 :=
        condExp_of_stronglyMeasurable (ℱ.le k) hT1_sm hT1_int
      have hT3_pull := condExp_mul_of_stronglyMeasurable_left hc3_sm hT3_int hΔ2_int
      filter_upwards [hcond_le,
        condExp_add (hT1_int.add hT2_int) hT3_int (ℱ k),
        condExp_add hT1_int hT2_int (ℱ k),
        hT2_cond, hT3_pull, hv_le k hkR] with ω hle hadd1 hadd2 h0 hpull hvω
      have hc3_nn : 0 ≤ c3 ω := mul_nonneg (mul_nonneg (hW_nn ω) hψ_nn) (Real.cosh_pos _).le
      have hT3_eq : (c3 * fun ω' ↦ ‖Δ ω'‖ ^ 2) = T3 := rfl
      have h1 : μ[Z (k + 1) | ℱ k] ω ≤ T1 ω + c3 ω * v k ω := by
        have hle' : μ[Z (k + 1) | ℱ k] ω ≤ μ[(T1 + T2) + T3 | ℱ k] ω := hle
        have hpull' : μ[c3 * fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω =
            c3 ω * μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω := hpull
        rw [show μ[(T1 + T2) + T3 | ℱ k] ω = μ[T1 + T2 | ℱ k] ω + μ[T3 | ℱ k] ω from hadd1,
          show μ[T1 + T2 | ℱ k] ω = μ[T1 | ℱ k] ω + μ[T2 | ℱ k] ω from hadd2,
          hT1_cond, show μ[T2 | ℱ k] ω = 0 from h0, add_zero, ← hT3_eq, hpull'] at hle'
        exact hle'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvω hc3_nn))
      have hT1_nn : 0 ≤ T1 ω := mul_nonneg (hW_nn ω) (Real.cosh_pos _).le
      have h2 : T1 ω + c3 ω * v k ω = T1 ω * (1 + ψ * v k ω) := by
        dsimp only [T1, c3]; ring
      have h3 : T1 ω * (1 + ψ * v k ω) ≤ T1 ω * Real.exp (ψ * v k ω) :=
        mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (ψ * v k ω)]) hT1_nn
      have h4 : T1 ω * Real.exp (ψ * v k ω) = Z k ω := by
        have hA1 : A (k + 1) ω = A k ω + v k ω := by
          simp only [A, hmin1, hmin0, Finset.sum_range_succ]
        dsimp only [T1, Z, W, X]
        rw [hmin0, hA1]
        calc Real.exp (-ψ * (A k ω + v k ω)) * pinelisCosh lam δ (M k ω - M 0 ω) *
              Real.exp (ψ * v k ω)
            = (Real.exp (-ψ * (A k ω + v k ω)) * Real.exp (ψ * v k ω)) *
                pinelisCosh lam δ (M k ω - M 0 ω) := by ring
          _ = Real.exp (-ψ * A k ω) * pinelisCosh lam δ (M k ω - M 0 ω) := by
              rw [← Real.exp_add]; congr 2; ring
      exact h1.trans (h2.trans_le (h3.trans_eq h4))
    · have heq : Z (k + 1) = Z k := by
        ext ω
        simp only [Z, A, min_eq_right (show R ≤ k + 1 by omega), min_eq_right (show R ≤ k by omega)]
      rw [heq]
      exact (condExp_of_stronglyMeasurable (ℱ.le k) (hZ_sm k) (hZ_int k)).eventuallyEq.le
  let l : ℝ := (1 / 2 : ℝ) * Real.exp (lam * t - ψ * V)
  have hl : 0 < l := by positivity
  let E : Set Ω := {ω | ∃ k ≤ R, l ≤ Z k ω}
  have hE_meas : MeasurableSet E := by
    have : E = ⋃ k ∈ Finset.range (R + 1), {ω | l ≤ Z k ω} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
        exists_prop]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ ↦
      measurableSet_le measurable_const ((hZ_sm k).mono (ℱ.le k)).measurable
  let τ : Ω → WithTop ℕ := fun ω ↦ (hittingBtwn Z (Set.Ici l) 0 R ω : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hZ_super.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hbdd : ∀ ω, τ ω ≤ R := fun ω ↦ WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hneg_τ : stoppedValue (-Z) τ = -stoppedValue Z τ := by
    ext ω; simp only [stoppedValue, Pi.neg_apply]
  have host : ∫ ω, stoppedValue Z τ ω ∂μ ≤ ∫ ω, Z 0 ω ∂μ := by
    have h := hZ_super.neg.expected_stoppedValue_mono
      (isStoppingTime_const ℱ (0 : ℕ)) hτ (fun _ ↦ bot_le) hbdd
    simp only [stoppedValue_const, hneg_τ, Pi.neg_apply] at h
    rwa [integral_neg, integral_neg, neg_le_neg_iff] at h
  have hint_τ : Integrable (stoppedValue Z τ) μ := by
    have h := hZ_super.neg.integrable_stoppedValue hτ hbdd
    rw [hneg_τ] at h
    exact integrable_neg_iff.mp h
  have hville : μ.real E ≤ Real.cosh (lam * δ) / l := by
    have hle := integral_mono ((integrable_const l).indicator hE_meas) hint_τ fun ω ↦ by
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        rcases hω with ⟨k, hkR, hlk⟩
        exact stoppedValue_hittingBtwn_mem (u := Z) (s := Set.Ici l) (n := 0) (m := R)
          ⟨k, ⟨Nat.zero_le k, hkR⟩, hlk⟩
      · rw [Set.indicator_of_notMem hω]
        exact hZ_nn _ ω
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm] at hle
    have hZ0 : ∫ ω, Z 0 ω ∂μ = Real.cosh (lam * δ) := by
      have : Z 0 = fun _ ↦ Real.cosh (lam * δ) := by
        ext ω
        simp only [Z, A, pinelisCosh, pinelisRadius, Nat.zero_le, min_eq_left,
          Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, sub_self, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.sqrt_sq hδ.le,
          one_mul]
      rw [this, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [le_div_iff₀ hl, mul_comm]
    exact (hle.trans host).trans_eq hZ0
  have hsub : {ω | ∃ k ≤ R, t ≤ ‖M k ω - M 0 ω‖} ⊆
      E ∪ {ω | ¬ ∑ j ∈ Finset.range R, v j ω ≤ V} := by
    rintro ω ⟨k, hkR, hMk⟩
    by_cases hVω : ∑ j ∈ Finset.range R, v j ω ≤ V
    · left
      refine ⟨k, hkR, ?_⟩
      have hAk : A k ω ≤ V := (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (min_le_right k R))
        fun j hj _ ↦ hv_nn j (Finset.mem_range.mp hj) ω).trans hVω
      have hrad : t ≤ pinelisRadius δ (M (min k R) ω - M 0 ω) := by
        rw [min_eq_left hkR]
        exact hMk.trans (norm_le_pinelisRadius δ _)
      have hcosh : Real.exp (lam * t) / 2 ≤ pinelisCosh lam δ (M (min k R) ω - M 0 ω) := by
        refine (exp_div_two_le_cosh (lam * t)).trans ?_
        dsimp only [pinelisCosh]
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam ht),
          abs_of_nonneg (mul_nonneg hlam (pinelisRadius_pos hδ _).le)]
        exact mul_le_mul_of_nonneg_left hrad hlam
      have hexp : Real.exp (-ψ * V) ≤ Real.exp (-ψ * A k ω) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left hAk hψ_nn
      calc l = Real.exp (-ψ * V) * (Real.exp (lam * t) / 2) := by
            dsimp only [l]; rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ Real.exp (-ψ * A k ω) * pinelisCosh lam δ (M (min k R) ω - M 0 ω) :=
            mul_le_mul hexp hcosh (by positivity) (Real.exp_pos _).le
        _ = Z k ω := rfl
    · exact Or.inr hVω
  have hnull : μ.real {ω | ¬ ∑ j ∈ Finset.range R, v j ω ≤ V} = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp hsumV
  calc μ.real {ω | ∃ k ≤ R, t ≤ ‖M k ω - M 0 ω‖}
      ≤ μ.real E + μ.real {ω | ¬ ∑ j ∈ Finset.range R, v j ω ≤ V} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.cosh (lam * δ) / l := by rw [hnull, add_zero]; exact hville
    _ = 2 * Real.cosh (lam * δ) * Real.exp (-lam * t + ψ * V) := by
        dsimp only [l]
        rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg]
        ring_nf

/-- **Exponential tilt bound for Hilbert-space martingales**: for a Hilbert-space martingale `M`
on a probability space with increments `‖M (k + 1) - M k‖ ≤ b` a.s. (`0 < b`) and adapted
nonnegative variance envelopes `v k` satisfying
`μ[‖M (k + 1) - M k‖ ^ 2 | ℱ k] ≤ᵐ[μ] v k` and `∑ k < R, v k ≤ᵐ[μ] V`, for every `lam ≥ 0` and
`t ≥ 0`:
`μ.real {ω | ∃ k ≤ R, t ≤ ‖M k ω - M 0 ω‖} ≤`
`2 * exp (-lam * t + (bennettPhi (lam * b) / b ^ 2) * V)`. -/
theorem Martingale.measureReal_exists_le_norm_sub_zero_ge_le_exp_bennettPhi
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → H} (hM : Martingale M ℱ μ)
    {v : ℕ → Ω → ℝ} {b V lam t : ℝ} {R : ℕ} (hb0 : 0 < b) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (hb : ∀ k < R, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b)
    (hv_sm : ∀ k < R, StronglyMeasurable[ℱ k] (v k))
    (hv_nn : ∀ k < R, ∀ ω, 0 ≤ v k ω)
    (hv_le : ∀ k < R, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤ v k ω)
    (hsumV : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range R, v k ω ≤ V) :
    μ.real {ω | ∃ k ≤ R, t ≤ ‖M k ω - M 0 ω‖} ≤
      2 * Real.exp (-lam * t + (bennettPhi (lam * b) / b ^ 2) * V) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrhs_lim : Tendsto
      (fun n ↦ 2 * Real.cosh (lam * δ n) *
        Real.exp (-lam * t + (bennettPhi (lam * b) / b ^ 2) * V))
      atTop (𝓝 (2 * Real.exp (-lam * t + (bennettPhi (lam * b) / b ^ 2) * V))) := by
    have hcosh : Tendsto (fun n ↦ Real.cosh (lam * δ n)) atTop (𝓝 (Real.cosh (lam * 0))) :=
      (Real.continuous_cosh.tendsto _).comp (tendsto_const_nhds.mul hδ_lim)
    simpa using (tendsto_const_nhds.mul hcosh).mul tendsto_const_nhds
  exact ge_of_tendsto hrhs_lim (.of_forall fun n ↦
    pinelis_supermartingale_tilt_bound hM hb0 hlam (hδ_pos n) ht hb hv_sm hv_nn hv_le hsumV)

/-- **Pinelis maximal Bennett inequality for Hilbert-space martingales**: for a martingale `M` in a
real Hilbert space on a probability space with increments bounded by `‖M (k + 1) - M k‖ ≤ b` a.s.
(`0 < b`) and adapted nonnegative variance envelopes `v k` satisfying
`μ[‖M (k + 1) - M k‖ ^ 2 | ℱ k] ≤ᵐ[μ] v k` and `∑ k < R, v k ≤ᵐ[μ] V` (`0 < V`), for every
`t ≥ 0`:
`μ.real {ω | ∃ k ≤ R, t ≤ ‖M k ω - M 0 ω‖} ≤ 2 * exp (-(V / b ^ 2) * bennettRate (b * t / V))`. -/
theorem Martingale.measureReal_exists_le_norm_sub_zero_ge_le_bennett
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → H} (hM : Martingale M ℱ μ)
    {v : ℕ → Ω → ℝ} {b V t : ℝ} {R : ℕ} (hb0 : 0 < b) (hV : 0 < V) (ht : 0 ≤ t)
    (hb : ∀ k < R, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b)
    (hv_sm : ∀ k < R, StronglyMeasurable[ℱ k] (v k))
    (hv_nn : ∀ k < R, ∀ ω, 0 ≤ v k ω)
    (hv_le : ∀ k < R, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤ v k ω)
    (hsumV : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range R, v k ω ≤ V) :
    μ.real {ω | ∃ k ≤ R, t ≤ ‖M k ω - M 0 ω‖} ≤
      2 * Real.exp (-(V / b ^ 2) * bennettRate (b * t / V)) := by
  set u : ℝ := b * t / V
  have hu : 0 ≤ u := by positivity
  set lam : ℝ := b⁻¹ * Real.log (1 + u)
  have hlam : 0 ≤ lam := mul_nonneg (inv_nonneg.mpr hb0.le) (Real.log_nonneg (by linarith))
  refine (hM.measureReal_exists_le_norm_sub_zero_ge_le_exp_bennettPhi
    hb0 hlam ht hb hv_sm hv_nn hv_le hsumV).trans_eq ?_
  congr 2
  have hlb : lam * b = Real.log (1 + u) := by
    dsimp only [lam]
    field_simp [hb0.ne']
  have hlt : lam * t = (V / b ^ 2) * (Real.log (1 + u) * u) := by
    dsimp only [lam, u]
    field_simp [hb0.ne', hV.ne']
  have hdual := mul_sub_bennettPhi_log_one_add (u := u) (by linarith)
  rw [hlb, neg_mul, hlt, ← hdual]
  ring

/-- **Pinelis maximal Bernstein inequality for Hilbert-space martingales**: for a martingale `M` in
a real Hilbert space on a probability space with increments `‖M (k + 1) - M k‖ ≤ b` a.s.
(`0 ≤ b`) and adapted nonnegative variance envelopes `v k` satisfying
`μ[‖M (k + 1) - M k‖ ^ 2 | ℱ k] ≤ᵐ[μ] v k` and `∑ k < R, v k ≤ᵐ[μ] V` (`0 ≤ V`), for every
`t ≥ 0` with `0 < V + b * t / 3`:
`μ.real {ω | ∃ k ≤ R, t ≤ ‖M k ω - M 0 ω‖} ≤ 2 * exp (-t ^ 2 / (2 * (V + b * t / 3)))`. -/
theorem Martingale.measureReal_exists_le_norm_sub_zero_ge_le_bernstein
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → H} (hM : Martingale M ℱ μ)
    {v : ℕ → Ω → ℝ} {b V t : ℝ} {R : ℕ} (hb0 : 0 ≤ b) (hV : 0 ≤ V) (ht : 0 ≤ t)
    (hD : 0 < V + b * t / 3)
    (hb : ∀ k < R, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b)
    (hv_sm : ∀ k < R, StronglyMeasurable[ℱ k] (v k))
    (hv_nn : ∀ k < R, ∀ ω, 0 ≤ v k ω)
    (hv_le : ∀ k < R, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤ v k ω)
    (hsumV : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range R, v k ω ≤ V) :
    μ.real {ω | ∃ k ≤ R, t ≤ ‖M k ω - M 0 ω‖} ≤
      2 * Real.exp (-t ^ 2 / (2 * (V + b * t / 3))) := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbound (n : ℕ) : μ.real {ω | ∃ k ≤ R, t ≤ ‖M k ω - M 0 ω‖} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((V + ε n) + (b + ε n) * t / 3))) := by
    have hb_pos : 0 < b + ε n := by linarith [hε_pos n]
    have hV_pos : 0 < V + ε n := by linarith [hε_pos n]
    have hben := hM.measureReal_exists_le_norm_sub_zero_ge_le_bennett hb_pos hV_pos ht
      (fun k hk ↦ (hb k hk).mono fun ω hω ↦ by linarith [hε_pos n])
      hv_sm hv_nn hv_le (hsumV.mono fun ω hω ↦ by linarith [hε_pos n])
    exact hben.trans (mul_le_mul_of_nonneg_left
      (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hV_pos ht) zero_le_two)
  have hden_ne : 2 * (V + b * t / 3) ≠ 0 := by linarith
  have hden_lim : Tendsto (fun n ↦ 2 * ((V + ε n) + (b + ε n) * t / 3))
      atTop (𝓝 (2 * (V + b * t / 3))) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_const_nhds.add hε_lim).add
        (((tendsto_const_nhds.add hε_lim).mul tendsto_const_nhds).div_const 3))
  have hrhs_lim : Tendsto
      (fun n ↦ 2 * Real.exp (-t ^ 2 / (2 * ((V + ε n) + (b + ε n) * t / 3))))
      atTop (𝓝 (2 * Real.exp (-t ^ 2 / (2 * (V + b * t / 3))))) :=
    tendsto_const_nhds.mul
      ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.div hden_lim hden_ne))
  exact ge_of_tendsto hrhs_lim (.of_forall hbound)

private lemma quantile_le_bernstein_exponent {b V x : ℝ} (hb0 : 0 ≤ b) (hV : 0 ≤ V)
    (hbV : 0 < b ∨ 0 < V) (hx_pos : 0 < x) :
    let t := Real.sqrt (2 * V * x) + (2 / 3 : ℝ) * b * x
    0 < V + b * t / 3 ∧ x ≤ t ^ 2 / (2 * (V + b * t / 3)) := by
  intro t
  set s : ℝ := Real.sqrt (2 * V * x)
  set c : ℝ := (2 / 3 : ℝ) * b * x
  have ht_eq : t = s + c := rfl
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hs2 : s ^ 2 = 2 * V * x := Real.sq_sqrt (by positivity)
  have ht_pos : 0 < t := by
    rw [ht_eq]
    rcases hbV with hb_pos | hV_pos
    · have hc_pos : 0 < c := by dsimp only [c]; positivity
      linarith
    · have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      linarith
  have hD_pos : 0 < V + b * t / 3 := by
    rcases hbV with hb_pos | hV_pos
    · have : 0 < b * t / 3 := by positivity
      linarith
    · have : 0 ≤ b * t / 3 := by positivity
      linarith
  refine ⟨hD_pos, ?_⟩
  rw [le_div_iff₀ (by positivity : 0 < 2 * (V + b * t / 3))]
  have hdiff : t ^ 2 - x * (2 * (V + b * t / 3)) = s * c := by
    rw [ht_eq]
    dsimp only [c]
    linear_combination hs2
  nlinarith [mul_nonneg hs_nn hc_nn]

/-- **Pinelis maximal quantile inequality for Hilbert-space martingales**: for a martingale `M`
in a real Hilbert space on a probability space with increments `‖M (k + 1) - M k‖ ≤ b` a.s.
(`0 ≤ b`) and adapted nonnegative variance envelopes `v k` satisfying
`μ[‖M (k + 1) - M k‖ ^ 2 | ℱ k] ≤ᵐ[μ] v k` and `∑ k < R, v k ≤ᵐ[μ] V` (`0 ≤ V`), for every
`x ≥ 0`:
`μ.real {ω | ∃ k ≤ R, √(2 * V * x) + (2 / 3) * b * x < ‖M k ω - M 0 ω‖} ≤ 2 * exp (-x)`. -/
theorem Martingale.measureReal_exists_le_norm_sub_zero_gt_sqrt_add_le
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → H} (hM : Martingale M ℱ μ)
    {v : ℕ → Ω → ℝ} {b V x : ℝ} {R : ℕ} (hb0 : 0 ≤ b) (hV : 0 ≤ V) (hx : 0 ≤ x)
    (hb : ∀ k < R, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b)
    (hv_sm : ∀ k < R, StronglyMeasurable[ℱ k] (v k))
    (hv_nn : ∀ k < R, ∀ ω, 0 ≤ v k ω)
    (hv_le : ∀ k < R, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤ v k ω)
    (hsumV : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range R, v k ω ≤ V) :
    μ.real {ω | ∃ k ≤ R,
        Real.sqrt (2 * V * x) + (2 / 3 : ℝ) * b * x < ‖M k ω - M 0 ω‖} ≤
      2 * Real.exp (-x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [mul_zero, Real.sqrt_zero, add_zero, neg_zero, Real.exp_zero, mul_one]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
  by_cases hbV : 0 < b ∨ 0 < V
  · set t : ℝ := Real.sqrt (2 * V * x) + (2 / 3 : ℝ) * b * x
    have ht : 0 ≤ t := by dsimp only [t]; positivity
    obtain ⟨hD_pos, hq⟩ := quantile_le_bernstein_exponent hb0 hV hbV hx_pos
    have hsub : {ω | ∃ k ≤ R, t < ‖M k ω - M 0 ω‖} ⊆
        {ω | ∃ k ≤ R, t ≤ ‖M k ω - M 0 ω‖} := fun _ ⟨k, hk, hlt⟩ ↦ ⟨k, hk, hlt.le⟩
    have hbern := hM.measureReal_exists_le_norm_sub_zero_ge_le_bernstein
      hb0 hV ht hD_pos hb hv_sm hv_nn hv_le hsumV
    refine (measureReal_mono hsub).trans (hbern.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rw [neg_div]
    exact neg_le_neg hq
  · push Not at hbV
    have hb_eq : b = 0 := le_antisymm hbV.1 hb0
    have hzero : ∀ᵐ ω ∂μ, ∀ k ≤ R, ‖M k ω - M 0 ω‖ ≤ 0 := by
      have hae : ∀ m ≤ R, ∀ᵐ ω ∂μ, ‖M m ω - M 0 ω‖ ≤ 0 := fun m hm ↦ by
        filter_upwards [ae_norm_sub_zero_le_of_increment_le hb m hm] with ω hω
        simpa [hb_eq] using hω
      filter_upwards [(Filter.eventually_all_finset (Finset.range (R + 1))).2 fun m hm ↦
        hae m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))] with ω hω k hk
      exact hω k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have hnull : μ.real {ω | ∃ k ≤ R,
        Real.sqrt (2 * V * x) + (2 / 3 : ℝ) * b * x < ‖M k ω - M 0 ω‖} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω ⟨k, hk, hgt⟩ ↦ ?_) (ae_iff.1 hzero)
      simp only [Set.mem_ofPred_eq, not_forall, not_le]
      exact ⟨k, hk, lt_of_le_of_lt (by positivity) hgt⟩
    rw [hnull]
    positivity

private def diffTruncSum {Ω H : Type*} [AddCommMonoid H]
    (Y : ℕ → Ω → H) (R k : ℕ) (ω : Ω) : H :=
  ∑ s ∈ Finset.range k, if s < R then Y s ω else 0

private lemma martingale_diffTruncSum {Ω H : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → H} {b : ℝ} {R : ℕ}
    (hY_sm : ∀ s < R, StronglyMeasurable[ℱ (s + 1)] (Y s))
    (hY_cond : ∀ s < R, μ[Y s | ℱ s] =ᵐ[μ] 0)
    (hb : ∀ s < R, ∀ᵐ ω ∂μ, ‖Y s ω‖ ≤ b) :
    Martingale (diffTruncSum Y R) ℱ μ := by
  let Y' : ℕ → Ω → H := fun s ω ↦ if s < R then Y s ω else 0
  have hY'_sm (s : ℕ) : StronglyMeasurable[ℱ (s + 1)] (Y' s) := by
    by_cases hs : s < R
    · have : Y' s = Y s := by ext ω; simp [Y', hs]
      rw [this]
      exact hY_sm s hs
    · have : Y' s = 0 := by ext ω; simp [Y', hs]
      rw [this]
      exact stronglyMeasurable_zero
  have hY'_int (s : ℕ) : Integrable (Y' s) μ := by
    by_cases hs : s < R
    · have : Y' s = Y s := by ext ω; simp [Y', hs]
      rw [this]
      exact Integrable.of_bound ((hY_sm s hs).mono (ℱ.le (s + 1))).aestronglyMeasurable b
        (hb s hs)
    · have : Y' s = 0 := by ext ω; simp [Y', hs]
      rw [this]
      exact integrable_zero _ _ _
  have hM_sm : StronglyAdapted ℱ (diffTruncSum Y R) := fun k ↦ by
    have : diffTruncSum Y R k = ∑ s ∈ Finset.range k, Y' s := by
      ext ω; simp only [diffTruncSum, Y', Finset.sum_apply]
    rw [this]
    exact Finset.stronglyMeasurable_sum _ fun s hs ↦
      (hY'_sm s).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))
  have hM_int (k : ℕ) : Integrable (diffTruncSum Y R k) μ := by
    have : diffTruncSum Y R k = ∑ s ∈ Finset.range k, Y' s := by
      ext ω; simp only [diffTruncSum, Y', Finset.sum_apply]
    rw [this]
    exact integrable_finsetSum' _ fun s _ ↦ hY'_int s
  refine martingale_nat hM_sm hM_int fun k ↦ ?_
  have hsplit : diffTruncSum Y R (k + 1) = diffTruncSum Y R k + Y' k := by
    ext ω; simp only [diffTruncSum, Y', Pi.add_apply, Finset.sum_range_succ]
  rw [hsplit]
  have hcond_Mk : μ[diffTruncSum Y R k | ℱ k] = diffTruncSum Y R k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hM_sm k) (hM_int k)
  have hcond_Y' : μ[Y' k | ℱ k] =ᵐ[μ] 0 := by
    by_cases hk : k < R
    · have : Y' k = Y k := by ext ω; simp [Y', hk]
      rw [this]
      exact hY_cond k hk
    · have : Y' k = 0 := by ext ω; simp [Y', hk]
      rw [this, condExp_zero]
  filter_upwards [condExp_add (hM_int k) (hY'_int k) (ℱ k), hcond_Y'] with ω hadd hz
  rw [hadd, Pi.add_apply, hcond_Mk, hz, Pi.zero_apply, add_zero]

private lemma diffTruncSum_sub_zero {Ω H : Type*} [NormedAddCommGroup H]
    (Y : ℕ → Ω → H) {R k : ℕ} (hk : k ≤ R) (ω : Ω) :
    diffTruncSum Y R k ω - diffTruncSum Y R 0 ω = ∑ s ∈ Finset.range k, Y s ω := by
  have h0 : diffTruncSum Y R 0 ω = 0 := by simp [diffTruncSum]
  rw [h0, sub_zero]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [lt_of_lt_of_le (Finset.mem_range.mp hs) hk]

private lemma diffTruncSum_succ_sub {Ω H : Type*} [NormedAddCommGroup H]
    (Y : ℕ → Ω → H) {R k : ℕ} (hk : k < R) (ω : Ω) :
    diffTruncSum Y R (k + 1) ω - diffTruncSum Y R k ω = Y k ω := by
  simp [diffTruncSum, Finset.sum_range_succ, hk]

private lemma ae_condExp_norm_sq_nonneg_range {Ω H : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup H] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → H} (R : ℕ) :
    let v : ℕ → Ω → ℝ := fun s ω ↦ max (μ[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω) 0
    (∀ s < R, StronglyMeasurable[ℱ s] (v s)) ∧
      (∀ s < R, ∀ ω, 0 ≤ v s ω) ∧
      (∀ s < R, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω ≤ v s ω) ∧
      ∀ {V : ℝ}, (∀ᵐ ω ∂μ, ∑ s ∈ Finset.range R, μ[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω ≤ V) →
        ∀ᵐ ω ∂μ, ∑ s ∈ Finset.range R, v s ω ≤ V := by
  intro v
  refine ⟨fun s _ ↦ ?_, fun s _ ω ↦ le_max_right _ _,
    fun s _ ↦ .of_forall fun ω ↦ le_max_left _ _, fun {V} hsumV ↦ ?_⟩
  · let _ : MeasurableSpace Ω := ℱ s
    exact stronglyMeasurable_condExp.sup stronglyMeasurable_const
  · have hnn : ∀ s ∈ Finset.range R,
        0 ≤ᵐ[μ] μ[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] := fun s _ ↦
      condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [(Filter.eventually_all_finset (Finset.range R)).2 hnn, hsumV] with ω hω hV
    have heq : ∑ s ∈ Finset.range R, v s ω =
        ∑ s ∈ Finset.range R, μ[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω :=
      Finset.sum_congr rfl fun s hs ↦ max_eq_left (hω s hs)
    linarith

/-- **Direct predictable-quadratic-variation quantile inequality for Hilbert-space martingales**:
envelope-free form of `Martingale.measureReal_exists_le_norm_sub_zero_gt_sqrt_add_le` assuming
directly that `∑ k ∈ Finset.range R, μ[‖M (k + 1) - M k‖ ^ 2 | ℱ k] ≤ V` almost surely. -/
theorem Martingale.measureReal_exists_le_norm_sub_zero_gt_sqrt_add_le_of_condExp
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → H} (hM : Martingale M ℱ μ)
    {b V x : ℝ} {R : ℕ} (hb0 : 0 ≤ b) (hV : 0 ≤ V) (hx : 0 ≤ x)
    (hb : ∀ k < R, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b)
    (hsumV : ∀ᵐ ω ∂μ,
      ∑ k ∈ Finset.range R, μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤ V) :
    μ.real {ω | ∃ k ≤ R,
        Real.sqrt (2 * V * x) + (2 / 3 : ℝ) * b * x < ‖M k ω - M 0 ω‖} ≤
      2 * Real.exp (-x) := by
  let Y : ℕ → Ω → H := fun k ω ↦ M (k + 1) ω - M k ω
  obtain ⟨hv_sm, hv_nn, hv_le, hv_sum⟩ :=
    ae_condExp_norm_sq_nonneg_range (ℱ := ℱ) (μ := μ) (Y := Y) R
  exact hM.measureReal_exists_le_norm_sub_zero_gt_sqrt_add_le hb0 hV hx hb
    hv_sm hv_nn hv_le (hv_sum hsumV)

/-- **Maximal quantile inequality for Hilbert-space martingale-difference sums (envelope form)**:
given adapted martingale differences `Y : ℕ → Ω → H` with `‖Y s‖ ≤ b` a.s. (`0 ≤ b`) and adapted
nonnegative variance envelopes `v s` summing to `≤ V` a.s. (`0 ≤ V`), for every `x ≥ 0`:
`μ.real {ω | ∃ k ≤ R, √(2 * V * x) + (2 / 3) * b * x < ‖∑ s ∈ Finset.range k, Y s ω‖} ≤`
`2 * exp (-x)`. -/
theorem measureReal_exists_sum_range_norm_gt_sqrt_add_le_of_envelope
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → H} {v : ℕ → Ω → ℝ} {b V x : ℝ} {R : ℕ}
    (hb0 : 0 ≤ b) (hV : 0 ≤ V) (hx : 0 ≤ x)
    (hY_sm : ∀ s < R, StronglyMeasurable[ℱ (s + 1)] (Y s))
    (hY_cond : ∀ s < R, μ[Y s | ℱ s] =ᵐ[μ] 0)
    (hb : ∀ s < R, ∀ᵐ ω ∂μ, ‖Y s ω‖ ≤ b)
    (hv_sm : ∀ s < R, StronglyMeasurable[ℱ s] (v s))
    (hv_nn : ∀ s < R, ∀ ω, 0 ≤ v s ω)
    (hv_le : ∀ s < R, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω ≤ v s ω)
    (hsumV : ∀ᵐ ω ∂μ, ∑ s ∈ Finset.range R, v s ω ≤ V) :
    μ.real {ω | ∃ k ≤ R,
        Real.sqrt (2 * V * x) + (2 / 3 : ℝ) * b * x < ‖∑ s ∈ Finset.range k, Y s ω‖} ≤
      2 * Real.exp (-x) := by
  have hM := martingale_diffTruncSum hY_sm hY_cond hb
  have hb' : ∀ k < R, ∀ᵐ ω ∂μ, ‖diffTruncSum Y R (k + 1) ω - diffTruncSum Y R k ω‖ ≤ b :=
    fun k hk ↦ by simpa only [diffTruncSum_succ_sub Y hk] using hb k hk
  have hv_le' : ∀ k < R, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ ‖diffTruncSum Y R (k + 1) ω' - diffTruncSum Y R k ω'‖ ^ 2 | ℱ k] ω ≤ v k ω :=
    fun k hk ↦ by simpa only [diffTruncSum_succ_sub Y hk] using hv_le k hk
  refine (measureReal_mono ?_).trans
    (hM.measureReal_exists_le_norm_sub_zero_gt_sqrt_add_le
      hb0 hV hx hb' hv_sm hv_nn hv_le' hsumV)
  rintro ω ⟨k, hkR, hgt⟩
  exact ⟨k, hkR, by simpa only [diffTruncSum_sub_zero Y hkR ω] using hgt⟩

/-- **Maximal quantile inequality for Hilbert-space martingale-difference sums**: given adapted
martingale differences `Y : ℕ → Ω → H` satisfying `StronglyMeasurable[ℱ (s + 1)] (Y s)`,
`μ[Y s | ℱ s] =ᵐ[μ] 0`, `‖Y s ω‖ ≤ b` a.s. (`0 ≤ b`), and predictable variance sum
`∑ s ∈ Finset.range R, μ[‖Y s‖ ^ 2 | ℱ s] ≤ V` a.s. (`0 ≤ V`), for every `x ≥ 0`:
`μ.real {ω | ∃ k ≤ R, √(2 * V * x) + (2 / 3) * b * x < ‖∑ s ∈ Finset.range k, Y s ω‖} ≤`
`2 * exp (-x)`. -/
theorem measureReal_exists_sum_range_norm_gt_sqrt_add_le
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → H} {b V x : ℝ} {R : ℕ}
    (hb0 : 0 ≤ b) (hV : 0 ≤ V) (hx : 0 ≤ x)
    (hY_sm : ∀ s < R, StronglyMeasurable[ℱ (s + 1)] (Y s))
    (hY_cond : ∀ s < R, μ[Y s | ℱ s] =ᵐ[μ] 0)
    (hb : ∀ s < R, ∀ᵐ ω ∂μ, ‖Y s ω‖ ≤ b)
    (hsumV : ∀ᵐ ω ∂μ, ∑ s ∈ Finset.range R, μ[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω ≤ V) :
    μ.real {ω | ∃ k ≤ R,
        Real.sqrt (2 * V * x) + (2 / 3 : ℝ) * b * x < ‖∑ s ∈ Finset.range k, Y s ω‖} ≤
      2 * Real.exp (-x) := by
  obtain ⟨hv_sm, hv_nn, hv_le, hv_sum⟩ :=
    ae_condExp_norm_sq_nonneg_range (ℱ := ℱ) (μ := μ) (Y := Y) R
  exact measureReal_exists_sum_range_norm_gt_sqrt_add_le_of_envelope hb0 hV hx
    hY_sm hY_cond hb hv_sm hv_nn hv_le (hv_sum hsumV)

/-- **Terminal quantile inequality for Hilbert-space martingale-difference sums (envelope form)**:
for adapted martingale differences `Y : ℕ → Ω → H` with `‖Y s‖ ≤ b` a.s. (`0 ≤ b`) and adapted
nonnegative variance envelopes `v s` summing to `≤ V` a.s. (`0 ≤ V`), for every `x ≥ 0`:
`μ.real {ω | √(2 * V * x) + (2 / 3) * b * x < ‖∑ s ∈ Finset.range R, Y s ω‖} ≤ 2 * exp (-x)`. -/
theorem measureReal_norm_sum_range_gt_sqrt_add_le_of_envelope
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → H} {v : ℕ → Ω → ℝ} {b V x : ℝ} {R : ℕ}
    (hb0 : 0 ≤ b) (hV : 0 ≤ V) (hx : 0 ≤ x)
    (hY_sm : ∀ s < R, StronglyMeasurable[ℱ (s + 1)] (Y s))
    (hY_cond : ∀ s < R, μ[Y s | ℱ s] =ᵐ[μ] 0)
    (hb : ∀ s < R, ∀ᵐ ω ∂μ, ‖Y s ω‖ ≤ b)
    (hv_sm : ∀ s < R, StronglyMeasurable[ℱ s] (v s))
    (hv_nn : ∀ s < R, ∀ ω, 0 ≤ v s ω)
    (hv_le : ∀ s < R, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω ≤ v s ω)
    (hsumV : ∀ᵐ ω ∂μ, ∑ s ∈ Finset.range R, v s ω ≤ V) :
    μ.real {ω | Real.sqrt (2 * V * x) + (2 / 3 : ℝ) * b * x <
        ‖∑ s ∈ Finset.range R, Y s ω‖} ≤
      2 * Real.exp (-x) := by
  refine (measureReal_mono ?_).trans
    (measureReal_exists_sum_range_norm_gt_sqrt_add_le_of_envelope hb0 hV hx
      hY_sm hY_cond hb hv_sm hv_nn hv_le hsumV)
  exact fun _ hω ↦ ⟨R, le_rfl, hω⟩

/-- **Terminal quantile inequality for Hilbert-space martingale-difference sums**: given adapted
martingale differences `Y : ℕ → Ω → H` satisfying `StronglyMeasurable[ℱ (s + 1)] (Y s)`,
`μ[Y s | ℱ s] =ᵐ[μ] 0`, `‖Y s ω‖ ≤ b` a.s. (`0 ≤ b`), and predictable variance sum
`∑ s ∈ Finset.range R, μ[‖Y s‖ ^ 2 | ℱ s] ≤ V` a.s. (`0 ≤ V`), for every `x ≥ 0`:
`μ.real {ω | √(2 * V * x) + (2 / 3) * b * x < ‖∑ s ∈ Finset.range R, Y s ω‖} ≤ 2 * exp (-x)`. -/
theorem measureReal_norm_sum_range_gt_sqrt_add_le
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → H} {b V x : ℝ} {R : ℕ}
    (hb0 : 0 ≤ b) (hV : 0 ≤ V) (hx : 0 ≤ x)
    (hY_sm : ∀ s < R, StronglyMeasurable[ℱ (s + 1)] (Y s))
    (hY_cond : ∀ s < R, μ[Y s | ℱ s] =ᵐ[μ] 0)
    (hb : ∀ s < R, ∀ᵐ ω ∂μ, ‖Y s ω‖ ≤ b)
    (hsumV : ∀ᵐ ω ∂μ, ∑ s ∈ Finset.range R, μ[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω ≤ V) :
    μ.real {ω | Real.sqrt (2 * V * x) + (2 / 3 : ℝ) * b * x <
        ‖∑ s ∈ Finset.range R, Y s ω‖} ≤
      2 * Real.exp (-x) := by
  refine (measureReal_mono ?_).trans
    (measureReal_exists_sum_range_norm_gt_sqrt_add_le hb0 hV hx hY_sm hY_cond hb hsumV)
  exact fun _ hω ↦ ⟨R, le_rfl, hω⟩

/-- **Maximal Bennett inequality for Hilbert-space martingale-difference sums**: for adapted
martingale differences `Y : ℕ → Ω → H` with `‖Y s‖ ≤ b` a.s. (`0 < b`) and predictable variance
sum `∑ s ∈ Finset.range R, μ[‖Y s‖ ^ 2 | ℱ s] ≤ V` a.s. (`0 < V`), for every `t ≥ 0`:
`μ.real {ω | ∃ k ≤ R, t ≤ ‖∑ s ∈ Finset.range k, Y s ω‖} ≤`
`2 * exp (-(V / b ^ 2) * bennettRate (b * t / V))`. -/
theorem measureReal_exists_sum_range_norm_ge_le_bennett
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → H} {b V t : ℝ} {R : ℕ}
    (hb0 : 0 < b) (hV : 0 < V) (ht : 0 ≤ t)
    (hY_sm : ∀ s < R, StronglyMeasurable[ℱ (s + 1)] (Y s))
    (hY_cond : ∀ s < R, μ[Y s | ℱ s] =ᵐ[μ] 0)
    (hb : ∀ s < R, ∀ᵐ ω ∂μ, ‖Y s ω‖ ≤ b)
    (hsumV : ∀ᵐ ω ∂μ, ∑ s ∈ Finset.range R, μ[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω ≤ V) :
    μ.real {ω | ∃ k ≤ R, t ≤ ‖∑ s ∈ Finset.range k, Y s ω‖} ≤
      2 * Real.exp (-(V / b ^ 2) * bennettRate (b * t / V)) := by
  have hM := martingale_diffTruncSum hY_sm hY_cond hb
  obtain ⟨hv_sm, hv_nn, hv_le, hv_sum⟩ :=
    ae_condExp_norm_sq_nonneg_range (ℱ := ℱ) (μ := μ) (Y := Y) R
  refine (measureReal_mono ?_).trans
    (hM.measureReal_exists_le_norm_sub_zero_ge_le_bennett hb0 hV ht
      (fun k hk ↦ by simpa only [diffTruncSum_succ_sub Y hk] using hb k hk)
      hv_sm hv_nn
      (fun k hk ↦ by simpa only [diffTruncSum_succ_sub Y hk] using hv_le k hk)
      (hv_sum hsumV))
  rintro ω ⟨k, hkR, hge⟩
  exact ⟨k, hkR, by simpa only [diffTruncSum_sub_zero Y hkR ω] using hge⟩

/-- **Maximal Bernstein inequality for Hilbert-space martingale-difference sums**: for adapted
martingale differences `Y : ℕ → Ω → H` with `‖Y s‖ ≤ b` a.s. (`0 ≤ b`) and predictable variance
sum `∑ s ∈ Finset.range R, μ[‖Y s‖ ^ 2 | ℱ s] ≤ V` a.s. (`0 ≤ V`), for every `t ≥ 0` with
`0 < V + b * t / 3`:
`μ.real {ω | ∃ k ≤ R, t ≤ ‖∑ s ∈ Finset.range k, Y s ω‖} ≤`
`2 * exp (-t ^ 2 / (2 * (V + b * t / 3)))`. -/
theorem measureReal_exists_sum_range_norm_ge_le_bernstein
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → H} {b V t : ℝ} {R : ℕ}
    (hb0 : 0 ≤ b) (hV : 0 ≤ V) (ht : 0 ≤ t) (hD : 0 < V + b * t / 3)
    (hY_sm : ∀ s < R, StronglyMeasurable[ℱ (s + 1)] (Y s))
    (hY_cond : ∀ s < R, μ[Y s | ℱ s] =ᵐ[μ] 0)
    (hb : ∀ s < R, ∀ᵐ ω ∂μ, ‖Y s ω‖ ≤ b)
    (hsumV : ∀ᵐ ω ∂μ, ∑ s ∈ Finset.range R, μ[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω ≤ V) :
    μ.real {ω | ∃ k ≤ R, t ≤ ‖∑ s ∈ Finset.range k, Y s ω‖} ≤
      2 * Real.exp (-t ^ 2 / (2 * (V + b * t / 3))) := by
  have hM := martingale_diffTruncSum hY_sm hY_cond hb
  obtain ⟨hv_sm, hv_nn, hv_le, hv_sum⟩ :=
    ae_condExp_norm_sq_nonneg_range (ℱ := ℱ) (μ := μ) (Y := Y) R
  refine (measureReal_mono ?_).trans
    (hM.measureReal_exists_le_norm_sub_zero_ge_le_bernstein hb0 hV ht hD
      (fun k hk ↦ by simpa only [diffTruncSum_succ_sub Y hk] using hb k hk)
      hv_sm hv_nn
      (fun k hk ↦ by simpa only [diffTruncSum_succ_sub Y hk] using hv_le k hk)
      (hv_sum hsumV))
  rintro ω ⟨k, hkR, hge⟩
  exact ⟨k, hkR, by simpa only [diffTruncSum_sub_zero Y hkR ω] using hge⟩

/-- **Terminal Bernstein inequality for Hilbert-space martingale-difference sums**: for adapted
martingale differences `Y : ℕ → Ω → H` with `‖Y s‖ ≤ b` a.s. (`0 ≤ b`) and predictable variance
sum `∑ s ∈ Finset.range R, μ[‖Y s‖ ^ 2 | ℱ s] ≤ V` a.s. (`0 ≤ V`), for every `t ≥ 0` with
`0 < V + b * t / 3`:
`μ.real {ω | t ≤ ‖∑ s ∈ Finset.range R, Y s ω‖} ≤ 2 * exp (-t ^ 2 / (2 * (V + b * t / 3)))`. -/
theorem measureReal_norm_sum_range_ge_le_bernstein
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → H} {b V t : ℝ} {R : ℕ}
    (hb0 : 0 ≤ b) (hV : 0 ≤ V) (ht : 0 ≤ t) (hD : 0 < V + b * t / 3)
    (hY_sm : ∀ s < R, StronglyMeasurable[ℱ (s + 1)] (Y s))
    (hY_cond : ∀ s < R, μ[Y s | ℱ s] =ᵐ[μ] 0)
    (hb : ∀ s < R, ∀ᵐ ω ∂μ, ‖Y s ω‖ ≤ b)
    (hsumV : ∀ᵐ ω ∂μ, ∑ s ∈ Finset.range R, μ[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω ≤ V) :
    μ.real {ω | t ≤ ‖∑ s ∈ Finset.range R, Y s ω‖} ≤
      2 * Real.exp (-t ^ 2 / (2 * (V + b * t / 3))) := by
  refine (measureReal_mono ?_).trans
    (measureReal_exists_sum_range_norm_ge_le_bernstein hb0 hV ht hD hY_sm hY_cond hb hsumV)
  exact fun _ hω ↦ ⟨R, le_rfl, hω⟩

end HilbertMartingaleConcentration

/-! ### 4. Nontrivial Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- **Non-vacuity witness for the Hilbert-space martingale Bennett, Bernstein, and quantile
inequalities**: on the nontrivial real Hilbert space `EuclideanSpace ℝ (Fin 2)` driven by `5`
independent `TauCeti.Probability.rademacherMeasure` increments spanning both coordinate axes,
all martingale-difference hypotheses hold with `b = 1` and `V = 5`, the threshold event has
strictly positive probability (`≥ 1 / 32`), and the quantile and Bernstein bounds yield strictly
nontrivial upper bounds `< 1`. -/
theorem exists_nontrivial_hilbert_martingale_bernstein_witness :
    ∃ (P : Measure (Fin 5 → ℝ))
      (ℱ : Filtration ℕ inferInstance)
      (Y : ℕ → (Fin 5 → ℝ) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure P ∧
        (∀ s < 5, StronglyMeasurable[ℱ (s + 1)] (Y s)) ∧
        (∀ s < 5, P[Y s | ℱ s] =ᵐ[P] 0) ∧
        (∀ s < 5, ∀ᵐ ω ∂P, ‖Y s ω‖ ≤ (1 : ℝ)) ∧
        (∀ᵐ ω ∂P, ∑ s ∈ Finset.range 5, P[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω ≤ (5 : ℝ)) ∧
        0 < P.real {ω | ∃ k ≤ 5,
          Real.sqrt (2 * 5 * 1) + (2 / 3 : ℝ) * 1 * 1 < ‖∑ s ∈ Finset.range k, Y s ω‖} ∧
        P.real {ω | ∃ k ≤ 5,
          Real.sqrt (2 * 5 * 1) + (2 / 3 : ℝ) * 1 * 1 < ‖∑ s ∈ Finset.range k, Y s ω‖} ≤
          2 * Real.exp (-1) ∧
        P.real {ω | ∃ k ≤ 5, (4 : ℝ) ≤ ‖∑ s ∈ Finset.range k, Y s ω‖} ≤
          2 * Real.exp (-(4 : ℝ) ^ 2 / (2 * (5 + 1 * 4 / 3))) ∧
        2 * Real.exp (-1 : ℝ) < 1 := by
  let P : Measure (Fin 5 → ℝ) :=
    Measure.pi (fun _ : Fin 5 ↦ TauCeti.Probability.rademacherMeasure)
  let proj : ℕ → (Fin 5 → ℝ) → (Fin 5 → ℝ) :=
    fun k ω i ↦ if (i : ℕ) < k then ω i else 0
  have hproj_meas (k : ℕ) : Measurable (proj k) :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : (i : ℕ) < k
      · simpa only [proj, hi, ↓reduceIte] using measurable_pi_apply i
      · simpa only [proj, hi, ↓reduceIte] using measurable_const
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 5 → ℝ)) :=
    ⟨fun k ↦ MeasurableSpace.comap (proj k) inferInstance,
      fun k₁ k₂ hk ↦ by
        let restrict_fn : (Fin 5 → ℝ) → (Fin 5 → ℝ) :=
          fun f i ↦ if (i : ℕ) < k₁ then f i else 0
        have hcomp : proj k₁ = restrict_fn ∘ proj k₂ := by
          ext ω i
          by_cases hi1 : (i : ℕ) < k₁
          · have hi2 : (i : ℕ) < k₂ := lt_of_lt_of_le hi1 hk
            simp [proj, restrict_fn, hi1, hi2]
          · simp [proj, restrict_fn, hi1]
        have hr_meas : Measurable restrict_fn :=
          measurable_pi_iff.mpr fun i ↦ by
            by_cases hi : (i : ℕ) < k₁
            · simpa only [restrict_fn, hi, ↓reduceIte] using measurable_pi_apply i
            · simpa only [restrict_fn, hi, ↓reduceIte] using measurable_const
        dsimp only
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hr_meas.comap_le,
      fun k ↦ (hproj_meas k).comap_le⟩
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have he_norm (j : Fin 2) : ‖e j‖ = 1 := by simp [e, PiLp.norm_single]
  let dir : ℕ → EuclideanSpace ℝ (Fin 2) := fun s ↦ if s = 4 then e 1 else e 0
  have hdir_norm (s : ℕ) : ‖dir s‖ = 1 := by
    by_cases hs : s = 4 <;> simp [dir, hs, he_norm]
  let Y : ℕ → (Fin 5 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun s ω ↦ if h : s < 5 then ω ⟨s, h⟩ • dir s else 0
  have hY_sm (s : ℕ) (hs : s < 5) : StronglyMeasurable[ℱ (s + 1)] (Y s) := by
    let idx : Fin 5 := ⟨s, hs⟩
    have hcoord : Measurable[ℱ (s + 1)] (fun ω : Fin 5 → ℝ ↦ ω idx) := by
      have hsub : (fun ω : Fin 5 → ℝ ↦ ω idx) = (fun f : Fin 5 → ℝ ↦ f idx) ∘ proj (s + 1) := by
        ext ω; simp [proj, idx]
      rw [hsub]
      exact (measurable_pi_apply idx).comp (Measurable.of_comap_le le_rfl)
    have hcont : Continuous (fun r : ℝ ↦ r • dir s) := continuous_id.smul continuous_const
    have hsm : StronglyMeasurable[ℱ (s + 1)] (fun ω : Fin 5 → ℝ ↦ ω idx • dir s) :=
      hcont.comp_stronglyMeasurable hcoord.stronglyMeasurable
    have heq : Y s = fun ω ↦ ω idx • dir s := by ext ω; simp [Y, hs, idx]
    rwa [heq]
  have h_eval (i : Fin 5) :
      MeasurePreserving (fun ω : Fin 5 → ℝ ↦ ω i) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval (fun _ : Fin 5 ↦ TauCeti.Probability.rademacherMeasure) i
  have h_indep : iIndepFun (fun i (ω : Fin 5 → ℝ) ↦ ω i) P :=
    iIndepFun_pi (μ := fun _ : Fin 5 ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ r ↦ r) (fun _ ↦ aemeasurable_id)
  have hY_cond (s : ℕ) (hs : s < 5) : P[Y s | ℱ s] =ᵐ[P] 0 := by
    let idx : Fin 5 := ⟨s, hs⟩
    let S : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ (i : ℕ) < s
    let T : Finset (Fin 5) := {idx}
    have hST : Disjoint S T := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter]
      intro hmem
      exact lt_irrefl s hmem.2
    have hST_indep : IndepFun (fun ω (i : S) ↦ ω i.1) (fun ω (j : T) ↦ ω j.1) P :=
      h_indep.indepFun_finset S T hST (fun i ↦ measurable_pi_apply i)
    let gL : (S → ℝ) → (Fin 5 → ℝ) := fun f i ↦ if hi : i ∈ S then f ⟨i, hi⟩ else 0
    let gR : (T → ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun f ↦ f ⟨idx, Finset.mem_singleton_self idx⟩ • dir s
    have hgL_meas : Measurable gL := measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i ∈ S
      · simpa only [gL, hi, ↓reduceDIte] using measurable_pi_apply (⟨i, hi⟩ : S)
      · simpa only [gL, hi, ↓reduceDIte] using measurable_const
    have hgR_meas : Measurable gR :=
      (continuous_id.smul continuous_const).measurable.comp
        (measurable_pi_apply (⟨idx, Finset.mem_singleton_self idx⟩ : T))
    have hind_Y : Indep (MeasurableSpace.comap (Y s) inferInstance) (ℱ s) P := by
      have hcompL : proj s = gL ∘ (fun ω (i : S) ↦ ω i.1) := by
        ext ω i
        by_cases hi : (i : ℕ) < s
        · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          simp [proj, gL, hi, hiS]
        · have hiS : i ∉ S := fun h ↦ hi (Finset.mem_filter.mp h).2
          simp [proj, gL, hi, hiS]
      have hcompR : Y s = gR ∘ (fun ω (j : T) ↦ ω j.1) := by ext ω; simp [Y, hs, gR, idx]
      have hif := hST_indep.comp hgL_meas hgR_meas
      rw [← hcompL, ← hcompR] at hif
      exact hif.symm
    have hY_meas : Measurable (Y s) := ((hY_sm s hs).mono (ℱ.le (s + 1))).measurable
    have hY_comap_sm : StronglyMeasurable[MeasurableSpace.comap (Y s) inferInstance] (Y s) := by
      let mY : MeasurableSpace (Fin 5 → ℝ) := MeasurableSpace.comap (Y s) inferInstance
      let _ : MeasurableSpace (Fin 5 → ℝ) := mY
      exact (Measurable.of_comap_le (m₁ := mY) le_rfl).stronglyMeasurable
    have hce := condExp_indep_eq hY_meas.comap_le (ℱ.le s) hY_comap_sm hind_Y
    have hint0 : ∫ ω, Y s ω ∂P = 0 := by
      have h_int : ∫ ω, Y s ω ∂P =
          ∫ r, r • dir s ∂TauCeti.Probability.rademacherMeasure := by
        have heq : Y s = (fun r ↦ r • dir s) ∘ (fun ω ↦ ω idx) := by ext ω; simp [Y, hs, idx]
        have hcont : Continuous (fun r : ℝ ↦ r • dir s) := continuous_id.smul continuous_const
        rw [heq, ← (h_eval idx).map_eq]
        exact (integral_map (h_eval idx).measurable.aemeasurable
          hcont.aestronglyMeasurable).symm
      rw [h_int, TauCeti.Probability.integral_rademacherMeasure]
      module
    filter_upwards [hce] with ω hω
    change P[Y s | ℱ s] ω = 0
    rw [hω, hint0]
  have h_ae_abs (i : Fin 5) : ∀ᵐ ω ∂P, |ω i| = 1 := by
    filter_upwards [(h_eval i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id)] with ω hω
    rcases hω with h | h <;> simp [show ω i = _ from h]
  have hb (s : ℕ) (hs : s < 5) : ∀ᵐ ω ∂P, ‖Y s ω‖ ≤ (1 : ℝ) := by
    filter_upwards [h_ae_abs ⟨s, hs⟩] with ω hω
    dsimp only [Y]; split_ifs
    simp only [norm_smul, Real.norm_eq_abs, hω, hdir_norm, mul_one, le_rfl]
  have hsumV : ∀ᵐ ω ∂P,
      ∑ s ∈ Finset.range 5, P[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω ≤ (5 : ℝ) := by
    have hstep (s : ℕ) (hs : s < 5) :
        P[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      have h1 : (fun ω' ↦ ‖Y s ω'‖ ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
        filter_upwards [h_ae_abs ⟨s, hs⟩] with ω hω
        dsimp only [Y]; split_ifs
        simp only [norm_smul, Real.norm_eq_abs, hω, hdir_norm, mul_one, one_pow]
      exact (condExp_congr_ae h1).trans (by rw [condExp_const (ℱ.le s) (1 : ℝ)])
    filter_upwards [(Filter.eventually_all_finset (Finset.range 5)).2 fun s hs ↦
      hstep s (Finset.mem_range.mp hs)] with ω hω
    have heq : ∑ s ∈ Finset.range 5, P[fun ω' ↦ ‖Y s ω'‖ ^ 2 | ℱ s] ω = 5 := by
      rw [Finset.sum_congr rfl fun s hs ↦ hω s hs]; norm_num
    linarith only [heq]
  have h_pos_prob : 0 < P.real {ω | ∃ k ≤ 5,
      Real.sqrt (2 * 5 * 1) + (2 / 3 : ℝ) * 1 * 1 < ‖∑ s ∈ Finset.range k, Y s ω‖} := by
    let ones : Fin 5 → ℝ := fun _ ↦ 1
    have hones_mem : ones ∈ {ω | ∃ k ≤ 5,
        Real.sqrt (2 * 5 * 1) + (2 / 3 : ℝ) * 1 * 1 < ‖∑ s ∈ Finset.range k, Y s ω‖} := by
      refine ⟨5, le_rfl, ?_⟩
      have hsum : ∑ s ∈ Finset.range 5, Y s ones = (4 : ℝ) • e 0 + e 1 := by
        have hY_val (s : ℕ) (hs : s < 5) : Y s ones = dir s := by
          dsimp only [Y]; split_ifs; simp only [ones, one_smul]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          hY_val 0 (by omega), hY_val 1 (by omega), hY_val 2 (by omega), hY_val 3 (by omega),
          hY_val 4 (by omega)]
        have hd0 : dir 0 = e 0 := by simp [dir]
        have hd1 : dir 1 = e 0 := by simp [dir]
        have hd2 : dir 2 = e 0 := by simp [dir]
        have hd3 : dir 3 = e 0 := by simp [dir]
        have hd4 : dir 4 = e 1 := by simp [dir]
        rw [hd0, hd1, hd2, hd3, hd4]; module
      have hnorm : ‖(4 : ℝ) • e 0 + e 1‖ = Real.sqrt 17 := by
        have hsq : ‖(4 : ℝ) • e 0 + e 1‖ ^ 2 = 17 := by
          rw [norm_add_sq_real, norm_smul, real_inner_smul_left, Real.norm_of_nonneg (by norm_num)]
          have h01 : ⟪e 0, e 1⟫_ℝ = 0 := by simp [e, EuclideanSpace.inner_single_left]
          rw [h01, he_norm 0, he_norm 1]; norm_num
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [hsum, hnorm]
      have h10 : Real.sqrt (2 * 5 * 1) < (16 / 5 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h17 : (4 : ℝ) < Real.sqrt 17 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith only [h10, h17]
    have hP_ones : (0 : ℝ) < P.real {ones} := by
      rw [measureReal_def, show ({ones} : Set (Fin 5 → ℝ)) = Set.pi Set.univ fun _ ↦ {1} by
          ext ω; simp [funext_iff, ones],
        Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.toReal_pow]
      have hhalf : (TauCeti.Probability.rademacherMeasure {(1 : ℝ)}).toReal = 1 / 2 := by
        simp [TauCeti.Probability.rademacherMeasure_singleton]
      rw [hhalf]
      positivity
    exact hP_ones.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hones_mem))
  have h_quantile := measureReal_exists_sum_range_norm_gt_sqrt_add_le (b := 1) (V := 5) (x := 1)
    (R := 5) zero_le_one (by norm_num) zero_le_one hY_sm hY_cond hb hsumV
  have h_bern := measureReal_exists_sum_range_norm_ge_le_bernstein (b := 1) (V := 5) (t := 4)
    (R := 5) zero_le_one (by norm_num) (by norm_num) (by norm_num) hY_sm hY_cond hb hsumV
  have h_lt_one : 2 * Real.exp (-1 : ℝ) < 1 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      have hq := Real.quadratic_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one
      linarith only [hq]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    exact hexp1
  exact ⟨P, ℱ, Y, inferInstance, inferInstance, hY_sm, hY_cond, hb, hsumV,
    h_pos_prob, h_quantile, h_bern, h_lt_one⟩

end Witness

end MeasureTheory
