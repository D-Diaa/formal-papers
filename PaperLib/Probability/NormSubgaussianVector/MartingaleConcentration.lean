module

public import PaperLib.Probability.NormSubgaussianVector.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Martingale Concentration for Conditionally Norm-Sub-Gaussian Random Vectors

This module extends `ProbabilityTheory.HasNormSubgaussian` to discrete-time martingale difference
sequences in arbitrary real Hilbert spaces using Pinelis's hyperbolic-cosine method:
1. Elementary exponential-kernel and Pinelis `cosh` bounds on real inner product spaces.
2. The conditional norm-sub-Gaussian predicate `ProbabilityTheory.HasCondNormSubgaussian`, its
   closure API, and sharp unconditional/conditional `L²` moment bounds.
3. Hilbert-space `L²` martingale orthogonality and Pinelis's exponential moment bound.
4. Dimension-free Chernoff and high-probability tail bounds (closed, strict, confidence-level,
   predictably weighted, and predictably masked forms).
5. A non-independent adapted Hilbert-space martingale witness on `EuclideanSpace ℝ (Fin 2)` and a
   sharpness counterexample showing necessity of zero conditional mean.

## Main declarations

- `ProbabilityTheory.exp_mul_sub_sub_one_le_of_nonneg`,
  `ProbabilityTheory.cosh_mul_norm_add_le_exp_sub`.
- `ProbabilityTheory.HasCondNormSubgaussian`, `ProbabilityTheory.hasCondNormSubgaussian_def`,
  `ProbabilityTheory.hasCondNormSubgaussian_iff`, `ProbabilityTheory.HasCondNormSubgaussian.pos`,
  `ProbabilityTheory.HasCondNormSubgaussian.integrable_exp`,
  `ProbabilityTheory.HasCondNormSubgaussian.condExp_exp_le`,
  `ProbabilityTheory.HasCondNormSubgaussian.hasNormSubgaussian`,
  `ProbabilityTheory.hasCondNormSubgaussian_bot_iff`,
  `ProbabilityTheory.HasCondNormSubgaussian.congr`,
  `ProbabilityTheory.HasCondNormSubgaussian.mono`,
  `ProbabilityTheory.HasCondNormSubgaussian.neg`,
  `ProbabilityTheory.HasCondNormSubgaussian.const_smul`,
  `ProbabilityTheory.HasCondNormSubgaussian.zero`,
  `ProbabilityTheory.HasCondNormSubgaussian.of_norm_le`,
  `ProbabilityTheory.HasCondNormSubgaussian.indicator`,
  `ProbabilityTheory.HasCondNormSubgaussian.smul_of_abs_le`,
  `ProbabilityTheory.HasCondNormSubgaussian.of_indep`.
- `ProbabilityTheory.HasNormSubgaussian.integral_norm_sq_le_sq`,
  `ProbabilityTheory.HasCondNormSubgaussian.condExp_norm_sq_le_sq`,
  `ProbabilityTheory.integral_norm_sq_le_sq_of_hasCondNormSubgaussian`.
- `ProbabilityTheory.integral_norm_sum_sq_eq_sum`,
  `ProbabilityTheory.integral_norm_sum_sq_le_sum_sq`,
  `ProbabilityTheory.integrable_cosh_mul_norm_sum_range`,
  `ProbabilityTheory.integral_cosh_mul_norm_sum_le`.
- `ProbabilityTheory.measureReal_norm_sum_ge_le`,
  `ProbabilityTheory.measureReal_norm_sum_ge_sqrt_two_add_sqrt_two_mul_le`,
  `ProbabilityTheory.measureReal_norm_sum_ge_sqrt_two_add_two_mul_le`,
  `ProbabilityTheory.measureReal_norm_sum_gt_sqrt_two_add_sqrt_two_mul_le`,
  `ProbabilityTheory.measureReal_norm_sum_gt_sqrt_two_add_two_mul_le`,
  `ProbabilityTheory.measureReal_norm_sum_gt_delta_le`,
  `ProbabilityTheory.measureReal_norm_sum_smul_ge_sqrt_two_add_sqrt_two_mul_le`,
  `ProbabilityTheory.measureReal_norm_sum_indicator_ge_sqrt_two_add_two_mul_le`.
- `ProbabilityTheory.exists_nontrivial_condNormSubgaussian_martingale_witness`,
  `ProbabilityTheory.exists_nonzero_condMean_violates_martingale_concentration`.
-/

public section

open MeasureTheory Finset Filter
open scoped InnerProductSpace RealInnerProductSpace ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Elementary exponential-kernel inequality and Pinelis `cosh` bound -/

section ExponentialKernel

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf t).hasDerivWithinAt)
      (fun t ht ↦ hnonneg t (by rwa [interior_Ici] at ht))
  simpa [h0] using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx

private lemma exp_sub_sub_one_le_half_sq_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - x - 1 ≤ x ^ 2 / 2 * Real.exp x := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 * Real.exp t - (Real.exp t - t - 1)
  let f' : ℝ → ℝ := fun t ↦ (t ^ 2 / 2 + t - 1) * Real.exp t + 1
  have hf'_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := f') (f' := fun u ↦ (u ^ 2 / 2 + 2 * u) * Real.exp u)
      (fun u ↦ by
        have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u := by
          simpa using (hasDerivAt_pow 2 u).div_const (2 : ℝ)
        have h1 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2 + v - 1) (u + 1) u := by
          simpa using (hsq.add (hasDerivAt_id u)).sub_const (1 : ℝ)
        exact ((h1.mul (Real.hasDerivAt_exp u)).add_const (1 : ℝ)).congr_deriv (by ring))
      (by simp [f']) (fun u hu ↦ by positivity) ht
  have hfx : 0 ≤ f x := nonneg_of_hasDerivAt_nonneg (f := f) (f' := f')
    (fun u ↦ by
      have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u := by
        simpa using (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      exact ((hsq.mul (Real.hasDerivAt_exp u)).sub
        (((Real.hasDerivAt_exp u).sub (hasDerivAt_id u)).sub_const (1 : ℝ))).congr_deriv
        (by dsimp only [f']; ring))
    (by simp [f]) (fun u hu ↦ hf'_nn u hu.le) hx
  dsimp only [f] at hfx; linarith

private lemma mul_exp_quarter_le_exp_sub_one {z : ℝ} (hz : 0 ≤ z) :
    z * Real.exp (z / 4) ≤ Real.exp z - 1 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t * Real.exp (t / 4)
  have hgz : 0 ≤ g z := nonneg_of_hasDerivAt_nonneg (f := g)
    (f' := fun t ↦ Real.exp (t / 4) * (Real.exp (3 * t / 4) - 1 - t / 4))
    (fun t ↦ by
      have hq : HasDerivAt (fun u : ℝ ↦ Real.exp (u / 4)) (Real.exp (t / 4) * (1 / 4)) t := by
        simpa using ((hasDerivAt_id t).div_const (4 : ℝ)).exp
      refine (((Real.hasDerivAt_exp t).sub_const (1 : ℝ)).sub
        ((hasDerivAt_id t).mul hq)).congr_deriv ?_
      have hexp : Real.exp (t / 4) * Real.exp (3 * t / 4) = Real.exp t := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [id_eq]; nlinarith [hexp])
    (by simp [g])
    (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (3 * t / 4)])) hz
  dsimp only [g] at hgz; linarith

private lemma mul_exp_le_exp_three_halves_sub_one {w : ℝ} (hw : 0 ≤ w) :
    w * Real.exp w ≤ Real.exp ((3 / 2 : ℝ) * w) - 1 := by
  let h : ℝ → ℝ := fun t ↦ Real.exp ((3 / 2 : ℝ) * t) - 1 - t * Real.exp t
  have hhw : 0 ≤ h w := nonneg_of_hasDerivAt_nonneg (f := h)
    (f' := fun t ↦ Real.exp t * ((3 / 2 : ℝ) * Real.exp (t / 2) - 1 - t))
    (fun t ↦ by
      have h32 : HasDerivAt (fun u : ℝ ↦ Real.exp ((3 / 2 : ℝ) * u))
          (Real.exp ((3 / 2 : ℝ) * t) * (3 / 2)) t := by
        simpa using ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).exp
      refine ((h32.sub_const (1 : ℝ)).sub
        ((hasDerivAt_id t).mul (Real.hasDerivAt_exp t))).congr_deriv ?_
      have hexp : Real.exp t * Real.exp (t / 2) = Real.exp ((3 / 2 : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [id_eq]; nlinarith [hexp])
    (by simp [h])
    (fun t ht ↦ by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t / 2) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
      exact mul_nonneg (Real.exp_pos _).le (by nlinarith [sq_nonneg (t - 2 / 3)])) hw
  dsimp only [h] at hhw; linarith

/-- Elementary exponential-kernel inequality for nonnegative `s` and `u`:
`exp (s * u) - s * u - 1 ≤ ((exp ((3 / 2) * s ^ 2) - 1) / (exp 1 - 1)) * (exp (u ^ 2) - 1)`. -/
theorem exp_mul_sub_sub_one_le_of_nonneg {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    Real.exp (s * u) - s * u - 1 ≤
      ((Real.exp ((3 / 2 : ℝ) * s ^ 2) - 1) / (Real.exp 1 - 1)) * (Real.exp (u ^ 2) - 1) := by
  have h1 := exp_sub_sub_one_le_half_sq_mul_exp (mul_nonneg hs hu)
  have h2 : (s * u) ^ 2 / 2 * Real.exp (s * u) ≤
      (1 / 2 : ℝ) * ((s ^ 2 * Real.exp (s ^ 2)) * (u ^ 2 * Real.exp (u ^ 2 / 4))) := by
    have hexp : Real.exp (s * u) ≤ Real.exp (s ^ 2) * Real.exp (u ^ 2 / 4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s - u / 2)])
    exact (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (s * u) ^ 2 / 2)).trans_eq (by ring)
  have he_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hhalf : (1 / 2 : ℝ) ≤ 1 / (Real.exp 1 - 1) := by
    rw [div_le_div_iff₀ zero_lt_two he_pos]; linarith [Real.exp_one_lt_d9]
  have hprod : (s ^ 2 * Real.exp (s ^ 2)) * (u ^ 2 * Real.exp (u ^ 2 / 4)) ≤
      (Real.exp ((3 / 2 : ℝ) * s ^ 2) - 1) * (Real.exp (u ^ 2) - 1) :=
    mul_le_mul (mul_exp_le_exp_three_halves_sub_one (sq_nonneg s))
      (mul_exp_quarter_le_exp_sub_one (sq_nonneg u)) (by positivity)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  have hnn : 0 ≤ (Real.exp ((3 / 2 : ℝ) * s ^ 2) - 1) * (Real.exp (u ^ 2) - 1) :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
      (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg u)))
  calc Real.exp (s * u) - s * u - 1
      ≤ (1 / 2 : ℝ) * ((Real.exp ((3 / 2 : ℝ) * s ^ 2) - 1) * (Real.exp (u ^ 2) - 1)) :=
        (h1.trans h2).trans (mul_le_mul_of_nonneg_left hprod (by norm_num))
    _ ≤ (1 / (Real.exp 1 - 1)) *
          ((Real.exp ((3 / 2 : ℝ) * s ^ 2) - 1) * (Real.exp (u ^ 2) - 1)) :=
        mul_le_mul_of_nonneg_right hhalf hnn
    _ = ((Real.exp ((3 / 2 : ℝ) * s ^ 2) - 1) / (Real.exp 1 - 1)) * (Real.exp (u ^ 2) - 1) := by
        ring

end ExponentialKernel

section PinelisCosh

private lemma sinh_le_mul_cosh {a : ℝ} (ha : 0 ≤ a) : Real.sinh a ≤ a * Real.cosh a := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t ↦ t * Real.cosh t - Real.sinh t)
    (f' := fun t ↦ t * Real.sinh t)
    (fun t ↦ (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
      (Real.hasDerivAt_sinh t)).congr_deriv (by simp only [id_eq]; ring))
    (by simp) (fun t ht ↦ mul_nonneg ht.le (Real.sinh_nonneg_iff.mpr ht.le)) ha
  linarith

private lemma cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun _ _ ↦ Real.continuous_cosh.continuousAt.continuousWithinAt)
    (fun t _ ↦ (Real.hasDerivAt_cosh t).hasDerivWithinAt)
    (fun t ht ↦ Real.sinh_nonneg_iff.mpr (by rw [interior_Ici] at ht; exact ht.le))
    ha (ha.trans hab) hab

private lemma cosh_add_le_cosh_mul_exp {a b : ℝ} (hb : 0 ≤ b) :
    Real.cosh (a + b) ≤ Real.cosh a * Real.exp b := by
  rw [Real.cosh_eq, Real.cosh_eq,
    show Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) by rw [← Real.exp_add]; ring_nf,
    Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : -b ≤ b))
    (Real.exp_pos (-a)).le
  linarith

private lemma cosh_mul_sqrt_add_eps_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) (x y : H) :
    Real.cosh (lam * Real.sqrt (‖x + y‖ ^ 2 + ε ^ 2)) ≤
      Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) * (Real.exp (lam * ‖y‖) - lam * ‖y‖) +
        lam * (Real.sinh (lam * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) / Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) *
          ⟪x, y⟫_ℝ := by
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (‖x + t • y‖ ^ 2 + ε ^ 2)
  let r' : ℝ → ℝ := fun t ↦ ⟪x + t • y, y⟫_ℝ / r t
  let r'' : ℝ → ℝ := fun t ↦ (‖y‖ ^ 2 * r t ^ 2 - ⟪x + t • y, y⟫_ℝ ^ 2) / r t ^ 3
  let g : ℝ → ℝ := fun t ↦ Real.cosh (lam * r t)
  let g' : ℝ → ℝ := fun t ↦ lam * Real.sinh (lam * r t) * r' t
  let g'' : ℝ → ℝ := fun t ↦
    lam ^ 2 * Real.cosh (lam * r t) * r' t ^ 2 + lam * Real.sinh (lam * r t) * r'' t
  let c : ℝ := lam * ‖y‖
  let M : ℝ := Real.cosh (lam * r 0)
  let Φ : ℝ → ℝ := fun t ↦ g t + (1 - t) * g' t - M * (((1 - t) * c + 1) * Real.exp (c * t))
  have hr_pos (t : ℝ) : 0 < r t := Real.sqrt_pos.mpr (by positivity)
  have hr_sq (t : ℝ) : r t ^ 2 = ‖x + t • y‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hΦ' (t : ℝ) : HasDerivAt Φ ((1 - t) * (g'' t - M * c ^ 2 * Real.exp (c * t))) t := by
    let γ : ℝ → H := fun s ↦ x + s • y
    have hγ : HasDerivAt γ y t :=
      (((hasDerivAt_id t).smul_const y).const_add x).congr_deriv (one_smul ℝ y)
    have hnorm_sq : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * ⟪γ t, y⟫_ℝ) t := by
      have h := hγ.inner ℝ hγ; simp_rw [real_inner_self_eq_norm_sq] at h
      exact h.congr_deriv (by rw [real_inner_comm, two_mul])
    have hr_d : HasDerivAt r (r' t) t := by
      refine ((hnorm_sq.add_const (ε ^ 2)).sqrt (by positivity)).congr_deriv ?_
      dsimp only [r', r, γ]; rw [mul_div_mul_left _ _ two_ne_zero]
    have hinner_d : HasDerivAt (fun s ↦ ⟪γ s, y⟫_ℝ) (‖y‖ ^ 2) t := by
      simpa [inner_zero_right, real_inner_self_eq_norm_sq] using hγ.inner ℝ (hasDerivAt_const t y)
    have hr'_d : HasDerivAt r' (r'' t) t := by
      refine (hinner_d.div hr_d (hr_pos t).ne').congr_deriv ?_
      dsimp only [r'', r', γ]; field_simp [(hr_pos t).ne']
    have hg_d : HasDerivAt g (g' t) t :=
      ((hr_d.const_mul lam).cosh).congr_deriv (by dsimp only [g']; ring)
    have hg'_d : HasDerivAt g' (g'' t) t := by
      have hsinh := (((hr_d.const_mul lam).sinh).const_mul lam).congr_deriv
        (by ring : lam * (Real.cosh (lam * r t) * (lam * r' t)) =
          lam ^ 2 * Real.cosh (lam * r t) * r' t)
      exact (hsinh.mul hr'_d).congr_deriv (by dsimp only [g'']; ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hleft := (hg_d.add (hlin.mul hg'_d)).congr_deriv (by ring :
      g' t + (-1 * g' t + (1 - t) * g'' t) = (1 - t) * g'' t)
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).exp
    have haff : HasDerivAt (fun s ↦ (1 - s) * c + 1) (-c) t :=
      ((hlin.mul_const c).add_const (1 : ℝ)).congr_deriv (by ring)
    have hright := ((haff.mul hexp_d).const_mul M).congr_deriv (by ring :
      M * (-c * Real.exp (c * t) + ((1 - t) * c + 1) * (Real.exp (c * t) * c)) =
        (1 - t) * (M * c ^ 2 * Real.exp (c * t)))
    exact (hleft.sub hright).congr_deriv (by ring)
  have hg''_le (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : g'' t ≤ M * c ^ 2 * Real.exp (c * t) := by
    have hrt : 0 < r t := hr_pos t
    have hr0 : 0 < r 0 := hr_pos 0
    have hcs : ⟪x + t • y, y⟫_ℝ ^ 2 ≤ ‖x + t • y‖ ^ 2 * ‖y‖ ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x + t • y) y) 2
      rwa [sq_abs, mul_pow] at h
    have hr''_nn : 0 ≤ r'' t := by
      have hle : ‖x + t • y‖ ^ 2 ≤ r t ^ 2 := by rw [hr_sq t]; linarith [sq_nonneg ε]
      exact div_nonneg (by nlinarith [sq_nonneg ‖y‖]) (pow_nonneg hrt.le 3)
    have hsinh : lam * Real.sinh (lam * r t) ≤ lam ^ 2 * r t * Real.cosh (lam * r t) := by
      have := mul_le_mul_of_nonneg_left (sinh_le_mul_cosh (mul_nonneg hlam hrt.le)) hlam; linarith
    have hg''1 : g'' t ≤ lam ^ 2 * Real.cosh (lam * r t) * ‖y‖ ^ 2 := by
      have hterm := mul_le_mul_of_nonneg_right hsinh hr''_nn
      have hid : lam ^ 2 * Real.cosh (lam * r t) * r' t ^ 2 +
          lam ^ 2 * r t * Real.cosh (lam * r t) * r'' t =
          lam ^ 2 * Real.cosh (lam * r t) * ‖y‖ ^ 2 := by
        dsimp only [r', r'']; field_simp [hrt.ne']; ring
      dsimp only [g'']; linarith
    have hr_le : r t ≤ r 0 + t * ‖y‖ := by
      have hnorm : ‖x + t • y‖ ≤ ‖x‖ + t * ‖y‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1])
      have hx_le : ‖x‖ ≤ r 0 := by
        rw [show r 0 = Real.sqrt (‖x‖ ^ 2 + ε ^ 2) by simp [r]]
        exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
      refine Real.sqrt_le_iff.mpr ⟨by linarith [mul_nonneg ht.1 (norm_nonneg y)], ?_⟩
      have hr0_sq : r 0 ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := by simpa using hr_sq 0
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith [mul_nonneg ht.1 (norm_nonneg y)]
    have hcosh : Real.cosh (lam * r t) ≤ M * Real.exp (c * t) :=
      (cosh_mono_nonneg (mul_nonneg hlam hrt.le)
        (by have := mul_le_mul_of_nonneg_left hr_le hlam; dsimp only [c]; linarith)).trans
        (cosh_add_le_cosh_mul_exp (mul_nonneg (mul_nonneg hlam (norm_nonneg y)) ht.1))
    calc g'' t ≤ lam ^ 2 * (M * Real.exp (c * t)) * ‖y‖ ^ 2 :=
          hg''1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcosh (sq_nonneg lam)) (sq_nonneg ‖y‖))
      _ = M * c ^ 2 * Real.exp (c * t) := by dsimp only [c]; ring
  have h10 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun t _ ↦ (hΦ' t).continuousAt.continuousWithinAt) (fun t _ ↦ (hΦ' t).hasDerivWithinAt)
    (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (interior_subset ht).2)
      (sub_nonpos.mpr (hg''_le t (interior_subset ht))))
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hΦ1 : Φ 1 = Real.cosh (lam * Real.sqrt (‖x + y‖ ^ 2 + ε ^ 2)) -
      Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) * Real.exp (lam * ‖y‖) := by
    simp [Φ, g, g', M, r, c]
  have hΦ0 : Φ 0 = lam * (Real.sinh (lam * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) /
      Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) * ⟪x, y⟫_ℝ -
      Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) * (lam * ‖y‖) := by
    simp only [Φ, g, g', r', M, r, c, zero_smul, add_zero, sub_zero, one_mul, mul_zero,
      Real.exp_zero, mul_one]
    ring
  rw [hΦ1, hΦ0] at h10; linarith

/-- Pinelis's hyperbolic-cosine inequality in any real inner product space `H`: for all `0 ≤ lam`
and `x y : H`, `cosh (lam * ‖x + y‖)` is bounded by
`cosh (lam * ‖x‖) * (exp (lam * ‖y‖) - lam * ‖y‖) + lam * (sinh (lam * ‖x‖) / ‖x‖) * ⟪x, y⟫_ℝ`.
At `x = 0`, `⟪x, y⟫_ℝ = 0`, so the linear term vanishes unconditionally. -/
theorem cosh_mul_norm_add_le_exp_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam : ℝ} (hlam : 0 ≤ lam) (x y : H) :
    Real.cosh (lam * ‖x + y‖) ≤
      Real.cosh (lam * ‖x‖) * (Real.exp (lam * ‖y‖) - lam * ‖y‖) +
        lam * (Real.sinh (lam * ‖x‖) / ‖x‖) * ⟪x, y⟫_ℝ := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsqrt (z : H) : Tendsto (fun n ↦ Real.sqrt (‖z‖ ^ 2 + (ε n) ^ 2)) atTop (𝓝 ‖z‖) := by
    have hsq : Tendsto (fun n ↦ ‖z‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖z‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add (hε.pow 2)
    simpa [Real.sqrt_sq (norm_nonneg z)] using hsq.sqrt
  have hlhs := (Real.continuous_cosh.tendsto _).comp
    ((tendsto_const_nhds (x := lam)).mul (hsqrt (x + y)))
  have hrhs1 := ((Real.continuous_cosh.tendsto _).comp
    ((tendsto_const_nhds (x := lam)).mul (hsqrt x))).mul_const (Real.exp (lam * ‖y‖) - lam * ‖y‖)
  have hrhs2 : Tendsto (fun n ↦ lam * (Real.sinh (lam * Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2)) /
      Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2)) * ⟪x, y⟫_ℝ) atTop
      (𝓝 (lam * (Real.sinh (lam * ‖x‖) / ‖x‖) * ⟪x, y⟫_ℝ)) := by
    classical
    by_cases hx : x = 0
    · simp [hx]
    · have hsinh := (Real.continuous_sinh.tendsto _).comp
        ((tendsto_const_nhds (x := lam)).mul (hsqrt x))
      exact ((tendsto_const_nhds (x := lam)).mul
        (hsinh.div (hsqrt x) (norm_ne_zero_iff.mpr hx))).mul_const _
  exact le_of_tendsto_of_tendsto hlhs (hrhs1.add hrhs2)
    (Eventually.of_forall fun n ↦ cosh_mul_sqrt_add_eps_le hlam (inv_pos.mpr (by positivity)) x y)

end PinelisCosh

/-! ### 2. Conditional norm-sub-Gaussian random vectors and sharp `L²` bounds -/

section CondDef

/-- A random vector `X : Ω → E` is *conditionally norm-sub-Gaussian* with parameter `σ` given a
sub-`σ`-algebra `m` under a measure `P` if `0 < σ`, the map `ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)` is
`P`-integrable, and its conditional expectation given `m` is `P`-almost everywhere at most
`Real.exp 1`. -/
@[expose]
def HasCondNormSubgaussian {Ω E : Type*} (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] (X : Ω → E) (σ : ℝ) (P : Measure[m₀] Ω) : Prop :=
  0 < σ ∧ Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P ∧
    P[fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp 1

/-- Definitional equality unfolding `ProbabilityTheory.HasCondNormSubgaussian`. -/
theorem hasCondNormSubgaussian_def {Ω E : Type*} (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] (X : Ω → E) (σ : ℝ) (P : Measure[m₀] Ω) :
    HasCondNormSubgaussian m X σ P =
      (0 < σ ∧ Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P ∧
        P[fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp 1) :=
  rfl

/-- Logical equivalence characterizing `ProbabilityTheory.HasCondNormSubgaussian`. -/
theorem hasCondNormSubgaussian_iff {Ω E : Type*} {m : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {X : Ω → E} {σ : ℝ} {P : Measure[m₀] Ω} :
    HasCondNormSubgaussian m X σ P ↔
      0 < σ ∧ Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P ∧
        P[fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp 1 :=
  Iff.rfl

end CondDef

private lemma aemeasurable_norm_of_integrable_exp {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {X : Ω → E} {σ : ℝ} {P : Measure[m₀] Ω} (hσ : 0 < σ)
    (hint : Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P) :
    AEMeasurable (fun ω ↦ ‖X ω‖) P := by
  have hfun : (fun ω ↦ ‖X ω‖) =
      fun ω ↦ Real.sqrt (σ ^ 2 * Real.log (Real.exp (‖X ω‖ ^ 2 / σ ^ 2))) := by
    ext ω; rw [Real.log_exp, mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne'), Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  exact ((hint.aemeasurable.log).const_mul (σ ^ 2)).sqrt

private lemma exp_one_mul_le_exp (u : ℝ) : Real.exp 1 * u ≤ Real.exp u := by
  have h := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u - 1)] :
    u ≤ Real.exp (u - 1)) (Real.exp_pos 1).le
  rwa [← Real.exp_add, show 1 + (u - 1) = u by ring] at h

/-- Sharp `L²` moment bound for a norm-sub-Gaussian random vector: `∫ ω, ‖X ω‖ ^ 2 ∂P ≤ σ ^ 2`,
obtained from `exp 1 * u ≤ exp u`. -/
theorem HasNormSubgaussian.integral_norm_sq_le_sq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {X : Ω → E} {σ : ℝ} {P : Measure Ω}
    (h : HasNormSubgaussian X σ P) :
    ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ σ ^ 2 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos h.pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hpt (ω : Ω) : Real.exp 1 / σ ^ 2 * ‖X ω‖ ^ 2 ≤ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
    simpa [div_mul_eq_mul_div, mul_div_assoc] using exp_one_mul_le_exp (‖X ω‖ ^ 2 / σ ^ 2)
  have hint_le : Real.exp 1 / σ ^ 2 * ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ Real.exp 1 := by
    rw [← integral_const_mul]
    exact (integral_mono (h.integrable_norm_sq.const_mul _) h.integrable_exp hpt).trans
      h.integral_exp_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (div_nonneg hσ2.le he.le)
  have h1 : σ ^ 2 / Real.exp 1 * (Real.exp 1 / σ ^ 2 * ∫ ω, ‖X ω‖ ^ 2 ∂P) =
      ∫ ω, ‖X ω‖ ^ 2 ∂P := by field_simp [he.ne', h.pos.ne']
  have h2 : σ ^ 2 / Real.exp 1 * Real.exp 1 = σ ^ 2 := by field_simp [he.ne']
  linarith

namespace HasCondNormSubgaussian

section Basic

variable {Ω E : Type*} {m : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω} [NormedAddCommGroup E]
  {X : Ω → E} {σ : ℝ} {P : Measure[m₀] Ω}

/-- The conditional norm-sub-Gaussian parameter `σ` is strictly positive. -/
theorem pos (h : HasCondNormSubgaussian m X σ P) : 0 < σ := h.1

/-- The quadratic exponential `ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)` is `P`-integrable. -/
theorem integrable_exp (h : HasCondNormSubgaussian m X σ P) :
    Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P := h.2.1

/-- The conditional expectation `P[fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) | m]` is a.e. bounded by
`Real.exp 1`. -/
theorem condExp_exp_le (h : HasCondNormSubgaussian m X σ P) :
    P[fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp 1 := h.2.2

/-- Under a probability measure, any conditionally norm-sub-Gaussian random vector with respect to
a sub-`σ`-algebra `m ≤ m₀` is unconditionally norm-sub-Gaussian with the same parameter. -/
theorem hasNormSubgaussian [IsProbabilityMeasure P] (hm : m ≤ m₀)
    (h : HasCondNormSubgaussian m X σ P) :
    HasNormSubgaussian X σ P := by
  rw [hasNormSubgaussian_iff]
  refine ⟨h.pos, h.integrable_exp, ?_⟩
  rw [← integral_condExp (m := m) hm]
  simpa using integral_mono_ae integrable_condExp (integrable_const (Real.exp 1)) h.condExp_exp_le

/-- Conditional norm-sub-Gaussianity is invariant under `P`-almost-everywhere equality. -/
theorem congr (h : HasCondNormSubgaussian m X σ P) {Y : Ω → E} (hXY : X =ᵐ[P] Y) :
    HasCondNormSubgaussian m Y σ P := by
  have hexp :
      (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) =ᵐ[P] (fun ω ↦ Real.exp (‖Y ω‖ ^ 2 / σ ^ 2)) := by
    filter_upwards [hXY] with ω hω; rw [hω]
  exact ⟨h.pos, h.integrable_exp.congr hexp,
    (condExp_congr_ae hexp.symm).le.trans h.condExp_exp_le⟩

/-- Enlarging the parameter preserves conditional norm-sub-Gaussianity. -/
theorem mono (h : HasCondNormSubgaussian m X σ P) {σ' : ℝ} (hσ : σ ≤ σ') :
    HasCondNormSubgaussian m X σ' P := by
  have hmeas : AEStronglyMeasurable[m₀] (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ' ^ 2)) P :=
    ((((aemeasurable_norm_of_integrable_exp h.pos h.integrable_exp).pow_const 2).div_const
      (σ' ^ 2)).exp).aestronglyMeasurable
  have hpt (ω : Ω) : Real.exp (‖X ω‖ ^ 2 / σ' ^ 2) ≤ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) :=
    Real.exp_le_exp.mpr <| div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos h.pos)
      (pow_le_pow_left₀ h.pos.le hσ 2)
  have hint : Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ' ^ 2)) P :=
    h.integrable_exp.mono' hmeas (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
  exact ⟨h.pos.trans_le hσ, hint,
    (condExp_mono hint h.integrable_exp (ae_of_all P hpt)).trans h.condExp_exp_le⟩

/-- Negating a conditionally norm-sub-Gaussian random vector preserves the parameter. -/
theorem neg (h : HasCondNormSubgaussian m X σ P) : HasCondNormSubgaussian m (-X) σ P := by
  simpa only [hasCondNormSubgaussian_iff, Pi.neg_apply, norm_neg] using h

/-- Scaling by a nonzero real scalar `c` multiplies the parameter by `|c|`. -/
theorem const_smul [NormedSpace ℝ E] (h : HasCondNormSubgaussian m X σ P) {c : ℝ} (hc : c ≠ 0) :
    HasCondNormSubgaussian m (c • X) (|c| * σ) P := by
  have hexp : (fun ω ↦ Real.exp (‖(c • X) ω‖ ^ 2 / (|c| * σ) ^ 2)) =
      fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
    ext ω; congr 1
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow]
    field_simp [abs_ne_zero.mpr hc, h.pos.ne']
  exact ⟨mul_pos (abs_pos.mpr hc) h.pos, hexp ▸ h.integrable_exp, hexp ▸ h.condExp_exp_le⟩

/-- Under any finite measure, the zero random vector is conditionally norm-sub-Gaussian for every
strictly positive parameter `σ` and sub-`σ`-algebra `m ≤ m₀`. -/
theorem zero [IsFiniteMeasure P] (hm : m ≤ m₀) {σ : ℝ} (hσ : 0 < σ) :
    HasCondNormSubgaussian m (0 : Ω → E) σ P := by
  refine ⟨hσ, by simp, ?_⟩
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, Real.exp_zero]
  rw [condExp_const hm (1 : ℝ)]
  exact ae_of_all P fun _ ↦ Real.one_le_exp zero_le_one

/-- Under a finite measure, an a.e. strongly measurable random vector with a.s. norm at most `σ > 0`
is conditionally norm-sub-Gaussian with parameter `σ` given any sub-`σ`-algebra `m ≤ m₀`. -/
theorem of_norm_le [IsFiniteMeasure P] (hm : m ≤ m₀) {σ : ℝ} (hσ : 0 < σ)
    (hXm : AEStronglyMeasurable[m₀] X P) (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ σ) :
    HasCondNormSubgaussian m X σ P := by
  have hmeas : AEStronglyMeasurable[m₀] (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P :=
    (((hXm.norm.aemeasurable.pow_const 2).div_const (σ ^ 2)).exp).aestronglyMeasurable
  have hae : ∀ᵐ ω ∂P, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ≤ Real.exp 1 := by
    filter_upwards [hb] with ω hω
    exact Real.exp_le_exp.mpr <| (div_le_one (sq_pos_of_pos hσ)).mpr
      (pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hint : Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P :=
    (integrable_const (Real.exp 1)).mono' hmeas (by
      filter_upwards [hae] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hω)
  refine ⟨hσ, hint, ?_⟩
  have hmono := condExp_mono (m := m) hint (integrable_const (Real.exp 1)) hae
  rwa [condExp_const hm (Real.exp 1)] at hmono

/-- Restricting a conditionally norm-sub-Gaussian random vector by an indicator on any measurable
set preserves conditional norm-sub-Gaussianity with the same parameter. -/
theorem indicator (h : HasCondNormSubgaussian m X σ P) {A : Set Ω} (hA : MeasurableSet[m₀] A) :
    HasCondNormSubgaussian m (A.indicator X) σ P := by
  have hnorm : AEMeasurable (fun ω ↦ ‖A.indicator X ω‖) P :=
    ((aemeasurable_norm_of_integrable_exp h.pos h.integrable_exp).indicator hA).congr
      (ae_of_all P fun ω ↦ (norm_indicator_eq_indicator_norm X ω).symm)
  have hmeas : AEStronglyMeasurable[m₀] (fun ω ↦ Real.exp (‖A.indicator X ω‖ ^ 2 / σ ^ 2)) P :=
    (((hnorm.pow_const 2).div_const (σ ^ 2)).exp).aestronglyMeasurable
  have hpt (ω : Ω) : Real.exp (‖A.indicator X ω‖ ^ 2 / σ ^ 2) ≤ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) :=
    Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self X ω) 2) (sq_nonneg σ)
  have hint : Integrable (fun ω ↦ Real.exp (‖A.indicator X ω‖ ^ 2 / σ ^ 2)) P :=
    h.integrable_exp.mono' hmeas (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
  exact ⟨h.pos, hint,
    (condExp_mono hint h.integrable_exp (ae_of_all P hpt)).trans h.condExp_exp_le⟩

/-- Scaling a conditionally norm-sub-Gaussian random vector by a real-valued random weight whose
absolute value is a.s. bounded by `c > 0` multiplies the parameter by `c`. -/
theorem smul_of_abs_le [NormedSpace ℝ E] (h : HasCondNormSubgaussian m X σ P)
    {w : Ω → ℝ} {c : ℝ} (hc : 0 < c) (hwm : AEStronglyMeasurable[m₀] w P)
    (hwb : ∀ᵐ ω ∂P, |w ω| ≤ c) :
    HasCondNormSubgaussian m (w • X) (c * σ) P := by
  have hnorm : AEMeasurable (fun ω ↦ ‖(w • X) ω‖) P :=
    (hwm.aemeasurable.norm.mul (aemeasurable_norm_of_integrable_exp h.pos h.integrable_exp)).congr
      (ae_of_all P fun ω ↦ by simp [norm_smul])
  have hmeas : AEStronglyMeasurable[m₀] (fun ω ↦ Real.exp (‖(w • X) ω‖ ^ 2 / (c * σ) ^ 2)) P :=
    (((hnorm.pow_const 2).div_const ((c * σ) ^ 2)).exp).aestronglyMeasurable
  have hae : ∀ᵐ ω ∂P, Real.exp (‖(w • X) ω‖ ^ 2 / (c * σ) ^ 2) ≤
      Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
    filter_upwards [hwb] with ω hω
    rw [Real.exp_le_exp, show ‖(w • X) ω‖ ^ 2 = |w ω| ^ 2 * ‖X ω‖ ^ 2 by simp [norm_smul, mul_pow]]
    have h1 : |w ω| ^ 2 * ‖X ω‖ ^ 2 ≤ c ^ 2 * ‖X ω‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hω 2) (sq_nonneg _)
    refine (div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (c * σ) ^ 2)).trans_eq ?_
    field_simp [hc.ne', h.pos.ne']
  have hint : Integrable (fun ω ↦ Real.exp (‖(w • X) ω‖ ^ 2 / (c * σ) ^ 2)) P :=
    h.integrable_exp.mono' hmeas (by
      filter_upwards [hae] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hω)
  exact ⟨mul_pos hc h.pos, hint,
    (condExp_mono hint h.integrable_exp hae).trans h.condExp_exp_le⟩

/-- Sharp conditional `L²` bound: `P[fun ω ↦ ‖X ω‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ σ ^ 2`. -/
theorem condExp_norm_sq_le_sq [IsProbabilityMeasure P] (hm : m ≤ m₀)
    (h : HasCondNormSubgaussian m X σ P) :
    P[fun ω ↦ ‖X ω‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ σ ^ 2 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos h.pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hpt (ω : Ω) : Real.exp 1 / σ ^ 2 * ‖X ω‖ ^ 2 ≤ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
    simpa [div_mul_eq_mul_div, mul_div_assoc] using exp_one_mul_le_exp (‖X ω‖ ^ 2 / σ ^ 2)
  have hce := (condExp_mono ((h.hasNormSubgaussian hm).integrable_norm_sq.const_mul _)
    h.integrable_exp (ae_of_all P hpt)).trans h.condExp_exp_le
  have hsmul : P[fun ω ↦ Real.exp 1 / σ ^ 2 * ‖X ω‖ ^ 2 | m] =ᵐ[P]
      fun ω ↦ Real.exp 1 / σ ^ 2 * P[fun ω ↦ ‖X ω‖ ^ 2 | m] ω :=
    condExp_smul (Real.exp 1 / σ ^ 2) (fun ω ↦ ‖X ω‖ ^ 2) m (μ := P)
  filter_upwards [hce, hsmul] with ω hle hmul
  rw [hmul] at hle
  have h1 := mul_le_mul_of_nonneg_left hle (div_nonneg hσ2.le he.le)
  have hc1 : σ ^ 2 / Real.exp 1 * (Real.exp 1 / σ ^ 2 * P[fun ω ↦ ‖X ω‖ ^ 2 | m] ω) =
      P[fun ω ↦ ‖X ω‖ ^ 2 | m] ω := by field_simp [he.ne', h.pos.ne']
  have hc2 : σ ^ 2 / Real.exp 1 * Real.exp 1 = σ ^ 2 := by field_simp [he.ne']
  linarith

end Basic

/-- An unconditionally norm-sub-Gaussian random vector `X` that is strongly `m₁`-measurable and
independent of `m₂` is conditionally norm-sub-Gaussian given `m₂` with the same parameter. -/
theorem of_indep {Ω E : Type*} {m₁ m₂ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {X : Ω → E} {σ : ℝ} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) (h : HasNormSubgaussian X σ P)
    (hX : StronglyMeasurable[m₁] X) (hind : Indep m₁ m₂ P) :
    HasCondNormSubgaussian m₂ X σ P := by
  refine ⟨h.pos, h.integrable_exp, ?_⟩
  have hcomp : StronglyMeasurable[m₁] (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) :=
    (show Continuous (fun x : E ↦ Real.exp (‖x‖ ^ 2 / σ ^ 2)) by fun_prop).comp_stronglyMeasurable
      hX
  filter_upwards [condExp_indep_eq hm₁ hm₂ hcomp hind] with ω hω
  rw [hω]; exact h.integral_exp_le

end HasCondNormSubgaussian

/-- Under a probability measure, conditional norm-sub-Gaussianity given the trivial `σ`-algebra `⊥`
coincides with unconditional norm-sub-Gaussianity. -/
theorem hasCondNormSubgaussian_bot_iff {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {X : Ω → E} {σ : ℝ} {P : Measure[m₀] Ω} [IsProbabilityMeasure P] :
    HasCondNormSubgaussian ⊥ X σ P ↔ HasNormSubgaussian X σ P :=
  ⟨fun h ↦ h.hasNormSubgaussian bot_le, fun h ↦ ⟨h.pos, h.integrable_exp, by
    rw [condExp_bot]; exact ae_of_all P fun _ ↦ h.integral_exp_le⟩⟩

/-- Sharp `L²` bound for a conditionally norm-sub-Gaussian random vector under a probability
measure: `∫ ω, ‖X ω‖ ^ 2 ∂P ≤ σ ^ 2`. -/
theorem integral_norm_sq_le_sq_of_hasCondNormSubgaussian {Ω E : Type*} {m : MeasurableSpace Ω}
    {m₀ : MeasurableSpace Ω} [NormedAddCommGroup E] {X : Ω → E} {σ : ℝ} {P : Measure[m₀] Ω}
    [IsProbabilityMeasure P] (hm : m ≤ m₀) (h : HasCondNormSubgaussian m X σ P) :
    ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ σ ^ 2 :=
  (h.hasNormSubgaussian hm).integral_norm_sq_le_sq

/-! ### 3. Martingale `L²` orthogonality and Pinelis exponential moment bound -/

section MartingaleMGF

private lemma aestronglyMeasurable_sum_range {Ω H : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure[m₀] Ω} (ℱ : Filtration ℕ m₀)
    {ξ : ℕ → Ω → H} {N : ℕ} (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P) :
    AEStronglyMeasurable[ℱ N] (fun ω ↦ ∑ k ∈ Finset.range N, ξ k ω) P := by
  induction N with
  | zero => simpa using (aestronglyMeasurable_const (b := (0 : H)))
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ((ih fun k hk ↦ hmeas k (Nat.lt_succ_of_lt hk)).mono (ℱ.mono (Nat.le_succ N))).add
      (hmeas N (Nat.lt_succ_self N))

private lemma memLp_sum_range {Ω H : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure[m₀] Ω} {ξ : ℕ → Ω → H} {N : ℕ}
    (hL2 : ∀ k < N, MemLp (ξ k) 2 P) :
    MemLp (fun ω ↦ ∑ k ∈ Finset.range N, ξ k ω) 2 P := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hL2 k (Nat.lt_succ_of_lt hk)).add (hL2 N (Nat.lt_succ_self N))

private lemma integral_inner_eq_zero_of_condExp_zero {Ω H : Type*} {m : MeasurableSpace Ω}
    {m₀ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m₀)
    {u v : Ω → H} (hu : MemLp u 2 P) (hv : MemLp v 2 P)
    (hu_meas : AEStronglyMeasurable[m] u P) (hv_zero : P[v | m] =ᵐ[P] 0) :
    ∫ ω, ⟪u ω, v ω⟫_ℝ ∂P = 0 := by
  let U : Ω →₂[P] H := hu.toLp u
  let V : Ω →₂[P] H := hv.toLp v
  have hinner : ⟪(condExpL2 H ℝ hm V : Ω →₂[P] H), U⟫_ℝ = ⟪V, U⟫_ℝ :=
    inner_condExpL2_eq_inner_fun hm V U (hu_meas.congr hu.coeFn_toLp.symm)
  rw [L2.inner_def, L2.inner_def] at hinner
  have hleft : ∫ ω, ⟪(condExpL2 H ℝ hm V : Ω → H) ω, (U : Ω → H) ω⟫_ℝ ∂P = 0 := by
    have hzero : (fun ω ↦ ⟪(condExpL2 H ℝ hm V : Ω → H) ω, (U : Ω → H) ω⟫_ℝ) =ᵐ[P] 0 := by
      filter_upwards [hv.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm, hv_zero] with ω h1 h2
      rw [h1, h2]; exact inner_zero_left _
    rw [integral_congr_ae hzero]; simp
  have hright : ∫ ω, ⟪(V : Ω → H) ω, (U : Ω → H) ω⟫_ℝ ∂P = ∫ ω, ⟪u ω, v ω⟫_ℝ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ω h1 h2
    rw [h1, h2, real_inner_comm]
  linarith

/-- Exact `L²` martingale orthogonality in any real Hilbert space `H`: if `ξ 0, …, ξ (N - 1)` is
an `L²` adapted martingale difference sequence with respect to a filtration `ℱ` under a finite
measure `P`, then `∫ ω, ‖∑ k ∈ range N, ξ k ω‖ ^ 2 ∂P = ∑ k ∈ range N, ∫ ω, ‖ξ k ω‖ ^ 2 ∂P`. -/
theorem integral_norm_sum_sq_eq_sum {Ω H : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (ℱ : Filtration ℕ m₀) {ξ : ℕ → Ω → H} (N : ℕ)
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hL2 : ∀ k < N, MemLp (ξ k) 2 P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0) :
    ∫ ω, ‖∑ k ∈ Finset.range N, ξ k ω‖ ^ 2 ∂P =
      ∑ k ∈ Finset.range N, ∫ ω, ‖ξ k ω‖ ^ 2 ∂P := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmeas' : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P :=
      fun k hk ↦ hmeas k (Nat.lt_succ_of_lt hk)
    have hL2' : ∀ k < N, MemLp (ξ k) 2 P := fun k hk ↦ hL2 k (Nat.lt_succ_of_lt hk)
    have hzero' : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0 := fun k hk ↦ hzero k (Nat.lt_succ_of_lt hk)
    let S : Ω → H := fun ω ↦ ∑ k ∈ Finset.range N, ξ k ω
    have hS_meas : AEStronglyMeasurable[ℱ N] S P := aestronglyMeasurable_sum_range ℱ hmeas'
    have hS_L2 : MemLp S 2 P := memLp_sum_range hL2'
    have hξN_L2 : MemLp (ξ N) 2 P := hL2 N (Nat.lt_succ_self N)
    have hcross : ∫ ω, ⟪S ω, ξ N ω⟫_ℝ ∂P = 0 :=
      integral_inner_eq_zero_of_condExp_zero (ℱ.le N) hS_L2 hξN_L2 hS_meas
        (hzero N (Nat.lt_succ_self N))
    have hS_int : Integrable (fun ω ↦ ‖S ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hS_L2.aestronglyMeasurable).mp hS_L2
    have hξN_int : Integrable (fun ω ↦ ‖ξ N ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hξN_L2.aestronglyMeasurable).mp hξN_L2
    have hinner_int : Integrable (fun ω ↦ 2 * ⟪S ω, ξ N ω⟫_ℝ) P := by
      refine (hS_int.add hξN_int).mono'
        (((hS_meas.mono (ℱ.le N)).inner ((hmeas N (Nat.lt_succ_self N)).mono
          (ℱ.le (N + 1)))).const_mul 2) (ae_of_all P fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
        Pi.add_apply]
      have hcs := abs_real_inner_le_norm (S ω) (ξ N ω)
      nlinarith [sq_nonneg (‖S ω‖ - ‖ξ N ω‖)]
    have hexpand : (fun ω ↦ ‖∑ k ∈ Finset.range (N + 1), ξ k ω‖ ^ 2) =
        fun ω ↦ (‖S ω‖ ^ 2 + 2 * ⟪S ω, ξ N ω⟫_ℝ) + ‖ξ N ω‖ ^ 2 := by
      ext ω; rw [Finset.sum_range_succ, norm_add_sq_real]
    rw [hexpand,
      integral_add (f := fun ω ↦ ‖S ω‖ ^ 2 + 2 * ⟪S ω, ξ N ω⟫_ℝ) (g := fun ω ↦ ‖ξ N ω‖ ^ 2)
        (hS_int.add hinner_int) hξN_int,
      integral_add (f := fun ω ↦ ‖S ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪S ω, ξ N ω⟫_ℝ) hS_int hinner_int,
      integral_const_mul, hcross, mul_zero, add_zero, Finset.sum_range_succ]
    congr 1; exact ih hmeas' hL2' hzero'

/-- `L²` variance bound for a conditionally norm-sub-Gaussian martingale difference sequence in a
real Hilbert space `H`:
`∫ ω, ‖∑ k ∈ range N, ξ k ω‖ ^ 2 ∂P ≤ ∑ k ∈ range N, (σ k) ^ 2`. -/
theorem integral_norm_sum_sq_le_sum_sq {Ω H : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} (N : ℕ)
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    ∫ ω, ‖∑ k ∈ Finset.range N, ξ k ω‖ ^ 2 ∂P ≤ ∑ k ∈ Finset.range N, (σ k) ^ 2 := by
  have hL2 : ∀ k < N, MemLp (ξ k) 2 P := fun k hk ↦
    ((hsubg k hk).hasNormSubgaussian (ℱ.le k)).memLp_two ((hmeas k hk).mono (ℱ.le (k + 1)))
  rw [integral_norm_sum_sq_eq_sum ℱ N hmeas hL2 hzero]
  exact Finset.sum_le_sum fun k hk ↦
    integral_norm_sq_le_sq_of_hasCondNormSubgaussian (ℱ.le k) (hsubg k (Finset.mem_range.mp hk))

private lemma integrable_and_integral_mul_le_of_condExp_le {Ω : Type*} {m : MeasurableSpace Ω}
    {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m₀)
    {f g : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : AEStronglyMeasurable[m] f P) (hf_nn : 0 ≤ᵐ[P] f) (hf_int : Integrable f P)
    (hg_nn : 0 ≤ᵐ[P] g) (hg_int : Integrable g P) (hg_ce : P[g | m] ≤ᵐ[P] fun _ ↦ C) :
    Integrable (fun ω ↦ f ω * g ω) P ∧ ∫ ω, f ω * g ω ∂P ≤ C * ∫ ω, f ω ∂P := by
  let fp : Ω → ℝ := fun ω ↦ max (f ω) 0
  let gp : Ω → ℝ := fun ω ↦ max (g ω) 0
  let fn : ℕ → Ω → ℝ := fun n ω ↦ min (fp ω) (n : ℝ)
  have hfp_eq : fp =ᵐ[P] f := by filter_upwards [hf_nn] with ω hω; exact max_eq_left hω
  have hgp_eq : gp =ᵐ[P] g := by filter_upwards [hg_nn] with ω hω; exact max_eq_left hω
  have hfn_meas (n : ℕ) : AEStronglyMeasurable[m] (fn n) P :=
    (show Continuous (fun x : ℝ ↦ min (max x 0) (n : ℝ)) by fun_prop).comp_aestronglyMeasurable
      hf_meas
  have hfn_nn (n : ℕ) (ω : Ω) : 0 ≤ fn n ω := le_min (le_max_right _ _) (Nat.cast_nonneg n)
  have hfn_int (n : ℕ) : Integrable (fn n) P :=
    (hf_int.congr hfp_eq.symm).mono' ((hfn_meas n).mono hm) (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (hfn_nn n ω)]; exact min_le_left _ _)
  have hfn_mul_int (n : ℕ) : Integrable (fun ω ↦ fn n ω * g ω) P :=
    (hg_int.const_mul (n : ℝ)).mono' (((hfn_meas n).mono hm).mul hg_int.1) (by
      filter_upwards [hg_nn] with ω hω
      rw [Real.norm_of_nonneg (mul_nonneg (hfn_nn n ω) hω)]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hω)
  have hfn_bound (n : ℕ) : ∫ ω, fn n ω * g ω ∂P ≤ C * ∫ ω, f ω ∂P := by
    have hpull := condExp_mul_of_aestronglyMeasurable_left (hfn_meas n) (hfn_mul_int n) hg_int
    have h1 : ∫ ω, fn n ω * g ω ∂P = ∫ ω, fn n ω * P[g | m] ω ∂P := by
      change ∫ ω, (fn n * g) ω ∂P = ∫ ω, (fn n * P[g | m]) ω ∂P
      rw [← integral_condExp hm (f := fn n * g)]; exact integral_congr_ae hpull
    have h2 : ∫ ω, fn n ω * P[g | m] ω ∂P ≤ ∫ ω, C * fn n ω ∂P :=
      integral_mono_ae (integrable_condExp.congr hpull) ((hfn_int n).const_mul C) (by
        filter_upwards [hg_ce] with ω hω
        calc fn n ω * P[g | m] ω ≤ fn n ω * C := mul_le_mul_of_nonneg_left hω (hfn_nn n ω)
          _ = C * fn n ω := mul_comm _ _)
    have h3 : ∫ ω, fn n ω ∂P ≤ ∫ ω, f ω ∂P := by
      rw [← integral_congr_ae hfp_eq]
      exact integral_mono (hfn_int n) (hf_int.congr hfp_eq.symm) fun ω ↦ min_le_left _ _
    exact ((h1.le.trans h2).trans_eq (integral_const_mul C (fn n))).trans
      (mul_le_mul_of_nonneg_left h3 hC)
  have hiSup_eq (ω : Ω) :
      (⨆ n : ℕ, ENNReal.ofReal (fn n ω * gp ω)) = ENNReal.ofReal (fp ω * gp ω) := by
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_max_right _ _))) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (fp ω)
    exact le_iSup_of_le n (by simp [fn, min_eq_left hn])
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (fp ω * gp ω) ∂P ≤ ENNReal.ofReal (C * ∫ ω, f ω ∂P) := by
    simp_rw [← hiSup_eq]
    rw [lintegral_iSup' (f := fun n ω ↦ ENNReal.ofReal (fn n ω * gp ω))
      (fun n ↦ (((hfn_meas n).mono hm).aemeasurable.mul
        (hg_int.aemeasurable.congr hgp_eq.symm)).ennreal_ofReal)
      (ae_of_all P fun ω _ _ hmn ↦ ENNReal.ofReal_le_ofReal <|
        mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hmn)) (le_max_right _ _))]
    refine iSup_le fun n ↦ ?_
    have hcongr : (fun ω ↦ ENNReal.ofReal (fn n ω * gp ω)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (fn n ω * g ω) := by
      filter_upwards [hgp_eq] with ω hω; rw [hω]
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (hfn_mul_int n)
        (by filter_upwards [hg_nn] with ω hω; exact mul_nonneg (hfn_nn n ω) hω)]
    exact ENNReal.ofReal_le_ofReal (hfn_bound n)
  have hfg_eq : (fun ω ↦ f ω * g ω) =ᵐ[P] fun ω ↦ fp ω * gp ω := by
    filter_upwards [hfp_eq, hgp_eq] with ω hfω hgω; rw [hfω, hgω]
  have hfg_nn : 0 ≤ᵐ[P] fun ω ↦ f ω * g ω := by
    filter_upwards [hf_nn, hg_nn] with ω hfω hgω; exact mul_nonneg hfω hgω
  have hfg_enorm : (fun ω ↦ ‖f ω * g ω‖ₑ) =ᵐ[P] fun ω ↦ ENNReal.ofReal (fp ω * gp ω) := by
    filter_upwards [hfg_eq, hfg_nn] with ω heq hnn; rw [Real.eNorm_eq_ofReal hnn, heq]
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P :=
    ⟨(hf_meas.mono hm).mul hg_int.1, by
      rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hfg_enorm]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hfg_int,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (integral_nonneg_of_ae hf_nn))).mp ?_⟩
  have hfg_ofReal : (fun ω ↦ ENNReal.ofReal (f ω * g ω)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (fp ω * gp ω) := by
    filter_upwards [hfg_eq] with ω hω; rw [hω]
  rw [ofReal_integral_eq_lintegral_ofReal hfg_int hfg_nn, lintegral_congr_ae hfg_ofReal]
  exact hlint_le

private noncomputable def pinelisGrad {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam : ℝ) (x : H) : H :=
  (lam * (Real.sinh (lam * ‖x‖) / ‖x‖)) • x

private lemma norm_pinelisGrad {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {lam : ℝ} (hlam : 0 ≤ lam) (x : H) :
    ‖pinelisGrad lam x‖ = lam * Real.sinh (lam * ‖x‖) := by
  classical
  by_cases hx : x = 0
  · simp [pinelisGrad, hx]
  · simp only [pinelisGrad, norm_smul, Real.norm_eq_abs]
    have hsinh : 0 ≤ Real.sinh (lam * ‖x‖) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg hlam (norm_nonneg x))
    rw [abs_of_nonneg (mul_nonneg hlam (div_nonneg hsinh (norm_nonneg x))),
      mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

private lemma continuous_pinelisGrad {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (pinelisGrad lam : H → H) := by
  rw [continuous_iff_continuousAt]
  intro x
  classical
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, pinelisGrad, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_pinelisGrad hlam]
    have hcont : Continuous (fun z : H ↦ lam * Real.sinh (lam * ‖z‖)) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : H))).tendsto
  · have hnorm : ContinuousAt (fun z : H ↦ ‖z‖) x := continuous_norm.continuousAt
    have hsinh : ContinuousAt (fun z : H ↦ Real.sinh (lam * ‖z‖)) x :=
      Real.continuous_sinh.continuousAt.comp (continuousAt_const.mul hnorm)
    exact (continuousAt_const.mul (hsinh.div hnorm (norm_ne_zero_iff.mpr hx))).smul continuousAt_id

private lemma integral_pinelisGrad_inner_eq_zero {Ω H : Type*} {m : MeasurableSpace Ω}
    {m₀ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {S ξ : Ω → H} {σ lam : ℝ} (hlam : 0 ≤ lam)
    (hS_meas : AEStronglyMeasurable[m] S P)
    (hξ_meas : AEStronglyMeasurable[m₀] ξ P) (hξ_zero : P[ξ | m] =ᵐ[P] 0)
    (hξ_subg : HasCondNormSubgaussian m ξ σ P)
    (hdom_int : Integrable (fun ω ↦ Real.cosh (lam * ‖S ω‖) * Real.exp (‖ξ ω‖ ^ 2 / σ ^ 2)) P) :
    Integrable (fun ω ↦ ⟪pinelisGrad lam (S ω), ξ ω⟫_ℝ) P ∧
      ∫ ω, ⟪pinelisGrad lam (S ω), ξ ω⟫_ℝ ∂P = 0 := by
  let v : Ω → H := fun ω ↦ pinelisGrad lam (S ω)
  have hv_meas : AEStronglyMeasurable[m] v P :=
    (continuous_pinelisGrad hlam).comp_aestronglyMeasurable hS_meas
  let clip : ℕ → H → H := fun n z ↦ (((n : ℝ) + 1) / max ((n : ℝ) + 1) ‖z‖) • z
  have hclip_cont (n : ℕ) : Continuous (clip n) := by
    have hne (z : H) : max ((n : ℝ) + 1) ‖z‖ ≠ 0 :=
      (lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) (le_max_left _ _)).ne'
    exact (continuous_const.div (continuous_const.max continuous_norm) hne).smul continuous_id
  have hclip_le_self (n : ℕ) (z : H) : ‖clip n z‖ ≤ ‖z‖ := by
    simp only [clip, norm_smul, Real.norm_eq_abs]
    have hpos : 0 < max ((n : ℝ) + 1) ‖z‖ :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) (le_max_left _ _)
    rw [abs_of_nonneg (div_nonneg (by positivity) hpos.le)]
    exact mul_le_of_le_one_left (norm_nonneg z) ((div_le_one hpos).mpr (le_max_left _ _))
  have hclip_le_n (n : ℕ) (z : H) : ‖clip n z‖ ≤ (n : ℝ) + 1 := by
    simp only [clip, norm_smul, Real.norm_eq_abs]
    have hpos : 0 < max ((n : ℝ) + 1) ‖z‖ :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) (le_max_left _ _)
    rw [abs_of_nonneg (div_nonneg (by positivity) hpos.le), div_mul_eq_mul_div]
    exact (div_le_iff₀ hpos).mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hξ_L2 : MemLp ξ 2 P := (hξ_subg.hasNormSubgaussian hm).memLp_two hξ_meas
  let vn : ℕ → Ω → H := fun n ω ↦ clip n (v ω)
  have hvn_meas (n : ℕ) : AEStronglyMeasurable[m] (vn n) P :=
    (hclip_cont n).comp_aestronglyMeasurable hv_meas
  have hint_zero (n : ℕ) : ∫ ω, ⟪vn n ω, ξ ω⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_condExp_zero hm
      (MemLp.of_bound ((hvn_meas n).mono hm) ((n : ℝ) + 1) (ae_of_all P fun ω ↦ hclip_le_n n _))
      hξ_L2 (hvn_meas n) hξ_zero
  have hbound_pt (z : H) (ω : Ω) (hz : ‖z‖ ≤ ‖v ω‖) :
      ‖⟪z, ξ ω⟫_ℝ‖ ≤
        (lam * σ) * (Real.cosh (lam * ‖S ω‖) * Real.exp (‖ξ ω‖ ^ 2 / σ ^ 2)) := by
    have hsinh_le : Real.sinh (lam * ‖S ω‖) ≤ Real.cosh (lam * ‖S ω‖) := by
      rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(lam * ‖S ω‖))]
    have hv_le : ‖v ω‖ ≤ lam * Real.cosh (lam * ‖S ω‖) := by
      rw [show ‖v ω‖ = lam * Real.sinh (lam * ‖S ω‖) from norm_pinelisGrad hlam (S ω)]
      exact mul_le_mul_of_nonneg_left hsinh_le hlam
    have hξ_le : ‖ξ ω‖ ≤ σ * Real.exp (‖ξ ω‖ ^ 2 / σ ^ 2) := by
      let u : ℝ := ‖ξ ω‖ / σ
      have hu : u ≤ Real.exp (u ^ 2) :=
        (by nlinarith [sq_nonneg (u - 1 / 2)] : u ≤ 1 + u ^ 2).trans
          (by linarith [Real.add_one_le_exp (u ^ 2)])
      have hmul := mul_le_mul_of_nonneg_left hu hξ_subg.pos.le
      rw [show σ * u = ‖ξ ω‖ from mul_div_cancel₀ _ hξ_subg.pos.ne',
        show u ^ 2 = ‖ξ ω‖ ^ 2 / σ ^ 2 from div_pow _ _ 2] at hmul
      exact hmul
    calc ‖⟪z, ξ ω⟫_ℝ‖
        ≤ ‖z‖ * ‖ξ ω‖ := by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm z (ξ ω)
      _ ≤ (lam * Real.cosh (lam * ‖S ω‖)) * (σ * Real.exp (‖ξ ω‖ ^ 2 / σ ^ 2)) :=
          mul_le_mul (hz.trans hv_le) hξ_le (norm_nonneg _) (by positivity)
      _ = (lam * σ) * (Real.cosh (lam * ‖S ω‖) * Real.exp (‖ξ ω‖ ^ 2 / σ ^ 2)) := by ring
  refine ⟨(hdom_int.const_mul (lam * σ)).mono' ((hv_meas.mono hm).inner hξ_meas)
    (ae_of_all P fun ω ↦ hbound_pt (v ω) ω le_rfl), ?_⟩
  have hlim : Tendsto (fun n ↦ ∫ ω, ⟪vn n ω, ξ ω⟫_ℝ ∂P) atTop (𝓝 (∫ ω, ⟪v ω, ξ ω⟫_ℝ ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (lam * σ) * (Real.cosh (lam * ‖S ω‖) * Real.exp (‖ξ ω‖ ^ 2 / σ ^ 2)))
      (fun n ↦ ((hvn_meas n).mono hm).inner hξ_meas) (hdom_int.const_mul (lam * σ))
      (fun n ↦ ae_of_all P fun ω ↦ hbound_pt (vn n ω) ω (hclip_le_self n (v ω)))
      (ae_of_all P fun ω ↦ ?_)
    have hev : (fun _ : ℕ ↦ ⟪v ω, ξ ω⟫_ℝ) =ᶠ[atTop] fun n ↦ ⟪vn n ω, ξ ω⟫_ℝ := by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖v ω‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : ‖v ω‖ ≤ (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
      simp [vn, clip, max_eq_left hle, div_self (by positivity : (n : ℝ) + 1 ≠ 0)]
    exact tendsto_const_nhds.congr' hev
  simp_rw [hint_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma integrable_and_integral_cosh_mul_norm_sum_le {Ω H : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    Integrable (fun ω ↦ Real.cosh (lam * ‖∑ k ∈ Finset.range N, ξ k ω‖)) P ∧
      ∫ ω, Real.cosh (lam * ‖∑ k ∈ Finset.range N, ξ k ω‖) ∂P ≤
        Real.exp ((3 / 2 : ℝ) * lam ^ 2 * ∑ k ∈ Finset.range N, (σ k) ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmeas' : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P :=
      fun k hk ↦ hmeas k (Nat.lt_succ_of_lt hk)
    have hzero' : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0 := fun k hk ↦ hzero k (Nat.lt_succ_of_lt hk)
    have hsubg' : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P :=
      fun k hk ↦ hsubg k (Nat.lt_succ_of_lt hk)
    obtain ⟨hS_cosh_int, hS_cosh_le⟩ := ih hmeas' hzero' hsubg'
    let S : Ω → H := fun ω ↦ ∑ k ∈ Finset.range N, ξ k ω
    let f : Ω → ℝ := fun ω ↦ Real.cosh (lam * ‖S ω‖)
    let g0 : Ω → ℝ := fun ω ↦ Real.exp (‖ξ N ω‖ ^ 2 / (σ N) ^ 2) - 1
    let c : ℝ := (Real.exp ((3 / 2 : ℝ) * (lam * σ N) ^ 2) - 1) / (Real.exp 1 - 1)
    have hS_meas : AEStronglyMeasurable[ℱ N] S P := aestronglyMeasurable_sum_range ℱ hmeas'
    have hf_meas : AEStronglyMeasurable[ℱ N] f P :=
      (show Continuous (fun z : H ↦ Real.cosh (lam * ‖z‖)) by
        fun_prop).comp_aestronglyMeasurable hS_meas
    have hsubgN := hsubg N (Nat.lt_succ_self N)
    have he1_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hg0_ce : P[g0 | ℱ N] ≤ᵐ[P] fun _ ↦ Real.exp 1 - 1 := by
      have hsub := condExp_sub hsubgN.integrable_exp (integrable_const (1 : ℝ)) (ℱ N)
      rw [condExp_const (ℱ.le N) (1 : ℝ)] at hsub
      change P[g0 | ℱ N] =ᵐ[P] P[fun ω ↦ Real.exp (‖ξ N ω‖ ^ 2 / (σ N) ^ 2) | ℱ N] -
        fun _ ↦ (1 : ℝ) at hsub
      filter_upwards [hsub, hsubgN.condExp_exp_le] with ω h1 h2
      simp only [Pi.sub_apply] at h1; linarith
    obtain ⟨hfg0_int, hfg0_le⟩ := integrable_and_integral_mul_le_of_condExp_le (ℱ.le N)
      he1_pos.le hf_meas (ae_of_all P fun _ ↦ (Real.cosh_pos _).le) hS_cosh_int
      (ae_of_all P fun _ ↦ sub_nonneg.mpr (Real.one_le_exp (by positivity)))
      (hsubgN.integrable_exp.sub (integrable_const 1)) hg0_ce
    have hdom_int : Integrable (fun ω ↦ f ω * Real.exp (‖ξ N ω‖ ^ 2 / (σ N) ^ 2)) P := by
      have heq : (fun ω ↦ f ω * Real.exp (‖ξ N ω‖ ^ 2 / (σ N) ^ 2)) = fun ω ↦ f ω + f ω * g0 ω :=
        funext fun ω ↦ by dsimp only [g0]; ring
      rw [heq]; exact hS_cosh_int.add hfg0_int
    obtain ⟨hinner_int, hinner_zero⟩ := integral_pinelisGrad_inner_eq_zero (ℱ.le N) hlam hS_meas
      ((hmeas N (Nat.lt_succ_self N)).mono (ℱ.le (N + 1))) (hzero N (Nat.lt_succ_self N))
      hsubgN hdom_int
    have hc_nn : 0 ≤ c :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) he1_pos.le
    have hupper_int : Integrable (fun ω ↦ (f ω + c * (f ω * g0 ω)) +
        ⟪pinelisGrad lam (S ω), ξ N ω⟫_ℝ) P :=
      (hS_cosh_int.add (hfg0_int.const_mul c)).add hinner_int
    have hpt_le (ω : Ω) : Real.cosh (lam * ‖∑ k ∈ Finset.range (N + 1), ξ k ω‖) ≤
        (f ω + c * (f ω * g0 ω)) + ⟪pinelisGrad lam (S ω), ξ N ω⟫_ℝ := by
      rw [Finset.sum_range_succ]
      have hpin := cosh_mul_norm_add_le_exp_sub hlam (S ω) (ξ N ω)
      have hgrad : lam * (Real.sinh (lam * ‖S ω‖) / ‖S ω‖) * ⟪S ω, ξ N ω⟫_ℝ =
          ⟪pinelisGrad lam (S ω), ξ N ω⟫_ℝ := by simp [pinelisGrad, inner_smul_left]
      have hker := exp_mul_sub_sub_one_le_of_nonneg (mul_nonneg hlam hsubgN.pos.le)
        (div_nonneg (norm_nonneg (ξ N ω)) hsubgN.pos.le)
      rw [show lam * σ N * (‖ξ N ω‖ / σ N) = lam * ‖ξ N ω‖ by field_simp [hsubgN.pos.ne'],
        div_pow] at hker
      have h1 : f ω * (Real.exp (lam * ‖ξ N ω‖) - lam * ‖ξ N ω‖) ≤ f ω * (1 + c * g0 ω) :=
        mul_le_mul_of_nonneg_left (by dsimp only [c, g0]; linarith) (Real.cosh_pos _).le
      dsimp only [f] at h1 ⊢; linarith
    have hSn1_meas : AEStronglyMeasurable (fun ω ↦ Real.cosh (lam *
        ‖∑ k ∈ Finset.range (N + 1), ξ k ω‖)) P :=
      (show Continuous (fun z : H ↦ Real.cosh (lam * ‖z‖)) by
        fun_prop).comp_aestronglyMeasurable ((aestronglyMeasurable_sum_range ℱ hmeas).mono
          (ℱ.le (N + 1)))
    have hSn1_int : Integrable (fun ω ↦ Real.cosh (lam *
        ‖∑ k ∈ Finset.range (N + 1), ξ k ω‖)) P :=
      hupper_int.mono' hSn1_meas (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.cosh_pos _).le]; exact hpt_le ω)
    refine ⟨hSn1_int, ?_⟩
    have hint_step : ∫ ω, Real.cosh (lam * ‖∑ k ∈ Finset.range (N + 1), ξ k ω‖) ∂P ≤
        Real.exp ((3 / 2 : ℝ) * lam ^ 2 * (σ N) ^ 2) * ∫ ω, f ω ∂P := by
      calc ∫ ω, Real.cosh (lam * ‖∑ k ∈ Finset.range (N + 1), ξ k ω‖) ∂P
          ≤ ∫ ω, ((f ω + c * (f ω * g0 ω)) + ⟪pinelisGrad lam (S ω), ξ N ω⟫_ℝ) ∂P :=
            integral_mono hSn1_int hupper_int hpt_le
        _ = (∫ ω, f ω ∂P + c * ∫ ω, f ω * g0 ω ∂P) + 0 := by
            rw [integral_add (f := fun ω ↦ f ω + c * (f ω * g0 ω))
                (g := fun ω ↦ ⟪pinelisGrad lam (S ω), ξ N ω⟫_ℝ)
                (hS_cosh_int.add (hfg0_int.const_mul c)) hinner_int,
              integral_add (f := f) (g := fun ω ↦ c * (f ω * g0 ω))
                hS_cosh_int (hfg0_int.const_mul c),
              integral_const_mul, hinner_zero]
        _ ≤ ∫ ω, f ω ∂P + c * ((Real.exp 1 - 1) * ∫ ω, f ω ∂P) := by rw [add_zero]; gcongr
        _ = Real.exp ((3 / 2 : ℝ) * lam ^ 2 * (σ N) ^ 2) * ∫ ω, f ω ∂P := by
            dsimp only [c]
            have hcancel : (Real.exp ((3 / 2 : ℝ) * (lam * σ N) ^ 2) - 1) / (Real.exp 1 - 1) *
                ((Real.exp 1 - 1) * ∫ ω, f ω ∂P) =
                (Real.exp ((3 / 2 : ℝ) * (lam * σ N) ^ 2) - 1) * ∫ ω, f ω ∂P := by
              field_simp [he1_pos.ne']
            rw [hcancel, show (3 / 2 : ℝ) * (lam * σ N) ^ 2 = (3 / 2 : ℝ) * lam ^ 2 * (σ N) ^ 2 by
              ring]
            ring
    calc ∫ ω, Real.cosh (lam * ‖∑ k ∈ Finset.range (N + 1), ξ k ω‖) ∂P
        ≤ Real.exp ((3 / 2 : ℝ) * lam ^ 2 * (σ N) ^ 2) *
            Real.exp ((3 / 2 : ℝ) * lam ^ 2 * ∑ k ∈ Finset.range N, (σ k) ^ 2) :=
          hint_step.trans (mul_le_mul_of_nonneg_left hS_cosh_le (Real.exp_pos _).le)
      _ = Real.exp ((3 / 2 : ℝ) * lam ^ 2 * ∑ k ∈ Finset.range (N + 1), (σ k) ^ 2) := by
          rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure[m₀] Ω} [IsProbabilityMeasure P]

/-- For a conditionally norm-sub-Gaussian martingale difference sequence in a real Hilbert space
`H` and any `0 ≤ lam`, `ω ↦ Real.cosh (lam * ‖∑ k ∈ range N, ξ k ω‖)` is `P`-integrable. -/
theorem integrable_cosh_mul_norm_sum_range (ℱ : Filtration ℕ m₀)
    {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    Integrable (fun ω ↦ Real.cosh (lam * ‖∑ k ∈ Finset.range N, ξ k ω‖)) P :=
  (integrable_and_integral_cosh_mul_norm_sum_le ℱ N hlam hmeas hzero hsubg).1

/-- Pinelis exponential moment bound for conditionally norm-sub-Gaussian martingale difference
sequences in any real Hilbert space `H`: for all `0 ≤ lam`,
`∫ ω, cosh (lam * ‖∑ k ∈ range N, ξ k ω‖) ∂P ≤ exp ((3 / 2) * lam ^ 2 * ∑ k ∈ range N, (σ k) ^ 2)`.
-/
theorem integral_cosh_mul_norm_sum_le (ℱ : Filtration ℕ m₀)
    {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    ∫ ω, Real.cosh (lam * ‖∑ k ∈ Finset.range N, ξ k ω‖) ∂P ≤
      Real.exp ((3 / 2 : ℝ) * lam ^ 2 * ∑ k ∈ Finset.range N, (σ k) ^ 2) :=
  (integrable_and_integral_cosh_mul_norm_sum_le ℱ N hlam hmeas hzero hsubg).2

end MartingaleMGF

/-! ### 4. Dimension-free martingale tail bounds and weighted corollaries -/

section Concentration

private lemma sum_sq_pos_of_hasCondNormSubgaussian {Ω H : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure[m₀] Ω} (ℱ : Filtration ℕ m₀)
    {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    0 < ∑ k ∈ Finset.range N, (σ k) ^ 2 :=
  Finset.sum_pos (fun k hk ↦ sq_pos_of_pos (hsubg k (Finset.mem_range.mp hk)).pos)
    (Finset.nonempty_range_iff.mpr hN.ne')

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure[m₀] Ω} [IsProbabilityMeasure P]

/-- Chernoff tail bound for a conditionally norm-sub-Gaussian martingale difference sequence in a
real Hilbert space `H`: for `0 < N` and `0 ≤ t`,
`P.real {ω | t ≤ ‖∑ k ∈ range N, ξ k ω‖} ≤ 2 * exp (-(t ^ 2) / (6 * ∑ k ∈ range N, (σ k) ^ 2))`.
-/
theorem measureReal_norm_sum_ge_le (ℱ : Filtration ℕ m₀)
    {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    P.real {ω | t ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖} ≤
      2 * Real.exp (-(t ^ 2) / (6 * ∑ k ∈ Finset.range N, (σ k) ^ 2)) := by
  set V : ℝ := ∑ k ∈ Finset.range N, (σ k) ^ 2
  have hV : 0 < V := sum_sq_pos_of_hasCondNormSubgaussian ℱ hN hsubg
  let lam : ℝ := t / (3 * V)
  have hlam : 0 ≤ lam := div_nonneg ht (by positivity)
  have hsub : {ω | t ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖} ⊆
      {ω | Real.cosh (lam * t) ≤ Real.cosh (lam * ‖∑ k ∈ Finset.range N, ξ k ω‖)} := fun _ hω ↦
    cosh_mono_nonneg (mul_nonneg hlam ht) (mul_le_mul_of_nonneg_left hω hlam)
  have hmeas_le : Real.cosh (lam * t) * P.real {ω | t ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖} ≤
      Real.exp ((3 / 2 : ℝ) * lam ^ 2 * V) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.cosh_pos _).le).trans <|
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ (Real.cosh_pos _).le)
        (integrable_cosh_mul_norm_sum_range ℱ N hlam hmeas hzero hsubg) (Real.cosh (lam * t))).trans
        (integral_cosh_mul_norm_sum_le ℱ N hlam hmeas hzero hsubg)
  have hcosh_lb : Real.exp (lam * t) / 2 ≤ Real.cosh (lam * t) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(lam * t))]
  have hdiv := (le_div_iff₀' (by positivity : 0 < Real.exp (lam * t) / 2)).mpr
    ((mul_le_mul_of_nonneg_right hcosh_lb measureReal_nonneg).trans hmeas_le)
  refine hdiv.trans_eq ?_
  rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.exp_sub]
  congr 2; dsimp only [lam]; field_simp [hV.ne']; ring

/-- High-probability concentration inequality for a conditionally norm-sub-Gaussian martingale
difference sequence in a real Hilbert space `H` (closed threshold, sharp `√2 + √2 γ` constant):
for `0 < N` and `0 ≤ γ`,
`P.real {ω | (√2 + √2 * γ) * √(∑ k ∈ range N, (σ k) ^ 2) ≤ ‖∑ k ∈ range N, ξ k ω‖}`
is at most `exp (-γ ^ 2 / 3)`. -/
theorem measureReal_norm_sum_ge_sqrt_two_add_sqrt_two_mul_le (ℱ : Filtration ℕ m₀)
    {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} {N : ℕ} (hN : 0 < N) {γ : ℝ} (hγ : 0 ≤ γ)
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    P.real {ω | (Real.sqrt 2 + Real.sqrt 2 * γ) * Real.sqrt (∑ k ∈ Finset.range N, (σ k) ^ 2) ≤
        ‖∑ k ∈ Finset.range N, ξ k ω‖} ≤
      Real.exp (-(γ ^ 2) / 3) := by
  set V : ℝ := ∑ k ∈ Finset.range N, (σ k) ^ 2
  have hV : 0 < V := sum_sq_pos_of_hasCondNormSubgaussian ℱ hN hsubg
  by_cases hγ1 : γ ≤ 1
  · have hsub : {ω | (Real.sqrt 2 + Real.sqrt 2 * γ) * Real.sqrt V ≤
        ‖∑ k ∈ Finset.range N, ξ k ω‖} ⊆ {ω | 2 * V ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖ ^ 2} := by
      intro ω hω
      have h1 : Real.sqrt 2 * Real.sqrt V ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖ :=
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (Real.sqrt_nonneg V)).trans hω
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rwa [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hV.le] at hsq
    have hL2_sum : MemLp (fun ω ↦ ∑ k ∈ Finset.range N, ξ k ω) 2 P :=
      memLp_sum_range fun k hk ↦
        ((hsubg k hk).hasNormSubgaussian (ℱ.le k)).memLp_two ((hmeas k hk).mono (ℱ.le (k + 1)))
    have hhalf : P.real {ω | 2 * V ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖ ^ 2} ≤ 1 / 2 := by
      have h1 : 2 * V * P.real {ω | 2 * V ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖ ^ 2} ≤ V :=
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _)
          ((memLp_two_iff_integrable_sq_norm hL2_sum.aestronglyMeasurable).mp hL2_sum)
          (2 * V)).trans (integral_norm_sum_sq_le_sum_sq ℱ N hmeas hzero hsubg)
      exact ((le_div_iff₀' (by positivity : 0 < 2 * V)).mpr h1).trans_eq (by field_simp [hV.ne'])
    have hexp_cube : Real.exp (1 / 3 : ℝ) ≤ 2 := by
      have hpow : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      by_contra hgt; push Not at hgt
      have hge := pow_le_pow_left₀ zero_le_two hgt.le 3
      linarith [Real.exp_one_lt_d9]
    have hhalf_le : (1 / 2 : ℝ) ≤ Real.exp (-(γ ^ 2) / 3) := by
      calc (1 / 2 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) hexp_cube
        _ ≤ Real.exp (-(γ ^ 2) / 3) := Real.exp_le_exp.mpr (by nlinarith)
    exact ((measureReal_mono hsub).trans hhalf).trans hhalf_le
  · push Not at hγ1
    set t : ℝ := (Real.sqrt 2 + Real.sqrt 2 * γ) * Real.sqrt V
    have ht_sq : t ^ 2 = 2 * (1 + γ) ^ 2 * V := by
      rw [show t = Real.sqrt 2 * (1 + γ) * Real.sqrt V by dsimp only [t]; ring,
        mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hV.le]
    have hexp_arg : -(t ^ 2) / (6 * V) ≤ -1 + -(γ ^ 2) / 3 := by
      rw [ht_sq, show -(2 * (1 + γ) ^ 2 * V) / (6 * V) = -((1 + γ) ^ 2) / 3 by
        field_simp [hV.ne']; ring]
      nlinarith
    have h2e : 2 * Real.exp (-1 : ℝ) ≤ 1 := by
      rw [Real.exp_neg]
      have h := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)] :
        (2 : ℝ) ≤ Real.exp 1) (inv_nonneg.mpr (Real.exp_pos 1).le)
      rwa [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at h
    calc P.real {ω | t ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖}
        ≤ 2 * Real.exp (-1 + -(γ ^ 2) / 3) :=
          (measureReal_norm_sum_ge_le ℱ hN (t := t) (by positivity) hmeas hzero hsubg).trans
            (by gcongr)
      _ = (2 * Real.exp (-1 : ℝ)) * Real.exp (-(γ ^ 2) / 3) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (-(γ ^ 2) / 3) := by
          simpa using mul_le_mul_of_nonneg_right h2e (Real.exp_pos (-(γ ^ 2) / 3)).le

/-- High-probability concentration inequality for a conditionally norm-sub-Gaussian martingale
difference sequence in a real Hilbert space `H` (closed threshold, simplified `√2 + 2 γ` constant):
for `0 < N` and `0 ≤ γ`,
`P.real {ω | (√2 + 2 * γ) * √(∑ k ∈ range N, (σ k) ^ 2) ≤ ‖∑ k ∈ range N, ξ k ω‖}`
is at most `exp (-γ ^ 2 / 3)`. -/
theorem measureReal_norm_sum_ge_sqrt_two_add_two_mul_le (ℱ : Filtration ℕ m₀)
    {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} {N : ℕ} (hN : 0 < N) {γ : ℝ} (hγ : 0 ≤ γ)
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    P.real {ω | (Real.sqrt 2 + 2 * γ) * Real.sqrt (∑ k ∈ Finset.range N, (σ k) ^ 2) ≤
        ‖∑ k ∈ Finset.range N, ξ k ω‖} ≤
      Real.exp (-(γ ^ 2) / 3) := by
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
  have hsub : {ω | (Real.sqrt 2 + 2 * γ) * Real.sqrt (∑ k ∈ Finset.range N, (σ k) ^ 2) ≤
        ‖∑ k ∈ Finset.range N, ξ k ω‖} ⊆
      {ω | (Real.sqrt 2 + Real.sqrt 2 * γ) * Real.sqrt (∑ k ∈ Finset.range N, (σ k) ^ 2) ≤
        ‖∑ k ∈ Finset.range N, ξ k ω‖} := fun _ hω ↦
    (mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)).trans hω
  exact (measureReal_mono hsub).trans
    (measureReal_norm_sum_ge_sqrt_two_add_sqrt_two_mul_le ℱ hN hγ hmeas hzero hsubg)

/-- Strict-threshold version of `measureReal_norm_sum_ge_sqrt_two_add_sqrt_two_mul_le`, valid for
every `N : ℕ` (including `N = 0`). -/
theorem measureReal_norm_sum_gt_sqrt_two_add_sqrt_two_mul_le (ℱ : Filtration ℕ m₀)
    {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    P.real {ω | (Real.sqrt 2 + Real.sqrt 2 * γ) * Real.sqrt (∑ k ∈ Finset.range N, (σ k) ^ 2) <
        ‖∑ k ∈ Finset.range N, ξ k ω‖} ≤
      Real.exp (-(γ ^ 2) / 3) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [(Real.exp_pos _).le]
  · exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
      (measureReal_norm_sum_ge_sqrt_two_add_sqrt_two_mul_le ℱ hN hγ hmeas hzero hsubg)

/-- Strict-threshold version of `measureReal_norm_sum_ge_sqrt_two_add_two_mul_le`, valid for every
`N : ℕ` (including `N = 0`). -/
theorem measureReal_norm_sum_gt_sqrt_two_add_two_mul_le (ℱ : Filtration ℕ m₀)
    {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    P.real {ω | (Real.sqrt 2 + 2 * γ) * Real.sqrt (∑ k ∈ Finset.range N, (σ k) ^ 2) <
        ‖∑ k ∈ Finset.range N, ξ k ω‖} ≤
      Real.exp (-(γ ^ 2) / 3) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [(Real.exp_pos _).le]
  · exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
      (measureReal_norm_sum_ge_sqrt_two_add_two_mul_le ℱ hN hγ hmeas hzero hsubg)

/-- Confidence-level `δ ∈ (0, 1]` concentration bound for a conditionally norm-sub-Gaussian
martingale difference sequence in a real Hilbert space `H`. -/
theorem measureReal_norm_sum_gt_delta_le (ℱ : Filtration ℕ m₀)
    {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} (N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    P.real {ω | (Real.sqrt 2 + Real.sqrt 2 * Real.sqrt (3 * Real.log (1 / δ))) *
        Real.sqrt (∑ k ∈ Finset.range N, (σ k) ^ 2) < ‖∑ k ∈ Finset.range N, ξ k ω‖} ≤ δ := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  refine (measureReal_norm_sum_gt_sqrt_two_add_sqrt_two_mul_le ℱ N
    (γ := Real.sqrt (3 * Real.log (1 / δ))) (Real.sqrt_nonneg _) hmeas hzero hsubg).trans_eq ?_
  rw [Real.sq_sqrt (by positivity), show -(3 * Real.log (1 / δ)) / 3 = -Real.log (1 / δ) by ring,
    one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]

/-- Predictably-weighted martingale concentration corollary: if `w k : Ω → ℝ` is `ℱ k`-a.e.
strongly measurable and a.s. bounded by `M k > 0`, then `∑ k < N, w k • ξ k` satisfies the
martingale tail bound with effective variance proxy `∑ k < N, (M k * σ k) ^ 2`. -/
theorem measureReal_norm_sum_smul_ge_sqrt_two_add_sqrt_two_mul_le (ℱ : Filtration ℕ m₀)
    {w : ℕ → Ω → ℝ} {M : ℕ → ℝ} {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} {N : ℕ} (hN : 0 < N) {γ : ℝ}
    (hγ : 0 ≤ γ)
    (hw_meas : ∀ k < N, AEStronglyMeasurable[ℱ k] (w k) P)
    (hM_pos : ∀ k < N, 0 < M k)
    (hw_le : ∀ k < N, ∀ᵐ ω ∂P, |w k ω| ≤ M k)
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    P.real {ω | (Real.sqrt 2 + Real.sqrt 2 * γ) *
        Real.sqrt (∑ k ∈ Finset.range N, (M k * σ k) ^ 2) ≤
        ‖∑ k ∈ Finset.range N, w k ω • ξ k ω‖} ≤
      Real.exp (-(γ ^ 2) / 3) := by
  have hsubg' : ∀ k < N, HasCondNormSubgaussian (ℱ k) (w k • ξ k) (M k * σ k) P := fun k hk ↦
    (hsubg k hk).smul_of_abs_le (hM_pos k hk) ((hw_meas k hk).mono (ℱ.le k)) (hw_le k hk)
  have hmeas' : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (w k • ξ k) P := fun k hk ↦
    ((hw_meas k hk).mono (ℱ.mono (Nat.le_succ k))).smul (hmeas k hk)
  have hzero' : ∀ k < N, P[w k • ξ k | ℱ k] =ᵐ[P] 0 := fun k hk ↦ by
    have hpull := condExp_smul_of_aestronglyMeasurable_left (hw_meas k hk)
      (((hsubg' k hk).hasNormSubgaussian (ℱ.le k)).integrable ((hmeas' k hk).mono (ℱ.le (k + 1))))
      (((hsubg k hk).hasNormSubgaussian (ℱ.le k)).integrable ((hmeas k hk).mono (ℱ.le (k + 1))))
    filter_upwards [hpull, hzero k hk] with ω h1 h2; simp [h1, h2]
  exact measureReal_norm_sum_ge_sqrt_two_add_sqrt_two_mul_le ℱ hN hγ hmeas' hzero' hsubg'

/-- Predictably-masked martingale concentration corollary: masking each increment `ξ k` by a
predictable event `A k ∈ ℱ k` preserves the martingale tail bound with the same parameters `σ k`.
-/
theorem measureReal_norm_sum_indicator_ge_sqrt_two_add_two_mul_le (ℱ : Filtration ℕ m₀)
    {A : ℕ → Set Ω} {ξ : ℕ → Ω → H} {σ : ℕ → ℝ} {N : ℕ} (hN : 0 < N) {γ : ℝ} (hγ : 0 ≤ γ)
    (hA : ∀ k < N, MeasurableSet[ℱ k] (A k))
    (hmeas : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P)
    (hzero : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0)
    (hsubg : ∀ k < N, HasCondNormSubgaussian (ℱ k) (ξ k) (σ k) P) :
    P.real {ω | (Real.sqrt 2 + 2 * γ) * Real.sqrt (∑ k ∈ Finset.range N, (σ k) ^ 2) ≤
        ‖∑ k ∈ Finset.range N, (A k).indicator (ξ k) ω‖} ≤
      Real.exp (-(γ ^ 2) / 3) := by
  have hmeas' : ∀ k < N, AEStronglyMeasurable[ℱ (k + 1)] ((A k).indicator (ξ k)) P := fun k hk ↦ by
    have hAk : MeasurableSet[ℱ (k + 1)] (A k) := ℱ.mono (Nat.le_succ k) _ (hA k hk)
    exact ((hmeas k hk).stronglyMeasurable_mk.indicator hAk).aestronglyMeasurable.congr
      ((hmeas k hk).ae_eq_mk.symm.mono fun ω hω ↦ by
        classical
        by_cases h : ω ∈ A k <;> simp [h, hω])
  have hsubg' : ∀ k < N, HasCondNormSubgaussian (ℱ k) ((A k).indicator (ξ k)) (σ k) P := fun k hk ↦
    (hsubg k hk).indicator (ℱ.le k _ (hA k hk))
  have hzero' : ∀ k < N, P[(A k).indicator (ξ k) | ℱ k] =ᵐ[P] 0 := fun k hk ↦ by
    have hind := condExp_indicator
      (((hsubg k hk).hasNormSubgaussian (ℱ.le k)).integrable ((hmeas k hk).mono (ℱ.le (k + 1))))
      (hA k hk)
    filter_upwards [hind, hzero k hk] with ω h1 h2
    rw [h1]
    classical
    by_cases hω : ω ∈ A k <;> simp [hω, h2]
  exact measureReal_norm_sum_ge_sqrt_two_add_two_mul_le ℱ hN hγ hmeas' hzero' hsubg'

end Concentration

/-! ### 5. Positive and sharpness witnesses -/

section Witnesses

/-- Positive Hilbert-space martingale witness on `EuclideanSpace ℝ (Fin 2)` under the product of
two Rademacher laws: the adapted increments `ξ 0 ω = ω 0 • e 0` and
`ξ 1 ω = ω 1 • (if ω 0 = 1 then e 1 else e 0)` form a non-independent conditional
`1`-norm-sub-Gaussian martingale difference sequence satisfying a strictly nontrivial tail bound
`≤ exp (-3) < 1`. -/
theorem exists_nontrivial_condNormSubgaussian_martingale_witness :
    ∃ (P : Measure (Fin 2 → ℝ))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → ℝ)))
      (ξ : ℕ → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure P ∧
        (∀ k < 2, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P) ∧
        (∀ k < 2, P[ξ k | ℱ k] =ᵐ[P] 0) ∧
        (∀ k < 2, HasCondNormSubgaussian (ℱ k) (ξ k) 1 P) ∧
        P.real {ω | (Real.sqrt 2 + Real.sqrt 2 * 3) *
          Real.sqrt (∑ _k ∈ Finset.range 2, (1 : ℝ) ^ 2) ≤
          ‖∑ k ∈ Finset.range 2, ξ k ω‖} ≤ Real.exp (-3) ∧
        Real.exp (-3 : ℝ) < 1 := by
  let P : Measure (Fin 2 → ℝ) :=
    Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
  have hm1_le : MeasurableSpace.comap (fun ω : Fin 2 → ℝ ↦ ω 0) inferInstance ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin 2 → ℝ)) :=
    (measurable_pi_apply (a := (0 : Fin 2)) : Measurable (fun ω : Fin 2 → ℝ ↦ ω 0)).comap_le
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → ℝ)) :=
    { seq := fun n ↦
        if n = 0 then ⊥
        else if n = 1 then MeasurableSpace.comap (fun ω : Fin 2 → ℝ ↦ ω 0) inferInstance
        else MeasurableSpace.pi
      mono' := by
        intro i j hij
        rcases i with _ | _ | i
        · exact bot_le
        · rcases j with _ | _ | j
          · omega
          · exact le_rfl
          · simpa using hm1_le
        · rcases j with _ | _ | j
          · omega
          · omega
          · exact le_rfl
      le' := by
        rintro (_ | _ | _)
        · exact bot_le
        · exact hm1_le
        · exact le_rfl }
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let dir : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun ω ↦ if ω 0 = 1 then e1 else e0
  let ξ : ℕ → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
    if k = 0 then ω 0 • e0 else if k = 1 then ω 1 • dir ω else 0
  have h_eval (i : Fin 2) :
      MeasurePreserving (fun ω : Fin 2 → ℝ ↦ ω i) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i
  have h_abs_one (i : Fin 2) : ∀ᵐ ω ∂P, |ω i| = 1 := by
    filter_upwards [(h_eval i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id)] with ω hω
    rcases hω with h | h <;> simp [show ω i = _ from h]
  have hdir_m1 : StronglyMeasurable[ℱ 1] dir :=
    stronglyMeasurable_const.ite ⟨{1}, measurableSet_singleton 1, rfl⟩ stronglyMeasurable_const
  have hmeas : ∀ k < 2, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P := by
    intro k hk
    interval_cases k
    · exact ((Measurable.of_comap_le le_rfl).stronglyMeasurable.smul
        stronglyMeasurable_const).aestronglyMeasurable
    · exact (continuous_apply (1 : Fin 2)).aestronglyMeasurable.smul
        (hdir_m1.mono (ℱ.le 1)).aestronglyMeasurable
  have hmean_coord (i : Fin 2) : ∫ ω, ω i ∂P = 0 := by
    have h1 : ∫ ω, ω i ∂P = ∫ r, r ∂TauCeti.Probability.rademacherMeasure := by
      rw [← (h_eval i).map_eq,
        integral_map (f := fun r : ℝ ↦ r) (h_eval i).measurable.aemeasurable
          aestronglyMeasurable_id]
    rw [h1]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have hzero : ∀ k < 2, P[ξ k | ℱ k] =ᵐ[P] 0 := by
    intro k hk
    interval_cases k
    · change P[fun ω ↦ ω 0 • e0 | ⊥] =ᵐ[P] 0
      rw [condExp_bot]
      exact ae_of_all P fun _ ↦ by
        simp only [Pi.zero_apply]
        rw [integral_smul_const, hmean_coord 0, zero_smul]
    · change P[fun ω ↦ ω 1 • dir ω | ℱ 1] =ᵐ[P] 0
      have hcoord_int : Integrable (fun ω : Fin 2 → ℝ ↦ ω 1) P :=
        (integrable_const (1 : ℝ)).mono' (continuous_apply (1 : Fin 2)).aestronglyMeasurable (by
          filter_upwards [h_abs_one 1] with ω hω; rw [Real.norm_eq_abs, hω])
      have hξ1_int : Integrable (fun ω ↦ ω 1 • dir ω) P :=
        (integrable_const (1 : ℝ)).mono' (hmeas 1 (by omega)) (by
          filter_upwards [h_abs_one 1] with ω hω
          have hdn : ‖dir ω‖ = 1 := by by_cases h : ω 0 = 1 <;> simp [dir, h, e0, e1]
          rw [norm_smul, Real.norm_eq_abs, hω, hdn, mul_one])
      have hpull : P[fun ω ↦ ω 1 • dir ω | ℱ 1] =ᵐ[P]
          fun ω ↦ P[fun ω ↦ ω 1 | ℱ 1] ω • dir ω :=
        condExp_smul_of_aestronglyMeasurable_right hcoord_int hξ1_int
          hdir_m1.aestronglyMeasurable
      have hind10 :
          Indep (MeasurableSpace.comap (fun ω : Fin 2 → ℝ ↦ ω 1) inferInstance) (ℱ 1) P :=
        (iIndepFun_pi (μ := fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
          (X := fun _ r ↦ r) (fun _ ↦ aemeasurable_id)).indepFun (by decide : (1 : Fin 2) ≠ 0)
      have hce1 := condExp_indep_eq
        (measurable_pi_apply (a := (1 : Fin 2)) : Measurable (fun ω : Fin 2 → ℝ ↦ ω 1)).comap_le
        (ℱ.le 1) (Measurable.of_comap_le le_rfl).stronglyMeasurable hind10
      filter_upwards [hpull, hce1] with ω h1 h2
      simp only [Pi.zero_apply]
      rw [h1, h2, hmean_coord 1, zero_smul]
  have hsubg : ∀ k < 2, HasCondNormSubgaussian (ℱ k) (ξ k) 1 P := by
    intro k hk
    refine HasCondNormSubgaussian.of_norm_le (ℱ.le k) one_pos
      ((hmeas k hk).mono (ℱ.le (k + 1))) ?_
    interval_cases k
    · filter_upwards [h_abs_one 0] with ω hω; simp [ξ, e0, norm_smul, hω]
    · filter_upwards [h_abs_one 1] with ω hω
      have hdn : ‖dir ω‖ = 1 := by by_cases h : ω 0 = 1 <;> simp [dir, h, e0, e1]
      simp [ξ, norm_smul, hω, hdn]
  have htail : P.real {ω | (Real.sqrt 2 + Real.sqrt 2 * 3) *
      Real.sqrt (∑ _k ∈ Finset.range 2, (1 : ℝ) ^ 2) ≤ ‖∑ k ∈ Finset.range 2, ξ k ω‖} ≤
      Real.exp (-3) :=
    (measureReal_norm_sum_ge_sqrt_two_add_sqrt_two_mul_le ℱ (N := 2) (by omega)
      (γ := 3) (by norm_num) hmeas hzero hsubg).trans_eq (by congr 1; norm_num)
  exact ⟨P, ℱ, ξ, inferInstance, inferInstance, hmeas, hzero, hsubg, htail,
    by rw [Real.exp_lt_one_iff]; norm_num⟩

/-- Sharpness witness for the zero conditional mean hypothesis: constant increments `ξ k ω = 1`
under `TauCeti.Probability.rademacherMeasure` with the constant filtration are adapted and
conditionally `1`-norm-sub-Gaussian, fail `P[ξ 0 | ℱ 0] =ᵐ[P] 0`, and violate the martingale
concentration bound at `N = 16` and `γ = 1`. -/
theorem exists_nonzero_condMean_violates_martingale_concentration :
    ∃ (P : Measure ℝ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ)) (ξ : ℕ → ℝ → ℝ),
      IsProbabilityMeasure P ∧
      (∀ k < 16, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P) ∧
      (∀ k < 16, HasCondNormSubgaussian (ℱ k) (ξ k) 1 P) ∧
      ¬ (P[ξ 0 | ℱ 0] =ᵐ[P] 0) ∧
      Real.exp (-(1 : ℝ) ^ 2 / 3) <
        P.real {ω | (Real.sqrt 2 + 2 * 1) * Real.sqrt (∑ _k ∈ Finset.range 16, (1 : ℝ) ^ 2) ≤
          ‖∑ k ∈ Finset.range 16, ξ k ω‖} := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ) :=
    { seq := fun _ ↦ inferInstance, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  let ξ : ℕ → ℝ → ℝ := fun _ _ ↦ (1 : ℝ)
  have hmeas : ∀ k < 16, AEStronglyMeasurable[ℱ (k + 1)] (ξ k) P := fun _ _ ↦
    aestronglyMeasurable_const
  have hsubg : ∀ k < 16, HasCondNormSubgaussian (ℱ k) (ξ k) 1 P := fun k _ ↦
    HasCondNormSubgaussian.of_norm_le (ℱ.le k) one_pos aestronglyMeasurable_const
      (ae_of_all P fun _ ↦ by norm_num)
  have hnot_zero : ¬ (P[ξ 0 | ℱ 0] =ᵐ[P] 0) := by
    intro h
    have h2 : ∫ ω, P[ξ 0 | ℱ 0] ω ∂P = 0 := by rw [integral_congr_ae h]; simp
    rw [condExp_const (ℱ.le 0) (1 : ℝ)] at h2
    simp at h2
  have hevent : {ω : ℝ | (Real.sqrt 2 + 2 * 1) * Real.sqrt (∑ _k ∈ Finset.range 16, (1 : ℝ) ^ 2) ≤
      ‖∑ k ∈ Finset.range 16, ξ k ω‖} = Set.univ := by
    ext ω
    simp only [ξ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_pow,
      Nat.cast_ofNat, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
    rw [h16, Real.norm_of_nonneg (by norm_num)]
    linarith
  refine ⟨P, ℱ, ξ, inferInstance, hmeas, hsubg, hnot_zero, ?_⟩
  rw [hevent, probReal_univ, Real.exp_lt_one_iff]
  norm_num

end Witnesses

end ProbabilityTheory
