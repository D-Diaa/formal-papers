module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Polar Lift, Unit-Circle, and Branch-Cut-Free Logarithm Estimates

This module provides reusable analytic and topological estimates for planar maps in polar
coordinates `z = ρ * exp (θ * I)` on `ℂ`, including Lipschitz and periodicity lemmas for the
unit-circle parametrization `rotUnit`, branch-cut-free complex logarithm bounds near `1`,
first-order square-root and norm-perturbation difference estimates, and homeomorphism onto the
unit circle for positive continuous `2π`-periodic radial graphs.

## Main declarations

- `Dynamics.rotUnit`, `Dynamics.rotUnit_def`, `Dynamics.rotUnit_add_two_pi`,
  `Dynamics.rotUnit_add_int_two_pi`, `Dynamics.norm_rotUnit`, `Dynamics.rotUnit_ne_zero`,
  `Dynamics.norm_rotUnit_sub_le`, `Dynamics.norm_mul_rotUnit`, `Dynamics.norm_mul_rotUnit_sub_le`,
  `Dynamics.rotUnit_arg_of_norm_one`, `Dynamics.rotUnit_eq_iff`: elementary identities,
  Lipschitz bounds, and `2π`-periodicity for `θ ↦ Complex.exp ((θ : ℂ) * Complex.I)`.
- `Dynamics.periodic_add_int_two_pi`: integer-multiple `2π`-periodicity for real functions.
- `Dynamics.log_lipschitz_on_quarter_ball`: `(4 / 3)`-Lipschitz bound for `Complex.log` on
  `Metric.ball (1 : ℂ) (1 / 4)`.
- `Dynamics.sqrt_one_add_sq_norm_diff_bound` and `Dynamics.norm_pert_diff_bound`: quadratic-error
  radial expansion and two-point norm-perturbation estimates near `1 ∈ ℂ`.
- `Dynamics.homeo_sphere_of_periodic_graph`: homeomorphism onto `Metric.sphere (0 : ℂ) 1` for
  a scaled positive continuous `2π`-periodic radial graph under standard Lean axioms.
-/

public section

open Filter Metric Set Topology

namespace Dynamics

section PolarLiftEstimates

/-- The unit-circle parametrization `θ ↦ Complex.exp ((θ : ℂ) * Complex.I)`. -/
noncomputable def rotUnit (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

/-- Definitional expansion of `rotUnit`. -/
theorem rotUnit_def (θ : ℝ) : rotUnit θ = Complex.exp ((θ : ℂ) * Complex.I) := by rfl

/-- `rotUnit` is `2π`-periodic. -/
theorem rotUnit_add_two_pi (θ : ℝ) : rotUnit (θ + 2 * Real.pi) = rotUnit θ := by
  simp [rotUnit, add_mul, Complex.exp_add]

/-- `rotUnit` is invariant under adding any integer multiple of `2π`. -/
theorem rotUnit_add_int_two_pi (θ : ℝ) (k : ℤ) :
    rotUnit (θ + (k : ℝ) * (2 * Real.pi)) = rotUnit θ := by
  have hstep : ∀ m : ℤ, rotUnit (θ + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
      rotUnit (θ + (m : ℝ) * (2 * Real.pi)) := fun m ↦ by
    have heq : θ + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (θ + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [heq, rotUnit_add_two_pi]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => simpa [← ih] using hstep (k : ℤ)
  | pred k ih =>
    have hb := hstep ((-↑k - 1 : ℤ))
    have heq : ((-↑k - 1 : ℤ) + 1 : ℤ) = (-↑k : ℤ) := by ring
    rw [heq] at hb
    exact hb.symm.trans ih

/-- Every value of `rotUnit` has norm `1`. -/
@[simp] theorem norm_rotUnit (θ : ℝ) : ‖rotUnit θ‖ = 1 := by
  simp [rotUnit]

/-- Every value of `rotUnit` is nonzero. -/
theorem rotUnit_ne_zero (θ : ℝ) : rotUnit θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_rotUnit]; norm_num)

/-- `rotUnit` is `1`-Lipschitz. -/
theorem norm_rotUnit_sub_le (θ₁ θ₂ : ℝ) :
    ‖rotUnit θ₁ - rotUnit θ₂‖ ≤ |θ₁ - θ₂| := by
  have hd : ∀ t : ℝ, HasDerivAt rotUnit (Complex.I * rotUnit t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) (1 * Complex.I) t :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    have h2 : HasDerivAt rotUnit (rotUnit t * (1 * Complex.I)) t := h1.cexp
    convert h2 using 1
    ring
  have hbound : ∀ t ∈ Set.univ, ‖deriv rotUnit t‖ ≤ 1 := by
    intro t _
    rw [(hd t).deriv, norm_mul, Complex.norm_I, one_mul, norm_rotUnit]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hd t).differentiableAt) hbound (mem_univ θ₂) (mem_univ θ₁)
  simpa [Real.norm_eq_abs, one_mul] using hmvt

/-- Norm of a real scalar multiple of `rotUnit θ`. -/
theorem norm_mul_rotUnit (ρ θ : ℝ) : ‖(ρ : ℂ) * rotUnit θ‖ = |ρ| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_rotUnit, mul_one]

/-- Polar-coordinate Lipschitz difference bound for `(ρ : ℂ) * rotUnit θ`. -/
theorem norm_mul_rotUnit_sub_le {ρ₁ ρ₂ θ₁ θ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) :
    ‖(ρ₁ : ℂ) * rotUnit θ₁ - (ρ₂ : ℂ) * rotUnit θ₂‖ ≤
      |ρ₁ - ρ₂| + ρ₁ * |θ₁ - θ₂| := by
  have hdiff : (ρ₁ : ℂ) * rotUnit θ₁ - (ρ₂ : ℂ) * rotUnit θ₂ =
      ((ρ₁ - ρ₂ : ℝ) : ℂ) * rotUnit θ₂ + (ρ₁ : ℂ) * (rotUnit θ₁ - rotUnit θ₂) := by
    push_cast
    ring
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul_rotUnit, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₁]
  gcongr
  exact norm_rotUnit_sub_le θ₁ θ₂

/-- Recovering a unit complex number `z` as `rotUnit (Complex.arg z)`. -/
theorem rotUnit_arg_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    rotUnit (Complex.arg z) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h

/-- Two angles yield the same `rotUnit` value only when they differ by an integer multiple of
`2π`. -/
theorem rotUnit_eq_iff {θ₁ θ₂ : ℝ} (h : rotUnit θ₁ = rotUnit θ₂) :
    ∃ k : ℤ, θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
  rcases Complex.exp_eq_exp_iff_exists_int.mp h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have him := congr_arg Complex.im hk
  simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] using him

/-- Any `2π`-periodic function `ℝ → ℝ` is invariant under shifts by integer multiples of
`2π`. -/
theorem periodic_add_int_two_pi {φ : ℝ → ℝ}
    (hper : ∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ) (θ : ℝ) (k : ℤ) :
    φ (θ + (k : ℝ) * (2 * Real.pi)) = φ θ := by
  have hstep : ∀ m : ℤ, φ (θ + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
      φ (θ + (m : ℝ) * (2 * Real.pi)) := fun m ↦ by
    have heq : θ + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (θ + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [heq, hper]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => simpa [← ih] using hstep (k : ℤ)
  | pred k ih =>
    have hb := hstep ((-↑k - 1 : ℤ))
    have heq : ((-↑k - 1 : ℤ) + 1 : ℤ) = (-↑k : ℤ) := by ring
    rw [heq] at hb
    exact hb.symm.trans ih

/-- On `Metric.ball (1 : ℂ) (1 / 4)`, `Complex.log` is `(4 / 3)`-Lipschitz without branch cuts.
-/
theorem log_lipschitz_on_quarter_ball {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.ball (1 : ℂ) (1 / 4))
    (hz₂ : z₂ ∈ Metric.ball (1 : ℂ) (1 / 4)) :
    ‖Complex.log z₁ - Complex.log z₂‖ ≤ (4 / 3 : ℝ) * ‖z₁ - z₂‖ := by
  have hslit : ∀ z ∈ Metric.ball (1 : ℂ) (1 / 4), z ∈ Complex.slitPlane := by
    intro z hz
    left
    have hre : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
    have hlt : ‖z - 1‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hre_sub : (z - 1).re = z.re - 1 := by simp
    linarith [abs_le.mp hre]
  have hdiff : ∀ z ∈ Metric.ball (1 : ℂ) (1 / 4), DifferentiableAt ℝ Complex.log z := by
    intro z hz
    exact (Complex.hasStrictFDerivAt_log_real (hslit z hz)).differentiableAt
  have hbound : ∀ z ∈ Metric.ball (1 : ℂ) (1 / 4), ‖fderiv ℝ Complex.log z‖ ≤ 4 / 3 := by
    intro z hz
    rw [(Complex.hasStrictFDerivAt_log_real (hslit z hz)).hasFDerivAt.fderiv]
    have hz_norm : 3 / 4 < ‖z‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := norm_sub_norm_le 1 z
      have hlt : ‖z - 1‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have hz_pos : 0 < ‖z‖ := by linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul, norm_mul, norm_inv]
    calc ‖z‖⁻¹ * ‖v‖ ≤ (3 / 4 : ℝ)⁻¹ * ‖v‖ := by gcongr
      _ = (4 / 3 : ℝ) * ‖v‖ := by norm_num
  exact (convex_ball (1 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound hz₂ hz₁

/-- First-order square-root expansion error bound `|√(1 + a + b) - (1 + a / 2)| ≤ b + a ^ 2`
when `|a| ≤ 1 / 4` and `0 ≤ b`. -/
theorem sqrt_one_add_sq_norm_diff_bound {a b : ℝ}
    (ha : |a| ≤ 1 / 4) (hb : 0 ≤ b) :
    |Real.sqrt (1 + a + b) - (1 + a / 2)| ≤ b + a ^ 2 := by
  have ha1 : -(1 / 4) ≤ a := (abs_le.mp ha).1
  have ha2_le : a ≤ 1 / 4 := (abs_le.mp ha).2
  have h1ab : 0 ≤ 1 + a + b := by linarith
  have hsqrt_lb : 1 / 2 ≤ Real.sqrt (1 + a + b) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_pos : 1 ≤ Real.sqrt (1 + a + b) + (1 + a / 2) := by linarith
  have hne : Real.sqrt (1 + a + b) + (1 + a / 2) ≠ 0 := by linarith
  have hdiff : Real.sqrt (1 + a + b) - (1 + a / 2) =
      ((1 + a + b) - (1 + a / 2) ^ 2) / (Real.sqrt (1 + a + b) + (1 + a / 2)) := by
    rw [eq_div_iff hne]
    have hmul : (Real.sqrt (1 + a + b) - (1 + a / 2)) *
        (Real.sqrt (1 + a + b) + (1 + a / 2)) =
        (Real.sqrt (1 + a + b)) ^ 2 - (1 + a / 2) ^ 2 := by ring
    rw [hmul, Real.sq_sqrt h1ab]
  rw [hdiff, abs_div,
    abs_of_pos (show 0 < Real.sqrt (1 + a + b) + (1 + a / 2) by linarith)]
  have hnum : |(1 + a + b) - (1 + a / 2) ^ 2| ≤ b + a ^ 2 := by
    have heq : (1 + a + b) - (1 + a / 2) ^ 2 = b - a ^ 2 / 4 := by ring
    rw [heq, abs_le]
    constructor <;> linarith [sq_nonneg a]
  exact (div_le_self (abs_nonneg _) h_pos).trans hnum

private lemma cdot_abs_le (a b : ℂ) :
    |a.re * b.re + a.im * b.im| ≤ ‖a‖ * ‖b‖ := by
  have hsq : (a.re * b.re + a.im * b.im) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg a) (norm_nonneg b)))

/-- Two-point norm-perturbation difference estimate for `z ∈ Metric.ball (1 : ℂ) (1 / 8)` and
`h ∈ Metric.closedBall (0 : ℂ) (1 / 8)`. -/
theorem norm_pert_diff_bound {z₁ z₂ h₁ h₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.ball (1 : ℂ) (1 / 8))
    (hz₂ : z₂ ∈ Metric.ball (1 : ℂ) (1 / 8))
    (hh₁ : h₁ ∈ Metric.closedBall (0 : ℂ) (1 / 8))
    (hh₂ : h₂ ∈ Metric.closedBall (0 : ℂ) (1 / 8)) :
    |(‖z₁ + h₁‖ - ‖z₁‖) - (‖z₂ + h₂‖ - ‖z₂‖)| ≤
      3 * (‖h₁ - h₂‖ + (‖h₁‖ + ‖h₂‖) * ‖z₁ - z₂‖) := by
  let u : ℂ → ℂ → ℝ → ℂ := fun z h t ↦ z + (t : ℂ) * h
  let N₂ : ℂ → ℂ → ℝ → ℝ := fun z h t ↦ (z.re + t * h.re) ^ 2 + (z.im + t * h.im) ^ 2
  have hN₂_eq : ∀ z h t, N₂ z h t = ‖u z h t‖ ^ 2 := by
    intro z h t
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [u, N₂, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hsqrt_eq : ∀ z h t, Real.sqrt (N₂ z h t) = ‖u z h t‖ := by
    intro z h t
    rw [hN₂_eq, Real.sqrt_sq (norm_nonneg _)]
  have hu_lb : ∀ z h : ℂ, z ∈ Metric.ball (1 : ℂ) (1 / 8) →
      h ∈ Metric.closedBall (0 : ℂ) (1 / 8) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, 3 / 4 < ‖u z h t‖ := by
    intro z h hz hh t ht
    have hz' : ‖z - 1‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hh' : ‖h‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hh
    have htri1 : ‖u z h t - 1‖ ≤ ‖z - 1‖ + |t| * ‖h‖ := by
      have heq : u z h t - 1 = (z - 1) + (t : ℂ) * h := by simp [u]; ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hu1 : ‖u z h t - 1‖ < 1 / 4 := by
      nlinarith [norm_nonneg h]
    have htri2 : ‖(1 : ℂ)‖ - ‖u z h t‖ ≤ ‖(1 : ℂ) - u z h t‖ := norm_sub_norm_le 1 _
    rw [norm_one, norm_sub_rev] at htri2
    linarith
  have hderiv : ∀ z h : ℂ, z ∈ Metric.ball (1 : ℂ) (1 / 8) →
      h ∈ Metric.closedBall (0 : ℂ) (1 / 8) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ ‖u z h s‖)
          (((u z h t).re * h.re + (u z h t).im * h.im) / ‖u z h t‖) t := by
    intro z h hz hh t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ z.re + s * h.re) h.re t := by
      simpa using ((hasDerivAt_id t).mul_const h.re).const_add z.re
    have h2 : HasDerivAt (fun s : ℝ ↦ z.im + s * h.im) h.im t := by
      simpa using ((hasDerivAt_id t).mul_const h.im).const_add z.im
    have hN : HasDerivAt (N₂ z h)
        (2 * ((z.re + t * h.re) * h.re + (z.im + t * h.im) * h.im)) t := by
      have hd := (h1.pow 2).add (h2.pow 2)
      convert hd using 1
      ring
    have hN_ne : N₂ z h t ≠ 0 := by
      have hpos : 0 < ‖u z h t‖ := by linarith [hu_lb z h hz hh t ht]
      rw [hN₂_eq]
      exact pow_ne_zero 2 hpos.ne'
    have hsq := (HasDerivAt.sqrt hN hN_ne).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hsqrt_eq z h s).symm)
    convert hsq using 1
    rw [hsqrt_eq]
    have hne : ‖u z h t‖ ≠ 0 := (by linarith [hu_lb z h hz hh t ht] : 0 < ‖u z h t‖).ne'
    simp only [u, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp [hne]
  let g : ℝ → ℝ := fun t ↦ ‖u z₁ h₁ t‖ - ‖u z₂ h₂ t‖
  let g' : ℝ → ℝ := fun t ↦
    ((u z₁ h₁ t).re * h₁.re + (u z₁ h₁ t).im * h₁.im) / ‖u z₁ h₁ t‖ -
      ((u z₂ h₂ t).re * h₂.re + (u z₂ h₂ t).im * h₂.im) / ‖u z₂ h₂ t‖
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (g' t) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    exact ((hderiv z₁ h₁ hz₁ hh₁ t ht).sub (hderiv z₂ h₂ hz₂ hh₂ t ht)).hasDerivWithinAt
  have hh₂_le : ‖h₂‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hh₂
  have hg_bound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖g' t‖ ≤ 3 * (‖h₁ - h₂‖ + (‖h₁‖ + ‖h₂‖) * ‖z₁ - z₂‖) := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    set v₁ := u z₁ h₁ t
    set v₂ := u z₂ h₂ t
    have hn₁ : 3 / 4 < ‖v₁‖ := hu_lb z₁ h₁ hz₁ hh₁ t ht'
    have hn₂ : 3 / 4 < ‖v₂‖ := hu_lb z₂ h₂ hz₂ hh₂ t ht'
    have hn₁_ne : ‖v₁‖ ≠ 0 := (by linarith : 0 < ‖v₁‖).ne'
    have hn₂_ne : ‖v₂‖ ≠ 0 := (by linarith : 0 < ‖v₂‖).ne'
    let d₁ := v₁.re * (h₁ - h₂).re + v₁.im * (h₁ - h₂).im
    let d₂ := (v₁ - v₂).re * h₂.re + (v₁ - v₂).im * h₂.im
    let d₃ := v₂.re * h₂.re + v₂.im * h₂.im
    have hsplit : g' t =
        d₁ / ‖v₁‖ + (d₂ / ‖v₁‖ + d₃ * (‖v₂‖ - ‖v₁‖) / (‖v₁‖ * ‖v₂‖)) := by
      change (v₁.re * h₁.re + v₁.im * h₁.im) / ‖v₁‖ -
          (v₂.re * h₂.re + v₂.im * h₂.im) / ‖v₂‖ =
        d₁ / ‖v₁‖ + (d₂ / ‖v₁‖ + d₃ * (‖v₂‖ - ‖v₁‖) / (‖v₁‖ * ‖v₂‖))
      simp only [d₁, d₂, d₃, Complex.sub_re, Complex.sub_im]
      field_simp [hn₁_ne, hn₂_ne]
      ring
    have hd₁ : |d₁ / ‖v₁‖| ≤ ‖h₁ - h₂‖ := by
      rw [abs_div, abs_of_pos (show 0 < ‖v₁‖ by linarith)]
      have hc := cdot_abs_le v₁ (h₁ - h₂)
      change |d₁| ≤ ‖v₁‖ * ‖h₁ - h₂‖ at hc
      exact (div_le_iff₀ (show 0 < ‖v₁‖ by linarith)).mpr (by linarith)
    have hv_diff : ‖v₁ - v₂‖ ≤ ‖z₁ - z₂‖ + ‖h₁ - h₂‖ := by
      have heq : v₁ - v₂ = (z₁ - z₂) + (t : ℂ) * (h₁ - h₂) := by simp [v₁, v₂, u]; ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
      nlinarith [norm_nonneg (h₁ - h₂)]
    have hd₂ : |d₂ / ‖v₁‖| ≤ ‖v₁ - v₂‖ * ‖h₂‖ / ‖v₁‖ := by
      rw [abs_div, abs_of_pos (show 0 < ‖v₁‖ by linarith)]
      exact div_le_div_of_nonneg_right (cdot_abs_le (v₁ - v₂) h₂) (by linarith)
    have hd₃ : |d₃ * (‖v₂‖ - ‖v₁‖) / (‖v₁‖ * ‖v₂‖)| ≤ ‖v₁ - v₂‖ * ‖h₂‖ / ‖v₁‖ := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos (show 0 < ‖v₁‖ by linarith)
        (show 0 < ‖v₂‖ by linarith))]
      have hnum : |d₃| * |‖v₂‖ - ‖v₁‖| ≤ (‖v₂‖ * ‖h₂‖) * ‖v₁ - v₂‖ := by
        refine mul_le_mul (cdot_abs_le v₂ h₂) ?_ (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le v₁ v₂
      calc |d₃| * |‖v₂‖ - ‖v₁‖| / (‖v₁‖ * ‖v₂‖)
          ≤ (‖v₂‖ * ‖h₂‖ * ‖v₁ - v₂‖) / (‖v₁‖ * ‖v₂‖) :=
            div_le_div_of_nonneg_right hnum (mul_nonneg (by linarith) (by linarith))
        _ = ‖v₁ - v₂‖ * ‖h₂‖ / ‖v₁‖ := by
            field_simp [hn₁_ne, hn₂_ne]
    have h23 : |d₂ / ‖v₁‖| + |d₃ * (‖v₂‖ - ‖v₁‖) / (‖v₁‖ * ‖v₂‖)| ≤
        (8 / 3 : ℝ) * (‖z₁ - z₂‖ + ‖h₁ - h₂‖) * ‖h₂‖ := by
      have hinv : (‖v₁‖)⁻¹ ≤ 4 / 3 := by
        have := inv_anti₀ (by linarith : (0 : ℝ) < 3 / 4) hn₁.le
        norm_num at this
        exact this
      calc |d₂ / ‖v₁‖| + |d₃ * (‖v₂‖ - ‖v₁‖) / (‖v₁‖ * ‖v₂‖)|
          ≤ ‖v₁ - v₂‖ * ‖h₂‖ / ‖v₁‖ + ‖v₁ - v₂‖ * ‖h₂‖ / ‖v₁‖ := add_le_add hd₂ hd₃
        _ = 2 * (‖v₁ - v₂‖ * ‖h₂‖) * (‖v₁‖)⁻¹ := by ring
        _ ≤ 2 * ((‖z₁ - z₂‖ + ‖h₁ - h₂‖) * ‖h₂‖) * (4 / 3 : ℝ) := by
            gcongr
        _ = (8 / 3 : ℝ) * (‖z₁ - z₂‖ + ‖h₁ - h₂‖) * ‖h₂‖ := by ring
    rw [Real.norm_eq_abs, hsplit]
    have htri : |d₁ / ‖v₁‖ + (d₂ / ‖v₁‖ + d₃ * (‖v₂‖ - ‖v₁‖) / (‖v₁‖ * ‖v₂‖))| ≤
        |d₁ / ‖v₁‖| + (|d₂ / ‖v₁‖| + |d₃ * (‖v₂‖ - ‖v₁‖) / (‖v₁‖ * ‖v₂‖)|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    have hbound1 : (8 / 3 : ℝ) * ‖h₁ - h₂‖ * ‖h₂‖ ≤ (1 / 3 : ℝ) * ‖h₁ - h₂‖ := by
      nlinarith [norm_nonneg (h₁ - h₂)]
    have hbound2 : (8 / 3 : ℝ) * ‖z₁ - z₂‖ * ‖h₂‖ ≤ 3 * ((‖h₁‖ + ‖h₂‖) * ‖z₁ - z₂‖) := by
      calc (8 / 3 : ℝ) * ‖z₁ - z₂‖ * ‖h₂‖
          ≤ 3 * ‖h₂‖ * ‖z₁ - z₂‖ := by nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg h₂]
        _ ≤ 3 * ((‖h₁‖ + ‖h₂‖) * ‖z₁ - z₂‖) := by
          nlinarith [norm_nonneg h₁, norm_nonneg (z₁ - z₂)]
    linarith [norm_nonneg (h₁ - h₂)]
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hg_bound
  have heq : (‖z₁ + h₁‖ - ‖z₁‖) - (‖z₂ + h₂‖ - ‖z₂‖) = g 1 - g 0 := by
    simp only [g, u, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    ring
  rw [heq]
  simpa [Real.norm_eq_abs] using hmvt

/-- A positive continuous `2π`-periodic radial graph `θ ↦ σ * φ θ * rotUnit θ` (`σ > 0`)
parametrizes a subset of `ℂ` homeomorphic to `Metric.sphere (0 : ℂ) 1`. -/
theorem homeo_sphere_of_periodic_graph {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_per : ∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ)
    (hφ_pos : ∀ θ : ℝ, 0 < φ θ) {σ : ℝ} (hσ : 0 < σ) :
    Nonempty (↥((fun u : ℂ ↦ (σ : ℂ) * u) ''
      Set.range (fun θ : ℝ ↦ (φ θ : ℂ) * rotUnit θ)) ≃ₜ Metric.sphere (0 : ℂ) 1) := by
  let f : ℝ → ℂ := fun θ ↦ (σ : ℂ) * ((φ θ : ℂ) * rotUnit θ)
  let Γ : Set ℂ := (fun u : ℂ ↦ (σ : ℂ) * u) ''
    Set.range (fun θ : ℝ ↦ (φ θ : ℂ) * rotUnit θ)
  have hf_cont : Continuous f :=
    continuous_const.mul ((Complex.continuous_ofReal.comp hφ_cont).mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have hΓ_eq : Γ = f '' Set.Icc 0 (2 * Real.pi) := by
    ext w; constructor
    · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
      let k : ℤ := Int.floor (θ / (2 * Real.pi))
      let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hk1 : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
      have hk2 : θ < ((k : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
      refine ⟨θ', ⟨by linarith, by linarith⟩, ?_⟩
      have hθ_eq : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp [θ']; ring
      dsimp only [f]
      rw [hθ_eq, periodic_add_int_two_pi hφ_per, rotUnit_add_int_two_pi]
    · rintro ⟨θ, _, rfl⟩; exact ⟨_, ⟨θ, rfl⟩, rfl⟩
  have hΓ_comp : IsCompact Γ := by rw [hΓ_eq]; exact isCompact_Icc.image hf_cont
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ_comp
  have hmem_norm : ∀ w ∈ Γ, ∃ θ : ℝ, w = f θ ∧ ‖w‖ = σ * φ θ := by
    rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
    refine ⟨θ, rfl, ?_⟩
    rw [norm_mul, Complex.norm_real, norm_mul_rotUnit, Real.norm_of_nonneg hσ.le,
      abs_of_pos (hφ_pos θ)]
  have hw_ne : ∀ w : Γ, (‖(w : ℂ)‖ : ℂ) ≠ 0 := by
    intro w
    rcases hmem_norm w w.2 with ⟨θ, _, hn⟩
    exact Complex.ofReal_ne_zero.mpr (by rw [hn]; exact mul_pos hσ (hφ_pos θ) |>.ne')
  let e : Γ ≃ Metric.sphere (0 : ℂ) 1 :=
    { toFun := fun w ↦ ⟨(w : ℂ) / (‖(w : ℂ)‖ : ℂ), by
        rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _)]
        exact div_self (Complex.ofReal_ne_zero.mp (hw_ne w))⟩
      invFun := fun s ↦ ⟨(σ : ℂ) * ((φ (Complex.arg (s : ℂ)) : ℂ) * (s : ℂ)), by
        have hs : ‖(s : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
        exact ⟨_, ⟨Complex.arg (s : ℂ), by dsimp only; rw [rotUnit_arg_of_norm_one hs]⟩, rfl⟩⟩
      left_inv := fun w ↦ by
        rcases hmem_norm w w.2 with ⟨θ, hw_eq, hw_norm⟩
        apply Subtype.ext
        have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
        have hφ_ne : (φ θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ_pos θ).ne'
        have hdiv : (w : ℂ) / (‖(w : ℂ)‖ : ℂ) = rotUnit θ := by
          rw [hw_norm, hw_eq]; dsimp only [f]; push_cast; field_simp [hσ_ne, hφ_ne]
        dsimp only; rw [hdiv]
        rcases rotUnit_eq_iff (rotUnit_arg_of_norm_one (norm_rotUnit θ)) with ⟨k, hk⟩
        rw [hk, periodic_add_int_two_pi hφ_per]
        exact hw_eq.symm
      right_inv := fun s ↦ by
        have hs : ‖(s : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
        apply Subtype.ext; dsimp only
        have hv_norm :
            ‖(σ : ℂ) * ((φ (Complex.arg (s : ℂ)) : ℂ) * (s : ℂ))‖ =
              σ * φ (Complex.arg (s : ℂ)) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hs, mul_one,
            Real.norm_of_nonneg hσ.le, Real.norm_of_nonneg (hφ_pos _).le]
        rw [hv_norm]
        have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
        have hφ_ne : (φ (Complex.arg (s : ℂ)) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (hφ_pos _).ne'
        push_cast; field_simp [hσ_ne, hφ_ne] }
  have he_cont : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)) hw_ne
  exact ⟨he_cont.homeoOfEquivCompactToT2⟩

end PolarLiftEstimates

end Dynamics
