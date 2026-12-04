module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Benjamin–Ono Soliton Profile `Q(x) = 4 / (1 + x²)` and Scaling Integrals

This module defines the canonical speed-`1` Benjamin–Ono solitary wave profile `Q(x) = 4 / (1 + x²)`
and its two-parameter translated and scaled family `Q_{a,c}(x) = c Q(c(x - a))` on `ℝ`, together
with pointwise positivity/bounds, derivatives in `x`, `a`, and `c`, algebraic virial/moment
identities, and closed-form `L¹`, `L²`, `L³`, and spatial-moment integrals.

## Main declarations

* `BenjaminOno.solitonProfile`, `BenjaminOno.scaledSoliton`: pointwise profiles `Q(x)` and
  `Q_{a,c}(x) = c Q(c(x - a))`, positivity, uniform bounds, evenness, and smoothness.
* `BenjaminOno.hasDerivAt_solitonProfile`, `BenjaminOno.deriv_solitonProfile`,
  `BenjaminOno.mul_deriv_solitonProfile`, `BenjaminOno.sq_mul_solitonProfile`: spatial derivatives
  and algebraic identities `x Q'(x) = (1 / 2) Q(x)² - 2 Q(x)` and `x² Q(x) = 4 - Q(x)`.
* `BenjaminOno.integral_solitonProfile`, `BenjaminOno.integral_solitonProfile_sq`,
  `BenjaminOno.integral_solitonProfile_cube`, `BenjaminOno.integral_sq_mul_solitonProfile_sq`,
  `BenjaminOno.integral_mul_deriv_solitonProfile`: closed-form integrals `4π`, `8π`, `24π`, `8π`,
  and `-4π`.
* `BenjaminOno.integral_scaledSoliton`, `BenjaminOno.integral_scaledSoliton_sq`,
  `BenjaminOno.integral_scaledSoliton_cube`, `BenjaminOno.integral_sub_sq_mul_scaledSoliton_sq`,
  `BenjaminOno.hasDerivAt_scaledSoliton`, `BenjaminOno.deriv_a_scaledSoliton`,
  `BenjaminOno.deriv_c_scaledSoliton`: mass invariance, `L²`/`L³`/moment scaling laws, and
  parameter derivative identities `∂_a Q_{a,c} = -∂_x Q_{a,c}` and
  `∂_c Q_{a,c} = c⁻¹ ∂_x ((x - a) Q_{a,c})`.
-/

public section
noncomputable section

namespace BenjaminOno

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Real Topology

/-- The canonical speed-`1` Benjamin–Ono soliton profile `Q(x) = 4 / (1 + x²)`. -/
def solitonProfile (x : ℝ) : ℝ := 4 / (1 + x ^ 2)

/-- Definitional formula for `BenjaminOno.solitonProfile`. -/
theorem solitonProfile_def : solitonProfile = fun x : ℝ ↦ 4 / (1 + x ^ 2) := by rfl

@[simp, grind =]
theorem solitonProfile_apply (x : ℝ) : solitonProfile x = 4 / (1 + x ^ 2) := by rfl

/-- Strict positivity `0 < Q(x)` of the Benjamin–Ono soliton profile for all `x ∈ ℝ`. -/
theorem solitonProfile_pos (x : ℝ) : 0 < solitonProfile x := by
  rw [solitonProfile_apply]; positivity

/-- Pointwise upper bound `Q(x) ≤ 4` for all `x ∈ ℝ`. -/
theorem solitonProfile_le_four (x : ℝ) : solitonProfile x ≤ 4 := by
  rw [solitonProfile_apply, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg x]

/-- Even symmetry `Q(-x) = Q(x)` of the Benjamin–Ono soliton profile. -/
theorem solitonProfile_even (x : ℝ) : solitonProfile (-x) = solitonProfile x := by
  simp [solitonProfile_apply]

/-- Smoothness `Q ∈ C^∞(ℝ)` of the Benjamin–Ono soliton profile. -/
theorem contDiff_solitonProfile : ContDiff ℝ (⊤ : ℕ∞) solitonProfile := by
  rw [solitonProfile_def]
  exact contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) fun x ↦ by positivity

/-- Explicit `HasDerivAt` formula for `solitonProfile` at every `x ∈ ℝ`. -/
theorem hasDerivAt_solitonProfile (x : ℝ) :
    HasDerivAt solitonProfile (-8 * x / (1 + x ^ 2) ^ 2) x := by
  rw [solitonProfile_def]
  have hd : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).fun_pow 2)
  have hdiv := (hasDerivAt_const x (4 : ℝ)).fun_div hd (by positivity)
  convert hdiv using 1; ring

/-- First derivative formula `Q'(x) = -8 x / (1 + x²)²` for all `x ∈ ℝ`. -/
theorem deriv_solitonProfile (x : ℝ) : deriv solitonProfile x = -8 * x / (1 + x ^ 2) ^ 2 :=
  (hasDerivAt_solitonProfile x).deriv

/-- Algebraic virial-type identity `x Q'(x) = (1 / 2) Q(x)² - 2 Q(x)`. -/
theorem mul_deriv_solitonProfile (x : ℝ) :
    x * deriv solitonProfile x = (1 / 2 : ℝ) * (solitonProfile x) ^ 2 - 2 * solitonProfile x := by
  rw [deriv_solitonProfile, solitonProfile_apply]
  have h : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Algebraic spatial-moment identity `x² Q(x) = 4 - Q(x)`. -/
theorem sq_mul_solitonProfile (x : ℝ) : x ^ 2 * solitonProfile x = 4 - solitonProfile x := by
  rw [solitonProfile_apply]
  have h : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Integrability of `solitonProfile` on `ℝ` with respect to Lebesgue measure. -/
theorem integrable_solitonProfile : Integrable solitonProfile volume := by
  simpa [solitonProfile_def, div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul 4

/-- Integrability of `Q²` on `ℝ` with respect to Lebesgue measure. -/
theorem integrable_solitonProfile_sq :
    Integrable (fun x : ℝ ↦ (solitonProfile x) ^ 2) volume := by
  refine (integrable_solitonProfile.const_mul 4).mono'
    (contDiff_solitonProfile.continuous.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (solitonProfile_le_four x) (solitonProfile_pos x).le

/-- Integrability of `Q³` on `ℝ` with respect to Lebesgue measure. -/
theorem integrable_solitonProfile_cube :
    Integrable (fun x : ℝ ↦ (solitonProfile x) ^ 3) volume := by
  refine (integrable_solitonProfile_sq.const_mul 4).mono'
    (contDiff_solitonProfile.continuous.pow 3).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (solitonProfile_pos x).le 3), pow_succ']
  exact mul_le_mul_of_nonneg_right (solitonProfile_le_four x) (sq_nonneg _)

private lemma tendsto_mul_solitonProfile_atTop :
    Tendsto (fun x : ℝ ↦ x * solitonProfile x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (Eventually.mp (eventually_ge_atTop (1 : ℝ))
      (.of_forall fun x hx ↦ ?_))
    (by simpa using tendsto_inv_atTop_zero.const_mul (4 : ℝ))
  have hx0 : 0 < x := by linarith
  rw [solitonProfile_apply, Real.norm_of_nonneg (by positivity),
    show x * (4 / (1 + x ^ 2)) = 4 * (x / (1 + x ^ 2)) by ring]
  gcongr
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hx0]
  nlinarith

private lemma integral_deriv_mul_solitonProfile_pow {k : ℕ} (hk : 1 ≤ k)
    (hInt : Integrable (fun x : ℝ ↦ deriv (fun y ↦ y * (solitonProfile y) ^ k) x) volume) :
    ∫ x : ℝ, deriv (fun y ↦ y * (solitonProfile y) ^ k) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdiff : ∀ x : ℝ, HasDerivAt (fun y ↦ y * (solitonProfile y) ^ (m + 1))
      (deriv (fun y ↦ y * (solitonProfile y) ^ (m + 1)) x) x := fun x ↦
    ((differentiableAt_id.fun_mul
      ((contDiff_solitonProfile.differentiable (by simp) x).fun_pow (m + 1)))).hasDerivAt
  have htop : Tendsto (fun y : ℝ ↦ y * (solitonProfile y) ^ (m + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0
      (by simpa using tendsto_mul_solitonProfile_atTop.const_mul ((4 : ℝ) ^ m))
      (Eventually.mp (eventually_ge_atTop 0) (.of_forall fun y hy ↦
        mul_nonneg hy (pow_nonneg (solitonProfile_pos y).le _)))
      (Eventually.mp (eventually_ge_atTop 0) (.of_forall fun y hy ↦ ?_))
    rw [pow_succ, show y * (solitonProfile y ^ m * solitonProfile y) =
        (y * solitonProfile y) * solitonProfile y ^ m by ring,
      show (4 : ℝ) ^ m * (y * (4 / (1 + y ^ 2))) = (y * solitonProfile y) * (4 : ℝ) ^ m by
        rw [solitonProfile_apply]; ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (solitonProfile_pos y).le (solitonProfile_le_four y) m)
      (mul_nonneg hy (solitonProfile_pos y).le)
  have hbot : Tendsto (fun y : ℝ ↦ y * (solitonProfile y) ^ (m + 1)) atBot (𝓝 0) := by
    simpa [Function.comp_def, solitonProfile_even] using htop.neg.comp tendsto_neg_atBot_atTop
  simpa using integral_of_hasDerivAt_of_tendsto hdiff hInt hbot htop

/-- Total mass integral `∫_{ℝ} Q(x) dx = 4π`. -/
theorem integral_solitonProfile : ∫ x : ℝ, solitonProfile x = 4 * Real.pi := by
  simp_rw [solitonProfile_apply, div_eq_mul_inv]
  rw [integral_const_mul, integral_univ_inv_one_add_sq]

/-- Squared `L²` norm integral `∫_{ℝ} Q(x)² dx = 8π`. -/
theorem integral_solitonProfile_sq : ∫ x : ℝ, (solitonProfile x) ^ 2 = 8 * Real.pi := by
  have hpt : ∀ x : ℝ, deriv (fun y ↦ y * (solitonProfile y) ^ 1) x =
      (1 / 2 : ℝ) * (solitonProfile x) ^ 2 - solitonProfile x := fun x ↦ by
    have hd := (hasDerivAt_id' x).fun_mul ((hasDerivAt_solitonProfile x).fun_pow 1)
    simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hd ⊢
    rw [hd.deriv, ← deriv_solitonProfile, mul_deriv_solitonProfile]; ring
  have hInt : Integrable (fun x : ℝ ↦ deriv (fun y ↦ y * (solitonProfile y) ^ 1) x) volume :=
    ((integrable_solitonProfile_sq.const_mul (1 / 2 : ℝ)).sub integrable_solitonProfile).congr
      (.of_forall fun x ↦ (hpt x).symm)
  have hzero := integral_deriv_mul_solitonProfile_pow le_rfl hInt
  simp_rw [hpt] at hzero
  rw [integral_sub (integrable_solitonProfile_sq.const_mul _) integrable_solitonProfile,
    integral_const_mul, integral_solitonProfile] at hzero
  linarith

/-- Cubic integral `∫_{ℝ} Q(x)³ dx = 24π`. -/
theorem integral_solitonProfile_cube : ∫ x : ℝ, (solitonProfile x) ^ 3 = 24 * Real.pi := by
  have hpt : ∀ x : ℝ, deriv (fun y ↦ y * (solitonProfile y) ^ 2) x =
      (solitonProfile x) ^ 3 - 3 * (solitonProfile x) ^ 2 := fun x ↦ by
    have hd := (hasDerivAt_id' x).fun_mul ((hasDerivAt_solitonProfile x).fun_pow 2)
    rw [hd.deriv, ← deriv_solitonProfile]
    have hmul := mul_deriv_solitonProfile x
    calc 1 * solitonProfile x ^ 2 + x * (2 * solitonProfile x ^ (2 - 1) * deriv solitonProfile x)
        = solitonProfile x ^ 2 + 2 * solitonProfile x * (x * deriv solitonProfile x) := by ring
      _ = (solitonProfile x) ^ 3 - 3 * (solitonProfile x) ^ 2 := by rw [hmul]; ring
  have hInt : Integrable (fun x : ℝ ↦ deriv (fun y ↦ y * (solitonProfile y) ^ 2) x) volume :=
    (integrable_solitonProfile_cube.sub (integrable_solitonProfile_sq.const_mul 3)).congr
      (.of_forall fun x ↦ (hpt x).symm)
  have hzero := integral_deriv_mul_solitonProfile_pow (by omega) hInt
  simp_rw [hpt] at hzero
  rw [integral_sub integrable_solitonProfile_cube (integrable_solitonProfile_sq.const_mul 3),
    integral_const_mul, integral_solitonProfile_sq] at hzero
  linarith

/-- Second spatial moment integral `∫_{ℝ} x² Q(x)² dx = 8π`. -/
theorem integral_sq_mul_solitonProfile_sq :
    ∫ x : ℝ, x ^ 2 * (solitonProfile x) ^ 2 = 8 * Real.pi := by
  have hpt : ∀ x : ℝ, x ^ 2 * (solitonProfile x) ^ 2 =
      4 * solitonProfile x - (solitonProfile x) ^ 2 := fun x ↦ by
    calc x ^ 2 * (solitonProfile x) ^ 2 = (x ^ 2 * solitonProfile x) * solitonProfile x := by ring
      _ = 4 * solitonProfile x - (solitonProfile x) ^ 2 := by rw [sq_mul_solitonProfile]; ring
  simp_rw [hpt]
  rw [integral_sub (integrable_solitonProfile.const_mul 4) integrable_solitonProfile_sq,
    integral_const_mul, integral_solitonProfile, integral_solitonProfile_sq]
  ring

/-- Virial derivative pairing `∫_{ℝ} x Q(x) Q'(x) dx = -4π`. -/
theorem integral_mul_deriv_solitonProfile :
    ∫ x : ℝ, x * solitonProfile x * deriv solitonProfile x = -4 * Real.pi := by
  have hpt : ∀ x : ℝ, x * solitonProfile x * deriv solitonProfile x =
      (1 / 2 : ℝ) * (solitonProfile x) ^ 3 - 2 * (solitonProfile x) ^ 2 := fun x ↦ by
    calc x * solitonProfile x * deriv solitonProfile x
        = solitonProfile x * (x * deriv solitonProfile x) := by ring
      _ = (1 / 2 : ℝ) * (solitonProfile x) ^ 3 - 2 * (solitonProfile x) ^ 2 := by
          rw [mul_deriv_solitonProfile]; ring
  simp_rw [hpt]
  rw [integral_sub (integrable_solitonProfile_cube.const_mul _)
      (integrable_solitonProfile_sq.const_mul 2),
    integral_const_mul, integral_const_mul, integral_solitonProfile_cube,
    integral_solitonProfile_sq]
  ring

/-- Two-parameter translated and scaled Benjamin–Ono soliton `Q_{a,c}(x) = c Q(c(x - a))`. -/
def scaledSoliton (a c x : ℝ) : ℝ := c * solitonProfile (c * (x - a))

/-- Definitional formula for `BenjaminOno.scaledSoliton`. -/
theorem scaledSoliton_def (a c : ℝ) :
    scaledSoliton a c = fun x : ℝ ↦ c * solitonProfile (c * (x - a)) := by rfl

@[simp, grind =]
theorem scaledSoliton_apply (a c x : ℝ) :
    scaledSoliton a c x = c * solitonProfile (c * (x - a)) := by rfl

@[simp]
theorem scaledSoliton_zero_one : scaledSoliton 0 1 = solitonProfile := by
  ext x; simp [scaledSoliton_apply]

/-- Smoothness `Q_{a,c} ∈ C^∞(ℝ)` for all parameters `a, c ∈ ℝ`. -/
theorem contDiff_scaledSoliton (a c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledSoliton a c) := by
  rw [scaledSoliton_def]
  exact contDiff_const.mul (contDiff_solitonProfile.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

/-- Strict positivity `0 < Q_{a,c}(x)` for `c > 0` and all `a, x ∈ ℝ`. -/
theorem scaledSoliton_pos {c : ℝ} (hc : 0 < c) (a x : ℝ) : 0 < scaledSoliton a c x :=
  mul_pos hc (solitonProfile_pos _)

/-- Uniform pointwise bound `|Q_{a,c}(x)| ≤ 4 |c|` for all `a, c, x ∈ ℝ`. -/
theorem abs_scaledSoliton_le (a c x : ℝ) : |scaledSoliton a c x| ≤ 4 * |c| := by
  rw [scaledSoliton_apply, abs_mul, abs_of_pos (solitonProfile_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (solitonProfile_le_four _) (abs_nonneg c)

private lemma integral_comp_scale_shift {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ x : ℝ, f (c * (x - a)) = c⁻¹ * ∫ y : ℝ, f y := by
  have h1 := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun z : ℝ ↦ f (c * z)) a
  rw [h1, Measure.integral_comp_mul_left f c, abs_of_pos (inv_pos.2 hc), smul_eq_mul]

/-- Total mass invariance `∫_{ℝ} Q_{a,c}(x) dx = 4π` for every `c > 0` and `a ∈ ℝ`. -/
theorem integral_scaledSoliton {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ x : ℝ, scaledSoliton a c x = 4 * Real.pi := by
  simp_rw [scaledSoliton_apply]
  rw [integral_const_mul, integral_comp_scale_shift hc a, integral_solitonProfile]
  field_simp [hc.ne']

/-- Squared `L²` norm scaling `∫_{ℝ} Q_{a,c}(x)² dx = 8π c` for `c > 0`. -/
theorem integral_scaledSoliton_sq {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ x : ℝ, (scaledSoliton a c x) ^ 2 = 8 * Real.pi * c := by
  have hpt : (fun x : ℝ ↦ (scaledSoliton a c x) ^ 2) =
      fun x : ℝ ↦ c ^ 2 * (solitonProfile (c * (x - a))) ^ 2 := by
    ext x; rw [scaledSoliton_apply]; ring
  rw [hpt, integral_const_mul,
    integral_comp_scale_shift (f := fun y ↦ (solitonProfile y) ^ 2) hc a,
    integral_solitonProfile_sq]
  field_simp [hc.ne']

/-- Cubic integral scaling `∫_{ℝ} Q_{a,c}(x)³ dx = 24π c²` for `c > 0`. -/
theorem integral_scaledSoliton_cube {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ x : ℝ, (scaledSoliton a c x) ^ 3 = 24 * Real.pi * c ^ 2 := by
  have hpt : (fun x : ℝ ↦ (scaledSoliton a c x) ^ 3) =
      fun x : ℝ ↦ c ^ 3 * (solitonProfile (c * (x - a))) ^ 3 := by
    ext x; rw [scaledSoliton_apply]; ring
  rw [hpt, integral_const_mul,
    integral_comp_scale_shift (f := fun y ↦ (solitonProfile y) ^ 3) hc a,
    integral_solitonProfile_cube]
  field_simp [hc.ne']

/-- Centered second moment scaling `∫_{ℝ} (x - a)² Q_{a,c}(x)² dx = 8π c⁻¹` for `c > 0`. -/
theorem integral_sub_sq_mul_scaledSoliton_sq {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ x : ℝ, (x - a) ^ 2 * (scaledSoliton a c x) ^ 2 = 8 * Real.pi * c⁻¹ := by
  have hpt : (fun x : ℝ ↦ (x - a) ^ 2 * (scaledSoliton a c x) ^ 2) =
      fun x : ℝ ↦ (c * (x - a)) ^ 2 * (solitonProfile (c * (x - a))) ^ 2 := by
    ext x; rw [scaledSoliton_apply]; ring
  rw [hpt, integral_comp_scale_shift (f := fun y ↦ y ^ 2 * (solitonProfile y) ^ 2) hc a,
    integral_sq_mul_solitonProfile_sq]
  ring

/-- Explicit `HasDerivAt` formula for `scaledSoliton a c` at `x ∈ ℝ`. -/
theorem hasDerivAt_scaledSoliton (a c x : ℝ) :
    HasDerivAt (scaledSoliton a c) (c ^ 2 * deriv solitonProfile (c * (x - a))) x := by
  rw [scaledSoliton_def]
  have hin : HasDerivAt (fun y : ℝ ↦ c * (y - a)) c x := by
    simpa using ((hasDerivAt_id' x).sub_const a).const_mul c
  have hcomp := ((hasDerivAt_solitonProfile (c * (x - a))).comp x hin).const_mul c
  refine hcomp.congr_deriv ?_
  rw [deriv_solitonProfile]; ring

/-- Translation-parameter derivative identity `∂_a Q_{a,c}(x) = -∂_x Q_{a,c}(x)`. -/
theorem deriv_a_scaledSoliton (a c x : ℝ) :
    deriv (fun a' ↦ scaledSoliton a' c x) a = -deriv (scaledSoliton a c) x := by
  have hin : HasDerivAt (fun a' : ℝ ↦ c * (x - a')) (-c) a := by
    simpa using ((hasDerivAt_const a x).fun_sub (hasDerivAt_id' a)).const_mul c
  have ha := ((hasDerivAt_solitonProfile (c * (x - a))).comp a hin).const_mul c
  change HasDerivAt (fun a' ↦ scaledSoliton a' c x) _ a at ha
  rw [ha.deriv, (hasDerivAt_scaledSoliton a c x).deriv, deriv_solitonProfile]
  ring

/-- Speed-parameter derivative identity `∂_c Q_{a,c}(x) = c⁻¹ ∂_x ((x - a) Q_{a,c}(x))`
for `c ≠ 0`. -/
theorem deriv_c_scaledSoliton {c : ℝ} (hc : c ≠ 0) (a x : ℝ) :
    deriv (fun c' ↦ scaledSoliton a c' x) c =
      c⁻¹ * deriv (fun y ↦ (y - a) * scaledSoliton a c y) x := by
  have hin : HasDerivAt (fun c' ↦ c' * (x - a)) (x - a) c := by
    simpa using (hasDerivAt_id' c).mul_const (x - a)
  have hc_der := (hasDerivAt_id' c).fun_mul ((hasDerivAt_solitonProfile (c * (x - a))).comp c hin)
  change HasDerivAt (fun c' ↦ scaledSoliton a c' x) _ c at hc_der
  have hx_der := ((hasDerivAt_id' x).sub_const a).fun_mul (hasDerivAt_scaledSoliton a c x)
  change HasDerivAt (fun y ↦ (y - a) * scaledSoliton a c y) _ x at hx_der
  rw [hc_der.deriv, hx_der.deriv, deriv_solitonProfile]
  simp only [Function.comp_def, scaledSoliton_apply, solitonProfile_apply]
  have hden : (1 : ℝ) + (c * (x - a)) ^ 2 ≠ 0 := by positivity
  field_simp [hc, hden]

end BenjaminOno
