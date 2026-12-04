module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# One-Dimensional Agmon–Gagliardo–Nirenberg Multiplicative Inequalities

This module establishes one-dimensional Agmon–Gagliardo–Nirenberg multiplicative inequalities,
subcritical Young polynomial trapping inequalities, and compact-interval and periodic zero-mean
Agmon bounds on canonical Schwartz (`𝓢(ℝ, F)`) and function (`ℝ → F`, `ℝ → ℝ`) carriers.

First, we prove elementary sum-of-squares factorizations for the subcritical quartic and octic
Young polynomials together with their sharp equality characterizations and resulting weighted
`ε`-trapping bounds for fractional powers `D ^ (1 / 4)` and `D ^ (5 / 8)`.

Second, for vector-valued Schwartz functions `f : 𝓢(ℝ, F)` with values in a real inner product
space `F`, integrating `2 ⟪f, ∂₁ f⟫` over `(-∞, x]` and `(x, ∞)` yields the sharp constant-`1`
Agmon `L^∞`–`L^2`–`Ḣ^1` multiplicative bound `‖f x‖ ^ 2 ≤ ‖f.toLp 2‖ * ‖(∂₁ f).toLp 2‖`,
its `ε`-weighted Young corollary, and the `Ḣ^1` interpolation bound
`‖(∂₁ f).toLp 2‖ ^ 2 ≤ ‖f.toLp 2‖ * ‖(∂₁^[2] f).toLp 2‖`. Combining these estimates with the
subcritical Young inequalities yields dispersive Gagliardo–Nirenberg `L^3`, `L^4`, and
derivative-cubic `∫ ‖f‖ ‖∂₁ f‖ ^ 2` trapping bounds used in a priori energy estimates for
dispersive equations of Korteweg–de Vries type.

Third, on compact intervals `[a, b]` with `a < b`, we prove the boundary-free Agmon inequality
for `C^1` vector-valued functions `u : ℝ → F`, the sharp constant-`1` periodic zero-mean Agmon
inequality on `[a, b]`, whole-line corollaries for `T`-periodic `C^1` functions `u : ℝ → ℝ`, and
domain-authentic positive non-vacuity witnesses on `𝓢(ℝ, ℝ)` and `[0, 1]`.

## Main declarations

* `PaperLib.Sobolev.four_mul_cube_mul_le_pow_four_add`,
  `PaperLib.Sobolev.four_mul_cube_mul_eq_pow_four_add_iff`,
  `PaperLib.Sobolev.mul_rpow_quarter_le_add`: quartic Young polynomial inequality
  `4 c³ u ≤ u⁴ + 3 c⁴`, equality characterization `u = c`, and `ε`-weighted `D ^ (1 / 4)`
  trapping bound.
* `PaperLib.Sobolev.eight_mul_cube_mul_pow_five_le`,
  `PaperLib.Sobolev.eight_mul_cube_mul_pow_five_eq_iff`,
  `PaperLib.Sobolev.mul_rpow_five_eighths_le_add`: octic Young polynomial inequality
  `8 c³ u⁵ ≤ 5 u⁸ + 3 c⁸` on `[0, ∞)`, equality characterization `u = c`, and `ε`-weighted
  `D ^ (5 / 8)` trapping bound.
* `PaperLib.SchwartzMap.norm_sq_apply_le_norm_toLp_two_mul`,
  `PaperLib.SchwartzMap.norm_apply_le_sqrt_norm_toLp_two_mul`,
  `PaperLib.SchwartzMap.norm_sq_apply_le_add_norm_toLp_two_sq`,
  `PaperLib.SchwartzMap.norm_toLp_two_lineDerivOp_sq_le`: whole-line Agmon multiplicative
  inequality and `Ḣ^1` interpolation inequality on `𝓢(ℝ, F)`.
* `PaperLib.SchwartzMap.sq_integral_norm_cube_le`,
  `PaperLib.SchwartzMap.integral_norm_cube_le_rpow`,
  `PaperLib.SchwartzMap.integral_norm_cube_le_add_norm_toLp_two_sq`,
  `PaperLib.SchwartzMap.integral_norm_pow_four_le`,
  `PaperLib.SchwartzMap.sq_integral_norm_mul_norm_lineDerivOp_sq_le`,
  `PaperLib.SchwartzMap.integral_norm_mul_norm_lineDerivOp_sq_le_rpow_snd`,
  `PaperLib.SchwartzMap.integral_norm_mul_norm_lineDerivOp_sq_le_add`: one-dimensional
  Gagliardo–Nirenberg and subcritical dispersive energy-trapping inequalities on `𝓢(ℝ, F)`.
* `PaperLib.Sobolev.norm_sq_le_intervalIntegral_add_two_mul_sqrt`,
  `PaperLib.Sobolev.sq_le_sqrt_intervalIntegral_mul_of_periodic_zero_mean`,
  `PaperLib.Sobolev.Periodic.sq_le_sqrt_intervalIntegral_mul_of_zero_mean`,
  `PaperLib.Sobolev.Periodic.sq_le_intervalIntegral_add_two_mul_sqrt`: compact-interval and
  periodic Agmon inequalities on `[a, b]` and `ℝ`.
* `PaperLib.Sobolev.exists_schwartz_pos_agmon_bound`,
  `PaperLib.Sobolev.exists_periodic_zero_mean_pos_agmon_bound`: non-degenerate positive witnesses
  for the whole-line Schwartz and periodic zero-mean Agmon inequalities.

## References

* S. Agmon, *Lectures on Elliptic Boundary Value Problems*, AMS, 2010,
  DOI `10.1090/chel/369`.
* F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*, Springer, 2014,
  DOI `10.1007/978-1-4939-2181-2`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, DOI `10.1007/978-0-387-70914-7`.
* J. L. Bona and R. Smith, *The initial-value problem for the Korteweg-de Vries equation*,
  Philos. Trans. Roy. Soc. London Ser. A 278 (1975), no. 1287, 555–601,
  DOI `10.1098/rsta.1975.0035`.
* C. E. Kenig, G. Ponce, and L. Vega, *Well-posedness of the initial value problem for the
  Korteweg-de Vries equation*, J. Amer. Math. Soc. 4 (1991), no. 2, 323–347,
  DOI `10.1090/s0894-0347-1991-1086966-0`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped SchwartzMap LineDeriv RealInnerProductSpace Interval ContDiff Real

/-! ### Subcritical Young polynomial and fractional power inequalities -/

namespace PaperLib.Sobolev

/-- **Quartic Young polynomial inequality**: for any real numbers `c` and `u`,
`4 * c ^ 3 * u ≤ u ^ 4 + 3 * c ^ 4`. -/
theorem four_mul_cube_mul_le_pow_four_add (c u : ℝ) :
    4 * c ^ 3 * u ≤ u ^ 4 + 3 * c ^ 4 := by
  have h0 : 0 ≤ (u - c) ^ 2 * ((u + c) ^ 2 + 2 * c ^ 2) := by positivity
  linarith [show u ^ 4 + 3 * c ^ 4 - 4 * c ^ 3 * u =
    (u - c) ^ 2 * ((u + c) ^ 2 + 2 * c ^ 2) by ring]

/-- Equality in the quartic Young polynomial inequality `4 * c ^ 3 * u ≤ u ^ 4 + 3 * c ^ 4`
holds if and only if `u = c`. -/
theorem four_mul_cube_mul_eq_pow_four_add_iff (c u : ℝ) :
    4 * c ^ 3 * u = u ^ 4 + 3 * c ^ 4 ↔ u = c := by
  constructor
  · intro h
    have hfac : (u - c) ^ 2 * ((u + c) ^ 2 + 2 * c ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
    · have hc0 : c ^ 2 = 0 := by nlinarith [sq_nonneg (u + c), sq_nonneg c]
      have hc : c = 0 := eq_zero_of_pow_eq_zero hc0
      have hu0 : (u + c) ^ 2 = 0 := by nlinarith [sq_nonneg (u + c), sq_nonneg c]
      have hu : u + c = 0 := eq_zero_of_pow_eq_zero hu0
      linarith
  · rintro rfl
    ring

/-- **Subcritical `(1 / 4, 3 / 4)` Young trapping inequality**: for `0 < ε` and `0 ≤ A`, `0 ≤ D`,
`A * D ^ (1 / 4) ≤ ε * D + (3 / 4) * (4 * ε) ^ (-(1 / 3)) * A ^ (4 / 3)`. -/
theorem mul_rpow_quarter_le_add {ε A D : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    A * D ^ (1 / 4 : ℝ) ≤ ε * D + (3 / 4) * (4 * ε) ^ (-(1 / 3 : ℝ)) * A ^ (4 / 3 : ℝ) := by
  have h4ε : 0 < 4 * ε := by positivity
  set u := (4 * ε) ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ)
  set c := (4 * ε) ^ (-(1 / 12 : ℝ)) * A ^ (1 / 3 : ℝ)
  have hu4 : u ^ 4 = 4 * ε * D := by
    simp only [u, mul_pow]
    rw [← Real.rpow_natCast ((4 * ε) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul h4ε.le,
      ← Real.rpow_natCast (D ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hD]
    norm_num
  have hc4 : c ^ 4 = (4 * ε) ^ (-(1 / 3 : ℝ)) * A ^ (4 / 3 : ℝ) := by
    simp only [c, mul_pow]
    rw [← Real.rpow_natCast ((4 * ε) ^ (-(1 / 12 : ℝ))) 4, ← Real.rpow_mul h4ε.le,
      ← Real.rpow_natCast (A ^ (1 / 3 : ℝ)) 4, ← Real.rpow_mul hA]
    norm_num
  have hc3u : c ^ 3 * u = A * D ^ (1 / 4 : ℝ) := by
    simp only [c, u, mul_pow]
    rw [← Real.rpow_natCast ((4 * ε) ^ (-(1 / 12 : ℝ))) 3, ← Real.rpow_mul h4ε.le,
      ← Real.rpow_natCast (A ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hA]
    norm_num
    have hcancel : (4 * ε) ^ (-(1 / 4 : ℝ)) * (4 * ε) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add h4ε]
      norm_num
    calc (4 * ε) ^ (-(1 / 4 : ℝ)) * A * ((4 * ε) ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ))
        = ((4 * ε) ^ (-(1 / 4 : ℝ)) * (4 * ε) ^ (1 / 4 : ℝ)) * (A * D ^ (1 / 4 : ℝ)) := by ring
      _ = A * D ^ (1 / 4 : ℝ) := by rw [hcancel, one_mul]
  have hpoly := four_mul_cube_mul_le_pow_four_add c u
  linarith

/-- **Octic Young polynomial inequality**: for nonnegative real numbers `c` and `u`,
`8 * c ^ 3 * u ^ 5 ≤ 5 * u ^ 8 + 3 * c ^ 8`. -/
theorem eight_mul_cube_mul_pow_five_le {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) :
    8 * c ^ 3 * u ^ 5 ≤ 5 * u ^ 8 + 3 * c ^ 8 := by
  have h0 : 0 ≤ (u - c) ^ 2 * (5 * u ^ 6 + 10 * c * u ^ 5 + 15 * c ^ 2 * u ^ 4 +
      12 * c ^ 3 * u ^ 3 + 9 * c ^ 4 * u ^ 2 + 6 * c ^ 5 * u + 3 * c ^ 6) := by positivity
  linarith [show 5 * u ^ 8 + 3 * c ^ 8 - 8 * c ^ 3 * u ^ 5 =
    (u - c) ^ 2 * (5 * u ^ 6 + 10 * c * u ^ 5 + 15 * c ^ 2 * u ^ 4 +
      12 * c ^ 3 * u ^ 3 + 9 * c ^ 4 * u ^ 2 + 6 * c ^ 5 * u + 3 * c ^ 6) by ring]

/-- Equality in the octic Young polynomial inequality `8 * c ^ 3 * u ^ 5 ≤ 5 * u ^ 8 + 3 * c ^ 8`
for nonnegative `c` and `u` holds if and only if `u = c`. -/
theorem eight_mul_cube_mul_pow_five_eq_iff {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) :
    8 * c ^ 3 * u ^ 5 = 5 * u ^ 8 + 3 * c ^ 8 ↔ u = c := by
  constructor
  · intro h
    have hfac : (u - c) ^ 2 * (5 * u ^ 6 + 10 * c * u ^ 5 + 15 * c ^ 2 * u ^ 4 +
        12 * c ^ 3 * u ^ 3 + 9 * c ^ 4 * u ^ 2 + 6 * c ^ 5 * u + 3 * c ^ 6) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
    · have hterms : 0 ≤ 10 * c * u ^ 5 + 15 * c ^ 2 * u ^ 4 + 12 * c ^ 3 * u ^ 3 +
          9 * c ^ 4 * u ^ 2 + 6 * c ^ 5 * u := by positivity
      have hu6 : u ^ 6 = 0 := by nlinarith [pow_nonneg hu 6, pow_nonneg hc 6]
      have hc6 : c ^ 6 = 0 := by nlinarith [pow_nonneg hu 6, pow_nonneg hc 6]
      rw [eq_zero_of_pow_eq_zero hu6, eq_zero_of_pow_eq_zero hc6]
  · rintro rfl
    ring

/-- **Subcritical `(5 / 8, 3 / 8)` Young trapping inequality**: for `0 < ε` and `0 ≤ A`, `0 ≤ D`,
`A * D ^ (5 / 8) ≤ ε * D + (3 / 8) * (5 / (8 * ε)) ^ (5 / 3) * A ^ (8 / 3)`. -/
theorem mul_rpow_five_eighths_le_add {ε A D : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    A * D ^ (5 / 8 : ℝ) ≤ ε * D + (3 / 8) * (5 / (8 * ε)) ^ (5 / 3 : ℝ) * A ^ (8 / 3 : ℝ) := by
  have h85 : 0 < 8 * ε / 5 := by positivity
  have h58 : 0 < 5 / (8 * ε) := by positivity
  set u := (8 * ε / 5) ^ (1 / 8 : ℝ) * D ^ (1 / 8 : ℝ)
  set c := (5 / (8 * ε)) ^ (5 / 24 : ℝ) * A ^ (1 / 3 : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hu8 : u ^ 8 = (8 * ε / 5) * D := by
    simp only [u, mul_pow]
    rw [← Real.rpow_natCast ((8 * ε / 5) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul h85.le,
      ← Real.rpow_natCast (D ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul hD]
    norm_num
  have hc8 : c ^ 8 = (5 / (8 * ε)) ^ (5 / 3 : ℝ) * A ^ (8 / 3 : ℝ) := by
    simp only [c, mul_pow]
    rw [← Real.rpow_natCast ((5 / (8 * ε)) ^ (5 / 24 : ℝ)) 8, ← Real.rpow_mul h58.le,
      ← Real.rpow_natCast (A ^ (1 / 3 : ℝ)) 8, ← Real.rpow_mul hA]
    norm_num
  have hc3u5 : c ^ 3 * u ^ 5 = A * D ^ (5 / 8 : ℝ) := by
    simp only [c, u, mul_pow]
    rw [← Real.rpow_natCast ((5 / (8 * ε)) ^ (5 / 24 : ℝ)) 3, ← Real.rpow_mul h58.le,
      ← Real.rpow_natCast (A ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hA,
      ← Real.rpow_natCast ((8 * ε / 5) ^ (1 / 8 : ℝ)) 5, ← Real.rpow_mul h85.le,
      ← Real.rpow_natCast (D ^ (1 / 8 : ℝ)) 5, ← Real.rpow_mul hD]
    norm_num
    have hcancel : (5 / (8 * ε)) ^ (5 / 8 : ℝ) * (8 * ε / 5) ^ (5 / 8 : ℝ) = 1 := by
      rw [← Real.mul_rpow h58.le h85.le]
      have hmul : 5 / (8 * ε) * (8 * ε / 5) = 1 := by field_simp
      rw [hmul, Real.one_rpow]
    calc (5 / (8 * ε)) ^ (5 / 8 : ℝ) * A * ((8 * ε / 5) ^ (5 / 8 : ℝ) * D ^ (5 / 8 : ℝ))
        = ((5 / (8 * ε)) ^ (5 / 8 : ℝ) * (8 * ε / 5) ^ (5 / 8 : ℝ)) *
            (A * D ^ (5 / 8 : ℝ)) := by ring
      _ = A * D ^ (5 / 8 : ℝ) := by rw [hcancel, one_mul]
  have hpoly := eight_mul_cube_mul_pow_five_le hc0 hu0
  linarith

end PaperLib.Sobolev

/-! ### Whole-line Agmon and Gagliardo–Nirenberg inequalities on Schwartz space -/

namespace PaperLib.SchwartzMap

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma hasDerivAt_lineDerivOp_one (f : 𝓢(ℝ, F)) (y : ℝ) :
    HasDerivAt f (∂_{(1 : ℝ)} f y) y := by
  simpa [_root_.SchwartzMap.lineDerivOp_apply_eq_fderiv] using (f.hasFDerivAt y).hasDerivAt

private lemma hasDerivAt_norm_sq_lineDerivOp_one (f : 𝓢(ℝ, F)) (y : ℝ) :
    HasDerivAt (fun t ↦ ‖f t‖ ^ 2) (2 * ⟪f y, ∂_{(1 : ℝ)} f y⟫) y :=
  (hasDerivAt_lineDerivOp_one f y).norm_sq

private lemma norm_toLp_two_sq_eq_integral (f : 𝓢(ℝ, F)) :
    ‖f.toLp 2 volume‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have h := _root_.SchwartzMap.norm_toLp' (f := f) (p := 2) (μ := volume) (by norm_num) (by simp)
  have h0 : 0 ≤ ∫ x : ℝ, ‖f x‖ ^ (2 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofNat] at h
  rw [h, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h0]
  norm_num

private lemma integrable_norm_sq_volume (f : 𝓢(ℝ, F)) :
    Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume :=
  (f.memLp 2 volume).integrable_norm_pow (by norm_num)

private lemma integral_norm_mul_norm_le_toLp_two (f g : 𝓢(ℝ, F)) :
    ∫ x : ℝ, ‖f x‖ * ‖g x‖ ≤ ‖f.toLp 2 volume‖ * ‖g.toLp 2 volume‖ := by
  have hf : MemLp (fun x ↦ ‖f x‖) (ENNReal.ofReal 2) volume := by
    simpa using (f.memLp 2 volume).norm
  have hg : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal 2) volume := by
    simpa using (g.memLp 2 volume).norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x ↦ norm_nonneg (f x))
    (Eventually.of_forall fun x ↦ norm_nonneg (g x)) hf hg
  have h1 : (∫ a : ℝ, ‖f a‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖f.toLp 2 volume‖ := by
    have h :=
      _root_.SchwartzMap.norm_toLp' (f := f) (p := 2) (μ := volume) (by norm_num) (by simp)
    simpa [one_div] using h.symm
  have h2 : (∫ a : ℝ, ‖g a‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖g.toLp 2 volume‖ := by
    have h :=
      _root_.SchwartzMap.norm_toLp' (f := g) (p := 2) (μ := volume) (by norm_num) (by simp)
    simpa [one_div] using h.symm
  rwa [h1, h2] at hcs

/-- **One-dimensional Agmon multiplicative inequality on `ℝ` (squared form)**: for every Schwartz
function `f : 𝓢(ℝ, F)` valued in a real inner product space `F` and every `x : ℝ`,
`‖f x‖ ^ 2 ≤ ‖f.toLp 2‖ * ‖(∂_{(1 : ℝ)} f).toLp 2‖`. -/
theorem norm_sq_apply_le_norm_toLp_two_mul (f : 𝓢(ℝ, F)) (x : ℝ) :
    ‖f x‖ ^ 2 ≤ ‖f.toLp 2‖ * ‖(∂_{(1 : ℝ)} f).toLp 2‖ := by
  set g : ℝ → ℝ := fun y ↦ 2 * ⟪f y, ∂_{(1 : ℝ)} f y⟫
  have hg_int : Integrable g volume :=
    (_root_.SchwartzMap.integrable_inner (μ := volume) f (∂_{(1 : ℝ)} f)).const_mul 2
  have hbot : Tendsto (fun t : ℝ ↦ ‖f t‖ ^ 2) atBot (𝓝 0) := by
    simpa using ((f.tendsto_cocompact).mono_left atBot_le_cocompact).norm.pow 2
  have htop : Tendsto (fun t : ℝ ↦ ‖f t‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((f.tendsto_cocompact).mono_left atTop_le_cocompact).norm.pow 2
  have hIic : ∫ y in Iic x, g y = ‖f x‖ ^ 2 - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto'
      (fun y _ ↦ hasDerivAt_norm_sq_lineDerivOp_one f y) hg_int.integrableOn hbot
  have hIoi : ∫ y in Ioi x, g y = 0 - ‖f x‖ ^ 2 :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun y _ ↦ hasDerivAt_norm_sq_lineDerivOp_one f y) hg_int.integrableOn htop
  have hprod_int : Integrable (fun y : ℝ ↦ 2 * (‖f y‖ * ‖∂_{(1 : ℝ)} f y‖)) volume :=
    (((f.memLp 2 volume).norm).integrable_mul (((∂_{(1 : ℝ)} f).memLp 2 volume).norm)).const_mul 2
  have hle_left : ‖f x‖ ^ 2 ≤ ∫ y in Iic x, 2 * (‖f y‖ * ‖∂_{(1 : ℝ)} f y‖) := by
    have heq : ‖f x‖ ^ 2 = ∫ y in Iic x, g y := by linarith
    rw [heq]
    refine setIntegral_mono_on hg_int.integrableOn hprod_int.integrableOn measurableSet_Iic
      fun y _ ↦ ?_
    have hcs := real_inner_le_norm (f y) (∂_{(1 : ℝ)} f y)
    dsimp [g]
    linarith
  have hle_right : ‖f x‖ ^ 2 ≤ ∫ y in Ioi x, 2 * (‖f y‖ * ‖∂_{(1 : ℝ)} f y‖) := by
    have heq : ‖f x‖ ^ 2 = ∫ y in Ioi x, -g y := by
      rw [MeasureTheory.integral_neg]
      linarith
    rw [heq]
    refine setIntegral_mono_on hg_int.neg.integrableOn hprod_int.integrableOn measurableSet_Ioi
      fun y _ ↦ ?_
    have hneg : -⟪f y, ∂_{(1 : ℝ)} f y⟫ ≤ ‖f y‖ * ‖∂_{(1 : ℝ)} f y‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm (f y) (∂_{(1 : ℝ)} f y))
    dsimp [g]
    linarith
  have hunion :
      (∫ y in Iic x, 2 * (‖f y‖ * ‖∂_{(1 : ℝ)} f y‖)) +
        (∫ y in Ioi x, 2 * (‖f y‖ * ‖∂_{(1 : ℝ)} f y‖)) =
      2 * ∫ y : ℝ, ‖f y‖ * ‖∂_{(1 : ℝ)} f y‖ := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hprod_int.integrableOn hprod_int.integrableOn, Iic_union_Ioi, setIntegral_univ,
      MeasureTheory.integral_const_mul]
  have hcs := integral_norm_mul_norm_le_toLp_two f (∂_{(1 : ℝ)} f)
  linarith

/-- **One-dimensional Agmon multiplicative inequality on `ℝ` (square-root form)**: for every
Schwartz function `f : 𝓢(ℝ, F)` valued in a real inner product space `F` and every `x : ℝ`,
`‖f x‖ ≤ √(‖f.toLp 2‖ * ‖(∂_{(1 : ℝ)} f).toLp 2‖)`. -/
theorem norm_apply_le_sqrt_norm_toLp_two_mul (f : 𝓢(ℝ, F)) (x : ℝ) :
    ‖f x‖ ≤ √(‖f.toLp 2‖ * ‖(∂_{(1 : ℝ)} f).toLp 2‖) := by
  rw [← Real.sqrt_sq (norm_nonneg (f x))]
  exact Real.sqrt_le_sqrt (norm_sq_apply_le_norm_toLp_two_mul f x)

/-- **Weighted `ε`-Young Agmon inequality on `ℝ`**: for `0 < ε`, every Schwartz function
`f : 𝓢(ℝ, F)` valued in a real inner product space `F`, and every `x : ℝ`,
`‖f x‖ ^ 2 ≤ (ε / 2) * ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 2 + (1 / (2 * ε)) * ‖f.toLp 2‖ ^ 2`. -/
theorem norm_sq_apply_le_add_norm_toLp_two_sq {ε : ℝ} (hε : 0 < ε) (f : 𝓢(ℝ, F)) (x : ℝ) :
    ‖f x‖ ^ 2 ≤ (ε / 2) * ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 2 + (1 / (2 * ε)) * ‖f.toLp 2‖ ^ 2 := by
  have hag := norm_sq_apply_le_norm_toLp_two_mul f x
  have hsq : 0 ≤ (ε * ‖(∂_{(1 : ℝ)} f).toLp 2‖ - ‖f.toLp 2‖) ^ 2 := sq_nonneg _
  have hexp : (ε * ‖(∂_{(1 : ℝ)} f).toLp 2‖ - ‖f.toLp 2‖) ^ 2 =
      2 * ε * ((ε / 2) * ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 2 + (1 / (2 * ε)) * ‖f.toLp 2‖ ^ 2 -
        ‖f.toLp 2‖ * ‖(∂_{(1 : ℝ)} f).toLp 2‖) := by
    field_simp
    ring
  have hdiff : 0 ≤ (ε / 2) * ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 2 + (1 / (2 * ε)) * ‖f.toLp 2‖ ^ 2 -
      ‖f.toLp 2‖ * ‖(∂_{(1 : ℝ)} f).toLp 2‖ :=
    nonneg_of_mul_nonneg_right (hexp ▸ hsq) (by positivity)
  linarith

/-- **Homogeneous `Ḣ^1` interpolation inequality on Schwartz space**: for every `f : 𝓢(ℝ, F)`
valued in a real inner product space `F`,
`‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 2 ≤ ‖f.toLp 2‖ * ‖((∂_{(1 : ℝ)})^[2] f).toLp 2‖`. -/
theorem norm_toLp_two_lineDerivOp_sq_le (f : 𝓢(ℝ, F)) :
    ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 2 ≤ ‖f.toLp 2‖ * ‖((∂_{(1 : ℝ)})^[2] f).toLp 2‖ := by
  let f1 : 𝓢(ℝ, F) := ∂_{(1 : ℝ)} f
  let f2 : 𝓢(ℝ, F) := (∂_{(1 : ℝ)})^[2] f
  change ‖f1.toLp 2 volume‖ ^ 2 ≤ ‖f.toLp 2 volume‖ * ‖f2.toLp 2 volume‖
  rw [norm_toLp_two_sq_eq_integral f1]
  have hibp : ∫ x : ℝ, ⟪f x, f2 x⟫ = -∫ x : ℝ, ⟪f1 x, f1 x⟫ :=
    _root_.SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
      (μ := volume) f f1 (innerSL ℝ) (1 : ℝ)
  have hself : ∫ x : ℝ, ⟪f1 x, f1 x⟫ = ∫ x : ℝ, ‖f1 x‖ ^ 2 := by
    simp only [real_inner_self_eq_norm_sq]
  have h1 : ∫ x : ℝ, ‖f1 x‖ ^ 2 = -∫ x : ℝ, ⟪f x, f2 x⟫ := by linarith
  rw [h1, ← MeasureTheory.integral_neg]
  exact (integral_mono (_root_.SchwartzMap.integrable_inner (μ := volume) f f2).neg
    (((f.memLp 2 volume).norm).integrable_mul ((f2.memLp 2 volume).norm))
    fun x ↦ (neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
    (integral_norm_mul_norm_le_toLp_two f f2)

/-- **One-dimensional `L^3` Gagliardo–Nirenberg inequality (squared form)**: for every
`f : 𝓢(ℝ, F)` valued in a real inner product space `F`,
`(∫ x : ℝ, ‖f x‖ ^ 3) ^ 2 ≤ ‖f.toLp 2‖ ^ 5 * ‖(∂_{(1 : ℝ)} f).toLp 2‖`. -/
theorem sq_integral_norm_cube_le (f : 𝓢(ℝ, F)) :
    (∫ x : ℝ, ‖f x‖ ^ 3) ^ 2 ≤ ‖f.toLp 2‖ ^ 5 * ‖(∂_{(1 : ℝ)} f).toLp 2‖ := by
  let f1 : 𝓢(ℝ, F) := ∂_{(1 : ℝ)} f
  change (∫ x : ℝ, ‖f x‖ ^ 3) ^ 2 ≤ ‖f.toLp 2 volume‖ ^ 5 * ‖f1.toLp 2 volume‖
  set M := √(‖f.toLp 2 volume‖ * ‖f1.toLp 2 volume‖)
  have hM2 : M ^ 2 = ‖f.toLp 2 volume‖ * ‖f1.toLp 2 volume‖ := Real.sq_sqrt (by positivity)
  have hf_le (x : ℝ) : ‖f x‖ ≤ M := norm_apply_le_sqrt_norm_toLp_two_mul f x
  have hf2_int : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume := integrable_norm_sq_volume f
  have hf3_int : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 3) volume := by
    refine (hf2_int.const_mul M).mono' (f.continuous.norm.pow 3).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), show ‖f x‖ ^ 3 = ‖f x‖ * ‖f x‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hf_le x) (sq_nonneg _)
  have hint_le : ∫ x : ℝ, ‖f x‖ ^ 3 ≤ M * ‖f.toLp 2 volume‖ ^ 2 := by
    have hmono : ∫ x : ℝ, ‖f x‖ ^ 3 ≤ ∫ x : ℝ, M * ‖f x‖ ^ 2 :=
      integral_mono hf3_int (hf2_int.const_mul M) fun x ↦ by
        rw [show ‖f x‖ ^ 3 = ‖f x‖ * ‖f x‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (hf_le x) (sq_nonneg _)
    rwa [MeasureTheory.integral_const_mul, ← norm_toLp_two_sq_eq_integral f] at hmono
  have hint_nonneg : 0 ≤ ∫ x : ℝ, ‖f x‖ ^ 3 := integral_nonneg fun _ ↦ by positivity
  calc (∫ x : ℝ, ‖f x‖ ^ 3) ^ 2
      ≤ (M * ‖f.toLp 2 volume‖ ^ 2) ^ 2 := pow_le_pow_left₀ hint_nonneg hint_le 2
    _ = M ^ 2 * ‖f.toLp 2 volume‖ ^ 4 := by ring
    _ = ‖f.toLp 2 volume‖ ^ 5 * ‖f1.toLp 2 volume‖ := by rw [hM2]; ring

/-- **One-dimensional `L^3` Gagliardo–Nirenberg inequality (fractional-power form)**: for every
`f : 𝓢(ℝ, F)` valued in a real inner product space `F`,
`∫ x : ℝ, ‖f x‖ ^ 3 ≤ ‖f.toLp 2‖ ^ (5 / 2) * ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ (1 / 2)`. -/
theorem integral_norm_cube_le_rpow (f : 𝓢(ℝ, F)) :
    ∫ x : ℝ, ‖f x‖ ^ 3 ≤ ‖f.toLp 2‖ ^ (5 / 2 : ℝ) * ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ (1 / 2 : ℝ) := by
  set a := ‖f.toLp 2 volume‖
  set b := ‖(∂_{(1 : ℝ)} f).toLp 2 volume‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hint_nonneg : 0 ≤ ∫ x : ℝ, ‖f x‖ ^ 3 := integral_nonneg fun _ ↦ by positivity
  have hsq : (∫ x : ℝ, ‖f x‖ ^ 3) ^ 2 ≤ a ^ 5 * b := sq_integral_norm_cube_le f
  have hrpow := Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  have hlhs : ((∫ x : ℝ, ‖f x‖ ^ 3) ^ 2) ^ (1 / 2 : ℝ) = ∫ x : ℝ, ‖f x‖ ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hint_nonneg]
    norm_num
  have hrhs : (a ^ 5 * b) ^ (1 / 2 : ℝ) = a ^ (5 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (pow_nonneg ha0 5) hb0, ← Real.rpow_natCast a 5, ← Real.rpow_mul ha0]
    norm_num
  rwa [hlhs, hrhs] at hrpow

/-- **Subcritical `L^3` energy-trapping inequality on Schwartz space**: for `0 < ε` and every
`f : 𝓢(ℝ, F)` valued in a real inner product space `F`, `∫ x : ℝ, ‖f x‖ ^ 3` is at most
`ε * ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 2 + (3 / 4) * (4 * ε) ^ (-(1 / 3)) * ‖f.toLp 2‖ ^ (10 / 3)`. -/
theorem integral_norm_cube_le_add_norm_toLp_two_sq {ε : ℝ} (hε : 0 < ε) (f : 𝓢(ℝ, F)) :
    ∫ x : ℝ, ‖f x‖ ^ 3 ≤
      ε * ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 2 +
        (3 / 4) * (4 * ε) ^ (-(1 / 3 : ℝ)) * ‖f.toLp 2‖ ^ (10 / 3 : ℝ) := by
  have hgn := integral_norm_cube_le_rpow f
  have hy := PaperLib.Sobolev.mul_rpow_quarter_le_add hε
    (Real.rpow_nonneg (norm_nonneg (f.toLp 2 volume)) (5 / 2 : ℝ))
    (sq_nonneg ‖(∂_{(1 : ℝ)} f).toLp 2 volume‖)
  have hD : (‖(∂_{(1 : ℝ)} f).toLp 2 volume‖ ^ 2) ^ (1 / 4 : ℝ) =
      ‖(∂_{(1 : ℝ)} f).toLp 2 volume‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hA : (‖f.toLp 2 volume‖ ^ (5 / 2 : ℝ)) ^ (4 / 3 : ℝ) =
      ‖f.toLp 2 volume‖ ^ (10 / 3 : ℝ) := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hD, hA] at hy
  exact hgn.trans hy

/-- **One-dimensional `L^4` Gagliardo–Nirenberg inequality on Schwartz space**: for every
`f : 𝓢(ℝ, F)` valued in a real inner product space `F`,
`∫ x : ℝ, ‖f x‖ ^ 4 ≤ ‖f.toLp 2‖ ^ 3 * ‖(∂_{(1 : ℝ)} f).toLp 2‖`. -/
theorem integral_norm_pow_four_le (f : 𝓢(ℝ, F)) :
    ∫ x : ℝ, ‖f x‖ ^ 4 ≤ ‖f.toLp 2‖ ^ 3 * ‖(∂_{(1 : ℝ)} f).toLp 2‖ := by
  let f1 : 𝓢(ℝ, F) := ∂_{(1 : ℝ)} f
  change ∫ x : ℝ, ‖f x‖ ^ 4 ≤ ‖f.toLp 2 volume‖ ^ 3 * ‖f1.toLp 2 volume‖
  set B := ‖f.toLp 2 volume‖ * ‖f1.toLp 2 volume‖
  have hf_le (x : ℝ) : ‖f x‖ ^ 2 ≤ B := norm_sq_apply_le_norm_toLp_two_mul f x
  have hf2_int : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume := integrable_norm_sq_volume f
  have hf4_int : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 4) volume := by
    refine (hf2_int.const_mul B).mono' (f.continuous.norm.pow 4).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), show ‖f x‖ ^ 4 = ‖f x‖ ^ 2 * ‖f x‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hf_le x) (sq_nonneg _)
  have hmono : ∫ x : ℝ, ‖f x‖ ^ 4 ≤ ∫ x : ℝ, B * ‖f x‖ ^ 2 :=
    integral_mono hf4_int (hf2_int.const_mul B) fun x ↦ by
      rw [show ‖f x‖ ^ 4 = ‖f x‖ ^ 2 * ‖f x‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (hf_le x) (sq_nonneg _)
  rw [MeasureTheory.integral_const_mul, ← norm_toLp_two_sq_eq_integral f] at hmono
  exact hmono.trans_eq (by dsimp [B]; ring)

/-- **Mixed derivative-cubic Gagliardo–Nirenberg inequality (squared form)**: for every
`f : 𝓢(ℝ, F)` valued in a real inner product space `F`,
`(∫ x : ℝ, ‖f x‖ * ‖∂_{(1 : ℝ)} f x‖ ^ 2) ^ 2 ≤ ‖f.toLp 2‖ * ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 5`. -/
theorem sq_integral_norm_mul_norm_lineDerivOp_sq_le (f : 𝓢(ℝ, F)) :
    (∫ x : ℝ, ‖f x‖ * ‖∂_{(1 : ℝ)} f x‖ ^ 2) ^ 2 ≤
      ‖f.toLp 2‖ * ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 5 := by
  let f1 : 𝓢(ℝ, F) := ∂_{(1 : ℝ)} f
  change (∫ x : ℝ, ‖f x‖ * ‖f1 x‖ ^ 2) ^ 2 ≤ ‖f.toLp 2 volume‖ * ‖f1.toLp 2 volume‖ ^ 5
  set M := √(‖f.toLp 2 volume‖ * ‖f1.toLp 2 volume‖)
  have hM2 : M ^ 2 = ‖f.toLp 2 volume‖ * ‖f1.toLp 2 volume‖ := Real.sq_sqrt (by positivity)
  have hf_le (x : ℝ) : ‖f x‖ ≤ M := norm_apply_le_sqrt_norm_toLp_two_mul f x
  have hfp2_int : Integrable (fun x : ℝ ↦ ‖f1 x‖ ^ 2) volume := integrable_norm_sq_volume f1
  have hmix_int : Integrable (fun x : ℝ ↦ ‖f x‖ * ‖f1 x‖ ^ 2) volume := by
    refine (hfp2_int.const_mul M).mono'
      (f.continuous.norm.mul (f1.continuous.norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hf_le x) (sq_nonneg _)
  have hint_le : ∫ x : ℝ, ‖f x‖ * ‖f1 x‖ ^ 2 ≤ M * ‖f1.toLp 2 volume‖ ^ 2 := by
    have hmono : ∫ x : ℝ, ‖f x‖ * ‖f1 x‖ ^ 2 ≤ ∫ x : ℝ, M * ‖f1 x‖ ^ 2 :=
      integral_mono hmix_int (hfp2_int.const_mul M) fun x ↦
        mul_le_mul_of_nonneg_right (hf_le x) (sq_nonneg _)
    rwa [MeasureTheory.integral_const_mul, ← norm_toLp_two_sq_eq_integral f1] at hmono
  have hint_nonneg : 0 ≤ ∫ x : ℝ, ‖f x‖ * ‖f1 x‖ ^ 2 :=
    integral_nonneg fun _ ↦ by positivity
  calc (∫ x : ℝ, ‖f x‖ * ‖f1 x‖ ^ 2) ^ 2
      ≤ (M * ‖f1.toLp 2 volume‖ ^ 2) ^ 2 := pow_le_pow_left₀ hint_nonneg hint_le 2
    _ = M ^ 2 * ‖f1.toLp 2 volume‖ ^ 4 := by ring
    _ = ‖f.toLp 2 volume‖ * ‖f1.toLp 2 volume‖ ^ 5 := by rw [hM2]; ring

/-- **Second-order Gagliardo–Nirenberg bound for `∫ ‖f‖ ‖∂₁ f‖ ^ 2`**: for every `f : 𝓢(ℝ, F)`
valued in a real inner product space `F`, `∫ x : ℝ, ‖f x‖ * ‖∂_{(1 : ℝ)} f x‖ ^ 2` is bounded by
`‖f.toLp 2‖ ^ (7 / 4) * ‖((∂_{(1 : ℝ)})^[2] f).toLp 2‖ ^ (5 / 4)`. -/
theorem integral_norm_mul_norm_lineDerivOp_sq_le_rpow_snd (f : 𝓢(ℝ, F)) :
    ∫ x : ℝ, ‖f x‖ * ‖∂_{(1 : ℝ)} f x‖ ^ 2 ≤
      ‖f.toLp 2‖ ^ (7 / 4 : ℝ) * ‖((∂_{(1 : ℝ)})^[2] f).toLp 2‖ ^ (5 / 4 : ℝ) := by
  set I := ∫ x : ℝ, ‖f x‖ * ‖∂_{(1 : ℝ)} f x‖ ^ 2
  set a := ‖f.toLp 2 volume‖
  set b := ‖(∂_{(1 : ℝ)} f).toLp 2 volume‖
  set c := ‖((∂_{(1 : ℝ)})^[2] f).toLp 2 volume‖
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  have ha0 : 0 ≤ a := norm_nonneg _
  have hc0 : 0 ≤ c := norm_nonneg _
  have h1 : I ^ 2 ≤ a * b ^ 5 := sq_integral_norm_mul_norm_lineDerivOp_sq_le f
  have h2 : b ^ 2 ≤ a * c := norm_toLp_two_lineDerivOp_sq_le f
  have hpow4 : I ^ 4 ≤ a ^ 7 * c ^ 5 := by
    calc I ^ 4 = (I ^ 2) ^ 2 := by ring
      _ ≤ (a * b ^ 5) ^ 2 := pow_le_pow_left₀ (sq_nonneg I) h1 2
      _ = a ^ 2 * (b ^ 2) ^ 5 := by ring
      _ ≤ a ^ 2 * (a * c) ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg b) h2 5) (sq_nonneg a)
      _ = a ^ 7 * c ^ 5 := by ring
  have hrpow :=
    Real.rpow_le_rpow (by positivity : 0 ≤ I ^ 4) hpow4 (by positivity : (0 : ℝ) ≤ 1 / 4)
  have hlhs : (I ^ 4) ^ (1 / 4 : ℝ) = I := by
    rw [← Real.rpow_natCast I 4, ← Real.rpow_mul hI0]
    norm_num
  have hrhs : (a ^ 7 * c ^ 5) ^ (1 / 4 : ℝ) = a ^ (7 / 4 : ℝ) * c ^ (5 / 4 : ℝ) := by
    rw [Real.mul_rpow (pow_nonneg ha0 7) (pow_nonneg hc0 5),
      ← Real.rpow_natCast a 7, ← Real.rpow_mul ha0,
      ← Real.rpow_natCast c 5, ← Real.rpow_mul hc0]
    norm_num
  rwa [hlhs, hrhs] at hrpow

/-- **Subcritical `Ḣ^2` energy-trapping inequality for `∫ ‖f‖ ‖∂₁ f‖ ^ 2`**: for `0 < ε` and
every `f : 𝓢(ℝ, F)` valued in a real inner product space `F`, the cubic derivative integral
`∫ x : ℝ, ‖f x‖ * ‖∂_{(1 : ℝ)} f x‖ ^ 2` is bounded above by the sum
`ε * ‖((∂_{(1 : ℝ)})^[2] f).toLp 2‖ ^ 2` plus
`(3 / 8) * (5 / (8 * ε)) ^ (5 / 3) * ‖f.toLp 2‖ ^ (14 / 3)`. -/
theorem integral_norm_mul_norm_lineDerivOp_sq_le_add {ε : ℝ} (hε : 0 < ε) (f : 𝓢(ℝ, F)) :
    ∫ x : ℝ, ‖f x‖ * ‖∂_{(1 : ℝ)} f x‖ ^ 2 ≤
      ε * ‖((∂_{(1 : ℝ)})^[2] f).toLp 2‖ ^ 2 +
        (3 / 8) * (5 / (8 * ε)) ^ (5 / 3 : ℝ) * ‖f.toLp 2‖ ^ (14 / 3 : ℝ) := by
  have hgn := integral_norm_mul_norm_lineDerivOp_sq_le_rpow_snd f
  have hy := PaperLib.Sobolev.mul_rpow_five_eighths_le_add hε
    (Real.rpow_nonneg (norm_nonneg (f.toLp 2 volume)) (7 / 4 : ℝ))
    (sq_nonneg ‖((∂_{(1 : ℝ)})^[2] f).toLp 2 volume‖)
  have hD : (‖((∂_{(1 : ℝ)})^[2] f).toLp 2 volume‖ ^ 2) ^ (5 / 8 : ℝ) =
      ‖((∂_{(1 : ℝ)})^[2] f).toLp 2 volume‖ ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hA : (‖f.toLp 2 volume‖ ^ (7 / 4 : ℝ)) ^ (8 / 3 : ℝ) =
      ‖f.toLp 2 volume‖ ^ (14 / 3 : ℝ) := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hD, hA] at hy
  exact hgn.trans hy

end InnerProductSpace

end PaperLib.SchwartzMap

/-! ### Compact-interval and periodic Agmon inequalities -/

namespace PaperLib.Sobolev

private lemma intervalIntegral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∫ x in a..b, f x * g x ≤
      √(∫ x in a..b, f x ^ 2) * √(∫ x in a..b, g x ^ 2) := by
  have hf_lp : MemLp f (ENNReal.ofReal 2) (volume.restrict (Ioc a b)) := by
    simpa using hf.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2
  have hg_lp : MemLp g (ENNReal.ofReal 2) (volume.restrict (Ioc a b)) := by
    simpa using hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2
  have hf_ae : 0 ≤ᵐ[volume.restrict (Ioc a b)] f :=
    (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun x hx ↦ hf0 x (Ioc_subset_Icc_self hx))
  have hg_ae : 0 ≤ᵐ[volume.restrict (Ioc a b)] g :=
    (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun x hx ↦ hg0 x (Ioc_subset_Icc_self hx))
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hf_ae hg_ae
    hf_lp hg_lp
  simp only [intervalIntegral.integral_of_le hab, Real.sqrt_eq_rpow]
  simpa [Real.rpow_two, one_div] using hcs

private lemma norm_sq_sub_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {a b : ℝ} {u u' : ℝ → F}
    (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hderiv : ∀ y ∈ Icc a b, HasDerivWithinAt u (u' y) (Icc a b) y)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖u t‖ ^ 2 - ‖u s‖ ^ 2 = ∫ y in s..t, 2 * ⟪u y, u' y⟫ := by
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hcont : ContinuousOn (fun y ↦ ‖u y‖ ^ 2) (uIcc s t) :=
    ((hu.mono hsub).norm).pow 2
  have hd : ∀ y ∈ Ioo (min s t) (max s t),
      HasDerivWithinAt (fun z ↦ ‖u z‖ ^ 2) (2 * ⟪u y, u' y⟫) (Ioi y) y := by
    intro y hy
    have hy_ab : y ∈ Ioo a b := ⟨lt_of_le_of_lt (le_min hs.1 ht.1) hy.1,
      lt_of_lt_of_le hy.2 (max_le hs.2 ht.2)⟩
    have hAt : HasDerivAt u (u' y) y :=
      (hderiv y (Ioo_subset_Icc_self hy_ab)).hasDerivAt (Icc_mem_nhds hy_ab.1 hy_ab.2)
    exact hAt.norm_sq.hasDerivWithinAt
  have hint : IntervalIntegrable (fun y ↦ 2 * ⟪u y, u' y⟫) volume s t :=
    (continuousOn_const.mul ((hu.mono hsub).inner (hu'.mono hsub))).intervalIntegrable
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hd hint).symm

private lemma intervalIntegral_two_inner_le_of_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {a b s t : ℝ} {u u' : ℝ → F}
    (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    ∫ y in s..t, 2 * ⟪u y, u' y⟫ ≤ 2 * ∫ y in s..t, ‖u y‖ * ‖u' y‖ := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hst ?_ ?_ fun y _ ↦ ?_
  · exact ((continuousOn_const.mul (hu.inner hu')).mono hsub).intervalIntegrable_of_Icc hst
  · exact ((continuousOn_const.mul (hu.norm.mul hu'.norm)).mono hsub).intervalIntegrable_of_Icc hst
  · linarith [real_inner_le_norm (u y) (u' y)]

private lemma neg_intervalIntegral_two_inner_le_of_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {a b s t : ℝ} {u u' : ℝ → F}
    (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    -(∫ y in s..t, 2 * ⟪u y, u' y⟫) ≤ 2 * ∫ y in s..t, ‖u y‖ * ‖u' y‖ := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hst ?_ ?_ fun y _ ↦ ?_
  · exact (((continuousOn_const.mul (hu.inner hu')).neg).mono hsub).intervalIntegrable_of_Icc hst
  · exact ((continuousOn_const.mul (hu.norm.mul hu'.norm)).mono hsub).intervalIntegrable_of_Icc hst
  · have hneg := (neg_le_abs _).trans (abs_real_inner_le_norm (u y) (u' y))
    linarith

/-- **Compact-interval Agmon inequality**: for `a < b`, a continuous function `u : ℝ → F` into a
real inner product space `F` with continuous derivative `u'` within `Set.Icc a b`, and any
`x ∈ Set.Icc a b`, `‖u x‖ ^ 2` is bounded above by `(b - a)⁻¹ * (∫ y in a..b, ‖u y‖ ^ 2)` plus
`2 * √(∫ y in a..b, ‖u y‖ ^ 2) * √(∫ y in a..b, ‖u' y‖ ^ 2)`. -/
theorem norm_sq_le_intervalIntegral_add_two_mul_sqrt {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {a b : ℝ} (hab : a < b) {u u' : ℝ → F}
    (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hderiv : ∀ y ∈ Icc a b, HasDerivWithinAt u (u' y) (Icc a b) y)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖u x‖ ^ 2 ≤ (b - a)⁻¹ * (∫ y in a..b, ‖u y‖ ^ 2) +
      2 * √(∫ y in a..b, ‖u y‖ ^ 2) * √(∫ y in a..b, ‖u' y‖ ^ 2) := by
  have hu_sq_cont : ContinuousOn (fun y ↦ ‖u y‖ ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hu.norm.pow 2
  obtain ⟨c, hc_uIcc, hc_eq⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    hu_sq_cont (intervalIntegrable_const (μ := volume)) (fun _ _ ↦ zero_le_one)
  rw [uIcc_of_le hab.le] at hc_uIcc
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at hc_eq
  have huc : ‖u c‖ ^ 2 = (b - a)⁻¹ * ∫ y in a..b, ‖u y‖ ^ 2 := by
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
    calc ‖u c‖ ^ 2 = (b - a)⁻¹ * (‖u c‖ ^ 2 * (b - a)) := by field_simp
      _ = (b - a)⁻¹ * ∫ y in a..b, ‖u y‖ ^ 2 := by rw [← hc_eq]
  have hftc := norm_sq_sub_eq_intervalIntegral hu hu' hderiv hc_uIcc hx
  have hprod_cont : ContinuousOn (fun y ↦ ‖u y‖ * ‖u' y‖) (Icc a b) := hu.norm.mul hu'.norm
  have hsub_le {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      ∫ y in s..t, ‖u y‖ * ‖u' y‖ ≤ ∫ y in a..b, ‖u y‖ * ‖u' y‖ := by
    simp only [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hab.le]
    exact setIntegral_mono_set
      (hprod_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun y ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Eventually.of_forall fun y (hy : y ∈ Ioc s t) ↦ ⟨lt_of_le_of_lt hs hy.1, hy.2.trans ht⟩)
  have hbound : ∫ y in c..x, 2 * ⟪u y, u' y⟫ ≤ 2 * ∫ y in a..b, ‖u y‖ * ‖u' y‖ := by
    rcases le_total c x with hcx | hxc
    · linarith [intervalIntegral_two_inner_le_of_le hu hu' hc_uIcc.1 hcx hx.2,
        hsub_le hc_uIcc.1 hcx hx.2]
    · rw [intervalIntegral.integral_symm]
      linarith [neg_intervalIntegral_two_inner_le_of_le hu hu' hx.1 hxc hc_uIcc.2,
        hsub_le hx.1 hxc hc_uIcc.2]
  have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt hab.le hu.norm hu'.norm
    (fun y _ ↦ norm_nonneg _) (fun y _ ↦ norm_nonneg _)
  linarith

/-- **Sharp periodic zero-mean Agmon inequality on `[a, b]`**: if `a < b` and `u : ℝ → ℝ` is
continuous on `Set.Icc a b` with continuous derivative `u'` within `Set.Icc a b`, periodic boundary
values `u a = u b`, and zero mean `∫ y in a..b, u y = 0`, then for every `x ∈ Set.Icc a b`,
`u x ^ 2 ≤ √(∫ y in a..b, u y ^ 2) * √(∫ y in a..b, u' y ^ 2)`. -/
theorem sq_le_sqrt_intervalIntegral_mul_of_periodic_zero_mean {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hderiv : ∀ y ∈ Icc a b, HasDerivWithinAt u (u' y) (Icc a b) y)
    (hper : u a = u b) (hmean : ∫ y in a..b, u y = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    u x ^ 2 ≤ √(∫ y in a..b, u y ^ 2) * √(∫ y in a..b, u' y ^ 2) := by
  have hu_uIcc : ContinuousOn u (uIcc a b) := by rwa [uIcc_of_le hab.le]
  obtain ⟨y₀, hy₀, h_eq⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    hu_uIcc (intervalIntegrable_const (μ := volume)) (fun _ _ ↦ zero_le_one)
  rw [uIcc_of_le hab.le] at hy₀
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul, hmean] at h_eq
  have huy₀ : u y₀ = 0 := by
    rcases mul_eq_zero.mp h_eq.symm with h0 | hba
    · exact h0
    · exact absurd hba (sub_ne_zero.2 hab.ne')
  have hnorm_sq (z : ℝ) : ‖u z‖ ^ 2 = u z ^ 2 := Real.norm_eq_abs _ ▸ sq_abs (u z)
  have hprod_int : ∀ s t, s ∈ Icc a b → t ∈ Icc a b →
      IntervalIntegrable (fun y ↦ ‖u y‖ * ‖u' y‖) volume s t := fun s t hs ht ↦
    ((hu.norm.mul hu'.norm).mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have h2ux : 2 * u x ^ 2 ≤ 2 * ∫ y in a..b, |u y| * |u' y| := by
    rcases le_total y₀ x with hyx | hxy
    · have harc1 : u x ^ 2 ≤ 2 * ∫ y in y₀..x, ‖u y‖ * ‖u' y‖ := by
        have h1 := norm_sq_sub_eq_intervalIntegral hu hu' hderiv hy₀ hx
        rw [hnorm_sq, hnorm_sq, huy₀] at h1
        linarith [intervalIntegral_two_inner_le_of_le hu hu' hy₀.1 hyx hx.2]
      have harc2 : u x ^ 2 ≤ 2 * (∫ y in a..y₀, ‖u y‖ * ‖u' y‖) +
          2 * ∫ y in x..b, ‖u y‖ * ‖u' y‖ := by
        have hleft := norm_sq_sub_eq_intervalIntegral hu hu' hderiv ha_mem hy₀
        have hright := norm_sq_sub_eq_intervalIntegral hu hu' hderiv hx hb_mem
        rw [hnorm_sq, hnorm_sq, huy₀] at hleft
        rw [hnorm_sq, hnorm_sq, ← hper] at hright
        have hl := neg_intervalIntegral_two_inner_le_of_le hu hu' le_rfl hy₀.1 hy₀.2
        have hr := neg_intervalIntegral_two_inner_le_of_le hu hu' hx.1 hx.2 le_rfl
        linarith
      have hsum : (∫ y in a..y₀, ‖u y‖ * ‖u' y‖) +
          ((∫ y in y₀..x, ‖u y‖ * ‖u' y‖) + ∫ y in x..b, ‖u y‖ * ‖u' y‖) =
          ∫ y in a..b, |u y| * |u' y| := by
        rw [intervalIntegral.integral_add_adjacent_intervals
            (hprod_int y₀ x hy₀ hx) (hprod_int x b hx hb_mem),
          intervalIntegral.integral_add_adjacent_intervals
            (hprod_int a y₀ ha_mem hy₀) (hprod_int y₀ b hy₀ hb_mem)]
        simp only [Real.norm_eq_abs]
      linarith
    · have harc1 : u x ^ 2 ≤ 2 * ∫ y in x..y₀, ‖u y‖ * ‖u' y‖ := by
        have h1 := norm_sq_sub_eq_intervalIntegral hu hu' hderiv hx hy₀
        rw [hnorm_sq, hnorm_sq, huy₀] at h1
        linarith [neg_intervalIntegral_two_inner_le_of_le hu hu' hx.1 hxy hy₀.2]
      have harc2 : u x ^ 2 ≤ 2 * (∫ y in a..x, ‖u y‖ * ‖u' y‖) +
          2 * ∫ y in y₀..b, ‖u y‖ * ‖u' y‖ := by
        have hleft := norm_sq_sub_eq_intervalIntegral hu hu' hderiv ha_mem hx
        have hright := norm_sq_sub_eq_intervalIntegral hu hu' hderiv hy₀ hb_mem
        rw [hnorm_sq, hnorm_sq] at hleft
        rw [hnorm_sq, hnorm_sq, huy₀, ← hper] at hright
        have hl := intervalIntegral_two_inner_le_of_le hu hu' le_rfl hx.1 hx.2
        have hr := intervalIntegral_two_inner_le_of_le hu hu' hy₀.1 hy₀.2 le_rfl
        linarith
      have hsum : (∫ y in a..x, ‖u y‖ * ‖u' y‖) +
          ((∫ y in x..y₀, ‖u y‖ * ‖u' y‖) + ∫ y in y₀..b, ‖u y‖ * ‖u' y‖) =
          ∫ y in a..b, |u y| * |u' y| := by
        rw [intervalIntegral.integral_add_adjacent_intervals
            (hprod_int x y₀ hx hy₀) (hprod_int y₀ b hy₀ hb_mem),
          intervalIntegral.integral_add_adjacent_intervals
            (hprod_int a x ha_mem hx) (hprod_int x b hx hb_mem)]
        simp only [Real.norm_eq_abs]
      linarith
  have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt hab.le
    (continuous_abs.comp_continuousOn hu) (continuous_abs.comp_continuousOn hu')
    (fun y _ ↦ abs_nonneg _) (fun y _ ↦ abs_nonneg _)
  have hcs' : ∫ y in a..b, |u y| * |u' y| ≤
      √(∫ y in a..b, u y ^ 2) * √(∫ y in a..b, u' y ^ 2) := by
    simpa only [Function.comp_apply, sq_abs] using hcs
  linarith

namespace Periodic

/-- **Whole-line sharp periodic zero-mean Agmon inequality**: if `0 < T`, `u : ℝ → ℝ` is `C^1`,
`T`-periodic, and has zero mean `∫ y in 0..T, u y = 0`, then for every `x : ℝ`,
`u x ^ 2 ≤ √(∫ y in 0..T, u y ^ 2) * √(∫ y in 0..T, deriv u y ^ 2)`. -/
theorem sq_le_sqrt_intervalIntegral_mul_of_zero_mean {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hper : Function.Periodic u T)
    (hmean : ∫ y in (0 : ℝ)..T, u y = 0) (x : ℝ) :
    u x ^ 2 ≤ √(∫ y in (0 : ℝ)..T, u y ^ 2) * √(∫ y in (0 : ℝ)..T, deriv u y ^ 2) := by
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hT x
  rw [hxy]
  exact sq_le_sqrt_intervalIntegral_mul_of_periodic_zero_mean hT
    hu.continuous.continuousOn (hu.continuous_deriv le_rfl).continuousOn
    (fun z _ ↦ ((hu.differentiable one_ne_zero) z).hasDerivAt.hasDerivWithinAt)
    (by simpa using (hper 0).symm) hmean (Ico_subset_Icc_self hy)

/-- **Whole-line periodic Agmon inequality**: if `0 < T` and `u : ℝ → ℝ` is `C^1` and
`T`-periodic, then for every `x : ℝ`, `u x ^ 2` is bounded above by
`T⁻¹ * (∫ y in 0..T, u y ^ 2) + 2 * √(∫ y in 0..T, u y ^ 2) * √(∫ y in 0..T, deriv u y ^ 2)`. -/
theorem sq_le_intervalIntegral_add_two_mul_sqrt {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hper : Function.Periodic u T) (x : ℝ) :
    u x ^ 2 ≤ T⁻¹ * (∫ y in (0 : ℝ)..T, u y ^ 2) +
      2 * √(∫ y in (0 : ℝ)..T, u y ^ 2) * √(∫ y in (0 : ℝ)..T, deriv u y ^ 2) := by
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hT x
  rw [hxy]
  have h := norm_sq_le_intervalIntegral_add_two_mul_sqrt hT
    hu.continuous.continuousOn (hu.continuous_deriv le_rfl).continuousOn
    (fun z _ ↦ ((hu.differentiable one_ne_zero) z).hasDerivAt.hasDerivWithinAt)
    (Ico_subset_Icc_self hy)
  simpa only [Real.norm_eq_abs, sq_abs, sub_zero] using h

end Periodic

/-! ### Non-vacuity witnesses -/

/-- **Active non-vacuity witness for the whole-line Schwartz Agmon inequality**: there exists a
Schwartz function `f : 𝓢(ℝ, ℝ)` with strictly positive peak `0 < ‖f 0‖ ^ 2` satisfying
`‖f 0‖ ^ 2 ≤ ‖f.toLp 2‖ * ‖(∂_{(1 : ℝ)} f).toLp 2‖`. -/
theorem exists_schwartz_pos_agmon_bound :
    ∃ f : 𝓢(ℝ, ℝ), 0 < ‖f 0‖ ^ 2 ∧
      ‖f 0‖ ^ 2 ≤ ‖f.toLp 2‖ * ‖(∂_{(1 : ℝ)} f).toLp 2‖ := by
  let B : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : 𝓢(ℝ, ℝ) := B.hasCompactSupport.toSchwartzMap B.contDiff
  have hf0 : f 0 = 1 := B.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  refine ⟨f, ?_, PaperLib.SchwartzMap.norm_sq_apply_le_norm_toLp_two_mul f 0⟩
  simp [hf0]

/-- **Active non-vacuity witness for the periodic zero-mean Agmon inequality**: the `1`-periodic
zero-mean sinusoid `x ↦ sin (2 π x)` is `C^1`, has zero integral over `[0, 1]`, attains a strictly
positive value `0 < u (1 / 4) ^ 2`, and satisfies the sharp periodic zero-mean Agmon bound on
`[0, 1]`. -/
theorem exists_periodic_zero_mean_pos_agmon_bound :
    ∃ u : ℝ → ℝ, ContDiff ℝ 1 u ∧ Function.Periodic u 1 ∧
      (∫ y in (0 : ℝ)..1, u y = 0) ∧ 0 < u (1 / 4) ^ 2 ∧
      u (1 / 4) ^ 2 ≤ √(∫ y in (0 : ℝ)..1, u y ^ 2) * √(∫ y in (0 : ℝ)..1, deriv u y ^ 2) := by
  let u : ℝ → ℝ := fun x ↦ Real.sin (2 * π * x)
  have hu_diff : ContDiff ℝ 1 u := by
    dsimp [u]
    fun_prop
  have hu_per : Function.Periodic u 1 := fun x ↦ by
    dsimp [u]
    rw [show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring, Real.sin_add_two_pi]
  have hu_mean : ∫ y in (0 : ℝ)..1, u y = 0 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun y ↦ -(2 * π)⁻¹ * Real.cos (2 * π * y)) (u x) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * π * y) (2 * π) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * π)
      have h2 := ((Real.hasDerivAt_cos (2 * π * x)).comp x h1).const_mul (-(2 * π)⁻¹)
      refine h2.congr_deriv ?_
      have hpi : 2 * π ≠ 0 := by positivity
      dsimp [u]
      field_simp [hpi]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hu_diff.continuous.intervalIntegrable 0 1)]
    simp
  have hu_pos : 0 < u (1 / 4) ^ 2 := by
    dsimp [u]
    rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
    norm_num
  exact ⟨u, hu_diff, hu_per, hu_mean, hu_pos,
    Periodic.sq_le_sqrt_intervalIntegral_mul_of_zero_mean zero_lt_one hu_diff hu_per hu_mean
      (1 / 4)⟩

end PaperLib.Sobolev
