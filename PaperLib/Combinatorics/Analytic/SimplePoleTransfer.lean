module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple-Pole Meromorphic Singularity Transfer

This module establishes the meromorphic singularity transfer theorem for a dominant simple pole on
an open disc around the origin, following P. Flajolet and R. Sedgewick, *Analytic Combinatorics*,
Cambridge University Press (2009), Section IV.5 (Theorem IV.10):

1. **Complex and real simple-pole transfer**: if a power series $\sum_{n \ge 0} a_n z^n$ converges
   near $0$ to $N(z) / D(z) + g(z)$ where $N$, $D$, and $g$ are holomorphic on the open disc
   $\lVert z \rVert < R$, and $\rho \in (0, R)$ is the unique zero of $D$ in $\lVert z \rVert < R$
   with $D'(\rho) \ne 0$ and $N(\rho) \ne 0$, then subtracting the principal polar part via
   iterated difference quotients (`dslope`) and bounding the holomorphic remainder with Cauchy's
   inequality on an intermediate circle yields
   $a_n \sim \bigl(-N(\rho) / (\rho D'(\rho))\bigr) \rho^{-n}$ as $n \to \infty$.
2. **Concrete example and hypothesis-sharpness counterexamples**: concrete verification
   on the perturbed rational generating function $\frac{1}{1 - 2z} + \frac{1}{1 - z}$ (recovering
   $2^n + 1 \sim 2^n$), necessity of simplicity $D'(\rho) \ne 0$ via the double pole
   $\frac{1}{(1 - z)^2} = \sum_{n \ge 0} (n + 1) z^n$, and necessity of uniqueness on the closed
   dominant circle via the equimodular pair $\frac{1}{1 - z^2}$.

## Main declarations

* `Combinatorics.Analytic.isEquivalent_of_simple_pole_complex`,
  `Combinatorics.Analytic.isEquivalent_of_simple_pole`: complex and real coefficient asymptotics
  at a unique dominant simple pole.
* `Combinatorics.Analytic.isEquivalent_two_pow_add_one`: worked application to
  $\frac{1}{1 - 2z} + \frac{1}{1 - z}$ on $\lVert z \rVert < \frac{3}{4}$.
* `Combinatorics.Analytic.hasSum_succ_mul_pow_eq_inv_one_sub_sq`,
  `Combinatorics.Analytic.deriv_one_sub_sq_at_one`,
  `Combinatorics.Analytic.not_exists_const_isEquivalent_double_pole`: double-pole sharpness.
* `Combinatorics.Analytic.hasSum_even_indicator_pow_eq_inv_one_sub_sq`,
  `Combinatorics.Analytic.not_exists_const_isEquivalent_equimodular_poles`: equimodular-pole
  sharpness.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  Section IV.5 (Theorem IV.10).
-/

public section

open Filter Asymptotics
open scoped Topology Asymptotics

namespace Combinatorics.Analytic

private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum {c : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hsum : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0
      (ENNReal.ofReal (r / 2)) := by
  have hr2 : 0 < r / 2 := half_pos hr
  let r2_nn : NNReal := ⟨r / 2, hr2.le⟩
  have hrad : ENNReal.ofReal (r / 2) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr2.le]
    set r₃ : ℝ := 3 * r / 4
    have hr₃_pos : 0 < r₃ := by positivity
    have hr₃_lt : r₃ < r := by dsimp [r₃]; linarith
    have hs₃ := (hsum (r₃ : ℂ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hr₃_pos.le]; exact hr₃_lt)).summable.norm
    set C : ℝ := ∑' n : ℕ, ‖c n * (r₃ : ℂ) ^ n‖
    refine FormalMultilinearSeries.le_radius_of_bound _ C (r := r2_nn) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hle_C : ‖c n * (r₃ : ℂ) ^ n‖ ≤ C :=
      hs₃.le_tsum n (fun _ _ ↦ norm_nonneg _)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₃_pos.le] at hle_C
    calc ‖c n‖ * (r2_nn : ℝ) ^ n
        ≤ ‖c n‖ * r₃ ^ n := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr2.le ?_ n) (norm_nonneg _)
          change r / 2 ≤ 3 * r / 4
          linarith
      _ ≤ C := hle_C
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hr2, fun {y} hy ↦ ?_⟩
  have hy_lt : ‖y‖ < r / 2 := by
    rw [Metric.mem_eball, edist_zero_right] at hy
    have h1 := (ENNReal.lt_ofReal_iff_toReal_lt eNorm_ne_top).mp hy
    simpa [toReal_eNorm] using h1
  rw [zero_add]
  refine (hsum y (hy_lt.trans (half_lt_self hr))).congr_fun fun n ↦ ?_
  simp [FormalMultilinearSeries.ofScalars]

/-- **Complex simple-pole singularity transfer.** Let `num`, `den`, and `g` be holomorphic on the
open disc `Metric.ball 0 R`, and let `0 < ρ < R` be the unique zero of `den` in `Metric.ball 0 R`,
with `deriv den ρ ≠ 0` and `num ρ ≠ 0`. If `∑ n, a n * z ^ n` converges to `num z / den z + g z`
on a neighborhood of `0`, then `a n ~ (-num ρ / (ρ * deriv den ρ)) * (ρ⁻¹) ^ n` as `n → ∞`. -/
theorem isEquivalent_of_simple_pole_complex {ρ R : ℝ} (hρ0 : 0 < ρ) (hρR : ρ < R)
    {num den g : ℂ → ℂ} {a : ℕ → ℂ}
    (hnum_diff : DifferentiableOn ℂ num (Metric.ball 0 R))
    (hden_diff : DifferentiableOn ℂ den (Metric.ball 0 R))
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hzero : den (ρ : ℂ) = 0)
    (hmin : ∀ z : ℂ, ‖z‖ < R → z ≠ (ρ : ℂ) → den z ≠ 0)
    (hderiv : deriv den (ρ : ℂ) ≠ 0)
    (hnum_ne : num (ρ : ℂ) ≠ 0)
    (ha_sum : ∀ᶠ z in nhds (0 : ℂ),
      HasSum (fun n : ℕ ↦ a n * z ^ n) (num z / den z + g z)) :
    a ~[atTop] fun n : ℕ ↦
      (-num (ρ : ℂ) / ((ρ : ℂ) * deriv den (ρ : ℂ))) * ((ρ : ℂ)⁻¹) ^ n := by
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  set c : ℂ := -num (ρ : ℂ) / ((ρ : ℂ) * deriv den (ρ : ℂ))
  have hc_ne : c ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hnum_ne) (mul_ne_zero hρ_ne hderiv)
  have hnum_an : AnalyticOnNhd ℂ num (Metric.ball 0 R) :=
    hnum_diff.analyticOnNhd Metric.isOpen_ball
  have hden_an : AnalyticOnNhd ℂ den (Metric.ball 0 R) :=
    hden_diff.analyticOnNhd Metric.isOpen_ball
  set ψ : ℂ → ℂ := dslope den (ρ : ℂ)
  have hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball 0 R) := hden_an.dslope (ρ : ℂ)
  have hψ_ne : ∀ z ∈ Metric.ball (0 : ℂ) R, ψ z ≠ 0 := by
    intro z hz
    by_cases hzρ : z = (ρ : ℂ)
    · subst hzρ
      simpa [ψ, dslope_same] using hderiv
    · rw [Metric.mem_ball, dist_zero_right] at hz
      rw [show ψ z = slope den (ρ : ℂ) z from dslope_of_ne den hzρ, slope_def_field, hzero,
        sub_zero]
      exact div_ne_zero (hmin z hz hzρ) (sub_ne_zero.mpr hzρ)
  have hquot_an : AnalyticOnNhd ℂ (fun w ↦ num w / ψ w) (Metric.ball 0 R) :=
    fun w hw ↦ (hnum_an w hw).div (hψ_an w hw) (hψ_ne w hw)
  set E₀ : ℂ → ℂ := dslope (fun w ↦ num w / ψ w) (ρ : ℂ)
  have hE₀_an : AnalyticOnNhd ℂ E₀ (Metric.ball 0 R) := hquot_an.dslope (ρ : ℂ)
  set E : ℂ → ℂ := fun w ↦ E₀ w + g w
  have hE_diff : DifferentiableOn ℂ E (Metric.ball 0 R) :=
    hE₀_an.differentiableOn.add hg_diff
  have hdecomp : ∀ z : ℂ, ‖z‖ < R → z ≠ (ρ : ℂ) →
      num z / den z + g z = c / (1 - z / (ρ : ℂ)) + E z := by
    intro z hz hzρ
    have hψz : ψ z = den z / (z - (ρ : ℂ)) := by
      rw [show ψ z = slope den (ρ : ℂ) z from dslope_of_ne den hzρ, slope_def_field, hzero,
        sub_zero]
    have hψρ : ψ (ρ : ℂ) = deriv den (ρ : ℂ) := dslope_same den (ρ : ℂ)
    have hE₀z : E₀ z = (num z / ψ z - num (ρ : ℂ) / ψ (ρ : ℂ)) / (z - (ρ : ℂ)) := by
      rw [show E₀ z = slope (fun w ↦ num w / ψ w) (ρ : ℂ) z from dslope_of_ne _ hzρ,
        slope_def_field]
    have hden_ne : den z ≠ 0 := hmin z hz hzρ
    have hz_sub_ne : z - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hzρ
    have h1_sub_ne : 1 - z / (ρ : ℂ) ≠ 0 := by
      intro h0
      have hdiv : z / (ρ : ℂ) = 1 := by linear_combination -h0
      exact hzρ ((div_eq_one_iff_eq hρ_ne).mp hdiv)
    have hψz_ne : ψ z ≠ 0 := hψ_ne z (mem_ball_zero_iff.mpr hz)
    dsimp only [E, c]
    rw [hE₀z, hψρ, hψz]
    field_simp [hden_ne, hz_sub_ne, h1_sub_ne, hderiv, hρ_ne, hψz_ne]
    ring
  set R₁ : ℝ := (ρ + R) / 2
  have hρR₁ : ρ < R₁ := by dsimp [R₁]; linarith
  have hR₁R : R₁ < R := by dsimp [R₁]; linarith
  have hR₁_pos : 0 < R₁ := hρ0.trans hρR₁
  let R₁_nn : NNReal := ⟨R₁, hR₁_pos.le⟩
  have hR₁_nn_pos : (0 : NNReal) < R₁_nn := hR₁_pos
  have hE_cl : DifferentiableOn ℂ E (Metric.closedBall 0 R₁_nn) :=
    hE_diff.mono (Metric.closedBall_subset_ball hR₁R)
  have hE_fps : HasFPowerSeriesOnBall E (cauchyPowerSeries E 0 R₁_nn) 0 R₁_nn :=
    hE_cl.hasFPowerSeriesOnBall hR₁_nn_pos
  obtain ⟨r₀, hr₀_pos, hr₀_sum⟩ := Metric.eventually_nhds_iff.mp ha_sum
  set r₁ : ℝ := min r₀ ρ
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos hρ0
  have hgeom_sum : ∀ z : ℂ, ‖z‖ < r₁ →
      HasSum (fun n : ℕ ↦ (c * ((ρ : ℂ)⁻¹) ^ n + (cauchyPowerSeries E 0 R₁_nn).coeff n) * z ^ n)
        (num z / den z + g z) := by
    intro z hz
    have hz_ρ : ‖z‖ < ρ := hz.trans_le (min_le_right _ _)
    have hz_ne : z ≠ (ρ : ℂ) := fun h ↦ by
      rw [h, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at hz_ρ
      exact lt_irrefl ρ hz_ρ
    rw [hdecomp z (hz_ρ.trans hρR) hz_ne]
    have hz_div : ‖z / (ρ : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      exact (div_lt_one hρ0).mpr hz_ρ
    have hg1 : HasSum (fun n : ℕ ↦ c * ((ρ : ℂ)⁻¹) ^ n * z ^ n) (c / (1 - z / (ρ : ℂ))) := by
      have hg0 := (hasSum_geometric_of_norm_lt_one hz_div).mul_left c
      rw [div_eq_mul_inv]
      refine hg0.congr_fun fun n ↦ ?_
      rw [div_eq_mul_inv, mul_pow]
      ring
    have hz_eball : z ∈ Metric.eball (0 : ℂ) R₁_nn := by
      rw [Metric.mem_eball, edist_zero_right]
      have hz_R₁ : ‖z‖ < R₁_nn := hz_ρ.trans hρR₁
      exact ENNReal.coe_lt_coe.mpr hz_R₁
    have hg2 : HasSum (fun n : ℕ ↦ (cauchyPowerSeries E 0 R₁_nn).coeff n * z ^ n) (E z) := by
      have hs := hE_fps.hasSum hz_eball
      rw [zero_add] at hs
      refine hs.congr_fun fun n ↦ ?_
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
    simpa only [add_mul] using hg1.add hg2
  have hfps_a := hasFPowerSeriesOnBall_ofScalars_of_hasSum hr₁_pos fun z hz ↦
    hr₀_sum (by rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _))
  have hfps_b := hasFPowerSeriesOnBall_ofScalars_of_hasSum hr₁_pos hgeom_sum
  have hp_eq : FormalMultilinearSeries.ofScalars ℂ a =
      FormalMultilinearSeries.ofScalars ℂ
        (fun n : ℕ ↦ c * ((ρ : ℂ)⁻¹) ^ n + (cauchyPowerSeries E 0 R₁_nn).coeff n) :=
    hfps_a.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps_b.hasFPowerSeriesAt
  have hcoeff_eq : ∀ n : ℕ,
      a n = c * ((ρ : ℂ)⁻¹) ^ n + (cauchyPowerSeries E 0 R₁_nn).coeff n := by
    intro n
    have h := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) hp_eq
    simpa [FormalMultilinearSeries.ofScalars] using h
  set M : ℝ := (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖E (circleMap 0 R₁ θ)‖
  have hrem_lim : Tendsto (fun n : ℕ ↦ (cauchyPowerSeries E 0 R₁_nn).coeff n * (ρ : ℂ) ^ n)
      atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hq_lt : ρ / R₁ < 1 := (div_lt_one hR₁_pos).mpr hρR₁
    have hq_nn : 0 ≤ ρ / R₁ := by positivity
    have hgeom0 : Tendsto (fun n : ℕ ↦ |M| * (ρ / R₁) ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul |M|
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom0
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    have hbound := norm_cauchyPowerSeries_le E 0 R₁ n
    have hcoeff_le : ‖(cauchyPowerSeries E 0 R₁_nn).coeff n‖ ≤
        ‖cauchyPowerSeries E 0 R₁ n‖ := by
      have h1 := ContinuousMultilinearMap.le_opNorm (cauchyPowerSeries E 0 R₁ n) (1 : Fin n → ℂ)
      have hp1 : ∏ _i : Fin n, ‖((1 : Fin n → ℂ) _i)‖ = 1 := by
        simp only [Pi.one_apply, norm_one, Finset.prod_const_one]
      rw [hp1, mul_one] at h1
      exact h1
    have hM_le : M ≤ |M| := le_abs_self M
    calc ‖(cauchyPowerSeries E 0 R₁_nn).coeff n‖ * ρ ^ n
        ≤ ‖cauchyPowerSeries E 0 R₁ n‖ * ρ ^ n :=
          mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hρ0.le n)
      _ ≤ (M * R₁⁻¹ ^ n) * ρ ^ n := mul_le_mul_of_nonneg_right
          (by simpa [M, abs_of_pos hR₁_pos] using hbound) (pow_nonneg hρ0.le n)
      _ ≤ (|M| * R₁⁻¹ ^ n) * ρ ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le (by positivity))
            (pow_nonneg hρ0.le n)
      _ = |M| * (ρ / R₁) ^ n := by rw [div_eq_mul_inv, mul_pow]; ring
  have ha_lim_C : Tendsto (fun n : ℕ ↦ a n * (ρ : ℂ) ^ n) atTop (nhds c) := by
    have hadd : Tendsto (fun n : ℕ ↦ c + (cauchyPowerSeries E 0 R₁_nn).coeff n * (ρ : ℂ) ^ n)
        atTop (nhds c) := by
      simpa using tendsto_const_nhds.add hrem_lim
    refine hadd.congr fun n ↦ ?_
    rw [hcoeff_eq n, add_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ_ne, one_pow, mul_one]
  apply isEquivalent_of_tendsto_one
  have hdiv := ha_lim_C.div_const c
  rw [div_self hc_ne] at hdiv
  refine hdiv.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  have hρn : (ρ : ℂ) ^ n ≠ 0 := pow_ne_zero n hρ_ne
  rw [inv_pow]
  field_simp [hc_ne, hρn]

/-- **Real simple-pole singularity transfer.** Let `num`, `den`, and `g` be holomorphic on the
open disc `Metric.ball 0 R`, and let `0 < ρ < R` be the unique zero of `den` in `Metric.ball 0 R`,
with `deriv den ρ ≠ 0` and `num ρ ≠ 0`. If a real sequence `a : ℕ → ℝ` satisfies
`∑ n, (a n : ℂ) * z ^ n = num z / den z + g z` near `0`, then
`a n ~ (-num ρ / (ρ * deriv den ρ)).re * (ρ⁻¹) ^ n` as `n → ∞`. -/
theorem isEquivalent_of_simple_pole {ρ R : ℝ} (hρ0 : 0 < ρ) (hρR : ρ < R)
    {num den g : ℂ → ℂ} {a : ℕ → ℝ}
    (hnum_diff : DifferentiableOn ℂ num (Metric.ball 0 R))
    (hden_diff : DifferentiableOn ℂ den (Metric.ball 0 R))
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hzero : den (ρ : ℂ) = 0)
    (hmin : ∀ z : ℂ, ‖z‖ < R → z ≠ (ρ : ℂ) → den z ≠ 0)
    (hderiv : deriv den (ρ : ℂ) ≠ 0)
    (hnum_ne : num (ρ : ℂ) ≠ 0)
    (ha_sum : ∀ᶠ z in nhds (0 : ℂ),
      HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (num z / den z + g z)) :
    a ~[atTop] fun n : ℕ ↦
      ((-num (ρ : ℂ) / ((ρ : ℂ) * deriv den (ρ : ℂ))).re) * (ρ⁻¹) ^ n := by
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  set c : ℂ := -num (ρ : ℂ) / ((ρ : ℂ) * deriv den (ρ : ℂ))
  have hc_ne : c ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hnum_ne) (mul_ne_zero hρ_ne hderiv)
  have hC := isEquivalent_of_simple_pole_complex hρ0 hρR hnum_diff hden_diff hg_diff hzero hmin
    hderiv hnum_ne ha_sum
  have hlim1 : Tendsto (fun n : ℕ ↦ (a n : ℂ) / (c * ((ρ : ℂ)⁻¹) ^ n)) atTop (nhds 1) := by
    rw [isEquivalent_iff_tendsto_one] at hC
    · exact hC
    · exact Eventually.of_forall fun n ↦ mul_ne_zero hc_ne (pow_ne_zero n (inv_ne_zero hρ_ne))
  have ha_lim_C : Tendsto (fun n : ℕ ↦ ((a n * ρ ^ n : ℝ) : ℂ)) atTop (nhds c) := by
    have hm := hlim1.const_mul c
    rw [mul_one] at hm
    refine hm.congr fun n ↦ ?_
    have hρn : (ρ : ℂ) ^ n ≠ 0 := pow_ne_zero n hρ_ne
    rw [inv_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp [hc_ne, hρn]
  have hc_im : c.im = 0 := by
    have him := (Complex.continuous_im.tendsto c).comp ha_lim_C
    have hconst : (Complex.im ∘ fun n : ℕ ↦ ((a n * ρ ^ n : ℝ) : ℂ)) = fun _ ↦ (0 : ℝ) := by
      ext n; simp only [Function.comp_apply, Complex.ofReal_im]
    rw [hconst] at him
    exact tendsto_nhds_unique him tendsto_const_nhds
  have hc_re_ne : c.re ≠ 0 := fun hre ↦ hc_ne (Complex.ext hre hc_im)
  have ha_lim_R : Tendsto (fun n : ℕ ↦ a n * ρ ^ n) atTop (nhds c.re) := by
    refine ((Complex.continuous_re.tendsto c).comp ha_lim_C).congr fun n ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_re]
  apply isEquivalent_of_tendsto_one
  have hdiv := ha_lim_R.div_const c.re
  rw [div_self hc_re_ne] at hdiv
  refine hdiv.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  have hρn : ρ ^ n ≠ 0 := pow_ne_zero n hρ0.ne'
  rw [inv_pow]
  field_simp [hc_re_ne, hρn]

section ExamplesAndSharpness

/-- Worked application of `isEquivalent_of_simple_pole` to the perturbed rational generating
function `1 / (1 - 2z) + 1 / (1 - z)` on `Metric.ball 0 (3 / 4)` around its dominant simple pole
`ρ = 1 / 2`, recovering `(2 : ℝ) ^ n + 1 ~ (2 : ℝ) ^ n`. -/
theorem isEquivalent_two_pow_add_one :
    (fun n : ℕ ↦ (2 : ℝ) ^ n + 1) ~[atTop] fun n : ℕ ↦ (2 : ℝ) ^ n := by
  have hd : HasDerivAt (fun z : ℂ ↦ 1 - 2 * z) (-2) ((1 / 2 : ℝ) : ℂ) := by
    simpa using (hasDerivAt_id (((1 / 2 : ℝ) : ℂ))).const_mul (2 : ℂ) |>.const_sub 1
  have hpole := isEquivalent_of_simple_pole (ρ := 1 / 2) (R := 3 / 4)
    (num := fun _ ↦ 1) (den := fun z ↦ 1 - 2 * z) (g := fun z ↦ (1 - z)⁻¹)
    (a := fun n ↦ (2 : ℝ) ^ n + 1) (by norm_num) (by norm_num)
    (differentiableOn_const 1) (by fun_prop)
    (DifferentiableOn.inv (by fun_prop) fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz
      intro h0
      have hz1 : z = 1 := by linear_combination -h0
      rw [hz1, norm_one] at hz; linarith)
    (by push_cast; ring)
    (fun z _ hz ↦ by
      intro h0
      apply hz
      push_cast
      linear_combination -h0 / 2)
    (by rw [hd.deriv]; norm_num)
    one_ne_zero
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have h2z : ‖2 * z‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
      have hz1 : ‖z‖ < 1 := by linarith
      have hs1 := hasSum_geometric_of_norm_lt_one h2z
      have hs2 := hasSum_geometric_of_norm_lt_one hz1
      rw [one_div]
      refine (hs1.add hs2).congr_fun fun n ↦ ?_
      push_cast; rw [mul_pow]; ring)
  convert hpole using 1
  ext n
  rw [hd.deriv]
  norm_num

/-- On the open unit disc `‖z‖ < 1`, the double-pole rational function `1 / (1 - z) ^ 2` expands
as `∑ n, (n + 1) * z ^ n`. -/
theorem hasSum_succ_mul_pow_eq_inv_one_sub_sq {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * z ^ n) (1 / (1 - z) ^ 2) := by
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one hz
  have hg := hasSum_geometric_of_norm_lt_one hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hz; exact lt_irrefl 1 hz
  convert hs.add hg using 1
  · ext n; push_cast; ring
  · field_simp [h1z]; ring

/-- At `z = 1`, the double-pole denominator `(1 - z) ^ 2` has vanishing first derivative. -/
theorem deriv_one_sub_sq_at_one : deriv (fun z : ℂ ↦ (1 - z) ^ 2) 1 = 0 := by
  rw [show (fun z : ℂ ↦ (1 - z) ^ 2) = (fun z : ℂ ↦ 1 - z) ^ 2 from rfl]
  simpa using (((hasDerivAt_id (1 : ℂ)).const_sub 1).pow 2).deriv

/-- **Sharpness of `deriv den ρ ≠ 0`.** The double-pole Taylor coefficients `a n = n + 1` of
`1 / (1 - z) ^ 2` are not asymptotically equivalent to `C * (1⁻¹) ^ n` for any `C : ℝ`. -/
theorem not_exists_const_isEquivalent_double_pole :
    ¬ ∃ C : ℝ, (fun n : ℕ ↦ (n : ℝ) + 1) ~[atTop] fun n : ℕ ↦ C * ((1 : ℝ)⁻¹) ^ n := by
  rintro ⟨C, hC⟩
  simp only [inv_one, one_pow, mul_one] at hC
  rcases eq_or_ne C 0 with rfl | hC0
  · have hzero : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 = 0 := by
      simpa using hC.isBigO.eq_zero_imp
    obtain ⟨n, hn⟩ := hzero.exists
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / C) atTop (nhds 1) :=
      (isEquivalent_iff_tendsto_one (Eventually.of_forall fun _ ↦ hC0)).mp hC
    have hlim' : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop (nhds C) := by
      simpa [div_mul_cancel₀ _ hC0] using hlim.mul_const C
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim' 1 zero_lt_one)
    obtain ⟨M, hM⟩ := exists_nat_gt (|C| + 2)
    have h := hN (max N M) (le_max_left N M)
    rw [Real.dist_eq] at h
    have hle : (M : ℝ) ≤ (max N M : ℕ) := by exact_mod_cast le_max_right N M
    linarith [abs_lt.mp h, le_abs_self C]

/-- On the open unit disc `‖z‖ < 1`, the two-pole rational function `1 / (1 - z ^ 2)` expands as
the parity-alternating power series `∑ n, (if Even n then 1 else 0) * z ^ n`. -/
theorem hasSum_even_indicator_pow_eq_inv_one_sub_sq {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((if Even n then (1 : ℝ) else 0) : ℂ) * z ^ n) (1 / (1 - z ^ 2)) := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  have hg := hasSum_geometric_of_norm_lt_one hz2
  rw [one_div]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp only at h; omega
  refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
  · intro n hn
    have hnot : ¬ Even n := fun ⟨k, hk⟩ ↦ hn ⟨k, by dsimp only; omega⟩
    simp [hnot]
  · refine hg.congr_fun fun k ↦ ?_
    have hev : Even (2 * k) := ⟨k, by ring⟩
    simp [hev, pow_mul]

/-- **Sharpness of dominant-circle uniqueness `hmin`.** Because `1 / (1 - z ^ 2)` has two simple
poles `z = 1` and `z = -1` of equal modulus `1`, its Taylor coefficients are not asymptotically
equivalent to `C * (1⁻¹) ^ n` for any constant `C : ℝ`. -/
theorem not_exists_const_isEquivalent_equimodular_poles :
    ¬ ∃ C : ℝ, (fun n : ℕ ↦ if Even n then (1 : ℝ) else 0) ~[atTop]
      fun n : ℕ ↦ C * ((1 : ℝ)⁻¹) ^ n := by
  rintro ⟨C, hC⟩
  simp only [inv_one, one_pow, mul_one] at hC
  rcases eq_or_ne C 0 with rfl | hC0
  · have hzero : ∀ᶠ n : ℕ in atTop, (if Even n then (1 : ℝ) else 0) = 0 := by
      simpa using hC.isBigO.eq_zero_imp
    obtain ⟨N, hN⟩ := eventually_atTop.mp hzero
    have h := hN (2 * N) (by omega)
    have hev : Even (2 * N) := ⟨N, by ring⟩
    simp [hev] at h
  · have hlim : Tendsto (fun n : ℕ ↦ (if Even n then (1 : ℝ) else 0) / C) atTop (nhds 1) :=
      (isEquivalent_iff_tendsto_one (Eventually.of_forall fun _ ↦ hC0)).mp hC
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
    have hodd_val : ¬ Even (2 * N + 1) := by
      rintro ⟨k, hk⟩; omega
    have h := hN (2 * N + 1) (by omega)
    simp [hodd_val, Real.dist_eq] at h
    linarith

end ExamplesAndSharpness

end Combinatorics.Analytic
