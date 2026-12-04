module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Hyperbolic Two-Point Correlation Kernel

This module defines the real hyperbolic two-point correlation kernel
`Real.hyperbolicTwoPointKernel`, given by
$$H(t) = \frac{(\sinh^2 t + t^2)\cosh t - 2 t \sinh t}{\sinh^3 t} \qquad (t \neq 0)$$
and extended continuously by $H(0) = 0$. It establishes symmetry, strict positivity on
$(0, \infty)$, fifth-order Taylor expansion at the origin, global continuity, unit limit at
$+\infty$, boundedness on $[0, \infty)$, and quadratic planar disc and annulus scaling asymptotics.

## Main declarations

* `Real.hyperbolicTwoPointKernel`, `Real.hyperbolicTwoPointKernel_def`,
  `Real.hyperbolicTwoPointKernel_zero`, `Real.hyperbolicTwoPointKernel_apply_of_ne_zero`,
  `Real.hyperbolicTwoPointKernel_neg`, `Real.odd_hyperbolicTwoPointKernel`: definition, origin
  value, nonzero formula, and odd parity.
* `Real.hyperbolicTwoPointKernel_pos`, `Real.hyperbolicTwoPointKernel_nonneg`: strict positivity on
  $(0, \infty)$ and nonnegativity on $[0, \infty)$.
* `Real.isBigO_hyperbolicTwoPointKernel_sub_taylor`,
  `Real.isBigO_hyperbolicTwoPointKernel_sub_id`: seventh-order remainder bound around the Taylor
  polynomial $t - \frac{2}{9} t^3 + \frac{2}{45} t^5$ and cubic linear-approximation error at $0$.
* `Real.tendsto_hyperbolicTwoPointKernel_zero`, `Real.continuous_hyperbolicTwoPointKernel`,
  `Real.tendsto_hyperbolicTwoPointKernel_atTop`, `Real.exists_le_hyperbolicTwoPointKernel_nonneg`:
  origin limit, global continuity on $\mathbb{R}$, unit limit at $+\infty$, and uniform upper
  bound on $[0, \infty)$.
* `Real.integral_closedBall_norm_sq_div_two`, `Real.integral_annulus_norm_sq_div_two`,
  `Real.tendsto_mul_integral_closedBall_hyperbolicTwoPointKernel`,
  `Real.tendsto_mul_integral_annulus_hyperbolicTwoPointKernel`: planar polar integrals of
  $\|z\|^2 / (2\pi)$ and small-radius scaling limits of the hyperbolic two-point kernel over discs
  and annular shells in $\mathbb{C}$.
* `Real.hyperbolicTwoPointKernel_one_pos`, `Real.hyperbolicTwoPointKernel_neg_one_neg`:
  concrete non-vacuity and sign-separation witnesses.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Asymptotics
open scoped Real Topology

namespace Real

/-! ### Definition and parity -/

/-- The hyperbolic two-point correlation kernel
`H(t) = ((sinh t ^ 2 + t ^ 2) * cosh t - 2 * t * sinh t) / sinh t ^ 3` for `t ≠ 0`,
extended continuously by `H(0) = 0`. -/
noncomputable def hyperbolicTwoPointKernel (t : ℝ) : ℝ :=
  if t = 0 then 0 else ((sinh t ^ 2 + t ^ 2) * cosh t - 2 * t * sinh t) / sinh t ^ 3

/-- Definitional unfolding of `Real.hyperbolicTwoPointKernel`. -/
theorem hyperbolicTwoPointKernel_def (t : ℝ) :
    hyperbolicTwoPointKernel t =
      if t = 0 then 0 else ((sinh t ^ 2 + t ^ 2) * cosh t - 2 * t * sinh t) / sinh t ^ 3 :=
  rfl

/-- At the origin, `Real.hyperbolicTwoPointKernel` equals `0`. -/
@[simp, grind =]
theorem hyperbolicTwoPointKernel_zero : hyperbolicTwoPointKernel 0 = 0 := by
  simp [hyperbolicTwoPointKernel]

/-- Away from `0`, `Real.hyperbolicTwoPointKernel t` equals
`((sinh t ^ 2 + t ^ 2) * cosh t - 2 * t * sinh t) / sinh t ^ 3`. -/
theorem hyperbolicTwoPointKernel_apply_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    hyperbolicTwoPointKernel t =
      ((sinh t ^ 2 + t ^ 2) * cosh t - 2 * t * sinh t) / sinh t ^ 3 := by
  simp [hyperbolicTwoPointKernel, ht]

/-- Odd parity of `Real.hyperbolicTwoPointKernel`. -/
@[simp, grind =]
theorem hyperbolicTwoPointKernel_neg (t : ℝ) :
    hyperbolicTwoPointKernel (-t) = -hyperbolicTwoPointKernel t := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [hyperbolicTwoPointKernel_apply_of_ne_zero (neg_ne_zero.mpr ht),
      hyperbolicTwoPointKernel_apply_of_ne_zero ht, sinh_neg, cosh_neg]
    ring

/-- `Real.hyperbolicTwoPointKernel` is an odd function on `ℝ`. -/
theorem odd_hyperbolicTwoPointKernel : Function.Odd hyperbolicTwoPointKernel :=
  hyperbolicTwoPointKernel_neg

/-! ### Positivity on the positive half-line -/

private noncomputable def hyperbolicTwoPointNum (t : ℝ) : ℝ :=
  (sinh t ^ 2 + t ^ 2) * cosh t - 2 * t * sinh t

private lemma hasDerivAt_hyperbolicTwoPointNum (t : ℝ) :
    HasDerivAt hyperbolicTwoPointNum (sinh t * (3 * sinh t ^ 2 + t ^ 2)) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ (sinh u ^ 2 + u ^ 2) * cosh u - 2 * u * sinh u)
      (((2 * sinh t ^ 1 * cosh t + 2 * t ^ 1) * cosh t +
        (sinh t ^ 2 + t ^ 2) * sinh t) -
        (2 * sinh t + 2 * t * cosh t)) t := by
    convert ((((hasDerivAt_sinh t).pow 2).add ((hasDerivAt_id' t).pow 2)).mul
      (hasDerivAt_cosh t)).sub
      (((hasDerivAt_id' t).const_mul 2).mul (hasDerivAt_sinh t)) using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  refine hd.congr_deriv ?_
  have hsq : cosh t ^ 2 = sinh t ^ 2 + 1 := by linarith [cosh_sq_sub_sinh_sq t]
  calc
    ((2 * sinh t ^ 1 * cosh t + 2 * t ^ 1) * cosh t + (sinh t ^ 2 + t ^ 2) * sinh t) -
        (2 * sinh t + 2 * t * cosh t)
      = 2 * sinh t * cosh t ^ 2 + sinh t ^ 3 + t ^ 2 * sinh t - 2 * sinh t := by ring
    _ = 2 * sinh t * (sinh t ^ 2 + 1) + sinh t ^ 3 + t ^ 2 * sinh t - 2 * sinh t := by rw [hsq]
    _ = sinh t * (3 * sinh t ^ 2 + t ^ 2) := by ring

private lemma hyperbolicTwoPointNum_pos {t : ℝ} (ht : 0 < t) :
    0 < hyperbolicTwoPointNum t := by
  have hcont : Continuous hyperbolicTwoPointNum := by
    change Continuous (fun t : ℝ ↦
      (Real.sinh t ^ 2 + t ^ 2) * Real.cosh t - 2 * t * Real.sinh t)
    fun_prop
  have hmono : StrictMonoOn hyperbolicTwoPointNum (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hasDerivAt_hyperbolicTwoPointNum x).deriv]
    exact mul_pos (sinh_pos_iff.mpr hx) (add_pos (mul_pos (by norm_num)
      (pow_pos (sinh_pos_iff.mpr hx) 2)) (pow_pos hx 2))
  have h0 : hyperbolicTwoPointNum 0 = 0 := by simp [hyperbolicTwoPointNum]
  rw [← h0]
  exact hmono (Set.mem_Ici.mpr le_rfl) ht.le ht

/-- `Real.hyperbolicTwoPointKernel t` is strictly positive for `t > 0`. -/
theorem hyperbolicTwoPointKernel_pos {t : ℝ} (ht : 0 < t) : 0 < hyperbolicTwoPointKernel t := by
  rw [hyperbolicTwoPointKernel_apply_of_ne_zero ht.ne']
  exact div_pos (hyperbolicTwoPointNum_pos ht) (pow_pos (sinh_pos_iff.mpr ht) 3)

/-- `Real.hyperbolicTwoPointKernel t` is nonnegative for `t ≥ 0`. -/
theorem hyperbolicTwoPointKernel_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hyperbolicTwoPointKernel t := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · exact (hyperbolicTwoPointKernel_pos hpos).le

/-- Concrete positivity witness at `t = 1`. -/
theorem hyperbolicTwoPointKernel_one_pos : 0 < hyperbolicTwoPointKernel 1 :=
  hyperbolicTwoPointKernel_pos one_pos

/-- Concrete negativity witness at `t = -1`. -/
theorem hyperbolicTwoPointKernel_neg_one_neg : hyperbolicTwoPointKernel (-1) < 0 := by
  rw [hyperbolicTwoPointKernel_neg]
  exact neg_neg_of_pos hyperbolicTwoPointKernel_one_pos

/-! ### Taylor expansion at the origin -/

private noncomputable def sinhPoly9 (t : ℝ) : ℝ :=
  t + t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 5040 + t ^ 9 / 362880

private noncomputable def coshPoly8 (t : ℝ) : ℝ :=
  1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 720 + t ^ 8 / 40320

private lemma taylorWithinEval_sinh_nine (t : ℝ) :
    taylorWithinEval sinh 9 univ 0 t = sinhPoly9 t := by
  rw [taylor_within_apply]
  simp only [iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
  repeat rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero, zero_add]
  have h0 : iteratedDeriv 0 sinh 0 = 0 := by simp
  have h1 : iteratedDeriv 1 sinh 0 = 1 := by simp
  have h2 : iteratedDeriv 2 sinh 0 = 0 := by simp
  have h3 : iteratedDeriv 3 sinh 0 = 1 := by simp
  have h4 : iteratedDeriv 4 sinh 0 = 0 := by simp
  have h5 : iteratedDeriv 5 sinh 0 = 1 := by simp
  have h6 : iteratedDeriv 6 sinh 0 = 0 := by simp
  have h7 : iteratedDeriv 7 sinh 0 = 1 := by simp
  have h8 : iteratedDeriv 8 sinh 0 = 0 := by simp
  have h9 : iteratedDeriv 9 sinh 0 = 1 := by simp
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num [sinhPoly9, Nat.factorial]
  ring

private lemma taylorWithinEval_cosh_eight (t : ℝ) :
    taylorWithinEval cosh 8 univ 0 t = coshPoly8 t := by
  rw [taylor_within_apply]
  simp only [iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
  repeat rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero, zero_add]
  have h0 : iteratedDeriv 0 cosh 0 = 1 := by simp
  have h1 : iteratedDeriv 1 cosh 0 = 0 := by simp
  have h2 : iteratedDeriv 2 cosh 0 = 1 := by simp
  have h3 : iteratedDeriv 3 cosh 0 = 0 := by simp
  have h4 : iteratedDeriv 4 cosh 0 = 1 := by simp
  have h5 : iteratedDeriv 5 cosh 0 = 0 := by simp
  have h6 : iteratedDeriv 6 cosh 0 = 1 := by simp
  have h7 : iteratedDeriv 7 cosh 0 = 0 := by simp
  have h8 : iteratedDeriv 8 cosh 0 = 1 := by simp
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  norm_num [coshPoly8, Nat.factorial]
  ring

private lemma isBigO_pow_le_nhds_zero {m n : ℕ} (hmn : m ≤ n) :
    (fun t : ℝ ↦ t ^ n) =O[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  simp only [norm_pow, Real.norm_eq_abs, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg t) ht.le hmn

private lemma isBigO_continuousAt_one {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    f =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (‖f 0‖ + 1) ?_
  filter_upwards [hf.norm.tendsto.eventually (gt_mem_nhds (lt_add_one ‖f 0‖))] with t ht
  simpa using ht.le

private lemma isBigO_sinh_id_nhds_zero : sinh =O[𝓝 0] (fun t : ℝ ↦ t) := by
  have h1 : (fun t : ℝ ↦ sinh t - t) =o[𝓝 0] (fun t : ℝ ↦ t) := by
    simpa using (hasDerivAt_sinh 0).isLittleO
  simpa using h1.isBigO.add (isBigO_refl (fun t : ℝ ↦ t) (𝓝 0))

private lemma isBigO_num_sub_taylor_nhds_zero :
    (fun t : ℝ ↦ hyperbolicTwoPointNum t -
        (t - (2 / 9 : ℝ) * t ^ 3 + (2 / 45 : ℝ) * t ^ 5) * sinh t ^ 3) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 10) := by
  let T : ℝ → ℝ := fun t ↦ t - (2 / 9 : ℝ) * t ^ 3 + (2 / 45 : ℝ) * t ^ 5
  have hs_o : (fun t ↦ sinh t - sinhPoly9 t) =o[𝓝 0] (fun t ↦ t ^ 9) := by
    have ht := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := 9) contDiff_sinh
    simp_rw [taylorWithinEval_sinh_nine, sub_zero] at ht
    exact ht
  have hc_o : (fun t ↦ cosh t - coshPoly8 t) =o[𝓝 0] (fun t ↦ t ^ 8) := by
    have ht := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := 8) contDiff_cosh
    simp_rw [taylorWithinEval_cosh_eight, sub_zero] at ht
    exact ht
  have hsp : (fun t ↦ sinhPoly9 t) =O[𝓝 0] (fun t : ℝ ↦ t) := by
    have hmul : (fun t : ℝ ↦
        t * (1 + t ^ 2 / 6 + t ^ 4 / 120 + t ^ 6 / 5040 + t ^ 8 / 362880)) =O[𝓝 0]
        (fun t : ℝ ↦ t * 1) :=
      (isBigO_refl _ _).mul (isBigO_continuousAt_one (by fun_prop))
    refine (hmul.congr_left fun t ↦ ?_).trans (by simp [isBigO_refl])
    dsimp [sinhPoly9]
    ring
  have hsq_diff : (fun t ↦ sinh t ^ 2 - sinhPoly9 t ^ 2) =O[𝓝 0] (fun t ↦ t ^ 10) := by
    have h1 : (fun t ↦ (sinh t + sinhPoly9 t) * (sinh t - sinhPoly9 t)) =o[𝓝 0]
        (fun t ↦ t * t ^ 9) := (isBigO_sinh_id_nhds_zero.add hsp).mul_isLittleO hs_o
    convert h1.isBigO using 1 <;> ext t <;> ring
  have hcube_diff : (fun t ↦ sinh t ^ 3 - sinhPoly9 t ^ 3) =O[𝓝 0] (fun t ↦ t ^ 10) := by
    have h2 : (fun t ↦ sinh t ^ 2 + sinh t * sinhPoly9 t + sinhPoly9 t ^ 2) =O[𝓝 0]
        (fun t ↦ t ^ 2) := by
      have ha : (fun t ↦ sinh t ^ 2) =O[𝓝 0] (fun t ↦ t ^ 2) := by
        simpa [pow_two] using isBigO_sinh_id_nhds_zero.mul isBigO_sinh_id_nhds_zero
      have hb : (fun t ↦ sinh t * sinhPoly9 t) =O[𝓝 0] (fun t ↦ t ^ 2) := by
        simpa [pow_two] using isBigO_sinh_id_nhds_zero.mul hsp
      have hc : (fun t ↦ sinhPoly9 t ^ 2) =O[𝓝 0] (fun t ↦ t ^ 2) := by
        simpa [pow_two] using hsp.mul hsp
      exact (ha.add hb).add hc
    have h3 : (fun t ↦ (sinh t ^ 2 + sinh t * sinhPoly9 t + sinhPoly9 t ^ 2) *
        (sinh t - sinhPoly9 t)) =o[𝓝 0] (fun t ↦ t ^ 2 * t ^ 9) := h2.mul_isLittleO hs_o
    have h4 : (fun t ↦ sinh t ^ 3 - sinhPoly9 t ^ 3) =O[𝓝 0] (fun t ↦ t ^ 11) := by
      convert h3.isBigO using 1 <;> ext t <;> ring
    exact h4.trans (isBigO_pow_le_nhds_zero (by norm_num : 10 ≤ 11))
  have hT_O : T =O[𝓝 0] (fun t : ℝ ↦ t) := by
    have hmul : (fun t : ℝ ↦ t * (1 - (2 / 9 : ℝ) * t ^ 2 + (2 / 45 : ℝ) * t ^ 4)) =O[𝓝 0]
        (fun t : ℝ ↦ t * 1) :=
      (isBigO_refl _ _).mul (isBigO_continuousAt_one (by fun_prop))
    refine (hmul.congr_left fun t ↦ ?_).trans (by simp [isBigO_refl])
    dsimp [T]
    ring
  have h1 : (fun t ↦ (sinh t ^ 2 - sinhPoly9 t ^ 2) * cosh t) =O[𝓝 0] (fun t ↦ t ^ 10) := by
    simpa using hsq_diff.mul (isBigO_continuousAt_one continuous_cosh.continuousAt)
  have h2 : (fun t ↦ (sinhPoly9 t ^ 2 + t ^ 2) * (cosh t - coshPoly8 t)) =O[𝓝 0]
      (fun t ↦ t ^ 10) := by
    have hsq : (fun t ↦ sinhPoly9 t ^ 2) =O[𝓝 0] (fun t ↦ t ^ 2) := by
      simpa [pow_two] using hsp.mul hsp
    have hbase : (fun t ↦ sinhPoly9 t ^ 2 + t ^ 2) =O[𝓝 0] (fun t ↦ t ^ 2) :=
      hsq.add (isBigO_refl _ _)
    have hprod := (hbase.mul_isLittleO hc_o).isBigO
    convert hprod using 1; ext t; ring
  have h3 : (fun t ↦ 2 * t * (sinh t - sinhPoly9 t)) =O[𝓝 0] (fun t ↦ t ^ 10) := by
    have hbase : (fun t : ℝ ↦ 2 * t) =O[𝓝 0] (fun t ↦ t) :=
      (isBigO_refl (fun t : ℝ ↦ t) (𝓝 0)).const_mul_left 2
    have hprod := (hbase.mul_isLittleO hs_o).isBigO
    convert hprod using 1; ext t; ring
  have h4 : (fun t ↦ T t * (sinh t ^ 3 - sinhPoly9 t ^ 3)) =O[𝓝 0] (fun t ↦ t ^ 10) := by
    have hprod : (fun t ↦ T t * (sinh t ^ 3 - sinhPoly9 t ^ 3)) =O[𝓝 0]
        (fun t ↦ t ^ 11) := by
      convert hT_O.mul hcube_diff using 1
      ext t
      ring
    exact hprod.trans (isBigO_pow_le_nhds_zero (by norm_num : 10 ≤ 11))
  have hpoly : (fun t ↦ (sinhPoly9 t ^ 2 + t ^ 2) * coshPoly8 t - 2 * t * sinhPoly9 t -
      T t * sinhPoly9 t ^ 3) =O[𝓝 0] (fun t ↦ t ^ 10) := by
    let R : ℝ → ℝ := fun t ↦
      -(4 / 525) - (14339 / 5443200) * t ^ 2 - (61937 / 152409600) * t ^ 4 -
        (56887 / 1524096000) * t ^ 6 - (1521799 / 658409472000) * t ^ 8 -
        (679799 / 6584094720000) * t ^ 10 - (271837 / 79009136640000) * t ^ 12 -
        (95563 / 1106127912960000) * t ^ 14 - (43027 / 26547069911040000) * t ^ 16 -
        (5237 / 238923629199360000) * t ^ 18 - (211 / 1075156331397120000) * t ^ 20 -
        (1 / 1075156331397120000) * t ^ 22
    have hR : (fun t ↦ t ^ 10 * R t) =O[𝓝 0] (fun t ↦ t ^ 10) := by
      simpa using (isBigO_refl (fun t : ℝ ↦ t ^ 10) (𝓝 0)).mul
        (isBigO_continuousAt_one (by dsimp [R]; fun_prop))
    refine hR.congr_left fun t ↦ ?_
    dsimp [sinhPoly9, coshPoly8, T, R]
    ring
  have hsum := (((h1.add h2).sub h3).sub h4).add hpoly
  refine hsum.congr_left fun t ↦ ?_
  dsimp [hyperbolicTwoPointNum, T]
  ring

/-- Fifth-order Taylor expansion of `Real.hyperbolicTwoPointKernel` around `0`:
`H(t) = t - (2 / 9) * t ^ 3 + (2 / 45) * t ^ 5 + O(t ^ 7)` as `t → 0`. -/
theorem isBigO_hyperbolicTwoPointKernel_sub_taylor :
    (fun t : ℝ ↦ hyperbolicTwoPointKernel t -
        (t - (2 / 9 : ℝ) * t ^ 3 + (2 / 45 : ℝ) * t ^ 5)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 7) := by
  obtain ⟨C₀, hC₀⟩ := isBigO_num_sub_taylor_nhds_zero.bound
  let C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ᶠ t : ℝ in 𝓝 0,
      ‖hyperbolicTwoPointNum t -
          (t - (2 / 9 : ℝ) * t ^ 3 + (2 / 45 : ℝ) * t ^ 5) * sinh t ^ 3‖ ≤
        C * ‖t ^ 10‖ := by
    filter_upwards [hC₀] with t ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg _))
  have hlin : (fun t : ℝ ↦ sinh t - t) =o[𝓝 0] (fun t : ℝ ↦ t) := by
    simpa using (hasDerivAt_sinh 0).isLittleO
  have hsinh_lb : ∀ᶠ t : ℝ in 𝓝 0, (1 / 2 : ℝ) * |t| ≤ |sinh t| := by
    filter_upwards [hlin.bound (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    simp only [Real.norm_eq_abs] at ht
    linarith [abs_sub_abs_le_abs_sub t (sinh t), abs_sub_comm (sinh t) t]
  refine IsBigO.of_bound (8 * C) ?_
  filter_upwards [hC, hsinh_lb] with t htC hts
  simp only [Real.norm_eq_abs] at htC ⊢
  by_cases ht : t = 0
  · subst ht
    simp
  · have hsinh_ne : sinh t ≠ 0 := sinh_ne_zero.mpr ht
    have hpow_le : (|t| / 2) ^ 3 ≤ |sinh t| ^ 3 := by
      gcongr
      linarith
    rw [hyperbolicTwoPointKernel_apply_of_ne_zero ht]
    have hrewrite : ((sinh t ^ 2 + t ^ 2) * cosh t - 2 * t * sinh t) / sinh t ^ 3 -
        (t - (2 / 9 : ℝ) * t ^ 3 + (2 / 45 : ℝ) * t ^ 5) =
        (hyperbolicTwoPointNum t -
          (t - (2 / 9 : ℝ) * t ^ 3 + (2 / 45 : ℝ) * t ^ 5) * sinh t ^ 3) / sinh t ^ 3 := by
      dsimp [hyperbolicTwoPointNum]
      field_simp [hsinh_ne]
    rw [hrewrite, abs_div, abs_pow, div_le_iff₀ (pow_pos (abs_pos.mpr hsinh_ne) 3)]
    calc
      |hyperbolicTwoPointNum t - (t - (2 / 9 : ℝ) * t ^ 3 + (2 / 45 : ℝ) * t ^ 5) * sinh t ^ 3|
        ≤ C * |t ^ 10| := htC
      _ = 8 * C * |t ^ 7| * (|t| / 2) ^ 3 := by
          simp only [abs_pow]
          ring
      _ ≤ 8 * C * |t ^ 7| * |sinh t| ^ 3 := by gcongr

/-- Cubic linear-approximation error bound for `Real.hyperbolicTwoPointKernel` at `0`:
`H(t) - t = O(t ^ 3)` as `t → 0`. -/
theorem isBigO_hyperbolicTwoPointKernel_sub_id :
    (fun t : ℝ ↦ hyperbolicTwoPointKernel t - t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
  have h1 : (fun t : ℝ ↦ hyperbolicTwoPointKernel t -
      (t - (2 / 9 : ℝ) * t ^ 3 + (2 / 45 : ℝ) * t ^ 5)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) :=
    isBigO_hyperbolicTwoPointKernel_sub_taylor.trans (isBigO_pow_le_nhds_zero (by norm_num))
  have h2 : (fun t : ℝ ↦ -(2 / 9 : ℝ) * t ^ 3 + (2 / 45 : ℝ) * t ^ 5) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 3) := by
    have ha : (fun t : ℝ ↦ -(2 / 9 : ℝ) * t ^ 3) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) :=
      (isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0)).const_mul_left (-(2 / 9 : ℝ))
    have hb : (fun t : ℝ ↦ (2 / 45 : ℝ) * t ^ 5) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) :=
      (isBigO_pow_le_nhds_zero (by norm_num : 3 ≤ 5)).const_mul_left (2 / 45 : ℝ)
    exact ha.add hb
  refine (h1.add h2).congr_left fun t ↦ ?_
  ring

/-! ### Continuity, limit at infinity, and boundedness -/

/-- `Real.hyperbolicTwoPointKernel t` tends to `0` as `t → 0`. -/
theorem tendsto_hyperbolicTwoPointKernel_zero :
    Tendsto hyperbolicTwoPointKernel (𝓝 0) (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ hyperbolicTwoPointKernel t - t) (𝓝 0) (𝓝 0) := by
    refine isBigO_hyperbolicTwoPointKernel_sub_id.trans_tendsto ?_
    simpa using (continuous_pow 3 : Continuous fun t : ℝ ↦ t ^ 3).tendsto 0
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0) := continuous_id.continuousAt.tendsto
  simpa using hsub.add hid

/-- `Real.hyperbolicTwoPointKernel` is continuous on all of `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_hyperbolicTwoPointKernel : Continuous hyperbolicTwoPointKernel := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    simpa [ContinuousAt] using tendsto_hyperbolicTwoPointKernel_zero
  · have heq : hyperbolicTwoPointKernel =ᶠ[𝓝 t]
        fun u ↦ ((sinh u ^ 2 + u ^ 2) * cosh u - 2 * u * sinh u) / sinh u ^ 3 := by
      filter_upwards [eventually_ne_nhds ht] with u hu
      exact hyperbolicTwoPointKernel_apply_of_ne_zero hu
    refine ContinuousAt.congr ?_ heq.symm
    have hden : sinh t ^ 3 ≠ 0 := pow_ne_zero 3 (sinh_ne_zero.mpr ht)
    fun_prop (disch := exact hden)

/-- `Real.hyperbolicTwoPointKernel t` tends to `1` as `t → +∞`. -/
theorem tendsto_hyperbolicTwoPointKernel_atTop :
    Tendsto hyperbolicTwoPointKernel atTop (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ exp (-2 * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have ht_exp : Tendsto (fun t : ℝ ↦ t * exp (-2 * t)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).div_const 2
    rw [zero_div] at h
    refine h.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp
    ring_nf
  have ht2_exp : Tendsto (fun t : ℝ ↦ t ^ 2 * exp (-2 * t)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).div_const 4
    rw [zero_div] at h
    refine h.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp
    ring_nf
  have h1 : Tendsto (fun t : ℝ ↦ (1 + exp (-2 * t)) / (1 - exp (-2 * t))) atTop
      (𝓝 ((1 + 0) / (1 - 0))) :=
    (tendsto_const_nhds.add hexp).div (tendsto_const_nhds.sub hexp) (by norm_num)
  have h2 : Tendsto (fun t : ℝ ↦ 4 * (t ^ 2 * exp (-2 * t)) * (1 + exp (-2 * t)) /
      (1 - exp (-2 * t)) ^ 3) atTop (𝓝 (4 * 0 * (1 + 0) / (1 - 0) ^ 3)) :=
    ((tendsto_const_nhds.mul ht2_exp).mul (tendsto_const_nhds.add hexp)).div
      ((tendsto_const_nhds.sub hexp).pow 3) (by norm_num)
  have h3 : Tendsto (fun t : ℝ ↦ 8 * (t * exp (-2 * t)) / (1 - exp (-2 * t)) ^ 2) atTop
      (𝓝 (8 * 0 / (1 - 0) ^ 2)) :=
    (tendsto_const_nhds.mul ht_exp).div ((tendsto_const_nhds.sub hexp).pow 2) (by norm_num)
  have hcomb : Tendsto (fun t : ℝ ↦
      (1 + exp (-2 * t)) / (1 - exp (-2 * t)) +
      4 * (t ^ 2 * exp (-2 * t)) * (1 + exp (-2 * t)) / (1 - exp (-2 * t)) ^ 3 -
      8 * (t * exp (-2 * t)) / (1 - exp (-2 * t)) ^ 2) atTop (𝓝 1) := by
    convert (h1.add h2).sub h3 using 1
    norm_num
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [hyperbolicTwoPointKernel_apply_of_ne_zero ht.ne']
  have hsinh_eq : sinh t = exp t * (1 - exp (-2 * t)) / 2 := by
    rw [sinh_eq]
    have hmul : exp t * exp (-2 * t) = exp (-t) := by
      rw [← exp_add]
      ring_nf
    linarith
  have hcosh_eq : cosh t = exp t * (1 + exp (-2 * t)) / 2 := by
    rw [cosh_eq]
    have hmul : exp t * exp (-2 * t) = exp (-t) := by
      rw [← exp_add]
      ring_nf
    linarith
  have hsub_ne : 1 - exp (-2 * t) ≠ 0 := by
    have hlt : exp (-2 * t) < 1 := exp_lt_one_iff.mpr (by linarith)
    linarith
  have hexp_ne : exp t ≠ 0 := exp_ne_zero t
  have hexp_sq : exp t ^ 2 = (exp (-2 * t))⁻¹ := by
    rw [← exp_neg, neg_mul, neg_neg, sq, ← exp_add, two_mul]
  rw [hsinh_eq, hcosh_eq]
  field_simp [hsub_ne, hexp_ne]
  rw [show -(2 * t) = -2 * t from (neg_mul 2 t).symm, hexp_sq]
  field_simp [exp_ne_zero (-2 * t)]
  ring

/-- `Real.hyperbolicTwoPointKernel` is uniformly bounded above on `[0, ∞)`. -/
theorem exists_le_hyperbolicTwoPointKernel_nonneg :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → hyperbolicTwoPointKernel t ≤ C := by
  have htop : ∀ᶠ t : ℝ in atTop, hyperbolicTwoPointKernel t < 2 :=
    tendsto_hyperbolicTwoPointKernel_atTop.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨R, hR⟩ := eventually_atTop.mp htop
  let R' := max R 0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_hyperbolicTwoPointKernel.continuousOn :
      ContinuousOn hyperbolicTwoPointKernel (Icc 0 R'))
  refine ⟨max M 2, fun t ht ↦ ?_⟩
  by_cases htR : t ≤ R'
  · exact ((le_abs_self _).trans (hM t ⟨ht, htR⟩)).trans (le_max_left M 2)
  · have hRt : R ≤ t := (le_max_left R 0).trans (le_of_not_ge htR)
    exact (hR t hRt).le.trans (le_max_right M 2)

/-! ### Planar polar integrals and small-radius scaling limits -/

private lemma closedBall_zero_sdiff_ball_zero (r₁ r₂ : ℝ) :
    Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁ =
      {z : ℂ | r₁ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r₂} := by
  ext z
  simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, sub_zero, not_lt,
    mem_ofPred_eq]
  exact and_comm

/-- Exact planar polar integral of `‖z‖ ^ 2 / (2 * π)` on a closed annulus about `0`. -/
theorem integral_annulus_norm_sq_div_two {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂) :
    ∫ z in Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁, (‖z‖ ^ 2 / 2) / π =
      (r₂ ^ 4 - r₁ ^ 4) / 4 := by
  rw [closedBall_zero_sdiff_ball_zero]
  have hf : ContinuousOn (fun z : ℂ ↦ (‖z‖ ^ 2 / 2) / π)
      {z : ℂ | r₁ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r₂} := by fun_prop
  rw [TauCeti.integral_annulus_eq_integral_circleMap hr₁ hrr hf]
  have hinner : ∀ s ∈ uIcc r₁ r₂,
      (∫ θ in -π..π, (‖circleMap 0 s θ‖ ^ 2 / 2) / π) = s ^ 2 := by
    intro s _
    have hconst : (fun θ : ℝ ↦ (‖circleMap 0 s θ‖ ^ 2 / 2) / π) =
        fun _ ↦ (s ^ 2 / 2) / π := by
      ext θ
      simp
    rw [hconst, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul]
    field_simp [pi_ne_zero]
  rw [intervalIntegral.integral_congr fun s hs ↦ by rw [hinner s hs]]
  have hcub : (fun s : ℝ ↦ s • s ^ 2) = fun s ↦ s ^ 3 := by
    ext s
    rw [smul_eq_mul]
    ring
  rw [hcub, integral_pow]
  norm_num

/-- Exact planar polar integral of `‖z‖ ^ 2 / (2 * π)` on the closed disc `closedBall 0 r`. -/
theorem integral_closedBall_norm_sq_div_two {r : ℝ} (hr : 0 ≤ r) :
    ∫ z in Metric.closedBall (0 : ℂ) r, (‖z‖ ^ 2 / 2) / π = r ^ 4 / 4 := by
  have hball : Metric.ball (0 : ℂ) 0 = ∅ := Metric.ball_zero
  have h := integral_annulus_norm_sq_div_two le_rfl hr
  simpa [hball] using h

private lemma tendsto_mul_integral_set_hyperbolicTwoPointKernel
    {a : ℝ} {r₂ : ℕ → ℝ} {S : ℕ → Set ℂ}
    (hr₂_nonneg : ∀ᶠ n in atTop, 0 ≤ r₂ n)
    (hr₂_tend : Tendsto r₂ atTop (𝓝 0))
    (hr₂_scale : Tendsto (fun n : ℕ ↦ (n : ℝ) * r₂ n ^ 4) atTop (𝓝 (a ^ 4)))
    (hS_sub : ∀ᶠ n in atTop, S n ⊆ Metric.closedBall (0 : ℂ) (r₂ n))
    {L : ℝ}
    (hmain : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ z in S n, (‖z‖ ^ 2 / 2) / π) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
        ∫ z in S n, hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) / π) atTop (𝓝 L) := by
  obtain ⟨C₀, hC₀⟩ := isBigO_hyperbolicTwoPointKernel_sub_id.bound
  let C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ᶠ t : ℝ in 𝓝 0, ‖hyperbolicTwoPointKernel t - t‖ ≤ C * ‖t ^ 3‖ := by
    filter_upwards [hC₀] with t ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg _))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp hC
  have herr_bnd : ∀ᶠ n : ℕ in atTop,
      ‖(n : ℝ) * (∫ z in S n, hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) / π) -
          (n : ℝ) * (∫ z in S n, (‖z‖ ^ 2 / 2) / π)‖ ≤
        (C / 8) * ((n : ℝ) * r₂ n ^ 4) * r₂ n ^ 4 := by
    have hsmall : ∀ᶠ n in atTop, r₂ n ^ 2 / 2 < δ := by
      have hsq : Tendsto (fun n : ℕ ↦ r₂ n ^ 2 / 2) atTop (𝓝 (0 ^ 2 / 2)) :=
        (hr₂_tend.pow 2).div_const 2
      rw [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num] at hsq
      exact hsq.eventually (gt_mem_nhds hδ_pos)
    filter_upwards [hr₂_nonneg, hsmall, hS_sub] with n hr2n _ hSsub
    have hcomp_B : IsCompact (Metric.closedBall (0 : ℂ) (r₂ n)) := isCompact_closedBall 0 (r₂ n)
    have hint1 : IntegrableOn (fun z : ℂ ↦ hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) / π) (S n) :=
      ((continuous_hyperbolicTwoPointKernel.comp
        ((continuous_norm.pow 2).div_const 2)).div_const π).continuousOn.integrableOn_compact
        hcomp_B |>.mono_set hSsub
    have hint2 : IntegrableOn (fun z : ℂ ↦ (‖z‖ ^ 2 / 2) / π) (S n) :=
      (((continuous_norm.pow 2).div_const 2).div_const π).continuousOn.integrableOn_compact
        hcomp_B |>.mono_set hSsub
    have hdiff_int :
        (∫ z in S n, hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) / π) -
          (∫ z in S n, (‖z‖ ^ 2 / 2) / π) =
          ∫ z in S n, (hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) / π - (‖z‖ ^ 2 / 2) / π) :=
      (integral_sub hint1 hint2).symm
    have hconst_bound : ∀ z ∈ S n,
        ‖hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) / π - (‖z‖ ^ 2 / 2) / π‖ ≤
          (C / (8 * π)) * r₂ n ^ 6 := by
      intro z hz
      have hzB : ‖z‖ ≤ r₂ n := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hSsub hz
      have ht_ball : ‖z‖ ^ 2 / 2 ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        have hsq_le : ‖z‖ ^ 2 ≤ r₂ n ^ 2 := by gcongr
        linarith
      have hpt := hδ (‖z‖ ^ 2 / 2) ht_ball
      simp only [Real.norm_eq_abs] at hpt ⊢
      have hdiff_eq :
          hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) / π - (‖z‖ ^ 2 / 2) / π =
            (hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) - ‖z‖ ^ 2 / 2) / π := by ring
      rw [hdiff_eq, abs_div, abs_of_pos pi_pos]
      calc
        |hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) - ‖z‖ ^ 2 / 2| / π
          ≤ (C * |(‖z‖ ^ 2 / 2) ^ 3|) / π := by gcongr
        _ = (C / (8 * π)) * ‖z‖ ^ 6 := by
            rw [abs_of_nonneg (by positivity)]
            ring
        _ ≤ (C / (8 * π)) * r₂ n ^ 6 := by gcongr
    have hnorm_int :
        ‖∫ z in S n, (hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) / π - (‖z‖ ^ 2 / 2) / π)‖ ≤
          (C / (8 * π)) * r₂ n ^ 6 * (volume (S n)).toReal := by
      have hfin : volume (S n) < ⊤ :=
        (measure_mono hSsub).trans_lt measure_closedBall_lt_top
      simpa [measureReal_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
        norm_setIntegral_le_of_norm_le_const hfin hconst_bound
    have hvol_le : (volume (S n)).toReal ≤ π * r₂ n ^ 2 := by
      have h1 : volume (S n) ≤ volume (Metric.closedBall (0 : ℂ) (r₂ n)) := measure_mono hSsub
      have h2 : (volume (Metric.closedBall (0 : ℂ) (r₂ n))).toReal = π * r₂ n ^ 2 := by
        simp [Complex.volume_closedBall, hr2n, mul_comm]
      rw [← h2]
      exact ENNReal.toReal_mono measure_closedBall_lt_top.ne h1
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n), hdiff_int]
    calc
      (n : ℝ) *
          ‖∫ z in S n, (hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) / π - (‖z‖ ^ 2 / 2) / π)‖
        ≤ (n : ℝ) * ((C / (8 * π)) * r₂ n ^ 6 * (volume (S n)).toReal) := by gcongr
      _ ≤ (n : ℝ) * ((C / (8 * π)) * r₂ n ^ 6 * (π * r₂ n ^ 2)) := by gcongr
      _ = (C / 8) * ((n : ℝ) * r₂ n ^ 4) * r₂ n ^ 4 := by
          field_simp [pi_ne_zero]
  have herr_tend : Tendsto (fun n : ℕ ↦
      (C / 8) * ((n : ℝ) * r₂ n ^ 4) * r₂ n ^ 4) atTop (𝓝 0) := by
    have hlim := ((tendsto_const_nhds (x := C / 8)).mul hr₂_scale).mul (hr₂_tend.pow 4)
    simpa using hlim
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (∫ z in S n, hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) / π) -
        (n : ℝ) * (∫ z in S n, (‖z‖ ^ 2 / 2) / π)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) herr_bnd herr_tend)
  simpa using hdiff_zero.add hmain

/-- Small-radius scaling limit of the hyperbolic two-point kernel over centered closed discs in `ℂ`:
if `r n → 0` with `0 ≤ r n` eventually and `n * (r n) ^ 4 → a ^ 4`, then
`n * ∫ z in closedBall 0 (r n), H(‖z‖^2 / 2) / π → a ^ 4 / 4`. -/
theorem tendsto_mul_integral_closedBall_hyperbolicTwoPointKernel
    {a : ℝ} {r : ℕ → ℝ}
    (hr_nonneg : ∀ᶠ n in atTop, 0 ≤ r n)
    (hr_tend : Tendsto r atTop (𝓝 0))
    (hr_scale : Tendsto (fun n : ℕ ↦ (n : ℝ) * r n ^ 4) atTop (𝓝 (a ^ 4))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
        ∫ z in Metric.closedBall (0 : ℂ) (r n), hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) / π)
      atTop (𝓝 (a ^ 4 / 4)) := by
  refine tendsto_mul_integral_set_hyperbolicTwoPointKernel
    hr_nonneg hr_tend hr_scale
    (Eventually.of_forall fun _ ↦ Subset.rfl) ?_
  have hmain : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n ^ 4 / 4)) atTop (𝓝 (a ^ 4 / 4)) := by
    have heq : (fun n : ℕ ↦ (n : ℝ) * (r n ^ 4 / 4)) =
        fun n : ℕ ↦ ((n : ℝ) * r n ^ 4) / 4 := by ext n; ring
    rw [heq]
    exact hr_scale.div_const 4
  refine hmain.congr' ?_
  filter_upwards [hr_nonneg] with n hrn
  rw [integral_closedBall_norm_sq_div_two hrn]

/-- Small-radius scaling limit of the hyperbolic two-point kernel over centered annular shells
`closedBall 0 (r₂ n) \ ball 0 (r₁ n)` in `ℂ`: if `0 ≤ r₁ n ≤ r₂ n` eventually, `r₂ n → 0`,
`n * (r₁ n) ^ 4 → b ^ 4`, and `n * (r₂ n) ^ 4 → a ^ 4`, then
`n * ∫ z in closedBall 0 (r₂ n) \ ball 0 (r₁ n), H(‖z‖^2 / 2) / π → (a ^ 4 - b ^ 4) / 4`. -/
theorem tendsto_mul_integral_annulus_hyperbolicTwoPointKernel
    {a b : ℝ} {r₁ r₂ : ℕ → ℝ}
    (hr₁_nonneg : ∀ᶠ n in atTop, 0 ≤ r₁ n)
    (hrr : ∀ᶠ n in atTop, r₁ n ≤ r₂ n)
    (hr₂_tend : Tendsto r₂ atTop (𝓝 0))
    (hr₁_scale : Tendsto (fun n : ℕ ↦ (n : ℝ) * r₁ n ^ 4) atTop (𝓝 (b ^ 4)))
    (hr₂_scale : Tendsto (fun n : ℕ ↦ (n : ℝ) * r₂ n ^ 4) atTop (𝓝 (a ^ 4))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
        ∫ z in Metric.closedBall (0 : ℂ) (r₂ n) \ Metric.ball (0 : ℂ) (r₁ n),
          hyperbolicTwoPointKernel (‖z‖ ^ 2 / 2) / π)
      atTop (𝓝 ((a ^ 4 - b ^ 4) / 4)) := by
  have hr₂_nonneg : ∀ᶠ n in atTop, 0 ≤ r₂ n := by
    filter_upwards [hr₁_nonneg, hrr] with n h1 h12
    exact h1.trans h12
  refine tendsto_mul_integral_set_hyperbolicTwoPointKernel
    hr₂_nonneg hr₂_tend hr₂_scale
    (Eventually.of_forall fun _ ↦ sdiff_subset) ?_
  have hmain : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((r₂ n ^ 4 - r₁ n ^ 4) / 4))
      atTop (𝓝 ((a ^ 4 - b ^ 4) / 4)) := by
    have heq : (fun n : ℕ ↦ (n : ℝ) * ((r₂ n ^ 4 - r₁ n ^ 4) / 4)) =
        fun n : ℕ ↦ ((n : ℝ) * r₂ n ^ 4 - (n : ℝ) * r₁ n ^ 4) / 4 := by ext n; ring
    rw [heq]
    exact (hr₂_scale.sub hr₁_scale).div_const 4
  refine hmain.congr' ?_
  filter_upwards [hr₁_nonneg, hrr] with n h1 h12
  rw [integral_annulus_norm_sq_div_two h1 h12]

end Real
