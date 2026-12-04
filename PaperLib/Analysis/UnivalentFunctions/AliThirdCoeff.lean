module

public import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz
public import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax

import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

/-!
# Ali's Sharp Third-Order Carathéodory Coefficient Inequality

This module proves R. M. Ali's (2003) sharp third-order coefficient inequality for the normalized
Carathéodory class $\mathcal{P}$ on `Metric.ball (0 : ℂ) 1`:
$$\|c_3 - 2 B c_1 c_2 + D c_1^3\| \le 2 \qquad (0 \le B \le 1,\; B(2 B - 1) \le D \le B),$$
where $c_n = p^{(n)}(0) / n!$ (`Complex.taylorCoeffZero p n`).

The proof reduces general `(B, D)` by convexity in `D` to the upper boundary `D = B` (treated via
the reciprocal normalized Carathéodory function `z ↦ (p z)⁻¹`) and the lower parabola
`D = B * (2 * B - 1)` (treated via rotational normalization of `c₁`, the third-order
Carathéodory–Schur parameterization, and the Choi–Kim–Sugawa quadratic disc maximum theorem).

## Main declarations

- `Complex.IsNormalizedCaratheodory.norm_thirdCoeff_sub_le`: Ali's sharp third-order inequality
  `‖c₃ - 2 B c₁ c₂ + D c₁³‖ ≤ 2` for `0 ≤ B ≤ 1` and `B * (2 * B - 1) ≤ D ≤ B`.
- `Complex.norm_thirdCoeff_sub_cayleyCaratheodoryKernel`: equality `2` at `cayleyCaratheodoryKernel`
  when `D = B` for every `B : ℝ`.
- `Complex.norm_thirdCoeff_sub_caratheodoryExtremalOne_at_lower`: exact norm evaluation
  `2 * |2 * (2 * B - 1) ^ 2 - 1|` at `caratheodoryExtremalOne 1` for `D = B * (2 * B - 1)`.
- `Complex.norm_thirdCoeff_sub_cayleyKernel_cube`,
  `Complex.exists_isNormalizedCaratheodory_thirdCoeff_sub_eq_two`: universal attainment of `2` for
  all `B D : ℝ` via `z ↦ (1 + z ^ 3) / (1 - z ^ 3)`.
- `Complex.not_norm_thirdCoeff_sub_le_at_cayleyCaratheodoryKernel_of_lt`,
  `Complex.exists_isNormalizedCaratheodory_lt_norm_thirdCoeff_sub_of_lt_zero`,
  `Complex.exists_isNormalizedCaratheodory_lt_norm_thirdCoeff_sub_of_one_lt`: sharpness
  counterexamples outside `D ≤ B`, `0 ≤ B`, and `B ≤ 1`.
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Taylor coefficient helpers and the upper boundary `D = B` -/

section UpperBoundary

private lemma taylorCoeffZero_two (f : ℂ → ℂ) :
    taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]
  norm_num [Nat.factorial]

private lemma taylorCoeffZero_three (f : ℂ → ℂ) :
    taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  rw [taylorCoeffZero_def]
  norm_num [Nat.factorial]

private lemma hasDerivAt_iteratedDeriv_two_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f z) z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hf.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_three_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f z) z := by
  have hfn : iteratedDeriv 2 f = deriv (deriv f) := by
    ext w
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hfn, iteratedDeriv_succ, hfn]
  exact (((hf.deriv hU).deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt

private lemma taylorCoeffZero_inv_three {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    taylorCoeffZero (fun z ↦ (p z)⁻¹) 3 =
      -(taylorCoeffZero p 3 - 2 * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        taylorCoeffZero p 1 ^ 3) := by
  let q : ℂ → ℂ := fun z ↦ (p z)⁻¹
  have hq : IsNormalizedCaratheodory q := hp.inv
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hq).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hq0 : q 0 = 1 := (isNormalizedCaratheodory_iff.mp hq).2
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hprod_ev : (fun z ↦ p z * q z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    exact mul_inv_cancel₀ (hp.ne_zero hz)
  have hd1_ev : (fun z ↦ deriv p z * q z + p z * deriv q z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hprod_ev.eventuallyEq_nhds] with z hz heq
    have hpd : HasDerivAt p (deriv p z) z :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hqd : HasDerivAt q (deriv q z) z :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hpd.fun_mul hqd).deriv.symm.trans (heq.deriv_eq.trans (deriv_const z 1))
  have hd2_ev :
      (fun z ↦ iteratedDeriv 2 p z * q z + 2 * deriv p z * deriv q z +
        p z * iteratedDeriv 2 q z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hd1_ev.eventuallyEq_nhds] with z hz heq
    have hp1 : HasDerivAt p (deriv p z) z :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hp2 : HasDerivAt (deriv p) (iteratedDeriv 2 p z) z :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hp_diff hz
    have hq1 : HasDerivAt q (deriv q z) z :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hq2 : HasDerivAt (deriv q) (iteratedDeriv 2 q z) z :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hq_diff hz
    have hL := (hp2.fun_mul hq1).fun_add (hp1.fun_mul hq2)
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans (deriv_const z 0))
    linear_combination hEq
  have hd1_0 : deriv q 0 = -deriv p 0 := by
    have h0 := hd1_ev.self_of_nhds
    simp only [hp0, hq0, mul_one, one_mul] at h0
    linear_combination h0
  have hd2_0 : iteratedDeriv 2 q 0 = 2 * (deriv p 0) ^ 2 - iteratedDeriv 2 p 0 := by
    have h0 := hd2_ev.self_of_nhds
    simp only [hp0, hq0, mul_one, one_mul, hd1_0] at h0
    linear_combination h0
  have hp1_0 : HasDerivAt p (deriv p 0) 0 :=
    (hp_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hp2_0 : HasDerivAt (deriv p) (iteratedDeriv 2 p 0) 0 :=
    hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hp_diff h0_mem
  have hp3_0 : HasDerivAt (iteratedDeriv 2 p) (iteratedDeriv 3 p 0) 0 :=
    hasDerivAt_iteratedDeriv_three_of_differentiableOn isOpen_ball hp_diff h0_mem
  have hq1_0 : HasDerivAt q (deriv q 0) 0 :=
    (hq_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hq2_0 : HasDerivAt (deriv q) (iteratedDeriv 2 q 0) 0 :=
    hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hq_diff h0_mem
  have hq3_0 : HasDerivAt (iteratedDeriv 2 q) (iteratedDeriv 3 q 0) 0 :=
    hasDerivAt_iteratedDeriv_three_of_differentiableOn isOpen_ball hq_diff h0_mem
  have hL0 := ((hp3_0.fun_mul hq1_0).fun_add
    ((hp2_0.const_mul 2).fun_mul hq2_0)).fun_add (hp1_0.fun_mul hq3_0)
  have hEq := hL0.deriv.symm.trans (hd2_ev.deriv_eq.trans (deriv_const (0 : ℂ) 0))
  simp only [hp0, hq0, mul_one, one_mul, hd1_0, hd2_0] at hEq
  rw [taylorCoeffZero_three, taylorCoeffZero_three, taylorCoeffZero_two, taylorCoeffZero_one]
  linear_combination hEq / 6

private lemma norm_thirdCoeff_sub_le_at_upper {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    ‖taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
      (B : ℂ) * taylorCoeffZero p 1 ^ 3‖ ≤ 2 := by
  have hc3 : ‖taylorCoeffZero p 3‖ ≤ 2 := by
    rw [taylorCoeffZero_def]
    exact hp.norm_iteratedDeriv_zero_div_factorial_le (by decide)
  have hinv3 : ‖taylorCoeffZero p 3 - 2 * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
      taylorCoeffZero p 1 ^ 3‖ ≤ 2 := by
    rw [← neg_neg (taylorCoeffZero p 3 - 2 * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
      taylorCoeffZero p 1 ^ 3), norm_neg, ← taylorCoeffZero_inv_three hp, taylorCoeffZero_def]
    exact hp.inv.norm_iteratedDeriv_zero_div_factorial_le (by decide)
  have hsplit : taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
      (B : ℂ) * taylorCoeffZero p 1 ^ 3 =
      ((1 - B : ℝ) : ℂ) * taylorCoeffZero p 3 +
        (B : ℂ) * (taylorCoeffZero p 3 - 2 * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
          taylorCoeffZero p 1 ^ 3) := by
    push_cast
    ring
  rw [hsplit]
  calc
    ‖((1 - B : ℝ) : ℂ) * taylorCoeffZero p 3 +
        (B : ℂ) * (taylorCoeffZero p 3 - 2 * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
          taylorCoeffZero p 1 ^ 3)‖
      ≤ ‖((1 - B : ℝ) : ℂ) * taylorCoeffZero p 3‖ +
          ‖(B : ℂ) * (taylorCoeffZero p 3 - 2 * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
            taylorCoeffZero p 1 ^ 3)‖ := norm_add_le _ _
    _ = (1 - B) * ‖taylorCoeffZero p 3‖ +
          B * ‖taylorCoeffZero p 3 - 2 * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
            taylorCoeffZero p 1 ^ 3‖ := by
        rw [norm_mul, norm_mul, norm_real, norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hB1), Real.norm_of_nonneg hB0]
    _ ≤ (1 - B) * 2 + B * 2 := by gcongr
    _ = 2 := by ring

end UpperBoundary

/-! ### Elementary polynomial inequalities and the lower parabola `D = B * (2 * B - 1)` -/

section LowerParabola

private lemma cubic_ru_nonneg {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu1 : u ≤ 1) :
    0 ≤ 2 * r ^ 3 * u ^ 2 + 2 * r ^ 3 * u - 2 * r * u - r + 1 := by
  by_cases hr3 : 3 * r ^ 2 ≤ 1
  · have h_id : 2 * r ^ 3 * u ^ 2 + 2 * r ^ 3 * u - 2 * r * u - r + 1 =
        (2 * r - 1) ^ 2 * (r + 1) + 2 * (1 - u) * r * (1 - 3 * r ^ 2) +
          2 * (1 - u) ^ 2 * r ^ 3 := by
      ring
    rw [h_id]
    have h1 : 0 ≤ (2 * r - 1) ^ 2 * (r + 1) := by positivity
    have h2 : 0 ≤ 2 * (1 - u) * r * (1 - 3 * r ^ 2) := by
      have hu' : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      have hr3' : 0 ≤ 1 - 3 * r ^ 2 := sub_nonneg.mpr hr3
      positivity
    have h3 : 0 ≤ 2 * (1 - u) ^ 2 * r ^ 3 := by positivity
    linarith
  · push Not at hr3
    have hr_pos : 0 < r := by
      rcases hr0.eq_or_lt with rfl | h
      · linarith
      · exact h
    have hr_half : 1 / 2 < r := by nlinarith
    have hpoly : 1 ≤ r + r ^ 2 + r ^ 3 := by nlinarith
    have h_id : 2 * r * (2 * r ^ 3 * u ^ 2 + 2 * r ^ 3 * u - 2 * r * u - r + 1) =
        (2 * r ^ 2 * u + r ^ 2 - 1) ^ 2 + (1 - r) * (r + r ^ 2 + r ^ 3 - 1) := by
      ring
    have hrhs : 0 ≤ (2 * r ^ 2 * u + r ^ 2 - 1) ^ 2 + (1 - r) * (r + r ^ 2 + r ^ 3 - 1) := by
      have hsq : 0 ≤ (2 * r ^ 2 * u + r ^ 2 - 1) ^ 2 := sq_nonneg _
      have hrem : 0 ≤ (1 - r) * (r + r ^ 2 + r ^ 3 - 1) :=
        mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hpoly)
      linarith
    nlinarith

private lemma pst_poly_pos_of_not_r2 {s v u : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hv0 : 0 ≤ v) (hv_lt : 2 * v < 1) (hu0 : 0 ≤ u) (hu_sq : u ^ 2 = 1 - v)
    (hnotR2_scaled : u * (1 - s) < (2 + u) * (1 - 2 * v) * s) :
    0 < 4 * s ^ 2 * (s + 1) * v ^ 2 - 4 * s * (2 * s + 1) * v + (5 * s - 1) := by
  have hu2 : 1 < 2 * u ^ 2 := by rw [hu_sq]; linarith
  have hu_pos : 0 < u := by nlinarith only [hu0, hu2]
  have h3u : 2 < 3 * u := by nlinarith only [hu0, hu2]
  have h12v_pos : 0 < 1 - 2 * v := by linarith
  have hlt_u : u * (1 - s) < 4 * u * (1 - 2 * v) * s := by
    have h4u : 2 + u < 4 * u := by linarith
    have hpos : 0 < (1 - 2 * v) * s := mul_pos h12v_pos hs0
    have hstep : (2 + u) * ((1 - 2 * v) * s) < (4 * u) * ((1 - 2 * v) * s) :=
      mul_lt_mul_of_pos_right h4u hpos
    linarith
  have hlt_s : 1 - s < 4 * (1 - 2 * v) * s := by
    have hstep : u * (1 - s) < u * (4 * (1 - 2 * v) * s) := by linarith
    exact lt_of_mul_lt_mul_left hstep hu_pos.le
  have h8vs : 8 * v * s < 5 * s - 1 := by linarith
  have h5s1_pos : 0 < 5 * s - 1 := by nlinarith only [hv0, hs0, h8vs]
  let v_m : ℝ := (5 * s - 1) / (8 * s)
  have hvm : v < v_m := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  let P_st : ℝ → ℝ := fun t ↦ 4 * s ^ 2 * (s + 1) * t ^ 2 - 4 * s * (2 * s + 1) * t + (5 * s - 1)
  have hP_diff : P_st v - P_st v_m =
      (v_m - v) * (4 * s * (2 * s + 1) - 4 * s ^ 2 * (s + 1) * (v + v_m)) := by
    dsimp [P_st]
    ring
  have hslope_pos : 0 < 4 * s * (2 * s + 1) - 4 * s ^ 2 * (s + 1) * (v + v_m) := by
    have h8sv : 8 * s ^ 2 * (s + 1) * v_m = s * (s + 1) * (5 * s - 1) := by
      dsimp [v_m]
      field_simp [hs0.ne']
    have hbd : 4 * s ^ 2 * (s + 1) * (v + v_m) < 8 * s ^ 2 * (s + 1) * v_m := by
      have hpos : 0 < 4 * s ^ 2 * (s + 1) := by positivity
      nlinarith only [hpos, hvm]
    have hrem : 0 < 4 * s * (2 * s + 1) - s * (s + 1) * (5 * s - 1) := by
      have hid : 4 * s * (2 * s + 1) - s * (s + 1) * (5 * s - 1) =
          s * (5 * (1 - s ^ 2) + 4 * s) := by ring
      have h1s2 : 0 < 1 - s ^ 2 := by nlinarith only [hs0, hs1]
      rw [hid]
      positivity
    linarith
  have hP_vm : P_st v_m = (5 * s - 1) * (1 - s) * (7 - 5 * s) / 16 := by
    dsimp [P_st, v_m]
    field_simp [hs0.ne']
    ring
  have hP_vm_pos : 0 < P_st v_m := by
    rw [hP_vm]
    have h1s : 0 < 1 - s := by linarith
    have h7s : 0 < 7 - 5 * s := by linarith
    positivity
  have hmul : 0 < (v_m - v) * (4 * s * (2 * s + 1) - 4 * s ^ 2 * (s + 1) * (v + v_m)) :=
    mul_pos (sub_pos.mpr hvm) hslope_pos
  change 0 < P_st v
  linarith

private lemma one_sub_mul_choiKimSugawaR_le_one {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hu2 : 1 < 2 * u ^ 2) :
    let A_c : ℝ := (2 * u ^ 2 - 1) * r ^ 3 / (1 - r ^ 2)
    let B_c : ℝ := 2 * u * r
    let C_c : ℝ := -r
    (1 - r ^ 2) * choiKimSugawaR A_c B_c C_c ≤ 1 := by
  intro A_c B_c C_c
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith only [hr0, hr1]
  have hA_pos : 0 < A_c := by
    have hnum : 0 < (2 * u ^ 2 - 1) * r ^ 3 := by positivity
    exact div_pos hnum h1r2_pos
  have hB_nonneg : 0 ≤ B_c := by positivity
  have hC_neg : C_c < 0 := by linarith
  have hnotR1 : ¬ |C_c| * (|B_c| + 4 * |A_c|) ≤ |A_c * B_c| := by
    rw [abs_of_pos hA_pos, abs_of_nonneg hB_nonneg, abs_neg, abs_of_pos hr0,
      abs_of_nonneg (mul_nonneg hA_pos.le hB_nonneg)]
    have hrA : 0 < r * A_c := mul_pos hr0 hA_pos
    have h4 : 2 * u * r * A_c < 4 * r * A_c := by nlinarith only [hu1, hrA]
    have h2ur2 : 0 ≤ 2 * u * r ^ 2 := by positivity
    linarith [show r * (B_c + 4 * A_c) = 2 * u * r ^ 2 + 4 * r * A_c by dsimp [B_c]; ring,
      show A_c * B_c = 2 * u * r * A_c by dsimp [B_c]; ring]
  by_cases hR2 : |A_c * B_c| ≤ |C_c| * (|B_c| - 4 * |A_c|)
  · rw [choiKimSugawaR_of_le_second (mul_neg_of_pos_of_neg hA_pos hC_neg) hR2,
      abs_of_pos hA_pos, abs_of_nonneg hB_nonneg, abs_neg, abs_of_pos hr0]
    have hA_eq : (1 - r ^ 2) * (-A_c) = (1 - 2 * u ^ 2) * r ^ 3 := by
      dsimp [A_c]
      field_simp [h1r2_pos.ne']
      ring
    have hid : (1 - r ^ 2) * (-A_c + B_c + r) =
        1 - (2 * r ^ 3 * u ^ 2 + 2 * r ^ 3 * u - 2 * r * u - r + 1) := by
      have h1 := hA_eq
      dsimp [B_c]
      linarith [show (1 - r ^ 2) * (-A_c + (2 * u * r) + r) =
          (1 - r ^ 2) * (-A_c) + (1 - r ^ 2) * (2 * u * r + r) by ring]
    rw [hid]
    linarith [cubic_ru_nonneg hr0.le hr1.le hu1]
  · push Not at hR2
    rw [choiKimSugawaR_of_otherwise (not_le.mp hnotR1) hR2]
    rw [abs_of_pos hA_pos, abs_of_nonneg hB_nonneg, abs_neg, abs_of_pos hr0,
      abs_of_nonneg (mul_nonneg hA_pos.le hB_nonneg)] at hR2
    rw [abs_of_pos hA_pos, abs_neg, abs_of_pos hr0]
    let s : ℝ := r ^ 2
    let v : ℝ := 1 - u ^ 2
    have hs0 : 0 < s := by dsimp [s]; positivity
    have hs1 : s < 1 := by dsimp [s]; nlinarith only [hr0, hr1]
    have hv0 : 0 ≤ v := by dsimp [v]; nlinarith only [hu0, hu1]
    have hv_lt : 2 * v < 1 := by dsimp [v]; linarith
    have hu_sq : u ^ 2 = 1 - v := by dsimp [v]; ring
    have h12v_pos : 0 < 1 - 2 * v := by linarith
    have hA_mul : (1 - r ^ 2) * A_c = (1 - 2 * v) * r ^ 3 := by
      dsimp [A_c, v]
      rw [show 2 * u ^ 2 - 1 = 1 - 2 * (1 - u ^ 2) by ring]
      field_simp [h1r2_pos.ne']
    have hnotR2_scaled : u * (1 - s) < (2 + u) * (1 - 2 * v) * s := by
      have hmul : (1 - r ^ 2) * (r * (B_c - 4 * A_c)) < (1 - r ^ 2) * (A_c * B_c) :=
        mul_lt_mul_of_pos_left hR2 h1r2_pos
      have hL : (1 - r ^ 2) * (r * (B_c - 4 * A_c)) =
          2 * u * s * (1 - s) - 4 * (1 - 2 * v) * s ^ 2 := by
        calc
          (1 - r ^ 2) * (r * (B_c - 4 * A_c))
              = 2 * u * r ^ 2 * (1 - r ^ 2) - 4 * r * ((1 - r ^ 2) * A_c) := by
                  dsimp [B_c]; ring
          _ = 2 * u * s * (1 - s) - 4 * (1 - 2 * v) * s ^ 2 := by
              rw [hA_mul]; dsimp [s]; ring
      have hR : (1 - r ^ 2) * (A_c * B_c) = 2 * u * (1 - 2 * v) * s ^ 2 := by
        calc
          (1 - r ^ 2) * (A_c * B_c) = 2 * u * r * ((1 - r ^ 2) * A_c) := by
              dsimp [B_c]; ring
          _ = 2 * u * (1 - 2 * v) * s ^ 2 := by rw [hA_mul]; dsimp [s]; ring
      rw [hL, hR] at hmul
      have h2s : 2 * s * (u * (1 - s)) < 2 * s * ((2 + u) * (1 - 2 * v) * s) := by linarith
      exact lt_of_mul_lt_mul_left h2s (by positivity)
    have hP_pos := pst_poly_pos_of_not_r2 hs0 hs1 hv0 hv_lt hu0 hu_sq hnotR2_scaled
    have h4AC_neg : 4 * A_c * C_c < 0 := mul_neg_of_pos_of_neg (mul_pos (by norm_num) hA_pos) hC_neg
    have hrad_nonneg : 0 ≤ 1 - B_c ^ 2 / (4 * A_c * C_c) := by
      have hdiv_nonpos : B_c ^ 2 / (4 * A_c * C_c) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (sq_nonneg B_c) h4AC_neg.le
      linarith
    let P_val : ℝ := 4 * s ^ 2 * (s + 1) * v ^ 2 - 4 * s * (2 * s + 1) * v + (5 * s - 1)
    have hsq_id : ((1 - r ^ 2) * (A_c + r)) ^ 2 * (1 - B_c ^ 2 / (4 * A_c * C_c)) =
        1 - v / (1 - 2 * v) * P_val := by
      have hv_ne : 1 - 2 * v ≠ 0 := h12v_pos.ne'
      have h_lhs :
          ((1 - r ^ 2) * (A_c + r)) ^ 2 * (1 - B_c ^ 2 / (4 * A_c * C_c)) =
          (1 - 2 * v * r ^ 2) ^ 2 * (1 - v - v * r ^ 2) / (1 - 2 * v) := by
        dsimp [A_c, B_c, C_c]
        rw [show 2 * u ^ 2 - 1 = 1 - 2 * v by linarith,
          show (2 * u * r) ^ 2 = 4 * u ^ 2 * r ^ 2 by ring, hu_sq]
        field_simp [h1r2_pos.ne', hr0.ne', hv_ne]
        ring
      rw [h_lhs]
      change (1 - 2 * v * s) ^ 2 * (1 - v - v * s) / (1 - 2 * v) =
        1 - v / (1 - 2 * v) * P_val
      dsimp [P_val]
      field_simp [hv_ne]
      ring
    have hsq_le :
        ((1 - r ^ 2) * (A_c + r) * Real.sqrt (1 - B_c ^ 2 / (4 * A_c * C_c))) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hrad_nonneg, hsq_id]
      have hvP : 0 ≤ v / (1 - 2 * v) * P_val := by positivity
      linarith
    have hprod_nonneg :
        0 ≤ (1 - r ^ 2) * (A_c + r) * Real.sqrt (1 - B_c ^ 2 / (4 * A_c * C_c)) := by
      positivity
    nlinarith only [hsq_le, hprod_nonneg]

private lemma one_sub_mul_choiKimSugawaY_le_one {r u' : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hu'_lo : -1 ≤ u') (hu'_hi : u' ≤ 1) :
    let A_c : ℝ := (2 * u' ^ 2 - 1) * r ^ 3 / (1 - r ^ 2)
    let B_c : ℝ := -2 * u' * r
    let C_c : ℝ := -r
    (1 - r ^ 2) * choiKimSugawaY A_c B_c C_c ≤ 1 := by
  intro A_c B_c C_c
  let u : ℝ := |u'|
  have hu0 : 0 ≤ u := abs_nonneg u'
  have hu1 : u ≤ 1 := abs_le.mpr ⟨hu'_lo, hu'_hi⟩
  have hu_sq : u ^ 2 = u' ^ 2 := sq_abs u'
  have hY_eq : choiKimSugawaY A_c B_c C_c = choiKimSugawaY A_c (2 * u * r) C_c := by
    rcases le_total 0 u' with hu' | hu'
    · have hu_eq : u = u' := abs_of_nonneg hu'
      rw [show B_c = -(2 * u * r) by dsimp [B_c]; rw [hu_eq]; ring, choiKimSugawaY_neg_mid]
    · have hu_eq : u = -u' := abs_of_nonpos hu'
      rw [show B_c = 2 * u * r by dsimp [B_c]; rw [hu_eq]; ring]
  rw [hY_eq]
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hA_eq : A_c = (2 * u ^ 2 - 1) * r ^ 3 / (1 - r ^ 2) := by
    dsimp [A_c]
    rw [hu_sq]
  rw [hA_eq]
  set A_u : ℝ := (2 * u ^ 2 - 1) * r ^ 3 / (1 - r ^ 2)
  set B_u : ℝ := 2 * u * r
  have hB_nonneg : 0 ≤ B_u := by positivity
  by_cases hu2 : 2 * u ^ 2 ≤ 1
  · have hA_nonpos : A_u ≤ 0 := by
      have hnum : (2 * u ^ 2 - 1) * r ^ 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity)
      exact div_nonpos_of_nonpos_of_nonneg hnum h1r2_pos.le
    have hAC : 0 ≤ A_u * C_c := mul_nonneg_of_nonpos_of_nonpos hA_nonpos (by linarith)
    have hA_mul : (1 - r ^ 2) * |A_u| = (1 - 2 * u ^ 2) * r ^ 3 := by
      rw [abs_of_nonpos hA_nonpos]
      dsimp [A_u]
      field_simp [h1r2_pos.ne']
      ring
    by_cases hBge : 2 * (1 - |C_c|) ≤ |B_u|
    · rw [choiKimSugawaY_of_mul_nonneg_of_ge hAC hBge, abs_of_nonneg hB_nonneg,
        show |C_c| = r by dsimp [C_c]; rw [abs_neg, abs_of_pos hr0]]
      have hid : (1 - r ^ 2) * (|A_u| + B_u + r) =
          1 - (2 * r ^ 3 * u ^ 2 + 2 * r ^ 3 * u - 2 * r * u - r + 1) := by
        have h1 := hA_mul
        dsimp [B_u]
        linarith [show (1 - r ^ 2) * (|A_u| + (2 * u * r) + r) =
            (1 - r ^ 2) * |A_u| + (1 - r ^ 2) * (2 * u * r + r) by ring]
      rw [hid]
      linarith [cubic_ru_nonneg hr0.le hr1.le hu1]
    · push Not at hBge
      rw [choiKimSugawaY_of_mul_nonneg_of_lt hAC hBge,
        show |C_c| = r by dsimp [C_c]; rw [abs_neg, abs_of_pos hr0]]
      have hid : (1 - r ^ 2) * (1 + |A_u| + B_u ^ 2 / (4 * (1 - r))) =
          1 - r ^ 2 * (1 - r) * (1 - u ^ 2) := by
        have h1 : (1 - r ^ 2) * (B_u ^ 2 / (4 * (1 - r))) = (1 + r) * u ^ 2 * r ^ 2 := by
          dsimp [B_u]
          rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
          field_simp [h1r_pos.ne']
          ring
        have h2 := hA_mul
        linarith [show (1 - r ^ 2) * (1 + |A_u| + B_u ^ 2 / (4 * (1 - r))) =
            (1 - r ^ 2) + (1 - r ^ 2) * |A_u| + (1 - r ^ 2) * (B_u ^ 2 / (4 * (1 - r))) by ring]
      rw [hid]
      have hrem : 0 ≤ r ^ 2 * (1 - r) * (1 - u ^ 2) := by
        have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu0, hu1]
        positivity
      linarith
  · push Not at hu2
    have hA_pos : 0 < A_u := by
      have hnum : 0 < (2 * u ^ 2 - 1) * r ^ 3 := by positivity
      exact div_pos hnum h1r2_pos
    have hAC : A_u * C_c < 0 := mul_neg_of_pos_of_neg hA_pos (by linarith)
    have hthresh : -4 * A_u * C_c * (C_c ^ (-2 : ℤ) - 1) = 4 * (2 * u ^ 2 - 1) * r ^ 2 := by
      have hzpow : C_c ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by
        dsimp [C_c]
        change ((-r) ^ (2 : ℕ))⁻¹ = (r ^ 2)⁻¹
        rw [neg_sq]
      rw [hzpow]
      dsimp [A_u, C_c]
      field_simp [h1r2_pos.ne', hr0.ne']
    have hthresh_le : -4 * A_u * C_c * (C_c ^ (-2 : ℤ) - 1) ≤ B_u ^ 2 := by
      rw [hthresh]
      have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu0, hu1]
      have hdiff : B_u ^ 2 - 4 * (2 * u ^ 2 - 1) * r ^ 2 = 4 * (1 - u ^ 2) * r ^ 2 := by
        dsimp [B_u]
        ring
      have hnonneg : 0 ≤ 4 * (1 - u ^ 2) * r ^ 2 := by positivity
      linarith
    by_cases hBlt : |B_u| < 2 * (1 - |C_c|)
    · rw [choiKimSugawaY_of_mul_neg_of_first hAC hthresh_le hBlt, abs_of_pos hA_pos,
        show |C_c| = r by dsimp [C_c]; rw [abs_neg, abs_of_pos hr0]]
      have hA_mul : (1 - r ^ 2) * (-A_u) = (1 - 2 * u ^ 2) * r ^ 3 := by
        dsimp [A_u]
        field_simp [h1r2_pos.ne']
        ring
      have hid : (1 - r ^ 2) * (1 - A_u + B_u ^ 2 / (4 * (1 - r))) =
          1 - r ^ 2 * (1 - r) * (1 - u ^ 2) := by
        have h1 : (1 - r ^ 2) * (B_u ^ 2 / (4 * (1 - r))) = (1 + r) * u ^ 2 * r ^ 2 := by
          dsimp [B_u]
          rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
          field_simp [h1r_pos.ne']
          ring
        have h2 := hA_mul
        linarith [show (1 - r ^ 2) * (1 - A_u + B_u ^ 2 / (4 * (1 - r))) =
            (1 - r ^ 2) + (1 - r ^ 2) * (-A_u) + (1 - r ^ 2) * (B_u ^ 2 / (4 * (1 - r))) by ring]
      rw [hid]
      have hrem : 0 ≤ r ^ 2 * (1 - r) * (1 - u ^ 2) := by
        have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu0, hu1]
        positivity
      linarith
    · rw [choiKimSugawaY_of_mul_neg_of_otherwise hAC (fun h ↦ hBlt h.2)
        ((min_le_right _ _).trans hthresh_le)]
      exact one_sub_mul_choiKimSugawaR_le_one hr0 hr1 hu0 hu1 hu2

private lemma norm_thirdCoeff_sub_le_at_lower_of_real_nonneg {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (hc₁ : taylorCoeffZero p 1 = (‖taylorCoeffZero p 1‖ : ℂ))
    {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    ‖taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
      ((B * (2 * B - 1) : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 3‖ ≤ 2 := by
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, hp₁, hp₂, hp₃⟩ := hp.exists_coeff_one_two_three_repr
  let r : ℝ := ‖taylorCoeffZero p 1‖ / 2
  have ht₁_eq : t₁ = (r : ℂ) := by
    have h2 : 2 * t₁ = 2 * (r : ℂ) := by
      calc
        2 * t₁ = deriv p 0 := hp₁.symm
        _ = taylorCoeffZero p 1 := (taylorCoeffZero_one p).symm
        _ = (‖taylorCoeffZero p 1‖ : ℂ) := hc₁
        _ = 2 * (r : ℂ) := by dsimp [r]; push_cast; ring
    linear_combination h2 / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    have hn : ‖t₁‖ = r := by
      rw [ht₁_eq, norm_real, Real.norm_of_nonneg hr0]
    linarith
  have hconj : starRingEnd ℂ t₁ = (r : ℂ) := by
    rw [ht₁_eq, conj_ofReal]
  have hnorm_t₁ : ‖t₁‖ ^ 2 = r ^ 2 := by
    rw [ht₁_eq, norm_real, Real.norm_of_nonneg hr0]
  have hc₁' : taylorCoeffZero p 1 = 2 * (r : ℂ) := by
    rw [taylorCoeffZero_one, hp₁, ht₁_eq]
  have hc₂' : taylorCoeffZero p 2 = 2 * (r : ℂ) ^ 2 + 2 * ((1 - r ^ 2 : ℝ) : ℂ) * t₂ := by
    rw [taylorCoeffZero_two, hp₂, hnorm_t₁, ht₁_eq]
  have hc₃' : taylorCoeffZero p 3 =
      2 * (r : ℂ) ^ 3 + 4 * ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * t₂ -
        2 * ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * t₂ ^ 2 +
        2 * ((1 - r ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ := by
    rw [taylorCoeffZero_three, hp₃, hconj, hnorm_t₁, ht₁_eq]
  let u' : ℝ := 2 * B - 1
  have hu'_lo : -1 ≤ u' := by dsimp [u']; linarith
  have hu'_hi : u' ≤ 1 := by dsimp [u']; linarith
  rcases hr0.eq_or_lt with hr0' | hr0_pos
  · rw [hc₁', hc₂', hc₃', ← hr0']
    simp only [ofReal_zero, mul_zero, zero_mul, zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero, zero_add, ofReal_one, mul_one]
    have h1t₂ : 0 ≤ 1 - ‖t₂‖ ^ 2 := by nlinarith only [norm_nonneg t₂, ht₂]
    have h1t₂_le : 1 - ‖t₂‖ ^ 2 ≤ 1 := by nlinarith only [norm_nonneg t₂]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg h1t₂]
    nlinarith only [h1t₂, h1t₂_le, norm_nonneg t₃, ht₃]
  · rcases hr1.eq_or_lt with hr1' | hr1_lt
    · rw [hc₁', hc₂', hc₃', hr1']
      simp only [ofReal_one, one_pow, sub_self, ofReal_zero, mul_zero, zero_mul, add_zero, sub_zero]
      have hid : 2 * (1 : ℂ) - 2 * (B : ℂ) * (2 * 1) * (2 * 1) +
          ((B * (2 * B - 1) : ℝ) : ℂ) * (2 * 1) ^ 3 =
          ((2 * (2 * u' ^ 2 - 1) : ℝ) : ℂ) := by
        dsimp [u']
        push_cast
        ring
      rw [hid, norm_real, Real.norm_eq_abs]
      have hu'2 : u' ^ 2 ≤ 1 := by nlinarith
      have habs : |2 * u' ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by nlinarith, by linarith⟩
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      linarith
    · let A_c : ℝ := (2 * u' ^ 2 - 1) * r ^ 3 / (1 - r ^ 2)
      let B_c : ℝ := -2 * u' * r
      let C_c : ℝ := -r
      have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith only [hr0_pos, hr1_lt]
      have h_id : taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
          ((B * (2 * B - 1) : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 3 =
          2 * ((1 - r ^ 2 : ℝ) : ℂ) * ((A_c : ℂ) + (B_c : ℂ) * t₂ + (C_c : ℂ) * t₂ ^ 2 +
            ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃) := by
        rw [hc₁', hc₂', hc₃']
        dsimp [A_c, B_c, C_c, u']
        push_cast
        have h1r2_ne : (1 - (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1r2_pos.ne'
        field_simp [h1r2_ne]
        ring
      have h1t₂ : 0 ≤ 1 - ‖t₂‖ ^ 2 := by nlinarith [norm_nonneg t₂]
      have htri : ‖(A_c : ℂ) + (B_c : ℂ) * t₂ + (C_c : ℂ) * t₂ ^ 2 +
          ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃‖ ≤ choiKimSugawaY A_c B_c C_c := by
        have hquad := norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY A_c B_c C_c
          (mem_closedBall_zero_iff.mpr ht₂)
        calc
          ‖(A_c : ℂ) + (B_c : ℂ) * t₂ + (C_c : ℂ) * t₂ ^ 2 + ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃‖
              ≤ ‖(A_c : ℂ) + (B_c : ℂ) * t₂ + (C_c : ℂ) * t₂ ^ 2‖ +
                  ‖((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃‖ := norm_add_le _ _
          _ = ‖(A_c : ℂ) + (B_c : ℂ) * t₂ + (C_c : ℂ) * t₂ ^ 2‖ + (1 - ‖t₂‖ ^ 2) * ‖t₃‖ := by
              rw [norm_mul, norm_real, Real.norm_of_nonneg h1t₂]
          _ ≤ ‖(A_c : ℂ) + (B_c : ℂ) * t₂ + (C_c : ℂ) * t₂ ^ 2‖ + 1 - ‖t₂‖ ^ 2 := by
              nlinarith
          _ ≤ choiKimSugawaY A_c B_c C_c := hquad
      have hY : (1 - r ^ 2) * choiKimSugawaY A_c B_c C_c ≤ 1 :=
        one_sub_mul_choiKimSugawaY_le_one hr0_pos hr1_lt hu'_lo hu'_hi
      rw [h_id, norm_mul, norm_mul, Complex.norm_ofNat, norm_real,
        Real.norm_of_nonneg h1r2_pos.le]
      have hmul : (1 - r ^ 2) * ‖(A_c : ℂ) + (B_c : ℂ) * t₂ + (C_c : ℂ) * t₂ ^ 2 +
          ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_left htri h1r2_pos.le).trans hY
      linarith

private lemma norm_thirdCoeff_sub_le_at_lower {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    ‖taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
      ((B * (2 * B - 1) : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 3‖ ≤ 2 := by
  obtain ⟨u, hu_norm, hp₁, hc₁⟩ := hp.exists_unit_comp_mul_taylorCoeffZero_one_eq_norm
  let p₁ : ℂ → ℂ := fun z ↦ p (u * z)
  have hc₁_rot : taylorCoeffZero p₁ 1 = (‖taylorCoeffZero p₁ 1‖ : ℂ) := by
    change taylorCoeffZero (fun z ↦ p (u * z)) 1 = (‖taylorCoeffZero (fun z ↦ p (u * z)) 1‖ : ℂ)
    rw [hc₁, norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hbound := norm_thirdCoeff_sub_le_at_lower_of_real_nonneg hp₁ hc₁_rot hB0 hB1
  have h1 : taylorCoeffZero p₁ 1 = u * taylorCoeffZero p 1 := by
    simpa [pow_one] using hp.taylorCoeffZero_comp_mul hu_norm.le 1
  have h2 : taylorCoeffZero p₁ 2 = u ^ 2 * taylorCoeffZero p 2 :=
    hp.taylorCoeffZero_comp_mul hu_norm.le 2
  have h3 : taylorCoeffZero p₁ 3 = u ^ 3 * taylorCoeffZero p 3 :=
    hp.taylorCoeffZero_comp_mul hu_norm.le 3
  have hexpr : taylorCoeffZero p₁ 3 - 2 * (B : ℂ) * taylorCoeffZero p₁ 1 * taylorCoeffZero p₁ 2 +
      ((B * (2 * B - 1) : ℝ) : ℂ) * taylorCoeffZero p₁ 1 ^ 3 =
      u ^ 3 * (taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        ((B * (2 * B - 1) : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 3) := by
    rw [h1, h2, h3]
    ring
  rw [hexpr, norm_mul, norm_pow, hu_norm, one_pow, one_mul] at hbound
  exact hbound

end LowerParabola

/-! ### Main inequality and sharpness / boundary witnesses -/

section MainTheoremAndWitnesses

/-- **Ali's sharp third-order Carathéodory coefficient inequality.** For every normalized
Carathéodory function `p` on `Metric.ball (0 : ℂ) 1` and real parameters `B, D` satisfying
`0 ≤ B ≤ 1` and `B * (2 * B - 1) ≤ D ≤ B`, the Taylor coefficients `cₙ = taylorCoeffZero p n`
satisfy `‖c₃ - 2 * B * c₁ * c₂ + D * c₁ ^ 3‖ ≤ 2`. -/
theorem IsNormalizedCaratheodory.norm_thirdCoeff_sub_le {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {B D : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hD_lo : B * (2 * B - 1) ≤ D) (hD_hi : D ≤ B) :
    ‖taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
      (D : ℂ) * taylorCoeffZero p 1 ^ 3‖ ≤ 2 := by
  let D_lo : ℝ := B * (2 * B - 1)
  have hle_lohi : D_lo ≤ B := hD_lo.trans hD_hi
  rcases hle_lohi.eq_or_lt with h_eq | h_lt
  · have hDB : D = B := le_antisymm hD_hi (h_eq ▸ hD_lo)
    rw [hDB]
    exact norm_thirdCoeff_sub_le_at_upper hp hB0 hB1
  · let θ : ℝ := (D - D_lo) / (B - D_lo)
    have hden : 0 < B - D_lo := sub_pos.mpr h_lt
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hD_lo) hden.le
    have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
    have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have hD_conv : (D : ℂ) = ((1 - θ : ℝ) : ℂ) * (D_lo : ℂ) + (θ : ℂ) * (B : ℂ) := by
      have hreal : D = (1 - θ) * D_lo + θ * B := by
        dsimp [θ]
        field_simp [hden.ne']
        ring
      exact_mod_cast hreal
    have hsplit :
        taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
          (D : ℂ) * taylorCoeffZero p 1 ^ 3 =
        ((1 - θ : ℝ) : ℂ) *
          (taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
            (D_lo : ℂ) * taylorCoeffZero p 1 ^ 3) +
        (θ : ℂ) *
          (taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
            (B : ℂ) * taylorCoeffZero p 1 ^ 3) := by
      rw [hD_conv]
      push_cast
      ring
    have hlo := norm_thirdCoeff_sub_le_at_lower hp hB0 hB1
    have hhi := norm_thirdCoeff_sub_le_at_upper hp hB0 hB1
    rw [hsplit]
    calc
      ‖((1 - θ : ℝ) : ℂ) *
            (taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
              (D_lo : ℂ) * taylorCoeffZero p 1 ^ 3) +
          (θ : ℂ) *
            (taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
              (B : ℂ) * taylorCoeffZero p 1 ^ 3)‖
        ≤ ‖((1 - θ : ℝ) : ℂ) *
              (taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
                (D_lo : ℂ) * taylorCoeffZero p 1 ^ 3)‖ +
            ‖(θ : ℂ) *
              (taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
                (B : ℂ) * taylorCoeffZero p 1 ^ 3)‖ := norm_add_le _ _
      _ = (1 - θ) *
              ‖taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
                (D_lo : ℂ) * taylorCoeffZero p 1 ^ 3‖ +
            θ *
              ‖taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
                (B : ℂ) * taylorCoeffZero p 1 ^ 3‖ := by
          rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg h1θ0,
            Real.norm_of_nonneg hθ0]
      _ ≤ (1 - θ) * 2 + θ * 2 := by gcongr
      _ = 2 := by ring

/-- Upper-boundary sharpness: the Cayley–Carathéodory kernel `cayleyCaratheodoryKernel` attains
`‖c₃ - 2 * B * c₁ * c₂ + B * c₁ ^ 3‖ = 2` for every real `B`. -/
theorem norm_thirdCoeff_sub_cayleyCaratheodoryKernel {B : ℝ} :
    ‖taylorCoeffZero cayleyCaratheodoryKernel 3 -
        2 * (B : ℂ) * taylorCoeffZero cayleyCaratheodoryKernel 1 *
          taylorCoeffZero cayleyCaratheodoryKernel 2 +
        (B : ℂ) * taylorCoeffZero cayleyCaratheodoryKernel 1 ^ 3‖ = 2 := by
  have hc1 : taylorCoeffZero cayleyCaratheodoryKernel 1 = 2 := by
    rw [taylorCoeffZero_def]
    exact iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
  have hc2 : taylorCoeffZero cayleyCaratheodoryKernel 2 = 2 := by
    rw [taylorCoeffZero_def]
    exact iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 2) (by decide)
  have hc3 : taylorCoeffZero cayleyCaratheodoryKernel 3 = 2 := by
    rw [taylorCoeffZero_def]
    exact iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 3) (by decide)
  rw [hc1, hc2, hc3]
  have hid : (2 : ℂ) - 2 * (B : ℂ) * 2 * 2 + (B : ℂ) * 2 ^ 3 = 2 := by ring
  rw [hid, Complex.norm_ofNat]

/-- Exact evaluation on `caratheodoryExtremalOne 1` along the lower parabola `D = B * (2 * B - 1)`:
the norm equals `2 * |2 * (2 * B - 1) ^ 2 - 1|` (reaching `2` at `B = 0`, `B = 1 / 2`, and
`B = 1`). -/
theorem norm_thirdCoeff_sub_caratheodoryExtremalOne_at_lower {B : ℝ} :
    ‖taylorCoeffZero (caratheodoryExtremalOne 1) 3 -
        2 * (B : ℂ) * taylorCoeffZero (caratheodoryExtremalOne 1) 1 *
          taylorCoeffZero (caratheodoryExtremalOne 1) 2 +
        ((B * (2 * B - 1) : ℝ) : ℂ) * taylorCoeffZero (caratheodoryExtremalOne 1) 1 ^ 3‖ =
      2 * |2 * (2 * B - 1) ^ 2 - 1| := by
  rw [taylorCoeffZero_caratheodoryExtremalOne_one, taylorCoeffZero_caratheodoryExtremalOne_two,
    taylorCoeffZero_caratheodoryExtremalOne_three]
  have hid : 2 * (1 : ℂ) ^ 3 - 2 * (B : ℂ) * (2 * 1) * (2 * 1 ^ 2) +
      ((B * (2 * B - 1) : ℝ) : ℂ) * (2 * 1) ^ 3 =
      ((2 * (2 * (2 * B - 1) ^ 2 - 1) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hid, norm_real, Real.norm_eq_abs, abs_mul, show |(2 : ℝ)| = 2 by norm_num]

private lemma isNormalizedCaratheodory_cayleyKernel_cube :
    IsNormalizedCaratheodory (fun z : ℂ ↦ (1 + z ^ 3) / (1 - z ^ 3)) := by
  have hfun : (fun z : ℂ ↦ (1 + z ^ 3) / (1 - z ^ 3)) =
      fun z ↦ cayleyCaratheodoryKernel (z ^ 3) := by
    ext z
    simp [cayleyCaratheodoryKernel_apply]
  rw [hfun]
  refine isNormalizedCaratheodory_iff.mpr ⟨?_, by simp⟩
  have hmaps : MapsTo (fun z : ℂ ↦ z ^ 3) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
  exact isCaratheodoryOnDisc_cayleyCaratheodoryKernel.comp_mapsTo (differentiableOn_id.pow 3) hmaps

private lemma taylorCoeffZero_cayleyKernel_cube_one_two_three :
    let f : ℂ → ℂ := fun z ↦ (1 + z ^ 3) / (1 - z ^ 3)
    taylorCoeffZero f 1 = 0 ∧ taylorCoeffZero f 2 = 0 ∧ taylorCoeffZero f 3 = 2 := by
  intro f
  have hf := isNormalizedCaratheodory_cayleyKernel_cube
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hf).1).1
  have hf0 : f 0 = 1 := (isNormalizedCaratheodory_iff.mp hf).2
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD_d : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ 1 - w ^ 3) (-3 * z ^ 2) z := fun z ↦ by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_pow 3 z).const_sub (1 : ℂ)).congr_deriv (by ring)
  have hD'_d : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ -3 * w ^ 2) (-6 * z) z := fun z ↦ by
    simpa using ((hasDerivAt_pow 2 z).const_mul (-3 : ℂ)).congr_deriv (by ring)
  have hD''_d : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ -6 * w) (-6) z := fun z ↦ by
    simpa using (hasDerivAt_id' z).const_mul (-6 : ℂ)
  have hN_d : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ 1 + w ^ 3) (3 * z ^ 2) z := fun z ↦ by
    simpa [mul_comm] using (hasDerivAt_pow 3 z).const_add (1 : ℂ)
  have hN'_d : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ 3 * w ^ 2) (6 * z) z := fun z ↦ by
    simpa using ((hasDerivAt_pow 2 z).const_mul (3 : ℂ)).congr_deriv (by ring)
  have hN''_d : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ 6 * w) 6 z := fun z ↦ by
    simpa using (hasDerivAt_id' z).const_mul (6 : ℂ)
  have hprod_ev : (fun z ↦ f z * (1 - z ^ 3)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + z ^ 3 := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    have hz1 : ‖z ^ 3‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
    have hden : 1 - z ^ 3 ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz1).ne_zero
    exact div_mul_cancel₀ _ hden
  have hd1_ev : (fun z ↦ deriv f z * (1 - z ^ 3) + f z * (-3 * z ^ 2)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 3 * z ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hprod_ev.eventuallyEq_nhds] with z hz heq
    have hfd : HasDerivAt f (deriv f z) z :=
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hfd.fun_mul (hD_d z)).deriv.symm.trans (heq.deriv_eq.trans (hN_d z).deriv)
  have hd2_ev :
      (fun z ↦ iteratedDeriv 2 f z * (1 - z ^ 3) + 2 * deriv f z * (-3 * z ^ 2) +
        f z * (-6 * z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 6 * z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hd1_ev.eventuallyEq_nhds] with z hz heq
    have hf1 : HasDerivAt f (deriv f z) z :=
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hf2 : HasDerivAt (deriv f) (iteratedDeriv 2 f z) z :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hf_diff hz
    have hL := (hf2.fun_mul (hD_d z)).fun_add (hf1.fun_mul (hD'_d z))
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans (hN'_d z).deriv)
    linear_combination hEq
  have hc1 : taylorCoeffZero f 1 = 0 := by
    have h0 := hd1_ev.self_of_nhds
    simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one,
      mul_zero, add_zero] at h0
    rw [taylorCoeffZero_one, h0]
  have hc2 : taylorCoeffZero f 2 = 0 := by
    have h0 := hd2_ev.self_of_nhds
    simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one,
      mul_zero, add_zero] at h0
    rw [taylorCoeffZero_two, h0, zero_div]
  have hc3 : taylorCoeffZero f 3 = 2 := by
    have hf1_0 : HasDerivAt f (deriv f 0) 0 :=
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hf2_0 : HasDerivAt (deriv f) (iteratedDeriv 2 f 0) 0 :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hf_diff h0_mem
    have hf3_0 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f 0) 0 :=
      hasDerivAt_iteratedDeriv_three_of_differentiableOn isOpen_ball hf_diff h0_mem
    have hL0 := ((hf3_0.fun_mul (hD_d 0)).fun_add
      ((hf2_0.const_mul 2).fun_mul (hD'_d 0))).fun_add (hf1_0.fun_mul (hD''_d 0))
    have hEq := hL0.deriv.symm.trans (hd2_ev.deriv_eq.trans (hN''_d 0).deriv)
    simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one,
      mul_zero, add_zero, hf0] at hEq
    rw [taylorCoeffZero_three]
    linear_combination hEq / 6
  exact ⟨hc1, hc2, hc3⟩

/-- Universal attainment of `2`: the cubic Cayley function `z ↦ (1 + z ^ 3) / (1 - z ^ 3)`
attains `‖c₃ - 2 * B * c₁ * c₂ + D * c₁ ^ 3‖ = 2` for all `B, D : ℝ`. -/
theorem norm_thirdCoeff_sub_cayleyKernel_cube {B D : ℝ} :
    let f : ℂ → ℂ := fun z ↦ (1 + z ^ 3) / (1 - z ^ 3)
    ‖taylorCoeffZero f 3 - 2 * (B : ℂ) * taylorCoeffZero f 1 * taylorCoeffZero f 2 +
      (D : ℂ) * taylorCoeffZero f 1 ^ 3‖ = 2 := by
  intro f
  obtain ⟨hc1, hc2, hc3⟩ := taylorCoeffZero_cayleyKernel_cube_one_two_three
  rw [hc1, hc2, hc3]
  simp

/-- Existential sharpness for every parameter pair `(B, D)`: there exists a normalized
Carathéodory function `p` attaining `‖c₃ - 2 * B * c₁ * c₂ + D * c₁ ^ 3‖ = 2`. -/
theorem exists_isNormalizedCaratheodory_thirdCoeff_sub_eq_two {B D : ℝ} :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ‖taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        (D : ℂ) * taylorCoeffZero p 1 ^ 3‖ = 2 :=
  ⟨fun z ↦ (1 + z ^ 3) / (1 - z ^ 3), isNormalizedCaratheodory_cayleyKernel_cube,
    norm_thirdCoeff_sub_cayleyKernel_cube⟩

/-- Negative counterexample when `B < D`: `cayleyCaratheodoryKernel` violates the bound `≤ 2`. -/
theorem not_norm_thirdCoeff_sub_le_at_cayleyCaratheodoryKernel_of_lt {B D : ℝ} (hBD : B < D) :
    ¬ (‖taylorCoeffZero cayleyCaratheodoryKernel 3 -
        2 * (B : ℂ) * taylorCoeffZero cayleyCaratheodoryKernel 1 *
          taylorCoeffZero cayleyCaratheodoryKernel 2 +
        (D : ℂ) * taylorCoeffZero cayleyCaratheodoryKernel 1 ^ 3‖ ≤ 2) := by
  have hc1 : taylorCoeffZero cayleyCaratheodoryKernel 1 = 2 := by
    rw [taylorCoeffZero_def]
    exact iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
  have hc2 : taylorCoeffZero cayleyCaratheodoryKernel 2 = 2 := by
    rw [taylorCoeffZero_def]
    exact iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 2) (by decide)
  have hc3 : taylorCoeffZero cayleyCaratheodoryKernel 3 = 2 := by
    rw [taylorCoeffZero_def]
    exact iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 3) (by decide)
  rw [hc1, hc2, hc3]
  have hid : (2 : ℂ) - 2 * (B : ℂ) * 2 * 2 + (D : ℂ) * 2 ^ 3 =
      ((2 + 8 * (D - B) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hid, norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- Negative counterexample when `B < 0`: for every `D : ℝ`, some `p ∈ IsNormalizedCaratheodory`
has `2 < ‖c₃ - 2 * B * c₁ * c₂ + D * c₁ ^ 3‖`. -/
theorem exists_isNormalizedCaratheodory_lt_norm_thirdCoeff_sub_of_lt_zero {B D : ℝ}
    (hB : B < 0) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      2 < ‖taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        (D : ℂ) * taylorCoeffZero p 1 ^ 3‖ := by
  by_cases hBD : B < D
  · refine ⟨cayleyCaratheodoryKernel, isNormalizedCaratheodory_cayleyCaratheodoryKernel, ?_⟩
    exact not_le.mp (not_norm_thirdCoeff_sub_le_at_cayleyCaratheodoryKernel_of_lt hBD)
  · push Not at hBD
    let p : ℂ → ℂ := caratheodoryExtremalTwo (1 / 2 : ℂ) (-1)
    have hp : IsNormalizedCaratheodory p :=
      isNormalizedCaratheodory_caratheodoryExtremalTwo (by norm_num) (by norm_num)
    refine ⟨p, hp, ?_⟩
    have hc1 : taylorCoeffZero p 1 = 1 := by
      rw [taylorCoeffZero_caratheodoryExtremalTwo_one]
      ring
    have hc2 : taylorCoeffZero p 2 = -1 := by
      rw [taylorCoeffZero_caratheodoryExtremalTwo_two]
      norm_num
    have hc3 : taylorCoeffZero p 3 = -2 := by
      rw [taylorCoeffZero_caratheodoryExtremalTwo_three]
      simp only [map_div₀, map_one, map_ofNat]
      norm_num
    rw [hc1, hc2, hc3]
    have hid : (-2 : ℂ) - 2 * (B : ℂ) * 1 * (-1) + (D : ℂ) * 1 ^ 3 =
        ((-2 + 2 * B + D : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hid, norm_real, Real.norm_of_nonpos (by linarith)]
    linarith

/-- Negative counterexample when `1 < B`: for every `D : ℝ`, some `p ∈ IsNormalizedCaratheodory`
has `2 < ‖c₃ - 2 * B * c₁ * c₂ + D * c₁ ^ 3‖`. -/
theorem exists_isNormalizedCaratheodory_lt_norm_thirdCoeff_sub_of_one_lt {B D : ℝ}
    (hB : 1 < B) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      2 < ‖taylorCoeffZero p 3 - 2 * (B : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        (D : ℂ) * taylorCoeffZero p 1 ^ 3‖ := by
  by_cases hBD : B < D
  · refine ⟨cayleyCaratheodoryKernel, isNormalizedCaratheodory_cayleyCaratheodoryKernel, ?_⟩
    exact not_le.mp (not_norm_thirdCoeff_sub_le_at_cayleyCaratheodoryKernel_of_lt hBD)
  · push Not at hBD
    let p : ℂ → ℂ := caratheodoryExtremalTwo (1 / 2 : ℂ) 1
    have hp : IsNormalizedCaratheodory p :=
      isNormalizedCaratheodory_caratheodoryExtremalTwo (by norm_num) (by norm_num)
    refine ⟨p, hp, ?_⟩
    have hc1 : taylorCoeffZero p 1 = 1 := by
      rw [taylorCoeffZero_caratheodoryExtremalTwo_one]
      ring
    have hc2 : taylorCoeffZero p 2 = 2 := by
      rw [taylorCoeffZero_caratheodoryExtremalTwo_two]
      norm_num
    have hc3 : taylorCoeffZero p 3 = 1 := by
      rw [taylorCoeffZero_caratheodoryExtremalTwo_three]
      simp only [map_div₀, map_one, map_ofNat]
      norm_num
    rw [hc1, hc2, hc3]
    have hid : (1 : ℂ) - 2 * (B : ℂ) * 1 * 2 + (D : ℂ) * 1 ^ 3 =
        ((1 - 4 * B + D : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hid, norm_real, Real.norm_of_nonpos (by linarith)]
    linarith

end MainTheoremAndWitnesses

end Complex
