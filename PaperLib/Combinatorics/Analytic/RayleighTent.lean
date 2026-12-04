module

public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import PaperLib.Combinatorics.Analytic.RayleighContour
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tent-Contour Geometry and Arc Estimates for Critical Large Powers

This module isolates the six-segment tent-contour geometry and outer, ramp, and inner-branch
dominated-convergence estimates underlying
`Combinatorics.Analytic.isEquivalent_coeff_critical_pow_of_deltaDomain`:

1. **Exponential and geometric tail decay (`tendsto_nat_mul_rpow_sqrt_zero`)**: shows
   `n * q ^ k_n → 0` whenever `0 ≤ q < 1` and `k_n / √n → x > 0`.
2. **Six-segment tent membership (`delta_tent_ramp_mem_and_norm`)**: proves that the symmetric tent
   radius `r_n(θ)` remains in `(1/2, R')`, maps into `deltaDomain φ' R'`, and satisfies uniform
   `1 ≤ r_n(θ) ≤ 1 + M δ / 2` and `sin(δ / 2) ≤ ‖1 - r_n(θ) e^{iθ}‖ ≤ (M/2 + 1) δ` bounds on the
   ramp segments `δ/2 ≤ |θ| ≤ δ`.
3. **Outer and ramp arc bounds (`delta_tent_outer_arc_bound`, `delta_tent_ramp_arc_bound`)**: bounds
   the contour integral contributions away from `|θ| ≤ δ/2`.
4. **Inner tent branch limit (`delta_tent_inner_branch_tendsto`)**: proves
   `n * ∫_0^{δ/2} G_n(±θ) dθ` converges to the positive/negative half-branch of
   `rayleigh_v_contour_integral` by Lebesgue dominated convergence.

## Main declarations

- `Combinatorics.Analytic.tendsto_nat_mul_rpow_sqrt_zero`,
  `Combinatorics.Analytic.delta_tent_ramp_mem_and_norm`,
  `Combinatorics.Analytic.delta_tent_outer_arc_bound`,
  `Combinatorics.Analytic.delta_tent_ramp_arc_bound`,
  `Combinatorics.Analytic.delta_tent_inner_branch_tendsto`.
-/

public section

open Asymptotics Filter MeasureTheory
open scoped Topology Asymptotics

namespace Combinatorics.Analytic

/-! ### Exponential and Geometric Tail Helpers -/

private lemma ofReal_mul_cpow_of_pos {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hz, Complex.log_mul hr0 hz ?_, add_mul, Complex.exp_add]
  have harg : Complex.arg (r : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hr.le
  rw [harg, zero_add]
  exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩

private lemma rpow_neg_tent_decay {n : ℕ} (hn : 3 ≤ n) {M t r : ℝ} (hM : 0 ≤ M)
    (hr_eq : r = 1 - 1 / (n : ℝ) + M * |t| / (n : ℝ)) (hr_le : r ≤ 3 / 2) :
    (r ^ (n + 1))⁻¹ ≤ (2 * Real.exp (5 / 2)) * Real.exp (-(M / 2) * |t|) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1n_le : 1 / (n : ℝ) ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn3
  have hr_ge_sub : 1 - 1 / (n : ℝ) ≤ r := by linarith [show 0 ≤ M * |t| / (n : ℝ) by positivity]
  have hr_half : 1 / 2 < r := by linarith
  have hr_pos : 0 < r := by linarith
  rcases le_or_gt (M * |t|) 1 with hle | hgt
  · have hr_inv : r⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hr_pos).mpr (by linarith)
    have h1mn_pos : 0 < 1 - 1 / (n : ℝ) := by linarith
    have hpow_le : (r ^ n)⁻¹ ≤ ((1 - 1 / (n : ℝ)) ^ n)⁻¹ := by
      rw [inv_le_inv₀ (pow_pos hr_pos n) (pow_pos h1mn_pos n)]
      exact pow_le_pow_left₀ h1mn_pos.le hr_ge_sub n
    have h1mn_inv : (1 - 1 / (n : ℝ))⁻¹ = 1 + 1 / ((n : ℝ) - 1) := by
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have hexp_n : ((1 - 1 / (n : ℝ)) ^ n)⁻¹ ≤ Real.exp 2 := by
      rw [← inv_pow, h1mn_inv]
      have hnn : 0 ≤ 1 + 1 / ((n : ℝ) - 1) :=
        add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))
      calc (1 + 1 / ((n : ℝ) - 1)) ^ n
          ≤ (Real.exp (1 / ((n : ℝ) - 1))) ^ n :=
            pow_le_pow_left₀ hnn (by rw [add_comm (1 : ℝ)]; exact Real.add_one_le_exp _) n
        _ = Real.exp ((n : ℝ) / ((n : ℝ) - 1)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp 2 := by gcongr; rw [div_le_iff₀ (by linarith)]; linarith
    have htheta_exp : 1 ≤ Real.exp (1 / 2) * Real.exp (-(M / 2) * |t|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc (r ^ (n + 1))⁻¹ = r⁻¹ * (r ^ n)⁻¹ := by rw [pow_succ', mul_inv]
      _ ≤ 2 * Real.exp 2 := mul_le_mul hr_inv (hpow_le.trans hexp_n) (by positivity) (by positivity)
      _ ≤ (2 * Real.exp 2) * (Real.exp (1 / 2) * Real.exp (-(M / 2) * |t|)) :=
          le_mul_of_one_le_right (by positivity) htheta_exp
      _ = (2 * Real.exp (5 / 2)) * Real.exp (-(M / 2) * |t|) := by
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.exp_add]; ring
  · let x : ℝ := (M * |t| - 1) / (n : ℝ)
    have hx_pos : 0 < x := div_pos (sub_pos.mpr hgt) hn_pos
    have hr1x : r = 1 + x := by rw [hr_eq]; dsimp only [x]; ring
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_le : Real.exp (x / 2) ≤ 1 + x := by
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
        (sub_nonneg.mpr (by linarith : x ≤ 1)) hx_pos.le (sub_add_cancel 1 x)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      rw [show x / 2 = x * (1 / 2 : ℝ) by ring]
      calc Real.exp (x * (1 / 2 : ℝ)) ≤ (1 - x) + x * Real.exp (1 / 2 : ℝ) := hconv
        _ ≤ (1 - x) + x * 2 := by gcongr
        _ = 1 + x := by ring
    have hr_inv_exp : r⁻¹ ≤ Real.exp (-(x / 2)) := by
      rw [Real.exp_neg, inv_le_inv₀ hr_pos (Real.exp_pos _), hr1x]; exact hexp_le
    have hpow_exp : (r ^ n)⁻¹ ≤ Real.exp (1 / 2) * Real.exp (-(M / 2) * |t|) := by
      rw [← inv_pow]
      calc (r⁻¹) ^ n ≤ (Real.exp (-(x / 2))) ^ n := pow_le_pow_left₀ (by positivity) hr_inv_exp n
        _ = Real.exp (-((n : ℝ) * x / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = Real.exp (1 / 2) * Real.exp (-(M / 2) * |t|) := by
            rw [← Real.exp_add]; congr 1; dsimp only [x]
            rw [mul_div_cancel₀ _ hn_pos.ne']; ring
    have h2exp2 : (1 : ℝ) ≤ 2 * Real.exp 2 := by
      have hexp2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      linarith
    calc (r ^ (n + 1))⁻¹ = r⁻¹ * (r ^ n)⁻¹ := by rw [pow_succ', mul_inv]
      _ ≤ 1 * (Real.exp (1 / 2) * Real.exp (-(M / 2) * |t|)) :=
          mul_le_mul ((inv_le_one_iff₀).mpr (Or.inr (by linarith))) hpow_exp (by positivity)
            zero_le_one
      _ ≤ (2 * Real.exp 2) * (Real.exp (1 / 2) * Real.exp (-(M / 2) * |t|)) := by gcongr
      _ = (2 * Real.exp (5 / 2)) * Real.exp (-(M / 2) * |t|) := by
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.exp_add]; ring

private lemma tendsto_one_add_pow_var_exp_of_tendsto {k : ℕ → ℕ} {g : ℕ → ℂ} {u : ℂ}
    (hk : Tendsto k atTop atTop) (hg : Tendsto (fun n ↦ (k n : ℂ) * g n) atTop (𝓝 u)) :
    Tendsto (fun n ↦ (1 + g n) ^ k n) atTop (𝓝 (Complex.exp u)) := by
  have hk_real : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ ((k n : ℂ)⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hk_real).ofReal
    have hmul := hinv.mul hg
    rw [zero_mul] at hmul
    refine hmul.congr' ((hk.eventually_ne_atTop 0).mono fun n hkn ↦ ?_)
    have hkc : (k n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hkn
    simp [hkc]
  have hlog_err :
      (fun n ↦ (k n : ℂ) * (Complex.log (1 + g n) - g n)) =o[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    have h1 : (fun n ↦ Complex.log (1 + g n) - g n) =O[atTop] fun n ↦ g n ^ 2 :=
      Complex.log_sub_self_isBigO.comp_tendsto hg0
    have h2 : (fun n ↦ (k n : ℂ) * g n ^ 2) =O[atTop]
        fun n ↦ ((k n : ℂ) * g n) ^ 2 * (k n : ℂ)⁻¹ := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [hk.eventually_ne_atTop 0] with n hkn
      have hkc : (k n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hkn
      have heq : (k n : ℂ) * g n ^ 2 = ((k n : ℂ) * g n) ^ 2 * (k n : ℂ)⁻¹ := by
        field_simp [hkc]
      rw [one_mul, heq]
    have hbd : IsBigO atTop (fun n ↦ ((k n : ℂ) * g n) ^ 2) (fun _ : ℕ ↦ (1 : ℝ)) := by
      have h1' : IsBigO atTop (fun n ↦ ((k n : ℂ) * g n) ^ 2) (fun _ : ℕ ↦ (1 : ℂ)) :=
        (isBigO_const_of_tendsto hg one_ne_zero).pow 2 |>.congr_right fun _ ↦ one_pow 2
      exact h1'.norm_right.congr_right fun _ ↦ by norm_num
    have hinv_o : (fun n ↦ (k n : ℂ)⁻¹) =o[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff ℝ]; simpa using (tendsto_inv_atTop_zero.comp hk_real).ofReal
    have h3 : (fun n ↦ ((k n : ℂ) * g n) ^ 2 * (k n : ℂ)⁻¹) =o[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
      simpa using hbd.mul_isLittleO hinv_o
    exact ((isBigO_refl (fun n ↦ (k n : ℂ)) atTop).mul h1).trans_isLittleO
      (h2.trans_isLittleO h3)
  have hlog_tend : Tendsto (fun n ↦ (k n : ℂ) * Complex.log (1 + g n)) atTop (𝓝 u) := by
    have hdiff : Tendsto (fun n ↦ (k n : ℂ) * (Complex.log (1 + g n) - g n)) atTop (𝓝 0) :=
      (Asymptotics.isLittleO_one_iff ℝ).mp hlog_err
    simpa using (hg.add hdiff).congr fun n ↦ by ring
  refine (Complex.continuous_exp.tendsto u |>.comp hlog_tend).congr' ?_
  filter_upwards [hg0.eventually_ne (show (0 : ℂ) ≠ -1 by norm_num)] with n hn
  have hne : 1 + g n ≠ 0 := by intro h0; apply hn; linear_combination h0
  dsimp only [Function.comp_def]
  rw [Complex.exp_nat_mul, Complex.exp_log hne]

/-- **Geometric tail suppression along `k_n ~ x √n`.** If `0 ≤ q < 1` and `k_n / √n → x > 0`,
then `n * q ^ k_n → 0`. -/
theorem tendsto_nat_mul_rpow_sqrt_zero {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hx : 0 < x)
    {k : ℕ → ℕ} (hk : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * q ^ k n) atTop (𝓝 0) := by
  let q₀ : ℝ := max q (1 / 2)
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq₀_lt : q₀ < 1 := max_lt hq1 (by norm_num)
  let c : ℝ := (-Real.log q₀) * (x / 2)
  have hc_pos : 0 < c := mul_pos (neg_pos.mpr (Real.log_neg hq₀_pos hq₀_lt)) (half_pos hx)
  have hexp_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * Real.sqrt n)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc_pos).comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine h.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [Function.comp_def]
    rw [Real.rpow_two, Real.sq_sqrt hn_nn]
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hexp_tend
  filter_upwards [hk.eventually (lt_mem_nhds (half_lt_self hx)), eventually_ge_atTop 1] with
      n hkn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_ge : (x / 2) * Real.sqrt n ≤ k n := (le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp hkn.le
  calc (n : ℝ) * q ^ k n
      ≤ (n : ℝ) * q₀ ^ k n := by gcongr; exact le_max_left _ _
    _ = (n : ℝ) * Real.exp ((k n : ℝ) * Real.log q₀) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq₀_pos, mul_comm (Real.log q₀)]
    _ ≤ (n : ℝ) * Real.exp (((x / 2) * Real.sqrt n) * Real.log q₀) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hk_ge (Real.log_neg hq₀_pos hq₀_lt).le))
          hn_pos.le
    _ = (n : ℝ) * Real.exp (-c * Real.sqrt n) := by congr 2; dsimp only [c]; ring

private lemma integrable_exp_neg_mul_Ioi {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-b * t)) (Set.Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0)
    (by norm_num) zero_lt_one hb

/-! ### Six-Segment Tent Contour Geometry -/

/-- **Tent-contour domain membership and ramp bounds.** The six-segment tent radius profile
stays in `(1/2, R')`, maps into `deltaDomain φ' R'`, and satisfies explicit ramp norm bounds. -/
theorem delta_tent_ramp_mem_and_norm
    {φ' R' M δ : ℝ} {n : ℕ} (hφ'0 : 0 < φ') (hφ'π : φ' < Real.pi / 2)
    (h1Mδ : 1 + M * (δ / 2) < R') (hM0 : 0 < M)
    (hMcot : M ≤ (1 / 4) * (Real.cos φ' / Real.sin φ'))
    (hδ0 : 0 < δ) (hδpi4 : δ < Real.pi / 4) (hn3 : 3 ≤ n) (hn_big : 1 / (n : ℝ) < M * δ / 4) :
    let rMid : ℝ := 1 - 1 / (n : ℝ) + M * (δ / 2)
    let αRamp : ℝ := (rMid - 1) / (δ / 2)
    let r : ℝ → ℝ := fun θ ↦
      if |θ| ≤ δ / 2 then 1 - 1 / (n : ℝ) + M * |θ|
      else if |θ| ≤ δ then 1 + αRamp * (δ - |θ|)
      else 1
    (∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      1 / 2 < r θ ∧ r θ < R' ∧ (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ' R') ∧
    (∀ θ : ℝ, δ / 2 ≤ |θ| → |θ| ≤ δ →
      1 ≤ r θ ∧ r θ ≤ 1 + M * (δ / 2) ∧
      Real.sin (δ / 2) ≤ ‖1 - (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ∧
      ‖1 - (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ (M / 2 + 1) * δ) := by
  intro rMid αRamp r
  have hφ'π' : φ' < Real.pi := hφ'π.trans (half_lt_self Real.pi_pos)
  have hsin_pos : 0 < Real.sin φ' := Real.sin_pos_of_pos_of_lt_pi hφ'0 hφ'π'
  have hcos_pos : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'π⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_half : 1 / (n : ℝ) < 1 / 2 :=
    one_div_lt_one_div_of_lt zero_lt_two (by exact_mod_cast (by omega : 2 < n))
  have hrMid_gt1 : 1 < rMid := by
    have hMd_eq : M * (δ / 2) = 2 * (M * δ / 4) := by ring
    dsimp only [rMid]; linarith [show (0 : ℝ) < M * δ / 4 by positivity]
  have hrMid_lt_R' : rMid < R' := by
    dsimp only [rMid]; linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  have hα_pos : 0 < αRamp := div_pos (sub_pos.mpr hrMid_gt1) (half_pos hδ0)
  have hr_ge_half : ∀ θ : ℝ, 1 / 2 < r θ := fun θ ↦ by
    dsimp only [r]
    by_cases h1 : |θ| ≤ δ / 2
    · simp only [h1, ↓reduceIte]; linarith [mul_nonneg hM0.le (abs_nonneg θ)]
    · by_cases h2 : |θ| ≤ δ
      · simp only [h1, h2, ↓reduceIte]
        have hramp_nn : 0 ≤ αRamp * (δ - |θ|) := mul_nonneg hα_pos.le (sub_nonneg.mpr h2)
        linarith
      · simp only [h1, h2, ↓reduceIte]; norm_num
  have hr_le_rMid : ∀ θ : ℝ, r θ ≤ max rMid 1 := fun θ ↦ by
    dsimp only [r]
    by_cases h1 : |θ| ≤ δ / 2
    · simp only [h1, ↓reduceIte]
      exact le_trans (by dsimp only [rMid]; linarith [mul_le_mul_of_nonneg_left h1 hM0.le])
        (le_max_left _ _)
    · by_cases h2 : |θ| ≤ δ
      · simp only [h1, h2, ↓reduceIte]
        have hle : 1 + αRamp * (δ - |θ|) ≤ rMid := by
          have hd_le : δ - |θ| ≤ δ / 2 := by linarith [not_le.mp h1]
          have hd_mul : αRamp * (δ - |θ|) ≤ αRamp * (δ / 2) :=
            mul_le_mul_of_nonneg_left hd_le hα_pos.le
          have hmul : αRamp * (δ / 2) = rMid - 1 := by
            dsimp only [αRamp]; field_simp [hδ0.ne']
          linarith
        exact le_trans hle (le_max_left _ _)
      · simp only [h1, h2, ↓reduceIte]; exact le_max_right _ _
  have hr_lt_R' : ∀ θ : ℝ, r θ < R' := fun θ ↦
    (hr_le_rMid θ).trans_lt (max_lt hrMid_lt_R' (by linarith [mul_pos hM0 (half_pos hδ0)]))
  have hr_ub_lin : ∀ θ : ℝ, |θ| ≤ δ → r θ ≤ 1 - 1 / (n : ℝ) + M * |θ| := fun θ hθ ↦ by
    dsimp only [r]
    by_cases h1 : |θ| ≤ δ / 2
    · simp only [h1, ↓reduceIte]; exact le_rfl
    · simp only [h1, hθ, ↓reduceIte]
      have hle : 1 + αRamp * (δ - |θ|) ≤ rMid := by
        have hd_le : δ - |θ| ≤ δ / 2 := by linarith [not_le.mp h1]
        have hd_mul : αRamp * (δ - |θ|) ≤ αRamp * (δ / 2) :=
          mul_le_mul_of_nonneg_left hd_le hα_pos.le
        have hmul : αRamp * (δ / 2) = rMid - 1 := by
          dsimp only [αRamp]; field_simp [hδ0.ne']
        linarith
      exact hle.trans (by
        dsimp only [rMid]; linarith [mul_le_mul_of_nonneg_left (not_le.mp h1).le hM0.le])
  refine ⟨fun θ hθ ↦ ⟨hr_ge_half θ, hr_lt_R' θ, ?_⟩, fun θ hθ1 hθ2 ↦ ?_⟩
  · have hrθ_pos : 0 < r θ := by linarith [hr_ge_half θ]
    by_cases hgt : δ < |θ|
    · have h1 : ¬(|θ| ≤ δ / 2) := by linarith
      have h2 : ¬(|θ| ≤ δ) := not_le.mpr hgt
      have hr_one : r θ = 1 := by dsimp only [r]; simp only [h1, h2, ↓reduceIte]
      have hθ0 : θ ≠ 0 := fun h0 ↦ by subst h0; simp at hgt; linarith
      have habs_le : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1, hθ.2⟩
      have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 := by
        intro h1e
        rw [Complex.exp_eq_one_iff] at h1e
        rcases h1e with ⟨k, hk⟩
        have hmul : (θ : ℂ) = (k : ℂ) * (2 * Real.pi) :=
          mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hk)
        have hθ_eq : θ = (k : ℝ) * (2 * Real.pi) := by exact_mod_cast congrArg Complex.re hmul
        have hk0 : k ≠ 0 := fun h0 ↦ by
          subst h0; rw [Int.cast_zero, zero_mul] at hθ_eq; exact hθ0 hθ_eq
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have hpi_le : 2 * Real.pi ≤ |θ| := by
          rw [hθ_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          nlinarith [Real.pi_pos]
        linarith [Real.pi_pos]
      rw [hr_one, Complex.ofReal_one, one_mul]
      apply closedBall_sdiff_one_subset_deltaDomain hφ'π (by linarith [hr_lt_R' θ, hr_one])
      refine ⟨?_, hexp_ne⟩
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
    · have hle : |θ| ≤ δ := le_of_not_gt hgt
      rw [mem_deltaDomain_iff_re_lt_cos_mul_norm hφ'0.le hφ'π']
      have hw_norm : ‖(r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r θ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrθ_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨by rw [hw_norm]; exact hr_lt_R' θ, ?_⟩
      set w : ℂ := (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hw_re : (w - 1).re = r θ * Real.cos θ - 1 := by simp [w, Complex.exp_ofReal_mul_I_re]
      have hw_im : (w - 1).im = r θ * Real.sin θ := by simp [w, Complex.exp_ofReal_mul_I_im]
      rcases eq_or_ne θ 0 with rfl | hθ0
      · have hr0 : r 0 = 1 - 1 / (n : ℝ) := by
          dsimp only [r]; simp [abs_zero, le_of_lt (half_pos hδ0)]
        rw [hw_re, hr0, Real.cos_zero, mul_one]
        have hlt0 : 1 - 1 / (n : ℝ) - 1 < 0 := by
          linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
        exact hlt0.trans_le (mul_nonneg hcos_pos.le (norm_nonneg _))
      · rcases lt_or_ge (w - 1).re 0 with hre_neg | hre_nn
        · exact hre_neg.trans_le (mul_nonneg hcos_pos.le (norm_nonneg _))
        have hx_lt : (w - 1).re < M * |θ| := by
          have hcos_mul := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hrθ_pos.le
          rw [hw_re]; linarith [hr_ub_lin θ hle, show (0 : ℝ) < 1 / (n : ℝ) by positivity]
        have hsin_lb : 2 / Real.pi * |θ| ≤ |Real.sin θ| := by
          have hpi2 : |θ| ≤ Real.pi / 2 := hle.trans (hδpi4.le.trans (by linarith [Real.pi_pos]))
          have hsin_eq : |Real.sin θ| = Real.sin |θ| := by
            rcases le_total θ 0 with h | h
            · rw [abs_of_nonpos h, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h
                (by linarith [abs_of_nonpos h, hpi2, Real.pi_pos])), Real.sin_neg]
            · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
                (by linarith [abs_of_nonneg h, hpi2, Real.pi_pos]))]
          rw [hsin_eq]; exact Real.mul_le_sin (abs_nonneg θ) hpi2
        have hy_gt : (1 / Real.pi) * |θ| < |(w - 1).im| := by
          rw [hw_im, abs_mul, abs_of_pos hrθ_pos]
          calc (1 / Real.pi) * |θ| = (1 / 2) * (2 / Real.pi * |θ|) := by ring
            _ ≤ (1 / 2) * |Real.sin θ| := mul_le_mul_of_nonneg_left hsin_lb (by norm_num)
            _ < r θ * |Real.sin θ| :=
                mul_lt_mul_of_pos_right (hr_ge_half θ) (lt_of_lt_of_le (by positivity) hsin_lb)
        have hcot_lt : (w - 1).re * Real.sin φ' < |(w - 1).im| * Real.cos φ' := by
          have h14pi : (1 / 4 : ℝ) < 1 / Real.pi :=
            one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_four
          calc (w - 1).re * Real.sin φ' < (M * |θ|) * Real.sin φ' :=
                mul_lt_mul_of_pos_right hx_lt hsin_pos
            _ ≤ ((1 / 4) * (Real.cos φ' / Real.sin φ') * |θ|) * Real.sin φ' := by gcongr
            _ = (1 / 4 : ℝ) * |θ| * Real.cos φ' := by field_simp [hsin_pos.ne']
            _ < (1 / Real.pi) * |θ| * Real.cos φ' := by gcongr
            _ < |(w - 1).im| * Real.cos φ' := mul_lt_mul_of_pos_right hy_gt hcos_pos
        have hsq_lt : (w - 1).re ^ 2 < (Real.cos φ' * ‖w - 1‖) ^ 2 := by
          have h1p := pow_lt_pow_left₀ hcot_lt (mul_nonneg hre_nn hsin_pos.le) two_ne_zero
          have hw_sq : ‖w - 1‖ ^ 2 = (w - 1).re ^ 2 + |(w - 1).im| ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, ← sq, ← sq]
          have htrig : Real.sin φ' ^ 2 + Real.cos φ' ^ 2 = 1 := Real.sin_sq_add_cos_sq φ'
          rw [mul_pow, hw_sq]; nlinarith [sq_nonneg (w - 1).re, sq_nonneg (Real.cos φ')]
        nlinarith [hre_nn, mul_nonneg hcos_pos.le (norm_nonneg (w - 1))]
  · have hr1_ge : 1 ≤ r θ := by
      dsimp only [r]
      by_cases hle : |θ| ≤ δ / 2
      · simp only [hle, ↓reduceIte]
        have habs_eq : |θ| = δ / 2 := le_antisymm hle hθ1
        dsimp only [rMid] at hrMid_gt1
        rw [habs_eq]; linarith
      · simp only [hle, hθ2, ↓reduceIte]
        have hramp_nn : 0 ≤ αRamp * (δ - |θ|) := mul_nonneg hα_pos.le (sub_nonneg.mpr hθ2)
        linarith
    have hr1_le : r θ ≤ 1 + M * (δ / 2) :=
      (hr_le_rMid θ).trans (max_le
        (by dsimp only [rMid]; linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity])
        (by linarith [mul_pos hM0 (half_pos hδ0)]))
    have hrθ_pos : 0 < r θ := by linarith
    have hnorm_lb : Real.sin (δ / 2) ≤ ‖1 - (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
      have him_eq : (1 - (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = -r θ * Real.sin θ := by
        simp [Complex.exp_ofReal_mul_I_im]
      have hsin_eq : |Real.sin θ| = Real.sin |θ| := by
        have habs : |θ| ≤ Real.pi := hθ2.trans (hδpi4.le.trans (by linarith [Real.pi_pos]))
        rcases le_total θ 0 with h | h
        · rw [abs_of_nonpos h, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h
              (by linarith [abs_of_nonpos h, habs])), Real.sin_neg]
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
              (by linarith [abs_of_nonneg h, habs]))]
      have hsin_mono : Real.sin (δ / 2) ≤ Real.sin |θ| :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos, hδ0], by linarith [hδpi4]⟩
          ⟨by linarith [Real.pi_pos, hδ0], hθ2.trans (hδpi4.le.trans (by linarith [Real.pi_pos]))⟩
          hθ1
      calc Real.sin (δ / 2) ≤ Real.sin |θ| := hsin_mono
        _ = |Real.sin θ| := hsin_eq.symm
        _ ≤ r θ * |Real.sin θ| := le_mul_of_one_le_left (abs_nonneg _) hr1_ge
        _ = |(1 - (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im| := by
            rw [him_eq, neg_mul, abs_neg, abs_mul, abs_of_pos hrθ_pos]
        _ ≤ ‖1 - (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
    have hnorm_ub : ‖1 - (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ (M / 2 + 1) * δ := by
      have hdecomp : 1 - (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
          -((r θ - 1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
            (Complex.exp ((θ : ℂ) * Complex.I) - 1) := by push_cast; ring
      have hexp_sub : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
        simpa [mul_comm, Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
      rw [hdecomp]
      calc ‖-((r θ - 1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
            (Complex.exp ((θ : ℂ) * Complex.I) - 1)‖
          ≤ ‖-((r θ - 1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ +
              ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := norm_sub_le _ _
        _ = |r θ - 1| + ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by
            rw [neg_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ (M * (δ / 2)) + δ := add_le_add
            (by rw [abs_of_nonneg (sub_nonneg.mpr hr1_ge)]; linarith) (hexp_sub.trans hθ2)
        _ = (M / 2 + 1) * δ := by ring
    exact ⟨hr1_ge, hr1_le, hnorm_lb, hnorm_ub⟩

/-! ### Outer, Ramp, and Inner Tent Estimates -/

/-- **Outer circular-arc bound.** Along outer segments `δ ≤ |θ|` where `r = 1`, the contour
integral is bounded by `(B - A) * (M_f * q₂ ^ k)`. -/
theorem delta_tent_outer_arc_bound {φ R δ M_f q₂ A B : ℝ} {n k : ℕ}
    (hab : A ≤ B) (ha_pi : -Real.pi ≤ A) (hb_pi : B ≤ Real.pi)
    (hδ : 0 < δ) (hδpi : δ < Real.pi) (harc : ∀ θ ∈ Set.Icc A B, δ ≤ |θ|)
    {f h : ℂ → ℂ} (hf : DifferentiableOn ℂ f (deltaDomain φ R))
    (hh : DifferentiableOn ℂ h (deltaDomain φ R))
    (hMf : ∀ w ∈ Metric.sphere (0 : ℂ) 1 ∩ {w : ℂ | w.re ≤ Real.cos δ}, ‖f w‖ ≤ M_f)
    (hq₂ : ∀ w ∈ Metric.sphere (0 : ℂ) 1 ∩ {w : ℂ | w.re ≤ Real.cos δ}, ‖h w‖ ≤ q₂)
    {r : ℝ → ℝ} (hr_mem : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ R)
    (hr_one : ∀ θ ∈ Set.Icc A B, r θ = 1) (hMf_nn : 0 ≤ M_f) :
    ‖∫ θ in A..B,
      ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k) /
        ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
      (((0 : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
      (B - A) * (M_f * q₂ ^ k) := by
  let I : ℝ → ℂ := fun θ ↦
    ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k) /
      ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
    (((0 : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))
  have hr_cont : ContinuousOn r (Set.Icc A B) :=
    continuousOn_const.congr fun θ hθ ↦ hr_one θ hθ
  have hmap : ContinuousOn (fun θ ↦ (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Set.Icc A B) :=
    (Complex.continuous_ofReal.comp_continuousOn hr_cont).mul (by fun_prop)
  have hf_on := hf.continuousOn.comp hmap fun θ hθ ↦ hr_mem θ (Set.Icc_subset_Icc ha_pi hb_pi hθ)
  have hh_on := hh.continuousOn.comp hmap fun θ hθ ↦ hr_mem θ (Set.Icc_subset_Icc ha_pi hb_pi hθ)
  have hden_ne : ∀ θ ∈ Set.Icc A B,
      ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1) ≠ 0 := fun θ hθ ↦ by
    rw [hr_one θ hθ]; simp [Complex.exp_ne_zero]
  have hI_cont : ContinuousOn I (Set.Icc A B) :=
    ((hf_on.mul (hh_on.pow k)).div (hmap.pow _) hden_ne).mul
      ((continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn hr_cont))).mul (by fun_prop))
  have hI_int : IntervalIntegrable (fun θ ↦ ‖I θ‖) volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hI_cont.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  calc ∫ θ in A..B, ‖I θ‖
      ≤ ∫ _ in A..B, M_f * q₂ ^ k := by
        refine intervalIntegral.integral_mono_on hab hI_int continuousOn_const.intervalIntegrable
          fun θ hθ ↦ ?_
        have hw_mem : Complex.exp ((θ : ℂ) * Complex.I) ∈
            Metric.sphere (0 : ℂ) 1 ∩ {w : ℂ | w.re ≤ Real.cos δ} := by
          refine ⟨by simp, ?_⟩
          have habs_le : |θ| ≤ Real.pi := abs_le.mpr (Set.Icc_subset_Icc ha_pi hb_pi hθ)
          have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hδ.le, hδpi.le⟩
            ⟨hδ.le.trans (harc θ hθ), habs_le⟩ (harc θ hθ)
          simpa [Complex.exp_ofReal_mul_I_re, Real.cos_abs] using hcos
        have hq_nn : 0 ≤ q₂ := (norm_nonneg _).trans (hq₂ _ hw_mem)
        have hnorm_I : ‖I θ‖ =
            ‖f (Complex.exp ((θ : ℂ) * Complex.I))‖ *
              ‖h (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ k := by
          dsimp only [I]
          rw [hr_one θ hθ, Complex.ofReal_one, one_mul, zero_add, mul_one, norm_mul, norm_div,
            norm_mul, norm_pow, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, div_one,
            norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm_I]
        exact mul_le_mul (hMf _ hw_mem) (pow_le_pow_left₀ (norm_nonneg _) (hq₂ _ hw_mem) k)
          (by positivity) hMf_nn
    _ = (B - A) * (M_f * q₂ ^ k) := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- **Tent ramp-arc bound.** Along affine ramp segments `r(θ) = r(A) + s * (θ - A)` with
`1 ≤ r ≤ 1 + M * (δ / 2)`, `|s| ≤ M ≤ 1 / 4`, and `δ < π / 4`, the contour integral is bounded
by `(B - A) * (3 * M_f * q₁ ^ k)`. -/
theorem delta_tent_ramp_arc_bound {φ R M δ M_f q₁ s A B : ℝ} {n k : ℕ}
    (hab : A ≤ B) (ha_pi : -Real.pi ≤ A) (hb_pi : B ≤ Real.pi)
    (hM0 : 0 < M) (hM14 : M ≤ 1 / 4) (hδpi4 : δ < Real.pi / 4)
    {f h : ℂ → ℂ} (hf : DifferentiableOn ℂ f (deltaDomain φ R))
    (hh : DifferentiableOn ℂ h (deltaDomain φ R))
    {r : ℝ → ℝ} (hr_mem : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ R)
    (hr_aff : ∀ θ ∈ Set.Icc A B, r θ = r A + s * (θ - A))
    (hs_bd : |s| ≤ M)
    (hr_bounds : ∀ θ ∈ Set.Icc A B, 1 ≤ r θ ∧ r θ ≤ 1 + M * (δ / 2))
    (hf_bd : ∀ θ ∈ Set.Icc A B, ‖f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M_f)
    (hh_bd : ∀ θ ∈ Set.Icc A B, ‖h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ q₁)
    (hMf_nn : 0 ≤ M_f) (hq₁_nn : 0 ≤ q₁) :
    ‖∫ θ in A..B,
      ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k) /
        ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
      (((s : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
      (B - A) * (3 * M_f * q₁ ^ k) := by
  let I : ℝ → ℂ := fun θ ↦
    ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k) /
      ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
    (((s : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))
  have hr_cont : ContinuousOn r (Set.Icc A B) :=
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).congr
      fun θ hθ ↦ hr_aff θ hθ
  have hmap : ContinuousOn (fun θ ↦ (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Set.Icc A B) :=
    (Complex.continuous_ofReal.comp_continuousOn hr_cont).mul (by fun_prop)
  have hf_on := hf.continuousOn.comp hmap fun θ hθ ↦ hr_mem θ (Set.Icc_subset_Icc ha_pi hb_pi hθ)
  have hh_on := hh.continuousOn.comp hmap fun θ hθ ↦ hr_mem θ (Set.Icc_subset_Icc ha_pi hb_pi hθ)
  have hden_ne : ∀ θ ∈ Set.Icc A B,
      ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1) ≠ 0 := fun θ hθ ↦
    pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [(hr_bounds θ hθ).1]))
      (Complex.exp_ne_zero _))
  have hI_cont : ContinuousOn I (Set.Icc A B) :=
    ((hf_on.mul (hh_on.pow k)).div (hmap.pow _) hden_ne).mul
      ((continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn hr_cont))).mul (by fun_prop))
  have hI_int : IntervalIntegrable (fun θ ↦ ‖I θ‖) volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hI_cont.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  calc ∫ θ in A..B, ‖I θ‖
      ≤ ∫ _ in A..B, 3 * M_f * q₁ ^ k := by
        refine intervalIntegral.integral_mono_on hab hI_int continuousOn_const.intervalIntegrable
          fun θ hθ ↦ ?_
        obtain ⟨hr1, hr_ub⟩ := hr_bounds θ hθ
        have hMd_nn : 0 ≤ M * (δ / 2) := by linarith
        have hδ2_nn : 0 ≤ δ / 2 := by
          by_contra! h
          exact hMd_nn.not_gt (mul_neg_of_pos_of_neg hM0 h)
        have hδ_le : δ ≤ 1 := hδpi4.le.trans (by linarith [Real.pi_lt_four])
        have hMδ : M * (δ / 2) ≤ 1 := by
          calc M * (δ / 2) ≤ (1 / 4) * (1 / 2) :=
                mul_le_mul hM14 (by linarith) hδ2_nn (by norm_num)
            _ ≤ 1 := by norm_num
        have hden_le : (r θ ^ (n + 1))⁻¹ ≤ 1 :=
          (inv_le_one_iff₀).mpr (Or.inr (one_le_pow₀ hr1))
        have hsl_le : ‖(s : ℂ) + Complex.I * (r θ : ℂ)‖ ≤ 3 := by
          calc ‖(s : ℂ) + Complex.I * (r θ : ℂ)‖
              ≤ ‖(s : ℂ)‖ + ‖Complex.I * (r θ : ℂ)‖ := norm_add_le _ _
            _ = |s| + r θ := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                  Complex.norm_real, Real.norm_of_nonneg (by linarith)]
            _ ≤ M + (1 + M * (δ / 2)) := add_le_add hs_bd hr_ub
            _ ≤ 1 / 4 + (1 + 1) := by linarith
            _ ≤ 3 := by norm_num
        have hnorm_I : ‖I θ‖ =
            (‖f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ *
                ‖h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ k) *
              (r θ ^ (n + 1))⁻¹ * ‖(s : ℂ) + Complex.I * (r θ : ℂ)‖ := by
          dsimp only [I]
          rw [norm_mul, norm_div, div_eq_mul_inv, norm_mul, norm_pow, norm_pow, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I,
            mul_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm_I]
        calc _ ≤ (M_f * q₁ ^ k) * 1 * 3 := by
              gcongr
              · exact hf_bd θ hθ
              · exact hh_bd θ hθ
            _ = 3 * M_f * q₁ ^ k := by ring
    _ = (B - A) * (3 * M_f * q₁ ^ k) := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- **Inner V-branch limit via dominated convergence.** For `s_sgn = ±1`, rescaling `θ = t / n`
converts the inner tent segment into a convergent integral against the V-contour integrand. -/
theorem delta_tent_inner_branch_tendsto
    {φ R φ' R' M δ h_half x C_E : ℝ}
    (hφ0 : 0 < φ)
    (hφ_lt_φ' : φ < φ') (hφ'0 : 0 < φ') (hφ'π : φ' < Real.pi / 2) (hR'R : R' < R)
    (h1Mδ : 1 + M * (δ / 2) < R') (hR'32 : R' ≤ 3 / 2)
    (hM0 : 0 < M) (hMcot : M ≤ (1 / 4) * (Real.cos φ' / Real.sin φ'))
    (hδ0 : 0 < δ) (hδpi4 : δ < Real.pi / 4) (h4δ_bd : (M + 1) * (M * δ / 4 + δ / 2) < 4 * δ)
    (hx : 0 < x) (hCE : 0 < C_E)
    {f₀ : ℂ} {f h : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (deltaDomain φ R)) (hh : DifferentiableOn ℂ h (deltaDomain φ R))
    (hf_lim : Tendsto f (𝓝[deltaDomain φ R] 1) (𝓝 f₀))
    (hE_bd : ∀ w ∈ deltaDomain φ R, ‖1 - w‖ < 4 * δ →
      ‖h w - (1 - (h_half : ℂ) * (1 - w) ^ (1 / 2 : ℂ))‖ ≤ C_E * ‖1 - w‖)
    (hh_contr : ∀ w ∈ deltaDomain φ R, ‖1 - w‖ < 4 * δ → ‖h w‖ ≤ 1 ∧ ‖f w‖ ≤ ‖f₀‖ + 1)
    {k : ℕ → ℕ} (hk : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 x))
    {s_sgn : ℝ} (hsgn : s_sgn = 1 ∨ s_sgn = -1) :
    let r : ℕ → ℝ → ℝ := fun n θ ↦ 1 - 1 / (n : ℝ) + M * |θ|
    let G : ℕ → ℝ → ℂ := fun n θ ↦
      ((f ((r n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          h ((r n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
        ((r n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
      ((((s_sgn * M : ℝ) : ℂ) + Complex.I * (r n θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))
    Tendsto (fun n : ℕ ↦ (n : ℂ) * ∫ θ in (0 : ℝ)..(δ / 2), G n (s_sgn * θ)) atTop
      (𝓝 (f₀ * ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-rayleighContourPath M (s_sgn * t) -
            ((h_half * x : ℝ) : ℂ) * (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ)) *
          rayleighContourDeriv M (s_sgn * t))) := by
  intro r G
  have hsub_dom : deltaDomain φ' R' ⊆ deltaDomain φ R := deltaDomain_mono hφ_lt_φ'.le hR'R.le
  have hsgn_abs : |s_sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let J : ℕ → ℝ → ℂ := fun n t ↦
    if t ∈ Set.Ioo (0 : ℝ) ((n : ℝ) * (δ / 2)) then G n (s_sgn * (t / (n : ℝ))) else 0
  let L_fn : ℝ → ℂ := fun t ↦
    f₀ * (Complex.exp (-rayleighContourPath M (s_sgn * t) -
        ((h_half * x : ℝ) : ℂ) * (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ)) *
      rayleighContourDeriv M (s_sgn * t))
  have hk_top : Tendsto k atTop atTop := by
    have hk_nat_real : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / Real.sqrt n) * Real.sqrt n)
        atTop atTop :=
      Filter.Tendsto.pos_mul_atTop hx hk (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_natCast_atTop_iff.mp
      (hk_nat_real.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne']
  have hev_N : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ 1 / (n : ℝ) < M * δ / 4 := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlt := hinv.eventually (gt_mem_nhds (by positivity : 0 < M * δ / 4))
    exact (eventually_ge_atTop 3).and hlt
  have hgeo_mem : ∀ n : ℕ, 3 ≤ n → 1 / (n : ℝ) < M * δ / 4 →
      ∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * (δ / 2)),
      let θ := s_sgn * (t / (n : ℝ))
      r n θ = 1 - 1 / (n : ℝ) + M * (t / (n : ℝ)) ∧
      1 / 2 < r n θ ∧ r n θ ≤ 1 + M * (δ / 2) ∧ r n θ ≤ 3 / 2 ∧
      (r n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ' R' ∧
      ‖1 - (r n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 4 * δ := by
    intro n hn3 hn_big t ht
    have hn_pos : (0 : ℝ) < n := by positivity
    have ht_div_nn : 0 ≤ t / (n : ℝ) := div_nonneg ht.1 hn_pos.le
    have ht_div_le : t / (n : ℝ) ≤ δ / 2 := (div_le_iff₀ hn_pos).mpr (by linarith [ht.2])
    have hθ_abs : |s_sgn * (t / (n : ℝ))| = t / (n : ℝ) := by
      rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg ht_div_nn]
    have hr_eq : r n (s_sgn * (t / (n : ℝ))) = 1 - 1 / (n : ℝ) + M * (t / (n : ℝ)) := by
      dsimp only [r]; rw [hθ_abs]
    have htent := delta_tent_ramp_mem_and_norm hφ'0 hφ'π h1Mδ hM0 hMcot hδ0 hδpi4 hn3 hn_big
    have hmem_pi : s_sgn * (t / (n : ℝ)) ∈ Set.Icc (-Real.pi) Real.pi :=
      abs_le.mp (by rw [hθ_abs]; linarith [hδpi4, Real.pi_pos])
    have h1 := htent.1 (s_sgn * (t / (n : ℝ))) hmem_pi
    have h1_le : |s_sgn * (t / (n : ℝ))| ≤ δ / 2 := by rw [hθ_abs]; exact ht_div_le
    dsimp only at h1
    simp only [h1_le, ↓reduceIte] at h1
    change 1 / 2 < r n (s_sgn * (t / (n : ℝ))) ∧ r n (s_sgn * (t / (n : ℝ))) < R' ∧
      (r n (s_sgn * (t / (n : ℝ))) : ℂ) *
        Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) ∈ deltaDomain φ' R' at h1
    have hr_ub : r n (s_sgn * (t / (n : ℝ))) ≤ 1 + M * (δ / 2) := by
      rw [hr_eq]; nlinarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
    have hr_ub32 : r n (s_sgn * (t / (n : ℝ))) ≤ 3 / 2 := hr_ub.trans (h1Mδ.le.trans hR'32)
    have hdist_lt : ‖1 - (r n (s_sgn * (t / (n : ℝ))) : ℂ) *
        Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I)‖ < 4 * δ := by
      have hdecomp : 1 - (r n (s_sgn * (t / (n : ℝ))) : ℂ) *
            Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
          -((r n (s_sgn * (t / (n : ℝ))) - 1 : ℝ) : ℂ) *
            Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) -
            (Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) - 1) := by
        push_cast; ring
      have hexp_sub :
          ‖Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) - 1‖ ≤ t / (n : ℝ) := by
        simpa [mul_comm, abs_mul, hsgn_abs, abs_div, abs_of_nonneg ht.1, abs_of_pos hn_pos] using
          Real.norm_exp_I_mul_ofReal_sub_one_le (x := s_sgn * (t / (n : ℝ)))
      have hr_sub : |r n (s_sgn * (t / (n : ℝ))) - 1| ≤ 1 / (n : ℝ) + M * (t / (n : ℝ)) := by
        have hr1_eq : r n (s_sgn * (t / (n : ℝ))) - 1 = M * (t / (n : ℝ)) - 1 / (n : ℝ) := by
          rw [hr_eq]; ring
        rw [hr1_eq]
        calc |M * (t / (n : ℝ)) - 1 / (n : ℝ)| ≤ |M * (t / (n : ℝ))| + |1 / (n : ℝ)| := abs_sub _ _
          _ = M * (t / (n : ℝ)) + 1 / (n : ℝ) := by
              rw [abs_of_nonneg (mul_nonneg hM0.le ht_div_nn), abs_of_nonneg (by positivity)]
          _ = 1 / (n : ℝ) + M * (t / (n : ℝ)) := add_comm _ _
      rw [hdecomp]
      calc ‖-((r n (s_sgn * (t / (n : ℝ))) - 1 : ℝ) : ℂ) *
              Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) -
              (Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) - 1)‖
          ≤ ‖-((r n (s_sgn * (t / (n : ℝ))) - 1 : ℝ) : ℂ) *
                Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I)‖ +
              ‖Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) - 1‖ := norm_sub_le _ _
        _ = |r n (s_sgn * (t / (n : ℝ))) - 1| +
              ‖Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) - 1‖ := by
            rw [neg_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ (1 / (n : ℝ) + M * (t / (n : ℝ))) + t / (n : ℝ) := add_le_add hr_sub hexp_sub
        _ ≤ 1 / (n : ℝ) + (M + 1) * (δ / 2) := by
            have hmt : (M + 1) * (t / (n : ℝ)) ≤ (M + 1) * (δ / 2) :=
              mul_le_mul_of_nonneg_left ht_div_le (by positivity)
            linarith
        _ < M * δ / 4 + (M + 1) * (δ / 2) := by linarith
        _ ≤ M ^ 2 * δ / 4 + (M * δ / 4 + (M + 1) * (δ / 2)) :=
            le_add_of_nonneg_left (by positivity)
        _ = (M + 1) * (M * δ / 4 + δ / 2) := by ring
        _ < 4 * δ := h4δ_bd
    exact ⟨hr_eq, h1.1, hr_ub, hr_ub32, h1.2.2, hdist_lt⟩
  have hJ_int_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℂ) * ∫ θ in (0 : ℝ)..(δ / 2), G n (s_sgn * θ) =
        ∫ t in Set.Ioi (0 : ℝ), J n t := by
    filter_upwards [hev_N] with n ⟨hn3, _⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    have hcomp := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := (n : ℝ) * (δ / 2))
      (f := fun θ ↦ G n (s_sgn * θ)) hn_pos.ne'
    have hmul_div : (n : ℝ) * (δ / 2) / (n : ℝ) = δ / 2 := by field_simp [hn_pos.ne']
    rw [zero_div, hmul_div, Complex.real_smul, Complex.ofReal_natCast] at hcomp
    rw [← hcomp, intervalIntegral.integral_of_le (by positivity),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hind : J n = (Set.Ioo (0 : ℝ) ((n : ℝ) * (δ / 2))).indicator
        (fun t ↦ G n (s_sgn * (t / (n : ℝ)))) := by
      ext t; simp [J, Set.indicator]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
  have hJ_meas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (J n) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hev_N] with n ⟨hn3, hn_big⟩
    have hr_cont : ContinuousOn (fun t : ℝ ↦ r n (s_sgn * (t / (n : ℝ))))
        (Set.Ioo 0 ((n : ℝ) * (δ / 2))) := by
      have heq : Set.EqOn (fun t : ℝ ↦ r n (s_sgn * (t / (n : ℝ))))
          (fun t : ℝ ↦ 1 - 1 / (n : ℝ) + M * (t / (n : ℝ)))
          (Set.Ioo 0 ((n : ℝ) * (δ / 2))) :=
        fun t ht ↦ (hgeo_mem n hn3 hn_big t ⟨ht.1.le, ht.2.le⟩).1
      exact ContinuousOn.congr (by fun_prop) heq
    have hmap : ContinuousOn (fun t : ℝ ↦ (r n (s_sgn * (t / (n : ℝ))) : ℂ) *
          Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I))
        (Set.Ioo 0 ((n : ℝ) * (δ / 2))) :=
      (Complex.continuous_ofReal.comp_continuousOn hr_cont).mul (by fun_prop)
    have hf_on := hf.continuousOn.comp hmap fun t ht ↦
      hsub_dom (hgeo_mem n hn3 hn_big t ⟨ht.1.le, ht.2.le⟩).2.2.2.2.1
    have hh_on := hh.continuousOn.comp hmap fun t ht ↦
      hsub_dom (hgeo_mem n hn3 hn_big t ⟨ht.1.le, ht.2.le⟩).2.2.2.2.1
    have hden_ne : ∀ t ∈ Set.Ioo (0 : ℝ) ((n : ℝ) * (δ / 2)),
        ((r n (s_sgn * (t / (n : ℝ))) : ℂ) *
          Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I)) ^ (n + 1) ≠ 0 :=
      fun t ht ↦ pow_ne_zero _ (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr
          (by linarith [(hgeo_mem n hn3 hn_big t ⟨ht.1.le, ht.2.le⟩).2.1]))
        (Complex.exp_ne_zero _))
    have hG_cont : ContinuousOn (fun t : ℝ ↦ G n (s_sgn * (t / (n : ℝ))))
        (Set.Ioo 0 ((n : ℝ) * (δ / 2))) :=
      ((hf_on.mul (hh_on.pow (k n))).div (hmap.pow _) hden_ne).mul
        ((continuousOn_const.add (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn hr_cont))).mul (by fun_prop))
    have hind : (Set.Ioo (0 : ℝ) ((n : ℝ) * (δ / 2))).indicator
        (fun t : ℝ ↦ G n (s_sgn * (t / (n : ℝ)))) = J n := by
      ext t; simp [J, Set.indicator]
    rw [← hind, aestronglyMeasurable_indicator_iff measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    exact hG_cont.aestronglyMeasurable measurableSet_Ioo
  let C_dom : ℝ := (‖f₀‖ + 1) * (2 * Real.exp (5 / 2)) * (M + 3 / 2)
  have hbound_int : IntegrableOn (fun t : ℝ ↦ C_dom * Real.exp (-(M / 2) * t)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_Ioi (half_pos hM0)).const_mul C_dom
  have hJ_bound : ∀ᶠ n : ℕ in atTop,
      ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖J n t‖ ≤ C_dom * Real.exp (-(M / 2) * t) := by
    filter_upwards [hev_N] with n ⟨hn3, hn_big⟩
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ ?_
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) ((n : ℝ) * (δ / 2))
    · simp only [J, ht, ↓reduceIte]
      obtain ⟨hr_eq, hr_half, _, hr_le32, hmem', hdist⟩ :=
        hgeo_mem n hn3 hn_big t ⟨ht.1.le, ht.2.le⟩
      have hw_mem := hsub_dom hmem'
      obtain ⟨hh_le1, hf_le⟩ := hh_contr _ hw_mem hdist
      have hden_bd : ‖((r n (s_sgn * (t / (n : ℝ))) : ℂ) *
            Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I)) ^ (n + 1)‖⁻¹ ≤
          (2 * Real.exp (5 / 2)) * Real.exp (-(M / 2) * t) := by
        rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have hr_eq' : r n (s_sgn * (t / (n : ℝ))) = 1 - 1 / (n : ℝ) + M * |t| / (n : ℝ) := by
          rw [hr_eq, abs_of_pos ht.1]; ring
        simpa [abs_of_pos ht.1] using rpow_neg_tent_decay hn3 hM0.le hr_eq' hr_le32
      have hsl_bd :
          ‖((s_sgn * M : ℝ) : ℂ) + Complex.I * (r n (s_sgn * (t / (n : ℝ))) : ℂ)‖ ≤
          M + 3 / 2 := by
        calc _ ≤ ‖((s_sgn * M : ℝ) : ℂ)‖ +
              ‖Complex.I * (r n (s_sgn * (t / (n : ℝ))) : ℂ)‖ := norm_add_le _ _
          _ = M + r n (s_sgn * (t / (n : ℝ))) := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul,
                abs_of_pos hM0, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (by linarith)]
          _ ≤ M + 3 / 2 := by linarith
      have hnorm_G : ‖G n (s_sgn * (t / (n : ℝ)))‖ =
          (‖f ((r n (s_sgn * (t / (n : ℝ))) : ℂ) *
              Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I))‖ *
            ‖h ((r n (s_sgn * (t / (n : ℝ))) : ℂ) *
              Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I))‖ ^ k n) *
          ‖((r n (s_sgn * (t / (n : ℝ))) : ℂ) *
              Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I)) ^ (n + 1)‖⁻¹ *
          ‖((s_sgn * M : ℝ) : ℂ) + Complex.I * (r n (s_sgn * (t / (n : ℝ))) : ℂ)‖ := by
        dsimp only [G]
        rw [norm_mul, norm_div, div_eq_mul_inv, norm_mul, norm_pow, norm_mul,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnorm_G]
      have hpow_le : ‖h ((r n (s_sgn * (t / (n : ℝ))) : ℂ) *
          Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I))‖ ^ k n ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) hh_le1
      calc _ ≤ ((‖f₀‖ + 1) * 1) * ((2 * Real.exp (5 / 2)) * Real.exp (-(M / 2) * t)) *
              (M + 3 / 2) := by
            gcongr
          _ = C_dom * Real.exp (-(M / 2) * t) := by dsimp only [C_dom]; ring
    · simp only [J, ht, ↓reduceIte, norm_zero]
      have hC_nn : 0 ≤ C_dom := by dsimp only [C_dom]; positivity
      exact mul_nonneg hC_nn (Real.exp_pos _).le
  have hJ_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun n : ℕ ↦ J n t) atTop (𝓝 (L_fn t)) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hmul_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * (δ / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hδ0)
    have hinv_le1 : ∀ᶠ n : ℕ in atTop, |s_sgn * (t / (n : ℝ))| ≤ 1 := by
      have ht_div0 : Tendsto (fun n : ℕ ↦ t / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      filter_upwards [ht_div0.eventually (Iio_mem_nhds zero_lt_one), eventually_ge_atTop 1] with
          n hn_lt hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      rw [abs_mul, hsgn_abs, one_mul, abs_div, abs_of_pos ht0, abs_of_pos hn_pos]
      exact hn_lt.le
    have hev_t : ∀ᶠ n : ℕ in atTop,
        t ∈ Set.Ioo (0 : ℝ) ((n : ℝ) * (δ / 2)) ∧ 3 ≤ n ∧ 1 / (n : ℝ) < M * δ / 4 ∧
        |s_sgn * (t / (n : ℝ))| ≤ 1 :=
      ((hmul_top.eventually (Filter.eventually_gt_atTop t)).and (hev_N.and hinv_le1)).mono
        fun _ ⟨hn, ⟨hn3, hn_big⟩, hle1⟩ ↦ ⟨⟨ht0, hn⟩, hn3, hn_big, hle1⟩
    let w_n : ℕ → ℂ := fun n ↦
      (r n (s_sgn * (t / (n : ℝ))) : ℂ) *
        Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I)
    have hr_tend : Tendsto (fun n : ℕ ↦ (r n (s_sgn * (t / (n : ℝ))) : ℂ)) atTop (𝓝 1) := by
      have h1n : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ) + M * (t / (n : ℝ)))
          atTop (𝓝 (1 - 0 + M * 0)) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).add
          (tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
      rw [sub_zero, mul_zero, add_zero] at h1n
      have h1n' := h1n.congr' (hev_t.mono fun n ⟨hn_oo, hn3, hn_big, _⟩ ↦
        (hgeo_mem n hn3 hn_big t ⟨hn_oo.1.le, hn_oo.2.le⟩).1.symm)
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1n'
    have hexp_tend : Tendsto (fun n : ℕ ↦
        Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 1) := by
      have hθ0 :
          Tendsto (fun n : ℕ ↦ (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
        have hdiv0 : Tendsto (fun n : ℕ ↦ t / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h0 : Tendsto (fun n : ℕ ↦ s_sgn * (t / (n : ℝ))) atTop (𝓝 0) := by
          simpa using hdiv0.const_mul s_sgn
        have h0C := (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul
          (tendsto_const_nhds (x := Complex.I))
        rw [Complex.ofReal_zero, zero_mul] at h0C
        exact h0C
      have hexp := (Complex.continuous_exp.tendsto 0).comp hθ0
      rw [Complex.exp_zero] at hexp
      exact hexp
    have hw_tend : Tendsto w_n atTop (𝓝 1) := by
      have hw := hr_tend.mul hexp_tend
      rw [one_mul] at hw
      exact hw
    have hnw_tend : Tendsto (fun n : ℕ ↦ (n : ℂ) * (w_n n - 1)) atTop
        (𝓝 (rayleighContourPath M (s_sgn * t))) := by
      have hexp_err : Tendsto (fun n : ℕ ↦
          (n : ℂ) * (Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) - 1) -
          (s_sgn * t : ℂ) * Complex.I) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have ht2 : Tendsto (fun n : ℕ ↦ t ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht2
        filter_upwards [hev_t] with n ⟨_, hn3, _, hle1⟩
        have hn_pos : (0 : ℝ) < n := by positivity
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnorm_z : ‖((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hle1
        have hb := Complex.norm_exp_sub_one_sub_id_le hnorm_z
        have hdiff_eq :
            (n : ℂ) * (Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) - 1) -
            (s_sgn * t : ℂ) * Complex.I =
            (n : ℂ) * (Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) - 1 -
              ((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
          push_cast; field_simp [hnC]
        rw [hdiff_eq, norm_mul, Complex.norm_natCast]
        calc (n : ℝ) * ‖Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) - 1 -
              ((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I‖
            ≤ (n : ℝ) * ‖((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hb hn_pos.le
          _ = t ^ 2 / (n : ℝ) := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                hsgn_abs, one_mul, abs_div, abs_of_pos ht0, abs_of_pos hn_pos, div_pow]
              field_simp [hn_pos.ne']
      have hexp_lim : Tendsto (fun n : ℕ ↦
          (n : ℂ) * (Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I) - 1))
          atTop (𝓝 ((s_sgn * t : ℂ) * Complex.I)) := by
        simpa using hexp_err.add_const ((s_sgn * t : ℂ) * Complex.I)
      have hterm1 : Tendsto (fun n : ℕ ↦
          (n : ℂ) * ((r n (s_sgn * (t / (n : ℝ))) - 1 : ℝ) : ℂ) *
            Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 (((M * |s_sgn * t| - 1 : ℝ) : ℂ) * 1)) := by
        have hconst : ∀ᶠ n : ℕ in atTop,
            (n : ℂ) * ((r n (s_sgn * (t / (n : ℝ))) - 1 : ℝ) : ℂ) =
              ((M * |s_sgn * t| - 1 : ℝ) : ℂ) := by
          filter_upwards [hev_t] with n ⟨hn_oo, hn3, hn_big, _⟩
          have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [(hgeo_mem n hn3 hn_big t ⟨hn_oo.1.le, hn_oo.2.le⟩).1, abs_mul, hsgn_abs, one_mul,
            abs_of_pos ht0]
          push_cast; field_simp [hnC]; ring
        exact (tendsto_const_nhds.congr' (EventuallyEq.symm hconst)).mul hexp_tend
      have hsum := hterm1.add hexp_lim
      have hsum_lim : ((M * |s_sgn * t| - 1 : ℝ) : ℂ) * 1 + (s_sgn * t : ℂ) * Complex.I =
          rayleighContourPath M (s_sgn * t) := by
        rw [rayleighContourPath_def]; push_cast; ring
      rw [hsum_lim] at hsum
      refine hsum.congr fun n ↦ ?_
      dsimp only [w_n]; push_cast; ring
    have hw_pow_tend : Tendsto (fun n : ℕ ↦ ((w_n n) ^ (n + 1))⁻¹) atTop
        (𝓝 (Complex.exp (-rayleighContourPath M (s_sgn * t)))) := by
      have hn_pow : Tendsto (fun n : ℕ ↦ (1 + (w_n n - 1)) ^ n) atTop
          (𝓝 (Complex.exp (rayleighContourPath M (s_sgn * t)))) :=
        tendsto_one_add_pow_var_exp_of_tendsto (k := fun n : ℕ ↦ n)
          (g := fun n : ℕ ↦ w_n n - 1) tendsto_id hnw_tend
      have hn_pow' : Tendsto (fun n : ℕ ↦ (w_n n) ^ (n + 1)) atTop
          (𝓝 (Complex.exp (rayleighContourPath M (s_sgn * t)))) := by
        have hmul := hn_pow.mul hw_tend
        rw [mul_one] at hmul
        refine hmul.congr fun n ↦ ?_
        rw [pow_succ]; ring
      simpa [Complex.exp_neg] using hn_pow'.inv₀ (Complex.exp_ne_zero _)
    have hsqrt_tend : Tendsto (fun n : ℕ ↦
        (Real.sqrt n : ℂ) * (1 - w_n n) ^ (1 / 2 : ℂ)) atTop
        (𝓝 ((-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ))) := by
      have hc := continuousAt_cpow_const (b := (1 / 2 : ℂ))
        (neg_rayleighContourPath_mem_slitPlane M (s_sgn * t))
      have ht := hc.tendsto.comp hnw_tend.neg
      refine ht.congr' (hev_t.mono fun n ⟨hn_oo, hn3, hn_big, _⟩ ↦ ?_)
      have hn_pos : (0 : ℝ) < n := by positivity
      have hmem := (hgeo_mem n hn3 hn_big t ⟨hn_oo.1.le, hn_oo.2.le⟩).2.2.2.2.1
      have hne1 : 1 - w_n n ≠ 0 := sub_ne_zero.mpr (Ne.symm hmem.2.1)
      have hmul_neg : -((n : ℂ) * (w_n n - 1)) = ((n : ℝ) : ℂ) * (1 - w_n n) := by
        simp; ring
      have hnsqrt : ((n : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt n : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hn_pos.le, ← Real.sqrt_eq_rpow]
      dsimp [Function.comp_def]
      rw [hmul_neg, ofReal_mul_cpow_of_pos hn_pos hne1, hnsqrt]
    have hk_h_err : Tendsto (fun n : ℕ ↦
        (k n : ℂ) * (h (w_n n) - (1 - (h_half : ℂ) * (1 - w_n n) ^ (1 / 2 : ℂ)))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h_bd : ∀ᶠ n : ℕ in atTop,
          ‖(k n : ℂ) * (h (w_n n) - (1 - (h_half : ℂ) * (1 - w_n n) ^ (1 / 2 : ℂ)))‖ ≤
            ((k n : ℝ) / Real.sqrt n) * C_E * ‖(n : ℂ) * (w_n n - 1)‖ / Real.sqrt n := by
        filter_upwards [hev_t] with n ⟨hn_oo, hn3, hn_big, _⟩
        have hn_pos : (0 : ℝ) < n := by positivity
        have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        obtain ⟨_, _, _, _, hmem', hdist⟩ :=
          hgeo_mem n hn3 hn_big t ⟨hn_oo.1.le, hn_oo.2.le⟩
        have hE := hE_bd _ (hsub_dom hmem') hdist
        have heq_w : ‖1 - w_n n‖ = ‖(n : ℂ) * (w_n n - 1)‖ / n := by
          rw [norm_mul, Complex.norm_natCast, norm_sub_rev]
          field_simp [hn_pos.ne']
        have heq_k : (k n : ℝ) * (C_E * (‖(n : ℂ) * (w_n n - 1)‖ / n)) =
            ((k n : ℝ) / Real.sqrt n) * C_E * ‖(n : ℂ) * (w_n n - 1)‖ / Real.sqrt n := by
          field_simp [hsqrt_pos.ne', hn_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]
        rw [norm_mul, Complex.norm_natCast]
        calc (k n : ℝ) * ‖h (w_n n) - (1 - (h_half : ℂ) * (1 - w_n n) ^ (1 / 2 : ℂ))‖
            ≤ (k n : ℝ) * (C_E * ‖1 - w_n n‖) := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
          _ = _ := by rw [heq_w, heq_k]
      have hrhs_tend : Tendsto (fun n : ℕ ↦
          ((k n : ℝ) / Real.sqrt n) * C_E * ‖(n : ℂ) * (w_n n - 1)‖ / Real.sqrt n)
          atTop (𝓝 0) := by
        have hnum := ((hk.mul_const C_E).mul hnw_tend.norm).div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        simpa using hnum
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h_bd hrhs_tend
    have hh_pow_tend : Tendsto (fun n : ℕ ↦ h (w_n n) ^ k n) atTop
        (𝓝 (Complex.exp (-((h_half * x : ℝ) : ℂ) *
          (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ)))) := by
      have hk_zeta : Tendsto (fun n : ℕ ↦
          -((h_half : ℂ) * (((k n : ℝ) / Real.sqrt n : ℝ) : ℂ)) *
            ((Real.sqrt n : ℂ) * (1 - w_n n) ^ (1 / 2 : ℂ))) atTop
          (𝓝 (-((h_half * x : ℝ) : ℂ) * (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ))) := by
        have hkC := Complex.continuous_ofReal.continuousAt.tendsto.comp hk
        have h1 := ((hkC.const_mul (h_half : ℂ)).neg).mul hsqrt_tend
        rwa [show -((h_half : ℂ) * (x : ℂ)) *
            (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ) =
            -((h_half * x : ℝ) : ℂ) *
            (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ) by push_cast; ring] at h1
      have hkg : Tendsto (fun n : ℕ ↦ (k n : ℂ) * (h (w_n n) - 1)) atTop
          (𝓝 (-((h_half * x : ℝ) : ℂ) * (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ))) := by
        have hadd := hk_zeta.add hk_h_err
        rw [add_zero] at hadd
        refine hadd.congr' (hev_t.mono fun n ⟨_, _, _, _⟩ ↦ ?_)
        have hn_pos : (0 : ℝ) < n := by positivity
        have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
        dsimp only; push_cast; field_simp [hsqrt_ne]; ring
      exact (tendsto_one_add_pow_var_exp_of_tendsto hk_top hkg).congr fun n ↦ by ring_nf
    have hf_tend : Tendsto (fun n : ℕ ↦ f (w_n n)) atTop (𝓝 f₀) := by
      refine hf_lim.comp (tendsto_nhdsWithin_iff.mpr ⟨hw_tend, ?_⟩)
      exact hev_t.mono fun n ⟨hn_oo, hn3, hn_big, _⟩ ↦
        hsub_dom (hgeo_mem n hn3 hn_big t ⟨hn_oo.1.le, hn_oo.2.le⟩).2.2.2.2.1
    have hderiv_tend : Tendsto (fun n : ℕ ↦
        (((s_sgn * M : ℝ) : ℂ) + Complex.I * (r n (s_sgn * (t / (n : ℝ))) : ℂ)) *
          Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 (rayleighContourDeriv M (s_sgn * t))) := by
      have hlim : Tendsto (fun n : ℕ ↦
          (((s_sgn * M : ℝ) : ℂ) + Complex.I * (r n (s_sgn * (t / (n : ℝ))) : ℂ)) *
            Complex.exp (((s_sgn * (t / (n : ℝ)) : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 ((((s_sgn * M : ℝ) : ℂ) + Complex.I * 1) * 1)) :=
        ((tendsto_const_nhds (x := ((s_sgn * M : ℝ) : ℂ))).add
          ((tendsto_const_nhds (x := Complex.I)).mul hr_tend)).mul hexp_tend
      have hdr : rayleighContourDeriv M (s_sgn * t) = ((s_sgn * M : ℝ) : ℂ) + Complex.I := by
        rw [rayleighContourDeriv_def]
        rcases hsgn with rfl | rfl
        · split_ifs
          · simp
          · exfalso; linarith
        · split_ifs
          · exfalso; linarith
          · push_cast; ring
      rw [show ((((s_sgn * M : ℝ) : ℂ) + Complex.I * 1) * 1 : ℂ) =
          rayleighContourDeriv M (s_sgn * t) by rw [hdr]; ring] at hlim
      exact hlim
    have hprod_tend := ((hf_tend.mul hh_pow_tend).mul hw_pow_tend).mul hderiv_tend
    have hL_eq : ((f₀ * Complex.exp (-((h_half * x : ℝ) : ℂ) *
          (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ))) *
        Complex.exp (-rayleighContourPath M (s_sgn * t))) *
        rayleighContourDeriv M (s_sgn * t) = L_fn t := by
      dsimp only [L_fn]
      calc _ = f₀ * ((Complex.exp (-((h_half * x : ℝ) : ℂ) *
            (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ)) *
            Complex.exp (-rayleighContourPath M (s_sgn * t))) *
            rayleighContourDeriv M (s_sgn * t)) := by ring
        _ = f₀ * (Complex.exp (-rayleighContourPath M (s_sgn * t) -
            ((h_half * x : ℝ) : ℂ) * (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ)) *
            rayleighContourDeriv M (s_sgn * t)) := by
            rw [← Complex.exp_add,
              show (-((h_half * x : ℝ) : ℂ) * (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ)) +
                -rayleighContourPath M (s_sgn * t) =
                -rayleighContourPath M (s_sgn * t) -
                ((h_half * x : ℝ) : ℂ) * (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ) by
              ring]
    rw [hL_eq] at hprod_tend
    refine hprod_tend.congr' (hev_t.mono fun n ⟨hn_oo, _, _, _⟩ ↦ ?_)
    simp only [J, hn_oo, ↓reduceIte, G, w_n]; ring
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ C_dom * Real.exp (-(M / 2) * t)) hJ_meas hJ_bound hbound_int hJ_lim
  rw [show (f₀ * ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-rayleighContourPath M (s_sgn * t) -
          ((h_half * x : ℝ) : ℂ) * (-rayleighContourPath M (s_sgn * t)) ^ (1 / 2 : ℂ)) *
        rayleighContourDeriv M (s_sgn * t)) =
      ∫ t in Set.Ioi (0 : ℝ), L_fn t from
    (MeasureTheory.integral_const_mul f₀ _).symm]
  exact hdct.congr' (EventuallyEq.symm hJ_int_eq)

end Combinatorics.Analytic
