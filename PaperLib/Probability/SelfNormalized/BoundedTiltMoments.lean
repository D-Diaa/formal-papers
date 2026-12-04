module

public import PaperLib.Probability.SelfNormalized.BoundedSmallDeviation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Quadratic Exponential Tilt Moment Estimates for Bounded Increments

This module proves elementary Taylor-remainder bounds and moment estimates for the quadratic
exponentially tilted measure `ν(du) ∝ exp(x u - (x^2 / 2) u^2) μ(du)` associated with a
probability measure `μ` supported on `[-(1 + x)⁻¹, (1 + x)⁻¹]` in the large-deviation regime
`6 ≤ x`:

- `ProbabilityTheory.abs_exp_sub_one_le_two_mul`,
  `ProbabilityTheory.exp_le_one_add_add_sq_of_abs_le_one`,
  `ProbabilityTheory.sq_mul_exp_abs_div_eight_le`
- `ProbabilityTheory.large_x_tilt_partition_bounds`
- `ProbabilityTheory.large_x_tilt_phi_moment_bounds`
- `ProbabilityTheory.large_x_tilt_coord_moment_bounds`
- `ProbabilityTheory.large_x_tilted_sqSum_mgf_le`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### Elementary exponential and Taylor bounds -/

private lemma exp_neg_32_le_inv_2048_tilt : Real.exp (-32) ≤ 1 / 2048 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h11 : (2048 : ℝ) ≤ Real.exp 32 := by
    calc (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
      _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) h2 11
      _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp 32 := Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h11

private lemma abs_le_of_deriv_le_const {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hd : ∀ u, HasDerivAt g (g' u) u) {t M : ℝ}
    (hbound : ∀ u ∈ Set.uIcc 0 t, |g' u| ≤ M) : |g t| ≤ M * |t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g') (s := Set.uIcc 0 t) (C := M)
    (fun u _ ↦ (hd u).hasDerivWithinAt)
    (fun u hu ↦ by simpa [Real.norm_eq_abs] using hbound u hu)
    (convex_uIcc 0 t) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  simpa [hg0, Real.norm_eq_abs, sub_zero] using h

private lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith
  nlinarith only [hsq, Real.exp_nonneg (1 / 2)]

private lemma abs_exp_sub_sq_div_two_approx {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp (t - t ^ 2 / 2) - (1 + t)| ≤ 6 * |t| ^ 3 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (u - u ^ 2 / 2) - (1 + u)
  let g' : ℝ → ℝ := fun u ↦ (1 - u) * Real.exp (u - u ^ 2 / 2) - 1
  let g'' : ℝ → ℝ := fun u ↦ (-2 * u + u ^ 2) * Real.exp (u - u ^ 2 / 2)
  have hd1 : ∀ u, HasDerivAt g (g' u) u := fun u ↦ by
    have hq : HasDerivAt (fun v : ℝ ↦ v - v ^ 2 / 2) (1 - u) u := by
      have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u := by
        simpa using (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      exact (hasDerivAt_id' u).fun_sub h2
    have hlin : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
    simpa [g, g', mul_comm] using hq.exp.fun_sub hlin
  have hd2 : ∀ u, HasDerivAt g' (g'' u) u := fun u ↦ by
    have hq : HasDerivAt (fun v : ℝ ↦ v - v ^ 2 / 2) (1 - u) u := by
      have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u := by
        simpa using (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      exact (hasDerivAt_id' u).fun_sub h2
    have h1u : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    convert (h1u.fun_mul hq.exp).fun_sub (hasDerivAt_const u (1 : ℝ)) using 1
    simp only [g'']; ring
  have hg'_bound : ∀ u, |u| ≤ 1 → |g' u| ≤ 6 * u ^ 2 := fun u hu ↦ by
    have hstep := abs_le_of_deriv_le_const (g := g') (g' := g'') (by simp [g']) hd2
      (t := u) (M := 6 * |u|) (fun v hv ↦ by
        have hvu : |v| ≤ |u| := by
          rcases Set.mem_uIcc.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
          · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
        have hv1 : |v| ≤ 1 := hvu.trans hu
        have hqv : v - v ^ 2 / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg (v - 1)]
        have hexpv : Real.exp (v - v ^ 2 / 2) ≤ 2 :=
          (Real.exp_le_exp.mpr hqv).trans exp_half_le_two
        have hpoly : |-2 * v + v ^ 2| ≤ 3 * |v| := by
          calc |-2 * v + v ^ 2| ≤ |-2 * v| + |v ^ 2| := abs_add_le _ _
            _ = 2 * |v| + |v| ^ 2 := by
                rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_pow]
            _ ≤ 2 * |v| + 1 * |v| := by nlinarith only [abs_nonneg v, hv1]
            _ = 3 * |v| := by ring
        calc |g'' v| = |-2 * v + v ^ 2| * Real.exp (v - v ^ 2 / 2) := by
              simp only [g'', abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ (3 * |v|) * 2 := mul_le_mul hpoly hexpv (Real.exp_nonneg _) (by positivity)
          _ ≤ 6 * |u| := by linarith only [hvu])
    calc |g' u| ≤ 6 * |u| * |u| := hstep
      _ = 6 * u ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hfinal := abs_le_of_deriv_le_const (g := g) (g' := g') (by simp [g]) hd1
    (t := t) (M := 6 * |t| ^ 2) (fun u hu ↦ by
      have hut : |u| ≤ |t| := by
        rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      calc |g' u| ≤ 6 * u ^ 2 := hg'_bound u (hut.trans ht)
        _ = 6 * |u| ^ 2 := by rw [sq_abs]
        _ ≤ 6 * |t| ^ 2 := by nlinarith only [abs_nonneg u, abs_nonneg t, hut])
  simpa [g, pow_succ, mul_assoc] using hfinal

private lemma abs_mul_exp_sub_sq_div_two_approx {t : ℝ} (ht : |t| ≤ 1) :
    |(t - t ^ 2 / 2) * Real.exp (t - t ^ 2 / 2) - (t + t ^ 2 / 2)| ≤ 10 * |t| ^ 3 := by
  have h1 := abs_exp_sub_sq_div_two_approx ht
  have h2 : |t ^ 2 / 2| = |t| ^ 2 / 2 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 : |t ^ 3 / 2| = |t| ^ 3 / 2 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hq : |t - t ^ 2 / 2| ≤ 3 / 2 := by
    have ha := abs_sub t (t ^ 2 / 2)
    rw [h2] at ha
    nlinarith only [ha, ht, abs_nonneg t]
  have hid : (t - t ^ 2 / 2) * Real.exp (t - t ^ 2 / 2) - (t + t ^ 2 / 2) =
      (t - t ^ 2 / 2) * (Real.exp (t - t ^ 2 / 2) - (1 + t)) - t ^ 3 / 2 := by ring
  rw [hid]
  have ha := abs_sub ((t - t ^ 2 / 2) * (Real.exp (t - t ^ 2 / 2) - (1 + t))) (t ^ 3 / 2)
  rw [abs_mul, h3] at ha
  have hprod : |t - t ^ 2 / 2| * |Real.exp (t - t ^ 2 / 2) - (1 + t)| ≤ (3 / 2) * (6 * |t| ^ 3) :=
    mul_le_mul hq h1 (abs_nonneg _) (by norm_num)
  linarith only [ha, hprod, pow_nonneg (abs_nonneg t) 3]

private lemma abs_exp_sub_sq_div_two_sub_one {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp (t - t ^ 2 / 2) - 1| ≤ 7 * |t| := by
  have h1 := abs_exp_sub_sq_div_two_approx ht
  have hsplit : Real.exp (t - t ^ 2 / 2) - 1 = (Real.exp (t - t ^ 2 / 2) - (1 + t)) + t := by ring
  rw [hsplit]
  have ha := abs_add_le (Real.exp (t - t ^ 2 / 2) - (1 + t)) t
  have hcube : |t| ^ 3 ≤ |t| := by
    have hsq : |t| ^ 2 ≤ 1 := by nlinarith only [ht, abs_nonneg t]
    nlinarith only [hsq, abs_nonneg t]
  linarith only [ha, h1, hcube]

private lemma abs_sq_mul_exp_sub_sq_div_two_approx {t : ℝ} (ht : |t| ≤ 1) :
    |(t - t ^ 2 / 2) ^ 2 * Real.exp (t - t ^ 2 / 2) - t ^ 2| ≤ 17 * |t| ^ 3 := by
  have he1 := abs_exp_sub_sq_div_two_sub_one ht
  have h2 : |t ^ 2 / 2| = |t| ^ 2 / 2 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hq2 : (t - t ^ 2 / 2) ^ 2 ≤ (9 / 4) * |t| ^ 2 := by
    have habs : |t - t ^ 2 / 2| ≤ (3 / 2) * |t| := by
      have ha := abs_sub t (t ^ 2 / 2)
      rw [h2] at ha
      nlinarith only [ha, ht, abs_nonneg t]
    calc (t - t ^ 2 / 2) ^ 2 = |t - t ^ 2 / 2| ^ 2 := (sq_abs _).symm
      _ ≤ ((3 / 2) * |t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (9 / 4) * |t| ^ 2 := by ring
  have hid : (t - t ^ 2 / 2) ^ 2 * Real.exp (t - t ^ 2 / 2) - t ^ 2 =
      (t - t ^ 2 / 2) ^ 2 * (Real.exp (t - t ^ 2 / 2) - 1) + (t ^ 4 / 4 - t ^ 3) := by ring
  rw [hid]
  have ha1 := abs_add_le ((t - t ^ 2 / 2) ^ 2 * (Real.exp (t - t ^ 2 / 2) - 1)) (t ^ 4 / 4 - t ^ 3)
  have hmul : |(t - t ^ 2 / 2) ^ 2 * (Real.exp (t - t ^ 2 / 2) - 1)| =
      (t - t ^ 2 / 2) ^ 2 * |Real.exp (t - t ^ 2 / 2) - 1| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  rw [hmul] at ha1
  have hrem : |t ^ 4 / 4 - t ^ 3| ≤ |t| ^ 4 / 4 + |t| ^ 3 := by
    have ha := abs_sub (t ^ 4 / 4) (t ^ 3)
    have h4 : |t ^ 4 / 4| = |t| ^ 4 / 4 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [h4, abs_pow] at ha
    exact ha
  have hprod : (t - t ^ 2 / 2) ^ 2 * |Real.exp (t - t ^ 2 / 2) - 1| ≤
      ((9 / 4) * |t| ^ 2) * (7 * |t|) :=
    mul_le_mul hq2 he1 (abs_nonneg _) (by positivity)
  have h43 : |t| ^ 4 ≤ |t| ^ 3 := by
    have h3nn : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
    have h4eq : |t| ^ 4 = |t| * |t| ^ 3 := by ring
    nlinarith only [ht, h3nn, h4eq]
  linarith only [ha1, hrem, hprod, h43]

private lemma abs_t_sq_mul_exp_sub_sq_div_two_approx {t : ℝ} (ht : |t| ≤ 1) :
    |t ^ 2 * Real.exp (t - t ^ 2 / 2) - t ^ 2| ≤ 7 * |t| ^ 3 := by
  have he1 := abs_exp_sub_sq_div_two_sub_one ht
  rw [show t ^ 2 * Real.exp (t - t ^ 2 / 2) - t ^ 2 = t ^ 2 * (Real.exp (t - t ^ 2 / 2) - 1) by
    ring, abs_mul, abs_of_nonneg (sq_nonneg t)]
  calc t ^ 2 * |Real.exp (t - t ^ 2 / 2) - 1| ≤ t ^ 2 * (7 * |t|) :=
        mul_le_mul_of_nonneg_left he1 (sq_nonneg t)
    _ = 7 * |t| ^ 3 := by rw [← sq_abs t]; ring

private lemma one_sub_mul_le_pow_real {t : ℝ} (ht1 : t ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hnn : 0 ≤ 1 - t := by linarith
    calc 1 - ((k + 1 : ℕ) : ℝ) * t = (1 - (k : ℝ) * t) * (1 - t) - (k : ℝ) * t ^ 2 := by
          push_cast; ring
      _ ≤ (1 - (k : ℝ) * t) * (1 - t) := by
          have : 0 ≤ (k : ℝ) * t ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)
          linarith only [this]
      _ ≤ (1 - t) ^ k * (1 - t) := mul_le_mul_of_nonneg_right ih hnn
      _ = (1 - t) ^ (k + 1) := (pow_succ (1 - t) k).symm

public section

/-- Quadratic upper bound `exp t ≤ 1 + t + t ^ 2` for `|t| ≤ 1`. -/
theorem exp_le_one_add_add_sq_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have h : |Real.exp t - (1 + t + t ^ 2 / 2)| ≤ |t| ^ 3 * 4 / 18 := by
    have h0 := Real.exp_bound (x := t) (n := 3) ht (by norm_num)
    have hsum : ∑ m ∈ Finset.range 3, t ^ m / (Nat.factorial m : ℝ) = 1 + t + t ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hrhs :
        |t| ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * ((3 : ℕ) : ℝ))) =
          |t| ^ 3 * 4 / 18 := by
      norm_num [Nat.factorial]; ring
    rw [hsum, hrhs] at h0
    exact h0
  have hupper := (abs_le.mp h).2
  have hcube : |t| ^ 3 ≤ t ^ 2 := by
    rw [← sq_abs t]; nlinarith only [sq_nonneg |t|, abs_nonneg t, ht]
  have hnn : 0 ≤ t ^ 2 := sq_nonneg t
  linarith only [hupper, hcube, hnn]

/-- Linear error bound `|exp t - 1| ≤ 2 * |t|` for `|t| ≤ 1`. -/
theorem abs_exp_sub_one_le_two_mul {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - 1| ≤ 2 * |t| := by
  have h := Real.exp_bound (x := t) (n := 1) ht (by norm_num)
  simp [Nat.factorial] at h
  linarith only [h]

/-- Pointwise dominance `u^2 * exp(|u|/8) ≤ 260 * (exp(u/4) + exp(-u/4) - 2)` for all `u : ℝ`. -/
theorem sq_mul_exp_abs_div_eight_le (u : ℝ) :
    u ^ 2 * Real.exp (|u| / 8) ≤ 260 * (Real.exp (u / 4) + Real.exp (-u / 4) - 2) := by
  set v := |u| / 8
  have hv : 0 ≤ v := by positivity
  have h1 : Real.exp (u / 4) + Real.exp (-u / 4) = Real.exp (2 * v) + Real.exp (-(2 * v)) := by
    rcases le_total 0 u with hu | hu
    · have : 2 * v = u / 4 := by simp [v, abs_of_nonneg hu]; ring
      rw [this, neg_div]
    · have : 2 * v = -u / 4 := by simp [v, abs_of_nonpos hu]; ring
      rw [this, add_comm, neg_div, neg_neg]
  rw [h1]
  have hu2 : u ^ 2 = 64 * v ^ 2 := by
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ = 64 * (|u| / 8) ^ 2 := by ring
  rw [hu2]
  by_cases hv1 : v ≤ 1
  · have hexpv : Real.exp v ≤ 3 :=
      (Real.exp_le_exp.mpr hv1).trans (by linarith [Real.exp_one_lt_d9])
    have hdiff : 2 * v ^ 2 ≤ Real.exp (2 * v) + Real.exp (-(2 * v)) - 2 := by
      have hpos : 1 + 2 * v + (2 * v) ^ 2 / 2 ≤ Real.exp (2 * v) := by
        simpa [Finset.sum_range_succ, Nat.factorial] using
          Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * v) 3
      have hneg : 1 - 2 * v ≤ Real.exp (-(2 * v)) := by
        linarith [Real.add_one_le_exp (-(2 * v))]
      linarith only [hpos, hneg]
    calc 64 * v ^ 2 * Real.exp v ≤ 64 * v ^ 2 * 3 := by nlinarith only [sq_nonneg v, hexpv]
      _ = 192 * v ^ 2 := by ring
      _ ≤ 260 * (2 * v ^ 2) := by nlinarith only [sq_nonneg v]
      _ ≤ 260 * (Real.exp (2 * v) + Real.exp (-(2 * v)) - 2) := by linarith only [hdiff]
  · push Not at hv1
    have hsq : v ^ 2 ≤ 2 * Real.exp v := by
      have h3 : 1 + v + v ^ 2 / 2 ≤ Real.exp v := by
        simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hv 3
      nlinarith only [h3, hv]
    have he2 : Real.exp (2 * v) = Real.exp v * Real.exp v := by
      rw [← Real.exp_add]; congr 1; ring
    have hev_ge : 2 ≤ Real.exp v :=
      (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hv1.le)
    have hhalf : Real.exp (2 * v) / 2 ≤ Real.exp (2 * v) + Real.exp (-(2 * v)) - 2 := by
      have hge4 : 4 ≤ Real.exp (2 * v) := by rw [he2]; nlinarith only [hev_ge]
      linarith only [hge4, Real.exp_pos (-(2 * v))]
    calc 64 * v ^ 2 * Real.exp v ≤ 64 * (2 * Real.exp v) * Real.exp v := by
          nlinarith only [hsq, Real.exp_pos v]
      _ = 128 * Real.exp (2 * v) := by rw [he2]; ring
      _ ≤ 260 * (Real.exp (2 * v) / 2) := by nlinarith only [Real.exp_pos (2 * v)]
      _ ≤ 260 * (Real.exp (2 * v) + Real.exp (-(2 * v)) - 2) := by linarith only [hhalf]

end

/-! ### Quadratic exponential tilt helper lemmas (`6 ≤ x`) -/

private lemma quadTilt_props {x : ℝ} (hx : 6 ≤ x) :
    let φ : ℝ → ℝ := fun u ↦ if |u| ≤ (1 + x)⁻¹ then x * u - (x ^ 2 / 2) * u ^ 2 else 0
    Measurable φ ∧ (∀ u, |φ u| ≤ 3 / 2) ∧ (∀ u, φ u ≤ 1 / 2) := by
  intro φ
  have hx_pos : 0 < x := by linarith only [hx]
  have h1x_pos : 0 < 1 + x := by linarith only [hx]
  refine ⟨?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      ((measurable_const.mul measurable_id).sub (measurable_const.mul (measurable_id.pow_const 2)))
      measurable_const
  · intro u
    dsimp only [φ]
    split_ifs with hu
    · have hxu : |x * u| ≤ 1 := by
        rw [abs_mul, abs_of_pos hx_pos]
        calc x * |u| ≤ x * (1 + x)⁻¹ := mul_le_mul_of_nonneg_left hu hx_pos.le
          _ = x / (1 + x) := by rw [div_eq_mul_inv]
          _ ≤ 1 := by rw [div_le_one h1x_pos]; linarith only [hx]
      have hsq : |(x * u) ^ 2 / 2| = |x * u| ^ 2 / 2 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have heq : x * u - (x ^ 2 / 2) * u ^ 2 = (x * u) - (x * u) ^ 2 / 2 := by ring
      rw [heq]
      have ha := abs_sub (x * u) ((x * u) ^ 2 / 2)
      rw [hsq] at ha
      nlinarith only [ha, hxu, abs_nonneg (x * u)]
    · norm_num
  · intro u
    dsimp only [φ]
    split_ifs
    · have h1 : x * u - (x ^ 2 / 2) * u ^ 2 = 1 / 2 - (x * u - 1) ^ 2 / 2 := by ring
      nlinarith only [h1, sq_nonneg (x * u - 1)]
    · norm_num

private lemma quadTilt_ae_supp {μ : Measure ℝ} {x : ℝ} (hx : 6 ≤ x)
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹) :
    ∀ᵐ u ∂μ, |x * u| ≤ 1 ∧
      (if |u| ≤ (1 + x)⁻¹ then x * u - (x ^ 2 / 2) * u ^ 2 else 0) =
        x * u - (x * u) ^ 2 / 2 := by
  have hx_pos : 0 < x := by linarith only [hx]
  have h1x_pos : 0 < 1 + x := by linarith only [hx]
  have hx_div1 : x / (1 + x) ≤ 1 := by rw [div_le_one h1x_pos]; linarith only [hx]
  exact hsupp.mono fun u hu ↦ by
    have hxu : |x * u| ≤ 1 := by
      rw [abs_mul, abs_of_pos hx_pos]
      calc x * |u| ≤ x * (1 + x)⁻¹ := mul_le_mul_of_nonneg_left hu hx_pos.le
        _ = x / (1 + x) := by rw [div_eq_mul_inv]
        _ ≤ 1 := hx_div1
    refine ⟨hxu, ?_⟩
    split_ifs
    ring

private lemma bounded_integrable_powers {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ a) :
    Integrable (fun u : ℝ ↦ u) μ ∧ Integrable (fun u : ℝ ↦ u ^ 2) μ ∧
      Integrable (fun u : ℝ ↦ |u| ^ 3) μ ∧ Integrable (fun u : ℝ ↦ u ^ 4) μ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Integrable.of_bound aestronglyMeasurable_id a
      (hsupp.mono fun u hu ↦ by rwa [Real.norm_eq_abs])
  · exact Integrable.of_bound (continuous_id.pow 2).aestronglyMeasurable (a ^ 2)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 2)
  · exact Integrable.of_bound (continuous_abs.pow 3).aestronglyMeasurable (a ^ 3)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 3)
  · exact Integrable.of_bound (continuous_id.pow 4).aestronglyMeasurable (a ^ 4)
      (hsupp.mono fun u hu ↦ by
        have h4 : u ^ 4 = |u| ^ 4 := by
          calc u ^ 4 = (u ^ 2) ^ 2 := by ring
            _ = (|u| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |u| ^ 4 := by ring
        rw [Real.norm_of_nonneg (by positivity), h4]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 4)

private lemma half_le_of_abs_sub_one_le_div {n : ℕ} (hn : 1 ≤ n) {R Z : ℝ}
    (hR0 : 0 < R) (hR_2048 : R ≤ 1 / 2048) (hZ_diff : |Z - 1| ≤ 14 * R / (n : ℝ)) :
    (1 : ℝ) / 2 ≤ Z := by
  have h1 : |Z - 1| ≤ 14 * R :=
    hZ_diff.trans (div_le_self (by positivity) (by exact_mod_cast hn))
  linarith only [(abs_le.mp h1).1, hR_2048]

public section

/-- Partition function bounds for the quadratic exponential tilt `φ(u) = x u - (x^2/2) u^2`
on `[-(1 + x)⁻¹, (1 + x)⁻¹]` in the large-deviation regime `6 ≤ x`. -/
theorem large_x_tilt_partition_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {x R : ℝ} (hx : 6 ≤ x) (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹)
    (hm1 : (n : ℝ) * |∫ u, u ∂μ| ≤ 2 * R / (1 + x))
    (hm3 : (n : ℝ) * (∫ u, |u| ^ 3 ∂μ) ≤ 2 * R / (1 + x) ^ 3) :
    let φ : ℝ → ℝ := fun u ↦ if |u| ≤ (1 + x)⁻¹ then x * u - (x ^ 2 / 2) * u ^ 2 else 0
    let Z : ℝ := ∫ u, Real.exp (φ u) ∂μ
    |Z - 1| ≤ 14 * R / (n : ℝ) ∧ |Z ^ n - 1| ≤ 28 * R := by
  intro φ Z
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048_tilt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_pos : 0 < x := by linarith only [hx]
  have h1x_pos : 0 < 1 + x := by linarith only [hx]
  obtain ⟨hφ_meas, _, hφ_le_half⟩ := quadTilt_props hx
  obtain ⟨hint1, _, hint3_abs, _⟩ := bounded_integrable_powers hsupp
  have hexp_int : Integrable (fun u : ℝ ↦ Real.exp (φ u)) μ :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hφ_meas).aestronglyMeasurable 2
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact (Real.exp_le_exp.mpr (hφ_le_half u)).trans exp_half_le_two)
  set m1 := ∫ u, u ∂μ
  set m3 := ∫ u, |u| ^ 3 ∂μ
  have hx_div1 : x / (1 + x) ≤ 1 := by rw [div_le_one h1x_pos]; linarith only [hx]
  have hx_div3 : x ^ 3 / (1 + x) ^ 3 ≤ 1 := by
    rw [← div_pow]; exact pow_le_one₀ (by positivity) hx_div1
  have hnx3_m3 : (n : ℝ) * (x ^ 3 * m3) ≤ 2 * R := by
    calc (n : ℝ) * (x ^ 3 * m3) = x ^ 3 * ((n : ℝ) * m3) := by ring
      _ ≤ x ^ 3 * (2 * R / (1 + x) ^ 3) := mul_le_mul_of_nonneg_left hm3 (by positivity)
      _ = 2 * R * (x ^ 3 / (1 + x) ^ 3) := by ring
      _ ≤ 2 * R := mul_le_of_le_one_right (by positivity) hx_div3
  have hnx_m1 : (n : ℝ) * (x * |m1|) ≤ 2 * R := by
    calc (n : ℝ) * (x * |m1|) = x * ((n : ℝ) * |m1|) := by ring
      _ ≤ x * (2 * R / (1 + x)) := mul_le_mul_of_nonneg_left hm1 hx_pos.le
      _ = 2 * R * (x / (1 + x)) := by ring
      _ ≤ 2 * R := mul_le_of_le_one_right (by positivity) hx_div1
  have hsupp_xu := quadTilt_ae_supp hx hsupp
  have hZ_diff : |Z - 1| ≤ 14 * R / (n : ℝ) := by
    have hdiff_eq : Z - 1 - x * m1 = ∫ u, (Real.exp (φ u) - (1 + x * u)) ∂μ := by
      have hlin : Integrable (fun u : ℝ ↦ 1 + x * u) μ :=
        (integrable_const (1 : ℝ)).add (hint1.const_mul x)
      rw [integral_sub hexp_int hlin, integral_add (integrable_const (1 : ℝ)) (hint1.const_mul x),
        integral_const, probReal_univ, one_smul, integral_const_mul]
      ring
    have hpt : ∀ᵐ u ∂μ, |Real.exp (φ u) - (1 + x * u)| ≤ 6 * x ^ 3 * |u| ^ 3 :=
      hsupp_xu.mono fun u ⟨hxu, hφu⟩ ↦ by
        dsimp only [φ]; rw [hφu]
        have h := abs_exp_sub_sq_div_two_approx hxu
        rw [abs_mul, abs_of_pos hx_pos] at h
        have hrhs : 6 * (x * |u|) ^ 3 = 6 * x ^ 3 * |u| ^ 3 := by ring
        linarith only [h, hrhs]
    have hrem : |Z - 1 - x * m1| ≤ 6 * x ^ 3 * m3 := by
      rw [hdiff_eq]
      have h1 : ‖∫ u, (Real.exp (φ u) - (1 + x * u)) ∂μ‖ ≤
          ∫ u, ‖Real.exp (φ u) - (1 + x * u)‖ ∂μ := norm_integral_le_integral_norm _
      simp only [Real.norm_eq_abs] at h1
      have hlint : Integrable (fun u : ℝ ↦ |Real.exp (φ u) - (1 + x * u)|) μ :=
        (hexp_int.sub ((integrable_const (1 : ℝ)).add (hint1.const_mul x))).norm
      have hmono := integral_mono_ae hlint (hint3_abs.const_mul (6 * x ^ 3)) hpt
      rw [integral_const_mul] at hmono
      exact h1.trans hmono
    have hnZ : (n : ℝ) * |Z - 1| ≤ 14 * R := by
      have htri : |Z - 1| ≤ |Z - 1 - x * m1| + x * |m1| := by
        have h := abs_add_le (Z - 1 - x * m1) (x * m1)
        rw [sub_add_cancel, abs_mul, abs_of_pos hx_pos] at h
        exact h
      calc (n : ℝ) * |Z - 1| ≤ (n : ℝ) * (6 * x ^ 3 * m3 + x * |m1|) :=
            mul_le_mul_of_nonneg_left (htri.trans (add_le_add hrem le_rfl)) hn_pos.le
        _ = 6 * ((n : ℝ) * (x ^ 3 * m3)) + (n : ℝ) * (x * |m1|) := by ring
        _ ≤ 6 * (2 * R) + 2 * R := by linarith only [hnx3_m3, hnx_m1]
        _ = 14 * R := by ring
    exact (le_div_iff₀ hn_pos).mpr (by linarith only [hnZ])
  have hZ_ge_half : (1 : ℝ) / 2 ≤ Z := half_le_of_abs_sub_one_le_div hn hR0 hR_2048 hZ_diff
  have hZ_pos : 0 < Z := by linarith only [hZ_ge_half]
  have hZn_diff : |Z ^ n - 1| ≤ 28 * R := by
    have hupper : Z ^ n ≤ 1 + 28 * R := by
      have hZ_le : Z ≤ Real.exp (14 * R / (n : ℝ)) := by
        have h1 := (abs_le.mp hZ_diff).2
        linarith only [h1, Real.add_one_le_exp (14 * R / (n : ℝ))]
      have hpow : Z ^ n ≤ Real.exp (14 * R) := by
        calc Z ^ n ≤ (Real.exp (14 * R / (n : ℝ))) ^ n := pow_le_pow_left₀ hZ_pos.le hZ_le n
          _ = Real.exp ((n : ℝ) * (14 * R / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp (14 * R) := by congr 1; field_simp
      have he14 : Real.exp (14 * R) ≤ 1 + 28 * R := by
        have h1 : |14 * R| ≤ 1 := by
          rw [abs_of_pos (by positivity)]; linarith only [hR_2048]
        have h2 := abs_exp_sub_one_le_two_mul h1
        have h2' := (abs_le.mp h2).2
        rw [abs_of_pos (by positivity)] at h2'
        linarith only [h2']
      exact hpow.trans he14
    have hlower : 1 - 28 * R ≤ Z ^ n := by
      have h1 : 1 - 14 * R / (n : ℝ) ≤ Z := by linarith only [(abs_le.mp hZ_diff).1]
      have ht_le1 : 14 * R / (n : ℝ) ≤ 1 := by
        have : 14 * R / (n : ℝ) ≤ 14 * R :=
          div_le_self (by positivity) (by exact_mod_cast hn)
        linarith only [this, hR_2048]
      have hbern : 1 - (n : ℝ) * (14 * R / (n : ℝ)) ≤ (1 - 14 * R / (n : ℝ)) ^ n :=
        one_sub_mul_le_pow_real ht_le1 n
      have hpow : (1 - 14 * R / (n : ℝ)) ^ n ≤ Z ^ n :=
        pow_le_pow_left₀ (by linarith only [ht_le1]) h1 n
      have hsimp : (n : ℝ) * (14 * R / (n : ℝ)) = 14 * R := by field_simp
      rw [hsimp] at hbern
      linarith only [hbern, hpow, hR0]
    exact abs_le.mpr ⟨by linarith only [hlower], by linarith only [hupper]⟩
  exact ⟨hZ_diff, hZn_diff⟩

/-- Mean, variance, and third central moment bounds for `φ(u) = x u - (x^2/2) u^2` under the
quadratic exponentially tilted probability measure `ν`. -/
theorem large_x_tilt_phi_moment_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {x R : ℝ} (hx : 6 ≤ x) (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    (hcube : (1 + x) ^ 6 ≤ 32 * (n : ℝ) * R ^ 2)
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹)
    (hm1 : (n : ℝ) * |∫ u, u ∂μ| ≤ 2 * R / (1 + x))
    (hm2 : |(n : ℝ) * (∫ u, u ^ 2 ∂μ) - 1| ≤ 2 * R / (1 + x) ^ 2)
    (hm3 : (n : ℝ) * (∫ u, |u| ^ 3 ∂μ) ≤ 2 * R / (1 + x) ^ 3)
    (hZ_diff : |(∫ u, Real.exp (if |u| ≤ (1 + x)⁻¹ then x * u - (x ^ 2 / 2) * u ^ 2 else 0) ∂μ) -
      1| ≤ 14 * R / (n : ℝ)) :
    let φ : ℝ → ℝ := fun u ↦ if |u| ≤ (1 + x)⁻¹ then x * u - (x ^ 2 / 2) * u ^ 2 else 0
    let Z : ℝ := ∫ u, Real.exp (φ u) ∂μ
    let ν : Measure ℝ := μ.withDensity fun u ↦ ENNReal.ofReal (Real.exp (φ u) / Z)
    |(n : ℝ) * ν[φ] - x ^ 2 / 2| ≤ 47 * R ∧
      |(n : ℝ) * Var[φ; ν] - x ^ 2| ≤ 74 * R ∧
      (n : ℝ) * (∫ u, |φ u - ν[φ]| ^ 3 ∂ν) ≤ 112 * R := by
  intro φ Z ν
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048_tilt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_pos : 0 < x := by linarith only [hx]
  have h1x_pos : 0 < 1 + x := by linarith only [hx]
  have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx]
  set a := (1 + x)⁻¹
  obtain ⟨hφ_meas, hφ_bd, hφ_le_half⟩ := quadTilt_props hx
  have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_expTilted hφ_meas hφ_bd
  have hν_supp : ∀ᵐ u ∂ν, |u| ≤ a := withDensity_absolutelyContinuous μ _ hsupp
  obtain ⟨hint1, hint2, hint3_abs, _⟩ := bounded_integrable_powers hsupp
  set m1 := ∫ u, u ∂μ
  set m2 := ∫ u, u ^ 2 ∂μ
  set m3 := ∫ u, |u| ^ 3 ∂μ
  have hx_div1 : x / (1 + x) ≤ 1 := by rw [div_le_one h1x_pos]; linarith only [hx]
  have hx_div2 : x ^ 2 / (1 + x) ^ 2 ≤ 1 := by
    rw [← div_pow]; exact pow_le_one₀ (by positivity) hx_div1
  have hx_div3 : x ^ 3 / (1 + x) ^ 3 ≤ 1 := by
    rw [← div_pow]; exact pow_le_one₀ (by positivity) hx_div1
  have hnx3_m3 : (n : ℝ) * (x ^ 3 * m3) ≤ 2 * R := by
    calc (n : ℝ) * (x ^ 3 * m3) = x ^ 3 * ((n : ℝ) * m3) := by ring
      _ ≤ x ^ 3 * (2 * R / (1 + x) ^ 3) := mul_le_mul_of_nonneg_left hm3 (by positivity)
      _ = 2 * R * (x ^ 3 / (1 + x) ^ 3) := by ring
      _ ≤ 2 * R := mul_le_of_le_one_right (by positivity) hx_div3
  have hnx_m1 : (n : ℝ) * (x * |m1|) ≤ 2 * R := by
    calc (n : ℝ) * (x * |m1|) = x * ((n : ℝ) * |m1|) := by ring
      _ ≤ x * (2 * R / (1 + x)) := mul_le_mul_of_nonneg_left hm1 hx_pos.le
      _ = 2 * R * (x / (1 + x)) := by ring
      _ ≤ 2 * R := mul_le_of_le_one_right (by positivity) hx_div1
  have hnx2_m2 : |(n : ℝ) * (x ^ 2 * m2) - x ^ 2| ≤ 2 * R := by
    have h1 : (n : ℝ) * (x ^ 2 * m2) - x ^ 2 = x ^ 2 * ((n : ℝ) * m2 - 1) := by ring
    rw [h1, abs_mul, abs_of_pos (sq_pos_of_pos hx_pos)]
    calc x ^ 2 * |(n : ℝ) * m2 - 1| ≤ x ^ 2 * (2 * R / (1 + x) ^ 2) :=
          mul_le_mul_of_nonneg_left hm2 (sq_nonneg x)
      _ = 2 * R * (x ^ 2 / (1 + x) ^ 2) := by ring
      _ ≤ 2 * R := mul_le_of_le_one_right (by positivity) hx_div2
  have hsupp_xu := quadTilt_ae_supp hx hsupp
  have hZ_ge_half : (1 : ℝ) / 2 ≤ Z := half_le_of_abs_sub_one_le_div hn hR0 hR_2048 hZ_diff
  have hZ_pos : 0 < Z := by linarith only [hZ_ge_half]
  have hx2_div_n : x ^ 2 / (n : ℝ) ≤ 32 * R ^ 2 := by
    have h1 : x ^ 2 ≤ (1 + x) ^ 6 :=
      (pow_le_pow_left₀ hx_pos.le (by linarith only [hx]) 2).trans
        (pow_le_pow_right₀ h1x_ge1 (by norm_num))
    rw [div_le_iff₀ hn_pos]; linarith only [h1, hcube]
  have hx4_div_n : x ^ 4 / (n : ℝ) ≤ 32 * R ^ 2 := by
    have h1 : x ^ 4 ≤ (1 + x) ^ 6 :=
      (pow_le_pow_left₀ hx_pos.le (by linarith only [hx]) 4).trans
        (pow_le_pow_right₀ h1x_ge1 (by norm_num))
    rw [div_le_iff₀ hn_pos]; linarith only [h1, hcube]
  have hx6_div_n : x ^ 6 / (n : ℝ) ≤ 32 * R ^ 2 := by
    have h1 : x ^ 6 ≤ (1 + x) ^ 6 := pow_le_pow_left₀ hx_pos.le (by linarith only [hx]) 6
    rw [div_le_iff₀ hn_pos]; linarith only [h1, hcube]
  -- 1. First moment `|n * ν[φ] - x^2 / 2| ≤ 47 * R`
  have hφ_exp_int : Integrable (fun u : ℝ ↦ Real.exp (φ u) * φ u) μ :=
    Integrable.of_bound
      ((Real.continuous_exp.measurable.comp hφ_meas).mul hφ_meas).aestronglyMeasurable 3
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : Real.exp (φ u) ≤ 2 :=
          (Real.exp_le_exp.mpr (hφ_le_half u)).trans exp_half_le_two
        have h2 := hφ_bd u
        nlinarith only [h1, h2, Real.exp_nonneg (φ u), abs_nonneg (φ u)])
  have hmφ_eq : ν[φ] = (∫ u, Real.exp (φ u) * φ u ∂μ) / Z :=
    integral_expTilted hφ_meas hφ_bd φ
  have hnmφ_diff : |(n : ℝ) * ν[φ] - x ^ 2 / 2| ≤ 47 * R := by
    set J1 := ∫ u, Real.exp (φ u) * φ u ∂μ
    have hJ1_diff : |(n : ℝ) * J1 - x ^ 2 / 2| ≤ 23 * R := by
      have hdiff_eq : J1 - (x * m1 + (x ^ 2 / 2) * m2) =
          ∫ u, (Real.exp (φ u) * φ u - (x * u + (x ^ 2 / 2) * u ^ 2)) ∂μ := by
        have hlin : Integrable (fun u : ℝ ↦ x * u + (x ^ 2 / 2) * u ^ 2) μ :=
          (hint1.const_mul x).add (hint2.const_mul (x ^ 2 / 2))
        rw [integral_sub hφ_exp_int hlin, integral_add (hint1.const_mul x) (hint2.const_mul _),
          integral_const_mul, integral_const_mul]
      have hpt : ∀ᵐ u ∂μ, |Real.exp (φ u) * φ u - (x * u + (x ^ 2 / 2) * u ^ 2)| ≤
          10 * x ^ 3 * |u| ^ 3 :=
        hsupp_xu.mono fun u ⟨hxu, hφu⟩ ↦ by
          have heq : Real.exp (φ u) * φ u - (x * u + (x ^ 2 / 2) * u ^ 2) =
              (x * u - (x * u) ^ 2 / 2) * Real.exp (x * u - (x * u) ^ 2 / 2) -
                (x * u + (x * u) ^ 2 / 2) := by dsimp only [φ]; rw [hφu]; ring
          rw [heq]
          have h := abs_mul_exp_sub_sq_div_two_approx hxu
          rw [abs_mul, abs_of_pos hx_pos] at h
          have hrhs : 10 * (x * |u|) ^ 3 = 10 * x ^ 3 * |u| ^ 3 := by ring
          linarith only [h, hrhs]
      have hrem : |J1 - (x * m1 + (x ^ 2 / 2) * m2)| ≤ 10 * x ^ 3 * m3 := by
        rw [hdiff_eq]
        have h1 : ‖∫ u, (Real.exp (φ u) * φ u - (x * u + (x ^ 2 / 2) * u ^ 2)) ∂μ‖ ≤
            ∫ u, ‖Real.exp (φ u) * φ u - (x * u + (x ^ 2 / 2) * u ^ 2)‖ ∂μ :=
          norm_integral_le_integral_norm _
        simp only [Real.norm_eq_abs] at h1
        have hlint : Integrable
            (fun u : ℝ ↦ |Real.exp (φ u) * φ u - (x * u + (x ^ 2 / 2) * u ^ 2)|) μ :=
          (hφ_exp_int.sub ((hint1.const_mul x).add (hint2.const_mul _))).norm
        have hmono := integral_mono_ae hlint (hint3_abs.const_mul (10 * x ^ 3)) hpt
        rw [integral_const_mul] at hmono
        exact h1.trans hmono
      have hsplit : (n : ℝ) * J1 - x ^ 2 / 2 =
          (n : ℝ) * (J1 - (x * m1 + (x ^ 2 / 2) * m2)) + (n : ℝ) * (x * m1) +
            ((n : ℝ) * (x ^ 2 * m2) - x ^ 2) / 2 := by ring
      rw [hsplit]
      have h12 := abs_add_le
        ((n : ℝ) * (J1 - (x * m1 + (x ^ 2 / 2) * m2)) + (n : ℝ) * (x * m1))
        (((n : ℝ) * (x ^ 2 * m2) - x ^ 2) / 2)
      have h1 := abs_add_le
        ((n : ℝ) * (J1 - (x * m1 + (x ^ 2 / 2) * m2))) ((n : ℝ) * (x * m1))
      rw [abs_mul, abs_of_pos hn_pos, abs_mul, abs_of_pos hn_pos, abs_mul,
        abs_of_pos hx_pos] at h1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h12
      have hrem_n : (n : ℝ) * |J1 - (x * m1 + (x ^ 2 / 2) * m2)| ≤ 20 * R := by
        calc (n : ℝ) * |J1 - (x * m1 + (x ^ 2 / 2) * m2)|
            ≤ (n : ℝ) * (10 * x ^ 3 * m3) := mul_le_mul_of_nonneg_left hrem hn_pos.le
          _ = 10 * ((n : ℝ) * (x ^ 3 * m3)) := by ring
          _ ≤ 10 * (2 * R) := by linarith only [hnx3_m3]
          _ = 20 * R := by ring
      linarith only [h12, h1, hrem_n, hnx_m1, hnx2_m2]
    have hquot : (n : ℝ) * ν[φ] - x ^ 2 / 2 =
        ((n : ℝ) * J1 - x ^ 2 / 2 - (x ^ 2 / 2) * (Z - 1)) / Z := by
      rw [hmφ_eq]; field_simp [hZ_pos.ne']; ring
    rw [hquot, abs_div, abs_of_pos hZ_pos]
    have hnum : |(n : ℝ) * J1 - x ^ 2 / 2 - (x ^ 2 / 2) * (Z - 1)| ≤ 23.5 * R := by
      have ha := abs_sub ((n : ℝ) * J1 - x ^ 2 / 2) ((x ^ 2 / 2) * (Z - 1))
      rw [abs_mul, abs_of_pos (by positivity : 0 < x ^ 2 / 2)] at ha
      have h2 : (x ^ 2 / 2) * |Z - 1| ≤ 0.5 * R := by
        calc (x ^ 2 / 2) * |Z - 1| ≤ (x ^ 2 / 2) * (14 * R / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hZ_diff (by positivity)
          _ = 7 * R * (x ^ 2 / (n : ℝ)) := by ring
          _ ≤ 7 * R * (32 * R ^ 2) := mul_le_mul_of_nonneg_left hx2_div_n (by positivity)
          _ = 224 * R ^ 3 := by ring
          _ ≤ 0.5 * R := by
              have hR2 : R ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := pow_le_pow_left₀ hR0.le hR_2048 2
              nlinarith only [hR0, hR2]
      linarith only [ha, hJ1_diff, h2]
    calc |(n : ℝ) * J1 - x ^ 2 / 2 - (x ^ 2 / 2) * (Z - 1)| / Z
        ≤ (23.5 * R) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hZ_ge_half
      _ = 47 * R := by ring
  -- 2. Second moment and variance `|n * Var[φ; ν] - x^2| ≤ 74 * R`
  have hφ2_exp_int : Integrable (fun u : ℝ ↦ Real.exp (φ u) * φ u ^ 2) μ :=
    Integrable.of_bound
      ((Real.continuous_exp.measurable.comp hφ_meas).mul
        (hφ_meas.pow_const 2)).aestronglyMeasurable 5
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
        have h1 : Real.exp (φ u) ≤ 2 :=
          (Real.exp_le_exp.mpr (hφ_le_half u)).trans exp_half_le_two
        have h2 : φ u ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd u) 2
        nlinarith only [h1, h2, Real.exp_nonneg (φ u), sq_nonneg (φ u)])
  have hmφ2_eq : ∫ u, φ u ^ 2 ∂ν = (∫ u, Real.exp (φ u) * φ u ^ 2 ∂μ) / Z :=
    integral_expTilted hφ_meas hφ_bd (fun u ↦ φ u ^ 2)
  have hnmφ2_diff : |(n : ℝ) * (∫ u, φ u ^ 2 ∂ν) - x ^ 2| ≤ 73 * R := by
    set J2 := ∫ u, Real.exp (φ u) * φ u ^ 2 ∂μ
    have hJ2_diff : |(n : ℝ) * J2 - x ^ 2| ≤ 36 * R := by
      have hdiff_eq : J2 - x ^ 2 * m2 = ∫ u, (Real.exp (φ u) * φ u ^ 2 - x ^ 2 * u ^ 2) ∂μ := by
        rw [integral_sub hφ2_exp_int (hint2.const_mul (x ^ 2)), integral_const_mul]
      have hpt : ∀ᵐ u ∂μ, |Real.exp (φ u) * φ u ^ 2 - x ^ 2 * u ^ 2| ≤ 17 * x ^ 3 * |u| ^ 3 :=
        hsupp_xu.mono fun u ⟨hxu, hφu⟩ ↦ by
          have heq : Real.exp (φ u) * φ u ^ 2 - x ^ 2 * u ^ 2 =
              (x * u - (x * u) ^ 2 / 2) ^ 2 * Real.exp (x * u - (x * u) ^ 2 / 2) -
                (x * u) ^ 2 := by dsimp only [φ]; rw [hφu]; ring
          rw [heq]
          have h := abs_sq_mul_exp_sub_sq_div_two_approx hxu
          rw [abs_mul, abs_of_pos hx_pos] at h
          have hrhs : 17 * (x * |u|) ^ 3 = 17 * x ^ 3 * |u| ^ 3 := by ring
          linarith only [h, hrhs]
      have hrem : |J2 - x ^ 2 * m2| ≤ 17 * x ^ 3 * m3 := by
        rw [hdiff_eq]
        have h1 : ‖∫ u, (Real.exp (φ u) * φ u ^ 2 - x ^ 2 * u ^ 2) ∂μ‖ ≤
            ∫ u, ‖Real.exp (φ u) * φ u ^ 2 - x ^ 2 * u ^ 2‖ ∂μ :=
          norm_integral_le_integral_norm _
        simp only [Real.norm_eq_abs] at h1
        have hlint : Integrable (fun u : ℝ ↦ |Real.exp (φ u) * φ u ^ 2 - x ^ 2 * u ^ 2|) μ :=
          (hφ2_exp_int.sub (hint2.const_mul (x ^ 2))).norm
        have hmono := integral_mono_ae hlint (hint3_abs.const_mul (17 * x ^ 3)) hpt
        rw [integral_const_mul] at hmono
        exact h1.trans hmono
      have hsplit : (n : ℝ) * J2 - x ^ 2 =
          (n : ℝ) * (J2 - x ^ 2 * m2) + ((n : ℝ) * (x ^ 2 * m2) - x ^ 2) := by ring
      rw [hsplit]
      have ha := abs_add_le ((n : ℝ) * (J2 - x ^ 2 * m2)) ((n : ℝ) * (x ^ 2 * m2) - x ^ 2)
      rw [abs_mul, abs_of_pos hn_pos] at ha
      have hrem_n : (n : ℝ) * |J2 - x ^ 2 * m2| ≤ 34 * R := by
        calc (n : ℝ) * |J2 - x ^ 2 * m2| ≤ (n : ℝ) * (17 * x ^ 3 * m3) :=
              mul_le_mul_of_nonneg_left hrem hn_pos.le
          _ = 17 * ((n : ℝ) * (x ^ 3 * m3)) := by ring
          _ ≤ 17 * (2 * R) := by linarith only [hnx3_m3]
          _ = 34 * R := by ring
      linarith only [ha, hrem_n, hnx2_m2]
    have hquot : (n : ℝ) * (∫ u, φ u ^ 2 ∂ν) - x ^ 2 =
        ((n : ℝ) * J2 - x ^ 2 - x ^ 2 * (Z - 1)) / Z := by
      rw [hmφ2_eq]; field_simp [hZ_pos.ne']; ring
    rw [hquot, abs_div, abs_of_pos hZ_pos]
    have hnum : |(n : ℝ) * J2 - x ^ 2 - x ^ 2 * (Z - 1)| ≤ 36.5 * R := by
      have ha := abs_sub ((n : ℝ) * J2 - x ^ 2) (x ^ 2 * (Z - 1))
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hx_pos)] at ha
      have h2 : x ^ 2 * |Z - 1| ≤ 0.5 * R := by
        calc x ^ 2 * |Z - 1| ≤ x ^ 2 * (14 * R / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hZ_diff (sq_nonneg x)
          _ = 14 * R * (x ^ 2 / (n : ℝ)) := by ring
          _ ≤ 14 * R * (32 * R ^ 2) := mul_le_mul_of_nonneg_left hx2_div_n (by positivity)
          _ = 448 * R ^ 3 := by ring
          _ ≤ 0.5 * R := by
              have hR2 : R ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := pow_le_pow_left₀ hR0.le hR_2048 2
              nlinarith only [hR0, hR2]
      linarith only [ha, hJ2_diff, h2]
    calc |(n : ℝ) * J2 - x ^ 2 - x ^ 2 * (Z - 1)| / Z
        ≤ (36.5 * R) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hZ_ge_half
      _ = 73 * R := by ring
  have hnmφ_abs : (n : ℝ) * |ν[φ]| ≤ x ^ 2 := by
    have h1 := (abs_le.mp hnmφ_diff).1
    have h2 := (abs_le.mp hnmφ_diff).2
    have hx2_ge36 : (36 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
    have hnn : 0 ≤ (n : ℝ) * ν[φ] := by linarith only [h1, hx2_ge36, hR_2048]
    rw [show (n : ℝ) * |ν[φ]| = |(n : ℝ) * ν[φ]| by rw [abs_mul, abs_of_pos hn_pos],
      abs_of_nonneg hnn]
    linarith only [h2, hx2_ge36, hR_2048]
  have hnmφ_sq : (n : ℝ) * ν[φ] ^ 2 ≤ R := by
    have h1 : (n : ℝ) * ν[φ] ^ 2 = ((n : ℝ) * |ν[φ]|) ^ 2 / (n : ℝ) := by
      rw [mul_pow, sq_abs]; field_simp
    rw [h1]
    calc ((n : ℝ) * |ν[φ]|) ^ 2 / (n : ℝ) ≤ (x ^ 2) ^ 2 / (n : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnmφ_abs 2) hn_pos.le
      _ = x ^ 4 / (n : ℝ) := by ring
      _ ≤ 32 * R ^ 2 := hx4_div_n
      _ ≤ R := by nlinarith only [hR0, hR_2048]
  have hnvar_diff : |(n : ℝ) * Var[φ; ν] - x ^ 2| ≤ 74 * R := by
    have hmem2 : MemLp φ 2 ν :=
      MemLp.of_bound hφ_meas.aestronglyMeasurable (3 / 2)
        (Eventually.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using hφ_bd u)
    rw [variance_eq_sub hmem2]
    change |(n : ℝ) * ((∫ u, φ u ^ 2 ∂ν) - ν[φ] ^ 2) - x ^ 2| ≤ 74 * R
    have hsplit : (n : ℝ) * ((∫ u, φ u ^ 2 ∂ν) - ν[φ] ^ 2) - x ^ 2 =
        ((n : ℝ) * (∫ u, φ u ^ 2 ∂ν) - x ^ 2) - (n : ℝ) * ν[φ] ^ 2 := by ring
    rw [hsplit]
    have ha := abs_sub ((n : ℝ) * (∫ u, φ u ^ 2 ∂ν) - x ^ 2) ((n : ℝ) * ν[φ] ^ 2)
    rw [abs_of_nonneg (mul_nonneg hn_pos.le (sq_nonneg _))] at ha
    linarith only [ha, hnmφ2_diff, hnmφ_sq]
  -- 3. Third central moment `n * ∫ |φ - ν[φ]| ^ 3 ∂ν ≤ 112 * R`
  have hν_abs3 : ∫ u, |u| ^ 3 ∂ν ≤ 4 * m3 := by
    rw [integral_expTilted hφ_meas hφ_bd (fun u ↦ |u| ^ 3), div_le_iff₀ hZ_pos]
    have hint_lhs : Integrable (fun u : ℝ ↦ Real.exp (φ u) * |u| ^ 3) μ :=
      Integrable.of_bound
        ((Real.continuous_exp.measurable.comp hφ_meas).mul
          (continuous_abs.pow 3).measurable).aestronglyMeasurable (2 * a ^ 3)
        (hsupp.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (abs_nonneg _) 3))]
          exact mul_le_mul ((Real.exp_le_exp.mpr (hφ_le_half u)).trans exp_half_le_two)
            (pow_le_pow_left₀ (abs_nonneg _) hu 3) (pow_nonneg (abs_nonneg _) 3) (by norm_num))
    have hmono : ∫ u, Real.exp (φ u) * |u| ^ 3 ∂μ ≤ 2 * m3 := by
      have h1 := integral_mono hint_lhs (hint3_abs.const_mul 2) fun u ↦
        mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (hφ_le_half u)).trans exp_half_le_two)
          (pow_nonneg (abs_nonneg _) 3)
      rwa [integral_const_mul] at h1
    have hm3_nn : 0 ≤ m3 := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
    nlinarith only [hmono, hZ_ge_half, hm3_nn]
  have hmom3_ν : (n : ℝ) * (∫ u, |φ u - ν[φ]| ^ 3 ∂ν) ≤ 112 * R := by
    have hν_xu := quadTilt_ae_supp hx hν_supp
    have hpt : ∀ᵐ u ∂ν, |φ u - ν[φ]| ^ 3 ≤ (27 / 2) * x ^ 3 * |u| ^ 3 + 4 * |ν[φ]| ^ 3 :=
      hν_xu.mono fun u ⟨hxu, hφu⟩ ↦ by
        have hφ_le : |φ u| ≤ (3 / 2) * (x * |u|) := by
          dsimp only [φ]; rw [hφu]
          have hsq : |(x * u) ^ 2 / 2| = |x * u| ^ 2 / 2 := by
            rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have ha := abs_sub (x * u) ((x * u) ^ 2 / 2)
          rw [hsq] at ha
          have h2 : |x * u| = x * |u| := by rw [abs_mul, abs_of_pos hx_pos]
          rw [h2] at ha hxu
          have hnn : 0 ≤ x * |u| := mul_nonneg hx_pos.le (abs_nonneg u)
          nlinarith only [ha, hxu, hnn]
        have htri : |φ u - ν[φ]| ≤ (3 / 2) * (x * |u|) + |ν[φ]| :=
          (abs_sub _ _).trans (add_le_add hφ_le le_rfl)
        set p := (3 / 2) * (x * |u|)
        set q := |ν[φ]|
        have hp : 0 ≤ p := mul_nonneg (by norm_num) (mul_nonneg hx_pos.le (abs_nonneg u))
        have hq : 0 ≤ q := abs_nonneg _
        have hcube2 : (p + q) ^ 3 ≤ 4 * (p ^ 3 + q ^ 3) := by
          have hnn : 0 ≤ (p + q) * (p - q) ^ 2 := mul_nonneg (add_nonneg hp hq) (sq_nonneg _)
          have hdiff :
              4 * (p ^ 3 + q ^ 3) - (p + q) ^ 3 = 3 * ((p + q) * (p - q) ^ 2) := by ring
          linarith only [hnn, hdiff]
        have hpow : |φ u - ν[φ]| ^ 3 ≤ (p + q) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) htri 3
        have hrhs : 4 * (p ^ 3 + q ^ 3) = (27 / 2) * x ^ 3 * |u| ^ 3 + 4 * |ν[φ]| ^ 3 := by
          simp only [p, q]; ring
        linarith only [hpow, hcube2, hrhs]
    have hint_lhs : Integrable (fun u : ℝ ↦ |φ u - ν[φ]| ^ 3) ν :=
      Integrable.of_bound
        ((continuous_abs.measurable.comp (hφ_meas.sub_const _)).pow_const 3).aestronglyMeasurable
        ((3 / 2 + |ν[φ]|) ^ 3) (Eventually.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (add_le_add (hφ_bd u) le_rfl)) 3)
    have hint3_ν : Integrable (fun u : ℝ ↦ |u| ^ 3) ν :=
      Integrable.of_bound (continuous_abs.pow 3).aestronglyMeasurable (a ^ 3)
        (hν_supp.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
          exact pow_le_pow_left₀ (abs_nonneg _) hu 3)
    have hint_rhs : Integrable (fun u : ℝ ↦ (27 / 2) * x ^ 3 * |u| ^ 3 + 4 * |ν[φ]| ^ 3) ν :=
      (hint3_ν.const_mul _).add (integrable_const _)
    have hmono : ∫ u, |φ u - ν[φ]| ^ 3 ∂ν ≤
        (27 / 2) * x ^ 3 * (∫ u, |u| ^ 3 ∂ν) + 4 * |ν[φ]| ^ 3 := by
      have h1 := integral_mono_ae hint_lhs hint_rhs hpt
      have h2 : ∫ u, ((27 / 2) * x ^ 3 * |u| ^ 3 + 4 * |ν[φ]| ^ 3) ∂ν =
          (27 / 2) * x ^ 3 * (∫ u, |u| ^ 3 ∂ν) + 4 * |ν[φ]| ^ 3 := by
        rw [integral_add (hint3_ν.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
      exact h1.trans_eq h2
    have hterm1 : (n : ℝ) * ((27 / 2) * x ^ 3 * ∫ u, |u| ^ 3 ∂ν) ≤ 108 * R := by
      calc (n : ℝ) * ((27 / 2) * x ^ 3 * ∫ u, |u| ^ 3 ∂ν)
          ≤ (n : ℝ) * ((27 / 2) * x ^ 3 * (4 * m3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hν_abs3 (by positivity))
              hn_pos.le
        _ = 54 * ((n : ℝ) * (x ^ 3 * m3)) := by ring
        _ ≤ 54 * (2 * R) := by linarith only [hnx3_m3]
        _ = 108 * R := by ring
    have hterm2 : (n : ℝ) * (4 * |ν[φ]| ^ 3) ≤ 4 * R := by
      have h1 : (n : ℝ) * |ν[φ]| ^ 3 = ((n : ℝ) * |ν[φ]|) ^ 3 / (n : ℝ) ^ 2 := by field_simp
      have h2 : ((n : ℝ) * |ν[φ]|) ^ 3 ≤ x ^ 6 := by
        calc ((n : ℝ) * |ν[φ]|) ^ 3 ≤ (x ^ 2) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hnmφ_abs 3
          _ = x ^ 6 := by ring
      have h3 : (n : ℝ) * |ν[φ]| ^ 3 ≤ R := by
        rw [h1]
        calc ((n : ℝ) * |ν[φ]|) ^ 3 / (n : ℝ) ^ 2 ≤ x ^ 6 / (n : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right h2 (sq_nonneg _)
          _ ≤ x ^ 6 / (n : ℝ) := by
              have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
                nlinarith only [hn_pos, (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
              exact div_le_div_of_nonneg_left (by positivity) hn_pos this
          _ ≤ 32 * R ^ 2 := hx6_div_n
          _ ≤ R := by nlinarith only [hR0, hR_2048]
      linarith only [h3]
    calc (n : ℝ) * ∫ u, |φ u - ν[φ]| ^ 3 ∂ν
        ≤ (n : ℝ) * ((27 / 2) * x ^ 3 * (∫ u, |u| ^ 3 ∂ν) + 4 * |ν[φ]| ^ 3) :=
          mul_le_mul_of_nonneg_left hmono hn_pos.le
      _ = (n : ℝ) * ((27 / 2) * x ^ 3 * ∫ u, |u| ^ 3 ∂ν) + (n : ℝ) * (4 * |ν[φ]| ^ 3) := by ring
      _ ≤ 108 * R + 4 * R := add_le_add hterm1 hterm2
      _ = 112 * R := by ring
  exact ⟨hnmφ_diff, hnvar_diff, hmom3_ν⟩

/-- Second- and fourth-moment bounds for the coordinate under the quadratic exponentially tilted
measure `ν`. -/
theorem large_x_tilt_coord_moment_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {x R : ℝ} (hx : 6 ≤ x) (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    (hcube : (1 + x) ^ 6 ≤ 32 * (n : ℝ) * R ^ 2)
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹)
    (hm2 : |(n : ℝ) * (∫ u, u ^ 2 ∂μ) - 1| ≤ 2 * R / (1 + x) ^ 2)
    (hm3 : (n : ℝ) * (∫ u, |u| ^ 3 ∂μ) ≤ 2 * R / (1 + x) ^ 3)
    (hZ_diff : |(∫ u, Real.exp (if |u| ≤ (1 + x)⁻¹ then x * u - (x ^ 2 / 2) * u ^ 2 else 0) ∂μ) -
      1| ≤ 14 * R / (n : ℝ)) :
    let φ : ℝ → ℝ := fun u ↦ if |u| ≤ (1 + x)⁻¹ then x * u - (x ^ 2 / 2) * u ^ 2 else 0
    let Z : ℝ := ∫ u, Real.exp (φ u) ∂μ
    let ν : Measure ℝ := μ.withDensity fun u ↦ ENNReal.ofReal (Real.exp (φ u) / Z)
    |(n : ℝ) * (∫ u, u ^ 2 ∂ν) - 1| ≤ 34 * R / (1 + x) ^ 2 ∧
      (n : ℝ) * (∫ u, u ^ 4 ∂ν) ≤ 8 * R / (1 + x) ^ 4 := by
  intro φ Z ν
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048_tilt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_pos : 0 < x := by linarith only [hx]
  have h1x_pos : 0 < 1 + x := by linarith only [hx]
  have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx]
  set a := (1 + x)⁻¹
  obtain ⟨hφ_meas, hφ_bd, hφ_le_half⟩ := quadTilt_props hx
  have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_expTilted hφ_meas hφ_bd
  have hν_supp : ∀ᵐ u ∂ν, |u| ≤ a := withDensity_absolutelyContinuous μ _ hsupp
  obtain ⟨_, hint2, hint3_abs, _⟩ := bounded_integrable_powers hsupp
  set m2 := ∫ u, u ^ 2 ∂μ
  set m3 := ∫ u, |u| ^ 3 ∂μ
  have hx_div1 : x / (1 + x) ≤ 1 := by rw [div_le_one h1x_pos]; linarith only [hx]
  have hsupp_xu := quadTilt_ae_supp hx hsupp
  have hZ_ge_half : (1 : ℝ) / 2 ≤ Z := half_le_of_abs_sub_one_le_div hn hR0 hR_2048 hZ_diff
  have hZ_pos : 0 < Z := by linarith only [hZ_ge_half]
  have hν_abs3 : ∫ u, |u| ^ 3 ∂ν ≤ 4 * m3 := by
    rw [integral_expTilted hφ_meas hφ_bd (fun u ↦ |u| ^ 3), div_le_iff₀ hZ_pos]
    have hint_lhs : Integrable (fun u : ℝ ↦ Real.exp (φ u) * |u| ^ 3) μ :=
      Integrable.of_bound
        ((Real.continuous_exp.measurable.comp hφ_meas).mul
          (continuous_abs.pow 3).measurable).aestronglyMeasurable (2 * a ^ 3)
        (hsupp.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (abs_nonneg _) 3))]
          exact mul_le_mul ((Real.exp_le_exp.mpr (hφ_le_half u)).trans exp_half_le_two)
            (pow_le_pow_left₀ (abs_nonneg _) hu 3) (pow_nonneg (abs_nonneg _) 3) (by norm_num))
    have hmono : ∫ u, Real.exp (φ u) * |u| ^ 3 ∂μ ≤ 2 * m3 := by
      have h1 := integral_mono hint_lhs (hint3_abs.const_mul 2) fun u ↦
        mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (hφ_le_half u)).trans exp_half_le_two)
          (pow_nonneg (abs_nonneg _) 3)
      rwa [integral_const_mul] at h1
    have hm3_nn : 0 ≤ m3 := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
    nlinarith only [hmono, hZ_ge_half, hm3_nn]
  have hν_m2_diff : |(n : ℝ) * (∫ u, u ^ 2 ∂ν) - 1| ≤ 34 * R / (1 + x) ^ 2 := by
    have hu2_exp_int : Integrable (fun u : ℝ ↦ Real.exp (φ u) * u ^ 2) μ :=
      Integrable.of_bound
        ((Real.continuous_exp.measurable.comp hφ_meas).mul
          (continuous_id.pow 2).measurable).aestronglyMeasurable (2 * a ^ 2)
        (hsupp.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
          exact mul_le_mul ((Real.exp_le_exp.mpr (hφ_le_half u)).trans exp_half_le_two)
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2) (sq_nonneg _)
            (by norm_num))
    set K2 := ∫ u, Real.exp (φ u) * u ^ 2 ∂μ
    have hν2_eq : ∫ u, u ^ 2 ∂ν = K2 / Z := integral_expTilted hφ_meas hφ_bd (fun u ↦ u ^ 2)
    have hK2_diff : |(n : ℝ) * K2 - 1| ≤ 16 * R / (1 + x) ^ 2 := by
      have hdiff_eq : K2 - m2 = ∫ u, (Real.exp (φ u) * u ^ 2 - u ^ 2) ∂μ := by
        rw [integral_sub hu2_exp_int hint2]
      have hpt : ∀ᵐ u ∂μ, |Real.exp (φ u) * u ^ 2 - u ^ 2| ≤ 7 * x * |u| ^ 3 :=
        hsupp_xu.mono fun u ⟨hxu, hφu⟩ ↦ by
          have h := abs_t_sq_mul_exp_sub_sq_div_two_approx hxu
          have hlhs : (x * u) ^ 2 * Real.exp (x * u - (x * u) ^ 2 / 2) - (x * u) ^ 2 =
              x ^ 2 * (Real.exp (φ u) * u ^ 2 - u ^ 2) := by dsimp only [φ]; rw [hφu]; ring
          rw [hlhs, abs_mul, abs_of_pos (sq_pos_of_pos hx_pos), abs_mul, abs_of_pos hx_pos,
            mul_pow] at h
          have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
          nlinarith only [h, hx2_pos]
      have hrem : |K2 - m2| ≤ 7 * x * m3 := by
        rw [hdiff_eq]
        have h1 : ‖∫ u, (Real.exp (φ u) * u ^ 2 - u ^ 2) ∂μ‖ ≤
            ∫ u, ‖Real.exp (φ u) * u ^ 2 - u ^ 2‖ ∂μ := norm_integral_le_integral_norm _
        simp only [Real.norm_eq_abs] at h1
        have hmono := integral_mono_ae (hu2_exp_int.sub hint2).norm
          (hint3_abs.const_mul (7 * x)) hpt
        rw [integral_const_mul] at hmono
        exact h1.trans hmono
      have hrem_n : (n : ℝ) * |K2 - m2| ≤ 14 * R / (1 + x) ^ 2 := by
        calc (n : ℝ) * |K2 - m2| ≤ (n : ℝ) * (7 * x * m3) :=
              mul_le_mul_of_nonneg_left hrem hn_pos.le
          _ = 7 * x * ((n : ℝ) * m3) := by ring
          _ ≤ 7 * x * (2 * R / (1 + x) ^ 3) := mul_le_mul_of_nonneg_left hm3 (by positivity)
          _ = (14 * R / (1 + x) ^ 2) * (x / (1 + x)) := by field_simp [h1x_pos.ne']; ring
          _ ≤ 14 * R / (1 + x) ^ 2 := mul_le_of_le_one_right (by positivity) hx_div1
      have hsplit : (n : ℝ) * K2 - 1 = (n : ℝ) * (K2 - m2) + ((n : ℝ) * m2 - 1) := by ring
      rw [hsplit]
      have ha := abs_add_le ((n : ℝ) * (K2 - m2)) ((n : ℝ) * m2 - 1)
      rw [abs_mul, abs_of_pos hn_pos] at ha
      have h16 : 14 * R / (1 + x) ^ 2 + 2 * R / (1 + x) ^ 2 = 16 * R / (1 + x) ^ 2 := by ring
      linarith only [ha, hrem_n, hm2, h16]
    have hquot : (n : ℝ) * (∫ u, u ^ 2 ∂ν) - 1 = ((n : ℝ) * K2 - 1 - (Z - 1)) / Z := by
      rw [hν2_eq]; field_simp [hZ_pos.ne']; ring
    rw [hquot, abs_div, abs_of_pos hZ_pos]
    have hZ_small : |Z - 1| ≤ R / (1 + x) ^ 2 := by
      have hinv : (1 : ℝ) / (n : ℝ) ≤ 32 * R ^ 2 / (1 + x) ^ 6 := by
        rw [div_le_div_iff₀ hn_pos (by positivity)]; linarith only [hcube]
      have hpow : (1 + x) ^ 2 ≤ (1 + x) ^ 6 := pow_le_pow_right₀ h1x_ge1 (by norm_num)
      calc |Z - 1| ≤ 14 * R / (n : ℝ) := hZ_diff
        _ = 14 * R * (1 / (n : ℝ)) := by ring
        _ ≤ 14 * R * (32 * R ^ 2 / (1 + x) ^ 6) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (448 * R ^ 2) * (R / (1 + x) ^ 6) := by ring
        _ ≤ 1 * (R / (1 + x) ^ 2) := by
            have h1 : 448 * R ^ 2 ≤ 1 := by
              have hR2 : R ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := pow_le_pow_left₀ hR0.le hR_2048 2
              linarith only [hR2]
            have h2 : R / (1 + x) ^ 6 ≤ R / (1 + x) ^ 2 :=
              div_le_div_of_nonneg_left hR0.le (by positivity) hpow
            exact mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = R / (1 + x) ^ 2 := one_mul _
    have hnum : |(n : ℝ) * K2 - 1 - (Z - 1)| ≤ 17 * R / (1 + x) ^ 2 := by
      have ha := abs_sub ((n : ℝ) * K2 - 1) (Z - 1)
      have h17 : 16 * R / (1 + x) ^ 2 + R / (1 + x) ^ 2 = 17 * R / (1 + x) ^ 2 := by ring
      linarith only [ha, hK2_diff, hZ_small, h17]
    calc |(n : ℝ) * K2 - 1 - (Z - 1)| / Z
        ≤ (17 * R / (1 + x) ^ 2) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num)
          hZ_ge_half
      _ = 34 * R / (1 + x) ^ 2 := by ring
  have hν_m4 : (n : ℝ) * (∫ u, u ^ 4 ∂ν) ≤ 8 * R / (1 + x) ^ 4 := by
    have hpt : ∀ᵐ u ∂ν, u ^ 4 ≤ a * |u| ^ 3 := hν_supp.mono fun u hu ↦ by
      have h4 : u ^ 4 = |u| * |u| ^ 3 := by
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ = (|u| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |u| * |u| ^ 3 := by ring
      rw [h4]; exact mul_le_mul_of_nonneg_right hu (pow_nonneg (abs_nonneg _) 3)
    have hint4_ν : Integrable (fun u : ℝ ↦ u ^ 4) ν :=
      Integrable.of_bound (continuous_id.pow 4).aestronglyMeasurable (a ^ 4)
        (hν_supp.mono fun u hu ↦ by
          have h4 : u ^ 4 = |u| ^ 4 := by
            calc u ^ 4 = (u ^ 2) ^ 2 := by ring
              _ = (|u| ^ 2) ^ 2 := by rw [sq_abs]
              _ = |u| ^ 4 := by ring
          rw [Real.norm_of_nonneg (by positivity), h4]
          exact pow_le_pow_left₀ (abs_nonneg _) hu 4)
    have hint3_ν : Integrable (fun u : ℝ ↦ |u| ^ 3) ν :=
      Integrable.of_bound (continuous_abs.pow 3).aestronglyMeasurable (a ^ 3)
        (hν_supp.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
          exact pow_le_pow_left₀ (abs_nonneg _) hu 3)
    have hmono := integral_mono_ae hint4_ν (hint3_ν.const_mul a) hpt
    rw [integral_const_mul] at hmono
    calc (n : ℝ) * ∫ u, u ^ 4 ∂ν ≤ (n : ℝ) * (a * ∫ u, |u| ^ 3 ∂ν) :=
          mul_le_mul_of_nonneg_left hmono hn_pos.le
      _ ≤ (n : ℝ) * (a * (4 * m3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hν_abs3 (by positivity)) hn_pos.le
      _ = 4 * a * ((n : ℝ) * m3) := by ring
      _ ≤ 4 * a * (2 * R / (1 + x) ^ 3) := mul_le_mul_of_nonneg_left hm3 (by positivity)
      _ = 8 * R / (1 + x) ^ 4 := by simp only [a]; field_simp [h1x_pos.ne']; ring
  exact ⟨hν_m2_diff, hν_m4⟩

/-- MGF bound for the centered partial sum of squares `∑ i : Fin k, y i ^ 2 - k / n` under
the product measure `Measure.pi (fun _ : Fin k ↦ ν)` for `|s| ≤ x^2 / 4`. -/
theorem large_x_tilted_sqSum_mgf_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) {x R s : ℝ} (hx : 6 ≤ x)
    (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    (hcube : (1 + x) ^ 6 ≤ 32 * (n : ℝ) * R ^ 2)
    (hs : |s| ≤ x ^ 2 / 4)
    (hν_supp : ∀ᵐ u ∂ν, |u| ≤ (1 + x)⁻¹)
    (hν_m2 : |(n : ℝ) * (∫ u, u ^ 2 ∂ν) - 1| ≤ 34 * R / (1 + x) ^ 2)
    (hν_m4 : (n : ℝ) * (∫ u, u ^ 4 ∂ν) ≤ 8 * R / (1 + x) ^ 4) :
    ∫ y : Fin k → ℝ, Real.exp (s * (∑ i, y i ^ 2 - (k : ℝ) / (n : ℝ)))
      ∂(Measure.pi (fun _ : Fin k ↦ ν)) ≤ 1 + 22 * R := by
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048_tilt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_pos : 0 < x := by linarith only [hx]
  have h1x_pos : 0 < 1 + x := by linarith only [hx]
  set a := (1 + x)⁻¹
  let g : ℝ → ℝ := fun u ↦ s * (u ^ 2 - 1 / (n : ℝ))
  have hg_meas : Measurable g :=
    measurable_const.mul ((measurable_id.pow_const 2).sub measurable_const)
  have hx2_div_n : x ^ 2 / (n : ℝ) ≤ 32 * R ^ 2 := by
    have h1 : x ^ 2 ≤ (1 + x) ^ 6 :=
      (pow_le_pow_left₀ hx_pos.le (by linarith only [hx]) 2).trans
        (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num))
    rw [div_le_iff₀ hn_pos]; linarith only [h1, hcube]
  have hx4_div_n : x ^ 4 / (n : ℝ) ≤ 32 * R ^ 2 := by
    have h1 : x ^ 4 ≤ (1 + x) ^ 6 :=
      (pow_le_pow_left₀ hx_pos.le (by linarith only [hx]) 4).trans
        (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num))
    rw [div_le_iff₀ hn_pos]; linarith only [h1, hcube]
  have hg_bd : ∀ᵐ u ∂ν, |g u| ≤ 1 := hν_supp.mono fun u hu ↦ by
    have hu2 : u ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have hdiff : |u ^ 2 - 1 / (n : ℝ)| ≤ a ^ 2 + 1 / (n : ℝ) := by
      calc |u ^ 2 - 1 / (n : ℝ)| ≤ |u ^ 2| + |1 / (n : ℝ)| := abs_sub _ _
        _ = u ^ 2 + 1 / (n : ℝ) := by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
        _ ≤ a ^ 2 + 1 / (n : ℝ) := by linarith only [hu2]
    have hx2_a2 : x ^ 2 * a ^ 2 ≤ 1 := by
      have h1 : x * a ≤ 1 := by
        simp only [a]; rw [← div_eq_mul_inv, div_le_one h1x_pos]; linarith only [hx]
      calc x ^ 2 * a ^ 2 = (x * a) ^ 2 := by ring
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 1 := by norm_num
    calc |g u| = |s| * |u ^ 2 - 1 / (n : ℝ)| := abs_mul _ _
      _ ≤ (x ^ 2 / 4) * (a ^ 2 + 1 / (n : ℝ)) :=
          mul_le_mul hs hdiff (abs_nonneg _) (by positivity)
      _ = (x ^ 2 * a ^ 2) / 4 + (x ^ 2 / (n : ℝ)) / 4 := by ring
      _ ≤ 1 / 4 + (32 * R ^ 2) / 4 := by linarith only [hx2_a2, hx2_div_n]
      _ ≤ 1 := by
          have hR2 : R ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := pow_le_pow_left₀ hR0.le hR_2048 2
          linarith only [hR2]
  obtain ⟨_, hint2, _, hint4⟩ := bounded_integrable_powers hν_supp
  have hg_int : Integrable g ν :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (hg_bd.mono fun u hu ↦ by rwa [Real.norm_eq_abs])
  have hg2_int : Integrable (fun u : ℝ ↦ g u ^ 2) ν :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1
      (hg_bd.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        nlinarith only [hu, abs_nonneg (g u)])
  have hexp_g_int : Integrable (fun u : ℝ ↦ Real.exp (g u)) ν :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hg_meas).aestronglyMeasurable
      (Real.exp 1) (hg_bd.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (abs_le.mp hu).2)
  set c := (∫ u, g u ∂ν) + (∫ u, g u ^ 2 ∂ν)
  have hmgf1 : ∫ u, Real.exp (g u) ∂ν ≤ Real.exp c := by
    have hpt : ∀ᵐ u ∂ν, Real.exp (g u) ≤ 1 + g u + g u ^ 2 :=
      hg_bd.mono fun u hu ↦ exp_le_one_add_add_sq_of_abs_le_one hu
    have h12 : Integrable (fun u : ℝ ↦ 1 + g u) ν := (integrable_const (1 : ℝ)).add hg_int
    have hmono : ∫ u, Real.exp (g u) ∂ν ≤ ∫ u, (1 + g u + g u ^ 2) ∂ν :=
      integral_mono_ae hexp_g_int (h12.add hg2_int) hpt
    have heval : ∫ u, (1 + g u + g u ^ 2) ∂ν = 1 + c := by
      rw [integral_add h12 hg2_int, integral_add (integrable_const (1 : ℝ)) hg_int,
        integral_const, probReal_univ, one_smul]
      simp only [c]; ring
    exact (hmono.trans_eq heval).trans (by linarith [Real.add_one_le_exp c])
  have hsum_eq : ∀ y : Fin k → ℝ,
      s * (∑ i, y i ^ 2 - (k : ℝ) / (n : ℝ)) = ∑ i, g (y i) := fun y ↦ by
    simp only [g, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1; ring
  simp_rw [hsum_eq]
  have hpi := pi_integral_exp_sum_le (μ := ν) k hg_meas hg_bd hmgf1
  have hkc : (k : ℝ) * c ≤ 11 * R := by
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hmean_le : (k : ℝ) * (∫ u, g u ∂ν) ≤ 9 * R := by
      have hg_eval : ∫ u, g u ∂ν = s * ((∫ u, u ^ 2 ∂ν) - 1 / (n : ℝ)) := by
        simp only [g]
        rw [integral_const_mul, integral_sub hint2 (integrable_const _), integral_const,
          probReal_univ, one_smul]
      rw [hg_eval]
      have h1 : (k : ℝ) * (s * ((∫ u, u ^ 2 ∂ν) - 1 / (n : ℝ))) ≤
          ((k : ℝ) / (n : ℝ)) * (|s| * |(n : ℝ) * (∫ u, u ^ 2 ∂ν) - 1|) := by
        have hfac : (k : ℝ) * (s * ((∫ u, u ^ 2 ∂ν) - 1 / (n : ℝ))) =
            ((k : ℝ) / (n : ℝ)) * (s * ((n : ℝ) * (∫ u, u ^ 2 ∂ν) - 1)) := by field_simp
        rw [hfac]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc s * ((n : ℝ) * (∫ u, u ^ 2 ∂ν) - 1)
            ≤ |s * ((n : ℝ) * (∫ u, u ^ 2 ∂ν) - 1)| := le_abs_self _
          _ = |s| * |(n : ℝ) * (∫ u, u ^ 2 ∂ν) - 1| := abs_mul _ _
      have hkn1 : (k : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hk_le_n hn_pos.le
      have hx2_div : x ^ 2 / (1 + x) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [hx]
      calc (k : ℝ) * (s * ((∫ u, u ^ 2 ∂ν) - 1 / (n : ℝ)))
          ≤ 1 * ((x ^ 2 / 4) * (34 * R / (1 + x) ^ 2)) :=
            h1.trans (mul_le_mul hkn1 (mul_le_mul hs hν_m2 (abs_nonneg _) (by positivity))
              (by positivity) (by norm_num))
        _ = (17 / 2) * R * (x ^ 2 / (1 + x) ^ 2) := by ring
        _ ≤ (17 / 2) * R := mul_le_of_le_one_right (by positivity) hx2_div
        _ ≤ 9 * R := by linarith only [hR0]
    have hsq_le : (k : ℝ) * (∫ u, g u ^ 2 ∂ν) ≤ 2 * R := by
      have hpt : ∀ u : ℝ, g u ^ 2 ≤ 2 * s ^ 2 * (u ^ 4 + 1 / (n : ℝ) ^ 2) := fun u ↦ by
        simp only [g]
        have h1 : (u ^ 2 - 1 / (n : ℝ)) ^ 2 ≤ 2 * (u ^ 4 + 1 / (n : ℝ) ^ 2) := by
          have : 0 ≤ (u ^ 2 + 1 / (n : ℝ)) ^ 2 := sq_nonneg _
          nlinarith only [this, show (u ^ 2 - 1 / (n : ℝ)) ^ 2 + (u ^ 2 + 1 / (n : ℝ)) ^ 2 =
            2 * (u ^ 4 + 1 / (n : ℝ) ^ 2) by ring]
        nlinarith only [h1, sq_nonneg s]
      have hint_rhs : Integrable (fun u : ℝ ↦ 2 * s ^ 2 * (u ^ 4 + 1 / (n : ℝ) ^ 2)) ν :=
        (hint4.add (integrable_const _)).const_mul _
      have hmono := integral_mono hg2_int hint_rhs hpt
      have heval : ∫ u, 2 * s ^ 2 * (u ^ 4 + 1 / (n : ℝ) ^ 2) ∂ν =
          2 * s ^ 2 * ((∫ u, u ^ 4 ∂ν) + 1 / (n : ℝ) ^ 2) := by
        rw [integral_const_mul, integral_add hint4 (integrable_const _), integral_const,
          probReal_univ, one_smul]
      rw [heval] at hmono
      have hs2 : s ^ 2 ≤ x ^ 4 / 16 := by
        calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
          _ ≤ (x ^ 2 / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
          _ = x ^ 4 / 16 := by ring
      have hx4_div : x ^ 4 / (1 + x) ^ 4 ≤ 1 := by
        rw [← div_pow]; exact pow_le_one₀ (by positivity)
          (by rw [div_le_one h1x_pos]; linarith only [hx])
      have hterm1 : (n : ℝ) * (2 * s ^ 2 * ∫ u, u ^ 4 ∂ν) ≤ R := by
        have hnn : 0 ≤ ∫ u, u ^ 4 ∂ν := integral_nonneg fun _ ↦ by positivity
        calc (n : ℝ) * (2 * s ^ 2 * ∫ u, u ^ 4 ∂ν)
            = 2 * s ^ 2 * ((n : ℝ) * ∫ u, u ^ 4 ∂ν) := by ring
          _ ≤ 2 * (x ^ 4 / 16) * (8 * R / (1 + x) ^ 4) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hs2 (by norm_num)) hν_m4
                (mul_nonneg hn_pos.le hnn) (by positivity)
          _ = R * (x ^ 4 / (1 + x) ^ 4) := by ring
          _ ≤ R := mul_le_of_le_one_right hR0.le hx4_div
      have hterm2 : (n : ℝ) * (2 * s ^ 2 * (1 / (n : ℝ) ^ 2)) ≤ R := by
        calc (n : ℝ) * (2 * s ^ 2 * (1 / (n : ℝ) ^ 2)) = 2 * s ^ 2 / (n : ℝ) := by field_simp
          _ ≤ 2 * (x ^ 4 / 16) / (n : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (by norm_num)) hn_pos.le
          _ = (1 / 8) * (x ^ 4 / (n : ℝ)) := by ring
          _ ≤ (1 / 8) * (32 * R ^ 2) := by linarith only [hx4_div_n]
          _ = 4 * R ^ 2 := by ring
          _ ≤ R := by nlinarith only [hR0, hR_2048]
      have hnn_int : 0 ≤ ∫ u, g u ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
      calc (k : ℝ) * (∫ u, g u ^ 2 ∂ν) ≤ (n : ℝ) * (∫ u, g u ^ 2 ∂ν) :=
            mul_le_mul_of_nonneg_right hk_le_n hnn_int
        _ ≤ (n : ℝ) * (2 * s ^ 2 * ((∫ u, u ^ 4 ∂ν) + 1 / (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hmono hn_pos.le
        _ = (n : ℝ) * (2 * s ^ 2 * ∫ u, u ^ 4 ∂ν) +
            (n : ℝ) * (2 * s ^ 2 * (1 / (n : ℝ) ^ 2)) := by ring
        _ ≤ R + R := add_le_add hterm1 hterm2
        _ = 2 * R := by ring
    calc (k : ℝ) * c = (k : ℝ) * (∫ u, g u ∂ν) + (k : ℝ) * (∫ u, g u ^ 2 ∂ν) := by
          simp only [c]; ring
      _ ≤ 9 * R + 2 * R := add_le_add hmean_le hsq_le
      _ = 11 * R := by ring
  have hexp_11 : Real.exp ((k : ℝ) * c) ≤ 1 + 22 * R := by
    have h1 : Real.exp ((k : ℝ) * c) ≤ Real.exp (11 * R) := Real.exp_le_exp.mpr hkc
    have h2 : |11 * R| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith only [hR_2048]
    have h3 := (abs_le.mp (abs_exp_sub_one_le_two_mul h2)).2
    rw [abs_of_pos (by positivity)] at h3
    linarith only [h1, h3]
  exact hpi.trans hexp_11

end

end ProbabilityTheory
