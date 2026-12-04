module

public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.LowerBoundRecip

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Direct Short-Interval $L^1$ Lower Bound for $\|\zeta(1 + i t)\|$

This module proves Andersson's unconditional short-interval $L^1$ lower bound for
$\|\zeta(1 + i t)\|$ away from the pole $s = 1$),
building on `PaperLib.NumberTheory.LSeries.ZetaShortInterval.LowerBoundRecip`.

## Main declarations

- `RiemannZeta.exists_short_interval_integral_norm_ge`
-/

@[expose] public section

open Complex Filter Finset MeasureTheory
open scoped Interval Real Topology

namespace RiemannZeta

/-! ### 4. Direct Short-Interval Lower Bound -/

private lemma direct_prime_lower_bound {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (T₀ : ℝ) (p : ℕ) :
    (if p.Prime then
      -(|Real.sin (a * Real.log p)| / ((p : ℝ) ^ (1 + σ) * (a * Real.log p))) +
        (-Real.log (1 + ((p : ℝ) ^ (1 + σ))⁻¹) + ((p : ℝ) ^ (1 + σ))⁻¹) else 0) -
    (if p.Prime then
      if (p : ℝ) ≤ Real.exp (1 / a) then
        (4 / 3) * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2) +
          (if p = 2 then a ^ 2 * Real.log 2 ^ 2 / 6
            else if p = 3 then a ^ 2 * Real.log 3 ^ 2 / 9 else 0)
      else 2 / (p : ℝ) ^ 2
    else 0) ≤
    (if p.Prime then
      ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
        (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
          (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
        (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) else 0) := by
  by_cases hp : p.Prime
  · simp only [hp, ↓reduceIte]
    by_cases hpX : (p : ℝ) ≤ Real.exp (1 / a)
    · simp only [hpX, ↓reduceIte]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (one_lt_two.trans_le hp2)
      set r : ℝ := ((p : ℝ) ^ (1 + σ))⁻¹
      set y : ℝ := a * Real.log p
      set θ : ℝ := T₀ * Real.log p
      have hr0 : 0 < r := by positivity
      have hr_le_invp : r ≤ (p : ℝ)⁻¹ := by
        dsimp only [r]; rw [inv_le_inv₀ (Real.rpow_pos_of_pos hp0 _) hp0]
        calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p : ℝ) ^ (1 + σ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hp2) (by linarith)
      have hr_le_half : r ≤ 1 / 2 :=
        hr_le_invp.trans (by rw [inv_eq_one_div, div_le_div_iff₀ hp0 zero_lt_two]; linarith)
      have hy0 : 0 < y := mul_pos ha hlp
      have hy1 : y ≤ 1 := by
        have := Real.log_le_log hp0 hpX
        rw [Real.log_exp] at this
        have := mul_le_mul_of_nonneg_left this ha.le
        rwa [mul_one_div_cancel ha.ne'] at this
      have hsin_nn : 0 ≤ Real.sin y :=
        Real.sin_nonneg_of_nonneg_of_le_pi hy0.le (hy1.trans (by linarith [Real.two_le_pi]))
      have hneg_log_sum : HasSum
          (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 2) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ))
          (-Real.log (1 + r) + r) := by
        have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := -r)
          (by rw [abs_neg, abs_of_pos hr0]; linarith)
        rw [sub_neg_eq_add, ← hasSum_nat_add_iff' 1] at h1
        have h01 : (∑ i ∈ Finset.range 1, (-r) ^ (i + 1) / ((i : ℝ) + 1)) = -r := by
          simp
        rw [h01, show -Real.log (1 + r) - -r = -Real.log (1 + r) + r by ring] at h1
        refine h1.congr_fun fun k ↦ ?_
        rw [show k + 1 + 1 = k + 2 by omega]; push_cast; ring
      have hcos_sum : ∀ k : ℕ, ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))⁻¹ = r ^ (k + 1) := by
        intro k; dsimp only [r]
        rw [mul_comm (((k + 1 : ℕ) : ℝ)), Real.rpow_mul hp0.le, Real.rpow_natCast, inv_pow]
      -- Split k = 0 from k ≥ 1 in Sp
      have hSp_sum : Summable (fun k : ℕ ↦
          Real.cos (((k + 1 : ℕ) : ℝ) * θ) *
            (Real.sin (((k + 1 : ℕ) : ℝ) * y) / (((k + 1 : ℕ) : ℝ) * y)) *
            r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
        refine Summable.of_norm ?_
        have hgeom := (summable_geometric_of_lt_one hr0.le (by linarith)).comp_injective
          Nat.succ_injective
        refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        have hky : 0 < ((k + 1 : ℕ) : ℝ) * y := by positivity
        have hs_le : |Real.sin (((k + 1 : ℕ) : ℝ) * y) / (((k + 1 : ℕ) : ℝ) * y)| ≤ 1 := by
          rw [abs_div, abs_of_pos hky, div_le_one hky]
          exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hky)
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos hr0 _),
          abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ))]
        calc _ ≤ (1 * 1 * r ^ (k + 1)) / 1 :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul (Real.abs_cos_le_one _) hs_le (abs_nonneg _) zero_le_one)
                  (pow_nonneg hr0.le _)) zero_lt_one (by exact_mod_cast Nat.succ_pos k)
          _ = r ^ (k + 1) := by ring
      have hSp_eq : (∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
            (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) / (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
            (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))) =
          Real.cos θ * (Real.sin y / y) * r +
            ∑' k : ℕ, Real.cos (((k + 2 : ℕ) : ℝ) * θ) *
              (Real.sin (((k + 2 : ℕ) : ℝ) * y) / (((k + 2 : ℕ) : ℝ) * y)) *
              r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) := by
        have hcongr : (∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
              (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
              (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))) =
            ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * θ) *
              (Real.sin (((k + 1 : ℕ) : ℝ) * y) / (((k + 1 : ℕ) : ℝ) * y)) *
              r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
          refine tsum_congr fun k ↦ ?_
          dsimp only [θ, y]
          rw [div_eq_mul_inv, mul_inv, hcos_sum k,
            mul_assoc (((k + 1 : ℕ) : ℝ)) T₀, mul_assoc (((k + 1 : ℕ) : ℝ)) a]
          ring
        rw [hcongr, hSp_sum.tsum_eq_zero_add]
        simp only [zero_add, Nat.cast_one, one_mul, pow_one, div_one]
      -- Step 1a: Replace sinc((k+2)y) by 1 for k ≥ 0 with error ≤ (4/3) a^2 (log p)^2 / p^2
      have hcos_tail_sum : Summable (fun k : ℕ ↦
          Real.cos (((k + 2 : ℕ) : ℝ) * θ) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) := by
        refine Summable.of_norm ?_
        have hgeom := (summable_geometric_of_lt_one hr0.le (by linarith)).comp_injective
          (add_left_injective 2)
        refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hr0 _),
          abs_of_pos (by positivity : (0 : ℝ) < (k + 2 : ℕ))]
        calc _ ≤ (1 * r ^ (k + 2)) / 1 :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (pow_nonneg hr0.le _))
                zero_lt_one (by exact_mod_cast (by omega : 1 ≤ k + 2))
          _ = r ^ (k + 2) := by ring
      have hstep1a : |(∑' k : ℕ, Real.cos (((k + 2 : ℕ) : ℝ) * θ) *
            (Real.sin (((k + 2 : ℕ) : ℝ) * y) / (((k + 2 : ℕ) : ℝ) * y)) *
            r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) -
          (∑' k : ℕ, Real.cos (((k + 2 : ℕ) : ℝ) * θ) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ))| ≤
          (4 / 3) * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2) := by
        have hSp_tail : Summable (fun k : ℕ ↦ Real.cos (((k + 2 : ℕ) : ℝ) * θ) *
            (Real.sin (((k + 2 : ℕ) : ℝ) * y) / (((k + 2 : ℕ) : ℝ) * y)) *
            r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) :=
          (hSp_sum.comp_injective Nat.succ_injective).congr fun k ↦ by
            simp only [Function.comp_apply]
        rw [← hSp_tail.tsum_sub hcos_tail_sum]
        have hdom_sum : HasSum (fun k : ℕ ↦ (y ^ 2 / 6) * (((k + 2 : ℕ) : ℝ) * r ^ (k + 2)))
            ((y ^ 2 / 6) * (r ^ 2 * (2 - r) / (1 - r) ^ 2)) := by
          have h1 := hasSum_coe_mul_geometric_of_norm_lt_one
            (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hr0]; linarith)
          -- ∑_{n≥0} n r^n = r/(1-r)^2, so ∑_{k≥0} (k+2) r^(k+2) = r^2(2-r)/(1-r)^2
          rw [← hasSum_nat_add_iff' 2] at h1
          have h01 : (∑ i ∈ Finset.range 2, (i : ℝ) * r ^ i) = r := by
            simp [Finset.sum_range_succ]
          rw [h01] at h1
          have heq : r / (1 - r) ^ 2 - r = r ^ 2 * (2 - r) / (1 - r) ^ 2 := by
            field_simp [(by linarith : 1 - r ≠ 0)]; ring
          rw [heq] at h1
          exact h1.mul_left (y ^ 2 / 6)
        have hle_k : ∀ k : ℕ,
            ‖Real.cos (((k + 2 : ℕ) : ℝ) * θ) *
                (Real.sin (((k + 2 : ℕ) : ℝ) * y) / (((k + 2 : ℕ) : ℝ) * y)) *
                r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) -
              Real.cos (((k + 2 : ℕ) : ℝ) * θ) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)‖ ≤
            (y ^ 2 / 6) * (((k + 2 : ℕ) : ℝ) * r ^ (k + 2)) := by
          intro k
          set t : ℝ := ((k + 2 : ℕ) : ℝ) * y
          have ht0 : 0 < t := by positivity
          have hdiff_sinc : |Real.sin t / t - 1| ≤ t ^ 2 / 6 := by
            have hss := zero_le_sub_sin_le_cube ht0.le
            rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one ht0]; linarith [hss.1]),
              (show 1 - Real.sin t / t = (t - Real.sin t) / t by field_simp [ht0.ne'])]
            calc (t - Real.sin t) / t ≤ (t ^ 3 / 6) / t :=
                  div_le_div_of_nonneg_right hss.2 ht0.le
              _ = t ^ 2 / 6 := by field_simp [ht0.ne']
          rw [Real.norm_eq_abs, show Real.cos (((k + 2 : ℕ) : ℝ) * θ) *
                (Real.sin t / t) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) -
              Real.cos (((k + 2 : ℕ) : ℝ) * θ) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) =
              Real.cos (((k + 2 : ℕ) : ℝ) * θ) * (Real.sin t / t - 1) *
                (r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) by ring,
            abs_mul, abs_mul, abs_of_pos (div_pos (pow_pos hr0 _) (by positivity))]
          calc _ ≤ 1 * (t ^ 2 / 6) * (r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (Real.abs_cos_le_one _) hdiff_sinc (abs_nonneg _) zero_le_one)
                  (by positivity)
            _ = (y ^ 2 / 6) * (((k + 2 : ℕ) : ℝ) * r ^ (k + 2)) := by
                dsimp only [t]; field_simp [(by positivity : ((k + 2 : ℕ) : ℝ) ≠ 0)]
        calc _ = ‖∑' k : ℕ, (Real.cos (((k + 2 : ℕ) : ℝ) * θ) *
                  (Real.sin (((k + 2 : ℕ) : ℝ) * y) / (((k + 2 : ℕ) : ℝ) * y)) *
                  r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) -
                Real.cos (((k + 2 : ℕ) : ℝ) * θ) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ))‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∑' k : ℕ, ‖Real.cos (((k + 2 : ℕ) : ℝ) * θ) *
                  (Real.sin (((k + 2 : ℕ) : ℝ) * y) / (((k + 2 : ℕ) : ℝ) * y)) *
                  r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) -
                Real.cos (((k + 2 : ℕ) : ℝ) * θ) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)‖ :=
              norm_tsum_le_tsum_norm
                (hdom_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_k)
          _ ≤ ∑' k : ℕ, (y ^ 2 / 6) * (((k + 2 : ℕ) : ℝ) * r ^ (k + 2)) :=
              Summable.tsum_le_tsum hle_k
                (hdom_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_k)
                hdom_sum.summable
          _ = (y ^ 2 / 6) * (r ^ 2 * (2 - r) / (1 - r) ^ 2) := hdom_sum.tsum_eq
          _ ≤ (y ^ 2 / 6) * (8 * (p : ℝ) ^ (-2 : ℤ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hnum : r ^ 2 * (2 - r) ≤ 2 * (p : ℝ) ^ (-2 : ℤ) := by
                rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← inv_pow]
                have hr2 : r ^ 2 ≤ ((p : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ hr0.le hr_le_invp 2
                nlinarith
              have hden : (1 / 4 : ℝ) ≤ (1 - r) ^ 2 := by nlinarith
              calc r ^ 2 * (2 - r) / (1 - r) ^ 2
                  ≤ (2 * (p : ℝ) ^ (-2 : ℤ)) / (1 / 4) :=
                    div_le_div₀ (by positivity) hnum (by norm_num) hden
                _ = 8 * (p : ℝ) ^ (-2 : ℤ) := by ring
          _ = (4 / 3) * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2) := by
              dsimp only [y]; rw [zpow_neg, zpow_two]; ring
      -- Step 1b: Compare cos θ * (sin y / y) * r + ∑_{k≥2} cos(k θ) r^k / k against
      -- -(sin y / y) * r + (-log(1 + r) + r)
      have hstep1b : -(Real.sin y / y * r) + (-Real.log (1 + r) + r) -
          (if p = 2 then a ^ 2 * Real.log 2 ^ 2 / 6
            else if p = 3 then a ^ 2 * Real.log 3 ^ 2 / 9 else 0) ≤
          Real.cos θ * (Real.sin y / y) * r +
            ∑' k : ℕ, Real.cos (((k + 2 : ℕ) : ℝ) * θ) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) := by
        by_cases hp23 : p = 2 ∨ p = 3
        · -- For p ∈ {2, 3}: use triangle inequality -log ‖1 - r e^{i θ}‖ ≥ -log(1 + r)
          have hfull_eq : Real.cos θ * r +
              ∑' k : ℕ, Real.cos (((k + 2 : ℕ) : ℝ) * θ) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) =
              -Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ := by
            set w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
            have hw_norm : ‖w‖ = r := by
              dsimp only [w]
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            have hw_lt1 : ‖w‖ < 1 := by rw [hw_norm]; linarith
            have hts := Complex.hasSum_taylorSeries_neg_log hw_lt1
            have h0 : (fun n : ℕ ↦ w ^ n / (n : ℂ)) 0 = 0 := by simp
            rw [← hasSum_nat_add_iff' 1] at hts
            have hts' : HasSum (fun n : ℕ ↦ w ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
                (-Complex.log (1 - w)) := by simpa [h0] using hts
            have hre := congrArg Complex.re hts'.tsum_eq
            rw [Complex.re_tsum hts'.summable, neg_re, Complex.log_re] at hre
            rw [← hre]
            have hsum_re : Summable (fun n : ℕ ↦ (w ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).re) :=
              Complex.reCLM.summable hts'.summable
            rw [hsum_re.tsum_eq_zero_add]
            have hterm : ∀ n : ℕ, (w ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).re =
                Real.cos (((n + 1 : ℕ) : ℝ) * θ) * r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
              intro n
              have hpow : w ^ (n + 1) =
                  ((r ^ (n + 1) : ℝ) : ℂ) * Complex.exp ((((n + 1 : ℕ) : ℝ) * θ : ℝ) * I) := by
                dsimp only [w]
                rw [mul_pow, ← Complex.exp_nat_mul]
                congr 1
                · push_cast; rfl
                · congr 1; push_cast; ring
              rw [hpow, show ((r ^ (n + 1) : ℝ) : ℂ) *
                    Complex.exp ((((n + 1 : ℕ) : ℝ) * θ : ℝ) * I) / ((n + 1 : ℕ) : ℂ) =
                  (((r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
                    Complex.exp ((((n + 1 : ℕ) : ℝ) * θ : ℝ) * I) by push_cast; ring,
                Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
              ring
            simp_rw [hterm]
            simp only [zero_add, Nat.cast_one, one_mul, pow_one, div_one]
          have htri : -Real.log (1 + r) ≤
              -Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ := by
            rw [neg_le_neg_iff]
            refine Real.log_le_log (norm_pos_iff.mpr (by
              intro h
              have : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = 1 := by
                have h1 : (r : ℂ) * Complex.exp ((θ : ℂ) * I) = 1 := (sub_eq_zero.mp h).symm
                rw [h1, norm_one]
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
                Complex.norm_exp_ofReal_mul_I, mul_one] at this
              linarith)) ?_
            calc ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * I)‖
                ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ := norm_sub_le _ _
              _ = 1 + r := by
                  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
                    Complex.norm_exp_ofReal_mul_I, mul_one]
          have h1_sinc : 1 - Real.sin y / y ≤ y ^ 2 / 6 := by
            have hss := zero_le_sub_sin_le_cube hy0.le
            rw [(show 1 - Real.sin y / y = (y - Real.sin y) / y by field_simp [hy0.ne'])]
            calc (y - Real.sin y) / y ≤ (y ^ 3 / 6) / y :=
                  div_le_div_of_nonneg_right hss.2 hy0.le
              _ = y ^ 2 / 6 := by field_simp [hy0.ne']
          have h1_sinc_nn : 0 ≤ 1 - Real.sin y / y := by
            rw [sub_nonneg, div_le_one hy0]; linarith [(zero_le_sub_sin_le_cube hy0.le).1]
          have hcos_err : -(2 * (1 - Real.sin y / y) * r) ≤
              (Real.cos θ + 1) * (Real.sin y / y - 1) * r := by
            have hle2 : Real.cos θ + 1 ≤ 2 := by linarith [Real.cos_le_one θ]
            nlinarith [mul_nonneg h1_sinc_nn hr0.le]
          have h2err : 2 * (1 - Real.sin y / y) * r ≤
              (if p = 2 then a ^ 2 * Real.log 2 ^ 2 / 6
                else if p = 3 then a ^ 2 * Real.log 3 ^ 2 / 9 else 0) := by
            rcases hp23 with rfl | rfl
            · simp only [↓reduceIte]
              have hr2 : r ≤ 1 / 2 := hr_le_half
              calc 2 * (1 - Real.sin y / y) * r ≤ 2 * (y ^ 2 / 6) * (1 / 2) := by
                    nlinarith
                _ = a ^ 2 * Real.log 2 ^ 2 / 6 := by dsimp only [y]; norm_num; ring
            · simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
              have hr3 : r ≤ 1 / 3 := by simpa [one_div] using hr_le_invp
              calc 2 * (1 - Real.sin y / y) * r ≤ 2 * (y ^ 2 / 6) * (1 / 3) := by
                    nlinarith
                _ = a ^ 2 * Real.log 3 ^ 2 / 9 := by dsimp only [y]; norm_num; ring
          linarith
        · -- For p ≥ 5: r < 1 / 5 and exact positive lower bound (sin 1 - 9/16) ≥ 0!
          have hp5 : 5 ≤ p := by
            have hne2 : p ≠ 2 := fun h ↦ hp23 (Or.inl h)
            have hne3 : p ≠ 3 := fun h ↦ hp23 (Or.inr h)
            have hne4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
            have h2le := hp.two_le
            omega
          have hr5 : r ≤ 1 / 5 :=
            hr_le_invp.trans (by
              rw [inv_eq_one_div, div_le_div_iff₀ hp0 (by norm_num)]
              have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
              linarith)
          have hif0 : (if p = 2 then a ^ 2 * Real.log 2 ^ 2 / 6
              else if p = 3 then a ^ 2 * Real.log 3 ^ 2 / 9 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          rw [hif0, sub_zero, ← hneg_log_sum.tsum_eq]
          have hdiff_eq : (Real.cos θ * (Real.sin y / y) * r +
                ∑' k : ℕ, Real.cos (((k + 2 : ℕ) : ℝ) * θ) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) -
              (-(Real.sin y / y * r) +
                ∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) =
              (1 + Real.cos θ) * (Real.sin y / y) * r +
                ∑' k : ℕ, (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (k + 2)) *
                  r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) := by
            have hsub := hcos_tail_sum.tsum_sub hneg_log_sum.summable
            have hcongr_sub :
                (∑' k : ℕ, (Real.cos (((k + 2 : ℕ) : ℝ) * θ) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) -
                  (-1 : ℝ) ^ (k + 2) * r ^ (k + 2) / ((k + 2 : ℕ) : ℝ))) =
                ∑' k : ℕ, (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (k + 2)) *
                  r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) := tsum_congr fun k ↦ by ring
            linarith
          suffices hnn : 0 ≤ (1 + Real.cos θ) * (Real.sin y / y) * r +
              ∑' k : ℕ, (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (k + 2)) *
                r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) by linarith
          have hsinc_ge : 5 / 6 ≤ Real.sin y / y := by
            have hss := zero_le_sub_sin_le_cube hy0.le
            have h1 : 1 - Real.sin y / y ≤ y ^ 2 / 6 := by
              rw [(show 1 - Real.sin y / y = (y - Real.sin y) / y by field_simp [hy0.ne'])]
              calc (y - Real.sin y) / y ≤ (y ^ 3 / 6) / y :=
                    div_le_div_of_nonneg_right hss.2 hy0.le
                _ = y ^ 2 / 6 := by field_simp [hy0.ne']
            nlinarith
          have htail_ge : -(9 / 16 * ((1 + Real.cos θ) * r)) ≤
              ∑' k : ℕ, (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (k + 2)) *
                r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) := by
            have h5_sum : HasSum
                (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (1 / 5 : ℝ) ^ (k + 1)) (9 / 16) := by
              have h1 := hasSum_coe_mul_geometric_of_norm_lt_one
                (show ‖(1 / 5 : ℝ)‖ < 1 by norm_num)
              rw [← hasSum_nat_add_iff' 2] at h1
              have h01 : (∑ i ∈ Finset.range 2, (i : ℝ) * (1 / 5 : ℝ) ^ i) = 1 / 5 := by
                simp [Finset.sum_range_succ]
              rw [h01] at h1
              have hmul := h1.mul_left (5 : ℝ)
              have hval : (5 : ℝ) * ((1 / 5 : ℝ) / (1 - 1 / 5) ^ 2 - 1 / 5) = 9 / 16 := by norm_num
              rw [hval] at hmul
              refine hmul.congr_fun fun k ↦ by rw [pow_succ]; ring
            have hdom_sum := h5_sum.mul_left ((1 + Real.cos θ) * r)
            have hsum_abs : Summable (fun k : ℕ ↦
                ‖(Real.cos (((k + 2 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (k + 2)) *
                  r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)‖) := by
              refine hdom_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
              rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hr0 _),
                abs_of_pos (by positivity : (0 : ℝ) < (k + 2 : ℕ))]
              have hc := abs_cos_nat_mul_sub_neg_one_pow_le (k + 2) θ
              have hrpow : r ^ (k + 1) ≤ (1 / 5 : ℝ) ^ (k + 1) :=
                pow_le_pow_left₀ hr0.le hr5 (k + 1)
              have h1c : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
              calc |Real.cos (((k + 2 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (k + 2)| *
                    r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)
                  ≤ (((k + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.cos θ)) *
                    (r * (1 / 5 : ℝ) ^ (k + 1)) / ((k + 2 : ℕ) : ℝ) := by
                    apply div_le_div_of_nonneg_right _ (by positivity)
                    rw [show r ^ (k + 2) = r * r ^ (k + 1) by ring]
                    exact mul_le_mul hc (mul_le_mul_of_nonneg_left hrpow hr0.le)
                      (by positivity) (by positivity)
                _ = ((1 + Real.cos θ) * r) * (((k + 2 : ℕ) : ℝ) * (1 / 5 : ℝ) ^ (k + 1)) := by
                    field_simp [(by positivity : ((k + 2 : ℕ) : ℝ) ≠ 0)]
            have habs_le : |∑' k : ℕ, (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (k + 2)) *
                  r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)| ≤ 9 / 16 * ((1 + Real.cos θ) * r) := by
              calc _ = ‖∑' k : ℕ, (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (k + 2)) *
                    r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)‖ := (Real.norm_eq_abs _).symm
                _ ≤ ∑' k : ℕ, ‖(Real.cos (((k + 2 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (k + 2)) *
                    r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)‖ := norm_tsum_le_tsum_norm hsum_abs
                _ ≤ ∑' k : ℕ, ((1 + Real.cos θ) * r) *
                    (((k + 2 : ℕ) : ℝ) * (1 / 5 : ℝ) ^ (k + 1)) :=
                  Summable.tsum_le_tsum (fun k ↦ by
                    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hr0 _),
                      abs_of_pos (by positivity : (0 : ℝ) < (k + 2 : ℕ))]
                    have hc := abs_cos_nat_mul_sub_neg_one_pow_le (k + 2) θ
                    have hrpow : r ^ (k + 1) ≤ (1 / 5 : ℝ) ^ (k + 1) :=
                      pow_le_pow_left₀ hr0.le hr5 (k + 1)
                    have h1c : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
                    calc _ ≤ (((k + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.cos θ)) *
                          (r * (1 / 5 : ℝ) ^ (k + 1)) / ((k + 2 : ℕ) : ℝ) := by
                          apply div_le_div_of_nonneg_right _ (by positivity)
                          rw [show r ^ (k + 2) = r * r ^ (k + 1) by ring]
                          exact mul_le_mul hc (mul_le_mul_of_nonneg_left hrpow hr0.le)
                            (by positivity) (by positivity)
                      _ = ((1 + Real.cos θ) * r) *
                          (((k + 2 : ℕ) : ℝ) * (1 / 5 : ℝ) ^ (k + 1)) := by
                          field_simp [(by positivity : ((k + 2 : ℕ) : ℝ) ≠ 0)])
                    hsum_abs hdom_sum.summable
                _ = ((1 + Real.cos θ) * r) * (9 / 16) := hdom_sum.tsum_eq
                _ = 9 / 16 * ((1 + Real.cos θ) * r) := mul_comm _ _
            linarith [(abs_le.mp habs_le).1]
          have h1c : 0 ≤ (1 + Real.cos θ) * r :=
            mul_nonneg (by linarith [Real.neg_one_le_cos θ]) hr0.le
          nlinarith
      -- Combine 1a and 1b
      have hsy_eq : |Real.sin (a * Real.log p)| / ((p : ℝ) ^ (1 + σ) * (a * Real.log p)) =
          Real.sin y / y * r := by
        rw [show a * Real.log p = y from rfl, abs_of_nonneg hsin_nn]
        dsimp only [y, r]
        field_simp [hy0.ne', (Real.rpow_pos_of_pos hp0 _).ne']
      rw [hSp_eq, hsy_eq]
      have h1a_lo := (abs_le.mp hstep1a).1
      linarith
    · simp only [hpX, ↓reduceIte]
      push Not at hpX
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (one_lt_two.trans_le hp2)
      set r : ℝ := ((p : ℝ) ^ (1 + σ))⁻¹
      set y : ℝ := a * Real.log p
      set θ : ℝ := T₀ * Real.log p
      have hr0 : 0 < r := by positivity
      have hr_le_invp : r ≤ (p : ℝ)⁻¹ := by
        dsimp only [r]; rw [inv_le_inv₀ (Real.rpow_pos_of_pos hp0 _) hp0]
        calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p : ℝ) ^ (1 + σ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hp2) (by linarith)
      have hr_le_half : r ≤ 1 / 2 :=
        hr_le_invp.trans (by rw [inv_eq_one_div, div_le_div_iff₀ hp0 zero_lt_two]; linarith)
      have hcos_sum : ∀ k : ℕ, ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))⁻¹ = r ^ (k + 1) := by
        intro k; dsimp only [r]
        rw [mul_comm (((k + 1 : ℕ) : ℝ)), Real.rpow_mul hp0.le, Real.rpow_natCast, inv_pow]
      have hSp_sum : Summable (fun k : ℕ ↦
          Real.cos (((k + 1 : ℕ) : ℝ) * θ) *
            (Real.sin (((k + 1 : ℕ) : ℝ) * y) / (((k + 1 : ℕ) : ℝ) * y)) *
            r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
        refine Summable.of_norm ?_
        have hgeom := (summable_geometric_of_lt_one hr0.le (by linarith)).comp_injective
          Nat.succ_injective
        refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        have hky : 0 < ((k + 1 : ℕ) : ℝ) * y := by positivity
        have hs_le : |Real.sin (((k + 1 : ℕ) : ℝ) * y) / (((k + 1 : ℕ) : ℝ) * y)| ≤ 1 := by
          rw [abs_div, abs_of_pos hky, div_le_one hky]
          exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hky)
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos hr0 _),
          abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ))]
        calc _ ≤ (1 * 1 * r ^ (k + 1)) / 1 :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul (Real.abs_cos_le_one _) hs_le (abs_nonneg _) zero_le_one)
                  (pow_nonneg hr0.le _)) zero_lt_one (by exact_mod_cast Nat.succ_pos k)
          _ = r ^ (k + 1) := by ring
      have hSp_eq : (∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
            (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) / (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
            (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))) =
          Real.cos θ * (Real.sin y / y) * r +
            ∑' k : ℕ, Real.cos (((k + 2 : ℕ) : ℝ) * θ) *
              (Real.sin (((k + 2 : ℕ) : ℝ) * y) / (((k + 2 : ℕ) : ℝ) * y)) *
              r ^ (k + 2) / ((k + 2 : ℕ) : ℝ) := by
        have hcongr : (∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
              (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
              (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))) =
            ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * θ) *
              (Real.sin (((k + 1 : ℕ) : ℝ) * y) / (((k + 1 : ℕ) : ℝ) * y)) *
              r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
          refine tsum_congr fun k ↦ ?_
          dsimp only [θ, y]
          rw [div_eq_mul_inv, mul_inv, hcos_sum k,
            mul_assoc (((k + 1 : ℕ) : ℝ)) T₀, mul_assoc (((k + 1 : ℕ) : ℝ)) a]
          ring
        rw [hcongr, hSp_sum.tsum_eq_zero_add]
        simp only [zero_add, Nat.cast_one, one_mul, pow_one, div_one]
      have hk1_ge : -(|Real.sin y| / y * r) ≤ Real.cos θ * (Real.sin y / y) * r := by
        have hy0 : 0 < y := mul_pos ha hlp
        have h1 : |Real.cos θ * (Real.sin y / y) * r| ≤ |Real.sin y| / y * r := by
          rw [abs_mul, abs_mul, abs_div, abs_of_pos hy0, abs_of_pos hr0]
          calc |Real.cos θ| * (|Real.sin y| / y) * r
              ≤ 1 * (|Real.sin y| / y) * r := by
                gcongr; exact Real.abs_cos_le_one θ
            _ = |Real.sin y| / y * r := by ring
        linarith [(abs_le.mp h1).1]
      have htail_bd : |∑' k : ℕ, Real.cos (((k + 2 : ℕ) : ℝ) * θ) *
            (Real.sin (((k + 2 : ℕ) : ℝ) * y) / (((k + 2 : ℕ) : ℝ) * y)) *
            r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)| ≤ 1 / (p : ℝ) ^ 2 := by
        have hgeom : HasSum (fun k : ℕ ↦ r ^ (k + 2) / 2) (r ^ 2 / (2 * (1 - r))) := by
          have h := (hasSum_geometric_of_lt_one hr0.le (by linarith)).mul_left (r ^ 2 / 2)
          rw [(show r ^ 2 / 2 * (1 - r)⁻¹ = r ^ 2 / (2 * (1 - r)) by
            field_simp [(by linarith : 1 - r ≠ 0)])] at h
          exact h.congr_fun fun k ↦ by ring
        have hle_k : ∀ k : ℕ, ‖Real.cos (((k + 2 : ℕ) : ℝ) * θ) *
            (Real.sin (((k + 2 : ℕ) : ℝ) * y) / (((k + 2 : ℕ) : ℝ) * y)) *
            r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)‖ ≤ r ^ (k + 2) / 2 := by
          intro k
          have hky : 0 < ((k + 2 : ℕ) : ℝ) * y := by positivity
          have hs_le : |Real.sin (((k + 2 : ℕ) : ℝ) * y) / (((k + 2 : ℕ) : ℝ) * y)| ≤ 1 := by
            rw [abs_div, abs_of_pos hky, div_le_one hky]
            exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hky)
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos hr0 _),
            abs_of_pos (by positivity : (0 : ℝ) < (k + 2 : ℕ))]
          calc _ ≤ (1 * 1 * r ^ (k + 2)) / 2 :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul (Real.abs_cos_le_one _) hs_le (abs_nonneg _) zero_le_one)
                    (pow_nonneg hr0.le _)) zero_lt_two (by exact_mod_cast (by omega : 2 ≤ k + 2))
            _ = r ^ (k + 2) / 2 := by ring
        calc _ = ‖∑' k : ℕ, Real.cos (((k + 2 : ℕ) : ℝ) * θ) *
              (Real.sin (((k + 2 : ℕ) : ℝ) * y) / (((k + 2 : ℕ) : ℝ) * y)) *
              r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' k : ℕ, ‖Real.cos (((k + 2 : ℕ) : ℝ) * θ) *
              (Real.sin (((k + 2 : ℕ) : ℝ) * y) / (((k + 2 : ℕ) : ℝ) * y)) *
              r ^ (k + 2) / ((k + 2 : ℕ) : ℝ)‖ :=
            norm_tsum_le_tsum_norm (hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_k)
          _ ≤ ∑' k : ℕ, r ^ (k + 2) / 2 :=
            Summable.tsum_le_tsum hle_k
              (hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_k) hgeom.summable
          _ = r ^ 2 / (2 * (1 - r)) := hgeom.tsum_eq
          _ ≤ ((p : ℝ)⁻¹) ^ 2 / 1 := by
              apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hr0.le hr_le_invp 2)
                zero_lt_one (by linarith)
          _ = 1 / (p : ℝ) ^ 2 := by rw [div_one, inv_pow, one_div]
      have hlog_bd : -Real.log (1 + r) + r ≤ 1 / (p : ℝ) ^ 2 := by
        -- log(1 + r) ≥ r / (1 + r) = r - r^2 / (1 + r) ≥ r - r^2
        have h1 : r / (1 + r) ≤ Real.log (1 + r) := by
          have := Real.log_le_sub_one_of_pos (show 0 < (1 + r)⁻¹ by positivity)
          rw [Real.log_inv] at this
          have heq : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp [(by linarith : 1 + r ≠ 0)]; ring
          linarith
        have h2 : r - r / (1 + r) ≤ r ^ 2 := by
          rw [show r - r / (1 + r) = r ^ 2 / (1 + r) by
            field_simp [(by linarith : 1 + r ≠ 0)]; ring]
          exact div_le_self (sq_nonneg r) (by linarith)
        have h3 : r ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
          rw [← one_div_pow]
          exact pow_le_pow_left₀ hr0.le (by simpa [one_div] using hr_le_invp) 2
        linarith
      have hsy_eq : |Real.sin (a * Real.log p)| / ((p : ℝ) ^ (1 + σ) * (a * Real.log p)) =
          |Real.sin y| / y * r := by
        dsimp only [y, r]; field_simp [(mul_pos ha hlp).ne', (Real.rpow_pos_of_pos hp0 _).ne']
      rw [hSp_eq, hsy_eq]
      have h2p : 2 / (p : ℝ) ^ 2 = 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 2 := by ring
      linarith [(abs_le.mp htail_bd).1]
  · simp only [hp, ↓reduceIte, sub_self, le_rfl]

/-- **Unconditional short-interval $L^1$ lower bound for $\|\zeta(1 + i t)\|$**
(`\label{thm:lseries-zeta-short-lower}`(i)): there exists a constant $C_{\mathrm{low}} > 0$
such that for all $\delta \in (0, 1]$ and all $T \in \mathbb{R}$ with $0 \notin [T, T + \delta]$,
$$\int_T^{T + \delta} \|\zeta(1 + i t)\|\,dt
  \ge \frac{e^{-\gamma} \pi^2}{24}\,\delta^2 - C_{\mathrm{low}}\,\delta^4.$$ -/
theorem exists_short_interval_integral_norm_ge :
    ∃ C_low : ℝ, 0 < C_low ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℝ,
      (0 : ℝ) ∉ Set.Icc T (T + δ) →
      shortIntervalDirectConst * δ ^ 2 - C_low * δ ^ 4 ≤
        ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ := by
  obtain ⟨C, hC, hSM⟩ := exists_abs_tsum_prime_abs_sinc_add_defect_sub_le
  -- Summability of (log p)^2 / p^2
  have hsum_logsq : Summable
      (fun p : ℕ ↦ if p.Prime then Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2 else 0) := by
    have h32 : Summable (fun n : ℕ ↦ 16 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 16
    refine h32.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) fun p ↦ ?_
    split_ifs with hp
    · have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have hlog_le : Real.log (p : ℝ) ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : Real.log ((p : ℝ) ^ (1 / 4 : ℝ)) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp0 _)).trans (by linarith)
        rw [Real.log_rpow hp0] at h1; linarith
      have hsq : Real.log (p : ℝ) ^ 2 ≤ 16 * (p : ℝ) ^ (1 / 2 : ℝ) := by
        calc Real.log (p : ℝ) ^ 2 ≤ (4 * (p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) hlog_le 2
          _ = 16 * ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
          _ = 16 * (p : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
      calc Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2
          ≤ (16 * (p : ℝ) ^ (1 / 2 : ℝ)) / (p : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hsq (sq_nonneg _)
        _ = 16 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← Real.rpow_natCast (p : ℝ) 2, div_eq_mul_inv, mul_assoc,
              ← Real.rpow_neg hp0.le, ← Real.rpow_add hp0, ← Real.rpow_neg hp0.le]
            norm_num
    · positivity
  set S_logsq : ℝ := ∑' p : ℕ, if p.Prime then Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2 else 0
  have hS_logsq_nn : 0 ≤ S_logsq := tsum_nonneg fun p ↦ by split_ifs <;> positivity
  set C_err : ℝ := C + 4 / 3 * S_logsq + (Real.log 2 ^ 2 / 6 + Real.log 3 ^ 2 / 9) + 8 * Real.log 4
  have hC_err_pos : 0 < C_err := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  refine ⟨shortIntervalDirectConst * C_err / 4, by
      have := shortIntervalDirectConst_pos; positivity,
    fun δ hδ hδ1 T hT0 ↦ ?_⟩
  set a : ℝ := δ / 2
  set T₀ : ℝ := T + a
  have ha : 0 < a := half_pos hδ
  have ha_half : a ≤ 1 / 2 := by dsimp only [a]; linarith
  -- Step 1: Uniform lower bound on Re(s) = 1 + σ for all σ > 0
  have hσ_lb : ∀ σ : ℝ, 0 < σ →
      Real.exp (-(∑' p : ℕ, if p.Prime then
            |Real.sin (a * Real.log p)| / ((p : ℝ) ^ (1 + σ) * (a * Real.log p)) else 0) +
          (∑' p : ℕ, if p.Prime then
            -Real.log (1 + ((p : ℝ) ^ (1 + σ))⁻¹) + ((p : ℝ) ^ (1 + σ))⁻¹ else 0) -
          (4 / 3 * S_logsq + (Real.log 2 ^ 2 / 6 + Real.log 3 ^ 2 / 9) + 8 * Real.log 4) * a ^ 2) ≤
        (2 * a)⁻¹ * ∫ t in T..(T + δ), ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖ := by
    intro σ hσ
    have hcont : ContinuousOn (fun u : ℝ ↦
        Real.log ‖riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖) (Set.Icc (-a) a) := by
      have hc1 : Continuous (fun u : ℝ ↦ (1 : ℂ) + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I) := by
        fun_prop
      have hc2 : Continuous (fun u : ℝ ↦ riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)) :=
        continuous_iff_continuousAt.mpr fun u ↦
          (differentiableAt_riemannZeta (by
            intro h; have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
            hc1.continuousAt
      exact hc2.continuousOn.norm.log fun u _ ↦
        norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simp [hσ]))
    have hj := exp_avg_le_avg_exp (a := -a) (b := a) (by linarith) hcont
    rw [show a - -a = 2 * a by ring] at hj
    have hexp_eq : (∫ u in (-a)..a,
        Real.exp (Real.log ‖riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖)) =
        ∫ t in T..(T + δ), ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖ := by
      have h1 : (∫ u in (-a)..a,
          Real.exp (Real.log ‖riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖)) =
          ∫ u in (-a)..a, ‖riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖ := by
        refine intervalIntegral.integral_congr fun u _ ↦ Real.exp_log
          (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simp [hσ])))
      rw [h1]
      have hsh := intervalIntegral.integral_comp_add_left
        (fun t : ℝ ↦ ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖) T₀ (a := -a) (b := a)
      rw [show T₀ + -a = T by dsimp only [T₀]; ring,
        show T₀ + a = T + δ by dsimp only [T₀, a]; ring] at hsh
      exact hsh
    rw [hexp_eq, avg_log_norm_riemannZeta hσ ha T₀] at hj
    refine le_trans (Real.exp_le_exp.mpr ?_) hj
    -- Prime-by-prime lower bound on S_p(σ)
    let Sp : ℕ → ℝ := fun p ↦ if p.Prime then
      ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
        (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) / (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
        (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) else 0
    let target : ℕ → ℝ := fun p ↦ if p.Prime then
      -(|Real.sin (a * Real.log p)| / ((p : ℝ) ^ (1 + σ) * (a * Real.log p))) +
        (-Real.log (1 + ((p : ℝ) ^ (1 + σ))⁻¹) + ((p : ℝ) ^ (1 + σ))⁻¹) else 0
    let err : ℕ → ℝ := fun p ↦ if p.Prime then
      if (p : ℝ) ≤ Real.exp (1 / a) then
        (4 / 3) * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2) +
          (if p = 2 then a ^ 2 * Real.log 2 ^ 2 / 6
            else if p = 3 then a ^ 2 * Real.log 3 ^ 2 / 9 else 0)
      else 2 / (p : ℝ) ^ 2
    else 0
    have hprime_lb : ∀ p : ℕ, target p - err p ≤ Sp p := fun p ↦
      direct_prime_lower_bound ha hσ T₀ p
    -- Summability of target, err, and Sp
    have hsum_t1 : Summable (fun p : ℕ ↦ if p.Prime then
        |Real.sin (a * Real.log p)| / ((p : ℝ) ^ (1 + σ) * (a * Real.log p)) else 0) := by
      refine (summable_prime_abs_sinc ha).of_nonneg_of_le (fun p ↦ by
        split_ifs with hp
        · exact div_nonneg (abs_nonneg _) (mul_nonneg (Real.rpow_pos_of_pos
            (Nat.cast_pos.mpr hp.pos) _).le (mul_nonneg ha.le
            (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))))
        · exact le_rfl) (fun p ↦ by
        split_ifs with hp
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
          have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (one_lt_two.trans_le hp2)
          apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          apply mul_le_mul_of_nonneg_right _ (mul_pos ha hlp).le
          calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ (1 + σ) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hp2) (by linarith)
        · exact le_rfl)
    have hsum_t2 : Summable (fun p : ℕ ↦ if p.Prime then
        -Real.log (1 + ((p : ℝ) ^ (1 + σ))⁻¹) + ((p : ℝ) ^ (1 + σ))⁻¹ else 0) := by
      refine EulerProduct.summable_prime_one_div_sq.of_nonneg_of_le (fun p ↦ by
        split_ifs with hp
        · have hpos : 0 < ((p : ℝ) ^ (1 + σ))⁻¹ := by
            have : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos; positivity
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ((p : ℝ) ^ (1 + σ))⁻¹ by linarith)]
        · exact le_rfl) (fun p ↦ by
        split_ifs with hp
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
          set r : ℝ := ((p : ℝ) ^ (1 + σ))⁻¹
          have hr0 : 0 < r := by positivity
          have hr_inv : r ≤ (p : ℝ)⁻¹ := by
            dsimp only [r]; rw [inv_le_inv₀ (Real.rpow_pos_of_pos hp0 _) hp0]
            calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (p : ℝ) ^ (1 + σ) :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hp2) (by linarith)
          have h1 : r / (1 + r) ≤ Real.log (1 + r) := by
            have := Real.log_le_sub_one_of_pos (show 0 < (1 + r)⁻¹ by positivity)
            rw [Real.log_inv] at this
            have heq : 1 - (1 + r)⁻¹ = r / (1 + r) := by
              field_simp [(by linarith : 1 + r ≠ 0)]; ring
            linarith
          have h2 : r - r / (1 + r) ≤ r ^ 2 := by
            rw [show r - r / (1 + r) = r ^ 2 / (1 + r) by
              field_simp [(by linarith : 1 + r ≠ 0)]; ring]
            exact div_le_self (sq_nonneg r) (by linarith)
          have h3 : r ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
            rw [← one_div_pow]; exact pow_le_pow_left₀ hr0.le (by simpa [one_div] using hr_inv) 2
          linarith
        · exact le_rfl)
    have hsum_target : Summable target := by
      have h := hsum_t1.neg.add hsum_t2
      refine h.congr fun p ↦ ?_
      dsimp only [target]; split_ifs <;> simp
    have hsum_err : Summable err := by
      have h1 : Summable (fun p : ℕ ↦
          (4 / 3) * a ^ 2 * (if p.Prime then Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2 else 0) +
          (if p = 2 then a ^ 2 * Real.log 2 ^ 2 / 6
            else if p = 3 then a ^ 2 * Real.log 3 ^ 2 / 9 else 0) +
          2 * (if p.Prime ∧ Real.exp (1 / a) < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0)) := by
        refine ((hsum_logsq.mul_left ((4 / 3) * a ^ 2)).add ?_).add
          ((EulerProduct.summable_prime_gt_one_div_sq (Real.exp (1 / a))).mul_left 2)
        refine summable_of_ne_finset_zero (s := {2, 3}) fun p hp ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        rw [ite_eq_right_iff.mpr (fun h ↦ (hp.1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hp.2 h).elim)]
      refine h1.of_nonneg_of_le (fun p ↦ by
        dsimp only [err]; split_ifs <;> positivity) fun p ↦ ?_
      dsimp only [err]
      by_cases hp : p.Prime
      · by_cases hpX : (p : ℝ) ≤ Real.exp (1 / a)
        · simp only [hp, hpX, not_lt.mpr hpX, and_false, ↓reduceIte, mul_zero, add_zero, le_rfl]
        · push Not at hpX
          simp only [hp, not_le.mpr hpX, hpX, and_self, ↓reduceIte]
          have hnn1 : 0 ≤ (4 / 3) * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2) := by positivity
          have hnn2 : 0 ≤ (if p = 2 then a ^ 2 * Real.log 2 ^ 2 / 6
              else if p = 3 then a ^ 2 * Real.log 3 ^ 2 / 9 else 0) := by split_ifs <;> positivity
          rw [mul_one_div]; linarith
      · simp only [hp, false_and, ↓reduceIte, mul_zero, zero_add, add_zero]
        split_ifs <;> positivity
    have hsum_Sp : Summable Sp := by
      refine Summable.of_norm ?_
      have hpow_sum : Summable (fun p : ℕ ↦ if p.Prime then 2 * ((p : ℝ) ^ (1 + σ))⁻¹ else 0) :=
        ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + σ)).mul_left 2).of_nonneg_of_le
          (fun p ↦ by split_ifs <;> positivity)
          (fun p ↦ by split_ifs <;> [exact le_rfl; positivity])
      refine hpow_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
      dsimp only [Sp]; split_ifs with hp
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
        set r : ℝ := ((p : ℝ) ^ (1 + σ))⁻¹
        have hr_le : r ≤ 1 / 2 := by
          dsimp only [r]
          rw [inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hp0 _) zero_lt_two]
          have hge2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 + σ) := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ (2 : ℝ) ^ (1 + σ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
              _ ≤ (p : ℝ) ^ (1 + σ) := Real.rpow_le_rpow zero_le_two hp2 (by linarith)
          linarith
        have hgeom : HasSum (fun k : ℕ ↦ r ^ (k + 1)) (r * (1 - r)⁻¹) := by
          simpa [pow_succ'] using
            (hasSum_geometric_of_lt_one (by positivity) (hr_le.trans_lt (by norm_num))).mul_left r
        have hle_k : ∀ k : ℕ, ‖Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
            (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
              (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
            (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))‖ ≤ r ^ (k + 1) := by
          intro k
          have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (one_lt_two.trans_le hp2)
          have hy : 0 < ((k + 1 : ℕ) : ℝ) * a * Real.log p := by positivity
          rw [Real.norm_eq_abs, abs_div, abs_mul,
            abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hp0 _))]
          have hsinc_le : |Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
              (((k + 1 : ℕ) : ℝ) * a * Real.log p)| ≤ 1 := by
            rw [abs_div, abs_of_pos hy, div_le_one hy]
            exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hy)
          have hrp : ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))⁻¹ = r ^ (k + 1) := by
            dsimp only [r]
            rw [mul_comm (((k + 1 : ℕ) : ℝ)), Real.rpow_mul hp0.le, Real.rpow_natCast, inv_pow]
          calc _ ≤ (1 * 1) / (1 * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) :=
                div_le_div₀ (by norm_num)
                  (mul_le_mul (Real.abs_cos_le_one _) hsinc_le (abs_nonneg _) zero_le_one)
                  (mul_pos zero_lt_one (Real.rpow_pos_of_pos hp0 _))
                  (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos k)
                    (Real.rpow_pos_of_pos hp0 _).le)
            _ = r ^ (k + 1) := by rw [mul_one, one_mul, one_div, hrp]
        calc _ ≤ ∑' k : ℕ, ‖Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
              (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
              (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))‖ :=
            norm_tsum_le_tsum_norm (hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_k)
          _ ≤ ∑' k : ℕ, r ^ (k + 1) :=
            Summable.tsum_le_tsum hle_k
              (hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_k) hgeom.summable
          _ = r * (1 - r)⁻¹ := hgeom.tsum_eq
          _ ≤ 2 * r := by
              rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
      · simp
    -- Bound ∑' err ≤ (4/3 S_logsq + log^2 2 / 6 + log^2 3 / 9 + 8 log 4) * a^2
    have herr_ub : (∑' p : ℕ, err p) ≤
        (4 / 3 * S_logsq + (Real.log 2 ^ 2 / 6 + Real.log 3 ^ 2 / 9) + 8 * Real.log 4) * a ^ 2 := by
      have hts23 : (∑' p : ℕ, if p = 2 then a ^ 2 * Real.log 2 ^ 2 / 6
            else if p = 3 then a ^ 2 * Real.log 3 ^ 2 / 9 else 0) =
          (Real.log 2 ^ 2 / 6 + Real.log 3 ^ 2 / 9) * a ^ 2 := by
        rw [tsum_eq_sum (s := {2, 3}) (fun p hp ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          rw [ite_eq_right_iff.mpr (fun h ↦ (hp.1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hp.2 h).elim)])]
        simp [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]; ring
      have htail_sq : 2 * (∑' p : ℕ, if p.Prime ∧ Real.exp (1 / a) < (p : ℝ) then
            1 / (p : ℝ) ^ 2 else 0) ≤ (8 * Real.log 4) * a ^ 2 := by
        have hgt_e : Real.exp 1 < Real.exp (1 / a) :=
          Real.exp_lt_exp.mpr (by rw [lt_div_iff₀ ha]; linarith)
        have hbd := EulerProduct.tsum_prime_gt_one_div_sq_le hgt_e
        rw [Real.log_exp] at hbd
        have hexp_ge : 1 / a ≤ Real.exp (1 / a) := by linarith [Real.add_one_le_exp (1 / a)]
        calc 2 * (∑' p : ℕ, if p.Prime ∧ Real.exp (1 / a) < (p : ℝ) then
                1 / (p : ℝ) ^ 2 else 0)
            ≤ 2 * (4 * Real.log 4 / (Real.exp (1 / a) * (1 / a))) :=
              mul_le_mul_of_nonneg_left hbd zero_le_two
          _ ≤ 2 * (4 * Real.log 4 / ((1 / a) * (1 / a))) := by
              have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
              gcongr
          _ = (8 * Real.log 4) * a ^ 2 := by field_simp [ha.ne']; ring
      have h1 : Summable (fun p : ℕ ↦
          (4 / 3) * a ^ 2 * (if p.Prime then Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2 else 0) +
          (if p = 2 then a ^ 2 * Real.log 2 ^ 2 / 6
            else if p = 3 then a ^ 2 * Real.log 3 ^ 2 / 9 else 0) +
          2 * (if p.Prime ∧ Real.exp (1 / a) < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0)) := by
        refine ((hsum_logsq.mul_left ((4 / 3) * a ^ 2)).add ?_).add
          ((EulerProduct.summable_prime_gt_one_div_sq (Real.exp (1 / a))).mul_left 2)
        refine summable_of_ne_finset_zero (s := {2, 3}) fun p hp ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        rw [ite_eq_right_iff.mpr (fun h ↦ (hp.1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hp.2 h).elim)]
      have hle_sum := Summable.tsum_le_tsum (fun p ↦ by
        dsimp only [err]
        by_cases hp : p.Prime
        · by_cases hpX : (p : ℝ) ≤ Real.exp (1 / a)
          · simp only [hp, hpX, not_lt.mpr hpX, and_false, ↓reduceIte, mul_zero, add_zero, le_rfl]
          · push Not at hpX
            simp only [hp, not_le.mpr hpX, hpX, and_self, ↓reduceIte]
            have hnn1 : 0 ≤ (4 / 3) * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2) := by positivity
            have hnn2 : 0 ≤ (if p = 2 then a ^ 2 * Real.log 2 ^ 2 / 6
                else if p = 3 then a ^ 2 * Real.log 3 ^ 2 / 9 else 0) := by split_ifs <;> positivity
            rw [mul_one_div]; linarith
        · simp only [hp, false_and, ↓reduceIte, mul_zero, zero_add, add_zero]
          split_ifs <;> positivity) hsum_err h1
      rw [Summable.tsum_add ((hsum_logsq.mul_left _).add
            (summable_of_ne_finset_zero (s := {2, 3}) fun p hp ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
              rw [ite_eq_right_iff.mpr (fun h ↦ (hp.1 h).elim),
                ite_eq_right_iff.mpr (fun h ↦ (hp.2 h).elim)]))
          ((EulerProduct.summable_prime_gt_one_div_sq _).mul_left 2),
        Summable.tsum_add (hsum_logsq.mul_left _)
          (summable_of_ne_finset_zero (s := {2, 3}) fun p hp ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
            rw [ite_eq_right_iff.mpr (fun h ↦ (hp.1 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hp.2 h).elim)]),
        tsum_mul_left, tsum_mul_left, hts23] at hle_sum
      dsimp only [S_logsq]; linarith
    have hts_target : (∑' p : ℕ, target p) =
        -(∑' p : ℕ, if p.Prime then
            |Real.sin (a * Real.log p)| / ((p : ℝ) ^ (1 + σ) * (a * Real.log p)) else 0) +
        (∑' p : ℕ, if p.Prime then
            -Real.log (1 + ((p : ℝ) ^ (1 + σ))⁻¹) + ((p : ℝ) ^ (1 + σ))⁻¹ else 0) := by
      rw [← tsum_neg, ← Summable.tsum_add hsum_t1.neg hsum_t2]
      exact tsum_congr fun p ↦ by dsimp only [target]; split_ifs <;> simp
    have hle_tot := Summable.tsum_le_tsum hprime_lb (hsum_target.sub hsum_err) hsum_Sp
    rw [Summable.tsum_sub hsum_target hsum_err, hts_target] at hle_tot
    linarith
  -- Step 2: Pass σ → 0+ on both sides!
  have hlim_rhs : Tendsto (fun σ : ℝ ↦
      (2 * a)⁻¹ * ∫ t in T..(T + δ), ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖) (𝓝[>] 0)
      (𝓝 ((2 * a)⁻¹ * ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖)) := by
    apply Tendsto.const_mul
    have hcont : ContinuousOn (fun x : ℝ × ℝ ↦ ‖riemannZeta (1 + (x.1 : ℂ) + (x.2 : ℂ) * I)‖)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc T (T + δ)) := by
      intro ⟨σ, t⟩ hmem
      have hne : (1 : ℂ) + (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h
        have him := congrArg Complex.im h
        simp only [add_im, one_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
          mul_zero, mul_one, zero_add, add_zero] at him
        exact hT0 (him ▸ hmem.2)
      have hf : Continuous (fun x : ℝ × ℝ ↦ (1 : ℂ) + (x.1 : ℂ) + (x.2 : ℂ) * I) := by fun_prop
      exact ((differentiableAt_riemannZeta hne).continuousAt.comp
        (f := fun x : ℝ × ℝ ↦ (1 : ℂ) + (x.1 : ℂ) + (x.2 : ℂ) * I)
        hf.continuousAt).norm.continuousWithinAt
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
      have hc : Continuous (fun t : ℝ ↦ ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖) :=
        continuous_iff_continuousAt.mpr fun t ↦
          ((differentiableAt_riemannZeta (by
            intro h; have := congrArg Complex.re h
            simp at this; linarith [hσ.1])).continuousAt.comp
            (by fun_prop)).norm
      exact hc.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact hM (σ, t) ⟨⟨hσ.1.le, hσ.2.le⟩, ⟨ht.1.le, ht.2⟩⟩
    · refine Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hne : (1 : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h
        have him := congrArg Complex.im h
        simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
          mul_zero, mul_one, zero_add, add_zero] at him
        exact hT0 ⟨him ▸ ht.1.le, him ▸ ht.2⟩
      have hc : ContinuousAt (fun σ : ℝ ↦ ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖) 0 := by
        have h2 : DifferentiableAt ℂ riemannZeta ((1 : ℂ) + ((0 : ℝ) : ℂ) + (t : ℂ) * I) := by
          simpa using differentiableAt_riemannZeta hne
        have hf : Continuous (fun σ : ℝ ↦ (1 : ℂ) + (σ : ℂ) + (t : ℂ) * I) := by fun_prop
        exact (h2.continuousAt.comp
          (f := fun σ : ℝ ↦ (1 : ℂ) + (σ : ℂ) + (t : ℂ) * I) hf.continuousAt).norm
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_t1 : Tendsto (fun σ : ℝ ↦ ∑' p : ℕ, if p.Prime then
        |Real.sin (a * Real.log p)| / ((p : ℝ) ^ (1 + σ) * (a * Real.log p)) else 0) (𝓝[>] 0)
      (𝓝 (∑' p : ℕ, if p.Prime then
        |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_prime_abs_sinc ha) (fun p ↦ ?_) ?_
    · split_ifs with hp
      · have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
        have hc : ContinuousAt (fun σ : ℝ ↦
            |Real.sin (a * Real.log p)| / ((p : ℝ) ^ (1 + σ) * (a * Real.log p))) 0 := by
          have h1 : ContinuousAt (fun σ : ℝ ↦ (p : ℝ) ^ (1 + σ)) 0 :=
            ContinuousAt.rpow continuousAt_const (by fun_prop) (Or.inl hp0.ne')
          exact continuousAt_const.div (h1.mul continuousAt_const)
            (mul_ne_zero (by simpa using hp0.ne')
              (mul_pos ha (Real.log_pos (by exact_mod_cast hp.one_lt))).ne')
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · exact tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ p
      split_ifs with hp
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
        have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (one_lt_two.trans_le hp2)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (mul_pos ha hlp).le
        calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p : ℝ) ^ (1 + σ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hp2)
                (by linarith [Set.mem_Ioi.mp hσ])
      · simp
  have hlim_t2 : Tendsto (fun σ : ℝ ↦ ∑' p : ℕ, if p.Prime then
        -Real.log (1 + ((p : ℝ) ^ (1 + σ))⁻¹) + ((p : ℝ) ^ (1 + σ))⁻¹ else 0) (𝓝[>] 0)
      (𝓝 (∑' p : ℕ, if p.Prime then -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹ else 0)) := by
    refine tendsto_tsum_of_dominated_convergence EulerProduct.summable_prime_one_div_sq
      (fun p ↦ ?_) ?_
    · split_ifs with hp
      · have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
        have h1 : ContinuousAt (fun σ : ℝ ↦ ((p : ℝ) ^ (1 + σ))⁻¹) 0 :=
          (ContinuousAt.rpow continuousAt_const (by fun_prop) (Or.inl hp0.ne')).inv₀
            (by simpa using hp0.ne')
        have hc : ContinuousAt (fun σ : ℝ ↦
            -Real.log (1 + ((p : ℝ) ^ (1 + σ))⁻¹) + ((p : ℝ) ^ (1 + σ))⁻¹) 0 :=
          ((continuousAt_const.add h1).log
            (by simpa using (by positivity : (0 : ℝ) < 1 + (p : ℝ)⁻¹).ne')).neg.add h1
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · exact tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ p
      split_ifs with hp
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
        set r : ℝ := ((p : ℝ) ^ (1 + σ))⁻¹
        have hr0 : 0 < r := by positivity
        have hr_inv : r ≤ (p : ℝ)⁻¹ := by
          dsimp only [r]; rw [inv_le_inv₀ (Real.rpow_pos_of_pos hp0 _) hp0]
          calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ (1 + σ) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hp2)
                  (by linarith [Set.mem_Ioi.mp hσ])
        have hnn : 0 ≤ -Real.log (1 + r) + r := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + r by linarith)]
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have h1 : r / (1 + r) ≤ Real.log (1 + r) := by
          have := Real.log_le_sub_one_of_pos (show 0 < (1 + r)⁻¹ by positivity)
          rw [Real.log_inv] at this
          have heq : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp [(by linarith : 1 + r ≠ 0)]; ring
          linarith
        have h2 : r - r / (1 + r) ≤ r ^ 2 := by
          rw [show r - r / (1 + r) = r ^ 2 / (1 + r) by
            field_simp [(by linarith : 1 + r ≠ 0)]; ring]
          exact div_le_self (sq_nonneg r) (by linarith)
        have h3 : r ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
          rw [← one_div_pow]; exact pow_le_pow_left₀ hr0.le (by simpa [one_div] using hr_inv) 2
        linarith
      · simp
  have hlim_lhs := Real.continuous_exp.continuousAt.tendsto.comp
    ((hlim_t1.neg.add hlim_t2).sub
      (tendsto_const_nhds (x := (4 / 3 * S_logsq +
        (Real.log 2 ^ 2 / 6 + Real.log 3 ^ 2 / 9) + 8 * Real.log 4) * a ^ 2)))
  have hlim_le := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (by filter_upwards [self_mem_nhdsWithin] with σ hσ; exact hσ_lb σ hσ)
  -- Step 3: Identify the limit exponent using Sinc-Mertens + ζ(2) = π^2 / 6
  have hsum_plus : Summable (fun p : ℕ ↦
      if p.Prime then -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹ else 0) := by
    refine EulerProduct.summable_prime_one_div_sq.of_nonneg_of_le (fun p ↦ by
      split_ifs with hp
      · have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (p : ℝ)⁻¹ by positivity)]
      · exact le_rfl) (fun p ↦ by
      split_ifs with hp
      · have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
        set r : ℝ := (p : ℝ)⁻¹
        have hr0 : 0 < r := by positivity
        have h1 : r / (1 + r) ≤ Real.log (1 + r) := by
          have := Real.log_le_sub_one_of_pos (show 0 < (1 + r)⁻¹ by positivity)
          rw [Real.log_inv] at this
          have heq : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp [(by linarith : 1 + r ≠ 0)]; ring
          linarith
        have h2 : r - r / (1 + r) ≤ r ^ 2 := by
          rw [show r - r / (1 + r) = r ^ 2 / (1 + r) by
            field_simp [(by linarith : 1 + r ≠ 0)]; ring]
          exact div_le_self (sq_nonneg r) (by linarith)
        rw [inv_pow] at h2
        rw [one_div]; dsimp only [r] at h1 h2; linarith
      · exact le_rfl)
  have hzeta2_id : (∑' p : ℕ, if p.Prime then -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹ else 0) +
      (∑' p : ℕ, EulerProduct.primeLogDefect p) =
      ∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0 := by
    rw [← Summable.tsum_add hsum_plus EulerProduct.summable_primeLogDefect]
    refine tsum_congr fun p ↦ ?_
    split_ifs with hp
    · rw [EulerProduct.primeLogDefect_apply_of_prime hp]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
      have h1 : 0 < 1 + (p : ℝ)⁻¹ := by positivity
      have h2 : 0 < 1 - 1 / (p : ℝ) := by
        rw [sub_pos, div_lt_one hp0]; linarith
      have hprod : (1 + (p : ℝ)⁻¹) * (1 - 1 / (p : ℝ)) = 1 - (p : ℝ) ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_two, one_div]; ring
      rw [show -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹ + (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) =
          -(Real.log (1 + (p : ℝ)⁻¹) + Real.log (1 - 1 / (p : ℝ))) by rw [one_div]; ring,
        ← Real.log_mul h1.ne' h2.ne', hprod]
    · simp [EulerProduct.primeLogDefect_apply_of_not_prime hp]
  have hSM_ub := (abs_le.mp (hSM a ha ha_half)).2
  have h2a_eq : 2 * a = δ := by dsimp only [a]; ring
  have havg_lb : shortIntervalDirectConst * δ - (shortIntervalDirectConst * C_err / 4) * δ ^ 3 ≤
      (2 * a)⁻¹ * ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ := by
    have hexp_ge : -(Real.eulerMascheroniConstant - Real.log (a / 2)) +
        (∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0) - C_err * a ^ 2 ≤
        -(∑' p : ℕ, if p.Prime then
            |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) +
          (∑' p : ℕ, if p.Prime then -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹ else 0) -
          (4 / 3 * S_logsq + (Real.log 2 ^ 2 / 6 + Real.log 3 ^ 2 / 9) + 8 * Real.log 4) *
            a ^ 2 := by
      dsimp only [C_err]; linarith [hSM_ub, hzeta2_id]
    calc shortIntervalDirectConst * δ - (shortIntervalDirectConst * C_err / 4) * δ ^ 3
        = (Real.exp (-Real.eulerMascheroniConstant) * (a / 2) * (Real.pi ^ 2 / 6)) *
            (1 - C_err * a ^ 2) := by
          rw [shortIntervalDirectConst_def]; dsimp only [a]; ring
      _ ≤ (Real.exp (-Real.eulerMascheroniConstant) * (a / 2) * (Real.pi ^ 2 / 6)) *
            Real.exp (-C_err * a ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [Real.add_one_le_exp (-C_err * a ^ 2)]
      _ = Real.exp (-(Real.eulerMascheroniConstant - Real.log (a / 2)) +
            (∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0) -
            C_err * a ^ 2) := by
          rw [show -(Real.eulerMascheroniConstant - Real.log (a / 2)) +
              (∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0) -
              C_err * a ^ 2 =
              -Real.eulerMascheroniConstant + Real.log (a / 2) +
                (∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0) +
                (-C_err * a ^ 2) by ring,
            Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (half_pos ha),
            tsum_prime_neg_log_one_sub_sq]
      _ ≤ Real.exp (-(∑' p : ℕ, if p.Prime then
              |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) +
            (∑' p : ℕ, if p.Prime then -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹ else 0) -
            (4 / 3 * S_logsq + (Real.log 2 ^ 2 / 6 + Real.log 3 ^ 2 / 9) + 8 * Real.log 4) *
              a ^ 2) := Real.exp_le_exp.mpr hexp_ge
      _ ≤ (2 * a)⁻¹ * ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ := hlim_le
  have hmul := mul_le_mul_of_nonneg_left havg_lb hδ.le
  rw [h2a_eq, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hmul
  linarith

end RiemannZeta
