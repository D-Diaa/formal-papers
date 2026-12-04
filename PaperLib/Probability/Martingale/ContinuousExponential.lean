module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Probability.Martingale.Basic
import PaperLib.Probability.Martingale.DyadicStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Lévy's Continuous Exponential Martingale

This module establishes Lévy's complex exponential martingale theorem on a compact interval
`[0, T]` under standard Lean axioms, requiring neither right-continuity nor completeness of the
underlying filtration:

- `martingale_cexp_of_continuous_quadVar_linear`: for any a.s. continuous `L²`-martingale `M` on
  `[0, T]` whose square minus linear drift `M t ^ 2 - t * c` (`0 ≤ c`) is a martingale, the
  process `t ↦ Complex.exp (I * ξ * M t + (ξ ^ 2 / 2) * (t * c))` is a martingale for every
  `ξ : ℝ`.
-/

public section

open Filter MeasureTheory Topology

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Complex Exponential Remainder Estimate -/

section ExpTaylorBounds

private lemma norm_cexp_I_mul_add (ξ x y : ℝ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ) + ((ξ : ℂ) ^ 2 / 2) * (y : ℂ))‖ =
      Real.exp (ξ ^ 2 / 2 * y) := by
  have heq : Complex.I * (ξ : ℂ) * (x : ℂ) + ((ξ : ℂ) ^ 2 / 2) * (y : ℂ) =
      Complex.I * ((ξ * x : ℝ) : ℂ) + (((ξ ^ 2 / 2 * y : ℝ) : ℂ)) := by push_cast; ring
  rw [heq, Complex.exp_add, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma norm_cexp_add_rem_le (θ x y B ε : ℝ)
    (hy0 : 0 ≤ y) (hyB : y ≤ B) (hy1 : y ≤ 1 / 2) (hε : 0 < ε) (hθε : |θ| * ε ≤ 1 / 2) :
    ‖Complex.exp (Complex.I * (θ : ℂ) * (x : ℂ) + (y : ℂ)) -
      (1 + Complex.I * (θ : ℂ) * (x : ℂ) - (θ : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2 + (y : ℂ))‖ ≤
      (4 * |θ| ^ 3 * ε) * x ^ 2 +
        ((Real.exp B + 1 + B) / ε ^ 2 + |θ| / ε + θ ^ 2 / 2) * x ^ 2 *
          (if ε < |x| then 1 else 0) +
        5 * y ^ 2 + |θ| * |x| * y := by
  let z : ℂ := Complex.I * (θ : ℂ) * (x : ℂ) + (y : ℂ)
  have hIθx : ‖Complex.I * (θ : ℂ) * (x : ℂ)‖ = |θ| * |x| := by simp
  have hy_n : ‖(y : ℂ)‖ = y := by simp [abs_of_nonneg hy0]
  have hz_norm : ‖z‖ ≤ |θ| * |x| + y := by
    linarith [norm_add_le (Complex.I * (θ : ℂ) * (x : ℂ)) (y : ℂ)]
  by_cases hle : |x| ≤ ε
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hle h)), mul_zero, add_zero]
    have hz1 : ‖z‖ ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left hle (abs_nonneg θ)]
    have hbd := Complex.exp_bound hz1 (n := 3) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) = 1 + z + z ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hbd
    have hcoeff : ((Nat.succ 3 : ℝ) * (((Nat.factorial 3 : ℕ) * 3 : ℕ) : ℝ)⁻¹) ≤ 1 := by
      norm_num [Nat.factorial]
    have hbd1 : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 :=
      le_trans hbd (by nlinarith [pow_nonneg (norm_nonneg z) 3])
    have halg : Complex.exp z -
        (1 + Complex.I * (θ : ℂ) * (x : ℂ) - (θ : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2 + (y : ℂ)) =
        (Complex.exp z - (1 + z + z ^ 2 / 2)) +
          (Complex.I * (θ : ℂ) * (x : ℂ) * (y : ℂ) + (y : ℂ) ^ 2 / 2) := by
      simp only [z]; linear_combination ((θ : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2) * Complex.I_sq
    have hcube : ‖z‖ ^ 3 ≤ 4 * |θ| ^ 3 * ε * x ^ 2 + 4 * y ^ 2 := by
      have hab : (|θ| * |x| + y) ^ 3 ≤ 4 * ((|θ| * |x|) ^ 3 + y ^ 3) := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ |θ| * |x| + y)
          (sq_nonneg (|θ| * |x| - y))]
      have hx3 : (|θ| * |x|) ^ 3 ≤ |θ| ^ 3 * ε * x ^ 2 := by
        have hx : |x| ^ 3 ≤ ε * x ^ 2 := by
          rw [pow_succ', sq_abs]; exact mul_le_mul_of_nonneg_right hle (sq_nonneg x)
        rw [mul_pow]; linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ |θ| ^ 3)]
      have hy3 : y ^ 3 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
      linarith [pow_le_pow_left₀ (norm_nonneg z) hz_norm 3]
    have hterm_xy : ‖Complex.I * (θ : ℂ) * (x : ℂ) * (y : ℂ)‖ = |θ| * |x| * y := by
      simp [abs_of_nonneg hy0]
    have hterm_y2 : ‖(y : ℂ) ^ 2 / 2‖ = y ^ 2 / 2 := by simp [abs_of_nonneg hy0]
    change ‖Complex.exp z - _‖ ≤ _; rw [halg]
    nlinarith [norm_add_le (Complex.exp z - (1 + z + z ^ 2 / 2))
        (Complex.I * (θ : ℂ) * (x : ℂ) * (y : ℂ) + (y : ℂ) ^ 2 / 2),
      norm_add_le (Complex.I * (θ : ℂ) * (x : ℂ) * (y : ℂ)) ((y : ℂ) ^ 2 / 2), sq_nonneg y]
  · push Not at hle
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)), mul_one]
    have hEz : ‖Complex.exp z‖ ≤ Real.exp B := by
      have : Complex.exp z =
          Complex.exp (Complex.I * ((θ * x : ℝ) : ℂ)) * Complex.exp (y : ℂ) := by
        simp only [z, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [this, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Complex.ofReal_exp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos y)]
      exact Real.exp_le_exp.mpr hyB
    have htri : ‖Complex.exp z - (1 + Complex.I * (θ : ℂ) * (x : ℂ) -
        (θ : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2 + (y : ℂ))‖ ≤
        Real.exp B + 1 + |θ| * |x| + θ ^ 2 * x ^ 2 / 2 + B := by
      have h3 : ‖(θ : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2‖ = θ ^ 2 * x ^ 2 / 2 := by simp [sq_abs]
      linarith [norm_one (α := ℂ),
        norm_sub_le (Complex.exp z) (1 + Complex.I * (θ : ℂ) * (x : ℂ) -
          (θ : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2 + (y : ℂ)),
        norm_add_le (1 + Complex.I * (θ : ℂ) * (x : ℂ) - (θ : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2) (y : ℂ),
        norm_sub_le (1 + Complex.I * (θ : ℂ) * (x : ℂ)) ((θ : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2),
        norm_add_le (1 : ℂ) (Complex.I * (θ : ℂ) * (x : ℂ))]
    have h1x : 1 ≤ x ^ 2 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith [sq_abs x]
    have hax : |x| ≤ x ^ 2 / ε := by rw [le_div_iff₀ hε]; nlinarith [sq_abs x]
    have hbd1 : Real.exp B + 1 + B ≤ (Real.exp B + 1 + B) / ε ^ 2 * x ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1x
        (by linarith [Real.exp_pos B] : 0 ≤ Real.exp B + 1 + B)
      ring_nf at this ⊢; linarith
    have hbd2 : |θ| * |x| ≤ |θ| / ε * x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hax (abs_nonneg θ); ring_nf at this ⊢; linarith
    have hpos : 0 ≤ (4 * |θ| ^ 3 * ε) * x ^ 2 + 5 * y ^ 2 + |θ| * |x| * y := by positivity
    change ‖Complex.exp z - _‖ ≤ _; linarith

private lemma stopped_cexp_rem_sum_le {ξ L B ε C_big t_cs bj : ℝ} {n : ℕ}
    {dM dA : ℕ → ℝ} (hL0 : 0 ≤ L) (hB : ξ ^ 2 / 2 * L ≤ B) (hε : 0 < ε)
    (hθε : |ξ| * ε ≤ 1 / 2) (ht_cs : 0 < t_cs)
    (hCbig : C_big = (Real.exp B + 1 + B) / ε ^ 2 + |ξ| / ε + ξ ^ 2 / 2)
    (hstep_half : (ξ ^ 2 / 2) * (L / (2 ^ n : ℝ)) ≤ 1 / 2)
    (hbj0 : 0 ≤ bj) (hbj1 : bj ≤ 1)
    (hdA0 : ∀ k < 2 ^ n, 0 ≤ dA k)
    (hdA_step : ∀ k < 2 ^ n, dA k ≤ L / (2 ^ n : ℝ))
    (hdA_L : ∀ k < 2 ^ n, dA k ≤ L)
    (hbj_k : ∀ k < 2 ^ n, (if ε < |dM k| then (1 : ℝ) else 0) ≤ bj) :
    ∑ k ∈ Finset.range (2 ^ n),
      ‖Complex.exp (Complex.I * (ξ : ℂ) * (dM k : ℂ) + ((ξ : ℂ) ^ 2 / 2) * (dA k : ℂ)) -
        (1 + (Complex.I * (ξ : ℂ) * (dM k : ℂ) -
          (ξ : ℂ) ^ 2 * (dM k : ℂ) ^ 2 / 2 + ((ξ : ℂ) ^ 2 / 2) * (dA k : ℂ)))‖ ≤
      (4 * |ξ| ^ 3 * ε + |ξ| * (ξ ^ 2 / 2) * (Real.sqrt (L / (2 ^ n : ℝ)) / 2)) *
          (∑ k ∈ Finset.range (2 ^ n), dM k ^ 2) +
        (C_big * (t_cs / 2)) * (∑ k ∈ Finset.range (2 ^ n), dM k ^ 2) ^ 2 +
        (C_big * (1 / (2 * t_cs))) * bj +
        (5 * (ξ ^ 2 / 2 * L) ^ 2 / (2 ^ n : ℝ) +
          |ξ| * (ξ ^ 2 / 2) * ((L / 2) * Real.sqrt (L / (2 ^ n : ℝ)))) := by
  set δ : ℝ := L / (2 ^ n : ℝ)
  set s : ℝ := Real.sqrt δ
  set Q : ℝ := ∑ k ∈ Finset.range (2 ^ n), dM k ^ 2
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have hCbig0 : 0 ≤ C_big := by rw [hCbig]; positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg δ
  have hs2 : s ^ 2 = δ := Real.sq_sqrt (by positivity)
  have hs3 : s ^ 3 = δ * s := by rw [pow_succ, hs2]
  have hsum_le :
      ∑ k ∈ Finset.range (2 ^ n),
        ‖Complex.exp (Complex.I * (ξ : ℂ) * (dM k : ℂ) + ((ξ : ℂ) ^ 2 / 2) * (dA k : ℂ)) -
          (1 + (Complex.I * (ξ : ℂ) * (dM k : ℂ) -
            (ξ : ℂ) ^ 2 * (dM k : ℂ) ^ 2 / 2 + ((ξ : ℂ) ^ 2 / 2) * (dA k : ℂ)))‖ ≤
      ∑ k ∈ Finset.range (2 ^ n),
        ((4 * |ξ| ^ 3 * ε) * dM k ^ 2 + C_big * dM k ^ 2 * bj +
          5 * ((ξ ^ 2 / 2) * δ) ^ 2 +
          |ξ| * (ξ ^ 2 / 2) * ((s / 2) * dM k ^ 2 + (δ / 2) * s)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hy0 : 0 ≤ (ξ ^ 2 / 2) * dA k := mul_nonneg (by positivity) (hdA0 k hk')
    have hrem_eq :
        Complex.exp (Complex.I * (ξ : ℂ) * (dM k : ℂ) + ((ξ : ℂ) ^ 2 / 2) * (dA k : ℂ)) -
          (1 + (Complex.I * (ξ : ℂ) * (dM k : ℂ) -
            (ξ : ℂ) ^ 2 * (dM k : ℂ) ^ 2 / 2 + ((ξ : ℂ) ^ 2 / 2) * (dA k : ℂ))) =
        Complex.exp (Complex.I * (ξ : ℂ) * (dM k : ℂ) + (((ξ ^ 2 / 2) * dA k : ℝ) : ℂ)) -
          (1 + Complex.I * (ξ : ℂ) * (dM k : ℂ) -
            (ξ : ℂ) ^ 2 * (dM k : ℂ) ^ 2 / 2 + (((ξ ^ 2 / 2) * dA k : ℝ) : ℂ)) := by
      push_cast; ring
    have hrem : ‖Complex.exp (Complex.I * (ξ : ℂ) * (dM k : ℂ) +
          ((ξ : ℂ) ^ 2 / 2) * (dA k : ℂ)) -
        (1 + (Complex.I * (ξ : ℂ) * (dM k : ℂ) -
          (ξ : ℂ) ^ 2 * (dM k : ℂ) ^ 2 / 2 + ((ξ : ℂ) ^ 2 / 2) * (dA k : ℂ)))‖ ≤
        (4 * |ξ| ^ 3 * ε) * dM k ^ 2 +
          C_big * dM k ^ 2 * (if ε < |dM k| then 1 else 0) +
          5 * ((ξ ^ 2 / 2) * dA k) ^ 2 + |ξ| * |dM k| * ((ξ ^ 2 / 2) * dA k) := by
      rw [hrem_eq, hCbig]
      exact norm_cexp_add_rem_le ξ (dM k) ((ξ ^ 2 / 2) * dA k) B ε hy0
        (le_trans (mul_le_mul_of_nonneg_left (hdA_L k hk') (by positivity)) hB)
        (le_trans (mul_le_mul_of_nonneg_left (hdA_step k hk') (by positivity)) hstep_half)
        hε hθε
    have h_t2 := mul_le_mul_of_nonneg_left (hbj_k k hk') (by positivity : 0 ≤ C_big * dM k ^ 2)
    have hdA_sq : ((ξ ^ 2 / 2) * dA k) ^ 2 ≤ ((ξ ^ 2 / 2) * δ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (hdA_step k hk') (by positivity : (0 : ℝ) ≤ ξ ^ 2 / 2)]
    have hamgm : |dM k| * dA k ≤ (s / 2) * dM k ^ 2 + (δ / 2) * s := by
      have h1 : |dM k| * dA k ≤ |dM k| * δ :=
        mul_le_mul_of_nonneg_left (hdA_step k hk') (abs_nonneg (dM k))
      have hsq : |dM k| ^ 2 = dM k ^ 2 := sq_abs (dM k)
      have h2 : 2 * |dM k| * s ^ 2 ≤ s * dM k ^ 2 + s ^ 3 := by
        nlinarith [mul_nonneg (sq_nonneg (|dM k| - s)) hs0, hsq]
      rw [hs2, hs3] at h2; linarith
    have h_t4 : |ξ| * |dM k| * ((ξ ^ 2 / 2) * dA k) ≤
        |ξ| * (ξ ^ 2 / 2) * ((s / 2) * dM k ^ 2 + (δ / 2) * s) := by
      rw [show |ξ| * |dM k| * ((ξ ^ 2 / 2) * dA k) =
        |ξ| * (ξ ^ 2 / 2) * (|dM k| * dA k) by ring]
      exact mul_le_mul_of_nonneg_left hamgm (by positivity)
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  change _ ≤ (4 * |ξ| ^ 3 * ε) * Q + (C_big * Q) * bj +
    5 * (((2 ^ n : ℕ) : ℝ) * ((ξ ^ 2 / 2) * δ) ^ 2) +
    |ξ| * (ξ ^ 2 / 2) * ((s / 2) * Q + (δ / 2) * (((2 ^ n : ℕ) : ℝ) * s)) at hsum_le
  have hcs : Q * bj ≤ (t_cs / 2) * Q ^ 2 + (1 / (2 * t_cs)) * bj := by
    have hbj2 : bj ^ 2 ≤ bj := by nlinarith
    have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t_cs)).mpr
      (by nlinarith [sq_nonneg (t_cs * Q - bj), hbj2] :
        Q * bj * (2 * t_cs) ≤ t_cs ^ 2 * Q ^ 2 + bj)
    have heq_r : (t_cs ^ 2 * Q ^ 2 + bj) / (2 * t_cs) =
        (t_cs / 2) * Q ^ 2 + (1 / (2 * t_cs)) * bj := by field_simp [ht_cs.ne']
    linarith
  have h2t : 5 * (((2 ^ n : ℕ) : ℝ) * ((ξ ^ 2 / 2) * δ) ^ 2) =
      5 * (ξ ^ 2 / 2 * L) ^ 2 / (2 ^ n : ℝ) := by
    simp only [δ]; push_cast; field_simp [(by positivity : (2 ^ n : ℝ) ≠ 0)]
  have h4t : (δ / 2) * (((2 ^ n : ℕ) : ℝ) * s) = (L / 2) * s := by
    simp only [δ]; push_cast; field_simp [(by positivity : (2 ^ n : ℝ) ≠ 0)]
  have hcs_mul : (C_big * Q) * bj ≤
      (C_big * (t_cs / 2)) * Q ^ 2 + (C_big * (1 / (2 * t_cs))) * bj := by
    nlinarith [mul_le_mul_of_nonneg_left hcs hCbig0]
  rw [h2t, h4t] at hsum_le
  linarith [hsum_le, hcs_mul]

end ExpTaylorBounds

/-! ### Lévy's Complex Exponential Martingale -/

section LevyExponential

variable {Ω : Type*} {T : ℝ}

private lemma exists_div_two_pow_lt {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, x / (2 ^ n : ℝ) < δ := by
  by_cases hx0 : x = 0
  · exact ⟨0, fun n _ ↦ by simp [hx0, hδ]⟩
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hxp) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpow : (2 ^ N : ℝ) ≤ (2 ^ n : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
    rw [one_div, inv_pow, lt_div_iff₀ hxp] at hN
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 ^ n : ℝ))]
    have hmul := mul_lt_mul_of_pos_right hN (by positivity : (0 : ℝ) < (2 ^ N : ℝ))
    have hc : (2 ^ N : ℝ)⁻¹ * x * (2 ^ N : ℝ) = x := by field_simp
    nlinarith

private lemma integrable_mul_of_bdd_left {E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [NormedRing E] {f g : Ω → E} {C : ℝ} (hf_m : AEStronglyMeasurable f P)
    (hf_b : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  Integrable.mono' (hg.norm.const_mul (max C 0)) (hf_m.mul hg.aestronglyMeasurable)
    (by filter_upwards [hf_b] with ω hω
        exact le_trans (norm_mul_le _ _)
          (mul_le_mul_of_nonneg_right (le_trans hω (le_max_left _ _)) (norm_nonneg _)))

private lemma integral_mul_diff_eq_zero_real {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {G D : Ω → ℝ}
    (hG_meas : StronglyMeasurable[m] G) (hG_bdd : ∃ C_G, ∀ ω, |G ω| ≤ C_G)
    (hD_int : Integrable D P) (hD_zero : ∀ A, MeasurableSet[m] A → ∫ ω in A, D ω ∂P = 0) :
    ∫ ω, G ω * D ω ∂P = 0 := by
  obtain ⟨C_G, hC_G⟩ := hG_bdd
  have hcond0 : P[D | m] =ᵐ[P] 0 :=
    (ae_eq_condExp_of_forall_setIntegral_eq hm hD_int (fun _ _ _ ↦ integrableOn_zero)
      (fun A hA _ ↦ by simpa using (hD_zero A hA).symm)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
  have hGD_int : Integrable (G * D) P :=
    integrable_mul_of_bdd_left (hG_meas.mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall hC_G) hD_int
  have hzero_ae : P[G * D | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hG_meas hGD_int hD_int, hcond0]
      with ω h1 h2; simp [Pi.mul_apply, h1, h2]
  calc ∫ ω, G ω * D ω ∂P = ∫ ω, P[G * D | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (0 : ℝ) ∂P := integral_congr_ae hzero_ae
    _ = 0 := integral_zero _ _

private lemma integrable_range_sum {E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f : ℕ → Ω → E} {k : ℕ} (hf : ∀ j < k, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range k, f j ω) P := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf k (Nat.lt_succ_self k))

private lemma integral_range_sum {E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → Ω → E} {k : ℕ}
    (hf : ∀ j < k, Integrable (f j) P) :
    ∫ ω, (∑ j ∈ Finset.range k, f j ω) ∂P = ∑ j ∈ Finset.range k, ∫ ω, f j ω ∂P := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    rw [integral_add (integrable_range_sum fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
      (hf k (Nat.lt_succ_self k)), ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)]

private lemma tendsto_range_sum {α : Type*} {l : Filter α} {f : ℕ → α → ℝ} {g : ℕ → ℝ} {k : ℕ}
    (hf : ∀ j < k, Tendsto (f j) l (𝓝 (g j))) :
    Tendsto (fun x ↦ ∑ j ∈ Finset.range k, f j x) l (𝓝 (∑ j ∈ Finset.range k, g j)) := by
  induction k with
  | zero => simp [tendsto_const_nhds]
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf k (Nat.lt_succ_self k))

private lemma min_sub_min_le_sub {u v w : Set.Icc (0 : ℝ) T} (huv : u ≤ v) :
    ((v ⊓ w : Set.Icc (0 : ℝ) T) : ℝ) - ((u ⊓ w : Set.Icc (0 : ℝ) T) : ℝ) ≤
      (v : ℝ) - (u : ℝ) := by
  rcases le_total v w with h1 | h1 <;> rcases le_total u w with h2 | h2
  · rw [inf_eq_left.mpr h1, inf_eq_left.mpr h2]
  · rw [inf_eq_left.mpr h1, inf_eq_right.mpr h2]
    have h1' : (v : ℝ) ≤ (w : ℝ) := h1; have h2' : (w : ℝ) ≤ (u : ℝ) := h2
    have huv' : (u : ℝ) ≤ (v : ℝ) := huv; linarith
  · rw [inf_eq_right.mpr h1, inf_eq_left.mpr h2]
    have h1' : (w : ℝ) ≤ (v : ℝ) := h1; linarith
  · rw [inf_eq_right.mpr h1, inf_eq_right.mpr h2, sub_self]; exact sub_nonneg.mpr huv

private lemma martingale_shift_linear [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {M : Set.Icc (0 : ℝ) T → Ω → ℝ} (hM : Martingale M ℱ P) (a : Set.Icc (0 : ℝ) T) :
    Martingale (fun u ω ↦ M (max a u) ω - M a ω) ℱ P := by
  have hadp : StronglyAdapted ℱ (fun u ω ↦ M (max a u) ω - M a ω) := fun u ↦ by
    by_cases h : a ≤ u
    · simp only [max_eq_right h]; exact (hM.1 u).sub ((hM.1 a).mono (ℱ.mono h))
    · push Not at h; simp only [max_eq_left h.le, sub_self]; exact stronglyMeasurable_const
  refine ⟨hadp, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    ((hM.integrable _).sub (hM.integrable _))
    (fun _ _ _ ↦ ((hM.integrable _).sub (hM.integrable _)).integrableOn)
    (fun B hB _ ↦ ?_) (hadp s).aestronglyMeasurable).symm⟩
  simp only [Pi.sub_apply]
  rw [integral_sub (hM.integrable _).integrableOn (hM.integrable _).integrableOn,
    integral_sub (hM.integrable _).integrableOn (hM.integrable _).integrableOn]
  congr 1; by_cases hsa : a ≤ s
  · rw [max_eq_right hsa, max_eq_right (le_trans hsa hst)]; exact hM.setIntegral_eq hst hB
  · push Not at hsa; rw [max_eq_left hsa.le]
    exact hM.setIntegral_eq (le_max_left a t) (ℱ.mono hsa.le _ hB)

private lemma martingale_shift_quad [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {M : Set.Icc (0 : ℝ) T → Ω → ℝ} {c : ℝ}
    (hM : Martingale M ℱ P) (hN : Martingale (fun t ω ↦ M t ω ^ 2 - (t : ℝ) * c) ℱ P)
    (a : Set.Icc (0 : ℝ) T) :
    Martingale (fun u ω ↦
      (M (max a u) ω - M a ω) ^ 2 -
        (((max a u : Set.Icc (0 : ℝ) T) : ℝ) - (a : ℝ)) * c) ℱ P := by
  have hmem2 : ∀ u, MemLp (M u) 2 P := fun u ↦ by
    rw [memLp_two_iff_integrable_sq ((hM.1 u).mono (ℱ.le u)).aestronglyMeasurable]
    exact ((hN.integrable u).add (integrable_const ((u : ℝ) * c))).congr
      (.of_forall fun ω ↦ by simp only [Pi.add_apply, sub_add_cancel])
  have hprod_int : ∀ u v, Integrable (fun ω ↦ M a ω * (M u ω - M v ω)) P := fun u v ↦
    (hmem2 a).integrable_mul ((hmem2 u).sub (hmem2 v))
  have hY_int : ∀ u, Integrable (fun ω ↦
      (M (max a u) ω - M a ω) ^ 2 -
        (((max a u : Set.Icc (0 : ℝ) T) : ℝ) - (a : ℝ)) * c) P :=
    fun u ↦ (((hN.integrable (max a u)).sub (hN.integrable a)).sub
      ((hprod_int (max a u) a).const_mul 2)).congr (.of_forall fun ω ↦ by
        simp only [Pi.sub_apply]; ring)
  have hadp : StronglyAdapted ℱ (fun u ω ↦
      (M (max a u) ω - M a ω) ^ 2 -
        (((max a u : Set.Icc (0 : ℝ) T) : ℝ) - (a : ℝ)) * c) :=
    fun u ↦ ((martingale_shift_linear hM a).1 u |>.pow 2).sub stronglyMeasurable_const
  have hcross_zero : ∀ u v, a ≤ u → u ≤ v → ∀ B, MeasurableSet[ℱ u] B →
      ∫ ω in B, M a ω * (M v ω - M u ω) ∂P = 0 := fun u v hau huv B hB ↦ by
    have hdiff_int : Integrable (fun ω ↦ M v ω - M u ω) P :=
      (hM.integrable v).sub (hM.integrable u)
    have hmul_int : Integrable (M a * (fun ω ↦ M v ω - M u ω)) P := hprod_int v u
    have hcond0 : P[fun ω ↦ M v ω - M u ω | ℱ u] =ᵐ[P] 0 :=
      (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le u) hdiff_int
        (fun _ _ _ ↦ integrableOn_zero)
        (fun S hS _ ↦ by
          rw [integral_sub (hM.integrable v).integrableOn (hM.integrable u).integrableOn,
            hM.setIntegral_eq huv hS, sub_self, integral_zero])
        stronglyMeasurable_zero.aestronglyMeasurable).symm
    have hpull := condExp_mul_of_stronglyMeasurable_left ((hM.1 a).mono (ℱ.mono hau))
      hmul_int hdiff_int
    calc ∫ ω in B, M a ω * (M v ω - M u ω) ∂P
        = ∫ ω in B, P[M a * (fun ω ↦ M v ω - M u ω) | ℱ u] ω ∂P :=
          (setIntegral_condExp (ℱ.le u) hmul_int hB).symm
      _ = ∫ ω in B, (0 : ℝ) ∂P := setIntegral_congr_ae (ℱ.le u _ hB)
          (by filter_upwards [hpull, hcond0] with ω h1 h2 _; simp [Pi.mul_apply, h1, h2])
      _ = 0 := integral_zero _ _
  refine ⟨hadp, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hY_int t)
    (fun _ _ _ ↦ (hY_int s).integrableOn) (fun B hB _ ↦ ?_)
    (hadp s).aestronglyMeasurable).symm⟩
  symm; rw [← sub_eq_zero, ← integral_sub (hY_int t).integrableOn (hY_int s).integrableOn]
  have hstep : ∀ u v, a ≤ u → u ≤ v → MeasurableSet[ℱ u] B →
      ∫ ω in B, ((M v ω - M a ω) ^ 2 - ((v : ℝ) - (a : ℝ)) * c -
        ((M u ω - M a ω) ^ 2 - ((u : ℝ) - (a : ℝ)) * c)) ∂P = 0 := fun u v hau huv hBu ↦ by
    have halg : (fun ω ↦ (M v ω - M a ω) ^ 2 - ((v : ℝ) - (a : ℝ)) * c -
        ((M u ω - M a ω) ^ 2 - ((u : ℝ) - (a : ℝ)) * c)) =
        fun ω ↦ ((M v ω ^ 2 - (v : ℝ) * c) - (M u ω ^ 2 - (u : ℝ) * c)) -
          2 * (M a ω * (M v ω - M u ω)) := by ext ω; ring
    have hi1 : IntegrableOn (fun ω ↦ (M v ω ^ 2 - (v : ℝ) * c) -
        (M u ω ^ 2 - (u : ℝ) * c)) B P :=
      ((hN.integrable v).sub (hN.integrable u)).integrableOn
    rw [halg, integral_sub hi1 ((hprod_int v u).const_mul 2).integrableOn,
      integral_sub (hN.integrable v).integrableOn (hN.integrable u).integrableOn,
      hN.setIntegral_eq huv hBu, sub_self, integral_const_mul,
      hcross_zero u v hau huv B hBu, mul_zero, sub_self]
  exact hstep (max a s) (max a t) (le_max_left _ _) (max_le_max_left a hst)
    (ℱ.mono (le_max_right a s) _ hB)

private lemma integral_mul_eq_zero_of_ae_tendsto_bdd_real {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {G : ℕ → Ω → ℝ} {Glim D : Ω → ℝ} {C_G : ℝ}
    (hG_meas : ∀ d, StronglyMeasurable[m] (G d)) (hG_bdd : ∀ d ω, |G d ω| ≤ C_G)
    (hG_lim : ∀ᵐ ω ∂P, Tendsto (fun d ↦ G d ω) atTop (𝓝 (Glim ω)))
    (hD_int : Integrable D P) (hD_zero : ∀ A, MeasurableSet[m] A → ∫ ω in A, D ω ∂P = 0) :
    ∫ ω, Glim ω * D ω ∂P = 0 := by
  have h0 : ∀ d, ∫ ω, G d ω * D ω ∂P = 0 := fun d ↦
    integral_mul_diff_eq_zero_real hm (hG_meas d) ⟨C_G, hG_bdd d⟩ hD_int hD_zero
  exact tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence (fun ω ↦ max C_G 0 * |D ω|)
      (fun d ↦ ((hG_meas d).mono hm).aestronglyMeasurable.mul hD_int.aestronglyMeasurable)
      (hD_int.abs.const_mul (max C_G 0))
      (fun d ↦ .of_forall fun ω ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (le_trans (hG_bdd d ω) (le_max_left _ _))
          (abs_nonneg _))
      (by filter_upwards [hG_lim] with ω hω; exact hω.mul tendsto_const_nhds)) (by simp [h0])

private lemma integral_mul_ofReal_eq_zero_of_ae_tendsto {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (hm : m ≤ mΩ)
    {G : ℕ → Ω → ℂ} {Glim : Ω → ℂ} {D : Ω → ℝ} {C : ℝ}
    (hG_m : ∀ d, StronglyMeasurable[m] (G d)) (hG_b : ∀ d ω, ‖G d ω‖ ≤ C)
    (hG_l : ∀ᵐ ω ∂P, Tendsto (fun d ↦ G d ω) atTop (𝓝 (Glim ω)))
    (hD_int : Integrable D P)
    (h_real : ∀ (f : ℕ → Ω → ℝ) (flim : Ω → ℝ),
      (∀ d, StronglyMeasurable[m] (f d)) → (∀ d ω, |f d ω| ≤ C) →
      (∀ᵐ ω ∂P, Tendsto (fun d ↦ f d ω) atTop (𝓝 (flim ω))) →
      ∫ ω, flim ω * D ω ∂P = 0) :
    ∫ ω, Glim ω * (D ω : ℂ) ∂P = 0 := by
  have hlim_m := aestronglyMeasurable_of_tendsto_ae atTop
    (fun d ↦ ((hG_m d).mono hm).aestronglyMeasurable) hG_l
  have hlim_b : ∀ᵐ ω ∂P, ‖Glim ω‖ ≤ C := by
    filter_upwards [hG_l] with ω hω
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp hω) (.of_forall fun d ↦ hG_b d ω)
  have hint : Integrable (fun ω ↦ Glim ω * (D ω : ℂ)) P :=
    integrable_mul_of_bdd_left hlim_m hlim_b (Complex.ofRealCLM.integrable_comp hD_int)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    simpa [Complex.mul_re] using h_real (fun d ω ↦ (G d ω).re) (fun ω ↦ (Glim ω).re)
      (fun d ↦ Complex.continuous_re.comp_stronglyMeasurable (hG_m d))
      (fun d ω ↦ le_trans (Complex.abs_re_le_norm _) (hG_b d ω))
      (by filter_upwards [hG_l] with ω hω; exact Complex.continuous_re.tendsto _ |>.comp hω)
  · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    simpa [Complex.mul_im] using h_real (fun d ω ↦ (G d ω).im) (fun ω ↦ (Glim ω).im)
      (fun d ↦ Complex.continuous_im.comp_stronglyMeasurable (hG_m d))
      (fun d ω ↦ le_trans (Complex.abs_im_le_norm _) (hG_b d ω))
      (by filter_upwards [hG_l] with ω hω; exact Complex.continuous_im.tendsto _ |>.comp hω)

private lemma stopped_quadVar_orth_real [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {X : Set.Icc (0 : ℝ) T → Ω → ℝ} {c : ℝ} {a b : Set.Icc (0 : ℝ) T} (hab : a ≤ b)
    {R : ℝ} (hR : 0 < R) (hX_mart : Martingale X ℱ P)
    (hY_mart : Martingale
      (fun u ω ↦ X u ω ^ 2 - (((max a u : Set.Icc (0 : ℝ) T) : ℝ) - (a : ℝ)) * c) ℱ P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ X u ω)) (hX0 : ∀ ω, X a ω = 0)
    {n k : ℕ} (hk : k < 2 ^ n) {G : ℕ → Ω → ℝ} {Glim : Ω → ℝ} {C_G : ℝ}
    (hG_m : ∀ d, StronglyMeasurable[ℱ (dyadicGridPt a b hab n k)] (G d))
    (hG_b : ∀ d ω, |G d ω| ≤ C_G)
    (hG_l : ∀ᵐ ω ∂P, Tendsto (fun d ↦ G d ω) atTop (𝓝 (Glim ω))) :
    let H : Set.Icc (0 : ℝ) T → Ω → ℝ := fun u ω ↦ |X u ω|
    let tk (j : ℕ) (ω : Ω) := dyadicGridPt a b hab n j ⊓ dyadicHittingTime a b hab H R ω
    ∫ ω, Glim ω * ((X (tk (k + 1) ω) ω - X (tk k ω) ω) ^ 2 -
      (((tk (k + 1) ω : ℝ) - (tk k ω : ℝ)) * c)) ∂P = 0 := by
  intro H tk
  have hH_m : ∀ u, StronglyMeasurable[ℱ u] (H u) := fun u ↦
    continuous_abs.comp_stronglyMeasurable (hX_mart.1 u)
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦
      X u ω ^ 2 - (((max a u : Set.Icc (0 : ℝ) T) : ℝ) - (a : ℝ)) * c) := by
    filter_upwards [hX_cont] with ω hω
    exact (hω.pow 2).sub (((continuous_subtype_val.comp
      (continuous_const.max continuous_id)).sub continuous_const).mul continuous_const)
  have hXs := integrable_and_setIntegral_stopped_dyadicHittingTime hX_mart hX_cont hab hH_m R n
  have hYs := integrable_and_setIntegral_stopped_dyadicHittingTime hY_mart hY_cont hab hH_m R n
  have htk_ge : ∀ j ω, a ≤ tk j ω := fun j ω ↦
    le_inf (dyadicGridPt_ge_left a b hab n j) (dyadicHittingTime_ge_left a b hab H R ω)
  have hdY_i : Integrable (fun ω ↦
      (X (tk (k + 1) ω) ω ^ 2 - ((tk (k + 1) ω : ℝ) - (a : ℝ)) * c) -
      (X (tk k ω) ω ^ 2 - ((tk k ω : ℝ) - (a : ℝ)) * c)) P := by
    convert (hYs.1 (k + 1) (Nat.succ_le_of_lt hk)).sub (hYs.1 k hk.le) using 1
    ext ω; dsimp only [Pi.sub_apply, tk]
    rw [max_eq_right (htk_ge (k + 1) ω), max_eq_right (htk_ge k ω)]
  have hdM_i : Integrable (fun ω ↦ X (tk (k + 1) ω) ω - X (tk k ω) ω) P :=
    (hXs.1 (k + 1) (Nat.succ_le_of_lt hk)).sub (hXs.1 k hk.le)
  have h1 := integral_mul_eq_zero_of_ae_tendsto_bdd_real (ℱ.le _) hG_m hG_b hG_l hdY_i
    (fun S hS ↦ by
      convert hYs.2 k hk S hS using 2
      ext ω; dsimp only [tk]
      rw [max_eq_right (htk_ge (k + 1) ω), max_eq_right (htk_ge k ω)])
  let tr (x : ℝ) := max (-R) (min R x)
  have htr_bdd : ∀ x, |tr x| ≤ R := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have htr_cont : Continuous tr := continuous_const.max (continuous_const.min continuous_id)
  have hMk_bdd : ∀ᵐ ω ∂P, |X (tk k ω) ω| ≤ R := by
    filter_upwards [hX_cont] with ω hω
    exact le_of_le_dyadicHittingTime a b hab H R hω.abs (by simp [H, hX0, hR.le])
      (htk_ge k ω) inf_le_right
  have h2 := integral_mul_eq_zero_of_ae_tendsto_bdd_real (ℱ.le _)
    (G := fun d ω ↦ G d ω *
      tr (X (dyadicGridPt a b hab n k ⊓ dyadicLevelTime a b hab H R (d + n) ω) ω))
    (Glim := fun ω ↦ Glim ω * X (tk k ω) ω) (C_G := max C_G 0 * R)
    (fun d ↦ (hG_m d).mul (htr_cont.comp_stronglyMeasurable
      (stronglyMeasurable_stopped_dyadicLevelTime hX_mart.1 a b hab hH_m R n d k)))
    (fun d ω ↦ by
      rw [abs_mul]; exact mul_le_mul (le_trans (hG_b d ω) (le_max_left _ _)) (htr_bdd _)
        (abs_nonneg _) (le_max_right _ _))
    (by filter_upwards [hG_l, hX_cont, hMk_bdd] with ω hωG hωX hωR
        have htl := (htr_cont.tendsto _).comp ((hωX.tendsto _).comp
          ((tendsto_const_nhds (x := dyadicGridPt a b hab n k)).min
            ((tendsto_dyadicLevelTime a b hab H R ω).comp (tendsto_add_atTop_nat n))))
        have ⟨hlo, hhi⟩ := abs_le.mp hωR
        rw [show tr (X (tk k ω) ω) = X (tk k ω) ω by
          simp only [tr, min_eq_right hhi, max_eq_right hlo]] at htl
        exact hωG.mul htl) hdM_i (hXs.2 k hk)
  have hGlim_b : ∀ᵐ ω ∂P, ‖Glim ω‖ ≤ max C_G 0 := by
    filter_upwards [hG_l] with ω hω
    exact le_of_tendsto (continuous_abs.tendsto _ |>.comp hω)
      (.of_forall fun d ↦ le_trans (hG_b d ω) (le_max_left _ _))
  have hGlim_m := aestronglyMeasurable_of_tendsto_ae atTop
    (fun d ↦ ((hG_m d).mono (ℱ.le _)).aestronglyMeasurable) hG_l
  have hint2 : Integrable (fun ω ↦ 2 * (Glim ω * X (tk k ω) ω *
      (X (tk (k + 1) ω) ω - X (tk k ω) ω))) P :=
    (integrable_mul_of_bdd_left (f := fun ω ↦ Glim ω * X (tk k ω) ω)
      (hGlim_m.mul
        (aestronglyMeasurable_stopped_dyadicHittingTime hX_mart.1 hX_cont a b hab hH_m R n k))
      (by filter_upwards [hGlim_b, hMk_bdd] with ω hωG hωR
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul hωG hωR (abs_nonneg _) (le_max_right _ _)) hdM_i).const_mul 2
  rw [show (fun ω ↦ Glim ω * ((X (tk (k + 1) ω) ω - X (tk k ω) ω) ^ 2 -
      (((tk (k + 1) ω : ℝ) - (tk k ω : ℝ)) * c))) =
      fun ω ↦ Glim ω * ((X (tk (k + 1) ω) ω ^ 2 - ((tk (k + 1) ω : ℝ) - (a : ℝ)) * c) -
        (X (tk k ω) ω ^ 2 - ((tk k ω : ℝ) - (a : ℝ)) * c)) -
        2 * (Glim ω * X (tk k ω) ω * (X (tk (k + 1) ω) ω - X (tk k ω) ω)) by ext ω; ring,
    integral_sub (integrable_mul_of_bdd_left hGlim_m hGlim_b hdY_i) hint2,
    h1, integral_const_mul, h2, mul_zero, sub_self]

private lemma stopped_quadVar_L1_L2_bounds [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {X : Set.Icc (0 : ℝ) T → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {a b : Set.Icc (0 : ℝ) T} (hab : a ≤ b) {R : ℝ} (hR : 0 < R)
    (hX_mart : Martingale X ℱ P)
    (hY_mart : Martingale
      (fun u ω ↦ X u ω ^ 2 - (((max a u : Set.Icc (0 : ℝ) T) : ℝ) - (a : ℝ)) * c) ℱ P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ X u ω)) (hX0 : ∀ ω, X a ω = 0) (n : ℕ) :
    let H : Set.Icc (0 : ℝ) T → Ω → ℝ := fun u ω ↦ |X u ω|
    let tk (j : ℕ) (ω : Ω) := dyadicGridPt a b hab n j ⊓ dyadicHittingTime a b hab H R ω
    let dM (j : ℕ) (ω : Ω) := X (tk (j + 1) ω) ω - X (tk j ω) ω
    let dA (j : ℕ) (ω : Ω) := ((tk (j + 1) ω : ℝ) - (tk j ω : ℝ)) * c
    let L : ℝ := ((b : ℝ) - (a : ℝ)) * c
    (∀ j, Integrable (fun ω ↦ dM j ω ^ 2) P) ∧ (∀ j, Integrable (dA j) P) ∧
    (∀ k ≤ 2 ^ n, ∫ ω, (∑ j ∈ Finset.range k, dM j ω ^ 2) ∂P ≤ L) ∧
    Integrable (fun ω ↦ (∑ j ∈ Finset.range (2 ^ n), dM j ω ^ 2) ^ 2) P ∧
    ∫ ω, (∑ j ∈ Finset.range (2 ^ n), dM j ω ^ 2) ^ 2 ∂P ≤ 4 * R ^ 2 * L + 2 * L ^ 2 := by
  intro H tk dM dA L
  have hH_m : ∀ u, StronglyMeasurable[ℱ u] (H u) := fun u ↦
    continuous_abs.comp_stronglyMeasurable (hX_mart.1 u)
  have htk_ge : ∀ j ω, a ≤ tk j ω := fun j ω ↦
    le_inf (dyadicGridPt_ge_left a b hab n j) (dyadicHittingTime_ge_left a b hab H R ω)
  have hMk_bdd : ∀ᵐ ω ∂P, ∀ j, |X (tk j ω) ω| ≤ R := by
    filter_upwards [hX_cont] with ω hω j
    exact le_of_le_dyadicHittingTime a b hab H R hω.abs (by simp [H, hX0, hR.le])
      (htk_ge j ω) inf_le_right
  have hL0 : 0 ≤ L := mul_nonneg (sub_nonneg.mpr hab) hc
  have hdM_sq_le : ∀ {x y : ℝ}, |x| ≤ R → |y| ≤ R → (x - y) ^ 2 ≤ (2 * R) ^ 2 :=
    fun {x y} hx hy ↦ by
      have : |x - y| ≤ 2 * R := by linarith [abs_sub x y]
      nlinarith [sq_abs (x - y), abs_nonneg (x - y)]
  have hdA_le : ∀ j < 2 ^ n, ∀ ω, dA j ω ≤ L / (2 ^ n : ℝ) := fun j hj ω ↦ by
    have hmul := mul_le_mul_of_nonneg_right
      (le_trans (min_sub_min_le_sub (w := dyadicHittingTime a b hab H R ω)
          (dyadicGridPt_mono a b hab n (Nat.le_succ j)))
        (dyadicGridPt_sub_eq a b hab hj).le) hc
    simp only [dA, tk, L]; linarith [show ((b : ℝ) - (a : ℝ)) / (2 ^ n : ℝ) * c =
      ((b : ℝ) - (a : ℝ)) * c / (2 ^ n : ℝ) by ring]
  have hMk_m : ∀ j, AEStronglyMeasurable (fun ω ↦ X (tk j ω) ω) P := fun j ↦
    aestronglyMeasurable_stopped_dyadicHittingTime hX_mart.1 hX_cont a b hab hH_m R n j
  have htk_m : ∀ j, AEStronglyMeasurable (fun ω ↦ (tk j ω : ℝ)) P := fun j ↦
    aestronglyMeasurable_stopped_dyadicHittingTime (X := fun u _ ↦ (u : ℝ))
      (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ ↦ continuous_subtype_val)
      a b hab hH_m R n j
  have hdM_sq_int : ∀ j, Integrable (fun ω ↦ dM j ω ^ 2) P := fun j ↦
    Integrable.of_bound (((hMk_m (j + 1)).sub (hMk_m j)).pow 2) ((2 * R) ^ 2)
      (by filter_upwards [hMk_bdd] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdM_sq_le (hω _) (hω _))
  have hdA_int : ∀ j, Integrable (dA j) P := fun j ↦
    Integrable.of_bound (((htk_m (j + 1)).sub (htk_m j)).mul aestronglyMeasurable_const) L
      (.of_forall fun ω ↦ by
        have h1 : (a : ℝ) ≤ (tk j ω : ℝ) := htk_ge j ω
        have h2 : (tk (j + 1) ω : ℝ) ≤ (b : ℝ) :=
          le_trans inf_le_right (dyadicHittingTime_le_right a b hab H R ω)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr
          (Subtype.coe_le_coe.mpr
            (inf_le_inf_right _ (dyadicGridPt_mono a b hab n (Nat.le_succ j))))) hc)]
        exact mul_le_mul_of_nonneg_right (by linarith) hc)
  have hL1 : ∀ k ≤ 2 ^ n, ∫ ω, (∑ j ∈ Finset.range k, dM j ω ^ 2) ∂P ≤ L := fun k hk ↦ by
    have h1 : ∀ j < 2 ^ n, ∫ ω, dM j ω ^ 2 ∂P = ∫ ω, dA j ω ∂P := fun j hj ↦ by
      have h0 := stopped_quadVar_orth_real hab hR hX_mart hY_mart hX_cont hX0 hj
        (G := fun _ _ ↦ 1) (Glim := fun _ ↦ 1) (C_G := 1)
        (fun _ ↦ stronglyMeasurable_const) (fun _ _ ↦ by norm_num)
        (.of_forall fun _ ↦ tendsto_const_nhds)
      simp only [one_mul] at h0; linarith [integral_sub (hdM_sq_int j) (hdA_int j)]
    rw [integral_range_sum (fun j _ ↦ hdM_sq_int j),
      Finset.sum_congr rfl fun j hj ↦ h1 j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk),
      ← integral_range_sum (fun j _ ↦ hdA_int j)]
    have htele : (fun ω ↦ ∑ j ∈ Finset.range k, dA j ω) =
        fun ω ↦ ((tk k ω : ℝ) - (a : ℝ)) * c := by
      ext ω
      have h0 : ((tk 0 ω : ℝ) - (a : ℝ)) * c = 0 := by
        simp only [tk, dyadicGridPt_zero,
          inf_eq_left.mpr (dyadicHittingTime_ge_left a b hab H R ω)]
        ring
      simpa only [dA, h0, sub_zero, show ∀ j, ((tk (j + 1) ω : ℝ) - (a : ℝ)) * c -
        ((tk j ω : ℝ) - (a : ℝ)) * c = ((tk (j + 1) ω : ℝ) - (tk j ω : ℝ)) * c by intro j; ring]
        using Finset.sum_range_sub (fun j ↦ ((tk j ω : ℝ) - (a : ℝ)) * c) k
    rw [htele]
    calc ∫ ω, ((tk k ω : ℝ) - (a : ℝ)) * c ∂P ≤ ∫ _ : Ω, L ∂P :=
          integral_mono (Integrable.of_bound (((htk_m k).sub aestronglyMeasurable_const).mul
            aestronglyMeasurable_const) L (.of_forall fun ω ↦ by
              have h1 : (a : ℝ) ≤ (tk k ω : ℝ) := htk_ge k ω
              have h2 : (tk k ω : ℝ) ≤ (b : ℝ) :=
                le_trans inf_le_right (dyadicHittingTime_le_right a b hab H R ω)
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hc)]
              exact mul_le_mul_of_nonneg_right (by linarith) hc))
            (integrable_const L) (fun ω ↦ mul_le_mul_of_nonneg_right (by
              linarith [show (tk k ω : ℝ) ≤ (b : ℝ) from
                le_trans inf_le_right (dyadicHittingTime_le_right a b hab H R ω)]) hc)
      _ = L := by simp
  let Q (k : ℕ) (ω : Ω) := ∑ j ∈ Finset.range k, dM j ω ^ 2
  have hQ_bdd : ∀ k, ∀ᵐ ω ∂P, ‖Q k ω‖ ≤ k * (2 * R) ^ 2 := fun k ↦ by
    filter_upwards [hMk_bdd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc Q k ω ≤ ∑ _ ∈ Finset.range k, (2 * R) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hdM_sq_le (hω _) (hω _)
      _ = k * (2 * R) ^ 2 := by simp
  have hQ_int : ∀ k, Integrable (fun ω ↦ Q k ω ^ 2) P := fun k ↦
    Integrable.of_bound
      ((integrable_range_sum (fun j _ ↦ hdM_sq_int j)).aestronglyMeasurable.pow 2)
      ((k * (2 * R) ^ 2) ^ 2)
      (by filter_upwards [hQ_bdd k] with ω hq
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hq
          nlinarith [Finset.sum_nonneg (s := Finset.range k) fun j _ ↦ sq_nonneg (dM j ω)])
  refine ⟨hdM_sq_int, hdA_int, hL1, hQ_int (2 ^ n), ?_⟩
  let tr (x : ℝ) := max (-R) (min R x)
  have htr_bdd : ∀ x, |tr x| ≤ R := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have htr_cont : Continuous tr := continuous_const.max (continuous_const.min continuous_id)
  have hstep : ∀ k < 2 ^ n,
      ∫ ω, Q (k + 1) ω ^ 2 ∂P - ∫ ω, Q k ω ^ 2 ∂P ≤
        2 * (L / (2 ^ n : ℝ)) * L + 4 * R ^ 2 * ∫ ω, dM k ω ^ 2 ∂P := fun k hk ↦ by
    have hQ_i : Integrable (Q k) P := integrable_range_sum fun j _ ↦ hdM_sq_int j
    have hQd_int := integrable_mul_of_bdd_left hQ_i.aestronglyMeasurable (hQ_bdd k) (hdM_sq_int k)
    have hQA_int := integrable_mul_of_bdd_left hQ_i.aestronglyMeasurable (hQ_bdd k) (hdA_int k)
    have hd4_int : Integrable (fun ω ↦ dM k ω ^ 4) P :=
      Integrable.of_bound (((hMk_m (k + 1)).sub (hMk_m k)).pow 4) ((2 * R) ^ 4)
        (by filter_upwards [hMk_bdd] with ω hω
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            nlinarith [hdM_sq_le (hω (k + 1)) (hω k), sq_nonneg (dM k ω)])
    have hQA_eq : ∫ ω, Q k ω * dM k ω ^ 2 ∂P = ∫ ω, Q k ω * dA k ω ∂P := by
      let Qd : ℕ → Ω → ℝ := fun d ω ↦ ∑ j ∈ Finset.range k,
        (tr (X (dyadicGridPt a b hab n (j + 1) ⊓
            dyadicLevelTime a b hab H R (d + n) ω) ω) -
         tr (X (dyadicGridPt a b hab n j ⊓ dyadicLevelTime a b hab H R (d + n) ω) ω)) ^ 2
      have h0 := stopped_quadVar_orth_real hab hR hX_mart hY_mart hX_cont hX0 hk
        (G := Qd) (Glim := Q k) (C_G := k * (2 * R) ^ 2)
        (fun d ↦ Finset.stronglyMeasurable_fun_sum (Finset.range k) fun j hj ↦ by
          have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          exact (((htr_cont.comp_stronglyMeasurable
            (stronglyMeasurable_stopped_dyadicLevelTime hX_mart.1 a b hab hH_m R n d
              (j + 1))).mono (ℱ.mono (dyadicGridPt_mono a b hab n hjk))).sub
            ((htr_cont.comp_stronglyMeasurable
              (stronglyMeasurable_stopped_dyadicLevelTime hX_mart.1 a b hab hH_m R n d j)).mono
                (ℱ.mono (dyadicGridPt_mono a b hab n (Nat.le_of_succ_le hjk))))).pow 2)
        (fun d ω ↦ by
          rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          calc Qd d ω ≤ ∑ _ ∈ Finset.range k, (2 * R) ^ 2 :=
                Finset.sum_le_sum fun _ _ ↦ hdM_sq_le (htr_bdd _) (htr_bdd _)
            _ = k * (2 * R) ^ 2 := by simp)
        (by filter_upwards [hX_cont, hMk_bdd] with ω hωX hωR
            refine tendsto_range_sum fun j _ ↦ ?_
            have ht := (tendsto_dyadicLevelTime a b hab H R ω).comp (tendsto_add_atTop_nat n)
            have htl : ∀ i, Tendsto (fun d ↦
                tr (X (dyadicGridPt a b hab n i ⊓ dyadicLevelTime a b hab H R (d + n) ω) ω))
                atTop (𝓝 (X (tk i ω) ω)) := fun i ↦ by
              have ⟨hlo, hhi⟩ := abs_le.mp (hωR i)
              have h := (htr_cont.tendsto _).comp ((hωX.tendsto _).comp
                ((tendsto_const_nhds (x := dyadicGridPt a b hab n i)).min ht))
              rwa [show tr (X (tk i ω) ω) = X (tk i ω) ω by
                simp only [tr, min_eq_right hhi, max_eq_right hlo]] at h
            exact ((htl (j + 1)).sub (htl j)).pow 2)
      dsimp only at h0
      change ∫ ω, Q k ω * (dM k ω ^ 2 - dA k ω) ∂P = 0 at h0
      rw [show (fun ω ↦ Q k ω * (dM k ω ^ 2 - dA k ω)) =
          fun ω ↦ Q k ω * dM k ω ^ 2 - Q k ω * dA k ω by ext ω; ring,
        integral_sub hQd_int hQA_int] at h0; linarith
    have hQA_le : ∫ ω, Q k ω * dA k ω ∂P ≤ (L / (2 ^ n : ℝ)) * L :=
      calc ∫ ω, Q k ω * dA k ω ∂P ≤ ∫ ω, (L / (2 ^ n : ℝ)) * Q k ω ∂P :=
            integral_mono hQA_int (hQ_i.const_mul _) fun ω ↦ by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hdA_le k hk ω)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = (L / (2 ^ n : ℝ)) * ∫ ω, Q k ω ∂P := integral_const_mul _ _
        _ ≤ (L / (2 ^ n : ℝ)) * L := mul_le_mul_of_nonneg_left (hL1 k hk.le) (by positivity)
    have hd4_le : ∫ ω, dM k ω ^ 4 ∂P ≤ 4 * R ^ 2 * ∫ ω, dM k ω ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_mono_ae hd4_int ((hdM_sq_int k).const_mul (4 * R ^ 2)) ?_
      filter_upwards [hMk_bdd] with ω hω
      nlinarith [hdM_sq_le (hω (k + 1)) (hω k), sq_nonneg (dM k ω)]
    rw [← integral_sub (hQ_int (k + 1)) (hQ_int k),
      show (fun ω ↦ Q (k + 1) ω ^ 2 - Q k ω ^ 2) =
        fun ω ↦ 2 * (Q k ω * dM k ω ^ 2) + dM k ω ^ 4 by
          ext ω; simp only [Q, Finset.sum_range_succ]; ring,
      integral_add (hQd_int.const_mul 2) hd4_int, integral_const_mul, hQA_eq]; linarith
  have htele := Finset.sum_range_sub (fun k ↦ ∫ ω, Q k ω ^ 2 ∂P) (2 ^ n)
  simp only [Q, Finset.range_zero, Finset.sum_empty, zero_pow (by norm_num : 2 ≠ 0),
    integral_zero, sub_zero] at htele
  rw [← htele]
  calc ∑ k ∈ Finset.range (2 ^ n), (∫ ω, Q (k + 1) ω ^ 2 ∂P - ∫ ω, Q k ω ^ 2 ∂P)
      ≤ ∑ k ∈ Finset.range (2 ^ n),
          (2 * (L / (2 ^ n : ℝ)) * L + 4 * R ^ 2 * ∫ ω, dM k ω ^ 2 ∂P) :=
        Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)
    _ = 2 * L ^ 2 + 4 * R ^ 2 * ∫ ω, Q (2 ^ n) ω ∂P := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, ← integral_range_sum (fun j _ ↦ hdM_sq_int j)]
        simp only [Q]; push_cast; field_simp [(by positivity : (2 ^ n : ℝ) ≠ 0)]
    _ ≤ 4 * R ^ 2 * L + 2 * L ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left (hL1 (2 ^ n) le_rfl)
          (by positivity : (0 : ℝ) ≤ 4 * R ^ 2)]

private lemma stopped_bigJump_tendsto_zero [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {X : Set.Icc (0 : ℝ) T → Ω → ℝ} {a b : Set.Icc (0 : ℝ) T} (hab : a ≤ b)
    (hX_adp : StronglyAdapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ X u ω))
    {R ε : ℝ} (hε : 0 < ε) :
    let τ := dyadicHittingTime a b hab (fun u ω ↦ |X u ω|) R
    let bigJump (n : ℕ) (ω : Ω) : ℝ := min 1 (∑ k ∈ Finset.range (2 ^ n),
      (Set.Ioi ε).indicator (fun _ ↦ (1 : ℝ))
        |X (dyadicGridPt a b hab n (k + 1) ⊓ τ ω) ω -
          X (dyadicGridPt a b hab n k ⊓ τ ω) ω|)
    (∀ n ω, 0 ≤ bigJump n ω ∧ bigJump n ω ≤ 1 ∧
      ∀ k ∈ Finset.range (2 ^ n),
        (if ε < |X (dyadicGridPt a b hab n (k + 1) ⊓ τ ω) ω -
          X (dyadicGridPt a b hab n k ⊓ τ ω) ω| then (1 : ℝ) else 0) ≤ bigJump n ω) ∧
    (∀ n, Integrable (bigJump n) P) ∧ Tendsto (fun n ↦ ∫ ω, bigJump n ω ∂P) atTop (𝓝 0) := by
  intro τ bigJump
  have hH_m : ∀ u, StronglyMeasurable[ℱ u] (fun ω ↦ |X u ω|) := fun u ↦
    continuous_abs.comp_stronglyMeasurable (hX_adp u)
  have h01 : ∀ n ω, 0 ≤ bigJump n ω ∧ bigJump n ω ≤ 1 ∧
      ∀ k ∈ Finset.range (2 ^ n),
        (if ε < |X (dyadicGridPt a b hab n (k + 1) ⊓ τ ω) ω -
          X (dyadicGridPt a b hab n k ⊓ τ ω) ω| then (1 : ℝ) else 0) ≤ bigJump n ω :=
    fun n ω ↦ by
      have h0 : ∀ j, 0 ≤ (Set.Ioi ε).indicator (fun _ ↦ (1 : ℝ))
          |X (dyadicGridPt a b hab n (j + 1) ⊓ τ ω) ω -
            X (dyadicGridPt a b hab n j ⊓ τ ω) ω| := fun j ↦
        Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
      refine ⟨le_min (by norm_num) (Finset.sum_nonneg fun j _ ↦ h0 j), min_le_left _ _,
        fun k hk ↦ ?_⟩
      by_cases hgt :
          ε < |X (dyadicGridPt a b hab n (k + 1) ⊓ τ ω) ω -
            X (dyadicGridPt a b hab n k ⊓ τ ω) ω|
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt))]
        exact le_min le_rfl (le_trans (by simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hgt)])
          (Finset.single_le_sum (fun j _ ↦ h0 j) hk))
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt h))]
        exact le_min (by norm_num) (Finset.sum_nonneg fun j _ ↦ h0 j)
  have hmeas : ∀ n, AEStronglyMeasurable (bigJump n) P := fun n ↦
    (aemeasurable_const.min (Finset.aemeasurable_fun_sum _ fun k _ ↦
      (measurable_const.indicator measurableSet_Ioi).comp_aemeasurable
        (continuous_abs.comp_aestronglyMeasurable
          ((aestronglyMeasurable_stopped_dyadicHittingTime
              hX_adp hX_cont a b hab hH_m R n (k + 1)).sub
            (aestronglyMeasurable_stopped_dyadicHittingTime
              hX_adp hX_cont a b hab hH_m R n k))).aemeasurable)).aestronglyMeasurable
  have hbd : ∀ n, ∀ᵐ ω ∂P, ‖bigJump n ω‖ ≤ 1 := fun n ↦ .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 n ω).1]; exact (h01 n ω).2.1
  refine ⟨h01, fun n ↦ Integrable.of_bound (hmeas n) 1 (hbd n), ?_⟩
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ bigJump n ω) atTop (𝓝 0) := by
    filter_upwards [hX_cont] with ω hω
    have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hω) ε hε
    obtain ⟨N, hN⟩ := exists_div_two_pow_lt (sub_nonneg.mpr hab) hδpos
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hsum0 : (∑ k ∈ Finset.range (2 ^ n), (Set.Ioi ε).indicator (fun _ ↦ (1 : ℝ))
        |X (dyadicGridPt a b hab n (k + 1) ⊓ τ ω) ω -
          X (dyadicGridPt a b hab n k ⊓ τ ω) ω|) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hdist : dist (dyadicGridPt a b hab n (k + 1) ⊓ τ ω)
            (dyadicGridPt a b hab n k ⊓ τ ω) < δ := by
          have hle : ((dyadicGridPt a b hab n k ⊓ τ ω : Set.Icc (0 : ℝ) T) : ℝ) ≤
              ((dyadicGridPt a b hab n (k + 1) ⊓ τ ω : Set.Icc (0 : ℝ) T) : ℝ) :=
            inf_le_inf_right _ (dyadicGridPt_mono a b hab n (Nat.le_succ k))
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact lt_of_le_of_lt
            (le_trans (min_sub_min_le_sub (dyadicGridPt_mono a b hab n (Nat.le_succ k)))
              (dyadicGridPt_sub_eq a b hab (Finset.mem_range.mp hk)).le) (hN n hn)
        have hlt_eps : |X (dyadicGridPt a b hab n (k + 1) ⊓ τ ω) ω -
            X (dyadicGridPt a b hab n k ⊓ τ ω) ω| < ε := by
          simpa [Real.dist_eq] using hδ hdist
        exact Set.indicator_of_notMem (not_lt.mpr hlt_eps.le) _
    simp [bigJump, hsum0]
  simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas
    (integrable_const 1) hbd hlim

private lemma stopped_cexp_quad_setIntegral_eq_zero [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {X : Set.Icc (0 : ℝ) T → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {a b : Set.Icc (0 : ℝ) T} (hab : a ≤ b) {R : ℝ} (hR : 0 < R)
    (hX_mart : Martingale X ℱ P)
    (hY_mart : Martingale
      (fun u ω ↦ X u ω ^ 2 - (((max a u : Set.Icc (0 : ℝ) T) : ℝ) - (a : ℝ)) * c) ℱ P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ X u ω)) (hX0 : ∀ ω, X a ω = 0)
    (ξ : ℝ) {E0 : Ω → ℂ} {C0 : ℝ} (hC0 : 0 ≤ C0) (hE0_m : StronglyMeasurable[ℱ a] E0)
    (hE0_norm : ∀ ω, ‖E0 ω‖ ≤ C0) {A : Set Ω} (hA : MeasurableSet[ℱ a] A)
    {n k : ℕ} (hk : k < 2 ^ n) :
    let H : Set.Icc (0 : ℝ) T → Ω → ℝ := fun u ω ↦ |X u ω|
    let τ := dyadicHittingTime a b hab H R
    let tk (j : ℕ) (ω : Ω) := dyadicGridPt a b hab n j ⊓ τ ω
    let dM (ω : Ω) := X (tk (k + 1) ω) ω - X (tk k ω) ω
    let dA (ω : Ω) := ((tk (k + 1) ω : ℝ) - (tk k ω : ℝ)) * c
    let Zk (ω : Ω) := Complex.exp (Complex.I * (ξ : ℂ) * (X (tk k ω) ω : ℂ) +
      ((ξ : ℂ) ^ 2 / 2) * ((((tk k ω : ℝ) - (a : ℝ)) * c : ℝ) : ℂ))
    ∫ ω in A, E0 ω * Zk ω *
      (Complex.I * (ξ : ℂ) * (dM ω : ℂ) - (ξ : ℂ) ^ 2 * (dM ω : ℂ) ^ 2 / 2 +
        ((ξ : ℂ) ^ 2 / 2) * (dA ω : ℂ)) ∂P = 0 := by
  classical
  intro H τ tk dM dA Zk
  have hH_m : ∀ u, StronglyMeasurable[ℱ u] (H u) := fun u ↦
    continuous_abs.comp_stronglyMeasurable (hX_mart.1 u)
  have hXs := integrable_and_setIntegral_stopped_dyadicHittingTime hX_mart hX_cont hab hH_m R n
  obtain ⟨hdM_sq_int, hdA_int, _, _, _⟩ :=
    stopped_quadVar_L1_L2_bounds hc hab hR hX_mart hY_mart hX_cont hX0 n
  let C_Z : ℝ := C0 * Real.exp (ξ ^ 2 / 2 * (((b : ℝ) - (a : ℝ)) * c))
  have hCZ0 : 0 ≤ C_Z := by positivity
  let Gd : ℕ → Ω → ℂ := fun d ω ↦ A.indicator (fun ω' ↦ E0 ω' * Complex.exp
    (Complex.I * (ξ : ℂ) *
      (X (dyadicGridPt a b hab n k ⊓ dyadicLevelTime a b hab H R (d + n) ω') ω' : ℂ) +
      ((ξ : ℂ) ^ 2 / 2) * (((((dyadicGridPt a b hab n k ⊓
        dyadicLevelTime a b hab H R (d + n) ω' : Set.Icc (0 : ℝ) T) : ℝ) -
        (a : ℝ)) * c : ℝ) : ℂ))) ω
  have hGd_m : ∀ d, StronglyMeasurable[ℱ (dyadicGridPt a b hab n k)] (Gd d) := fun d ↦
    ((hE0_m.mono (ℱ.mono (dyadicGridPt_ge_left a b hab n k))).mul
      (Complex.continuous_exp.comp_stronglyMeasurable
        (((continuous_const.mul Complex.continuous_ofReal).comp_stronglyMeasurable
          (stronglyMeasurable_stopped_dyadicLevelTime hX_mart.1 a b hab hH_m R n d k)).add
        (((continuous_const.mul Complex.continuous_ofReal).comp
          ((continuous_id.sub continuous_const).mul continuous_const)).comp_stronglyMeasurable
            (stronglyMeasurable_stopped_dyadicLevelTime (X := fun u (_ : Ω) ↦ (u : ℝ))
              (fun _ ↦ stronglyMeasurable_const) a b hab hH_m R n d k))))).indicator
        (ℱ.mono (dyadicGridPt_ge_left a b hab n k) _ hA)
  have hGd_b : ∀ d ω, ‖Gd d ω‖ ≤ C_Z := fun d ω ↦ by
    by_cases hmem : ω ∈ A
    · simp only [Gd, Set.indicator_of_mem hmem, norm_mul, norm_cexp_I_mul_add]
      have hle_b : ((dyadicGridPt a b hab n k ⊓
          dyadicLevelTime a b hab H R (d + n) ω : Set.Icc (0 : ℝ) T) : ℝ) ≤ (b : ℝ) :=
        le_trans inf_le_left (dyadicGridPt_le_right a b hab n k)
      exact mul_le_mul (hE0_norm ω) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) hc) (by positivity)))
        (Real.exp_pos _).le hC0
    · simp [Gd, Set.indicator_of_notMem hmem, hCZ0]
  have hGd_l : ∀ᵐ ω ∂P, Tendsto (fun d ↦ Gd d ω) atTop
      (𝓝 (A.indicator (fun ω' ↦ E0 ω' * Zk ω') ω)) := by
    filter_upwards [hX_cont] with ω hωX
    by_cases hmem : ω ∈ A
    · simp only [Gd, Set.indicator_of_mem hmem]
      have htmin := (tendsto_const_nhds (x := dyadicGridPt a b hab n k)).min
        ((tendsto_dyadicLevelTime a b hab H R ω).comp (tendsto_add_atTop_nat n))
      exact tendsto_const_nhds.mul (Complex.continuous_exp.tendsto _ |>.comp
        ((tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp
          ((hωX.tendsto _).comp htmin))).add
          (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp
            ((((continuous_subtype_val.tendsto _).comp htmin).sub tendsto_const_nhds).mul
              tendsto_const_nhds)))))
    · simp [Gd, Set.indicator_of_notMem hmem]
  have hGlim_m := aestronglyMeasurable_of_tendsto_ae atTop
    (fun d ↦ ((hGd_m d).mono (ℱ.le _)).aestronglyMeasurable) hGd_l
  have hGlim_b : ∀ᵐ ω ∂P, ‖A.indicator (fun ω' ↦ E0 ω' * Zk ω') ω‖ ≤ C_Z := by
    filter_upwards [hGd_l] with ω hω
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp hω) (.of_forall fun d ↦ hGd_b d ω)
  have hdM_i : Integrable dM P := (hXs.1 (k + 1) (Nat.succ_le_of_lt hk)).sub (hXs.1 k hk.le)
  have hsub_i : Integrable (fun ω ↦ dM ω ^ 2 - dA ω) P := (hdM_sq_int k).sub (hdA_int k)
  have h1 := integral_mul_ofReal_eq_zero_of_ae_tendsto (ℱ.le _) hGd_m hGd_b hGd_l hdM_i
    (fun _ _ hm hb hl ↦ integral_mul_eq_zero_of_ae_tendsto_bdd_real (ℱ.le _) hm hb hl
      hdM_i (hXs.2 k hk))
  have h2 := integral_mul_ofReal_eq_zero_of_ae_tendsto (ℱ.le _) hGd_m hGd_b hGd_l hsub_i
    (fun _ _ hm hb hl ↦
      stopped_quadVar_orth_real hab hR hX_mart hY_mart hX_cont hX0 hk hm hb hl)
  have hdMc_i : Integrable (fun ω ↦ (dM ω : ℂ)) P := Complex.ofRealCLM.integrable_comp hdM_i
  have hsubc_i : Integrable (fun ω ↦ ((dM ω ^ 2 - dA ω : ℝ) : ℂ)) P :=
    Complex.ofRealCLM.integrable_comp hsub_i
  rw [← integral_indicator (ℱ.le a _ hA),
    show (fun ω ↦ A.indicator (fun ω' ↦ E0 ω' * Zk ω' *
        (Complex.I * (ξ : ℂ) * (dM ω' : ℂ) - (ξ : ℂ) ^ 2 * (dM ω' : ℂ) ^ 2 / 2 +
          ((ξ : ℂ) ^ 2 / 2) * (dA ω' : ℂ))) ω) =
      fun ω ↦ (Complex.I * (ξ : ℂ)) *
        (A.indicator (fun ω' ↦ E0 ω' * Zk ω') ω * (dM ω : ℂ)) -
        ((ξ : ℂ) ^ 2 / 2) * (A.indicator (fun ω' ↦ E0 ω' * Zk ω') ω *
          ((dM ω ^ 2 - dA ω : ℝ) : ℂ)) by
      ext ω; by_cases hmem : ω ∈ A
      · simp only [Set.indicator_of_mem hmem]; push_cast; ring
      · simp [Set.indicator_of_notMem hmem],
    integral_sub
      ((integrable_mul_of_bdd_left hGlim_m hGlim_b hdMc_i).const_mul (Complex.I * (ξ : ℂ)))
      ((integrable_mul_of_bdd_left hGlim_m hGlim_b hsubc_i).const_mul ((ξ : ℂ) ^ 2 / 2)),
    integral_const_mul, integral_const_mul, h1, h2, mul_zero, mul_zero, sub_self]

private lemma stopped_cexp_norm_bound_at_level [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {X : Set.Icc (0 : ℝ) T → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {a b : Set.Icc (0 : ℝ) T} (hab : a ≤ b) {R : ℝ} (hR : 0 < R)
    (hX_mart : Martingale X ℱ P)
    (hY_mart : Martingale
      (fun u ω ↦ X u ω ^ 2 - (((max a u : Set.Icc (0 : ℝ) T) : ℝ) - (a : ℝ)) * c) ℱ P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ X u ω)) (hX0 : ∀ ω, X a ω = 0)
    (ξ : ℝ) {E0 : Ω → ℂ} {C0 : ℝ} (hC0 : 0 < C0) (hE0_m : StronglyMeasurable[ℱ a] E0)
    (hE0_norm : ∀ ω, ‖E0 ω‖ ≤ C0) {A : Set Ω} (hA : MeasurableSet[ℱ a] A)
    {ε t_cs : ℝ} (hε : 0 < ε) (hθε : |ξ| * ε ≤ 1 / 2) (ht_cs : 0 < t_cs)
    {bj : Ω → ℝ} (hbj_int : Integrable bj P)
    {n : ℕ} (hstep_half : (ξ ^ 2 / 2) * ((((b : ℝ) - (a : ℝ)) * c) / (2 ^ n : ℝ)) ≤ 1 / 2)
    (hbj_prop : ∀ ω, 0 ≤ bj ω ∧ bj ω ≤ 1 ∧ ∀ k < 2 ^ n,
      (if ε < |X (dyadicGridPt a b hab n (k + 1) ⊓
          dyadicHittingTime a b hab (fun u ω ↦ |X u ω|) R ω) ω -
        X (dyadicGridPt a b hab n k ⊓
          dyadicHittingTime a b hab (fun u ω ↦ |X u ω|) R ω) ω|
        then (1 : ℝ) else 0) ≤ bj ω) :
    let L : ℝ := ((b : ℝ) - (a : ℝ)) * c
    let B : ℝ := ξ ^ 2 / 2 * L
    let C_Z : ℝ := C0 * Real.exp B
    let C_big : ℝ := (Real.exp B + 1 + B) / ε ^ 2 + |ξ| / ε + ξ ^ 2 / 2
    let τ := dyadicHittingTime a b hab (fun u ω ↦ |X u ω|) R
    ‖∫ ω in A, E0 ω *
      (Complex.exp (Complex.I * (ξ : ℂ) * (X (τ ω) ω : ℂ) +
        ((ξ : ℂ) ^ 2 / 2) * ((((τ ω : ℝ) - (a : ℝ)) * c : ℝ) : ℂ)) - 1) ∂P‖ ≤
      C_Z * ((4 * |ξ| ^ 3 * ε) * L +
        C_big * ((t_cs / 2) * (4 * R ^ 2 * L + 2 * L ^ 2) +
          (1 / (2 * t_cs)) * ∫ ω, bj ω ∂P) +
        5 * (ξ ^ 2 / 2 * L) ^ 2 / (2 ^ n : ℝ) +
        |ξ| * (ξ ^ 2 / 2) * L * Real.sqrt (L / (2 ^ n : ℝ))) := by
  intro L B C_Z C_big τ
  have hL0 : 0 ≤ L := mul_nonneg (sub_nonneg.mpr hab) hc
  have hCZ_pos : 0 < C_Z := by positivity
  have hH_m : ∀ u, StronglyMeasurable[ℱ u] (fun ω ↦ |X u ω|) := fun u ↦
    continuous_abs.comp_stronglyMeasurable (hX_mart.1 u)
  let tk (k : ℕ) (ω : Ω) := dyadicGridPt a b hab n k ⊓ τ ω
  let dM (k : ℕ) (ω : Ω) := X (tk (k + 1) ω) ω - X (tk k ω) ω
  let dA (k : ℕ) (ω : Ω) := ((tk (k + 1) ω : ℝ) - (tk k ω : ℝ)) * c
  let Zk (k : ℕ) (ω : Ω) := Complex.exp (Complex.I * (ξ : ℂ) * (X (tk k ω) ω : ℂ) +
    ((ξ : ℂ) ^ 2 / 2) * ((((tk k ω : ℝ) - (a : ℝ)) * c : ℝ) : ℂ))
  let Quad (k : ℕ) (ω : Ω) := Complex.I * (ξ : ℂ) * (dM k ω : ℂ) -
    (ξ : ℂ) ^ 2 * (dM k ω : ℂ) ^ 2 / 2 + ((ξ : ℂ) ^ 2 / 2) * (dA k ω : ℂ)
  let Rem (k : ℕ) (ω : Ω) := Complex.exp (Complex.I * (ξ : ℂ) * (dM k ω : ℂ) +
    ((ξ : ℂ) ^ 2 / 2) * (dA k ω : ℂ)) - (1 + Quad k ω)
  have hXs := integrable_and_setIntegral_stopped_dyadicHittingTime hX_mart hX_cont hab hH_m R n
  obtain ⟨hdM_sq_int, hdA_int, hQL1, hQn2_int, hQL2⟩ :=
    stopped_quadVar_L1_L2_bounds hc hab hR hX_mart hY_mart hX_cont hX0 n
  have hAk_le : ∀ k ω, 0 ≤ ((tk k ω : ℝ) - (a : ℝ)) * c ∧
      ((tk k ω : ℝ) - (a : ℝ)) * c ≤ L := fun k ω ↦ by
    have h1 : (a : ℝ) ≤ (tk k ω : ℝ) :=
      le_inf (dyadicGridPt_ge_left a b hab n k) (dyadicHittingTime_ge_left a b hab _ R ω)
    have h2 : (tk k ω : ℝ) ≤ (b : ℝ) :=
      le_trans inf_le_right (dyadicHittingTime_le_right a b hab _ R ω)
    exact ⟨mul_nonneg (by linarith) hc, mul_le_mul_of_nonneg_right (by linarith) hc⟩
  have hZk_norm : ∀ k ω, ‖E0 ω * Zk k ω‖ ≤ C_Z := fun k ω ↦ by
    rw [norm_mul, norm_cexp_I_mul_add]
    exact mul_le_mul (hE0_norm ω) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hAk_le k ω).2 (by positivity))) (Real.exp_pos _).le hC0.le
  have hZk_int : ∀ k, Integrable (fun ω ↦ E0 ω * Zk k ω) P := fun k ↦
    Integrable.of_bound (((hE0_m.mono (ℱ.le a)).aestronglyMeasurable).mul
      (Complex.continuous_exp.comp_aestronglyMeasurable
        ((aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (aestronglyMeasurable_stopped_dyadicHittingTime
            hX_mart.1 hX_cont a b hab hH_m R n k))).add
        (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (aestronglyMeasurable_stopped_dyadicHittingTime
            (X := fun u _ ↦ ((u : ℝ) - (a : ℝ)) * c) (fun _ ↦ stronglyMeasurable_const)
            (.of_forall fun _ ↦ (continuous_subtype_val.sub continuous_const).mul
              continuous_const) a b hab hH_m R n k))))))
      C_Z (.of_forall (hZk_norm k))
  have hstep_eq : ∀ k ω, E0 ω * Zk (k + 1) ω - E0 ω * Zk k ω =
      E0 ω * Zk k ω * Quad k ω + E0 ω * Zk k ω * Rem k ω := fun k ω ↦ by
    have hexp : Zk (k + 1) ω = Zk k ω * Complex.exp
        (Complex.I * (ξ : ℂ) * (dM k ω : ℂ) + ((ξ : ℂ) ^ 2 / 2) * (dA k ω : ℂ)) := by
      simp only [Zk, ← Complex.exp_add, dM, dA]; congr 1; push_cast; ring
    rw [hexp]; simp only [Quad, Rem]; ring
  have hQuad_int : ∀ k < 2 ^ n, Integrable (fun ω ↦ E0 ω * Zk k ω * Quad k ω) P := fun k hk ↦
    integrable_mul_of_bdd_left (hZk_int k).aestronglyMeasurable (.of_forall (hZk_norm k))
      (((((Complex.ofRealCLM.integrable_comp
        ((hXs.1 (k + 1) (Nat.succ_le_of_lt hk)).sub (hXs.1 k hk.le))).const_mul
          (Complex.I * (ξ : ℂ))).sub
        (((Complex.ofRealCLM.integrable_comp (hdM_sq_int k)).const_mul
          ((ξ : ℂ) ^ 2)).div_const 2)).add
        ((Complex.ofRealCLM.integrable_comp (hdA_int k)).const_mul ((ξ : ℂ) ^ 2 / 2))).congr
          (.of_forall fun ω ↦ by
            simp only [Pi.add_apply, Pi.sub_apply, Quad, dM, dA, tk, Complex.ofRealCLM_apply]
            push_cast; ring))
  have hRem_int : ∀ k < 2 ^ n, Integrable (fun ω ↦ E0 ω * Zk k ω * Rem k ω) P := fun k hk ↦
    (((hZk_int (k + 1)).sub (hZk_int k)).sub (hQuad_int k hk)).congr
      (.of_forall fun ω ↦ by
        simp only [Pi.sub_apply]
        linear_combination hstep_eq k ω)
  have htarget_eq :
      ∫ ω in A, E0 ω * (Complex.exp (Complex.I * (ξ : ℂ) * (X (τ ω) ω : ℂ) +
        ((ξ : ℂ) ^ 2 / 2) * ((((τ ω : ℝ) - (a : ℝ)) * c : ℝ) : ℂ)) - 1) ∂P =
      ∫ ω in A, (∑ k ∈ Finset.range (2 ^ n), E0 ω * Zk k ω * Rem k ω) ∂P := by
    have htele :
        ∫ ω in A, E0 ω * (Complex.exp (Complex.I * (ξ : ℂ) * (X (τ ω) ω : ℂ) +
          ((ξ : ℂ) ^ 2 / 2) * ((((τ ω : ℝ) - (a : ℝ)) * c : ℝ) : ℂ)) - 1) ∂P =
        ∑ k ∈ Finset.range (2 ^ n), ∫ ω in A, (E0 ω * Zk (k + 1) ω - E0 ω * Zk k ω) ∂P := by
      rw [← integral_range_sum (f := fun k ω ↦ E0 ω * Zk (k + 1) ω - E0 ω * Zk k ω)
        (fun k _ ↦ ((hZk_int (k + 1)).sub (hZk_int k)).integrableOn)]
      congr 1; ext ω
      have h0 : Zk 0 ω = 1 := by
        simp only [Zk, tk, dyadicGridPt_zero]
        rw [inf_eq_left.mpr (dyadicHittingTime_ge_left a b hab _ R ω)]; simp [hX0]
      have htop : tk (2 ^ n) ω = τ ω := by
        simp only [tk, dyadicGridPt_two_pow]
        exact inf_eq_right.mpr (dyadicHittingTime_le_right a b hab _ R ω)
      rw [Finset.sum_range_sub (fun k ↦ E0 ω * Zk k ω) (2 ^ n), h0, mul_one]
      simp only [Zk, htop]; ring
    rw [htele, integral_range_sum (fun k hk ↦ (hRem_int k hk).integrableOn)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [show (fun ω ↦ E0 ω * Zk (k + 1) ω - E0 ω * Zk k ω) =
        fun ω ↦ E0 ω * Zk k ω * Quad k ω + E0 ω * Zk k ω * Rem k ω from funext (hstep_eq k),
      integral_add (hQuad_int k hk').integrableOn (hRem_int k hk').integrableOn,
      stopped_cexp_quad_setIntegral_eq_zero hc hab hR hX_mart hY_mart hX_cont hX0 ξ
        hC0.le hE0_m hE0_norm hA hk', zero_add]
  rw [htarget_eq]
  set s_n : ℝ := Real.sqrt (L / (2 ^ n : ℝ))
  set a1 : ℝ := 4 * |ξ| ^ 3 * ε + |ξ| * (ξ ^ 2 / 2) * (s_n / 2)
  set a2 : ℝ := C_big * (t_cs / 2)
  set a3 : ℝ := C_big * (1 / (2 * t_cs))
  set a4 : ℝ := 5 * (ξ ^ 2 / 2 * L) ^ 2 / (2 ^ n : ℝ) + |ξ| * (ξ ^ 2 / 2) * ((L / 2) * s_n)
  let Qn : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (2 ^ n), dM k ω ^ 2
  have hpt : ∀ ω, ‖∑ k ∈ Finset.range (2 ^ n), E0 ω * Zk k ω * Rem k ω‖ ≤
      C_Z * (a1 * Qn ω + a2 * Qn ω ^ 2 + a3 * bj ω + a4) := fun ω ↦ by
    refine le_trans (le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hZk_norm k ω) (norm_nonneg _))
      (Finset.mul_sum _ _ _).symm.le)) (mul_le_mul_of_nonneg_left ?_ hCZ_pos.le)
    exact stopped_cexp_rem_sum_le hL0 le_rfl hε hθε ht_cs rfl hstep_half
      (hbj_prop ω).1 (hbj_prop ω).2.1
      (fun k _ ↦ mul_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr
        (inf_le_inf_right _ (dyadicGridPt_mono a b hab n (Nat.le_succ k))))) hc)
      (fun k hk ↦ by
        have hmul := mul_le_mul_of_nonneg_right
          (le_trans (min_sub_min_le_sub (w := τ ω) (dyadicGridPt_mono a b hab n (Nat.le_succ k)))
            (dyadicGridPt_sub_eq a b hab hk).le) hc
        simp only [dA, tk, L]; linarith [show ((b : ℝ) - (a : ℝ)) / (2 ^ n : ℝ) * c =
          ((b : ℝ) - (a : ℝ)) * c / (2 ^ n : ℝ) by ring])
      (fun k _ ↦ by
        have h1 := (hAk_le (k + 1) ω).2; have h2 := (hAk_le k ω).1
        simp only [dA]; linarith)
      (fun k hk ↦ (hbj_prop ω).2.2 k hk)
  have hQn_int : Integrable Qn P := integrable_range_sum fun k _ ↦ hdM_sq_int k
  have hQn2_int' : Integrable (fun ω ↦ Qn ω ^ 2) P := hQn2_int
  have h12 : Integrable (fun ω ↦ a1 * Qn ω + a2 * Qn ω ^ 2) P :=
    (hQn_int.const_mul a1).add (hQn2_int'.const_mul a2)
  have h123 : Integrable (fun ω ↦ a1 * Qn ω + a2 * Qn ω ^ 2 + a3 * bj ω) P :=
    h12.add (hbj_int.const_mul a3)
  have hRemSum_int := integrable_range_sum fun k hk ↦ hRem_int k hk
  calc ‖∫ ω in A, (∑ k ∈ Finset.range (2 ^ n), E0 ω * Zk k ω * Rem k ω) ∂P‖
      ≤ ∫ ω in A, ‖∑ k ∈ Finset.range (2 ^ n), E0 ω * Zk k ω * Rem k ω‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖∑ k ∈ Finset.range (2 ^ n), E0 ω * Zk k ω * Rem k ω‖ ∂P :=
        setIntegral_le_integral hRemSum_int.norm (.of_forall fun _ ↦ norm_nonneg _)
    _ ≤ ∫ ω, C_Z * (a1 * Qn ω + a2 * Qn ω ^ 2 + a3 * bj ω + a4) ∂P :=
        integral_mono hRemSum_int.norm ((h123.add (integrable_const a4)).const_mul C_Z) hpt
    _ = C_Z * (a1 * ∫ ω, Qn ω ∂P + a2 * ∫ ω, Qn ω ^ 2 ∂P + a3 * ∫ ω, bj ω ∂P + a4) := by
        rw [integral_const_mul, integral_add h123 (integrable_const a4),
          integral_add h12 (hbj_int.const_mul a3),
          integral_add (hQn_int.const_mul a1) (hQn2_int'.const_mul a2),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const]; simp
    _ ≤ C_Z * ((4 * |ξ| ^ 3 * ε) * L +
          C_big * ((t_cs / 2) * (4 * R ^ 2 * L + 2 * L ^ 2) +
            (1 / (2 * t_cs)) * ∫ ω, bj ω ∂P) +
          5 * (ξ ^ 2 / 2 * L) ^ 2 / (2 ^ n : ℝ) + |ξ| * (ξ ^ 2 / 2) * L * s_n) := by
        refine mul_le_mul_of_nonneg_left ?_ hCZ_pos.le
        have hB0 : 0 ≤ B := by positivity
        have ha1 : 0 ≤ a1 := by positivity
        have ha2 : 0 ≤ a2 := by simp only [a2, C_big]; positivity
        have hQ1 := mul_le_mul_of_nonneg_left (hQL1 (2 ^ n) le_rfl) ha1
        have hQ2 := mul_le_mul_of_nonneg_left hQL2 ha2
        simp only [a1, a2, a3, a4] at hQ1 hQ2 ⊢; linarith

private lemma stopped_cexp_setIntegral_eq_zero [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {M : Set.Icc (0 : ℝ) T → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hM : Martingale M ℱ P) (hN : Martingale (fun t ω ↦ M t ω ^ 2 - (t : ℝ) * c) ℱ P)
    (ξ : ℝ) {a b : Set.Icc (0 : ℝ) T} (hab : a ≤ b)
    {A : Set Ω} (hA : MeasurableSet[ℱ a] A) {R : ℝ} (hR : 0 < R) :
    let X : Set.Icc (0 : ℝ) T → Ω → ℝ := fun u ω ↦ M (max a u) ω - M a ω
    let τ := dyadicHittingTime a b hab (fun u ω ↦ |X u ω|) R
    ∫ ω in A, Complex.exp (Complex.I * (ξ : ℂ) * (M a ω : ℂ) +
        ((ξ : ℂ) ^ 2 / 2) * ((a : ℝ) * c : ℂ)) *
      (Complex.exp (Complex.I * (ξ : ℂ) * (X (τ ω) ω : ℂ) +
        ((ξ : ℂ) ^ 2 / 2) * ((((τ ω : ℝ) - (a : ℝ)) * c : ℝ) : ℂ)) - 1) ∂P = 0 := by
  intro X τ
  let E0 : Ω → ℂ := fun ω ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (M a ω : ℂ) + ((ξ : ℂ) ^ 2 / 2) * ((a : ℝ) * c : ℂ))
  have hX_mart := martingale_shift_linear hM a
  have hY_mart := martingale_shift_quad hM hN a
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ X u ω) := by
    filter_upwards [hM_cont] with ω hω
    exact (hω.comp (continuous_const.max continuous_id)).sub continuous_const
  have hX0 : ∀ ω, X a ω = 0 := fun ω ↦ by simp [X]
  have hE0_m : StronglyMeasurable[ℱ a] E0 :=
    ((continuous_const.mul Complex.continuous_ofReal).add
      continuous_const).cexp.comp_stronglyMeasurable (hM.1 a)
  let C0 : ℝ := Real.exp (ξ ^ 2 / 2 * ((a : ℝ) * c))
  have hC0 : 0 < C0 := Real.exp_pos _
  have hE0_norm : ∀ ω, ‖E0 ω‖ ≤ C0 := fun ω ↦ by
    simpa only [E0, C0, Complex.ofReal_mul] using (norm_cexp_I_mul_add ξ (M a ω) ((a : ℝ) * c)).le
  let L : ℝ := ((b : ℝ) - (a : ℝ)) * c; have hL0 : 0 ≤ L := mul_nonneg (sub_nonneg.mpr hab) hc
  let B : ℝ := ξ ^ 2 / 2 * L
  let C_Z : ℝ := C0 * Real.exp B
  have hCZ_pos : 0 < C_Z := by positivity
  let target : ℂ := ∫ ω in A, E0 ω *
    (Complex.exp (Complex.I * (ξ : ℂ) * (X (τ ω) ω : ℂ) +
      ((ξ : ℂ) ^ 2 / 2) * ((((τ ω : ℝ) - (a : ℝ)) * c : ℝ) : ℂ)) - 1) ∂P
  change target = 0
  have hlt_eta : ∀ η > 0, ‖target‖ < η := fun η hη ↦ by
    let K_Q : ℝ := 4 * R ^ 2 * L + 2 * L ^ 2
    let ε : ℝ := min (1 / (2 * (|ξ| + 1))) (η / (4 * C_Z * (4 * |ξ| ^ 3 * L + 1)))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hθε : |ξ| * ε ≤ 1 / 2 :=
      calc |ξ| * ε ≤ |ξ| * (1 / (2 * (|ξ| + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
        _ ≤ (|ξ| + 1) * (1 / (2 * (|ξ| + 1))) := by gcongr; linarith
        _ = 1 / 2 := by field_simp [(by positivity : |ξ| + 1 ≠ 0)]
    let C_big : ℝ := (Real.exp B + 1 + B) / ε ^ 2 + |ξ| / ε + ξ ^ 2 / 2
    let t_cs : ℝ := η / (4 * C_Z * (C_big * K_Q + 1)); have ht_cs : 0 < t_cs := by positivity
    have hBJ := stopped_bigJump_tendsto_zero hab hX_mart.1 hX_cont (R := R) hε
    let bigJump (n : ℕ) (ω : Ω) : ℝ := min 1 (∑ k ∈ Finset.range (2 ^ n),
      (Set.Ioi ε).indicator (fun _ ↦ (1 : ℝ))
        |X (dyadicGridPt a b hab n (k + 1) ⊓ τ ω) ω -
          X (dyadicGridPt a b hab n k ⊓ τ ω) ω|)
    have hBJ_tend : Tendsto (fun n ↦ ∫ ω, bigJump n ω ∂P) atTop (𝓝 0) := hBJ.2.2
    have hpow_zero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 ^ n : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have ht_all : Tendsto (fun n : ℕ ↦
        C_Z * (C_big * (1 / (2 * t_cs)) * ∫ ω, bigJump n ω ∂P +
          5 * (ξ ^ 2 / 2 * L) ^ 2 * (1 / (2 ^ n : ℝ)) +
          |ξ| * (ξ ^ 2 / 2) * L * Real.sqrt (L * (1 / (2 ^ n : ℝ))))) atTop (𝓝 0) := by
      have hs : Tendsto (fun n ↦ Real.sqrt (L * (1 / (2 ^ n : ℝ)))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp
            (by simpa only [mul_zero] using hpow_zero.const_mul L)
      simpa only [mul_zero, add_zero] using ((((hBJ_tend.const_mul (C_big * (1 / (2 * t_cs)))).add
        (hpow_zero.const_mul (5 * (ξ ^ 2 / 2 * L) ^ 2))).add
        (hs.const_mul (|ξ| * (ξ ^ 2 / 2) * L))).const_mul C_Z)
    have hstep_ev : ∀ᶠ n in atTop, (ξ ^ 2 / 2) * (L / (2 ^ n : ℝ)) ≤ 1 / 2 := by
      filter_upwards [(by simpa using hpow_zero.const_mul ((ξ ^ 2 / 2) * L) :
        Tendsto (fun n : ℕ ↦ (ξ ^ 2 / 2) * L * (1 / (2 ^ n : ℝ))) atTop (𝓝 0)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
      linarith [show (ξ ^ 2 / 2) * (L / (2 ^ n : ℝ)) =
        (ξ ^ 2 / 2) * L * (1 / (2 ^ n : ℝ)) by ring]
    obtain ⟨n, hn1, hn2⟩ :=
      ((ht_all.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2))).and hstep_ev).exists
    have hterm1 : C_Z * ((4 * |ξ| ^ 3 * ε) * L) < η / 4 := by
      have hden : (0 : ℝ) < 4 * C_Z * (4 * |ξ| ^ 3 * L + 1) := by positivity
      calc C_Z * ((4 * |ξ| ^ 3 * ε) * L)
          ≤ C_Z * ((4 * |ξ| ^ 3 * (η / (4 * C_Z * (4 * |ξ| ^ 3 * L + 1)))) * L) := by
            have := min_le_right (1 / (2 * (|ξ| + 1))) (η / (4 * C_Z * (4 * |ξ| ^ 3 * L + 1)))
            gcongr
        _ = (η / 4) * ((4 * |ξ| ^ 3 * L) / (4 * |ξ| ^ 3 * L + 1)) := by
            field_simp [hCZ_pos.ne', hden.ne']
        _ < (η / 4) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = η / 4 := mul_one _
    have hterm2 : C_Z * (C_big * ((t_cs / 2) * K_Q)) < η / 4 := by
      have hden : (0 : ℝ) < 4 * C_Z * (C_big * K_Q + 1) := by positivity
      calc C_Z * (C_big * ((t_cs / 2) * K_Q))
          = (η / 8) * ((C_big * K_Q) / (C_big * K_Q + 1)) := by
            simp only [t_cs]; field_simp [hCZ_pos.ne', hden.ne']; ring
        _ < (η / 8) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
        _ < η / 4 := by linarith
    have hbn := stopped_cexp_norm_bound_at_level hc hab hR hX_mart hY_mart hX_cont hX0 ξ
      hC0 hE0_m hE0_norm hA hε hθε ht_cs (hBJ.2.1 n) hn2 (fun ω ↦
        ⟨(hBJ.1 n ω).1, (hBJ.1 n ω).2.1, fun k hk ↦ (hBJ.1 n ω).2.2 k (Finset.mem_range.mpr hk)⟩)
    change ‖target‖ ≤ C_Z * ((4 * |ξ| ^ 3 * ε) * L +
      C_big * ((t_cs / 2) * K_Q + (1 / (2 * t_cs)) * ∫ ω, bigJump n ω ∂P) +
      5 * (ξ ^ 2 / 2 * L) ^ 2 / (2 ^ n : ℝ) +
      |ξ| * (ξ ^ 2 / 2) * L * Real.sqrt (L / (2 ^ n : ℝ))) at hbn
    rw [show 5 * (ξ ^ 2 / 2 * L) ^ 2 / (2 ^ n : ℝ) =
        5 * (ξ ^ 2 / 2 * L) ^ 2 * (1 / (2 ^ n : ℝ)) by ring,
      show L / (2 ^ n : ℝ) = L * (1 / (2 ^ n : ℝ)) by ring] at hbn
    linarith
  exact norm_eq_zero.mp (le_antisymm
    (le_of_forall_pos_le_add fun η hη ↦ by linarith [hlt_eta η hη]) (norm_nonneg _))

/-- **Lévy's complex exponential martingale**: If `M` is an a.s. continuous `ℱ`-martingale on
`[0, T]` such that `t ↦ M t ^ 2 - t * c` (`0 ≤ c`) is also an `ℱ`-martingale, then for every
`ξ : ℝ`, `t ↦ Complex.exp (I * ξ * M t + (ξ ^ 2 / 2) * (t * c))` is an `ℱ`-martingale. -/
theorem martingale_cexp_of_continuous_quadVar_linear
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {M : Set.Icc (0 : ℝ) T → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hM : Martingale M ℱ P)
    (hN : Martingale (fun t ω ↦ M t ω ^ 2 - (t : ℝ) * c) ℱ P)
    (ξ : ℝ) :
    Martingale (fun t ω ↦ Complex.exp
      (Complex.I * (ξ : ℂ) * (M t ω : ℂ) + ((ξ : ℂ) ^ 2 / 2) * ((t : ℝ) * c : ℂ))) ℱ P := by
  let _ := mΩ
  let E : Set.Icc (0 : ℝ) T → Ω → ℂ := fun t ω ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (M t ω : ℂ) + ((ξ : ℂ) ^ 2 / 2) * ((t : ℝ) * c : ℂ))
  have hE_adp : StronglyAdapted ℱ E := fun t ↦
    ((continuous_const.mul Complex.continuous_ofReal).add
      continuous_const).cexp.comp_stronglyMeasurable (hM.1 t)
  have hE_norm : ∀ t ω, ‖E t ω‖ = Real.exp (ξ ^ 2 / 2 * ((t : ℝ) * c)) := fun t ω ↦ by
    simpa only [E, Complex.ofReal_mul] using norm_cexp_I_mul_add ξ (M t ω) ((t : ℝ) * c)
  have hE_int : ∀ t, Integrable (E t) P := fun t ↦
    Integrable.of_bound ((hE_adp t).mono (ℱ.le t)).aestronglyMeasurable
      (Real.exp (ξ ^ 2 / 2 * ((t : ℝ) * c))) (.of_forall fun ω ↦ (hE_norm t ω).le)
  refine ⟨hE_adp, fun a b hab ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le a) (hE_int b)
    (fun _ _ _ ↦ (hE_int a).integrableOn) (fun A hA _ ↦ ?_)
    (hE_adp a).aestronglyMeasurable).symm⟩
  symm; rw [← sub_eq_zero, ← integral_sub (hE_int b).integrableOn (hE_int a).integrableOn]
  let X : Set.Icc (0 : ℝ) T → Ω → ℝ := fun u ω ↦ M (max a u) ω - M a ω
  let H : Set.Icc (0 : ℝ) T → Ω → ℝ := fun u ω ↦ |X u ω|
  let F : ℕ → Ω → ℂ := fun k ω ↦ E a ω *
    (Complex.exp (Complex.I * (ξ : ℂ) *
        (X (dyadicHittingTime a b hab H ((k : ℝ) + 1) ω) ω : ℂ) +
      ((ξ : ℂ) ^ 2 / 2) *
        ((((dyadicHittingTime a b hab H ((k : ℝ) + 1) ω : ℝ) - (a : ℝ)) * c : ℝ) : ℂ)) - 1)
  have hF_zero : ∀ k : ℕ, ∫ ω in A, F k ω ∂P = 0 := fun k ↦
    stopped_cexp_setIntegral_eq_zero hc hM_cont hM hN ξ hab hA (by positivity)
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (P.restrict A) := fun k ↦ by
    have hX_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ X u ω) := by
      filter_upwards [hM_cont] with ω hω
      exact (hω.comp (continuous_const.max continuous_id)).sub continuous_const
    have hH_m : ∀ u, StronglyMeasurable[ℱ u] (H u) := fun u ↦
      continuous_abs.comp_stronglyMeasurable ((martingale_shift_linear hM a).1 u)
    have htop : ∀ ω, dyadicGridPt a b hab 0 1 ⊓ dyadicHittingTime a b hab H ((k : ℝ) + 1) ω =
        dyadicHittingTime a b hab H ((k : ℝ) + 1) ω := fun ω ↦ by
      rw [show (1 : ℕ) = 2 ^ 0 by norm_num, dyadicGridPt_two_pow]
      exact inf_eq_right.mpr (dyadicHittingTime_le_right a b hab H ((k : ℝ) + 1) ω)
    have hXm : AEStronglyMeasurable
        (fun ω ↦ X (dyadicHittingTime a b hab H ((k : ℝ) + 1) ω) ω) P := by
      simpa only [htop] using aestronglyMeasurable_stopped_dyadicHittingTime
        (martingale_shift_linear hM a).1 hX_cont a b hab hH_m ((k : ℝ) + 1) 0 1
    have hTm : AEStronglyMeasurable
        (fun ω ↦ (((dyadicHittingTime a b hab H ((k : ℝ) + 1) ω : ℝ) - (a : ℝ)) * c)) P := by
      simpa only [htop] using aestronglyMeasurable_stopped_dyadicHittingTime
        (X := fun u _ ↦ ((u : ℝ) - (a : ℝ)) * c) (fun _ ↦ stronglyMeasurable_const)
        (.of_forall fun _ ↦ (continuous_subtype_val.sub continuous_const).mul continuous_const)
        a b hab hH_m ((k : ℝ) + 1) 0 1
    exact (((hE_adp a).mono (ℱ.le a)).aestronglyMeasurable.mul
      ((Complex.continuous_exp.comp_aestronglyMeasurable
        ((aestronglyMeasurable_const.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hXm)).add
          (aestronglyMeasurable_const.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hTm)))).sub
        aestronglyMeasurable_const)).restrict
  let C_dom : ℝ := Real.exp (ξ ^ 2 / 2 * ((a : ℝ) * c)) *
    (Real.exp (ξ ^ 2 / 2 * (((b : ℝ) - (a : ℝ)) * c)) + 1)
  have hF_bdd : ∀ k : ℕ, ∀ᵐ ω ∂(P.restrict A), ‖F k ω‖ ≤ C_dom := fun k ↦
    .of_forall fun ω ↦ by
      simp only [F, norm_mul, hE_norm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hτb : (dyadicHittingTime a b hab H ((k : ℝ) + 1) ω : ℝ) ≤ (b : ℝ) :=
        dyadicHittingTime_le_right a b hab H ((k : ℝ) + 1) ω
      calc ‖Complex.exp _ - 1‖ ≤ ‖Complex.exp _‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = Real.exp (ξ ^ 2 / 2 *
              (((dyadicHittingTime a b hab H ((k : ℝ) + 1) ω : ℝ) - (a : ℝ)) * c)) + 1 := by
          rw [norm_cexp_I_mul_add, norm_one]
        _ ≤ Real.exp (ξ ^ 2 / 2 * (((b : ℝ) - (a : ℝ)) * c)) + 1 := by gcongr
  have hF_lim : ∀ᵐ ω ∂(P.restrict A), Tendsto (fun k ↦ F k ω) atTop (𝓝 (E b ω - E a ω)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hM_cont] with ω hω
    have hH_cont : Continuous (fun u ↦ H u ω) :=
      ((hω.comp (continuous_const.max continuous_id)).sub continuous_const).abs
    have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    obtain ⟨B_ω, hB_ω⟩ := isCompact_univ.exists_bound_of_continuousOn hH_cont.continuousOn
    obtain ⟨K, hK⟩ := exists_nat_gt B_ω
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    have hlt : ∀ u ∈ Set.Icc a b, H u ω < (k : ℝ) + 1 := fun u _ ↦ by
      have h1 : H u ω ≤ B_ω := by
        have := hB_ω u (Set.mem_univ u)
        rwa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at this
      have hk_le : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hτ := dyadicHittingTime_eq_right_of_lt a b hab H ((k : ℝ) + 1) hlt
    simp only [F, hτ, X, max_eq_right hab, E]
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  exact tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ ↦ C_dom) hF_meas
    (integrable_const C_dom) hF_bdd hF_lim) (by simp [hF_zero])

end LevyExponential

end PaperLib.ProbabilityTheory
