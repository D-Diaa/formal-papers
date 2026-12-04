module

public import Mathlib.Probability.Martingale.Basic
public import PaperLib.Probability.Martingale.Concentration

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Pinelis–Azuma Concentration Inequality for Hilbert-Space Martingales

This module develops Pinelis's (1994) exponential supermartingale and dimension-free concentration
inequalities for discrete-time martingales with bounded increments in a real Hilbert space `H`:

1. **Exponential cosh supermartingale (`MeasureTheory.hilbertCoshProcess`)**: for a discrete-time
   martingale `M : ℕ → Ω → H` with respect to `(ℱ, μ)` on a finite measure space whose increments
   satisfy `‖M (k + 1) ω - M k ω‖ ≤ c k` almost surely with `c k ≥ 0`, the process
   `hilbertCoshProcess M c lam n ω =
   Real.cosh (lam * ‖M n ω - M 0 ω‖) * Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range n, c k ^ 2))`
   is a nonnegative supermartingale for every `lam : ℝ`
   (`MeasureTheory.Martingale.supermartingale_hilbertCoshProcess`).
2. **Hyperbolic cosine MGF and maximal tail bounds**: freezing `M` at horizon `N` yields the
   finite-horizon hyperbolic cosine MGF bound `MeasureTheory.Martingale.integral_cosh_norm_sub_le`
   and, via Ville's maximal supermartingale inequality, the dimension-free Pinelis–Azuma bounds
   `MeasureTheory.Martingale.measureReal_partialSups_norm_sub_ge_le`,
   `MeasureTheory.Martingale.measureReal_norm_sub_ge_le`, and the infinite-horizon anytime-valid
   bound `MeasureTheory.Martingale.measureReal_exists_norm_sub_ge_le`.
3. **Degenerate base case**: vanishing crossing probability when the terminal state agrees almost
   surely with the initial state
   (`MeasureTheory.Martingale.measureReal_partialSups_norm_sub_ge_eq_zero_of_ae_eq`).

## Main declarations

* `MeasureTheory.hilbertCoshProcess`, `MeasureTheory.hilbertCoshProcess_def`,
  `MeasureTheory.hilbertCoshProcess_zero`, `MeasureTheory.hilbertCoshProcess_nonneg`,
  `MeasureTheory.hilbertCoshProcess_succ`: Pinelis's hyperbolic cosine process and API.
* `MeasureTheory.Martingale.supermartingale_hilbertCoshProcess`: supermartingale property for
  `MeasureTheory.hilbertCoshProcess`.
* `MeasureTheory.Martingale.integral_cosh_norm_sub_le`: finite-horizon hyperbolic cosine moment
  generating function bound.
* `MeasureTheory.Martingale.measureReal_partialSups_norm_sub_ge_le`,
  `MeasureTheory.Martingale.measureReal_norm_sub_ge_le`,
  `MeasureTheory.Martingale.measureReal_exists_norm_sub_ge_le`: finite-horizon maximal, terminal,
  and infinite-horizon Pinelis–Azuma exponential tail bounds.
* `MeasureTheory.Martingale.measureReal_partialSups_norm_sub_ge_eq_zero_of_ae_eq`: degenerate
  terminal-equality base case.
-/

public section

noncomputable section

open Filter Finset Real Set
open scoped ENNReal Nat NNReal InnerProductSpace MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### 1. Pointwise Hilbert-space hyperbolic cosine inequality -/

section PointwiseCosh

private lemma even_pow_avg_eq_zero_or_pow_sq (z : ℝ) :
    ∀ k : ℕ, (z ^ k + (-z) ^ k) / 2 = if Even k then (z ^ 2) ^ (k / 2) else 0 := by
  intro k
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hev : Even (2 * m) := even_two_mul m
    have hneg : (-z) ^ (2 * m) = z ^ (2 * m) := by rw [pow_mul, neg_sq, ← pow_mul]
    simp only [hev, ↓reduceIte, hneg, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    rw [← pow_mul]
    ring
  · have hodd : ¬ Even (2 * m + 1) := by simp
    have hneg : (-z) ^ (2 * m + 1) = -(z ^ (2 * m + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
      ring
    simp [hodd, hneg]

private lemma cosh_eq_tsum_even_pow_sq (z : ℝ) :
    Real.cosh z =
      ∑' k : ℕ, (if Even k then (z ^ 2) ^ (k / 2) else 0) / (k ! : ℝ) := by
  rw [Real.cosh_eq, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
    ← (Real.summable_pow_div_factorial z).tsum_add
      (Real.summable_pow_div_factorial (-z)), ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rw [← add_div, div_div, mul_comm (k ! : ℝ) 2, ← div_div, even_pow_avg_eq_zero_or_pow_sq]

private lemma summable_even_pow_sq_div_factorial (z : ℝ) :
    Summable (fun k : ℕ ↦ (if Even k then (z ^ 2) ^ (k / 2) else 0) / (k ! : ℝ)) := by
  have h := ((Real.summable_pow_div_factorial z).add
    (Real.summable_pow_div_factorial (-z))).div_const 2
  refine h.congr fun k ↦ ?_
  rw [← add_div, div_div, mul_comm (k ! : ℝ) 2, ← div_div, even_pow_avg_eq_zero_or_pow_sq]

private lemma two_pow_mul_factorial_le_two_mul_factorial (m : ℕ) :
    2 ^ m * m ! ≤ (2 * m) ! := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (2 * (m + 1)) ! = (2 * m + 2) * ((2 * m + 1) * (2 * m) !) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    have h2 : 2 ^ (m + 1) * (m + 1) ! = (2 * m + 2) * (2 ^ m * m !) := by
      rw [pow_succ, Nat.factorial_succ]
      ring
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ (le_mul_of_one_le_of_le (by omega) ih)

private lemma cosh_le_exp_sq_div_two (z : ℝ) : Real.cosh z ≤ Real.exp (z ^ 2 / 2) := by
  let f : ℕ → ℝ := fun k ↦ (z ^ k + (-z) ^ k) / 2 / (k ! : ℝ)
  have hf_has : HasSum f (Real.cosh z) := by
    have h1 : HasSum (fun k : ℕ ↦ z ^ k / (k ! : ℝ)) (Real.exp z) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z
    have h2 : HasSum (fun k : ℕ ↦ (-z) ^ k / (k ! : ℝ)) (Real.exp (-z)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-z)
    have h3 := (h1.add h2).div_const 2
    rw [← Real.cosh_eq] at h3
    refine h3.congr_fun fun k ↦ ?_
    dsimp [f]
    ring
  have hf_even : ∀ m : ℕ, f (2 * m) = (z ^ 2) ^ m / ((2 * m) ! : ℝ) := by
    intro m
    dsimp [f]
    have hneg : (-z) ^ (2 * m) = z ^ (2 * m) := by rw [pow_mul, neg_sq, ← pow_mul]
    rw [hneg, pow_mul]
    ring
  have hf_odd : ∀ m : ℕ, f (2 * m + 1) = 0 := by
    intro m
    dsimp [f]
    have hneg : (-z) ^ (2 * m + 1) = -(z ^ (2 * m + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
      ring
    rw [hneg]
    ring
  have h_even_summ : Summable fun m : ℕ ↦ f (2 * m) := by
    have h1 : Summable fun m : ℕ ↦ z ^ (2 * m) / ((2 * m) ! : ℝ) :=
      (Real.summable_pow_div_factorial z).comp_injective (fun a b h ↦ by omega)
    refine h1.congr fun m ↦ ?_
    rw [hf_even, pow_mul]
  have h_cosh_eq : Real.cosh z = ∑' m : ℕ, f (2 * m) := by
    have h_odd_has : HasSum (fun m : ℕ ↦ f (2 * m + 1)) 0 := by simp [hf_odd]
    have h_all := h_even_summ.hasSum.even_add_odd h_odd_has
    rw [add_zero] at h_all
    exact hf_has.unique h_all
  have hexp_tsum : Real.exp (z ^ 2 / 2) = ∑' m : ℕ, (z ^ 2 / 2) ^ m / (m ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [h_cosh_eq, hexp_tsum]
  refine h_even_summ.tsum_le_tsum (fun m ↦ ?_) (Real.summable_pow_div_factorial (z ^ 2 / 2))
  rw [hf_even, div_pow, div_div]
  have h_nat : (2 : ℝ) ^ m * (m ! : ℝ) ≤ ((2 * m) ! : ℝ) := by
    exact_mod_cast two_pow_mul_factorial_le_two_mul_factorial m
  have h_pos1 : (0 : ℝ) < ((2 * m) ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * m))
  have h_pos2 : (0 : ℝ) < (2 : ℝ) ^ m * (m ! : ℝ) :=
    mul_pos (pow_pos two_pos m) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  rw [div_le_div_iff₀ h_pos1 h_pos2]
  exact mul_le_mul_of_nonneg_left h_nat (pow_nonneg (sq_nonneg z) m)

private lemma cosh_le_convex_comb_of_sq_le {u a₁ a₂ θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ : θ₁ + θ₂ = 1)
    (hsq : u ^ 2 ≤ θ₁ * a₁ ^ 2 + θ₂ * a₂ ^ 2) (lam : ℝ) :
    Real.cosh (lam * u) ≤ θ₁ * Real.cosh (lam * a₁) + θ₂ * Real.cosh (lam * a₂) := by
  rw [cosh_eq_tsum_even_pow_sq (lam * u), cosh_eq_tsum_even_pow_sq (lam * a₁),
    cosh_eq_tsum_even_pow_sq (lam * a₂), ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_even_pow_sq_div_factorial (lam * a₁)).mul_left θ₁).tsum_add
      ((summable_even_pow_sq_div_factorial (lam * a₂)).mul_left θ₂)]
  refine (summable_even_pow_sq_div_factorial (lam * u)).tsum_le_tsum (fun k ↦ ?_)
    (((summable_even_pow_sq_div_factorial (lam * a₁)).mul_left θ₁).add
      ((summable_even_pow_sq_div_factorial (lam * a₂)).mul_left θ₂))
  split_ifs with hk
  · set m := k / 2
    have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h_lam_sq : 0 ≤ lam ^ 2 := sq_nonneg lam
    have h_base : (lam * u) ^ 2 ≤ θ₁ * (lam * a₁) ^ 2 + θ₂ * (lam * a₂) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq h_lam_sq
      linarith [show (lam * u) ^ 2 = lam ^ 2 * u ^ 2 by ring,
        show θ₁ * (lam * a₁) ^ 2 + θ₂ * (lam * a₂) ^ 2 =
          lam ^ 2 * (θ₁ * a₁ ^ 2 + θ₂ * a₂ ^ 2) by ring]
    have h_pow_mono : ((lam * u) ^ 2) ^ m ≤ (θ₁ * (lam * a₁) ^ 2 + θ₂ * (lam * a₂) ^ 2) ^ m :=
      pow_le_pow_left₀ (sq_nonneg _) h_base m
    have h_pow_conv : (θ₁ * (lam * a₁) ^ 2 + θ₂ * (lam * a₂) ^ 2) ^ m ≤
        θ₁ * ((lam * a₁) ^ 2) ^ m + θ₂ * ((lam * a₂) ^ 2) ^ m :=
      (convexOn_pow m).2 (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (sq_nonneg _))
        hθ₁ hθ₂ hθ
    have h_num : ((lam * u) ^ 2) ^ m ≤
        θ₁ * ((lam * a₁) ^ 2) ^ m + θ₂ * ((lam * a₂) ^ 2) ^ m := h_pow_mono.trans h_pow_conv
    have h_div := div_le_div_of_nonneg_right h_num hfac_pos.le
    linarith [show (θ₁ * ((lam * a₁) ^ 2) ^ m + θ₂ * ((lam * a₂) ^ 2) ^ m) / (k ! : ℝ) =
      θ₁ * (((lam * a₁) ^ 2) ^ m / (k ! : ℝ)) + θ₂ * (((lam * a₂) ^ 2) ^ m / (k ! : ℝ)) by ring]
  · simp

private def coshLinearCoeff {H : Type*} [NormedAddCommGroup H] (lam d : ℝ) (x : H) : ℝ :=
  if ‖x‖ = 0 ∨ d = 0 then 0
  else (Real.sinh (lam * ‖x‖) / ‖x‖) * (Real.sinh (lam * d) / d)

private lemma cosh_mul_norm_add_le_cosh_mul_cosh {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y : H} {lam d : ℝ} (hy : ‖y‖ ≤ d) :
    Real.cosh (lam * ‖x + y‖) ≤
      Real.cosh (lam * ‖x‖) * Real.cosh (lam * d) +
        coshLinearCoeff lam d x * inner ℝ x y := by
  have hd_nonneg : 0 ≤ d := (norm_nonneg y).trans hy
  by_cases hx0 : ‖x‖ = 0
  · have hx_eq : x = 0 := norm_eq_zero.mp hx0
    simp only [coshLinearCoeff, true_or, ↓reduceIte, hx_eq, zero_add, norm_zero, mul_zero,
      Real.cosh_zero, one_mul, inner_zero_left, add_zero]
    rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg y),
      abs_of_nonneg hd_nonneg]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg lam)
  · by_cases hd0 : d = 0
    · have hy0 : y = 0 := norm_le_zero_iff.mp (hd0 ▸ hy)
      simp [coshLinearCoeff, hd0, hy0]
    · have hr_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
      have hrd_pos : 0 < ‖x‖ * d := mul_pos hr_pos hd_pos
      set r := ‖x‖
      set c := ‖y‖
      set b := inner ℝ x y
      have hb_abs : |b| ≤ r * d :=
        (abs_real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy hr_pos.le)
      have hb_lo : -(r * d) ≤ b := (abs_le.mp hb_abs).1
      have hb_hi : b ≤ r * d := (abs_le.mp hb_abs).2
      set θ₁ : ℝ := (1 + b / (r * d)) / 2
      set θ₂ : ℝ := (1 - b / (r * d)) / 2
      have hθ₁ : 0 ≤ θ₁ := by
        have : -1 ≤ b / (r * d) := by rw [le_div_iff₀ hrd_pos]; linarith
        dsimp [θ₁]; linarith
      have hθ₂ : 0 ≤ θ₂ := by
        have : b / (r * d) ≤ 1 := by rw [div_le_iff₀ hrd_pos]; linarith
        dsimp [θ₂]; linarith
      have hθ : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂]; ring
      have hsq : ‖x + y‖ ^ 2 ≤ θ₁ * (r + d) ^ 2 + θ₂ * (r - d) ^ 2 := by
        have h_exp : ‖x + y‖ ^ 2 = r ^ 2 + 2 * b + c ^ 2 := norm_add_sq_real x y
        have h_rhs : θ₁ * (r + d) ^ 2 + θ₂ * (r - d) ^ 2 = r ^ 2 + d ^ 2 + 2 * b := by
          dsimp [θ₁, θ₂]
          field_simp
          ring
        have hc_sq : c ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg y), abs_of_nonneg hd_nonneg]; exact hy)
        linarith
      have h_main := cosh_le_convex_comb_of_sq_le hθ₁ hθ₂ hθ hsq lam
      have h_trig : θ₁ * Real.cosh (lam * (r + d)) + θ₂ * Real.cosh (lam * (r - d)) =
          Real.cosh (lam * r) * Real.cosh (lam * d) +
            ((Real.sinh (lam * r) / r) * (Real.sinh (lam * d) / d)) * b := by
        have h_add : Real.cosh (lam * (r + d)) =
            Real.cosh (lam * r) * Real.cosh (lam * d) +
              Real.sinh (lam * r) * Real.sinh (lam * d) := by
          rw [mul_add, Real.cosh_add]
        have h_sub : Real.cosh (lam * (r - d)) =
            Real.cosh (lam * r) * Real.cosh (lam * d) -
              Real.sinh (lam * r) * Real.sinh (lam * d) := by
          rw [mul_sub, Real.cosh_sub]
        rw [h_add, h_sub]
        dsimp [θ₁, θ₂]
        field_simp [hr_pos.ne', hd_pos.ne']
        ring
      have h_coeff : coshLinearCoeff lam d x =
          (Real.sinh (lam * r) / r) * (Real.sinh (lam * d) / d) := by
        simp [coshLinearCoeff, hx0, hd0, r]
      rw [h_coeff]
      exact h_main.trans_eq h_trig

private lemma cosh_mul_norm_add_le_cosh_mul_exp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y : H} {lam d : ℝ} (hy : ‖y‖ ≤ d) :
    Real.cosh (lam * ‖x + y‖) ≤
      Real.cosh (lam * ‖x‖) * Real.exp (lam ^ 2 * d ^ 2 / 2) +
        coshLinearCoeff lam d x * inner ℝ x y := by
  refine (cosh_mul_norm_add_le_cosh_mul_cosh hy).trans ?_
  have h1 : Real.cosh (lam * d) ≤ Real.exp (lam ^ 2 * d ^ 2 / 2) := by
    refine (cosh_le_exp_sq_div_two (lam * d)).trans_eq ?_
    congr 1; ring
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.cosh_pos (lam * ‖x‖)).le
  linarith

private lemma abs_sinh_le_cosh (z : ℝ) : |Real.sinh z| ≤ Real.cosh z := by
  rw [Real.sinh_eq, Real.cosh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have h1 := abs_sub (Real.exp z) (Real.exp (-z))
  rw [abs_of_pos (Real.exp_pos z), abs_of_pos (Real.exp_pos (-z))] at h1
  exact h1

private lemma norm_coshLinearCoeff_smul_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {lam d B : ℝ} (hB : 0 ≤ B) {x : H} (hx : ‖x‖ ≤ B) :
    ‖coshLinearCoeff lam d x • x‖ ≤
      Real.cosh (|lam| * B) * (if d = 0 then 0 else |Real.sinh (lam * d) / d|) := by
  by_cases hx0 : ‖x‖ = 0
  · simp only [coshLinearCoeff, hx0, true_or, ↓reduceIte, zero_smul, norm_zero]
    split_ifs <;> positivity
  · by_cases hd0 : d = 0
    · simp [coshLinearCoeff, hd0]
    · have hr_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      simp only [coshLinearCoeff, hx0, hd0, or_self, ↓reduceIte, norm_smul, Real.norm_eq_abs]
      have h_cancel :
          |(Real.sinh (lam * ‖x‖) / ‖x‖) * (Real.sinh (lam * d) / d)| * ‖x‖ =
            |Real.sinh (lam * ‖x‖)| * |Real.sinh (lam * d) / d| := by
        rw [abs_mul, abs_div, abs_of_pos hr_pos]
        field_simp [hr_pos.ne']
      rw [h_cancel]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (abs_sinh_le_cosh (lam * ‖x‖)).trans ?_
      rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg (norm_nonneg x),
        abs_of_nonneg (mul_nonneg (abs_nonneg lam) hB)]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg lam)

private lemma continuous_coshLinearCoeff_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (lam d : ℝ) :
    Continuous (fun x : H ↦ coshLinearCoeff lam d x • x) := by
  by_cases hd0 : d = 0
  · convert continuous_const (y := (0 : H)) using 1
    ext x
    simp [coshLinearCoeff, hd0]
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    have h0 : coshLinearCoeff lam d (0 : H) • (0 : H) = 0 := by simp
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ x : H,
        ‖coshLinearCoeff lam d x • x‖ = |Real.sinh (lam * ‖x‖)| * |Real.sinh (lam * d) / d| := by
      intro x
      by_cases hx : ‖x‖ = 0
      · simp [coshLinearCoeff, hx]
      · have hr_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
        simp only [coshLinearCoeff, hx, hd0, or_self, ↓reduceIte, norm_smul, Real.norm_eq_abs,
          abs_mul, abs_div, abs_of_pos hr_pos]
        field_simp [hr_pos.ne']
    simp_rw [hbound]
    have ht : Tendsto (fun x : H ↦ |Real.sinh (lam * ‖x‖)| * |Real.sinh (lam * d) / d|)
        (𝓝 (0 : H)) (𝓝 (|Real.sinh (lam * ‖(0 : H)‖)| * |Real.sinh (lam * d) / d|)) :=
      ((Real.continuous_sinh.comp (continuous_const.mul continuous_norm)).abs.mul
        continuous_const).continuousAt
    simpa using ht
  · have hopen : IsOpen {x : H | x ≠ 0} := isOpen_ne
    have hmem : {x : H | x ≠ 0} ∈ 𝓝 x₀ := hopen.mem_nhds hx₀
    have hcont : ContinuousOn
        (fun x : H ↦ ((Real.sinh (lam * ‖x‖) / ‖x‖) * (Real.sinh (lam * d) / d)) • x)
        {x : H | x ≠ 0} := by
      refine ContinuousOn.smul ?_ continuousOn_id
      refine ContinuousOn.mul ?_ continuousOn_const
      refine ContinuousOn.div (Real.continuous_sinh.comp
        (continuous_const.mul continuous_norm)).continuousOn continuous_norm.continuousOn ?_
      intro x hx
      exact norm_ne_zero_iff.mpr hx
    have heq : Set.EqOn (fun x : H ↦ coshLinearCoeff lam d x • x)
        (fun x : H ↦ ((Real.sinh (lam * ‖x‖) / ‖x‖) * (Real.sinh (lam * d) / d)) • x)
        {x : H | x ≠ 0} := by
      intro x hx
      have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      simp [coshLinearCoeff, hnx, hd0]
    exact ((hcont.congr heq).continuousAt hmem)

end PointwiseCosh

/-! ### 2. Pinelis hyperbolic cosine exponential supermartingale -/

section ExponentialSupermartingale

/-- Pinelis's hyperbolic cosine exponential process associated with a discrete-time process `M`,
increment bounds `c`, and tilt `lam : ℝ`:
`hilbertCoshProcess M c lam n ω = Real.cosh (lam * ‖M n ω - M 0 ω‖) *
Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range n, c k ^ 2))`. -/
def hilbertCoshProcess {Ω H : Type*} [NormedAddCommGroup H]
    (M : ℕ → Ω → H) (c : ℕ → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.cosh (lam * ‖M n ω - M 0 ω‖) *
    Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range n, c k ^ 2))

/-- Definitional equation for `MeasureTheory.hilbertCoshProcess`. -/
theorem hilbertCoshProcess_def {Ω H : Type*} [NormedAddCommGroup H]
    (M : ℕ → Ω → H) (c : ℕ → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    hilbertCoshProcess M c lam n ω =
      Real.cosh (lam * ‖M n ω - M 0 ω‖) *
        Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range n, c k ^ 2)) :=
  (rfl)

/-- At time `0`, `MeasureTheory.hilbertCoshProcess` evaluates identically to `1`. -/
@[simp]
theorem hilbertCoshProcess_zero {Ω H : Type*} [NormedAddCommGroup H]
    (M : ℕ → Ω → H) (c : ℕ → ℝ) (lam : ℝ) (ω : Ω) :
    hilbertCoshProcess M c lam 0 ω = 1 := by
  simp [hilbertCoshProcess_def]

/-- Pointwise nonnegativity of `MeasureTheory.hilbertCoshProcess`. -/
theorem hilbertCoshProcess_nonneg {Ω H : Type*} [NormedAddCommGroup H]
    (M : ℕ → Ω → H) (c : ℕ → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ hilbertCoshProcess M c lam n ω := by
  rw [hilbertCoshProcess_def]
  exact mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le

/-- One-step factorization of `MeasureTheory.hilbertCoshProcess` at time `n + 1`. -/
theorem hilbertCoshProcess_succ {Ω H : Type*} [NormedAddCommGroup H]
    (M : ℕ → Ω → H) (c : ℕ → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    hilbertCoshProcess M c lam (n + 1) ω =
      Real.cosh (lam * ‖M (n + 1) ω - M 0 ω‖) *
        Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range n, c k ^ 2)) *
        Real.exp (-(lam ^ 2 * c n ^ 2 / 2)) := by
  rw [hilbertCoshProcess_def, Finset.sum_range_succ, mul_assoc]
  congr 1
  rw [← Real.exp_add]
  congr 1
  ring

private lemma ae_norm_sub_zero_le {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] {M : ℕ → Ω → H} {c : ℕ → ℝ}
    (hbd : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ c k) (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖M n ω - M 0 ω‖ ≤ ∑ k ∈ Finset.range n, c k := by
  induction n with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih, hbd k] with ω h1 h2
    rw [Finset.sum_range_succ, show M (k + 1) ω - M 0 ω =
      (M k ω - M 0 ω) + (M (k + 1) ω - M k ω) by abel]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma condExp_increment_eq_zero {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (k : ℕ) :
    μ[fun ω ↦ M (k + 1) ω - M k ω | ℱ k] =ᵐ[μ] 0 := by
  change μ[M (k + 1) - M k | ℱ k] =ᵐ[μ] 0
  refine (condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)).trans ?_
  filter_upwards [hM.condExp_ae_eq (Nat.le_succ k),
    (condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k)
      (hM.integrable k)).eventuallyEq] with ω h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self]

/-- **Pinelis's exponential supermartingale (Pinelis, 1994, Theorem 3.5)**: if `M` is a
discrete-time martingale taking values in a real Hilbert space `H` on a finite measure space with
increments satisfying `‖M (k + 1) ω - M k ω‖ ≤ c k` almost surely (`0 ≤ c k`), then
`MeasureTheory.hilbertCoshProcess M c lam` is a supermartingale for every `lam : ℝ`. -/
theorem Martingale.supermartingale_hilbertCoshProcess
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : ℕ → Ω → H} {c : ℕ → ℝ} (hM : Martingale M ℱ μ) (hc : ∀ k, 0 ≤ c k)
    (hbd : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ c k) (lam : ℝ) :
    Supermartingale (hilbertCoshProcess M c lam) ℱ μ := by
  have hX_meas : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ M n ω - M 0 ω) := fun n ↦
    (hM.stronglyMeasurable n).sub ((hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le n)))
  have hadp : StronglyAdapted ℱ (hilbertCoshProcess M c lam) := fun n ↦ by
    have h_cont : Continuous (fun x : H ↦
        Real.cosh (lam * ‖x‖) * Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range n, c k ^ 2))) :=
      (Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).mul continuous_const
    exact h_cont.comp_stronglyMeasurable (hX_meas n)
  have hint : ∀ n, Integrable (hilbertCoshProcess M c lam n) μ := fun n ↦ by
    let B : ℝ := ∑ k ∈ Finset.range n, c k
    have hB : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ hc k
    let α : ℝ := Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range n, c k ^ 2))
    refine Integrable.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable
      (Real.cosh (|lam| * B) * α) ?_
    filter_upwards [ae_norm_sub_zero_le hbd n] with ω hω
    rw [Real.norm_of_nonneg (hilbertCoshProcess_nonneg M c lam n ω), hilbertCoshProcess_def]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (abs_nonneg lam) hB)]
    exact mul_le_mul_of_nonneg_left hω (abs_nonneg lam)
  refine supermartingale_of_setIntegral_succ_le hadp hint fun k s hs ↦ ?_
  let B : ℝ := ∑ j ∈ Finset.range k, c j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hc j
  let X : Ω → H := fun ω ↦ M k ω - M 0 ω
  let Δ : Ω → H := fun ω ↦ M (k + 1) ω - M k ω
  let W : Ω → H := fun ω ↦ coshLinearCoeff lam (c k) (X ω) • X ω
  have hW_meas : StronglyMeasurable[ℱ k] W :=
    (continuous_coshLinearCoeff_smul lam (c k)).comp_stronglyMeasurable (hX_meas k)
  let E : Set Ω := {ω | ‖X ω‖ ≤ B}
  have hE_meas : MeasurableSet[ℱ k] E :=
    measurableSet_le (hX_meas k).norm.measurable measurable_const
  let W' : Ω → H := E.indicator W
  have hW'_meas : StronglyMeasurable[ℱ k] W' := hW_meas.indicator hE_meas
  let CW : ℝ := Real.cosh (|lam| * B) * (if c k = 0 then 0 else |Real.sinh (lam * c k) / c k|)
  have hCW : 0 ≤ CW := by dsimp [CW]; split_ifs <;> positivity
  have hW'_bound : ∀ ω, ‖W' ω‖ ≤ CW := fun ω ↦ by
    dsimp only [W']
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact norm_coshLinearCoeff_smul_le hB hω
    · rw [Set.indicator_of_notMem hω, norm_zero]
      exact hCW
  have hW'_ae : W' =ᵐ[μ] W := by
    filter_upwards [ae_norm_sub_zero_le hbd k] with ω hω
    exact Set.indicator_of_mem hω W
  have hΔ_int : Integrable Δ μ := (hM.integrable (k + 1)).sub (hM.integrable k)
  have h_inner_W'_meas : AEStronglyMeasurable (fun ω ↦ inner ℝ (W' ω) (Δ ω)) μ :=
    continuous_inner.comp_aestronglyMeasurable
      (((hW'_meas.mono (ℱ.le k)).aestronglyMeasurable).prodMk hΔ_int.aestronglyMeasurable)
  have h_inner_W'_int : Integrable (fun ω ↦ inner ℝ (W' ω) (Δ ω)) μ := by
    refine (hΔ_int.norm.const_mul CW).mono' h_inner_W'_meas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (W' ω) (Δ ω)).trans
      (mul_le_mul_of_nonneg_right (hW'_bound ω) (norm_nonneg _))
  have h_inner_W_int : Integrable (fun ω ↦ inner ℝ (W ω) (Δ ω)) μ := by
    refine h_inner_W'_int.congr ?_
    filter_upwards [hW'_ae] with ω hω
    rw [hω]
  have h_cond_zero : μ[fun ω ↦ inner ℝ (W' ω) (Δ ω) | ℱ k] =ᵐ[μ] 0 := by
    have hpull : μ[fun ω ↦ inner ℝ (W' ω) (Δ ω) | ℱ k] =ᵐ[μ]
        fun ω ↦ inner ℝ (W' ω) (μ[Δ | ℱ k] ω) :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hW'_meas h_inner_W'_int hΔ_int
    filter_upwards [hpull, condExp_increment_eq_zero hM k] with ω hp hz
    simp only [Pi.zero_apply] at hz ⊢
    rw [hp, hz, inner_zero_right]
  have h_set_zero : ∫ ω in s, inner ℝ (W ω) (Δ ω) ∂μ = 0 := by
    have h_eq_W' : ∫ ω in s, inner ℝ (W ω) (Δ ω) ∂μ = ∫ ω in s, inner ℝ (W' ω) (Δ ω) ∂μ := by
      refine setIntegral_congr_ae (ℱ.le k s hs) ?_
      filter_upwards [hW'_ae] with ω hω _
      rw [hω]
    rw [h_eq_W', ← setIntegral_condExp (ℱ.le k) h_inner_W'_int hs]
    exact setIntegral_eq_zero_of_ae_eq_zero (h_cond_zero.mono fun _ h _ ↦ h)
  let α : ℝ := Real.exp (-(lam ^ 2 / 2 * ∑ j ∈ Finset.range (k + 1), c j ^ 2))
  have hα_nonneg : 0 ≤ α := (Real.exp_pos _).le
  have hα_eq : Real.exp (lam ^ 2 * c k ^ 2 / 2) * α =
      Real.exp (-(lam ^ 2 / 2 * ∑ j ∈ Finset.range k, c j ^ 2)) := by
    dsimp [α]
    rw [← Real.exp_add, Finset.sum_range_succ]
    congr 1
    ring
  have h_ae_le : ∀ᵐ ω ∂μ,
      hilbertCoshProcess M c lam (k + 1) ω ≤
        hilbertCoshProcess M c lam k ω + α * inner ℝ (W ω) (Δ ω) := by
    filter_upwards [hbd k] with ω hω
    have hpt := cosh_mul_norm_add_le_cosh_mul_exp (x := X ω) (y := Δ ω) (lam := lam) hω
    have hsum : X ω + Δ ω = M (k + 1) ω - M 0 ω := by dsimp [X, Δ]; abel
    have h_inner_eq : coshLinearCoeff lam (c k) (X ω) * inner ℝ (X ω) (Δ ω) =
        inner ℝ (W ω) (Δ ω) := by
      dsimp [W]
      rw [real_inner_smul_left]
    rw [hsum, h_inner_eq] at hpt
    have hmul := mul_le_mul_of_nonneg_right hpt hα_nonneg
    have h_lhs : hilbertCoshProcess M c lam (k + 1) ω =
        Real.cosh (lam * ‖M (k + 1) ω - M 0 ω‖) * α := rfl
    have h_rhs1 :
        Real.cosh (lam * ‖X ω‖) * Real.exp (lam ^ 2 * c k ^ 2 / 2) * α =
          hilbertCoshProcess M c lam k ω := by
      rw [mul_assoc, hα_eq, hilbertCoshProcess_def]
    linarith
  have h_mono := setIntegral_mono_ae_restrict (s := s) (hint (k + 1)).integrableOn
    ((hint k).add (h_inner_W_int.const_mul α)).integrableOn (ae_restrict_of_ae h_ae_le)
  have h_rhs_eq :
      ∫ ω in s, (hilbertCoshProcess M c lam k ω + α * inner ℝ (W ω) (Δ ω)) ∂μ =
        ∫ ω in s, hilbertCoshProcess M c lam k ω ∂μ := by
    rw [integral_add (hint k).integrableOn (h_inner_W_int.const_mul α).integrableOn,
      integral_const_mul, h_set_zero, mul_zero, add_zero]
  exact h_mono.trans_eq h_rhs_eq

end ExponentialSupermartingale

/-! ### 3. Finite-horizon and infinite-horizon Pinelis–Azuma inequalities -/

section ConcentrationInequalities

private lemma martingale_freeze {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (N : ℕ) :
    Martingale (fun n ↦ M (min n N)) ℱ μ := by
  have hadp : StronglyAdapted ℱ (fun n ↦ M (min n N)) := fun n ↦
    (hM.stronglyMeasurable (min n N)).mono (ℱ.mono (min_le_left n N))
  refine ⟨hadp, fun i j hij ↦ ?_⟩
  by_cases hi : i ≤ N
  · have hmin_i : min i N = i := min_eq_left hi
    have hle : min i N ≤ min j N := min_le_min hij le_rfl
    simpa only [hmin_i] using hM.condExp_ae_eq hle
  · have hNi : N ≤ i := le_of_not_ge hi
    have hNj : N ≤ j := hNi.trans hij
    simp only [min_eq_right hNi, min_eq_right hNj]
    exact (condExp_of_stronglyMeasurable (ℱ.le i)
      ((hM.stronglyMeasurable N).mono (ℱ.mono hNi)) (hM.integrable N)).eventuallyEq

/-- **Finite-horizon hyperbolic cosine MGF bound for Hilbert-space martingales**: if `M` is a
discrete-time martingale taking values in a real Hilbert space `H` on a probability space with
increments satisfying `‖M (k + 1) ω - M k ω‖ ≤ c k` almost surely (`0 ≤ c k`) for all `k < N`,
then for every `lam : ℝ`, `∫ ω, Real.cosh (lam * ‖M N ω - M 0 ω‖) ∂μ ≤
Real.exp ((lam ^ 2 / 2) * ∑ k ∈ Finset.range N, c k ^ 2)`. -/
theorem Martingale.integral_cosh_norm_sub_le
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : ℕ → Ω → H} {c : ℕ → ℝ} (hM : Martingale M ℱ μ) {N : ℕ}
    (hc : ∀ k < N, 0 ≤ c k)
    (hbd : ∀ k < N, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ c k) (lam : ℝ) :
    ∫ ω, Real.cosh (lam * ‖M N ω - M 0 ω‖) ∂μ ≤
      Real.exp ((lam ^ 2 / 2) * ∑ k ∈ Finset.range N, c k ^ 2) := by
  let M' : ℕ → Ω → H := fun n ↦ M (min n N)
  let c' : ℕ → ℝ := fun k ↦ if k < N then c k else 0
  have hM' : Martingale M' ℱ μ := martingale_freeze hM N
  have hc' : ∀ k, 0 ≤ c' k := fun k ↦ by
    dsimp [c']
    split_ifs with hk
    · exact hc k hk
    · exact le_rfl
  have hbd' : ∀ k, ∀ᵐ ω ∂μ, ‖M' (k + 1) ω - M' k ω‖ ≤ c' k := fun k ↦ by
    dsimp [M', c']
    split_ifs with hk
    · simpa only [min_eq_left hk.le, min_eq_left (Nat.succ_le_of_lt hk)] using hbd k hk
    · have hNk : N ≤ k := le_of_not_gt hk
      simp only [min_eq_right (hNk.trans (Nat.le_succ k)), min_eq_right hNk, sub_self, norm_zero,
        le_refl, eventually_true]
  have hZ := hM'.supermartingale_hilbertCoshProcess hc' hbd' lam
  have hset := hZ.setIntegral_le (Nat.zero_le N) (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ, hilbertCoshProcess_zero, integral_const, probReal_univ,
    smul_eq_mul, mul_one] at hset
  have hsum_c : ∑ k ∈ Finset.range N, c' k ^ 2 = ∑ k ∈ Finset.range N, c k ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [c', Finset.mem_range.mp hk]
  have h_lhs : ∫ ω, hilbertCoshProcess M' c' lam N ω ∂μ =
      (∫ ω, Real.cosh (lam * ‖M N ω - M 0 ω‖) ∂μ) *
        Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range N, c k ^ 2)) := by
    have hpt : ∀ ω, hilbertCoshProcess M' c' lam N ω =
        Real.cosh (lam * ‖M N ω - M 0 ω‖) *
          Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range N, c k ^ 2)) := fun ω ↦ by
      rw [hilbertCoshProcess_def, hsum_c]
      simp [M']
    simp_rw [hpt, integral_mul_const]
  rw [h_lhs] at hset
  have hexp_pos : 0 < Real.exp ((lam ^ 2 / 2) * ∑ k ∈ Finset.range N, c k ^ 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hset hexp_pos.le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

/-- **Finite-horizon maximal Pinelis–Azuma exponential tail inequality (Pinelis, 1994)**:
for a discrete-time martingale `M` in a real Hilbert space `H` on a probability space satisfying
`‖M (k + 1) ω - M k ω‖ ≤ c k` almost surely (`0 ≤ c k`) for all `k < N`, if
`0 < ∑ k ∈ Finset.range N, c k ^ 2` and `0 ≤ r`, then
`μ.real {ω | r ≤ partialSups (fun i ω ↦ ‖M i ω - M 0 ω‖) N ω} ≤
  2 * Real.exp (-r ^ 2 / (2 * ∑ k ∈ Finset.range N, c k ^ 2))`. -/
theorem Martingale.measureReal_partialSups_norm_sub_ge_le
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : ℕ → Ω → H} {c : ℕ → ℝ} (hM : Martingale M ℱ μ) {N : ℕ}
    (hc : ∀ k < N, 0 ≤ c k)
    (hbd : ∀ k < N, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ c k)
    {r : ℝ} (hV : 0 < ∑ k ∈ Finset.range N, c k ^ 2) (hr : 0 ≤ r) :
    μ.real {ω | r ≤ partialSups (fun i ω ↦ ‖M i ω - M 0 ω‖) N ω} ≤
      2 * Real.exp (-r ^ 2 / (2 * ∑ k ∈ Finset.range N, c k ^ 2)) := by
  set V : ℝ := ∑ k ∈ Finset.range N, c k ^ 2
  set lam : ℝ := r / V
  have hlam : 0 ≤ lam := div_nonneg hr hV.le
  let M' : ℕ → Ω → H := fun n ↦ M (min n N)
  let c' : ℕ → ℝ := fun k ↦ if k < N then c k else 0
  have hM' : Martingale M' ℱ μ := martingale_freeze hM N
  have hc' : ∀ k, 0 ≤ c' k := fun k ↦ by
    dsimp [c']
    split_ifs with hk
    · exact hc k hk
    · exact le_rfl
  have hbd' : ∀ k, ∀ᵐ ω ∂μ, ‖M' (k + 1) ω - M' k ω‖ ≤ c' k := fun k ↦ by
    dsimp [M', c']
    split_ifs with hk
    · simpa only [min_eq_left hk.le, min_eq_left (Nat.succ_le_of_lt hk)] using hbd k hk
    · have hNk : N ≤ k := le_of_not_gt hk
      simp only [min_eq_right (hNk.trans (Nat.le_succ k)), min_eq_right hNk, sub_self, norm_zero,
        le_refl, eventually_true]
  have hZ := hM'.supermartingale_hilbertCoshProcess hc' hbd' lam
  set l : ℝ := Real.exp (r ^ 2 / (2 * V)) / 2
  have hl : 0 < l := by positivity
  have hsub :
      {ω | r ≤ partialSups (fun i ω ↦ ‖M i ω - M 0 ω‖) N ω} ⊆
        {ω | l ≤ partialSups (hilbertCoshProcess M' c' lam) N ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Pi.partialSups_apply] at hω ⊢
    have hex : ∃ i ≤ N, r ≤ ‖M i ω - M 0 ω‖ := by
      by_contra! hlt
      have hsup : partialSups (fun i ↦ ‖M i ω - M 0 ω‖) N < r := by
        rw [partialSups_apply, Finset.sup'_lt_iff]
        intro i hi
        exact hlt i (Finset.mem_Iic.mp hi)
      exact not_lt_of_ge hω hsup
    obtain ⟨i, hiN, hir⟩ := hex
    have hV_ge : ∑ k ∈ Finset.range i, c' k ^ 2 ≤ V := by
      calc ∑ k ∈ Finset.range i, c' k ^ 2
          ≤ ∑ k ∈ Finset.range N, c' k ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hiN)
              fun _ _ _ ↦ sq_nonneg _
        _ = V := Finset.sum_congr rfl fun k hk ↦ by simp [c', Finset.mem_range.mp hk]
    have hexp_le : Real.exp (-(lam ^ 2 / 2 * V)) ≤
        Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range i, c' k ^ 2)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hV_ge (by positivity)
    have hcosh_le : Real.exp (lam * r) ≤ 2 * Real.cosh (lam * ‖M' i ω - M' 0 ω‖) := by
      have hM'i : M' i ω = M i ω := by simp [M', min_eq_left hiN]
      have hM'0 : M' 0 ω = M 0 ω := by simp [M']
      rw [hM'i, hM'0]
      have h1 : Real.exp (lam * r) ≤ Real.exp (lam * ‖M i ω - M 0 ω‖) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hir hlam)
      have h2 : Real.exp (lam * ‖M i ω - M 0 ω‖) ≤
          2 * Real.cosh (lam * ‖M i ω - M 0 ω‖) := by
        rw [Real.cosh_eq]
        linarith [(Real.exp_pos (-(lam * ‖M i ω - M 0 ω‖))).le]
      exact h1.trans h2
    have hl_le_i : l ≤ hilbertCoshProcess M' c' lam i ω := by
      have h_exp_ident : lam * r - lam ^ 2 / 2 * V = r ^ 2 / (2 * V) := by
        dsimp [lam]
        field_simp [hV.ne']
        ring
      have hmul : Real.exp (lam * r) * Real.exp (-(lam ^ 2 / 2 * V)) ≤
          2 * hilbertCoshProcess M' c' lam i ω := by
        rw [hilbertCoshProcess_def]
        calc Real.exp (lam * r) * Real.exp (-(lam ^ 2 / 2 * V))
            ≤ (2 * Real.cosh (lam * ‖M' i ω - M' 0 ω‖)) * Real.exp (-(lam ^ 2 / 2 * V)) :=
              mul_le_mul_of_nonneg_right hcosh_le (Real.exp_pos _).le
          _ ≤ (2 * Real.cosh (lam * ‖M' i ω - M' 0 ω‖)) *
                Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range i, c' k ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = 2 * (Real.cosh (lam * ‖M' i ω - M' 0 ω‖) *
                Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range i, c' k ^ 2))) := by ring
      rw [← Real.exp_add, ← sub_eq_add_neg, h_exp_ident] at hmul
      dsimp [l]
      linarith
    exact hl_le_i.trans (le_partialSups_of_le (fun j ↦ hilbertCoshProcess M' c' lam j ω) hiN)
  have hville := hZ.mul_measureReal_partialSups_ge_le
    (fun n ↦ ae_of_all _ (hilbertCoshProcess_nonneg M' c' lam n)) N l
  simp only [hilbertCoshProcess_zero, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at hville
  have hdiv : μ.real {ω | l ≤ partialSups (hilbertCoshProcess M' c' lam) N ω} ≤ 1 / l := by
    rw [le_div_iff₀ hl, mul_comm]
    exact hville
  refine (measureReal_mono hsub).trans (hdiv.trans_eq ?_)
  dsimp [l]
  rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg, neg_div']

/-- **Terminal Pinelis–Azuma exponential tail inequality (Pinelis, 1994)**: under the hypotheses
of `MeasureTheory.Martingale.measureReal_partialSups_norm_sub_ge_le`,
`μ.real {ω | r ≤ ‖M N ω - M 0 ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * ∑ k ∈ Finset.range N, c k ^ 2))`.
-/
theorem Martingale.measureReal_norm_sub_ge_le
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : ℕ → Ω → H} {c : ℕ → ℝ} (hM : Martingale M ℱ μ) {N : ℕ}
    (hc : ∀ k < N, 0 ≤ c k)
    (hbd : ∀ k < N, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ c k)
    {r : ℝ} (hV : 0 < ∑ k ∈ Finset.range N, c k ^ 2) (hr : 0 ≤ r) :
    μ.real {ω | r ≤ ‖M N ω - M 0 ω‖} ≤
      2 * Real.exp (-r ^ 2 / (2 * ∑ k ∈ Finset.range N, c k ^ 2)) := by
  have hsub : {ω | r ≤ ‖M N ω - M 0 ω‖} ⊆
      {ω | r ≤ partialSups (fun i ω ↦ ‖M i ω - M 0 ω‖) N ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Pi.partialSups_apply] at hω ⊢
    exact hω.trans (le_partialSups (fun i ↦ ‖M i ω - M 0 ω‖) N)
  exact (measureReal_mono hsub).trans
    (hM.measureReal_partialSups_norm_sub_ge_le hc hbd hV hr)

/-- **Infinite-horizon (anytime-valid) Pinelis–Azuma exponential tail inequality**: if `M` is a
discrete-time martingale taking values in a real Hilbert space `H` on a probability space with
increments satisfying `‖M (k + 1) ω - M k ω‖ ≤ c k` almost surely (`0 ≤ c k`) for all `k : ℕ`, and
`∑ k ∈ Finset.range N, c k ^ 2 ≤ V` for all `N : ℕ` with `0 < V`, then for every `0 ≤ r`,
`μ.real {ω | ∃ n : ℕ, r ≤ ‖M n ω - M 0 ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * V))`. -/
theorem Martingale.measureReal_exists_norm_sub_ge_le
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : ℕ → Ω → H} {c : ℕ → ℝ} (hM : Martingale M ℱ μ)
    (hc : ∀ k, 0 ≤ c k)
    (hbd : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ c k)
    {V r : ℝ} (hV_pos : 0 < V) (hV : ∀ N, ∑ k ∈ Finset.range N, c k ^ 2 ≤ V)
    (hr : 0 ≤ r) :
    μ.real {ω | ∃ n : ℕ, r ≤ ‖M n ω - M 0 ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * V)) := by
  set lam : ℝ := r / V
  have hlam : 0 ≤ lam := div_nonneg hr hV_pos.le
  have hZ := hM.supermartingale_hilbertCoshProcess hc hbd lam
  set l : ℝ := Real.exp (r ^ 2 / (2 * V)) / 2
  have hl : 0 < l := by positivity
  have hsub :
      {ω | ∃ n : ℕ, r ≤ ‖M n ω - M 0 ω‖} ⊆
        {ω | ∃ n : ℕ, l ≤ hilbertCoshProcess M c lam n ω} := by
    rintro ω ⟨n, hnr⟩
    refine ⟨n, ?_⟩
    have hexp_le : Real.exp (-(lam ^ 2 / 2 * V)) ≤
        Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range n, c k ^ 2)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (hV n) (by positivity)
    have hcosh_le : Real.exp (lam * r) ≤ 2 * Real.cosh (lam * ‖M n ω - M 0 ω‖) := by
      have h1 : Real.exp (lam * r) ≤ Real.exp (lam * ‖M n ω - M 0 ω‖) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnr hlam)
      have h2 : Real.exp (lam * ‖M n ω - M 0 ω‖) ≤
          2 * Real.cosh (lam * ‖M n ω - M 0 ω‖) := by
        rw [Real.cosh_eq]
        linarith [(Real.exp_pos (-(lam * ‖M n ω - M 0 ω‖))).le]
      exact h1.trans h2
    have h_exp_ident : lam * r - lam ^ 2 / 2 * V = r ^ 2 / (2 * V) := by
      dsimp [lam]
      field_simp [hV_pos.ne']
      ring
    have hmul : Real.exp (lam * r) * Real.exp (-(lam ^ 2 / 2 * V)) ≤
        2 * hilbertCoshProcess M c lam n ω := by
      rw [hilbertCoshProcess_def]
      calc Real.exp (lam * r) * Real.exp (-(lam ^ 2 / 2 * V))
          ≤ (2 * Real.cosh (lam * ‖M n ω - M 0 ω‖)) * Real.exp (-(lam ^ 2 / 2 * V)) :=
            mul_le_mul_of_nonneg_right hcosh_le (Real.exp_pos _).le
        _ ≤ (2 * Real.cosh (lam * ‖M n ω - M 0 ω‖)) *
              Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range n, c k ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 2 * (Real.cosh (lam * ‖M n ω - M 0 ω‖) *
              Real.exp (-(lam ^ 2 / 2 * ∑ k ∈ Finset.range n, c k ^ 2))) := by ring
    rw [← Real.exp_add, ← sub_eq_add_neg, h_exp_ident] at hmul
    dsimp [l]
    linarith
  have hville := hZ.mul_measureReal_exists_ge_le
    (fun n ↦ ae_of_all _ (hilbertCoshProcess_nonneg M c lam n)) hl.le
  simp only [hilbertCoshProcess_zero, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at hville
  have hdiv : μ.real {ω | ∃ n : ℕ, l ≤ hilbertCoshProcess M c lam n ω} ≤ 1 / l := by
    rw [le_div_iff₀ hl, mul_comm]
    exact hville
  refine (measureReal_mono hsub).trans (hdiv.trans_eq ?_)
  dsimp [l]
  rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg, neg_div']

end ConcentrationInequalities

/-! ### 4. Degenerate base case and example -/

section BaseCasesAndWitnesses

/-- **Terminal-equality base case**: if `M` is a martingale on a σ-finite filtration such that
`M N =ᵐ[μ] M 0`, then `M i =ᵐ[μ] M 0` for all `i ≤ N`, so for every strictly positive threshold
`0 < r`, the running-maximum deviation event has real measure zero. -/
theorem Martingale.measureReal_partialSups_norm_sub_ge_eq_zero_of_ae_eq
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    [SigmaFiniteFiltration μ ℱ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) {N : ℕ} (h_ae : M N =ᵐ[μ] M 0)
    {r : ℝ} (hr : 0 < r) :
    μ.real {ω | r ≤ partialSups (fun i ω ↦ ‖M i ω - M 0 ω‖) N ω} = 0 := by
  have h_eq_zero : ∀ i ≤ N, M i =ᵐ[μ] M 0 := fun i hi ↦ by
    have hM0_cond : μ[M 0 | ℱ i] = M 0 :=
      condExp_of_stronglyMeasurable (ℱ.le i)
        ((hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le i))) (hM.integrable 0)
    exact (hM.condExp_ae_eq hi).symm.trans ((condExp_congr_ae h_ae).trans hM0_cond.eventuallyEq)
  have h_all : ∀ᵐ ω ∂μ, ∀ i : ℕ, i ≤ N → M i ω = M 0 ω := by
    refine ae_all_iff.mpr fun i ↦ ?_
    by_cases hi : i ≤ N
    · filter_upwards [h_eq_zero i hi] with ω hω _ using hω
    · exact ae_of_all _ fun _ hle ↦ absurd hle hi
  have h_null : μ {ω | r ≤ partialSups (fun i ω ↦ ‖M i ω - M 0 ω‖) N ω} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp h_all)
    intro ω hω h_eq
    simp only [Set.mem_ofPred_eq, Pi.partialSups_apply] at hω
    have hsup : partialSups (fun i ↦ ‖M i ω - M 0 ω‖) N = 0 := by
      rw [partialSups_apply]
      refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) ?_
      · rw [h_eq i (Finset.mem_Iic.mp hi), sub_self, norm_zero]
      · exact Finset.le_sup'_of_le (fun i ↦ ‖M i ω - M 0 ω‖)
          (Finset.mem_Iic.mpr (Nat.zero_le N)) (by simp)
    rw [hsup] at hω
    exact not_lt_of_ge hω hr
  simp [measureReal_def, h_null]

/-- **Nontrivial two-dimensional dependent-direction martingale witness**: on `Bool × Bool` under
the product fair Bernoulli measure, there exists a two-step martingale taking values in a
complete real inner product space `H` whose first two increments are non-collinear (orthogonal on
an event of positive probability, with direction depending on the first coordinate), satisfying
all Pinelis–Azuma hypotheses with `c 0 = c 1 = 1` and
`0 < μ.real {ω | 2 ≤ partialSups (fun i ω ↦ ‖M i ω - M 0 ω‖) 2 ω} ≤ 2 * Real.exp (-1) < 1`. -/
theorem exists_nontrivial_hilbertAzuma_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (μ : Measure (Bool × Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)))
      (M : ℕ → (Bool × Bool) → H) (c : ℕ → ℝ),
      Nontrivial H ∧
      IsProbabilityMeasure μ ∧
      Martingale M ℱ μ ∧
      (∀ k, 0 ≤ c k) ∧
      (∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ c k) ∧
      (∃ ω, ‖M 1 ω - M 0 ω‖ = 1 ∧ ‖M 2 ω - M 1 ω‖ = 1 ∧
        inner ℝ (M 1 ω - M 0 ω) (M 2 ω - M 1 ω) = 0) ∧
      0 < μ.real {ω | (2 : ℝ) ≤ partialSups (fun i ω ↦ ‖M i ω - M 0 ω‖) 2 ω} ∧
      μ.real {ω | (2 : ℝ) ≤ partialSups (fun i ω ↦ ‖M i ω - M 0 ω‖) 2 ω} ≤
        2 * Real.exp (-1) ∧
      2 * Real.exp (-1 : ℝ) < 1 := by
  let μ₀ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure (Bool × Bool) := μ₀.prod μ₀
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) :=
    { seq := fun n ↦
        if n = 0 then ⊥
        else if n = 1 then MeasurableSpace.comap Prod.fst inferInstance
        else inferInstance
      mono' := by
        intro i j hij
        dsimp only
        rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> try omega
        · exact le_rfl
        · exact bot_le
        · exact bot_le
        · exact le_rfl
        · exact (measurable_fst : Measurable (Prod.fst : Bool × Bool → Bool)).comap_le
        · exact le_rfl
      le' := fun n ↦ by
        rcases n with _ | _ | n
        · exact bot_le
        · exact (measurable_fst : Measurable (Prod.fst : Bool × Bool → Bool)).comap_le
        · exact le_rfl }
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he01_inner : inner ℝ e0 e1 = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left]
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let M : ℕ → (Bool × Bool) → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    if n = 0 then 0
    else if n = 1 then sgn ω.1 • e0
    else sgn ω.1 • e0 + sgn ω.2 • (if ω.1 then e0 else e1)
  let c : ℕ → ℝ := fun k ↦ if k < 2 then 1 else 0
  have hadp : StronglyAdapted ℱ M := fun n ↦ by
    cases n with
    | zero =>
      have hseq : ℱ 0 = ⊥ := rfl
      rw [hseq]
      exact stronglyMeasurable_const
    | succ n =>
      cases n with
      | zero =>
        have hseq : ℱ 1 = MeasurableSpace.comap Prod.fst inferInstance := rfl
        rw [hseq]
        refine Measurable.stronglyMeasurable fun s _ ↦
          ⟨(fun a : Bool ↦ sgn a • e0) ⁻¹' s, MeasurableSet.of_discrete, ?_⟩
        ext ω
        simp [M]
      | succ n =>
        have hseq : ℱ (n + 2) = (inferInstance : MeasurableSpace (Bool × Bool)) := by simp [ℱ]
        rw [hseq]
        exact (@Measurable.of_discrete _ _ inferInstance _ _).stronglyMeasurable
  have hint : ∀ n, Integrable (M n) μ := fun _ ↦ Integrable.of_finite
  have hM : Martingale M ℱ μ := by
    refine martingale_of_setIntegral_eq_succ hadp hint fun i A hA ↦ ?_
    rcases i with _ | _ | i
    · change MeasurableSet[⊥] A at hA
      rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ]
        have h0 : ∫ ω, M 0 ω ∂μ = 0 := by simp [M]
        have h1 : ∫ ω, M 1 ω ∂μ = 0 := by
          rw [integral_prod _ Integrable.of_finite]
          have hinner : ∀ a : Bool, ∫ b : Bool, M 1 (a, b) ∂μ₀ = sgn a • e0 := fun a ↦ by
            simp only [M, one_ne_zero, ↓reduceIte]
            rw [integral_const, probReal_univ, one_smul]
          simp_rw [hinner]
          rw [ProbabilityTheory.integral_bernoulliMeasure]
          simp only [sgn, ↓reduceIte, Bool.false_eq_true]
          module
        rw [h0, h1]
    · change MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] A at hA
      obtain ⟨B, -, rfl⟩ := hA
      have hdiff : ∫ ω in Prod.fst ⁻¹' B, (M 2 ω - M 1 ω) ∂μ = 0 := by
        rw [← integral_indicator (measurable_fst (MeasurableSet.of_discrete))]
        rw [integral_prod _ Integrable.of_finite]
        have hinner : ∀ a : Bool,
            ∫ b : Bool, (Prod.fst ⁻¹' B).indicator (fun ω ↦ M 2 ω - M 1 ω) (a, b) ∂μ₀ =
              0 := fun a ↦ by
          by_cases ha : a ∈ B
          · have h_ind : (fun b : Bool ↦
                (Prod.fst ⁻¹' B).indicator (fun ω ↦ M 2 ω - M 1 ω) (a, b)) =
                fun b ↦ sgn b • (if a then e0 else e1) := by
              ext b
              rw [Set.indicator_of_mem (Set.mem_preimage.mpr ha)]
              simp [M]
            rw [h_ind, ProbabilityTheory.integral_bernoulliMeasure]
            simp only [sgn, ↓reduceIte, Bool.false_eq_true]
            split_ifs <;> module
          · have h_ind : (fun b : Bool ↦
                (Prod.fst ⁻¹' B).indicator (fun ω ↦ M 2 ω - M 1 ω) (a, b)) = 0 := by
              ext b
              rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp ha)]
              rfl
            simp [h_ind]
        simp [hinner]
      have h_sub := integral_sub ((hint 2).integrableOn (s := Prod.fst ⁻¹' B))
        ((hint 1).integrableOn (s := Prod.fst ⁻¹' B))
      exact sub_eq_zero.mp (h_sub.symm.trans hdiff) |>.symm
    · have h_eq : M (i + 3) = M (i + 2) := by ext ω; simp [M]
      rw [h_eq]
  have hc : ∀ k, 0 ≤ c k := fun k ↦ by dsimp [c]; split_ifs <;> norm_num
  have hbd : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ c k := fun k ↦ by
    refine ae_of_all _ fun ω ↦ ?_
    rcases k with _ | _ | k
    · have hnorm : ‖M 1 ω - M 0 ω‖ = 1 := by
        simp only [M, one_ne_zero, ↓reduceIte, sub_zero, norm_smul, Real.norm_eq_abs,
          he0_norm, mul_one]
        cases ω.1 <;> simp [sgn]
      simp [c, hnorm]
    · have hnorm : ‖M 2 ω - M 1 ω‖ = 1 := by
        have hdiff : M 2 ω - M 1 ω = sgn ω.2 • (if ω.1 then e0 else e1) := by
          simp [M]
        rw [hdiff, norm_smul, Real.norm_eq_abs]
        have hsgn : |sgn ω.2| = 1 := by cases ω.2 <;> simp [sgn]
        rw [hsgn, one_mul]
        cases ω.1 <;> simp [he0_norm, he1_norm]
      simp [c, hnorm]
    · have hdiff : M (k + 3) ω - M (k + 2) ω = 0 := by simp [M]
      simp [c, hdiff]
  have h_orth : ∃ ω, ‖M 1 ω - M 0 ω‖ = 1 ∧ ‖M 2 ω - M 1 ω‖ = 1 ∧
      inner ℝ (M 1 ω - M 0 ω) (M 2 ω - M 1 ω) = 0 := by
    refine ⟨(false, true), ?_, ?_, ?_⟩
    · simp [M, sgn, he0_norm]
    · have hdiff : M 2 (false, true) - M 1 (false, true) = e1 := by simp [M, sgn]
      rw [hdiff, he1_norm]
    · have h1 : M 1 (false, true) - M 0 (false, true) = -e0 := by simp [M, sgn]
      have h2 : M 2 (false, true) - M 1 (false, true) = e1 := by simp [M, sgn]
      rw [h1, h2, inner_neg_left, he01_inner, neg_zero]
  have h_pos :
      0 < μ.real {ω | (2 : ℝ) ≤ partialSups (fun i ω ↦ ‖M i ω - M 0 ω‖) 2 ω} := by
    have hmem : (true, true) ∈ {ω | (2 : ℝ) ≤ partialSups (fun i ω ↦ ‖M i ω - M 0 ω‖) 2 ω} := by
      simp only [Set.mem_ofPred_eq, Pi.partialSups_apply]
      have hval : ‖M 2 (true, true) - M 0 (true, true)‖ = 2 := by
        have h2 : M 2 (true, true) - M 0 (true, true) = (2 : ℝ) • e0 := by
          simp only [M, sgn]
          norm_num
          rw [← two_smul ℝ e0]
        rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one]
      exact hval.symm.le.trans (le_partialSups (fun i ↦ ‖M i (true, true) - M 0 (true, true)‖) 2)
    have hsing : 0 < μ.real {(true, true)} := by
      have hμ₀ : μ₀.real {true} = 1 / 2 := by
        rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
          (measurableSet_singleton true) (by simp) (by simp)]
      have hsing_eq : ({(true, true)} : Set (Bool × Bool)) = {true} ×ˢ {true} := by
        ext ⟨a, b⟩; simp
      rw [measureReal_def, hsing_eq, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        hμ₀]
      norm_num
    exact hsing.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hmem))
  have h_tail :
      μ.real {ω | (2 : ℝ) ≤ partialSups (fun i ω ↦ ‖M i ω - M 0 ω‖) 2 ω} ≤
        2 * Real.exp (-1) := by
    have hV : (0 : ℝ) < ∑ k ∈ Finset.range 2, c k ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [c]
    have h := hM.measureReal_partialSups_norm_sub_ge_le (N := 2)
      (fun k _ ↦ hc k) (fun k _ ↦ hbd k) (r := 2) hV (by norm_num)
    rwa [show -((2 : ℝ) ^ 2) / (2 * ∑ k ∈ Finset.range 2, c k ^ 2) = -1 by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [c]] at h
  have h_lt_one : 2 * Real.exp (-1 : ℝ) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    μ, ℱ, M, c, inferInstance, inferInstance, hM, hc, hbd, h_orth, h_pos, h_tail, h_lt_one⟩

end BaseCasesAndWitnesses

end MeasureTheory

end
