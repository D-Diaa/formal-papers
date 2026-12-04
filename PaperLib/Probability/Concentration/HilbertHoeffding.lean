module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Pinelis–Hoeffding Concentration Inequality in Hilbert Spaces

This module establishes Pinelis's dimension-free exponential tail inequality for finite sums of
mutually independent, zero-mean, norm-bounded random vectors taking values in a separable real
Hilbert space `H`:

$$\mathbb{P}\left(\left\|\sum_{i \in s} Y_i\right\| \ge t\right)
  \le 2 \exp\left(-\frac{t^2}{2 \sum_{i \in s} d_i^2}\right).$$

1. **Pointwise Hilbert-space hyperbolic cosine bound**: for all `x, y : H`, `lam : ℝ`, and
   `d ≥ ‖y‖`, `Real.cosh (lam * ‖x + y‖)` is bounded by
   `Real.cosh (lam * ‖x‖) * Real.exp (lam ^ 2 * d ^ 2 / 2)` plus a linear inner-product term
   `coshLinearCoeff lam d x * inner ℝ x y` whose coefficient depends only on `x`, `lam`, and `d`.
2. **Inductive hyperbolic cosine MGF bound**: via independence and Fubini's theorem, the linear
   inner-product term vanishes in expectation at each step, yielding
   `∫ ω, Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖) ∂P ≤ Real.exp ((lam ^ 2 / 2) * ∑ i ∈ s, d i ^ 2)`.
3. **Dimension-free Pinelis–Hoeffding tail bounds**: optimizing `lam = t / ∑ i ∈ s, d i ^ 2` in
   Markov's inequality produces the two-sided exponential tail bound `2 * exp (-t ^ 2 / (2 * V))`
   for both closed and strict norm thresholds.
4. **Base case**: exact unit identity when all summands vanish almost surely.

## Main declarations

- `ProbabilityTheory.iIndepFun.integral_cosh_norm_sum_le_of_norm_le`: hyperbolic cosine moment
  generating function bound for sums of independent zero-mean norm-bounded Hilbert-space vectors.
- `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_of_norm_le`: Pinelis–Hoeffding
  exponential tail bound for `P.real {ω | t ≤ ‖∑ i ∈ s, Y i ω‖}`.
- `ProbabilityTheory.iIndepFun.measureReal_norm_sum_gt_le_of_norm_le`: Pinelis–Hoeffding
  exponential tail bound for `P.real {ω | t < ‖∑ i ∈ s, Y i ω‖}`.
- `ProbabilityTheory.iIndepFun.integral_cosh_norm_sum_eq_one_of_ae_eq_zero`: exact unit identity
  when all summands vanish almost surely.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Nat ProbabilityTheory

namespace ProbabilityTheory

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
    have h_odd_has : HasSum (fun m : ℕ ↦ f (2 * m + 1)) 0 := by
      simp [hf_odd]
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

end PointwiseCosh

/-! ### 2. Measurability, integrability, and inductive hyperbolic cosine MGF bound -/

section InductiveMGF

private lemma measurable_coshLinearCoeff {H : Type*} [NormedAddCommGroup H]
    [MeasurableSpace H] [BorelSpace H] (lam d : ℝ) :
    Measurable (coshLinearCoeff (H := H) lam d) := by
  have h_set : MeasurableSet {x : H | ‖x‖ = 0 ∨ d = 0} :=
    (measurableSet_eq_fun continuous_norm.measurable measurable_const).union
      (measurableSet_eq_fun measurable_const measurable_const)
  refine Measurable.ite h_set measurable_const ?_
  have h1 : Measurable (fun x : H ↦ Real.sinh (lam * ‖x‖) / ‖x‖) := by fun_prop
  exact h1.mul measurable_const

private lemma abs_sinh_le_cosh (z : ℝ) : |Real.sinh z| ≤ Real.cosh z := by
  rw [Real.sinh_eq, Real.cosh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have h1 := abs_sub (Real.exp z) (Real.exp (-z))
  rw [abs_of_pos (Real.exp_pos z), abs_of_pos (Real.exp_pos (-z))] at h1
  exact h1

private lemma norm_coshLinearCoeff_smul_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {lam d M : ℝ} (hM : 0 ≤ M) {x : H} (hx : ‖x‖ ≤ M) :
    ‖coshLinearCoeff lam d x • x‖ ≤
      Real.cosh (|lam| * M) * (if d = 0 then 0 else |Real.sinh (lam * d) / d|) := by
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
        abs_of_nonneg (mul_nonneg (abs_nonneg lam) hM)]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg lam)

private lemma ae_norm_sum_le_sum {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} {Y : ι → Ω → H} {t : Finset ι} {d : ι → ℝ}
    (h_bound : ∀ i ∈ t, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ d i) :
    ∀ᵐ ω ∂P, ‖∑ i ∈ t, Y i ω‖ ≤ ∑ i ∈ t, d i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    filter_upwards [h_bound a (Finset.mem_insert_self a u),
      ih fun i hi ↦ h_bound i (Finset.mem_insert_of_mem hi)] with ω h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma integrable_cosh_mul_norm_sum {Ω ι H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → Ω → H} {t : Finset ι} {d : ι → ℝ}
    (h_meas : ∀ i ∈ t, AEStronglyMeasurable (Y i) P)
    (hd_nonneg : ∀ i ∈ t, 0 ≤ d i)
    (h_bound : ∀ i ∈ t, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ d i) (lam : ℝ) :
    Integrable (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ t, Y i ω‖)) P := by
  have h_sum_meas : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ t, Y i ω) P :=
    (Finset.aestronglyMeasurable_sum t h_meas).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω t Y)
  have h_cont : Continuous (fun x : H ↦ Real.cosh (lam * ‖x‖)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_norm)
  have hM : 0 ≤ ∑ i ∈ t, d i := Finset.sum_nonneg hd_nonneg
  refine Integrable.of_bound (h_cont.comp_aestronglyMeasurable h_sum_meas)
    (Real.cosh (|lam| * ∑ i ∈ t, d i)) ?_
  filter_upwards [ae_norm_sum_le_sum h_bound] with ω hω
  rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_le_cosh, abs_mul,
    abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (abs_nonneg lam) hM)]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg lam)

private lemma indep_inner_coeff_smul_integrable_and_integral_eq_zero {Ω H : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {S Z : Ω → H}
    (hSZ : IndepFun S Z P) (hS_meas : AEMeasurable S P) (hZ_meas : AEMeasurable Z P)
    {M da : ℝ} (hM : 0 ≤ M)
    (hS_bound : ∀ᵐ ω ∂P, ‖S ω‖ ≤ M) (hZ_bound : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ da)
    (hZ_mean : ∫ ω, Z ω ∂P = 0) (lam : ℝ) :
    Integrable (fun ω ↦ coshLinearCoeff lam da (S ω) * inner ℝ (S ω) (Z ω)) P ∧
      ∫ ω, coshLinearCoeff lam da (S ω) * inner ℝ (S ω) (Z ω) ∂P = 0 := by
  let g : H → H := fun x ↦ coshLinearCoeff lam da x • x
  have hg_meas : Measurable g := (measurable_coshLinearCoeff lam da).smul measurable_id
  let W : Ω → H := g ∘ S
  have hW_meas : AEMeasurable W P := hg_meas.comp_aemeasurable hS_meas
  have hWZ : IndepFun W Z P := hSZ.comp hg_meas measurable_id
  set CW : ℝ := Real.cosh (|lam| * M) * (if da = 0 then 0 else |Real.sinh (lam * da) / da|)
  have hCW : 0 ≤ CW := by
    dsimp [CW]; split_ifs <;> positivity
  have hW_bound : ∀ᵐ ω ∂P, ‖W ω‖ ≤ CW := by
    filter_upwards [hS_bound] with ω hω
    exact norm_coshLinearCoeff_smul_le hM hω
  have h_eq_inner (ω : Ω) :
      coshLinearCoeff lam da (S ω) * inner ℝ (S ω) (Z ω) = inner ℝ (W ω) (Z ω) := by
    dsimp [W, g]
    rw [real_inner_smul_left]
  have h_inner_meas : AEStronglyMeasurable (fun ω ↦ inner ℝ (W ω) (Z ω)) P :=
    continuous_inner.comp_aestronglyMeasurable
      (hW_meas.aestronglyMeasurable.prodMk hZ_meas.aestronglyMeasurable)
  have h_inner_int : Integrable (fun ω ↦ inner ℝ (W ω) (Z ω)) P := by
    refine Integrable.of_bound h_inner_meas (CW * da) ?_
    filter_upwards [hW_bound, hZ_bound] with ω h1 h2
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (W ω) (Z ω)).trans
      (mul_le_mul h1 h2 (norm_nonneg _) hCW)
  have h_prod_int : Integrable (fun p : H × H ↦ inner ℝ p.1 p.2) ((P.map W).prod (P.map Z)) := by
    rwa [← hWZ.map_prod_eq_prod_map_map hW_meas hZ_meas,
      integrable_map_measure continuous_inner.aestronglyMeasurable (hW_meas.prodMk hZ_meas)]
  have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas.aestronglyMeasurable da hZ_bound
  have h_inner_zero (w : H) : ∫ z, inner ℝ w z ∂(P.map Z) = 0 := by
    rw [integral_map hZ_meas (continuous_const.inner continuous_id).aestronglyMeasurable,
      integral_inner hZ_int w, hZ_mean, inner_zero_right]
  have h_int_zero : ∫ ω, inner ℝ (W ω) (Z ω) ∂P = 0 := by
    calc
      ∫ ω, inner ℝ (W ω) (Z ω) ∂P =
          ∫ p : H × H, inner ℝ p.1 p.2 ∂(P.map (fun ω ↦ (W ω, Z ω))) :=
        (integral_map (f := fun p : H × H ↦ inner ℝ p.1 p.2)
          (hW_meas.prodMk hZ_meas) continuous_inner.aestronglyMeasurable).symm
      _ = ∫ p : H × H, inner ℝ p.1 p.2 ∂((P.map W).prod (P.map Z)) := by
        rw [hWZ.map_prod_eq_prod_map_map hW_meas hZ_meas]
      _ = ∫ w : H, (∫ z : H, inner ℝ w z ∂(P.map Z)) ∂(P.map W) :=
        integral_prod _ h_prod_int
      _ = 0 := by simp [h_inner_zero]
  simp_rw [h_eq_inner]
  exact ⟨h_inner_int, h_int_zero⟩

/-- **Hyperbolic cosine MGF bound for independent bounded Hilbert-space sums (Pinelis, 1992).**
If `(Y i)_{i ∈ ι}` are mutually independent random vectors in a separable real Hilbert space `H`
with `∫ ω, Y i ω ∂P = 0` and `‖Y i ω‖ ≤ d i` almost surely for all `i ∈ s`, then for every
`lam : ℝ`, `ω ↦ Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖)` is `P`-integrable and satisfies
`∫ ω, Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖) ∂P ≤ Real.exp ((lam ^ 2 / 2) * ∑ i ∈ s, d i ^ 2)`. -/
theorem iIndepFun.integral_cosh_norm_sum_le_of_norm_le
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {Y : ι → Ω → H} {s : Finset ι} {d : ι → ℝ}
    (h_indep : iIndepFun Y P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (Y i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂P = 0)
    (hd_nonneg : ∀ i ∈ s, 0 ≤ d i)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ d i) (lam : ℝ) :
    Integrable (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖)) P ∧
      ∫ ω, Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖) ∂P ≤
        Real.exp ((lam ^ 2 / 2) * ∑ i ∈ s, d i ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  classical
  let Y' : ι → Ω → H := fun i ω ↦ if i ∈ s then Y i ω else 0
  have hY'_eq {i : ι} (hi : i ∈ s) : Y' i = Y i := by ext ω; simp [Y', hi]
  have h_indep' : iIndepFun Y' P := by
    refine h_indep.comp (fun i x ↦ if i ∈ s then x else 0) (fun i ↦ ?_)
    split_ifs <;> fun_prop
  have h_meas' : ∀ i, AEMeasurable (Y' i) P := by
    intro i
    by_cases hi : i ∈ s
    · simpa [Y', hi] using (h_meas i hi).aemeasurable
    · simp [Y', hi]
  have h_sum_eq (t : Finset ι) (ht : t ⊆ s) (ω : Ω) :
      ∑ i ∈ t, Y i ω = ∑ i ∈ t, Y' i ω :=
    Finset.sum_congr rfl fun i hi ↦ (congr_fun (hY'_eq (ht hi)) ω).symm
  suffices h_sub : ∀ t : Finset ι, t ⊆ s →
      Integrable (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ t, Y' i ω‖)) P ∧
        ∫ ω, Real.cosh (lam * ‖∑ i ∈ t, Y' i ω‖) ∂P ≤
          Real.exp ((lam ^ 2 / 2) * ∑ i ∈ t, d i ^ 2) by
    simpa [h_sum_eq s Finset.Subset.rfl] using h_sub s Finset.Subset.rfl
  intro t ht
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, norm_zero, mul_zero, Real.cosh_zero, Real.exp_zero]
    exact ⟨integrable_const 1, by simp⟩
  | insert a u ha ih =>
    have ha_s : a ∈ s := ht (Finset.mem_insert_self a u)
    have hu_s : u ⊆ s := (Finset.subset_insert a u).trans ht
    obtain ⟨h_int_u, h_le_u⟩ := ih hu_s
    have h_int_au : Integrable (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ insert a u, Y' i ω‖)) P :=
      integrable_cosh_mul_norm_sum (fun i _ ↦ (h_meas' i).aestronglyMeasurable)
        (fun i hi ↦ hd_nonneg i (ht hi))
        (fun i hi ↦ by simpa [hY'_eq (ht hi)] using h_bound i (ht hi)) lam
    refine ⟨h_int_au, ?_⟩
    let S : Ω → H := fun ω ↦ ∑ i ∈ u, Y' i ω
    have hSZ : IndepFun S (Y' a) P :=
      (h_indep'.indepFun_finsetSum_of_notMem₀ h_meas' ha).congr
        (Eventually.of_forall fun ω ↦ Finset.sum_apply ω u Y') EventuallyEq.rfl
    have hS_bound : ∀ᵐ ω ∂P, ‖S ω‖ ≤ ∑ i ∈ u, d i :=
      ae_norm_sum_le_sum fun i hi ↦ by
        simpa [hY'_eq (hu_s hi)] using h_bound i (hu_s hi)
    have hZa_bound : ∀ᵐ ω ∂P, ‖Y' a ω‖ ≤ d a := by
      simpa [hY'_eq ha_s] using h_bound a ha_s
    have hZa_mean : ∫ ω, Y' a ω ∂P = 0 := by
      simpa [hY'_eq ha_s] using h_mean a ha_s
    obtain ⟨h_cross_int, h_cross_zero⟩ :=
      indep_inner_coeff_smul_integrable_and_integral_eq_zero hSZ
        (Finset.aemeasurable_fun_sum u fun i _ ↦ h_meas' i) (h_meas' a)
        (Finset.sum_nonneg fun i hi ↦ hd_nonneg i (hu_s hi))
        hS_bound hZa_bound hZa_mean lam
    have h_ae_le : ∀ᵐ ω ∂P,
        Real.cosh (lam * ‖∑ i ∈ insert a u, Y' i ω‖) ≤
          Real.cosh (lam * ‖S ω‖) * Real.exp (lam ^ 2 * d a ^ 2 / 2) +
            coshLinearCoeff lam (d a) (S ω) * inner ℝ (S ω) (Y' a ω) := by
      filter_upwards [hZa_bound] with ω hω
      rw [Finset.sum_insert ha, add_comm]
      exact cosh_mul_norm_add_le_cosh_mul_exp hω
    have h_rhs_int : Integrable
        (fun ω ↦ Real.cosh (lam * ‖S ω‖) * Real.exp (lam ^ 2 * d a ^ 2 / 2) +
          coshLinearCoeff lam (d a) (S ω) * inner ℝ (S ω) (Y' a ω)) P :=
      (h_int_u.mul_const _).add h_cross_int
    calc
      ∫ ω, Real.cosh (lam * ‖∑ i ∈ insert a u, Y' i ω‖) ∂P
          ≤ ∫ ω, (Real.cosh (lam * ‖S ω‖) * Real.exp (lam ^ 2 * d a ^ 2 / 2) +
              coshLinearCoeff lam (d a) (S ω) * inner ℝ (S ω) (Y' a ω)) ∂P :=
            integral_mono_ae h_int_au h_rhs_int h_ae_le
      _ = (∫ ω, Real.cosh (lam * ‖S ω‖) ∂P) * Real.exp (lam ^ 2 * d a ^ 2 / 2) +
            ∫ ω, coshLinearCoeff lam (d a) (S ω) * inner ℝ (S ω) (Y' a ω) ∂P := by
            rw [integral_add (h_int_u.mul_const _) h_cross_int, integral_mul_const]
      _ = (∫ ω, Real.cosh (lam * ‖S ω‖) ∂P) * Real.exp (lam ^ 2 * d a ^ 2 / 2) := by
            rw [h_cross_zero, add_zero]
      _ ≤ Real.exp ((lam ^ 2 / 2) * ∑ i ∈ u, d i ^ 2) *
            Real.exp (lam ^ 2 * d a ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h_le_u (Real.exp_pos _).le
      _ = Real.exp ((lam ^ 2 / 2) * ∑ i ∈ insert a u, d i ^ 2) := by
            rw [← Real.exp_add, Finset.sum_insert ha]
            congr 1; ring

end InductiveMGF

/-! ### 3. Dimension-free Pinelis–Hoeffding exponential tail bounds -/

section TailBounds

/-- **Pinelis–Hoeffding exponential tail inequality in Hilbert spaces (closed threshold).**
For mutually independent zero-mean random vectors `(Y i)_{i ∈ s}` in a separable real Hilbert space
`H` satisfying `‖Y i ω‖ ≤ d i` almost surely, if `0 < ∑ i ∈ s, d i ^ 2` and `0 ≤ t`, then
`P.real {ω | t ≤ ‖∑ i ∈ s, Y i ω‖} ≤ 2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, d i ^ 2))`. -/
theorem iIndepFun.measureReal_norm_sum_ge_le_of_norm_le
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {Y : ι → Ω → H} {s : Finset ι} {d : ι → ℝ} {t : ℝ}
    (h_indep : iIndepFun Y P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (Y i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂P = 0)
    (hd_nonneg : ∀ i ∈ s, 0 ≤ d i)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ d i)
    (hd_pos : 0 < ∑ i ∈ s, d i ^ 2) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i ∈ s, Y i ω‖} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, d i ^ 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set V : ℝ := ∑ i ∈ s, d i ^ 2
  set lam : ℝ := t / V
  have hlam : 0 ≤ lam := div_nonneg ht hd_pos.le
  obtain ⟨h_int, h_cosh_le⟩ :=
    h_indep.integral_cosh_norm_sum_le_of_norm_le h_meas h_mean hd_nonneg h_bound lam
  have h_sub : {ω | t ≤ ‖∑ i ∈ s, Y i ω‖} ⊆
      {ω | Real.exp (lam * t) ≤ 2 * Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : Real.exp (lam * t) ≤ Real.exp (lam * ‖∑ i ∈ s, Y i ω‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)
    have h2 : Real.exp (lam * ‖∑ i ∈ s, Y i ω‖) ≤ 2 * Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖) := by
      rw [Real.cosh_eq]
      linarith [(Real.exp_pos (-(lam * ‖∑ i ∈ s, Y i ω‖))).le]
    exact h1.trans h2
  have h_markov :
      Real.exp (lam * t) * P.real {ω | t ≤ ‖∑ i ∈ s, Y i ω‖} ≤
        ∫ ω, 2 * Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖) ∂P := by
    refine (mul_le_mul_of_nonneg_left (measureReal_mono h_sub)
      (Real.exp_pos (lam * t)).le).trans ?_
    exact mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ by positivity) (h_int.const_mul 2) (Real.exp (lam * t))
  have h_int_le :
      ∫ ω, 2 * Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖) ∂P ≤
        2 * Real.exp ((lam ^ 2 / 2) * V) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h_cosh_le (by norm_num)
  have h_comb : P.real {ω | t ≤ ‖∑ i ∈ s, Y i ω‖} ≤
      (2 * Real.exp ((lam ^ 2 / 2) * V)) / Real.exp (lam * t) :=
    (le_div_iff₀' (Real.exp_pos (lam * t))).mpr (h_markov.trans h_int_le)
  refine h_comb.trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  dsimp [lam]
  field_simp [hd_pos.ne']
  ring

/-- **Pinelis–Hoeffding exponential tail inequality in Hilbert spaces (strict threshold).**
For mutually independent zero-mean random vectors `(Y i)_{i ∈ s}` in a separable real Hilbert space
`H` satisfying `‖Y i ω‖ ≤ d i` almost surely, if `0 < ∑ i ∈ s, d i ^ 2` and `0 ≤ t`, then
`P.real {ω | t < ‖∑ i ∈ s, Y i ω‖} ≤ 2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, d i ^ 2))`. -/
theorem iIndepFun.measureReal_norm_sum_gt_le_of_norm_le
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {Y : ι → Ω → H} {s : Finset ι} {d : ι → ℝ} {t : ℝ}
    (h_indep : iIndepFun Y P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (Y i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂P = 0)
    (hd_nonneg : ∀ i ∈ s, 0 ≤ d i)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ d i)
    (hd_pos : 0 < ∑ i ∈ s, d i ^ 2) (ht : 0 ≤ t) :
    P.real {ω | t < ‖∑ i ∈ s, Y i ω‖} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, d i ^ 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_sub : {ω | t < ‖∑ i ∈ s, Y i ω‖} ⊆ {ω | t ≤ ‖∑ i ∈ s, Y i ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt hω
  exact (measureReal_mono h_sub).trans
    (h_indep.measureReal_norm_sum_ge_le_of_norm_le h_meas h_mean hd_nonneg h_bound hd_pos ht)

end TailBounds

/-! ### 4. Base case -/

section BaseCase

/-- **Zero-summand base case**: when every `Y i` vanishes almost surely for `i ∈ s`, the
hyperbolic cosine moment generating function equals `1` identically in `lam`. -/
theorem iIndepFun.integral_cosh_norm_sum_eq_one_of_ae_eq_zero
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [MeasurableSpace H]
    {P : Measure Ω} {Y : ι → Ω → H} {s : Finset ι}
    (h_indep : iIndepFun Y P) (h_zero : ∀ i ∈ s, ∀ᵐ ω ∂P, Y i ω = 0) (lam : ℝ) :
    ∫ ω, Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖) ∂P = 1 := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_ae : (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    have h_sum_zero : ∀ᵐ ω ∂P, ∑ i ∈ s, Y i ω = 0 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        filter_upwards [h_zero a (Finset.mem_insert_self a u),
          ih fun i hi ↦ h_zero i (Finset.mem_insert_of_mem hi)] with ω h1 h2
        rw [Finset.sum_insert ha, h1, h2, add_zero]
    filter_upwards [h_sum_zero] with ω hω
    simp [hω]
  rw [integral_congr_ae h_ae, integral_const, smul_eq_mul, probReal_univ, one_mul]

end BaseCase

end ProbabilityTheory
