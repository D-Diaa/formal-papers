module

public import Mathlib.Analysis.MeanInequalitiesPow

import PaperLib.Analysis.FractionalSobolev.DiscreteHolder

/-!
# Quantitative Weighted Triangle Inequality, Arbitrary-Base Dyadic Sums, and Tail-Sum Domination

This module provides three reusable discrete analytic inequalities in `ℝ` and `ℝ≥0∞`:

1. **Quantitative weighted triangle inequality**: for exponents `τ > 1` and weights `c > 1`,
   $$(|a| + |b|)^\tau \le c |a|^\tau + \bigl(1 - c^{-1/(\tau - 1)}\bigr)^{1 - \tau} |b|^\tau$$
   for all `a, b : ℝ` (with nonnegative and `ℝ≥0∞` forms, positivity of the trailing weight, and
   sharpness counterexamples for `c ≤ 1`).
2. **Arbitrary-base dyadic level-set sum inequality**: for a base `T : ℝ` (`1 < T`, or `0 < T` in
   `ℝ≥0∞` under conditional upper cutoff) and exponent `0 < θ < 1`, and a bounded non-increasing
   nonnegative sequence `a : ℤ → ℝ≥0∞` (or `ℝ`) vanishing above a threshold `N : ℤ`,
   $$\sum_{i \in \mathbb{Z}} a_i^\theta T^i
     \le T^{1/\theta} \sum_{\substack{i \in \mathbb{Z} \\ a_i \neq 0}}
       a_{i+1} a_i^{-(1-\theta)} T^i,$$
   together with its re-indexed `i - 1` form (with prefactor `T ^ (θ⁻¹ - 1)`), and finiteness and
   summability certificates.
3. **Dyadic tail-sum domination**: for any sequence `d : ℤ → ℝ≥0∞` (or nonnegative `d : ℤ → ℝ`
   with boundedness/summability and upper cutoff) and tail sum
   `e i = ∑' j : ℤ, if i ≤ j then d j else 0`, together with its equivalence with
   `∑' k : ℕ, d (i + k)` and automatic `Antitone e`, for `1 < r` (and `T ^ (p * i)` with
   `1 < T, 0 < p`) and `0 ≤ β`,
   $$\sum_{\substack{i \in \mathbb{Z} \\ e_{i-1} \neq 0}} \sum_{j \ge i + 1}
       r^i e_{i-1}^{-\beta} d_j
     \le \frac{1}{r - 1}
       \sum_{\substack{i \in \mathbb{Z} \\ e_{i-1} \neq 0}} r^i e_{i-1}^{-\beta} d_i,$$
   with explicit `Summable` certificates in `ℝ`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `PaperLib.Real.one_sub_rpow_rpow_pos`:
  positivity of `(1 - c ^ (-(1 : ℝ) / (τ - 1))) ^ (1 - τ)`.
* `PaperLib.Real.add_rpow_le_weighted`, `PaperLib.Real.abs_add_abs_rpow_le_weighted`,
  `PaperLib.Real.abs_add_rpow_le_weighted`: quantitative weighted triangle inequalities in `ℝ`.
* `PaperLib.Real.not_add_rpow_le_weighted_of_le_one`: sharpness counterexample for `c ≤ 1`.
* `PaperLib.ENNReal.add_rpow_le_weighted`, `PaperLib.ENNReal.add_rpow_le_weighted_ofReal`:
  quantitative weighted triangle inequalities in `ℝ≥0∞`.
* `PaperLib.ENNReal.tsum_rpow_mul_pow_ne_top`, `PaperLib.ENNReal.tsum_rpow_mul_pow_le_shifted`,
  `PaperLib.ENNReal.tsum_rpow_mul_pow_le_prev`,
  `PaperLib.ENNReal.tsum_rpow_mul_pow_le_shifted_of_pos`,
  `PaperLib.ENNReal.tsum_rpow_mul_pow_le_prev_of_pos`:
  arbitrary-base dyadic level-set finiteness and inequalities in `ℝ≥0∞`.
* `PaperLib.Real.summable_rpow_mul_pow`, `PaperLib.Real.summable_rpow_mul_pow_shifted`,
  `PaperLib.Real.summable_rpow_mul_pow_prev`, `PaperLib.Real.tsum_rpow_mul_pow_le_shifted`,
  `PaperLib.Real.tsum_rpow_mul_pow_le_prev`:
  summability certificates and dyadic level-set inequalities in `ℝ`.
* `PaperLib.ENNReal.tsum_ite_ge_eq_tsum_nat_add`,
  `PaperLib.ENNReal.antitone_of_eq_tsum_ite_ge`, `PaperLib.ENNReal.tsum_dyadicTail_le`,
  `PaperLib.ENNReal.tsum_dyadicTail_eq_mul_succ`, `PaperLib.ENNReal.tsum_pow_mul_rpow_tail_le`,
  `PaperLib.ENNReal.tsum_rpow_mul_dyadicTail_le`, `PaperLib.ENNReal.tsum_rpow_mul_tail_le`:
  tail-sum equivalence, monotonicity, and unconditional tail-sum domination in `ℝ≥0∞`.
* `PaperLib.Real.summable_ite_ge_of_cutoff`, `PaperLib.Real.tsum_ite_ge_eq_tsum_nat_add`,
  `PaperLib.Real.antitone_of_eq_tsum_ite_ge`, `PaperLib.Real.summable_dyadicTail_rhs`,
  `PaperLib.Real.summable_dyadicTail_of_summable`, `PaperLib.Real.summable_dyadicTail`,
  `PaperLib.Real.tsum_dyadicTail_le_of_summable`, `PaperLib.Real.tsum_dyadicTail_le`,
  `PaperLib.Real.summable_rpow_mul_dyadicTail_rhs`,
  `PaperLib.Real.summable_rpow_mul_dyadicTail_of_summable`,
  `PaperLib.Real.summable_rpow_mul_dyadicTail`,
  `PaperLib.Real.tsum_rpow_mul_dyadicTail_le_of_summable`,
  `PaperLib.Real.tsum_rpow_mul_dyadicTail_le`:
  summability certificates and dyadic tail-sum domination in `ℝ`.

## References

* E. Di Nezza, G. Palatucci, E. Valdinoci, "Hitchhiker's guide to the fractional Sobolev spaces",
  *Bulletin des Sciences Mathématiques* **136** (2012), no. 5, 521–573,
  doi:10.1016/j.bulsci.2011.12.004.
* R. L. Frank, R. Seiringer, "Non-linear ground state representations and sharp Hardy
  inequalities", *Journal of Functional Analysis* **255** (2008), no. 12, 3407–3430,
  doi:10.1016/j.jfa.2008.05.015.
* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., Graduate Studies in Mathematics 181,
  American Mathematical Society, 2017, doi:10.1090/gsm/181.
* V. Maz'ya, *Sobolev Spaces with Applications to Elliptic Partial Differential Equations*,
  2nd ed., Grundlehren der mathematischen Wissenschaften 342, Springer, 2011,
  doi:10.1007/978-3-642-15564-2.
* G. Palatucci, A. Pisante, "Improved Sobolev embeddings, profile decomposition, and
  concentration-compactness for fractional Sobolev spaces", *Calculus of Variations and Partial
  Differential Equations* **50** (2014), 799–829, doi:10.1007/s00526-013-0656-y.
-/

public section

noncomputable section

open scoped ENNReal

/-! ### 1. Quantitative weighted triangle inequality -/

namespace PaperLib.Real

private lemma rpow_neg_one_div_sub_one_lt_one {τ c : ℝ} (hτ : 1 < τ) (hc : 1 < c) :
    c ^ (-(1 : ℝ) / (τ - 1)) < 1 := by
  have hexp : -(1 : ℝ) / (τ - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hτ)
  exact (Real.rpow_lt_rpow_of_exponent_lt hc hexp).trans_eq (Real.rpow_zero c)

/-- Positivity of `(1 - c ^ (-(1 : ℝ) / (τ - 1))) ^ (1 - τ)` for `1 < τ` and `1 < c`. -/
theorem one_sub_rpow_rpow_pos {τ c : ℝ} (hτ : 1 < τ) (hc : 1 < c) :
    0 < (1 - c ^ (-(1 : ℝ) / (τ - 1))) ^ (1 - τ) :=
  Real.rpow_pos_of_pos (sub_pos.mpr (rpow_neg_one_div_sub_one_lt_one hτ hc)) (1 - τ)

/-- **Quantitative weighted triangle inequality** for nonnegative reals `0 ≤ a, 0 ≤ b` (`1 < τ`,
`1 < c`). -/
theorem add_rpow_le_weighted {τ c a b : ℝ} (hτ : 1 < τ) (hc : 1 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ τ ≤ c * a ^ τ + (1 - c ^ (-(1 : ℝ) / (τ - 1))) ^ (1 - τ) * b ^ τ := by
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
  have hc0 : 0 < c := zero_lt_one.trans hc
  set w : ℝ := c ^ (-(1 : ℝ) / (τ - 1))
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hc0 _
  have h1w_pos : 0 < 1 - w := sub_pos.mpr (rpow_neg_one_div_sub_one_lt_one hτ hc)
  have hconv := (convexOn_rpow hτ.le).2 (Set.mem_Ici.mpr (div_nonneg ha hw_pos.le))
    (Set.mem_Ici.mpr (div_nonneg hb h1w_pos.le)) hw_pos.le h1w_pos.le (add_sub_cancel w 1)
  simp only [smul_eq_mul] at hconv
  have hcomb : w * (a / w) + (1 - w) * (b / (1 - w)) = a + b := by
    rw [mul_div_cancel₀ _ hw_pos.ne', mul_div_cancel₀ _ h1w_pos.ne']
  have hterm1 : w * (a / w) ^ τ = c * a ^ τ := by
    calc w * (a / w) ^ τ = (w / w ^ τ) * a ^ τ := by rw [Real.div_rpow ha hw_pos.le]; ring
      _ = c * a ^ τ := by
          nth_rw 1 [← Real.rpow_one w]
          rw [← Real.rpow_sub hw_pos]
          dsimp only [w]
          rw [← Real.rpow_mul hc0.le,
            show (-(1 : ℝ) / (τ - 1)) * (1 - τ) = 1 by field_simp [hτ1.ne']; ring,
            Real.rpow_one]
  have hterm2 : (1 - w) * (b / (1 - w)) ^ τ = (1 - w) ^ (1 - τ) * b ^ τ := by
    calc (1 - w) * (b / (1 - w)) ^ τ = ((1 - w) / (1 - w) ^ τ) * b ^ τ := by
          rw [Real.div_rpow hb h1w_pos.le]; ring
      _ = (1 - w) ^ (1 - τ) * b ^ τ := by
          nth_rw 1 [← Real.rpow_one (1 - w)]; rw [← Real.rpow_sub h1w_pos 1 τ]
  rwa [hcomb, hterm1, hterm2] at hconv

/-- **Quantitative weighted triangle inequality** for `(|a| + |b|) ^ τ` (`1 < τ`, `1 < c`). -/
theorem abs_add_abs_rpow_le_weighted {τ c : ℝ} (hτ : 1 < τ) (hc : 1 < c) (a b : ℝ) :
    (|a| + |b|) ^ τ ≤ c * |a| ^ τ + (1 - c ^ (-(1 : ℝ) / (τ - 1))) ^ (1 - τ) * |b| ^ τ :=
  add_rpow_le_weighted hτ hc (abs_nonneg a) (abs_nonneg b)

/-- **Quantitative weighted triangle inequality** for `|a + b| ^ τ` (`1 < τ`, `1 < c`). -/
theorem abs_add_rpow_le_weighted {τ c : ℝ} (hτ : 1 < τ) (hc : 1 < c) (a b : ℝ) :
    |a + b| ^ τ ≤ c * |a| ^ τ + (1 - c ^ (-(1 : ℝ) / (τ - 1))) ^ (1 - τ) * |b| ^ τ :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (zero_lt_one.trans hτ).le).trans
    (abs_add_abs_rpow_le_weighted hτ hc a b)

/-- Nontrivial equality witness for `PaperLib.Real.abs_add_abs_rpow_le_weighted` at
`τ = 2, c = 2, a = b = 1` where both sides equal `4` and the complementary weight equals `2`. -/
private theorem add_rpow_le_weighted_witness :
    (|(1 : ℝ)| + |(1 : ℝ)|) ^ (2 : ℝ) = 4 ∧
      (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 : ℝ) - 1))) ^ (1 - (2 : ℝ)) = 2 ∧
      (2 : ℝ) * |(1 : ℝ)| ^ (2 : ℝ) +
        (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 : ℝ) - 1))) ^ (1 - (2 : ℝ)) * |(1 : ℝ)| ^ (2 : ℝ) = 4 := by
  have hw1 : (2 : ℝ) ^ (-(1 : ℝ) / ((2 : ℝ) - 1)) = 1 / 2 := by
    rw [show -(1 : ℝ) / ((2 : ℝ) - 1) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have hw : (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 : ℝ) - 1))) ^ (1 - (2 : ℝ)) = 2 := by
    rw [hw1, show (1 : ℝ) - 2 = -1 by norm_num, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
      Real.rpow_neg_one, inv_inv]
  exact ⟨by norm_num, hw, by rw [hw]; norm_num⟩

/-- Sharpness counterexample showing `1 < c` in `PaperLib.Real.add_rpow_le_weighted` cannot be
relaxed to `c ≤ 1` (in particular not to `c < 1`). -/
theorem not_add_rpow_le_weighted_of_le_one {τ c : ℝ} (hτ : 1 < τ) (hc : c ≤ 1) (C : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ c * a ^ τ + C * b ^ τ < (a + b) ^ τ := by
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  set M : ℝ := max C 0 / τ + 1
  have hM : 0 < M := by positivity
  set a : ℝ := M ^ (1 / (τ - 1))
  have ha : 0 < a := Real.rpow_pos_of_pos hM _
  have ha_pow : a ^ (τ - 1) = M := by
    rw [← Real.rpow_mul hM.le, one_div_mul_cancel hτ1.ne', Real.rpow_one]
  have ha_bern : a ^ τ + τ * a ^ (τ - 1) < (a + 1) ^ τ := by
    have hbern := one_add_mul_self_lt_rpow_one_add
      ((by norm_num : (-1 : ℝ) ≤ 0).trans (inv_nonneg.mpr ha.le)) (inv_ne_zero ha.ne') hτ
    have hmul := mul_lt_mul_of_pos_left hbern (Real.rpow_pos_of_pos ha τ)
    have hadd : a ^ τ * (1 + a⁻¹) ^ τ = (a + 1) ^ τ := by
      rw [← Real.mul_rpow ha.le (by positivity), mul_add, mul_one, mul_inv_cancel₀ ha.ne']
    have hsub : a ^ τ * (1 + τ * a⁻¹) = a ^ τ + τ * a ^ (τ - 1) := by
      rw [mul_add, mul_one, Real.rpow_sub ha, Real.rpow_one]; ring
    linarith
  have hC_lt : C < τ * a ^ (τ - 1) := by
    rw [ha_pow]
    have hτM : τ * M = max C 0 + τ := by
      simp only [M, mul_add, mul_div_cancel₀ _ hτ0.ne', mul_one]
    linarith [le_max_left C 0]
  have hca : c * a ^ τ ≤ a ^ τ := by
    have haτ0 : 0 ≤ a ^ τ := Real.rpow_nonneg ha.le τ
    nlinarith
  refine ⟨a, 1, ha, one_pos, ?_⟩
  simp only [Real.one_rpow, mul_one]; linarith

end PaperLib.Real

namespace PaperLib.ENNReal

/-- **Quantitative weighted triangle inequality** in `ℝ≥0∞` for `1 < τ`, `1 < c`. -/
theorem add_rpow_le_weighted (a b : ℝ≥0∞) {τ : ℝ} {c : ℝ≥0∞} (hτ : 1 < τ) (hc : 1 < c) :
    (a + b) ^ τ ≤ c * a ^ τ + (1 - c ^ (-(1 : ℝ) / (τ - 1))) ^ (1 - τ) * b ^ τ := by
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hexp_neg : -(1 : ℝ) / (τ - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hτ1
  rcases eq_or_ne c ⊤ with rfl | hctop
  · rw [ENNReal.top_rpow_of_neg hexp_neg, tsub_zero, ENNReal.one_rpow, one_mul]
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [ENNReal.zero_rpow_of_pos hτ0]
    · have haτ : a ^ τ ≠ 0 := (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr ha0) hτ0.le).ne'
      rw [ENNReal.top_mul haτ, top_add]; exact le_top
  · set w : ℝ≥0∞ := c ^ (-(1 : ℝ) / (τ - 1))
    have hw0 : w ≠ 0 := (ENNReal.rpow_pos (zero_lt_one.trans hc) hctop).ne'
    have hw_lt : w < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg hc hexp_neg
    have hw_top : w ≠ ⊤ := (hw_lt.trans ENNReal.one_lt_top).ne
    have h1w0 : 1 - w ≠ 0 := (tsub_pos_of_lt hw_lt).ne'
    have h1w_top : 1 - w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hmean := ENNReal.rpow_arith_mean_le_arith_mean2_rpow w (1 - w) (a / w) (b / (1 - w))
      (add_tsub_cancel_of_le hw_lt.le) hτ.le
    have hmul_div : ∀ {u x : ℝ≥0∞}, u ≠ 0 → u ≠ ⊤ → u * (x / u) = x := fun hu0 hutop ↦ by
      rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hu0 hutop, one_mul]
    have hmul_rpow_div : ∀ {u x : ℝ≥0∞}, u ≠ 0 → u ≠ ⊤ →
        u * (x / u) ^ τ = u ^ (1 - τ) * x ^ τ := fun {u x} hu0 hutop ↦ by
      rw [ENNReal.div_rpow_of_nonneg _ _ hτ0.le, ENNReal.div_eq_inv_mul, ← ENNReal.rpow_neg,
        ← mul_assoc]
      congr 1
      calc u * u ^ (-τ) = u ^ (1 : ℝ) * u ^ (-τ) := by rw [ENNReal.rpow_one]
        _ = u ^ (1 + -τ) := (ENNReal.rpow_add _ _ hu0 hutop).symm
        _ = u ^ (1 - τ) := by rw [sub_eq_add_neg]
    have hwc : w ^ (1 - τ) = c := by
      rw [← ENNReal.rpow_mul, show -(1 : ℝ) / (τ - 1) * (1 - τ) = 1 by
        field_simp [hτ1.ne']; ring, ENNReal.rpow_one]
    rwa [hmul_div hw0 hw_top, hmul_div h1w0 h1w_top, hmul_rpow_div hw0 hw_top,
      hmul_rpow_div h1w0 h1w_top, hwc] at hmean

/-- **Quantitative weighted triangle inequality** in `ℝ≥0∞` with real parameter `1 < c`. -/
theorem add_rpow_le_weighted_ofReal (a b : ℝ≥0∞) {τ c : ℝ} (hτ : 1 < τ) (hc : 1 < c) :
    (a + b) ^ τ ≤ ENNReal.ofReal c * a ^ τ +
      ENNReal.ofReal ((1 - c ^ (-(1 : ℝ) / (τ - 1))) ^ (1 - τ)) * b ^ τ := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hw_pos : 0 < c ^ (-(1 : ℝ) / (τ - 1)) := Real.rpow_pos_of_pos hc0 _
  have h1w_pos : 0 < 1 - c ^ (-(1 : ℝ) / (τ - 1)) :=
    sub_pos.mpr (Real.rpow_neg_one_div_sub_one_lt_one hτ hc)
  have h_enn := add_rpow_le_weighted a b hτ (ENNReal.one_lt_ofReal.mpr hc)
  rwa [ENNReal.ofReal_rpow_of_pos hc0, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ hw_pos.le, ENNReal.ofReal_rpow_of_pos h1w_pos] at h_enn

end PaperLib.ENNReal

/-! ### 2. Arbitrary-base dyadic level-set sum inequality -/

namespace PaperLib.ENNReal

private lemma ofReal_zpow_of_pos {T : ℝ} (hT : 0 < T) (i : ℤ) :
    ENNReal.ofReal (T ^ i) = (ENNReal.ofReal T) ^ i := by
  rw [← Real.rpow_intCast, ← ENNReal.rpow_intCast, ENNReal.ofReal_rpow_of_pos hT]

private lemma tsum_ite_lt_ofReal_pow {T : ℝ} (hT : 1 < T) (N : ℤ) :
    (∑' i : ℤ, if i < N then ENNReal.ofReal (T ^ i) else 0) =
      ENNReal.ofReal ((T - 1)⁻¹ * T ^ N) := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hT1 : 0 < T - 1 := sub_pos.mpr hT
  have hTop : ENNReal.ofReal T ≠ ⊤ := ENNReal.ofReal_ne_top
  have hTne0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT0).ne'
  let f : ℕ → ℤ := fun k ↦ N - 1 - (k : ℤ)
  have hbij :
      (∑' i : ℤ, if i < N then ENNReal.ofReal (T ^ i) else 0) =
        ∑' k : ℕ, (ENNReal.ofReal T) ^ (f k) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ f k.1) ?_ ?_ ?_
    · intro k₁ k₂ h; dsimp only [f] at h
      exact Subtype.ext (Nat.cast_injective (show (k₁.1 : ℤ) = (k₂.1 : ℤ) by omega))
    · intro i hi
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
      refine ⟨⟨(N - 1 - i).toNat, ?_⟩, ?_⟩
      · simp only [Function.mem_support, ne_eq]; rw [← ENNReal.rpow_intCast]
        exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hT0) hTop).ne'
      · dsimp only [f]; rw [Int.toNat_of_nonneg (by omega)]; ring
    · intro k; simp [show f k.1 < N by dsimp only [f]; omega, ofReal_zpow_of_pos hT0]
  have hterm : ∀ k : ℕ, (ENNReal.ofReal T) ^ (f k) =
      (ENNReal.ofReal T) ^ (N - 1) * (ENNReal.ofReal T⁻¹) ^ k := fun k ↦ by
    have hexp : ((f k : ℤ) : ℝ) = ((N - 1 : ℤ) : ℝ) + (k : ℝ) * (-1 : ℝ) := by
      dsimp only [f]; push_cast; ring
    rw [← ENNReal.rpow_intCast, hexp, ENNReal.rpow_add _ _ hTne0 hTop, ENNReal.rpow_intCast,
      ENNReal.rpow_mul, ENNReal.rpow_neg_one, ENNReal.ofReal_inv_of_pos hT0, ENNReal.rpow_natCast,
      ENNReal.inv_pow]
  rw [hbij]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1T : 0 < 1 - T⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hT)
  rw [← ofReal_zpow_of_pos hT0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_inv_of_pos h1T, ← ENNReal.ofReal_mul (zpow_nonneg hT0.le _)]
  congr 1; rw [zpow_sub_one₀ hT0.ne']; field_simp [hT0.ne', hT1.ne']

/-- Finiteness of `∑' i : ℤ, (a i) ^ θ * ENNReal.ofReal (T ^ i)` in `ℝ≥0∞` (`1 < T`, `0 < θ`,
bounded `a`, `hzero`). -/
theorem tsum_rpow_mul_pow_ne_top {T θ : ℝ} (hT : 1 < T) (hθ : 0 < θ) {a : ℤ → ℝ≥0∞} {N : ℤ}
    (hM : ∃ M < ⊤, ∀ i, a i ≤ M) (hzero : ∀ i ≥ N, a i = 0) :
    (∑' i : ℤ, (a i) ^ θ * ENNReal.ofReal (T ^ i)) ≠ ⊤ := by
  obtain ⟨M, hMlt, hMle⟩ := hM
  have hle : (∑' i : ℤ, (a i) ^ θ * ENNReal.ofReal (T ^ i)) ≤
      M ^ θ * ∑' i : ℤ, if i < N then ENNReal.ofReal (T ^ i) else 0 := by
    rw [← ENNReal.tsum_mul_left]
    refine _root_.tsum_le_tsum fun i ↦ ?_
    by_cases hi : i < N
    · simp only [hi, ↓reduceIte]; gcongr; exact hMle i
    · simp [hi, hzero i (not_lt.mp hi), ENNReal.zero_rpow_of_pos hθ]
  refine ne_top_of_le_ne_top ?_ hle
  rw [tsum_ite_lt_ofReal_pow hT N]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ.le hMlt.ne) ENNReal.ofReal_ne_top

/-- **Arbitrary-base dyadic level-set sum inequality** (`i + 1` form) in `ℝ≥0∞` (`1 < T`,
`0 < θ < 1`). -/
theorem tsum_rpow_mul_pow_le_shifted {T θ : ℝ} (hT : 1 < T) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {a : ℤ → ℝ≥0∞} {N : ℤ} (hM : ∃ M < ⊤, ∀ i, a i ≤ M) (hanti : Antitone a)
    (hzero : ∀ i ≥ N, a i = 0) :
    ∑' i : ℤ, (a i) ^ θ * ENNReal.ofReal (T ^ i) ≤
      ENNReal.ofReal (T ^ θ⁻¹) *
        ∑' i : ℤ, if a i ≠ 0 then
          a (i + 1) * (a i) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ i)
        else 0 := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set S : ℝ≥0∞ := ∑' i : ℤ, (a i) ^ θ * ENNReal.ofReal (T ^ i)
  set U : ℝ≥0∞ := ∑' i : ℤ, if a i ≠ 0 then
    a (i + 1) * (a i) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ i)
  else 0
  rcases eq_or_ne S 0 with hS0 | hS0
  · rw [hS0]; exact bot_le
  have hStop : S ≠ ⊤ := tsum_rpow_mul_pow_ne_top hT hθ0 hM hzero
  obtain ⟨M, hMlt, hMle⟩ := hM
  have hshift : S = ENNReal.ofReal T * ∑' i : ℤ, (a (i + 1)) ^ θ * ENNReal.ofReal (T ^ i) := by
    calc S = ∑' i : ℤ, (a (i + 1)) ^ θ * ENNReal.ofReal (T ^ (i + 1)) :=
            ((Equiv.addRight (1 : ℤ)).tsum_eq
              fun i ↦ (a i) ^ θ * ENNReal.ofReal (T ^ i)).symm
      _ = ∑' i : ℤ, ENNReal.ofReal T * ((a (i + 1)) ^ θ * ENNReal.ofReal (T ^ i)) := by
            congr 1 with i; rw [zpow_add_one₀ hT0.ne', ENNReal.ofReal_mul (zpow_nonneg hT0.le _)]
            ring
      _ = ENNReal.ofReal T * ∑' i : ℤ, (a (i + 1)) ^ θ * ENNReal.ofReal (T ^ i) :=
            ENNReal.tsum_mul_left
  let x : ℤ → ℝ≥0∞ := fun i ↦ if a i ≠ 0 then
    a (i + 1) * (a i) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ i)
  else 0
  let y : ℤ → ℝ≥0∞ := fun i ↦ (a i) ^ θ * ENNReal.ofReal (T ^ i)
  have hfactor : ∀ i : ℤ, (a (i + 1)) ^ θ * ENNReal.ofReal (T ^ i) =
      x i ^ θ * y i ^ (1 - θ) := fun i ↦ by
    by_cases hai : a i = 0
    · have hai1 : a (i + 1) = 0 :=
        le_antisymm ((hanti (by omega : i ≤ i + 1)).trans_eq hai) bot_le
      simp [x, hai, hai1, ENNReal.zero_rpow_of_pos hθ0]
    · have haitop : a i ≠ ⊤ := ne_top_of_le_ne_top hMlt.ne (hMle i)
      simp only [x, y, ne_eq, hai, not_false_eq_true, ↓reduceIte, ofReal_zpow_of_pos hT0]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ENNReal.mul_rpow_of_nonneg _ _ hθ0.le,
        ENNReal.mul_rpow_of_nonneg _ _ h1θ.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_intCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have hTne0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT0).ne'
      calc a (i + 1) ^ θ * (ENNReal.ofReal T) ^ (i : ℝ)
          = (a i ^ (-(1 - θ) * θ) * a i ^ (θ * (1 - θ))) * a (i + 1) ^ θ *
              ((ENNReal.ofReal T) ^ ((i : ℝ) * θ) * (ENNReal.ofReal T) ^ ((i : ℝ) * (1 - θ))) := by
            rw [← ENNReal.rpow_add _ _ hai haitop, show -(1 - θ) * θ + θ * (1 - θ) = 0 by ring,
              ENNReal.rpow_zero, one_mul, ← ENNReal.rpow_add _ _ hTne0 ENNReal.ofReal_ne_top,
              show (i : ℝ) * θ + (i : ℝ) * (1 - θ) = (i : ℝ) by ring]
        _ = _ := by ring
  have hholder : S ≤ (ENNReal.ofReal T * U ^ θ) * S ^ (1 - θ) := by
    conv_lhs => rw [hshift]
    calc ENNReal.ofReal T * ∑' i : ℤ, (a (i + 1)) ^ θ * ENNReal.ofReal (T ^ i)
        = ENNReal.ofReal T * ∑' i : ℤ, x i ^ θ * y i ^ (1 - θ) := by
            congr 1; exact tsum_congr hfactor
      _ ≤ ENNReal.ofReal T * (U ^ θ * S ^ (1 - θ)) := by
            gcongr; exact ENNReal.tsum_rpow_mul_rpow_le x y hθ0.le h1θ.le (by linarith)
      _ = (ENNReal.ofReal T * U ^ θ) * S ^ (1 - θ) := by ring
  have hS_split : S = S ^ θ * S ^ (1 - θ) := by
    rw [← ENNReal.rpow_add _ _ hS0 hStop, add_sub_cancel, ENNReal.rpow_one]
  have hS1θ_ne0 : S ^ (1 - θ) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS0) hStop).ne'
  have hS1θ_netop : S ^ (1 - θ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg h1θ.le hStop
  have hSθ_le : S ^ θ ≤ ENNReal.ofReal T * U ^ θ := by
    calc S ^ θ = S ^ θ * S ^ (1 - θ) * (S ^ (1 - θ))⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hS1θ_ne0 hS1θ_netop, mul_one]
      _ = S * (S ^ (1 - θ))⁻¹ := by rw [← hS_split]
      _ ≤ (ENNReal.ofReal T * U ^ θ) * S ^ (1 - θ) * (S ^ (1 - θ))⁻¹ := by gcongr
      _ = ENNReal.ofReal T * U ^ θ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hS1θ_ne0 hS1θ_netop, mul_one]
  have hrpow := ENNReal.rpow_le_rpow hSθ_le (inv_nonneg.mpr hθ0.le)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hθ0.le),
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hθ0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hT0] at hrpow

private lemma tsum_shifted_eq_inv_mul_prev {T θ : ℝ} (hT : 0 < T) (a : ℤ → ℝ≥0∞) :
    (∑' i : ℤ, if a i ≠ 0 then
        a (i + 1) * (a i) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ i)
      else 0) =
      ENNReal.ofReal T⁻¹ *
        ∑' i : ℤ, if a (i - 1) ≠ 0 then
          a i * (a (i - 1)) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ i)
        else 0 := by
  rw [← ENNReal.tsum_mul_left, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
  congr 1 with i; simp only [Equiv.subRight_apply, sub_add_cancel]
  split_ifs
  · rw [zpow_sub_one₀ hT.ne', ENNReal.ofReal_mul (zpow_nonneg hT.le _)]; ring
  · simp

/-- Re-indexed (`i - 1` form) **arbitrary-base dyadic level-set sum inequality** in `ℝ≥0∞`. -/
theorem tsum_rpow_mul_pow_le_prev {T θ : ℝ} (hT : 1 < T) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {a : ℤ → ℝ≥0∞} {N : ℤ} (hM : ∃ M < ⊤, ∀ i, a i ≤ M) (hanti : Antitone a)
    (hzero : ∀ i ≥ N, a i = 0) :
    ∑' i : ℤ, (a i) ^ θ * ENNReal.ofReal (T ^ i) ≤
      ENNReal.ofReal (T ^ (θ⁻¹ - 1)) *
        ∑' i : ℤ, if a (i - 1) ≠ 0 then
          a i * (a (i - 1)) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ i)
        else 0 := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  refine (tsum_rpow_mul_pow_le_shifted hT hθ0 hθ1 hM hanti hzero).trans_eq ?_
  rw [tsum_shifted_eq_inv_mul_prev hT0 a, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hT0.le _),
    ← Real.rpow_neg_one T, ← Real.rpow_add hT0, ← sub_eq_add_neg θ⁻¹ 1]

/-- Extended (`0 < T`) **arbitrary-base dyadic level-set sum inequality** (`i + 1` form) in
`ℝ≥0∞` assuming the upper cutoff only when `1 < T`. -/
theorem tsum_rpow_mul_pow_le_shifted_of_pos {T θ : ℝ} (hT : 0 < T) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {a : ℤ → ℝ≥0∞} {N : ℤ} (hM : ∃ M < ⊤, ∀ i, a i ≤ M) (hanti : Antitone a)
    (hzero : 1 < T → ∀ i ≥ N, a i = 0) :
    ∑' i : ℤ, (a i) ^ θ * ENNReal.ofReal (T ^ i) ≤
      ENNReal.ofReal (T ^ θ⁻¹) *
        ∑' i : ℤ, if a i ≠ 0 then
          a (i + 1) * (a i) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ i)
        else 0 := by
  by_cases h1T : 1 < T
  · exact tsum_rpow_mul_pow_le_shifted h1T hθ0 hθ1 hM hanti (hzero h1T)
  · have hTle : T ≤ 1 := not_lt.mp h1T
    by_cases ha0 : ∀ i : ℤ, a i = 0
    · simp [ha0, ENNReal.zero_rpow_of_pos hθ0]
    · push Not at ha0; obtain ⟨k, hk⟩ := ha0
      let k₀ : ℤ := min k 0
      have hak₀_ne0 : a k₀ ≠ 0 := fun h ↦
        hk (le_antisymm ((hanti (min_le_left k 0)).trans_eq h) bot_le)
      obtain ⟨M, hMlt, hMle⟩ := hM
      have hM0 : M ≠ 0 := fun h ↦ hak₀_ne0 (le_antisymm ((hMle k₀).trans_eq h) bot_le)
      let c : ℝ≥0∞ := a k₀ * M ^ (-(1 - θ))
      have hc_ne0 : c ≠ 0 :=
        mul_ne_zero hak₀_ne0 (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hM0) hMlt.ne).ne'
      let g : ℕ → ℤ := fun m ↦ k₀ - 1 - (m : ℤ)
      have hg_inj : Function.Injective g := fun m₁ m₂ h ↦ by dsimp only [g] at h; omega
      have hterm_ge : ∀ m : ℕ, c ≤
          if a (g m) ≠ 0 then
            a (g m + 1) * (a (g m)) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ g m)
          else 0 := fun m ↦ by
        have hgm_le : g m ≤ k₀ := by dsimp only [g]; omega
        have hne0 : a (g m) ≠ 0 := fun h ↦
          hak₀_ne0 (le_antisymm ((hanti hgm_le).trans_eq h) bot_le)
        have ha1 : a k₀ ≤ a (g m + 1) := hanti (by dsimp only [g]; omega)
        have harpow : M ^ (-(1 - θ)) ≤ (a (g m)) ^ (-(1 - θ)) := by
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
          exact ENNReal.rpow_le_rpow (hMle (g m)) (sub_pos.mpr hθ1).le
        have hTge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (T ^ g m) := by
          rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_; rw [← Real.rpow_intCast]
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hTle
            (Int.cast_nonpos.mpr (hgm_le.trans (min_le_right k 0)))
        simp only [ne_eq, hne0, not_false_eq_true, ↓reduceIte]
        calc c = a k₀ * M ^ (-(1 - θ)) * 1 := (mul_one _).symm
          _ ≤ a (g m + 1) * (a (g m)) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ g m) := by gcongr
      have htop :
          (∑' i : ℤ, if a i ≠ 0 then
            a (i + 1) * (a i) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ i)
          else 0) = ⊤ := by
        let rhsTerm : ℤ → ℝ≥0∞ := fun i ↦ if a i ≠ 0 then
          a (i + 1) * (a i) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ i) else 0
        refine top_unique ?_
        calc ⊤ = ∑' _ : ℕ, c := (ENNReal.tsum_const_eq_top_of_ne_zero hc_ne0).symm
          _ ≤ ∑' m : ℕ, rhsTerm (g m) := _root_.tsum_le_tsum hterm_ge
          _ ≤ ∑' i : ℤ, rhsTerm i := _root_.tsum_comp_le_tsum_of_injective hg_inj rhsTerm
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne']
      exact le_top

/-- Extended (`0 < T`) re-indexed (`i - 1` form) **arbitrary-base dyadic level-set sum
inequality** in `ℝ≥0∞`. -/
theorem tsum_rpow_mul_pow_le_prev_of_pos {T θ : ℝ} (hT : 0 < T) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {a : ℤ → ℝ≥0∞} {N : ℤ} (hM : ∃ M < ⊤, ∀ i, a i ≤ M) (hanti : Antitone a)
    (hzero : 1 < T → ∀ i ≥ N, a i = 0) :
    ∑' i : ℤ, (a i) ^ θ * ENNReal.ofReal (T ^ i) ≤
      ENNReal.ofReal (T ^ (θ⁻¹ - 1)) *
        ∑' i : ℤ, if a (i - 1) ≠ 0 then
          a i * (a (i - 1)) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ i)
        else 0 := by
  refine (tsum_rpow_mul_pow_le_shifted_of_pos hT hθ0 hθ1 hM hanti hzero).trans_eq ?_
  rw [tsum_shifted_eq_inv_mul_prev hT a, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _),
    ← Real.rpow_neg_one T, ← Real.rpow_add hT, ← sub_eq_add_neg θ⁻¹ 1]

end PaperLib.ENNReal

namespace PaperLib.Real

private lemma summable_ite_le_pow {r : ℝ} (hr : 1 < r) (M : ℤ) :
    Summable fun i : ℤ ↦ if i ≤ M then r ^ i else 0 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hne : (∑' i : ℤ, ENNReal.ofReal (if i ≤ M then r ^ i else 0)) ≠ ⊤ := by
    have heq : (fun i : ℤ ↦ ENNReal.ofReal (if i ≤ M then r ^ i else 0)) =
        fun i : ℤ ↦ if i < M + 1 then ENNReal.ofReal (r ^ i) else 0 := by
      ext i; by_cases hi : i ≤ M
      · simp [hi, show i < M + 1 by omega]
      · simp [hi, show ¬ i < M + 1 by omega]
    simp_rw [heq, ENNReal.tsum_ite_lt_ofReal_pow hr (M + 1)]
    exact ENNReal.ofReal_ne_top
  refine (ENNReal.summable_toReal hne).congr fun i ↦ ENNReal.toReal_ofReal ?_
  split_ifs; exacts [zpow_nonneg hr0.le _, le_rfl]

private lemma tsum_ite_le_pow {r : ℝ} (hr : 1 < r) (M : ℤ) :
    (∑' i : ℤ, if i ≤ M then r ^ i else 0) = (1 - r⁻¹)⁻¹ * r ^ M := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1r : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  have h_enn := ENNReal.tsum_ite_lt_ofReal_pow hr (M + 1)
  have heq : (fun i : ℤ ↦ if i < M + 1 then ENNReal.ofReal (r ^ i) else 0) =
      fun i : ℤ ↦ ENNReal.ofReal (if i ≤ M then r ^ i else 0) := by
    ext i; by_cases hi : i ≤ M
    · simp [hi, show i < M + 1 by omega]
    · simp [hi, show ¬ i < M + 1 by omega]
  have hnn : ∀ i : ℤ, 0 ≤ if i ≤ M then r ^ i else 0 := fun i ↦ by
    split_ifs; exacts [zpow_nonneg hr0.le _, le_rfl]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hnn (summable_ite_le_pow hr M)] at h_enn
  have heq_r : (r - 1)⁻¹ * r ^ (M + 1) = (1 - r⁻¹)⁻¹ * r ^ M := by
    rw [zpow_add_one₀ hr0.ne']; field_simp [hr0.ne', (sub_pos.mpr hr).ne', h1r.ne']
  rw [heq_r] at h_enn
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn)
    (mul_nonneg (inv_nonneg.mpr h1r.le) (zpow_nonneg hr0.le _))).mp h_enn

private lemma ofReal_rpow_mul_pow_eq {T θ : ℝ} (hθ : 0 < θ) {a : ℤ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (i : ℤ) :
    ENNReal.ofReal (a i ^ θ * T ^ i) = (ENNReal.ofReal (a i)) ^ θ * ENNReal.ofReal (T ^ i) := by
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (ha i) _), ENNReal.ofReal_rpow_of_nonneg (ha i) hθ.le]

private lemma ofReal_rpow_mul_pow_shifted_eq {T θ : ℝ} {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ℤ) :
    ENNReal.ofReal (if a i ≠ 0 then a (i + 1) * a i ^ (-(1 - θ)) * T ^ i else 0) =
      if ENNReal.ofReal (a i) ≠ 0 then
        ENNReal.ofReal (a (i + 1)) * (ENNReal.ofReal (a i)) ^ (-(1 - θ)) * ENNReal.ofReal (T ^ i)
      else 0 := by
  by_cases hai : a i = 0
  · simp [hai]
  · have hai_pos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hai)
    have hof_ne : ENNReal.ofReal (a i) ≠ 0 := (ENNReal.ofReal_pos.mpr hai_pos).ne'
    simp only [ne_eq, hai, hof_ne, not_false_eq_true, ↓reduceIte]
    rw [ENNReal.ofReal_mul (mul_nonneg (ha (i + 1)) (Real.rpow_nonneg (ha i) _)),
      ENNReal.ofReal_mul (ha (i + 1)), ENNReal.ofReal_rpow_of_pos hai_pos]

/-- Summability of `i ↦ a i ^ θ * T ^ i` in `ℝ`. -/
theorem summable_rpow_mul_pow {T θ : ℝ} (hT : 1 < T) (hθ : 0 < θ) {a : ℤ → ℝ} {N : ℤ}
    (ha : ∀ i, 0 ≤ a i) (hM : ∃ M, ∀ i, a i ≤ M) (hzero : ∀ i ≥ N, a i = 0) :
    Summable fun i : ℤ ↦ a i ^ θ * T ^ i := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  obtain ⟨M, hMle⟩ := hM
  have hne : (∑' i : ℤ, ENNReal.ofReal (a i ^ θ * T ^ i)) ≠ ⊤ := by
    simp_rw [ofReal_rpow_mul_pow_eq hθ ha]
    exact ENNReal.tsum_rpow_mul_pow_ne_top (N := N) hT hθ
      ⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, fun i ↦ ENNReal.ofReal_le_ofReal (hMle i)⟩
      (fun i hi ↦ by simp [hzero i hi])
  refine (ENNReal.summable_toReal hne).congr fun i ↦ ENNReal.toReal_ofReal ?_
  exact mul_nonneg (Real.rpow_nonneg (ha i) _) (zpow_nonneg hT0.le _)

/-- Summability of the shifted right-hand dyadic level-set series in `ℝ`. -/
theorem summable_rpow_mul_pow_shifted {T θ : ℝ} (hT : 1 < T) (hθ : 0 < θ) {a : ℤ → ℝ} {N : ℤ}
    (ha : ∀ i, 0 ≤ a i) (hM : ∃ M, ∀ i, a i ≤ M) (hanti : Antitone a)
    (hzero : ∀ i ≥ N, a i = 0) :
    Summable fun i : ℤ ↦ if a i ≠ 0 then a (i + 1) * a i ^ (-(1 - θ)) * T ^ i else 0 := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
    (summable_rpow_mul_pow hT hθ ha hM hzero)
  · split_ifs
    · exact mul_nonneg (mul_nonneg (ha (i + 1)) (Real.rpow_nonneg (ha i) _))
        (zpow_nonneg hT0.le _)
    · exact le_rfl
  · by_cases hai : a i = 0
    · simp only [ne_eq, hai, not_true_eq_false, ↓reduceIte]
      exact mul_nonneg (Real.rpow_nonneg le_rfl _) (zpow_nonneg hT0.le _)
    · have hai_pos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hai)
      simp only [ne_eq, hai, not_false_eq_true, ↓reduceIte]
      calc a (i + 1) * a i ^ (-(1 - θ)) * T ^ i
          ≤ a i * a i ^ (-(1 - θ)) * T ^ i := by gcongr; exact hanti (by omega : i ≤ i + 1)
        _ = a i ^ θ * T ^ i := by
            congr 1; nth_rw 1 [← Real.rpow_one (a i)]
            rw [← Real.rpow_add hai_pos]; congr 1; ring

/-- Summability of the re-indexed (`i - 1`) right-hand dyadic level-set series in `ℝ`. -/
theorem summable_rpow_mul_pow_prev {T θ : ℝ} (hT : 1 < T) (hθ : 0 < θ) {a : ℤ → ℝ} {N : ℤ}
    (ha : ∀ i, 0 ≤ a i) (hM : ∃ M, ∀ i, a i ≤ M) (hanti : Antitone a)
    (hzero : ∀ i ≥ N, a i = 0) :
    Summable fun i : ℤ ↦ if a (i - 1) ≠ 0 then a i * a (i - 1) ^ (-(1 - θ)) * T ^ i else 0 := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  refine ((summable_rpow_mul_pow_shifted hT hθ ha hM hanti hzero).mul_right T).comp_injective
    (Equiv.subRight (1 : ℤ)).injective |>.congr fun i ↦ ?_
  simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel]
  split_ifs
  · rw [zpow_sub_one₀ hT0.ne']; field_simp [hT0.ne']
  · simp

/-- **Arbitrary-base dyadic level-set sum inequality** (`i + 1` form) in `ℝ`. -/
theorem tsum_rpow_mul_pow_le_shifted {T θ : ℝ} (hT : 1 < T) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {a : ℤ → ℝ} {N : ℤ} (ha : ∀ i, 0 ≤ a i) (hM : ∃ M, ∀ i, a i ≤ M) (hanti : Antitone a)
    (hzero : ∀ i ≥ N, a i = 0) :
    ∑' i : ℤ, a i ^ θ * T ^ i ≤
      T ^ θ⁻¹ * ∑' i : ℤ, if a i ≠ 0 then a (i + 1) * a i ^ (-(1 - θ)) * T ^ i else 0 := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  obtain ⟨M, hMle⟩ := hM
  have h_enn := ENNReal.tsum_rpow_mul_pow_le_shifted (N := N) hT hθ0 hθ1
    ⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, fun i ↦ ENNReal.ofReal_le_ofReal (hMle i)⟩
    (fun _ _ hij ↦ ENNReal.ofReal_le_ofReal (hanti hij)) (fun i hi ↦ by simp [hzero i hi])
  have hlhs_nn : ∀ i : ℤ, 0 ≤ a i ^ θ * T ^ i := fun i ↦
    mul_nonneg (Real.rpow_nonneg (ha i) _) (zpow_nonneg hT0.le _)
  have hrhs_nn : ∀ i : ℤ, 0 ≤ if a i ≠ 0 then a (i + 1) * a i ^ (-(1 - θ)) * T ^ i else 0 :=
    fun i ↦ by
      split_ifs
      · exact mul_nonneg (mul_nonneg (ha (i + 1)) (Real.rpow_nonneg (ha i) _))
          (zpow_nonneg hT0.le _)
      · exact le_rfl
  simp_rw [← ofReal_rpow_mul_pow_eq hθ0 ha, ← ofReal_rpow_mul_pow_shifted_eq ha] at h_enn
  rw [← ENNReal.ofReal_tsum_of_nonneg hlhs_nn (summable_rpow_mul_pow hT hθ0 ha ⟨M, hMle⟩ hzero),
    ← ENNReal.ofReal_tsum_of_nonneg hrhs_nn
      (summable_rpow_mul_pow_shifted hT hθ0 ha ⟨M, hMle⟩ hanti hzero),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hT0.le _)] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hT0.le _) (tsum_nonneg hrhs_nn))).mp h_enn

/-- Re-indexed (`i - 1` form) **arbitrary-base dyadic level-set sum inequality** in `ℝ`. -/
theorem tsum_rpow_mul_pow_le_prev {T θ : ℝ} (hT : 1 < T) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {a : ℤ → ℝ} {N : ℤ} (ha : ∀ i, 0 ≤ a i) (hM : ∃ M, ∀ i, a i ≤ M) (hanti : Antitone a)
    (hzero : ∀ i ≥ N, a i = 0) :
    ∑' i : ℤ, a i ^ θ * T ^ i ≤
      T ^ (θ⁻¹ - 1) *
        ∑' i : ℤ, if a (i - 1) ≠ 0 then a i * a (i - 1) ^ (-(1 - θ)) * T ^ i else 0 := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  refine (tsum_rpow_mul_pow_le_shifted hT hθ0 hθ1 ha hM hanti hzero).trans_eq ?_
  have hshift :
      (∑' i : ℤ, if a i ≠ 0 then a (i + 1) * a i ^ (-(1 - θ)) * T ^ i else 0) =
      T⁻¹ * ∑' i : ℤ, if a (i - 1) ≠ 0 then a i * a (i - 1) ^ (-(1 - θ)) * T ^ i else 0 := by
    rw [← tsum_mul_left, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
    congr 1 with i; simp only [Equiv.subRight_apply, sub_add_cancel]
    split_ifs
    · rw [zpow_sub_one₀ hT0.ne']; ring
    · simp
  rw [hshift, ← mul_assoc, ← Real.rpow_neg_one T, ← Real.rpow_add hT0, ← sub_eq_add_neg θ⁻¹ 1]

/-- Nontrivial witness for the arbitrary-base dyadic level-set sum inequality at `T = 3, θ = 1/2`
evaluating the left-hand sum to `3 / 2` and the right-hand bound to `9 / 2`. -/
private theorem tsum_rpow_mul_pow_witness :
    let a : ℤ → ℝ := fun i ↦ if i ≤ 0 then 1 else 0
    (∀ i, 0 ≤ a i) ∧ (∃ M, ∀ i, a i ≤ M) ∧ Antitone a ∧ (∀ i ≥ (1 : ℤ), a i = 0) ∧
      (∑' i : ℤ, a i ^ (1 / 2 : ℝ) * (3 : ℝ) ^ i) = 3 / 2 ∧
      ((3 : ℝ) ^ ((1 / 2 : ℝ)⁻¹) *
        ∑' i : ℤ, if a i ≠ 0 then
          a (i + 1) * a i ^ (-(1 - (1 / 2 : ℝ))) * (3 : ℝ) ^ i
        else 0) = 9 / 2 := by
  intro a
  have hlhs : (∑' i : ℤ, a i ^ (1 / 2 : ℝ) * (3 : ℝ) ^ i) = 3 / 2 := by
    rw [show (fun i : ℤ ↦ a i ^ (1 / 2 : ℝ) * (3 : ℝ) ^ i) =
      fun i : ℤ ↦ if i ≤ 0 then (3 : ℝ) ^ i else 0 from by
        ext i; dsimp only [a]; split_ifs <;> simp,
      tsum_ite_le_pow (by norm_num : (1 : ℝ) < 3) 0]
    norm_num
  have hrhs : ((3 : ℝ) ^ ((1 / 2 : ℝ)⁻¹) *
      ∑' i : ℤ, if a i ≠ 0 then
        a (i + 1) * a i ^ (-(1 - (1 / 2 : ℝ))) * (3 : ℝ) ^ i
      else 0) = 9 / 2 := by
    rw [show (fun i : ℤ ↦ if a i ≠ 0 then
          a (i + 1) * a i ^ (-(1 - (1 / 2 : ℝ))) * (3 : ℝ) ^ i
        else 0) = fun i : ℤ ↦ if i ≤ -1 then (3 : ℝ) ^ i else 0 from by
        ext i; dsimp only [a]
        by_cases hi0 : i ≤ 0 <;> by_cases hi1 : i + 1 ≤ 0
        · simp [hi0, hi1, show i ≤ -1 by omega]
        · simp [hi0, hi1, show ¬ i ≤ -1 by omega]
        · omega
        · simp [hi0, show ¬ i ≤ -1 by omega],
      tsum_ite_le_pow (by norm_num : (1 : ℝ) < 3) (-1)]
    norm_num
  exact ⟨fun i ↦ by dsimp only [a]; split_ifs <;> norm_num,
    ⟨1, fun i ↦ by dsimp only [a]; split_ifs <;> norm_num⟩,
    fun i j hij ↦ by dsimp only [a]; split_ifs <;> first | omega | norm_num,
    fun i hi ↦ by dsimp only [a]; simp [show ¬ i ≤ 0 by omega], hlhs, hrhs⟩

end PaperLib.Real

/-! ### 3. Dyadic tail-sum domination -/

namespace PaperLib.ENNReal

/-- Equivalence between `∑' j : ℤ, if i ≤ j then d j else 0` and `∑' k : ℕ, d (i + k)` in
`ℝ≥0∞`. -/
theorem tsum_ite_ge_eq_tsum_nat_add (d : ℤ → ℝ≥0∞) (i : ℤ) :
    (∑' j : ℤ, if i ≤ j then d j else 0) = ∑' k : ℕ, d (i + (k : ℤ)) := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ i + (k.1 : ℤ)) ?_ ?_ ?_
  · intro k₁ k₂ h; exact Subtype.ext (Nat.cast_injective (add_left_cancel h))
  · intro j hj
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
    obtain ⟨hij, hdj⟩ := hj
    refine ⟨⟨(j - i).toNat, ?_⟩, ?_⟩
    · simp only [Function.mem_support, ne_eq]; rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel]
    · dsimp only; rw [Int.toNat_of_nonneg (by omega)]; ring
  · intro k; simp [show i ≤ i + (k.1 : ℤ) by omega]

/-- Any sequence `e : ℤ → ℝ≥0∞` given by tail sums `e i = ∑' j : ℤ, if i ≤ j then d j else 0` is
automatically non-increasing (`Antitone e`). -/
theorem antitone_of_eq_tsum_ite_ge {e d : ℤ → ℝ≥0∞}
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) :
    Antitone e := by
  intro i₁ i₂ hle; rw [he i₁, he i₂]
  refine _root_.tsum_le_tsum fun j ↦ ?_
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (hle.trans h2) h1
  · exact bot_le
  · exact le_rfl

/-- **Dyadic tail-sum domination** in `ℝ≥0∞` (base `1 < r`, `0 ≤ β`). -/
theorem tsum_dyadicTail_le {r β : ℝ} (hr : 1 < r) (hβ : 0 ≤ β) {e d : ℤ → ℝ≥0∞}
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) :
    ∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then ENNReal.ofReal (r ^ i) * (e (i - 1)) ^ (-β) * d j else 0
      else 0) ≤
      ENNReal.ofReal (r - 1)⁻¹ *
        ∑' i : ℤ, (if e (i - 1) ≠ 0 then
          ENNReal.ofReal (r ^ i) * (e (i - 1)) ^ (-β) * d i
        else 0) := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hanti : Antitone e := antitone_of_eq_tsum_ite_ge he
  have hrewrite :
      (∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then ENNReal.ofReal (r ^ i) * (e (i - 1)) ^ (-β) * d j else 0
      else 0)) =
      ∑' i : ℤ, ∑' j : ℤ, if e (i - 1) ≠ 0 ∧ i + 1 ≤ j then
        ENNReal.ofReal (r ^ i) * (e (i - 1)) ^ (-β) * d j else 0 := by
    congr 1 with i; by_cases hi : e (i - 1) = 0 <;> simp [hi]
  rw [hrewrite, _root_.tsum_comm, ← ENNReal.tsum_mul_left]
  refine _root_.tsum_le_tsum fun j ↦ ?_
  by_cases hdj : d j = 0
  · simp [hdj]
  · have hej : e (j - 1) ≠ 0 := by
      have hle : d j ≤ e (j - 1) := by
        rw [he (j - 1)]
        calc d j = if j - 1 ≤ j then d j else 0 := by simp
          _ ≤ ∑' m : ℤ, if j - 1 ≤ m then d m else 0 :=
              _root_.le_tsum (fun m ↦ if j - 1 ≤ m then d m else 0) j
      exact fun h ↦ hdj (le_antisymm (hle.trans_eq h) bot_le)
    have hterm : ∀ i : ℤ,
        (if e (i - 1) ≠ 0 ∧ i + 1 ≤ j then
          ENNReal.ofReal (r ^ i) * (e (i - 1)) ^ (-β) * d j else 0) ≤
        if i < j then ENNReal.ofReal (r ^ i) * ((e (j - 1)) ^ (-β) * d j) else 0 := fun i ↦ by
      by_cases hei : e (i - 1) = 0
      · simp [hei]
      · by_cases hij1 : i + 1 ≤ j
        · have hij : i < j := by omega
          have hrpow_le : (e (i - 1)) ^ (-β) ≤ (e (j - 1)) ^ (-β) := by
            rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
            exact ENNReal.rpow_le_rpow (hanti (by omega)) hβ
          simp only [ne_eq, hei, not_false_eq_true, hij1, and_self, ↓reduceIte, hij, mul_assoc]
          gcongr
        · simp [hei, hij1, show ¬ i < j by omega]
    calc (∑' i : ℤ, if e (i - 1) ≠ 0 ∧ i + 1 ≤ j then
            ENNReal.ofReal (r ^ i) * (e (i - 1)) ^ (-β) * d j else 0)
        ≤ ∑' i : ℤ, if i < j then ENNReal.ofReal (r ^ i) * ((e (j - 1)) ^ (-β) * d j) else 0 :=
          _root_.tsum_le_tsum hterm
      _ = (∑' i : ℤ, if i < j then ENNReal.ofReal (r ^ i) else 0) * ((e (j - 1)) ^ (-β) * d j) := by
          rw [← ENNReal.tsum_mul_right]; congr 1 with i; split_ifs <;> simp
      _ = ENNReal.ofReal (r - 1)⁻¹ *
            (if e (j - 1) ≠ 0 then ENNReal.ofReal (r ^ j) * (e (j - 1)) ^ (-β) * d j else 0) := by
          rw [tsum_ite_lt_ofReal_pow hr j]
          simp only [ne_eq, hej, not_false_eq_true, ↓reduceIte,
            ENNReal.ofReal_mul (inv_nonneg.mpr hr1.le)]
          ring

/-- Pointwise factorization of the inner tail sum in `ℝ≥0∞`. -/
theorem tsum_dyadicTail_eq_mul_succ (r β : ℝ) {e d : ℤ → ℝ≥0∞}
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) (i : ℤ) :
    (if e (i - 1) ≠ 0 then
      ∑' j : ℤ, if i + 1 ≤ j then ENNReal.ofReal (r ^ i) * (e (i - 1)) ^ (-β) * d j else 0
    else 0) =
      if e (i - 1) ≠ 0 then ENNReal.ofReal (r ^ i) * (e (i - 1)) ^ (-β) * e (i + 1) else 0 := by
  split_ifs with h
  · rw [he (i + 1), ← ENNReal.tsum_mul_left]; congr 1 with j; split_ifs <;> simp
  · rfl

/-- **Dyadic tail-sum domination** in `ℝ≥0∞` (base `1 < r`, `e (i + 1)` form). -/
theorem tsum_pow_mul_rpow_tail_le {r β : ℝ} (hr : 1 < r) (hβ : 0 ≤ β) {e d : ℤ → ℝ≥0∞}
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) :
    ∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ENNReal.ofReal (r ^ i) * (e (i - 1)) ^ (-β) * e (i + 1)
      else 0) ≤
      ENNReal.ofReal (r - 1)⁻¹ *
        ∑' i : ℤ, (if e (i - 1) ≠ 0 then
          ENNReal.ofReal (r ^ i) * (e (i - 1)) ^ (-β) * d i
        else 0) := by
  have h := tsum_dyadicTail_le hr hβ he
  simp_rw [tsum_dyadicTail_eq_mul_succ r β he] at h; exact h

/-- **Dyadic tail-sum domination** in `ℝ≥0∞` (power weight `T ^ (p * i)` with `1 < T`, `0 < p`). -/
theorem tsum_rpow_mul_dyadicTail_le {T p β : ℝ} (hT : 1 < T) (hp : 0 < p) (hβ : 0 ≤ β)
    {e d : ℤ → ℝ≥0∞} (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) :
    ∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then
          ENNReal.ofReal (T ^ (p * (i : ℝ))) * (e (i - 1)) ^ (-β) * d j
        else 0
      else 0) ≤
      ENNReal.ofReal (T ^ p - 1)⁻¹ *
        ∑' i : ℤ, (if e (i - 1) ≠ 0 then
          ENNReal.ofReal (T ^ (p * (i : ℝ))) * (e (i - 1)) ^ (-β) * d i
        else 0) := by
  simp_rw [fun i : ℤ ↦ Real.rpow_mul_intCast (zero_lt_one.trans hT).le p i]
  exact tsum_dyadicTail_le (Real.one_lt_rpow hT hp) hβ he

/-- **Dyadic tail-sum domination** in `ℝ≥0∞` (power weight `T ^ (p * i)`, `e (i + 1)` form). -/
theorem tsum_rpow_mul_tail_le {T p β : ℝ} (hT : 1 < T) (hp : 0 < p) (hβ : 0 ≤ β)
    {e d : ℤ → ℝ≥0∞} (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) :
    ∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ENNReal.ofReal (T ^ (p * (i : ℝ))) * (e (i - 1)) ^ (-β) * e (i + 1)
      else 0) ≤
      ENNReal.ofReal (T ^ p - 1)⁻¹ *
        ∑' i : ℤ, (if e (i - 1) ≠ 0 then
          ENNReal.ofReal (T ^ (p * (i : ℝ))) * (e (i - 1)) ^ (-β) * d i
        else 0) := by
  simp_rw [fun i : ℤ ↦ Real.rpow_mul_intCast (zero_lt_one.trans hT).le p i]
  exact tsum_pow_mul_rpow_tail_le (Real.one_lt_rpow hT hp) hβ he

end PaperLib.ENNReal

namespace PaperLib.Real

/-- Summability of `j ↦ if i ≤ j then d j else 0` when `d` vanishes for `j ≥ N`. -/
theorem summable_ite_ge_of_cutoff {d : ℤ → ℝ} {N : ℤ} (hzero : ∀ j ≥ N, d j = 0) (i : ℤ) :
    Summable fun j : ℤ ↦ if i ≤ j then d j else 0 := by
  refine summable_of_ne_finset_zero (s := Finset.Ico i N) fun j hj ↦ ?_
  rw [Finset.mem_Ico, not_and, not_lt] at hj
  by_cases hij : i ≤ j
  · simp [hij, hzero j (hj hij)]
  · simp [hij]

/-- Equivalence between `∑' j : ℤ, if i ≤ j then d j else 0` and `∑' k : ℕ, d (i + k)` in `ℝ`. -/
theorem tsum_ite_ge_eq_tsum_nat_add (d : ℤ → ℝ) (i : ℤ) :
    (∑' j : ℤ, if i ≤ j then d j else 0) = ∑' k : ℕ, d (i + (k : ℤ)) := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ i + (k.1 : ℤ)) ?_ ?_ ?_
  · intro k₁ k₂ h; exact Subtype.ext (Nat.cast_injective (add_left_cancel h))
  · intro j hj
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
    obtain ⟨hij, hdj⟩ := hj
    refine ⟨⟨(j - i).toNat, ?_⟩, ?_⟩
    · simp only [Function.mem_support, ne_eq]; rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel]
    · dsimp only; rw [Int.toNat_of_nonneg (by omega)]; ring
  · intro k; simp [show i ≤ i + (k.1 : ℤ) by omega]

/-- Any sequence `e : ℤ → ℝ` defined by summable nonnegative tail sums
`e i = ∑' j : ℤ, if i ≤ j then d j else 0` is automatically non-increasing (`Antitone e`). -/
theorem antitone_of_eq_tsum_ite_ge {e d : ℤ → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hsum : ∀ i : ℤ, Summable fun j : ℤ ↦ if i ≤ j then d j else 0)
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) :
    Antitone e := by
  intro i₁ i₂ hle; rw [he i₁, he i₂]
  refine (hsum i₂).tsum_le_tsum (fun j ↦ ?_) (hsum i₁)
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (hle.trans h2) h1
  · exact hd j
  · exact le_rfl

private lemma tail_nonneg {e d : ℤ → ℝ} (hd : ∀ j, 0 ≤ d j)
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) (i : ℤ) : 0 ≤ e i := by
  rw [he i]; exact tsum_nonneg fun j ↦ by split_ifs; exacts [hd j, le_rfl]

private lemma dyadicTail_term_nonneg {r β : ℝ} (hr0 : 0 < r) {e d : ℤ → ℝ}
    (he_nn : ∀ i, 0 ≤ e i) (hd : ∀ j, 0 ≤ d j) (i j : ℤ) :
    0 ≤ r ^ i * e (i - 1) ^ (-β) * d j :=
  mul_nonneg (mul_nonneg (zpow_nonneg hr0.le _) (Real.rpow_nonneg (he_nn _) _)) (hd j)

private lemma dyadicTail_rhs_nonneg {r β : ℝ} (hr0 : 0 < r) {e d : ℤ → ℝ}
    (he_nn : ∀ i, 0 ≤ e i) (hd : ∀ j, 0 ≤ d j) (i : ℤ) :
    0 ≤ if e (i - 1) ≠ 0 then r ^ i * e (i - 1) ^ (-β) * d i else 0 := by
  split_ifs; exacts [dyadicTail_term_nonneg hr0 he_nn hd i i, le_rfl]

private lemma dyadicTail_lhs_nonneg {r β : ℝ} (hr0 : 0 < r) {e d : ℤ → ℝ}
    (he_nn : ∀ i, 0 ≤ e i) (hd : ∀ j, 0 ≤ d j) (i : ℤ) :
    0 ≤ if e (i - 1) ≠ 0 then
      ∑' j : ℤ, if i + 1 ≤ j then r ^ i * e (i - 1) ^ (-β) * d j else 0
    else 0 := by
  split_ifs
  · exact tsum_nonneg fun j ↦ by
      split_ifs; exacts [dyadicTail_term_nonneg hr0 he_nn hd i j, le_rfl]
  · exact le_rfl

private lemma summable_dyadicTail_inner {r β : ℝ} {e d : ℤ → ℝ}
    (hsum : ∀ m : ℤ, Summable fun j : ℤ ↦ if m ≤ j then d j else 0) (i : ℤ) :
    Summable fun j : ℤ ↦ if i + 1 ≤ j then r ^ i * e (i - 1) ^ (-β) * d j else 0 := by
  refine ((hsum (i + 1)).mul_left (r ^ i * e (i - 1) ^ (-β))).congr fun j ↦ ?_
  split_ifs <;> simp

private lemma ofReal_dyadicTail_rhs_eq {r β : ℝ} (hr0 : 0 < r) {e d : ℤ → ℝ}
    (he_nn : ∀ i, 0 ≤ e i) (i : ℤ) :
    ENNReal.ofReal (if e (i - 1) ≠ 0 then r ^ i * e (i - 1) ^ (-β) * d i else 0) =
      if ENNReal.ofReal (e (i - 1)) ≠ 0 then
        ENNReal.ofReal (r ^ i) * (ENNReal.ofReal (e (i - 1))) ^ (-β) * ENNReal.ofReal (d i)
      else 0 := by
  by_cases hei : e (i - 1) = 0
  · simp [hei]
  · have hei_pos : 0 < e (i - 1) := lt_of_le_of_ne (he_nn (i - 1)) (Ne.symm hei)
    have hof_ne : ENNReal.ofReal (e (i - 1)) ≠ 0 := (ENNReal.ofReal_pos.mpr hei_pos).ne'
    simp only [ne_eq, hei, hof_ne, not_false_eq_true, ↓reduceIte]
    rw [ENNReal.ofReal_mul (mul_nonneg (zpow_nonneg hr0.le _) (Real.rpow_nonneg (he_nn _) _)),
      ENNReal.ofReal_mul (zpow_nonneg hr0.le _), ENNReal.ofReal_rpow_of_pos hei_pos]

private lemma ofReal_dyadicTail_lhs_eq {r β : ℝ} (hr0 : 0 < r) {e d : ℤ → ℝ}
    (he_nn : ∀ i, 0 ≤ e i) (hd : ∀ j, 0 ≤ d j)
    (hsum : ∀ m : ℤ, Summable fun j : ℤ ↦ if m ≤ j then d j else 0) (i : ℤ) :
    ENNReal.ofReal (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then r ^ i * e (i - 1) ^ (-β) * d j else 0
      else 0) =
      if ENNReal.ofReal (e (i - 1)) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then
          ENNReal.ofReal (r ^ i) * (ENNReal.ofReal (e (i - 1))) ^ (-β) * ENNReal.ofReal (d j)
        else 0
      else 0 := by
  by_cases hei : e (i - 1) = 0
  · simp [hei]
  · have hei_pos : 0 < e (i - 1) := lt_of_le_of_ne (he_nn (i - 1)) (Ne.symm hei)
    have hof_ne : ENNReal.ofReal (e (i - 1)) ≠ 0 := (ENNReal.ofReal_pos.mpr hei_pos).ne'
    simp only [ne_eq, hei, hof_ne, not_false_eq_true, ↓reduceIte]
    have hnn : ∀ j : ℤ, 0 ≤ if i + 1 ≤ j then r ^ i * e (i - 1) ^ (-β) * d j else 0 := fun j ↦ by
      split_ifs; exacts [dyadicTail_term_nonneg hr0 he_nn hd i j, le_rfl]
    rw [ENNReal.ofReal_tsum_of_nonneg hnn (summable_dyadicTail_inner hsum i)]
    congr 1 with j
    split_ifs
    · rw [ENNReal.ofReal_mul (mul_nonneg (zpow_nonneg hr0.le _) (Real.rpow_nonneg (he_nn _) _)),
        ENNReal.ofReal_mul (zpow_nonneg hr0.le _), ENNReal.ofReal_rpow_of_pos hei_pos]
    · simp

private lemma dyadicTail_ennreal_bound {r β : ℝ} (hr : 1 < r) (hβ : 0 ≤ β) {e d : ℤ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : ∀ i : ℤ, Summable fun j : ℤ ↦ if i ≤ j then d j else 0)
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0)
    (hs : Summable fun i : ℤ ↦ if e (i - 1) ≠ 0 then r ^ i * e (i - 1) ^ (-β) * d i else 0) :
    ∑' i : ℤ, ENNReal.ofReal (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then r ^ i * e (i - 1) ^ (-β) * d j else 0
      else 0) ≤
      ENNReal.ofReal ((r - 1)⁻¹ *
        ∑' i : ℤ, if e (i - 1) ≠ 0 then r ^ i * e (i - 1) ^ (-β) * d i else 0) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he_nn := tail_nonneg hd he
  have hof_e : ∀ i : ℤ, ENNReal.ofReal (e i) =
      ∑' j : ℤ, if i ≤ j then ENNReal.ofReal (d j) else 0 := fun i ↦ by
    have hnn : ∀ j : ℤ, 0 ≤ if i ≤ j then d j else 0 := fun j ↦ by
      split_ifs; exacts [hd j, le_rfl]
    rw [he i, ENNReal.ofReal_tsum_of_nonneg hnn (hsum i)]
    congr 1 with j; split_ifs <;> simp
  have h_enn := ENNReal.tsum_dyadicTail_le hr hβ hof_e
  simp_rw [← ofReal_dyadicTail_lhs_eq hr0 he_nn hd hsum,
    ← ofReal_dyadicTail_rhs_eq hr0 he_nn] at h_enn
  rwa [← ENNReal.ofReal_tsum_of_nonneg (dyadicTail_rhs_nonneg hr0 he_nn hd) hs,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hr).le)] at h_enn

/-- Summability of the right-hand tail-domination series in `ℝ` (base `1 < r`) for nonnegative
bounded `d` vanishing for `j ≥ N`. -/
theorem summable_dyadicTail_rhs {r β : ℝ} (hr : 1 < r) (hβ : 0 ≤ β) {e d : ℤ → ℝ} {N : ℤ}
    (hd : ∀ j, 0 ≤ d j) (hM : ∃ M, ∀ j, d j ≤ M) (hzero : ∀ j ≥ N, d j = 0)
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) :
    Summable fun i : ℤ ↦ if e (i - 1) ≠ 0 then r ^ i * e (i - 1) ^ (-β) * d i else 0 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hsum := summable_ite_ge_of_cutoff hzero
  by_cases hd0 : ∀ j : ℤ, d j = 0
  · simp_rw [hd0, mul_zero, ite_self]; exact summable_zero
  · push Not at hd0; obtain ⟨k, hk⟩ := hd0
    have hdk_pos : 0 < d k := lt_of_le_of_ne (hd k) (Ne.symm hk)
    obtain ⟨M, hMle⟩ := hM
    let f : ℤ → ℝ := fun i ↦ if e (i - 1) ≠ 0 then r ^ i * e (i - 1) ^ (-β) * d i else 0
    let C : ℝ := d k ^ (-β) * M
    let g₁ : ℤ → ℝ := fun i ↦ if i ≤ k + 1 then C * r ^ i else 0
    let g₂ : ℤ → ℝ := fun i ↦ if k + 1 < i ∧ i < N then f i else 0
    have hg₁ : Summable g₁ := ((summable_ite_le_pow hr (k + 1)).mul_left C).congr fun i ↦ by
      dsimp only [g₁]; split_ifs <;> simp
    have hg₂ : Summable g₂ := by
      refine summable_of_ne_finset_zero (s := Finset.Ioo (k + 1) N) fun i hi ↦ ?_
      rw [Finset.mem_Ioo] at hi; simp [g₂, hi]
    refine Summable.of_nonneg_of_le (dyadicTail_rhs_nonneg hr0 (tail_nonneg hd he) hd)
      (fun i ↦ ?_) (hg₁.add hg₂)
    by_cases hi1 : i ≤ k + 1
    · have hle_e : d k ≤ e (i - 1) := by
        rw [he (i - 1)]
        have hsingle : Summable fun j : ℤ ↦ if j = k then d k else 0 :=
          summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by simp at hj; simp [hj]
        have hle_pt : ∀ j : ℤ,
            (if j = k then d k else 0) ≤ if i - 1 ≤ j then d j else 0 := fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simp [show i - 1 ≤ j by omega]
          · simp only [hjk, ↓reduceIte]; split_ifs; exacts [hd j, le_rfl]
        calc d k = ∑' j : ℤ, (if j = k then d k else 0) :=
              (tsum_ite_eq k (fun _ ↦ d k)).symm
          _ ≤ ∑' j : ℤ, (if i - 1 ≤ j then d j else 0) :=
              hsingle.tsum_le_tsum hle_pt (hsum (i - 1))
      have he_pos : 0 < e (i - 1) := hdk_pos.trans_le hle_e
      have hrpow_le : e (i - 1) ^ (-β) ≤ d k ^ (-β) := by
        rw [Real.rpow_neg he_pos.le, Real.rpow_neg hdk_pos.le, inv_le_inv₀
          (Real.rpow_pos_of_pos he_pos _) (Real.rpow_pos_of_pos hdk_pos _)]
        exact Real.rpow_le_rpow hdk_pos.le hle_e hβ
      have hf_le : f i ≤ g₁ i := by
        simp only [f, ne_eq, he_pos.ne', not_false_eq_true, ↓reduceIte, g₁, hi1]
        have hr_nn : 0 ≤ r ^ i := zpow_nonneg hr0.le _
        calc r ^ i * e (i - 1) ^ (-β) * d i
            ≤ r ^ i * d k ^ (-β) * d i := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrpow_le hr_nn) (hd i)
          _ ≤ r ^ i * d k ^ (-β) * M := mul_le_mul_of_nonneg_left (hMle i)
              (mul_nonneg hr_nn (Real.rpow_nonneg hdk_pos.le _))
          _ = C * r ^ i := by dsimp only [C]; ring
      have hg₂_nn : 0 ≤ g₂ i := by dsimp only [g₂]; simp [not_lt.mpr hi1]
      linarith
    · have hg₁_0 : g₁ i = 0 := by simp [g₁, hi1]
      by_cases hiN : i < N
      · have hg₂_eq : g₂ i = f i := by simp [g₂, not_le.mp hi1, hiN]
        linarith
      · have hf0 : f i = 0 := by simp [f, hzero i (not_lt.mp hiN)]
        have hg₂0 : g₂ i = 0 := by simp [g₂, hiN]
        linarith

/-- Summability certificate for the left-hand dyadic tail sum in `ℝ` (base `1 < r`) assuming
summability of tail indicators and the right-hand series. -/
theorem summable_dyadicTail_of_summable {r β : ℝ} (hr : 1 < r) (hβ : 0 ≤ β) {e d : ℤ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : ∀ i : ℤ, Summable fun j : ℤ ↦ if i ≤ j then d j else 0)
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0)
    (hs : Summable fun i : ℤ ↦ if e (i - 1) ≠ 0 then r ^ i * e (i - 1) ^ (-β) * d i else 0) :
    Summable fun i : ℤ ↦ if e (i - 1) ≠ 0 then
      ∑' j : ℤ, if i + 1 ≤ j then r ^ i * e (i - 1) ^ (-β) * d j else 0
    else 0 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hne :
      (∑' i : ℤ, ENNReal.ofReal (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then r ^ i * e (i - 1) ^ (-β) * d j else 0
      else 0)) ≠ ⊤ :=
    ((dyadicTail_ennreal_bound hr hβ hd hsum he hs).trans_lt ENNReal.ofReal_lt_top).ne
  refine (ENNReal.summable_toReal hne).congr fun i ↦ ENNReal.toReal_ofReal ?_
  exact dyadicTail_lhs_nonneg hr0 (tail_nonneg hd he) hd i

/-- Summability certificate for the left-hand dyadic tail sum in `ℝ` (base `1 < r`) under
boundedness `hM` and upper cutoff `hzero`. -/
theorem summable_dyadicTail {r β : ℝ} (hr : 1 < r) (hβ : 0 ≤ β) {e d : ℤ → ℝ} {N : ℤ}
    (hd : ∀ j, 0 ≤ d j) (hM : ∃ M, ∀ j, d j ≤ M) (hzero : ∀ j ≥ N, d j = 0)
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) :
    Summable fun i : ℤ ↦ if e (i - 1) ≠ 0 then
      ∑' j : ℤ, if i + 1 ≤ j then r ^ i * e (i - 1) ^ (-β) * d j else 0
    else 0 :=
  summable_dyadicTail_of_summable hr hβ hd (summable_ite_ge_of_cutoff hzero) he
    (summable_dyadicTail_rhs hr hβ hd hM hzero he)

/-- **Dyadic tail-sum domination** in `ℝ` (base `1 < r`) under summability hypotheses. -/
theorem tsum_dyadicTail_le_of_summable {r β : ℝ} (hr : 1 < r) (hβ : 0 ≤ β) {e d : ℤ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : ∀ i : ℤ, Summable fun j : ℤ ↦ if i ≤ j then d j else 0)
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0)
    (hs : Summable fun i : ℤ ↦ if e (i - 1) ≠ 0 then r ^ i * e (i - 1) ^ (-β) * d i else 0) :
    ∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then r ^ i * e (i - 1) ^ (-β) * d j else 0
      else 0) ≤
      (r - 1)⁻¹ *
        ∑' i : ℤ, (if e (i - 1) ≠ 0 then r ^ i * e (i - 1) ^ (-β) * d i else 0) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he_nn := tail_nonneg hd he
  have h_enn := dyadicTail_ennreal_bound hr hβ hd hsum he hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (dyadicTail_lhs_nonneg hr0 he_nn hd)
    (summable_dyadicTail_of_summable hr hβ hd hsum he hs)] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hr).le)
    (tsum_nonneg (dyadicTail_rhs_nonneg hr0 he_nn hd)))).mp h_enn

/-- **Dyadic tail-sum domination** in `ℝ` (base `1 < r`) under boundedness `hM` and upper cutoff
`hzero`. -/
theorem tsum_dyadicTail_le {r β : ℝ} (hr : 1 < r) (hβ : 0 ≤ β) {e d : ℤ → ℝ} {N : ℤ}
    (hd : ∀ j, 0 ≤ d j) (hM : ∃ M, ∀ j, d j ≤ M) (hzero : ∀ j ≥ N, d j = 0)
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) :
    ∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then r ^ i * e (i - 1) ^ (-β) * d j else 0
      else 0) ≤
      (r - 1)⁻¹ *
        ∑' i : ℤ, (if e (i - 1) ≠ 0 then r ^ i * e (i - 1) ^ (-β) * d i else 0) :=
  tsum_dyadicTail_le_of_summable hr hβ hd (summable_ite_ge_of_cutoff hzero) he
    (summable_dyadicTail_rhs hr hβ hd hM hzero he)

/-- Summability of the right-hand tail-domination series in `ℝ` for `T ^ (p * i)` (`1 < T`,
`0 < p`). -/
theorem summable_rpow_mul_dyadicTail_rhs {T p β : ℝ} (hT : 1 < T) (hp : 0 < p) (hβ : 0 ≤ β)
    {e d : ℤ → ℝ} {N : ℤ} (hd : ∀ j, 0 ≤ d j) (hM : ∃ M, ∀ j, d j ≤ M)
    (hzero : ∀ j ≥ N, d j = 0) (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) :
    Summable fun i : ℤ ↦
      if e (i - 1) ≠ 0 then T ^ (p * (i : ℝ)) * e (i - 1) ^ (-β) * d i else 0 := by
  simp_rw [fun i : ℤ ↦ Real.rpow_mul_intCast (zero_lt_one.trans hT).le p i]
  exact summable_dyadicTail_rhs (Real.one_lt_rpow hT hp) hβ hd hM hzero he

/-- Summability certificate for the left-hand dyadic tail sum in `ℝ` for `T ^ (p * i)` (`1 < T`,
`0 < p`) under summability hypotheses. -/
theorem summable_rpow_mul_dyadicTail_of_summable {T p β : ℝ} (hT : 1 < T) (hp : 0 < p)
    (hβ : 0 ≤ β) {e d : ℤ → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hsum : ∀ i : ℤ, Summable fun j : ℤ ↦ if i ≤ j then d j else 0)
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0)
    (hs : Summable fun i : ℤ ↦
      if e (i - 1) ≠ 0 then T ^ (p * (i : ℝ)) * e (i - 1) ^ (-β) * d i else 0) :
    Summable fun i : ℤ ↦ if e (i - 1) ≠ 0 then
      ∑' j : ℤ, if i + 1 ≤ j then T ^ (p * (i : ℝ)) * e (i - 1) ^ (-β) * d j else 0
    else 0 := by
  simp_rw [fun i : ℤ ↦ Real.rpow_mul_intCast (zero_lt_one.trans hT).le p i] at hs ⊢
  exact summable_dyadicTail_of_summable (Real.one_lt_rpow hT hp) hβ hd hsum he hs

/-- Summability certificate for the left-hand dyadic tail sum in `ℝ` for `T ^ (p * i)` (`1 < T`,
`0 < p`) under `hM` and `hzero`. -/
theorem summable_rpow_mul_dyadicTail {T p β : ℝ} (hT : 1 < T) (hp : 0 < p) (hβ : 0 ≤ β)
    {e d : ℤ → ℝ} {N : ℤ} (hd : ∀ j, 0 ≤ d j) (hM : ∃ M, ∀ j, d j ≤ M)
    (hzero : ∀ j ≥ N, d j = 0) (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) :
    Summable fun i : ℤ ↦ if e (i - 1) ≠ 0 then
      ∑' j : ℤ, if i + 1 ≤ j then T ^ (p * (i : ℝ)) * e (i - 1) ^ (-β) * d j else 0
    else 0 :=
  summable_rpow_mul_dyadicTail_of_summable hT hp hβ hd (summable_ite_ge_of_cutoff hzero) he
    (summable_rpow_mul_dyadicTail_rhs hT hp hβ hd hM hzero he)

/-- **Dyadic tail-sum domination** in `ℝ` for `T ^ (p * i)` (`1 < T`, `0 < p`) under summability
hypotheses. -/
theorem tsum_rpow_mul_dyadicTail_le_of_summable {T p β : ℝ} (hT : 1 < T) (hp : 0 < p)
    (hβ : 0 ≤ β) {e d : ℤ → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hsum : ∀ i : ℤ, Summable fun j : ℤ ↦ if i ≤ j then d j else 0)
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0)
    (hs : Summable fun i : ℤ ↦
      if e (i - 1) ≠ 0 then T ^ (p * (i : ℝ)) * e (i - 1) ^ (-β) * d i else 0) :
    ∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then T ^ (p * (i : ℝ)) * e (i - 1) ^ (-β) * d j else 0
      else 0) ≤
      (T ^ p - 1)⁻¹ *
        ∑' i : ℤ, (if e (i - 1) ≠ 0 then
          T ^ (p * (i : ℝ)) * e (i - 1) ^ (-β) * d i
        else 0) := by
  simp_rw [fun i : ℤ ↦ Real.rpow_mul_intCast (zero_lt_one.trans hT).le p i] at hs ⊢
  exact tsum_dyadicTail_le_of_summable (Real.one_lt_rpow hT hp) hβ hd hsum he hs

/-- **Dyadic tail-sum domination** in `ℝ` for `T ^ (p * i)` (`1 < T`, `0 < p`) under `hM` and
`hzero`. -/
theorem tsum_rpow_mul_dyadicTail_le {T p β : ℝ} (hT : 1 < T) (hp : 0 < p) (hβ : 0 ≤ β)
    {e d : ℤ → ℝ} {N : ℤ} (hd : ∀ j, 0 ≤ d j) (hM : ∃ M, ∀ j, d j ≤ M)
    (hzero : ∀ j ≥ N, d j = 0) (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) :
    ∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then T ^ (p * (i : ℝ)) * e (i - 1) ^ (-β) * d j else 0
      else 0) ≤
      (T ^ p - 1)⁻¹ *
        ∑' i : ℤ, (if e (i - 1) ≠ 0 then
          T ^ (p * (i : ℝ)) * e (i - 1) ^ (-β) * d i
        else 0) :=
  tsum_rpow_mul_dyadicTail_le_of_summable hT hp hβ hd (summable_ite_ge_of_cutoff hzero) he
    (summable_rpow_mul_dyadicTail_rhs hT hp hβ hd hM hzero he)

private lemma summable_single_int (k : ℤ) (v : ℝ) :
    Summable fun j : ℤ ↦ if j = k then v else 0 :=
  summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by simp at hj; simp [hj]

private lemma two_pt_tail_eval {a b : ℤ} (hab : a < b) (A B : ℝ) (i : ℤ) :
    (∑' j : ℤ, if i ≤ j then (if j = a then A else if j = b then B else 0) else 0) =
      (if i ≤ a then A else 0) + (if i ≤ b then B else 0) := by
  have heq : (fun j : ℤ ↦ if i ≤ j then (if j = a then A else if j = b then B else 0) else 0) =
      fun j : ℤ ↦ (if j = a then (if i ≤ a then A else 0) else 0) +
        (if j = b then (if i ≤ b then B else 0) else 0) := by
    ext j
    by_cases hja : j = a
    · subst hja; simp [hab.ne]
    · by_cases hjb : j = b
      · subst hjb; simp [hja]
      · simp [hja, hjb]
  rw [heq, (summable_single_int a _).tsum_add (summable_single_int b _), tsum_ite_eq, tsum_ite_eq]

private lemma two_pt_inner_factor {e d : ℤ → ℝ}
    (he : ∀ i : ℤ, e i = ∑' j : ℤ, if i ≤ j then d j else 0) (i : ℤ) :
    (∑' j : ℤ, if i + 1 ≤ j then
        (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d j else 0) =
      (2 : ℝ) ^ i * e (i - 1) ^ (-(1 / 2 : ℝ)) * e (i + 1) := by
  rw [he (i + 1), ← tsum_mul_left, one_mul, Real.rpow_intCast]
  congr 1 with j; split_ifs <;> simp

/-- Nontrivial strict witness for dyadic tail-sum domination at `T = 2, p = 1, β = 1/2` with
`d = fun j ↦ if j = 0 then 5 else if j = 2 then 4 else 0` (LHS = `7`, RHS = `29 / 3`). -/
private theorem tsum_rpow_mul_dyadicTail_witness :
    let d : ℤ → ℝ := fun j ↦ if j = 0 then 5 else if j = 2 then 4 else 0
    let e : ℤ → ℝ := fun i ↦ ∑' j : ℤ, if i ≤ j then d j else 0
    (∀ j, 0 ≤ d j) ∧ (∃ M, ∀ j, d j ≤ M) ∧ (∀ j ≥ (3 : ℤ), d j = 0) ∧
      (∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d j
        else 0 else 0)) = 7 ∧
      ((2 : ℝ) ^ (1 : ℝ) - 1)⁻¹ *
        ∑' i : ℤ, (if e (i - 1) ≠ 0 then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d i
        else 0) = 29 / 3 := by
  intro d e
  have he_eval : ∀ i : ℤ, e i = (if i ≤ 0 then 5 else 0) + (if i ≤ 2 then 4 else 0) :=
    two_pt_tail_eval (by omega : (0 : ℤ) < 2) 5 4
  have h9 : (9 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hlhs :
      (∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d j
        else 0 else 0)) = 7 := by
    have hpt : (fun i : ℤ ↦ if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d j
        else 0 else 0) =
        fun i : ℤ ↦ (3 * if i ≤ -1 then (2 : ℝ) ^ i else 0) +
          ((if i = 0 then (4 / 3 : ℝ) else 0) + (if i = 1 then (8 / 3 : ℝ) else 0)) := by
      ext i
      rw [two_pt_inner_factor (e := e) (fun _ ↦ rfl) i, he_eval (i - 1), he_eval (i + 1)]
      rcases lt_trichotomy i 0 with hi | rfl | hi
      · simp only [show i - 1 ≤ 0 by omega, show i - 1 ≤ 2 by omega, show i + 1 ≤ 0 by omega,
          show i + 1 ≤ 2 by omega, show i ≤ -1 by omega, hi.ne, show i ≠ 1 by omega,
          ↓reduceIte, ne_eq, show (5 : ℝ) + 4 = 9 by norm_num, OfNat.ofNat_ne_zero,
          not_false_eq_true, add_zero]
        rw [h9]; ring
      · norm_num [h9]
      · rcases eq_or_lt_of_le (by omega : 1 ≤ i) with rfl | hi2
        · norm_num [h9]
        · simp [show ¬ i ≤ -1 by omega, show i ≠ 0 by omega, show i ≠ 1 by omega,
            show ¬ i + 1 ≤ 2 by omega, show ¬ i + 1 ≤ 0 by omega]
    have hs1 := (summable_ite_le_pow one_lt_two (-1)).mul_left 3
    have hs2 := (summable_single_int 0 (4 / 3)).add (summable_single_int 1 (8 / 3))
    rw [hpt, hs1.tsum_add hs2, tsum_mul_left, tsum_ite_le_pow one_lt_two (-1),
      (summable_single_int 0 (4 / 3)).tsum_add (summable_single_int 1 (8 / 3)),
      tsum_ite_eq, tsum_ite_eq]
    norm_num
  have hrhs :
      (((2 : ℝ) ^ (1 : ℝ) - 1)⁻¹ *
        ∑' i : ℤ, (if e (i - 1) ≠ 0 then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d i
        else 0)) = 29 / 3 := by
    have hpt : (fun i : ℤ ↦ if e (i - 1) ≠ 0 then
        (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d i else 0) =
        fun i : ℤ ↦ (if i = 0 then (5 / 3 : ℝ) else 0) + (if i = 2 then (8 : ℝ) else 0) := by
      ext i; dsimp only [d]; rw [he_eval (i - 1)]
      by_cases hi0 : i = 0
      · subst hi0; norm_num [h9]
      · by_cases hi2 : i = 2
        · subst hi2; norm_num [h4]
        · simp [hi0, hi2]
    rw [hpt, (summable_single_int 0 (5 / 3)).tsum_add (summable_single_int 2 8),
      tsum_ite_eq, tsum_ite_eq]
    norm_num
  exact ⟨fun j ↦ by dsimp only [d]; split_ifs <;> norm_num,
    ⟨5, fun j ↦ by dsimp only [d]; split_ifs <;> norm_num⟩,
    fun j hj ↦ by dsimp only [d]; split_ifs <;> first | omega | rfl, hlhs, hrhs⟩

/-- Sharpness equality witness for dyadic tail-sum domination at `T = 2, p = 1, β = 1/2` with
`d = fun j ↦ if j = 0 then 1 else if j = 1 then 3 else 0` (LHS = RHS = `7 / 2`). -/
private theorem tsum_rpow_mul_dyadicTail_equality_witness :
    let d : ℤ → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then 3 else 0
    let e : ℤ → ℝ := fun i ↦ ∑' j : ℤ, if i ≤ j then d j else 0
    (∀ j, 0 ≤ d j) ∧ (∃ M, ∀ j, d j ≤ M) ∧ (∀ j ≥ (2 : ℤ), d j = 0) ∧
      (∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d j
        else 0 else 0)) = 7 / 2 ∧
      ((2 : ℝ) ^ (1 : ℝ) - 1)⁻¹ *
        ∑' i : ℤ, (if e (i - 1) ≠ 0 then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d i
        else 0) = 7 / 2 := by
  intro d e
  have he_eval : ∀ i : ℤ, e i = (if i ≤ 0 then 1 else 0) + (if i ≤ 1 then 3 else 0) :=
    two_pt_tail_eval (by omega : (0 : ℤ) < 1) 1 3
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hlhs :
      (∑' i : ℤ, (if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d j
        else 0 else 0)) = 7 / 2 := by
    have hpt : (fun i : ℤ ↦ if e (i - 1) ≠ 0 then
        ∑' j : ℤ, if i + 1 ≤ j then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d j
        else 0 else 0) =
        fun i : ℤ ↦ (2 * if i ≤ -1 then (2 : ℝ) ^ i else 0) +
          (if i = 0 then (3 / 2 : ℝ) else 0) := by
      ext i
      rw [two_pt_inner_factor (e := e) (fun _ ↦ rfl) i, he_eval (i - 1), he_eval (i + 1)]
      rcases lt_trichotomy i 0 with hi | rfl | hi
      · simp only [show i - 1 ≤ 0 by omega, show i - 1 ≤ 1 by omega, show i + 1 ≤ 0 by omega,
          show i + 1 ≤ 1 by omega, show i ≤ -1 by omega, hi.ne, ↓reduceIte, ne_eq,
          show (1 : ℝ) + 3 = 4 by norm_num, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero]
        rw [h4]; ring
      · norm_num [h4]
      · simp [show ¬ i ≤ -1 by omega, hi.ne', show ¬ i + 1 ≤ 1 by omega,
          show ¬ i + 1 ≤ 0 by omega]
    have hs1 := (summable_ite_le_pow one_lt_two (-1)).mul_left 2
    rw [hpt, hs1.tsum_add (summable_single_int 0 (3 / 2)), tsum_mul_left,
      tsum_ite_le_pow one_lt_two (-1), tsum_ite_eq]
    norm_num
  have hrhs :
      (((2 : ℝ) ^ (1 : ℝ) - 1)⁻¹ *
        ∑' i : ℤ, (if e (i - 1) ≠ 0 then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d i
        else 0)) = 7 / 2 := by
    have hpt : (fun i : ℤ ↦ if e (i - 1) ≠ 0 then
        (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) * e (i - 1) ^ (-(1 / 2 : ℝ)) * d i else 0) =
        fun i : ℤ ↦ (if i = 0 then (1 / 2 : ℝ) else 0) + (if i = 1 then (3 : ℝ) else 0) := by
      ext i; dsimp only [d]; rw [he_eval (i - 1)]
      by_cases hi0 : i = 0
      · subst hi0; norm_num [h4]
      · by_cases hi1 : i = 1
        · subst hi1; norm_num [h4]
        · simp [hi0, hi1]
    rw [hpt, (summable_single_int 0 (1 / 2)).tsum_add (summable_single_int 1 3),
      tsum_ite_eq, tsum_ite_eq]
    norm_num
  exact ⟨fun j ↦ by dsimp only [d]; split_ifs <;> norm_num,
    ⟨3, fun j ↦ by dsimp only [d]; split_ifs <;> norm_num⟩,
    fun j hj ↦ by dsimp only [d]; split_ifs <;> first | omega | rfl, hlhs, hrhs⟩

end PaperLib.Real

end
end
