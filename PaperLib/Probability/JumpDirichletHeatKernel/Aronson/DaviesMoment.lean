module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.MeyerCompare
public import PaperLib.Probability.JumpDirichletHeatKernel.DaviesOffDiagonal

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Carlen–Kusuoka–Stroock $L^{2p}$ Tilted Moment Inequalities

Pure-proof under standard Lean axioms of the Carlen–Kusuoka–Stroock $L^{2p}$ algebraic jump-tilt
inequality,
Dirichlet-domain closure under bounded Lipschitz exponential weights and powers, and continuity
and Left-Dini $I_{2p}(t)$ differential/Grönwall inequalities for $e^\varphi Q_\rho(t) f$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Elementary Carlen–Kusuoka–Stroock $L^{2p}$ Algebraic Inequality -/

section CKSAlgebra

private lemma sub_mul_geom_sum_eq (a b : ℝ) :
    ∀ n : ℕ, (a - b) * ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) = a ^ n - b ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := sub_mul_geom_sum_eq a b n
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hsub : ∑ i ∈ Finset.range n, a ^ i * b ^ (n - i) =
          b * ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i < n := Finset.mem_range.mp hi
        have hexp : n - i = (n - 1 - i) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hsub, mul_add]
      calc (a - b) * (b * ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) + (a - b) * a ^ n
          = b * ((a - b) * ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) + (a - b) * a ^ n := by
            ring
        _ = b * (a ^ n - b ^ n) + (a - b) * a ^ n := by rw [ih]
        _ = a ^ (n + 1) - b ^ (n + 1) := by rw [pow_succ, pow_succ]; ring

/-- Elementary $L^{2p}$ Stroock–Varopoulos inequality: for every integer $p \ge 1$ and all
$a, b \ge 0$, $(a^p - b^p)^2 \le p (a - b)(a^{2p - 1} - b^{2p - 1})$. -/
lemma pow_sub_sq_le_mul_sub_pow_pred {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ p - b ^ p) ^ 2 ≤ (p : ℝ) * (a - b) * (a ^ (2 * p - 1) - b ^ (2 * p - 1)) := by
  have hcs : (∑ i ∈ Finset.range p, a ^ i * b ^ (p - 1 - i)) ^ 2 ≤
      (p : ℝ) * ∑ i ∈ Finset.range p, (a ^ i * b ^ (p - 1 - i)) ^ 2 := by
    simpa only [Finset.card_range] using
      sq_sum_le_card_mul_sum_sq (s := Finset.range p) (f := fun i ↦ a ^ i * b ^ (p - 1 - i))
  have hsum_le : ∑ i ∈ Finset.range p, (a ^ i * b ^ (p - 1 - i)) ^ 2 ≤
      ∑ j ∈ Finset.range (2 * p - 1), a ^ j * b ^ ((2 * p - 1) - 1 - j) := by
    have himg : ∑ i ∈ Finset.range p, (a ^ i * b ^ (p - 1 - i)) ^ 2 =
        ∑ j ∈ (Finset.range p).image (fun i ↦ 2 * i), a ^ j * b ^ ((2 * p - 1) - 1 - j) := by
      rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < p := Finset.mem_range.mp hi
      have h1 : 2 * i = i * 2 := by ring
      have h2 : (2 * p - 1) - 1 - 2 * i = (p - 1 - i) * 2 := by omega
      rw [mul_pow, ← pow_mul, ← pow_mul, h2, h1]
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ by positivity)
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi' : i < p := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  have hmain := mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg p))) (sq_nonneg (a - b))
  have hlhs : (a - b) ^ 2 * (∑ i ∈ Finset.range p, a ^ i * b ^ (p - 1 - i)) ^ 2 =
      (a ^ p - b ^ p) ^ 2 := by
    rw [← mul_pow, sub_mul_geom_sum_eq a b p]
  have hrhs : (a - b) ^ 2 *
      ((p : ℝ) * ∑ j ∈ Finset.range (2 * p - 1), a ^ j * b ^ ((2 * p - 1) - 1 - j)) =
      (p : ℝ) * (a - b) * (a ^ (2 * p - 1) - b ^ (2 * p - 1)) := by
    have hgeom := sub_mul_geom_sum_eq a b (2 * p - 1)
    calc (a - b) ^ 2 *
          ((p : ℝ) * ∑ j ∈ Finset.range (2 * p - 1), a ^ j * b ^ ((2 * p - 1) - 1 - j))
        = (p : ℝ) * (a - b) *
          ((a - b) * ∑ j ∈ Finset.range (2 * p - 1), a ^ j * b ^ ((2 * p - 1) - 1 - j)) := by
          ring
      _ = (p : ℝ) * (a - b) * (a ^ (2 * p - 1) - b ^ (2 * p - 1)) := by rw [hgeom]
  linarith

private lemma pow_pred_cross_add_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (2 * p - 1) * b + a * b ^ (2 * p - 1) ≤ a ^ (2 * p) + b ^ (2 * p) := by
  have hexp : 2 * p = (2 * p - 1) + 1 := by omega
  have ha2p : a ^ (2 * p) = a ^ (2 * p - 1) * a := by conv_lhs => rw [hexp]; rw [pow_succ]
  have hb2p : b ^ (2 * p) = b ^ (2 * p - 1) * b := by conv_lhs => rw [hexp]; rw [pow_succ]
  have hfact : (a ^ (2 * p) + b ^ (2 * p)) - (a ^ (2 * p - 1) * b + a * b ^ (2 * p - 1)) =
      (a - b) * (a ^ (2 * p - 1) - b ^ (2 * p - 1)) := by
    rw [ha2p, hb2p]; ring
  have hnn : 0 ≤ (a - b) * (a ^ (2 * p - 1) - b ^ (2 * p - 1)) := by
    rcases le_total a b with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (pow_le_pow_left₀ ha h _))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hb h _))
  linarith

private lemma abs_pow_pred_cross_sub_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ (2 * p - 1) * b - a * b ^ (2 * p - 1)| ≤ |a ^ p - b ^ p| * (a ^ p + b ^ p) := by
  have hcase : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x →
      |x ^ (2 * p - 1) * y - x * y ^ (2 * p - 1)| ≤ |x ^ p - y ^ p| * (x ^ p + y ^ p) := by
    intro x y hy hyx
    have hx : 0 ≤ x := hy.trans hyx
    have h2p : 2 * p = (2 * p - 1) + 1 := by omega
    have h2p' : 2 * p = p + p := by omega
    have h2m2 : 2 * p - 1 = (2 * p - 2) + 1 := by omega
    have h1 : 0 ≤ x ^ (2 * p - 1) * y - x * y ^ (2 * p - 1) := by
      have : x ^ (2 * p - 1) * y - x * y ^ (2 * p - 1) =
          x * y * (x ^ (2 * p - 2) - y ^ (2 * p - 2)) := by
        rw [h2m2, pow_succ, pow_succ]; ring
      rw [this]
      exact mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx _))
    have h2 : 0 ≤ x ^ p - y ^ p := sub_nonneg.mpr (pow_le_pow_left₀ hy hyx p)
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    have hdiff : (x ^ p - y ^ p) * (x ^ p + y ^ p) -
        (x ^ (2 * p - 1) * y - x * y ^ (2 * p - 1)) =
        (x - y) * (x ^ (2 * p - 1) + y ^ (2 * p - 1)) := by
      have hsq : x ^ p * x ^ p = x ^ (2 * p) ∧ y ^ p * y ^ p = y ^ (2 * p) :=
        ⟨by rw [← pow_add, ← h2p'], by rw [← pow_add, ← h2p']⟩
      have hsucc : x ^ (2 * p) = x ^ (2 * p - 1) * x ∧ y ^ (2 * p) = y ^ (2 * p - 1) * y :=
        ⟨by conv_lhs => rw [h2p]; rw [pow_succ], by conv_lhs => rw [h2p]; rw [pow_succ]⟩
      linarith [hsq.1, hsq.2, hsucc.1, hsucc.2,
        show (x ^ p - y ^ p) * (x ^ p + y ^ p) = x ^ p * x ^ p - y ^ p * y ^ p by ring,
        show (x - y) * (x ^ (2 * p - 1) + y ^ (2 * p - 1)) =
          x ^ (2 * p - 1) * x - y ^ (2 * p - 1) * y -
            (x ^ (2 * p - 1) * y - x * y ^ (2 * p - 1)) by ring]
    have hnn : 0 ≤ (x - y) * (x ^ (2 * p - 1) + y ^ (2 * p - 1)) :=
      mul_nonneg (sub_nonneg.mpr hyx) (by positivity)
    linarith
  rcases le_total b a with h | h
  · exact hcase hb h
  · rw [abs_sub_comm, abs_sub_comm (a ^ p) (b ^ p), add_comm (a ^ p) (b ^ p)]
    simpa only [mul_comm] using hcase ha h

private lemma abs_exp_sub_exp_neg_le (Δ : ℝ) :
    |Real.exp Δ - Real.exp (-Δ)| ≤ 2 * (Real.exp |Δ| - 1) := by
  have hge : 0 ≤ Real.exp Δ + Real.exp (-Δ) - 2 := by
    have hid := exp_sub_add_exp_sub_sub_two_eq Δ 0
    simp only [sub_zero, zero_sub] at hid
    rw [hid]
    exact mul_nonneg (Real.exp_nonneg _) (daviesJumpGauge_nonneg Δ)
  rcases le_total 0 Δ with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    linarith
  · rw [abs_of_nonpos h, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))]
    linarith

/-- Pointwise Carlen–Kusuoka–Stroock $L^{2p}$ jump-tilt lower bound: for all $p \ge 1$,
$a, b \ge 0$, and $\alpha, \beta \in \mathbb{R}$,
$$\frac{1}{2}(a^p - b^p)^2 - 2 p^2 (a^{2p} + b^{2p})\,\Upsilon(\alpha - \beta) \le
  p\,(e^\alpha a^{2p-1} - e^\beta b^{2p-1})(e^{-\alpha} a - e^{-\beta} b).$$ -/
theorem cks_pow_tilt_lower {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (α β : ℝ) :
    (1 / 2 : ℝ) * (a ^ p - b ^ p) ^ 2 -
        2 * (p : ℝ) ^ 2 * (a ^ (2 * p) + b ^ (2 * p)) * daviesJumpGauge (α - β) ≤
      (p : ℝ) * ((Real.exp α * a ^ (2 * p - 1) - Real.exp β * b ^ (2 * p - 1)) *
        (Real.exp (-α) * a - Real.exp (-β) * b)) := by
  let Δ : ℝ := α - β
  let X : ℝ := a ^ (2 * p - 1) * b
  let Y : ℝ := a * b ^ (2 * p - 1)
  have h2p : 2 * p = (2 * p - 1) + 1 := by omega
  have h2p' : 2 * p = p + p := by omega
  have hp_pos : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have h1 : Real.exp α * Real.exp (-α) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : Real.exp α * Real.exp (-β) = Real.exp Δ := by
    rw [← Real.exp_add]; exact congrArg Real.exp (by dsimp only [Δ]; ring)
  have h4 : Real.exp β * Real.exp (-α) = Real.exp (-Δ) := by
    rw [← Real.exp_add]; exact congrArg Real.exp (by dsimp only [Δ]; ring)
  have hexpand :
      (Real.exp α * a ^ (2 * p - 1) - Real.exp β * b ^ (2 * p - 1)) *
        (Real.exp (-α) * a - Real.exp (-β) * b) =
      (a - b) * (a ^ (2 * p - 1) - b ^ (2 * p - 1)) -
        ((1 / 2 : ℝ) * (Real.exp Δ + Real.exp (-Δ) - 2) * (X + Y) +
          (1 / 2 : ℝ) * (Real.exp Δ - Real.exp (-Δ)) * (X - Y)) := by
    have ha2p : a ^ (2 * p - 1) * a = a ^ (2 * p) := by conv_rhs => rw [h2p]; rw [pow_succ]
    have hb2p : b ^ (2 * p - 1) * b = b ^ (2 * p) := by conv_rhs => rw [h2p]; rw [pow_succ]
    calc (Real.exp α * a ^ (2 * p - 1) - Real.exp β * b ^ (2 * p - 1)) *
          (Real.exp (-α) * a - Real.exp (-β) * b)
        = (Real.exp α * Real.exp (-α)) * (a ^ (2 * p - 1) * a) +
          (Real.exp β * Real.exp (-β)) * (b ^ (2 * p - 1) * b) -
          (Real.exp α * Real.exp (-β)) * X - (Real.exp β * Real.exp (-α)) * Y := by
          dsimp only [X, Y]; ring
      _ = a ^ (2 * p) + b ^ (2 * p) - Real.exp Δ * X - Real.exp (-Δ) * Y := by
          rw [h1, h2, h3, h4, ha2p, hb2p]; ring
      _ = (a - b) * (a ^ (2 * p - 1) - b ^ (2 * p - 1)) -
            ((1 / 2 : ℝ) * (Real.exp Δ + Real.exp (-Δ) - 2) * (X + Y) +
              (1 / 2 : ℝ) * (Real.exp Δ - Real.exp (-Δ)) * (X - Y)) := by
          dsimp only [X, Y]
          rw [← ha2p, ← hb2p]
          ring
  have hmain := pow_sub_sq_le_mul_sub_pow_pred hp ha hb
  have herr1 : (1 / 2 : ℝ) * (Real.exp Δ + Real.exp (-Δ) - 2) * (X + Y) ≤
      (1 / 2 : ℝ) * (a ^ (2 * p) + b ^ (2 * p)) * daviesJumpGauge Δ := by
    have hid : Real.exp Δ + Real.exp (-Δ) - 2 = Real.exp (-|Δ|) * daviesJumpGauge Δ := by
      simpa only [sub_zero, zero_sub] using exp_sub_add_exp_sub_sub_two_eq Δ 0
    have hcosh_nn : 0 ≤ Real.exp Δ + Real.exp (-Δ) - 2 := by
      rw [hid]; exact mul_nonneg (Real.exp_nonneg _) (daviesJumpGauge_nonneg Δ)
    have hcosh_le : Real.exp Δ + Real.exp (-Δ) - 2 ≤ daviesJumpGauge Δ := by
      rw [hid]
      exact (mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg Δ)))
        (daviesJumpGauge_nonneg Δ)).trans_eq (one_mul _)
    have hXY_nn : 0 ≤ X + Y := by dsimp only [X, Y]; positivity
    have hXY_le : X + Y ≤ a ^ (2 * p) + b ^ (2 * p) := pow_pred_cross_add_le hp ha hb
    calc (1 / 2 : ℝ) * (Real.exp Δ + Real.exp (-Δ) - 2) * (X + Y)
        ≤ (1 / 2 : ℝ) * daviesJumpGauge Δ * (a ^ (2 * p) + b ^ (2 * p)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hcosh_le (by positivity))
            hXY_le hXY_nn (mul_nonneg (by positivity) (daviesJumpGauge_nonneg Δ))
      _ = (1 / 2 : ℝ) * (a ^ (2 * p) + b ^ (2 * p)) * daviesJumpGauge Δ := by ring
  have herr2 : (p : ℝ) * ((1 / 2 : ℝ) * (Real.exp Δ - Real.exp (-Δ)) * (X - Y)) ≤
      (1 / 2 : ℝ) * (a ^ p - b ^ p) ^ 2 +
        (p : ℝ) ^ 2 * (a ^ (2 * p) + b ^ (2 * p)) * daviesJumpGauge Δ := by
    have hstep1 : (1 / 2 : ℝ) * (Real.exp Δ - Real.exp (-Δ)) * (X - Y) ≤
        (Real.exp |Δ| - 1) * |a ^ p - b ^ p| * (a ^ p + b ^ p) := by
      calc (1 / 2 : ℝ) * (Real.exp Δ - Real.exp (-Δ)) * (X - Y)
          ≤ |(1 / 2 : ℝ) * (Real.exp Δ - Real.exp (-Δ)) * (X - Y)| := le_abs_self _
        _ = (1 / 2 : ℝ) * |Real.exp Δ - Real.exp (-Δ)| * |X - Y| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
        _ ≤ (1 / 2 : ℝ) * (2 * (Real.exp |Δ| - 1)) * (|a ^ p - b ^ p| * (a ^ p + b ^ p)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (abs_exp_sub_exp_neg_le Δ) (by positivity))
              (abs_pow_pred_cross_sub_le hp ha hb) (abs_nonneg _) ?_
            have : 0 ≤ Real.exp |Δ| - 1 := sub_nonneg.mpr (Real.one_le_exp (abs_nonneg Δ))
            positivity
        _ = (Real.exp |Δ| - 1) * |a ^ p - b ^ p| * (a ^ p + b ^ p) := by ring
    have hu_sq : |a ^ p - b ^ p| ^ 2 = (a ^ p - b ^ p) ^ 2 := sq_abs _
    have hsum_sq : (a ^ p + b ^ p) ^ 2 ≤ 2 * (a ^ (2 * p) + b ^ (2 * p)) := by
      have ha2 : (a ^ p) ^ 2 = a ^ (2 * p) := by rw [← pow_mul, show p * 2 = 2 * p by ring]
      have hb2 : (b ^ p) ^ 2 = b ^ (2 * p) := by rw [← pow_mul, show p * 2 = 2 * p by ring]
      nlinarith [sq_nonneg (a ^ p - b ^ p), ha2, hb2]
    have hamgm : (p : ℝ) * ((Real.exp |Δ| - 1) * |a ^ p - b ^ p| * (a ^ p + b ^ p)) ≤
        (1 / 2 : ℝ) * |a ^ p - b ^ p| ^ 2 +
          (1 / 2 : ℝ) * ((p : ℝ) * (Real.exp |Δ| - 1) * (a ^ p + b ^ p)) ^ 2 := by
      nlinarith [sq_nonneg (|a ^ p - b ^ p| - (p : ℝ) * (Real.exp |Δ| - 1) * (a ^ p + b ^ p))]
    have hv_sq : (1 / 2 : ℝ) * ((p : ℝ) * (Real.exp |Δ| - 1) * (a ^ p + b ^ p)) ^ 2 ≤
        (p : ℝ) ^ 2 * (a ^ (2 * p) + b ^ (2 * p)) * daviesJumpGauge Δ := by
      have hg : (Real.exp |Δ| - 1) ^ 2 = daviesJumpGauge Δ := (daviesJumpGauge_apply Δ).symm
      calc (1 / 2 : ℝ) * ((p : ℝ) * (Real.exp |Δ| - 1) * (a ^ p + b ^ p)) ^ 2
          = (1 / 2 : ℝ) * (p : ℝ) ^ 2 * daviesJumpGauge Δ * (a ^ p + b ^ p) ^ 2 := by
            rw [← hg]; ring
        _ ≤ (1 / 2 : ℝ) * (p : ℝ) ^ 2 * daviesJumpGauge Δ * (2 * (a ^ (2 * p) + b ^ (2 * p))) :=
            mul_le_mul_of_nonneg_left hsum_sq
              (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (daviesJumpGauge_nonneg Δ))
        _ = (p : ℝ) ^ 2 * (a ^ (2 * p) + b ^ (2 * p)) * daviesJumpGauge Δ := by ring
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ p)
    linarith
  have hp_le_sq : (1 / 2 : ℝ) * (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have herr1_p : (p : ℝ) * ((1 / 2 : ℝ) * (Real.exp Δ + Real.exp (-Δ) - 2) * (X + Y)) ≤
      (p : ℝ) ^ 2 * (a ^ (2 * p) + b ^ (2 * p)) * daviesJumpGauge Δ := by
    have h1p := mul_le_mul_of_nonneg_left herr1 (by positivity : (0 : ℝ) ≤ p)
    have hnn : 0 ≤ (a ^ (2 * p) + b ^ (2 * p)) * daviesJumpGauge Δ :=
      mul_nonneg (by positivity) (daviesJumpGauge_nonneg Δ)
    have h2p_le : (p : ℝ) * ((1 / 2 : ℝ) * (a ^ (2 * p) + b ^ (2 * p)) * daviesJumpGauge Δ) ≤
        (p : ℝ) ^ 2 * (a ^ (2 * p) + b ^ (2 * p)) * daviesJumpGauge Δ := by
      have hm := mul_le_mul_of_nonneg_right hp_le_sq hnn
      linarith
    exact h1p.trans h2p_le
  rw [hexpand]
  change (1 / 2 : ℝ) * (a ^ p - b ^ p) ^ 2 -
      2 * (p : ℝ) ^ 2 * (a ^ (2 * p) + b ^ (2 * p)) * daviesJumpGauge Δ ≤ _
  linarith

end CKSAlgebra

/-! ### 2. Dirichlet-Domain Closure Under Weights and Powers -/

section DomainClosure

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma abs_exp_sub_exp_le_of_abs_le {M a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have hcase : ∀ {x y : ℝ}, |x| ≤ M → y ≤ x →
      Real.exp x - Real.exp y ≤ Real.exp M * (x - y) := by
    intro x y hx hyx
    have h1 : 1 - Real.exp (y - x) ≤ x - y := by linarith [Real.add_one_le_exp (y - x)]
    have h2 : Real.exp x - Real.exp y = Real.exp x * (1 - Real.exp (y - x)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show x + (y - x) = y by ring]
    rw [h2]
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg x)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self x).trans hx))
        (sub_nonneg.mpr hyx))
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hcase ha h
  · rw [abs_sub_comm, abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hcase hb h

private lemma sq_exp_sub_exp_le_min {M L : ℝ} (_hL : 0 ≤ L) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_bd : ∀ x, |φ x| ≤ M) (hφ_lip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (Real.exp (φ x) - Real.exp (φ y)) ^ 2 ≤
      4 * Real.exp M ^ 2 * min ((‖x - y‖ / (max L 1)⁻¹) ^ 2) 1 := by
  have hR_inv : ‖x - y‖ / (max L 1)⁻¹ = max L 1 * ‖x - y‖ := by
    rw [div_inv_eq_mul, mul_comm]
  rw [hR_inv]
  have hbound_one : (Real.exp (φ x) - Real.exp (φ y)) ^ 2 ≤ 4 * Real.exp M ^ 2 := by
    have ha : |Real.exp (φ x) - Real.exp (φ y)| ≤ 2 * Real.exp M := by
      have hx : Real.exp (φ x) ≤ Real.exp M := Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bd x))
      have hy : Real.exp (φ y) ≤ Real.exp M := Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bd y))
      rw [abs_le]
      constructor <;> linarith [Real.exp_nonneg (φ x), Real.exp_nonneg (φ y)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hsq
    linarith [show (2 * Real.exp M) ^ 2 = 4 * Real.exp M ^ 2 by ring]
  have hbound_lip : (Real.exp (φ x) - Real.exp (φ y)) ^ 2 ≤
      4 * Real.exp M ^ 2 * (max L 1 * ‖x - y‖) ^ 2 := by
    have ha : |Real.exp (φ x) - Real.exp (φ y)| ≤ Real.exp M * (max L 1 * ‖x - y‖) :=
      (abs_exp_sub_exp_le_of_abs_le (hφ_bd x) (hφ_bd y)).trans
        (mul_le_mul_of_nonneg_left
          ((hφ_lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _)))
          (Real.exp_nonneg M))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs, mul_pow] at hsq
    nlinarith [sq_nonneg (Real.exp M), sq_nonneg (max L 1 * ‖x - y‖)]
  rcases le_total ((max L 1 * ‖x - y‖) ^ 2) 1 with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h, mul_one]; exact hbound_one

private lemma daviesJumpGauge_le_min {M L : ℝ} (hM : 0 ≤ M) (_hL : 0 ≤ L)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_bd : ∀ x, |φ x| ≤ M) (hφ_lip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin d)) :
    daviesJumpGauge (φ x - φ y) ≤
      Real.exp (2 * M) ^ 2 * min ((‖x - y‖ / (max L 1)⁻¹) ^ 2) 1 := by
  have hR_inv : ‖x - y‖ / (max L 1)⁻¹ = max L 1 * ‖x - y‖ := by
    rw [div_inv_eq_mul, mul_comm]
  rw [hR_inv, daviesJumpGauge_apply]
  have habs : |φ x - φ y| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith [hφ_bd x, hφ_bd y])
  have h0 : 0 ≤ Real.exp |φ x - φ y| - 1 := sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))
  have h1 : Real.exp |φ x - φ y| - 1 ≤ Real.exp (2 * M) := by
    linarith [Real.exp_le_exp.mpr habs]
  have h2 : Real.exp |φ x - φ y| - 1 ≤ Real.exp (2 * M) * (max L 1 * ‖x - y‖) := by
    have hlin : Real.exp |φ x - φ y| - 1 ≤ Real.exp (2 * M) * |φ x - φ y| := by
      have ha0 : |(|φ x - φ y|)| ≤ 2 * M := by rwa [abs_abs]
      have hb0 : |(0 : ℝ)| ≤ 2 * M := by rw [abs_zero]; linarith
      have hlip := abs_exp_sub_exp_le_of_abs_le ha0 hb0
      rwa [Real.exp_zero, sub_zero, abs_abs, abs_of_nonneg h0] at hlip
    exact hlin.trans (mul_le_mul_of_nonneg_left
      ((hφ_lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _)))
      (Real.exp_nonneg _))
  rcases le_total ((max L 1 * ‖x - y‖) ^ 2) 1 with h | h
  · rw [min_eq_left h, ← mul_pow]
    exact pow_le_pow_left₀ h0 h2 2
  · rw [min_eq_right h, mul_one]
    exact pow_le_pow_left₀ h0 h1 2

private lemma integrable_prod_min_sq_mul_jump (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {R : ℝ} (hR : 0 < R) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g volume)
    (hg_nn : ∀ x, 0 ≤ g x) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g q.1 * min ((‖q.1 - q.2‖ / R) ^ 2) 1 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨L₃, L₄, r₀, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C, hC, hmin⟩ := exists_integral_min_sq_mul_radialProfile_le hadm
  obtain ⟨hmin_int, hmin_le⟩ := hmin R hR
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖
  have hw_nn : ∀ z, 0 ≤ w z := fun z ↦
    mul_nonneg (le_min (sq_nonneg _) zero_le_one) (stableLikeRadialProfile_nonneg d α hψ _)
  have hw_m : Measurable w :=
    (((continuous_norm.div_const R).pow 2).min continuous_const).measurable.mul
      ((measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable)
  have hmaj_sm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        L₃ * (g q.1 * w (q.1 - q.2))) (volume.prod volume) :=
    ((hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hw_m.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).const_mul L₃
  have hmaj_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      L₃ * (g q.1 * w (q.1 - q.2))) (volume.prod volume) := by
    rw [integrable_prod_iff hmaj_sm]
    refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · exact ((hmin_int.comp_sub_left x).const_mul (g x)).const_mul L₃
    · have heq : (fun x ↦ ∫ y, ‖L₃ * (g x * w (x - y))‖) =
          fun x ↦ (L₃ * ∫ z, w z) * g x := by
        ext x
        have hpt : ∀ y, ‖L₃ * (g x * w (x - y))‖ = L₃ * g x * w (x - y) := fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg hκ.L₃_pos.le (mul_nonneg (hg_nn x) (hw_nn _)))]
          ring
        simp_rw [hpt, integral_const_mul, integral_sub_left_eq_self w volume x]
        ring
      rw [heq]
      exact hg.const_mul _
  have hsm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g q.1 * min ((‖q.1 - q.2‖ / R) ^ 2) 1 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) :=
    ((hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((((continuous_fst.sub continuous_snd).norm.div_const R).pow 2).min
        continuous_const).measurable.aestronglyMeasurable).mul
      (measurable_uncurry_stableLikeJumpKernel hψ hκ_has).aestronglyMeasurable
  refine hmaj_int.mono' hsm (ae_of_all _ fun q ↦ ?_)
  have hJ_nn := stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2
  have hm_nn : 0 ≤ min ((‖q.1 - q.2‖ / R) ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hg_nn q.1) hm_nn) hJ_nn)]
  have hJ_le := (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).2
  calc g q.1 * min ((‖q.1 - q.2‖ / R) ^ 2) 1 * stableLikeJumpKernel β α ψ κ q.1 q.2
      ≤ g q.1 * min ((‖q.1 - q.2‖ / R) ^ 2) 1 *
          (L₃ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
        mul_le_mul_of_nonneg_left hJ_le (mul_nonneg (hg_nn q.1) hm_nn)
    _ = L₃ * (g q.1 * w (q.1 - q.2)) := by dsimp only [w]; ring

/-- Multiplication by $e^\varphi$ for a bounded Lipschitz weight $\varphi$ preserves
$L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$. -/
theorem mem_dirichletDomain_exp_mul (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {M L : ℝ} (hL : 0 ≤ L) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_m : Measurable φ) (hφ_bd : ∀ x, |φ x| ≤ M) (hφ_lip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_L2 : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    MemLp (fun x ↦ Real.exp (φ x) * u x) 2 volume ∧
      (fun x ↦ Real.exp (φ x) * u x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have he_m : Measurable (fun x ↦ Real.exp (φ x) * u x) :=
    (Real.continuous_exp.measurable.comp hφ_m).mul hu_dom.1
  have he_L2 : MemLp (fun x ↦ Real.exp (φ x) * u x) 2 volume := by
    refine (hu_L2.const_mul (Real.exp M)).mono he_m.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bd x))) (abs_nonneg _)
  refine ⟨he_L2, he_m, ?_⟩
  rw [univ_prod_univ, integrableOn_univ]
  have hu_sq : Integrable (fun x ↦ (u x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_dom.1.aestronglyMeasurable).mp hu_L2
  have hR_pos : 0 < (max L 1)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right L 1))
  have hmin1 := integrable_prod_min_sq_mul_jump hadm hR_pos hu_sq (fun x ↦ sq_nonneg (u x))
  have hmin2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.2) ^ 2 * min ((‖q.1 - q.2‖ / (max L 1)⁻¹) ^ 2) 1 *
        stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    have hsw := hmin1.swap
    refine hsw.congr (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.comp_def, Prod.swap]
    rw [norm_sub_rev, stableLikeJumpKernel_symm hκ_has.symm]
  have hu_en : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    have h := hu_dom.2
    rwa [univ_prod_univ, integrableOn_univ] at h
  have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * Real.exp M ^ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) +
        8 * Real.exp M ^ 2 * ((u q.2) ^ 2 * min ((‖q.1 - q.2‖ / (max L 1)⁻¹) ^ 2) 1 *
          stableLikeJumpKernel β α ψ κ q.1 q.2)) (volume.prod volume) :=
    (hu_en.const_mul _).add (hmin2.const_mul _)
  have hsm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (Real.exp (φ q.1) * u q.1 - Real.exp (φ q.2) * u q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) :=
    ((((he_m.comp measurable_fst).sub (he_m.comp measurable_snd)).pow_const 2).mul
      (measurable_uncurry_stableLikeJumpKernel hψ hκ_has)).aestronglyMeasurable
  refine hdom.mono' hsm (ae_of_all _ fun q ↦ ?_)
  have hJ := stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ)]
  have hsplit : (Real.exp (φ q.1) * u q.1 - Real.exp (φ q.2) * u q.2) ^ 2 ≤
      2 * Real.exp (φ q.1) ^ 2 * (u q.1 - u q.2) ^ 2 +
        2 * (Real.exp (φ q.1) - Real.exp (φ q.2)) ^ 2 * (u q.2) ^ 2 := by
    have heq : Real.exp (φ q.1) * u q.1 - Real.exp (φ q.2) * u q.2 =
        Real.exp (φ q.1) * (u q.1 - u q.2) + (Real.exp (φ q.1) - Real.exp (φ q.2)) * u q.2 := by
      ring
    rw [heq]
    nlinarith [sq_nonneg (Real.exp (φ q.1) * (u q.1 - u q.2) -
      (Real.exp (φ q.1) - Real.exp (φ q.2)) * u q.2)]
  have hexp_sq : Real.exp (φ q.1) ^ 2 ≤ Real.exp M ^ 2 :=
    pow_le_pow_left₀ (Real.exp_nonneg _)
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bd q.1))) 2
  have hdiff_sq := sq_exp_sub_exp_le_min hL hφ_bd hφ_lip q.1 q.2
  have hcomb : (Real.exp (φ q.1) * u q.1 - Real.exp (φ q.2) * u q.2) ^ 2 ≤
      2 * Real.exp M ^ 2 * (u q.1 - u q.2) ^ 2 +
        8 * Real.exp M ^ 2 * ((u q.2) ^ 2 * min ((‖q.1 - q.2‖ / (max L 1)⁻¹) ^ 2) 1) := by
    have h1 : 2 * Real.exp (φ q.1) ^ 2 * (u q.1 - u q.2) ^ 2 ≤
        2 * Real.exp M ^ 2 * (u q.1 - u q.2) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_sq (by positivity : (0 : ℝ) ≤ 2)) (sq_nonneg _)
    have h2 : 2 * (Real.exp (φ q.1) - Real.exp (φ q.2)) ^ 2 * (u q.2) ^ 2 ≤
        8 * Real.exp M ^ 2 * ((u q.2) ^ 2 * min ((‖q.1 - q.2‖ / (max L 1)⁻¹) ^ 2) 1) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiff_sq (by positivity : (0 : ℝ) ≤ 2)) (sq_nonneg (u q.2))
      linarith
    linarith
  have := mul_le_mul_of_nonneg_right hcomb hJ
  linarith

/-- Positive integer powers of bounded nonnegative functions in $L^2 \cap \mathcal{F}(\mathbb{R}^d)$
remain in $L^2 \cap \mathcal{F}(\mathbb{R}^d)$. -/
theorem mem_dirichletDomain_pow_of_bounds (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {k : ℕ} (hk : 1 ≤ k) {K : ℝ} (hK : 0 ≤ K)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_L2 : MemLp v 2 volume)
    (hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_bd : ∀ x, 0 ≤ v x ∧ v x ≤ K) :
    MemLp (fun x ↦ v x ^ k) 2 volume ∧
      (fun x ↦ v x ^ k) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  have hvm : Measurable (fun x ↦ v x ^ k) := hv_dom.1.pow_const k
  have hk_L2 : MemLp (fun x ↦ v x ^ k) 2 volume := by
    refine (hv_L2.const_mul (K ^ (k - 1))).mono' hvm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h1 : k = (k - 1) + 1 := by omega
    have hpow : v x ^ k = v x ^ (k - 1) * v x := by conv_lhs => rw [h1]; rw [pow_succ]
    rw [Real.norm_of_nonneg (pow_nonneg (hv_bd x).1 k), hpow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hv_bd x).1 (hv_bd x).2 _) (hv_bd x).1
  refine ⟨hk_L2, hvm, ?_⟩
  rw [univ_prod_univ, integrableOn_univ]
  have hv_en : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    have h := hv_dom.2
    rwa [univ_prod_univ, integrableOn_univ] at h
  have hsm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v q.1 ^ k - v q.2 ^ k) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) :=
    ((((hvm.comp measurable_fst).sub (hvm.comp measurable_snd)).pow_const 2).mul
      (measurable_uncurry_stableLikeJumpKernel hψ hκ)).aestronglyMeasurable
  refine (hv_en.const_mul (((k : ℝ) * K ^ (k - 1)) ^ 2)).mono' hsm (ae_of_all _ fun q ↦ ?_)
  have hJ := stableLikeJumpKernel_nonneg hψ hκ q.1 q.2
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ)]
  have hlip : |v q.1 ^ k - v q.2 ^ k| ≤ (k : ℝ) * K ^ (k - 1) * |v q.1 - v q.2| := by
    rw [← sub_mul_geom_sum_eq (v q.1) (v q.2) k, abs_mul]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, v q.1 ^ i * v q.2 ^ (k - 1 - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg (hv_bd q.1).1 _)
        (pow_nonneg (hv_bd q.2).1 _)
    rw [abs_of_nonneg hsum_nn, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc ∑ i ∈ Finset.range k, v q.1 ^ i * v q.2 ^ (k - 1 - i)
        ≤ ∑ _i ∈ Finset.range k, K ^ (k - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i < k := Finset.mem_range.mp hi
          calc v q.1 ^ i * v q.2 ^ (k - 1 - i)
              ≤ K ^ i * K ^ (k - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ (hv_bd q.1).1 (hv_bd q.1).2 i)
                  (pow_le_pow_left₀ (hv_bd q.2).1 (hv_bd q.2).2 _)
                  (pow_nonneg (hv_bd q.2).1 _) (pow_nonneg hK _)
            _ = K ^ (k - 1) := by rw [← pow_add, show i + (k - 1 - i) = k - 1 by omega]
      _ = (k : ℝ) * K ^ (k - 1) := by simp
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  have := mul_le_mul_of_nonneg_right hsq hJ
  linarith

end DomainClosure

/-! ### 3. Continuity and Left-Dini $I_{2p}$ Inequality for $e^\varphi Q_\rho(t) f$ -/

section TiltedMomentDini

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma abs_pow_even_sub_le (q : ℕ) (hq : 1 ≤ q) {K a b : ℝ}
    (ha0 : 0 ≤ a) (haK : a ≤ K) (hb0 : 0 ≤ b) (hbK : b ≤ K) :
    |a ^ (2 * q) - b ^ (2 * q)| ≤ (q : ℝ) * K ^ (2 * q - 2) * |a - b| * (a + b) := by
  have hK : 0 ≤ K := ha0.trans haK
  have h2q : 2 * q = 2 * (q - 1) + 2 := by omega
  have hsq : |a ^ (2 * q) - b ^ (2 * q)| = |(a ^ 2) ^ q - (b ^ 2) ^ q| := by
    rw [← pow_mul, ← pow_mul]
  rw [hsq, ← sub_mul_geom_sum_eq (a ^ 2) (b ^ 2) q, abs_mul]
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range q, (a ^ 2) ^ i * (b ^ 2) ^ (q - 1 - i) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  rw [abs_of_nonneg hsum_nn]
  have hsum_le : ∑ i ∈ Finset.range q, (a ^ 2) ^ i * (b ^ 2) ^ (q - 1 - i) ≤
      (q : ℝ) * K ^ (2 * q - 2) := by
    calc ∑ i ∈ Finset.range q, (a ^ 2) ^ i * (b ^ 2) ^ (q - 1 - i)
        ≤ ∑ _i ∈ Finset.range q, (K ^ 2) ^ (q - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i < q := Finset.mem_range.mp hi
          calc (a ^ 2) ^ i * (b ^ 2) ^ (q - 1 - i)
              ≤ (K ^ 2) ^ i * (K ^ 2) ^ (q - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ ha0 haK 2) _)
                  (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hb0 hbK 2) _)
                  (by positivity) (by positivity)
            _ = (K ^ 2) ^ (q - 1) := by rw [← pow_add, show i + (q - 1 - i) = q - 1 by omega]
      _ = (q : ℝ) * K ^ (2 * q - 2) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← pow_mul]
          congr 2; omega
  have hdiff : |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0)]
  rw [hdiff]
  calc |a - b| * (a + b) * ∑ i ∈ Finset.range q, (a ^ 2) ^ i * (b ^ 2) ^ (q - 1 - i)
      ≤ |a - b| * (a + b) * ((q : ℝ) * K ^ (2 * q - 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (abs_nonneg _) (add_nonneg ha0 hb0))
    _ = (q : ℝ) * K ^ (2 * q - 2) * |a - b| * (a + b) := by ring

private lemma pow_even_sub_le_mul_sub (q : ℕ) (hq : 1 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (2 * q) - b ^ (2 * q) ≤ (2 * q : ℝ) * a ^ (2 * q - 1) * (a - b) := by
  have h2q : 2 * q = (2 * q - 1) + 1 := by omega
  have hdiff : (2 * q : ℝ) * a ^ (2 * q - 1) * (a - b) - (a ^ (2 * q) - b ^ (2 * q)) =
      (a - b) * ∑ i ∈ Finset.range (2 * q), (a ^ (2 * q - 1) - a ^ i * b ^ (2 * q - 1 - i)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    conv_rhs => rw [mul_sub]
    rw [sub_mul_geom_sum_eq a b (2 * q)]
    push_cast; ring
  have hnn : 0 ≤ (a - b) *
      ∑ i ∈ Finset.range (2 * q), (a ^ (2 * q - 1) - a ^ i * b ^ (2 * q - 1 - i)) := by
    rcases le_total b a with h | h
    · refine mul_nonneg (sub_nonneg.mpr h) (Finset.sum_nonneg fun i hi ↦ ?_)
      have hi' : i < 2 * q := Finset.mem_range.mp hi
      have hle : a ^ i * b ^ (2 * q - 1 - i) ≤ a ^ (2 * q - 1) := by
        calc a ^ i * b ^ (2 * q - 1 - i)
            ≤ a ^ i * a ^ (2 * q - 1 - i) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h _) (pow_nonneg ha _)
          _ = a ^ (2 * q - 1) := by rw [← pow_add, show i + (2 * q - 1 - i) = 2 * q - 1 by omega]
      linarith
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (Finset.sum_nonpos fun i hi ↦ ?_)
      have hi' : i < 2 * q := Finset.mem_range.mp hi
      have hge : a ^ (2 * q - 1) ≤ a ^ i * b ^ (2 * q - 1 - i) := by
        calc a ^ (2 * q - 1)
            = a ^ i * a ^ (2 * q - 1 - i) := by
              rw [← pow_add, show i + (2 * q - 1 - i) = 2 * q - 1 by omega]
          _ ≤ a ^ i * b ^ (2 * q - 1 - i) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h _) (pow_nonneg ha _)
      linarith
  linarith

lemma integrable_tilted_pow (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ M_φ M_f : ℝ} (hρ : 0 < ρ) (hM_f : 0 ≤ M_f)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_m : Measurable φ) (hφ_bd : ∀ x, |φ x| ≤ M_φ)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_nn : ∀ᵐ x, 0 ≤ f x) (hf_le : ∀ᵐ x, f x ≤ M_f)
    {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun x ↦ (Real.exp (φ x) * (truncSemigroup hsys hρ).op s f x) ^ k) volume := by
  let Q := truncSemigroup hsys hρ
  have hnn := truncSemigroup_nonneg_ae hsys hρ hs hf_nn
  have hle := truncSemigroup_le_const_ae hsys hρ hs hM_f hf_le
  have hQ_sq : Integrable (fun x ↦ (Q.op s f x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hsm : AEStronglyMeasurable
      (fun x ↦ (Real.exp (φ x) * Q.op s f x) ^ k) volume :=
    (((Real.continuous_exp.measurable.comp hφ_m).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable _)).pow k
  let K : ℝ := Real.exp M_φ * M_f
  refine (hQ_sq.const_mul (K ^ (k - 2) * Real.exp M_φ ^ 2)).mono' hsm ?_
  filter_upwards [hnn, hle] with x hx0 hxM
  have hv0 : 0 ≤ Real.exp (φ x) * Q.op s f x := mul_nonneg (Real.exp_nonneg _) hx0
  have heM : Real.exp (φ x) ≤ Real.exp M_φ :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bd x))
  have hvK : Real.exp (φ x) * Q.op s f x ≤ K :=
    mul_le_mul heM hxM hx0 (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg (pow_nonneg hv0 k)]
  have hsplit : k = (k - 2) + 2 := by omega
  calc (Real.exp (φ x) * Q.op s f x) ^ k
      = (Real.exp (φ x) * Q.op s f x) ^ (k - 2) * (Real.exp (φ x) * Q.op s f x) ^ 2 := by
        conv_lhs => rw [hsplit]
        rw [pow_add]
    _ ≤ K ^ (k - 2) * (Real.exp M_φ * Q.op s f x) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hv0 hvK _)
          (pow_le_pow_left₀ hv0 (mul_le_mul_of_nonneg_right heM hx0) 2)
          (sq_nonneg _) (pow_nonneg (mul_nonneg (Real.exp_nonneg _) hM_f) _)
    _ = K ^ (k - 2) * Real.exp M_φ ^ 2 * (Q.op s f x) ^ 2 := by rw [mul_pow]; ring

private lemma abs_integral_tilted_pow_sub_le {M_φ M_f : ℝ} (hM_f : 0 ≤ M_f)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_bd : ∀ x, |φ x| ≤ M_φ)
    {q : ℕ} (hq : 1 ≤ q) {u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu_nn : ∀ᵐ x, 0 ≤ u x) (hu_le : ∀ᵐ x, u x ≤ M_f)
    (hv_nn : ∀ᵐ x, 0 ≤ v x) (hv_le : ∀ᵐ x, v x ≤ M_f)
    (hint_u : Integrable (fun x ↦ (Real.exp (φ x) * u x) ^ (2 * q)) volume)
    (hint_v : Integrable (fun x ↦ (Real.exp (φ x) * v x) ^ (2 * q)) volume) :
    |(∫ x, (Real.exp (φ x) * u x) ^ (2 * q)) - (∫ x, (Real.exp (φ x) * v x) ^ (2 * q))| ≤
      (q : ℝ) * (Real.exp M_φ * M_f) ^ (2 * q - 2) * Real.exp M_φ ^ 2 *
        (‖u - v‖ * ‖u + v‖) := by
  let K : ℝ := Real.exp M_φ * M_f
  have hK_nn : 0 ≤ K := mul_nonneg (Real.exp_nonneg _) hM_f
  rw [← integral_sub hint_u hint_v]
  have hsub_ae := Lp.coeFn_sub u v
  have hadd_ae := Lp.coeFn_add u v
  have hint_prod : Integrable (fun x ↦ |(u - v) x| * |(u + v) x|) volume :=
    (Lp.memLp (u - v)).abs.integrable_mul (Lp.memLp (u + v)).abs
  have hmono : ∫ x, |(Real.exp (φ x) * u x) ^ (2 * q) - (Real.exp (φ x) * v x) ^ (2 * q)| ≤
      (q : ℝ) * K ^ (2 * q - 2) * Real.exp M_φ ^ 2 *
        ∫ x, |(u - v) x| * |(u + v) x| := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hint_u.sub hint_v).abs (hint_prod.const_mul _) ?_
    filter_upwards [hu_nn, hu_le, hv_nn, hv_le, hsub_ae, hadd_ae]
      with x hu0 huM hv0 hvM hsub hadd
    have heM : Real.exp (φ x) ≤ Real.exp M_φ :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bd x))
    have h1 := abs_pow_even_sub_le q hq (mul_nonneg (Real.exp_nonneg _) hu0)
      (mul_le_mul heM huM hu0 (Real.exp_nonneg _))
      (mul_nonneg (Real.exp_nonneg _) hv0)
      (mul_le_mul heM hvM hv0 (Real.exp_nonneg _))
    have h2 : |Real.exp (φ x) * u x - Real.exp (φ x) * v x| =
        Real.exp (φ x) * |(u - v) x| := by
      rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), hsub, Pi.sub_apply]
    have h3 : Real.exp (φ x) * u x + Real.exp (φ x) * v x =
        Real.exp (φ x) * |(u + v) x| := by
      rw [← mul_add, hadd, Pi.add_apply, abs_of_nonneg (add_nonneg hu0 hv0)]
    rw [h2, h3] at h1
    have h4 : Real.exp (φ x) ^ 2 ≤ Real.exp M_φ ^ 2 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) heM 2
    have hnn : 0 ≤ (q : ℝ) * K ^ (2 * q - 2) * |(u - v) x| * |(u + v) x| := by positivity
    calc |(Real.exp (φ x) * u x) ^ (2 * q) - (Real.exp (φ x) * v x) ^ (2 * q)|
        ≤ (q : ℝ) * K ^ (2 * q - 2) * (Real.exp (φ x) * |(u - v) x|) *
            (Real.exp (φ x) * |(u + v) x|) := h1
      _ = Real.exp (φ x) ^ 2 * ((q : ℝ) * K ^ (2 * q - 2) * |(u - v) x| * |(u + v) x|) := by ring
      _ ≤ Real.exp M_φ ^ 2 * ((q : ℝ) * K ^ (2 * q - 2) * |(u - v) x| * |(u + v) x|) :=
          mul_le_mul_of_nonneg_right h4 hnn
      _ = (q : ℝ) * K ^ (2 * q - 2) * Real.exp M_φ ^ 2 * (|(u - v) x| * |(u + v) x|) := by ring
  have hcs : ∫ x, |(u - v) x| * |(u + v) x| ≤ ‖u - v‖ * ‖u + v‖ := by
    have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (Lp.memLp (u - v)).abs (Lp.memLp (u + v)).abs
    simp only [Pi.abs_apply] at hsq
    have hnorm1 : ∫ x, |(u - v) x| ^ 2 = ‖u - v‖ ^ 2 := by
      simp_rw [sq_abs]
      exact (L2_norm_sq_eq_integral (u - v)).symm
    have hnorm2 : ∫ x, |(u + v) x| ^ 2 = ‖u + v‖ ^ 2 := by
      simp_rw [sq_abs]
      exact (L2_norm_sq_eq_integral (u + v)).symm
    rw [hnorm1, hnorm2, ← mul_pow] at hsq
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc |∫ x, ((Real.exp (φ x) * u x) ^ (2 * q) - (Real.exp (φ x) * v x) ^ (2 * q))|
      ≤ ∫ x, |(Real.exp (φ x) * u x) ^ (2 * q) - (Real.exp (φ x) * v x) ^ (2 * q)| :=
        abs_integral_le_integral_abs
    _ ≤ (q : ℝ) * K ^ (2 * q - 2) * Real.exp M_φ ^ 2 * (‖u - v‖ * ‖u + v‖) :=
        hmono.trans (mul_le_mul_of_nonneg_left hcs (by positivity))

/-- Continuity of $s \mapsto \int (e^{\varphi(x)} (Q_\rho(s) f)(x))^{2q}\,dx$ on $[0, \infty)$
for bounded nonnegative $f \in L^2$ and bounded measurable $\varphi$. -/
theorem truncSemigroup_tiltedMoment_continuousOn (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ M_φ M_f : ℝ} (hρ : 0 < ρ) (hM_f : 0 ≤ M_f)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_m : Measurable φ) (hφ_bd : ∀ x, |φ x| ≤ M_φ)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_nn : ∀ᵐ x, 0 ≤ f x) (hf_le : ∀ᵐ x, f x ≤ M_f) {q : ℕ} (hq : 1 ≤ q) :
    ContinuousOn (fun s ↦ ∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ).op s f x) ^ (2 * q))
      (Ici 0) := by
  let Q := truncSemigroup hsys hρ
  let C : ℝ := (q : ℝ) * (Real.exp M_φ * M_f) ^ (2 * q - 2) * Real.exp M_φ ^ 2 * (2 * ‖f‖)
  have hC_nn : 0 ≤ C := by
    have hK_nn : 0 ≤ Real.exp M_φ * M_f := mul_nonneg (Real.exp_nonneg _) hM_f
    positivity
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hQ_cont := Q.continuousOn_orbit f t ht
  rw [Metric.continuousWithinAt_iff] at hQ_cont
  obtain ⟨δ, hδ, hδ_spec⟩ := hQ_cont (ε / (C + 1)) (div_pos hε (by linarith))
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hQ_dist : ‖Q.op s f - Q.op t f‖ < ε / (C + 1) := by
    simpa only [dist_eq_norm] using hδ_spec hs hdist
  have hbase := abs_integral_tilted_pow_sub_le hM_f hφ_bd hq
    (truncSemigroup_nonneg_ae hsys hρ hs hf_nn)
    (truncSemigroup_le_const_ae hsys hρ hs hM_f hf_le)
    (truncSemigroup_nonneg_ae hsys hρ ht hf_nn)
    (truncSemigroup_le_const_ae hsys hρ ht hM_f hf_le)
    (integrable_tilted_pow hsys hρ hM_f hφ_m hφ_bd hf_nn hf_le hs (k := 2 * q) (by omega))
    (integrable_tilted_pow hsys hρ hM_f hφ_m hφ_bd hf_nn hf_le ht (k := 2 * q) (by omega))
  have hadd_le : ‖Q.op s f + Q.op t f‖ ≤ 2 * ‖f‖ :=
    (norm_add_le _ _).trans (by linarith [Q.norm_op_le hs f, Q.norm_op_le ht f])
  have hK_nn : 0 ≤ Real.exp M_φ * M_f := mul_nonneg (Real.exp_nonneg _) hM_f
  have h1 : |(∫ x, (Real.exp (φ x) * Q.op s f x) ^ (2 * q)) -
      (∫ x, (Real.exp (φ x) * Q.op t f x) ^ (2 * q))| ≤ C * ‖Q.op s f - Q.op t f‖ := by
    calc |(∫ x, (Real.exp (φ x) * Q.op s f x) ^ (2 * q)) -
            (∫ x, (Real.exp (φ x) * Q.op t f x) ^ (2 * q))|
        ≤ (q : ℝ) * (Real.exp M_φ * M_f) ^ (2 * q - 2) * Real.exp M_φ ^ 2 *
            (‖Q.op s f - Q.op t f‖ * (2 * ‖f‖)) :=
          hbase.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hadd_le (norm_nonneg _)) (by positivity))
      _ = C * ‖Q.op s f - Q.op t f‖ := by dsimp only [C]; ring
  rw [Real.dist_eq]
  calc |(∫ x, (Real.exp (φ x) * Q.op s f x) ^ (2 * q)) -
          (∫ x, (Real.exp (φ x) * Q.op t f x) ^ (2 * q))|
      ≤ C * ‖Q.op s f - Q.op t f‖ := h1
    _ ≤ (C + 1) * ‖Q.op s f - Q.op t f‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hQ_dist (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma truncDirichletForm_cks_lower (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ M_φ L_φ G K : ℝ} (hM_φ : 0 ≤ M_φ) (hL_φ : 0 ≤ L_φ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_m : Measurable φ)
    (hφ_bd : ∀ x, |φ x| ≤ M_φ) (hφ_lip : ∀ x y, |φ x - φ y| ≤ L_φ * ‖x - y‖)
    (hgauge : ∀ x, ∫ y, daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y ≤ G)
    {q : ℕ} (hq : 1 ≤ q) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_m : Measurable (fun x ↦ Real.exp (φ x) * w x))
    (hv_bd : ∀ x, 0 ≤ Real.exp (φ x) * w x ∧ Real.exp (φ x) * w x ≤ K)
    (hv2q_int : Integrable (fun x ↦ (Real.exp (φ x) * w x) ^ (2 * q)) volume)
    (hvq_dom : (fun x ↦ (Real.exp (φ x) * w x) ^ q) ∈
      nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hg_dom : (fun x ↦ Real.exp (φ x) * (Real.exp (φ x) * w x) ^ (2 * q - 1)) ∈
      nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    (1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ
        (fun x ↦ (Real.exp (φ x) * w x) ^ q) (fun x ↦ (Real.exp (φ x) * w x) ^ q) -
        4 * (q : ℝ) ^ 2 * G * (∫ x, (Real.exp (φ x) * w x) ^ (2 * q)) ≤
      (q : ℝ) * truncDirichletForm β α ψ κ ρ
        (fun x ↦ Real.exp (φ x) * (Real.exp (φ x) * w x) ^ (2 * q - 1)) w := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * w x
  let g_test : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * v x ^ (2 * q - 1)
  have hR_pos : 0 < (max L_φ 1)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right L_φ 1))
  have hmin_prod := integrable_prod_min_sq_mul_jump hadm hR_pos hv2q_int
    (fun x ↦ pow_nonneg (hv_bd x).1 _)
  have hgauge_prod1 : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        v z.1 ^ (2 * q) * daviesJumpGauge (φ z.1 - φ z.2) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2) (volume.prod volume) := by
    have hsm : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v z.1 ^ (2 * q) * daviesJumpGauge (φ z.1 - φ z.2) *
            aronsonTruncJK β α ψ κ ρ z.1 z.2) (volume.prod volume) :=
      (((hv_m.pow_const (2 * q)).comp measurable_fst).mul
        (measurable_daviesJumpGauge.comp ((hφ_m.comp measurable_fst).sub
          (hφ_m.comp measurable_snd)))).mul
        (measurable_uncurry_truncJumpKernel hψ hκ_has ρ) |>.aestronglyMeasurable
    refine (hmin_prod.const_mul (Real.exp (2 * M_φ) ^ 2)).mono' hsm (ae_of_all _ fun z ↦ ?_)
    have hJ_nn := aronsonTruncJK_nonneg hψ hκ_has ρ z.1 z.2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hv_bd z.1).1 _)
      (daviesJumpGauge_nonneg _)) hJ_nn)]
    have h1 := daviesJumpGauge_le_min hM_φ hL_φ hφ_bd hφ_lip z.1 z.2
    have h2 := truncJumpKernel_le hψ hκ_has ρ z.1 z.2
    calc v z.1 ^ (2 * q) * daviesJumpGauge (φ z.1 - φ z.2) * aronsonTruncJK β α ψ κ ρ z.1 z.2
        ≤ v z.1 ^ (2 * q) * (Real.exp (2 * M_φ) ^ 2 *
            min ((‖z.1 - z.2‖ / (max L_φ 1)⁻¹) ^ 2) 1) *
            stableLikeJumpKernel β α ψ κ z.1 z.2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg (hv_bd z.1).1 _)) h2 hJ_nn
            (mul_nonneg (pow_nonneg (hv_bd z.1).1 _)
              (mul_nonneg (sq_nonneg _) (le_min (sq_nonneg _) zero_le_one)))
      _ = Real.exp (2 * M_φ) ^ 2 * (v z.1 ^ (2 * q) *
            min ((‖z.1 - z.2‖ / (max L_φ 1)⁻¹) ^ 2) 1 *
            stableLikeJumpKernel β α ψ κ z.1 z.2) := by ring
  have hgauge_prod2 : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        v z.2 ^ (2 * q) * daviesJumpGauge (φ z.1 - φ z.2) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2) (volume.prod volume) := by
    have hsw := hgauge_prod1.swap
    refine hsw.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_def, Prod.swap]
    rw [show φ z.2 - φ z.1 = -(φ z.1 - φ z.2) by ring, daviesJumpGauge_neg,
      truncJumpKernel_symm hκ_has.symm]
  have hgauge_sum : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v z.1 ^ (2 * q) + v z.2 ^ (2 * q)) * daviesJumpGauge (φ z.1 - φ z.2) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2) (volume.prod volume) :=
    (hgauge_prod1.add hgauge_prod2).congr (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring)
  have hE_vq : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v z.1 ^ q - v z.2 ^ q) * (v z.1 ^ q - v z.2 ^ q) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2) (volume.prod volume) := by
    have hfull := hvq_dom.2
    rw [univ_prod_univ, integrableOn_univ] at hfull
    have hsm : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (v z.1 ^ q - v z.2 ^ q) * (v z.1 ^ q - v z.2 ^ q) *
            aronsonTruncJK β α ψ κ ρ z.1 z.2) (volume.prod volume) :=
      ((((hvq_dom.1.comp measurable_fst).sub (hvq_dom.1.comp measurable_snd)).mul
        ((hvq_dom.1.comp measurable_fst).sub (hvq_dom.1.comp measurable_snd))).mul
        (measurable_uncurry_truncJumpKernel hψ hκ_has ρ)).aestronglyMeasurable
    refine hfull.mono' hsm (ae_of_all _ fun z ↦ ?_)
    rw [← sq, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (aronsonTruncJK_nonneg hψ hκ_has ρ _ _))]
    exact mul_le_mul_of_nonneg_left (truncJumpKernel_le hψ hκ_has ρ z.1 z.2) (sq_nonneg _)
  have hE_gw : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (g_test z.1 - g_test z.2) * (w z.1 - w z.2) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2) (volume.prod volume) := by
    have hfull := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ_has
      hg_dom hw_dom
    rw [univ_prod_univ, integrableOn_univ] at hfull
    have hsm : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (g_test z.1 - g_test z.2) * (w z.1 - w z.2) *
            aronsonTruncJK β α ψ κ ρ z.1 z.2) (volume.prod volume) :=
      ((((hg_dom.1.comp measurable_fst).sub (hg_dom.1.comp measurable_snd)).mul
        ((hw_dom.1.comp measurable_fst).sub (hw_dom.1.comp measurable_snd))).mul
        (measurable_uncurry_truncJumpKernel hψ hκ_has ρ)).aestronglyMeasurable
    refine hfull.abs.mono' hsm (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (aronsonTruncJK_nonneg hψ hκ_has ρ _ _)]
    conv_rhs => rw [abs_mul, abs_of_nonneg (stableLikeJumpKernel_nonneg hψ hκ_has _ _)]
    exact mul_le_mul_of_nonneg_left (truncJumpKernel_le hψ hκ_has ρ z.1 z.2) (abs_nonneg _)
  have hpt_le : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * ((v z.1 ^ q - v z.2 ^ q) * (v z.1 ^ q - v z.2 ^ q) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2) -
        2 * (q : ℝ) ^ 2 * ((v z.1 ^ (2 * q) + v z.2 ^ (2 * q)) *
          daviesJumpGauge (φ z.1 - φ z.2) * aronsonTruncJK β α ψ κ ρ z.1 z.2) ≤
      (q : ℝ) * ((g_test z.1 - g_test z.2) * (w z.1 - w z.2) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2) := fun z ↦ by
    have hw1 : w z.1 = Real.exp (-φ z.1) * v z.1 := by
      dsimp only [v]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hw2 : w z.2 = Real.exp (-φ z.2) * v z.2 := by
      dsimp only [v]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hcks := cks_pow_tilt_lower hq (hv_bd z.1).1 (hv_bd z.2).1 (φ z.1) (φ z.2)
    have hmul := mul_le_mul_of_nonneg_right hcks (aronsonTruncJK_nonneg hψ hκ_has ρ z.1 z.2)
    dsimp only [g_test]
    rw [hw1, hw2, ← sq]
    linarith
  have hsub_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ((v z.1 ^ q - v z.2 ^ q) * (v z.1 ^ q - v z.2 ^ q) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2) -
        2 * (q : ℝ) ^ 2 * ((v z.1 ^ (2 * q) + v z.2 ^ (2 * q)) *
          daviesJumpGauge (φ z.1 - φ z.2) * aronsonTruncJK β α ψ κ ρ z.1 z.2))
      (volume.prod volume) :=
    (hE_vq.const_mul (1 / 2 : ℝ)).sub (hgauge_sum.const_mul (2 * (q : ℝ) ^ 2))
  have hint_mono := integral_mono hsub_int (hE_gw.const_mul (q : ℝ)) hpt_le
  rw [integral_sub (hE_vq.const_mul _) (hgauge_sum.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_mono
  have hE_vq_eq : ∫ z, (v z.1 ^ q - v z.2 ^ q) * (v z.1 ^ q - v z.2 ^ q) *
      aronsonTruncJK β α ψ κ ρ z.1 z.2 ∂(volume.prod volume) =
      truncDirichletForm β α ψ κ ρ (fun x ↦ v x ^ q) (fun x ↦ v x ^ q) :=
    integral_prod _ hE_vq
  have hE_gw_eq : ∫ z, (g_test z.1 - g_test z.2) * (w z.1 - w z.2) *
      aronsonTruncJK β α ψ κ ρ z.1 z.2 ∂(volume.prod volume) =
      truncDirichletForm β α ψ κ ρ g_test w :=
    integral_prod _ hE_gw
  have hgauge_le : ∫ z, (v z.1 ^ (2 * q) + v z.2 ^ (2 * q)) * daviesJumpGauge (φ z.1 - φ z.2) *
      aronsonTruncJK β α ψ κ ρ z.1 z.2 ∂(volume.prod volume) ≤
      2 * G * ∫ x, v x ^ (2 * q) := by
    have hsplit : ∫ z, (v z.1 ^ (2 * q) + v z.2 ^ (2 * q)) * daviesJumpGauge (φ z.1 - φ z.2) *
        aronsonTruncJK β α ψ κ ρ z.1 z.2 ∂(volume.prod volume) =
        (∫ z, v z.1 ^ (2 * q) * daviesJumpGauge (φ z.1 - φ z.2) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2 ∂(volume.prod volume)) +
        (∫ z, v z.2 ^ (2 * q) * daviesJumpGauge (φ z.1 - φ z.2) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2 ∂(volume.prod volume)) := by
      rw [← integral_add hgauge_prod1 hgauge_prod2]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    have hsymm_eq : ∫ z, v z.2 ^ (2 * q) * daviesJumpGauge (φ z.1 - φ z.2) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2 ∂(volume.prod volume) =
        ∫ z, v z.1 ^ (2 * q) * daviesJumpGauge (φ z.1 - φ z.2) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2 ∂(volume.prod volume) := by
      rw [integral_prod_symm _ hgauge_prod2, integral_prod _ hgauge_prod1]
      refine integral_congr_ae (ae_of_all _ fun y ↦
        integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      dsimp only
      rw [show φ x - φ y = -(φ y - φ x) by ring, daviesJumpGauge_neg,
        truncJumpKernel_symm hκ_has.symm]
    have h1_le : ∫ z, v z.1 ^ (2 * q) * daviesJumpGauge (φ z.1 - φ z.2) *
          aronsonTruncJK β α ψ κ ρ z.1 z.2 ∂(volume.prod volume) ≤
        G * ∫ x, v x ^ (2 * q) := by
      rw [integral_prod _ hgauge_prod1, ← integral_const_mul]
      refine integral_mono hgauge_prod1.integral_prod_left (hv2q_int.const_mul G) fun x ↦ ?_
      have hconst : ∫ y, v x ^ (2 * q) * daviesJumpGauge (φ x - φ y) *
          aronsonTruncJK β α ψ κ ρ x y =
          v x ^ (2 * q) * ∫ y, daviesJumpGauge (φ x - φ y) *
            aronsonTruncJK β α ψ κ ρ x y := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      rw [hconst, mul_comm G]
      exact mul_le_mul_of_nonneg_left (hgauge x) (pow_nonneg (hv_bd x).1 _)
    linarith
  rw [hE_vq_eq, hE_gw_eq] at hint_mono
  have h2q2 : 0 ≤ 2 * (q : ℝ) ^ 2 := by positivity
  nlinarith

/-- Core Left-Dini differential inequality for $I_{2q}(t) = \int (e^{\varphi} Q_\rho(t) f)^{2q}$:
at every $t > 0$, choosing the bounded Dirichlet-domain representative $w_t$ of $Q_\rho(t) f$ and
$v_t = e^\varphi w_t$, we have $v_t^q \in L^2 \cap \mathcal{F}(\mathbb{R}^d)$ and
$$\limsup_{h \downarrow 0} \frac{I_{2q}(t) - I_{2q}(t - h)}{h} \le
  -\frac{1}{2}\,\mathcal{E}_{J_\rho}(v_t^q, v_t^q) + 4 q^2 G\,I_{2q}(t).$$ -/
theorem truncSemigroup_tiltedMoment_dini_le (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ M_φ L_φ G M_f : ℝ} (hρ : 0 < ρ) (hM_φ : 0 ≤ M_φ) (hL_φ : 0 ≤ L_φ)
    (_hG : 0 ≤ G) (hM_f : 0 ≤ M_f)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_m : Measurable φ)
    (hφ_bd : ∀ x, |φ x| ≤ M_φ) (hφ_lip : ∀ x y, |φ x - φ y| ≤ L_φ * ‖x - y‖)
    (hgauge : ∀ x, ∫ y, daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y ≤ G)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_nn : ∀ᵐ x, 0 ≤ f x) (hf_le : ∀ᵐ x, f x ≤ M_f)
    {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp (fun x ↦ v x ^ q) 2 volume ∧
      (fun x ↦ v x ^ q) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (∀ x, 0 ≤ v x ∧ v x ≤ Real.exp M_φ * M_f) ∧
      (v =ᵐ[volume] fun x ↦ Real.exp (φ x) * (truncSemigroup hsys hρ).op t f x) ∧
      ∀ ε > 0, ∀ᶠ h in nhdsWithin 0 (Ioi 0),
        ((∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ).op t f x) ^ (2 * q)) -
          (∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ).op (t - h) f x) ^ (2 * q))) / h <
          -(1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ (fun x ↦ v x ^ q) (fun x ↦ v x ^ q) +
            4 * (q : ℝ) ^ 2 * G *
              (∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ).op t f x) ^ (2 * q)) + ε := by
  let Q := truncSemigroup hsys hρ
  have hadm := hsys.admissible
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨w, hw_L2, hw_dom, hw_ae, hw_bd⟩ :=
    truncSemigroup_exists_rep hsys hρ ht hM_f hf_nn hf_le
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * w x
  have hv_L2_dom := mem_dirichletDomain_exp_mul hadm hL_φ hφ_m hφ_bd hφ_lip hw_L2 hw_dom
  let K : ℝ := Real.exp M_φ * M_f
  have hK_nn : 0 ≤ K := mul_nonneg (Real.exp_nonneg _) hM_f
  have hv_bd : ∀ x, 0 ≤ v x ∧ v x ≤ K := fun x ↦
    ⟨mul_nonneg (Real.exp_nonneg _) (hw_bd x).1,
      mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bd x))) (hw_bd x).2
        (hw_bd x).1 (Real.exp_nonneg _)⟩
  have hv_ae : v =ᵐ[volume] fun x ↦ Real.exp (φ x) * Q.op t f x := by
    filter_upwards [hw_ae] with x hx; dsimp only [v]; rw [hx]
  have hvq_L2_dom := mem_dirichletDomain_pow_of_bounds hψ hκ_has hq hK_nn
    hv_L2_dom.1 hv_L2_dom.2 hv_bd
  have hv2q1_L2_dom := mem_dirichletDomain_pow_of_bounds hψ hκ_has
    (show 1 ≤ 2 * q - 1 by omega) hK_nn hv_L2_dom.1 hv_L2_dom.2 hv_bd
  let g_test : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * v x ^ (2 * q - 1)
  have hg_L2_dom := mem_dirichletDomain_exp_mul hadm hL_φ hφ_m hφ_bd hφ_lip
    hv2q1_L2_dom.1 hv2q1_L2_dom.2
  have hv2q_int : Integrable (fun x ↦ v x ^ (2 * q)) volume :=
    (integrable_tilted_pow hsys hρ hM_f hφ_m hφ_bd hf_nn hf_le ht.le
      (k := 2 * q) (by omega)).congr
      (by filter_upwards [hv_ae] with x hx; rw [← hx])
  have hcks_form := truncDirichletForm_cks_lower hadm hM_φ hL_φ hφ_m hφ_bd hφ_lip hgauge
    hq hw_dom hv_L2_dom.2.1 hv_bd hv2q_int hvq_L2_dom.2 hg_L2_dom.2
  have hderiv := truncSemigroup_hasDerivAt_inner hsys hρ ht f
    hg_L2_dom.1 hw_L2 hg_L2_dom.2 hw_dom hw_ae
  have hv_int_eq : ∫ x, v x ^ (2 * q) =
      ∫ x, (Real.exp (φ x) * Q.op t f x) ^ (2 * q) :=
    integral_congr_ae (by filter_upwards [hv_ae] with x hx; rw [hx])
  refine ⟨v, hvq_L2_dom.1, hvq_L2_dom.2, hv_bd, hv_ae, fun ε hε ↦ ?_⟩
  let gLp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hg_L2_dom.1.toLp g_test
  have hslope := hderiv.tendsto_slope_zero_left
  have hslope_pos : Tendsto (fun h : ℝ ↦ (⟪gLp, Q.op t f⟫ - ⟪gLp, Q.op (t - h) f⟫) / h)
      (nhdsWithin 0 (Ioi 0))
      (nhds (-(1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ g_test w)) := by
    have hneg : Tendsto (fun h : ℝ ↦ -h) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Iio 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact neg_lt_zero.mpr hh
    refine (hslope.comp hneg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [Function.comp_def, smul_eq_mul, sub_eq_add_neg]
    field_simp [hh.ne']
    ring
  have hslope_scaled : Tendsto (fun h : ℝ ↦
      (2 * q : ℝ) * ((⟪gLp, Q.op t f⟫ - ⟪gLp, Q.op (t - h) f⟫) / h))
      (nhdsWithin 0 (Ioi 0))
      (nhds (-(q : ℝ) * truncDirichletForm β α ψ κ ρ g_test w)) := by
    have h := hslope_pos.const_mul (2 * q : ℝ)
    convert h using 2
    ring
  have hev_lt := hslope_scaled.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))
  have hev_ht : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), 0 < h ∧ h ≤ t := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds ht)] with h hh hlt
    exact ⟨hh, hlt.le⟩
  filter_upwards [hev_lt, hev_ht] with h hlt ⟨hh_pos, hh_le⟩
  have hst : 0 ≤ t - h := sub_nonneg.mpr hh_le
  have hint_t := integrable_tilted_pow hsys hρ hM_f hφ_m hφ_bd hf_nn hf_le ht.le
    (k := 2 * q) (by omega)
  have hint_s := integrable_tilted_pow hsys hρ hM_f hφ_m hφ_bd hf_nn hf_le hst
    (k := 2 * q) (by omega)
  have hgt_int : Integrable (fun x ↦ gLp x * Q.op t f x) volume :=
    (Lp.memLp gLp).integrable_mul (Lp.memLp (Q.op t f))
  have hgs_int : Integrable (fun x ↦ gLp x * Q.op (t - h) f x) volume :=
    (Lp.memLp gLp).integrable_mul (Lp.memLp (Q.op (t - h) f))
  have hconv : (∫ x, (Real.exp (φ x) * Q.op t f x) ^ (2 * q)) -
      (∫ x, (Real.exp (φ x) * Q.op (t - h) f x) ^ (2 * q)) ≤
      (2 * q : ℝ) * (⟪gLp, Q.op t f⟫ - ⟪gLp, Q.op (t - h) f⟫) := by
    rw [← integral_sub hint_t hint_s, L2_inner_eq_integral, L2_inner_eq_integral,
      ← integral_sub hgt_int hgs_int, ← integral_const_mul]
    refine integral_mono_ae (hint_t.sub hint_s) ((hgt_int.sub hgs_int).const_mul _) ?_
    filter_upwards [hw_ae, truncSemigroup_nonneg_ae hsys hρ hst hf_nn,
      MemLp.coeFn_toLp hg_L2_dom.1] with x hwx hsx hgx
    have h1 := pow_even_sub_le_mul_sub q hq (hv_bd x).1 (mul_nonneg (Real.exp_nonneg (φ x)) hsx)
    have hvx : Real.exp (φ x) * Q.op t f x = v x := by dsimp only [v]; rw [hwx]
    dsimp only [gLp]
    rw [hvx, hgx]
    have hlin : (2 * q : ℝ) * v x ^ (2 * q - 1) * (v x - Real.exp (φ x) * Q.op (t - h) f x) =
        (2 * q : ℝ) * (g_test x * Q.op t f x - g_test x * Q.op (t - h) f x) := by
      dsimp only [g_test, v]
      rw [hwx]
      ring
    linarith
  have hdiv := div_le_div_of_nonneg_right hconv hh_pos.le
  rw [mul_div_assoc] at hdiv
  rw [hv_int_eq] at hcks_form
  linarith

/-- Tilted $L^{2q}$-moment Grönwall inequality on $[a, b]$ ($0 \le a \le b$):
$$I_{2q}(b) \le \exp(4 q^2 G (b - a))\,I_{2q}(a).$$ -/
theorem truncSemigroup_tiltedMoment_gronwall (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ M_φ L_φ G M_f : ℝ} (hρ : 0 < ρ) (hM_φ : 0 ≤ M_φ) (hL_φ : 0 ≤ L_φ)
    (hG : 0 ≤ G) (hM_f : 0 ≤ M_f)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_m : Measurable φ)
    (hφ_bd : ∀ x, |φ x| ≤ M_φ) (hφ_lip : ∀ x y, |φ x - φ y| ≤ L_φ * ‖x - y‖)
    (hgauge : ∀ x, ∫ y, daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y ≤ G)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_nn : ∀ᵐ x, 0 ≤ f x) (hf_le : ∀ᵐ x, f x ≤ M_f)
    {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ).op b f x) ^ (2 * q) ≤
      Real.exp (4 * (q : ℝ) ^ 2 * G * (b - a)) *
        ∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ).op a f x) ^ (2 * q) := by
  refine dini_gronwall_le hab
    ((truncSemigroup_tiltedMoment_continuousOn hsys hρ hM_f hφ_m hφ_bd hf_nn hf_le hq).mono
      (fun s hs ↦ ha.trans hs.1)) fun s hs ε hε ↦ ?_
  have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
  obtain ⟨v, _, _, _, _, hdini⟩ :=
    truncSemigroup_tiltedMoment_dini_le hsys hρ hM_φ hL_φ hG hM_f hφ_m hφ_bd hφ_lip hgauge
      hf_nn hf_le hq hs_pos
  have hE_nn : 0 ≤ truncDirichletForm β α ψ κ ρ (fun x ↦ v x ^ q) (fun x ↦ v x ^ q) :=
    truncDirichletForm_self_nonneg hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff ρ _
  filter_upwards [hdini ε hε] with h hh
  linarith

end TiltedMomentDini

end ProbabilityTheory
