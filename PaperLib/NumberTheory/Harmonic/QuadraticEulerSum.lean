module

public import PaperLib.NumberTheory.Harmonic.LinearEulerSum

import PaperLib.NumberTheory.Harmonic.SquareDifference

/-!
# Quadratic Odd-Harmonic Euler Sums and Closed-Form Evaluations

This module introduces the two-parameter family of quadratic odd-harmonic Euler sums
$Q^{\mathrm{odd}}_{p,q} = \sum_{k=1}^\infty \frac{h_{k,p}^2}{k^q}$
(`Harmonic.quadraticOddEulerSum`), establishes its sharp divergence thresholds and convergent
order-zero evaluations, proves uniform `Harmonic.oddZeta` majorization, sharp summability for
$q \ge 2$ and $q + 2s > 3$, strict positivity ($Q^{\mathrm{odd}}_{p,q} > 1 > 0$), antitonicity, and
chained upper bounds via `Harmonic.oddHarmonicEulerSum`, evaluates the quadratic inner even-odd
square-difference series, and proves the closed-form evaluation of $Q^{\mathrm{odd}}_{1,2m}$
($m \ge 2$) together with explicit formulas in weights $6$ and $8$, following.

## Main declarations

- `Harmonic.quadraticOddEulerSum`, `Harmonic.not_summable_oddHarmonic_sq_div_pow_of_lt_two`,
  `Harmonic.not_summable_oddHarmonic_zero_sq_div_pow_of_le_three`,
  `Harmonic.hasSum_oddHarmonic_zero_sq_div_pow`, `Harmonic.quadraticOddEulerSum_zero_left`,
  `Harmonic.quadraticOddEulerSum_zero_add_four`: quadratic odd-harmonic Euler sums, divergence
  thresholds, and order-zero evaluations.
- `Harmonic.oddHarmonic_le_oddZeta`, `Harmonic.summable_genHarmonic_sq_div_pow_of_lt`,
  `Harmonic.summable_oddHarmonic_sq_div_pow_of_lt`, `Harmonic.summable_oddHarmonic_sq_div_pow`,
  `Harmonic.one_lt_quadraticOddEulerSum`, `Harmonic.quadraticOddEulerSum_anti_left`,
  `Harmonic.quadraticOddEulerSum_anti_right`,
  `Harmonic.quadraticOddEulerSum_le_oddZeta_mul_oddHarmonicEulerSum`,
  `Harmonic.quadraticOddEulerSum_le_oddZeta_sq_mul_riemannZeta`: summability, positivity,
  monotonicity, and chained `Harmonic.oddZeta` bounds.
- `Harmonic.hasSum_inner_even_quad`, `Harmonic.tsum_inner_even_quad`,
  `Harmonic.quadraticOddEulerSum_one_two_mul`, `Harmonic.tsum_oddHarmonic_one_sq_div_pow_two_mul`,
  `Harmonic.quadraticOddEulerSum_one_four`, `Harmonic.tsum_oddHarmonic_one_sq_div_pow_four`,
  `Harmonic.quadraticOddEulerSum_one_six`, `Harmonic.tsum_oddHarmonic_one_sq_div_pow_six`:
  quadratic inner square-difference series and closed-form evaluations for $m \ge 2$ and
  $2m = 4, 6$.
-/

@[expose] public section

namespace Harmonic

/-! ### Quadratic Odd-Harmonic Euler Sums and Sharp Divergence Thresholds -/

section QuadraticOddEulerSumDefs

/-- For $p, q \in \mathbb{N}$, the quadratic odd-harmonic Euler sum $Q^{\mathrm{odd}}_{p,q}$ is
$\sum_{k=0}^\infty \frac{h_{k+1,p}^2}{(k + 1)^q} = \sum_{k=1}^\infty \frac{h_{k,p}^2}{k^q}$. -/
noncomputable def quadraticOddEulerSum (p q : ℕ) : ℝ :=
  ∑' k : ℕ, oddHarmonic (k + 1) (p : ℝ) ^ 2 / ((k : ℝ) + 1) ^ q

/-- Unfolding identity for `quadraticOddEulerSum`. -/
theorem quadraticOddEulerSum_def (p q : ℕ) :
    quadraticOddEulerSum p q =
      ∑' k : ℕ, oddHarmonic (k + 1) (p : ℝ) ^ 2 / ((k : ℝ) + 1) ^ q := rfl

/-- For every $p \in \mathbb{N}$ and $q < 2$,
$\sum_{k=0}^\infty \frac{h_{k+1,p}^2}{(k + 1)^q}$ is not summable. -/
theorem not_summable_oddHarmonic_sq_div_pow_of_lt_two (p : ℕ) {q : ℕ} (hq : q < 2) :
    ¬ Summable (fun k : ℕ ↦ oddHarmonic (k + 1) (p : ℝ) ^ 2 / ((k : ℝ) + 1) ^ q) := by
  intro hs
  have h1 : ∀ k : ℕ, 1 ≤ oddHarmonic (k + 1) (p : ℝ) ^ 2 := fun k ↦ by
    have hge := (oddHarmonic_one_left (p : ℝ)).symm.trans_le
      (oddHarmonic_mono_left (Nat.succ_pos k) (p : ℝ))
    nlinarith
  have hle : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ q) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by simpa using div_le_div_of_nonneg_right (h1 k) (by positivity)) hs
  have hp : 1 < q := Real.summable_one_div_nat_pow.mp ((summable_nat_add_iff 1).mp hle)
  omega

/-- At $p = 0$ and $q \le 3$, $\sum_{k=0}^\infty \frac{h_{k+1,0}^2}{(k + 1)^q}$ is not summable. -/
theorem not_summable_oddHarmonic_zero_sq_div_pow_of_le_three {q : ℕ} (hq : q ≤ 3) :
    ¬ Summable (fun k : ℕ ↦ oddHarmonic (k + 1) (0 : ℝ) ^ 2 / ((k : ℝ) + 1) ^ q) := by
  intro hs
  have hinv : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs
    rw [oddHarmonic_zero_right, Nat.cast_add, Nat.cast_one, ← one_div]
    have hpow : ((k : ℝ) + 1) ^ q ≤ ((k : ℝ) + 1) ^ 3 :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun m : ℕ ↦ (m : ℝ)⁻¹) 1).mp hinv)

/-- At $p = 0$ and $q \ge 4$, $\sum_{k=0}^\infty \frac{h_{k+1,0}^2}{(k + 1)^q}$ has sum
$\mathrm{Re}\,\zeta(q - 2)$. -/
theorem hasSum_oddHarmonic_zero_sq_div_pow {q : ℕ} (hq : 4 ≤ q) :
    HasSum (fun k : ℕ ↦ oddHarmonic (k + 1) (0 : ℝ) ^ 2 / ((k : ℝ) + 1) ^ q)
      (riemannZeta (((q - 2 : ℕ) : ℂ))).re := by
  refine (hasSum_one_div_nat_add_one_pow (n := q - 2) (by omega)).congr_fun fun k ↦ ?_
  have hexp : q = 2 + (q - 2) := by omega
  have hk_ne : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  conv_lhs =>
    rw [oddHarmonic_zero_right, Nat.cast_add, Nat.cast_one, hexp, pow_add,
      div_mul_eq_div_div, div_self hk_ne]

/-- At $p = 0$ and $q \ge 4$, $Q^{\mathrm{odd}}_{0,q} = \mathrm{Re}\,\zeta(q - 2)$. -/
theorem quadraticOddEulerSum_zero_left {q : ℕ} (hq : 4 ≤ q) :
    quadraticOddEulerSum 0 q = (riemannZeta (((q - 2 : ℕ) : ℂ))).re := by
  rw [quadraticOddEulerSum_def, Nat.cast_zero]
  exact (hasSum_oddHarmonic_zero_sq_div_pow hq).tsum_eq

/-- Convergent order-zero specialization $Q^{\mathrm{odd}}_{0,q+4} = \mathrm{Re}\,\zeta(q + 2)$. -/
@[simp, grind =]
theorem quadraticOddEulerSum_zero_add_four (q : ℕ) :
    quadraticOddEulerSum 0 (q + 4) = (riemannZeta (((q + 2 : ℕ) : ℂ))).re := by
  have h := quadraticOddEulerSum_zero_left (q := q + 4) (by omega)
  rwa [show q + 4 - 2 = q + 2 by omega] at h

end QuadraticOddEulerSumDefs

/-! ### Odd-Zeta Majorization, Summability, Positivity, and Monotonicity -/

section QuadraticHarmonicSummability

open Finset

/-- For $n \ge 2$ and $p \in \mathbb{N}$, $h_{p,n} \le \lambda(n)$. -/
theorem oddHarmonic_le_oddZeta {n : ℕ} (hn : 2 ≤ n) (p : ℕ) :
    oddHarmonic p (n : ℝ) ≤ oddZeta n := by
  rw [oddHarmonic_natCast_eq_sum_range, ← tsum_one_div_two_mul_add_one_pow_eq_oddZeta hn]
  exact (summable_one_div_two_mul_add_one_pow hn).sum_le_tsum (range p) fun _ _ ↦ by positivity

/-- For every $p \in \mathbb{N}$, $h_{p,2} \le \lambda(2)$. -/
theorem oddHarmonic_two_le_oddZeta (p : ℕ) : oddHarmonic p 2 ≤ oddZeta 2 := by
  simpa using oddHarmonic_le_oddZeta (n := 2) le_rfl p

/-- For $q \ge 2$ and $s \in \mathbb{R}$ with $q + 2s > 3$,
$\sum_{k=0}^\infty \frac{H_{k+1,s}^2}{(k + 1)^q}$ is summable. -/
theorem summable_genHarmonic_sq_div_pow_of_lt {q : ℕ} {s : ℝ} (hq : 2 ≤ q)
    (hqs : 3 < (q : ℝ) + 2 * s) :
    Summable (fun k : ℕ ↦ genHarmonic (k + 1) s ^ 2 / ((k : ℝ) + 1) ^ q) := by
  by_cases hs0 : s ≤ 0
  · have hp : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ ((q : ℝ) + 2 * s - 2))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith)).comp_injective (add_left_injective 1)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hp
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hgh : genHarmonic (k + 1) s ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-s) := by
      rw [genHarmonic_eq_sum_range]
      calc ∑ j ∈ range (k + 1), ((j : ℝ) + 1) ^ (-s)
          ≤ ∑ _j ∈ range (k + 1), ((k + 1 : ℕ) : ℝ) ^ (-s) :=
            sum_le_sum fun j hj ↦ Real.rpow_le_rpow (by positivity)
              (by rw [hk_eq]; exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj))
              (neg_nonneg.mpr hs0)
        _ = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-s) := by simp
    have hsq := pow_le_pow_left₀ (genHarmonic_nonneg _ _) hgh 2
    rw [← hk_eq]
    refine (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ (-s)) 2, ← Real.rpow_mul hk1.le,
      ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 2, ← Real.rpow_add hk1,
      ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) q, div_eq_mul_inv, ← Real.rpow_neg hk1.le,
      ← Real.rpow_add hk1, ← Real.rpow_neg hk1.le]
    congr 1; push_cast; ring
  · push Not at hs0
    set ε : ℝ := min s (3 / 4)
    have hε0 : 0 < ε := lt_min hs0 (by norm_num)
    have hε1 : ε < 1 := (min_le_right s (3 / 4)).trans_lt (by norm_num)
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hexp_gt : 1 < (q : ℝ) - 2 + 2 * ε := by
      rcases min_cases s (3 / 4) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hp : Summable (fun k : ℕ ↦
        (1 / (1 - ε)) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ ((q : ℝ) - 2 + 2 * ε))⁻¹) :=
      ((Real.summable_nat_rpow_inv.mpr hexp_gt).comp_injective (add_left_injective 1)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hp
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hgh : genHarmonic (k + 1) s ≤ ((k + 1 : ℕ) : ℝ) ^ (1 - ε) / (1 - ε) :=
      (genHarmonic_anti_right (k + 1) (min_le_left s (3 / 4))).trans
        (genHarmonic_le_rpow_div_one_sub (k + 1) hε0 hε1)
    have hsq := pow_le_pow_left₀ (genHarmonic_nonneg _ _) hgh 2
    rw [← hk_eq]
    refine (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq ?_
    calc (((k + 1 : ℕ) : ℝ) ^ (1 - ε) / (1 - ε)) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ q
        = (1 / (1 - ε)) ^ 2 * ((((k + 1 : ℕ) : ℝ) ^ (1 - ε)) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ q) := by
          ring
      _ = (1 / (1 - ε)) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ ((q : ℝ) - 2 + 2 * ε))⁻¹ := by
          congr 1
          rw [← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ (1 - ε)) 2, ← Real.rpow_mul hk1.le,
            ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) q, div_eq_mul_inv, ← Real.rpow_neg hk1.le,
            ← Real.rpow_add hk1, ← Real.rpow_neg hk1.le]
          congr 1; push_cast; ring

/-- For $q \ge 2$ and $s \in \mathbb{R}$ with $q + 2s > 3$,
$\sum_{k=0}^\infty \frac{h_{k+1,s}^2}{(k + 1)^q}$ is summable. -/
theorem summable_oddHarmonic_sq_div_pow_of_lt {q : ℕ} {s : ℝ} (hq : 2 ≤ q)
    (hqs : 3 < (q : ℝ) + 2 * s) :
    Summable (fun k : ℕ ↦ oddHarmonic (k + 1) s ^ 2 / ((k : ℝ) + 1) ^ q) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_genHarmonic_sq_div_pow_of_lt hq hqs).mul_left (max 1 ((2 : ℝ) ^ (-s)) ^ 2))
  have hsq := pow_le_pow_left₀ (oddHarmonic_nonneg _ _)
    (oddHarmonic_le_max_mul_genHarmonic (k + 1) s) 2
  rw [mul_pow] at hsq; rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsq (by positivity)

/-- For $p \ge 1$ and $q \ge 2$, the series defining `quadraticOddEulerSum` at $(p, q)$ is
summable. -/
theorem summable_oddHarmonic_sq_div_pow {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    Summable (fun k : ℕ ↦ oddHarmonic (k + 1) (p : ℝ) ^ 2 / ((k : ℝ) + 1) ^ q) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact summable_oddHarmonic_sq_div_pow_of_lt hq (by linarith)

/-- For $m \ge 2$, $\sum_{k=0}^\infty \frac{h_{k+1,1}^2}{(k + 1)^{2m}}$ is summable. -/
theorem summable_oddHarmonic_one_sq_div_pow_two_mul {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun k : ℕ ↦ oddHarmonic (k + 1) 1 ^ 2 / ((k : ℝ) + 1) ^ (2 * m)) := by
  simpa using summable_oddHarmonic_sq_div_pow (p := 1) (q := 2 * m) le_rfl (by omega)

/-- For $a, b \ge 1$ and $m \ge 2$, $\sum_{k=0}^\infty \frac{h_{k+1,a} H_{k+1,b}}{(k + 1)^m}$ is
summable. -/
theorem summable_oddHarmonic_mul_genHarmonic_div_pow {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : 2 ≤ m) :
    Summable (fun k : ℕ ↦
      oddHarmonic (k + 1) (a : ℝ) * genHarmonic (k + 1) (b : ℝ) / ((k : ℝ) + 1) ^ m) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (mul_nonneg (oddHarmonic_nonneg _ _) (genHarmonic_nonneg _ _))
      (by positivity))
    (fun k ↦ ?_) (summable_genHarmonic_sq_div_pow_of_lt (s := 1) hm (by linarith))
  have h1 : oddHarmonic (k + 1) (a : ℝ) ≤ genHarmonic (k + 1) 1 :=
    (oddHarmonic_anti_right (k + 1) (Nat.one_le_cast.mpr ha)).trans
      (oddHarmonic_le_genHarmonic (k + 1) zero_le_one)
  have h2 : genHarmonic (k + 1) (b : ℝ) ≤ genHarmonic (k + 1) 1 :=
    genHarmonic_anti_right (k + 1) (Nat.one_le_cast.mpr hb)
  rw [sq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul h1 h2 (genHarmonic_nonneg _ _) (genHarmonic_nonneg _ _)) (by positivity)

/-- For $a, b \ge 1$ and $m \ge 2$, $\sum_{k=0}^\infty \frac{h_{k+1,a} h_{k+1,b}}{(k + 1)^m}$ is
summable. -/
theorem summable_oddHarmonic_mul_oddHarmonic_div_pow {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : 2 ≤ m) :
    Summable (fun k : ℕ ↦
      oddHarmonic (k + 1) (a : ℝ) * oddHarmonic (k + 1) (b : ℝ) / ((k : ℝ) + 1) ^ m) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (mul_nonneg (oddHarmonic_nonneg _ _) (oddHarmonic_nonneg _ _))
      (by positivity))
    (fun k ↦ ?_) (summable_oddHarmonic_mul_genHarmonic_div_pow ha hb hm)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (oddHarmonic_le_genHarmonic (k + 1) (Nat.cast_nonneg b))
      (oddHarmonic_nonneg _ _)) (by positivity)

end QuadraticHarmonicSummability

section QuadraticEulerSumBounds

open Finset

/-- For $p \ge 1$ and $q \ge 2$, $Q^{\mathrm{odd}}_{p,q} > 1$. -/
theorem one_lt_quadraticOddEulerSum {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    1 < quadraticOddEulerSum p q := by
  have hsum := (summable_oddHarmonic_sq_div_pow hp hq).sum_le_tsum ({0, 1} : Finset ℕ) fun _ _ ↦ by
    positivity
  rw [sum_pair (by decide), ← quadraticOddEulerSum_def] at hsum
  have h0 : oddHarmonic (0 + 1) (p : ℝ) ^ 2 / (((0 : ℕ) : ℝ) + 1) ^ q = 1 := by simp
  have h1 : 0 < oddHarmonic (1 + 1) (p : ℝ) ^ 2 / (((1 : ℕ) : ℝ) + 1) ^ q :=
    div_pos (pow_pos (oddHarmonic_pos (Nat.succ_pos 1) (p : ℝ)) 2) (by positivity)
  linarith

/-- For $p \ge 1$ and $q \ge 2$, $Q^{\mathrm{odd}}_{p,q} > 0$. -/
theorem quadraticOddEulerSum_pos {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    0 < quadraticOddEulerSum p q :=
  zero_lt_one.trans (one_lt_quadraticOddEulerSum hp hq)

/-- For $p \ge 1$ and $q \ge 2$, $0 \le Q^{\mathrm{odd}}_{p,q}$. -/
theorem quadraticOddEulerSum_nonneg {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    0 ≤ quadraticOddEulerSum p q :=
  (quadraticOddEulerSum_pos hp hq).le

/-- Antitonicity of `quadraticOddEulerSum` in its first argument on $p \ge 1$ for $q \ge 2$. -/
theorem quadraticOddEulerSum_anti_left {p₁ p₂ q : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂)
    (hq : 2 ≤ q) :
    quadraticOddEulerSum p₂ q ≤ quadraticOddEulerSum p₁ q := by
  rw [quadraticOddEulerSum_def, quadraticOddEulerSum_def]
  refine (summable_oddHarmonic_sq_div_pow (hp₁.trans hp) hq).tsum_le_tsum (fun k ↦ ?_)
    (summable_oddHarmonic_sq_div_pow hp₁ hq)
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (oddHarmonic_nonneg _ _)
      (oddHarmonic_anti_right (k + 1) (Nat.cast_le.mpr hp)) 2) (by positivity)

/-- Antitonicity of `quadraticOddEulerSum` in its second argument on $q \ge 2$ for $p \ge 1$. -/
theorem quadraticOddEulerSum_anti_right {p q₁ q₂ : ℕ} (hp : 1 ≤ p) (hq₁ : 2 ≤ q₁)
    (hq : q₁ ≤ q₂) :
    quadraticOddEulerSum p q₂ ≤ quadraticOddEulerSum p q₁ := by
  rw [quadraticOddEulerSum_def, quadraticOddEulerSum_def]
  refine (summable_oddHarmonic_sq_div_pow hp (hq₁.trans hq)).tsum_le_tsum (fun k ↦ ?_)
    (summable_oddHarmonic_sq_div_pow hp hq₁)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hq)

/-- For $p \ge 2$ and $q \ge 2$, $T^1_{p,q} \le \lambda(p)\,\mathrm{Re}\,\zeta(q)$. -/
theorem oddHarmonicEulerSum_le_oddZeta_mul_riemannZeta {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    oddHarmonicEulerSum p q ≤ oddZeta p * (riemannZeta (q : ℂ)).re := by
  rw [oddHarmonicEulerSum_def, ← tsum_one_div_nat_add_one_pow hq, ← tsum_mul_left]
  refine (summable_oddHarmonicEulerSum (by omega) hq).tsum_le_tsum (fun k ↦ ?_)
    ((summable_one_div_nat_add_one_pow hq).mul_left (oddZeta p))
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (oddHarmonic_le_oddZeta hp (k + 1)) (by positivity)

/-- For $p \ge 2$ and $q \ge 2$, $Q^{\mathrm{odd}}_{p,q} \le \lambda(p)\,T^1_{p,q}$. -/
theorem quadraticOddEulerSum_le_oddZeta_mul_oddHarmonicEulerSum {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) :
    quadraticOddEulerSum p q ≤ oddZeta p * oddHarmonicEulerSum p q := by
  rw [quadraticOddEulerSum_def, oddHarmonicEulerSum_def, ← tsum_mul_left]
  refine (summable_oddHarmonic_sq_div_pow (by omega) hq).tsum_le_tsum (fun k ↦ ?_)
    ((summable_oddHarmonicEulerSum (by omega) hq).mul_left (oddZeta p))
  rw [sq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (oddHarmonic_le_oddZeta hp (k + 1)) (oddHarmonic_nonneg _ _))
    (by positivity)

/-- For $p \ge 2$ and $q \ge 2$, $\lambda(p)\,T^1_{p,q} \le \lambda(p)^2\,\mathrm{Re}\,\zeta(q)$. -/
theorem oddZeta_mul_oddHarmonicEulerSum_le_oddZeta_sq_mul_riemannZeta {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) :
    oddZeta p * oddHarmonicEulerSum p q ≤ oddZeta p ^ 2 * (riemannZeta (q : ℂ)).re := by
  calc oddZeta p * oddHarmonicEulerSum p q
      ≤ oddZeta p * (oddZeta p * (riemannZeta (q : ℂ)).re) :=
        mul_le_mul_of_nonneg_left (oddHarmonicEulerSum_le_oddZeta_mul_riemannZeta hp hq)
          (oddZeta_pos hp).le
    _ = oddZeta p ^ 2 * (riemannZeta (q : ℂ)).re := by ring

/-- For $p \ge 2$ and $q \ge 2$,
$Q^{\mathrm{odd}}_{p,q} \le \lambda(p)^2\,\mathrm{Re}\,\zeta(q)$. -/
theorem quadraticOddEulerSum_le_oddZeta_sq_mul_riemannZeta {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) :
    quadraticOddEulerSum p q ≤ oddZeta p ^ 2 * (riemannZeta (q : ℂ)).re :=
  (quadraticOddEulerSum_le_oddZeta_mul_oddHarmonicEulerSum hp hq).trans
    (oddZeta_mul_oddHarmonicEulerSum_le_oddZeta_sq_mul_riemannZeta hp hq)

end QuadraticEulerSumBounds

/-! ### Quadratic Inner Even-Odd Square-Difference Series -/

section InnerSquareDifferenceQuadratic

open Finset

private lemma sum_Icc_one_div_pow_mul_pow_sub (u : ℝ) (N : ℕ) :
    (∑ q ∈ Icc 1 N, 1 / (u ^ (2 * q) * u ^ (2 * (N + 1 - q)))) =
      (N : ℝ) / u ^ (2 * N + 2) := by
  have heq_q : ∀ q ∈ Icc 1 N,
      1 / (u ^ (2 * q) * u ^ (2 * (N + 1 - q))) = 1 / u ^ (2 * N + 2) := by
    intro q hq; rw [mem_Icc] at hq; rw [← pow_add]; congr 2; omega
  rw [sum_congr rfl heq_q, sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega,
    nsmul_eq_mul, mul_one_div]

private lemma one_div_sq_sub_sq_mul_sub_even_pow {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u ^ 2 - v ^ 2 ≠ 0) (s : ℕ) :
    (1 / u ^ (2 * s) - 1 / v ^ (2 * s)) / (u ^ 2 - v ^ 2) =
      -(∑ q ∈ Icc 1 s, 1 / (u ^ (2 * q) * v ^ (2 * (s + 1 - q)))) := by
  have hdd := div_pow_sub_div_pow_div_sub (pow_ne_zero 2 hu) (pow_ne_zero 2 hv) huv s
  have hsum_q : (∑ q ∈ Icc 1 s, 1 / ((u ^ 2) ^ q * (v ^ 2) ^ (s + 1 - q))) =
      ∑ q ∈ Icc 1 s, 1 / (u ^ (2 * q) * v ^ (2 * (s + 1 - q))) :=
    sum_congr rfl fun q _ ↦ by rw [← pow_mul, ← pow_mul]
  rwa [← pow_mul, ← pow_mul, hsum_q] at hdd

private lemma hasSum_inner_even_quad_diag (r i : ℕ) :
    HasSum (fun k : ℕ ↦
      1 / ((2 * ((k : ℝ) + 1)) ^ (2 * r) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2)))
      (3 / 8 * (riemannZeta 2).re / (2 * (i : ℝ) + 1) ^ (2 * r + 2) -
        1 / 2 * (∑ q ∈ Icc 1 (r + 1),
          1 / ((2 * (i : ℝ) + 1) ^ (2 * q) * (2 * (i : ℝ) + 1) ^ (2 * (r + 2 - q)))) +
        ∑ p ∈ Icc 1 r,
          (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
            ∑ q ∈ Icc 1 (r + 1 - p),
              1 / ((2 * (i : ℝ) + 1) ^ (2 * q) *
                (2 * (i : ℝ) + 1) ^ (2 * (r + 2 - p - q)))) := by
  let u : ℝ := 2 * (i : ℝ) + 1
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have h1 := (hasSum_one_div_even_sq_sub_odd_sq_sq i).mul_left (1 / u ^ (2 * r))
  have h2 := (hasSum_one_div_even_sq_sub_odd_sq i).mul_left ((r : ℝ) / u ^ (2 * r + 2))
  have h3 : HasSum (fun k : ℕ ↦ ∑ p ∈ Icc 1 r,
        ((r + 1 - p : ℕ) : ℝ) / ((u ^ 2) ^ (r + 2 - p) * ((2 * ((k : ℝ) + 1)) ^ 2) ^ p))
      (∑ p ∈ Icc 1 r,
        ((r + 1 - p : ℕ) : ℝ) * (riemannZeta (((2 * p : ℕ) : ℂ))).re /
          ((2 : ℝ) ^ (2 * p) * u ^ (2 * (r + 2 - p)))) := by
    refine hasSum_sum fun p hp ↦ ?_
    rw [mem_Icc] at hp
    have hz := (hasSum_one_div_nat_add_one_pow (n := 2 * p) (by omega)).mul_left
      (((r + 1 - p : ℕ) : ℝ) / ((2 : ℝ) ^ (2 * p) * u ^ (2 * (r + 2 - p))))
    rw [div_mul_eq_mul_div] at hz
    refine hz.congr_fun ?_
    intro k
    rw [← pow_mul u, ← pow_mul (2 * ((k : ℝ) + 1)), mul_pow]
    ring
  have hcomb := (h1.sub h2).add h3
  have hval : 1 / u ^ (2 * r) *
        (3 / 8 * (riemannZeta 2).re / u ^ 2 - 1 / (2 * u ^ 4)) -
      (r : ℝ) / u ^ (2 * r + 2) * (1 / (2 * u ^ 2)) +
      (∑ p ∈ Icc 1 r, ((r + 1 - p : ℕ) : ℝ) * (riemannZeta (((2 * p : ℕ) : ℂ))).re /
        ((2 : ℝ) ^ (2 * p) * u ^ (2 * (r + 2 - p)))) =
      3 / 8 * (riemannZeta 2).re / u ^ (2 * r + 2) -
        1 / 2 * (∑ q ∈ Icc 1 (r + 1), 1 / (u ^ (2 * q) * u ^ (2 * (r + 2 - q)))) +
        ∑ p ∈ Icc 1 r, (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
          ∑ q ∈ Icc 1 (r + 1 - p),
            1 / (u ^ (2 * q) * u ^ (2 * (r + 2 - p - q))) := by
    have hconst1 := sum_Icc_one_div_pow_mul_pow_sub u (r + 1)
    rw [Nat.cast_add, Nat.cast_one, show 2 * (r + 1) + 2 = 2 * r + 4 by omega] at hconst1
    have hconst2 : (∑ p ∈ Icc 1 r, (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
          ∑ q ∈ Icc 1 (r + 1 - p), 1 / (u ^ (2 * q) * u ^ (2 * (r + 2 - p - q)))) =
        ∑ p ∈ Icc 1 r, ((r + 1 - p : ℕ) : ℝ) * (riemannZeta (((2 * p : ℕ) : ℂ))).re /
          ((2 : ℝ) ^ (2 * p) * u ^ (2 * (r + 2 - p))) := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [mem_Icc] at hp
      have hs := sum_Icc_one_div_pow_mul_pow_sub u (r + 1 - p)
      rw [show r + 1 - p + 1 = r + 2 - p by omega,
        show 2 * (r + 1 - p) + 2 = 2 * (r + 2 - p) by omega] at hs
      rw [hs]; ring
    rw [hconst1, hconst2]
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hp2 : u ^ (2 * r + 4) = u ^ (2 * r) * u ^ 2 * u ^ 2 := by rw [← pow_add, ← pow_add]
    rw [pow_add u (2 * r) 2, hp2, show u ^ 4 = u ^ 2 * u ^ 2 by ring]
    field_simp [hu_ne]; ring
  dsimp [u] at hcomb hval
  rw [hval] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  have hw_ne : (2 * ((k : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
  have ha_ne : (2 * (i : ℝ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
  have hpfd := one_div_pow_mul_sub_sq_eq hw_ne ha_ne (even_sq_sub_odd_sq_ne_zero k i) r
  have hpow_u2 : ((2 * (i : ℝ) + 1) ^ 2) ^ (r + 1) = (2 * (i : ℝ) + 1) ^ (2 * r + 2) := by
    rw [← pow_mul, Nat.mul_add]
  have hmul_sq :
      (2 * ((k : ℝ) + 1)) ^ (2 * r) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2) =
      (2 * ((k : ℝ) + 1)) ^ (2 * r) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2) ^ 2 := by
    ring
  rw [← pow_mul, ← pow_mul, hpow_u2] at hpfd
  rw [hmul_sq, hpfd, one_div_mul_one_div, mul_one_div, div_div]

private lemma hasSum_inner_even_quad_offdiag (r : ℕ) {i j : ℕ} (hij : i ≠ j) :
    HasSum (fun k : ℕ ↦
      1 / ((2 * ((k : ℝ) + 1)) ^ (2 * r) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (j : ℝ) + 1) ^ 2)))
      (-(1 / 2 * (∑ q ∈ Icc 1 (r + 1),
          1 / ((2 * (i : ℝ) + 1) ^ (2 * q) * (2 * (j : ℝ) + 1) ^ (2 * (r + 2 - q))))) +
        ∑ p ∈ Icc 1 r,
          (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
            ∑ q ∈ Icc 1 (r + 1 - p),
              1 / ((2 * (i : ℝ) + 1) ^ (2 * q) *
                (2 * (j : ℝ) + 1) ^ (2 * (r + 2 - p - q)))) := by
  let u : ℝ := 2 * (i : ℝ) + 1
  let v : ℝ := 2 * (j : ℝ) + 1
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have huv_ne : u ^ 2 - v ^ 2 ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp (by rwa [sq_sub_sq] at h0) with h1 | h1
    · exact absurd h1 (add_pos hu_pos hv_pos).ne'
    · dsimp [u, v] at h1
      have hij_eq : (i : ℝ) = (j : ℝ) := by
        have h2 := sub_eq_zero.mp h1
        have h3 : 2 * (i : ℝ) = 2 * (j : ℝ) := add_right_cancel h2
        exact mul_left_cancel₀ two_ne_zero h3
      exact hij (Nat.cast_injective hij_eq)
  have hi_sum := hasSum_one_div_even_pow_mul_even_sq_sub_odd_sq r i
  have hj_sum := hasSum_one_div_even_pow_mul_even_sq_sub_odd_sq r j
  have hcomb := (hi_sum.sub hj_sum).mul_left (1 / (u ^ 2 - v ^ 2))
  have hval : 1 / (u ^ 2 - v ^ 2) *
      ((1 / (2 * u ^ (2 * r + 2)) -
        ∑ p ∈ Icc 1 r, (riemannZeta (((2 * p : ℕ) : ℂ))).re /
          ((2 : ℝ) ^ (2 * p) * u ^ (2 * (r + 1 - p)))) -
      (1 / (2 * v ^ (2 * r + 2)) -
        ∑ p ∈ Icc 1 r, (riemannZeta (((2 * p : ℕ) : ℂ))).re /
          ((2 : ℝ) ^ (2 * p) * v ^ (2 * (r + 1 - p))))) =
      -(1 / 2 * (∑ q ∈ Icc 1 (r + 1), 1 / (u ^ (2 * q) * v ^ (2 * (r + 2 - q))))) +
        ∑ p ∈ Icc 1 r, (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
          ∑ q ∈ Icc 1 (r + 1 - p),
            1 / (u ^ (2 * q) * v ^ (2 * (r + 2 - p - q))) := by
    have hhead : 1 / (u ^ 2 - v ^ 2) * (1 / (2 * u ^ (2 * r + 2)) - 1 / (2 * v ^ (2 * r + 2))) =
        -(1 / 2 * ∑ q ∈ Icc 1 (r + 1), 1 / (u ^ (2 * q) * v ^ (2 * (r + 2 - q)))) := by
      have hdd := one_div_sq_sub_sq_mul_sub_even_pow hu_pos.ne' hv_pos.ne' huv_ne (r + 1)
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, show r + 1 + 1 = r + 2 by omega] at hdd
      calc 1 / (u ^ 2 - v ^ 2) * (1 / (2 * u ^ (2 * r + 2)) - 1 / (2 * v ^ (2 * r + 2)))
          = 1 / 2 * ((1 / u ^ (2 * r + 2) - 1 / v ^ (2 * r + 2)) / (u ^ 2 - v ^ 2)) := by
            rw [← div_div, ← div_div]; ring
        _ = -(1 / 2 * ∑ q ∈ Icc 1 (r + 1), 1 / (u ^ (2 * q) * v ^ (2 * (r + 2 - q)))) := by
          rw [hdd, mul_neg]
    have htail : 1 / (u ^ 2 - v ^ 2) *
        ((∑ p ∈ Icc 1 r, (riemannZeta (((2 * p : ℕ) : ℂ))).re /
          ((2 : ℝ) ^ (2 * p) * v ^ (2 * (r + 1 - p)))) -
        ∑ p ∈ Icc 1 r, (riemannZeta (((2 * p : ℕ) : ℂ))).re /
          ((2 : ℝ) ^ (2 * p) * u ^ (2 * (r + 1 - p)))) =
        ∑ p ∈ Icc 1 r, (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
          ∑ q ∈ Icc 1 (r + 1 - p), 1 / (u ^ (2 * q) * v ^ (2 * (r + 2 - p - q))) := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [mem_Icc] at hp
      have hdd := one_div_sq_sub_sq_mul_sub_even_pow hu_pos.ne' hv_pos.ne' huv_ne (r + 1 - p)
      have hsum_q :
          (∑ q ∈ Icc 1 (r + 1 - p), 1 / (u ^ (2 * q) * v ^ (2 * (r + 1 - p + 1 - q)))) =
          ∑ q ∈ Icc 1 (r + 1 - p), 1 / (u ^ (2 * q) * v ^ (2 * (r + 2 - p - q))) :=
        sum_congr rfl fun q hq ↦ by
          rw [mem_Icc] at hq; rw [show r + 1 - p + 1 - q = r + 2 - p - q by omega]
      rw [hsum_q] at hdd
      let c : ℝ := (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p)
      have hfactor : 1 / (u ^ 2 - v ^ 2) *
          ((riemannZeta (((2 * p : ℕ) : ℂ))).re / ((2 : ℝ) ^ (2 * p) * v ^ (2 * (r + 1 - p))) -
            (riemannZeta (((2 * p : ℕ) : ℂ))).re / ((2 : ℝ) ^ (2 * p) * u ^ (2 * (r + 1 - p)))) =
          -(c * ((1 / u ^ (2 * (r + 1 - p)) - 1 / v ^ (2 * (r + 1 - p))) / (u ^ 2 - v ^ 2))) := by
        dsimp [c]; rw [← div_div, ← div_div]; ring
      rw [hfactor, hdd, mul_neg, neg_neg]
    rw [← hhead, ← htail, ← mul_add]
    congr 1; abel
  dsimp [u, v] at hcomb hval
  rw [hval] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  have hwr_ne : (2 * ((k : ℝ) + 1)) ^ (2 * r) ≠ 0 := by positivity
  have hwi_ne := even_sq_sub_odd_sq_ne_zero k i
  have hwj_ne := even_sq_sub_odd_sq_ne_zero k j
  dsimp [u, v] at huv_ne
  rw [div_sub_div _ _ (mul_ne_zero hwr_ne hwi_ne) (mul_ne_zero hwr_ne hwj_ne),
    one_div_mul_eq_div, div_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hwr_ne hwi_ne) hwj_ne)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hwr_ne hwi_ne) (mul_ne_zero hwr_ne hwj_ne)) huv_ne)]
  ring

/-- Unified inner quadratic even-odd square-difference series for all $r, i, j \in \mathbb{N}$. -/
theorem hasSum_inner_even_quad (r i j : ℕ) :
    HasSum (fun k : ℕ ↦
      1 / ((2 * ((k : ℝ) + 1)) ^ (2 * r) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (j : ℝ) + 1) ^ 2)))
      ((if i = j then 3 / 8 * (riemannZeta 2).re / (2 * (i : ℝ) + 1) ^ (2 * r + 2) else 0) -
        1 / 2 * (∑ q ∈ Icc 1 (r + 1),
          1 / ((2 * (i : ℝ) + 1) ^ (2 * q) * (2 * (j : ℝ) + 1) ^ (2 * (r + 2 - q)))) +
        ∑ p ∈ Icc 1 r,
          (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
            ∑ q ∈ Icc 1 (r + 1 - p),
              1 / ((2 * (i : ℝ) + 1) ^ (2 * q) *
                (2 * (j : ℝ) + 1) ^ (2 * (r + 2 - p - q)))) := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; exact hasSum_inner_even_quad_diag r i
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, zero_sub]
    exact hasSum_inner_even_quad_offdiag r hij

/-- Exact `tsum` formula for the inner quadratic even-odd square-difference series for all
$r, i, j \in \mathbb{N}$. -/
theorem tsum_inner_even_quad (r i j : ℕ) :
    (∑' k : ℕ,
      1 / ((2 * ((k : ℝ) + 1)) ^ (2 * r) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (j : ℝ) + 1) ^ 2))) =
      (if i = j then 3 / 8 * (riemannZeta 2).re / (2 * (i : ℝ) + 1) ^ (2 * r + 2) else 0) -
        1 / 2 * (∑ q ∈ Icc 1 (r + 1),
          1 / ((2 * (i : ℝ) + 1) ^ (2 * q) * (2 * (j : ℝ) + 1) ^ (2 * (r + 2 - q)))) +
        ∑ p ∈ Icc 1 r,
          (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
            ∑ q ∈ Icc 1 (r + 1 - p),
              1 / ((2 * (i : ℝ) + 1) ^ (2 * q) *
                (2 * (j : ℝ) + 1) ^ (2 * (r + 2 - p - q))) :=
  (hasSum_inner_even_quad r i j).tsum_eq

end InnerSquareDifferenceQuadratic

/-! ### Three-Variable Square-Difference Fubini and Closed-Form Evaluations -/

section ThreeVariableSquareDifferenceFubini

private lemma abs_quad_even_odd_sq_diff_eq (r k : ℕ) (ij : ℕ × ℕ) :
    |1 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1)) *
      (1 / ((2 * ((k : ℝ) + 1)) ^ (2 * r) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.1 : ℝ) + 1) ^ 2) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.2 : ℝ) + 1) ^ 2)))| =
    |1 / ((2 * (ij.1 : ℝ) + 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.1 : ℝ) + 1) ^ 2))| *
      |1 / ((2 * (ij.2 : ℝ) + 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.2 : ℝ) + 1) ^ 2))| *
      (1 / (2 * ((k : ℝ) + 1)) ^ (2 * r)) := by
  rw [← abs_of_pos (by positivity : 0 < 1 / (2 * ((k : ℝ) + 1)) ^ (2 * r)), ← abs_mul, ← abs_mul]
  congr 1; simp only [one_div_mul_one_div]; congr 1; ring

private lemma summable_abs_odd_even_sq_sub_odd_sq_slice (k : ℕ) :
    Summable (fun i : ℕ ↦
      |1 / ((2 * (i : ℝ) + 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))|) :=
  summable_right_of_summable_abs
    (f := fun k i : ℕ ↦
      |1 / ((2 * (i : ℝ) + 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))|)
    ((summable_abs_one_div_odd_pow_mul_even_sq_sub_odd_sq le_rfl).congr fun _ ↦ by
      rw [pow_one, abs_abs]) k

private lemma summable_sq_tsum_abs_odd_even_sq_sub_odd_sq :
    Summable (fun k : ℕ ↦ (∑' i : ℕ,
      |1 / ((2 * (i : ℝ) + 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))|) ^ 2) := by
  have ha_outer := summable_tsum_snd_of_summable_abs
    (f := fun k i : ℕ ↦
      |1 / ((2 * (i : ℝ) + 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))|)
    ((summable_abs_one_div_odd_pow_mul_even_sq_sub_odd_sq le_rfl).congr fun _ ↦ by
      rw [pow_one, abs_abs])
  have hnn : ∀ k : ℕ, 0 ≤ ∑' i : ℕ,
      |1 / ((2 * (i : ℝ) + 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))| :=
    fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _
  exact ((Summable.mul_of_nonneg ha_outer ha_outer hnn hnn).comp_injective
    (i := fun k : ℕ ↦ (k, k)) fun _ _ h ↦ (Prod.mk.inj h).1).congr fun _ ↦ (sq _).symm

private lemma hasSum_abs_quad_even_odd_sq_diff_slice (r k : ℕ) :
    HasSum (fun ij : ℕ × ℕ ↦
      |1 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1)) *
        (1 / ((2 * ((k : ℝ) + 1)) ^ (2 * r) *
          ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.1 : ℝ) + 1) ^ 2) *
          ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.2 : ℝ) + 1) ^ 2)))|)
      ((∑' i : ℕ,
        |1 / ((2 * (i : ℝ) + 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))|) ^ 2 *
        (1 / (2 * ((k : ℝ) + 1)) ^ (2 * r))) := by
  have hk := summable_abs_odd_even_sq_sub_odd_sq_slice k
  have ha := hk.congr fun _ ↦ (abs_abs _).symm
  have hp := (hasSum_prod_of_summable_abs hk.hasSum hk.hasSum ha ha).mul_right
    (1 / (2 * ((k : ℝ) + 1)) ^ (2 * r))
  rw [← sq] at hp; exact hp.congr_fun fun ij ↦ abs_quad_even_odd_sq_diff_eq r k ij

private lemma summable_abs_quad_even_odd_sq_diff (r : ℕ) :
    Summable (fun z : Σ _ : ℕ × ℕ, ℕ ↦
      |1 / ((2 * (z.1.1 : ℝ) + 1) * (2 * (z.1.2 : ℝ) + 1)) *
        (1 / ((2 * ((z.2 : ℝ) + 1)) ^ (2 * r) *
          ((2 * ((z.2 : ℝ) + 1)) ^ 2 - (2 * (z.1.1 : ℝ) + 1) ^ 2) *
          ((2 * ((z.2 : ℝ) + 1)) ^ 2 - (2 * (z.1.2 : ℝ) + 1) ^ 2)))|) := by
  let e : (Σ _ : ℕ, ℕ × ℕ) ≃ (Σ _ : ℕ × ℕ, ℕ) :=
    ⟨fun ⟨k, ij⟩ ↦ ⟨ij, k⟩, fun ⟨ij, k⟩ ↦ ⟨k, ij⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hswap : Summable (fun w : Σ _ : ℕ, ℕ × ℕ ↦
      |1 / ((2 * (w.2.1 : ℝ) + 1) * (2 * (w.2.2 : ℝ) + 1)) *
        (1 / ((2 * ((w.1 : ℝ) + 1)) ^ (2 * r) *
          ((2 * ((w.1 : ℝ) + 1)) ^ 2 - (2 * (w.2.1 : ℝ) + 1) ^ 2) *
          ((2 * ((w.1 : ℝ) + 1)) ^ 2 - (2 * (w.2.2 : ℝ) + 1) ^ 2)))|) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ abs_nonneg _)).mpr
      ⟨fun k ↦ (hasSum_abs_quad_even_odd_sq_diff_slice r k).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      summable_sq_tsum_abs_odd_even_sq_sub_odd_sq
    dsimp only
    rw [(hasSum_abs_quad_even_odd_sq_diff_slice r k).tsum_eq]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (div_le_one_of_le₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity))
  exact e.summable_iff.mp hswap

private lemma hasSum_quad_even_odd_sq_diff_col {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    HasSum (fun ij : ℕ × ℕ ↦
      1 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1)) *
        (1 / ((2 * ((k : ℝ) + 1)) ^ (2 * (m - 2)) *
          ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.1 : ℝ) + 1) ^ 2) *
          ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.2 : ℝ) + 1) ^ 2))))
      (oddHarmonic (k + 1) 1 ^ 2 / (2 * ((k : ℝ) + 1)) ^ (2 * m)) := by
  have hi := hasSum_one_div_two_mul_add_one_mul_even_sq_sub_odd_sq k
  have hin_abs := summable_abs_odd_even_sq_sub_odd_sq_slice k
  have hprod := (hasSum_prod_of_summable_abs hi hi hin_abs hin_abs).mul_left
    (1 / (2 * ((k : ℝ) + 1)) ^ (2 * (m - 2)))
  have hval : 1 / (2 * ((k : ℝ) + 1)) ^ (2 * (m - 2)) *
      (oddHarmonic (k + 1) 1 / (2 * ((k : ℝ) + 1)) ^ 2 *
        (oddHarmonic (k + 1) 1 / (2 * ((k : ℝ) + 1)) ^ 2)) =
      oddHarmonic (k + 1) 1 ^ 2 / (2 * ((k : ℝ) + 1)) ^ (2 * m) := by
    rw [div_mul_div_comm, ← sq, one_div_mul_eq_div, div_div, mul_comm, ← pow_add, ← pow_add,
      show 2 * (m - 2) + 2 + 2 = 2 * m by omega]
  rw [hval] at hprod
  refine hprod.congr_fun fun ij ↦ ?_
  simp only [one_div_mul_one_div]; congr 1; ring

private lemma tsum_quad_even_odd_sq_diff_eq_rhs {m : ℕ} (hm : 2 ≤ m) :
    (∑' ij : ℕ × ℕ, ∑' k : ℕ,
      1 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1)) *
        (1 / ((2 * ((k : ℝ) + 1)) ^ (2 * (m - 2)) *
          ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.1 : ℝ) + 1) ^ 2) *
          ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.2 : ℝ) + 1) ^ 2)))) =
      1 / (2 : ℝ) ^ (2 * m) * quadraticOddEulerSum 1 (2 * m) := by
  rw [tsum_comm_of_summable_abs
    (f := fun (ij : ℕ × ℕ) (k : ℕ) ↦
      1 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1)) *
        (1 / ((2 * ((k : ℝ) + 1)) ^ (2 * (m - 2)) *
          ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.1 : ℝ) + 1) ^ 2) *
          ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.2 : ℝ) + 1) ^ 2))))
    (summable_abs_quad_even_odd_sq_diff (m - 2))]
  simp_rw [fun k ↦ (hasSum_quad_even_odd_sq_diff_col hm k).tsum_eq]
  rw [quadraticOddEulerSum_def, Nat.cast_one, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [mul_pow]; ring

end ThreeVariableSquareDifferenceFubini

section QuadraticOddEulerSumEvaluation

open Finset

private lemma hasSum_quad_diag_term {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun ij : ℕ × ℕ ↦
      if ij.1 = ij.2 then
        3 / 8 * (riemannZeta 2).re / (2 * (ij.1 : ℝ) + 1) ^ (2 * (m - 2) + 4)
      else 0)
      (3 / 8 * (riemannZeta 2).re * oddZeta (2 * m)) := by
  have hsingle := (hasSum_one_div_two_mul_add_one_pow_oddZeta (n := 2 * m) (by omega)).mul_left
    (3 / 8 * (riemannZeta 2).re)
  have hinj : Function.Injective (fun i : ℕ ↦ (i, i)) := fun _ _ h ↦ (Prod.mk.inj h).1
  refine (hinj.hasSum_iff ?_).mp (hsingle.congr_fun fun i ↦ ?_)
  · rintro ⟨i, j⟩ hij
    exact ite_eq_right_iff.mpr fun (h : i = j) ↦ (hij ⟨i, by rw [h]⟩).elim
  · simp only [Function.comp_apply, ↓reduceIte]
    rw [show 2 * (m - 2) + 4 = 2 * m by omega, mul_one_div]

private lemma hasSum_quad_mid_term {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun ij : ℕ × ℕ ↦ 1 / 2 * ∑ q ∈ Icc 1 (m - 2 + 1),
      1 / ((2 * (ij.1 : ℝ) + 1) ^ (2 * q + 1) *
        (2 * (ij.2 : ℝ) + 1) ^ (2 * (m - 2 + 2 - q) + 1)))
      (1 / 2 * ∑ q ∈ Icc 1 (m - 1), oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * q)) := by
  have hs := (hasSum_sum (s := Icc 1 (m - 2 + 1)) fun q hq ↦
    hasSum_prod_oddZeta (a := 2 * q + 1) (b := 2 * (m - 2 + 2 - q) + 1)
      (by rw [mem_Icc] at hq; omega) (by rw [mem_Icc] at hq; omega)).mul_left (1 / 2)
  have hsum_eq : (∑ q ∈ Icc 1 (m - 2 + 1),
      oddZeta (2 * q + 1) * oddZeta (2 * (m - 2 + 2 - q) + 1)) =
      ∑ q ∈ Icc 1 (m - 1), oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * q) := by
    rw [show m - 2 + 1 = m - 1 by omega]
    exact sum_congr rfl fun q hq ↦ by rw [mem_Icc] at hq; congr 2; omega
  rwa [hsum_eq] at hs

private lemma hasSum_quad_last_term {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun ij : ℕ × ℕ ↦ ∑ p ∈ Icc 1 (m - 2),
      (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
        ∑ q ∈ Icc 1 (m - 2 + 1 - p),
          1 / ((2 * (ij.1 : ℝ) + 1) ^ (2 * q + 1) *
            (2 * (ij.2 : ℝ) + 1) ^ (2 * (m - 2 + 2 - p - q) + 1)))
      (∑ p ∈ Icc 1 (m - 2),
        (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
          ∑ q ∈ Icc 1 (m - 1 - p),
            oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * p - 2 * q)) := by
  have hs := hasSum_sum (s := Icc 1 (m - 2)) fun p hp ↦
    (hasSum_sum (s := Icc 1 (m - 2 + 1 - p)) fun q hq ↦
      hasSum_prod_oddZeta (a := 2 * q + 1) (b := 2 * (m - 2 + 2 - p - q) + 1)
        (by rw [mem_Icc] at hq; omega)
        (by rw [mem_Icc] at hp hq; omega)).mul_left
      ((riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p))
  have hsum_eq : (∑ p ∈ Icc 1 (m - 2),
      (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
        ∑ q ∈ Icc 1 (m - 2 + 1 - p),
          oddZeta (2 * q + 1) * oddZeta (2 * (m - 2 + 2 - p - q) + 1)) =
      ∑ p ∈ Icc 1 (m - 2),
        (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
          ∑ q ∈ Icc 1 (m - 1 - p),
            oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * p - 2 * q) := by
    refine sum_congr rfl fun p hp ↦ ?_
    rw [mem_Icc] at hp; rw [show m - 2 + 1 - p = m - 1 - p by omega]
    congr 1; exact sum_congr rfl fun q hq ↦ by rw [mem_Icc] at hq; congr 2; omega
  rwa [hsum_eq] at hs

private lemma hasSum_quad_even_odd_sq_diff_lhs {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun ij : ℕ × ℕ ↦ ∑' k : ℕ,
      1 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1)) *
        (1 / ((2 * ((k : ℝ) + 1)) ^ (2 * (m - 2)) *
          ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.1 : ℝ) + 1) ^ 2) *
          ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (ij.2 : ℝ) + 1) ^ 2))))
      (3 / 8 * (riemannZeta 2).re * oddZeta (2 * m) -
        1 / 2 * (∑ q ∈ Icc 1 (m - 1), oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * q)) +
        ∑ p ∈ Icc 1 (m - 2),
          (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
            ∑ q ∈ Icc 1 (m - 1 - p),
              oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * p - 2 * q)) := by
  refine (((hasSum_quad_diag_term hm).sub (hasSum_quad_mid_term hm)).add
    (hasSum_quad_last_term hm)).congr_fun fun ij ↦ ?_
  rw [tsum_mul_left, tsum_inner_even_quad (m - 2) ij.1 ij.2]
  have hd : 1 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1)) *
      (if ij.1 = ij.2 then
        3 / 8 * (riemannZeta 2).re / (2 * (ij.1 : ℝ) + 1) ^ (2 * (m - 2) + 2)
      else 0) =
      if ij.1 = ij.2 then
        3 / 8 * (riemannZeta 2).re / (2 * (ij.1 : ℝ) + 1) ^ (2 * (m - 2) + 4)
      else 0 := by
    by_cases h : ij.1 = ij.2
    · rw [← h]; simp only [↓reduceIte]
      rw [← sq, one_div_mul_eq_div, div_div, ← pow_add,
        show (2 * (m - 2) + 2) + 2 = 2 * (m - 2) + 4 by omega]
    · simp [h]
  have hm_part : 1 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1)) *
      (1 / 2 * ∑ q ∈ Icc 1 (m - 2 + 1),
        1 / ((2 * (ij.1 : ℝ) + 1) ^ (2 * q) * (2 * (ij.2 : ℝ) + 1) ^ (2 * (m - 2 + 2 - q)))) =
      1 / 2 * ∑ q ∈ Icc 1 (m - 2 + 1),
        1 / ((2 * (ij.1 : ℝ) + 1) ^ (2 * q + 1) *
          (2 * (ij.2 : ℝ) + 1) ^ (2 * (m - 2 + 2 - q) + 1)) := by
    rw [← mul_assoc, mul_comm _ (1 / 2), mul_assoc, mul_sum]
    congr 1; refine sum_congr rfl fun q _ ↦ ?_
    rw [one_div_mul_one_div, pow_succ, pow_succ]; congr 1; ring
  have hl_part : 1 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1)) *
      (∑ p ∈ Icc 1 (m - 2), (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
        ∑ q ∈ Icc 1 (m - 2 + 1 - p),
          1 / ((2 * (ij.1 : ℝ) + 1) ^ (2 * q) *
            (2 * (ij.2 : ℝ) + 1) ^ (2 * (m - 2 + 2 - p - q)))) =
      ∑ p ∈ Icc 1 (m - 2), (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
        ∑ q ∈ Icc 1 (m - 2 + 1 - p),
          1 / ((2 * (ij.1 : ℝ) + 1) ^ (2 * q + 1) *
            (2 * (ij.2 : ℝ) + 1) ^ (2 * (m - 2 + 2 - p - q) + 1)) := by
    rw [mul_sum]; refine sum_congr rfl fun p _ ↦ ?_
    rw [← mul_assoc, mul_comm (1 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1))),
      mul_assoc, mul_sum]
    congr 1; refine sum_congr rfl fun q _ ↦ ?_
    rw [one_div_mul_one_div, pow_succ, pow_succ]; congr 1; ring
  rw [mul_add, mul_sub, hd, hm_part, hl_part]

/-- Closed-form evaluation of $Q^{\mathrm{odd}}_{1,2m}$ for every natural number $m \ge 2$ in terms
of $\mathrm{Re}\,\zeta(2p)$ and `oddZeta`. -/
theorem quadraticOddEulerSum_one_two_mul {m : ℕ} (hm : 2 ≤ m) :
    quadraticOddEulerSum 1 (2 * m) =
      (2 : ℝ) ^ (2 * m - 3) * 3 * (riemannZeta 2).re * oddZeta (2 * m) -
        (2 : ℝ) ^ (2 * m - 1) *
          (∑ q ∈ Icc 1 (m - 1), oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * q)) +
        ∑ p ∈ Icc 1 (m - 2),
          (2 : ℝ) ^ (2 * m - 2 * p) * (riemannZeta (((2 * p : ℕ) : ℂ))).re *
            ∑ q ∈ Icc 1 (m - 1 - p),
              oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * p - 2 * q) := by
  have heq := tsum_quad_even_odd_sq_diff_eq_rhs hm
  rw [(hasSum_quad_even_odd_sq_diff_lhs hm).tsum_eq] at heq
  have h2m_ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have hmul := congrArg ((2 : ℝ) ^ (2 * m) * ·) heq.symm
  have hlhs_simp : (2 : ℝ) ^ (2 * m) *
      (1 / (2 : ℝ) ^ (2 * m) * quadraticOddEulerSum 1 (2 * m)) =
      quadraticOddEulerSum 1 (2 * m) := by field_simp [h2m_ne]
  rw [hlhs_simp] at hmul; rw [hmul]
  have hp1 : (2 : ℝ) ^ (2 * m) * (3 / 8 * (riemannZeta 2).re * oddZeta (2 * m)) =
      (2 : ℝ) ^ (2 * m - 3) * 3 * (riemannZeta 2).re * oddZeta (2 * m) := by
    have hpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - 3) * (2 : ℝ) ^ 3 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  have hp2 : (2 : ℝ) ^ (2 * m) *
      (1 / 2 * ∑ q ∈ Icc 1 (m - 1), oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * q)) =
      (2 : ℝ) ^ (2 * m - 1) *
        ∑ q ∈ Icc 1 (m - 1), oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * q) := by
    have hpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow]; ring
  have hp3 : (2 : ℝ) ^ (2 * m) *
      (∑ p ∈ Icc 1 (m - 2),
        (riemannZeta (((2 * p : ℕ) : ℂ))).re / (2 : ℝ) ^ (2 * p) *
          ∑ q ∈ Icc 1 (m - 1 - p),
            oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * p - 2 * q)) =
      ∑ p ∈ Icc 1 (m - 2),
        (2 : ℝ) ^ (2 * m - 2 * p) * (riemannZeta (((2 * p : ℕ) : ℂ))).re *
          ∑ q ∈ Icc 1 (m - 1 - p),
            oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * p - 2 * q) := by
    rw [mul_sum]; refine sum_congr rfl fun p hp ↦ ?_
    rw [mem_Icc] at hp
    have h2p_ne : (2 : ℝ) ^ (2 * p) ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - 2 * p) * (2 : ℝ) ^ (2 * p) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp [h2p_ne]
  rw [← hp1, ← hp2, ← hp3]; ring

/-- Closed-form evaluation of $\sum_{k=0}^\infty \frac{h_{k+1,1}^2}{(k + 1)^{2m}}$ for all $m \ge 2$
in terms of $\mathrm{Re}\,\zeta(2p)$ and `oddZeta`. -/
theorem tsum_oddHarmonic_one_sq_div_pow_two_mul {m : ℕ} (hm : 2 ≤ m) :
    (∑' k : ℕ, oddHarmonic (k + 1) 1 ^ 2 / ((k : ℝ) + 1) ^ (2 * m)) =
      (2 : ℝ) ^ (2 * m - 3) * 3 * (riemannZeta 2).re * oddZeta (2 * m) -
        (2 : ℝ) ^ (2 * m - 1) *
          (∑ q ∈ Icc 1 (m - 1), oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * q)) +
        ∑ p ∈ Icc 1 (m - 2),
          (2 : ℝ) ^ (2 * m - 2 * p) * (riemannZeta (((2 * p : ℕ) : ℂ))).re *
            ∑ q ∈ Icc 1 (m - 1 - p),
              oddZeta (2 * q + 1) * oddZeta (2 * m + 1 - 2 * p - 2 * q) := by
  simpa only [quadraticOddEulerSum_def, Nat.cast_one] using
    quadraticOddEulerSum_one_two_mul hm

/-- Closed-form evaluation of $Q^{\mathrm{odd}}_{1,4}$ (weight $6$):
$Q^{\mathrm{odd}}_{1,4} = \frac{315}{32}\,\mathrm{Re}\,\zeta(6) -
\frac{49}{8}\,(\mathrm{Re}\,\zeta(3))^2$. -/
theorem quadraticOddEulerSum_one_four :
    quadraticOddEulerSum 1 4 =
      315 / 32 * (riemannZeta 6).re - 49 / 8 * (riemannZeta 3).re ^ 2 := by
  have h := quadraticOddEulerSum_one_two_mul (m := 2) le_rfl
  rw [show Icc (1 : ℕ) (2 - 1) = {1} by decide, show Icc (1 : ℕ) (2 - 2) = ∅ by decide,
    sum_singleton, sum_empty] at h
  norm_num at h
  rw [h, oddZeta_four, oddZeta_def 3]
  have h24 : 6 * (riemannZeta 2).re * (15 / 16 * (riemannZeta 4).re) =
      45 / 8 * ((riemannZeta 2).re * (riemannZeta 4).re) := by ring
  rw [h24, riemannZeta_two_re_mul_four_re]
  norm_num [Nat.cast_ofNat]; ring

/-- Closed-form evaluation of $\sum_{k=0}^\infty \frac{h_{k+1,1}^2}{(k + 1)^4}$:
$\sum_{k=0}^\infty \frac{h_{k+1,1}^2}{(k + 1)^4} =
\frac{315}{32}\,\mathrm{Re}\,\zeta(6) - \frac{49}{8}\,(\mathrm{Re}\,\zeta(3))^2$. -/
theorem tsum_oddHarmonic_one_sq_div_pow_four :
    (∑' k : ℕ, oddHarmonic (k + 1) 1 ^ 2 / ((k : ℝ) + 1) ^ 4) =
      315 / 32 * (riemannZeta 6).re - 49 / 8 * (riemannZeta 3).re ^ 2 := by
  simpa only [quadraticOddEulerSum_def, Nat.cast_one] using quadraticOddEulerSum_one_four

/-- Closed-form evaluation of $Q^{\mathrm{odd}}_{1,6}$ (weight $8$):
$Q^{\mathrm{odd}}_{1,6} = \frac{315}{8}\,\mathrm{Re}\,\zeta(8) -
\frac{217}{4}\,\mathrm{Re}\,\zeta(3)\,\mathrm{Re}\,\zeta(5) +
\frac{49}{4}\,\mathrm{Re}\,\zeta(2)\,(\mathrm{Re}\,\zeta(3))^2$. -/
theorem quadraticOddEulerSum_one_six :
    quadraticOddEulerSum 1 6 =
      315 / 8 * (riemannZeta 8).re -
        217 / 4 * (riemannZeta 3).re * (riemannZeta 5).re +
        49 / 4 * (riemannZeta 2).re * (riemannZeta 3).re ^ 2 := by
  have h := quadraticOddEulerSum_one_two_mul (m := 3) (by omega)
  rw [show Icc (1 : ℕ) (3 - 1) = {1, 2} by decide, show Icc (1 : ℕ) (3 - 2) = {1} by decide,
    sum_pair (by decide), sum_singleton, show Icc (1 : ℕ) (3 - 1 - 1) = {1} by decide,
    sum_singleton] at h
  norm_num at h
  rw [h, oddZeta_six, oddZeta_def 5, oddZeta_def 3]
  have h26 : 24 * (riemannZeta 2).re * (63 / 64 * (riemannZeta 6).re) =
      189 / 8 * ((riemannZeta 2).re * (riemannZeta 6).re) := by ring
  rw [h26, riemannZeta_two_re_mul_six_re]
  norm_num [Nat.cast_ofNat]; ring

/-- Closed-form evaluation of $\sum_{k=0}^\infty \frac{h_{k+1,1}^2}{(k + 1)^6}$:
$\sum_{k=0}^\infty \frac{h_{k+1,1}^2}{(k + 1)^6} =
\frac{315}{8}\,\mathrm{Re}\,\zeta(8) -
\frac{217}{4}\,\mathrm{Re}\,\zeta(3)\,\mathrm{Re}\,\zeta(5) +
\frac{49}{4}\,\mathrm{Re}\,\zeta(2)\,(\mathrm{Re}\,\zeta(3))^2$. -/
theorem tsum_oddHarmonic_one_sq_div_pow_six :
    (∑' k : ℕ, oddHarmonic (k + 1) 1 ^ 2 / ((k : ℝ) + 1) ^ 6) =
      315 / 8 * (riemannZeta 8).re -
        217 / 4 * (riemannZeta 3).re * (riemannZeta 5).re +
        49 / 4 * (riemannZeta 2).re * (riemannZeta 3).re ^ 2 := by
  simpa only [quadraticOddEulerSum_def, Nat.cast_one] using quadraticOddEulerSum_one_six

end QuadraticOddEulerSumEvaluation

end Harmonic
