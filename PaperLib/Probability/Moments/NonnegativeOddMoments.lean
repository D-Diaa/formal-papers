module

public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Moment Lower Bounds for `1 + X` under Nonnegative Odd Moments

This module establishes the high-order moment lower bound
$$
  \|1 + X\|_p = \bigl(\mathbb{E}[|1 + X|^p]\bigr)^{1/p} \ge 1 + \varepsilon
$$
for real-valued random variables $X$ whose odd moments up to order $p$ are nonnegative
($\mathbb{E}[X^j] \ge 0$ for all odd $j \le p$) and whose $k$-th moment satisfies
$\|X\|_k = (\mathbb{E}[|X|^k])^{1/k} \ge 2\varepsilon$ for some positive even integer $k$,
whenever $\varepsilon \in (0, 1/4]$ and $p \ge k / \varepsilon$:

1. **`MemLp` integrability and $L^p$ moment monotonicity**: on a probability space
   $(\Omega, \mathcal{F}, \mu)$, `MemLp X p μ` implies integrability of $|X|^j$ and $(1 + X)^p$ for
   every $j \le p$ (`integrable_abs_pow_of_memLp_of_le`,
   `integrable_one_add_pow_of_forall_integrable`), and Hölder's inequality yields
   $\mathbb{E}[|X|^k] \le (\mathbb{E}[|X|^j])^{k/j}$ for $1 \le k \le j$
   (`integral_abs_pow_le_rpow_of_le`), so $(2\varepsilon)^j \le \mathbb{E}[X^j]$ for every even
   $j \ge k$ (`even_pow_le_integral_of_rpow_ge`).
2. **Main moment lower bound for `1 + X`**: expanding $(1 + X)^p \le |1 + X|^p$ via the binomial
   theorem, dropping nonnegative odd and low-order even moments, and bounding the missing even
   binomial tail $\sum_{0 < j < k\text{ even}} \binom{p}{j}(2\varepsilon)^j \le \frac{4}{5}
   \binom{p}{k}(2\varepsilon)^k$ yields
   $$
     \mathbb{E}\bigl[|1 + X|^p\bigr]
     \ge \frac{5}{18}\bigl((1 + 2\varepsilon)^p + (1 - 2\varepsilon)^p\bigr)
     \ge (1 + \varepsilon)^p
   $$
   (`integral_abs_one_add_pow_ge_of_integrable`,
   `integral_abs_one_add_pow_ge_of_nonnegOddMoments`,
   `rpow_integral_abs_one_add_pow_ge_of_nonnegOddMoments`), together with division-free
   $k \le p\varepsilon$ variants (`integral_abs_one_add_pow_ge_of_mul_le`,
   `rpow_integral_abs_one_add_pow_ge_of_mul_le`) and the $\varepsilon = 0$ boundary case
   (`one_le_integral_abs_one_add_pow_of_integral_nonneg`,
   `one_le_rpow_integral_abs_one_add_pow_of_integral_nonneg`).
3. **Discrete finite-average specializations**: uniform-average versions on any nonempty `Fintype`
   (`fintype_avg_one_add_pow_ge_of_nonnegOddMoments`,
   `fintype_avg_abs_one_add_pow_ge_of_nonnegOddMoments`) and nonempty `Finset`
   (`finset_avg_abs_one_add_pow_ge_of_nonnegOddMoments`).

## Main declarations

- `ProbabilityTheory.integrable_abs_pow_of_memLp_of_le`,
  `ProbabilityTheory.integrable_one_add_pow_of_forall_integrable`: $L^p$ power and binomial
  integrability guards.
- `ProbabilityTheory.integral_abs_pow_le_rpow_of_le`,
  `ProbabilityTheory.even_pow_le_integral_of_rpow_ge`: probability-space $L^p$ moment monotonicity
  and even-moment propagation.
- `ProbabilityTheory.integral_one_add_pow_ge_of_integrable`,
  `ProbabilityTheory.integral_abs_one_add_pow_ge_of_integrable`,
  `ProbabilityTheory.integral_one_add_pow_ge_of_nonnegOddMoments`,
  `ProbabilityTheory.integral_abs_one_add_pow_ge_of_nonnegOddMoments`,
  `ProbabilityTheory.rpow_integral_abs_one_add_pow_ge_of_nonnegOddMoments`,
  `ProbabilityTheory.integral_abs_one_add_pow_ge_of_mul_le`,
  `ProbabilityTheory.rpow_integral_abs_one_add_pow_ge_of_mul_le`,
  `ProbabilityTheory.one_le_integral_abs_one_add_pow_of_integral_nonneg`,
  `ProbabilityTheory.one_le_rpow_integral_abs_one_add_pow_of_integral_nonneg`: main lower bounds
  on $\mathbb{E}[(1 + X)^p]$, $\mathbb{E}[|1 + X|^p]$, and $\|1 + X\|_p$.
- `ProbabilityTheory.fintype_avg_one_add_pow_ge_of_nonnegOddMoments`,
  `ProbabilityTheory.fintype_avg_abs_one_add_pow_ge_of_nonnegOddMoments`,
  `ProbabilityTheory.finset_avg_abs_one_add_pow_ge_of_nonnegOddMoments`: discrete finite-sum
  specializations.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Integrability Guards and Probability-Space Moment Monotonicity -/

section MomentMonotonicity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma pow_le_abs_pow (t : ℝ) (p : ℕ) : t ^ p ≤ |t| ^ p :=
  (le_abs_self (t ^ p)).trans_eq (abs_pow t p)

private lemma integrable_pow_of_memLp_aux [IsFiniteMeasure μ] {X : Ω → ℝ} {p j : ℕ}
    (hj : j ≤ p) (hX : MemLp X p μ) : Integrable (fun ω ↦ X ω ^ j) μ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp
  · have hXj : MemLp X j μ := hX.mono_exponent (by exact_mod_cast hj)
    have hnorm : Integrable (fun ω ↦ ‖X ω‖ ^ j) μ := hXj.integrable_norm_pow hj_pos.ne'
    have hmeas : AEStronglyMeasurable (fun ω ↦ X ω ^ j) μ :=
      (continuous_pow j).comp_aestronglyMeasurable hX.aestronglyMeasurable
    exact hnorm.mono' hmeas (Eventually.of_forall fun ω ↦ by simp [norm_pow])

/-- On a finite measure space, `MemLp X p μ` implies integrability of `ω ↦ |X ω| ^ j` for every
natural exponent `j ≤ p`. -/
theorem integrable_abs_pow_of_memLp_of_le [IsFiniteMeasure μ] {X : Ω → ℝ} {p j : ℕ}
    (hj : j ≤ p) (hX : MemLp X p μ) : Integrable (fun ω ↦ |X ω| ^ j) μ := by
  simpa only [← Real.norm_eq_abs, norm_pow] using
    (integrable_pow_of_memLp_aux hj hX).norm

/-- On any measure space, if every monomial `ω ↦ X ω ^ j` (`j ≤ p`) is integrable, then
`ω ↦ (1 + X ω) ^ p` is integrable. -/
theorem integrable_one_add_pow_of_forall_integrable {X : Ω → ℝ} {p : ℕ}
    (hX : ∀ j ≤ p, Integrable (fun ω ↦ X ω ^ j) μ) :
    Integrable (fun ω ↦ (1 + X ω) ^ p) μ := by
  have heq : (fun ω ↦ (1 + X ω) ^ p) =
      fun ω ↦ ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * X ω ^ j := by
    ext ω
    rw [add_comm 1 (X ω), add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [heq]
  refine integrable_finsetSum _ fun j hj ↦ ?_
  exact (hX j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _

/-- **Probability-Space $L^p$ Moment Monotonicity**: on a probability space, for natural exponents
`1 ≤ k ≤ j`, if `|X| ^ k` and `|X| ^ j` are integrable, then
`∫ ω, |X ω| ^ k ∂μ ≤ (∫ ω, |X ω| ^ j ∂μ) ^ ((k : ℝ) / (j : ℝ))`. -/
theorem integral_abs_pow_le_rpow_of_le [IsProbabilityMeasure μ] {X : Ω → ℝ} {k j : ℕ}
    (hk : 1 ≤ k) (hkj : k ≤ j)
    (hInt_k : Integrable (fun ω ↦ |X ω| ^ k) μ)
    (hInt_j : Integrable (fun ω ↦ |X ω| ^ j) μ) :
    ∫ ω, |X ω| ^ k ∂μ ≤ (∫ ω, |X ω| ^ j ∂μ) ^ ((k : ℝ) / (j : ℝ)) := by
  have hj_pos : 0 < j := lt_of_lt_of_le hk hkj
  have hk_ne : k ≠ 0 := by omega
  have hj_ne : j ≠ 0 := hj_pos.ne'
  set Mk : ℝ := ∫ ω, |X ω| ^ k ∂μ
  set Mj : ℝ := ∫ ω, |X ω| ^ j ∂μ
  have hMj_nn : 0 ≤ Mj := integral_nonneg fun ω ↦ by positivity
  rcases eq_or_lt_of_le hMj_nn with hMj0 | hMj_pos
  · have hae_j : (fun ω ↦ |X ω| ^ j) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ by positivity) hInt_j).mp hMj0.symm
    have hae_k : (fun ω ↦ |X ω| ^ k) =ᵐ[μ] 0 := by
      filter_upwards [hae_j] with ω hω
      simp only [Pi.zero_apply, pow_eq_zero_iff hj_ne, abs_eq_zero] at hω ⊢
      simp [hω, hk_ne]
    have hMk0 : Mk = 0 := by
      rw [show Mk = ∫ ω, |X ω| ^ k ∂μ from rfl, integral_congr_ae hae_k]
      simp
    rw [hMk0]
    positivity
  · set w₁ : ℝ := (k : ℝ) / (j : ℝ)
    set w₂ : ℝ := 1 - w₁
    have hw₁_nn : 0 ≤ w₁ := by positivity
    have hw₁_le : w₁ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hkj)
    have hw₂_nn : 0 ≤ w₂ := sub_nonneg.mpr hw₁_le
    have hw_sum : w₁ + w₂ = 1 := add_sub_cancel w₁ 1
    have hpow_M : 0 < Mj ^ w₁ := Real.rpow_pos_of_pos hMj_pos w₁
    have hpt : ∀ ω : Ω,
        (|X ω| ^ k) / Mj ^ w₁ ≤ w₁ * ((|X ω| ^ j) / Mj) + w₂ := by
      intro ω
      have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := |X ω| ^ j / Mj) (p₂ := 1)
        hw₁_nn hw₂_nn (div_nonneg (by positivity) hMj_nn) zero_le_one hw_sum
      have hrhs : w₁ * (|X ω| ^ j / Mj) + w₂ * 1 = w₁ * ((|X ω| ^ j) / Mj) + w₂ := by ring
      have hlhs : (|X ω| ^ j / Mj) ^ w₁ * (1 : ℝ) ^ w₂ = (|X ω| ^ k) / Mj ^ w₁ := by
        rw [Real.one_rpow, mul_one, Real.div_rpow (by positivity) hMj_nn,
          ← Real.rpow_natCast (|X ω|) j, ← Real.rpow_mul (abs_nonneg (X ω))]
        have hexp : (j : ℝ) * w₁ = (k : ℝ) := by
          dsimp [w₁]
          exact mul_div_cancel₀ (k : ℝ) (Nat.cast_ne_zero.mpr hj_ne)
        rw [hexp, Real.rpow_natCast]
      linarith
    have hInt_lhs : Integrable (fun ω ↦ (|X ω| ^ k) / Mj ^ w₁) μ := by
      simpa only [div_eq_mul_inv] using hInt_k.mul_const (Mj ^ w₁)⁻¹
    have hInt_rhs : Integrable (fun ω ↦ w₁ * ((|X ω| ^ j) / Mj) + w₂) μ := by
      have h1 : Integrable (fun ω ↦ w₁ * ((|X ω| ^ j) / Mj)) μ := by
        simpa only [div_eq_mul_inv] using (hInt_j.mul_const Mj⁻¹).const_mul w₁
      exact h1.add (integrable_const w₂)
    have hint_le := integral_mono hInt_lhs hInt_rhs hpt
    have hlhs_int : ∫ ω, (|X ω| ^ k) / Mj ^ w₁ ∂μ = Mk / Mj ^ w₁ := by
      simpa only [div_eq_mul_inv] using integral_mul_const (Mj ^ w₁)⁻¹ (fun ω ↦ |X ω| ^ k)
    have hrhs_int : ∫ ω, (w₁ * ((|X ω| ^ j) / Mj) + w₂) ∂μ = 1 := by
      rw [integral_add (by simpa only [div_eq_mul_inv] using (hInt_j.mul_const Mj⁻¹).const_mul w₁)
        (integrable_const w₂), integral_const_mul]
      have hdiv : ∫ ω, (|X ω| ^ j) / Mj ∂μ = Mj / Mj := by
        simpa only [div_eq_mul_inv] using integral_mul_const Mj⁻¹ (fun ω ↦ |X ω| ^ j)
      rw [hdiv, div_self hMj_pos.ne', mul_one, integral_const, probReal_univ, one_smul]
      exact hw_sum
    rw [hlhs_int, hrhs_int] at hint_le
    exact (div_le_one hpow_M).mp hint_le

/-- **Even-Moment Propagation**: on a probability space, if `0 ≤ ε`, `0 < k ≤ j`, `Even j`, and
`2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹)`, then `(2 * ε) ^ j ≤ ∫ ω, X ω ^ j ∂μ`. -/
theorem even_pow_le_integral_of_rpow_ge [IsProbabilityMeasure μ] {X : Ω → ℝ} {ε : ℝ} {k j : ℕ}
    (hε : 0 ≤ ε) (hk0 : 0 < k) (hkj : k ≤ j) (hj : Even j)
    (hInt_k : Integrable (fun ω ↦ |X ω| ^ k) μ)
    (hInt_j : Integrable (fun ω ↦ X ω ^ j) μ)
    (hXk : 2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹)) :
    (2 * ε) ^ j ≤ ∫ ω, X ω ^ j ∂μ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hMk_nn : 0 ≤ ∫ ω, |X ω| ^ k ∂μ := integral_nonneg fun ω ↦ by positivity
  have h2ε_k : (2 * ε) ^ k ≤ ∫ ω, |X ω| ^ k ∂μ := by
    have hpow := Real.rpow_le_rpow (by positivity) hXk hk_pos.le
    rw [Real.rpow_natCast, ← Real.rpow_mul hMk_nn, inv_mul_cancel₀ hk_pos.ne',
      Real.rpow_one] at hpow
    exact hpow
  have habs_j : (fun ω ↦ |X ω| ^ j) = (fun ω ↦ X ω ^ j) := by
    ext ω
    exact hj.pow_abs (X ω)
  have hInt_abs_j : Integrable (fun ω ↦ |X ω| ^ j) μ := by
    rw [habs_j]
    exact hInt_j
  have hmono := integral_abs_pow_le_rpow_of_le hk0 hkj hInt_k hInt_abs_j
  have hMj_nn : 0 ≤ ∫ ω, |X ω| ^ j ∂μ := integral_nonneg fun ω ↦ by positivity
  have htrans : (2 * ε) ^ k ≤ (∫ ω, |X ω| ^ j ∂μ) ^ ((k : ℝ) / (j : ℝ)) :=
    h2ε_k.trans hmono
  have hpow2 := Real.rpow_le_rpow (by positivity) htrans (by positivity : 0 ≤ (j : ℝ) / (k : ℝ))
  rw [← Real.rpow_natCast (2 * ε) k, ← Real.rpow_mul (by positivity : 0 ≤ 2 * ε),
    ← Real.rpow_mul hMj_nn] at hpow2
  have hexp1 : (k : ℝ) * ((j : ℝ) / (k : ℝ)) = (j : ℝ) :=
    mul_div_cancel₀ (j : ℝ) hk_pos.ne'
  have hexp2 : ((k : ℝ) / (j : ℝ)) * ((j : ℝ) / (k : ℝ)) = 1 := by
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (lt_of_lt_of_le hk0 hkj)
    field_simp [hk_pos.ne', hj_pos.ne']
  rw [hexp1, Real.rpow_natCast, hexp2, Real.rpow_one, habs_j] at hpow2
  exact hpow2

end MomentMonotonicity

/-! ### Main Moment Lower Bounds for `1 + X` -/

section MainLowerBounds

private lemma nat_choose_two_step (p j : ℕ) :
    (j + 1) * (j + 2) * p.choose (j + 2) = (p - (j + 1)) * (p - j) * p.choose j := by
  have h1 : (j + 1) * p.choose (j + 1) = (p - j) * p.choose j := by
    rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
  have h2 : (j + 2) * p.choose (j + 2) = (p - (j + 1)) * p.choose (j + 1) := by
    rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
  calc (j + 1) * (j + 2) * p.choose (j + 2)
      = (j + 1) * ((j + 2) * p.choose (j + 2)) := by ring
    _ = (j + 1) * ((p - (j + 1)) * p.choose (j + 1)) := by rw [h2]
    _ = (p - (j + 1)) * ((j + 1) * p.choose (j + 1)) := by ring
    _ = (p - (j + 1)) * ((p - j) * p.choose j) := by rw [h1]
    _ = (p - (j + 1)) * (p - j) * p.choose j := by ring

private lemma even_choose_term_ratio {ε : ℝ} {k p j : ℕ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hp : (k : ℝ) ≤ (p : ℝ) * ε) (hjk : j + 2 ≤ k) :
    (9 / 4 : ℝ) * ((p.choose j : ℝ) * (2 * ε) ^ j) ≤
      (p.choose (j + 2) : ℝ) * (2 * ε) ^ (j + 2) := by
  have hk_pos : 0 < k := by omega
  have h4k_le_p : 4 * k ≤ p := by
    have h1 : (k : ℝ) ≤ (p : ℝ) * (1 / 4) :=
      hp.trans (mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg p))
    have h2 : ((4 * k : ℕ) : ℝ) ≤ (p : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hjp1 : j + 1 ≤ p := by omega
  have hjp : j ≤ p := by omega
  have hnat := nat_choose_two_step p j
  have hreal : ((j : ℝ) + 1) * ((j : ℝ) + 2) * (p.choose (j + 2) : ℝ) =
      ((p : ℝ) - ((j : ℝ) + 1)) * ((p : ℝ) - (j : ℝ)) * (p.choose j : ℝ) := by
    have hc : (((j + 1) * (j + 2) * p.choose (j + 2) : ℕ) : ℝ) =
        (((p - (j + 1)) * (p - j) * p.choose j : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast [Nat.cast_sub hjp1, Nat.cast_sub hjp] at hc
    exact hc
  have hjk_real : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hjk
  have hpe : (j : ℝ) + 2 ≤ (p : ℝ) * ε := hjk_real.trans hp
  have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hf1 : (3 * (j : ℝ) + 8) / 4 ≤ ((p : ℝ) - (j : ℝ)) * ε := by
    have : (j : ℝ) * ε ≤ (j : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hε hj_nn
    linarith [show ((p : ℝ) - (j : ℝ)) * ε = (p : ℝ) * ε - (j : ℝ) * ε by ring]
  have hf2 : (3 * (j : ℝ) + 7) / 4 ≤ ((p : ℝ) - ((j : ℝ) + 1)) * ε := by
    have : ((j : ℝ) + 1) * ε ≤ ((j : ℝ) + 1) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hε (by positivity)
    linarith [show ((p : ℝ) - ((j : ℝ) + 1)) * ε = (p : ℝ) * ε - ((j : ℝ) + 1) * ε by ring]
  have hf1_nn : 0 ≤ (3 * (j : ℝ) + 8) / 4 := by positivity
  have hf2_nn : 0 ≤ (3 * (j : ℝ) + 7) / 4 := by positivity
  have hprod : (9 / 4 : ℝ) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤
      4 * (((p : ℝ) - ((j : ℝ) + 1)) * ε) * (((p : ℝ) - (j : ℝ)) * ε) := by
    have hmul : ((3 * (j : ℝ) + 7) / 4) * ((3 * (j : ℝ) + 8) / 4) ≤
        (((p : ℝ) - ((j : ℝ) + 1)) * ε) * (((p : ℝ) - (j : ℝ)) * ε) :=
      mul_le_mul hf2 hf1 hf1_nn (hf2_nn.trans hf2)
    nlinarith
  have hterm_nn : 0 ≤ (p.choose j : ℝ) * (2 * ε) ^ j := by positivity
  have hden_pos : 0 < ((j : ℝ) + 1) * ((j : ℝ) + 2) := by positivity
  have hscaled : ((j : ℝ) + 1) * ((j : ℝ) + 2) *
      ((9 / 4 : ℝ) * ((p.choose j : ℝ) * (2 * ε) ^ j)) ≤
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((p.choose (j + 2) : ℝ) * (2 * ε) ^ (j + 2)) := by
    calc ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((9 / 4 : ℝ) * ((p.choose j : ℝ) * (2 * ε) ^ j))
        = ((9 / 4 : ℝ) * (((j : ℝ) + 1) * ((j : ℝ) + 2))) * ((p.choose j : ℝ) * (2 * ε) ^ j) := by
          ring
      _ ≤ (4 * (((p : ℝ) - ((j : ℝ) + 1)) * ε) * (((p : ℝ) - (j : ℝ)) * ε)) *
            ((p.choose j : ℝ) * (2 * ε) ^ j) :=
          mul_le_mul_of_nonneg_right hprod hterm_nn
      _ = (((p : ℝ) - ((j : ℝ) + 1)) * ((p : ℝ) - (j : ℝ)) * (p.choose j : ℝ)) *
            (2 * ε) ^ (j + 2) := by
          rw [pow_add]
          ring
      _ = (((j : ℝ) + 1) * ((j : ℝ) + 2) * (p.choose (j + 2) : ℝ)) * (2 * ε) ^ (j + 2) := by
          rw [hreal]
      _ = ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((p.choose (j + 2) : ℝ) * (2 * ε) ^ (j + 2)) := by
          ring
  exact le_of_mul_le_mul_left hscaled hden_pos

private lemma even_binomial_head_le {ε : ℝ} {k p : ℕ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hp : (k : ℝ) ≤ (p : ℝ) * ε) :
    ∀ r : ℕ, 2 * r ≤ k →
      (∑ j ∈ Finset.range (2 * r),
        if Even j ∧ 0 < j then (p.choose j : ℝ) * (2 * ε) ^ j else 0) ≤
        (4 / 5 : ℝ) * ((p.choose (2 * r) : ℝ) * (2 * ε) ^ (2 * r)) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp
    norm_num
  | succ r ih =>
    intro hr
    have h2r_le : 2 * r ≤ k := by omega
    have hratio := even_choose_term_ratio hε0 hε hp (j := 2 * r) (by omega)
    have hstep_sum :
        (∑ j ∈ Finset.range (2 * (r + 1)),
          if Even j ∧ 0 < j then (p.choose j : ℝ) * (2 * ε) ^ j else 0) =
        (∑ j ∈ Finset.range (2 * r),
          if Even j ∧ 0 < j then (p.choose j : ℝ) * (2 * ε) ^ j else 0) +
          (if Even (2 * r) ∧ 0 < 2 * r then (p.choose (2 * r) : ℝ) * (2 * ε) ^ (2 * r) else 0) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have hodd : ¬ Even (2 * r + 1) := Nat.not_even_two_mul_add_one r
      simp [hodd]
    have hterm_le :
        (if Even (2 * r) ∧ 0 < 2 * r then (p.choose (2 * r) : ℝ) * (2 * ε) ^ (2 * r) else 0) ≤
          (p.choose (2 * r) : ℝ) * (2 * ε) ^ (2 * r) := by
      split_ifs
      · exact le_rfl
      · positivity
    calc (∑ j ∈ Finset.range (2 * (r + 1)),
            if Even j ∧ 0 < j then (p.choose j : ℝ) * (2 * ε) ^ j else 0)
        = (∑ j ∈ Finset.range (2 * r),
            if Even j ∧ 0 < j then (p.choose j : ℝ) * (2 * ε) ^ j else 0) +
            (if Even (2 * r) ∧ 0 < 2 * r then
              (p.choose (2 * r) : ℝ) * (2 * ε) ^ (2 * r) else 0) := hstep_sum
      _ ≤ (4 / 5 : ℝ) * ((p.choose (2 * r) : ℝ) * (2 * ε) ^ (2 * r)) +
            (p.choose (2 * r) : ℝ) * (2 * ε) ^ (2 * r) := add_le_add (ih h2r_le) hterm_le
      _ = (4 / 5 : ℝ) * ((9 / 4 : ℝ) * ((p.choose (2 * r) : ℝ) * (2 * ε) ^ (2 * r))) := by ring
      _ ≤ (4 / 5 : ℝ) * ((p.choose (2 * r + 2) : ℝ) * (2 * ε) ^ (2 * r + 2)) :=
          mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = (4 / 5 : ℝ) * ((p.choose (2 * (r + 1)) : ℝ) * (2 * ε) ^ (2 * (r + 1))) := by
          rw [show 2 * r + 2 = 2 * (r + 1) by ring]

private lemma even_binomial_sum_eq (x : ℝ) (p : ℕ) :
    2 * (∑ j ∈ Finset.range (p + 1), if Even j then (p.choose j : ℝ) * x ^ j else 0) =
      (1 + x) ^ p + (1 - x) ^ p := by
  have h1 : (1 + x) ^ p = ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * x ^ j := by
    rw [add_comm 1 x, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have h2 : (1 - x) ^ p = ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * (-x) ^ j := by
    rw [sub_eq_add_neg, add_comm 1 (-x), add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_pow]
  by_cases hj : Even j
  · simp [hj, hj.neg_one_pow]
    ring
  · have hodd : Odd j := Nat.not_even_iff_odd.mp hj
    simp [hj, hodd.neg_one_pow]

private lemma choose_two_cast (p : ℕ) :
    (p.choose 2 : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
  have hnat : 2 * p.choose 2 = p * (p - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
    have hreal : (2 : ℝ) * (p.choose 2 : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
      have hc : ((2 * p.choose 2 : ℕ) : ℝ) = ((p * (p - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast [Nat.cast_sub hp1] at hc
      exact hc
    linarith

private lemma one_add_two_mul_pow_lower_bound {ε : ℝ} {k p : ℕ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hk2 : 2 ≤ k) (hp : (k : ℝ) ≤ (p : ℝ) * ε) :
    (1 + ε) ^ p ≤ (5 / 18 : ℝ) * (1 + 2 * ε) ^ p := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hpe2 : (2 : ℝ) ≤ (p : ℝ) * ε := hk_real.trans hp
  have hp8_real : (8 : ℝ) ≤ (p : ℝ) := by
    have : (p : ℝ) * ε ≤ (p : ℝ) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg p)
    linarith
  have hp2 : 2 ≤ p := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (p : ℝ))
  let x : ℝ := (4 / 5 : ℝ) * ε
  have hx_nn : 0 ≤ x := by positivity
  have hprod_le : (1 + x) * (1 + ε) ≤ 1 + 2 * ε := by
    dsimp [x]
    nlinarith
  have hpow_le : (1 + x) ^ p * (1 + ε) ^ p ≤ (1 + 2 * ε) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hprod_le p
  have hbin : (1 + x) ^ p = ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * x ^ j := by
    rw [add_comm 1 x, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (p + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_range]
    omega
  have hquad : 1 + (p : ℝ) * x + ((p : ℝ) * ((p : ℝ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ p := by
    rw [hbin]
    have hsum :
        (∑ j ∈ ({0, 1, 2} : Finset ℕ), (p.choose j : ℝ) * x ^ j) ≤
          ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * x ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by positivity
    have h012 : (∑ j ∈ ({0, 1, 2} : Finset ℕ), (p.choose j : ℝ) * x ^ j) =
        1 + (p : ℝ) * x + ((p : ℝ) * ((p : ℝ) - 1) / 2) * x ^ 2 := by
      simp [Finset.sum_insert, Finset.sum_singleton, choose_two_cast]
      ring
    linarith
  have hpx : 8 / 5 ≤ (p : ℝ) * x := by
    dsimp [x]
    linarith
  have hp1x : 7 / 5 ≤ ((p : ℝ) - 1) * x := by
    dsimp [x]
    have : ((p : ℝ) - 1) * ((4 / 5 : ℝ) * ε) = (4 / 5 : ℝ) * ((p : ℝ) * ε) - (4 / 5 : ℝ) * ε := by
      ring
    linarith
  have hquad_ge : (93 / 25 : ℝ) ≤ (1 + x) ^ p := by
    have hmul : (8 / 5 : ℝ) * (7 / 5 : ℝ) ≤ ((p : ℝ) * x) * (((p : ℝ) - 1) * x) :=
      mul_le_mul hpx hp1x (by norm_num) (by positivity)
    have hid : ((p : ℝ) * ((p : ℝ) - 1) / 2) * x ^ 2 =
        (((p : ℝ) * x) * (((p : ℝ) - 1) * x)) / 2 := by ring
    linarith
  have h518 : (1 : ℝ) ≤ (5 / 18 : ℝ) * (1 + x) ^ p := by linarith
  calc (1 + ε) ^ p
      = 1 * (1 + ε) ^ p := (one_mul _).symm
    _ ≤ ((5 / 18 : ℝ) * (1 + x) ^ p) * (1 + ε) ^ p :=
        mul_le_mul_of_nonneg_right h518 (by positivity)
    _ = (5 / 18 : ℝ) * ((1 + x) ^ p * (1 + ε) ^ p) := by ring
    _ ≤ (5 / 18 : ℝ) * (1 + 2 * ε) ^ p := mul_le_mul_of_nonneg_left hpow_le (by norm_num)

section ProbabilitySpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Moment Lower Bound for `(1 + X)^p` under Monomial Integrability**: on a probability
space, if `0 ≤ ε ≤ 1 / 4`, `k` is a positive even integer with `(k : ℝ) ≤ (p : ℝ) * ε`,
`2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹)`, and all odd moments up to `p` are nonnegative,
then `(1 + ε) ^ p ≤ ∫ ω, (1 + X ω) ^ p ∂μ`. -/
theorem integral_one_add_pow_ge_of_integrable [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {ε : ℝ} {k p : ℕ}
    (hInt : ∀ j ≤ p, Integrable (fun ω ↦ X ω ^ j) μ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (hk0 : 0 < k) (hk : Even k)
    (hp : (k : ℝ) ≤ (p : ℝ) * ε)
    (hXk : 2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹))
    (hodd : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ ∫ ω, X ω ^ j ∂μ) :
    (1 + ε) ^ p ≤ ∫ ω, (1 + X ω) ^ p ∂μ := by
  have hk2 : 2 ≤ k := by
    rcases hk with ⟨r, rfl⟩
    omega
  have hk_le_p : k ≤ p := by
    have h1 : (k : ℝ) ≤ (p : ℝ) * (1 / 4) :=
      hp.trans (mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg p))
    have h2 : k ≤ p := by exact_mod_cast (by linarith : (k : ℝ) ≤ (p : ℝ))
    exact h2
  have hInt_k : Integrable (fun ω ↦ |X ω| ^ k) μ := by
    have heq : (fun ω ↦ |X ω| ^ k) = (fun ω ↦ X ω ^ k) := by
      ext ω
      exact hk.pow_abs (X ω)
    rw [heq]
    exact hInt k hk_le_p
  have hbinom_int : ∫ ω, (1 + X ω) ^ p ∂μ =
      ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * ∫ ω, X ω ^ j ∂μ := by
    have heq : (fun ω ↦ (1 + X ω) ^ p) =
        fun ω ↦ ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * X ω ^ j := by
      ext ω
      rw [add_comm 1 (X ω), add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    rw [heq, integral_finsetSum _ fun j hj ↦
      (hInt j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact integral_const_mul _ _
  let T : ℕ → ℝ := fun j ↦ (p.choose j : ℝ) * (2 * ε) ^ j
  let g : ℕ → ℝ := fun j ↦ if Even j ∧ (j = 0 ∨ k ≤ j) then T j else 0
  have hterm_ge : ∀ j ∈ Finset.range (p + 1),
      g j ≤ (p.choose j : ℝ) * ∫ ω, X ω ^ j ∂μ := by
    intro j hj
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp [g]
    split_ifs with hcond
    · rcases hcond with ⟨heven, rfl | hkj⟩
      · simp [T]
      · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact even_pow_le_integral_of_rpow_ge hε0 hk0 hkj heven hInt_k (hInt j hjp) hXk
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      by_cases heven : Even j
      · exact integral_nonneg fun ω ↦ heven.pow_nonneg (X ω)
      · exact hodd j (Nat.not_even_iff_odd.mp heven) hjp
  have hsum_g_le : ∑ j ∈ Finset.range (p + 1), g j ≤ ∫ ω, (1 + X ω) ^ p ∂μ := by
    rw [hbinom_int]
    exact Finset.sum_le_sum hterm_ge
  let S_even : ℝ := ∑ j ∈ Finset.range (p + 1), if Even j then T j else 0
  let A : ℝ := ∑ j ∈ Finset.range (p + 1), if Even j ∧ k ≤ j then T j else 0
  let B : ℝ := ∑ j ∈ Finset.range k, if Even j ∧ 0 < j then T j else 0
  have hB_eq : B = ∑ j ∈ Finset.range (p + 1), if Even j ∧ (0 < j ∧ j < k) then T j else 0 := by
    have hk_sub : Finset.range k ⊆ Finset.range (p + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hk_sub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      simp [hjk]
    · intro j hj hjk
      have hnot : ¬ j < k := fun h ↦ hjk (Finset.mem_range.mpr h)
      simp [hnot]
  have hS_decomp : S_even = 1 + A + B := by
    rw [hB_eq]
    have hsplit : ∑ j ∈ Finset.range (p + 1), (if Even j then T j else 0) =
        ∑ j ∈ Finset.range (p + 1),
          ((if j = 0 then (1 : ℝ) else 0) +
            (if Even j ∧ k ≤ j then T j else 0) +
            (if Even j ∧ (0 < j ∧ j < k) then T j else 0)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have hk0_not : ¬ k ≤ 0 := by omega
        simp [T, hk0_not]
      · by_cases heven : Even j
        · by_cases hkj : k ≤ j
          · have hnot : ¬ j < k := not_lt.mpr hkj
            simp [hj_pos.ne', heven, hkj, hnot]
          · have hjk : j < k := lt_of_not_ge hkj
            simp [hj_pos.ne', heven, hkj, hj_pos, hjk]
        · simp [hj_pos.ne', heven]
    dsimp only [S_even, A]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h0 : (∑ j ∈ Finset.range (p + 1), if j = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [h0]
  have hg_eq : ∑ j ∈ Finset.range (p + 1), g j = 1 + A := by
    have hsplit : ∑ j ∈ Finset.range (p + 1), g j =
        ∑ j ∈ Finset.range (p + 1),
          ((if j = 0 then (1 : ℝ) else 0) + (if Even j ∧ k ≤ j then T j else 0)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have hk0_not : ¬ k ≤ 0 := by omega
        simp [g, T, hk0_not]
      · by_cases heven : Even j <;> by_cases hkj : k ≤ j <;>
          simp [g, hj_pos.ne', heven, hkj]
    dsimp only [A]
    rw [hsplit, Finset.sum_add_distrib]
    have h0 : (∑ j ∈ Finset.range (p + 1), if j = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [h0]
  rcases hk with ⟨r, rfl⟩
  have hB_le_Tk : B ≤ (4 / 5 : ℝ) * T (r + r) := by
    have hhead := even_binomial_head_le hε0 hε hp r (by omega)
    simpa only [B, T, two_mul] using hhead
  have hTk_le_A : T (r + r) ≤ A := by
    have hmem : r + r ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    have hev : Even (r + r) ∧ r + r ≤ r + r := ⟨⟨r, rfl⟩, le_rfl⟩
    dsimp only [A]
    calc T (r + r)
        = (if Even (r + r) ∧ r + r ≤ r + r then T (r + r) else 0) := by simp [hev]
      _ ≤ ∑ j ∈ Finset.range (p + 1), if Even j ∧ r + r ≤ j then T j else 0 :=
          Finset.single_le_sum (f := fun j ↦ if Even j ∧ r + r ≤ j then T j else 0)
            (fun j _ ↦ by split_ifs <;> positivity) hmem
  have hB_le_A : B ≤ (4 / 5 : ℝ) * A :=
    hB_le_Tk.trans (mul_le_mul_of_nonneg_left hTk_le_A (by norm_num))
  have h1A_ge : (5 / 9 : ℝ) * S_even ≤ 1 + A := by
    rw [hS_decomp]
    linarith
  have hS_even_val : 2 * S_even = (1 + 2 * ε) ^ p + (1 - 2 * ε) ^ p :=
    even_binomial_sum_eq (2 * ε) p
  have h1m2e_nn : 0 ≤ (1 - 2 * ε) ^ p := pow_nonneg (by linarith) p
  have h518 : (5 / 18 : ℝ) * (1 + 2 * ε) ^ p ≤ 1 + A := by
    linarith
  have hmain := one_add_two_mul_pow_lower_bound hε0 hε hk2 hp
  linarith

/-- **Moment Lower Bound under Monomial Integrability**: on a probability space, if
`0 ≤ ε ≤ 1 / 4`, `k` is a positive even integer with `(k : ℝ) ≤ (p : ℝ) * ε`,
`2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹)`, and all odd moments up to `p` are nonnegative,
then `(1 + ε) ^ p ≤ ∫ ω, |1 + X ω| ^ p ∂μ`. -/
theorem integral_abs_one_add_pow_ge_of_integrable [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {ε : ℝ} {k p : ℕ}
    (hInt : ∀ j ≤ p, Integrable (fun ω ↦ X ω ^ j) μ)
    (hIntAbs : Integrable (fun ω ↦ |1 + X ω| ^ p) μ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (hk0 : 0 < k) (hk : Even k)
    (hp : (k : ℝ) ≤ (p : ℝ) * ε)
    (hXk : 2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹))
    (hodd : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ ∫ ω, X ω ^ j ∂μ) :
    (1 + ε) ^ p ≤ ∫ ω, |1 + X ω| ^ p ∂μ := by
  have hInt_pow1 : Integrable (fun ω ↦ (1 + X ω) ^ p) μ :=
    integrable_one_add_pow_of_forall_integrable hInt
  have hpt_le : ∫ ω, (1 + X ω) ^ p ∂μ ≤ ∫ ω, |1 + X ω| ^ p ∂μ :=
    integral_mono hInt_pow1 hIntAbs fun ω ↦ pow_le_abs_pow (1 + X ω) p
  exact (integral_one_add_pow_ge_of_integrable hInt hε0 hε hk0 hk hp hXk hodd).trans hpt_le

/-- **Main Moment Lower Bound for `(1 + X)^p` (`MemLp` Version)**: on a probability space, for
`X ∈ L^p(μ)`, `0 < ε ≤ 1 / 4`, a positive even integer `k`, and `(k : ℝ) / ε ≤ p`, if
`2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹)` and all odd moments `∫ ω, X ω ^ j ∂μ` (`Odd j`,
`j ≤ p`) are nonnegative, then `(1 + ε) ^ p ≤ ∫ ω, (1 + X ω) ^ p ∂μ`. -/
theorem integral_one_add_pow_ge_of_nonnegOddMoments [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {ε : ℝ} {k p : ℕ} (hX : MemLp X p μ)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hk0 : 0 < k) (hk : Even k)
    (hp : (k : ℝ) / ε ≤ p)
    (hXk : 2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹))
    (hodd : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ ∫ ω, X ω ^ j ∂μ) :
    (1 + ε) ^ p ≤ ∫ ω, (1 + X ω) ^ p ∂μ :=
  integral_one_add_pow_ge_of_integrable (fun _ hj ↦ integrable_pow_of_memLp_aux hj hX)
    hε0.le hε hk0 hk ((div_le_iff₀ hε0).mp hp) hXk hodd

/-- **Main Moment Lower Bound for `1 + X` (`MemLp` Version)**: on a probability space, for
`X ∈ L^p(μ)`, `0 < ε ≤ 1 / 4`, a positive even integer `k`, and `(k : ℝ) / ε ≤ p`, if
`2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹)` and all odd moments `∫ ω, X ω ^ j ∂μ` (`Odd j`,
`j ≤ p`) are nonnegative, then `(1 + ε) ^ p ≤ ∫ ω, |1 + X ω| ^ p ∂μ`. -/
theorem integral_abs_one_add_pow_ge_of_nonnegOddMoments [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {ε : ℝ} {k p : ℕ} (hX : MemLp X p μ)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hk0 : 0 < k) (hk : Even k)
    (hp : (k : ℝ) / ε ≤ p)
    (hXk : 2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹))
    (hodd : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ ∫ ω, X ω ^ j ∂μ) :
    (1 + ε) ^ p ≤ ∫ ω, |1 + X ω| ^ p ∂μ := by
  have hp_mul : (k : ℝ) ≤ (p : ℝ) * ε := (div_le_iff₀ hε0).mp hp
  have hp_pos : 0 < p := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
    have : (0 : ℝ) < p := by nlinarith
    exact Nat.cast_pos.mp this
  have h1X : MemLp (fun ω ↦ 1 + X ω) p μ := (memLp_const (1 : ℝ)).add hX
  have hIntAbs : Integrable (fun ω ↦ |1 + X ω| ^ p) μ := by
    simpa only [← Real.norm_eq_abs, norm_pow] using h1X.integrable_norm_pow hp_pos.ne'
  exact integral_abs_one_add_pow_ge_of_integrable
    (fun j hj ↦ integrable_pow_of_memLp_aux hj hX) hIntAbs
    hε0.le hε hk0 hk hp_mul hXk hodd

/-- **$L^p$-Norm Lower Bound for `1 + X` (`MemLp` Version)**: under the hypotheses of
`integral_abs_one_add_pow_ge_of_nonnegOddMoments`,
`1 + ε ≤ (∫ ω, |1 + X ω| ^ p ∂μ) ^ ((p : ℝ)⁻¹)`. -/
theorem rpow_integral_abs_one_add_pow_ge_of_nonnegOddMoments [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {ε : ℝ} {k p : ℕ} (hX : MemLp X p μ)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hk0 : 0 < k) (hk : Even k)
    (hp : (k : ℝ) / ε ≤ p)
    (hXk : 2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹))
    (hodd : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ ∫ ω, X ω ^ j ∂μ) :
    1 + ε ≤ (∫ ω, |1 + X ω| ^ p ∂μ) ^ ((p : ℝ)⁻¹) := by
  have hp_mul : (k : ℝ) ≤ (p : ℝ) * ε := (div_le_iff₀ hε0).mp hp
  have hp_pos : 0 < p := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
    have : (0 : ℝ) < p := by nlinarith
    exact Nat.cast_pos.mp this
  have hp_real : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  have hpow := integral_abs_one_add_pow_ge_of_nonnegOddMoments hX hε0 hε hk0 hk hp hXk hodd
  have hrpow := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ (p : ℝ)⁻¹)
  rw [← Real.rpow_natCast (1 + ε) p, ← Real.rpow_mul (by positivity),
    mul_inv_cancel₀ hp_real.ne', Real.rpow_one] at hrpow
  exact hrpow

/-- Division-free variant of `integral_abs_one_add_pow_ge_of_nonnegOddMoments` using
`(k : ℝ) ≤ (p : ℝ) * ε` with `0 ≤ ε`. -/
theorem integral_abs_one_add_pow_ge_of_mul_le [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {ε : ℝ} {k p : ℕ} (hX : MemLp X p μ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (hk0 : 0 < k) (hk : Even k)
    (hp : (k : ℝ) ≤ (p : ℝ) * ε)
    (hXk : 2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹))
    (hodd : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ ∫ ω, X ω ^ j ∂μ) :
    (1 + ε) ^ p ≤ ∫ ω, |1 + X ω| ^ p ∂μ := by
  have hε_pos : 0 < ε := by
    rcases eq_or_lt_of_le hε0 with rfl | hpos
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
      linarith
    · exact hpos
  exact integral_abs_one_add_pow_ge_of_nonnegOddMoments hX hε_pos hε hk0 hk
    ((div_le_iff₀ hε_pos).mpr hp) hXk hodd

/-- Division-free variant of `rpow_integral_abs_one_add_pow_ge_of_nonnegOddMoments` using
`(k : ℝ) ≤ (p : ℝ) * ε` with `0 ≤ ε`. -/
theorem rpow_integral_abs_one_add_pow_ge_of_mul_le [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {ε : ℝ} {k p : ℕ} (hX : MemLp X p μ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (hk0 : 0 < k) (hk : Even k)
    (hp : (k : ℝ) ≤ (p : ℝ) * ε)
    (hXk : 2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹))
    (hodd : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ ∫ ω, X ω ^ j ∂μ) :
    1 + ε ≤ (∫ ω, |1 + X ω| ^ p ∂μ) ^ ((p : ℝ)⁻¹) := by
  have hε_pos : 0 < ε := by
    rcases eq_or_lt_of_le hε0 with rfl | hpos
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
      linarith
    · exact hpos
  exact rpow_integral_abs_one_add_pow_ge_of_nonnegOddMoments hX hε_pos hε hk0 hk
    ((div_le_iff₀ hε_pos).mpr hp) hXk hodd

/-- Boundary `ε = 0` lower bound: on a probability space, for any `1 ≤ p` and `X ∈ L^p(μ)` with
`0 ≤ ∫ ω, X ω ∂μ`, one has `1 ≤ ∫ ω, |1 + X ω| ^ p ∂μ`. -/
theorem one_le_integral_abs_one_add_pow_of_integral_nonneg [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {p : ℕ} (hp : 1 ≤ p) (hX : MemLp X p μ) (hmean : 0 ≤ ∫ ω, X ω ∂μ) :
    1 ≤ ∫ ω, |1 + X ω| ^ p ∂μ := by
  have h1X : MemLp (fun ω ↦ 1 + X ω) p μ := (memLp_const (1 : ℝ)).add hX
  have hInt1 : Integrable (fun ω ↦ |1 + X ω|) μ :=
    ((h1X.mono_exponent (by exact_mod_cast hp : (1 : ℝ≥0∞) ≤ p)).integrable le_rfl).norm.congr
      (Eventually.of_forall fun ω ↦ Real.norm_eq_abs (1 + X ω))
  have hIntp : Integrable (fun ω ↦ |1 + X ω| ^ p) μ := by
    simpa only [← Real.norm_eq_abs, norm_pow] using h1X.integrable_norm_pow (by omega)
  have hmono := integral_abs_pow_le_rpow_of_le (k := 1) (j := p) le_rfl hp
    (hInt1.congr (Eventually.of_forall fun ω ↦ (pow_one _).symm)) hIntp
  simp only [pow_one, Nat.cast_one] at hmono
  have hX1 : Integrable X μ :=
    (integrable_pow_of_memLp_aux (j := 1) hp hX).congr
      (Eventually.of_forall fun ω ↦ pow_one (X ω))
  have h1_le_abs : 1 ≤ ∫ ω, |1 + X ω| ∂μ := by
    have h1 : Integrable (fun ω : Ω ↦ (1 : ℝ) + X ω) μ := (integrable_const (1 : ℝ)).add hX1
    have hle : ∫ ω, (1 + X ω) ∂μ ≤ ∫ ω, |1 + X ω| ∂μ :=
      integral_mono h1 hInt1 fun ω ↦ le_abs_self (1 + X ω)
    rw [integral_add (integrable_const (1 : ℝ)) hX1, integral_const, probReal_univ,
      one_smul] at hle
    linarith
  have hMp_nn : 0 ≤ ∫ ω, |1 + X ω| ^ p ∂μ := integral_nonneg fun ω ↦ by positivity
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hrpow : 1 ≤ (∫ ω, |1 + X ω| ^ p ∂μ) ^ (1 / (p : ℝ)) := h1_le_abs.trans hmono
  have hpow := Real.rpow_le_rpow zero_le_one hrpow hp_pos.le
  rw [Real.one_rpow, ← Real.rpow_mul hMp_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
  exact hpow

/-- Boundary `ε = 0` $L^p$-norm lower bound: on a probability space, for any `1 ≤ p` and
`X ∈ L^p(μ)` with `0 ≤ ∫ ω, X ω ∂μ`, one has `1 ≤ (∫ ω, |1 + X ω| ^ p ∂μ) ^ ((p : ℝ)⁻¹)`. -/
theorem one_le_rpow_integral_abs_one_add_pow_of_integral_nonneg [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {p : ℕ} (hp : 1 ≤ p) (hX : MemLp X p μ) (hmean : 0 ≤ ∫ ω, X ω ∂μ) :
    1 ≤ (∫ ω, |1 + X ω| ^ p ∂μ) ^ ((p : ℝ)⁻¹) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have h := one_le_integral_abs_one_add_pow_of_integral_nonneg hp hX hmean
  have hrpow := Real.rpow_le_rpow zero_le_one h (by positivity : 0 ≤ (p : ℝ)⁻¹)
  simpa using hrpow

end ProbabilitySpace

end MainLowerBounds

/-! ### Discrete Finite-Average Specializations -/

section DiscreteSpecializations

private noncomputable def uniformFintypePMF (Ω : Type*) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ ↦ ((Fintype.card Ω : ℝ≥0∞))⁻¹) <| by
    have hcard : Fintype.card Ω ≠ 0 := Fintype.card_ne_zero
    simp [Finset.sum_const, Finset.card_univ,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard) (ENNReal.natCast_ne_top _)]

private lemma integral_uniformFintype {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (g : Ω → ℝ) :
    ∫ ω, g ω ∂(uniformFintypePMF Ω).toMeasure =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, g ω := by
  rw [PMF.integral_eq_sum]
  simp only [uniformFintypePMF, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, Finset.mul_sum]

private lemma fintype_avg_pow_aux {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (X : Ω → ℝ) {ε : ℝ} {k p : ℕ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hk0 : 0 < k) (hk : Even k)
    (hp : (k : ℝ) / ε ≤ p)
    (hXk : 2 * ε ≤ ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, |X ω| ^ k) ^ ((k : ℝ)⁻¹))
    (hodd : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ j) :
    (1 + ε) ^ p ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, (1 + X ω) ^ p := by
  let μ := (uniformFintypePMF Ω).toMeasure
  have hXk' : 2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹) := by
    rw [integral_uniformFintype]
    exact hXk
  have hodd' : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ ∫ ω, X ω ^ j ∂μ := by
    intro j hj hjp
    rw [integral_uniformFintype]
    exact hodd j hj hjp
  have hres := integral_one_add_pow_ge_of_nonnegOddMoments
    (MemLp.of_discrete (μ := μ)) hε0 hε hk0 hk hp hXk' hodd'
  rwa [integral_uniformFintype] at hres

/-- **Discrete Finite-Type `(1 + X)^p` Specialization**: for any nonempty finite type `Ω`,
`X : Ω → ℝ`, `0 < ε ≤ 1 / 4`, positive even `k`, and `(k : ℝ) / ε ≤ p`, if the uniform $k$-th norm
on `Ω` is at least `2 * ε` and all odd uniform moments up to `p` are nonnegative, then the uniform
average of `(1 + X) ^ p` is at least `(1 + ε) ^ p`. -/
theorem fintype_avg_one_add_pow_ge_of_nonnegOddMoments {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) {ε : ℝ} {k p : ℕ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hk0 : 0 < k) (hk : Even k)
    (hp : (k : ℝ) / ε ≤ p)
    (hXk : 2 * ε ≤ ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, |X ω| ^ k) ^ ((k : ℝ)⁻¹))
    (hodd : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ j) :
    (1 + ε) ^ p ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, (1 + X ω) ^ p :=
  @fintype_avg_pow_aux Ω _ _ ⊤ (@DiscreteMeasurableSpace.mk Ω ⊤ fun _ ↦ trivial)
    X ε k p hε0 hε hk0 hk hp hXk hodd

private lemma fintype_avg_aux {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (X : Ω → ℝ) {ε : ℝ} {k p : ℕ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hk0 : 0 < k) (hk : Even k)
    (hp : (k : ℝ) / ε ≤ p)
    (hXk : 2 * ε ≤ ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, |X ω| ^ k) ^ ((k : ℝ)⁻¹))
    (hodd : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ j) :
    1 + ε ≤ ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, |1 + X ω| ^ p) ^ ((p : ℝ)⁻¹) := by
  let μ := (uniformFintypePMF Ω).toMeasure
  have hXk' : 2 * ε ≤ (∫ ω, |X ω| ^ k ∂μ) ^ ((k : ℝ)⁻¹) := by
    rw [integral_uniformFintype]
    exact hXk
  have hodd' : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ ∫ ω, X ω ^ j ∂μ := by
    intro j hj hjp
    rw [integral_uniformFintype]
    exact hodd j hj hjp
  have hres := rpow_integral_abs_one_add_pow_ge_of_nonnegOddMoments
    (MemLp.of_discrete (μ := μ)) hε0 hε hk0 hk hp hXk' hodd'
  rwa [integral_uniformFintype] at hres

/-- **Discrete Finite-Type Specialization**: for any nonempty finite type `Ω`, `X : Ω → ℝ`,
`0 < ε ≤ 1 / 4`, positive even `k`, and `(k : ℝ) / ε ≤ p`, if the uniform $k$-th norm on `Ω` is
at least `2 * ε` and all odd uniform moments up to `p` are nonnegative, then the uniform $p$-th
norm of `1 + X` is at least `1 + ε`. -/
theorem fintype_avg_abs_one_add_pow_ge_of_nonnegOddMoments {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) {ε : ℝ} {k p : ℕ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hk0 : 0 < k) (hk : Even k)
    (hp : (k : ℝ) / ε ≤ p)
    (hXk : 2 * ε ≤ ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, |X ω| ^ k) ^ ((k : ℝ)⁻¹))
    (hodd : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ j) :
    1 + ε ≤ ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, |1 + X ω| ^ p) ^ ((p : ℝ)⁻¹) :=
  @fintype_avg_aux Ω _ _ ⊤ (@DiscreteMeasurableSpace.mk Ω ⊤ fun _ ↦ trivial)
    X ε k p hε0 hε hk0 hk hp hXk hodd

/-- **Discrete `Finset`-Average Specialization**: for any nonempty finite subset `s : Finset α`,
`X : α → ℝ`, `0 < ε ≤ 1 / 4`, positive even `k`, and `(k : ℝ) / ε ≤ p`, if the uniform $k$-th
norm over `s` is at least `2 * ε` and all odd averages over `s` up to `p` are nonnegative, then
the uniform $p$-th norm of `1 + X` over `s` is at least `1 + ε`. -/
theorem finset_avg_abs_one_add_pow_ge_of_nonnegOddMoments {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (X : α → ℝ) {ε : ℝ} {k p : ℕ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hk0 : 0 < k) (hk : Even k)
    (hp : (k : ℝ) / ε ≤ p)
    (hXk : 2 * ε ≤ ((s.card : ℝ)⁻¹ * ∑ ω ∈ s, |X ω| ^ k) ^ ((k : ℝ)⁻¹))
    (hodd : ∀ j : ℕ, Odd j → j ≤ p → 0 ≤ (s.card : ℝ)⁻¹ * ∑ ω ∈ s, X ω ^ j) :
    1 + ε ≤ ((s.card : ℝ)⁻¹ * ∑ ω ∈ s, |1 + X ω| ^ p) ^ ((p : ℝ)⁻¹) := by
  let X' : ↥s → ℝ := fun y ↦ X y.1
  have hsum_eq : ∀ g : α → ℝ, (∑ y : ↥s, g y.1) = ∑ ω ∈ s, g ω :=
    fun g ↦ Finset.sum_coe_sort s g
  have hcard : (Fintype.card ↥s : ℝ) = (s.card : ℝ) := by simp
  have hXk' : 2 * ε ≤ ((Fintype.card ↥s : ℝ)⁻¹ * ∑ y : ↥s, |X' y| ^ k) ^ ((k : ℝ)⁻¹) := by
    simpa only [hcard, X', hsum_eq (fun ω ↦ |X ω| ^ k)] using hXk
  have hodd' : ∀ j : ℕ, Odd j → j ≤ p →
      0 ≤ (Fintype.card ↥s : ℝ)⁻¹ * ∑ y : ↥s, X' y ^ j := by
    intro j hj hjp
    simpa only [hcard, X', hsum_eq (fun ω ↦ X ω ^ j)] using hodd j hj hjp
  have hres := @fintype_avg_abs_one_add_pow_ge_of_nonnegOddMoments ↥s _ hs.to_subtype
    X' ε k p hε0 hε hk0 hk hp hXk' hodd'
  simpa only [hcard, X', hsum_eq (fun ω ↦ |1 + X ω| ^ p)] using hres

end DiscreteSpecializations

end ProbabilityTheory
