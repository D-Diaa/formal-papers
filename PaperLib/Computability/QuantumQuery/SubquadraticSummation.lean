module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Computability.QuantumQuery.SummationUpper

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heinrich's Subquadratic $L_p$ ($1 \le p < 2$) Discrete Quantum Summation Upper Bound

This module proves Heinrich's optimal quantum query error upper bound for normalized arithmetic
mean summation `meanSum` on discrete $L_p$ unit balls `discreteLpBall p` in the subquadratic
regime $1 \le p < 2$ (Heinrich 2002, 2003; Heinrich–Novak 2001).

When $n \lesssim \sqrt{|\iota|}$, a top-weighted dyadic shell Brassard–Høyer–Mosca–Tapp
schedule truncates at $B_{\mathrm{cut}} = n^{2/p}$ to achieve $O(n^{-2(1 - 1/p)})$. When
$\sqrt{|\iota|} \ll n < |\iota|$, uniform-discretized Grover heavy-element discovery
(`QuantumQuery.heavy_light_discretized_split`) extracts the $O(n^2 / |\iota|)$ heaviest coordinates
above $B_{\mathrm{high}} \asymp (|\iota| / r)^{1/p} \asymp (|\iota| / n)^{2/p}$ and applies the
same top-weighted shell schedule to the clamped light residual, achieving
$O(n^{-2/p} |\iota|^{2/p - 1})$. When $|\iota| \le n$, deterministic evaluation achieves zero
error.

## Main declarations

- `QuantumQuery.minQueryErrorStd_meanSum_discreteLpBall_le_of_lt_two`:
  $O(\min(n^{-2(1 - 1/p)}, n^{-2/p} |\iota|^{2/p - 1})
    \max(\log_2(n / \sqrt{|\iota|}), 1)^{2/p - 1})$
  quantum summation upper bound for $1 \le p < 2$ and $2 < n$.
-/

open scoped ENNReal

namespace QuantumQuery

section RegimeLtTwo

/-- `exp (-24 / 8) = exp (-3) ≤ 1 / 16`. -/
private lemma exp_neg_24_div_8_le : Real.exp (-(24 : ℝ) / 8) ≤ 1 / 16 := by
  rw [show -(24 : ℝ) / 8 = -3 by norm_num, Real.exp_neg,
    inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
  have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  nlinarith

/-- Index-reversal identity on `Finset.Icc 1 K`:
`∑ k ∈ Finset.Icc 1 K, g (K - k) = ∑ d ∈ Finset.range K, g d`. -/
private lemma sum_Icc_one_sub_eq_sum_range (K : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, g (K - k) = ∑ d ∈ Finset.range K, g d :=
  Finset.sum_bij (fun k _ ↦ K - k)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
    (fun d hd ↦ ⟨K - d,
      Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hd; omega, by omega⟩,
      by have := Finset.mem_range.mp hd; omega⟩)
    (fun _ _ ↦ rfl)

/-- Finite geometric series bound for `0 ≤ q < 1`:
`∑ j ∈ Finset.range m, q ^ j ≤ (1 - q)⁻¹`. -/
private lemma sum_geom_lt_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ j ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := by linarith
  rw [geom_sum_eq (ne_of_lt hq1), ← neg_div_neg_eq, neg_sub, neg_sub]
  calc (1 - q ^ m) / (1 - q) ≤ 1 / (1 - q) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 m]) (le_of_lt h1q)
    _ = (1 - q)⁻¹ := one_div _

/-- Bound on `∑ j ∈ Finset.range m, (j + 1) * q ^ j ≤ (1 - q)⁻²` for `0 ≤ q < 1`. -/
private lemma sum_arith_geom_lt_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) * q ^ j ≤ ((1 - q)⁻¹) ^ 2 := by
  have h1q : 0 < 1 - q := by linarith
  suffices h : (1 - q) * ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) * q ^ j ≤ (1 - q)⁻¹ by
    have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (le_of_lt h1q))
    rwa [inv_mul_cancel_left₀ (ne_of_gt h1q), ← sq] at hmul
  have hid : ∀ s : ℕ, (1 - q) * ∑ j ∈ Finset.range s, ((j + 1 : ℕ) : ℝ) * q ^ j =
      (∑ j ∈ Finset.range s, q ^ j) - (s : ℝ) * q ^ s := by
    intro s; induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, pow_succ]
      push_cast; ring
  rw [hid m]
  have hnn : 0 ≤ (m : ℝ) * q ^ m := mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hq0 m)
  linarith [sum_geom_lt_one_le hq0 hq1 m]

/-- Chernoff repetition schedule `ν_geom d := 40 + 8 * d` (`d ≥ 0`):
`∑ d ∈ Finset.range m, exp (-ν_geom d / 8) ≤ 1 / 32`. -/
private lemma sum_exp_chernoff_geom_le (m : ℕ) :
    ∑ d ∈ Finset.range m, Real.exp (-((40 + 8 * d : ℕ) : ℝ) / 8) ≤ 1 / 32 := by
  have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hq0 : 0 ≤ Real.exp (-1 : ℝ) := Real.exp_nonneg _
  have hq_le : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have he5 : Real.exp (-5 : ℝ) ≤ 1 / 64 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 5) (by norm_num)]
    have he2 : (7 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have he4 : (49 : ℝ) ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith
    have h5 : Real.exp 5 = Real.exp 4 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h64 : (1 / 64 : ℝ)⁻¹ = 64 := by norm_num
    rw [h64]; nlinarith
  have hterm : ∀ d : ℕ, Real.exp (-((40 + 8 * d : ℕ) : ℝ) / 8) =
      Real.exp (-5 : ℝ) * (Real.exp (-1 : ℝ)) ^ d := fun d ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  calc Real.exp (-5 : ℝ) * ∑ d ∈ Finset.range m, (Real.exp (-1 : ℝ)) ^ d
      ≤ (1 / 64 : ℝ) * (1 - Real.exp (-1 : ℝ))⁻¹ := by
        refine mul_le_mul he5 (sum_geom_lt_one_le hq0 (by linarith) m)
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _) (by norm_num)
    _ ≤ (1 / 64 : ℝ) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    _ = 1 / 32 := by norm_num

/-- Top-weighted Chernoff schedule on `1..K`: `ν_top K k := 40 + 8 * (K - k)` satisfies
`2 * ∑ k ∈ Finset.Icc 1 K, exp (-ν_top K k / 8) ≤ 1 / 16`. -/
private lemma two_mul_sum_exp_chernoff_top_le (K : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 K, Real.exp (-((40 + 8 * (K - k) : ℕ) : ℝ) / 8) ≤ 1 / 16 := by
  rw [sum_Icc_one_sub_eq_sum_range K (fun d ↦ Real.exp (-((40 + 8 * d : ℕ) : ℝ) / 8))]
  linarith [sum_exp_chernoff_geom_le K]

/-- Elementary bound `Real.logb 2 x ≤ x` for `x > 0`. -/
private lemma logb_two_le_self {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ x := by
  rw [Real.logb]
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rcases le_or_gt (Real.log x) 0 with hle | hgt
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg hle (by linarith)) (le_of_lt hx)
  · calc Real.log x / Real.log 2 ≤ Real.log x / (1 / 2) :=
          div_le_div_of_nonneg_left (le_of_lt hgt) (by norm_num) hln2
      _ = 2 * Real.log x := by ring
      _ ≤ x := by
          have hy := Real.log_le_sub_one_of_pos (half_pos hx)
          rw [Real.log_div (ne_of_gt hx) (by norm_num)] at hy
          have hln2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
          linarith

/-- Top-weighted multi-shell BHMT error bound for $1 \le p < 2$ on a coordinatewise map `φ`
satisfying normalized $L_p$ moment `(Fintype.card ι)⁻¹ * ∑ x, |φ (f x)| ^ p ≤ 2 ^ p` and
dyadic shell count `K ≥ 1` with `2^K ≤ (2 ^ 40 : ℝ) * n ^ (2 / p)`:
using `ν_k = 40 + 8 * (K - k)` and `M_k = ⌊c_p * n * 2^{-δ * (K - k)}⌋` (`δ = (2 - p) / 4`),
the truncated estimator achieves error `O_p((2^K)^(1 - p/2) / n + 2^K / n^2 + n⁻¹)`. -/
private lemma lt_two_top_weighted_shells_bound {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    ∃ (C_sh N_th : ℝ), 0 < C_sh ∧ 2 ^ 48 ≤ N_th ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {n K n_H : ℕ},
        N_th ≤ (n : ℝ) → 1 ≤ K →
        (2 : ℝ) ^ K ≤ (2 ^ 40 : ℝ) * (n : ℝ) ^ (2 / p) →
        ∀ (φ : ℝ → ℝ) (S_H : (ι → ℝ) → ℝ) (A_H : QuantumAlgorithm ι ℝ ℝ)
          (F : Set (ι → ℝ)),
          A_H.numQueries ≤ n_H → 48 * n_H ≤ n / 2 →
          (∀ f ∈ F, (3 / 4 : ℝ) ≤ A_H.prob f {S_H f}) →
          (∀ f ∈ F,
            (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |φ (f x)| ^ p ≤ (2 : ℝ) ^ p) →
          minQueryErrorStd n
            (fun f : ι → ℝ ↦
              S_H f + meanSum (fun x ↦ φ (f x) - shellTail K (φ (f x)))) F ≤
            ENNReal.ofReal (C_sh * (((2 : ℝ) ^ K) ^ (1 - p / 2) / (n : ℝ) +
              (2 : ℝ) ^ K / (n : ℝ) ^ 2 + (n : ℝ)⁻¹)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = (2 - p) / 4 := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; linarith
  have hδ_lt : δ < 1 / 2 := by rw [hδ_def]; linarith
  obtain ⟨q_δ, hq_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-δ) := ⟨_, rfl⟩
  have hq_pos : 0 < q_δ := hq_def ▸ Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q_δ < 1 := hq_def ▸ Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q_pos : 0 < 1 - q_δ := by linarith
  obtain ⟨S_b, hSb_def⟩ : ∃ x : ℝ, x = 640 * ((1 - q_δ)⁻¹) ^ 2 + 192 := ⟨_, rfl⟩
  have hSb_pos : 0 < S_b := by rw [hSb_def]; positivity
  obtain ⟨c_p, hcp_def⟩ : ∃ x : ℝ, x = (4 * S_b)⁻¹ := ⟨_, rfl⟩
  have hcp_pos : 0 < c_p := by rw [hcp_def]; positivity
  obtain ⟨α₁, hα₁_def⟩ : ∃ x : ℝ, x = 1 - p / 2 - δ := ⟨_, rfl⟩
  have hα₁_pos : 0 < α₁ := by rw [hα₁_def, hδ_def]; linarith
  obtain ⟨q₁, hq₁_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-α₁) := ⟨_, rfl⟩
  have hq₁_pos : 0 < q₁ := hq₁_def ▸ Real.rpow_pos_of_pos (by norm_num) _
  have hq₁_lt1 : q₁ < 1 :=
    hq₁_def ▸ Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨α₂, hα₂_def⟩ : ∃ x : ℝ, x = 1 - 2 * δ := ⟨_, rfl⟩
  have hα₂_pos : 0 < α₂ := by rw [hα₂_def, hδ_def]; linarith
  obtain ⟨q₂, hq₂_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-α₂) := ⟨_, rfl⟩
  have hq₂_pos : 0 < q₂ := hq₂_def ▸ Real.rpow_pos_of_pos (by norm_num) _
  have hq₂_lt1 : q₂ < 1 :=
    hq₂_def ▸ Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let N_th : ℝ := max (2 ^ 48 : ℝ) (((2 ^ 22 : ℝ) / c_p) ^ (2 : ℝ))
  let C_lin : ℝ := 4 * Real.pi * (2 : ℝ) ^ p * (2 / c_p) * (1 - q₁)⁻¹
  let C_quad : ℝ := 2 * Real.pi ^ 2 * (2 / c_p) ^ 2 * (1 - q₂)⁻¹
  let C_sh : ℝ := 262 / (2 * c_p) + C_lin + C_quad + 2 ^ 46
  refine ⟨C_sh, N_th, by dsimp [C_sh, C_lin, C_quad]; positivity, le_max_left _ _,
    fun {ι} _ _ {n K n_H} hn_th hK1 h2K_bound φ S_H A_H F hAH_n hnH_le hAH_prob hmom ↦ ?_⟩
  have hn_big : (2 ^ 48 : ℝ) ≤ n := (le_max_left _ _).trans hn_th
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn_ge1 : (1 : ℝ) ≤ n := by linarith
  have hcp_n12 : (2 ^ 22 : ℝ) ≤ c_p * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : ((2 ^ 22 : ℝ) / c_p) ^ (2 : ℝ) ≤ n := (le_max_right _ _).trans hn_th
    have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
      div_le_iff₀ hcp_pos] at hpow
    linarith
  have hcp_n_ge4 : 4 ≤ c_p * (n : ℝ) := by
    have hn12_le_n : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    rw [Real.rpow_one] at hn12_le_n
    linarith [mul_le_mul_of_nonneg_left hn12_le_n (le_of_lt hcp_pos)]
  obtain ⟨M_0, hM0_def⟩ : ∃ m : ℕ, m = Nat.floor (c_p * n) := ⟨_, rfl⟩
  have hM0_ge1 : 1 ≤ M_0 :=
    hM0_def ▸ Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ c_p * n))
  have hM0_ge_real : c_p * (n : ℝ) / 2 ≤ M_0 := by
    have := Nat.lt_floor_add_one (c_p * (n : ℝ)); rw [hM0_def]; linarith
  have hM0_le : (M_0 : ℝ) ≤ c_p * n := hM0_def ▸ Nat.floor_le (by positivity)
  let w_k (k : ℕ) : ℝ := (2 : ℝ) ^ (-δ * ((K - k : ℕ) : ℝ))
  let M_k (k : ℕ) : ℕ := Nat.floor (c_p * (n : ℝ) * w_k k)
  let ν_k (k : ℕ) : ℕ := 40 + 8 * (K - k)
  have h2_neg_δK :
      (2 ^ 20 : ℝ)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ (2 : ℝ) ^ (-δ * (K : ℝ)) := by
    have hK_log : (K : ℝ) ≤ 40 + (2 / p) * Real.logb 2 (n : ℝ) := by
      have h1 : (K : ℝ) ≤ Real.logb 2 ((2 ^ 40 : ℝ) * (n : ℝ) ^ (2 / p)) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
        exact h2K_bound
      have h2 : Real.logb 2 ((2 ^ 40 : ℝ) * (n : ℝ) ^ (2 / p)) =
          40 + (2 / p) * Real.logb 2 (n : ℝ) := by
        rw [Real.logb_mul (by positivity) (by positivity),
          show (2 ^ 40 : ℝ) = (2 : ℝ) ^ (40 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
        ring
      linarith
    have hδ2p_le : δ * (2 / p) ≤ 1 / 2 := by
      rw [hδ_def]
      have h : (2 - p) / 4 * (2 / p) = (2 - p) / (2 * p) := by ring
      rw [h, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn_ge1
    have hexp_le : -20 + (-(1 : ℝ) / 2) * Real.logb 2 (n : ℝ) ≤ -δ * (K : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left hK_log (le_of_lt hδ_pos)
      have hm2 := mul_le_mul_of_nonneg_right hδ2p_le hlogn_nn
      linarith
    calc (2 ^ 20 : ℝ)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 2)
        = (2 : ℝ) ^ (-20 : ℝ) * ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (-(1 : ℝ) / 2) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos,
            Real.rpow_neg (by norm_num)]; norm_num
      _ = (2 : ℝ) ^ (-20 + (-(1 : ℝ) / 2) * Real.logb 2 (n : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
      _ ≤ (2 : ℝ) ^ (-δ * (K : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hcp_shell_ge4 : ∀ k ∈ Finset.Icc 1 K, 4 ≤ c_p * (n : ℝ) * w_k k := by
    intro k _
    have hle_w : (2 : ℝ) ^ (-δ * (K : ℝ)) ≤ w_k k := by
      dsimp [w_k]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hsub : ((K - k : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K k
      linarith [mul_le_mul_of_nonneg_left hsub (le_of_lt hδ_pos)]
    have hn_split : (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    calc (4 : ℝ) = (2 ^ 20 : ℝ)⁻¹ * (2 ^ 22 : ℝ) := by norm_num
      _ ≤ (2 ^ 20 : ℝ)⁻¹ * (c_p * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hcp_n12 (by positivity)
      _ = c_p * (n : ℝ) * ((2 ^ 20 : ℝ)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 2)) := by
          rw [← hn_split]; ring
      _ ≤ c_p * (n : ℝ) * (2 : ℝ) ^ (-δ * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left h2_neg_δK (by positivity)
      _ ≤ c_p * (n : ℝ) * w_k k := mul_le_mul_of_nonneg_left hle_w (by positivity)
  have hMk_ge1 : ∀ k ∈ Finset.Icc 1 K, 1 ≤ M_k k := fun k hk ↦
    Nat.le_floor (by exact_mod_cast (by linarith [hcp_shell_ge4 k hk] : (1 : ℝ) ≤ _))
  have hMk_ge_real :
      ∀ k ∈ Finset.Icc 1 K, c_p * (n : ℝ) * w_k k / 2 ≤ M_k k := fun k hk ↦ by
    have := Nat.lt_floor_add_one (c_p * (n : ℝ) * w_k k)
    have := hcp_shell_ge4 k hk
    dsimp [M_k]; linarith
  have hMk_le_real : ∀ k, (M_k k : ℝ) ≤ c_p * (n : ℝ) * w_k k := fun k ↦
    Nat.floor_le (by dsimp [w_k]; positivity)
  -- Query budget `N_alg ≤ n`:
  let N_alg : ℕ :=
    2 * (24 * n_H + 24 * (4 * M_0) + 2 * ∑ k ∈ Finset.Icc 1 K, ν_k k * (4 * M_k k))
  have hN_alg_le : N_alg ≤ n := by
    suffices hR : (N_alg : ℝ) ≤ n by exact_mod_cast hR
    have hshell_q : ∑ k ∈ Finset.Icc 1 K, (ν_k k : ℝ) * (M_k k : ℝ) ≤
        40 * c_p * (n : ℝ) * ((1 - q_δ)⁻¹) ^ 2 := by
      have hpt : ∀ k ∈ Finset.Icc 1 K,
          (ν_k k : ℝ) * (M_k k : ℝ) ≤
            40 * c_p * (n : ℝ) * (((K - k : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (K - k) := by
        intro k _
        have hν_le : (ν_k k : ℝ) ≤ 40 * (((K - k : ℕ) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show ν_k k ≤ 40 * ((K - k) + 1) by dsimp [ν_k]; omega)
        have hq_Kk : w_k k = q_δ ^ (K - k) := by
          dsimp [w_k]; rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        calc (ν_k k : ℝ) * (M_k k : ℝ)
            ≤ (ν_k k : ℝ) * (c_p * (n : ℝ) * w_k k) :=
              mul_le_mul_of_nonneg_left (hMk_le_real k) (by positivity)
          _ = c_p * (n : ℝ) * ((ν_k k : ℝ) * q_δ ^ (K - k)) := by rw [hq_Kk]; ring
          _ ≤ c_p * (n : ℝ) * (40 * (((K - k : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (K - k)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hν_le (by positivity)) (by positivity)
          _ = 40 * c_p * (n : ℝ) * (((K - k : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (K - k) := by ring
      calc ∑ k ∈ Finset.Icc 1 K, (ν_k k : ℝ) * (M_k k : ℝ)
          ≤ ∑ k ∈ Finset.Icc 1 K,
              40 * c_p * (n : ℝ) * ((((K - k : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (K - k)) :=
            Finset.sum_le_sum fun k hk ↦ (hpt k hk).trans_eq (by ring)
        _ = 40 * c_p * (n : ℝ) * ∑ d ∈ Finset.range K, ((d + 1 : ℕ) : ℝ) * q_δ ^ d := by
            rw [← Finset.mul_sum,
              sum_Icc_one_sub_eq_sum_range K (fun d ↦ ((d + 1 : ℕ) : ℝ) * q_δ ^ d)]
        _ ≤ 40 * c_p * (n : ℝ) * ((1 - q_δ)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_arith_geom_lt_one_le (le_of_lt hq_pos) hq_lt1 K)
              (by positivity)
    have hnH_real : (48 * n_H : ℝ) ≤ (n : ℝ) / 2 := by
      have : (48 * n_H : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnH_le
      have hdiv : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 2
      linarith
    have hcast_N : (N_alg : ℝ) = (48 * n_H : ℝ) + 192 * (M_0 : ℝ) +
        16 * ∑ k ∈ Finset.Icc 1 K, (ν_k k : ℝ) * (M_k k : ℝ) := by
      dsimp [N_alg]; push_cast
      have hs : ∑ x ∈ Finset.Icc 1 K, (ν_k x : ℝ) * (4 * (M_k x : ℝ)) =
          4 * ∑ x ∈ Finset.Icc 1 K, (ν_k x : ℝ) * (M_k x : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring
    rw [hcast_N]
    have h1 : 192 * (M_0 : ℝ) + 16 * ∑ k ∈ Finset.Icc 1 K, (ν_k k : ℝ) * (M_k k : ℝ) ≤
        S_b * (c_p * n) := by
      rw [hSb_def]
      have ht1 : 192 * (M_0 : ℝ) ≤ 192 * (c_p * n) :=
        mul_le_mul_of_nonneg_left hM0_le (by norm_num)
      have ht2 : 16 * ∑ k ∈ Finset.Icc 1 K, (ν_k k : ℝ) * (M_k k : ℝ) ≤
          640 * ((1 - q_δ)⁻¹) ^ 2 * (c_p * n) := by linarith
      linarith
    have hSb_cp : S_b * c_p = 1 / 4 := by
      rw [hcp_def]; field_simp [ne_of_gt hSb_pos]
    calc (48 * n_H : ℝ) + 192 * (M_0 : ℝ) +
          16 * ∑ k ∈ Finset.Icc 1 K, (ν_k k : ℝ) * (M_k k : ℝ)
        ≤ (n : ℝ) / 2 + S_b * (c_p * n) := by linarith
      _ = (n : ℝ) / 2 + (S_b * c_p) * n := by ring
      _ = (n : ℝ) / 2 + (1 / 4 : ℝ) * n := by rw [hSb_cp]
      _ ≤ n := by linarith
  let V_k (k : ℕ) : ℝ := (2 : ℝ) ^ p * (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ (2 - p)
  have hchern : Real.exp (-(24 : ℝ) / 8) + Real.exp (-(24 : ℝ) / 8) +
      2 * ∑ k ∈ Finset.Icc 1 K, Real.exp (-(ν_k k : ℝ) / 8) ≤ 1 / 4 := by
    linarith [exp_neg_24_div_8_le, two_mul_sum_exp_chernoff_top_le K]
  have hcomb := minQueryErrorStd_heavy_plus_shellTrunc_le (ι := ι) φ F K
    S_H A_H n_H 24 M_0 24 (4 * n) M_k ν_k V_k
    hAH_n hAH_prob (by norm_num) hM0_ge1 (by norm_num) hMk_ge1
    (fun k _ ↦ by dsimp [ν_k]; omega)
    (fun k hk f hf ↦ two_pow_mul_meanSum_shellPos_le_of_sum_le hp1 (Finset.mem_Icc.mp hk).1
      (hmom f hf))
    (fun k hk f hf ↦ two_pow_mul_meanSum_shellNeg_le_of_sum_le hp1 (Finset.mem_Icc.mp hk).1
      (hmom f hf))
    hchern
  -- Bound the BHMT sum by `C_sh * (((2^K)^(1 - p/2) / n) + (2^K / n^2) + n⁻¹)`:
  have hcore_le : (262 : ℝ) / (4 * M_0) ≤ (262 / (2 * c_p)) * (n : ℝ)⁻¹ := by
    calc (262 : ℝ) / (4 * M_0) ≤ 262 / (4 * (c_p * (n : ℝ) / 2)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = (262 / (2 * c_p)) * (n : ℝ)⁻¹ := by
          field_simp [ne_of_gt hcp_pos, ne_of_gt hn_pos]; ring
  have hlin_sum : 2 * ∑ k ∈ Finset.Icc 1 K, 2 * Real.pi * Real.sqrt (V_k k) / M_k k ≤
      C_lin * (((2 : ℝ) ^ K) ^ (1 - p / 2) / (n : ℝ)) := by
    have hpt : ∀ k ∈ Finset.Icc 1 K,
        2 * Real.pi * Real.sqrt (V_k k) / M_k k ≤
          2 * Real.pi * (2 : ℝ) ^ p * (2 / c_p) *
            (((2 : ℝ) ^ K) ^ (1 - p / 2) / (n : ℝ)) * q₁ ^ (K - k) := by
      intro k hk
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      have hsqrt_V : Real.sqrt (V_k k) =
          (2 : ℝ) ^ p * (2 : ℝ) ^ ((1 - p / 2) * (k : ℝ)) := by
        dsimp [V_k]
        rw [Real.sqrt_mul (by positivity), ← sq ((2 : ℝ) ^ p), Real.sqrt_sq (by positivity),
          Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num)]
        congr 2; ring
      have h2_split : (2 : ℝ) ^ ((1 - p / 2) * (k : ℝ)) / w_k k =
          ((2 : ℝ) ^ K) ^ (1 - p / 2) * q₁ ^ (K - k) := by
        dsimp [w_k]
        rw [← Real.rpow_sub (by norm_num), ← Real.rpow_natCast (2 : ℝ) K,
          ← Real.rpow_mul (by norm_num), hq₁_def, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; rw [hα₁_def, Nat.cast_sub hkK]; ring
      calc 2 * Real.pi * Real.sqrt (V_k k) / M_k k
          ≤ 2 * Real.pi * Real.sqrt (V_k k) / (c_p * (n : ℝ) * w_k k / 2) :=
            div_le_div_of_nonneg_left (by dsimp [V_k]; positivity) (by dsimp [w_k]; positivity)
              (hMk_ge_real k hk)
        _ = 2 * Real.pi * (2 : ℝ) ^ p * (2 / c_p) * (n : ℝ)⁻¹ *
              ((2 : ℝ) ^ ((1 - p / 2) * (k : ℝ)) / w_k k) := by
            rw [hsqrt_V]; field_simp [ne_of_gt hcp_pos, ne_of_gt hn_pos,
              show w_k k ≠ 0 from ne_of_gt (by dsimp [w_k]; positivity)]
        _ = 2 * Real.pi * (2 : ℝ) ^ p * (2 / c_p) *
              (((2 : ℝ) ^ K) ^ (1 - p / 2) / (n : ℝ)) * q₁ ^ (K - k) := by
            rw [h2_split, div_eq_mul_inv]; ring
    calc 2 * ∑ k ∈ Finset.Icc 1 K, 2 * Real.pi * Real.sqrt (V_k k) / M_k k
        ≤ 2 * ∑ k ∈ Finset.Icc 1 K,
            2 * Real.pi * (2 : ℝ) ^ p * (2 / c_p) *
              (((2 : ℝ) ^ K) ^ (1 - p / 2) / (n : ℝ)) * q₁ ^ (K - k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num)
      _ = 4 * Real.pi * (2 : ℝ) ^ p * (2 / c_p) *
            (((2 : ℝ) ^ K) ^ (1 - p / 2) / (n : ℝ)) * ∑ d ∈ Finset.range K, q₁ ^ d := by
          rw [← Finset.mul_sum, sum_Icc_one_sub_eq_sum_range K (fun d ↦ q₁ ^ d)]; ring
      _ ≤ 4 * Real.pi * (2 : ℝ) ^ p * (2 / c_p) *
            (((2 : ℝ) ^ K) ^ (1 - p / 2) / (n : ℝ)) * (1 - q₁)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (sum_geom_lt_one_le (le_of_lt hq₁_pos) hq₁_lt1 K) (by positivity)
      _ = C_lin * (((2 : ℝ) ^ K) ^ (1 - p / 2) / (n : ℝ)) := by dsimp [C_lin]; ring
  have hquad_sum : 2 * ∑ k ∈ Finset.Icc 1 K, Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 ≤
      C_quad * ((2 : ℝ) ^ K / (n : ℝ) ^ 2) := by
    have hpt : ∀ k ∈ Finset.Icc 1 K,
        Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 ≤
          Real.pi ^ 2 * (2 / c_p) ^ 2 * ((2 : ℝ) ^ K / (n : ℝ) ^ 2) * q₂ ^ (K - k) := by
      intro k hk
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      have h2_split : (2 : ℝ) ^ k / (w_k k) ^ 2 = (2 : ℝ) ^ K * q₂ ^ (K - k) := by
        dsimp [w_k]
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (2 : ℝ) K,
          sq ((2 : ℝ) ^ (-δ * ((K - k : ℕ) : ℝ))), ← Real.rpow_add (by norm_num),
          ← Real.rpow_sub (by norm_num), hq₂_def, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; rw [hα₂_def, Nat.cast_sub hkK]; ring
      calc Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2
          ≤ Real.pi ^ 2 * (2 : ℝ) ^ k / (c_p * (n : ℝ) * w_k k / 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by dsimp [w_k]; positivity)
              (pow_le_pow_left₀ (by dsimp [w_k]; positivity) (hMk_ge_real k hk) 2)
        _ = Real.pi ^ 2 * (2 / c_p) ^ 2 * ((n : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ k / (w_k k) ^ 2) := by
            field_simp [ne_of_gt hcp_pos, ne_of_gt hn_pos,
              show w_k k ≠ 0 from ne_of_gt (by dsimp [w_k]; positivity)]
        _ = Real.pi ^ 2 * (2 / c_p) ^ 2 * ((2 : ℝ) ^ K / (n : ℝ) ^ 2) * q₂ ^ (K - k) := by
            rw [h2_split]; ring
    calc 2 * ∑ k ∈ Finset.Icc 1 K, Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2
        ≤ 2 * ∑ k ∈ Finset.Icc 1 K,
            Real.pi ^ 2 * (2 / c_p) ^ 2 * ((2 : ℝ) ^ K / (n : ℝ) ^ 2) * q₂ ^ (K - k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num)
      _ = 2 * Real.pi ^ 2 * (2 / c_p) ^ 2 * ((2 : ℝ) ^ K / (n : ℝ) ^ 2) *
            ∑ d ∈ Finset.range K, q₂ ^ d := by
          rw [← Finset.mul_sum, sum_Icc_one_sub_eq_sum_range K (fun d ↦ q₂ ^ d)]; ring
      _ ≤ 2 * Real.pi ^ 2 * (2 / c_p) ^ 2 * ((2 : ℝ) ^ K / (n : ℝ) ^ 2) * (1 - q₂)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (sum_geom_lt_one_le (le_of_lt hq₂_pos) hq₂_lt1 K) (by positivity)
      _ = C_quad * ((2 : ℝ) ^ K / (n : ℝ) ^ 2) := by dsimp [C_quad]; ring
  have hdisc_sum : 2 * ∑ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ k * (2 : ℝ) ^ (-((4 * n : ℕ) : ℝ)) ≤ (2 ^ 46 : ℝ) * (n : ℝ)⁻¹ := by
    have h2p_le2 : 2 / p ≤ 2 := (div_le_iff₀ hp_pos).mpr (by linarith)
    have hn_2p_le_n2 : (n : ℝ) ^ (2 / p) ≤ (n : ℝ) ^ 2 := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 h2p_le2
    have h2K_le_n2 : (2 : ℝ) ^ K ≤ (2 ^ 40 : ℝ) * (n : ℝ) ^ 2 :=
      h2K_bound.trans (mul_le_mul_of_nonneg_left hn_2p_le_n2 (by positivity))
    have hK_le_n : (K : ℝ) ≤ n := by
      have h1 : (K : ℝ) ≤ Real.logb 2 ((2 ^ 40 : ℝ) * (n : ℝ) ^ 2) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
        exact h2K_le_n2
      have h2 : Real.logb 2 ((2 ^ 40 : ℝ) * (n : ℝ) ^ 2) = 40 + 2 * Real.logb 2 (n : ℝ) := by
        rw [Real.logb_mul (by positivity) (by positivity),
          show (2 ^ 40 : ℝ) = (2 : ℝ) ^ (40 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), Real.logb_pow]
        ring
      have h3 : Real.logb 2 (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have hrew : (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
        conv_lhs => rw [hrew]
        rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (logb_two_le_self (by positivity)) (by norm_num)
      have hn12_ge : (2 ^ 24 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have hp48 := Real.rpow_le_rpow (by positivity) hn_big (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [show (2 ^ 48 : ℝ) = (2 : ℝ) ^ (48 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)] at hp48
        norm_num at hp48 ⊢; exact hp48
      have hn_eq : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hsq : 5 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) := by
        calc 5 * (n : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (n : ℝ) := hn_eq.symm
      have h40_le : (40 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by linarith
      calc (K : ℝ) ≤ 40 + 2 * Real.logb 2 (n : ℝ) := by linarith
        _ ≤ 40 + 2 * (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by linarith
        _ ≤ 5 * (n : ℝ) ^ ((1 : ℝ) / 2) := by linarith
        _ ≤ n := hsq
    have hcard_Icc : ((Finset.Icc 1 K).card : ℝ) ≤ n := by
      have hc : (Finset.Icc 1 K).card ≤ K := by simp
      exact (by exact_mod_cast hc : ((Finset.Icc 1 K).card : ℝ) ≤ K).trans hK_le_n
    have hn_lt_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
    have h2neg4n : (2 : ℝ) ^ (-((4 * n : ℕ) : ℝ)) ≤ ((n : ℝ)⁻¹) ^ 4 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_comm 4 n, pow_mul, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hn_pos hn_lt_2n) 4
    have hpt : ∀ k ∈ Finset.Icc 1 K,
        (2 : ℝ) ^ k * (2 : ℝ) ^ (-((4 * n : ℕ) : ℝ)) ≤
          ((2 ^ 40 : ℝ) * (n : ℝ) ^ 2) * ((n : ℝ)⁻¹) ^ 4 := by
      intro k hk
      have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
      have h2k : (2 : ℝ) ^ k ≤ (2 ^ 40 : ℝ) * (n : ℝ) ^ 2 :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le).trans h2K_le_n2
      exact mul_le_mul h2k h2neg4n (by positivity) (by positivity)
    have hcard_bd :
        2 * (((Finset.Icc 1 K).card : ℝ) *
            (((2 ^ 40 : ℝ) * (n : ℝ) ^ 2) * ((n : ℝ)⁻¹) ^ 4)) ≤
          2 * ((n : ℝ) * (((2 ^ 40 : ℝ) * (n : ℝ) ^ 2) * ((n : ℝ)⁻¹) ^ 4)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcard_Icc (by positivity)) (by norm_num)
    calc 2 * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (2 : ℝ) ^ (-((4 * n : ℕ) : ℝ))
        ≤ 2 * ∑ _ ∈ Finset.Icc 1 K, ((2 ^ 40 : ℝ) * (n : ℝ) ^ 2) * ((n : ℝ)⁻¹) ^ 4 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num)
      _ = 2 * (((Finset.Icc 1 K).card : ℝ) *
            (((2 ^ 40 : ℝ) * (n : ℝ) ^ 2) * ((n : ℝ)⁻¹) ^ 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((n : ℝ) * (((2 ^ 40 : ℝ) * (n : ℝ) ^ 2) * ((n : ℝ)⁻¹) ^ 4)) := hcard_bd
      _ = (2 ^ 41 : ℝ) * (n : ℝ)⁻¹ := by field_simp [ne_of_gt hn_pos]
      _ ≤ (2 ^ 46 : ℝ) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have herr_le : (262 : ℝ) / (4 * M_0) +
      2 * ∑ k ∈ Finset.Icc 1 K,
        (2 * Real.pi * Real.sqrt (V_k k) / M_k k +
          Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 +
          (2 : ℝ) ^ k * (2 : ℝ) ^ (-((4 * n : ℕ) : ℝ))) ≤
      C_sh * (((2 : ℝ) ^ K) ^ (1 - p / 2) / (n : ℝ) +
        (2 : ℝ) ^ K / (n : ℝ) ^ 2 + (n : ℝ)⁻¹) := by
    have hsplit : 2 * ∑ k ∈ Finset.Icc 1 K,
          (2 * Real.pi * Real.sqrt (V_k k) / M_k k +
            Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 +
            (2 : ℝ) ^ k * (2 : ℝ) ^ (-((4 * n : ℕ) : ℝ))) =
        (2 * ∑ k ∈ Finset.Icc 1 K, 2 * Real.pi * Real.sqrt (V_k k) / M_k k) +
        (2 * ∑ k ∈ Finset.Icc 1 K, Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2) +
        (2 * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (2 : ℝ) ^ (-((4 * n : ℕ) : ℝ))) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
    rw [hsplit]
    let X₁ : ℝ := ((2 : ℝ) ^ K) ^ (1 - p / 2) / (n : ℝ)
    let X₂ : ℝ := (2 : ℝ) ^ K / (n : ℝ) ^ 2
    let X₃ : ℝ := (n : ℝ)⁻¹
    have hX₁_nn : 0 ≤ X₁ := by dsimp [X₁]; positivity
    have hX₂_nn : 0 ≤ X₂ := by dsimp [X₂]; positivity
    have hX₃_nn : 0 ≤ X₃ := by dsimp [X₃]; positivity
    have hc1 : 0 ≤ 262 / (2 * c_p) := by positivity
    have hc2 : 0 ≤ C_lin := by dsimp [C_lin]; positivity
    have hc3 : 0 ≤ C_quad := by dsimp [C_quad]; positivity
    dsimp [C_sh]
    change _ ≤ (262 / (2 * c_p) + C_lin + C_quad + 2 ^ 46) * (X₁ + X₂ + X₃)
    calc (262 : ℝ) / (4 * M_0) +
          (2 * ∑ k ∈ Finset.Icc 1 K, 2 * Real.pi * Real.sqrt (V_k k) / M_k k +
            2 * ∑ k ∈ Finset.Icc 1 K, Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 +
            2 * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (2 : ℝ) ^ (-((4 * n : ℕ) : ℝ)))
        ≤ (262 / (2 * c_p)) * X₃ + (C_lin * X₁ + C_quad * X₂ + (2 ^ 46 : ℝ) * X₃) := by
          linarith [hcore_le, hlin_sum, hquad_sum, hdisc_sum]
      _ ≤ (262 / (2 * c_p) + C_lin + C_quad + 2 ^ 46) * (X₁ + X₂ + X₃) := by
          have h1 : (262 / (2 * c_p)) * X₃ ≤ (262 / (2 * c_p)) * (X₁ + X₂ + X₃) :=
            mul_le_mul_of_nonneg_left (by linarith) hc1
          have h2 : C_lin * X₁ ≤ C_lin * (X₁ + X₂ + X₃) :=
            mul_le_mul_of_nonneg_left (by linarith) hc2
          have h3 : C_quad * X₂ ≤ C_quad * (X₁ + X₂ + X₃) :=
            mul_le_mul_of_nonneg_left (by linarith) hc3
          have h4 : (2 ^ 46 : ℝ) * X₃ ≤ (2 ^ 46 : ℝ) * (X₁ + X₂ + X₃) :=
            mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
          linarith
  rw [minQueryErrorStd_def]
  refine (minQueryError_antitone_queries hN_alg_le _ _ _).trans ?_
  rw [← minQueryErrorStd_def]
  exact hcomb.trans (ENNReal.ofReal_le_ofReal herr_le)

end RegimeLtTwo

end QuantumQuery

public section

namespace QuantumQuery

section RegimeLtTwo

/-- Optimal quantum query error upper bound for normalized mean summation on `discreteLpBall p`
in the subquadratic regime $1 \le p < 2$ and $2 < n$. -/
theorem minQueryErrorStd_meanSum_discreteLpBall_le_of_lt_two.{u}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type u) [Fintype ι] [Nonempty ι] {n : ℕ}, 2 < n →
      minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p) ≤
        ENNReal.ofReal (C *
          min ((n : ℝ) ^ (-2 * (1 - 1 / p.toReal)))
            ((n : ℝ) ^ (-2 / p.toReal) * (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1)) *
          (max (Real.logb 2 ((n : ℝ) / Real.sqrt (Fintype.card ι : ℝ))) 1) ^
            (2 / p.toReal - 1)) := by
  have hptop : p ≠ ⊤ := ne_of_lt (lt_trans hp2 (by norm_num : (2 : ℝ≥0∞) < ⊤))
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp1
  have hp_lt2 : p.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hptop (by norm_num)).mpr hp2
  have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp_ge1
  have h2p_gt1 : 1 < 2 / p.toReal := (one_lt_div hp_pos).mpr hp_lt2
  obtain ⟨C_sh, N_th, hCsh_pos, hNth_ge, hshells_lem⟩ :=
    lt_two_top_weighted_shells_bound hp_ge1 hp_lt2
  let c₀ : ℝ := (2 ^ 44 : ℝ)⁻¹
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let C_tot : ℝ := max (N_th ^ 2 * c₀⁻¹) ((2 ^ 44 : ℝ) + C_sh * (2 ^ 50 : ℝ))
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C_tot, hCtot_pos, fun ι _ _ {n} _ ↦ ?_⟩
  let N := Fintype.card ι
  by_cases hN_le_n : N ≤ n
  · -- Classical deterministic threshold `N ≤ n`: exact zero error
    rw [minQueryErrorStd_meanSum_discreteLpBall_eq_zero_of_card_le hp1 hN_le_n]
    exact bot_le
  · push Not at hN_le_n
    have hn_le_N : n ≤ N := le_of_lt hN_le_n
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
    let R_min : ℝ :=
      min ((n : ℝ) ^ (-2 * (1 - 1 / p.toReal)))
        ((n : ℝ) ^ (-2 / p.toReal) * (N : ℝ) ^ (2 / p.toReal - 1))
    let L_log : ℝ :=
      (max (Real.logb 2 ((n : ℝ) / Real.sqrt (N : ℝ))) 1) ^ (2 / p.toReal - 1)
    have hL_ge1 : 1 ≤ L_log :=
      Real.one_le_rpow (le_max_right _ _) (by linarith)
    have hRmin_pos : 0 < R_min := by dsimp [R_min]; positivity
    -- Helper comparing `R_min` with the two regime rates:
    by_cases hn_small : (n : ℝ) < N_th
    · -- Small `n < N_th`: zero-query fallback `≤ 1`
      have h1 : (1 : ℝ) ≤ C_tot * R_min * L_log := by
        have hmin_ge : (N_th ^ 2)⁻¹ ≤ R_min := by
          apply le_min
          · have hexp_ge : -2 ≤ -2 * (1 - 1 / p.toReal) := by
              have : 0 ≤ 1 / p.toReal := by positivity
              linarith
            calc (N_th ^ 2)⁻¹ = N_th ^ (-2 : ℝ) := by
                  rw [Real.rpow_neg (by positivity), Real.rpow_two]
              _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
                  Real.rpow_le_rpow_of_nonpos hn_pos (le_of_lt hn_small) (by norm_num)
              _ ≤ (n : ℝ) ^ (-2 * (1 - 1 / p.toReal)) :=
                  Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge
          · have hn_le_NR : (n : ℝ) ≤ N := by exact_mod_cast hn_le_N
            have hN_pow_ge : (n : ℝ) ^ (2 / p.toReal - 1) ≤ (N : ℝ) ^ (2 / p.toReal - 1) :=
              Real.rpow_le_rpow (le_of_lt hn_pos) hn_le_NR (by linarith)
            calc (N_th ^ 2)⁻¹ = N_th ^ (-1 : ℝ) * N_th ^ (-1 : ℝ) := by
                  rw [Real.rpow_neg_one, sq, mul_inv]
              _ ≤ 1 * (n : ℝ) ^ (-1 : ℝ) := mul_le_mul
                  (by rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ (by linarith))
                  (Real.rpow_le_rpow_of_nonpos hn_pos (le_of_lt hn_small) (by norm_num))
                  (by positivity) zero_le_one
              _ = (n : ℝ) ^ (-2 / p.toReal) * (n : ℝ) ^ (2 / p.toReal - 1) := by
                  rw [one_mul, ← Real.rpow_add hn_pos]; congr 1; ring
              _ ≤ (n : ℝ) ^ (-2 / p.toReal) * (N : ℝ) ^ (2 / p.toReal - 1) :=
                  mul_le_mul_of_nonneg_left hN_pow_ge (by positivity)
        have hC_ge : N_th ^ 2 ≤ C_tot := by
          have hc₀_inv_ge1 : 1 ≤ c₀⁻¹ := by dsimp [c₀]; norm_num
          calc N_th ^ 2 = N_th ^ 2 * 1 := (mul_one _).symm
            _ ≤ N_th ^ 2 * c₀⁻¹ := mul_le_mul_of_nonneg_left hc₀_inv_ge1 (by positivity)
            _ ≤ C_tot := le_max_left _ _
        calc (1 : ℝ) = N_th ^ 2 * (N_th ^ 2)⁻¹ * 1 := by
              rw [mul_inv_cancel₀ (by positivity), mul_one]
          _ ≤ C_tot * R_min * L_log :=
              mul_le_mul (mul_le_mul hC_ge hmin_ge (by positivity) (le_of_lt hCtot_pos))
                hL_ge1 zero_le_one (by positivity)
      exact (minQueryErrorStd_meanSum_discreteLpBall_le_one hp1 n).trans
        ((ENNReal.ofReal_one.symm).trans_le (ENNReal.ofReal_le_ofReal h1))
    · -- Large `n ≥ N_th`: split on `r := ⌊c₀ * n^2 / N⌋₊`
      push Not at hn_small
      have hn_big : (2 ^ 48 : ℝ) ≤ n := hNth_ge.trans hn_small
      let r : ℕ := Nat.floor (c₀ * (n : ℝ) ^ 2 / (N : ℝ))
      by_cases hr0 : r = 0
      · -- Case A (`r = 0`, so `c₀ * n^2 < N`): rate is `n^(-2 * (1 - 1 / p))`!
        have hc₀_lt : c₀ * (n : ℝ) ^ 2 < N :=
          (div_lt_one hN_pos).mp (Nat.floor_eq_zero.mp hr0)
        -- First relate `n^(-2 * (1 - 1 / p))` to `R_min`:
        have hrate_le_Rmin : (n : ℝ) ^ (-2 * (1 - 1 / p.toReal)) ≤ c₀⁻¹ * R_min := by
          dsimp [R_min]
          rcases min_cases ((n : ℝ) ^ (-2 * (1 - 1 / p.toReal)))
            ((n : ℝ) ^ (-2 / p.toReal) * (N : ℝ) ^ (2 / p.toReal - 1)) with
            ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin]
            have hc₀_inv_ge1 : 1 ≤ c₀⁻¹ := by dsimp [c₀]; norm_num
            calc (n : ℝ) ^ (-2 * (1 - 1 / p.toReal))
                = 1 * (n : ℝ) ^ (-2 * (1 - 1 / p.toReal)) := (one_mul _).symm
              _ ≤ c₀⁻¹ * (n : ℝ) ^ (-2 * (1 - 1 / p.toReal)) :=
                  mul_le_mul_of_nonneg_right hc₀_inv_ge1 (by positivity)
          · rw [hmin]
            have hN_gt : (c₀ * (n : ℝ) ^ 2) ^ (2 / p.toReal - 1) ≤
                (N : ℝ) ^ (2 / p.toReal - 1) :=
              Real.rpow_le_rpow (by positivity) (le_of_lt hc₀_lt) (by linarith)
            have hc₀_pow : c₀ ≤ c₀ ^ (2 / p.toReal - 1) := by
              have hexp_le1 : 2 / p.toReal - 1 ≤ 1 := by
                have : 2 / p.toReal ≤ 2 := (div_le_iff₀ hp_pos).mpr (by linarith)
                linarith
              calc c₀ = c₀ ^ (1 : ℝ) := (Real.rpow_one c₀).symm
                _ ≤ c₀ ^ (2 / p.toReal - 1) :=
                    Real.rpow_le_rpow_of_exponent_ge hc₀_pos (by dsimp [c₀]; norm_num) hexp_le1
            have hn_alg : (n : ℝ) ^ (-2 / p.toReal) * ((n : ℝ) ^ 2) ^ (2 / p.toReal - 1) =
                (n : ℝ) ^ (-2 * (1 - 1 / p.toReal)) := by
              rw [← Real.rpow_two, ← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_add hn_pos]
              congr 1; ring
            have hmul : c₀ * (n : ℝ) ^ (-2 * (1 - 1 / p.toReal)) ≤
                (n : ℝ) ^ (-2 / p.toReal) * (N : ℝ) ^ (2 / p.toReal - 1) := by
              calc c₀ * (n : ℝ) ^ (-2 * (1 - 1 / p.toReal))
                  ≤ c₀ ^ (2 / p.toReal - 1) *
                      ((n : ℝ) ^ (-2 / p.toReal) * ((n : ℝ) ^ 2) ^ (2 / p.toReal - 1)) := by
                    rw [hn_alg]
                    exact mul_le_mul_of_nonneg_right hc₀_pow (by positivity)
                _ = (n : ℝ) ^ (-2 / p.toReal) * (c₀ * (n : ℝ) ^ 2) ^ (2 / p.toReal - 1) := by
                    rw [Real.mul_rpow (le_of_lt hc₀_pos) (by positivity)]; ring
                _ ≤ (n : ℝ) ^ (-2 / p.toReal) * (N : ℝ) ^ (2 / p.toReal - 1) :=
                    mul_le_mul_of_nonneg_left hN_gt (by positivity)
            calc (n : ℝ) ^ (-2 * (1 - 1 / p.toReal))
                = c₀⁻¹ * (c₀ * (n : ℝ) ^ (-2 * (1 - 1 / p.toReal))) := by
                  rw [inv_mul_cancel_left₀ (ne_of_gt hc₀_pos)]
              _ ≤ c₀⁻¹ * ((n : ℝ) ^ (-2 / p.toReal) * (N : ℝ) ^ (2 / p.toReal - 1)) :=
                  mul_le_mul_of_nonneg_left hmul (by positivity)
        -- Subcase `p = 1`: `n^(-2 * (1 - 1)) = 1`, so zero-query fallback `≤ 1` suffices!
        by_cases hp_eq1 : p = 1
        · subst hp_eq1
          have h1 : (1 : ℝ) ≤ C_tot * R_min * L_log := by
            have hr1 : (1 : ℝ) ≤ c₀⁻¹ * R_min := by
              simpa using hrate_le_Rmin
            have hC_ge : c₀⁻¹ ≤ C_tot := by
              have hNth_sq_ge1 : (1 : ℝ) ≤ N_th ^ 2 := by nlinarith [hNth_ge]
              calc c₀⁻¹ = 1 * c₀⁻¹ := (one_mul _).symm
                _ ≤ N_th ^ 2 * c₀⁻¹ := mul_le_mul_of_nonneg_right hNth_sq_ge1 (by positivity)
                _ ≤ C_tot := le_max_left _ _
            calc (1 : ℝ) ≤ (c₀⁻¹ * R_min) * 1 := by linarith
              _ ≤ (C_tot * R_min) * L_log :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hC_ge (le_of_lt hRmin_pos))
                    hL_ge1 (by positivity) (by positivity)
              _ = C_tot * R_min * L_log := by ring
          exact (minQueryErrorStd_meanSum_discreteLpBall_le_one le_rfl n).trans
            ((ENNReal.ofReal_one.symm).trans_le (ENNReal.ofReal_le_ofReal h1))
        · -- Subcase `1 < p < 2`: truncate at `B_cut = n ^ (2 / p)` with `φ = id`
          have hp_gt1 : 1 < p.toReal := by
            have hp_lt : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp_eq1)
            simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp_lt
          let B_cut : ℝ := (n : ℝ) ^ (2 / p.toReal)
          have hB_ge2 : 2 ≤ B_cut := by
            dsimp [B_cut]
            have hn2R : (2 : ℝ) ≤ n := by linarith
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hn2R zero_le_one
              _ ≤ (n : ℝ) ^ (2 / p.toReal) :=
                  Real.rpow_le_rpow_of_exponent_le hn_ge1 (le_of_lt h2p_gt1)
          let K : ℕ := max 1 (Nat.ceil (Real.logb 2 B_cut))
          have hK1 : 1 ≤ K := le_max_left _ _
          have hlogB_ge1 : 1 ≤ Real.logb 2 B_cut := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
            norm_num; exact hB_ge2
          have hK_eq : K = Nat.ceil (Real.logb 2 B_cut) :=
            max_eq_right (Nat.ceil_pos.mpr (by linarith))
          have hK_ge : Real.logb 2 B_cut ≤ K := hK_eq ▸ Nat.le_ceil _
          have hK_le : (K : ℝ) ≤ Real.logb 2 B_cut + 1 :=
            hK_eq ▸ (Nat.ceil_lt_add_one (by linarith)).le
          have h2K_ge : B_cut ≤ (2 : ℝ) ^ K := by
            rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
            exact hK_ge
          have h2K_le : (2 : ℝ) ^ K ≤ 2 * B_cut := by
            rw [← Real.rpow_natCast]
            calc (2 : ℝ) ^ (K : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 B_cut + 1) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
              _ = 2 * B_cut := by
                  rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm,
                    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
          have h2K_bound : (2 : ℝ) ^ K ≤ (2 ^ 40 : ℝ) * (n : ℝ) ^ (2 / p.toReal) := by
            have hpos_B : (0 : ℝ) < (n : ℝ) ^ (2 / p.toReal) := by positivity
            dsimp [B_cut] at h2K_le; linarith
          have hmom : ∀ f ∈ discreteLpBall (ι := ι) p,
              (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p.toReal ≤
                (2 : ℝ) ^ p.toReal :=
            fun f hf ↦ (meanSum_abs_rpow_le_one hp1 hptop hf).trans
              (Real.one_le_rpow (by norm_num) (le_of_lt hp_pos))
          have hsh := hshells_lem hn_small hK1 h2K_bound id (fun _ ↦ 0) (zeroMeanAlg ι)
            (discreteLpBall p) (zeroMeanAlg_numQueries ι) (by omega)
            (fun f _ ↦ zeroMeanAlg_prob ι f) hmom
          -- Deterministic tail bound `≤ n^(-2 * (1 - 1 / p))`:
          let E_A : ℝ := (n : ℝ) ^ (-2 * (1 - 1 / p.toReal))
          have hEA_pos : 0 < E_A := by dsimp [E_A]; positivity
          have htail : ∀ f ∈ discreteLpBall (ι := ι) p,
              dist (meanSum f) (0 + meanSum (fun x ↦ f x - shellTail K (f x))) ≤ E_A := by
            intro f hf
            rw [Real.dist_eq, zero_add]
            have hdiff : meanSum f - meanSum (fun x ↦ f x - shellTail K (f x)) =
                meanSum (fun x ↦ shellTail K (f x)) := by
              change meanSum f - meanSum (f - fun x ↦ shellTail K (f x)) = _
              rw [meanSum_sub]; ring
            rw [hdiff]
            calc |meanSum (fun x ↦ shellTail K (f x))|
                ≤ ((2 : ℝ) ^ K) ^ (1 - p.toReal) := abs_meanSum_shellTail_le hp1 hptop K hf
              _ ≤ B_cut ^ (1 - p.toReal) :=
                  Real.rpow_le_rpow_of_nonpos (by linarith) h2K_ge (by linarith)
              _ = E_A := by
                  dsimp [B_cut, E_A]
                  rw [← Real.rpow_mul (le_of_lt hn_pos)]
                  congr 1; field_simp [ne_of_gt hp_pos]; ring
          -- Bound `(2^K)^(1 - p/2) / n + 2^K / n^2 + n⁻¹` by `8 * E_A`:
          have hterms_le : ((2 : ℝ) ^ K) ^ (1 - p.toReal / 2) / (n : ℝ) +
              (2 : ℝ) ^ K / (n : ℝ) ^ 2 + (n : ℝ)⁻¹ ≤ 8 * E_A := by
            have ht1 : ((2 : ℝ) ^ K) ^ (1 - p.toReal / 2) / (n : ℝ) ≤ 2 * E_A := by
              calc ((2 : ℝ) ^ K) ^ (1 - p.toReal / 2) / (n : ℝ)
                  ≤ (2 * B_cut) ^ (1 - p.toReal / 2) / (n : ℝ) :=
                    div_le_div_of_nonneg_right
                      (Real.rpow_le_rpow (by positivity) h2K_le (by linarith)) (by positivity)
                _ ≤ 2 * (B_cut ^ (1 - p.toReal / 2) / (n : ℝ)) := by
                    rw [Real.mul_rpow (by norm_num) (by linarith), mul_div_assoc]
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    calc (2 : ℝ) ^ (1 - p.toReal / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                      _ = 2 := Real.rpow_one 2
                _ = 2 * E_A := by
                    congr 1; dsimp [B_cut, E_A]
                    rw [← Real.rpow_mul (le_of_lt hn_pos), div_eq_mul_inv, ← Real.rpow_neg_one,
                      ← Real.rpow_add hn_pos]
                    congr 1; field_simp [ne_of_gt hp_pos]; ring
            have ht2 : (2 : ℝ) ^ K / (n : ℝ) ^ 2 ≤ 2 * E_A := by
              calc (2 : ℝ) ^ K / (n : ℝ) ^ 2 ≤ 2 * B_cut / (n : ℝ) ^ 2 :=
                    div_le_div_of_nonneg_right h2K_le (by positivity)
                _ = 2 * E_A := by
                    rw [mul_div_assoc]; congr 1
                    dsimp [B_cut, E_A]
                    rw [div_eq_mul_inv, ← Real.rpow_two (n : ℝ),
                      ← Real.rpow_neg (le_of_lt hn_pos), ← Real.rpow_add hn_pos]
                    congr 1; ring
            have ht3 : (n : ℝ)⁻¹ ≤ E_A := by
              rw [← Real.rpow_neg_one]
              dsimp [E_A]
              refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
              have : (1 : ℝ) / 2 < 1 / p.toReal :=
                div_lt_div_of_pos_left zero_lt_one hp_pos hp_lt2
              linarith
            linarith
          have hpert := minQueryError_perturbation n (meanSum (ι := ι))
            (fun f ↦ (0 : ℝ) + meanSum (fun x ↦ f x - shellTail K (f x)))
            (discreteLpBall p) (1 / 4) (le_of_lt hEA_pos) htail
          rw [← minQueryErrorStd_def, ← minQueryErrorStd_def] at hpert
          calc minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p)
              ≤ ENNReal.ofReal (C_sh * (((2 : ℝ) ^ K) ^ (1 - p.toReal / 2) / (n : ℝ) +
                  (2 : ℝ) ^ K / (n : ℝ) ^ 2 + (n : ℝ)⁻¹)) + ENNReal.ofReal E_A :=
                hpert.trans (add_le_add hsh le_rfl)
            _ ≤ ENNReal.ofReal (C_tot * R_min * L_log) := by
                rw [← ENNReal.ofReal_add (by positivity) (le_of_lt hEA_pos)]
                apply ENNReal.ofReal_le_ofReal
                have hsum_EA : C_sh * (((2 : ℝ) ^ K) ^ (1 - p.toReal / 2) / (n : ℝ) +
                    (2 : ℝ) ^ K / (n : ℝ) ^ 2 + (n : ℝ)⁻¹) + E_A ≤
                    (1 + 8 * C_sh) * E_A := by nlinarith [hCsh_pos, hterms_le]
                have hc_prod : (1 + 8 * C_sh) * c₀⁻¹ ≤ C_tot := by
                  have hc₀_inv_eq : c₀⁻¹ = (2 ^ 44 : ℝ) := by dsimp [c₀]; norm_num
                  have hle2 : (1 + 8 * C_sh) * (2 ^ 44 : ℝ) ≤
                      (2 ^ 44 : ℝ) + C_sh * (2 ^ 50 : ℝ) := by linarith [hCsh_pos]
                  calc (1 + 8 * C_sh) * c₀⁻¹
                      = (1 + 8 * C_sh) * (2 ^ 44 : ℝ) := by rw [hc₀_inv_eq]
                    _ ≤ (2 ^ 44 : ℝ) + C_sh * (2 ^ 50 : ℝ) := hle2
                    _ ≤ C_tot := le_max_right _ _
                calc C_sh * (((2 : ℝ) ^ K) ^ (1 - p.toReal / 2) / (n : ℝ) +
                      (2 : ℝ) ^ K / (n : ℝ) ^ 2 + (n : ℝ)⁻¹) + E_A
                    ≤ (1 + 8 * C_sh) * E_A := hsum_EA
                  _ ≤ (1 + 8 * C_sh) * (c₀⁻¹ * R_min) :=
                      mul_le_mul_of_nonneg_left hrate_le_Rmin (by positivity)
                  _ = ((1 + 8 * C_sh) * c₀⁻¹) * R_min := by ring
                  _ ≤ (C_tot * R_min) * 1 := by
                      rw [mul_one]
                      exact mul_le_mul_of_nonneg_right hc_prod (le_of_lt hRmin_pos)
                  _ ≤ (C_tot * R_min) * L_log :=
                      mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
                  _ = C_tot * R_min * L_log := by ring
      · -- Case B (`1 ≤ r`, so `c₀ * n^2 ≥ N` and `n < N`):
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
        have hN_le_cn2 : (N : ℝ) ≤ c₀ * (n : ℝ) ^ 2 := by
          have h1 : (1 : ℝ) ≤ c₀ * (n : ℝ) ^ 2 / (N : ℝ) := by
            have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
            exact hr_ge1.trans (Nat.floor_le (by positivity))
          exact (one_le_div hN_pos).mp h1
        have hr_le_real : (r : ℝ) ≤ c₀ * (n : ℝ) ^ 2 / (N : ℝ) :=
          Nat.floor_le (by positivity)
        have hhalf_le_r : c₀ * (n : ℝ) ^ 2 / (2 * (N : ℝ)) ≤ (r : ℝ) := by
          have hlt := Nat.lt_floor_add_one (c₀ * (n : ℝ) ^ 2 / (N : ℝ))
          have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
          have h2r : c₀ * (n : ℝ) ^ 2 / (N : ℝ) ≤ 2 * (r : ℝ) := by
            change _ < (r : ℝ) + 1 at hlt; linarith
          calc c₀ * (n : ℝ) ^ 2 / (2 * (N : ℝ))
              = (c₀ * (n : ℝ) ^ 2 / (N : ℝ)) / 2 := by ring
            _ ≤ (2 * (r : ℝ)) / 2 := div_le_div_of_nonneg_right h2r (by norm_num)
            _ = r := by ring
        have hN_le_n2 : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hc₀_le1 : c₀ ≤ 1 := by dsimp [c₀]; norm_num
          calc (N : ℝ) ≤ c₀ * (n : ℝ) ^ 2 := hN_le_cn2
            _ ≤ 1 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hc₀_le1 (by positivity)
            _ = (n : ℝ) ^ 2 := one_mul _
        have hr_le_N : (r : ℝ) ≤ N := by
          have hn_le_NR : (n : ℝ) ≤ N := by exact_mod_cast hn_le_N
          calc (r : ℝ) ≤ c₀ * (n : ℝ) ^ 2 / (N : ℝ) := hr_le_real
            _ ≤ 1 * (N : ℝ) ^ 2 / (N : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pos)
                exact mul_le_mul (by dsimp [c₀]; norm_num)
                  (pow_le_pow_left₀ (le_of_lt hn_pos) hn_le_NR 2) (by positivity) zero_le_one
            _ = N := by field_simp [ne_of_gt hN_pos]
        let B_high : ℝ := 2 * ((N : ℝ) / (r : ℝ)) ^ (1 / p.toReal)
        have hB_ge2 : 2 ≤ B_high := by
          dsimp [B_high]
          have hNr_ge1 : 1 ≤ (N : ℝ) / (r : ℝ) := (one_le_div hr_pos).mpr hr_le_N
          have hpow_ge1 : 1 ≤ ((N : ℝ) / (r : ℝ)) ^ (1 / p.toReal) :=
            Real.one_le_rpow hNr_ge1 (by positivity)
          linarith
        have hcap_r : (Fintype.card ι : ℝ) * (B_high / 2) ^ (-p.toReal) ≤ r := by
          change (N : ℝ) * (2 * ((N : ℝ) / (r : ℝ)) ^ (1 / p.toReal) / 2) ^ (-p.toReal) ≤ r
          rw [show 2 * ((N : ℝ) / (r : ℝ)) ^ (1 / p.toReal) / 2 =
              ((N : ℝ) / (r : ℝ)) ^ (1 / p.toReal) by ring,
            ← Real.rpow_mul (by positivity),
            show (1 / p.toReal) * (-p.toReal) = -1 by field_simp [ne_of_gt hp_pos],
            Real.rpow_neg_one, inv_div]
          rw [mul_div_assoc', mul_div_cancel_left₀ _ (ne_of_gt hN_pos)]
        obtain ⟨S_H, A_H, φ_L, hAH_n, hAH_prob, hdisc, hφ_bd, hφ_mom⟩ :=
          heavy_light_discretized_split (ι := ι) hp1 hptop hB_ge2 (inv_pos.mpr hn_pos) r hcap_r
        let n_H : ℕ := 2048 * Nat.ceil (Real.sqrt ((max r 1 : ℝ) * Fintype.card ι)) + r
        have hnH_le : 48 * n_H ≤ n / 2 := by
          suffices hR : (48 * n_H : ℝ) ≤ (n : ℝ) / 2 - 1 by
            have hhalf : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
              have hmod : (n : ℕ) ≤ 2 * (n / 2) + 1 := by omega
              have hmodR : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hmod
              linarith
            exact_mod_cast hR.trans hhalf
          have hmax_r : (max r 1 : ℝ) = (r : ℝ) := by
            norm_cast; exact max_eq_left hr1
          have hrN_le : (r : ℝ) * (N : ℝ) ≤ ((2 ^ 22 : ℝ)⁻¹ * (n : ℝ)) ^ 2 := by
            calc (r : ℝ) * (N : ℝ)
                ≤ (c₀ * (n : ℝ) ^ 2 / (N : ℝ)) * (N : ℝ) :=
                  mul_le_mul_of_nonneg_right hr_le_real (le_of_lt hN_pos)
              _ = c₀ * (n : ℝ) ^ 2 := div_mul_cancel₀ _ (ne_of_gt hN_pos)
              _ = ((2 ^ 22 : ℝ)⁻¹ * (n : ℝ)) ^ 2 := by dsimp [c₀]; ring
          have hsqrt_le :
              Real.sqrt ((max r 1 : ℝ) * (N : ℝ)) ≤ (2 ^ 22 : ℝ)⁻¹ * (n : ℝ) := by
            rw [hmax_r]
            exact (Real.sqrt_le_sqrt hrN_le).trans_eq (Real.sqrt_sq (by positivity))
          have hceil_le : (Nat.ceil (Real.sqrt ((max r 1 : ℝ) * (N : ℝ))) : ℝ) ≤
              (2 ^ 21 : ℝ)⁻¹ * (n : ℝ) := by
            have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((max r 1 : ℝ) * (N : ℝ)))
            have h1_le : (1 : ℝ) ≤ (2 ^ 22 : ℝ)⁻¹ * (n : ℝ) := by
              have hc : (2 ^ 22 : ℝ) ≤ n := by linarith
              calc (1 : ℝ) = (2 ^ 22 : ℝ)⁻¹ * (2 ^ 22 : ℝ) := by norm_num
                _ ≤ (2 ^ 22 : ℝ)⁻¹ * (n : ℝ) := by gcongr
            linarith
          have hr_le_cn : (r : ℝ) ≤ c₀ * (n : ℝ) := by
            have hn_le_NR : (n : ℝ) ≤ N := by exact_mod_cast hn_le_N
            calc (r : ℝ) ≤ c₀ * (n : ℝ) ^ 2 / (N : ℝ) := hr_le_real
              _ = c₀ * (n : ℝ) * ((n : ℝ) / (N : ℝ)) := by ring
              _ ≤ c₀ * (n : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left ((div_le_one hN_pos).mpr hn_le_NR) (by positivity)
              _ = c₀ * (n : ℝ) := mul_one _
          have hnH_R : (n_H : ℝ) ≤ (2 ^ 10 : ℝ)⁻¹ * (n : ℝ) + c₀ * (n : ℝ) := by
            have hmul_ceil :
                2048 * (Nat.ceil (Real.sqrt ((max r 1 : ℝ) * (N : ℝ))) : ℝ) ≤
                  (2 ^ 10 : ℝ)⁻¹ * (n : ℝ) := by
              calc 2048 * (Nat.ceil (Real.sqrt ((max r 1 : ℝ) * (N : ℝ))) : ℝ)
                  ≤ 2048 * ((2 ^ 21 : ℝ)⁻¹ * (n : ℝ)) := by gcongr
                _ = (2 ^ 10 : ℝ)⁻¹ * (n : ℝ) := by ring
            have hnH_cast :
                (n_H : ℝ) = 2048 * (Nat.ceil (Real.sqrt ((max r 1 : ℝ) * (N : ℝ))) : ℝ) +
                  (r : ℝ) := by
              dsimp [n_H, N]; push_cast; rfl
            rw [hnH_cast]
            exact add_le_add hmul_ceil hr_le_cn
          have hc₀_le_210 : c₀ ≤ (2 ^ 10 : ℝ)⁻¹ := by dsimp [c₀]; norm_num
          have h48_n :
              48 * ((2 ^ 10 : ℝ)⁻¹ * (n : ℝ) + c₀ * (n : ℝ)) ≤ (n : ℝ) / 4 := by
            linarith [mul_le_mul_of_nonneg_right hc₀_le_210 (le_of_lt hn_pos)]
          linarith
        let K : ℕ := max 1 (Nat.ceil (Real.logb 2 B_high))
        have hK1 : 1 ≤ K := le_max_left _ _
        have hlogB_ge1 : 1 ≤ Real.logb 2 B_high := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
          norm_num; exact hB_ge2
        have hK_eq : K = Nat.ceil (Real.logb 2 B_high) :=
          max_eq_right (Nat.ceil_pos.mpr (by linarith))
        have hK_ge : Real.logb 2 B_high ≤ K := hK_eq ▸ Nat.le_ceil _
        have hK_le : (K : ℝ) ≤ Real.logb 2 B_high + 1 :=
          hK_eq ▸ (Nat.ceil_lt_add_one (by linarith)).le
        have h2K_ge : B_high ≤ (2 : ℝ) ^ K := by
          rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
          exact hK_ge
        have h2K_le : (2 : ℝ) ^ K ≤ 2 * B_high := by
          rw [← Real.rpow_natCast]
          calc (2 : ℝ) ^ (K : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 B_high + 1) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
            _ = 2 * B_high := by
                rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm,
                  Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
        have hNr_bound :
            (N : ℝ) / (r : ℝ) ≤ (2 ^ 45 : ℝ) * ((N : ℝ) / (n : ℝ)) ^ 2 := by
          calc (N : ℝ) / (r : ℝ)
              ≤ (N : ℝ) / (c₀ * (n : ℝ) ^ 2 / (2 * (N : ℝ))) :=
                div_le_div_of_nonneg_left (le_of_lt hN_pos) (by positivity) hhalf_le_r
            _ = 2 * c₀⁻¹ * ((N : ℝ) / (n : ℝ)) ^ 2 := by
                field_simp [ne_of_gt hc₀_pos, ne_of_gt hn_pos, ne_of_gt hN_pos]
            _ = (2 ^ 45 : ℝ) * ((N : ℝ) / (n : ℝ)) ^ 2 := by dsimp [c₀]; norm_num
        have hB_bound : B_high ≤ (2 ^ 46 : ℝ) * ((N : ℝ) / (n : ℝ)) ^ (2 / p.toReal) := by
          have h1p_le1 : 1 / p.toReal ≤ 1 := (div_le_one hp_pos).mpr hp_ge1
          have h245_le : ((2 ^ 45 : ℝ)) ^ (1 / p.toReal) ≤ (2 ^ 45 : ℝ) := by
            calc ((2 ^ 45 : ℝ)) ^ (1 / p.toReal) ≤ (2 ^ 45 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) h1p_le1
              _ = (2 ^ 45 : ℝ) := Real.rpow_one _
          dsimp [B_high]
          calc 2 * ((N : ℝ) / (r : ℝ)) ^ (1 / p.toReal)
              ≤ 2 * ((2 ^ 45 : ℝ) * ((N : ℝ) / (n : ℝ)) ^ 2) ^ (1 / p.toReal) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) hNr_bound (by positivity)) (by norm_num)
            _ = 2 * ((2 ^ 45 : ℝ)) ^ (1 / p.toReal) *
                  (((N : ℝ) / (n : ℝ)) ^ (2 : ℝ)) ^ (1 / p.toReal) := by
                rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_two]; ring
            _ ≤ 2 * (2 ^ 45 : ℝ) * ((N : ℝ) / (n : ℝ)) ^ (2 / p.toReal) := by
                rw [← Real.rpow_mul (by positivity), mul_one_div]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h245_le (by norm_num)) (by positivity)
            _ = (2 ^ 46 : ℝ) * ((N : ℝ) / (n : ℝ)) ^ (2 / p.toReal) := by ring
        have h2K_Nn :
            (2 : ℝ) ^ K ≤ (2 ^ 47 : ℝ) * ((N : ℝ) / (n : ℝ)) ^ (2 / p.toReal) := by
          linarith [h2K_le, hB_bound]
        have h2K_bound : (2 : ℝ) ^ K ≤ (2 ^ 40 : ℝ) * (n : ℝ) ^ (2 / p.toReal) := by
          have hNn_le : (N : ℝ) / (n : ℝ) ≤ c₀ * (n : ℝ) := by
            rw [div_le_iff₀ hn_pos]
            calc (N : ℝ) ≤ c₀ * (n : ℝ) ^ 2 := hN_le_cn2
              _ = c₀ * (n : ℝ) * (n : ℝ) := by ring
          have hc₀_pow : c₀ ^ (2 / p.toReal) ≤ c₀ := by
            calc c₀ ^ (2 / p.toReal) ≤ c₀ ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hc₀_pos (by dsimp [c₀]; norm_num)
                    (le_of_lt h2p_gt1)
              _ = c₀ := Real.rpow_one _
          calc (2 : ℝ) ^ K ≤ (2 ^ 47 : ℝ) * ((N : ℝ) / (n : ℝ)) ^ (2 / p.toReal) := h2K_Nn
            _ ≤ (2 ^ 47 : ℝ) * (c₀ * (n : ℝ)) ^ (2 / p.toReal) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) hNn_le (by positivity)) (by positivity)
            _ = (2 ^ 47 : ℝ) * c₀ ^ (2 / p.toReal) * (n : ℝ) ^ (2 / p.toReal) := by
                rw [Real.mul_rpow (le_of_lt hc₀_pos) (le_of_lt hn_pos)]; ring
            _ ≤ (2 ^ 47 : ℝ) * c₀ * (n : ℝ) ^ (2 / p.toReal) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hc₀_pow (by positivity)) (by positivity)
            _ ≤ (2 ^ 40 : ℝ) * (n : ℝ) ^ (2 / p.toReal) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                dsimp [c₀]; norm_num
        have hsh := hshells_lem hn_small hK1 h2K_bound φ_L S_H A_H (discreteLpBall p)
          hAH_n hnH_le hAH_prob hφ_mom
        let E_B : ℝ := (n : ℝ) ^ (-2 / p.toReal) * (N : ℝ) ^ (2 / p.toReal - 1)
        have hEB_pos : 0 < E_B := by dsimp [E_B]; positivity
        have hEB_le_Rmin : E_B ≤ R_min := by
          refine le_min ?_ le_rfl
          have hN2_pow : (N : ℝ) ^ (2 / p.toReal - 1) ≤ ((n : ℝ) ^ 2) ^ (2 / p.toReal - 1) :=
            Real.rpow_le_rpow (le_of_lt hN_pos) hN_le_n2 (by linarith)
          calc E_B = (n : ℝ) ^ (-2 / p.toReal) * (N : ℝ) ^ (2 / p.toReal - 1) := rfl
            _ ≤ (n : ℝ) ^ (-2 / p.toReal) * ((n : ℝ) ^ 2) ^ (2 / p.toReal - 1) :=
                mul_le_mul_of_nonneg_left hN2_pow (by positivity)
            _ = (n : ℝ) ^ (-2 * (1 - 1 / p.toReal)) := by
                rw [← Real.rpow_two, ← Real.rpow_mul (le_of_lt hn_pos),
                  ← Real.rpow_add hn_pos]
                congr 1; ring
        have hn_inv_le_EB : (n : ℝ)⁻¹ ≤ E_B := by
          have hn_le_NR : (n : ℝ) ≤ N := by exact_mod_cast hn_le_N
          have hpow_le : (n : ℝ) ^ (2 / p.toReal - 1) ≤ (N : ℝ) ^ (2 / p.toReal - 1) :=
            Real.rpow_le_rpow (le_of_lt hn_pos) hn_le_NR (by linarith)
          calc (n : ℝ)⁻¹ = (n : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one n).symm
            _ = (n : ℝ) ^ (-2 / p.toReal) * (n : ℝ) ^ (2 / p.toReal - 1) := by
                rw [← Real.rpow_add hn_pos]; congr 1; ring
            _ ≤ E_B := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        have htail : ∀ f ∈ discreteLpBall (ι := ι) p,
            dist (meanSum f)
              (S_H f + meanSum (fun x ↦ φ_L (f x) - shellTail K (φ_L (f x)))) ≤
                (n : ℝ)⁻¹ := by
          intro f hf
          have hzero : (fun x : ι ↦ φ_L (f x) - shellTail K (φ_L (f x))) =
              fun x ↦ φ_L (f x) := by
            funext x
            rw [shellTail_eq_zero_of_abs_le ((hφ_bd (f x)).trans h2K_ge), sub_zero]
          rw [hzero, Real.dist_eq]
          exact hdisc f hf
        have hterms_le : ((2 : ℝ) ^ K) ^ (1 - p.toReal / 2) / (n : ℝ) +
            (2 : ℝ) ^ K / (n : ℝ) ^ 2 + (n : ℝ)⁻¹ ≤ (2 ^ 49 : ℝ) * E_B := by
          have ht1 : ((2 : ℝ) ^ K) ^ (1 - p.toReal / 2) / (n : ℝ) ≤ (2 ^ 47 : ℝ) * E_B := by
            have h1p2_nn : 0 ≤ 1 - p.toReal / 2 := by linarith
            have h1p2_le1 : 1 - p.toReal / 2 ≤ 1 := by linarith
            have h247_le : (2 ^ 47 : ℝ) ^ (1 - p.toReal / 2) ≤ 2 ^ 47 := by
              calc (2 ^ 47 : ℝ) ^ (1 - p.toReal / 2) ≤ (2 ^ 47 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1p2_le1
                _ = 2 ^ 47 := Real.rpow_one _
            have hstep1 :
                ((2 : ℝ) ^ K) ^ (1 - p.toReal / 2) / (n : ℝ) ≤
                  ((2 ^ 47 : ℝ) * ((N : ℝ) / (n : ℝ)) ^ (2 / p.toReal)) ^ (1 - p.toReal / 2) /
                    (n : ℝ) :=
              div_le_div_of_nonneg_right
                (Real.rpow_le_rpow (by positivity) h2K_Nn h1p2_nn) (by positivity)
            calc ((2 : ℝ) ^ K) ^ (1 - p.toReal / 2) / (n : ℝ)
                ≤ ((2 ^ 47 : ℝ) * ((N : ℝ) / (n : ℝ)) ^ (2 / p.toReal)) ^
                      (1 - p.toReal / 2) / (n : ℝ) := hstep1
              _ = (2 ^ 47 : ℝ) ^ (1 - p.toReal / 2) *
                    (((N : ℝ) / (n : ℝ)) ^ (2 / p.toReal - 1) / (n : ℝ)) := by
                  rw [Real.mul_rpow (by positivity) (by positivity),
                    ← Real.rpow_mul (by positivity),
                    show (2 / p.toReal) * (1 - p.toReal / 2) = 2 / p.toReal - 1 by
                      field_simp [ne_of_gt hp_pos],
                    mul_div_assoc]
              _ = (2 ^ 47 : ℝ) ^ (1 - p.toReal / 2) * E_B := by
                  congr 1
                  rw [Real.div_rpow (le_of_lt hN_pos) (le_of_lt hn_pos), div_div,
                    div_eq_mul_inv, mul_inv, ← Real.rpow_neg (le_of_lt hn_pos),
                    ← Real.rpow_neg_one, mul_comm ((N : ℝ) ^ (2 / p.toReal - 1)), mul_assoc,
                    ← mul_assoc ((n : ℝ) ^ (-(2 / p.toReal - 1))), ← Real.rpow_add hn_pos]
                  dsimp [E_B]; congr 2; ring
              _ ≤ (2 ^ 47 : ℝ) * E_B := mul_le_mul_of_nonneg_right h247_le (le_of_lt hEB_pos)
          have ht2 : (2 : ℝ) ^ K / (n : ℝ) ^ 2 ≤ (2 ^ 47 : ℝ) * E_B := by
            have hN_n2_le1 : (N : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
              rw [div_le_one (by positivity)]; exact hN_le_n2
            calc (2 : ℝ) ^ K / (n : ℝ) ^ 2
                ≤ ((2 ^ 47 : ℝ) * ((N : ℝ) / (n : ℝ)) ^ (2 / p.toReal)) / (n : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right h2K_Nn (by positivity)
              _ = (2 ^ 47 : ℝ) * ((N : ℝ) / (n : ℝ) ^ 2) * E_B := by
                  rw [Real.div_rpow (le_of_lt hN_pos) (le_of_lt hn_pos)]
                  have hN_pow :
                      (N : ℝ) ^ (2 / p.toReal) = (N : ℝ) * (N : ℝ) ^ (2 / p.toReal - 1) := by
                    conv_lhs => rw [show 2 / p.toReal = 1 + (2 / p.toReal - 1) by ring]
                    rw [Real.rpow_add hN_pos, Real.rpow_one]
                  have hn_pow :
                      ((n : ℝ) ^ (2 / p.toReal))⁻¹ = (n : ℝ) ^ (-2 / p.toReal) := by
                    rw [neg_div, Real.rpow_neg (le_of_lt hn_pos)]
                  rw [hN_pow]; dsimp [E_B]
                  rw [← hn_pow]
                  field_simp [ne_of_gt hn_pos, ne_of_gt hN_pos,
                    ne_of_gt (Real.rpow_pos_of_pos hn_pos (2 / p.toReal))]
              _ ≤ (2 ^ 47 : ℝ) * 1 * E_B :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hN_n2_le1 (by positivity)) (le_of_lt hEB_pos)
              _ = (2 ^ 47 : ℝ) * E_B := by ring
          linarith
        have hpert := minQueryError_perturbation n (meanSum (ι := ι))
          (fun f ↦ S_H f + meanSum (fun x ↦ φ_L (f x) - shellTail K (φ_L (f x))))
          (discreteLpBall p) (1 / 4) (by positivity) htail
        rw [← minQueryErrorStd_def, ← minQueryErrorStd_def] at hpert
        calc minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p)
            ≤ ENNReal.ofReal (C_sh * (((2 : ℝ) ^ K) ^ (1 - p.toReal / 2) / (n : ℝ) +
                (2 : ℝ) ^ K / (n : ℝ) ^ 2 + (n : ℝ)⁻¹)) + ENNReal.ofReal (n : ℝ)⁻¹ :=
              hpert.trans (add_le_add hsh le_rfl)
          _ ≤ ENNReal.ofReal (C_tot * R_min * L_log) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hc_prod : 1 + C_sh * (2 ^ 49 : ℝ) ≤ C_tot := by
                have h1 : (1 : ℝ) + C_sh * (2 ^ 49 : ℝ) ≤
                    (2 ^ 44 : ℝ) + C_sh * (2 ^ 50 : ℝ) := by
                  linarith [hCsh_pos]
                exact h1.trans (le_max_right _ _)
              calc C_sh * (((2 : ℝ) ^ K) ^ (1 - p.toReal / 2) / (n : ℝ) +
                    (2 : ℝ) ^ K / (n : ℝ) ^ 2 + (n : ℝ)⁻¹) + (n : ℝ)⁻¹
                  ≤ C_sh * ((2 ^ 49 : ℝ) * E_B) + E_B := by
                    nlinarith [hCsh_pos, hterms_le, hn_inv_le_EB]
                _ = (1 + C_sh * (2 ^ 49 : ℝ)) * E_B := by ring
                _ ≤ C_tot * R_min :=
                    mul_le_mul hc_prod hEB_le_Rmin (le_of_lt hEB_pos) (le_of_lt hCtot_pos)
                _ = (C_tot * R_min) * 1 := (mul_one _).symm
                _ ≤ (C_tot * R_min) * L_log :=
                    mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
                _ = C_tot * R_min * L_log := by ring

end RegimeLtTwo

end QuantumQuery

end
