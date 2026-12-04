module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic

/-!
# Lacunary Schlumprecht Weights and Coded Functional Trees for Gowers' Space

This module develops the combinatorial, logarithmic, and tree-coding foundations for Gowers'
(1994) tight-by-support unconditional hyperplane Banach space:

1. **Schlumprecht weight function** (`PaperLib.GowersTight.schlumprechtWeight`):
   $f(n) = \log_2(n + 1)$, together with strict monotonicity, dyadic bounds, power bounds
   $f(N^k) \le k f(N)$, monotonicity of $n \mapsto n / f(n)$ for $n \ge 1$, and fractional-power
   domination estimates above $2^{224(k_0 + 1)}$.
2. **Super-lacunary index sets** (`PaperLib.GowersTight.lacunarySeq`, `KSet`, `JInit`,
   `JStep`, `JSet`): the fast-growing sequence $\Lambda(0) = 2^{200}$,
   $\Lambda(a + 1) = 2^{(\Lambda(a) + 1)^8}$ partitioned modulo $3$ into special-length indices
   `KSet`, initial weight indices `JInit`, and coded step indices `JStep`.
3. **Coded nonnegative functional syntax trees** (`PaperLib.GowersTight.PreFunc`, `sigma`,
   `evalFunc`, `suppFunc`, `IsValidFunc`): syntax trees for coordinate functionals, finite-set
   restrictions, $f(m)$-averages, and $\sigma$-coded $\sqrt{f(k)}$-special functionals, proved
   countable without approximation error and satisfying $0 \le \mathrm{evalFunc}(\varphi, n) \le 1$.

## Main definitions

- `PaperLib.GowersTight.schlumprechtWeight`: Schlumprecht logarithmic weight $f(n) = \log_2(n + 1)$.
- `PaperLib.GowersTight.lacunarySeq`, `PaperLib.GowersTight.KSet`, `PaperLib.GowersTight.JInit`,
  `PaperLib.GowersTight.JStep`, `PaperLib.GowersTight.JSet`: super-lacunary index sequence and its
  three-way residue partition.
- `PaperLib.GowersTight.PreFunc`, `PaperLib.GowersTight.evalFunc`,
  `PaperLib.GowersTight.suppFunc`, `PaperLib.GowersTight.sigma`,
  `PaperLib.GowersTight.PairwiseBlockLt`, `PaperLib.GowersTight.IsAvgRoot`,
  `PaperLib.GowersTight.IsValidFunc`: syntax trees, evaluation, support, injective tree coding, and
  admissible norming functionals.

## Main results

- `PaperLib.GowersTight.schlumprechtWeight_strictMono`,
  `PaperLib.GowersTight.schlumprechtWeight_pow_le`,
  `PaperLib.GowersTight.div_schlumprechtWeight_mono`,
  `PaperLib.GowersTight.sum_lt_pow_le_div_schlumprechtWeight`,
  `PaperLib.GowersTight.mul_sqrt_le_div_schlumprechtWeight`: analytic growth and monotonicity bounds
  for $f(n)$ and $n / f(n)$.
- `PaperLib.GowersTight.lacunarySeq_strictMono`,
  `PaperLib.GowersTight.schlumprechtWeight_lacunarySeq_succ_gt`: lacunary separation estimates.
- `PaperLib.GowersTight.sigma_injective`, `PaperLib.GowersTight.sigma_mem_jStep`,
  `PaperLib.GowersTight.sigma_gt_max_avgLen`, `PaperLib.GowersTight.evalFunc_nonneg`,
  `PaperLib.GowersTight.evalFunc_le_one`, `PaperLib.GowersTight.mem_suppFunc_iff`: coding
  injectivity and pointwise functional bounds.

## References

* W. T. Gowers, *A solution to Banach's hyperplane problem*, Bull. London Math. Soc. **26**
  (1994), 523–530, doi:10.1112/blms/26.6.523.
-/

public section

noncomputable section

open Finset Function Set

namespace PaperLib.GowersTight

/-! ### Section 1: Schlumprecht Weight Function $f(n) = \log_2(n + 1)$ -/

/-- The Schlumprecht logarithmic weight $f(n) = \log_2(n + 1)$ for $n \in \mathbb{N}$
(cf. `\label{def:ubr-gte-weights-lacunary}`). -/
def schlumprechtWeight (n : ℕ) : ℝ :=
  Real.logb 2 ((n : ℝ) + 1)

/-- Definitional formula for `schlumprechtWeight`. -/
theorem schlumprechtWeight_def (n : ℕ) :
    schlumprechtWeight n = Real.logb 2 ((n : ℝ) + 1) := by
  rfl

/-- At `n = 0`, `schlumprechtWeight 0 = 0`. -/
@[simp]
theorem schlumprechtWeight_zero : schlumprechtWeight 0 = 0 := by
  simp [schlumprechtWeight]

/-- At `n = 1`, `schlumprechtWeight 1 = 1`. -/
@[simp]
theorem schlumprechtWeight_one : schlumprechtWeight 1 = 1 := by
  rw [schlumprechtWeight]
  norm_num

private theorem log_two_pos : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

/-- Strict monotonicity of `schlumprechtWeight` on `ℕ`. -/
theorem schlumprechtWeight_strictMono : StrictMono schlumprechtWeight := by
  intro m n hmn
  rw [schlumprechtWeight, schlumprechtWeight]
  refine Real.logb_lt_logb one_lt_two (by positivity) ?_
  exact_mod_cast Nat.add_lt_add_right hmn 1

/-- Monotonicity of `schlumprechtWeight` on `ℕ`. -/
theorem schlumprechtWeight_mono : Monotone schlumprechtWeight :=
  schlumprechtWeight_strictMono.monotone

/-- For `n ≥ 1`, `1 ≤ schlumprechtWeight n`. -/
theorem one_le_schlumprechtWeight {n : ℕ} (hn : 1 ≤ n) : 1 ≤ schlumprechtWeight n := by
  rw [← schlumprechtWeight_one]
  exact schlumprechtWeight_mono hn

/-- For `n ≥ 1`, `0 < schlumprechtWeight n`. -/
theorem schlumprechtWeight_pos {n : ℕ} (hn : 1 ≤ n) : 0 < schlumprechtWeight n :=
  lt_of_lt_of_le zero_lt_one (one_le_schlumprechtWeight hn)

/-- Nonnegativity of `schlumprechtWeight n` for all `n : ℕ`. -/
theorem schlumprechtWeight_nonneg (n : ℕ) : 0 ≤ schlumprechtWeight n := by
  rw [← schlumprechtWeight_zero]
  exact schlumprechtWeight_mono (Nat.zero_le n)

/-- Lower bound `3 / 2 < log₂ 3 = schlumprechtWeight 2` (from `2 ^ 3 = 8 < 9 = 3 ^ 2`,
cf. `\label{thm:ubr-gte-weight-estimates}`). -/
theorem three_halves_lt_schlumprechtWeight_two : (3 / 2 : ℝ) < schlumprechtWeight 2 := by
  rw [schlumprechtWeight, Real.logb, lt_div_iff₀ log_two_pos]
  have hlt : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlt
  push_cast at hlt
  have hcast : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [hcast]
  linarith

/-- Dyadic lower bound `k < schlumprechtWeight (2 ^ k)`. -/
theorem lt_schlumprechtWeight_two_pow (k : ℕ) : (k : ℝ) < schlumprechtWeight (2 ^ k) := by
  rw [schlumprechtWeight]
  have h1 : (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [h1]
  refine Real.logb_lt_logb one_lt_two (by positivity) ?_
  have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_cast
  linarith

/-- Dyadic upper bound: if `n < 2 ^ k`, then `schlumprechtWeight n ≤ k`. -/
theorem schlumprechtWeight_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    schlumprechtWeight n ≤ (k : ℝ) := by
  rw [schlumprechtWeight]
  have h1 : (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [h1]
  have hle : (n : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    have hnat : n + 1 ≤ 2 ^ k := Nat.succ_le_of_lt h
    exact_mod_cast hnat
  exact (Real.strictMonoOn_logb one_lt_two).monotoneOn
    (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hle

private theorem pow_add_one_le_add_one_pow (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    N ^ k + 1 ≤ (N + 1) ^ k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [zero_pow (Nat.ne_of_gt hk), zero_add, one_pow]
  · induction k, hk using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      calc N ^ (m + 1) + 1 = N * N ^ m + 1 := by rw [pow_succ']
        _ ≤ N * N ^ m + N := Nat.add_le_add_left hN _
        _ = N * (N ^ m + 1) := (Nat.mul_add_one N (N ^ m)).symm
        _ ≤ (N + 1) * (N + 1) ^ m := Nat.mul_le_mul (Nat.le_succ N) ih
        _ = (N + 1) ^ (m + 1) := (pow_succ' (N + 1) m).symm

/-- Sub-power bound `f(N ^ k) ≤ k * f(N)` for `k ≥ 1`. -/
theorem schlumprechtWeight_pow_le (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    schlumprechtWeight (N ^ k) ≤ (k : ℝ) * schlumprechtWeight N := by
  rw [schlumprechtWeight, schlumprechtWeight, ← Real.logb_pow]
  have hle : ((N ^ k : ℕ) : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ k := by
    exact_mod_cast pow_add_one_le_add_one_pow N hk
  exact (Real.strictMonoOn_logb one_lt_two).monotoneOn
    (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hle

/-- Monotonicity of `n ↦ n / schlumprechtWeight n` on `{n : ℕ | 1 ≤ n}`. -/
theorem div_schlumprechtWeight_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (m : ℝ) / schlumprechtWeight m ≤ (n : ℝ) / schlumprechtWeight n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
    refine ih.trans ?_
    have hk : 1 ≤ k := hm.trans hmk
    have hfk : 0 < schlumprechtWeight k := schlumprechtWeight_pos hk
    have hfk1 : 0 < schlumprechtWeight (k + 1) := schlumprechtWeight_pos (by omega)
    rw [div_le_div_iff₀ hfk hfk1]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [schlumprechtWeight_one]
      have hle : schlumprechtWeight 2 ≤ 2 :=
        schlumprechtWeight_le_of_lt_two_pow (k := 2) (by norm_num)
      push_cast
      linarith
    · rw [schlumprechtWeight, schlumprechtWeight, Real.logb, Real.logb]
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ log_two_pos log_two_pos]
      refine mul_le_mul_of_nonneg_right ?_ log_two_pos.le
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hratio_pos : (0 : ℝ) < ((k : ℝ) + 2) / ((k : ℝ) + 1) := by positivity
      have hlog_ratio : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
        refine (Real.log_le_sub_one_of_pos hratio_pos).trans_eq ?_
        field_simp
        ring
      have hdiff : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
        rwa [Real.log_div (by positivity) (by positivity)] at hlog_ratio
      have hmul_diff : (k : ℝ) * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) < 1 := by
        have h1 : (k : ℝ) * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) ≤
            (k : ℝ) * (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg k)
        have h2 : (k : ℝ) * (1 / ((k : ℝ) + 1)) < 1 := by
          rw [mul_one_div, div_lt_one hk_pos]
          linarith
        exact h1.trans_lt h2
      have hexp3 : Real.exp 1 < (k : ℝ) + 1 := by
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h3 : 3 ≤ k + 1 := by omega
        have hk3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast h3
        exact lt_of_lt_of_le he hk3
      have h1_lt_log : 1 < Real.log ((k : ℝ) + 1) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log ((k : ℝ) + 1) := Real.log_lt_log (Real.exp_pos 1) hexp3
      have hcast1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by
        push_cast
        ring
      rw [hcast1]
      push_cast
      linarith

/-- For every `n ≥ 1`, `1 ≤ n / schlumprechtWeight n` (equivalently `schlumprechtWeight n ≤ n`). -/
theorem one_le_div_schlumprechtWeight {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (n : ℝ) / schlumprechtWeight n := by
  have h := div_schlumprechtWeight_mono le_rfl hn
  simpa [schlumprechtWeight_one] using h

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) h
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private theorem two_mul_logb_le_rpow_sixteenth {x : ℝ} (hx : (2 : ℝ) ^ (224 : ℕ) ≤ x) :
    2 * Real.logb 2 x ≤ x ^ (1 / 16 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  set u : ℝ := x ^ (1 / 32 : ℝ)
  have hu_ge : (128 : ℝ) ≤ u := by
    have h128 : (128 : ℝ) = ((2 : ℝ) ^ (224 : ℕ)) ^ (1 / 32 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 224, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [h128]
    exact Real.rpow_le_rpow (by positivity) hx (by positivity)
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hx_eq : x = u ^ (32 : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_mul hx_pos.le]
    norm_num
  have hx16 : x ^ (1 / 16 : ℝ) = u ^ (2 : ℕ) := by
    rw [hx_eq, ← Real.rpow_mul hu_pos.le]
    norm_num
  have hlog_u : Real.logb 2 u ≤ 2 * u := by
    rw [Real.logb, div_le_iff₀ log_two_pos]
    have hlu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have h2 : 1 ≤ 2 * Real.log 2 := le_of_lt (by linarith [half_lt_log_two])
    nlinarith
  have hlog_x : 2 * Real.logb 2 x = 64 * Real.logb 2 u := by
    rw [hx_eq, Real.logb_rpow_eq_mul_logb_of_pos hu_pos]
    ring
  rw [hlog_x, hx16]
  nlinarith

/-- Fractional-power sum bound: if `n ≥ 2 ^ 224`, `f(m) < (1 / 16) * f(n)`, and `s` has card at
most `m` with `f(c i) < (7 / 8) * f(n)` for each `i ∈ s`, then `∑ i ∈ s, c i ≤ n / f(n)`. -/
theorem sum_lt_pow_le_div_schlumprechtWeight {n m : ℕ} (hn : 2 ^ 224 ≤ n)
    (hm : schlumprechtWeight m < (1 / 16 : ℝ) * schlumprechtWeight n)
    {ι : Type*} (s : Finset ι) (hs : s.card ≤ m) (c : ι → ℕ)
    (hc : ∀ i ∈ s, schlumprechtWeight (c i) < (7 / 8 : ℝ) * schlumprechtWeight n) :
    (∑ i ∈ s, (c i : ℝ)) ≤ (n : ℝ) / schlumprechtWeight n := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_two_pow) hn
  have hfn_pos : 0 < schlumprechtWeight n := schlumprechtWeight_pos hn1
  set x : ℝ := (n : ℝ) + 1
  have hx_ge : (2 : ℝ) ^ (224 : ℕ) ≤ x := by
    have hnat : (2 ^ 224 : ℕ) ≤ n + 1 := le_trans hn (Nat.le_succ n)
    have hcast : ((2 ^ 224 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
  have hm_lt : (m : ℝ) ≤ x ^ (1 / 16 : ℝ) := by
    have hlog : Real.logb 2 ((m : ℝ) + 1) < Real.logb 2 (x ^ (1 / 16 : ℝ)) := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos hx_pos]
      exact hm
    have hlt := ((Real.strictMonoOn_logb one_lt_two).lt_iff_lt
      (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))).mp hlog
    linarith
  have hc_le : ∀ i ∈ s, (c i : ℝ) ≤ x ^ (7 / 8 : ℝ) := by
    intro i hi
    have hlog : Real.logb 2 ((c i : ℝ) + 1) < Real.logb 2 (x ^ (7 / 8 : ℝ)) := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos hx_pos]
      exact hc i hi
    have hlt := ((Real.strictMonoOn_logb one_lt_two).lt_iff_lt
      (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))).mp hlog
    linarith
  have hsum_le : (∑ i ∈ s, (c i : ℝ)) ≤ x ^ (15 / 16 : ℝ) := by
    calc (∑ i ∈ s, (c i : ℝ)) ≤ ∑ _i ∈ s, x ^ (7 / 8 : ℝ) := Finset.sum_le_sum hc_le
      _ = (s.card : ℝ) * x ^ (7 / 8 : ℝ) := by simp
      _ ≤ (m : ℝ) * x ^ (7 / 8 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hs
      _ ≤ x ^ (1 / 16 : ℝ) * x ^ (7 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right hm_lt (by positivity)
      _ = x ^ (15 / 16 : ℝ) := by
          rw [← Real.rpow_add hx_pos]
          norm_num
  rw [le_div_iff₀ hfn_pos]
  have hmain : x ^ (15 / 16 : ℝ) * Real.logb 2 x ≤ x / 2 := by
    have h2 := two_mul_logb_le_rpow_sixteenth hx_ge
    have hprod := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx_pos.le (15 / 16 : ℝ))
    have hrp : x ^ (15 / 16 : ℝ) * x ^ (1 / 16 : ℝ) = x := by
      rw [← Real.rpow_add hx_pos]
      norm_num
    linarith
  have hx_half : x / 2 ≤ (n : ℝ) := by
    dsimp [x]
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  exact (mul_le_mul_of_nonneg_right hsum_le hfn_pos.le).trans (hmain.trans hx_half)

private theorem four_mul_le_two_pow_56 (k₀ : ℕ) :
    4 * ((k₀ : ℝ) + 1) ≤ (2 : ℝ) ^ (56 * (k₀ + 1)) := by
  induction k₀ with
  | zero => norm_num
  | succ m ih =>
    have hexp : 56 * (m + 1 + 1) = 56 * (m + 1) + 56 := by ring
    rw [hexp, pow_add]
    have hm_pos : (4 : ℝ) ≤ 4 * ((m : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have h56 : (2 : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) := by norm_num
    push_cast at ih ⊢
    nlinarith

/-- Square-root cutoff bound: if `n ≥ 2 ^ (224 * (k₀ + 1))`, then
`2 * (k₀ + 1) * √(n + 1) ≤ n / f(n)`. -/
theorem mul_sqrt_le_div_schlumprechtWeight {k₀ n : ℕ} (hn : 2 ^ (224 * (k₀ + 1)) ≤ n) :
    2 * ((k₀ : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) / schlumprechtWeight n := by
  have hn224 : 2 ^ 224 ≤ n := by
    refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hn
    omega
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn224
  have hfn_pos : 0 < schlumprechtWeight n := schlumprechtWeight_pos hn1
  set x : ℝ := (n : ℝ) + 1
  have hx_ge224 : (2 : ℝ) ^ (224 : ℕ) ≤ x := by
    have hnat : (2 ^ 224 : ℕ) ≤ n + 1 := le_trans hn224 (Nat.le_succ n)
    have hcast : ((2 ^ 224 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge224
  have hx_quarter : 4 * ((k₀ : ℝ) + 1) ≤ x ^ (1 / 4 : ℝ) := by
    have hpow : (2 : ℝ) ^ (56 * (k₀ + 1)) ≤ x ^ (1 / 4 : ℝ) := by
      have hx_big : (2 : ℝ) ^ (224 * (k₀ + 1)) ≤ x := by
        have hnat : (2 ^ (224 * (k₀ + 1)) : ℕ) ≤ n + 1 := le_trans hn (Nat.le_succ n)
        have hcast : ((2 ^ (224 * (k₀ + 1)) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hcast
        exact hcast
      have heq : (2 : ℝ) ^ (56 * (k₀ + 1)) = ((2 : ℝ) ^ (224 * (k₀ + 1))) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        congr 1
        push_cast
        ring
      rw [heq]
      exact Real.rpow_le_rpow (by positivity) hx_big (by positivity)
    exact (four_mul_le_two_pow_56 k₀).trans hpow
  have hlog_quarter : 2 * Real.logb 2 x ≤ x ^ (1 / 4 : ℝ) := by
    have h16 := two_mul_logb_le_rpow_sixteenth hx_ge224
    have hx1 : 1 ≤ x := le_trans (by norm_num) hx_ge224
    exact h16.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  rw [le_div_iff₀ hfn_pos]
  have hprod : (4 * ((k₀ : ℝ) + 1)) * (2 * Real.logb 2 x) ≤ x ^ (1 / 2 : ℝ) := by
    calc (4 * ((k₀ : ℝ) + 1)) * (2 * Real.logb 2 x)
        ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul hx_quarter hlog_quarter
            (mul_nonneg zero_le_two (schlumprechtWeight_nonneg n)) (by positivity)
      _ = x ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hx_pos]
          norm_num
  have hsqrt : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hmul : (2 * ((k₀ : ℝ) + 1) * Real.sqrt x) * Real.logb 2 x ≤ x / 4 := by
    rw [hsqrt]
    have h1 := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hx_pos.le (1 / 2 : ℝ))
    have hrp : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hx_pos]
      norm_num
    linarith
  have hx4 : x / 4 ≤ (n : ℝ) := by
    dsimp [x]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  exact hmul.trans hx4

/-! ### Section 2: Super-Lacunary Sequence $\Lambda$ and Disjoint Index Classes -/

/-- Super-lacunary sequence $\Lambda(0) = 2^{200}$, $\Lambda(a + 1) = 2^{(\Lambda(a) + 1)^8}$. -/
def lacunarySeq : ℕ → ℕ
  | 0 => 2 ^ 200
  | a + 1 => 2 ^ ((lacunarySeq a + 1) ^ 8)

/-- Base value `lacunarySeq 0 = 2 ^ 200`. -/
@[simp]
theorem lacunarySeq_zero : lacunarySeq 0 = 2 ^ 200 := by
  rfl

/-- Step formula for `lacunarySeq (a + 1)`. -/
@[simp]
theorem lacunarySeq_succ (a : ℕ) : lacunarySeq (a + 1) = 2 ^ ((lacunarySeq a + 1) ^ 8) := by
  rfl

private theorem id_lt_two_pow : ∀ m : ℕ, m < 2 ^ m
  | 0 => by norm_num
  | m + 1 => by
    have ih := id_lt_two_pow m
    rw [pow_succ']
    omega

/-- Every entry of `lacunarySeq` is at least `2 ^ 200`, and `lacunarySeq` is strictly monotone. -/
theorem lacunarySeq_strictMono : StrictMono lacunarySeq := by
  refine strictMono_nat_of_lt_succ fun a ↦ ?_
  rw [lacunarySeq_succ]
  have h1 : lacunarySeq a < (lacunarySeq a + 1) ^ 8 := by
    have hbase : lacunarySeq a + 1 ≤ (lacunarySeq a + 1) ^ 8 :=
      Nat.le_self_pow (by norm_num) _
    omega
  exact lt_trans h1 (id_lt_two_pow _)

/-- Lower bound `2 ^ 200 ≤ lacunarySeq a` for all `a : ℕ`. -/
theorem two_pow_200_le_lacunarySeq (a : ℕ) : 2 ^ 200 ≤ lacunarySeq a := by
  rw [← lacunarySeq_zero]
  exact lacunarySeq_strictMono.monotone (Nat.zero_le a)

/-- Index dominance `a < lacunarySeq a` for all `a : ℕ`. -/
theorem lt_lacunarySeq (a : ℕ) : a < lacunarySeq a := by
  induction a with
  | zero =>
    rw [lacunarySeq_zero]
    positivity
  | succ m ih =>
    have hstep := lacunarySeq_strictMono (by omega : m < m + 1)
    omega

/-- Gap bound `((lacunarySeq a : ℝ) + 1) ^ 8 < schlumprechtWeight (lacunarySeq (a + 1))`. -/
theorem schlumprechtWeight_lacunarySeq_succ_gt (a : ℕ) :
    ((lacunarySeq a : ℝ) + 1) ^ (8 : ℕ) < schlumprechtWeight (lacunarySeq (a + 1)) := by
  rw [lacunarySeq_succ]
  have h := lt_schlumprechtWeight_two_pow ((lacunarySeq a + 1) ^ 8)
  exact_mod_cast h

/-- Special-functional length set `KSet = {lacunarySeq (3 * a) | a : ℕ}`. -/
def KSet : Set ℕ :=
  Set.range fun a : ℕ ↦ lacunarySeq (3 * a)

/-- Initial special-weight set `JInit = {lacunarySeq (3 * a + 1) | a : ℕ}`. -/
def JInit : Set ℕ :=
  Set.range fun a : ℕ ↦ lacunarySeq (3 * a + 1)

/-- Step special-weight set `JStep = {lacunarySeq (3 * a + 2) | a : ℕ}`. -/
def JStep : Set ℕ :=
  Set.range fun a : ℕ ↦ lacunarySeq (3 * a + 2)

/-- Full special-weight set `JSet = JInit ∪ JStep`. -/
def JSet : Set ℕ :=
  JInit ∪ JStep

/-- Producer for `KSet`: `lacunarySeq (3 * a) ∈ KSet`. -/
theorem lacunarySeq_mem_kSet (a : ℕ) : lacunarySeq (3 * a) ∈ KSet :=
  ⟨a, rfl⟩

/-- Producer for `JInit`: `lacunarySeq (3 * a + 1) ∈ JInit`. -/
theorem lacunarySeq_mem_jInit (a : ℕ) : lacunarySeq (3 * a + 1) ∈ JInit :=
  ⟨a, rfl⟩

/-- Producer for `JStep`: `lacunarySeq (3 * a + 2) ∈ JStep`. -/
theorem lacunarySeq_mem_jStep (a : ℕ) : lacunarySeq (3 * a + 2) ∈ JStep :=
  ⟨a, rfl⟩

/-- Producer for `JSet` from `JInit`. -/
theorem mem_jSet_of_mem_jInit {j : ℕ} (hj : j ∈ JInit) : j ∈ JSet :=
  Or.inl hj

/-- Producer for `JSet` from `JStep`. -/
theorem mem_jSet_of_mem_jStep {j : ℕ} (hj : j ∈ JStep) : j ∈ JSet :=
  Or.inr hj

/-- Membership characterization for `KSet`. -/
theorem mem_kSet_iff {k : ℕ} : k ∈ KSet ↔ ∃ a : ℕ, lacunarySeq (3 * a) = k :=
  Iff.rfl

/-- Membership characterization for `JInit`. -/
theorem mem_jInit_iff {j : ℕ} : j ∈ JInit ↔ ∃ a : ℕ, lacunarySeq (3 * a + 1) = j :=
  Iff.rfl

/-- Membership characterization for `JStep`. -/
theorem mem_jStep_iff {j : ℕ} : j ∈ JStep ↔ ∃ a : ℕ, lacunarySeq (3 * a + 2) = j :=
  Iff.rfl

/-- Membership characterization for `JSet`. -/
theorem mem_jSet_iff {j : ℕ} : j ∈ JSet ↔ j ∈ JInit ∨ j ∈ JStep :=
  Iff.rfl

/-- Disjointness of `JInit` and `JStep`. -/
theorem disjoint_jInit_jStep : Disjoint JInit JStep := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, heq⟩
  have hab := lacunarySeq_strictMono.injective heq.symm
  omega

/-- Disjointness of `KSet` and `JSet`. -/
theorem disjoint_kSet_jSet : Disjoint KSet JSet := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ (⟨b, heq⟩ | ⟨b, heq⟩)
  · have hab := lacunarySeq_strictMono.injective heq.symm
    omega
  · have hab := lacunarySeq_strictMono.injective heq.symm
    omega

/-- Every element of `KSet` has `10 < √f(k)` (in fact `200 < f(k)`). -/
theorem ten_lt_sqrt_schlumprechtWeight_of_mem_kSet {k : ℕ} (hk : k ∈ KSet) :
    10 < Real.sqrt (schlumprechtWeight k) := by
  obtain ⟨a, rfl⟩ := hk
  have hge : 2 ^ 200 ≤ lacunarySeq (3 * a) := two_pow_200_le_lacunarySeq (3 * a)
  have hf200 : (200 : ℝ) < schlumprechtWeight (lacunarySeq (3 * a)) :=
    lt_of_lt_of_le (lt_schlumprechtWeight_two_pow 200) (schlumprechtWeight_mono hge)
  rw [Real.lt_sqrt (by norm_num)]
  linarith

/-- Whenever `u < v` both belong to `KSet ∪ JSet`, `((u : ℝ) + 1) ^ 8 < f(v)`. -/
theorem pow_eight_lt_schlumprechtWeight_of_lt {u v : ℕ}
    (hu : u ∈ KSet ∪ JSet) (hv : v ∈ KSet ∪ JSet) (huv : u < v) :
    ((u : ℝ) + 1) ^ (8 : ℕ) < schlumprechtWeight v := by
  have hu_idx : ∃ a : ℕ, u = lacunarySeq a := by
    rcases hu with ⟨a, rfl⟩ | (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨3 * a, rfl⟩
    · exact ⟨3 * a + 1, rfl⟩
    · exact ⟨3 * a + 2, rfl⟩
  have hv_idx : ∃ b : ℕ, v = lacunarySeq b := by
    rcases hv with ⟨b, rfl⟩ | (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨3 * b, rfl⟩
    · exact ⟨3 * b + 1, rfl⟩
    · exact ⟨3 * b + 2, rfl⟩
  obtain ⟨a, rfl⟩ := hu_idx
  obtain ⟨b, rfl⟩ := hv_idx
  have hab : a + 1 ≤ b := Nat.succ_le_of_lt (lacunarySeq_strictMono.lt_iff_lt.mp huv)
  exact lt_of_lt_of_le (schlumprechtWeight_lacunarySeq_succ_gt a)
    (schlumprechtWeight_mono (lacunarySeq_strictMono.monotone hab))

/-! ### Section 3: Coded Functional Syntax Trees (`PreFunc`) -/

/-- Formal syntax trees for nonnegative norming functionals in Gowers' space
(cf. `\label{def:ubr-gte-prefunc}`). -/
inductive PreFunc : Type
  | zero : PreFunc
  | basis (n : ℕ) : PreFunc
  | restrict (S : Finset ℕ) (φ : PreFunc) : PreFunc
  | avg (m : ℕ) (children : Fin m → PreFunc) : PreFunc
  | special (k : ℕ) (children : Fin k → PreFunc) : PreFunc

private def preFuncDepth : PreFunc → ℕ
  | .zero => 0
  | .basis _ => 0
  | .restrict _ φ => preFuncDepth φ + 1
  | .avg _ cs => (Finset.univ.sup fun i ↦ preFuncDepth (cs i)) + 1
  | .special _ cs => (Finset.univ.sup fun i ↦ preFuncDepth (cs i)) + 1

private theorem countable_preFuncDepth_le :
    ∀ d : ℕ, Countable { t : PreFunc // preFuncDepth t ≤ d }
  | 0 => by
    let f : { t : PreFunc // preFuncDepth t ≤ 0 } → Unit ⊕ ℕ := fun x ↦
      match x.1 with
      | .zero => Sum.inl ()
      | .basis n => Sum.inr n
      | .restrict _ _ => Sum.inl ()
      | .avg _ _ => Sum.inl ()
      | .special _ _ => Sum.inl ()
    have hf : Function.Injective f := by
      rintro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq
      cases t₁ with
      | zero =>
        cases t₂ with
        | zero => rfl
        | basis _ => cases heq
        | restrict _ _ => simp [preFuncDepth] at h₂
        | avg _ _ => simp [preFuncDepth] at h₂
        | special _ _ => simp [preFuncDepth] at h₂
      | basis n₁ =>
        cases t₂ with
        | zero => cases heq
        | basis n₂ =>
          have hn : n₁ = n₂ := Sum.inr.inj heq
          subst hn
          rfl
        | restrict _ _ => simp [preFuncDepth] at h₂
        | avg _ _ => simp [preFuncDepth] at h₂
        | special _ _ => simp [preFuncDepth] at h₂
      | restrict _ _ => simp [preFuncDepth] at h₁
      | avg _ _ => simp [preFuncDepth] at h₁
      | special _ _ => simp [preFuncDepth] at h₁
    exact hf.countable
  | d + 1 => by
    let SubD := { t : PreFunc // preFuncDepth t ≤ d }
    have : Countable SubD := countable_preFuncDepth_le d
    let Target :=
      Unit ⊕ ℕ ⊕ (Finset ℕ × SubD) ⊕ (Σ m : ℕ, Fin m → SubD) ⊕ (Σ k : ℕ, Fin k → SubD)
    let f : { t : PreFunc // preFuncDepth t ≤ d + 1 } → Target := fun ⟨t, ht⟩ ↦
      match t, ht with
      | .zero, _ => Sum.inl ()
      | .basis n, _ => Sum.inr (Sum.inl n)
      | .restrict S φ, h =>
        Sum.inr (Sum.inr (Sum.inl (S, ⟨φ, Nat.le_of_succ_le_succ h⟩)))
      | .avg m cs, h =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨m, fun i ↦
          ⟨cs i, le_trans
            (Finset.le_sup (f := fun j ↦ preFuncDepth (cs j)) (Finset.mem_univ i))
            (Nat.le_of_succ_le_succ h)⟩⟩)))
      | .special k cs, h =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, fun i ↦
          ⟨cs i, le_trans
            (Finset.le_sup (f := fun j ↦ preFuncDepth (cs j)) (Finset.mem_univ i))
            (Nat.le_of_succ_le_succ h)⟩⟩)))
    have hf : Function.Injective f := by
      rintro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq
      cases t₁ with
      | zero =>
        cases t₂ with
        | zero => rfl
        | basis _ => cases heq
        | restrict _ _ => cases heq
        | avg _ _ => cases heq
        | special _ _ => cases heq
      | basis n₁ =>
        cases t₂ with
        | zero => cases heq
        | basis n₂ =>
          have hn : n₁ = n₂ := Sum.inl.inj (Sum.inr.inj heq)
          subst hn
          rfl
        | restrict _ _ => cases heq
        | avg _ _ => cases heq
        | special _ _ => cases heq
      | restrict S₁ φ₁ =>
        cases t₂ with
        | zero => cases heq
        | basis _ => cases heq
        | restrict S₂ φ₂ =>
          obtain ⟨rfl, hsub⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj heq)))
          have hφ : φ₁ = φ₂ := congrArg Subtype.val hsub
          subst hφ
          rfl
        | avg _ _ => cases heq
        | special _ _ => cases heq
      | avg m₁ cs₁ =>
        cases t₂ with
        | zero => cases heq
        | basis _ => cases heq
        | restrict _ _ => cases heq
        | avg m₂ cs₂ =>
          have hsig := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq)))
          obtain ⟨rfl, hfun⟩ := Sigma.mk.inj_iff.mp hsig
          have hfun' := eq_of_heq hfun
          have hcs : cs₁ = cs₂ := funext fun i ↦ congrArg Subtype.val (congrFun hfun' i)
          subst hcs
          rfl
        | special _ _ => cases heq
      | special k₁ cs₁ =>
        cases t₂ with
        | zero => cases heq
        | basis _ => cases heq
        | restrict _ _ => cases heq
        | avg _ _ => cases heq
        | special k₂ cs₂ =>
          have hsig := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq)))
          obtain ⟨rfl, hfun⟩ := Sigma.mk.inj_iff.mp hsig
          have hfun' := eq_of_heq hfun
          have hcs : cs₁ = cs₂ := funext fun i ↦ congrArg Subtype.val (congrFun hfun' i)
          subst hcs
          rfl
    exact hf.countable

private theorem countable_preFunc : Countable PreFunc := by
  have : ∀ d : ℕ, Countable { t : PreFunc // preFuncDepth t ≤ d } := countable_preFuncDepth_le
  let g : PreFunc → Σ d : ℕ, { t : PreFunc // preFuncDepth t ≤ d } :=
    fun t ↦ ⟨preFuncDepth t, ⟨t, le_rfl⟩⟩
  have hg : Function.Injective g := fun _ _ h ↦
    congrArg (fun s : Σ d : ℕ, { t : PreFunc // preFuncDepth t ≤ d } ↦ s.2.1) h
  exact hg.countable

private theorem exists_injective_prefix :
    ∃ f : (Σ s : ℕ, Fin s → PreFunc) → ℕ, Function.Injective f := by
  have : Countable PreFunc := countable_preFunc
  have : ∀ s : ℕ, Countable (Fin s → PreFunc) := fun _ ↦ inferInstance
  exact Countable.exists_injective_nat _

/-- Root average length of `PreFunc.avg m _`, and `0` on other constructors. -/
def avgLen : PreFunc → ℕ
  | .avg m _ => m
  | _ => 0

/-- Producer/computation theorem for `avgLen` on `PreFunc.avg`. -/
@[simp]
theorem avgLen_avg (m : ℕ) (cs : Fin m → PreFunc) : avgLen (.avg m cs) = m := by
  rfl

/-- Predicate asserting that `h` has root constructor `PreFunc.avg j _`. -/
def IsAvgRoot (j : ℕ) : PreFunc → Prop
  | .avg j' _ => j' = j
  | _ => False

/-- Producer for `IsAvgRoot`: `PreFunc.avg j cs` satisfies `IsAvgRoot j`. -/
theorem isAvgRoot_avg (j : ℕ) (cs : Fin j → PreFunc) : IsAvgRoot j (.avg j cs) := by
  rfl

/-- `IsAvgRoot j h` produces a witness `cs` with `h = .avg j cs`. -/
theorem IsAvgRoot.exists_eq_avg {j : ℕ} {h : PreFunc} (hr : IsAvgRoot j h) :
    ∃ cs : Fin j → PreFunc, h = .avg j cs := by
  cases h with
  | zero => cases hr
  | basis _ => cases hr
  | restrict _ _ => cases hr
  | avg j' cs =>
    change j' = j at hr
    subst hr
    exact ⟨cs, rfl⟩
  | special _ _ => cases hr

/-- `IsAvgRoot j h` determines `avgLen h = j`. -/
theorem IsAvgRoot.avgLen_eq {j : ℕ} {h : PreFunc} (hr : IsAvgRoot j h) : avgLen h = j := by
  obtain ⟨cs, rfl⟩ := hr.exists_eq_avg
  rfl

/-- Injective coding function mapping finite prefixes `(s, h)` of `PreFunc` into `JStep` above
all constituent root average lengths. -/
def sigma (p : Σ s : ℕ, Fin s → PreFunc) : ℕ :=
  lacunarySeq
    (3 * Nat.pair (Classical.choose exists_injective_prefix p)
      ((Finset.univ.sup fun i : Fin p.1 ↦ avgLen (p.2 i)) + p.1 + 1) + 2)

/-- `sigma` always lands in `JStep`. -/
theorem sigma_mem_jStep (p : Σ s : ℕ, Fin s → PreFunc) : sigma p ∈ JStep :=
  ⟨Nat.pair (Classical.choose exists_injective_prefix p)
    ((Finset.univ.sup fun i : Fin p.1 ↦ avgLen (p.2 i)) + p.1 + 1), rfl⟩

/-- `sigma` is injective on all finite prefixes `(Σ s : ℕ, Fin s → PreFunc)`
(cf. `\label{thm:ubr-gte-prefunc-properties}`). -/
theorem sigma_injective : Function.Injective sigma := by
  intro p₁ p₂ heq
  let enc := Classical.choose exists_injective_prefix
  let bnd (p : Σ s : ℕ, Fin s → PreFunc) : ℕ :=
    (Finset.univ.sup fun i : Fin p.1 ↦ avgLen (p.2 i)) + p.1 + 1
  have hidx := lacunarySeq_strictMono.injective heq
  change 3 * Nat.pair (enc p₁) (bnd p₁) + 2 = 3 * Nat.pair (enc p₂) (bnd p₂) + 2 at hidx
  have hpair : Nat.pair (enc p₁) (bnd p₁) = Nat.pair (enc p₂) (bnd p₂) := by omega
  have henc : enc p₁ = enc p₂ := by
    have hu := congrArg Nat.unpair hpair
    simp only [Nat.unpair_pair] at hu
    exact (Prod.mk.inj hu).1
  exact (Classical.choose_spec exists_injective_prefix) henc

/-- `sigma p` strictly exceeds `avgLen (p.2 i)` for every `i : Fin p.1`. -/
theorem sigma_gt_max_avgLen (p : Σ s : ℕ, Fin s → PreFunc) (i : Fin p.1) :
    avgLen (p.2 i) < sigma p := by
  let enc := Classical.choose exists_injective_prefix p
  let bnd : ℕ := (Finset.univ.sup fun j : Fin p.1 ↦ avgLen (p.2 j)) + p.1 + 1
  have h1 : avgLen (p.2 i) < bnd := by
    have hsup : avgLen (p.2 i) ≤ Finset.univ.sup fun j : Fin p.1 ↦ avgLen (p.2 j) :=
      Finset.le_sup (f := fun j : Fin p.1 ↦ avgLen (p.2 j)) (Finset.mem_univ i)
    omega
  have h2 : bnd ≤ Nat.pair enc bnd := Nat.right_le_pair _ _
  have h3 : Nat.pair enc bnd < 3 * Nat.pair enc bnd + 2 := by omega
  exact lt_trans (lt_of_lt_of_le h1 (le_trans h2 h3.le)) (lt_lacunarySeq _)

/-! ### Section 4: Evaluation, Finite Support, and Validity Predicate -/

/-- Evaluation of a `PreFunc` syntax tree at coordinate `n : ℕ`. -/
def evalFunc : PreFunc → ℕ → ℝ
  | .zero, _ => 0
  | .basis i, n => if n = i then 1 else 0
  | .restrict S φ, n => if n ∈ S then evalFunc φ n else 0
  | .avg m cs, n => (1 / schlumprechtWeight m) * ∑ i : Fin m, evalFunc (cs i) n
  | .special k cs, n =>
    (1 / Real.sqrt (schlumprechtWeight k)) * ∑ i : Fin k, evalFunc (cs i) n

/-- Evaluation of `PreFunc.zero` is `0`. -/
@[simp]
theorem evalFunc_zero (n : ℕ) : evalFunc .zero n = 0 := by
  rfl

/-- Evaluation of `PreFunc.basis i` at `n`. -/
theorem evalFunc_basis (i n : ℕ) : evalFunc (.basis i) n = if n = i then 1 else 0 := by
  rfl

/-- Evaluation of `PreFunc.basis n` at `n` equals `1`. -/
@[simp]
theorem evalFunc_basis_self (n : ℕ) : evalFunc (.basis n) n = 1 := by
  simp [evalFunc]

/-- Evaluation of `PreFunc.restrict S φ` at `n`. -/
@[simp]
theorem evalFunc_restrict (S : Finset ℕ) (φ : PreFunc) (n : ℕ) :
    evalFunc (.restrict S φ) n = if n ∈ S then evalFunc φ n else 0 := by
  rfl

/-- Evaluation of `PreFunc.avg m cs` at `n`. -/
@[simp]
theorem evalFunc_avg (m : ℕ) (cs : Fin m → PreFunc) (n : ℕ) :
    evalFunc (.avg m cs) n = (1 / schlumprechtWeight m) * ∑ i : Fin m, evalFunc (cs i) n := by
  rfl

/-- Evaluation of `PreFunc.special k cs` at `n`. -/
@[simp]
theorem evalFunc_special (k : ℕ) (cs : Fin k → PreFunc) (n : ℕ) :
    evalFunc (.special k cs) n =
      (1 / Real.sqrt (schlumprechtWeight k)) * ∑ i : Fin k, evalFunc (cs i) n := by
  rfl

/-- Nonnegativity `0 ≤ evalFunc φ n` for every `φ : PreFunc` and `n : ℕ`. -/
theorem evalFunc_nonneg (φ : PreFunc) (n : ℕ) : 0 ≤ evalFunc φ n := by
  induction φ with
  | zero => simp [evalFunc]
  | basis i =>
    dsimp [evalFunc]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | restrict S ψ ih =>
    dsimp [evalFunc]
    split_ifs
    · exact ih
    · exact le_rfl
  | avg m cs ih =>
    dsimp [evalFunc]
    exact mul_nonneg (one_div_nonneg.mpr (schlumprechtWeight_nonneg m))
      (Finset.sum_nonneg fun i _ ↦ ih i)
  | special k cs ih =>
    dsimp [evalFunc]
    exact mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ ih i)

/-- Exact finite support `{n : ℕ | evalFunc φ n ≠ 0}` of a `PreFunc`. -/
def suppFunc : PreFunc → Finset ℕ
  | .zero => ∅
  | .basis i => {i}
  | .restrict S φ => S ∩ suppFunc φ
  | .avg m cs =>
      (Finset.univ.biUnion fun i ↦ suppFunc (cs i)).filter fun n ↦
        evalFunc (.avg m cs) n ≠ 0
  | .special k cs =>
      (Finset.univ.biUnion fun i ↦ suppFunc (cs i)).filter fun n ↦
        evalFunc (.special k cs) n ≠ 0

/-- Membership in `suppFunc φ` iff `evalFunc φ n ≠ 0`. -/
@[simp]
theorem mem_suppFunc_iff {φ : PreFunc} {n : ℕ} :
    n ∈ suppFunc φ ↔ evalFunc φ n ≠ 0 := by
  induction φ with
  | zero => simp [suppFunc, evalFunc]
  | basis i =>
    simp only [suppFunc, Finset.mem_singleton, evalFunc]
    split_ifs with h
    · simp [h]
    · simp [h]
  | restrict S ψ ih =>
    simp only [suppFunc, Finset.mem_inter, ih, evalFunc]
    split_ifs with hS
    · simp [hS]
    · simp [hS]
  | avg m cs ih =>
    simp only [suppFunc, Finset.mem_filter]
    refine ⟨fun h ↦ h.2, fun hne ↦ ⟨?_, hne⟩⟩
    by_contra hnot
    refine hne ?_
    rw [evalFunc_avg, Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
    by_contra hci
    exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (ih i).mpr hci⟩)
  | special k cs ih =>
    simp only [suppFunc, Finset.mem_filter]
    refine ⟨fun h ↦ h.2, fun hne ↦ ⟨?_, hne⟩⟩
    by_contra hnot
    refine hne ?_
    rw [evalFunc_special, Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
    by_contra hci
    exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (ih i).mpr hci⟩)

/-- Support of `PreFunc.restrict S φ` is contained in `S`. -/
theorem suppFunc_restrict_subset (S : Finset ℕ) (φ : PreFunc) :
    suppFunc (.restrict S φ) ⊆ S := by
  intro n hn
  rw [mem_suppFunc_iff] at hn
  dsimp [evalFunc] at hn
  by_contra hnot
  have hz : (if n ∈ S then evalFunc φ n else 0) = 0 := by simp [hnot]
  exact hn hz

/-- Strict block-successiveness of a finite tuple of `PreFunc`s. -/
def PairwiseBlockLt {m : ℕ} (cs : Fin m → PreFunc) : Prop :=
  ∀ ⦃i j : Fin m⦄, i < j → ∀ a ∈ suppFunc (cs i), ∀ b ∈ suppFunc (cs j), a < b

/-- Definitional characterization of `PairwiseBlockLt`. -/
theorem pairwiseBlockLt_iff {m : ℕ} {cs : Fin m → PreFunc} :
    PairwiseBlockLt cs ↔
      ∀ ⦃i j : Fin m⦄, i < j → ∀ a ∈ suppFunc (cs i), ∀ b ∈ suppFunc (cs j), a < b := by
  rfl

/-- Producer for `PairwiseBlockLt` on `Fin 0`. -/
theorem pairwiseBlockLt_zero (cs : Fin 0 → PreFunc) : PairwiseBlockLt cs :=
  fun i ↦ Fin.elim0 i

/-- Distinct children of a `PairwiseBlockLt` family have disjoint supports. -/
theorem PairwiseBlockLt.disjoint_suppFunc {m : ℕ} {cs : Fin m → PreFunc}
    (h : PairwiseBlockLt cs) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (suppFunc (cs i)) (suppFunc (cs j)) := by
  rw [Finset.disjoint_left]
  intro a hai haj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (h hlt a hai a haj).ne rfl
  · exact (h hgt a haj a hai).ne rfl

/-- Validity predicate carving out Gowers' norming functional set
$K_G \subseteq \mathrm{PreFunc}$. -/
inductive IsValidFunc : PreFunc → Prop
  | zero : IsValidFunc .zero
  | basis (n : ℕ) : IsValidFunc (.basis n)
  | restrict (S : Finset ℕ) (φ : PreFunc) : IsValidFunc φ → IsValidFunc (.restrict S φ)
  | avg (m : ℕ) (cs : Fin m → PreFunc) :
      2 ≤ m →
      (∀ i : Fin m, IsValidFunc (cs i)) →
      PairwiseBlockLt cs →
      IsValidFunc (.avg m cs)
  | special (k : ℕ) (cs : Fin k → PreFunc) :
      k ∈ KSet →
      (∀ i : Fin k, IsValidFunc (cs i)) →
      (∀ h0 : 0 < k, ∃ j₁ ∈ JInit, k < j₁ ∧ IsAvgRoot j₁ (cs ⟨0, h0⟩)) →
      (∀ (s : ℕ) (hs : s + 1 < k),
        IsAvgRoot (sigma ⟨s + 1, fun r : Fin (s + 1) ↦ cs ⟨r.1, Nat.lt_trans r.2 hs⟩⟩)
          (cs ⟨s + 1, hs⟩)) →
      PairwiseBlockLt cs →
      IsValidFunc (.special k cs)

/-- Producer for `IsValidFunc`: `PreFunc.zero` is valid. -/
theorem isValidFunc_zero : IsValidFunc .zero :=
  IsValidFunc.zero

/-- Producer for `IsValidFunc`: `PreFunc.basis n` is valid. -/
theorem isValidFunc_basis (n : ℕ) : IsValidFunc (.basis n) :=
  IsValidFunc.basis n

/-- For every `j` with `2 ≤ j`, there exists a valid `PreFunc` satisfying `IsAvgRoot j`
(namely the `j`-average of the first `j` coordinate basis functionals). -/
theorem exists_isValidFunc_isAvgRoot {j : ℕ} (hj : 2 ≤ j) :
    ∃ φ : PreFunc, IsValidFunc φ ∧ IsAvgRoot j φ := by
  refine ⟨.avg j fun i ↦ .basis i.1, IsValidFunc.avg j _ hj (fun i ↦ .basis i.1) ?_, rfl⟩
  intro a b hab x hx y hy
  have hxa : x = a.1 := by
    by_contra h
    exact (mem_suppFunc_iff.mp hx) (by simp [evalFunc, h])
  have hyb : y = b.1 := by
    by_contra h
    exact (mem_suppFunc_iff.mp hy) (by simp [evalFunc, h])
  exact hxa ▸ hyb ▸ hab

private theorem sum_evalFunc_le_one {m : ℕ} {cs : Fin m → PreFunc}
    (hblk : PairwiseBlockLt cs) (n : ℕ) (hle : ∀ i : Fin m, evalFunc (cs i) n ≤ 1) :
    ∑ i : Fin m, evalFunc (cs i) n ≤ 1 := by
  by_cases hex : ∃ i : Fin m, n ∈ suppFunc (cs i)
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · exact hle i₀
    · intro j _ hji
      by_contra hne
      exact Finset.disjoint_left.mp (hblk.disjoint_suppFunc hji)
        (mem_suppFunc_iff.mpr hne) hi₀
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro i _
      have hnot := hex i
      rwa [mem_suppFunc_iff, not_not] at hnot

/-- Every valid functional satisfies `evalFunc φ n ≤ 1` at every coordinate `n : ℕ`. -/
theorem evalFunc_le_one {φ : PreFunc} (hφ : IsValidFunc φ) (n : ℕ) : evalFunc φ n ≤ 1 := by
  induction hφ with
  | zero =>
    dsimp [evalFunc]
    exact zero_le_one
  | basis i =>
    dsimp [evalFunc]
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  | restrict S ψ _ ih =>
    dsimp [evalFunc]
    split_ifs
    · exact ih
    · exact zero_le_one
  | avg m cs hm _ hblk ih =>
    dsimp [evalFunc]
    have hsum_le : ∑ i : Fin m, evalFunc (cs i) n ≤ 1 := sum_evalFunc_le_one hblk n ih
    have hfm : 1 ≤ schlumprechtWeight m := one_le_schlumprechtWeight (by omega)
    have hdiv : 1 / schlumprechtWeight m ≤ 1 :=
      (div_le_one (schlumprechtWeight_pos (by omega))).mpr hfm
    calc (1 / schlumprechtWeight m) * ∑ i : Fin m, evalFunc (cs i) n
        ≤ 1 * 1 := mul_le_mul hdiv hsum_le
          (Finset.sum_nonneg fun i _ ↦ evalFunc_nonneg (cs i) n) zero_le_one
      _ = 1 := mul_one 1
  | special k cs hk _ _ _ hblk ih =>
    dsimp [evalFunc]
    have hsum_le : ∑ i : Fin k, evalFunc (cs i) n ≤ 1 := sum_evalFunc_le_one hblk n ih
    have hsqrt : 1 ≤ Real.sqrt (schlumprechtWeight k) :=
      le_trans (by norm_num) (ten_lt_sqrt_schlumprechtWeight_of_mem_kSet hk).le
    have hsqrt_pos : 0 < Real.sqrt (schlumprechtWeight k) := lt_of_lt_of_le zero_lt_one hsqrt
    have hdiv : 1 / Real.sqrt (schlumprechtWeight k) ≤ 1 :=
      (div_le_one hsqrt_pos).mpr hsqrt
    calc (1 / Real.sqrt (schlumprechtWeight k)) * ∑ i : Fin k, evalFunc (cs i) n
        ≤ 1 * 1 := mul_le_mul hdiv hsum_le
          (Finset.sum_nonneg fun i _ ↦ evalFunc_nonneg (cs i) n) zero_le_one
      _ = 1 := mul_one 1

/-- Pointwise bound `evalFunc (.avg m cs) n ≤ 1 / f(m)` for every valid `.avg m cs`. -/
theorem evalFunc_avg_le_inv_schlumprechtWeight {m : ℕ} {cs : Fin m → PreFunc}
    (hval : ∀ i : Fin m, IsValidFunc (cs i)) (hblk : PairwiseBlockLt cs) (n : ℕ) :
    evalFunc (.avg m cs) n ≤ 1 / schlumprechtWeight m := by
  dsimp [evalFunc]
  have hsum_le : ∑ i : Fin m, evalFunc (cs i) n ≤ 1 :=
    sum_evalFunc_le_one hblk n fun i ↦ evalFunc_le_one (hval i) n
  calc (1 / schlumprechtWeight m) * ∑ i : Fin m, evalFunc (cs i) n
      ≤ (1 / schlumprechtWeight m) * 1 :=
        mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr (schlumprechtWeight_nonneg m))
    _ = 1 / schlumprechtWeight m := mul_one _

/-- For any valid `.avg m cs` and finite sum of nonnegative weights `w : ℕ → ℝ`, the pairing over
`suppFunc (.avg m cs)` is at most `(∑ n ∈ S, w n) / f(m)` whenever `w` vanishes outside `S`. -/
theorem evalFunc_avg_le_norm_l1_div {m : ℕ} {cs : Fin m → PreFunc}
    (hval : ∀ i : Fin m, IsValidFunc (cs i)) (hblk : PairwiseBlockLt cs)
    {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (S : Finset ℕ) (hS : ∀ n, n ∉ S → w n = 0) :
    ∑ n ∈ suppFunc (.avg m cs), evalFunc (.avg m cs) n * w n ≤
      (∑ n ∈ S, w n) / schlumprechtWeight m := by
  have hsub : ∑ n ∈ suppFunc (.avg m cs), evalFunc (.avg m cs) n * w n =
      ∑ n ∈ suppFunc (.avg m cs) ∩ S, evalFunc (.avg m cs) n * w n := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun n hn hnot ↦ ?_
    have hnS : n ∉ S := fun h ↦ hnot (Finset.mem_inter.mpr ⟨hn, h⟩)
    rw [hS n hnS, mul_zero]
  rw [hsub, div_eq_inv_mul, ← one_div]
  calc ∑ n ∈ suppFunc (.avg m cs) ∩ S, evalFunc (.avg m cs) n * w n
      ≤ ∑ n ∈ suppFunc (.avg m cs) ∩ S, (1 / schlumprechtWeight m) * w n :=
        Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_right (evalFunc_avg_le_inv_schlumprechtWeight hval hblk n) (hw n)
    _ ≤ ∑ n ∈ S, (1 / schlumprechtWeight m) * w n :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun n _ _ ↦
          mul_nonneg (one_div_nonneg.mpr (schlumprechtWeight_nonneg m)) (hw n)
    _ = (1 / schlumprechtWeight m) * ∑ n ∈ S, w n := (Finset.mul_sum _ _ _).symm

/-- Pointwise bound `evalFunc (.special k cs) n ≤ 1 / √f(k)` for valid children in block order. -/
theorem evalFunc_special_le_inv_sqrt_schlumprechtWeight {k : ℕ} {cs : Fin k → PreFunc}
    (hval : ∀ i : Fin k, IsValidFunc (cs i)) (hblk : PairwiseBlockLt cs) (n : ℕ) :
    evalFunc (.special k cs) n ≤ 1 / Real.sqrt (schlumprechtWeight k) := by
  rw [evalFunc_special]
  have hsum_le : ∑ i : Fin k, evalFunc (cs i) n ≤ 1 :=
    sum_evalFunc_le_one hblk n fun i ↦ evalFunc_le_one (hval i) n
  calc (1 / Real.sqrt (schlumprechtWeight k)) * ∑ i : Fin k, evalFunc (cs i) n
      ≤ (1 / Real.sqrt (schlumprechtWeight k)) * 1 :=
        mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr (Real.sqrt_nonneg _))
    _ = 1 / Real.sqrt (schlumprechtWeight k) := mul_one _

/-- `ℓ_1` pairing bound `(∑ n ∈ S, w n) / √f(k)` for `.special k cs` with valid block children. -/
theorem evalFunc_special_le_norm_l1_div {k : ℕ} {cs : Fin k → PreFunc}
    (hval : ∀ i : Fin k, IsValidFunc (cs i)) (hblk : PairwiseBlockLt cs)
    {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (S : Finset ℕ) (hS : ∀ n, n ∉ S → w n = 0) :
    ∑ n ∈ suppFunc (.special k cs), evalFunc (.special k cs) n * w n ≤
      (∑ n ∈ S, w n) / Real.sqrt (schlumprechtWeight k) := by
  have hsub : ∑ n ∈ suppFunc (.special k cs), evalFunc (.special k cs) n * w n =
      ∑ n ∈ suppFunc (.special k cs) ∩ S, evalFunc (.special k cs) n * w n := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun n hn hnot ↦ ?_
    have hnS : n ∉ S := fun h ↦ hnot (Finset.mem_inter.mpr ⟨hn, h⟩)
    rw [hS n hnS, mul_zero]
  rw [hsub, div_eq_inv_mul, ← one_div]
  calc ∑ n ∈ suppFunc (.special k cs) ∩ S, evalFunc (.special k cs) n * w n
      ≤ ∑ n ∈ suppFunc (.special k cs) ∩ S, (1 / Real.sqrt (schlumprechtWeight k)) * w n :=
        Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_right
            (evalFunc_special_le_inv_sqrt_schlumprechtWeight hval hblk n) (hw n)
    _ ≤ ∑ n ∈ S, (1 / Real.sqrt (schlumprechtWeight k)) * w n :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun n _ _ ↦
          mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (hw n)
    _ = (1 / Real.sqrt (schlumprechtWeight k)) * ∑ n ∈ S, w n := (Finset.mul_sum _ _ _).symm

/-- Weight-extraction theorem for valid special sequences: every child `cs i` of a valid
`PreFunc.special k cs` is a valid `.avg j_i _` with `j_i ∈ JSet`, `k < j_i`, and strictly
increasing weights `i < i' → j_i < j_{i'}`. -/
theorem IsValidFunc.special_weights {k : ℕ} {cs : Fin k → PreFunc}
    (h0 : ∀ hk0 : 0 < k, ∃ j₁ ∈ JInit, k < j₁ ∧ IsAvgRoot j₁ (cs ⟨0, hk0⟩))
    (hstep : ∀ (s : ℕ) (hs : s + 1 < k),
      IsAvgRoot (sigma ⟨s + 1, fun r : Fin (s + 1) ↦ cs ⟨r.1, Nat.lt_trans r.2 hs⟩⟩)
        (cs ⟨s + 1, hs⟩)) :
    (∀ i : Fin k, avgLen (cs i) ∈ JSet ∧ k < avgLen (cs i) ∧
      ∃ sub : Fin (avgLen (cs i)) → PreFunc, cs i = .avg (avgLen (cs i)) sub) ∧
    StrictMono (fun i : Fin k ↦ avgLen (cs i)) := by
  have hroot : ∀ i : Fin k, avgLen (cs i) ∈ JSet ∧
      ∃ sub : Fin (avgLen (cs i)) → PreFunc, cs i = .avg (avgLen (cs i)) sub := by
    intro ⟨i, hi⟩
    rcases i with _ | s
    · obtain ⟨j₁, hj₁, _, hr0⟩ := h0 hi
      have hlen : avgLen (cs ⟨0, hi⟩) = j₁ := hr0.avgLen_eq
      obtain ⟨sub, hsub⟩ := hr0.exists_eq_avg
      refine ⟨hlen ▸ mem_jSet_of_mem_jInit hj₁, ?_⟩
      rw [hsub]
      exact ⟨sub, rfl⟩
    · have hrs := hstep s hi
      have hlen : avgLen (cs ⟨s + 1, hi⟩) =
          sigma ⟨s + 1, fun r : Fin (s + 1) ↦ cs ⟨r.1, Nat.lt_trans r.2 hi⟩⟩ :=
        hrs.avgLen_eq
      obtain ⟨sub, hsub⟩ := hrs.exists_eq_avg
      refine ⟨hlen ▸ mem_jSet_of_mem_jStep (sigma_mem_jStep _), ?_⟩
      rw [hsub]
      exact ⟨sub, rfl⟩
  have hmono : StrictMono (fun i : Fin k ↦ avgLen (cs i)) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ (hab : a < b)
    have hstep_lt : ∀ (s : ℕ) (hs : s + 1 < k),
        avgLen (cs ⟨s, Nat.lt_of_succ_lt hs⟩) < avgLen (cs ⟨s + 1, hs⟩) := by
      intro s hs
      have hrs := (hstep s hs).avgLen_eq
      rw [hrs]
      exact sigma_gt_max_avgLen ⟨s + 1, fun r : Fin (s + 1) ↦ cs ⟨r.1, Nat.lt_trans r.2 hs⟩⟩
        ⟨s, Nat.lt_succ_self s⟩
    induction b, hab using Nat.le_induction with
    | base => exact hstep_lt a hb
    | succ m _ ih =>
      exact lt_trans (ih (Nat.lt_of_succ_lt hb)) (hstep_lt m hb)
  refine ⟨fun i ↦ ⟨(hroot i).1, ?_, (hroot i).2⟩, hmono⟩
  have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le i.1) i.2
  obtain ⟨j₁, _, hkj₁, hr0⟩ := h0 hk0
  have h0_eq : avgLen (cs ⟨0, hk0⟩) = j₁ := hr0.avgLen_eq
  have hle : avgLen (cs ⟨0, hk0⟩) ≤ avgLen (cs i) :=
    hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  omega

end PaperLib.GowersTight
