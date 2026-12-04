module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two-Scale Block Recurrence and Stretched-Exponential Decay

This module formalizes the two-scale block recurrence method: given an antitone nonnegative
sequence `g : ℕ → ℝ` whose value contracts across blocks of linearly growing length
`blockStepSeq m b k` with an exponentially small forcing term `a₁ * a₂ ^ (blockStepSeq m b k)`,
the block subsequence decays geometrically and the full sequence `g n` decays at the
stretched-exponential rate `c₁ * exp (-c₂ * √n)`.

## Main definitions

* `PaperLib.Real.blockStepSeq`: recursive integer block-length sequence `0 ↦ m`,
  `k + 1 ↦ ⌊blockStepSeq m b k + b⌋₊ + 1`.
* `PaperLib.Real.blockCumSum`: cumulative block endpoints
  `k ↦ ∑ i ∈ Finset.range k, blockStepSeq m b i`.

## Main results

* `PaperLib.Real.blockStepSeq_pos_of_pos`, `PaperLib.Real.strictMono_blockStepSeq`,
  `PaperLib.Real.blockStepSeq_ge_add_mul`, `PaperLib.Real.blockStepSeq_le_add_mul`:
  monotonicity, positivity, and linear growth envelopes for `blockStepSeq`.
* `PaperLib.Real.blockCumSum_strictMono`, `PaperLib.Real.blockCumSum_le_quadratic`,
  `PaperLib.Real.exists_blockCumSum_le_lt`: strict monotonicity, quadratic upper bound,
  and index bracketing for `blockCumSum`.
* `PaperLib.Real.block_recurrence_le_pow`: geometric decay `g (blockCumSum m b k) ≤ γ ^ k * g 0`
  along block endpoints (`γ = (r + 1) / 2`, `b = Real.log γ / Real.log a₂`), covering both
  `r = 0` and `0 < r < 1`.
* `PaperLib.Real.exists_stretchedExp_le_of_block_recurrence`: full stretched-exponential decay
  `∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n, g n ≤ c₁ * Real.exp (-c₂ * Real.sqrt n)` from the block
  recurrence.
* `PaperLib.Real.exists_stretchedExp_le_of_two_scale_contraction`,
  `PaperLib.Real.exists_stretchedExp_le_of_two_scale_contraction_uniform`: automatic-threshold and
  uniform-constant stretched-exponential decay from the universal two-scale contraction
  `g (n + ℓ) ≤ r * (g n + a₁ * a₂ ^ ℓ)`.

## References

* P. Diaconis and D. Freedman, *Iterated Random Functions*, SIAM Review 41 (1999), 45–76,
  DOI: `10.1137/s0036144598338446`.
* W. B. Wu and X. Shao, *Limit theorems for iterated random functions*, Journal of Applied
  Probability 41 (2004), 425–436, DOI: `10.1239/jap/1082999076`.
* S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer-Verlag,
  London, 1993, DOI: `10.1007/978-1-4471-3267-7`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, DOI: `10.1093/acprof:oso/9780199535255.001.0001`.
-/

public section

open Filter Finset
open scoped BigOperators

namespace PaperLib.Real

/-! ### 1. Block step lengths and cumulative block endpoints -/

section BlockSequences

/-- Recursive block-length sequence starting at `m : ℕ` with real increment `b : ℝ`:
`blockStepSeq m b 0 = m` and `blockStepSeq m b (k + 1) = ⌊blockStepSeq m b k + b⌋₊ + 1`. -/
noncomputable def blockStepSeq (m : ℕ) (b : ℝ) : ℕ → ℕ
  | 0 => m
  | k + 1 => Nat.floor ((blockStepSeq m b k : ℝ) + b) + 1

/-- Definitional equation for `PaperLib.Real.blockStepSeq` at `0`. -/
@[simp, grind =]
theorem blockStepSeq_zero (m : ℕ) (b : ℝ) : blockStepSeq m b 0 = m := by
  unfold blockStepSeq; rfl

/-- Definitional equation for `PaperLib.Real.blockStepSeq` at `k + 1`. -/
@[simp, grind =]
theorem blockStepSeq_succ (m : ℕ) (b : ℝ) (k : ℕ) :
    blockStepSeq m b (k + 1) = Nat.floor ((blockStepSeq m b k : ℝ) + b) + 1 := by
  conv_lhs => unfold blockStepSeq

/-- One-step real lower bound: `(blockStepSeq m b k : ℝ) + b < blockStepSeq m b (k + 1)`. -/
theorem blockStepSeq_add_lt_succ (m : ℕ) (b : ℝ) (k : ℕ) :
    (blockStepSeq m b k : ℝ) + b < (blockStepSeq m b (k + 1) : ℝ) := by
  rw [blockStepSeq_succ, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

/-- One-step real upper bound: `blockStepSeq m b (k + 1) ≤ blockStepSeq m b k + b + 1`
whenever `0 ≤ b`. -/
theorem blockStepSeq_succ_le_add_one {m : ℕ} {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    (blockStepSeq m b (k + 1) : ℝ) ≤ (blockStepSeq m b k : ℝ) + b + 1 := by
  rw [blockStepSeq_succ, Nat.cast_add, Nat.cast_one]
  have hnn : 0 ≤ (blockStepSeq m b k : ℝ) + b := by positivity
  linarith [Nat.floor_le hnn]

/-- Strict monotonicity of `blockStepSeq m b` when `0 ≤ b`. -/
theorem strictMono_blockStepSeq {m : ℕ} {b : ℝ} (hb : 0 ≤ b) :
    StrictMono (blockStepSeq m b) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hlt : (blockStepSeq m b k : ℝ) < (blockStepSeq m b (k + 1) : ℝ) :=
    lt_of_le_of_lt (le_add_of_nonneg_right hb) (blockStepSeq_add_lt_succ m b k)
  exact_mod_cast hlt

/-- Positivity of `blockStepSeq m b k` for every `k` when `0 < m` and `0 ≤ b`. -/
theorem blockStepSeq_pos_of_pos {m : ℕ} {b : ℝ} (hm : 0 < m) (hb : 0 ≤ b) (k : ℕ) :
    0 < blockStepSeq m b k := by
  have hle : m ≤ blockStepSeq m b k := by
    simpa [blockStepSeq_zero] using (strictMono_blockStepSeq hb).monotone (Nat.zero_le k)
  exact lt_of_lt_of_le hm hle

/-- Linear lower bound: `(m : ℝ) + (k : ℝ) * b ≤ blockStepSeq m b k`. -/
theorem blockStepSeq_ge_add_mul (m : ℕ) (b : ℝ) (k : ℕ) :
    (m : ℝ) + (k : ℝ) * b ≤ (blockStepSeq m b k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (blockStepSeq_add_lt_succ m b k).le
    rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- Linear upper bound: `blockStepSeq m b k ≤ (m : ℝ) + (k : ℝ) * (b + 1)` when `0 ≤ b`. -/
theorem blockStepSeq_le_add_mul {m : ℕ} {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    (blockStepSeq m b k : ℝ) ≤ (m : ℝ) + (k : ℝ) * (b + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := blockStepSeq_succ_le_add_one (m := m) hb k
    rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- Cumulative block endpoints `blockCumSum m b k = ∑ i ∈ Finset.range k, blockStepSeq m b i`. -/
noncomputable def blockCumSum (m : ℕ) (b : ℝ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, blockStepSeq m b i

/-- Definitional expansion of `PaperLib.Real.blockCumSum`. -/
theorem blockCumSum_def (m : ℕ) (b : ℝ) (k : ℕ) :
    blockCumSum m b k = ∑ i ∈ Finset.range k, blockStepSeq m b i := by
  unfold blockCumSum; rfl

/-- `blockCumSum m b 0 = 0`. -/
@[simp, grind =]
theorem blockCumSum_zero (m : ℕ) (b : ℝ) : blockCumSum m b 0 = 0 := by
  simp [blockCumSum_def]

/-- `blockCumSum m b (k + 1) = blockCumSum m b k + blockStepSeq m b k`. -/
@[simp, grind =]
theorem blockCumSum_succ (m : ℕ) (b : ℝ) (k : ℕ) :
    blockCumSum m b (k + 1) = blockCumSum m b k + blockStepSeq m b k := by
  rw [blockCumSum_def, blockCumSum_def, Finset.sum_range_succ]

/-- Strict monotonicity of `blockCumSum m b` when `0 < m` and `0 ≤ b`. -/
theorem blockCumSum_strictMono {m : ℕ} {b : ℝ} (hm : 0 < m) (hb : 0 ≤ b) :
    StrictMono (blockCumSum m b) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [blockCumSum_succ]
  exact Nat.lt_add_of_pos_right (blockStepSeq_pos_of_pos hm hb k)

private theorem sum_range_cast_nat (k : ℕ) :
    (∑ i ∈ Finset.range k, (i : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Quadratic upper bound on cumulative block endpoints: for `0 ≤ b` and every `k : ℕ`,
`(blockCumSum m b k : ℝ) ≤ ((m : ℝ) + (b + 1) / 2) * (k : ℝ) ^ 2`. -/
theorem blockCumSum_le_quadratic {m : ℕ} {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    (blockCumSum m b k : ℝ) ≤ ((m : ℝ) + (b + 1) / 2) * (k : ℝ) ^ 2 := by
  have hsum_le : (blockCumSum m b k : ℝ) ≤ ∑ i ∈ Finset.range k, ((m : ℝ) + (i : ℝ) * (b + 1)) := by
    rw [blockCumSum_def, Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ ↦ blockStepSeq_le_add_mul hb i
  have hsum_eval :
      ∑ i ∈ Finset.range k, ((m : ℝ) + (i : ℝ) * (b + 1)) =
        (k : ℝ) * (m : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2 * (b + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, sum_range_cast_nat]
  rw [hsum_eval] at hsum_le
  have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    cases k with
    | zero => simp
    | succ n =>
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
  have htri : (k : ℝ) * ((k : ℝ) - 1) / 2 ≤ (k : ℝ) ^ 2 / 2 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have : (0 : ℝ) ≤ b + 1 := by linarith
  calc
    (blockCumSum m b k : ℝ)
        ≤ (k : ℝ) * (m : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2 * (b + 1) := hsum_le
    _ ≤ (k : ℝ) ^ 2 * (m : ℝ) + (k : ℝ) ^ 2 / 2 * (b + 1) := by
        gcongr
    _ = ((m : ℝ) + (b + 1) / 2) * (k : ℝ) ^ 2 := by ring

/-- Index bracketing: whenever `0 < m` and `0 ≤ b`, every `n : ℕ` lies in a unique block interval
`blockCumSum m b k ≤ n < blockCumSum m b (k + 1)`. -/
theorem exists_blockCumSum_le_lt {m : ℕ} {b : ℝ} (hm : 0 < m) (hb : 0 ≤ b) (n : ℕ) :
    ∃ k : ℕ, blockCumSum m b k ≤ n ∧ n < blockCumSum m b (k + 1) := by
  have hmono : StrictMono (blockCumSum m b) := blockCumSum_strictMono hm hb
  have hex : ∃ j : ℕ, n < blockCumSum m b j :=
    ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hmono.id_le (n + 1))⟩
  classical
  let j := Nat.find hex
  have hj_spec : n < blockCumSum m b j := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra hj0
    have h0 : j = 0 := Nat.eq_zero_of_not_pos hj0
    rw [h0, blockCumSum_zero] at hj_spec
    exact Nat.not_lt_zero n hj_spec
  refine ⟨j - 1, ?_, ?_⟩
  · have hlt : j - 1 < j := Nat.sub_lt hj_pos Nat.one_pos
    exact not_lt.mp (Nat.find_min hex hlt)
  · rwa [Nat.sub_add_cancel hj_pos]

end BlockSequences

/-! ### 2. Block Lyapunov recurrence and stretched-exponential decay -/

section BlockLyapunovDecay

/-- Geometric decay along block endpoints: for `0 ≤ r < 1`, `0 < a₂ < 1`, `0 ≤ a₁`,
`γ = (r + 1) / 2`, `b = Real.log γ / Real.log a₂`, if
`r * a₁ * a₂ ^ m ≤ ((1 - r) / 2) * g 0`, and
`∀ k, g (blockCumSum m b (k + 1)) ≤ r * (g (blockCumSum m b k) + a₁ * a₂ ^ (blockStepSeq m b k))`,
then `g (blockCumSum m b k) ≤ γ ^ k * g 0` for every `k : ℕ`. -/
theorem block_recurrence_le_pow {g : ℕ → ℝ} {r a₁ a₂ : ℝ} {m : ℕ}
    (hr_nn : 0 ≤ r) (hr_lt : r < 1) (ha₁_nn : 0 ≤ a₁) (ha₂_pos : 0 < a₂) (ha₂_lt : a₂ < 1)
    (hm_init : r * a₁ * a₂ ^ m ≤ ((1 - r) / 2) * g 0)
    (hstep : ∀ k : ℕ,
      g (blockCumSum m (Real.log ((r + 1) / 2) / Real.log a₂) (k + 1)) ≤
        r * (g (blockCumSum m (Real.log ((r + 1) / 2) / Real.log a₂) k) +
          a₁ * a₂ ^ (blockStepSeq m (Real.log ((r + 1) / 2) / Real.log a₂) k)))
    (k : ℕ) :
    g (blockCumSum m (Real.log ((r + 1) / 2) / Real.log a₂) k) ≤ ((r + 1) / 2) ^ k * g 0 := by
  set γ : ℝ := (r + 1) / 2
  set b : ℝ := Real.log γ / Real.log a₂
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < 1 := by dsimp [γ]; linarith
  have : Real.log γ < 0 := Real.log_neg hγ_pos hγ_lt
  have hloga₂_neg : Real.log a₂ < 0 := Real.log_neg ha₂_pos ha₂_lt
  have hpow_step : ∀ j : ℕ, a₂ ^ (blockStepSeq m b j) ≤ γ ^ j * a₂ ^ m := by
    intro j
    have hge : (m : ℝ) + (j : ℝ) * b ≤ (blockStepSeq m b j : ℝ) :=
      blockStepSeq_ge_add_mul m b j
    have hrpow : a₂ ^ ((blockStepSeq m b j : ℝ)) ≤ a₂ ^ ((m : ℝ) + (j : ℝ) * b) :=
      Real.rpow_le_rpow_of_exponent_ge ha₂_pos ha₂_lt.le hge
    rw [Real.rpow_natCast] at hrpow
    refine hrpow.trans_eq ?_
    rw [Real.rpow_add ha₂_pos, Real.rpow_natCast, mul_comm (j : ℝ) b,
      Real.rpow_mul ha₂_pos.le, Real.rpow_natCast, mul_comm (a₂ ^ m)]
    congr 1
    have hba : a₂ ^ b = γ := by
      rw [Real.rpow_def_of_pos ha₂_pos]
      have hmul : Real.log a₂ * b = Real.log γ := by
        dsimp [b]
        exact mul_div_cancel₀ (Real.log γ) hloga₂_neg.ne
      rw [hmul, Real.exp_log hγ_pos]
    rw [hba]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hstep k
    have h2 : r * a₁ * a₂ ^ (blockStepSeq m b k) ≤ γ ^ k * (((1 - r) / 2) * g 0) := by
      calc
        r * a₁ * a₂ ^ (blockStepSeq m b k)
            ≤ r * a₁ * (γ ^ k * a₂ ^ m) :=
              mul_le_mul_of_nonneg_left (hpow_step k) (mul_nonneg hr_nn ha₁_nn)
        _ = γ ^ k * (r * a₁ * a₂ ^ m) := by ring
        _ ≤ γ ^ k * (((1 - r) / 2) * g 0) :=
              mul_le_mul_of_nonneg_left hm_init (pow_nonneg hγ_pos.le k)
    calc
      g (blockCumSum m b (k + 1))
          ≤ r * (g (blockCumSum m b k) + a₁ * a₂ ^ (blockStepSeq m b k)) := h1
      _ = r * g (blockCumSum m b k) + r * a₁ * a₂ ^ (blockStepSeq m b k) := by ring
      _ ≤ r * (γ ^ k * g 0) + γ ^ k * (((1 - r) / 2) * g 0) :=
            add_le_add (mul_le_mul_of_nonneg_left ih hr_nn) h2
      _ = γ ^ (k + 1) * g 0 := by
            rw [pow_succ]
            dsimp [γ]
            ring

private lemma blockRecurrence_gamma_lt_exp_neg {r a₁ a₂ g₀ : ℝ} {m : ℕ}
    (hm : 0 < m) (hr_nn : 0 ≤ r) (hr_lt : r < 1) (ha₁_nn : 0 ≤ a₁) (ha₂_pos : 0 < a₂)
    (ha₂_lt : a₂ < 1) (hg₀_nn : 0 ≤ g₀)
    {g : ℕ → ℝ} (hg_anti : Antitone g) (hg0 : g 0 = g₀)
    (hm_init : r * a₁ * a₂ ^ m ≤ ((1 - r) / 2) * g₀)
    (hstep : ∀ k : ℕ,
      g (blockCumSum m (Real.log ((r + 1) / 2) / Real.log a₂) (k + 1)) ≤
        r * (g (blockCumSum m (Real.log ((r + 1) / 2) / Real.log a₂) k) +
          a₁ * a₂ ^ (blockStepSeq m (Real.log ((r + 1) / 2) / Real.log a₂) k)))
    (n : ℕ) :
    g n ≤ (((r + 1) / 2)⁻¹ * (g₀ + 1)) *
      Real.exp (-((-Real.log ((r + 1) / 2)) /
        Real.sqrt ((m : ℝ) + (Real.log ((r + 1) / 2) / Real.log a₂ + 1) / 2)) * Real.sqrt n) := by
  set γ : ℝ := (r + 1) / 2
  set b : ℝ := Real.log γ / Real.log a₂
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < 1 := by dsimp [γ]; linarith
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ_pos hγ_lt
  have hloga₂_neg : Real.log a₂ < 0 := Real.log_neg ha₂_pos ha₂_lt
  have hb_pos : 0 < b := div_pos_of_neg_of_neg hlogγ_neg hloga₂_neg
  set C : ℝ := (m : ℝ) + (b + 1) / 2
  have hC_pos : 0 < C := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    dsimp [C]; linarith
  set c₂ : ℝ := (-Real.log γ) / Real.sqrt C
  set c₁ : ℝ := γ⁻¹ * (g₀ + 1)
  obtain ⟨k, hle_n, hn_lt⟩ := exists_blockCumSum_le_lt hm hb_pos.le n
  have hgn_le : g n ≤ γ ^ k * g₀ := by
    have hrec := block_recurrence_le_pow hr_nn hr_lt ha₁_nn ha₂_pos ha₂_lt
      (hg0.symm ▸ hm_init) hstep k
    exact (hg_anti hle_n).trans (hrec.trans_eq (by rw [hg0]))
  have hn_quad : (n : ℝ) ≤ C * ((k + 1 : ℕ) : ℝ) ^ 2 :=
    (show (n : ℝ) ≤ (blockCumSum m b (k + 1) : ℝ) by exact_mod_cast hn_lt.le).trans
      (blockCumSum_le_quadratic hb_pos.le (k + 1))
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt C * ((k + 1 : ℕ) : ℝ) := by
    calc
      Real.sqrt (n : ℝ) ≤ Real.sqrt (C * ((k + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hn_quad
      _ = Real.sqrt C * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_mul hC_pos.le _
      _ = Real.sqrt C * ((k + 1 : ℕ) : ℝ) := by rw [Real.sqrt_sq (Nat.cast_nonneg (k + 1))]
  have hk1_ge : Real.sqrt (n : ℝ) / Real.sqrt C ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hC_pos)]
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    linarith [hcast ▸ hsqrt_le]
  have hγ_le_exp : γ ^ k ≤ γ⁻¹ * Real.exp (-c₂ * Real.sqrt n) := by
    have hmul_neg : ((k : ℝ) + 1) * Real.log γ ≤ (Real.sqrt (n : ℝ) / Real.sqrt C) * Real.log γ :=
      mul_le_mul_of_nonpos_right hk1_ge hlogγ_neg.le
    have hpow_eq : γ ^ (k + 1) = Real.exp (((k : ℝ) + 1) * Real.log γ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hγ_pos, Nat.cast_add, Nat.cast_one, mul_comm]
    have hγ_succ : γ ^ (k + 1) ≤ Real.exp (-c₂ * Real.sqrt n) := by
      rw [hpow_eq, show -c₂ * Real.sqrt n = (Real.sqrt (n : ℝ) / Real.sqrt C) * Real.log γ by
        dsimp [c₂]; ring]
      exact Real.exp_le_exp.mpr hmul_neg
    rw [show γ ^ k = γ⁻¹ * γ ^ (k + 1) by rw [pow_succ', inv_mul_cancel_left₀ hγ_pos.ne']]
    exact mul_le_mul_of_nonneg_left hγ_succ (inv_nonneg.mpr hγ_pos.le)
  calc
    g n ≤ γ ^ k * g₀ := hgn_le
    _ ≤ (γ⁻¹ * Real.exp (-c₂ * Real.sqrt n)) * g₀ := mul_le_mul_of_nonneg_right hγ_le_exp hg₀_nn
    _ ≤ (γ⁻¹ * Real.exp (-c₂ * Real.sqrt n)) * (g₀ + 1) := by
        have hpos : 0 ≤ γ⁻¹ * Real.exp (-c₂ * Real.sqrt n) := by positivity
        linarith
    _ = c₁ * Real.exp (-c₂ * Real.sqrt n) := by dsimp [c₁]; ring

/-- Stretched-exponential decay from a two-scale block recurrence:
if `g : ℕ → ℝ` is antitone, `0 ≤ g n` for all `n`, `0 < m`, `0 ≤ r < 1`, `0 ≤ a₁`, `0 < a₂ < 1`,
`γ = (r + 1) / 2`, `b = Real.log γ / Real.log a₂`, `r * a₁ * a₂ ^ m ≤ ((1 - r) / 2) * g 0`, and
`∀ k, g (blockCumSum m b (k + 1)) ≤ r * (g (blockCumSum m b k) + a₁ * a₂ ^ (blockStepSeq m b k))`,
then there exist `c₁ > 0` and `c₂ > 0` such that `∀ n, g n ≤ c₁ * Real.exp (-c₂ * Real.sqrt n)`. -/
theorem exists_stretchedExp_le_of_block_recurrence {g : ℕ → ℝ} {r a₁ a₂ : ℝ} {m : ℕ}
    (hg_anti : Antitone g) (hg_nn : ∀ n, 0 ≤ g n) (hm : 0 < m)
    (hr_nn : 0 ≤ r) (hr_lt : r < 1) (ha₁_nn : 0 ≤ a₁) (ha₂_pos : 0 < a₂) (ha₂_lt : a₂ < 1)
    (hm_init : r * a₁ * a₂ ^ m ≤ ((1 - r) / 2) * g 0)
    (hstep : ∀ k : ℕ,
      g (blockCumSum m (Real.log ((r + 1) / 2) / Real.log a₂) (k + 1)) ≤
        r * (g (blockCumSum m (Real.log ((r + 1) / 2) / Real.log a₂) k) +
          a₁ * a₂ ^ (blockStepSeq m (Real.log ((r + 1) / 2) / Real.log a₂) k))) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, g n ≤ c₁ * Real.exp (-c₂ * Real.sqrt n) := by
  have hγ_pos : (0 : ℝ) < (r + 1) / 2 := by linarith
  have hγ_lt : (r + 1) / 2 < 1 := by linarith
  have hlogγ_neg : Real.log ((r + 1) / 2) < 0 := Real.log_neg hγ_pos hγ_lt
  have hb_pos : 0 < Real.log ((r + 1) / 2) / Real.log a₂ :=
    div_pos_of_neg_of_neg hlogγ_neg (Real.log_neg ha₂_pos ha₂_lt)
  have hC_pos : 0 < (m : ℝ) + (Real.log ((r + 1) / 2) / Real.log a₂ + 1) / 2 :=
    by positivity
  refine ⟨((r + 1) / 2)⁻¹ * (g 0 + 1),
    (-Real.log ((r + 1) / 2)) /
      Real.sqrt ((m : ℝ) + (Real.log ((r + 1) / 2) / Real.log a₂ + 1) / 2),
    mul_pos (inv_pos.mpr hγ_pos) (by linarith [hg_nn 0]),
    div_pos (neg_pos.mpr hlogγ_neg) (Real.sqrt_pos.mpr hC_pos), fun n ↦
    blockRecurrence_gamma_lt_exp_neg hm hr_nn hr_lt ha₁_nn ha₂_pos ha₂_lt (hg_nn 0) hg_anti rfl
      hm_init hstep n⟩

/-- Automatic-threshold corollary: if `g : ℕ → ℝ` is antitone, nonnegative, and satisfies the
universal two-scale contraction `g (n + ℓ) ≤ r * (g n + a₁ * a₂ ^ ℓ)` for all `n, ℓ : ℕ` with
`0 ≤ r < 1`, `0 ≤ a₁`, and `0 < a₂ < 1`, then there exist `c₁, c₂ > 0` such that
`∀ n, g n ≤ c₁ * Real.exp (-c₂ * Real.sqrt n)`. -/
theorem exists_stretchedExp_le_of_two_scale_contraction {g : ℕ → ℝ} {r a₁ a₂ : ℝ}
    (hg_anti : Antitone g) (hg_nn : ∀ n, 0 ≤ g n)
    (hr_nn : 0 ≤ r) (hr_lt : r < 1) (ha₁_nn : 0 ≤ a₁) (ha₂_pos : 0 < a₂) (ha₂_lt : a₂ < 1)
    (hcontr : ∀ n ℓ : ℕ, g (n + ℓ) ≤ r * (g n + a₁ * a₂ ^ ℓ)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, g n ≤ c₁ * Real.exp (-c₂ * Real.sqrt n) := by
  by_cases hg0 : g 0 = 0
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun n ↦ ?_⟩
    have hgn0 : g n ≤ 0 := (hg_anti (Nat.zero_le n)).trans_eq hg0
    exact hgn0.trans (by positivity)
  · have hg0_pos : 0 < g 0 := lt_of_le_of_ne (hg_nn 0) (Ne.symm hg0)
    have htarget_pos : 0 < ((1 - r) / 2) * g 0 := mul_pos (by linarith) hg0_pos
    have htend : Tendsto (fun m : ℕ ↦ r * a₁ * a₂ ^ m) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one ha₂_pos.le ha₂_lt).const_mul (r * a₁)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds htarget_pos))
    let m : ℕ := max M 1
    exact exists_stretchedExp_le_of_block_recurrence hg_anti hg_nn
      (lt_of_lt_of_le Nat.one_pos (le_max_right M 1)) hr_nn hr_lt ha₁_nn ha₂_pos ha₂_lt
      (hM m (le_max_left M 1)).le fun k ↦ by rw [blockCumSum_succ]; exact hcontr _ _

/-- **Uniform-constant two-scale contraction corollary**: given fixed contraction parameters
`r ∈ [0, 1)`, `a₁ ≥ 0`, `a₂ ∈ (0, 1)`, and initial value `g₀ ≥ 0`, there exist `c₁, c₂ > 0`
depending **only** on `(r, a₁, a₂, g₀)` such that **every** antitone nonnegative sequence
`g : ℕ → ℝ` with `g 0 = g₀` satisfying `g (n + ℓ) ≤ r * (g n + a₁ * a₂ ^ ℓ)` for all `n, ℓ : ℕ`
obeys `∀ n, g n ≤ c₁ * Real.exp (-c₂ * Real.sqrt n)`. -/
theorem exists_stretchedExp_le_of_two_scale_contraction_uniform {r a₁ a₂ g₀ : ℝ}
    (hr_nn : 0 ≤ r) (hr_lt : r < 1) (ha₁_nn : 0 ≤ a₁) (ha₂_pos : 0 < a₂) (ha₂_lt : a₂ < 1)
    (hg₀_nn : 0 ≤ g₀) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ g : ℕ → ℝ, Antitone g → (∀ n, 0 ≤ g n) → g 0 = g₀ →
      (∀ n ℓ : ℕ, g (n + ℓ) ≤ r * (g n + a₁ * a₂ ^ ℓ)) →
      ∀ n : ℕ, g n ≤ c₁ * Real.exp (-c₂ * Real.sqrt n) := by
  by_cases hg₀ : g₀ = 0
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun g hg_anti _ hg0 _ n ↦ ?_⟩
    have hgn0 : g n ≤ 0 := (hg_anti (Nat.zero_le n)).trans_eq (hg0.trans hg₀)
    exact hgn0.trans (by positivity)
  · have hg₀_pos : 0 < g₀ := lt_of_le_of_ne hg₀_nn (Ne.symm hg₀)
    have htarget_pos : 0 < ((1 - r) / 2) * g₀ := mul_pos (by linarith) hg₀_pos
    have htend : Tendsto (fun m : ℕ ↦ r * a₁ * a₂ ^ m) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one ha₂_pos.le ha₂_lt).const_mul (r * a₁)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds htarget_pos))
    let m : ℕ := max M 1
    have hm_pos : 0 < m := lt_of_lt_of_le Nat.one_pos (le_max_right M 1)
    have hm_init : r * a₁ * a₂ ^ m ≤ ((1 - r) / 2) * g₀ := (hM m (le_max_left M 1)).le
    have hγ_pos : (0 : ℝ) < (r + 1) / 2 := by linarith
    have hlogγ_neg : Real.log ((r + 1) / 2) < 0 := Real.log_neg hγ_pos (by linarith)
    have hb_pos : 0 < Real.log ((r + 1) / 2) / Real.log a₂ :=
      div_pos_of_neg_of_neg hlogγ_neg (Real.log_neg ha₂_pos ha₂_lt)
    have hC_pos : 0 < (m : ℝ) + (Real.log ((r + 1) / 2) / Real.log a₂ + 1) / 2 := by positivity
    refine ⟨((r + 1) / 2)⁻¹ * (g₀ + 1), mul_pos (inv_pos.mpr hγ_pos) (by linarith),
      (-Real.log ((r + 1) / 2)) /
        Real.sqrt ((m : ℝ) + (Real.log ((r + 1) / 2) / Real.log a₂ + 1) / 2),
      div_pos (neg_pos.mpr hlogγ_neg) (Real.sqrt_pos.mpr hC_pos),
      fun g hg_anti _ hg0 hcontr n ↦
        blockRecurrence_gamma_lt_exp_neg hm_pos hr_nn hr_lt ha₁_nn ha₂_pos ha₂_lt hg₀_nn
          hg_anti hg0 hm_init (fun k ↦ by rw [blockCumSum_succ]; exact hcontr _ _) n⟩

/-! ### 3. Nontrivial witnesses -/

/-- Positive witness on `ℕ → ℝ`: the geometric sequence `n ↦ (1 / 2) ^ n` satisfies the two-scale
contraction hypotheses with `r = 1 / 2`, `a₁ = 1`, `a₂ = 1 / 2`, and decays
stretched-exponentially. -/
private theorem exists_blockRecurrence_witness :
    ∃ (g : ℕ → ℝ) (r a₁ a₂ : ℝ),
      Antitone g ∧ (∀ n, 0 ≤ g n) ∧ 0 ≤ r ∧ r < 1 ∧ 0 ≤ a₁ ∧ 0 < a₂ ∧ a₂ < 1 ∧
      (∀ n ℓ : ℕ, g (n + ℓ) ≤ r * (g n + a₁ * a₂ ^ ℓ)) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, g n ≤ c₁ * Real.exp (-c₂ * Real.sqrt n) := by
  let g : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hanti : Antitone g := fun m n hmn ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  have hnn : ∀ n, 0 ≤ g n := fun n ↦ by positivity
  have hcontr : ∀ n ℓ : ℕ, g (n + ℓ) ≤ (1 / 2 : ℝ) * (g n + 1 * (1 / 2 : ℝ) ^ ℓ) := by
    intro n ℓ
    cases ℓ with
    | zero =>
      dsimp [g]
      have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    | succ k =>
      dsimp [g]
      have h1 :
          (1 / 2 : ℝ) ^ (n + (k + 1)) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k) := by
        rw [pow_add, pow_succ]; ring
      have h2 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h3 : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have h4 : (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ n := by
        nlinarith [hnn n]
      linarith
  refine ⟨g, 1 / 2, 1, 1 / 2, hanti, hnn, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hcontr,
    exists_stretchedExp_le_of_two_scale_contraction hanti hnn (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hcontr⟩

/-- Negative sharpness witness on `ℕ → ℝ`: the constant sequence `g n = 1` is antitone and
nonnegative, yet fails to admit any stretched-exponential upper bound `c₁ * exp (-c₂ * √n)` with
`c₁, c₂ > 0`. -/
private theorem exists_not_blockRecurrence_witness :
    ∃ g : ℕ → ℝ, Antitone g ∧ (∀ n, 0 ≤ g n) ∧
      ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, g n ≤ c₁ * Real.exp (-c₂ * Real.sqrt n) := by
  refine ⟨fun _ ↦ 1, antitone_const, fun _ ↦ zero_le_one, ?_⟩
  rintro ⟨c₁, c₂, _, hc₂, hbound⟩
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 ^ 2)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hM : max M 0 ^ 2 ≤ (n : ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
    have hsq : max M 0 ≤ Real.sqrt (n : ℝ) := by
      calc
        max M 0 = Real.sqrt (max M 0 ^ 2) := (Real.sqrt_sq (le_max_right M 0)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hM
    exact (le_max_left M 0).trans hsq
  have htend_sqrt : Tendsto (fun n : ℕ ↦ c₂ * Real.sqrt (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc₂ hsqrt_atTop
  have htend_exp :
      Tendsto (fun n : ℕ ↦ c₁ * Real.exp (-c₂ * Real.sqrt (n : ℝ))) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-(c₂ * Real.sqrt (n : ℝ)))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp htend_sqrt
    have h1 := h0.const_mul c₁
    simpa only [mul_zero, neg_mul] using h1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend_exp.eventually (gt_mem_nhds zero_lt_one))
  linarith [hbound N, hN N le_rfl]

end BlockLyapunovDecay

end PaperLib.Real
