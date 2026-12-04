module

public import PaperLib.Computability.QuantumQuery.ShellDecomposition
public import PaperLib.Computability.QuantumQuery.SummationLower
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Heinrich's Discrete $L_p$ Quantum Summation Upper Bounds ($2 < p \le \infty$ and Core Reductions)

This module establishes the shared analytic schedules, uniform-discretized heavy-light reduction
(`QuantumQuery.heavy_light_discretized_split`), and optimal $O(n^{-1})$ quantum query error upper
bound for normalized arithmetic mean summation `meanSum` on discrete $L_p$ unit balls
`discreteLpBall p` in the superquadratic regime $2 < p \le \infty$ (Heinrich 2002, 2003;
Heinrich–Novak 2001). The critical $p = 2$ and subquadratic $1 \le p < 2$ regimes are proved in
`PaperLib.Computability.QuantumQuery.CriticalSummation` and
`PaperLib.Computability.QuantumQuery.SubquadraticSummation`.

## Main declarations

- `QuantumQuery.summationLambda`, `QuantumQuery.summationLambda_def`: auxiliary logarithmic factor
  $\lambda(n, N) = \log_2(N / n) + \log_2 \log_2(n + 1) + 2$ appearing in the critical $p = 2$
  bound.
- `QuantumQuery.minQueryErrorStd_meanSum_discreteLpBall_le_one`: zero-query fallback showing
  `minQueryErrorStd n meanSum (discreteLpBall p) ≤ 1` for all `1 ≤ p` and `n : ℕ`.
- `QuantumQuery.zeroMeanAlg`, `QuantumQuery.zeroMeanAlg_def`, `QuantumQuery.zeroMeanAlg_numQueries`,
  `QuantumQuery.zeroMeanAlg_prob`: trivial zero-query constant-0 algorithm outputting `0` with
  probability `1`.
- `QuantumQuery.heavy_light_discretized_split`: uniform-discretized Grover heavy-element extraction
  and clamped light-part moment reduction for $1 \le p < \infty$.
- `QuantumQuery.minQueryErrorStd_meanSum_discreteLpBall_le_of_two_lt`: $O(n^{-1})$ quantum
  summation upper bound for $2 < p \le \infty$ and all $n > 0$.
-/

@[expose] public section

open scoped ENNReal

namespace QuantumQuery

/-! ### Auxiliary logarithmic factor $\lambda(n, N)$ -/

/-- Auxiliary logarithmic factor $\lambda(n, N) = \log_2(N / n) + \log_2 \log_2(n + 1) + 2$
appearing in the critical $p = 2$ discrete quantum summation upper bound. -/
noncomputable def summationLambda (n N : ℕ) : ℝ :=
  Real.logb 2 ((N : ℝ) / (n : ℝ)) + Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ)) + 2

/-- Definitional unfolding lemma for `summationLambda`. -/
theorem summationLambda_def (n N : ℕ) :
    summationLambda n N =
      Real.logb 2 ((N : ℝ) / (n : ℝ)) + Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ)) + 2 := rfl

/-! ### Elementary geometric series, Chernoff schedule, and logarithmic inequalities -/

section AnalyticHelpers

/-- Zero-query fallback on `discreteLpBall p` (`1 ≤ p`): outputting `0` with `0` queries gives
`minQueryErrorStd n meanSum (discreteLpBall p) ≤ 1` for every `n : ℕ`. -/
lemma minQueryErrorStd_meanSum_discreteLpBall_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p) ≤ 1 := by
  rw [minQueryErrorStd_def, ← ENNReal.ofReal_one]
  refine (minQueryError_antitone_queries (Nat.zero_le n) _ _ _).trans ?_
  refine minQueryError_zero_query_le _ _ (1 / 4) (by norm_num) 0 zero_le_one fun f hf ↦ ?_
  rw [Real.dist_eq, sub_zero]
  exact (abs_meanSum_le_discreteLpNorm hp f).trans hf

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

/-- Two-sided dyadic Chernoff schedule on `1..K`: `ν_two K k := 40 + 8 * min (k - 1) (K - k)`
satisfies `2 * ∑ k ∈ Finset.Icc 1 K, exp (-ν_two K k / 8) ≤ 1 / 8`. -/
private lemma two_mul_sum_exp_chernoff_two_sided_le (K : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 K, Real.exp (-((40 + 8 * min (k - 1) (K - k) : ℕ) : ℝ) / 8) ≤
      1 / 8 := by
  have hpt : ∀ k ∈ Finset.Icc 1 K,
      Real.exp (-((40 + 8 * min (k - 1) (K - k) : ℕ) : ℝ) / 8) ≤
        Real.exp (-((40 + 8 * (k - 1) : ℕ) : ℝ) / 8) +
          Real.exp (-((40 + 8 * (K - k) : ℕ) : ℝ) / 8) := by
    intro k _
    rcases min_cases (k - 1) (K - k) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
    · linarith [Real.exp_pos (-((40 + 8 * (K - k) : ℕ) : ℝ) / 8)]
    · linarith [Real.exp_pos (-((40 + 8 * (k - 1) : ℕ) : ℝ) / 8)]
  have h1 : ∑ k ∈ Finset.Icc 1 K, Real.exp (-((40 + 8 * (k - 1) : ℕ) : ℝ) / 8) =
      ∑ d ∈ Finset.range K, Real.exp (-((40 + 8 * d : ℕ) : ℝ) / 8) :=
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
      (fun d hd ↦ ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hd; omega⟩,
        by omega⟩)
      (fun _ _ ↦ rfl)
  have h2 := sum_Icc_one_sub_eq_sum_range K (fun d ↦ Real.exp (-((40 + 8 * d : ℕ) : ℝ) / 8))
  have hsum_le : ∑ k ∈ Finset.Icc 1 K,
        Real.exp (-((40 + 8 * min (k - 1) (K - k) : ℕ) : ℝ) / 8) ≤ 1 / 16 := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 K,
            (Real.exp (-((40 + 8 * (k - 1) : ℕ) : ℝ) / 8) +
              Real.exp (-((40 + 8 * (K - k) : ℕ) : ℝ) / 8)) := Finset.sum_le_sum hpt
      _ = (∑ d ∈ Finset.range K, Real.exp (-((40 + 8 * d : ℕ) : ℝ) / 8)) +
            (∑ d ∈ Finset.range K, Real.exp (-((40 + 8 * d : ℕ) : ℝ) / 8)) := by
          rw [Finset.sum_add_distrib, h1, h2]
      _ ≤ 1 / 32 + 1 / 32 := add_le_add (sum_exp_chernoff_geom_le K) (sum_exp_chernoff_geom_le K)
      _ = 1 / 16 := by norm_num
  linarith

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

/-- Trivial zero-query constant-0 algorithm outputting `0` with probability `1`. -/
noncomputable def zeroMeanAlg (ι : Type*) [Nonempty ι] : QuantumAlgorithm ι ℝ ℝ :=
  constQuantumAlgorithm (R := ℝ) (Classical.arbitrary ι) (0 : ℝ)

/-- Definitional unfolding lemma for `zeroMeanAlg`. -/
lemma zeroMeanAlg_def (ι : Type*) [Nonempty ι] :
    zeroMeanAlg ι = constQuantumAlgorithm (R := ℝ) (Classical.arbitrary ι) (0 : ℝ) := rfl

/-- `zeroMeanAlg ι` makes `0` queries (`numQueries ≤ 0`). -/
lemma zeroMeanAlg_numQueries (ι : Type*) [Nonempty ι] :
    (zeroMeanAlg ι).numQueries ≤ 0 := le_rfl

/-- `zeroMeanAlg ι` outputs `0` with probability at least `3 / 4` on every input `f`. -/
lemma zeroMeanAlg_prob (ι : Type*) [Nonempty ι] (f : ι → ℝ) :
    (3 / 4 : ℝ) ≤ (zeroMeanAlg ι).prob f {0} := by
  have h1 : (zeroMeanAlg ι).prob f {0} = 1 :=
    constQuantumAlgorithm_prob_of_mem (Classical.arbitrary ι) f (Set.mem_singleton 0)
  linarith

/-! ### Reusable Discretized Heavy-Light Reduction -/

/-- Given any finite nonempty `ι`, `p ∈ [1, ⊤)`, thresholds `B_high ≥ 2` and `δ_disc > 0`, and
sparsity cap `r : ℕ` satisfying `N * (B_high / 2)^(-p) ≤ r`, splits `f ∈ discreteLpBall p` via
uniform discretization into an exact heavy-mean algorithm `A_H` (`3 / 4 ≤ A_H.prob f {S_H f}` in
`2048 * ⌈√(max r 1 * N)⌉₊ + r` queries) and a clamped light map `φ_L : ℝ → [-B_high, B_high]`
approximating `meanSum f` within `δ_disc` and satisfying
`(Fintype.card ι)⁻¹ * ∑ x, |φ_L (f x)| ^ p.toReal ≤ 2 ^ p.toReal`. -/
lemma heavy_light_discretized_split {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {B_high δ_disc : ℝ} (hB : 2 ≤ B_high) (hδ : 0 < δ_disc) (r : ℕ)
    (hr : (Fintype.card ι : ℝ) * (B_high / 2) ^ (-p.toReal) ≤ r) :
    ∃ (S_H : (ι → ℝ) → ℝ) (A_H : QuantumAlgorithm ι ℝ ℝ) (φ_L : ℝ → ℝ),
      A_H.numQueries ≤ 2048 * Nat.ceil (Real.sqrt ((max r 1 : ℝ) * Fintype.card ι)) + r ∧
      (∀ f ∈ discreteLpBall p, (3 / 4 : ℝ) ≤ A_H.prob f {S_H f}) ∧
      (∀ f ∈ discreteLpBall p,
        |meanSum f - (S_H f + meanSum (fun x ↦ φ_L (f x)))| ≤ δ_disc) ∧
      (∀ z : ℝ, |φ_L z| ≤ B_high) ∧
      (∀ f ∈ discreteLpBall p,
        (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |φ_L (f x)| ^ p.toReal ≤ (2 : ℝ) ^ p.toReal) := by
  classical
  let N := Fintype.card ι
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp1
  have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp_ge1
  obtain ⟨s₁, hs₁⟩ := exists_nat_gt ((N : ℝ) ^ (1 / p.toReal))
  obtain ⟨s₂, hs₂⟩ := exists_nat_gt ((min (1 / 2 : ℝ) δ_disc)⁻¹)
  let s : ℕ := max 2 (max (s₁ + 1) s₂)
  have hs_ge1 : 1 ≤ s := by omega
  let m_star : ℕ := 2 * s
  have hm_half : (m_star : ℝ) / 2 = (s : ℝ) := by push_cast [m_star]; ring
  have hN_le_range : (N : ℝ) ^ (1 / p.toReal) ≤ (2 : ℝ) ^ ((m_star : ℝ) / 2 - 1) := by
    rw [hm_half, show (s : ℝ) - 1 = ((s - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hs_ge1]; push_cast; rfl,
      Real.rpow_natCast]
    have h1 : (s₁ : ℝ) ≤ (s - 1 : ℕ) := by exact_mod_cast (show s₁ ≤ s - 1 by omega)
    have h2 : ((s - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (s - 1) := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have h2_neg_le : (2 : ℝ) ^ (-(m_star : ℝ) / 2) ≤ min (1 / 2 : ℝ) δ_disc := by
    have hmin_pos : 0 < min (1 / 2 : ℝ) δ_disc := lt_min (by norm_num) hδ
    rw [neg_div, Real.rpow_neg (by norm_num), hm_half, Real.rpow_natCast,
      inv_le_comm₀ (by positivity) hmin_pos]
    have h1 : (s₂ : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have h2_le_half : (2 : ℝ) ^ (-(m_star : ℝ) / 2) ≤ 1 / 2 :=
    h2_neg_le.trans (min_le_left _ _)
  have h2_le_δ : (2 : ℝ) ^ (-(m_star : ℝ) / 2) ≤ δ_disc :=
    h2_neg_le.trans (min_le_right _ _)
  let β := discretizeBeta m_star
  let γ := discretizeGamma m_star
  let P : Fin (2 ^ m_star) → Bool := fun u ↦ decide (B_high < |γ u|)
  let S_H : (ι → ℝ) → ℝ := fun f ↦
    meanSum (fun x ↦ if P (β (f x)) then γ (β (f x)) else 0)
  let φ_L : ℝ → ℝ := fun z ↦ if P (β z) then 0 else γ (β z)
  rcases heavySum_single_alg_exists (ι := ι) m_star β P γ r with ⟨A_H, hAH_n, hAH_prob⟩
  have hcard_le_r : ∀ f ∈ discreteLpBall p,
      (Finset.univ.filter (fun x : ι ↦ P (β (f x)))).card ≤ r := by
    intro f hf
    let S := Finset.univ.filter (fun x : ι ↦ P (β (f x)))
    have hB2_pos : 0 < B_high / 2 := by linarith
    have hx_gt : ∀ x ∈ S, (B_high / 2) ^ p.toReal ≤ |f x| ^ p.toReal := by
      intro x hx
      have hPx : B_high < |γ (β (f x))| := by simpa [S, P] using hx
      have hfx_range : |f x| ≤ (2 : ℝ) ^ ((m_star : ℝ) / 2 - 1) :=
        (abs_apply_le_of_mem_discreteLpBall hp1 hf x).trans hN_le_range
      have hdisc := abs_sub_discretizeGamma_discretizeBeta_le m_star hfx_range
      have htri := abs_sub_abs_le_abs_sub (γ (β (f x))) (f x)
      rw [abs_sub_comm] at htri
      have hfx_ge : B_high / 2 ≤ |f x| := by linarith [h2_le_half]
      exact Real.rpow_le_rpow (le_of_lt hB2_pos) hfx_ge (le_of_lt hp_pos)
    have hsum_ge : (S.card : ℝ) * (B_high / 2) ^ p.toReal ≤ (N : ℝ) := by
      have h1 := meanSum_abs_rpow_le_one hp1 hptop hf
      have hsum_le_N : ∑ x : ι, |f x| ^ p.toReal ≤ N := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hN_pos)
        rwa [mul_inv_cancel_left₀ (ne_of_gt hN_pos), mul_one] at this
      calc (S.card : ℝ) * (B_high / 2) ^ p.toReal
          = ∑ _ ∈ S, (B_high / 2) ^ p.toReal := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S, |f x| ^ p.toReal := Finset.sum_le_sum hx_gt
        _ ≤ ∑ x : ι, |f x| ^ p.toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        _ ≤ N := hsum_le_N
    have hcardR : (S.card : ℝ) ≤ r := by
      have hmul := mul_le_mul_of_nonneg_right hsum_ge
        (Real.rpow_nonneg (le_of_lt hB2_pos) (-p.toReal))
      rw [mul_assoc, ← Real.rpow_add hB2_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
      exact hmul.trans hr
    exact_mod_cast hcardR
  refine ⟨S_H, A_H, φ_L, hAH_n, fun f hf ↦ by linarith [hAH_prob f (hcard_le_r f hf)], ?_, ?_, ?_⟩
  · intro f hf
    have hsum_pt : S_H f + meanSum (fun x ↦ φ_L (f x)) =
        meanSum (fun x ↦ γ (β (f x))) := by
      dsimp only [S_H, φ_L]
      rw [← meanSum_add]
      congr 1; funext x; change (if P (β (f x)) then γ (β (f x)) else 0) +
        (if P (β (f x)) then 0 else γ (β (f x))) = γ (β (f x))
      by_cases hP : P (β (f x)) <;> simp [hP]
    rw [hsum_pt, ← meanSum_sub, meanSum_def, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹)]
    calc (Fintype.card ι : ℝ)⁻¹ * |∑ x : ι, (f x - γ (β (f x)))|
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x - γ (β (f x))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, (2 : ℝ) ^ (-(m_star : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
            abs_sub_discretizeGamma_discretizeBeta_le m_star
              ((abs_apply_le_of_mem_discreteLpBall hp1 hf x).trans hN_le_range)) (by positivity)
      _ = (2 : ℝ) ^ (-(m_star : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            inv_mul_cancel_left₀ (ne_of_gt hN_pos)]
      _ ≤ δ_disc := h2_le_δ
  · intro z; dsimp only [φ_L]
    by_cases hP : P (β z)
    · simp [hP]; linarith
    · simp only [hP, Bool.false_eq_true, ↓reduceIte]
      simpa [P] using hP
  · intro f hf
    have hpt_le : ∀ x : ι, |(1 / 2 : ℝ) * φ_L (f x)| ≤
        (1 / 2 : ℝ) * |f x| + (1 / 2 : ℝ) := by
      intro x
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      dsimp only [φ_L]
      by_cases hP : P (β (f x))
      · simp only [hP, ↓reduceIte, abs_zero, mul_zero]; positivity
      · simp only [hP, Bool.false_eq_true, ↓reduceIte]
        have hfx_range : |f x| ≤ (2 : ℝ) ^ ((m_star : ℝ) / 2 - 1) :=
          (abs_apply_le_of_mem_discreteLpBall hp1 hf x).trans hN_le_range
        have hdisc := abs_sub_discretizeGamma_discretizeBeta_le m_star hfx_range
        have htri := abs_sub_abs_le_abs_sub (γ (β (f x))) (f x)
        rw [abs_sub_comm] at htri
        linarith [h2_le_half]
    have hconv_pt : ∀ x : ι, |(1 / 2 : ℝ) * φ_L (f x)| ^ p.toReal ≤
        (1 / 2 : ℝ) * |f x| ^ p.toReal + (1 / 2 : ℝ) := by
      intro x
      have hcvx := convexOn_rpow hp_ge1
      have hmid := hcvx.2 (Set.mem_Ici.mpr (abs_nonneg (f x)))
        (Set.mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, Real.one_rpow, mul_one] at hmid
      exact (Real.rpow_le_rpow (abs_nonneg _) (hpt_le x) (le_of_lt hp_pos)).trans hmid
    have hsum_le1 : (Fintype.card ι : ℝ)⁻¹ *
        ∑ x : ι, |(1 / 2 : ℝ) * φ_L (f x)| ^ p.toReal ≤ 1 := by
      calc (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |(1 / 2 : ℝ) * φ_L (f x)| ^ p.toReal
          ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, ((1 / 2 : ℝ) * |f x| ^ p.toReal + 1 / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hconv_pt x) (by positivity)
        _ = (1 / 2 : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p.toReal) + 1 / 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum, mul_add, inv_mul_cancel_left₀ (ne_of_gt hN_pos)]; ring
        _ ≤ (1 / 2 : ℝ) * 1 + 1 / 2 := by linarith [meanSum_abs_rpow_le_one hp1 hptop hf]
        _ = 1 := by norm_num
    have hrew : ∀ x : ι, |φ_L (f x)| ^ p.toReal =
        (2 : ℝ) ^ p.toReal * |(1 / 2 : ℝ) * φ_L (f x)| ^ p.toReal := fun x ↦ by
      rw [← Real.mul_rpow (by norm_num) (abs_nonneg _), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      congr 1; ring
    simp_rw [hrew, ← Finset.mul_sum]
    calc (Fintype.card ι : ℝ)⁻¹ * ((2 : ℝ) ^ p.toReal *
            ∑ x : ι, |(1 / 2 : ℝ) * φ_L (f x)| ^ p.toReal)
        = (2 : ℝ) ^ p.toReal *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |(1 / 2 : ℝ) * φ_L (f x)| ^ p.toReal) := by ring
      _ ≤ (2 : ℝ) ^ p.toReal * 1 := mul_le_mul_of_nonneg_left hsum_le1 (by positivity)
      _ = (2 : ℝ) ^ p.toReal := mul_one _

end AnalyticHelpers

/-! ### Regime 1: $2 < p \le \infty$ -/

section RegimeTwoLt

/-- Quantum summation upper bound on normalized discrete $L_p$ unit balls in the super-quadratic
regime $2 < p \le \infty$: there exists a constant $C > 0$ depending only on $p$ such that for
every finite nonempty index type `ι` and every integer $n > 0$,
`minQueryErrorStd n meanSum (discreteLpBall p) ≤ ENNReal.ofReal (C * n⁻¹)`. -/
theorem minQueryErrorStd_meanSum_discreteLpBall_le_of_two_lt.{u}
    {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type u) [Fintype ι] [Nonempty ι] {n : ℕ}, 0 < n →
      minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p) ≤
        ENNReal.ofReal (C * (n : ℝ)⁻¹) := by
  by_cases htop : p = ⊤
  · subst htop
    refine ⟨262, by norm_num, fun ι _ _ {n} hn ↦ ?_⟩
    simpa [div_eq_mul_inv] using
      minQueryErrorStd_meanSum_discreteLpBall_top_le (ι := ι) (Nat.succ_le_of_lt hn)
  · have hp1 : 1 ≤ p := le_of_lt (lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp)
    have hp_gt2 : 2 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top htop).mpr hp
    have hp2_pos : 0 < p.toReal - 2 := by linarith
    have hp1_pos : 0 < p.toReal - 1 := by linarith
    obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ,
        x = min ((p.toReal - 2) / 8) ((p.toReal - 2) / (4 * (p.toReal - 1))) := ⟨_, rfl⟩
    have hδ_pos : 0 < δ := hδ_def ▸ lt_min (by positivity) (by positivity)
    have hδ_lt_half : δ ≤ (p.toReal - 2) / 8 := hδ_def ▸ min_le_left _ _
    have hδ_lt_p1 : δ ≤ (p.toReal - 2) / (4 * (p.toReal - 1)) := hδ_def ▸ min_le_right _ _
    have hδ_quarter : δ < 1 / 4 := by
      refine lt_of_le_of_lt hδ_lt_p1 ?_
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    obtain ⟨q_δ, hq_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-δ) := ⟨_, rfl⟩
    have hq_pos : 0 < q_δ := hq_def ▸ Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt1 : q_δ < 1 := hq_def ▸ Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h1q_pos : 0 < 1 - q_δ := by linarith
    obtain ⟨S_budget, hS_def⟩ : ∃ x : ℝ, x = 1280 * ((1 - q_δ)⁻¹) ^ 2 := ⟨_, rfl⟩
    have hS_pos : 0 < S_budget := hS_def ▸ by positivity
    obtain ⟨c_p, hcp_def⟩ : ∃ x : ℝ, x = (4 * S_budget)⁻¹ := ⟨_, rfl⟩
    have hcp_pos : 0 < c_p := hcp_def ▸ by positivity
    obtain ⟨η, hη_def⟩ : ∃ x : ℝ, x = 1 - δ / (p.toReal - 1) := ⟨_, rfl⟩
    have hη_pos : 0 < η := by
      have h1 : δ / (p.toReal - 1) ≤ 1 / 4 := by
        rw [div_le_iff₀ hp1_pos]
        have := (le_div_iff₀ (by positivity : 0 < 4 * (p.toReal - 1))).mp hδ_lt_p1
        linarith
      linarith [hη_def]
    obtain ⟨n_thresh, hnth_def⟩ : ∃ x : ℝ, x = max 4 ((4 / c_p) ^ (1 / η)) := ⟨_, rfl⟩
    obtain ⟨α₁, hα₁_def⟩ : ∃ x : ℝ, x = p.toReal / 2 - 1 - δ := ⟨_, rfl⟩
    have hα₁_pos : 0 < α₁ := by linarith [hα₁_def]
    obtain ⟨q₁, hq₁_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-α₁) := ⟨_, rfl⟩
    have hq₁_pos : 0 < q₁ := hq₁_def ▸ Real.rpow_pos_of_pos (by norm_num) _
    have hq₁_lt1 : q₁ < 1 :=
      hq₁_def ▸ Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h1_2δ : 0 < 1 - 2 * δ := by linarith
    obtain ⟨q₂, hq₂_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-(1 - 2 * δ)) := ⟨_, rfl⟩
    have hq₂_pos : 0 < q₂ := hq₂_def ▸ Real.rpow_pos_of_pos (by norm_num) _
    have hq₂_lt1 : q₂ < 1 :=
      hq₂_def ▸ Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    obtain ⟨C_lin, hClin_def⟩ : ∃ x : ℝ,
        x = 4 * Real.pi * (2 : ℝ) ^ (p.toReal / 2) * (2 / c_p) * (1 - q₁)⁻¹ := ⟨_, rfl⟩
    have hClin_nn : 0 ≤ C_lin := by rw [hClin_def]; positivity
    obtain ⟨C_quad, hCquad_def⟩ : ∃ x : ℝ,
        x = 2 * Real.pi ^ 2 * (2 / c_p) ^ 2 * 2 * (1 - q₂)⁻¹ := ⟨_, rfl⟩
    have hCquad_nn : 0 ≤ C_quad := by rw [hCquad_def]; positivity
    obtain ⟨C_tot, hCtot_def⟩ : ∃ x : ℝ,
        x = max n_thresh (1 + 262 / (2 * c_p) + C_lin + C_quad + 8) := ⟨_, rfl⟩
    have hC_pos : 0 < C_tot := by
      rw [hCtot_def, hnth_def]
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
        ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨C_tot, hC_pos, fun ι _ _ {n} hn0 ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    by_cases hcard : Fintype.card ι ≤ n
    · rw [minQueryErrorStd_meanSum_discreteLpBall_eq_zero_of_card_le hp1 hcard]
      exact bot_le
    push Not at hcard
    by_cases hsmall : (n : ℝ) < n_thresh
    · calc minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p)
          ≤ 1 := minQueryErrorStd_meanSum_discreteLpBall_le_one hp1 n
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (C_tot * (n : ℝ)⁻¹) := by
            apply ENNReal.ofReal_le_ofReal
            rw [← div_eq_mul_inv, one_le_div hn_pos, hCtot_def]
            exact (le_of_lt hsmall).trans (le_max_left _ _)
    · push Not at hsmall
      have hn_ge4 : (4 : ℝ) ≤ n := by rw [hnth_def] at hsmall; exact (le_max_left 4 _).trans hsmall
      have hn_ge1 : (1 : ℝ) ≤ n := by linarith
      obtain ⟨K, hK_def⟩ : ∃ k : ℕ, k = Nat.ceil (Real.logb 2 (n : ℝ) / (p.toReal - 1)) := ⟨_, rfl⟩
      have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn_ge1
      have hK_ge : Real.logb 2 (n : ℝ) / (p.toReal - 1) ≤ K := hK_def ▸ Nat.le_ceil _
      have hK_le : (K : ℝ) ≤ Real.logb 2 (n : ℝ) / (p.toReal - 1) + 1 :=
        hK_def ▸ (Nat.ceil_lt_add_one (div_nonneg hlogn_nn (le_of_lt hp1_pos))).le
      have h2K_ge : (n : ℝ) ^ (1 / (p.toReal - 1)) ≤ (2 : ℝ) ^ K := by
        rw [← Real.rpow_natCast]
        calc (n : ℝ) ^ (1 / (p.toReal - 1))
            = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (1 / (p.toReal - 1)) := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
          _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) / (p.toReal - 1)) := by
              rw [← Real.rpow_mul (by norm_num), mul_one_div]
          _ ≤ (2 : ℝ) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_ge
      have h2K_le_2n : (2 : ℝ) ^ K ≤ 2 * (n : ℝ) := by
        have h2K_le : (2 : ℝ) ^ K ≤ 2 * (n : ℝ) ^ (1 / (p.toReal - 1)) := by
          rw [← Real.rpow_natCast]
          calc (2 : ℝ) ^ (K : ℝ)
              ≤ (2 : ℝ) ^ (Real.logb 2 (n : ℝ) / (p.toReal - 1) + 1) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
            _ = 2 * ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (1 / (p.toReal - 1)) := by
                rw [Real.rpow_add (by norm_num), Real.rpow_one, ← Real.rpow_mul (by norm_num),
                  mul_one_div, mul_comm]
            _ = 2 * (n : ℝ) ^ (1 / (p.toReal - 1)) := by
                rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
        have hexp_le1 : 1 / (p.toReal - 1) ≤ 1 := (div_le_one hp1_pos).mpr (by linarith)
        have h1 : (n : ℝ) ^ (1 / (p.toReal - 1)) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le1
        rw [Real.rpow_one] at h1
        linarith
      have htail_le : ∀ f ∈ discreteLpBall (ι := ι) p,
          |meanSum f - (0 + meanSum (fun x ↦ f x - shellTail K (f x)))| ≤ (n : ℝ)⁻¹ := by
        intro f hf
        rw [zero_add]
        have hdiff : meanSum f - meanSum (fun x ↦ f x - shellTail K (f x)) =
            meanSum (fun x ↦ shellTail K (f x)) := by
          change meanSum f - meanSum (f - fun x ↦ shellTail K (f x)) = _
          rw [meanSum_sub]; ring
        rw [hdiff]
        calc |meanSum (fun x ↦ shellTail K (f x))|
            ≤ ((2 : ℝ) ^ K) ^ (1 - p.toReal) := abs_meanSum_shellTail_le hp1 htop K hf
          _ ≤ ((n : ℝ) ^ (1 / (p.toReal - 1))) ^ (1 - p.toReal) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h2K_ge (by linarith)
          _ = (n : ℝ) ^ (-1 : ℝ) := by
              rw [← Real.rpow_mul (le_of_lt hn_pos)]
              congr 1; field_simp [ne_of_gt hp1_pos]; ring
          _ = (n : ℝ)⁻¹ := Real.rpow_neg_one n
      have hcp_nη_ge4 : 4 ≤ c_p * (n : ℝ) ^ η := by
        have h1 : (4 / c_p) ^ (1 / η) ≤ n := by
          rw [hnth_def] at hsmall; exact (le_max_right _ _).trans hsmall
        have hbase_nn : 0 ≤ 4 / c_p := by positivity
        have hpow := Real.rpow_le_rpow (by positivity) h1 (le_of_lt hη_pos)
        rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel (ne_of_gt hη_pos), Real.rpow_one,
          div_le_iff₀ hcp_pos] at hpow
        linarith
      have hη_le1 : η ≤ 1 := by
        rw [hη_def]; linarith [div_nonneg (le_of_lt hδ_pos) (le_of_lt hp1_pos)]
      have hcp_n_ge4 : 4 ≤ c_p * (n : ℝ) := by
        have hpow : (n : ℝ) ^ η ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 hη_le1
        rw [Real.rpow_one] at hpow
        exact hcp_nη_ge4.trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hcp_pos))
      obtain ⟨M_0, hM0_def⟩ : ∃ m : ℕ, m = Nat.floor (c_p * n) := ⟨_, rfl⟩
      have hM0_ge1 : 1 ≤ M_0 :=
        hM0_def ▸ Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ c_p * n))
      have hM0_ge_real : c_p * (n : ℝ) / 2 ≤ M_0 := by
        have := Nat.lt_floor_add_one (c_p * (n : ℝ))
        rw [hM0_def]; linarith
      have hM0_le : (M_0 : ℝ) ≤ c_p * n := hM0_def ▸ Nat.floor_le (by positivity)
      let w_k (k : ℕ) : ℝ :=
        (2 : ℝ) ^ (-δ * (k : ℝ)) + (2 : ℝ) ^ (-δ * ((K - k : ℕ) : ℝ))
      let M_k (k : ℕ) : ℕ := Nat.floor (c_p * (n : ℝ) * w_k k)
      let ν_k (k : ℕ) : ℕ := 40 + 8 * min (k - 1) (K - k)
      have hcp_shell_ge2 : ∀ k ∈ Finset.Icc 1 K, 2 ≤ c_p * (n : ℝ) * w_k k := by
        intro k hk
        have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
        have hsum_rpow : (2 : ℝ) ^ (-δ * (K : ℝ)) ≤ w_k k := by
          dsimp [w_k]
          have hle : (2 : ℝ) ^ (-δ * (K : ℝ)) ≤ (2 : ℝ) ^ (-δ * (k : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have hkR : (k : ℝ) ≤ K := by exact_mod_cast hkK
              linarith [mul_le_mul_of_nonneg_left hkR (le_of_lt hδ_pos)])
          linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-δ * ((K - k : ℕ) : ℝ))]
        have h2_neg_δK : (2 : ℝ) ^ (-δ) * (n : ℝ) ^ (-δ / (p.toReal - 1)) ≤
            (2 : ℝ) ^ (-δ * (K : ℝ)) := by
          have h1 : -δ * (Real.logb 2 (n : ℝ) / (p.toReal - 1) + 1) ≤ -δ * (K : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left hK_le (le_of_lt hδ_pos)]
          calc (2 : ℝ) ^ (-δ) * (n : ℝ) ^ (-δ / (p.toReal - 1))
              = (2 : ℝ) ^ (-δ) * ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (-δ / (p.toReal - 1)) := by
                rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
            _ = (2 : ℝ) ^ (-δ * (Real.logb 2 (n : ℝ) / (p.toReal - 1) + 1)) := by
                rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
                congr 1; ring
            _ ≤ (2 : ℝ) ^ (-δ * (K : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        have h2_neg_δ_half : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-δ) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hn_rpow_eq : (n : ℝ) * (n : ℝ) ^ (-δ / (p.toReal - 1)) = (n : ℝ) ^ η := by
          calc (n : ℝ) * (n : ℝ) ^ (-δ / (p.toReal - 1))
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-δ / (p.toReal - 1)) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ η := by rw [← Real.rpow_add hn_pos, hη_def]; congr 1; ring
        calc (2 : ℝ) = (1 / 2 : ℝ) * 4 := by norm_num
          _ ≤ (2 : ℝ) ^ (-δ) * (c_p * (n : ℝ) ^ η) :=
              mul_le_mul h2_neg_δ_half hcp_nη_ge4 (by norm_num) (by positivity)
          _ = c_p * (n : ℝ) * ((2 : ℝ) ^ (-δ) * (n : ℝ) ^ (-δ / (p.toReal - 1))) := by
              rw [← hn_rpow_eq]; ring
          _ ≤ c_p * (n : ℝ) * (2 : ℝ) ^ (-δ * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left h2_neg_δK (by positivity)
          _ ≤ c_p * (n : ℝ) * w_k k :=
              mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
      have hMk_ge1 : ∀ k ∈ Finset.Icc 1 K, 1 ≤ M_k k := fun k hk ↦
        Nat.le_floor (by exact_mod_cast (by linarith [hcp_shell_ge2 k hk] : (1 : ℝ) ≤ _))
      have hMk_ge_real : ∀ k ∈ Finset.Icc 1 K, c_p * (n : ℝ) * w_k k / 2 ≤ M_k k := by
        intro k hk
        have hlt := Nat.lt_floor_add_one (c_p * (n : ℝ) * w_k k)
        have hge2 := hcp_shell_ge2 k hk
        dsimp [M_k]; linarith
      have hMk_le_real : ∀ k, (M_k k : ℝ) ≤ c_p * (n : ℝ) * w_k k := fun k ↦
        Nat.floor_le (by dsimp [w_k]; positivity)
      -- Query budget bound: `N_alg ≤ n`:
      let N_alg : ℕ :=
        2 * (24 * 0 + 24 * (4 * M_0) + 2 * ∑ k ∈ Finset.Icc 1 K, ν_k k * (4 * M_k k))
      have hN_alg_le : N_alg ≤ n := by
        suffices hR : (N_alg : ℝ) ≤ n by exact_mod_cast hR
        have hshell_q : ∑ k ∈ Finset.Icc 1 K, (ν_k k : ℝ) * (M_k k : ℝ) ≤
            80 * c_p * (n : ℝ) * ((1 - q_δ)⁻¹) ^ 2 := by
          have hpt : ∀ k ∈ Finset.Icc 1 K,
              (ν_k k : ℝ) * (M_k k : ℝ) ≤
                40 * c_p * (n : ℝ) *
                  ((((k - 1 : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (k - 1) +
                   (((K - k : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (K - k)) := by
            intro k _
            have hν_le1 : (ν_k k : ℝ) ≤ 40 * (((k - 1 : ℕ) + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show ν_k k ≤ 40 * ((k - 1) + 1) by
                dsimp [ν_k]; have := min_le_left (k - 1) (K - k); omega)
            have hν_le2 : (ν_k k : ℝ) ≤ 40 * (((K - k : ℕ) + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show ν_k k ≤ 40 * ((K - k) + 1) by
                dsimp [ν_k]; have := min_le_right (k - 1) (K - k); omega)
            have hq_k : (2 : ℝ) ^ (-δ * (k : ℝ)) ≤ q_δ ^ (k - 1) := by
              rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have hkR : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
                linarith [mul_le_mul_of_nonneg_left hkR (le_of_lt hδ_pos)])
            have hq_Kk : (2 : ℝ) ^ (-δ * ((K - k : ℕ) : ℝ)) = q_δ ^ (K - k) := by
              rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            calc (ν_k k : ℝ) * (M_k k : ℝ)
                ≤ (ν_k k : ℝ) * (c_p * (n : ℝ) * w_k k) :=
                  mul_le_mul_of_nonneg_left (hMk_le_real k) (by positivity)
              _ = c_p * (n : ℝ) *
                    ((ν_k k : ℝ) * (2 : ℝ) ^ (-δ * (k : ℝ)) +
                     (ν_k k : ℝ) * (2 : ℝ) ^ (-δ * ((K - k : ℕ) : ℝ))) := by
                  dsimp [w_k]; ring
              _ ≤ c_p * (n : ℝ) *
                    (40 * (((k - 1 : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (k - 1) +
                     40 * (((K - k : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (K - k)) := by
                  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
                  · exact mul_le_mul hν_le1 hq_k (by positivity) (by positivity)
                  · rw [hq_Kk]; exact mul_le_mul_of_nonneg_right hν_le2 (by positivity)
              _ = 40 * c_p * (n : ℝ) *
                    ((((k - 1 : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (k - 1) +
                     (((K - k : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (K - k)) := by ring
          have hs1 : ∑ k ∈ Finset.Icc 1 K, (((k - 1 : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (k - 1) =
              ∑ d ∈ Finset.range K, ((d + 1 : ℕ) : ℝ) * q_δ ^ d :=
            Finset.sum_bij (fun k _ ↦ k - 1)
              (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
              (fun k₁ hk₁ k₂ hk₂ h ↦ by
                have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
              (fun d hd ↦ ⟨d + 1,
                Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hd; omega⟩,
                by omega⟩)
              (fun _ _ ↦ rfl)
          have hs2 : ∑ k ∈ Finset.Icc 1 K, (((K - k : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (K - k) =
              ∑ d ∈ Finset.range K, ((d + 1 : ℕ) : ℝ) * q_δ ^ d :=
            Finset.sum_bij (fun k _ ↦ K - k)
              (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
              (fun k₁ hk₁ k₂ hk₂ h ↦ by
                have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
              (fun d hd ↦ ⟨K - d,
                Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hd; omega, by omega⟩,
                by have := Finset.mem_range.mp hd; omega⟩)
              (fun _ _ ↦ rfl)
          calc ∑ k ∈ Finset.Icc 1 K, (ν_k k : ℝ) * (M_k k : ℝ)
              ≤ ∑ k ∈ Finset.Icc 1 K, 40 * c_p * (n : ℝ) *
                  ((((k - 1 : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (k - 1) +
                   (((K - k : ℕ) + 1 : ℕ) : ℝ) * q_δ ^ (K - k)) := Finset.sum_le_sum hpt
            _ = 40 * c_p * (n : ℝ) *
                  ((∑ d ∈ Finset.range K, ((d + 1 : ℕ) : ℝ) * q_δ ^ d) +
                   (∑ d ∈ Finset.range K, ((d + 1 : ℕ) : ℝ) * q_δ ^ d)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, hs1, hs2]
            _ ≤ 40 * c_p * (n : ℝ) * (((1 - q_δ)⁻¹) ^ 2 + ((1 - q_δ)⁻¹) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (add_le_add (sum_arith_geom_lt_one_le (le_of_lt hq_pos) hq_lt1 K)
                    (sum_arith_geom_lt_one_le (le_of_lt hq_pos) hq_lt1 K))
                  (by positivity)
            _ = 80 * c_p * (n : ℝ) * ((1 - q_δ)⁻¹) ^ 2 := by ring
        have h1q_inv_ge1 : 1 ≤ ((1 - q_δ)⁻¹) ^ 2 := by
          have h1 : 1 ≤ (1 - q_δ)⁻¹ := (one_le_inv₀ h1q_pos).mpr (by linarith)
          calc (1 : ℝ) = 1 ^ 2 := by norm_num
            _ ≤ ((1 - q_δ)⁻¹) ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
        have hcast_N : (N_alg : ℝ) =
            192 * (M_0 : ℝ) + 16 * ∑ k ∈ Finset.Icc 1 K, (ν_k k : ℝ) * (M_k k : ℝ) := by
          dsimp [N_alg]; push_cast
          have hs : ∑ x ∈ Finset.Icc 1 K, (ν_k x : ℝ) * (4 * (M_k x : ℝ)) =
              4 * ∑ x ∈ Finset.Icc 1 K, (ν_k x : ℝ) * (M_k x : ℝ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hs]; ring
        rw [hcast_N]
        have hterm1 : 192 * (M_0 : ℝ) ≤ 192 * (c_p * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hM0_le (by norm_num)
        have hterm2 : 16 * ∑ k ∈ Finset.Icc 1 K, (ν_k k : ℝ) * (M_k k : ℝ) ≤
            1280 * ((1 - q_δ)⁻¹) ^ 2 * (c_p * (n : ℝ)) := by
          calc 16 * ∑ k ∈ Finset.Icc 1 K, (ν_k k : ℝ) * (M_k k : ℝ)
              ≤ 16 * (80 * c_p * (n : ℝ) * ((1 - q_δ)⁻¹) ^ 2) :=
                mul_le_mul_of_nonneg_left hshell_q (by norm_num)
            _ = 1280 * ((1 - q_δ)⁻¹) ^ 2 * (c_p * (n : ℝ)) := by ring
        have hterm1' : 192 * (c_p * (n : ℝ)) ≤ 1280 * ((1 - q_δ)⁻¹) ^ 2 * (c_p * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hScp : 2 * S_budget * c_p = 1 / 2 := by
          rw [hcp_def]; field_simp [ne_of_gt hS_pos]; norm_num
        calc 192 * (M_0 : ℝ) + 16 * ∑ k ∈ Finset.Icc 1 K, (ν_k k : ℝ) * (M_k k : ℝ)
            ≤ 2 * S_budget * (c_p * (n : ℝ)) := by rw [hS_def]; linarith
          _ = (2 * S_budget * c_p) * (n : ℝ) := by ring
          _ = (1 / 2 : ℝ) * (n : ℝ) := by rw [hScp]
          _ ≤ (n : ℝ) := by linarith
      let V_k (k : ℕ) : ℝ := (2 : ℝ) ^ p.toReal * ((2 : ℝ) ^ k) ^ (2 - p.toReal)
      have hchern : Real.exp (-(24 : ℝ) / 8) + Real.exp (-(24 : ℝ) / 8) +
          2 * ∑ k ∈ Finset.Icc 1 K, Real.exp (-(ν_k k : ℝ) / 8) ≤ 1 / 4 := by
        linarith [exp_neg_24_div_8_le, two_mul_sum_exp_chernoff_two_sided_le K]
      have hcomb := minQueryErrorStd_heavy_plus_shellTrunc_le (ι := ι) id (discreteLpBall p) K
        (fun _ ↦ 0) (zeroMeanAlg ι) 0 24 M_0 24 (3 * n) M_k ν_k V_k
        (zeroMeanAlg_numQueries ι) (fun f _ ↦ zeroMeanAlg_prob ι f)
        (by norm_num) hM0_ge1 (by norm_num) hMk_ge1
        (fun k _ ↦ by dsimp [ν_k]; omega)
        (fun k hk f hf ↦ two_pow_mul_meanSum_shellPos_le hp1 htop (Finset.mem_Icc.mp hk).1 hf)
        (fun k hk f hf ↦ two_pow_mul_meanSum_shellNeg_le hp1 htop (Finset.mem_Icc.mp hk).1 hf)
        hchern
      have herr_tot_le : (262 : ℝ) / (4 * M_0) +
          2 * ∑ k ∈ Finset.Icc 1 K,
            (2 * Real.pi * Real.sqrt (V_k k) / M_k k +
              Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 +
              (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ))) ≤
          (262 / (2 * c_p) + C_lin + C_quad + 8) * (n : ℝ)⁻¹ := by
        have hcore_le : (262 : ℝ) / (4 * M_0) ≤ (262 / (2 * c_p)) * (n : ℝ)⁻¹ := by
          calc (262 : ℝ) / (4 * M_0) ≤ 262 / (4 * (c_p * (n : ℝ) / 2)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
            _ = (262 / (2 * c_p)) * (n : ℝ)⁻¹ := by
                field_simp [ne_of_gt hcp_pos, ne_of_gt hn_pos]; ring
        have hlin_sum : 2 * ∑ k ∈ Finset.Icc 1 K, 2 * Real.pi * Real.sqrt (V_k k) / M_k k ≤
            C_lin * (n : ℝ)⁻¹ := by
          have hpt : ∀ k ∈ Finset.Icc 1 K,
              2 * Real.pi * Real.sqrt (V_k k) / M_k k ≤
                2 * Real.pi * (2 : ℝ) ^ (p.toReal / 2) * (2 / c_p) * (n : ℝ)⁻¹ * q₁ ^ (k - 1) := by
            intro k hk
            have hM_lo : c_p * (n : ℝ) * (2 : ℝ) ^ (-δ * (k : ℝ)) / 2 ≤ M_k k := by
              have h1 : (2 : ℝ) ^ (-δ * (k : ℝ)) ≤ w_k k := by
                dsimp [w_k]
                linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
                  (-δ * ((K - k : ℕ) : ℝ))]
              linarith [hMk_ge_real k hk,
                mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c_p * (n : ℝ) / 2)]
            have hsqrt_V : Real.sqrt (V_k k) =
                (2 : ℝ) ^ (p.toReal / 2) * (2 : ℝ) ^ ((1 - p.toReal / 2) * (k : ℝ)) := by
              dsimp [V_k]
              rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
                ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
              exact congrArg₂ (· * ·)
                (congrArg ((2 : ℝ) ^ ·) (by ring))
                (congrArg ((2 : ℝ) ^ ·) (by ring))
            have hexp_eq : (2 : ℝ) ^ ((1 - p.toReal / 2) * (k : ℝ)) /
                (2 : ℝ) ^ (-δ * (k : ℝ)) ≤ q₁ ^ (k - 1) := by
              rw [← Real.rpow_sub (by norm_num), hq₁_def, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
              have hmul_le := mul_le_mul_of_nonneg_left hk_le (le_of_lt hα₁_pos)
              rw [hα₁_def] at hmul_le ⊢
              linarith
            calc 2 * Real.pi * Real.sqrt (V_k k) / M_k k
                ≤ 2 * Real.pi * Real.sqrt (V_k k) /
                    (c_p * (n : ℝ) * (2 : ℝ) ^ (-δ * (k : ℝ)) / 2) :=
                  div_le_div_of_nonneg_left (by dsimp [V_k]; positivity) (by positivity) hM_lo
              _ = 2 * Real.pi * (2 : ℝ) ^ (p.toReal / 2) * (2 / c_p) * (n : ℝ)⁻¹ *
                    ((2 : ℝ) ^ ((1 - p.toReal / 2) * (k : ℝ)) / (2 : ℝ) ^ (-δ * (k : ℝ))) := by
                  rw [hsqrt_V]; field_simp [ne_of_gt hcp_pos, ne_of_gt hn_pos]
              _ ≤ 2 * Real.pi * (2 : ℝ) ^ (p.toReal / 2) * (2 / c_p) * (n : ℝ)⁻¹ *
                    q₁ ^ (k - 1) :=
                  mul_le_mul_of_nonneg_left hexp_eq (by positivity)
          have hs : ∑ k ∈ Finset.Icc 1 K, q₁ ^ (k - 1) = ∑ d ∈ Finset.range K, q₁ ^ d :=
            Finset.sum_bij (fun k _ ↦ k - 1)
              (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
              (fun k₁ hk₁ k₂ hk₂ h ↦ by
                have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
              (fun d hd ↦ ⟨d + 1,
                Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hd; omega⟩,
                by omega⟩)
              (fun _ _ ↦ rfl)
          calc 2 * ∑ k ∈ Finset.Icc 1 K, 2 * Real.pi * Real.sqrt (V_k k) / M_k k
              ≤ 2 * ∑ k ∈ Finset.Icc 1 K,
                  2 * Real.pi * (2 : ℝ) ^ (p.toReal / 2) * (2 / c_p) * (n : ℝ)⁻¹ *
                    q₁ ^ (k - 1) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num)
            _ = 4 * Real.pi * (2 : ℝ) ^ (p.toReal / 2) * (2 / c_p) * (n : ℝ)⁻¹ *
                  ∑ d ∈ Finset.range K, q₁ ^ d := by
                rw [← Finset.mul_sum, hs]; ring
            _ ≤ 4 * Real.pi * (2 : ℝ) ^ (p.toReal / 2) * (2 / c_p) * (n : ℝ)⁻¹ * (1 - q₁)⁻¹ :=
                mul_le_mul_of_nonneg_left (sum_geom_lt_one_le (le_of_lt hq₁_pos) hq₁_lt1 K)
                  (by positivity)
            _ = C_lin * (n : ℝ)⁻¹ := by rw [hClin_def]; ring
        have hquad_sum : 2 * ∑ k ∈ Finset.Icc 1 K, Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 ≤
            C_quad * (n : ℝ)⁻¹ := by
          have hpt : ∀ k ∈ Finset.Icc 1 K,
              Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 ≤
                Real.pi ^ 2 * (2 / c_p) ^ 2 * 2 * (n : ℝ)⁻¹ * q₂ ^ (K - k) := by
            intro k hk
            have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
            have hM_lo : c_p * (n : ℝ) * (2 : ℝ) ^ (-δ * ((K - k : ℕ) : ℝ)) / 2 ≤ M_k k := by
              have h1 : (2 : ℝ) ^ (-δ * ((K - k : ℕ) : ℝ)) ≤ w_k k := by
                dsimp [w_k]
                linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-δ * (k : ℝ))]
              linarith [hMk_ge_real k hk,
                mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c_p * (n : ℝ) / 2)]
            have h2k_split : (2 : ℝ) ^ k / ((2 : ℝ) ^ (-δ * ((K - k : ℕ) : ℝ))) ^ 2 =
                (2 : ℝ) ^ K * q₂ ^ (K - k) := by
              rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (2 : ℝ) K,
                sq ((2 : ℝ) ^ (-δ * ((K - k : ℕ) : ℝ))),
                ← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num),
                hq₂_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_add (by norm_num)]
              congr 1
              rw [Nat.cast_sub hkK]; ring
            have h2K_div_n2 : (2 : ℝ) ^ K / (n : ℝ) ^ 2 ≤ 2 * (n : ℝ)⁻¹ := by
              calc (2 : ℝ) ^ K / (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) / (n : ℝ) ^ 2 :=
                    div_le_div_of_nonneg_right h2K_le_2n (by positivity)
                _ = 2 * (n : ℝ)⁻¹ := by field_simp [ne_of_gt hn_pos]
            calc Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2
                ≤ Real.pi ^ 2 * (2 : ℝ) ^ k /
                    (c_p * (n : ℝ) * (2 : ℝ) ^ (-δ * ((K - k : ℕ) : ℝ)) / 2) ^ 2 :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (pow_le_pow_left₀ (by positivity) hM_lo 2)
              _ = Real.pi ^ 2 * (2 / c_p) ^ 2 * ((2 : ℝ) ^ K / (n : ℝ) ^ 2) * q₂ ^ (K - k) := by
                  have hrew : Real.pi ^ 2 * (2 : ℝ) ^ k /
                      (c_p * (n : ℝ) * (2 : ℝ) ^ (-δ * ((K - k : ℕ) : ℝ)) / 2) ^ 2 =
                      Real.pi ^ 2 * (2 / c_p) ^ 2 * ((n : ℝ) ^ 2)⁻¹ *
                        ((2 : ℝ) ^ k / ((2 : ℝ) ^ (-δ * ((K - k : ℕ) : ℝ))) ^ 2) := by
                    field_simp [ne_of_gt hcp_pos, ne_of_gt hn_pos]
                  rw [hrew, h2k_split]; ring
              _ ≤ Real.pi ^ 2 * (2 / c_p) ^ 2 * (2 * (n : ℝ)⁻¹) * q₂ ^ (K - k) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h2K_div_n2 (by positivity)) (by positivity)
              _ = Real.pi ^ 2 * (2 / c_p) ^ 2 * 2 * (n : ℝ)⁻¹ * q₂ ^ (K - k) := by ring
          have hs : ∑ k ∈ Finset.Icc 1 K, q₂ ^ (K - k) = ∑ d ∈ Finset.range K, q₂ ^ d :=
            Finset.sum_bij (fun k _ ↦ K - k)
              (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
              (fun k₁ hk₁ k₂ hk₂ h ↦ by
                have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
              (fun d hd ↦ ⟨K - d,
                Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hd; omega, by omega⟩,
                by have := Finset.mem_range.mp hd; omega⟩)
              (fun _ _ ↦ rfl)
          calc 2 * ∑ k ∈ Finset.Icc 1 K, Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2
              ≤ 2 * ∑ k ∈ Finset.Icc 1 K,
                  Real.pi ^ 2 * (2 / c_p) ^ 2 * 2 * (n : ℝ)⁻¹ * q₂ ^ (K - k) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num)
            _ = 2 * Real.pi ^ 2 * (2 / c_p) ^ 2 * 2 * (n : ℝ)⁻¹ *
                  ∑ d ∈ Finset.range K, q₂ ^ d := by
                rw [← Finset.mul_sum, hs]; ring
            _ ≤ 2 * Real.pi ^ 2 * (2 / c_p) ^ 2 * 2 * (n : ℝ)⁻¹ * (1 - q₂)⁻¹ :=
                mul_le_mul_of_nonneg_left (sum_geom_lt_one_le (le_of_lt hq₂_pos) hq₂_lt1 K)
                  (by positivity)
            _ = C_quad * (n : ℝ)⁻¹ := by rw [hCquad_def]; ring
        have hdisc_sum : 2 * ∑ k ∈ Finset.Icc 1 K,
              (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ)) ≤ 8 * (n : ℝ)⁻¹ := by
          have hK_le_2n : (K : ℝ) ≤ 2 * n := by
            have h1 : Real.logb 2 (n : ℝ) / (p.toReal - 1) ≤ n := by
              calc Real.logb 2 (n : ℝ) / (p.toReal - 1)
                  ≤ Real.logb 2 (n : ℝ) / 1 :=
                    div_le_div_of_nonneg_left hlogn_nn zero_lt_one (by linarith)
                _ = Real.logb 2 (n : ℝ) := div_one _
                _ ≤ n := logb_two_le_self hn_pos
            linarith
          have hn_lt_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
          have h2neg3n : (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ)) ≤ ((n : ℝ)⁻¹) ^ 3 := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_comm 3 n, pow_mul, ← inv_pow]
            exact pow_le_pow_left₀ (by positivity)
              (inv_anti₀ hn_pos hn_lt_2n) 3
          have hpt : ∀ k ∈ Finset.Icc 1 K,
              (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ)) ≤
                (2 * (n : ℝ)) * ((n : ℝ)⁻¹) ^ 3 := by
            intro k hk
            have h2k : (2 : ℝ) ^ k ≤ 2 * n :=
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Icc.mp hk).2).trans
                h2K_le_2n
            exact mul_le_mul h2k h2neg3n (by positivity) (by positivity)
          have hcard_Icc : ((Finset.Icc 1 K).card : ℝ) ≤ 2 * n := by
            have hc : (Finset.Icc 1 K).card ≤ K := by simp
            exact (by exact_mod_cast hc : ((Finset.Icc 1 K).card : ℝ) ≤ K).trans hK_le_2n
          calc 2 * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ))
              ≤ 2 * ∑ _ ∈ Finset.Icc 1 K, (2 * (n : ℝ)) * ((n : ℝ)⁻¹) ^ 3 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num)
            _ = 2 * (((Finset.Icc 1 K).card : ℝ) * ((2 * (n : ℝ)) * ((n : ℝ)⁻¹) ^ 3)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * ((2 * (n : ℝ)) * ((2 * (n : ℝ)) * ((n : ℝ)⁻¹) ^ 3)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hcard_Icc (by positivity)) (by norm_num)
            _ = 8 * (n : ℝ)⁻¹ := by field_simp [ne_of_gt hn_pos]; ring
        have hsplit : 2 * ∑ k ∈ Finset.Icc 1 K,
              (2 * Real.pi * Real.sqrt (V_k k) / M_k k +
                Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 +
                (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ))) =
            (2 * ∑ k ∈ Finset.Icc 1 K, 2 * Real.pi * Real.sqrt (V_k k) / M_k k) +
            (2 * ∑ k ∈ Finset.Icc 1 K, Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2) +
            (2 * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
        rw [hsplit]
        linarith
      -- Combine with `minQueryError_antitone_queries` and `minQueryError_perturbation`:
      have hpert := minQueryError_perturbation n (meanSum (ι := ι))
        (fun f ↦ (0 : ℝ) + meanSum (fun x ↦ f x - shellTail K (f x)))
        (discreteLpBall p) (1 / 4) (le_of_lt (inv_pos.mpr hn_pos)) htail_le
      rw [← minQueryErrorStd_def, ← minQueryErrorStd_def] at hpert
      have htrunc_le : minQueryErrorStd n
          (fun f : ι → ℝ ↦ (0 : ℝ) + meanSum (fun x ↦ f x - shellTail K (f x)))
          (discreteLpBall p) ≤
          ENNReal.ofReal ((262 / (2 * c_p) + C_lin + C_quad + 8) * (n : ℝ)⁻¹) := by
        rw [minQueryErrorStd_def]
        refine (minQueryError_antitone_queries hN_alg_le _ _ _).trans ?_
        rw [← minQueryErrorStd_def]
        exact hcomb.trans (ENNReal.ofReal_le_ofReal herr_tot_le)
      calc minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p)
          ≤ minQueryErrorStd n
              (fun f : ι → ℝ ↦ (0 : ℝ) + meanSum (fun x ↦ f x - shellTail K (f x)))
              (discreteLpBall p) + ENNReal.ofReal (n : ℝ)⁻¹ := hpert
        _ ≤ ENNReal.ofReal ((262 / (2 * c_p) + C_lin + C_quad + 8) * (n : ℝ)⁻¹) +
              ENNReal.ofReal (n : ℝ)⁻¹ := add_le_add htrunc_le le_rfl
        _ = ENNReal.ofReal
              ((1 + 262 / (2 * c_p) + C_lin + C_quad + 8) * (n : ℝ)⁻¹) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (C_tot * (n : ℝ)⁻¹) := by
            apply ENNReal.ofReal_le_ofReal
            rw [hCtot_def]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end RegimeTwoLt

end QuantumQuery

end
