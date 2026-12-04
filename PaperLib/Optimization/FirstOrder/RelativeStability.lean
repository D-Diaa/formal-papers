/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Relative Stability and Subsequential R-Linear Convergence

Abstract convergence theory for nonnegative real sequences satisfying the relative stability
criterion
$$c \sum_{i=1}^{\infty} x_{k+i} \le x_k \qquad (\forall k \in \mathbb{N})$$
for a stability constant $c > 0$, without assuming monotonicity or per-step contraction.

## Main definitions

* `Optimization.IsRelativelyStable`: relative stability predicate on `x : ℕ → ℝ` with constant
  `c : ℝ` (`0 < c`, nonnegativity, tail summability, and `c * ∑' i, x (k + i + 1) ≤ x k`).
* `Optimization.relativeStabilityTerm`: candidate r-linear factor `(c * m)⁻¹ ^ (m⁻¹)` for `m : ℕ+`.
* `Optimization.relativeStabilityRate`: optimal r-linear convergence factor
  `⨅ m : ℕ+, relativeStabilityTerm c m`.
* `Optimization.relativeStabilityOptimalStep`: least positive integer horizon `m : ℕ+` minimizing
  `relativeStabilityTerm c`.

## Main results

* `Optimization.isRelativelyStable_iff_partialSum`, `Optimization.IsRelativelyStable.shift`,
  `Optimization.IsRelativelyStable.eq_zero_of_eq_zero`: partial-sum characterization, index-shift
  invariance, and tail vanishing after a zero term.
* `Optimization.IsRelativelyStable.exists_step_le`,
  `Optimization.IsRelativelyStable.exists_step_le_zero`: bounded-horizon contraction step within
  `{1, ..., ⌈(c * ε)⁻¹⌉₊}` for any `ε > 0`.
* `Optimization.tendsto_relativeStabilityTerm_one`,
  `Optimization.exists_isMin_relativeStabilityTerm`,
  `Optimization.relativeStabilityTerm_optimalStep`, `Optimization.relativeStabilityRate_pos`,
  `Optimization.relativeStabilityRate_lt_one`,
  `Optimization.one_lt_mul_of_isMin_relativeStabilityTerm`:
  asymptotic limit `1`, attainment of the infimum on `ℕ+`, and strict membership `ρ(c) ∈ (0, 1)`.
* `Optimization.IsRelativelyStable.exists_subseq_rLinear_of_isMin`,
  `Optimization.IsRelativelyStable.exists_subseq_rLinear`: existence of a strictly increasing
  subsequence `(x (k l))` with bounded step gaps `1 ≤ k (l + 1) - k l ≤ m` satisfying
  `x (k l) ≤ relativeStabilityRate c ^ k l * x 0` and `x (k l) → 0`.
* `Optimization.exists_isRelativelyStable_not_antitone`: non-antitone witness with
  `x (2 * n) = (1 / 10) ^ n`, `x (2 * n + 1) = 2 * (1 / 10) ^ n`, and `c = 3 / 7`.

## References

* J. M. Ortega and W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*, Classics in Applied Mathematics 30, SIAM, Philadelphia, PA, 2000, Ch. 9,
  `doi:10.1137/1.9780898719468`, ISBN 978-0-89871-461-6.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Ch. 9,
  `doi:10.1017/cbo9780511804441`, ISBN 978-0-521-83378-3.

## Tags

relative stability, r-linear convergence, subsequential convergence, iterative optimization
-/

public section

open Filter Topology

namespace Optimization

/-! ### Relative Stability Predicate and Basic Properties -/

section Predicate

/-- A real sequence `x : ℕ → ℝ` is *relatively stable* with stability constant `c : ℝ` if
`0 < c`, `x k ≥ 0` for all `k`, and for every `k` the strict tail `fun i ↦ x (k + i + 1)` is
summable with `c * ∑' i, x (k + i + 1) ≤ x k`. -/
@[expose]
def IsRelativelyStable (x : ℕ → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ (∀ k, 0 ≤ x k) ∧
    ∀ k, Summable (fun i ↦ x (k + i + 1)) ∧ c * ∑' i, x (k + i + 1) ≤ x k

/-- Definitional unfolding of `IsRelativelyStable`. -/
theorem isRelativelyStable_def (x : ℕ → ℝ) (c : ℝ) :
    IsRelativelyStable x c =
      (0 < c ∧ (∀ k, 0 ≤ x k) ∧
        ∀ k, Summable (fun i ↦ x (k + i + 1)) ∧ c * ∑' i, x (k + i + 1) ≤ x k) :=
  rfl

/-- Characterization of `IsRelativelyStable` in terms of positivity, nonnegativity, and tail
summability bounds. -/
theorem isRelativelyStable_iff (x : ℕ → ℝ) (c : ℝ) :
    IsRelativelyStable x c ↔
      0 < c ∧ (∀ k, 0 ≤ x k) ∧
        ∀ k, Summable (fun i ↦ x (k + i + 1)) ∧ c * ∑' i, x (k + i + 1) ≤ x k :=
  Iff.rfl

/-- The stability constant of a relatively stable sequence is strictly positive. -/
theorem IsRelativelyStable.pos {x : ℕ → ℝ} {c : ℝ} (hx : IsRelativelyStable x c) : 0 < c :=
  hx.1

/-- Every term of a relatively stable sequence is nonnegative. -/
theorem IsRelativelyStable.nonneg {x : ℕ → ℝ} {c : ℝ} (hx : IsRelativelyStable x c) (k : ℕ) :
    0 ≤ x k :=
  hx.2.1 k

/-- Every strict tail of a relatively stable sequence is summable. -/
theorem IsRelativelyStable.summable_tail {x : ℕ → ℝ} {c : ℝ} (hx : IsRelativelyStable x c)
    (k : ℕ) : Summable (fun i ↦ x (k + i + 1)) :=
  (hx.2.2 k).1

/-- Tail-sum bound `c * ∑' i, x (k + i + 1) ≤ x k` for a relatively stable sequence. -/
theorem IsRelativelyStable.mul_tsum_tail_le {x : ℕ → ℝ} {c : ℝ} (hx : IsRelativelyStable x c)
    (k : ℕ) : c * ∑' i, x (k + i + 1) ≤ x k :=
  (hx.2.2 k).2

/-- Relative stability is equivalent to positivity of `c`, nonnegativity of `x`, and uniform
bounds `c * ∑ i ∈ Finset.range N, x (k + i + 1) ≤ x k` over all finite partial sums. -/
theorem isRelativelyStable_iff_partialSum (x : ℕ → ℝ) (c : ℝ) :
    IsRelativelyStable x c ↔
      0 < c ∧ (∀ k, 0 ≤ x k) ∧ ∀ k N, c * ∑ i ∈ Finset.range N, x (k + i + 1) ≤ x k := by
  constructor
  · intro hx
    refine ⟨hx.pos, hx.nonneg, fun k N ↦ ?_⟩
    have hle : ∑ i ∈ Finset.range N, x (k + i + 1) ≤ ∑' i, x (k + i + 1) :=
      (hx.summable_tail k).sum_le_tsum (Finset.range N) (fun i _ ↦ hx.nonneg _)
    exact (mul_le_mul_of_nonneg_left hle hx.pos.le).trans (hx.mul_tsum_tail_le k)
  · rintro ⟨hc, hnonneg, hpart⟩
    refine ⟨hc, hnonneg, fun k ↦ ?_⟩
    have hbound : ∀ N, ∑ i ∈ Finset.range N, x (k + i + 1) ≤ x k / c := fun N ↦ by
      rw [le_div_iff₀ hc, mul_comm]
      exact hpart k N
    have hsum : Summable (fun i ↦ x (k + i + 1)) :=
      summable_of_sum_range_le (fun i ↦ hnonneg _) hbound
    refine ⟨hsum, ?_⟩
    have htsum : ∑' i, x (k + i + 1) ≤ x k / c :=
      hsum.tsum_le_of_sum_range_le hbound
    rwa [le_div_iff₀ hc, mul_comm] at htsum

/-- Relative stability is preserved under shifting the sequence index by `k₀`. -/
theorem IsRelativelyStable.shift {x : ℕ → ℝ} {c : ℝ} (hx : IsRelativelyStable x c) (k₀ : ℕ) :
    IsRelativelyStable (fun k ↦ x (k + k₀)) c := by
  refine ⟨hx.pos, fun k ↦ hx.nonneg (k + k₀), fun k ↦ ?_⟩
  have hfun : (fun i ↦ x (k + i + 1 + k₀)) = (fun i ↦ x (k + k₀ + i + 1)) := by
    funext i
    congr 1
    omega
  rw [hfun]
  exact hx.2.2 (k + k₀)

/-- If a term `x k` of a relatively stable sequence vanishes, then every subsequent term
`x (k + j)` with `1 ≤ j` also vanishes. -/
theorem IsRelativelyStable.eq_zero_of_eq_zero {x : ℕ → ℝ} {c : ℝ} (hx : IsRelativelyStable x c)
    {k : ℕ} (hk : x k = 0) {j : ℕ} (hj : 1 ≤ j) : x (k + j) = 0 := by
  have hj' : k + j = k + (j - 1) + 1 := by omega
  have hle : x (k + (j - 1) + 1) ≤ ∑' i, x (k + i + 1) :=
    (hx.summable_tail k).le_tsum (j - 1) (fun i _ ↦ hx.nonneg _)
  have hmul : c * x (k + (j - 1) + 1) ≤ 0 := by
    calc c * x (k + (j - 1) + 1)
        ≤ c * ∑' i, x (k + i + 1) := mul_le_mul_of_nonneg_left hle hx.pos.le
      _ ≤ x k := hx.mul_tsum_tail_le k
      _ = 0 := hk
  have hnonneg : 0 ≤ x (k + (j - 1) + 1) := hx.nonneg _
  rw [hj']
  nlinarith [hx.pos]

end Predicate

/-! ### Bounded-Horizon Contraction Step -/

section BoundedHorizon

/-- For a relatively stable sequence `x` with constant `c > 0`, any index `k`, and any factor
`ε > 0`, there is a positive step `n ∈ Finset.Icc 1 ⌈(c * ε)⁻¹⌉₊` satisfying
`x (k + n) ≤ ε * x k`. -/
theorem IsRelativelyStable.exists_step_le {x : ℕ → ℝ} {c : ℝ} (hx : IsRelativelyStable x c)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ Finset.Icc 1 ⌈(c * ε)⁻¹⌉₊, x (k + n) ≤ ε * x k := by
  set N : ℕ := ⌈(c * ε)⁻¹⌉₊
  have hce_pos : 0 < c * ε := mul_pos hx.pos hε
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (inv_pos.mpr hce_pos)
  rcases eq_or_lt_of_le (hx.nonneg k) with hxk | hxk
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN_pos⟩, ?_⟩
    rw [hx.eq_zero_of_eq_zero hxk.symm le_rfl, ← hxk, mul_zero]
  · by_contra hcontra
    push Not at hcontra
    have hlt : ∀ i ∈ Finset.range N, ε * x k < x (k + i + 1) := by
      intro i hi
      have hmem : i + 1 ∈ Finset.Icc 1 N := by
        rw [Finset.mem_Icc]
        have hi' : i < N := Finset.mem_range.mp hi
        omega
      simpa [Nat.add_assoc] using hcontra (i + 1) hmem
    have hsum_lt :
        ∑ _i ∈ Finset.range N, (ε * x k) < ∑ i ∈ Finset.range N, x (k + i + 1) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN_pos.ne') hlt
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    have hpart : c * ∑ i ∈ Finset.range N, x (k + i + 1) ≤ x k :=
      ((isRelativelyStable_iff_partialSum x c).mp hx).2.2 k N
    have hceil : (c * ε)⁻¹ ≤ (N : ℝ) := Nat.le_ceil _
    have h1 : 1 ≤ (c * ε) * (N : ℝ) := by
      calc (1 : ℝ) = (c * ε) * (c * ε)⁻¹ := (mul_inv_cancel₀ hce_pos.ne').symm
        _ ≤ (c * ε) * (N : ℝ) := mul_le_mul_of_nonneg_left hceil hce_pos.le
    have h2 : x k ≤ c * ((N : ℝ) * (ε * x k)) := by
      have := mul_le_mul_of_nonneg_right h1 hxk.le
      linarith
    have h3 : c * ((N : ℝ) * (ε * x k)) < c * ∑ i ∈ Finset.range N, x (k + i + 1) :=
      mul_lt_mul_of_pos_left hsum_lt hx.pos
    linarith

/-- Corollary of `IsRelativelyStable.exists_step_le` matching the `0`-inclusive bound
`∃ n ≤ ⌈(c * ε)⁻¹⌉₊, x (k + n) ≤ ε * x k`. -/
theorem IsRelativelyStable.exists_step_le_zero {x : ℕ → ℝ} {c : ℝ} (hx : IsRelativelyStable x c)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≤ ⌈(c * ε)⁻¹⌉₊, x (k + n) ≤ ε * x k := by
  obtain ⟨n, hn, hle⟩ := hx.exists_step_le k hε
  exact ⟨n, (Finset.mem_Icc.mp hn).2, hle⟩

end BoundedHorizon

/-! ### Optimal R-Linear Convergence Factor and Minimizing Horizon -/

section OptimalRate

/-- Candidate r-linear convergence factor `(c * m)⁻¹ ^ (m⁻¹)` associated with stability constant
`c : ℝ` and horizon `m : ℕ+`. -/
@[expose]
noncomputable def relativeStabilityTerm (c : ℝ) (m : ℕ+) : ℝ :=
  (c * (m : ℝ))⁻¹ ^ ((m : ℝ)⁻¹)

/-- Definitional unfolding of `relativeStabilityTerm`. -/
theorem relativeStabilityTerm_def (c : ℝ) (m : ℕ+) :
    relativeStabilityTerm c m = (c * (m : ℝ))⁻¹ ^ ((m : ℝ)⁻¹) :=
  rfl

/-- For `c > 0` and any `m : ℕ+`, `relativeStabilityTerm c m` is strictly positive. -/
theorem relativeStabilityTerm_pos {c : ℝ} (hc : 0 < c) (m : ℕ+) :
    0 < relativeStabilityTerm c m := by
  rw [relativeStabilityTerm_def]
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  exact Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos hc hm)) _

/-- For `c > 0` and `m : ℕ+`, `relativeStabilityTerm c m < 1` if and only if `1 < c * m`. -/
theorem relativeStabilityTerm_lt_one_iff {c : ℝ} (hc : 0 < c) (m : ℕ+) :
    relativeStabilityTerm c m < 1 ↔ 1 < c * (m : ℝ) := by
  rw [relativeStabilityTerm_def]
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hcm : 0 < c * (m : ℝ) := mul_pos hc hm
  have hinv_pos : 0 < (c * (m : ℝ))⁻¹ := inv_pos.mpr hcm
  have hexp_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr hm
  conv_lhs => rw [← Real.one_rpow ((m : ℝ)⁻¹)]
  rw [Real.rpow_lt_rpow_iff hinv_pos.le zero_le_one hexp_pos, inv_lt_one_iff₀]
  exact ⟨fun h ↦ h.resolve_left hcm.not_ge, Or.inr⟩

/-- As the horizon `n + 1` tends to infinity, `relativeStabilityTerm c ⟨n + 1, _⟩` converges
to `1` for any `c > 0`. -/
theorem tendsto_relativeStabilityTerm_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ relativeStabilityTerm c ⟨n + 1, Nat.succ_pos n⟩) atTop (nhds 1) := by
  have ht_atTop : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun n : ℕ ↦ Real.log c / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht_atTop
  have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (nhds 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlog' : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa using hlog
    exact hlog'.comp ht_atTop
  have hexp_arg :
      Tendsto (fun n : ℕ ↦ -(Real.log c / ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)))
        atTop (nhds 0) := by
    simpa using (h1.add h2).neg
  have hexp :
      Tendsto
        (fun n : ℕ ↦
          Real.exp (-(Real.log c / ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1))))
        atTop (nhds 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hexp_arg
  refine hexp.congr fun n ↦ ?_
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  change Real.exp (-(Real.log c / ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1))) =
    relativeStabilityTerm c m
  have hcast : (m : ℝ) = (n : ℝ) + 1 := by
    simp [m]
  rw [relativeStabilityTerm_def, hcast, Real.rpow_def_of_pos (inv_pos.mpr (mul_pos hc hm)),
    Real.log_inv, Real.log_mul hc.ne' hm.ne']
  congr 1
  ring

/-- For any `c > 0`, there exists a positive horizon `m : ℕ+` with
`relativeStabilityTerm c m < 1`. -/
theorem exists_relativeStabilityTerm_lt_one {c : ℝ} (hc : 0 < c) :
    ∃ m : ℕ+, relativeStabilityTerm c m < 1 := by
  let m : ℕ+ := ⟨⌈c⁻¹⌉₊ + 1, Nat.succ_pos _⟩
  refine ⟨m, (relativeStabilityTerm_lt_one_iff hc m).mpr ?_⟩
  have hceil : c⁻¹ ≤ (⌈c⁻¹⌉₊ : ℝ) := Nat.le_ceil _
  have hm : c⁻¹ < (m : ℝ) := by
    have hcast : (m : ℝ) = (⌈c⁻¹⌉₊ : ℝ) + 1 := by
      simp [m]
    linarith
  calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
    _ < c * (m : ℝ) := mul_lt_mul_of_pos_left hm hc

/-- For any `c > 0`, `relativeStabilityTerm c` attains its global minimum on `ℕ+`. -/
theorem exists_isMin_relativeStabilityTerm {c : ℝ} (hc : 0 < c) :
    ∃ m : ℕ+, ∀ n : ℕ+, relativeStabilityTerm c m ≤ relativeStabilityTerm c n := by
  -- Step 1: Pick `m₀` with `τ_c(m₀) < 1` and cutoff `N` beyond which `τ_c(m₀) < τ_c(n + 1)`.
  obtain ⟨m₀, hm₀⟩ := exists_relativeStabilityTerm_lt_one hc
  have hev : ∀ᶠ n : ℕ in atTop,
      relativeStabilityTerm c m₀ < relativeStabilityTerm c ⟨n + 1, Nat.succ_pos n⟩ :=
    (tendsto_relativeStabilityTerm_one hc).eventually (Ioi_mem_nhds hm₀)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  -- Step 2: Minimize on the finite prefix `Icc 1 (max m₀ (N + 1))` and compare tail elements.
  set M : ℕ := max (m₀ : ℕ) (N + 1)
  have hS_nonempty : (Finset.Icc 1 M).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_trans (Nat.succ_pos N) (le_max_right _ _)⟩⟩
  let f : ℕ → ℝ := fun k ↦ if hk : 0 < k then relativeStabilityTerm c ⟨k, hk⟩ else 0
  have hf_eq : ∀ q : ℕ+, f (q : ℕ) = relativeStabilityTerm c q := fun q ↦ by
    have hsub : (⟨(q : ℕ), q.pos⟩ : ℕ+) = q := rfl
    simpa [f, q.pos] using congrArg (relativeStabilityTerm c) hsub
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image (Finset.Icc 1 M) f hS_nonempty
  have hk_pos : 0 < k := (Finset.mem_Icc.mp hk_mem).1
  refine ⟨⟨k, hk_pos⟩, fun n ↦ ?_⟩
  have hfk : f k = relativeStabilityTerm c ⟨k, hk_pos⟩ := by simp [f, hk_pos]
  by_cases hn : (n : ℕ) ≤ M
  · have hn_mem : (n : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨n.pos, hn⟩
    rw [← hfk, ← hf_eq n]
    exact hk_min (n : ℕ) hn_mem
  · push Not at hn
    have hm₀_mem : (m₀ : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨m₀.pos, le_max_left _ _⟩
    have hle_m₀ : relativeStabilityTerm c ⟨k, hk_pos⟩ ≤ relativeStabilityTerm c m₀ := by
      rw [← hfk, ← hf_eq m₀]
      exact hk_min (m₀ : ℕ) hm₀_mem
    have hN_le : N ≤ (n : ℕ) - 1 := by
      have : N + 1 ≤ M := le_max_right _ _
      omega
    have hn_eq : (⟨(n : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = n :=
      PNat.eq (Nat.sub_add_cancel n.pos)
    have hlt_n : relativeStabilityTerm c m₀ < relativeStabilityTerm c n := by
      rw [← hn_eq]
      exact hN ((n : ℕ) - 1) hN_le
    exact hle_m₀.trans hlt_n.le

/-- Optimal r-linear convergence rate `⨅ m : ℕ+, relativeStabilityTerm c m` for stability
constant `c : ℝ`. -/
@[expose]
noncomputable def relativeStabilityRate (c : ℝ) : ℝ :=
  ⨅ m : ℕ+, relativeStabilityTerm c m

/-- Definitional unfolding of `relativeStabilityRate`. -/
theorem relativeStabilityRate_def (c : ℝ) :
    relativeStabilityRate c = ⨅ m : ℕ+, relativeStabilityTerm c m :=
  rfl

/-- The least positive integer `m : ℕ+` minimizing `relativeStabilityTerm c` for `c > 0`. -/
@[expose]
noncomputable def relativeStabilityOptimalStep {c : ℝ} (hc : 0 < c) : ℕ+ :=
  let h : ∃ k : ℕ, ∃ hk : 0 < k,
      ∀ n : ℕ+, relativeStabilityTerm c ⟨k, hk⟩ ≤ relativeStabilityTerm c n :=
    let ⟨m, hm⟩ := exists_isMin_relativeStabilityTerm hc
    ⟨m, m.pos, hm⟩
  let k := @Nat.find
    (fun k ↦ ∃ hk : 0 < k, ∀ n : ℕ+, relativeStabilityTerm c ⟨k, hk⟩ ≤ relativeStabilityTerm c n)
    (Classical.decPred _) h
  ⟨k, (@Nat.find_spec
    (fun k ↦ ∃ hk : 0 < k, ∀ n : ℕ+, relativeStabilityTerm c ⟨k, hk⟩ ≤ relativeStabilityTerm c n)
    (Classical.decPred _) h).1⟩

/-- `relativeStabilityOptimalStep hc` is a global minimizer of `relativeStabilityTerm c`. -/
theorem relativeStabilityOptimalStep_spec {c : ℝ} (hc : 0 < c) :
    ∀ n : ℕ+, relativeStabilityTerm c (relativeStabilityOptimalStep hc) ≤
      relativeStabilityTerm c n :=
  (@Nat.find_spec
    (fun k ↦ ∃ hk : 0 < k, ∀ n : ℕ+, relativeStabilityTerm c ⟨k, hk⟩ ≤ relativeStabilityTerm c n)
    (Classical.decPred _)
    (let ⟨m, hm⟩ := exists_isMin_relativeStabilityTerm hc; ⟨m, m.pos, hm⟩)).2

/-- `relativeStabilityOptimalStep hc` is the least minimizer of `relativeStabilityTerm c`. -/
theorem relativeStabilityOptimalStep_le_of_isMin {c : ℝ} (hc : 0 < c) {m : ℕ+}
    (hm : ∀ n : ℕ+, relativeStabilityTerm c m ≤ relativeStabilityTerm c n) :
    relativeStabilityOptimalStep hc ≤ m :=
  @Nat.find_min'
    (fun k ↦ ∃ hk : 0 < k, ∀ n : ℕ+, relativeStabilityTerm c ⟨k, hk⟩ ≤ relativeStabilityTerm c n)
    (Classical.decPred _)
    (let ⟨m₀, hm₀⟩ := exists_isMin_relativeStabilityTerm hc; ⟨m₀, m₀.pos, hm₀⟩) m ⟨m.pos, hm⟩

/-- Any global minimizer of `relativeStabilityTerm c` attains `relativeStabilityRate c`. -/
theorem relativeStabilityTerm_eq_rate_of_isMin {c : ℝ} {m : ℕ+}
    (hm : ∀ n : ℕ+, relativeStabilityTerm c m ≤ relativeStabilityTerm c n) :
    relativeStabilityTerm c m = relativeStabilityRate c := by
  rw [relativeStabilityRate_def]
  exact (le_antisymm
    (ciInf_le ⟨relativeStabilityTerm c m, Set.forall_mem_range.mpr hm⟩ m)
    (le_ciInf hm)).symm

/-- Evaluating `relativeStabilityTerm c` at `relativeStabilityOptimalStep hc` yields
`relativeStabilityRate c`. -/
theorem relativeStabilityTerm_optimalStep {c : ℝ} (hc : 0 < c) :
    relativeStabilityTerm c (relativeStabilityOptimalStep hc) = relativeStabilityRate c :=
  relativeStabilityTerm_eq_rate_of_isMin (relativeStabilityOptimalStep_spec hc)

/-- For `c > 0`, `relativeStabilityRate c` is at most `relativeStabilityTerm c m` for every
`m : ℕ+`. -/
theorem relativeStabilityRate_le_term {c : ℝ} (hc : 0 < c) (m : ℕ+) :
    relativeStabilityRate c ≤ relativeStabilityTerm c m := by
  rw [relativeStabilityRate_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun n ↦ (relativeStabilityTerm_pos hc n).le⟩ m

/-- For `c > 0`, `relativeStabilityRate c` is strictly positive. -/
theorem relativeStabilityRate_pos {c : ℝ} (hc : 0 < c) : 0 < relativeStabilityRate c := by
  rw [← relativeStabilityTerm_optimalStep hc]
  exact relativeStabilityTerm_pos hc _

/-- For `c > 0`, `relativeStabilityRate c` is strictly less than `1`. -/
theorem relativeStabilityRate_lt_one {c : ℝ} (hc : 0 < c) : relativeStabilityRate c < 1 := by
  obtain ⟨m, hm⟩ := exists_relativeStabilityTerm_lt_one hc
  exact (relativeStabilityRate_le_term hc m).trans_lt hm

/-- Every global minimizer `m : ℕ+` of `relativeStabilityTerm c` (for `c > 0`) satisfies
`1 < c * m`. -/
theorem one_lt_mul_of_isMin_relativeStabilityTerm {c : ℝ} (hc : 0 < c) {m : ℕ+}
    (hm : ∀ n : ℕ+, relativeStabilityTerm c m ≤ relativeStabilityTerm c n) :
    1 < c * (m : ℝ) := by
  rw [← relativeStabilityTerm_lt_one_iff hc]
  obtain ⟨m₀, hm₀⟩ := exists_relativeStabilityTerm_lt_one hc
  exact (hm m₀).trans_lt hm₀

end OptimalRate

/-! ### Subsequential R-Linear Convergence -/

section SubsequentialConvergence

/-- Every relatively stable sequence `x` with stability constant `c` admits, for any minimizer
`m : ℕ+` of `relativeStabilityTerm c`, a strictly increasing subsequence `(x (k l))` with
`k 0 = 0`, bounded step gaps `1 ≤ k (l + 1) - k l ≤ m`, r-linear decay
`x (k l) ≤ relativeStabilityRate c ^ k l * x 0`, and limit `0`. -/
theorem IsRelativelyStable.exists_subseq_rLinear_of_isMin {x : ℕ → ℝ} {c : ℝ}
    (hx : IsRelativelyStable x c) {m : ℕ+}
    (hm : ∀ n : ℕ+, relativeStabilityTerm c m ≤ relativeStabilityTerm c n) :
    ∃ k : ℕ → ℕ, k 0 = 0 ∧
      (∀ l, 1 ≤ k (l + 1) - k l ∧ k (l + 1) - k l ≤ (m : ℕ)) ∧
      StrictMono k ∧
      (∀ l, x (k l) ≤ relativeStabilityRate c ^ k l * x 0) ∧
      Tendsto (fun l ↦ x (k l)) atTop (nhds 0) := by
  -- Step 1: Choose a bounded-horizon step function `step j ∈ [1, m]` for `ε = (c * m)⁻¹`.
  have hc : 0 < c := hx.pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  set ε : ℝ := (c * (m : ℝ))⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (mul_pos hc hm_pos)
  have hceil : ⌈(c * ε)⁻¹⌉₊ = (m : ℕ) := by
    have hce : (c * ε)⁻¹ = ((m : ℕ) : ℝ) := by
      dsimp only [ε]
      field_simp [hc.ne']
    rw [hce, Nat.ceil_natCast]
  have hstep_ex : ∀ j : ℕ, ∃ n, 1 ≤ n ∧ n ≤ (m : ℕ) ∧ x (j + n) ≤ ε * x j := by
    intro j
    obtain ⟨n, hn, hle⟩ := hx.exists_step_le j hε_pos
    rw [hceil, Finset.mem_Icc] at hn
    exact ⟨n, hn.1, hn.2, hle⟩
  choose step hstep_ge hstep_le hstep_dec using hstep_ex
  -- Step 2: Build `k` recursively and verify step gaps, monotonicity, and `k l ≤ l * m`.
  let k : ℕ → ℕ := Nat.rec 0 (fun _ j ↦ j + step j)
  have hk_zero : k 0 = 0 := rfl
  have hk_succ : ∀ l, k (l + 1) = k l + step (k l) := fun _ ↦ rfl
  have hk_gap : ∀ l, 1 ≤ k (l + 1) - k l ∧ k (l + 1) - k l ≤ (m : ℕ) := by
    intro l
    rw [hk_succ l, Nat.add_sub_cancel_left]
    exact ⟨hstep_ge (k l), hstep_le (k l)⟩
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun l ↦ by
    rw [hk_succ l]
    have := hstep_ge (k l)
    omega
  have hk_le_mul : ∀ l, k l ≤ l * (m : ℕ) := by
    intro l
    induction l with
    | zero => simp [hk_zero]
    | succ l ih =>
      rw [hk_succ l, Nat.succ_mul]
      exact Nat.add_le_add ih (hstep_le (k l))
  -- Step 3: Propagate `x (k l) ≤ ε ^ l * x 0` and identify `ε` with `r ^ m`.
  have hx_pow : ∀ l, x (k l) ≤ ε ^ l * x 0 := by
    intro l
    induction l with
    | zero => simp [hk_zero]
    | succ l ih =>
      calc x (k (l + 1)) = x (k l + step (k l)) := by rw [hk_succ l]
        _ ≤ ε * x (k l) := hstep_dec (k l)
        _ ≤ ε * (ε ^ l * x 0) := mul_le_mul_of_nonneg_left ih hε_pos.le
        _ = ε ^ (l + 1) * x 0 := by ring
  set r : ℝ := relativeStabilityRate c
  have hr_eq : r = ε ^ ((m : ℝ)⁻¹) := by
    dsimp only [r]
    rw [← relativeStabilityTerm_eq_rate_of_isMin hm, relativeStabilityTerm_def]
  have hr_pos : 0 < r := relativeStabilityRate_pos hc
  have hr_lt : r < 1 := relativeStabilityRate_lt_one hc
  have hr_pow_m : r ^ (m : ℕ) = ε := by
    rw [hr_eq, ← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le,
      inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
  -- Step 4: Deduce `x (k l) ≤ r ^ k l * x 0` and `x (k l) → 0`.
  have hdecay : ∀ l, x (k l) ≤ r ^ k l * x 0 := by
    intro l
    have heps_eq : ε ^ l = r ^ (l * (m : ℕ)) := by
      rw [mul_comm, pow_mul, hr_pow_m]
    have hpow_le : r ^ (l * (m : ℕ)) ≤ r ^ k l :=
      pow_le_pow_of_le_one hr_pos.le hr_lt.le (hk_le_mul l)
    calc x (k l) ≤ ε ^ l * x 0 := hx_pow l
      _ = r ^ (l * (m : ℕ)) * x 0 := by rw [heps_eq]
      _ ≤ r ^ k l * x 0 := mul_le_mul_of_nonneg_right hpow_le (hx.nonneg 0)
  have htend : Tendsto (fun l ↦ x (k l)) atTop (nhds 0) := by
    have hpow_zero : Tendsto (fun l ↦ r ^ k l * x 0) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ r ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt
      have h2 : Tendsto (fun l ↦ r ^ k l) atTop (nhds 0) :=
        h1.comp hk_mono.tendsto_atTop
      simpa using h2.mul_const (x 0)
    exact squeeze_zero (fun l ↦ hx.nonneg (k l)) hdecay hpow_zero
  exact ⟨k, hk_zero, hk_gap, hk_mono, hdecay, htend⟩

/-- Subsequential r-linear convergence of a relatively stable sequence using the canonical least
minimizing horizon `relativeStabilityOptimalStep hx.1`. -/
theorem IsRelativelyStable.exists_subseq_rLinear {x : ℕ → ℝ} {c : ℝ}
    (hx : IsRelativelyStable x c) :
    ∃ k : ℕ → ℕ, k 0 = 0 ∧
      (∀ l, 1 ≤ k (l + 1) - k l ∧ k (l + 1) - k l ≤ (relativeStabilityOptimalStep hx.1 : ℕ)) ∧
      StrictMono k ∧
      (∀ l, x (k l) ≤ relativeStabilityRate c ^ k l * x 0) ∧
      Tendsto (fun l ↦ x (k l)) atTop (nhds 0) :=
  hx.exists_subseq_rLinear_of_isMin (relativeStabilityOptimalStep_spec hx.1)

end SubsequentialConvergence

/-! ### Non-Monotone Witness -/

section NonMonotoneWitness

private noncomputable def altWitnessSeq (k : ℕ) : ℝ :=
  (if k % 2 = 0 then (1 : ℝ) else 2) * (1 / 10 : ℝ) ^ (k / 2)

private lemma altWitnessSeq_even (n : ℕ) : altWitnessSeq (2 * n) = (1 / 10 : ℝ) ^ n := by
  simp [altWitnessSeq]

private lemma altWitnessSeq_odd (n : ℕ) :
    altWitnessSeq (2 * n + 1) = 2 * (1 / 10 : ℝ) ^ n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [altWitnessSeq, h1, h2]

private lemma altWitnessSeq_nonneg (k : ℕ) : 0 ≤ altWitnessSeq k := by
  dsimp [altWitnessSeq]
  split_ifs <;> positivity

private lemma altWitnessSeq_pair_sum (n m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), altWitnessSeq (2 * (n + 1) + i) ≤
      (1 / 3 : ℝ) * (1 / 10 : ℝ) ^ n := by
  have hsplit :
      ∑ i ∈ Finset.range (2 * m), altWitnessSeq (2 * (n + 1) + i) =
        ∑ j ∈ Finset.range m,
          (altWitnessSeq (2 * (n + 1 + j)) + altWitnessSeq (2 * (n + 1 + j) + 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : 2 * (n + 1) + 2 * m = 2 * (n + 1 + m) := by omega
      have h2 : 2 * (n + 1) + (2 * m + 1) = 2 * (n + 1 + m) + 1 := by omega
      rw [h1, h2, add_assoc]
  rw [hsplit]
  have hterm :
      ∀ j, altWitnessSeq (2 * (n + 1 + j)) + altWitnessSeq (2 * (n + 1 + j) + 1) =
        (3 * (1 / 10 : ℝ) ^ (n + 1)) * (1 / 10 : ℝ) ^ j := fun j ↦ by
    rw [altWitnessSeq_even, altWitnessSeq_odd, pow_add]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hgeom : ∑ j ∈ Finset.range m, (1 / 10 : ℝ) ^ j ≤ 10 / 9 := by
    rw [geom_sum_eq (by norm_num : (1 / 10 : ℝ) ≠ 1)]
    have hpow : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ m := by positivity
    have hrewrite :
        ((1 / 10 : ℝ) ^ m - 1) / (1 / 10 - 1) = (10 / 9) * (1 - (1 / 10 : ℝ) ^ m) := by
      ring
    rw [hrewrite]
    linarith
  calc (3 * (1 / 10 : ℝ) ^ (n + 1)) * ∑ j ∈ Finset.range m, (1 / 10 : ℝ) ^ j
      ≤ (3 * (1 / 10 : ℝ) ^ (n + 1)) * (10 / 9) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (1 / 3 : ℝ) * (1 / 10 : ℝ) ^ n := by rw [pow_succ]; ring

private lemma altWitnessSeq_odd_bound (n N : ℕ) :
    ∑ i ∈ Finset.range N, altWitnessSeq (2 * n + 1 + i + 1) ≤
      (1 / 3 : ℝ) * (1 / 10 : ℝ) ^ n := by
  have hidx : ∀ i, 2 * n + 1 + i + 1 = 2 * (n + 1) + i := fun i ↦ by omega
  simp_rw [hidx]
  have hmono :
      ∑ i ∈ Finset.range N, altWitnessSeq (2 * (n + 1) + i) ≤
        ∑ i ∈ Finset.range (2 * N), altWitnessSeq (2 * (n + 1) + i) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun i _ _ ↦ altWitnessSeq_nonneg _)
  exact hmono.trans (altWitnessSeq_pair_sum n N)

/-- Relative stability strictly generalizes antitone (monotone nonincreasing) and contractive
sequences: the explicit alternating sequence `x (2 * n) = (1 / 10) ^ n`,
`x (2 * n + 1) = 2 * (1 / 10) ^ n` is relatively stable with constant `c = 3 / 7` while
satisfying `x 0 < x 1`, hence is not antitone. -/
theorem exists_isRelativelyStable_not_antitone :
    ∃ x : ℕ → ℝ, ∃ c : ℝ, IsRelativelyStable x c ∧ ¬ Antitone x := by
  refine ⟨altWitnessSeq, 3 / 7, ?_, ?_⟩
  · rw [isRelativelyStable_iff_partialSum]
    refine ⟨by norm_num, altWitnessSeq_nonneg, fun k N ↦ ?_⟩
    rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
    · rw [altWitnessSeq_even n]
      cases N with
      | zero => simp
      | succ N =>
        rw [Finset.sum_range_succ']
        have hhead : 2 * n + 0 + 1 = 2 * n + 1 := by omega
        have htail : ∀ i, 2 * n + (i + 1) + 1 = 2 * n + 1 + i + 1 := fun i ↦ by omega
        simp_rw [hhead, htail, altWitnessSeq_odd n]
        have hle := altWitnessSeq_odd_bound n N
        linarith
    · rw [altWitnessSeq_odd n]
      have hle := altWitnessSeq_odd_bound n N
      have hpow : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ n := by positivity
      linarith
  · intro hanti
    have hle : altWitnessSeq 1 ≤ altWitnessSeq 0 := hanti (Nat.zero_le 1)
    have h0 : altWitnessSeq 0 = 1 := by simpa using altWitnessSeq_even 0
    have h1 : altWitnessSeq 1 = 2 := by simpa using altWitnessSeq_odd 0
    linarith

end NonMonotoneWitness

end Optimization
