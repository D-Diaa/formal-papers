/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import PaperLib.Statistics.Nonparametric.SequenceOrderStatistic

/-!
# Prefix Empirical Distribution Functions, Empirical Quantiles, and Uniform Processes

This module develops the prefix empirical cumulative distribution function
`PaperLib.ProbabilityTheory.prefixEmpiricalCdf`, the uniform empirical process
`PaperLib.ProbabilityTheory.uniformEmpiricalProcess`, the prefix empirical quantile function
`PaperLib.ProbabilityTheory.prefixEmpiricalQuantile`, and the uniform quantile process
`PaperLib.ProbabilityTheory.uniformQuantileProcess` for a real sequence `s : ℕ → ℝ` and sample
prefix length `n : ℕ`, bridged directly to `_root_.ProbabilityTheory.IsCdf`,
`_root_.ProbabilityTheory.empiricalCdfOfFintype`, `_root_.ProbabilityTheory.empiricalCdf`,
`PaperLib.ProbabilityTheory.seqOrderStatistic`, and `Set.projIcc (0 : ℝ) 1 zero_le_one`. All
definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

At `n = 0`, `prefixEmpiricalCdf s 0` vanishes identically under `0⁻¹ = 0` and empty-sum
totalization (hence fails the upper limit condition of `_root_.ProbabilityTheory.IsCdf`), while
`prefixEmpiricalQuantile s 0 u` equals `0` because `seqOrderStatistic` vanishes outside `1 ≤ k ≤ n`.
For `n > 0`, `prefixEmpiricalCdf s n` satisfies `_root_.ProbabilityTheory.IsCdf`, agrees with
`empiricalCdfOfFintype` on `Fin n`, and pairs with `prefixEmpiricalQuantile s n` via the exact
Galois equivalence `prefixEmpiricalQuantile s n u ≤ x ↔ u ≤ prefixEmpiricalCdf s n x` on `(0, 1]`.

## Main definitions

- `PaperLib.ProbabilityTheory.prefixEmpiricalCdf`: `n`-prefix empirical cumulative distribution
  function `(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if s i ≤ x then 1 else 0`.
- `PaperLib.ProbabilityTheory.uniformEmpiricalProcess`: uniform empirical process
  `√(n : ℝ) * (prefixEmpiricalCdf s n x - x)`.
- `PaperLib.ProbabilityTheory.prefixEmpiricalQuantile`: one-based prefix empirical quantile
  `seqOrderStatistic s n (max 1 ⌈(n : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ)⌉₊)`.
- `PaperLib.ProbabilityTheory.uniformQuantileProcess`: uniform quantile process
  `√(n : ℝ) * (u - prefixEmpiricalQuantile s n u)`.

## Main results

- `PaperLib.ProbabilityTheory.prefixEmpiricalCdf_zero`,
  `PaperLib.ProbabilityTheory.prefixEmpiricalCdf_eq_empiricalCdfOfFintype`,
  `PaperLib.ProbabilityTheory.prefixEmpiricalCdf_succ`: empty-sample evaluation, `n ≠ 0`
  finite-type empirical CDF identification, and shifted-index sequence empirical CDF bridge.
- `PaperLib.ProbabilityTheory.monotone_prefixEmpiricalCdf`,
  `PaperLib.ProbabilityTheory.prefixEmpiricalCdf_nonneg`,
  `PaperLib.ProbabilityTheory.prefixEmpiricalCdf_le_one`,
  `PaperLib.ProbabilityTheory.continuousWithinAt_Ici_prefixEmpiricalCdf`,
  `PaperLib.ProbabilityTheory.isCdf_prefixEmpiricalCdf`,
  `PaperLib.ProbabilityTheory.measurable_prefixEmpiricalCdf`: monotonicity, `[0, 1]` bounds,
  right-continuity, `IsCdf` verification for `0 < n`, and Borel measurability.
- `PaperLib.ProbabilityTheory.continuousWithinAt_Ici_uniformEmpiricalProcess`,
  `PaperLib.ProbabilityTheory.measurable_uniformEmpiricalProcess`: right-continuity and Borel
  measurability of `uniformEmpiricalProcess`.
- `PaperLib.ProbabilityTheory.sInf_Icc_zero_one_inter_Ici`: identification of
  `sInf (Set.Icc (0 : ℝ) 1 ∩ Set.Ici x)` with `(Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)` for
  `x ≤ 1`.
- `PaperLib.ProbabilityTheory.prefixEmpiricalQuantile_zero`,
  `PaperLib.ProbabilityTheory.prefixEmpiricalQuantile_of_le_zero`,
  `PaperLib.ProbabilityTheory.prefixEmpiricalQuantile_of_one_le`,
  `PaperLib.ProbabilityTheory.monotone_prefixEmpiricalQuantile`,
  `PaperLib.ProbabilityTheory.measurable_prefixEmpiricalQuantile`,
  `PaperLib.ProbabilityTheory.prefixEmpiricalQuantile_le_iff`: boundary clamping regimes,
  monotonicity, Borel measurability, and the quantile-CDF Galois equivalence on `(0, 1]`.
- `PaperLib.ProbabilityTheory.measurable_uniformQuantileProcess`: Borel measurability of
  `uniformQuantileProcess`.

## References

- G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*, SIAM,
  Philadelphia, 2009, `doi:10.1137/1.9780898719017`.
- A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer,
  New York, 1996, `doi:10.1007/978-1-4757-2545-2`.

## Tags

empirical distribution function, empirical quantile, uniform empirical process,
uniform quantile process, order statistics
-/

public section

namespace PaperLib.ProbabilityTheory

/-! ### Prefix Empirical Distribution Functions and Uniform Empirical Process -/

section PrefixEmpiricalCdf

/-- Prefix empirical cumulative distribution function of the first `n` entries `(s 0, ...,
s (n - 1))` of a real sequence `s : ℕ → ℝ`, totalized to `0` at `n = 0`. -/
noncomputable def prefixEmpiricalCdf (s : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if s i ≤ x then 1 else 0

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.prefixEmpiricalCdf`. -/
theorem prefixEmpiricalCdf_def (s : ℕ → ℝ) (n : ℕ) :
    prefixEmpiricalCdf s n = fun x ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if s i ≤ x then 1 else 0 :=
  by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.prefixEmpiricalCdf`. -/
theorem prefixEmpiricalCdf_apply (s : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    prefixEmpiricalCdf s n x = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if s i ≤ x then 1 else 0 :=
  by rfl

/-- At `n = 0`, `PaperLib.ProbabilityTheory.prefixEmpiricalCdf s 0 x` vanishes. -/
@[simp, grind =]
theorem prefixEmpiricalCdf_zero (s : ℕ → ℝ) (x : ℝ) :
    prefixEmpiricalCdf s 0 x = 0 := by
  simp only [prefixEmpiricalCdf_apply, Finset.range_zero, Finset.sum_empty, mul_zero]

/-- For every nonzero prefix length `n` (`[NeZero n]`), `prefixEmpiricalCdf s n x` coincides with
`_root_.ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ s i) x`. -/
theorem prefixEmpiricalCdf_eq_empiricalCdfOfFintype (s : ℕ → ℝ) (n : ℕ) [NeZero n] (x : ℝ) :
    prefixEmpiricalCdf s n x =
      _root_.ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ s i) x := by
  rw [prefixEmpiricalCdf_apply, _root_.ProbabilityTheory.empiricalCdfOfFintype_apply,
    Fintype.card_fin]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (s i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]

/-- At prefix length `n + 1`, `prefixEmpiricalCdf s (n + 1) x` agrees with the sequence empirical
distribution function `_root_.ProbabilityTheory.empiricalCdf s n x`. -/
theorem prefixEmpiricalCdf_succ (s : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    prefixEmpiricalCdf s (n + 1) x = _root_.ProbabilityTheory.empiricalCdf s n x := by
  rw [prefixEmpiricalCdf_eq_empiricalCdfOfFintype s (n + 1) x,
    _root_.ProbabilityTheory.empiricalCdf_eq_empiricalCdfOfFintype]

/-- For every `s : ℕ → ℝ` and `n : ℕ`, `prefixEmpiricalCdf s n` is monotone nondecreasing on `ℝ`. -/
theorem monotone_prefixEmpiricalCdf (s : ℕ → ℝ) (n : ℕ) : Monotone (prefixEmpiricalCdf s n) := by
  intro x y hxy
  rw [prefixEmpiricalCdf_apply, prefixEmpiricalCdf_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hix : s i ≤ x
  · have hiy : s i ≤ y := hix.trans hxy
    simp only [hix, ↓reduceIte, hiy, le_refl]
  · by_cases hiy : s i ≤ y
    · simp only [hix, ↓reduceIte, hiy, zero_le_one]
    · simp only [hix, ↓reduceIte, hiy, le_refl]

/-- `PaperLib.ProbabilityTheory.prefixEmpiricalCdf s n x` is nonnegative for all `s`, `n`, `x`. -/
theorem prefixEmpiricalCdf_nonneg (s : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ prefixEmpiricalCdf s n x := by
  rw [prefixEmpiricalCdf_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> norm_num

/-- `PaperLib.ProbabilityTheory.prefixEmpiricalCdf s n x` is at most `1` for all `s`, `n`, `x`. -/
theorem prefixEmpiricalCdf_le_one (s : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    prefixEmpiricalCdf s n x ≤ 1 := by
  cases n with
  | zero =>
    rw [prefixEmpiricalCdf_zero]
    exact zero_le_one
  | succ m =>
    rw [prefixEmpiricalCdf_eq_empiricalCdfOfFintype]
    exact _root_.ProbabilityTheory.empiricalCdfOfFintype_le_one _ x

/-- `PaperLib.ProbabilityTheory.prefixEmpiricalCdf s n` is right-continuous at every `x : ℝ` for
every prefix length `n : ℕ`. -/
theorem continuousWithinAt_Ici_prefixEmpiricalCdf (s : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    ContinuousWithinAt (prefixEmpiricalCdf s n) (Set.Ici x) x := by
  cases n with
  | zero =>
    have hzero : prefixEmpiricalCdf s 0 = fun _ ↦ (0 : ℝ) :=
      funext (prefixEmpiricalCdf_zero s)
    rw [hzero]
    exact continuousWithinAt_const
  | succ m =>
    have heq : prefixEmpiricalCdf s (m + 1) =
        fun y ↦ _root_.ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin (m + 1) ↦ s i) y :=
      funext (prefixEmpiricalCdf_eq_empiricalCdfOfFintype s (m + 1))
    rw [heq]
    exact _root_.ProbabilityTheory.continuousWithinAt_empiricalCdfOfFintype_Ici _ x

/-- For every positive prefix length `0 < n`, `prefixEmpiricalCdf s n` satisfies
`_root_.ProbabilityTheory.IsCdf`. -/
theorem isCdf_prefixEmpiricalCdf (s : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    _root_.ProbabilityTheory.IsCdf (prefixEmpiricalCdf s n) := by
  have hnz : NeZero n := ⟨hn.ne'⟩
  have heq : prefixEmpiricalCdf s n =
      fun x ↦ _root_.ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ s i) x :=
    funext (prefixEmpiricalCdf_eq_empiricalCdfOfFintype s n)
  refine ⟨monotone_prefixEmpiricalCdf s n, continuousWithinAt_Ici_prefixEmpiricalCdf s n, ?_, ?_⟩
  · rw [heq]
    exact _root_.ProbabilityTheory.tendsto_empiricalCdfOfFintype_atBot _
  · rw [heq]
    exact _root_.ProbabilityTheory.tendsto_empiricalCdfOfFintype_atTop _

/-- For every `n : ℕ` and `x : ℝ`, `s ↦ prefixEmpiricalCdf s n x` is Borel measurable on
`ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_prefixEmpiricalCdf (n : ℕ) (x : ℝ) :
    Measurable (fun s : ℕ → ℝ ↦ prefixEmpiricalCdf s n x) := by
  simp only [prefixEmpiricalCdf_def]
  refine Measurable.const_mul ?_ (n : ℝ)⁻¹
  refine Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_
  exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

/-- The uniform empirical process `√n * (prefixEmpiricalCdf s n x - x)` associated with the
prefix `(s 0, ..., s (n - 1))`. -/
noncomputable def uniformEmpiricalProcess (s : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √(n : ℝ) * (prefixEmpiricalCdf s n x - x)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.uniformEmpiricalProcess`. -/
theorem uniformEmpiricalProcess_def (s : ℕ → ℝ) (n : ℕ) :
    uniformEmpiricalProcess s n = fun x ↦ √(n : ℝ) * (prefixEmpiricalCdf s n x - x) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.uniformEmpiricalProcess`. -/
theorem uniformEmpiricalProcess_apply (s : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    uniformEmpiricalProcess s n x = √(n : ℝ) * (prefixEmpiricalCdf s n x - x) := by
  rfl

/-- `PaperLib.ProbabilityTheory.uniformEmpiricalProcess s n` is right-continuous at every
`x : ℝ`. -/
theorem continuousWithinAt_Ici_uniformEmpiricalProcess (s : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    ContinuousWithinAt (uniformEmpiricalProcess s n) (Set.Ici x) x := by
  rw [uniformEmpiricalProcess_def]
  exact ((continuousWithinAt_Ici_prefixEmpiricalCdf s n x).sub continuousWithinAt_id).const_mul
    √(n : ℝ)

/-- For every `n : ℕ` and `x : ℝ`, `s ↦ uniformEmpiricalProcess s n x` is Borel measurable on
`ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_uniformEmpiricalProcess (n : ℕ) (x : ℝ) :
    Measurable (fun s : ℕ → ℝ ↦ uniformEmpiricalProcess s n x) := by
  simp only [uniformEmpiricalProcess_def]
  exact ((measurable_prefixEmpiricalCdf n x).sub measurable_const).const_mul √(n : ℝ)

end PrefixEmpiricalCdf

/-! ### Unit-Interval Projection, Prefix Empirical Quantiles, and Uniform Quantile Process -/

section PrefixEmpiricalQuantile

/-- For every `x ≤ 1`, the infimum of `[0, 1] ∩ [x, ∞)` equals the canonical unit-interval
projection `(Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)`. -/
theorem sInf_Icc_zero_one_inter_Ici {x : ℝ} (hx : x ≤ 1) :
    sInf (Set.Icc (0 : ℝ) 1 ∩ Set.Ici x) = (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := by
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ici x = Set.Icc (max 0 x) 1 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, max_le_iff]
    tauto
  rw [hinter, csInf_Icc (max_le zero_le_one hx), Set.coe_projIcc, min_eq_right hx]

/-- Prefix empirical quantile function of `(s 0, ..., s (n - 1))` evaluated at `u : ℝ`, clamping
`u` to `[0, 1]` via `Set.projIcc` and indexing the one-based rank `max 1 ⌈n * proj(u)⌉₊` in
`seqOrderStatistic`. Totalized to `0` when `n = 0`. -/
noncomputable def prefixEmpiricalQuantile (s : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  seqOrderStatistic s n (max 1 ⌈(n : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ)⌉₊)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.prefixEmpiricalQuantile`. -/
theorem prefixEmpiricalQuantile_def (s : ℕ → ℝ) (n : ℕ) :
    prefixEmpiricalQuantile s n = fun u ↦
      seqOrderStatistic s n (max 1 ⌈(n : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ)⌉₊) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.prefixEmpiricalQuantile`. -/
theorem prefixEmpiricalQuantile_apply (s : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    prefixEmpiricalQuantile s n u =
      seqOrderStatistic s n (max 1 ⌈(n : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ)⌉₊) := by
  rfl

/-- At `n = 0`, `PaperLib.ProbabilityTheory.prefixEmpiricalQuantile s 0 u` vanishes. -/
@[simp, grind =]
theorem prefixEmpiricalQuantile_zero (s : ℕ → ℝ) (u : ℝ) :
    prefixEmpiricalQuantile s 0 u = 0 := by
  rw [prefixEmpiricalQuantile_apply]
  simp only [Nat.cast_zero, zero_mul, Nat.ceil_zero, Nat.max_eq_left (Nat.zero_le 1)]
  exact seqOrderStatistic_of_not_mem s (by decide)

/-- For `u ≤ 0`, `prefixEmpiricalQuantile s n u` evaluates to the minimum prefix entry
`seqOrderStatistic s n 1`. -/
theorem prefixEmpiricalQuantile_of_le_zero (s : ℕ → ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ 0) :
    prefixEmpiricalQuantile s n u = seqOrderStatistic s n 1 := by
  rw [prefixEmpiricalQuantile_apply, Set.projIcc_of_le_left zero_le_one hu]
  simp only [mul_zero, Nat.ceil_zero, Nat.max_eq_left (Nat.zero_le 1)]

/-- For `0 < n` and `1 ≤ u`, `prefixEmpiricalQuantile s n u` evaluates to the maximum prefix entry
`seqOrderStatistic s n n`. -/
theorem prefixEmpiricalQuantile_of_one_le (s : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {u : ℝ}
    (hu : 1 ≤ u) : prefixEmpiricalQuantile s n u = seqOrderStatistic s n n := by
  rw [prefixEmpiricalQuantile_apply, Set.projIcc_of_right_le zero_le_one hu]
  simp only [mul_one, Nat.ceil_natCast, max_eq_right (Nat.succ_le_of_lt hn)]

/-- For every `s : ℕ → ℝ` and `n : ℕ`, `prefixEmpiricalQuantile s n` is monotone nondecreasing on
`ℝ`. -/
theorem monotone_prefixEmpiricalQuantile (s : ℕ → ℝ) (n : ℕ) :
    Monotone (prefixEmpiricalQuantile s n) := by
  intro u v huv
  cases n with
  | zero =>
    rw [prefixEmpiricalQuantile_zero, prefixEmpiricalQuantile_zero]
  | succ m =>
    let k₁ : ℕ := max 1 ⌈((m + 1 : ℕ) : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ)⌉₊
    let k₂ : ℕ := max 1 ⌈((m + 1 : ℕ) : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one v : ℝ)⌉₊
    have hk₁ : 0 < k₁ := Nat.lt_of_lt_of_le one_pos (le_max_left 1 _)
    have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ) ≤
        (Set.projIcc (0 : ℝ) 1 zero_le_one v : ℝ) :=
      Set.monotone_projIcc zero_le_one huv
    have hmul : ((m + 1 : ℕ) : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one v : ℝ) :=
      mul_le_mul_of_nonneg_left hproj (Nat.cast_nonneg (m + 1))
    have hk₁₂ : k₁ ≤ k₂ := max_le_max_left 1 (Nat.ceil_mono hmul)
    have hvle : (Set.projIcc (0 : ℝ) 1 zero_le_one v : ℝ) ≤ 1 :=
      (Set.projIcc (0 : ℝ) 1 zero_le_one v).property.right
    have hceil : ⌈((m + 1 : ℕ) : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one v : ℝ)⌉₊ ≤ m + 1 := by
      refine Nat.ceil_le.mpr ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hvle (Nat.cast_nonneg (m + 1))
    have hk₂ : k₂ ≤ m + 1 := max_le (Nat.succ_pos m) hceil
    exact seqOrderStatistic_mono_rank s hk₁ hk₁₂ hk₂

/-- For every `n : ℕ` and `u : ℝ`, `s ↦ prefixEmpiricalQuantile s n u` is Borel measurable on
`ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_prefixEmpiricalQuantile (n : ℕ) (u : ℝ) :
    Measurable (fun s : ℕ → ℝ ↦ prefixEmpiricalQuantile s n u) := by
  simpa only [prefixEmpiricalQuantile_def] using
    measurable_seqOrderStatistic n
      (max 1 ⌈(n : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ)⌉₊)

/-- Galois equivalence between the prefix empirical quantile and the prefix empirical distribution
function on `(0, 1]` for `0 < n`:
`prefixEmpiricalQuantile s n u ≤ x ↔ u ≤ prefixEmpiricalCdf s n x`. -/
theorem prefixEmpiricalQuantile_le_iff (s : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {u : ℝ} (hu₀ : 0 < u)
    (hu₁ : u ≤ 1) (x : ℝ) :
    prefixEmpiricalQuantile s n u ≤ x ↔ u ≤ prefixEmpiricalCdf s n x := by
  have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu₀.le, hu₁⟩
  have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = u := by
    rw [Set.projIcc_of_mem zero_le_one huIcc]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnu_pos : 0 < (n : ℝ) * u := mul_pos hn_pos hu₀
  have hceil_pos : 0 < ⌈(n : ℝ) * u⌉₊ := Nat.ceil_pos.mpr hnu_pos
  have hceil_le : ⌈(n : ℝ) * u⌉₊ ≤ n := by
    refine Nat.ceil_le.mpr ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu₁ hn_pos.le
  have hk_eq : max 1 ⌈(n : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ)⌉₊ = ⌈(n : ℝ) * u⌉₊ := by
    rw [hproj, max_eq_right hceil_pos]
  rw [prefixEmpiricalQuantile_apply, hk_eq, seqOrderStatistic_le_iff s ⟨hceil_pos, hceil_le⟩ x]
  rw [Nat.ceil_le]
  have hcard : ((Finset.univ.filter fun i : Fin n ↦ s i ≤ x).card : ℝ) =
      ∑ i ∈ Finset.range n, if s i ≤ x then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum,
      Fin.sum_univ_eq_sum_range (fun i ↦ ((if s i ≤ x then 1 else 0 : ℕ) : ℝ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> norm_num
  rw [hcard, prefixEmpiricalCdf_apply]
  exact (le_inv_mul_iff₀ hn_pos).symm

/-- The uniform quantile process `√n * (u - prefixEmpiricalQuantile s n u)` associated with the
prefix `(s 0, ..., s (n - 1))`. -/
noncomputable def uniformQuantileProcess (s : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  √(n : ℝ) * (u - prefixEmpiricalQuantile s n u)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.uniformQuantileProcess`. -/
theorem uniformQuantileProcess_def (s : ℕ → ℝ) (n : ℕ) :
    uniformQuantileProcess s n = fun u ↦ √(n : ℝ) * (u - prefixEmpiricalQuantile s n u) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.uniformQuantileProcess`. -/
theorem uniformQuantileProcess_apply (s : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    uniformQuantileProcess s n u = √(n : ℝ) * (u - prefixEmpiricalQuantile s n u) := by
  rfl

/-- For every `n : ℕ` and `u : ℝ`, `s ↦ uniformQuantileProcess s n u` is Borel measurable on
`ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_uniformQuantileProcess (n : ℕ) (u : ℝ) :
    Measurable (fun s : ℕ → ℝ ↦ uniformQuantileProcess s n u) := by
  simp only [uniformQuantileProcess_def]
  exact (measurable_const.sub (measurable_prefixEmpiricalQuantile n u)).const_mul √(n : ℝ)

end PrefixEmpiricalQuantile

/-! ### Non-Vacuity and Boundary Sharpness Witnesses -/

section Witnesses

private lemma seqOrderStatistic_fin_eq {s : ℕ → ℝ} {n k : ℕ} (hk : 0 < k ∧ k ≤ n) {v : ℝ}
    {S : Finset (Fin n)} (hScard : k ≤ S.card) (hle : ∀ i ∈ S, s i ≤ v)
    {T : Finset (Fin n)} (hTcard : T.card < k) (hlt : ∀ i : Fin n, s i < v → i ∈ T) :
    seqOrderStatistic s n k = v := by
  refine le_antisymm ?_ (not_lt.mp ?_)
  · rw [seqOrderStatistic_le_iff s hk v]
    refine hScard.trans (Finset.card_le_card fun i hi ↦ ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle i hi⟩
  · intro hlt_ord
    rw [seqOrderStatistic_lt_iff s hk v] at hlt_ord
    have hsub : (Finset.univ.filter fun i : Fin n ↦ s i < v) ⊆ T := by
      intro i hi
      exact hlt i (Finset.mem_filter.mp hi).right
    exact not_lt_of_ge (hlt_ord.trans (Finset.card_le_card hsub)) hTcard

example :
    let s : ℕ → ℝ := fun _ ↦ 1
    (∀ x : ℝ, prefixEmpiricalCdf s 0 x = 0) ∧
      (¬ _root_.ProbabilityTheory.IsCdf (prefixEmpiricalCdf s 0)) ∧
      (∀ u : ℝ, prefixEmpiricalQuantile s 0 u = 0) := by
  intro s
  refine ⟨fun x ↦ prefixEmpiricalCdf_zero s x, fun hCdf ↦ ?_,
    fun u ↦ prefixEmpiricalQuantile_zero s u⟩
  have hzero : prefixEmpiricalCdf s 0 = fun _ ↦ (0 : ℝ) := funext (prefixEmpiricalCdf_zero s)
  have hlim : Filter.Tendsto (prefixEmpiricalCdf s 0) Filter.atTop (nhds 0) := by
    rw [hzero]
    exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hlim hCdf.tendsto_atTop)

example :
    let s : ℕ → ℝ := fun i ↦ match i with | 0 => 2 | 1 => 1 | 2 => 2 | _ => -10
    _root_.ProbabilityTheory.IsCdf (prefixEmpiricalCdf s 3) ∧
      prefixEmpiricalCdf s 3 (3 / 2) = 1 / 3 ∧
      prefixEmpiricalCdf s 3 2 = 1 ∧
      prefixEmpiricalQuantile s 3 (-1) = 1 ∧
      prefixEmpiricalQuantile s 3 (1 / 2) = 2 ∧
      prefixEmpiricalQuantile s 3 2 = 2 ∧
      sInf (Set.Icc (0 : ℝ) 1 ∩ Set.Ici (-1 / 2 : ℝ)) = 0 ∧
      sInf (Set.Icc (0 : ℝ) 1 ∩ Set.Ici (1 / 2 : ℝ)) = 1 / 2 ∧
      sInf (Set.Icc (0 : ℝ) 1 ∩ Set.Ici (2 : ℝ)) ≠
        (Set.projIcc (0 : ℝ) 1 zero_le_one (2 : ℝ) : ℝ) := by
  let s : ℕ → ℝ := fun i ↦ match i with | 0 => 2 | 1 => 1 | 2 => 2 | _ => -10
  have hCdf : _root_.ProbabilityTheory.IsCdf (prefixEmpiricalCdf s 3) :=
    isCdf_prefixEmpiricalCdf s (by decide)
  have hF1 : prefixEmpiricalCdf s 3 (3 / 2) = 1 / 3 := by
    rw [prefixEmpiricalCdf_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num [s]
  have hF2 : prefixEmpiricalCdf s 3 2 = 1 := by
    rw [prefixEmpiricalCdf_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num [s]
  have hQneg : prefixEmpiricalQuantile s 3 (-1) = 1 := by
    rw [prefixEmpiricalQuantile_of_le_zero s 3 (by norm_num)]
    exact seqOrderStatistic_fin_eq (by decide) (S := {1}) (by decide)
      (fun j hj ↦ by simp only [Finset.mem_singleton] at hj; subst hj; norm_num [s])
      (T := ∅) (by decide) (fun j hj ↦ by fin_cases j <;> norm_num [s] at hj)
  have hQhalf : prefixEmpiricalQuantile s 3 (1 / 2) = 2 := by
    have hk : max 1 ⌈((3 : ℕ) : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 2 : ℝ) : ℝ)⌉₊ = 2 := by
      rw [Set.projIcc_of_mem zero_le_one (by norm_num)]
      have hceil : ⌈((3 : ℕ) : ℝ) * (1 / 2 : ℝ)⌉₊ = 2 := by
        refine Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
      rw [hceil]
      decide
    rw [prefixEmpiricalQuantile_apply, hk]
    exact seqOrderStatistic_fin_eq (by decide) (S := {0, 1}) (by decide)
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> norm_num [s])
      (T := {1}) (by decide)
      (fun j hj ↦ by
        fin_cases j
        · norm_num [s] at hj
        · exact Finset.mem_singleton_self 1
        · norm_num [s] at hj)
  have hQtwo : prefixEmpiricalQuantile s 3 2 = 2 := by
    rw [prefixEmpiricalQuantile_of_one_le s (by decide) (by norm_num)]
    exact seqOrderStatistic_fin_eq (by decide) (S := Finset.univ) (by decide)
      (fun j _ ↦ by fin_cases j <;> norm_num [s])
      (T := {1}) (by decide)
      (fun j hj ↦ by
        fin_cases j
        · norm_num [s] at hj
        · exact Finset.mem_singleton_self 1
        · norm_num [s] at hj)
  have hsInf1 : sInf (Set.Icc (0 : ℝ) 1 ∩ Set.Ici (-1 / 2 : ℝ)) = 0 := by
    rw [sInf_Icc_zero_one_inter_Ici (by norm_num), Set.projIcc_of_le_left zero_le_one (by norm_num)]
  have hsInf2 : sInf (Set.Icc (0 : ℝ) 1 ∩ Set.Ici (1 / 2 : ℝ)) = 1 / 2 := by
    rw [sInf_Icc_zero_one_inter_Ici (by norm_num), Set.projIcc_of_mem zero_le_one (by norm_num)]
  have hsInf_sharp : sInf (Set.Icc (0 : ℝ) 1 ∩ Set.Ici (2 : ℝ)) ≠
      (Set.projIcc (0 : ℝ) 1 zero_le_one (2 : ℝ) : ℝ) := by
    have hempty : Set.Icc (0 : ℝ) 1 ∩ Set.Ici (2 : ℝ) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
      intro h
      linarith [h.left.right, h.right]
    rw [hempty, Real.sInf_empty, Set.projIcc_of_right_le zero_le_one (by norm_num)]
    norm_num
  exact ⟨hCdf, hF1, hF2, hQneg, hQhalf, hQtwo, hsInf1, hsInf2, hsInf_sharp⟩

example :
    let s : ℕ → ℝ := fun i ↦ match i with | 0 => 1 / 4 | 1 => 3 / 4 | 2 => 1 / 2 | 3 => 1 | _ => 0
    uniformEmpiricalProcess s 4 (3 / 8) = -1 / 4 ∧
      uniformQuantileProcess s 4 (3 / 8) = -1 / 4 ∧
      (0 : ℝ) ≤ prefixEmpiricalCdf (fun _ ↦ (1 : ℝ)) 1 0 ∧
      ¬ (prefixEmpiricalQuantile (fun _ ↦ (1 : ℝ)) 1 0 ≤ 0) ∧
      prefixEmpiricalQuantile (fun _ ↦ (1 : ℝ)) 1 2 ≤ 1 ∧
      ¬ ((2 : ℝ) ≤ prefixEmpiricalCdf (fun _ ↦ (1 : ℝ)) 1 1) := by
  let s : ℕ → ℝ := fun i ↦ match i with | 0 => 1 / 4 | 1 => 3 / 4 | 2 => 1 / 2 | 3 => 1 | _ => 0
  have hsqrt4 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hU : uniformEmpiricalProcess s 4 (3 / 8) = -1 / 4 := by
    rw [uniformEmpiricalProcess_apply, hsqrt4, prefixEmpiricalCdf_apply, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [s]
  have hQ : prefixEmpiricalQuantile s 4 (3 / 8) = 1 / 2 := by
    have hk : max 1 ⌈((4 : ℕ) : ℝ) * (Set.projIcc (0 : ℝ) 1 zero_le_one (3 / 8 : ℝ) : ℝ)⌉₊ = 2 := by
      rw [Set.projIcc_of_mem zero_le_one (by norm_num)]
      have hceil : ⌈((4 : ℕ) : ℝ) * (3 / 8 : ℝ)⌉₊ = 2 := by
        refine Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
      rw [hceil]
      decide
    rw [prefixEmpiricalQuantile_apply, hk]
    exact seqOrderStatistic_fin_eq (by decide) (S := {0, 2}) (by decide)
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> norm_num [s])
      (T := {0}) (by decide)
      (fun j hj ↦ by
        fin_cases j
        · exact Finset.mem_singleton_self 0
        · norm_num [s] at hj
        · norm_num [s] at hj
        · norm_num [s] at hj)
  have hV : uniformQuantileProcess s 4 (3 / 8) = -1 / 4 := by
    rw [uniformQuantileProcess_apply, hsqrt4, hQ]
    norm_num
  have hF10 : prefixEmpiricalCdf (fun _ ↦ (1 : ℝ)) 1 0 = 0 := by
    rw [prefixEmpiricalCdf_apply, Finset.sum_range_one]
    norm_num
  have hQ10 : prefixEmpiricalQuantile (fun _ ↦ (1 : ℝ)) 1 0 = 1 := by
    rw [prefixEmpiricalQuantile_of_le_zero _ 1 (le_refl 0)]
    exact seqOrderStatistic_fin_eq (by decide) (S := {0}) (by decide)
      (fun _ _ ↦ le_refl 1) (T := ∅) (by decide)
      (fun j hj ↦ by fin_cases j; exact False.elim (lt_irrefl (1 : ℝ) hj))
  have hQ12 : prefixEmpiricalQuantile (fun _ ↦ (1 : ℝ)) 1 2 = 1 := by
    rw [prefixEmpiricalQuantile_of_one_le _ one_pos (by norm_num)]
    exact seqOrderStatistic_fin_eq (by decide) (S := {0}) (by decide)
      (fun _ _ ↦ le_refl 1) (T := ∅) (by decide)
      (fun j hj ↦ by fin_cases j; exact False.elim (lt_irrefl (1 : ℝ) hj))
  have hF11 : prefixEmpiricalCdf (fun _ ↦ (1 : ℝ)) 1 1 = 1 := by
    rw [prefixEmpiricalCdf_apply, Finset.sum_range_one]
    norm_num
  refine ⟨hU, hV, ?_, ?_, ?_, ?_⟩
  · rw [hF10]
  · rw [hQ10]; norm_num
  · rw [hQ12]
  · rw [hF11]; norm_num

end Witnesses

end PaperLib.ProbabilityTheory
