module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecificLimits.Catalan

/-!
# Kummer's Universal Convergence Test, Raabe's Test, Bertrand's Series, and Gauss's Ratio Test

When consecutive ratios `a (n + 1) / a n` of a strictly positive real series `∑' n, a n` tend to
`1`, d'Alembert's ratio test is inconclusive. Comparing consecutive ratios against an auxiliary
positive multiplier sequence `d : ℕ → ℝ` via the Kummer defect
`Real.kummerDefect d a n = d n * (a n / a (n + 1)) - d (n + 1)` yields a universal necessary and
sufficient criterion for summability together with an explicit quantitative tail bound, and a
companion divergence criterion when `∑' n, (d n)⁻¹` diverges.

Specializing `d n = n + 1` produces Raabe's convergence and divergence tests, while combining
Cauchy's condensation test with logarithmic multipliers `d n = (n + 1) * Real.log (n + 2)` yields
Bertrand's logarithmic `p`-series threshold and Gauss's hypergeometric ratio test—including
divergence at the critical parameter `μ = 1`. Applying Gauss's test to rising-factorial ratio
products `Real.risingFactorialRatio α β` characterizes their boundary summability (`1 < β - α`),
proves summability of the normalized Catalan series `∑' n, (catalan n : ℝ) / 4 ^ n` at its critical
radius `1 / 4`, and—bridging `Real.tendsto_tsum_powerSeries_nhdsWithin_lt` (Abel's real limit
theorem) with `TauCeti.tsum_catalan_mul_pow_sq_mul_add_one`—evaluates the critical Catalan sum
`∑' n, (catalan n : ℝ) / 4 ^ n = 2`.

## Main declarations

* `Real.kummerDefect`, `Real.kummerDefect_def`, `Real.kummerDefect_apply`,
  `Real.kummerDefect_mul_succ`, `Real.kummerDefect_const_mul_left`,
  `Real.kummerDefect_const_mul_right`, `Real.kummerDefect_natCast_add_one`: Kummer's consecutive
  ratio defect `d n * (a n / a (n + 1)) - d (n + 1)` and its telescoping and scaling identities.
* `Real.HasKummerWitness`, `Real.hasKummerWitness_def`, `Real.hasKummerWitness_iff`,
  `Real.HasKummerWitness.of_kummer`, `Real.HasKummerWitness.const_mul_pos`: typeclass predicate
  asserting existence of a positive multiplier sequence with a uniform positive Kummer margin.
* `Real.sum_range_nat_add_le_of_kummer`, `Real.summable_of_kummer`,
  `Real.tsum_nat_add_le_of_kummer`, `Real.summable_iff_hasKummerWitness`,
  `Real.not_summable_of_kummer_nonpos`: Kummer's quantitative tail bound, universal summability
  equivalence, and divergence criterion for strictly positive real series.
* `Real.hasKummerWitness_inv_succ_sq`, `Real.not_hasKummerWitness_inv_succ`,
  `Real.exists_hasKummerWitness_and_not_hasKummerWitness`: domain-authentic positive and negative
  witnesses for `Real.HasKummerWitness` on shifted `p`-series and harmonic series.
* `Real.summable_of_raabe`, `Real.tsum_nat_add_le_of_raabe`, `Real.summable_of_tendsto_raabe`,
  `Real.not_summable_of_raabe_le_one`, `Real.not_summable_of_tendsto_raabe_lt_one`: Raabe's
  quantitative tail bound, eventual and limit convergence tests, and eventual and limit divergence
  tests.
* `Real.summable_bertrand_iff`, `Real.not_summable_one_div_add_two_mul_log`: sharp `1 < p`
  summability equivalence for Bertrand's logarithmic `p`-series and divergence at `p = 1`.
* `Real.summable_iff_one_lt_of_gauss_ratio`: Gauss's hypergeometric ratio test characterizing
  summability via `1 < μ` under an `O((n + 1) ^ (-p))` remainder (`1 < p`).
* `Real.risingFactorialRatio`, `Real.risingFactorialRatio_def`, `Real.risingFactorialRatio_zero`,
  `Real.risingFactorialRatio_succ`, `Real.risingFactorialRatio_pos`,
  `Real.risingFactorialRatio_div_succ`, `Real.summable_risingFactorialRatio_iff`: rising-factorial
  ratio products `∏ k ∈ Finset.range n, ((k + α) / (k + β))` and their `1 < β - α` summability
  threshold.
* `Real.catalan_div_four_pow_eq_risingFactorialRatio`, `Real.summable_catalan_div_four_pow`,
  `Real.tsum_catalan_div_four_pow`, `Real.hasSum_catalan_div_four_pow`: rising-factorial
  representation, summability, and exact value `2` of the critical Catalan series
  `∑' n, (catalan n : ℝ) / 4 ^ n`.
-/

public section

open Filter Finset
open scoped Topology

namespace Real

/-! ### Kummer defect and Kummer witnesses -/

section KummerDefect

/-- For real sequences `d, a : ℕ → ℝ` and index `n : ℕ`, the Kummer defect is
`d n * (a n / a (n + 1)) - d (n + 1)`. -/
noncomputable def kummerDefect (d a : ℕ → ℝ) (n : ℕ) : ℝ :=
  d n * (a n / a (n + 1)) - d (n + 1)

/-- Function-level unfolding equation for `Real.kummerDefect`. -/
theorem kummerDefect_def (d a : ℕ → ℝ) :
    kummerDefect d a = fun n ↦ d n * (a n / a (n + 1)) - d (n + 1) := by rfl

/-- Pointwise evaluation of `Real.kummerDefect`. -/
@[simp, grind =]
theorem kummerDefect_apply (d a : ℕ → ℝ) (n : ℕ) :
    kummerDefect d a n = d n * (a n / a (n + 1)) - d (n + 1) := by rfl

/-- Telescoping identity obtained by multiplying `Real.kummerDefect d a n` by a nonzero next term
`a (n + 1)`. -/
theorem kummerDefect_mul_succ {d a : ℕ → ℝ} {n : ℕ} (ha : a (n + 1) ≠ 0) :
    kummerDefect d a n * a (n + 1) = d n * a n - d (n + 1) * a (n + 1) := by
  rw [kummerDefect_apply, sub_mul, mul_assoc, div_mul_cancel₀ _ ha]

/-- Scaling the multiplier sequence `d` on the left scales `Real.kummerDefect` linearly. -/
theorem kummerDefect_const_mul_left (c : ℝ) (d a : ℕ → ℝ) (n : ℕ) :
    kummerDefect (fun k ↦ c * d k) a n = c * kummerDefect d a n := by
  simp only [kummerDefect_apply]
  ring

/-- Scaling the tested sequence `a` by any nonzero constant leaves `Real.kummerDefect` unchanged. -/
theorem kummerDefect_const_mul_right {c : ℝ} (hc : c ≠ 0) (d a : ℕ → ℝ) (n : ℕ) :
    kummerDefect d (fun k ↦ c * a k) n = kummerDefect d a n := by
  simp only [kummerDefect_apply, mul_div_mul_left _ _ hc]

/-- With the linear multiplier `d k = k + 1`, the Kummer defect reduces to Raabe's quantity minus
`1`. -/
theorem kummerDefect_natCast_add_one (a : ℕ → ℝ) (n : ℕ) :
    kummerDefect (fun k ↦ (k + 1 : ℝ)) a n = (n + 1 : ℝ) * (a n / a (n + 1) - 1) - 1 := by
  rw [kummerDefect_apply]
  push_cast
  ring

/-- A sequence `a : ℕ → ℝ` admits a Kummer witness if there exist a strictly positive multiplier
sequence `d : ℕ → ℝ`, an index threshold `N : ℕ`, and a strictly positive margin `δ : ℝ` such that
`δ ≤ kummerDefect d a n` for all `n ≥ N`. -/
class HasKummerWitness (a : ℕ → ℝ) : Prop where
  /-- Existence of a positive multiplier sequence, threshold, and uniform positive Kummer margin. -/
  exists_witness :
    ∃ (d : ℕ → ℝ) (N : ℕ) (δ : ℝ),
      (∀ n, 0 < d n) ∧ 0 < δ ∧ ∀ n ≥ N, δ ≤ kummerDefect d a n

/-- Unfolding characterization of `Real.HasKummerWitness`. -/
theorem hasKummerWitness_def (a : ℕ → ℝ) :
    HasKummerWitness a ↔
      ∃ (d : ℕ → ℝ) (N : ℕ) (δ : ℝ),
        (∀ n, 0 < d n) ∧ 0 < δ ∧ ∀ n ≥ N, δ ≤ kummerDefect d a n :=
  ⟨fun h ↦ h.exists_witness, fun h ↦ ⟨h⟩⟩

/-- Existential characterization of `Real.HasKummerWitness`. -/
@[simp, grind =]
theorem hasKummerWitness_iff {a : ℕ → ℝ} :
    HasKummerWitness a ↔
      ∃ (d : ℕ → ℝ) (N : ℕ) (δ : ℝ),
        (∀ n, 0 < d n) ∧ 0 < δ ∧ ∀ n ≥ N, δ ≤ kummerDefect d a n :=
  ⟨fun h ↦ h.exists_witness, fun h ↦ ⟨h⟩⟩

/-- Constructor for `Real.HasKummerWitness` from an explicit positive multiplier sequence and
uniform positive defect lower bound. -/
theorem HasKummerWitness.of_kummer {a d : ℕ → ℝ} {N : ℕ} {δ : ℝ}
    (hd : ∀ n, 0 < d n) (hδ : 0 < δ) (hk : ∀ n ≥ N, δ ≤ kummerDefect d a n) :
    HasKummerWitness a :=
  ⟨⟨d, N, δ, hd, hδ, hk⟩⟩

/-- `Real.HasKummerWitness` is invariant under scaling the sequence by any nonzero constant. -/
theorem HasKummerWitness.const_mul_pos {a : ℕ → ℝ} (ha : HasKummerWitness a)
    {c : ℝ} (hc : c ≠ 0) :
    HasKummerWitness (fun n ↦ c * a n) := by
  rcases ha.exists_witness with ⟨d, N, δ, hd, hδ, hk⟩
  refine ⟨⟨d, N, δ, hd, hδ, fun n hn ↦ ?_⟩⟩
  rw [kummerDefect_const_mul_right hc]
  exact hk n hn

end KummerDefect

/-! ### Kummer's universal convergence equivalence and divergence criterion -/

section KummerTest

/-- Quantitative telescoping upper bound on finite tail sums of a positive sequence satisfying
Kummer's defect inequality `δ ≤ kummerDefect d a n` for `n ≥ N`. -/
theorem sum_range_nat_add_le_of_kummer {a d : ℕ → ℝ} {N : ℕ} {δ : ℝ}
    (ha : ∀ n, 0 < a n) (hd : ∀ n, 0 < d n) (hδ : 0 < δ)
    (hk : ∀ n ≥ N, δ ≤ kummerDefect d a n) (M : ℕ) :
    (∑ k ∈ range M, a (N + 1 + k)) ≤ d N * a N / δ := by
  rw [le_div_iff₀ hδ, mul_comm, mul_sum]
  have hstep (k : ℕ) :
      δ * a (N + 1 + k) ≤ d (N + k) * a (N + k) - d (N + (k + 1)) * a (N + (k + 1)) := by
    have hidx : N + 1 + k = N + k + 1 := by omega
    rw [hidx, ← Nat.add_assoc]
    calc
      δ * a (N + k + 1)
        ≤ kummerDefect d a (N + k) * a (N + k + 1) :=
          mul_le_mul_of_nonneg_right (hk (N + k) (Nat.le_add_right N k)) (ha (N + k + 1)).le
      _ = d (N + k) * a (N + k) - d (N + k + 1) * a (N + k + 1) :=
          kummerDefect_mul_succ (ha (N + k + 1)).ne'
  calc
    (∑ k ∈ range M, δ * a (N + 1 + k))
      ≤ ∑ k ∈ range M, (d (N + k) * a (N + k) - d (N + (k + 1)) * a (N + (k + 1))) :=
        sum_le_sum fun k _ ↦ hstep k
    _ = d N * a N - d (N + M) * a (N + M) := by
        simpa only [Nat.add_zero] using sum_range_sub' (fun k ↦ d (N + k) * a (N + k)) M
    _ ≤ d N * a N := by
        have hpos : 0 < d (N + M) * a (N + M) := mul_pos (hd (N + M)) (ha (N + M))
        linarith

/-- Kummer's sufficiency test: if `a` and `d` are strictly positive sequences and
`δ ≤ kummerDefect d a n` for some `δ > 0` and all `n ≥ N`, then `a` is summable. -/
theorem summable_of_kummer {a d : ℕ → ℝ} {N : ℕ} {δ : ℝ}
    (ha : ∀ n, 0 < a n) (hd : ∀ n, 0 < d n) (hδ : 0 < δ)
    (hk : ∀ n ≥ N, δ ≤ kummerDefect d a n) :
    Summable a := by
  have htail : Summable (fun k : ℕ ↦ a (N + 1 + k)) :=
    summable_of_sum_range_le (fun k ↦ (ha (N + 1 + k)).le)
      (sum_range_nat_add_le_of_kummer ha hd hδ hk)
  have hshift : (fun k : ℕ ↦ a (k + (N + 1))) = fun k : ℕ ↦ a (N + 1 + k) :=
    funext fun k ↦ congrArg a (Nat.add_comm k (N + 1))
  exact (_root_.summable_nat_add_iff (N + 1)).mp (hshift ▸ htail)

/-- Kummer's quantitative tail bound: under the hypotheses of `Real.summable_of_kummer`, the tail
series `∑' k, a (N + 1 + k)` is at most `d N * a N / δ`. -/
theorem tsum_nat_add_le_of_kummer {a d : ℕ → ℝ} {N : ℕ} {δ : ℝ}
    (ha : ∀ n, 0 < a n) (hd : ∀ n, 0 < d n) (hδ : 0 < δ)
    (hk : ∀ n ≥ N, δ ≤ kummerDefect d a n) :
    (∑' k : ℕ, a (N + 1 + k)) ≤ d N * a N / δ :=
  Real.tsum_le_of_sum_range_le (fun k ↦ (ha (N + 1 + k)).le)
    (sum_range_nat_add_le_of_kummer ha hd hδ hk)

/-- Kummer's universal convergence equivalence: a strictly positive real sequence `a : ℕ → ℝ` is
summable if and only if it admits a Kummer witness (`Real.HasKummerWitness a`). -/
theorem summable_iff_hasKummerWitness {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    Summable a ↔ HasKummerWitness a := by
  constructor
  · intro hs
    have htail_summable (n : ℕ) : Summable (fun k : ℕ ↦ a (n + 1 + k)) := by
      have hshift : (fun k : ℕ ↦ a (n + 1 + k)) = fun k ↦ a (k + (n + 1)) :=
        funext fun k ↦ congrArg a (Nat.add_comm (n + 1) k)
      rw [hshift]
      exact (_root_.summable_nat_add_iff (n + 1)).mpr hs
    let R : ℕ → ℝ := fun n ↦ ∑' k : ℕ, a (n + 1 + k)
    have hR_pos (n : ℕ) : 0 < R n := by
      have hle : a (n + 1 + 0) ≤ R n :=
        (htail_summable n).le_tsum 0 fun k _ ↦ (ha (n + 1 + k)).le
      exact (ha (n + 1)).trans_le (by simpa only [Nat.add_zero] using hle)
    have hR_step (n : ℕ) : R n - R (n + 1) = a (n + 1) := by
      have h0 := (htail_summable n).tsum_eq_zero_add
      have hreidx : (fun k : ℕ ↦ a (n + 1 + (k + 1))) = fun k : ℕ ↦ a (n + 1 + 1 + k) :=
        funext fun k ↦ congrArg a (by omega)
      change R n = a (n + 1 + 0) + ∑' k : ℕ, a (n + 1 + (k + 1)) at h0
      rw [Nat.add_zero, hreidx] at h0
      change R n = a (n + 1) + R (n + 1) at h0
      linarith
    refine ⟨⟨fun n ↦ R n / a n, 0, 1, fun n ↦ div_pos (hR_pos n) (ha n), zero_lt_one,
      fun n _ ↦ ?_⟩⟩
    have han : a n ≠ 0 := (ha n).ne'
    have han1 : a (n + 1) ≠ 0 := (ha (n + 1)).ne'
    have hdef : kummerDefect (fun k ↦ R k / a k) a n = 1 := by
      rw [kummerDefect_apply]
      calc
        R n / a n * (a n / a (n + 1)) - R (n + 1) / a (n + 1)
          = (R n - R (n + 1)) / a (n + 1) := by field_simp
        _ = a (n + 1) / a (n + 1) := by rw [hR_step n]
        _ = 1 := div_self han1
    exact hdef.ge
  · rintro ⟨⟨d, N, δ, hd, hδ, hk⟩⟩
    exact summable_of_kummer ha hd hδ hk

/-- Kummer's divergence criterion: if `a` and `d` are strictly positive sequences such that
`∑' n, (d n)⁻¹` diverges and `kummerDefect d a n ≤ 0` eventually, then `∑' n, a n` diverges. -/
theorem not_summable_of_kummer_nonpos {a d : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n, 0 < a n) (hd : ∀ n, 0 < d n)
    (hd_div : ¬ Summable (fun n ↦ (d n)⁻¹))
    (hk : ∀ n ≥ N, kummerDefect d a n ≤ 0) :
    ¬ Summable a := by
  have hmono : ∀ n ≥ N, d N * a N ≤ d n * a n := by
    refine Nat.le_induction le_rfl fun n hn ih ↦ ?_
    have hmul : kummerDefect d a n * a (n + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hk n hn) (ha (n + 1)).le
    rw [kummerDefect_mul_succ (ha (n + 1)).ne'] at hmul
    linarith
  intro hs
  apply hd_div
  have hsN : Summable (fun k : ℕ ↦ a (k + N)) := (_root_.summable_nat_add_iff N).mpr hs
  have hconst_pos : 0 < d N * a N := mul_pos (hd N) (ha N)
  have hdN : Summable (fun k : ℕ ↦ (d (k + N))⁻¹) := by
    refine (hsN.div_const (d N * a N)).of_nonneg_of_le (fun k ↦ inv_nonneg.mpr (hd (k + N)).le)
      fun k ↦ ?_
    have hle := hmono (k + N) (Nat.le_add_left N k)
    rw [inv_eq_one_div, div_le_div_iff₀ (hd (k + N)) hconst_pos]
    linarith
  exact (_root_.summable_nat_add_iff N).mp hdN

/-- The shifted inverse-square sequence `n ↦ ((n + 1 : ℝ) ^ 2)⁻¹` admits a Kummer witness. -/
theorem hasKummerWitness_inv_succ_sq :
    HasKummerWitness (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) := by
  rw [← summable_iff_hasKummerWitness (fun n ↦ by positivity)]
  have hs : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (_root_.summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)
  simpa only [Nat.cast_add, Nat.cast_one] using hs

/-- The shifted harmonic sequence `n ↦ (n + 1 : ℝ)⁻¹` does not admit a Kummer witness. -/
theorem not_hasKummerWitness_inv_succ :
    ¬ HasKummerWitness (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) := by
  rw [← summable_iff_hasKummerWitness (fun n ↦ by positivity)]
  intro hs
  apply Real.not_summable_natCast_inv
  refine (_root_.summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp ?_
  simpa only [Nat.cast_add, Nat.cast_one] using hs

/-- Non-vacuity and non-tautology witness: there exist strictly positive real sequences `a` and `b`
such that `a` admits a Kummer witness while `b` does not. -/
theorem exists_hasKummerWitness_and_not_hasKummerWitness :
    ∃ a b : ℕ → ℝ,
      (∀ n, 0 < a n) ∧ (∀ n, 0 < b n) ∧ HasKummerWitness a ∧ ¬ HasKummerWitness b :=
  ⟨fun n ↦ ((n + 1 : ℝ) ^ 2)⁻¹, fun n ↦ (n + 1 : ℝ)⁻¹,
    fun n ↦ by positivity, fun n ↦ by positivity,
    hasKummerWitness_inv_succ_sq, not_hasKummerWitness_inv_succ⟩

end KummerTest

/-! ### Raabe's convergence and divergence tests -/

section RaabeTest

/-- Raabe's convergence test: if `a` is strictly positive and there exist `p > 1` and `N : ℕ` such
that `p ≤ (n + 1 : ℝ) * (a n / a (n + 1) - 1)` for all `n ≥ N`, then `a` is summable. -/
theorem summable_of_raabe {a : ℕ → ℝ} {p : ℝ} {N : ℕ}
    (ha : ∀ n, 0 < a n) (hp : 1 < p)
    (hr : ∀ n ≥ N, p ≤ (n + 1 : ℝ) * (a n / a (n + 1) - 1)) :
    Summable a := by
  refine summable_of_kummer (d := fun n ↦ (n + 1 : ℝ)) (N := N) (δ := p - 1)
    ha (fun n ↦ by positivity) (by linarith) fun n hn ↦ ?_
  rw [kummerDefect_natCast_add_one]
  linarith [hr n hn]

/-- Raabe's quantitative tail bound: if `a` is strictly positive, `1 < p`, and
`p ≤ (n + 1 : ℝ) * (a n / a (n + 1) - 1)` for all `n ≥ N`, then
`∑' k, a (N + 1 + k) ≤ (N + 1 : ℝ) * a N / (p - 1)`. -/
theorem tsum_nat_add_le_of_raabe {a : ℕ → ℝ} {p : ℝ} {N : ℕ}
    (ha : ∀ n, 0 < a n) (hp : 1 < p)
    (hr : ∀ n ≥ N, p ≤ (n + 1 : ℝ) * (a n / a (n + 1) - 1)) :
    (∑' k : ℕ, a (N + 1 + k)) ≤ (N + 1 : ℝ) * a N / (p - 1) := by
  refine tsum_nat_add_le_of_kummer (d := fun n ↦ (n + 1 : ℝ)) (N := N) (δ := p - 1)
    ha (fun n ↦ by positivity) (by linarith) fun n hn ↦ ?_
  rw [kummerDefect_natCast_add_one]
  linarith [hr n hn]

/-- Limit form of Raabe's convergence test: if `a` is strictly positive and
`(n + 1 : ℝ) * (a n / a (n + 1) - 1)` tends to `L > 1`, then `a` is summable. -/
theorem summable_of_tendsto_raabe {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n, 0 < a n) (hL : 1 < L)
    (ht : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * (a n / a (n + 1) - 1)) atTop (𝓝 L)) :
    Summable a := by
  have hev : ∀ᶠ (n : ℕ) in atTop, (1 + L) / 2 ≤ (n + 1 : ℝ) * (a n / a (n + 1) - 1) :=
    ht.eventually (Ici_mem_nhds (by linarith))
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  exact summable_of_raabe ha (by linarith) hN

/-- Raabe's divergence test: if `a` is strictly positive and
`(n + 1 : ℝ) * (a n / a (n + 1) - 1) ≤ 1` for all `n ≥ N`, then `a` is not summable. -/
theorem not_summable_of_raabe_le_one {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n, 0 < a n)
    (hr : ∀ n ≥ N, (n + 1 : ℝ) * (a n / a (n + 1) - 1) ≤ 1) :
    ¬ Summable a := by
  have hd_div : ¬ Summable (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) := by
    intro hs
    apply Real.not_summable_natCast_inv
    refine (_root_.summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp ?_
    simpa only [Nat.cast_add, Nat.cast_one] using hs
  refine not_summable_of_kummer_nonpos (d := fun n ↦ (n + 1 : ℝ)) (N := N)
    ha (fun n ↦ by positivity) hd_div fun n hn ↦ ?_
  rw [kummerDefect_natCast_add_one]
  linarith [hr n hn]

/-- Limit form of Raabe's divergence test: if `a` is strictly positive and
`(n + 1 : ℝ) * (a n / a (n + 1) - 1)` tends to `L < 1`, then `a` is not summable. -/
theorem not_summable_of_tendsto_raabe_lt_one {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n, 0 < a n) (hL : L < 1)
    (ht : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * (a n / a (n + 1) - 1)) atTop (𝓝 L)) :
    ¬ Summable a := by
  have hev : ∀ᶠ (n : ℕ) in atTop, (n + 1 : ℝ) * (a n / a (n + 1) - 1) ≤ 1 :=
    ht.eventually (Iic_mem_nhds hL)
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  exact not_summable_of_raabe_le_one ha hN

end RaabeTest

/-! ### Bertrand's logarithmic `p`-series -/

section BertrandSeries

private lemma log_nat_add_two_pos (n : ℕ) : 0 < Real.log (n + 2) :=
  Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma bertrand_condensed_den_ub {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) :
    ((2 : ℝ) ^ m + 1) * (Real.log ((2 : ℝ) ^ m + 1)) ^ p ≤
      (2 * (2 * Real.log 2) ^ p) * ((2 : ℝ) ^ m * (m : ℝ) ^ p) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have h2m_le : (2 : ℝ) ^ m + 1 ≤ 2 * (2 : ℝ) ^ m := by linarith
  have hlog_ub : Real.log ((2 : ℝ) ^ m + 1) ≤ (2 * Real.log 2) * (m : ℝ) := by
    calc
      Real.log ((2 : ℝ) ^ m + 1)
        ≤ Real.log (2 * (2 : ℝ) ^ m) := Real.log_le_log (by positivity) h2m_le
      _ = Real.log ((2 : ℝ) ^ (m + 1)) := by rw [pow_succ']
      _ = (m + 1 : ℕ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ (2 * (m : ℝ)) * Real.log 2 := by push_cast; nlinarith
      _ = (2 * Real.log 2) * (m : ℝ) := by ring
  have hlog_pos : 0 < Real.log ((2 : ℝ) ^ m + 1) := Real.log_pos (by linarith)
  have hrpow_ub : (Real.log ((2 : ℝ) ^ m + 1)) ^ p ≤ (2 * Real.log 2) ^ p * (m : ℝ) ^ p := by
    calc
      (Real.log ((2 : ℝ) ^ m + 1)) ^ p
        ≤ ((2 * Real.log 2) * (m : ℝ)) ^ p := Real.rpow_le_rpow hlog_pos.le hlog_ub hp.le
      _ = (2 * Real.log 2) ^ p * (m : ℝ) ^ p := Real.mul_rpow (by positivity) hm_pos.le
  calc
    ((2 : ℝ) ^ m + 1) * (Real.log ((2 : ℝ) ^ m + 1)) ^ p
      ≤ (2 * (2 : ℝ) ^ m) * ((2 * Real.log 2) ^ p * (m : ℝ) ^ p) :=
        mul_le_mul h2m_le hrpow_ub (by positivity) (by positivity)
    _ = (2 * (2 * Real.log 2) ^ p) * ((2 : ℝ) ^ m * (m : ℝ) ^ p) := by ring

private lemma bertrand_condensed_den_lb {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ m * ((Real.log 2) ^ p * (m : ℝ) ^ p) ≤
      ((2 : ℝ) ^ m + 1) * (Real.log ((2 : ℝ) ^ m + 1)) ^ p := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_lt : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m + 1 := by linarith
  have hlog_lb : Real.log 2 * (m : ℝ) ≤ Real.log ((2 : ℝ) ^ m + 1) := by
    calc
      Real.log 2 * (m : ℝ) = (m : ℝ) * Real.log 2 := mul_comm _ _
      _ = Real.log ((2 : ℝ) ^ m) := (Real.log_pow 2 m).symm
      _ ≤ Real.log ((2 : ℝ) ^ m + 1) := Real.log_le_log (by positivity) hpow_lt
  have hrpow_lb : (Real.log 2) ^ p * (m : ℝ) ^ p ≤ (Real.log ((2 : ℝ) ^ m + 1)) ^ p := by
    calc
      (Real.log 2) ^ p * (m : ℝ) ^ p
        = (Real.log 2 * (m : ℝ)) ^ p := (Real.mul_rpow hlog2.le hm_pos.le).symm
      _ ≤ (Real.log ((2 : ℝ) ^ m + 1)) ^ p :=
          Real.rpow_le_rpow (by positivity) hlog_lb hp.le
  exact mul_le_mul hpow_lt hrpow_lb (by positivity) (by positivity)

/-- Bertrand's logarithmic `p`-series theorem: for every `p : ℝ`, the series
`∑' n : ℕ, 1 / ((n + 2 : ℝ) * (Real.log (n + 2)) ^ p)` is summable if and only if `1 < p`. -/
theorem summable_bertrand_iff {p : ℝ} :
    Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℝ) * (Real.log (n + 2)) ^ p)) ↔ 1 < p := by
  rcases le_or_gt p 0 with hp | hp
  · refine iff_of_false ?_ (by linarith)
    intro hs
    let N : ℕ := ⌈Real.exp 1⌉₊
    have hsN :
        Summable (fun k : ℕ ↦
          1 / (((k + N : ℕ) + 2 : ℝ) * (Real.log ((k + N : ℕ) + 2)) ^ p)) :=
      (_root_.summable_nat_add_iff N).mpr hs
    have hcomp : Summable (fun k : ℕ ↦ 1 / ((k + (N + 2) : ℕ) : ℝ)) := by
      refine hsN.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
      have hcast : (((k + (N + 2) : ℕ) : ℝ)) = ((k + N : ℕ) + 2 : ℝ) := by push_cast; ring
      rw [hcast]
      have hexp : Real.exp 1 ≤ ((k + N : ℕ) + 2 : ℝ) :=
        (Nat.le_ceil (Real.exp 1)).trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
      have hlog1 : 1 ≤ Real.log ((k + N : ℕ) + 2) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hexp
      have hrpow : (Real.log ((k + N : ℕ) + 2)) ^ p ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlog1 hp
      have hpos1 : (0 : ℝ) < ((k + N : ℕ) + 2 : ℝ) := by positivity
      have hpos2 : 0 < (Real.log ((k + N : ℕ) + 2)) ^ p :=
        Real.rpow_pos_of_pos (log_nat_add_two_pos (k + N)) p
      rw [one_div_le_one_div hpos1 (mul_pos hpos1 hpos2)]
      exact mul_le_of_le_one_right hpos1.le hrpow
    exact Real.not_summable_one_div_natCast ((_root_.summable_nat_add_iff (N + 2)).mp hcomp)
  · let f : ℕ → ℝ := fun m ↦
      if m = 0 then 0 else 1 / ((m + 1 : ℝ) * (Real.log (m + 1)) ^ p)
    have hf_succ (n : ℕ) : f (n + 1) = 1 / ((n + 2 : ℝ) * (Real.log (n + 2)) ^ p) := by
      simp only [f, Nat.succ_ne_zero, ↓reduceIte]
      push_cast
      ring_nf
    rw [show (fun n : ℕ ↦ 1 / ((n + 2 : ℝ) * (Real.log (n + 2)) ^ p)) = fun n ↦ f (n + 1)
      from funext fun n ↦ (hf_succ n).symm]
    rw [_root_.summable_nat_add_iff 1]
    have hf_nonneg (m : ℕ) : 0 ≤ f m := by
      rcases m.eq_zero_or_pos with rfl | hm
      · simp [f]
      · simp only [f, hm.ne', ↓reduceIte]
        have hm1 : (1 : ℝ) < m + 1 := by exact_mod_cast Nat.succ_lt_succ hm
        have hlog : 0 < Real.log (m + 1) := Real.log_pos hm1
        positivity
    have hf_mono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
      intro m n hm hmn
      have hn : 0 < n := hm.trans_le hmn
      simp only [f, hm.ne', hn.ne', ↓reduceIte]
      have hm1 : (1 : ℝ) < m + 1 := by exact_mod_cast Nat.succ_lt_succ hm
      have hmn1 : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have hlogm : 0 < Real.log (m + 1) := Real.log_pos hm1
      have hlog_le : Real.log (m + 1) ≤ Real.log (n + 1) :=
        Real.log_le_log (by positivity) hmn1
      have hrpow_le : (Real.log (m + 1)) ^ p ≤ (Real.log (n + 1)) ^ p :=
        Real.rpow_le_rpow hlogm.le hlog_le hp.le
      gcongr
    rw [← summable_condensed_iff_of_nonneg hf_nonneg hf_mono]
    rw [← _root_.summable_nat_add_iff 1]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hg_eq (k : ℕ) :
        (2 : ℝ) ^ (k + 1) * f (2 ^ (k + 1)) =
          (2 : ℝ) ^ (k + 1) /
            (((2 : ℝ) ^ (k + 1) + 1) * (Real.log ((2 : ℝ) ^ (k + 1) + 1)) ^ p) := by
      simp only [f, pow_ne_zero _ two_ne_zero, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat,
        mul_one_div]
    simp_rw [hg_eq]
    have hp_series : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ p) ↔ 1 < p := by
      rw [_root_.summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ p) 1,
        Real.summable_one_div_nat_rpow]
    rw [← hp_series]
    constructor
    · intro hs
      refine (hs.mul_left (2 * (2 * Real.log 2) ^ p)).of_nonneg_of_le (fun k ↦ by positivity)
        fun k ↦ ?_
      have hm : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hm_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hlog_pos : 0 < Real.log ((2 : ℝ) ^ (k + 1) + 1) :=
        Real.log_pos (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k + 1)])
      rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hm_pos p) (by positivity)]
      calc
        1 * (((2 : ℝ) ^ (k + 1) + 1) * (Real.log ((2 : ℝ) ^ (k + 1) + 1)) ^ p)
          = ((2 : ℝ) ^ (k + 1) + 1) * (Real.log ((2 : ℝ) ^ (k + 1) + 1)) ^ p := one_mul _
        _ ≤ (2 * (2 * Real.log 2) ^ p) * ((2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ p) :=
            bertrand_condensed_den_ub hp hm
        _ = 2 * (2 * Real.log 2) ^ p * (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ p := by ring
    · intro hs
      refine (hs.mul_left (1 / (Real.log 2) ^ p)).of_nonneg_of_le (fun k ↦ ?_) fun k ↦ ?_
      · have hlog_pos : 0 < Real.log ((2 : ℝ) ^ (k + 1) + 1) :=
          Real.log_pos (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k + 1)])
        positivity
      · have hm : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        have hm_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hlog_pos : 0 < Real.log ((2 : ℝ) ^ (k + 1) + 1) :=
          Real.log_pos (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k + 1)])
        rw [one_div_mul_one_div,
          div_le_div_iff₀ (by positivity)
            (mul_pos (Real.rpow_pos_of_pos hlog2 p) (Real.rpow_pos_of_pos hm_pos p))]
        calc
          (2 : ℝ) ^ (k + 1) * ((Real.log 2) ^ p * ((k + 1 : ℕ) : ℝ) ^ p)
            ≤ ((2 : ℝ) ^ (k + 1) + 1) * (Real.log ((2 : ℝ) ^ (k + 1) + 1)) ^ p :=
              bertrand_condensed_den_lb hp hm
          _ = 1 * (((2 : ℝ) ^ (k + 1) + 1) * (Real.log ((2 : ℝ) ^ (k + 1) + 1)) ^ p) :=
              (one_mul _).symm

/-- The critical Bertrand series `∑' n : ℕ, 1 / ((n + 2 : ℝ) * Real.log (n + 2))` diverges. -/
theorem not_summable_one_div_add_two_mul_log :
    ¬ Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℝ) * Real.log (n + 2))) := by
  have h := (summable_bertrand_iff (p := 1)).not.mpr (lt_irrefl (1 : ℝ))
  simpa only [Real.rpow_one] using h

end BertrandSeries

/-! ### Gauss's hypergeometric ratio test -/

section GaussTest

private lemma tendsto_inv_rpow_nat_add_one {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ q)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n + 1 : ℝ) * q) atTop atTop :=
    (Real.tendsto_log_atTop.comp h1).atTop_mul_const hq
  have hexp : Tendsto (fun n : ℕ ↦ (Real.exp (Real.log (n + 1 : ℝ) * q))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp hlog)
  refine hexp.congr fun n ↦ ?_
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n + 1) q]

private lemma mul_log_sub_log_succ_le (n : ℕ) :
    (n + 2 : ℝ) * (Real.log (n + 2) - Real.log (n + 3)) ≤ -2 / 3 := by
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have hn3 : (0 : ℝ) < n + 3 := by positivity
  have hlog : Real.log (n + 2) - Real.log (n + 3) ≤ -1 / (n + 3 : ℝ) := by
    rw [← Real.log_div hn2.ne' hn3.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hn2 hn3)).trans_eq ?_
    field_simp
    ring
  calc
    (n + 2 : ℝ) * (Real.log (n + 2) - Real.log (n + 3))
      ≤ (n + 2 : ℝ) * (-1 / (n + 3 : ℝ)) := mul_le_mul_of_nonneg_left hlog hn2.le
    _ ≤ -2 / 3 := by
        rw [mul_div_assoc', le_div_iff₀ (by norm_num), div_mul_eq_mul_div, div_le_iff₀ hn3]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith

private lemma tendsto_raabe_of_gauss_ratio {a : ℕ → ℝ} {μ C p : ℝ} (hp : 1 < p)
    (h : ∀ᶠ n in atTop, |a n / a (n + 1) - (1 + μ / (n + 1 : ℝ))| ≤ C / (n + 1 : ℝ) ^ p) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * (a n / a (n + 1) - 1)) atTop (𝓝 μ) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (by
    simpa only [mul_zero] using
      (tendsto_inv_rpow_nat_add_one (by linarith : 0 < p - 1)).const_mul C)
  filter_upwards [h] with n hn
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hid :
      (n + 1 : ℝ) * (a n / a (n + 1) - 1) - μ =
        (n + 1 : ℝ) * (a n / a (n + 1) - (1 + μ / (n + 1 : ℝ))) := by
    field_simp
    ring
  rw [Real.norm_eq_abs, hid, abs_mul, abs_of_pos hn1]
  calc
    (n + 1 : ℝ) * |a n / a (n + 1) - (1 + μ / (n + 1 : ℝ))|
      ≤ (n + 1 : ℝ) * (C / (n + 1 : ℝ) ^ p) := mul_le_mul_of_nonneg_left hn hn1.le
    _ = C * ((n + 1 : ℝ) ^ (p - 1))⁻¹ := by
        rw [div_eq_mul_inv, mul_left_comm, ← Real.rpow_neg hn1.le, ← Real.rpow_neg hn1.le,
          ← Real.rpow_one_add' hn1.le (by linarith)]
        ring_nf

private lemma not_summable_of_gauss_ratio_one {a : ℕ → ℝ} {C p : ℝ}
    (ha : ∀ n, 0 < a n) (hC : 0 ≤ C) (hp : 1 < p)
    (h : ∀ᶠ n in atTop, |a n / a (n + 1) - (1 + 1 / (n + 1 : ℝ))| ≤ C / (n + 1 : ℝ) ^ p) :
    ¬ Summable a := by
  let d : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * Real.log (n + 2)
  have hd (n : ℕ) : 0 < d n := mul_pos (by positivity) (log_nat_add_two_pos n)
  have hd_div : ¬ Summable (fun n ↦ (d n)⁻¹) := by
    intro hs
    apply not_summable_one_div_add_two_mul_log
    refine hs.of_nonneg_of_le (fun n ↦ by have := log_nat_add_two_pos n; positivity) fun n ↦ ?_
    have hlog : 0 < Real.log (n + 2) := log_nat_add_two_pos n
    have hle : d n ≤ (n + 2 : ℝ) * Real.log (n + 2) := by dsimp only [d]; gcongr; linarith
    exact inv_eq_one_div (d n) ▸ one_div_le_one_div_of_le (hd n) hle
  let ε : ℝ := (p - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hrem_tendsto :
      Tendsto (fun n : ℕ ↦ (C * (2 ^ ε / ε)) * ((n + 1 : ℝ) ^ ε)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_rpow_nat_add_one hε).const_mul (C * (2 ^ ε / ε))
  have hev_small :
      ∀ᶠ (n : ℕ) in atTop, (C * (2 ^ ε / ε)) * ((n + 1 : ℝ) ^ ε)⁻¹ ≤ 2 / 3 :=
    hrem_tendsto.eventually (Iic_mem_nhds (by norm_num))
  have hev_kummer : ∀ᶠ (n : ℕ) in atTop, kummerDefect d a n ≤ 0 := by
    filter_upwards [h, hev_small] with n hn hsmall
    let r : ℝ := a n / a (n + 1) - (1 + 1 / (n + 1 : ℝ))
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    have hlog_pos : 0 < Real.log (n + 2) := log_nat_add_two_pos n
    have hdef :
        kummerDefect d a n =
          (n + 2 : ℝ) * (Real.log (n + 2) - Real.log (n + 3)) +
            (n + 1 : ℝ) * (r * Real.log (n + 2)) := by
      rw [kummerDefect_apply]
      dsimp only [d, r]
      push_cast
      have hcast2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      have hcast3 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
      rw [hcast2, hcast3]
      field_simp
      ring
    have hlog_ub : Real.log (n + 2) ≤ (2 ^ ε / ε) * (n + 1 : ℝ) ^ ε := by
      have hle2 : (n + 2 : ℝ) ≤ 2 * (n + 1 : ℝ) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      calc
        Real.log (n + 2) ≤ (n + 2 : ℝ) ^ ε / ε := Real.log_le_rpow_div hn2.le hε
        _ ≤ (2 * (n + 1 : ℝ)) ^ ε / ε := by gcongr
        _ = (2 ^ ε / ε) * (n + 1 : ℝ) ^ ε := by
            rw [Real.mul_rpow (by norm_num) hn1.le]
            ring
    have hr_bound :
        (n + 1 : ℝ) * (r * Real.log (n + 2)) ≤
          (C * (2 ^ ε / ε)) * ((n + 1 : ℝ) ^ ε)⁻¹ := by
      have hprod :
          |r| * Real.log (n + 2) ≤
            (C / (n + 1 : ℝ) ^ p) * ((2 ^ ε / ε) * (n + 1 : ℝ) ^ ε) :=
        mul_le_mul hn hlog_ub hlog_pos.le (div_nonneg hC (Real.rpow_pos_of_pos hn1 p).le)
      have h_abs : r * Real.log (n + 2) ≤ |r| * Real.log (n + 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self r) hlog_pos.le
      have hexp : 1 + ε + (-p) = -ε := by dsimp only [ε]; ring
      have hpow_eq :
          (n + 1 : ℝ) * (n + 1 : ℝ) ^ ε * ((n + 1 : ℝ) ^ p)⁻¹ = ((n + 1 : ℝ) ^ ε)⁻¹ := by
        rw [← Real.rpow_neg hn1.le, ← Real.rpow_neg hn1.le,
          ← Real.rpow_one_add' hn1.le (by linarith), ← Real.rpow_add hn1, hexp]
      calc
        (n + 1 : ℝ) * (r * Real.log (n + 2))
          ≤ (n + 1 : ℝ) * ((C / (n + 1 : ℝ) ^ p) * ((2 ^ ε / ε) * (n + 1 : ℝ) ^ ε)) :=
            mul_le_mul_of_nonneg_left (h_abs.trans hprod) hn1.le
        _ = (C * (2 ^ ε / ε)) * ((n + 1 : ℝ) * (n + 1 : ℝ) ^ ε * ((n + 1 : ℝ) ^ p)⁻¹) := by
            rw [div_eq_mul_inv (a := C)]
            ring
        _ = (C * (2 ^ ε / ε)) * ((n + 1 : ℝ) ^ ε)⁻¹ := by rw [hpow_eq]
    have hfirst := mul_log_sub_log_succ_le n
    linarith
  rcases eventually_atTop.mp hev_kummer with ⟨N, hN⟩
  exact not_summable_of_kummer_nonpos ha hd hd_div hN

/-- Gauss's hypergeometric ratio test: if `a : ℕ → ℝ` is strictly positive and there exist
`μ : ℝ`, `C ≥ 0`, and `p > 1` such that eventually
`|a n / a (n + 1) - (1 + μ / (n + 1 : ℝ))| ≤ C / (n + 1 : ℝ) ^ p`, then `a` is summable if and
only if `1 < μ`. -/
theorem summable_iff_one_lt_of_gauss_ratio {a : ℕ → ℝ} {μ C p : ℝ}
    (ha : ∀ n, 0 < a n) (hC : 0 ≤ C) (hp : 1 < p)
    (h : ∀ᶠ n in atTop, |a n / a (n + 1) - (1 + μ / (n + 1 : ℝ))| ≤ C / (n + 1 : ℝ) ^ p) :
    Summable a ↔ 1 < μ := by
  have ht : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * (a n / a (n + 1) - 1)) atTop (𝓝 μ) :=
    tendsto_raabe_of_gauss_ratio hp h
  rcases lt_trichotomy μ 1 with hlt | rfl | hgt
  · exact iff_of_false (not_summable_of_tendsto_raabe_lt_one ha hlt ht) (by linarith)
  · exact iff_of_false (not_summable_of_gauss_ratio_one ha hC hp h) (lt_irrefl 1)
  · exact iff_of_true (summable_of_tendsto_raabe ha hgt ht) hgt

end GaussTest

/-! ### Rising-factorial boundary series and the critical Catalan sum -/

section RisingFactorialAndCatalan

/-- The rising-factorial ratio product
`risingFactorialRatio α β n = ∏ k ∈ Finset.range n, ((k + α) / (k + β))`. -/
noncomputable def risingFactorialRatio (α β : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ range n, ((k + α) / (k + β))

/-- Function-level unfolding equation for `Real.risingFactorialRatio`. -/
theorem risingFactorialRatio_def (α β : ℝ) :
    risingFactorialRatio α β = fun n ↦ ∏ k ∈ range n, ((k + α) / (k + β)) := by rfl

/-- At `n = 0`, the empty rising-factorial ratio product equals `1`. -/
@[simp, grind =]
theorem risingFactorialRatio_zero (α β : ℝ) : risingFactorialRatio α β 0 = 1 := by
  simp [risingFactorialRatio]

/-- Step recurrence for `Real.risingFactorialRatio` at `n + 1`. -/
theorem risingFactorialRatio_succ (α β : ℝ) (n : ℕ) :
    risingFactorialRatio α β (n + 1) = risingFactorialRatio α β n * ((n + α) / (n + β)) :=
  prod_range_succ _ n

/-- For strictly positive parameters `0 < α` and `0 < β`, every term `risingFactorialRatio α β n`
is strictly positive. -/
theorem risingFactorialRatio_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    0 < risingFactorialRatio α β n :=
  prod_pos fun k _ ↦ div_pos (by positivity) (by positivity)

/-- Consecutive term ratio `risingFactorialRatio α β n / risingFactorialRatio α β (n + 1)` for
`0 < α` and `0 < β`. -/
theorem risingFactorialRatio_div_succ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    risingFactorialRatio α β n / risingFactorialRatio α β (n + 1) = (n + β) / (n + α) := by
  rw [risingFactorialRatio_succ]
  have hp : risingFactorialRatio α β n ≠ 0 := (risingFactorialRatio_pos hα hβ n).ne'
  have hnα : (n : ℝ) + α ≠ 0 := by positivity
  have hnβ : (n : ℝ) + β ≠ 0 := by positivity
  field_simp

/-- For `0 < α` and `0 < β`, the rising-factorial ratio series `∑' n, risingFactorialRatio α β n`
is summable if and only if `1 < β - α`. -/
theorem summable_risingFactorialRatio_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Summable (risingFactorialRatio α β) ↔ 1 < β - α := by
  refine summable_iff_one_lt_of_gauss_ratio (C := 2 * |(β - α) * (1 - α)|) (p := 2)
    (risingFactorialRatio_pos hα hβ) (by positivity) one_lt_two ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [risingFactorialRatio_div_succ hα hβ n]
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hnα : (0 : ℝ) < n + α := by positivity
  have hid :
      (n + β) / (n + α) - (1 + (β - α) / (n + 1 : ℝ)) =
        ((β - α) * (1 - α)) / (((n : ℝ) + α) * (n + 1 : ℝ)) := by
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos (mul_pos hnα hn1), Real.rpow_ofNat]
  rw [div_le_div_iff₀ (mul_pos hnα hn1) (by positivity)]
  have h2 : (n + 1 : ℝ) ≤ 2 * ((n : ℝ) + α) := by linarith
  have hden : (n + 1 : ℝ) ^ 2 ≤ 2 * (((n : ℝ) + α) * (n + 1 : ℝ)) := by nlinarith
  calc
    |(β - α) * (1 - α)| * (n + 1 : ℝ) ^ 2
      ≤ |(β - α) * (1 - α)| * (2 * (((n : ℝ) + α) * (n + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hden (abs_nonneg _)
    _ = 2 * |(β - α) * (1 - α)| * (((n : ℝ) + α) * (n + 1 : ℝ)) := by ring

/-- The normalized Catalan numbers `(catalan n : ℝ) / 4 ^ n` coincide with the rising-factorial
ratio `risingFactorialRatio (1 / 2) 2 n` for every `n : ℕ`. -/
theorem catalan_div_four_pow_eq_risingFactorialRatio (n : ℕ) :
    (catalan n : ℝ) / 4 ^ n = risingFactorialRatio (1 / 2) 2 n := by
  induction n with
  | zero => simp [catalan_zero]
  | succ n ih =>
    rw [risingFactorialRatio_succ, ← ih, pow_succ]
    have hrec :
        ((n : ℝ) + 2) * (catalan (n + 1) : ℝ) = 2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by
      exact_mod_cast Nat.add_two_mul_catalan_succ n
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    nlinarith

/-- At the critical radius `1 / 4`, the Catalan series `∑' n, (catalan n : ℝ) / 4 ^ n` is
summable. -/
theorem summable_catalan_div_four_pow :
    Summable (fun n : ℕ ↦ (catalan n : ℝ) / 4 ^ n) := by
  simp_rw [catalan_div_four_pow_eq_risingFactorialRatio]
  exact (summable_risingFactorialRatio_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- At the critical radius `1 / 4`, the Catalan series sums to `2`:
`(∑' n : ℕ, (catalan n : ℝ) / 4 ^ n) = 2`. -/
theorem tsum_catalan_div_four_pow :
    (∑' n : ℕ, (catalan n : ℝ) / 4 ^ n) = 2 := by
  let f : ℕ → ℝ := fun n ↦ (catalan n : ℝ) / 4 ^ n
  let S : ℝ := ∑' n : ℕ, f n
  have habel : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, f n * x ^ n) (𝓝[<] 1) (𝓝 S) :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt
      summable_catalan_div_four_pow.hasSum.tendsto_sum_nat
  have hterm (x : ℝ) (n : ℕ) : f n * x ^ n = (catalan n : ℝ) * (x / 4) ^ n := by
    simp only [f, div_pow]
    ring
  simp_rw [hterm] at habel
  let g : ℝ → ℝ := fun x ↦ ∑' n : ℕ, (catalan n : ℝ) * (x / 4) ^ n
  have hev : (fun x : ℝ ↦ g x ^ 2 * (x / 4) + 1) =ᶠ[𝓝[<] 1] g := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    apply TauCeti.tsum_catalan_mul_pow_sq_mul_add_one
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [hx.1])]
    linarith [hx.2]
  have hquad_tendsto :
      Tendsto (fun x : ℝ ↦ g x ^ 2 * (x / 4) + 1) (𝓝[<] 1) (𝓝 (S ^ 2 * (1 / 4) + 1)) := by
    have hx : Tendsto (fun x : ℝ ↦ x / 4) (𝓝[<] 1) (𝓝 (1 / 4)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const 4
    exact ((habel.pow 2).mul hx).add tendsto_const_nhds
  have hquad : S ^ 2 * (1 / 4) + 1 = S :=
    tendsto_nhds_unique hquad_tendsto (habel.congr' hev.symm)
  change S = 2
  nlinarith [sq_nonneg (S - 2)]

/-- `HasSum` formulation of the critical Catalan series identity
`∑' n : ℕ, (catalan n : ℝ) / 4 ^ n = 2`. -/
theorem hasSum_catalan_div_four_pow :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) / 4 ^ n) 2 :=
  tsum_catalan_div_four_pow ▸ summable_catalan_div_four_pow.hasSum

end RisingFactorialAndCatalan

end Real
