module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation

/-!
# Partial-Sum Duality, Optimal Gap Envelopes, and Sharpness for Turán's Second Theorem

This module develops the coefficient-duality, summation-by-parts, exponential-envelope, and
sharpness foundations underlying Turán's Second Main Theorem on localized lower bounds for
generalized complex power sums `∑ j : Fin n, b j * (z j) ^ ν` with `ν ∈ [m + 1, m + n]`.

Unlike Turán's First Main Theorem, where every node modulus satisfies `‖z j‖ ≥ 1` and the lower
bound scales with the total sum `‖∑ j, b j‖`, normalizing a power sum by its largest node
`‖z 0‖ ≥ ‖z 1‖ ≥ ⋯ ≥ ‖z (n - 1)‖` forces small nodes into the unit disk where they can either
coalesce toward `z 0` or collapse toward `0`. Consequently, no positive constant depending only
on `(m, n)` can bound `max_{m + 1 ≤ ν ≤ m + n} ‖∑ j, b j * (z j) ^ ν‖` from below in terms of
`‖b 0‖` alone. Instead, pairing a polynomial cutoff filter supported in `[m + 1, m + n]` that
evaluates to `1` on the first `k` nodes and `0` on the remaining `n - k` nodes extracts the
initial prefix partial sum `initialPartialSum b k = ∑_{j < k} b j`, leading to the invariant
`minInitialPartialSum hn b = min_{1 ≤ k ≤ n} ‖initialPartialSum b k‖`.

## Main declarations

* `TuranSecond.initialPartialSum`, `TuranSecond.minInitialPartialSum`,
  `TuranSecond.maxInitialPartialSum`: initial prefix partial sums `∑_{j < k} b j` of `b : Fin n → ℂ`
  and their minimum and maximum moduli over `1 ≤ k ≤ n`.
* `TuranSecond.initialPartialSum_zero`, `TuranSecond.initialPartialSum_one`,
  `TuranSecond.initialPartialSum_of_ge`, `TuranSecond.initialPartialSum_self`,
  `TuranSecond.initialPartialSum_succ`, `TuranSecond.sub_initialPartialSum_succ`,
  `TuranSecond.initialPartialSum_add`, `TuranSecond.initialPartialSum_neg`,
  `TuranSecond.initialPartialSum_sub`, `TuranSecond.initialPartialSum_smul`,
  `TuranSecond.norm_initialPartialSum_le_sum_norm`, `TuranSecond.initialPartialSum_const`,
  `TuranSecond.initialPartialSum_const_one`: algebraic and recursive partial-sum identities.
* `TuranSecond.minInitialPartialSum_nonneg`, `TuranSecond.minInitialPartialSum_le`,
  `TuranSecond.le_minInitialPartialSum_iff`, `TuranSecond.exists_mem_Icc_eq_minInitialPartialSum`,
  `TuranSecond.minInitialPartialSum_le_norm_leading`,
  `TuranSecond.minInitialPartialSum_le_norm_sum`,
  `TuranSecond.minInitialPartialSum_pos_iff`, `TuranSecond.le_maxInitialPartialSum`,
  `TuranSecond.maxInitialPartialSum_le_iff`, `TuranSecond.exists_mem_Icc_eq_maxInitialPartialSum`,
  `TuranSecond.minInitialPartialSum_le_maxInitialPartialSum`,
  `TuranSecond.maxInitialPartialSum_nonneg`, `TuranSecond.minInitialPartialSum_smul`,
  `TuranSecond.maxInitialPartialSum_smul`, `TuranSecond.maxInitialPartialSum_add_le`,
  `TuranSecond.abs_minInitialPartialSum_sub_le`, `TuranSecond.minInitialPartialSum_const_one`,
  `TuranSecond.maxInitialPartialSum_const_one`,
  `TuranSecond.minInitialPartialSum_ofReal_of_nonneg`: extremal, scaling, stability, and
  positive-cone properties.
* `TuranSecond.sum_mul_eq_abel_initialPartialSum_succ`,
  `TuranSecond.sum_mul_eq_abel_initialPartialSum`, `TuranSecond.sum_sub_succ_add_last_eq_first`,
  `TuranSecond.norm_sum_mul_ofReal_le_mul_maxInitialPartialSum`,
  `TuranSecond.mul_minInitialPartialSum_le_norm_sum_mul_of_re_ge`,
  `TuranSecond.mul_minInitialPartialSum_le_norm_sum_mul_of_nonneg_partialSum`,
  `TuranSecond.mul_minInitialPartialSum_le_maxInitialPartialSum_mul`: Abel summation by parts,
  antitone-weight upper bounds, phase-aligned lower bounds, and monotone-weight transfer.
* `TuranSecond.sum_coeff_mul_powerSum_eq_sum_mul_eval`,
  `TuranSecond.sum_support_coeff_mul_powerSum_eq_sum_mul_eval`, `TuranSecond.cutoff_filter_pairing`,
  `TuranSecond.norm_initialPartialSum_le_coeff_l1_mul_bound`,
  `TuranSecond.minInitialPartialSum_le_coeff_l1_mul_bound`,
  `TuranSecond.exists_mem_Icc_powerSum_ge_of_cutoff_filter`: polynomial--power-sum duality and
  $\ell^1$--$\ell^\infty$ cutoff filter pairing bounds.
* `TuranSecond.turanOptimalGap`, `TuranSecond.turanSecondSharpConst`,
  `TuranSecond.turanSecondConst`, `TuranSecond.turanOptimalGap_zero_right`,
  `TuranSecond.turanOptimalGap_zero_left`, `TuranSecond.turanSecondSharpConst_zero_right`,
  `TuranSecond.turanSecondConst_zero_right`,
  `TuranSecond.turanSecondSharpConst_eq_two_mul_gap_div_pow`, `TuranSecond.turanOptimalGap_pos`,
  `TuranSecond.turanOptimalGap_le_half`, `TuranSecond.turanOptimalGap_lt_one`,
  `TuranSecond.one_sub_turanOptimalGap_eq`, `TuranSecond.one_sub_turanOptimalGap_pos`,
  `TuranSecond.inv_rho_pow_le_exp_pow`, `TuranSecond.inv_turanSecondSharpConst_eq`,
  `TuranSecond.envelope_prod_le_inv_sharpConst`, `TuranSecond.turanSecondConst_pos`,
  `TuranSecond.turanSecondSharpConst_pos`, `TuranSecond.turanSecondConst_le_sharpConst`,
  `TuranSecond.turanSecondConst_zero_left_eq_sharpConst`,
  `TuranSecond.turanSecondConst_lt_sharpConst_of_pos`,
  `TuranSecond.turanSecondSharpConst_div_turanSecondConst`,
  `TuranSecond.turanSecondSharpConst_lt_two_pow_mul_const`,
  `TuranSecond.turanSecondSharpConst_antitone_left`,
  `TuranSecond.exists_mem_Icc_sharpConst_le_of_cutoff_envelope`: optimal separation gap and sharp
  `8 * e` / `16 * e` envelopes.
* `TuranSecond.minInitialPartialSum_fin2_one_neg_one`, `TuranSecond.norm_coalescing_powerSum_le`,
  `TuranSecond.leading_coeff_alone_fails_counterexample`,
  `TuranSecond.not_exists_pos_const_leading_coeff_lower_bound`,
  `TuranSecond.second_beats_first_at_zero_node`,
  `TuranSecond.second_beats_first_small_node_family`: coalescing-node and small-node sharpness.

## References

* P. Turán, *On a New Method of Analysis and Its Applications*, Pure and Applied Mathematics,
  Wiley-Interscience, New York, 1984, Chapter 8.
* H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*, CBMS Regional Conference Series in Mathematics, vol. 84, American Mathematical
  Society, Providence, RI, 1994, Chapter 5.
-/

public section

namespace TuranSecond

/-! ### Initial prefix partial sums on `Fin n` -/

/-- The `k`-th initial prefix partial sum `∑_{j < k} b j` of a finite complex sequence
`b : Fin n → ℂ` (`\ref{def:turan-second-initial-partial-sum}`). -/
@[expose]
noncomputable def initialPartialSum {n : ℕ} (b : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k), b j

/-- The `0`-th initial prefix partial sum vanishes identically
(`\ref{lem:turan-second-initial-partial-sum-basic}`). -/
@[simp]
theorem initialPartialSum_zero {n : ℕ} (b : Fin n → ℂ) : initialPartialSum b 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact False.elim (Nat.not_lt_zero (j : ℕ) hj)

/-- For `0 < n`, `initialPartialSum b 1 = b ⟨0, hn⟩`
(`\ref{lem:turan-second-initial-partial-sum-basic}`). -/
theorem initialPartialSum_one {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) :
    initialPartialSum b 1 = b ⟨0, hn⟩ := by
  unfold initialPartialSum
  have hfilter : Finset.univ.filter (fun j : Fin n => (j : ℕ) < 1) = {⟨0, hn⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => Fin.ext (Nat.lt_one_iff.mp hj), fun hj => hj ▸ Nat.zero_lt_one⟩
  rw [hfilter, Finset.sum_singleton]

/-- Whenever `n ≤ k`, `initialPartialSum b k` coincides with `∑ j : Fin n, b j`
(`\ref{lem:turan-second-initial-partial-sum-basic}`). -/
theorem initialPartialSum_of_ge {n : ℕ} (b : Fin n → ℂ) {k : ℕ} (hkn : n ≤ k) :
    initialPartialSum b k = ∑ j : Fin n, b j := by
  unfold initialPartialSum
  have hfilter : Finset.univ.filter (fun j : Fin n => (j : ℕ) < k) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_of_lt_of_le j.isLt hkn
  rw [hfilter]

/-- At `k = n`, `initialPartialSum b n = ∑ j : Fin n, b j`
(`\ref{lem:turan-second-initial-partial-sum-basic}`). -/
theorem initialPartialSum_self {n : ℕ} (b : Fin n → ℂ) :
    initialPartialSum b n = ∑ j : Fin n, b j :=
  initialPartialSum_of_ge b (le_refl n)

/-- Stepping from `k` to `k + 1` when `k < n` adjoins `b ⟨k, hk⟩`
(`\ref{lem:turan-second-initial-partial-sum-basic}`). -/
theorem initialPartialSum_succ {n : ℕ} (b : Fin n → ℂ) {k : ℕ} (hk : k < n) :
    initialPartialSum b (k + 1) = initialPartialSum b k + b ⟨k, hk⟩ := by
  unfold initialPartialSum
  have hfilter : Finset.univ.filter (fun j : Fin n => (j : ℕ) < k + 1) =
      insert (⟨k, hk⟩ : Fin n) (Finset.univ.filter (fun j : Fin n => (j : ℕ) < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨fun hj => ?_, ?_⟩
    · exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim Or.inr (fun heq => Or.inl (Fin.ext heq))
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self k
      · exact Nat.lt_succ_of_lt hlt
  have hnotmem : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k) := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

/-- Recovering an individual entry `b ⟨k, hk⟩` as the forward difference of consecutive initial
partial sums (`\ref{lem:turan-second-initial-partial-sum-basic}`). -/
theorem sub_initialPartialSum_succ {n : ℕ} (b : Fin n → ℂ) {k : ℕ} (hk : k < n) :
    initialPartialSum b (k + 1) - initialPartialSum b k = b ⟨k, hk⟩ := by
  rw [initialPartialSum_succ b hk, add_sub_cancel_left]

/-- Pointwise addition commutes with `initialPartialSum`
(`\ref{lem:turan-second-initial-partial-sum-linearity}`). -/
theorem initialPartialSum_add {n : ℕ} (b₁ b₂ : Fin n → ℂ) (k : ℕ) :
    initialPartialSum (b₁ + b₂) k = initialPartialSum b₁ k + initialPartialSum b₂ k :=
  Finset.sum_add_distrib

/-- Pointwise negation commutes with `initialPartialSum`
(`\ref{lem:turan-second-initial-partial-sum-linearity}`). -/
theorem initialPartialSum_neg {n : ℕ} (b : Fin n → ℂ) (k : ℕ) :
    initialPartialSum (-b) k = -initialPartialSum b k :=
  Finset.sum_neg_distrib b

/-- Pointwise subtraction commutes with `initialPartialSum`
(`\ref{lem:turan-second-initial-partial-sum-linearity}`). -/
theorem initialPartialSum_sub {n : ℕ} (b₁ b₂ : Fin n → ℂ) (k : ℕ) :
    initialPartialSum (b₁ - b₂) k = initialPartialSum b₁ k - initialPartialSum b₂ k :=
  Finset.sum_sub_distrib b₁ b₂

/-- Scalar multiplication commutes with `initialPartialSum`
(`\ref{lem:turan-second-initial-partial-sum-linearity}`). -/
theorem initialPartialSum_smul {n : ℕ} (c : ℂ) (b : Fin n → ℂ) (k : ℕ) :
    initialPartialSum (c • b) k = c * initialPartialSum b k :=
  (Finset.mul_sum _ _ _).symm

/-- Triangle inequality for the `k`-th initial prefix partial sum
(`\ref{lem:turan-second-initial-partial-sum-linearity}`). -/
theorem norm_initialPartialSum_le_sum_norm {n : ℕ} (b : Fin n → ℂ) (k : ℕ) :
    ‖initialPartialSum b k‖ ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k), ‖b j‖ :=
  norm_sum_le _ _

/-- Constant sequence `fun _ => c` for `k ≤ n`
(`\ref{lem:turan-second-initial-partial-sum-const}`). -/
theorem initialPartialSum_const {n : ℕ} (c : ℂ) {k : ℕ} (hkn : k ≤ n) :
    initialPartialSum (fun _ : Fin n => c) k = (k : ℂ) * c := by
  induction k with
  | zero => simp
  | succ m ihm =>
    have hm_lt : m < n := Nat.lt_of_succ_le hkn
    rw [initialPartialSum_succ (fun _ : Fin n => c) hm_lt, ihm hm_lt.le]
    push_cast
    ring

/-- Unit constant sequence `fun _ => 1` (`\ref{lem:turan-second-initial-partial-sum-const}`). -/
theorem initialPartialSum_const_one {n : ℕ} {k : ℕ} (hkn : k ≤ n) :
    initialPartialSum (fun _ : Fin n => (1 : ℂ)) k = (k : ℂ) := by
  rw [initialPartialSum_const (1 : ℂ) hkn, mul_one]

/-! ### Extremal prefix partial sums (`minInitialPartialSum` and `maxInitialPartialSum`) -/

/-- Minimum modulus among `initialPartialSum b k` for `1 ≤ k ≤ n`
(`\ref{def:turan-second-extremal-partial-sums}`). -/
@[expose]
noncomputable def minInitialPartialSum {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) : ℝ :=
  (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun k => ‖initialPartialSum b k‖)

/-- Maximum modulus among `initialPartialSum b k` for `1 ≤ k ≤ n`
(`\ref{def:turan-second-extremal-partial-sums}`). -/
@[expose]
noncomputable def maxInitialPartialSum {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) : ℝ :=
  (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun k => ‖initialPartialSum b k‖)

/-- Nonnegativity of `minInitialPartialSum`
(`\ref{prop:turan-second-min-partial-sum-properties}`). -/
theorem minInitialPartialSum_nonneg {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) :
    0 ≤ minInitialPartialSum hn b :=
  Finset.le_inf' _ _ fun k _ => norm_nonneg (initialPartialSum b k)

/-- Pointwise lower bound from `minInitialPartialSum`
(`\ref{prop:turan-second-min-partial-sum-properties}`). -/
theorem minInitialPartialSum_le {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    minInitialPartialSum hn b ≤ ‖initialPartialSum b k‖ :=
  Finset.inf'_le (fun r => ‖initialPartialSum b r‖) (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

/-- Universal lower-bound characterization of `minInitialPartialSum`
(`\ref{prop:turan-second-min-partial-sum-properties}`). -/
theorem le_minInitialPartialSum_iff {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) {c : ℝ} :
    c ≤ minInitialPartialSum hn b ↔ ∀ k ∈ Finset.Icc 1 n, c ≤ ‖initialPartialSum b k‖ := by
  unfold minInitialPartialSum
  rw [Finset.le_inf'_iff]

/-- Attainment of `minInitialPartialSum` on `Finset.Icc 1 n`
(`\ref{prop:turan-second-min-partial-sum-properties}`). -/
theorem exists_mem_Icc_eq_minInitialPartialSum {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) :
    ∃ k ∈ Finset.Icc 1 n, ‖initialPartialSum b k‖ = minInitialPartialSum hn b := by
  obtain ⟨k, hk, heq⟩ :=
    Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hn) (fun r => ‖initialPartialSum b r‖)
  exact ⟨k, hk, heq.symm⟩

/-- Bound `minInitialPartialSum hn b ≤ ‖b ⟨0, hn⟩‖` at `k = 1`
(`\ref{prop:turan-second-min-partial-sum-properties}`). -/
theorem minInitialPartialSum_le_norm_leading {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) :
    minInitialPartialSum hn b ≤ ‖b ⟨0, hn⟩‖ := by
  simpa only [initialPartialSum_one hn b] using minInitialPartialSum_le hn b (le_refl 1) hn

/-- Bound `minInitialPartialSum hn b ≤ ‖∑ j : Fin n, b j‖` at `k = n`
(`\ref{prop:turan-second-min-partial-sum-properties}`). -/
theorem minInitialPartialSum_le_norm_sum {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) :
    minInitialPartialSum hn b ≤ ‖∑ j : Fin n, b j‖ := by
  simpa only [initialPartialSum_self b] using minInitialPartialSum_le hn b hn (le_refl n)

/-- Positivity characterization of `minInitialPartialSum`
(`\ref{prop:turan-second-min-partial-sum-properties}`). -/
theorem minInitialPartialSum_pos_iff {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) :
    0 < minInitialPartialSum hn b ↔ ∀ k ∈ Finset.Icc 1 n, initialPartialSum b k ≠ 0 := by
  constructor
  · intro hpos k hk hzero
    rw [Finset.mem_Icc] at hk
    have hle := minInitialPartialSum_le hn b hk.1 hk.2
    rw [hzero, norm_zero] at hle
    linarith
  · intro hne
    obtain ⟨k, hk, heq⟩ := exists_mem_Icc_eq_minInitialPartialSum hn b
    exact heq ▸ norm_pos_iff.mpr (hne k hk)

/-- Pointwise upper bound from `maxInitialPartialSum`
(`\ref{prop:turan-second-max-partial-sum-properties}`). -/
theorem le_maxInitialPartialSum {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ‖initialPartialSum b k‖ ≤ maxInitialPartialSum hn b :=
  Finset.le_sup' (fun r => ‖initialPartialSum b r‖) (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

/-- Universal upper-bound characterization of `maxInitialPartialSum`
(`\ref{prop:turan-second-max-partial-sum-properties}`). -/
theorem maxInitialPartialSum_le_iff {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) {c : ℝ} :
    maxInitialPartialSum hn b ≤ c ↔ ∀ k ∈ Finset.Icc 1 n, ‖initialPartialSum b k‖ ≤ c := by
  unfold maxInitialPartialSum
  rw [Finset.sup'_le_iff]

/-- Attainment of `maxInitialPartialSum` at some prefix length `k ∈ Finset.Icc 1 n`
(`\ref{prop:turan-second-max-partial-sum-properties}`). -/
theorem exists_mem_Icc_eq_maxInitialPartialSum {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) :
    ∃ k ∈ Finset.Icc 1 n, ‖initialPartialSum b k‖ = maxInitialPartialSum hn b := by
  obtain ⟨k, hk, heq⟩ :=
    Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hn) (fun r => ‖initialPartialSum b r‖)
  exact ⟨k, hk, heq.symm⟩

/-- `minInitialPartialSum` never exceeds `maxInitialPartialSum`
(`\ref{prop:turan-second-max-partial-sum-properties}`). -/
theorem minInitialPartialSum_le_maxInitialPartialSum {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) :
    minInitialPartialSum hn b ≤ maxInitialPartialSum hn b :=
  le_trans (minInitialPartialSum_le hn b (le_refl 1) hn)
    (le_maxInitialPartialSum hn b (le_refl 1) hn)

/-- `maxInitialPartialSum` is always nonnegative
(`\ref{prop:turan-second-max-partial-sum-properties}`). -/
theorem maxInitialPartialSum_nonneg {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) :
    0 ≤ maxInitialPartialSum hn b :=
  le_trans (minInitialPartialSum_nonneg hn b)
    (minInitialPartialSum_le_maxInitialPartialSum hn b)

/-- Homogeneous scaling of `minInitialPartialSum` under complex scalar multiplication
(`\ref{prop:turan-second-min-partial-sum-scaling}`). -/
theorem minInitialPartialSum_smul {n : ℕ} (hn : 0 < n) (c : ℂ) (b : Fin n → ℂ) :
    minInitialPartialSum hn (c • b) = ‖c‖ * minInitialPartialSum hn b := by
  apply le_antisymm
  · obtain ⟨k, hk, heq⟩ := exists_mem_Icc_eq_minInitialPartialSum hn b
    rw [Finset.mem_Icc] at hk
    calc minInitialPartialSum hn (c • b)
        ≤ ‖initialPartialSum (c • b) k‖ := minInitialPartialSum_le hn (c • b) hk.1 hk.2
      _ = ‖c * initialPartialSum b k‖ := by rw [initialPartialSum_smul]
      _ = ‖c‖ * ‖initialPartialSum b k‖ := norm_mul c _
      _ = ‖c‖ * minInitialPartialSum hn b := by rw [heq]
  · rw [le_minInitialPartialSum_iff]
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [initialPartialSum_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left (minInitialPartialSum_le hn b hk.1 hk.2) (norm_nonneg c)

/-- Homogeneous scaling of `maxInitialPartialSum` under complex scalar multiplication
(`\ref{prop:turan-second-min-partial-sum-scaling}`). -/
theorem maxInitialPartialSum_smul {n : ℕ} (hn : 0 < n) (c : ℂ) (b : Fin n → ℂ) :
    maxInitialPartialSum hn (c • b) = ‖c‖ * maxInitialPartialSum hn b := by
  apply le_antisymm
  · rw [maxInitialPartialSum_le_iff]
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [initialPartialSum_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_maxInitialPartialSum hn b hk.1 hk.2) (norm_nonneg c)
  · obtain ⟨k, hk, heq⟩ := exists_mem_Icc_eq_maxInitialPartialSum hn b
    rw [Finset.mem_Icc] at hk
    calc ‖c‖ * maxInitialPartialSum hn b
        = ‖c‖ * ‖initialPartialSum b k‖ := by rw [heq]
      _ = ‖c * initialPartialSum b k‖ := (norm_mul c _).symm
      _ = ‖initialPartialSum (c • b) k‖ := by rw [initialPartialSum_smul]
      _ ≤ maxInitialPartialSum hn (c • b) := le_maxInitialPartialSum hn (c • b) hk.1 hk.2

/-- Subadditivity of `maxInitialPartialSum`
(`\ref{prop:turan-second-min-partial-sum-scaling}`). -/
theorem maxInitialPartialSum_add_le {n : ℕ} (hn : 0 < n) (b₁ b₂ : Fin n → ℂ) :
    maxInitialPartialSum hn (b₁ + b₂) ≤
      maxInitialPartialSum hn b₁ + maxInitialPartialSum hn b₂ := by
  rw [maxInitialPartialSum_le_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  calc ‖initialPartialSum (b₁ + b₂) k‖
      = ‖initialPartialSum b₁ k + initialPartialSum b₂ k‖ := by rw [initialPartialSum_add]
    _ ≤ ‖initialPartialSum b₁ k‖ + ‖initialPartialSum b₂ k‖ := norm_add_le _ _
    _ ≤ maxInitialPartialSum hn b₁ + maxInitialPartialSum hn b₂ :=
      add_le_add (le_maxInitialPartialSum hn b₁ hk.1 hk.2)
        (le_maxInitialPartialSum hn b₂ hk.1 hk.2)

/-- Lipschitz stability of `minInitialPartialSum` with respect to `maxInitialPartialSum`
(`\ref{prop:turan-second-min-partial-sum-scaling}`). -/
theorem abs_minInitialPartialSum_sub_le {n : ℕ} (hn : 0 < n) (b₁ b₂ : Fin n → ℂ) :
    |minInitialPartialSum hn b₁ - minInitialPartialSum hn b₂| ≤
      maxInitialPartialSum hn (b₁ - b₂) := by
  have hstep : ∀ a c : Fin n → ℂ,
      minInitialPartialSum hn a - minInitialPartialSum hn c ≤
        maxInitialPartialSum hn (a - c) := by
    intro a c
    obtain ⟨k, hk, heq⟩ := exists_mem_Icc_eq_minInitialPartialSum hn c
    rw [Finset.mem_Icc] at hk
    have htri : ‖initialPartialSum a k‖ ≤
        ‖initialPartialSum (a - c) k‖ + ‖initialPartialSum c k‖ := by
      have hdecomp : initialPartialSum a k =
          initialPartialSum (a - c) k + initialPartialSum c k := by
        rw [initialPartialSum_sub, sub_add_cancel]
      rw [hdecomp]
      exact norm_add_le _ _
    have hmina := minInitialPartialSum_le hn a hk.1 hk.2
    have hmax := le_maxInitialPartialSum hn (a - c) hk.1 hk.2
    linarith
  rw [abs_sub_le_iff]
  refine ⟨hstep b₁ b₂, ?_⟩
  have hsymm : maxInitialPartialSum hn (b₂ - b₁) = maxInitialPartialSum hn (b₁ - b₂) := by
    have hneg : b₂ - b₁ = (-1 : ℂ) • (b₁ - b₂) := by
      ext j
      simp
    rw [hneg, maxInitialPartialSum_smul, norm_neg, norm_one, one_mul]
  linarith [hstep b₂ b₁, hsymm]

/-- For the constant-one vector `fun _ => 1`, `minInitialPartialSum` equals `1`
(`\ref{prop:turan-second-const-one-partial-sums}`). -/
theorem minInitialPartialSum_const_one {n : ℕ} (hn : 0 < n) :
    minInitialPartialSum hn (fun _ : Fin n => (1 : ℂ)) = 1 := by
  apply le_antisymm
  · simpa using minInitialPartialSum_le_norm_leading hn (fun _ : Fin n => (1 : ℂ))
  · rw [le_minInitialPartialSum_iff]
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [initialPartialSum_const_one hk.2, Complex.norm_natCast]
    exact_mod_cast hk.1

/-- For the constant-one vector `fun _ => 1`, `maxInitialPartialSum` equals `n`
(`\ref{prop:turan-second-const-one-partial-sums}`). -/
theorem maxInitialPartialSum_const_one {n : ℕ} (hn : 0 < n) :
    maxInitialPartialSum hn (fun _ : Fin n => (1 : ℂ)) = (n : ℝ) := by
  apply le_antisymm
  · rw [maxInitialPartialSum_le_iff]
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [initialPartialSum_const_one hk.2, Complex.norm_natCast]
    exact_mod_cast hk.2
  · have hle := le_maxInitialPartialSum hn (fun _ : Fin n => (1 : ℂ)) hn (le_refl n)
    rwa [initialPartialSum_const_one (le_refl n), Complex.norm_natCast] at hle

/-- When `c : Fin n → ℝ` consists of nonnegative real weights, the prefix partial sums grow
monotonically and `minInitialPartialSum` equals the leading weight `c ⟨0, hn⟩`
(`\ref{prop:turan-second-const-one-partial-sums}`). -/
theorem minInitialPartialSum_ofReal_of_nonneg {n : ℕ} (hn : 0 < n)
    (c : Fin n → ℝ) (hc : ∀ j : Fin n, 0 ≤ c j) :
    minInitialPartialSum hn (fun j => (c j : ℂ)) = c ⟨0, hn⟩ := by
  apply le_antisymm
  · have hle := minInitialPartialSum_le_norm_leading hn (fun j => (c j : ℂ))
    rwa [Complex.norm_real, Real.norm_of_nonneg (hc ⟨0, hn⟩)] at hle
  · rw [le_minInitialPartialSum_iff]
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h0_mem :
        (⟨0, hn⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk.1
    have hre_ge : c ⟨0, hn⟩ ≤ (initialPartialSum (fun j => (c j : ℂ)) k).re := by
      unfold initialPartialSum
      rw [Complex.re_sum]
      simp only [Complex.ofReal_re]
      exact Finset.single_le_sum (fun j _ => hc j) h0_mem
    exact hre_ge.trans (Complex.re_le_norm _)

/-! ### Abel summation by parts and monotone-weight inequalities -/

/-- Restricting `b : Fin (m + 1) → ℂ` along `Fin.castSucc` preserves initial partial sums up
to length `m`. -/
private lemma initialPartialSum_comp_castSucc {m : ℕ} (b : Fin (m + 1) → ℂ)
    {k : ℕ} (hk : k ≤ m) :
    initialPartialSum (fun j : Fin m => b j.castSucc) k = initialPartialSum b k := by
  unfold initialPartialSum
  refine Finset.sum_bij (fun (j : Fin m) _ => j.castSucc) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ heq
    exact Fin.castSucc_inj.mp heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨(j : ℕ), lt_of_lt_of_le hj hk⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj

/-- **Abel summation by parts on `Fin (m + 1)`** expressing `∑ j, b j * w j` in terms of
initial prefix partial sums and consecutive differences `w j.castSucc - w j.succ`
(`\ref{thm:turan-second-abel-summation}`). -/
theorem sum_mul_eq_abel_initialPartialSum_succ {m : ℕ} (b w : Fin (m + 1) → ℂ) :
    ∑ j : Fin (m + 1), b j * w j =
      (∑ j : Fin m, initialPartialSum b ((j : ℕ) + 1) * (w j.castSucc - w j.succ)) +
        initialPartialSum b (m + 1) * w (Fin.last m) := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rw [initialPartialSum_one Nat.one_pos b]
    rfl
  | succ r ihr =>
    rw [Fin.sum_univ_castSucc, ihr (fun j => b j.castSucc) (fun j => w j.castSucc)]
    have hsum_eq :
        ∑ j : Fin r,
            initialPartialSum (fun i : Fin (r + 1) => b i.castSucc) ((j : ℕ) + 1) *
              (w j.castSucc.castSucc - w j.succ.castSucc) =
          ∑ j : Fin r,
            initialPartialSum b ((j : ℕ) + 1) *
              (w j.castSucc.castSucc - w j.succ.castSucc) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [initialPartialSum_comp_castSucc b (Nat.succ_le_succ (Nat.le_of_lt j.isLt))]
    rw [hsum_eq, initialPartialSum_comp_castSucc b (le_refl (r + 1))]
    have hstep := sub_initialPartialSum_succ b (Nat.lt_succ_self (r + 1))
    have hlast_fin : (⟨r + 1, Nat.lt_succ_self (r + 1)⟩ : Fin (r + 2)) = Fin.last (r + 1) :=
      Fin.ext rfl
    rw [hlast_fin] at hstep
    rw [← hstep, Fin.sum_univ_castSucc (n := r)]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.castSucc_succ, Fin.succ_last]
    ring

/-- **Abel summation by parts on `Fin n`** (`0 < n`), expressing `∑ j : Fin n, b j * w j` via
the initial prefix partial sums `initialPartialSum b ((j : ℕ) + 1)` paired against forward
weight differences plus `initialPartialSum b n * w ⟨n - 1, _⟩`
(`\ref{thm:turan-second-abel-summation}`). -/
theorem sum_mul_eq_abel_initialPartialSum {n : ℕ} (hn : 0 < n) (b w : Fin n → ℂ) :
    ∑ j : Fin n, b j * w j =
      (∑ j : Fin (n - 1),
        initialPartialSum b ((j : ℕ) + 1) *
          (w ⟨(j : ℕ), Nat.lt_of_lt_pred j.isLt⟩ -
            w ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩)) +
        initialPartialSum b n * w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact sum_mul_eq_abel_initialPartialSum_succ b w

private lemma sum_sub_castSucc_succ_add_last {m : ℕ} (w : Fin (m + 1) → ℝ) :
    (∑ j : Fin m, (w j.castSucc - w j.succ)) + w (Fin.last m) =
      w ⟨0, Nat.succ_pos m⟩ := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rfl
  | succ r ihr =>
    have hih := ihr (fun j => w j.castSucc)
    have h0 : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)).castSucc = ⟨0, Nat.succ_pos (r + 1)⟩ :=
      Fin.ext rfl
    rw [h0] at hih
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_succ, Fin.succ_last] at hih ⊢
    linarith

/-- Telescoping identity for consecutive real differences across `Fin n` (`0 < n`): the forward
differences `(w j - w (j + 1))` plus the terminal weight `w (n - 1)` sum to `w 0`
(`\ref{thm:turan-second-abel-summation}`). -/
theorem sum_sub_succ_add_last_eq_first {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) :
    (∑ j : Fin (n - 1),
        (w ⟨(j : ℕ), Nat.lt_of_lt_pred j.isLt⟩ -
          w ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩)) +
      w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      w ⟨0, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact sum_sub_castSucc_succ_add_last w

/-- **Abel's Lemma (antitone nonnegative weight upper bound)**: if `w : Fin n → ℝ` is antitone
and nonnegative, then `‖∑ j, b j * w j‖ ≤ w ⟨0, hn⟩ * maxInitialPartialSum hn b`
(`\ref{cor:turan-second-abel-bounds}`). -/
theorem norm_sum_mul_ofReal_le_mul_maxInitialPartialSum {n : ℕ} (hn : 0 < n)
    (b : Fin n → ℂ) (w : Fin n → ℝ) (hw_anti : Antitone w)
    (hw_nonneg : ∀ j : Fin n, 0 ≤ w j) :
    ‖∑ j : Fin n, b j * (w j : ℂ)‖ ≤ w ⟨0, hn⟩ * maxInitialPartialSum hn b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hdiff : ∀ j : Fin m, 0 ≤ w j.castSucc - w j.succ := fun j =>
    sub_nonneg.mpr (hw_anti (Fin.castSucc_le_succ j))
  have hlast : 0 ≤ w (Fin.last m) := hw_nonneg (Fin.last m)
  rw [sum_mul_eq_abel_initialPartialSum_succ b (fun j => (w j : ℂ))]
  calc
    ‖(∑ j : Fin m, initialPartialSum b ((j : ℕ) + 1) * ((w j.castSucc : ℂ) - (w j.succ : ℂ))) +
        initialPartialSum b (m + 1) * (w (Fin.last m) : ℂ)‖
      ≤ (∑ j : Fin m,
          ‖initialPartialSum b ((j : ℕ) + 1) * ((w j.castSucc : ℂ) - (w j.succ : ℂ))‖) +
          ‖initialPartialSum b (m + 1) * (w (Fin.last m) : ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
    _ = (∑ j : Fin m, ‖initialPartialSum b ((j : ℕ) + 1)‖ * (w j.castSucc - w j.succ)) +
          ‖initialPartialSum b (m + 1)‖ * w (Fin.last m) := by
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (hdiff j)]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlast]
    _ ≤ (∑ j : Fin m, maxInitialPartialSum hn b * (w j.castSucc - w j.succ)) +
          maxInitialPartialSum hn b * w (Fin.last m) := by
      refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
      · exact mul_le_mul_of_nonneg_right
          (le_maxInitialPartialSum hn b (Nat.le_add_left 1 _)
            (Nat.succ_le_succ (Nat.le_of_lt j.isLt))) (hdiff j)
      · exact mul_le_mul_of_nonneg_right (le_maxInitialPartialSum hn b hn (le_refl _)) hlast
    _ = w ⟨0, hn⟩ * maxInitialPartialSum hn b := by
      rw [← Finset.mul_sum, ← mul_add, sum_sub_castSucc_succ_add_last w, mul_comm]

/-- **Phase-aligned positive-decreasing-weight lower bound**: if `w : Fin n → ℝ` is antitone
and nonnegative, and `u : ℂ` (`‖u‖ ≤ 1`) aligns all nonempty initial partial sums into a
sector `θ * ‖initialPartialSum b k‖ ≤ (u * initialPartialSum b k).re` with `0 ≤ θ`, then
`θ * w ⟨0, hn⟩ * minInitialPartialSum hn b ≤ ‖∑ j, b j * (w j : ℂ)‖`
(`\ref{cor:turan-second-abel-bounds}`). -/
theorem mul_minInitialPartialSum_le_norm_sum_mul_of_re_ge {n : ℕ} (hn : 0 < n)
    (b : Fin n → ℂ) (w : Fin n → ℝ) (hw_anti : Antitone w)
    (hw_nonneg : ∀ j : Fin n, 0 ≤ w j)
    {u : ℂ} (hu : ‖u‖ ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (halign : ∀ k ∈ Finset.Icc 1 n,
      θ * ‖initialPartialSum b k‖ ≤ (u * initialPartialSum b k).re) :
    θ * w ⟨0, hn⟩ * minInitialPartialSum hn b ≤
      ‖∑ j : Fin n, b j * (w j : ℂ)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hdiff : ∀ j : Fin m, 0 ≤ w j.castSucc - w j.succ := fun j =>
    sub_nonneg.mpr (hw_anti (Fin.castSucc_le_succ j))
  have hlast : 0 ≤ w (Fin.last m) := hw_nonneg (Fin.last m)
  have htele := sum_sub_castSucc_succ_add_last w
  have hterm_ge : ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 →
      θ * minInitialPartialSum hn b ≤ (u * initialPartialSum b k).re := fun k hk1 hkn =>
    (mul_le_mul_of_nonneg_left (minInitialPartialSum_le hn b hk1 hkn) hθ).trans
      (halign k (Finset.mem_Icc.mpr ⟨hk1, hkn⟩))
  have hre_ge : θ * w ⟨0, hn⟩ * minInitialPartialSum hn b ≤
      (u * ∑ j : Fin (m + 1), b j * (w j : ℂ)).re := by
    rw [sum_mul_eq_abel_initialPartialSum_succ b (fun j => (w j : ℂ)), mul_add,
      Complex.add_re, Finset.mul_sum, Complex.re_sum]
    have hre_sum :
        (∑ j : Fin m, (u * (initialPartialSum b ((j : ℕ) + 1) *
            ((w j.castSucc : ℂ) - (w j.succ : ℂ)))).re) +
          (u * (initialPartialSum b (m + 1) * (w (Fin.last m) : ℂ))).re =
        (∑ j : Fin m, (u * initialPartialSum b ((j : ℕ) + 1)).re *
            (w j.castSucc - w j.succ)) +
          (u * initialPartialSum b (m + 1)).re * w (Fin.last m) := by
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← Complex.ofReal_sub, mul_comm _ (Complex.ofReal _),
          Complex.re_ofReal_mul, mul_comm]
      · rw [← mul_assoc, mul_comm _ (Complex.ofReal _), Complex.re_ofReal_mul, mul_comm]
    rw [hre_sum, ← htele]
    calc
      θ * ((∑ j : Fin m, (w j.castSucc - w j.succ)) + w (Fin.last m)) *
          minInitialPartialSum hn b
        = (∑ j : Fin m, (θ * minInitialPartialSum hn b) * (w j.castSucc - w j.succ)) +
            (θ * minInitialPartialSum hn b) * w (Fin.last m) := by
        rw [mul_right_comm, mul_add, Finset.mul_sum]
      _ ≤ (∑ j : Fin m, (u * initialPartialSum b ((j : ℕ) + 1)).re *
            (w j.castSucc - w j.succ)) +
            (u * initialPartialSum b (m + 1)).re * w (Fin.last m) := by
        refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
        · exact mul_le_mul_of_nonneg_right
            (hterm_ge ((j : ℕ) + 1) (Nat.le_add_left 1 _)
              (Nat.succ_le_succ (Nat.le_of_lt j.isLt))) (hdiff j)
        · exact mul_le_mul_of_nonneg_right (hterm_ge (m + 1) hn (le_refl _)) hlast
  calc
    θ * w ⟨0, hn⟩ * minInitialPartialSum hn b
      ≤ (u * ∑ j : Fin (m + 1), b j * (w j : ℂ)).re := hre_ge
    _ ≤ ‖u * ∑ j : Fin (m + 1), b j * (w j : ℂ)‖ := Complex.re_le_norm _
    _ = ‖u‖ * ‖∑ j : Fin (m + 1), b j * (w j : ℂ)‖ := norm_mul u _
    _ ≤ 1 * ‖∑ j : Fin (m + 1), b j * (w j : ℂ)‖ :=
      mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ = ‖∑ j : Fin (m + 1), b j * (w j : ℂ)‖ := one_mul _

/-- **Classical positive-prefix Abel lower bound**: when every nonempty initial partial sum of
`b` is a nonnegative real (`(initialPartialSum b k).re = ‖initialPartialSum b k‖`) and
`w : Fin n → ℝ` is antitone and nonnegative,
`w ⟨0, hn⟩ * minInitialPartialSum hn b ≤ ‖∑ j, b j * (w j : ℂ)‖`
(`\ref{cor:turan-second-abel-bounds}`). -/
theorem mul_minInitialPartialSum_le_norm_sum_mul_of_nonneg_partialSum {n : ℕ} (hn : 0 < n)
    (b : Fin n → ℂ) (w : Fin n → ℝ) (hw_anti : Antitone w)
    (hw_nonneg : ∀ j : Fin n, 0 ≤ w j)
    (hreal_pos : ∀ k ∈ Finset.Icc 1 n,
      (initialPartialSum b k).re = ‖initialPartialSum b k‖) :
    w ⟨0, hn⟩ * minInitialPartialSum hn b ≤
      ‖∑ j : Fin n, b j * (w j : ℂ)‖ := by
  have h1 := mul_minInitialPartialSum_le_norm_sum_mul_of_re_ge hn b w hw_anti hw_nonneg
    (u := 1) (by simp) (θ := 1) zero_le_one (by
      intro k hk
      rw [one_mul, one_mul, hreal_pos k hk])
  simpa only [one_mul] using h1

/-- **Monotone positive weight prefix transfer**: if `w : Fin n → ℝ` is monotone with
`0 < w ⟨0, hn⟩`, dividing out `w j` via Abel summation bounds `w ⟨0, hn⟩ * minInitialPartialSum`
by `maxInitialPartialSum` of the weighted sequence `j ↦ b j * (w j : ℂ)`
(`\ref{cor:turan-second-abel-bounds}`). -/
theorem mul_minInitialPartialSum_le_maxInitialPartialSum_mul {n : ℕ} (hn : 0 < n)
    (b : Fin n → ℂ) (w : Fin n → ℝ) (hw_mono : Monotone w)
    (hw_pos : 0 < w ⟨0, hn⟩) :
    w ⟨0, hn⟩ * minInitialPartialSum hn b ≤
      maxInitialPartialSum hn (fun j => b j * (w j : ℂ)) := by
  have hw_pos_all : ∀ j : Fin n, 0 < w j := fun j =>
    lt_of_lt_of_le hw_pos (hw_mono (Fin.mk_le_mk.mpr (Nat.zero_le (j : ℕ))))
  let v : Fin n → ℝ := fun j => (w j)⁻¹
  have hv_anti : Antitone v := fun i j hij => inv_anti₀ (hw_pos_all i) (hw_mono hij)
  have hv_nonneg : ∀ j : Fin n, 0 ≤ v j := fun j => inv_nonneg.mpr (hw_pos_all j).le
  have hcancel :
      ∑ j : Fin n, (b j * (w j : ℂ)) * (v j : ℂ) = ∑ j : Fin n, b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw_ne : (w j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos_all j).ne'
    dsimp only [v]
    rw [Complex.ofReal_inv, mul_assoc, mul_inv_cancel₀ hw_ne, mul_one]
  have hub :=
    norm_sum_mul_ofReal_le_mul_maxInitialPartialSum hn (fun j => b j * (w j : ℂ))
      v hv_anti hv_nonneg
  rw [hcancel] at hub
  have hstep : minInitialPartialSum hn b ≤ (w ⟨0, hn⟩)⁻¹ *
      maxInitialPartialSum hn (fun j => b j * (w j : ℂ)) :=
    (minInitialPartialSum_le_norm_sum hn b).trans hub
  calc
    w ⟨0, hn⟩ * minInitialPartialSum hn b
      ≤ w ⟨0, hn⟩ * ((w ⟨0, hn⟩)⁻¹ *
          maxInitialPartialSum hn (fun j => b j * (w j : ℂ))) :=
      mul_le_mul_of_nonneg_left hstep hw_pos.le
    _ = maxInitialPartialSum hn (fun j => b j * (w j : ℂ)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]

/-! ### Polynomial--power-sum duality and cutoff filter pairing -/

/-- **General polynomial--power-sum duality identity**: for any polynomial `P : Polynomial ℂ`
whose support lies in `S : Finset ℕ`, pairing `P.coeff ν` against the complex power sums
`∑ j : Fin n, b j * (z j) ^ ν` equals `∑ j : Fin n, b j * P.eval (z j)`
(`\ref{lem:turan-second-poly-power-sum-duality}`). -/
theorem sum_coeff_mul_powerSum_eq_sum_mul_eval {n : ℕ} (z b : Fin n → ℂ)
    (S : Finset ℕ) (P : Polynomial ℂ) (hsupp : ∀ ν ∈ P.support, ν ∈ S) :
    ∑ ν ∈ S, P.coeff ν * (∑ j : Fin n, b j * (z j) ^ ν) =
      ∑ j : Fin n, b j * P.eval (z j) := by
  have hexpand :
      ∑ ν ∈ S, P.coeff ν * (∑ j : Fin n, b j * (z j) ^ ν) =
        ∑ j : Fin n, b j * (∑ ν ∈ S, P.coeff ν * (z j) ^ ν) := by
    calc
      ∑ ν ∈ S, P.coeff ν * (∑ j : Fin n, b j * (z j) ^ ν)
        = ∑ ν ∈ S, ∑ j : Fin n, b j * (P.coeff ν * (z j) ^ ν) := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = ∑ j : Fin n, ∑ ν ∈ S, b j * (P.coeff ν * (z j) ^ ν) := Finset.sum_comm
      _ = ∑ j : Fin n, b j * (∑ ν ∈ S, P.coeff ν * (z j) ^ ν) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
  rw [hexpand]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have heq_supp :
      ∑ ν ∈ S, P.coeff ν * (z j) ^ ν =
        ∑ ν ∈ P.support, P.coeff ν * (z j) ^ ν := by
    symm
    refine Finset.sum_subset (fun ν hν => hsupp ν hν) ?_
    intro ν _ hnotmem
    rw [Polynomial.notMem_support_iff.mp hnotmem, zero_mul]
  rw [heq_supp, Polynomial.eval_eq_sum]
  rfl

/-- Specialization of polynomial--power-sum duality to `S = P.support`
(`\ref{lem:turan-second-poly-power-sum-duality}`). -/
theorem sum_support_coeff_mul_powerSum_eq_sum_mul_eval {n : ℕ} (z b : Fin n → ℂ)
    (P : Polynomial ℂ) :
    ∑ ν ∈ P.support, P.coeff ν * (∑ j : Fin n, b j * (z j) ^ ν) =
      ∑ j : Fin n, b j * P.eval (z j) :=
  sum_coeff_mul_powerSum_eq_sum_mul_eval z b P.support P (fun _ hν => hν)

/-- **Cutoff Filter Pairing Identity**: if `P : Polynomial ℂ` is supported in
`Finset.Icc (m + 1) (m + n)` and interpolates the step cutoff `1` on `{z i | i < k}` and `0` on
`{z j | k ≤ j}`, then pairing `P.coeff ν` against the power sums over `ν ∈ [m + 1, m + n]`
recovers `initialPartialSum b k` (`\ref{thm:turan-second-cutoff-pairing}`). -/
theorem cutoff_filter_pairing {n : ℕ} (z b : Fin n → ℂ) (m k : ℕ) (P : Polynomial ℂ)
    (hsupp : ∀ ν ∈ P.support, ν ∈ Finset.Icc (m + 1) (m + n))
    (heval_lt : ∀ i : Fin n, (i : ℕ) < k → P.eval (z i) = 1)
    (heval_ge : ∀ j : Fin n, k ≤ (j : ℕ) → P.eval (z j) = 0) :
    ∑ ν ∈ Finset.Icc (m + 1) (m + n), P.coeff ν * (∑ j : Fin n, b j * (z j) ^ ν) =
      initialPartialSum b k := by
  rw [sum_coeff_mul_powerSum_eq_sum_mul_eval z b (Finset.Icc (m + 1) (m + n)) P hsupp]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => (j : ℕ) < k)
    (fun j : Fin n => b j * P.eval (z j))]
  have hlt_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), b i * P.eval (z i) =
        initialPartialSum b k := by
    unfold initialPartialSum
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [heval_lt i hi, mul_one]
  have hge_sum :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬(j : ℕ) < k), b j * P.eval (z j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [heval_ge j (Nat.le_of_not_lt hj), mul_zero]
  rw [hlt_sum, hge_sum, add_zero]

/-- Fixed-prefix $\ell^1$--$\ell^\infty$ bound from cutoff filter pairing: if all power sums on
`Finset.Icc (m + 1) (m + n)` have norm at most `M ≥ 0`, then `‖initialPartialSum b k‖` is
bounded by `(∑ ν ∈ P.support, ‖P.coeff ν‖) * M`
(`\ref{cor:turan-second-coeff-l1-bound}`). -/
theorem norm_initialPartialSum_le_coeff_l1_mul_bound {n : ℕ}
    (z b : Fin n → ℂ) (m k : ℕ) (P : Polynomial ℂ)
    (hsupp : ∀ ν ∈ P.support, ν ∈ Finset.Icc (m + 1) (m + n))
    (heval_lt : ∀ i : Fin n, (i : ℕ) < k → P.eval (z i) = 1)
    (heval_ge : ∀ j : Fin n, k ≤ (j : ℕ) → P.eval (z j) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ ν ∈ Finset.Icc (m + 1) (m + n), ‖∑ j : Fin n, b j * (z j) ^ ν‖ ≤ M) :
    ‖initialPartialSum b k‖ ≤ (∑ ν ∈ P.support, ‖P.coeff ν‖) * M := by
  have hpair_supp :
      initialPartialSum b k =
        ∑ ν ∈ P.support, P.coeff ν * (∑ j : Fin n, b j * (z j) ^ ν) := by
    rw [← cutoff_filter_pairing z b m k P hsupp heval_lt heval_ge]
    symm
    refine Finset.sum_subset (fun ν hν => hsupp ν hν) ?_
    intro ν _ hnotmem
    rw [Polynomial.notMem_support_iff.mp hnotmem, zero_mul]
  rw [hpair_supp]
  calc
    ‖∑ ν ∈ P.support, P.coeff ν * (∑ j : Fin n, b j * (z j) ^ ν)‖
      ≤ ∑ ν ∈ P.support, ‖P.coeff ν * (∑ j : Fin n, b j * (z j) ^ ν)‖ :=
      norm_sum_le _ _
    _ = ∑ ν ∈ P.support, ‖∑ j : Fin n, b j * (z j) ^ ν‖ * ‖P.coeff ν‖ := by
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [norm_mul, mul_comm]
    _ ≤ ∑ ν ∈ P.support, M * ‖P.coeff ν‖ := by
      refine Finset.sum_le_sum fun ν hν => ?_
      exact mul_le_mul (hbound ν (hsupp ν hν)) (le_refl ‖P.coeff ν‖)
        (norm_nonneg (P.coeff ν)) hM
    _ = (∑ ν ∈ P.support, ‖P.coeff ν‖) * M := by
      rw [← Finset.mul_sum, mul_comm]

/-- **Minimum Prefix Partial-Sum Duality Bound**: for any cutoff polynomial `P` supported in
`Finset.Icc (m + 1) (m + n)` evaluating to `1` on `{z i | i < k}` and `0` on `{z j | k ≤ j}`
with `1 ≤ k ≤ n`, a uniform power-sum upper bound `M ≥ 0` on `[m + 1, m + n]` implies
`minInitialPartialSum hn b ≤ (∑ ν ∈ P.support, ‖P.coeff ν‖) * M`
(`\ref{cor:turan-second-coeff-l1-bound}`). -/
theorem minInitialPartialSum_le_coeff_l1_mul_bound {n : ℕ} (hn : 0 < n)
    (z b : Fin n → ℂ) (m k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (P : Polynomial ℂ)
    (hsupp : ∀ ν ∈ P.support, ν ∈ Finset.Icc (m + 1) (m + n))
    (heval_lt : ∀ i : Fin n, (i : ℕ) < k → P.eval (z i) = 1)
    (heval_ge : ∀ j : Fin n, k ≤ (j : ℕ) → P.eval (z j) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ ν ∈ Finset.Icc (m + 1) (m + n), ‖∑ j : Fin n, b j * (z j) ^ ν‖ ≤ M) :
    minInitialPartialSum hn b ≤ (∑ ν ∈ P.support, ‖P.coeff ν‖) * M :=
  (minInitialPartialSum_le hn b hk1 hkn).trans
    (norm_initialPartialSum_le_coeff_l1_mul_bound z b m k P hsupp heval_lt heval_ge M hM hbound)

/-- Existence form of cutoff filter duality: there exists an exponent
`ν ∈ Finset.Icc (m + 1) (m + n)` attaining
`minInitialPartialSum hn b ≤ (∑ μ ∈ P.support, ‖P.coeff μ‖) * ‖∑ j, b j * (z j) ^ ν‖`
(`\ref{cor:turan-second-coeff-l1-bound}`). -/
theorem exists_mem_Icc_powerSum_ge_of_cutoff_filter {n : ℕ} (hn : 0 < n)
    (z b : Fin n → ℂ) (m k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (P : Polynomial ℂ)
    (hsupp : ∀ ν ∈ P.support, ν ∈ Finset.Icc (m + 1) (m + n))
    (heval_lt : ∀ i : Fin n, (i : ℕ) < k → P.eval (z i) = 1)
    (heval_ge : ∀ j : Fin n, k ≤ (j : ℕ) → P.eval (z j) = 0) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      minInitialPartialSum hn b ≤
        (∑ μ ∈ P.support, ‖P.coeff μ‖) * ‖∑ j : Fin n, b j * (z j) ^ ν‖ := by
  have hne : (Finset.Icc (m + 1) (m + n)).Nonempty :=
    Finset.nonempty_Icc.mpr (Nat.add_le_add_left hn m)
  let M : ℝ :=
    (Finset.Icc (m + 1) (m + n)).sup' hne (fun ν => ‖∑ j : Fin n, b j * (z j) ^ ν‖)
  have hM_nonneg : 0 ≤ M := by
    have hm1_mem : m + 1 ∈ Finset.Icc (m + 1) (m + n) :=
      Finset.mem_Icc.mpr ⟨le_refl (m + 1), Nat.add_le_add_left hn m⟩
    exact (norm_nonneg _).trans
      (Finset.le_sup' (fun ν => ‖∑ j : Fin n, b j * (z j) ^ ν‖) hm1_mem)
  have hM_bound :
      ∀ ν ∈ Finset.Icc (m + 1) (m + n), ‖∑ j : Fin n, b j * (z j) ^ ν‖ ≤ M :=
    fun ν hν => Finset.le_sup' (fun r => ‖∑ j : Fin n, b j * (z j) ^ r‖) hν
  obtain ⟨ν₀, hν₀_mem, hν₀_eq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun ν => ‖∑ j : Fin n, b j * (z j) ^ ν‖)
  refine ⟨ν₀, hν₀_mem, ?_⟩
  have hmain := minInitialPartialSum_le_coeff_l1_mul_bound hn z b m k hk1 hkn P
    hsupp heval_lt heval_ge M hM_nonneg hM_bound
  dsimp only [M] at hmain
  rwa [hν₀_eq] at hmain

/-! ### Optimal separation gap and sharp `8 * e` / `16 * e` constants -/

/-- Optimal radial separation gap `Δ(m, n) = n / (m + 2 * n)` balancing the polynomial shift
factor `(1 / ρ) ^ (m + n)` against the interpolation gap factor `(8 / Δ) ^ n` in Turán's Second
Main Theorem (`\ref{def:turan-second-optimal-gap-and-constants}`). -/
@[expose]
noncomputable def turanOptimalGap (m n : ℕ) : ℝ :=
  (n : ℝ) / ((m + 2 * n : ℕ) : ℝ)

/-- Sharp constant `2 * (n / (8 * e * (m + 2 * n))) ^ n` in Turán's Second Main Theorem
(Montgomery 1994, Chapter 5; `\ref{def:turan-second-optimal-gap-and-constants}`). -/
@[expose]
noncomputable def turanSecondSharpConst (m n : ℕ) : ℝ :=
  2 * ((n : ℝ) / (8 * Real.exp 1 * ((m + 2 * n : ℕ) : ℝ))) ^ n

/-- Classical simplified constant `2 * (n / (16 * e * (m + n))) ^ n` in Turán's Second Main
Theorem (`\ref{def:turan-second-optimal-gap-and-constants}`). -/
@[expose]
noncomputable def turanSecondConst (m n : ℕ) : ℝ :=
  2 * ((n : ℝ) / (16 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n

private lemma cast_add_two_mul_pos (m : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < ((m + 2 * n : ℕ) : ℝ) := by
  exact_mod_cast Nat.add_pos_right m (Nat.mul_pos Nat.two_pos hn)

private lemma cast_add_pos_of_pos (m : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < ((m + n : ℕ) : ℝ) := by
  exact_mod_cast Nat.add_pos_right m hn

private lemma sharp_denom_pos (m : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < 8 * Real.exp 1 * ((m + 2 * n : ℕ) : ℝ) :=
  mul_pos (mul_pos (by norm_num) (Real.exp_pos 1)) (cast_add_two_mul_pos m hn)

private lemma const_denom_pos (m : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < 16 * Real.exp 1 * ((m + n : ℕ) : ℝ) :=
  mul_pos (mul_pos (by norm_num) (Real.exp_pos 1)) (cast_add_pos_of_pos m hn)

/-- At `n = 0`, `turanOptimalGap m 0 = 0` (`\ref{lem:turan-second-optimal-gap-bounds}`). -/
@[simp]
theorem turanOptimalGap_zero_right (m : ℕ) : turanOptimalGap m 0 = 0 := by
  unfold turanOptimalGap
  simp

/-- At `m = 0` (`0 < n`), `turanOptimalGap 0 n = 1 / 2`
(`\ref{lem:turan-second-optimal-gap-bounds}`). -/
theorem turanOptimalGap_zero_left {n : ℕ} (hn : 0 < n) : turanOptimalGap 0 n = 1 / 2 := by
  unfold turanOptimalGap
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  field_simp [hn_ne]
  ring

/-- At `n = 0`, `turanSecondSharpConst m 0 = 2`
(`\ref{def:turan-second-optimal-gap-and-constants}`). -/
@[simp]
theorem turanSecondSharpConst_zero_right (m : ℕ) : turanSecondSharpConst m 0 = 2 := by
  unfold turanSecondSharpConst
  simp

/-- At `n = 0`, `turanSecondConst m 0 = 2`
(`\ref{def:turan-second-optimal-gap-and-constants}`). -/
@[simp]
theorem turanSecondConst_zero_right (m : ℕ) : turanSecondConst m 0 = 2 := by
  unfold turanSecondConst
  simp

/-- Expressing `turanSecondSharpConst` in terms of `turanOptimalGap`
(`\ref{lem:turan-second-optimal-gap-bounds}`). -/
theorem turanSecondSharpConst_eq_two_mul_gap_div_pow (m n : ℕ) :
    turanSecondSharpConst m n = 2 * (turanOptimalGap m n / (8 * Real.exp 1)) ^ n := by
  unfold turanSecondSharpConst turanOptimalGap
  congr 2
  rw [div_div]
  ring

/-- Strict positivity of `turanOptimalGap m n` for `0 < n`
(`\ref{lem:turan-second-optimal-gap-bounds}`). -/
theorem turanOptimalGap_pos (m : ℕ) {n : ℕ} (hn : 0 < n) : 0 < turanOptimalGap m n :=
  div_pos (Nat.cast_pos.mpr hn) (cast_add_two_mul_pos m hn)

/-- Upper bound `turanOptimalGap m n ≤ 1 / 2` for `0 < n`
(`\ref{lem:turan-second-optimal-gap-bounds}`). -/
theorem turanOptimalGap_le_half (m : ℕ) {n : ℕ} (hn : 0 < n) : turanOptimalGap m n ≤ 1 / 2 := by
  unfold turanOptimalGap
  rw [div_le_div_iff₀ (cast_add_two_mul_pos m hn) zero_lt_two]
  have hreal : 2 * (n : ℝ) ≤ ((m + 2 * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left (2 * n) m
  linarith

/-- Strict bound `turanOptimalGap m n < 1` for `0 < n`
(`\ref{lem:turan-second-optimal-gap-bounds}`). -/
theorem turanOptimalGap_lt_one (m : ℕ) {n : ℕ} (hn : 0 < n) : turanOptimalGap m n < 1 :=
  lt_of_le_of_lt (turanOptimalGap_le_half m hn) (by norm_num)

/-- Formula `1 - turanOptimalGap m n = (m + n) / (m + 2 * n)` for `0 < n`
(`\ref{lem:turan-second-optimal-gap-bounds}`). -/
theorem one_sub_turanOptimalGap_eq (m : ℕ) {n : ℕ} (hn : 0 < n) :
    1 - turanOptimalGap m n = ((m + n : ℕ) : ℝ) / ((m + 2 * n : ℕ) : ℝ) := by
  unfold turanOptimalGap
  rw [one_sub_div (cast_add_two_mul_pos m hn).ne']
  congr 1
  push_cast
  ring

/-- Strict positivity `0 < 1 - turanOptimalGap m n` for `0 < n`
(`\ref{lem:turan-second-optimal-gap-bounds}`). -/
theorem one_sub_turanOptimalGap_pos (m : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < 1 - turanOptimalGap m n := by
  rw [one_sub_turanOptimalGap_eq m hn]
  exact div_pos (cast_add_pos_of_pos m hn) (cast_add_two_mul_pos m hn)

/-- **Exponential Shift Envelope**: whenever `1 - turanOptimalGap m n ≤ ρ` (`0 < n`), one has
`0 < ρ` and `(1 / ρ) ^ (m + n) ≤ Real.exp 1 ^ n`
(`\ref{thm:turan-second-exponential-envelope}`). -/
theorem inv_rho_pow_le_exp_pow {m n : ℕ} (hn : 0 < n) {ρ : ℝ}
    (hρ : 1 - turanOptimalGap m n ≤ ρ) :
    0 < ρ ∧ (1 / ρ) ^ (m + n) ≤ Real.exp 1 ^ n := by
  have hgap_pos : 0 < 1 - turanOptimalGap m n := one_sub_turanOptimalGap_pos m hn
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hgap_pos hρ
  refine ⟨hρ_pos, ?_⟩
  have hmn_ne : ((m + n : ℕ) : ℝ) ≠ 0 := (cast_add_pos_of_pos m hn).ne'
  have hinv_le : 1 / ρ ≤ ((m + 2 * n : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) := by
    have hstep := one_div_le_one_div_of_le hgap_pos hρ
    rwa [one_sub_turanOptimalGap_eq m hn, one_div_div] at hstep
  have hratio_eq :
      ((m + 2 * n : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) =
        (n : ℝ) / ((m + n : ℕ) : ℝ) + 1 := by
    rw [div_add_one hmn_ne]
    congr 1
    push_cast
    ring
  have hbase_le_exp : 1 / ρ ≤ Real.exp ((n : ℝ) / ((m + n : ℕ) : ℝ)) :=
    (hinv_le.trans_eq hratio_eq).trans (Real.add_one_le_exp ((n : ℝ) / ((m + n : ℕ) : ℝ)))
  calc
    (1 / ρ) ^ (m + n)
      ≤ (Real.exp ((n : ℝ) / ((m + n : ℕ) : ℝ))) ^ (m + n) :=
      pow_le_pow_left₀ (one_div_nonneg.mpr hρ_pos.le) hbase_le_exp (m + n)
    _ = Real.exp (((m + n : ℕ) : ℝ) * ((n : ℝ) / ((m + n : ℕ) : ℝ))) :=
      (Real.exp_nat_mul ((n : ℝ) / ((m + n : ℕ) : ℝ)) (m + n)).symm
    _ = Real.exp ((n : ℝ) * 1) := by
      congr 1
      rw [mul_div_cancel₀ (n : ℝ) hmn_ne, mul_one]
    _ = Real.exp 1 ^ n := Real.exp_nat_mul 1 n

/-- Exact reciprocal factorization `(turanSecondSharpConst m n)⁻¹ = (1 / 2) * e ^ n * (8 / Δ) ^ n`
for `0 < n` (`\ref{thm:turan-second-exponential-envelope}`). -/
theorem inv_turanSecondSharpConst_eq (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (turanSecondSharpConst m n)⁻¹ =
      (1 / 2 : ℝ) * Real.exp 1 ^ n * (8 / turanOptimalGap m n) ^ n := by
  rw [turanSecondSharpConst_eq_two_mul_gap_div_pow m n, mul_inv, ← inv_pow]
  have hbase :
      (turanOptimalGap m n / (8 * Real.exp 1))⁻¹ =
        Real.exp 1 * (8 / turanOptimalGap m n) := by
    have hgap_ne : turanOptimalGap m n ≠ 0 := (turanOptimalGap_pos m hn).ne'
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [hgap_ne, hexp_ne]
  rw [hbase, mul_pow]
  ring

/-- **Sharp Envelope Product Bound**: for `0 < n` and `1 - turanOptimalGap m n ≤ ρ`, the
product `(1 / 2) * (1 / ρ) ^ (m + n) * (8 / turanOptimalGap m n) ^ n` is bounded above by
`(turanSecondSharpConst m n)⁻¹` (`\ref{thm:turan-second-exponential-envelope}`). -/
theorem envelope_prod_le_inv_sharpConst {m n : ℕ} (hn : 0 < n) {ρ : ℝ}
    (hρ : 1 - turanOptimalGap m n ≤ ρ) :
    (1 / 2 : ℝ) * (1 / ρ) ^ (m + n) * (8 / turanOptimalGap m n) ^ n ≤
      (turanSecondSharpConst m n)⁻¹ := by
  have hexp := (inv_rho_pow_le_exp_pow hn hρ).2
  have hpow_nonneg : 0 ≤ (8 / turanOptimalGap m n) ^ n :=
    pow_nonneg (div_nonneg (by norm_num) (turanOptimalGap_pos m hn).le) n
  rw [inv_turanSecondSharpConst_eq m hn]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) hpow_nonneg

/-- Strict positivity of `turanSecondConst m n` (`0 < n`)
(`\ref{prop:turan-second-constant-comparison}`). -/
theorem turanSecondConst_pos (m : ℕ) {n : ℕ} (hn : 0 < n) : 0 < turanSecondConst m n :=
  mul_pos zero_lt_two (pow_pos (div_pos (Nat.cast_pos.mpr hn) (const_denom_pos m hn)) n)

/-- Strict positivity of `turanSecondSharpConst m n` (`0 < n`)
(`\ref{prop:turan-second-constant-comparison}`). -/
theorem turanSecondSharpConst_pos (m : ℕ) {n : ℕ} (hn : 0 < n) : 0 < turanSecondSharpConst m n :=
  mul_pos zero_lt_two (pow_pos (div_pos (Nat.cast_pos.mpr hn) (sharp_denom_pos m hn)) n)

/-- **Comparison between the `16 * e` and `8 * e` Turán constants**: since
`m + 2 * n ≤ 2 * (m + n)`, `turanSecondConst m n ≤ turanSecondSharpConst m n`
(`\ref{prop:turan-second-constant-comparison}`). -/
theorem turanSecondConst_le_sharpConst (m : ℕ) {n : ℕ} (hn : 0 < n) :
    turanSecondConst m n ≤ turanSecondSharpConst m n := by
  unfold turanSecondConst turanSecondSharpConst
  have hreal : ((m + 2 * n : ℕ) : ℝ) ≤ 2 * ((m + n : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m + 2 * n ≤ 2 * (m + n))
  have hexp0 : 0 ≤ 8 * Real.exp 1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Real.exp_pos 1).le
  have hden_le : 8 * Real.exp 1 * ((m + 2 * n : ℕ) : ℝ) ≤ 16 * Real.exp 1 * ((m + n : ℕ) : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hreal hexp0]
  have hbase_le :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (sharp_denom_pos m hn) hden_le
  have hbase_nonneg := div_nonneg (Nat.cast_nonneg n) (const_denom_pos m hn).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nonneg hbase_le n) zero_le_two

/-- At `m = 0`, the `16 * e` and `8 * e` constants coincide
(`\ref{prop:turan-second-constant-comparison}`). -/
theorem turanSecondConst_zero_left_eq_sharpConst (n : ℕ) :
    turanSecondConst 0 n = turanSecondSharpConst 0 n := by
  unfold turanSecondConst turanSecondSharpConst
  congr 2
  push_cast
  ring

/-- For `0 < m` and `0 < n`, `turanSecondConst m n < turanSecondSharpConst m n`
(`\ref{prop:turan-second-constant-comparison}`). -/
theorem turanSecondConst_lt_sharpConst_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    turanSecondConst m n < turanSecondSharpConst m n := by
  unfold turanSecondConst turanSecondSharpConst
  have hreal : ((m + 2 * n : ℕ) : ℝ) < 2 * ((m + n : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m + 2 * n < 2 * (m + n))
  have hexp0 : 0 < 8 * Real.exp 1 := mul_pos (by norm_num : (0 : ℝ) < 8) (Real.exp_pos 1)
  have hden_lt : 8 * Real.exp 1 * ((m + 2 * n : ℕ) : ℝ) < 16 * Real.exp 1 * ((m + n : ℕ) : ℝ) := by
    linarith [mul_lt_mul_of_pos_left hreal hexp0]
  have hbase_lt := div_lt_div_of_pos_left (Nat.cast_pos.mpr hn) (sharp_denom_pos m hn) hden_lt
  have hbase_nonneg := (div_pos (Nat.cast_pos.mpr hn) (const_denom_pos m hn)).le
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hbase_lt hbase_nonneg hn.ne') zero_lt_two

/-- Exact ratio `turanSecondSharpConst m n / turanSecondConst m n = (2 * (m + n) / (m + 2 * n)) ^ n`
quantifying the asymptotic `2 ^ n` improvement as `m / n → ∞`
(`\ref{prop:turan-second-constant-comparison}`). -/
theorem turanSecondSharpConst_div_turanSecondConst (m : ℕ) {n : ℕ} (hn : 0 < n) :
    turanSecondSharpConst m n / turanSecondConst m n =
      (2 * ((m + n : ℕ) : ℝ) / ((m + 2 * n : ℕ) : ℝ)) ^ n := by
  unfold turanSecondSharpConst turanSecondConst
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm2n_ne : ((m + 2 * n : ℕ) : ℝ) ≠ 0 := (cast_add_two_mul_pos m hn).ne'
  have hmn_ne : ((m + n : ℕ) : ℝ) ≠ 0 := (cast_add_pos_of_pos m hn).ne'
  have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0), ← div_pow]
  congr 1
  field_simp [hn_ne, hm2n_ne, hmn_ne, hexp_ne]
  ring

/-- For `0 < n`, `turanSecondSharpConst m n < 2 ^ n * turanSecondConst m n` because
`2 * (m + n) < 2 * (m + 2 * n)` (`\ref{prop:turan-second-constant-comparison}`). -/
theorem turanSecondSharpConst_lt_two_pow_mul_const (m : ℕ) {n : ℕ} (hn : 0 < n) :
    turanSecondSharpConst m n < (2 : ℝ) ^ n * turanSecondConst m n := by
  rw [← div_lt_iff₀ (turanSecondConst_pos m hn), turanSecondSharpConst_div_turanSecondConst m hn]
  have hm2n_pos := cast_add_two_mul_pos m hn
  have hratio_lt : 2 * ((m + n : ℕ) : ℝ) / ((m + 2 * n : ℕ) : ℝ) < 2 := by
    rw [div_lt_iff₀ hm2n_pos]
    have hreal : ((m + n : ℕ) : ℝ) < ((m + 2 * n : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + n < m + 2 * n)
    linarith
  have hratio_nonneg :=
    div_nonneg (mul_nonneg zero_le_two (cast_add_pos_of_pos m hn).le) hm2n_pos.le
  exact pow_lt_pow_left₀ hratio_lt hratio_nonneg hn.ne'

/-- Antitonicity of `turanSecondSharpConst m n` in the shift parameter `m`
(`\ref{prop:turan-second-constant-comparison}`). -/
theorem turanSecondSharpConst_antitone_left {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂) (hn : 0 < n) :
    turanSecondSharpConst m₂ n ≤ turanSecondSharpConst m₁ n := by
  unfold turanSecondSharpConst
  have hden_le :
      8 * Real.exp 1 * ((m₁ + 2 * n : ℕ) : ℝ) ≤
        8 * Real.exp 1 * ((m₂ + 2 * n : ℕ) : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (Real.exp_pos 1).le)
    exact_mod_cast Nat.add_le_add_right hm (2 * n)
  have hbase_le :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (sharp_denom_pos m₁ hn) hden_le
  have hbase_nonneg := div_nonneg (Nat.cast_nonneg n) (sharp_denom_pos m₂ hn).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nonneg hbase_le n) zero_le_two

/-- **Duality-to-Lower-Bound Bridge**: if a cutoff filter polynomial `P` supported in
`Finset.Icc (m + 1) (m + n)` separates at `1 ≤ k ≤ n` and satisfies the $\ell^1$ envelope
`∑ ν ∈ P.support, ‖P.coeff ν‖ ≤ (1 / 2) * (1 / ρ) ^ (m + n) * (8 / turanOptimalGap m n) ^ n`
for some `ρ ≥ 1 - turanOptimalGap m n`, then there exists `ν ∈ Finset.Icc (m + 1) (m + n)`
attaining both the `8 * e` and `16 * e` Turán lower bounds
(`\ref{thm:turan-second-duality-bridge}`). -/
theorem exists_mem_Icc_sharpConst_le_of_cutoff_envelope {m n : ℕ} (hn : 0 < n)
    (z b : Fin n → ℂ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (P : Polynomial ℂ)
    (hsupp : ∀ ν ∈ P.support, ν ∈ Finset.Icc (m + 1) (m + n))
    (heval_lt : ∀ i : Fin n, (i : ℕ) < k → P.eval (z i) = 1)
    (heval_ge : ∀ j : Fin n, k ≤ (j : ℕ) → P.eval (z j) = 0)
    {ρ : ℝ} (hρ : 1 - turanOptimalGap m n ≤ ρ)
    (henv : ∑ ν ∈ P.support, ‖P.coeff ν‖ ≤
      (1 / 2 : ℝ) * (1 / ρ) ^ (m + n) * (8 / turanOptimalGap m n) ^ n) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanSecondSharpConst m n * minInitialPartialSum hn b ≤
          ‖∑ j : Fin n, b j * (z j) ^ ν‖ ∧
        turanSecondConst m n * minInitialPartialSum hn b ≤
          ‖∑ j : Fin n, b j * (z j) ^ ν‖ := by
  obtain ⟨ν, hν_mem, hduality⟩ :=
    exists_mem_Icc_powerSum_ge_of_cutoff_filter hn z b m k hk1 hkn P hsupp heval_lt heval_ge
  have hcoeff_le_inv : ∑ μ ∈ P.support, ‖P.coeff μ‖ ≤ (turanSecondSharpConst m n)⁻¹ :=
    henv.trans (envelope_prod_le_inv_sharpConst hn hρ)
  have hsharp_pos : 0 < turanSecondSharpConst m n := turanSecondSharpConst_pos m hn
  have hprod_le := hduality.trans (mul_le_mul_of_nonneg_right hcoeff_le_inv (norm_nonneg _))
  have hsharp_bound :
      turanSecondSharpConst m n * minInitialPartialSum hn b ≤
        ‖∑ j : Fin n, b j * (z j) ^ ν‖ := by
    have hmul := mul_le_mul_of_nonneg_left hprod_le hsharp_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hsharp_pos.ne', one_mul] at hmul
  have hconst_bound :=
    (mul_le_mul_of_nonneg_right (turanSecondConst_le_sharpConst m hn)
      (minInitialPartialSum_nonneg hn b)).trans hsharp_bound
  exact ⟨ν, hν_mem, hsharp_bound, hconst_bound⟩

/-! ### Unconditional sharpness counterexamples -/

private lemma one_sub_one_sub_pow_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ν : ℕ) :
    1 - (1 - δ) ^ ν ≤ (ν : ℝ) * δ := by
  induction ν with
  | zero => simp
  | succ r ihr =>
    have hdiff : 0 ≤ 1 - (1 - δ) ^ r :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hδ1) (sub_le_self 1 hδ0))
    have hdecomp : 1 - (1 - δ) ^ (r + 1) = (1 - (1 - δ) ^ r) * (1 - δ) + δ := by
      rw [pow_succ]
      ring
    rw [hdecomp, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [mul_le_mul_of_nonneg_left (sub_le_self 1 hδ0) hdiff]

/-- For `b = ![1, -1]`, `minInitialPartialSum` equals `0`
(`\ref{thm:turan-second-coalescing-counterexample}`). -/
theorem minInitialPartialSum_fin2_one_neg_one :
    minInitialPartialSum Nat.two_pos ![(1 : ℂ), -1] = 0 := by
  apply le_antisymm
  · have hle := minInitialPartialSum_le_norm_sum Nat.two_pos ![(1 : ℂ), -1]
    rw [Fin.sum_univ_two] at hle
    simpa using hle
  · exact minInitialPartialSum_nonneg Nat.two_pos ![(1 : ℂ), -1]

/-- Bound `‖∑ j : Fin 2, ![1, -1] j * ![1, 1 - δ] j ^ ν‖ ≤ ν * δ` for `0 ≤ δ ≤ 1`
(`\ref{thm:turan-second-coalescing-counterexample}`). -/
theorem norm_coalescing_powerSum_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ν : ℕ) :
    ‖∑ j : Fin 2, (![(1 : ℂ), -1] : Fin 2 → ℂ) j *
      (![1, ((1 - δ : ℝ) : ℂ)] : Fin 2 → ℂ) j ^ ν‖ ≤ (ν : ℝ) * δ := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_pow, one_mul, neg_one_mul, ← sub_eq_add_neg]
  have hcast : (1 : ℂ) - ((1 - δ : ℝ) : ℂ) ^ ν = ((1 - (1 - δ) ^ ν : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg
    (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hδ1) (sub_le_self 1 hδ0)))]
  exact one_sub_one_sub_pow_le hδ0 hδ1 ν

/-- **Coalescing Nodes Counterexample**: for `n = 2`, every shift `m : ℕ`, and every `η > 0`,
there exists `0 < δ < 1` such that `z = ![1, 1 - δ]` satisfies `1 = ‖z 0‖ > ‖z 1‖ > 0` and
`b = ![1, -1]` has `‖b 0‖ = 1` (with `minInitialPartialSum = 0`), yet every power sum on
`Finset.Icc (m + 1) (m + 2)` has norm strictly less than `η`. Thus `minInitialPartialSum`
cannot be replaced by `‖b 0‖` in Turán's Second Main Theorem
(`\ref{thm:turan-second-coalescing-counterexample}`). -/
theorem leading_coeff_alone_fails_counterexample (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      0 < ‖(![1, ((1 - δ : ℝ) : ℂ)] : Fin 2 → ℂ) 1‖ ∧
      ‖(![1, ((1 - δ : ℝ) : ℂ)] : Fin 2 → ℂ) 1‖ <
        ‖(![1, ((1 - δ : ℝ) : ℂ)] : Fin 2 → ℂ) 0‖ ∧
      ‖(![(1 : ℂ), -1] : Fin 2 → ℂ) 0‖ = 1 ∧
      ∀ ν ∈ Finset.Icc (m + 1) (m + 2),
        ‖∑ j : Fin 2, (![(1 : ℂ), -1] : Fin 2 → ℂ) j *
          (![1, ((1 - δ : ℝ) : ℂ)] : Fin 2 → ℂ) j ^ ν‖ < η := by
  have hm2_pos : 0 < ((m + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (m + 1)
  let δ : ℝ := min (1 / 2) (η / (2 * ((m + 2 : ℕ) : ℝ)))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (div_pos hη (mul_pos zero_lt_two hm2_pos))
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le_eta : δ ≤ η / (2 * ((m + 2 : ℕ) : ℝ)) := min_le_right _ _
  have h1_sub_pos : 0 < 1 - δ := by linarith
  have hnorm_z1 : ‖(![1, ((1 - δ : ℝ) : ℂ)] : Fin 2 → ℂ) 1‖ = 1 - δ := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.norm_real,
      Real.norm_of_nonneg h1_sub_pos.le]
  have hnorm_z0 : ‖(![1, ((1 - δ : ℝ) : ℂ)] : Fin 2 → ℂ) 0‖ = 1 := by
    simp
  refine ⟨δ, hδ_pos, hδ_lt_one, ?_, ?_, by simp, ?_⟩
  · rw [hnorm_z1]
    exact h1_sub_pos
  · rw [hnorm_z1, hnorm_z0]
    linarith
  · intro ν hν
    rw [Finset.mem_Icc] at hν
    have hν_le : (ν : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
      exact_mod_cast hν.2
    have hstep1 := norm_coalescing_powerSum_le hδ_pos.le hδ_lt_one.le ν
    have hstep2 : (ν : ℝ) * δ ≤ ((m + 2 : ℕ) : ℝ) * (η / (2 * ((m + 2 : ℕ) : ℝ))) :=
      mul_le_mul hν_le hδ_le_eta hδ_pos.le hm2_pos.le
    have hsimp : ((m + 2 : ℕ) : ℝ) * (η / (2 * ((m + 2 : ℕ) : ℝ))) = η / 2 := by
      have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := hm2_pos.ne'
      field_simp [hm2_ne]
    rw [hsimp] at hstep2
    linarith

/-- Quantitative impossibility corollary: no positive constant `C > 0` can bound
`max_{m + 1 ≤ ν ≤ m + 2} ‖∑ j : Fin 2, b j * (z j) ^ ν‖` from below by `C * ‖b 0‖` across
ordered nonvanishing nodes `1 = ‖z 0‖ ≥ ‖z 1‖ > 0`
(`\ref{thm:turan-second-coalescing-counterexample}`). -/
theorem not_exists_pos_const_leading_coeff_lower_bound (m : ℕ) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ z b : Fin 2 → ℂ, ‖z 0‖ = 1 → ‖z 1‖ ≤ ‖z 0‖ → 0 < ‖z 1‖ →
        ∃ ν ∈ Finset.Icc (m + 1) (m + 2),
          C * ‖b 0‖ ≤ ‖∑ j : Fin 2, b j * (z j) ^ ν‖ := by
  rintro ⟨C, hC_pos, huniv⟩
  obtain ⟨δ, _, _, hz1_pos, hz1_lt, hb0_norm, hsmall⟩ :=
    leading_coeff_alone_fails_counterexample m hC_pos
  let z : Fin 2 → ℂ := ![1, ((1 - δ : ℝ) : ℂ)]
  let b : Fin 2 → ℂ := ![(1 : ℂ), -1]
  have hz0_norm : ‖z 0‖ = 1 := by
    simp [z]
  obtain ⟨ν, hν_mem, hge⟩ := huniv z b hz0_norm hz1_lt.le hz1_pos
  have hlt : ‖∑ j : Fin 2, b j * (z j) ^ ν‖ < C := hsmall ν hν_mem
  rw [hb0_norm, mul_one] at hge
  linarith

/-- **Small-Node Advantage over Turán's First Main Theorem (`z = ![1, 0]`, `b = ![2, -1]`)**:
here `min_j ‖z j‖ = 0` so the First Main Theorem hypothesis `∀ j, 1 ≤ ‖z j‖` fails completely,
yet `minInitialPartialSum = 1` and `‖∑ j : Fin 2, b j * (z j) ^ ν‖ = 2` for every `ν ≥ 1`
(`\ref{prop:turan-second-small-node-advantage}`). -/
theorem second_beats_first_at_zero_node :
    Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin 2 => ‖(![(1 : ℂ), 0] : Fin 2 → ℂ) j‖) = 0 ∧
      ¬ (∀ j : Fin 2, 1 ≤ ‖(![(1 : ℂ), 0] : Fin 2 → ℂ) j‖) ∧
      minInitialPartialSum Nat.two_pos ![(2 : ℂ), -1] = 1 ∧
      ∀ ν : ℕ, 1 ≤ ν →
        ‖∑ j : Fin 2, (![(2 : ℂ), -1] : Fin 2 → ℂ) j *
          (![(1 : ℂ), 0] : Fin 2 → ℂ) j ^ ν‖ = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · refine (Finset.inf'_le (fun j : Fin 2 => ‖(![(1 : ℂ), 0] : Fin 2 → ℂ) j‖)
        (Finset.mem_univ 1)).trans ?_
      simp
    · rw [Finset.le_inf'_iff]
      intro j _
      exact norm_nonneg _
  · intro hall
    have h1 := hall 1
    norm_num at h1
  · apply le_antisymm
    · have hle := minInitialPartialSum_le_norm_sum Nat.two_pos ![(2 : ℂ), -1]
      rw [Fin.sum_univ_two] at hle
      norm_num at hle
      exact hle
    · rw [le_minInitialPartialSum_iff]
      intro k hk
      rw [Finset.mem_Icc] at hk
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · rw [initialPartialSum_one Nat.two_pos]
        norm_num
      · rw [initialPartialSum_self, Fin.sum_univ_two]
        norm_num
  · intro ν hν
    have hν_ne : ν ≠ 0 := Nat.one_le_iff_ne_zero.mp hν
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_pow, mul_one, zero_pow hν_ne, mul_zero, add_zero]
    norm_num

/-- Positive small-node separation family (`z = ![1, r]` with `0 < r < 1`, `b = ![2, -1]`):
all nodes are strictly nonzero with minimum modulus `r` arbitrarily close to `0`, while
`minInitialPartialSum = 1` and `1 < 2 - r ^ ν = ‖∑ j : Fin 2, b j * (z j) ^ ν‖` uniformly
for every `ν ≥ 1` (`\ref{prop:turan-second-small-node-advantage}`). -/
theorem second_beats_first_small_node_family {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin 2 => ‖(![1, (r : ℂ)] : Fin 2 → ℂ) j‖) = r ∧
      minInitialPartialSum Nat.two_pos ![(2 : ℂ), -1] = 1 ∧
      ∀ ν : ℕ, 1 ≤ ν →
        1 < ‖∑ j : Fin 2, (![(2 : ℂ), -1] : Fin 2 → ℂ) j *
          (![1, (r : ℂ)] : Fin 2 → ℂ) j ^ ν‖ := by
  refine ⟨?_, second_beats_first_at_zero_node.2.2.1, ?_⟩
  · apply le_antisymm
    · refine (Finset.inf'_le (fun j : Fin 2 => ‖(![1, (r : ℂ)] : Fin 2 → ℂ) j‖)
        (Finset.mem_univ 1)).trans ?_
      simp [Complex.norm_real, Real.norm_of_nonneg hr0.le]
    · rw [Finset.le_inf'_iff]
      intro j _
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, norm_one]
        exact hr1.le
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Complex.norm_real, Real.norm_of_nonneg hr0.le, le_refl]
  · intro ν hν
    have hr_pow_lt : r ^ ν < 1 := pow_lt_one₀ hr0.le hr1 (Nat.one_le_iff_ne_zero.mp hν)
    have h2_sub_pos : 0 ≤ 2 - r ^ ν := by linarith
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_pow, mul_one, neg_one_mul, ← sub_eq_add_neg]
    have hcast : (2 : ℂ) - (r : ℂ) ^ ν = ((2 - r ^ ν : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg h2_sub_pos]
    linarith

end TuranSecond
