module

public import PaperLib.Computability.QuantumQuery.AmplitudeEstimation
public import PaperLib.Computability.QuantumQuery.Grover

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Dyadic Shell Decomposition and Heavy-Element Evaluation for Quantum Summation

This module provides the shared algorithmic and analytic building blocks for Heinrich's discrete
$L_p$ quantum summation upper bounds (`PaperLib.Computability.QuantumQuery.SummationUpper`):

1. Coordinatewise dyadic shell decomposition (`shellCore`, `shellPos`, `shellNeg`, `shellTail`)
   of a real-valued function on a finite nonempty set, with pointwise identity, tail $L_p$
   truncation bounds, and shell $L_p$ variance bounds.
2. Coordinatewise precomposition (`QuantumAlgorithm.precompVal`) preserving query count and
   enabling zero-overhead amplitude estimation on each dyadic shell.
3. Adaptive heavy-element summation (`heavySum_single_alg_exists`): given a threshold predicate on
   uniformly discretized values, combines `grover_multi_find` with deterministic `r`-query
   evaluation on an ancilla-extended `bhmtQuery` via `composeAdaptive` to compute the exact
   discretized heavy mean with failure probability at most `1 / 8`.
4. Unified multi-shell BHMT combiner (`minQueryErrorStd_heavy_plus_shellTrunc_le`) combining an
   optional zero-error heavy term, the bounded core, and `2 K` signed dyadic shells via
   `minQueryErrorStd_two_mul_sum_le`.

## Main declarations

- `QuantumQuery.shellCore`, `QuantumQuery.shellPos`, `QuantumQuery.shellNeg`,
  `QuantumQuery.shellTail`: dyadic shell components with `shell_decomp_eq`,
  `shellTail_eq_zero_of_abs_le`, `meanSum_abs_rpow_le_one`, `abs_meanSum_shellTail_le`,
  `two_pow_mul_meanSum_shellPos_le_of_sum_le`, `two_pow_mul_meanSum_shellNeg_le_of_sum_le`,
  `sum_two_pow_mul_meanSum_shells_l2_le_of_sum_le`, `two_pow_mul_meanSum_shellPos_le`,
  `two_pow_mul_meanSum_shellNeg_le`, and `sum_two_pow_mul_meanSum_shells_l2_le`.
- `QuantumQuery.precompValQuery`, `QuantumQuery.QuantumAlgorithm.precompVal`: coordinatewise
  value-map precomposition of a quantum query and algorithm preserving `numQueries` and exact
  output probabilities (`QuantumAlgorithm.precompVal_prob`).
- `QuantumQuery.extendAlg`, `QuantumQuery.heavySum_single_alg_exists`: arbitrary-ancilla lifting
  and single-measurement heavy-element summation using `grover_multi_find` plus `r` queries.
- `QuantumQuery.minQueryErrorStd_eq_zero_of_prob_singleton`,
  `QuantumQuery.minQueryErrorStd_heavy_plus_shellTrunc_pointwise_le`,
  `QuantumQuery.minQueryErrorStd_heavy_plus_shellTrunc_le`: reusable multi-shell BHMT and
  heavy-light combination lemmas.
-/

@[expose] public section

open scoped ENNReal

namespace QuantumQuery

/-! ### Dyadic shell decomposition and $L_p$ estimates -/

section ShellDecomposition

/-- Core component of a real value supported on `|z| ≤ 1`. -/
noncomputable def shellCore (z : ℝ) : ℝ :=
  if |z| ≤ 1 then z else 0

/-- Positive $k$-th dyadic shell component ($k \ge 1$) supported on `2^(k - 1) < z ≤ 2^k`. -/
noncomputable def shellPos (k : ℕ) (z : ℝ) : ℝ :=
  if (2 : ℝ) ^ (k - 1) < z ∧ z ≤ (2 : ℝ) ^ k then z else 0

/-- Negative $k$-th dyadic shell component ($k \ge 1$) supported on `2^(k - 1) < -z ≤ 2^k`. -/
noncomputable def shellNeg (k : ℕ) (z : ℝ) : ℝ :=
  if (2 : ℝ) ^ (k - 1) < -z ∧ -z ≤ (2 : ℝ) ^ k then -z else 0

/-- Tail component supported on `2^K < |z|`. -/
noncomputable def shellTail (K : ℕ) (z : ℝ) : ℝ :=
  if (2 : ℝ) ^ K < |z| then z else 0

theorem shellCore_def (z : ℝ) : shellCore z = if |z| ≤ 1 then z else 0 := rfl

theorem shellPos_def (k : ℕ) (z : ℝ) :
    shellPos k z = if (2 : ℝ) ^ (k - 1) < z ∧ z ≤ (2 : ℝ) ^ k then z else 0 := rfl

theorem shellNeg_def (k : ℕ) (z : ℝ) :
    shellNeg k z = if (2 : ℝ) ^ (k - 1) < -z ∧ -z ≤ (2 : ℝ) ^ k then -z else 0 := rfl

theorem shellTail_def (K : ℕ) (z : ℝ) :
    shellTail K z = if (2 : ℝ) ^ K < |z| then z else 0 := rfl

@[simp, grind =]
theorem shellCore_zero : shellCore 0 = 0 := by simp [shellCore_def]

@[simp, grind =]
theorem shellPos_zero (k : ℕ) : shellPos k 0 = 0 := by simp [shellPos_def]

@[simp, grind =]
theorem shellNeg_zero (k : ℕ) : shellNeg k 0 = 0 := by simp [shellNeg_def]

@[simp, grind =]
theorem shellTail_zero (K : ℕ) : shellTail K 0 = 0 := by
  rw [shellTail_def, abs_zero]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by positivity))

@[simp]
theorem abs_shellCore_le_one (z : ℝ) : |shellCore z| ≤ 1 := by
  rw [shellCore_def]; split_ifs with h
  · exact h
  · simp

/-- Range bound `0 ≤ shellPos k z ≤ 2 ^ k` for every `k : ℕ` and `z : ℝ`. -/
theorem shellPos_mem {k : ℕ} (z : ℝ) : 0 ≤ shellPos k z ∧ shellPos k z ≤ (2 : ℝ) ^ k := by
  rw [shellPos_def]; split_ifs with h
  · exact ⟨le_of_lt (lt_trans (by positivity) h.1), h.2⟩
  · exact ⟨le_rfl, by positivity⟩

/-- Range bound `0 ≤ shellNeg k z ≤ 2 ^ k` for every `k : ℕ` and `z : ℝ`. -/
theorem shellNeg_mem {k : ℕ} (z : ℝ) : 0 ≤ shellNeg k z ∧ shellNeg k z ≤ (2 : ℝ) ^ k := by
  rw [shellNeg_def]; split_ifs with h
  · exact ⟨le_of_lt (lt_trans (by positivity) h.1), h.2⟩
  · exact ⟨le_rfl, by positivity⟩

/-- Symmetry identity expressing negative dyadic shells via `shellPos k (-z)`. -/
theorem shellNeg_eq_shellPos_neg (k : ℕ) (z : ℝ) : shellNeg k z = shellPos k (-z) := rfl

/-- Exact pointwise dyadic shell identity: for every $K \in \mathbb{N}$ and $z \in \mathbb{R}$,
`z = shellCore z + ∑ k ∈ Finset.Icc 1 K, (shellPos k z - shellNeg k z) + shellTail K z`. -/
theorem shell_decomp_eq (K : ℕ) (z : ℝ) :
    z = shellCore z + (∑ k ∈ Finset.Icc 1 K, (shellPos k z - shellNeg k z)) + shellTail K z := by
  induction K with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, add_zero,
      shellCore_def, shellTail_def, pow_zero]
    split_ifs with h1 h2
    · linarith
    · ring
    · ring
    · linarith
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : shellTail K z =
        (shellPos (K + 1) z - shellNeg (K + 1) z) + shellTail (K + 1) z := by
      rw [shellTail_def, shellTail_def, shellPos_def, shellNeg_def]
      simp only [Nat.add_sub_cancel]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hpow_le : (2 : ℝ) ^ K < (2 : ℝ) ^ (K + 1) := by rw [pow_succ]; linarith
      by_cases hbig : (2 : ℝ) ^ (K + 1) < |z|
      · have hK : (2 : ℝ) ^ K < |z| := lt_trans hpow_le hbig
        have hnpos : ¬ ((2 : ℝ) ^ K < z ∧ z ≤ (2 : ℝ) ^ (K + 1)) := fun h ↦
          lt_irrefl _ (lt_of_lt_of_le hbig (by rw [abs_of_pos (lt_trans hpow_pos h.1)]; exact h.2))
        have hnneg : ¬ ((2 : ℝ) ^ K < -z ∧ -z ≤ (2 : ℝ) ^ (K + 1)) := fun h ↦
          lt_irrefl _ (lt_of_lt_of_le hbig (by
            rw [abs_of_neg (by linarith : z < 0)]; exact h.2))
        simp [hK, hbig, hnpos, hnneg]
      · push Not at hbig
        by_cases hmid : (2 : ℝ) ^ K < |z|
        · rcases le_or_gt 0 z with hz | hz
          · rw [abs_of_nonneg hz] at hmid hbig
            have hnpos : (2 : ℝ) ^ K < z ∧ z ≤ (2 : ℝ) ^ (K + 1) := ⟨hmid, hbig⟩
            have hnneg : ¬ ((2 : ℝ) ^ K < -z ∧ -z ≤ (2 : ℝ) ^ (K + 1)) := fun h ↦ by linarith
            simp [abs_of_nonneg hz, hmid, not_lt.mpr hbig, hnpos, hnneg]
          · rw [abs_of_neg hz] at hmid hbig
            have hnpos : ¬ ((2 : ℝ) ^ K < z ∧ z ≤ (2 : ℝ) ^ (K + 1)) := fun h ↦ by linarith
            have hnneg : (2 : ℝ) ^ K < -z ∧ -z ≤ (2 : ℝ) ^ (K + 1) := ⟨hmid, hbig⟩
            simp [abs_of_neg hz, hmid, not_lt.mpr hbig, hnpos, hnneg]
        · have hnpos : ¬ ((2 : ℝ) ^ K < z ∧ z ≤ (2 : ℝ) ^ (K + 1)) := fun h ↦
            hmid (lt_of_lt_of_le h.1 (le_abs_self z))
          have hnneg : ¬ ((2 : ℝ) ^ K < -z ∧ -z ≤ (2 : ℝ) ^ (K + 1)) := fun h ↦
            hmid (lt_of_lt_of_le h.1 (neg_le_abs z))
          simp [hmid, not_lt.mpr hbig, hnpos, hnneg]
    linarith [ih]

/-- When `|z| ≤ 2^K`, `shellTail K z = 0`. -/
theorem shellTail_eq_zero_of_abs_le {K : ℕ} {z : ℝ} (hz : |z| ≤ (2 : ℝ) ^ K) :
    shellTail K z = 0 := by
  rw [shellTail_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz)

/-- Helper: for `f ∈ discreteLpBall p` (`1 ≤ p < ⊤`),
`(Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p.toReal ≤ 1`. -/
theorem meanSum_abs_rpow_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) {f : ι → ℝ} (hf : f ∈ discreteLpBall p) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p.toReal ≤ 1 := by
  rw [mem_discreteLpBall, discreteLpNorm_of_ne_top hptop] at hf
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)) hptop
  have hbase : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p.toReal :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hf (le_of_lt hp_pos)
  rwa [Real.one_rpow, ← Real.rpow_mul hbase, one_div_mul_cancel (ne_of_gt hp_pos),
    Real.rpow_one] at hpow

/-- Tail truncation bound: for `1 ≤ p < ⊤`, `K : ℕ`, and `f ∈ discreteLpBall p`,
`|meanSum (fun x ↦ shellTail K (f x))| ≤ (2 ^ K) ^ (1 - p.toReal)`. -/
theorem abs_meanSum_shellTail_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) (K : ℕ) {f : ι → ℝ} (hf : f ∈ discreteLpBall p) :
    |meanSum (fun x ↦ shellTail K (f x))| ≤ ((2 : ℝ) ^ K) ^ (1 - p.toReal) := by
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp1
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hpt : ∀ x : ι, |shellTail K (f x)| ≤ ((2 : ℝ) ^ K) ^ (1 - p.toReal) * |f x| ^ p.toReal := by
    intro x; rw [shellTail_def]; split_ifs with hx
    · have h1 : (1 : ℝ) ≤ (|f x| / (2 : ℝ) ^ K) ^ (p.toReal - 1) :=
        Real.one_le_rpow ((one_le_div h2K_pos).mpr (le_of_lt hx)) (by linarith)
      have hfx_pos : 0 < |f x| := lt_trans h2K_pos hx
      calc |f x| = |f x| * 1 := (mul_one _).symm
        _ ≤ |f x| * (|f x| / (2 : ℝ) ^ K) ^ (p.toReal - 1) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hfx_pos)
        _ = |f x| * (|f x| ^ (p.toReal - 1) / ((2 : ℝ) ^ K) ^ (p.toReal - 1)) := by
            rw [Real.div_rpow (le_of_lt hfx_pos) (le_of_lt h2K_pos)]
        _ = (((2 : ℝ) ^ K) ^ (p.toReal - 1))⁻¹ * (|f x| ^ (1 : ℝ) * |f x| ^ (p.toReal - 1)) := by
            rw [Real.rpow_one]; ring
        _ = ((2 : ℝ) ^ K) ^ (1 - p.toReal) * |f x| ^ p.toReal := by
            rw [← Real.rpow_neg (le_of_lt h2K_pos), show -(p.toReal - 1) = 1 - p.toReal by ring,
              ← Real.rpow_add hfx_pos, show 1 + (p.toReal - 1) = p.toReal by ring]
    · simp only [abs_zero]; positivity
  rw [meanSum_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹)]
  calc (Fintype.card ι : ℝ)⁻¹ * |∑ x : ι, shellTail K (f x)|
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |shellTail K (f x)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, ((2 : ℝ) ^ K) ^ (1 - p.toReal) * |f x| ^ p.toReal :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hpt x) (by positivity)
    _ = ((2 : ℝ) ^ K) ^ (1 - p.toReal) *
          ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p.toReal) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ ((2 : ℝ) ^ K) ^ (1 - p.toReal) * 1 :=
        mul_le_mul_of_nonneg_left (meanSum_abs_rpow_le_one hp1 hptop hf) (by positivity)
    _ = ((2 : ℝ) ^ K) ^ (1 - p.toReal) := mul_one _

/-- Shell $L_p$ variance bound for positive shells ($k \ge 1$) with `1 ≤ p` under an arbitrary
normalized $L_p$ moment bound `(Fintype.card ι : ℝ)⁻¹ * ∑ x, |g x| ^ p ≤ R`:
`2 ^ k * meanSum (fun x ↦ shellPos k (g x)) ≤ R * 2 ^ p * (2 ^ k) ^ (2 - p)`. -/
theorem two_pow_mul_meanSum_shellPos_le_of_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ} (hp1 : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    {g : ι → ℝ} (hsum : (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |g x| ^ p ≤ R) :
    (2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (g x)) ≤
      R * (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ (2 - p) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ ((k - 1) + 1) := by congr 1; omega
      _ = 2 * (2 : ℝ) ^ (k - 1) := by rw [pow_succ]; ring
  have hpt : ∀ x : ι,
      (2 : ℝ) ^ k * shellPos k (g x) ≤
        (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ (2 - p) * |g x| ^ p := by
    intro x; rw [shellPos_def]; split_ifs with hx
    · have hfx_pos : 0 < g x := lt_trans (by positivity) hx.1
      have h2k_le : (2 : ℝ) ^ k ≤ 2 * |g x| := by
        rw [abs_of_pos hfx_pos, h2k_eq]; linarith [hx.1]
      have hpow_le : ((2 : ℝ) ^ k) ^ p ≤ (2 : ℝ) ^ p * |g x| ^ p := by
        calc ((2 : ℝ) ^ k) ^ p ≤ (2 * |g x|) ^ p :=
              Real.rpow_le_rpow (by positivity) h2k_le (by linarith)
          _ = (2 : ℝ) ^ p * |g x| ^ p := Real.mul_rpow (by norm_num) (abs_nonneg _)
      calc (2 : ℝ) ^ k * g x ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hx.2 (le_of_lt h2k_pos)
        _ = ((2 : ℝ) ^ k) ^ (2 - p) * ((2 : ℝ) ^ k) ^ p := by
            rw [← Real.rpow_add h2k_pos, show (2 - p) + p = (2 : ℝ) by ring, Real.rpow_two, sq]
        _ ≤ ((2 : ℝ) ^ k) ^ (2 - p) * ((2 : ℝ) ^ p * |g x| ^ p) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ (2 - p) * |g x| ^ p := by ring
    · rw [mul_zero]; positivity
  rw [meanSum_def, ← mul_assoc, mul_comm ((2 : ℝ) ^ k), mul_assoc, Finset.mul_sum]
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, (2 : ℝ) ^ k * shellPos k (g x)
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι,
          (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ (2 - p) * |g x| ^ p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hpt x) (by positivity)
    _ = (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ (2 - p) *
          ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |g x| ^ p) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ (2 - p) * R :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = R * (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ (2 - p) := by ring

/-- Shell $L_p$ variance bound for negative shells ($k \ge 1$) with `1 ≤ p` under an arbitrary
normalized $L_p$ moment bound `(Fintype.card ι : ℝ)⁻¹ * ∑ x, |g x| ^ p ≤ R`. -/
theorem two_pow_mul_meanSum_shellNeg_le_of_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ} (hp1 : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    {g : ι → ℝ} (hsum : (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |g x| ^ p ≤ R) :
    (2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (g x)) ≤
      R * (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ (2 - p) := by
  have hneg : (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |-g x| ^ p ≤ R := by simpa [abs_neg] using hsum
  simpa [shellNeg_eq_shellPos_neg] using two_pow_mul_meanSum_shellPos_le_of_sum_le hp1 hk hneg

/-- Total $L_2$ shell energy bound under `(Fintype.card ι : ℝ)⁻¹ * ∑ x, |g x| ^ 2 ≤ R`:
`∑ k ∈ Finset.Icc 1 K, 2 ^ k * (meanSum (shellPos k ∘ g) + meanSum (shellNeg k ∘ g)) ≤ 4 * R`. -/
theorem sum_two_pow_mul_meanSum_shells_l2_le_of_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) {R : ℝ} {g : ι → ℝ}
    (hsum : (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |g x| ^ 2 ≤ R) :
    ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k *
        (meanSum (fun x ↦ shellPos k (g x)) + meanSum (fun x ↦ shellNeg k (g x))) ≤ 4 * R := by
  have hpt : ∀ x : ι,
      ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (shellPos k (g x) + shellNeg k (g x)) ≤
        4 * |g x| ^ 2 := by
    intro x
    have hdisj : ∀ k ∈ Finset.Icc 1 K,
        (2 : ℝ) ^ k * (shellPos k (g x) + shellNeg k (g x)) ≤
          if (2 : ℝ) ^ (k - 1) < |g x| ∧ |g x| ≤ (2 : ℝ) ^ k then 4 * |g x| ^ 2 else 0 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        calc (2 : ℝ) ^ k = (2 : ℝ) ^ ((k - 1) + 1) := by congr 1; omega
          _ = 2 * (2 : ℝ) ^ (k - 1) := by rw [pow_succ]; ring
      rw [shellPos_def, shellNeg_def]
      split_ifs with hp hn hmid hmid hmid hmid
      · exfalso; linarith [show (0 : ℝ) < (2 : ℝ) ^ (k - 1) by positivity]
      · exfalso; linarith [show (0 : ℝ) < (2 : ℝ) ^ (k - 1) by positivity]
      · have hfx_pos : 0 < g x := lt_trans (by positivity) hp.1
        have h2k_le : (2 : ℝ) ^ k ≤ 2 * |g x| := by rw [h2k_eq]; linarith [hmid.1]
        rw [add_zero]
        calc (2 : ℝ) ^ k * g x = (2 : ℝ) ^ k * |g x| := by rw [abs_of_pos hfx_pos]
          _ ≤ (2 * |g x|) * |g x| := mul_le_mul_of_nonneg_right h2k_le (abs_nonneg _)
          _ ≤ 4 * |g x| ^ 2 := by nlinarith [sq_nonneg |g x|]
      · exfalso
        exact hmid (by rwa [abs_of_pos (lt_trans (by positivity) hp.1)])
      · have hfx_neg : g x < 0 := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (k - 1) by positivity]
        have h2k_le : (2 : ℝ) ^ k ≤ 2 * |g x| := by rw [h2k_eq]; linarith [hmid.1]
        rw [zero_add]
        calc (2 : ℝ) ^ k * (-g x) = (2 : ℝ) ^ k * |g x| := by rw [abs_of_neg hfx_neg]
          _ ≤ (2 * |g x|) * |g x| := mul_le_mul_of_nonneg_right h2k_le (abs_nonneg _)
          _ ≤ 4 * |g x| ^ 2 := by nlinarith [sq_nonneg |g x|]
      · exfalso
        exact hmid (by
          rwa [abs_of_neg (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (k - 1) by positivity])])
      · rw [add_zero, mul_zero]; positivity
      · simp
    calc ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (shellPos k (g x) + shellNeg k (g x))
        ≤ ∑ k ∈ Finset.Icc 1 K,
            (if (2 : ℝ) ^ (k - 1) < |g x| ∧ |g x| ≤ (2 : ℝ) ^ k then 4 * |g x| ^ 2 else 0) :=
          Finset.sum_le_sum hdisj
      _ ≤ 4 * |g x| ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.filter (fun k ↦ (2 : ℝ) ^ (k - 1) < |g x| ∧ |g x| ≤ (2 : ℝ) ^ k)
              (Finset.Icc 1 K)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
            by_contra hne
            rcases lt_or_gt_of_ne hne with hab | hba
            · linarith [ha.2.2, hb.2.1,
                pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : a ≤ b - 1)]
            · linarith [hb.2.2, ha.2.1,
                pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : b ≤ a - 1)]
          have hcardR :
              (((Finset.filter (fun k ↦ (2 : ℝ) ^ (k - 1) < |g x| ∧ |g x| ≤ (2 : ℝ) ^ k)
                (Finset.Icc 1 K)).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hcard
          nlinarith [sq_nonneg |g x|]
  have hrew : ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k *
        (meanSum (fun x ↦ shellPos k (g x)) + meanSum (fun x ↦ shellNeg k (g x))) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι,
        ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (shellPos k (g x) + shellNeg k (g x)) := by
    simp only [meanSum_def]
    calc ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, shellPos k (g x) +
              (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, shellNeg k (g x))
        = ∑ k ∈ Finset.Icc 1 K, (Fintype.card ι : ℝ)⁻¹ *
            ∑ x : ι, (2 : ℝ) ^ k * (shellPos k (g x) + shellNeg k (g x)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [← mul_add, ← Finset.sum_add_distrib, ← mul_assoc,
              mul_comm ((2 : ℝ) ^ k), mul_assoc, Finset.mul_sum]
      _ = (Fintype.card ι : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K,
            ∑ x : ι, (2 : ℝ) ^ k * (shellPos k (g x) + shellNeg k (g x)) :=
          (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [Finset.sum_comm]
  rw [hrew]
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι,
          ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (shellPos k (g x) + shellNeg k (g x))
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, 4 * |g x| ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hpt x) (by positivity)
    _ = 4 * ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |g x| ^ 2) := by rw [← Finset.mul_sum]; ring
    _ ≤ 4 * R := mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- Shell $L_p$ variance bound for positive shells ($k \ge 1$) on `discreteLpBall p`:
`2^k * meanSum (shellPos k ∘ f) ≤ 2^p * (2^k)^(2 - p)`. -/
theorem two_pow_mul_meanSum_shellPos_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) {k : ℕ} (hk : 1 ≤ k)
    {f : ι → ℝ} (hf : f ∈ discreteLpBall p) :
    (2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (f x)) ≤
      (2 : ℝ) ^ p.toReal * ((2 : ℝ) ^ k) ^ (2 - p.toReal) := by
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp1
  simpa using two_pow_mul_meanSum_shellPos_le_of_sum_le hp_ge1 hk
    (meanSum_abs_rpow_le_one hp1 hptop hf)

/-- Shell $L_p$ variance bound for negative shells ($k \ge 1$) on `discreteLpBall p`. -/
theorem two_pow_mul_meanSum_shellNeg_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) {k : ℕ} (hk : 1 ≤ k)
    {f : ι → ℝ} (hf : f ∈ discreteLpBall p) :
    (2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (f x)) ≤
      (2 : ℝ) ^ p.toReal * ((2 : ℝ) ^ k) ^ (2 - p.toReal) := by
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp1
  simpa using two_pow_mul_meanSum_shellNeg_le_of_sum_le hp_ge1 hk
    (meanSum_abs_rpow_le_one hp1 hptop hf)

/-- Total $L_2$ shell energy bound on `discreteLpBall 2`:
`∑ k ∈ Finset.Icc 1 K, 2^k * (meanSum (shellPos k ∘ f) + meanSum (shellNeg k ∘ f)) ≤ 4`. -/
theorem sum_two_pow_mul_meanSum_shells_l2_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) {f : ι → ℝ} (hf : f ∈ discreteLpBall 2) :
    ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k *
        (meanSum (fun x ↦ shellPos k (f x)) + meanSum (fun x ↦ shellNeg k (f x))) ≤ 4 := by
  have hsum := meanSum_abs_rpow_le_one (by norm_num : (1 : ℝ≥0∞) ≤ 2) ENNReal.ofNat_ne_top hf
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
  simpa using sum_two_pow_mul_meanSum_shells_l2_le_of_sum_le K hsum

end ShellDecomposition

/-! ### Value-map precomposition and single-shell amplitude estimation -/

section ValuePrecomp

/-- Coordinatewise value-map precomposition of a quantum query: replaces `β` by `β ∘ φ`, so
querying `f` is identical to querying `φ ∘ f` under the original query. -/
def precompValQuery {D R : Type*} (Q : QuantumQuery D R) (φ : R → R) :
    QuantumQuery D R where
  m := Q.m
  m' := Q.m'
  m'' := Q.m''
  hm := Q.hm
  Z := Q.Z
  hZ := Q.hZ
  τ := Q.τ
  β := fun r ↦ Q.β (φ r)

theorem precompValQuery_def {D R : Type*} (Q : QuantumQuery D R) (φ : R → R) :
    precompValQuery Q φ =
      { m := Q.m
        m' := Q.m'
        m'' := Q.m''
        hm := Q.hm
        Z := Q.Z
        hZ := Q.hZ
        τ := Q.τ
        β := fun r ↦ Q.β (φ r) } := rfl

@[simp, grind =]
theorem precompValQuery_m {D R : Type*} (Q : QuantumQuery D R) (φ : R → R) :
    (precompValQuery Q φ).m = Q.m := rfl

@[simp, grind =]
theorem precompValQuery_unitary {D R : Type*} (Q : QuantumQuery D R) (φ : R → R) (f : D → R) :
    (precompValQuery Q φ).unitary f = Q.unitary (fun x ↦ φ (f x)) := rfl

/-- Coordinatewise value-map precomposition of a single-measurement quantum algorithm, preserving
query count and exact output distribution on `φ ∘ f`. -/
def QuantumAlgorithm.precompVal {D R G : Type*}
    (A : QuantumAlgorithm D R G) (φ : R → R) : QuantumAlgorithm D R G where
  query := precompValQuery A.query φ
  numQueries := A.numQueries
  unitaries := A.unitaries
  initState := A.initState
  output := A.output

theorem QuantumAlgorithm.precompVal_def {D R G : Type*}
    (A : QuantumAlgorithm D R G) (φ : R → R) :
    A.precompVal φ =
      { query := precompValQuery A.query φ
        numQueries := A.numQueries
        unitaries := A.unitaries
        initState := A.initState
        output := A.output } := rfl

@[simp, grind =]
theorem QuantumAlgorithm.precompVal_query {D R G : Type*}
    (A : QuantumAlgorithm D R G) (φ : R → R) :
    (A.precompVal φ).query = precompValQuery A.query φ := rfl

@[simp, grind =]
theorem QuantumAlgorithm.precompVal_numQueries {D R G : Type*}
    (A : QuantumAlgorithm D R G) (φ : R → R) :
    (A.precompVal φ).numQueries = A.numQueries := rfl

@[simp, grind =]
theorem QuantumAlgorithm.precompVal_prob {D R G : Type*}
    (A : QuantumAlgorithm D R G) (φ : R → R) (f : D → R) (C : Set G) :
    (A.precompVal φ).prob f C = A.prob (fun x ↦ φ (f x)) C := by
  have hfinal : (A.precompVal φ).finalState f = A.finalState (fun x ↦ φ (f x)) := by
    rw [QuantumAlgorithm.finalState_def, QuantumAlgorithm.finalState_def,
      QuantumAlgorithm.evalOp_def, QuantumAlgorithm.evalOp_def,
      evalOpAux_eq_evalBlockSeq, evalOpAux_eq_evalBlockSeq]
    rfl
  classical
  rw [QuantumAlgorithm.prob_def, QuantumAlgorithm.prob_def, hfinal]
  rfl

end ValuePrecomp

/-! ### Arbitrary-ancilla lifting and adaptive heavy-element summation -/

section HeavyElementEvaluation

/-- Lift a single-measurement quantum algorithm `A` onto `extendQuery A.query d` by tensoring with
`d` untouched ancilla qubits initialized to `|0⟩`, preserving `numQueries` and exact output
probabilities. -/
noncomputable def extendAlg {D R G : Type*} (A : QuantumAlgorithm D R G) (d : ℕ) :
    QuantumAlgorithm D R G :=
  let e := extendStateEquiv A.query d
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  { query := extendQuery A.query d
    numQueries := A.numQueries
    unitaries := fun r ↦ (Φ.symm.trans (tensorRight (A.unitaries r))).trans Φ
    initState := e (A.initState, 0)
    output := fun idx ↦ A.output (e.symm idx).1 }

theorem extendAlg_def {D R G : Type*} (A : QuantumAlgorithm D R G) (d : ℕ) :
    extendAlg A d =
      let e := extendStateEquiv A.query d
      let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
      { query := extendQuery A.query d
        numQueries := A.numQueries
        unitaries := fun r ↦ (Φ.symm.trans (tensorRight (A.unitaries r))).trans Φ
        initState := e (A.initState, 0)
        output := fun idx ↦ A.output (e.symm idx).1 } := rfl

@[simp]
theorem extendAlg_query {D R G : Type*} (A : QuantumAlgorithm D R G) (d : ℕ) :
    (extendAlg A d).query = extendQuery A.query d := rfl

@[simp]
theorem extendAlg_numQueries {D R G : Type*} (A : QuantumAlgorithm D R G) (d : ℕ) :
    (extendAlg A d).numQueries = A.numQueries := rfl

@[simp]
theorem extendAlg_prob {D R G : Type*} (A : QuantumAlgorithm D R G) (d : ℕ)
    (f : D → R) (C : Set G) :
    (extendAlg A d).prob f C = A.prob f C := by
  classical
  let Qnext := (extendAlg A d).query
  let e : (Fin (2 ^ A.query.m) × Fin (2 ^ d)) ≃ Fin (2 ^ Qnext.m) := extendStateEquiv A.query d
  let Φ : EuclideanSpace ℂ (Fin (2 ^ A.query.m) × Fin (2 ^ d)) ≃ₗᵢ[ℂ] QubitHilbert Qnext.m :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hB : (Φ.trans (Qnext.unitary f)).trans Φ.symm = tensorRight (A.query.unitary f) :=
    extendQuery_unitary_conj A.query d f
  have hstage : ∀ (t : ℕ) (Ut : Fin (t + 1) → _) (v : QubitHilbert A.query.m),
      evalBlockSeq (tensorRight (A.query.unitary f)) t (fun r ↦ tensorRight (Ut r))
        (embedAncilla (0 : Fin (2 ^ d)) v) =
        embedAncilla 0 (evalBlockSeq (A.query.unitary f) t Ut v) := by
    intro t; induction t with
    | zero => intro Ut v; simp [evalBlockSeq_zero, tensorRight_embedAncilla]
    | succ m ih =>
      intro Ut v; rw [evalBlockSeq_succ, evalBlockSeq_succ]
      simp only [LinearIsometryEquiv.trans_apply]
      rw [ih (fun j ↦ Ut j.castSucc) v, tensorRight_embedAncilla, tensorRight_embedAncilla]
  have hfinal : (extendAlg A d).finalState f =
      Φ (embedAncilla (0 : Fin (2 ^ d)) (A.finalState f)) := by
    rw [(extendAlg A d).finalState_def, (extendAlg A d).evalOp_def, evalOpAux_eq_evalBlockSeq]
    change evalBlockSeq (Qnext.unitary f) A.numQueries
      (fun r ↦ (Φ.symm.trans (tensorRight (A.unitaries r))).trans Φ)
      (EuclideanSpace.single (e (A.initState, 0)) 1) = _
    rw [evalBlockSeq_conj Φ (tensorRight (A.query.unitary f)) (Qnext.unitary f) hB]
    simp only [LinearIsometryEquiv.trans_apply]
    congr 1
    have hinit : Φ.symm (EuclideanSpace.single (e (A.initState, 0)) (1 : ℂ)) =
        embedAncilla 0 (EuclideanSpace.single A.initState 1) := by
      rw [embedAncilla_single]
      dsimp only [Φ]; rw [LinearIsometryEquiv.piLpCongrLeft_symm,
        EuclideanSpace.piLpCongrLeft_single, Equiv.symm_apply_apply]
    rw [hinit, hstage, ← evalOpAux_eq_evalBlockSeq, ← A.evalOp_def, ← A.finalState_def]
  rw [(extendAlg A d).prob_def, hfinal, Finset.sum_filter,
    (Equiv.sum_comp e (fun idx ↦ if (extendAlg A d).output idx ∈ C then
      ‖(Φ (embedAncilla 0 (A.finalState f))).ofLp idx‖ ^ 2 else 0)).symm,
    Fintype.sum_prod_type, A.prob_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Fin (2 ^ d))]
  · have hΦ : (Φ (embedAncilla 0 (A.finalState f))).ofLp (e (b₁, 0)) =
        (A.finalState f).ofLp b₁ := by
      dsimp only [Φ]; rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        Equiv.symm_apply_apply]
      change @ite ℂ ((0 : Fin (2 ^ d)) = 0) (Classical.propDecidable _)
        ((A.finalState f).ofLp b₁) 0 = _
      simp
    have hout : (extendAlg A d).output (e (b₁, 0)) = A.output b₁ := by
      change A.output (e.symm (e (b₁, 0))).1 = A.output b₁; rw [Equiv.symm_apply_apply]
    rw [hΦ, hout]
  · intro b₂ _ hb₂
    have hΦ : (Φ (embedAncilla 0 (A.finalState f))).ofLp (e (b₁, b₂)) = 0 := by
      dsimp only [Φ]; rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        Equiv.symm_apply_apply]
      change @ite ℂ (b₂ = 0) (Classical.propDecidable _) ((A.finalState f).ofLp b₁) 0 = 0
      simp [hb₂]
    simp [hΦ]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Deterministic `r`-query evaluation of `φ (fun j ↦ β (f (pts j)))` on
`extendQuery Q (r * Q.m'')` whenever every `pts j` lies in the image of `Q.τ` (specifically for
`Q = iterQuery (bhmtQuery m_star t_ctrl β) L`). -/
private lemma deterministic_eval_on_extendQuery {D R G : Type*}
    (Q : QuantumQuery D R) (r : ℕ) (pts : Fin r → D)
    (hpts : ∀ j : Fin r, ∃ i : Fin (2 ^ Q.m'), ∃ hi : i ∈ Q.Z, Q.τ ⟨i, hi⟩ = pts j)
    (φ : (Fin r → Fin (2 ^ Q.m'')) → G) :
    ∃ (A : QuantumAlgorithm D R G),
      A.query = extendQuery Q (r * Q.m'') ∧
      A.numQueries = r ∧
      ∀ (f : D → R), A.prob f {φ (fun j ↦ Q.β (f (pts j)))} = 1 := by
  classical
  choose idx hidx_mem hidx_eq using hpts
  let Qext := extendQuery Q (r * Q.m'')
  let d : ℕ := r * Q.m''
  let eTuple : (Fin r → Fin (2 ^ Q.m'')) ≃ Fin (2 ^ d) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_pi]; simp [Finset.prod_const, ← pow_mul, mul_comm Q.m'' r, d])
  let eReg : Fin (2 ^ Q.m) ≃
      Fin (2 ^ Q.m') × Fin (2 ^ Q.m'') × Fin (2 ^ (Q.m - Q.m' - Q.m'')) := registerEquiv Q.hm
  let eFull : (Fin (2 ^ Q.m') × Fin (2 ^ Q.m'') × Fin (2 ^ (Q.m - Q.m' - Q.m''))) ×
      (Fin r → Fin (2 ^ Q.m'')) ≃ Fin (2 ^ Qext.m) :=
    (Equiv.prodCongr eReg.symm eTuple).trans (extendStateEquiv Q d)
  let routeReg (j : Fin r) :
      Equiv.Perm ((Fin (2 ^ Q.m') × Fin (2 ^ Q.m'') × Fin (2 ^ (Q.m - Q.m' - Q.m''))) ×
        (Fin r → Fin (2 ^ Q.m''))) :=
    { toFun := fun ⟨⟨i, x, y⟩, a⟩ ↦ ((addMod i (idx j), a j, y), Function.update a j x)
      invFun := fun ⟨⟨i, x, y⟩, a⟩ ↦ ((subMod i (idx j), a j, y), Function.update a j x)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ by ext <;> simp }
  let routePerm (j : Fin r) : Equiv.Perm (Fin (2 ^ Qext.m)) :=
    (eFull.symm.trans (routeReg j)).trans eFull
  let routeU (j : Fin r) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (routePerm j)
  have hsum1 : ∑ _ : Fin r, (1 : ℕ) = r := by simp
  let z1 : Fin (2 ^ Q.m') := ⟨0, by positivity⟩
  let z2 : Fin (2 ^ Q.m'') := ⟨0, by positivity⟩
  let z3 : Fin (2 ^ (Q.m - Q.m' - Q.m'')) := ⟨0, by positivity⟩
  let A : QuantumAlgorithm D R G := {
    query := Qext
    numQueries := r
    unitaries := fun i ↦ concatUnitariesAux r (fun _ ↦ 1)
      (fun j ↦ singleQueryUnitaries (routeU j) (routeU j).symm) (i.cast (by rw [hsum1]))
    initState := eFull ((z1, z2, z3), fun _ ↦ z2)
    output := fun s ↦ φ (eFull.symm s).2
  }
  refine ⟨A, rfl, rfl, fun f ↦ ?_⟩
  let stepPerm (j : Fin r) := ((routePerm j).trans (Qext.queryPerm f)).trans (routePerm j).symm
  have hstep : ∀ (j : Fin r) (a : Fin r → Fin (2 ^ Q.m'')), a j = z2 →
      stepPerm j (eFull ((z1, z2, z3), a)) =
        eFull ((z1, z2, z3), Function.update a j (Q.β (f (pts j)))) := by
    intro j a haj
    simp only [stepPerm, Equiv.trans_apply, routePerm, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
    dsimp only [routeReg, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    rw [show addMod z1 (idx j) = idx j from addMod_zero_left (idx j), haj]
    have hq_act : Qext.queryPerm f (eFull ((idx j, z2, z3), Function.update a j z2)) =
        eFull ((idx j, Q.β (f (pts j)), z3), Function.update a j z2) := by
      change Qext.queryPerm f (extendStateEquiv Q d
          (eReg.symm (idx j, z2, z3), eTuple (Function.update a j z2))) =
        extendStateEquiv Q d
          (eReg.symm (idx j, Q.β (f (pts j)), z3), eTuple (Function.update a j z2))
      rw [extendQuery_queryPerm_apply Q d f]
      congr 1; congr 1
      dsimp only [eReg, z2]
      rw [Q.queryPerm_apply_register_mem f (hidx_mem j), hidx_eq j, addMod_zero_left]
    rw [hq_act, Equiv.symm_apply_apply]
    simp only [subMod_self, Function.update_self, Function.update_idem, z1]
  let sFinal := eFull ((z1, z2, z3), fun j ↦ Q.β (f (pts j)))
  have hfinal : A.finalState f = EuclideanSpace.single sFinal 1 := by
    rw [A.finalState_def, A.evalOp_def]
    change evalOpAux Qext f r
      (fun i ↦ concatUnitariesAux r (fun _ ↦ 1) _ (i.cast (by rw [hsum1]))) _ = _
    rw [evalOpAux_cast Qext f hsum1.symm, evalOpAux_concatUnitariesAux,
      show (fun j : Fin r ↦ evalOpAux Qext f 1 (singleQueryUnitaries (routeU j) (routeU j).symm)) =
        fun j ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (stepPerm j) from funext fun j ↦ by
          rw [evalOpAux_singleQueryUnitaries]
          simp only [routeU, Qext.unitary_def, LinearIsometryEquiv.piLpCongrLeft_symm,
            piLpCongrLeft_trans_eq, stepPerm],
      composeFin_piLpCongrLeft, EuclideanSpace.piLpCongrLeft_single]; congr 1
    simpa only [Fin.is_lt, ↓reduceIte] using composePerm_update_fin
      (fun a ↦ eFull ((z1, z2, z3), a)) stepPerm (fun _ ↦ z2) (fun j ↦ Q.β (f (pts j)))
      hstep r le_rfl
  refine le_antisymm (A.prob_le_one f _) ?_
  rw [A.prob_def, hfinal]
  have hfilt : ({sFinal} : Finset (Fin (2 ^ Qext.m))) ⊆
      Finset.univ.filter (fun s ↦ A.output s ∈ ({φ (fun j ↦ Q.β (f (pts j)))} : Set G)) := by
    intro s hs
    simp only [Finset.mem_singleton] at hs; subst hs
    simp [A, sFinal]
  calc (1 : ℝ) = ‖(EuclideanSpace.single sFinal (1 : ℂ)).ofLp sFinal‖ ^ 2 := by
          simp [EuclideanSpace.single]
    _ = ∑ s ∈ ({sFinal} : Finset (Fin (2 ^ Qext.m))),
          ‖(EuclideanSpace.single sFinal (1 : ℂ)).ofLp s‖ ^ 2 := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hfilt fun _ _ _ ↦ sq_nonneg _

private lemma iterQuery_bhmt_tau_surj {ι R : Type*} [Fintype ι] [Nonempty ι]
    (m_star t_ctrl L : ℕ) (β : R → Fin (2 ^ m_star)) (x : ι) :
    let Q := iterQuery (bhmtQuery (ι := ι) m_star t_ctrl β) L
    ∃ i : Fin (2 ^ Q.m'), ∃ hi : i ∈ Q.Z, Q.τ ⟨i, hi⟩ = x := by
  have hiter_fields : ∀ (Q₀ : QuantumQuery ι R) (s : ℕ),
      (∃ i : Fin (2 ^ Q₀.m'), ∃ hi : i ∈ Q₀.Z, Q₀.τ ⟨i, hi⟩ = x) →
      ∃ i : Fin (2 ^ (iterQuery Q₀ s).m'), ∃ hi : i ∈ (iterQuery Q₀ s).Z,
        (iterQuery Q₀ s).τ ⟨i, hi⟩ = x := by
    intro Q₀ s; induction s with
    | zero => exact id
    | succ _ ih => exact ih
  refine hiter_fields (bhmtQuery (ι := ι) m_star t_ctrl β) L ?_
  let N := Fintype.card ι
  let k := Nat.clog 2 N
  let eι : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let r : Fin N := eι.symm x
  let eIdx : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
    finProdFinEquiv.trans (finCongr (by rw [pow_succ]))
  let i : Fin (2 ^ (k + 1)) :=
    eIdx (⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_pow_clog (by norm_num) N)⟩, 0)
  have hi : i ∈ (bhmtQuery (ι := ι) m_star t_ctrl β).Z := by
    change (eIdx.symm (eIdx _)).2 = 0 ∧ (eIdx.symm (eIdx _)).1.val < N
    rw [Equiv.symm_apply_apply]; exact ⟨rfl, r.isLt⟩
  refine ⟨i, hi, ?_⟩
  change eι ⟨(eIdx.symm (eIdx _)).1.val, hi.2⟩ = x
  have h1 : (⟨(eIdx.symm i).1.val, hi.2⟩ : Fin N) = r := by
    apply Fin.ext
    change (eIdx.symm (eIdx _)).1.val = r.val
    rw [Equiv.symm_apply_apply]
  rw [h1]; exact eι.apply_symm_apply x

private lemma iterQuery_m'' {D R : Type*} (Q : QuantumQuery D R) (L : ℕ) :
    (iterQuery Q L).m'' = Q.m'' := by
  induction L with
  | zero => rfl
  | succ _ ih => exact ih

private lemma iterQuery_β_cast {D R : Type*} (Q : QuantumQuery D R) (L : ℕ) (z : R) :
    Fin.cast (by rw [iterQuery_m'' Q L]) ((iterQuery Q L).β z) = Q.β z := by
  induction L with
  | zero => rfl
  | succ _ ih => exact ih

/-- Adaptive heavy-element exact summation algorithm: given `m_star`, `β`, predicate `P`,
value decoder `val : Fin (2 ^ m_star) → ℝ`, and sparsity cap `r`, constructs a single-measurement
algorithm using at most `2048 * ⌈√(max r 1 * N)⌉₊ + r` queries that outputs the exact heavy mean
`meanSum (fun x ↦ if P (β (f x)) then val (β (f x)) else 0)` with probability at least `7 / 8`
whenever `#{x | P (β (f x))} ≤ r`. -/
theorem heavySum_single_alg_exists {ι R : Type*} [Fintype ι] [Nonempty ι]
    (m_star : ℕ) (β : R → Fin (2 ^ m_star)) (P : Fin (2 ^ m_star) → Bool)
    (val : Fin (2 ^ m_star) → ℝ) (r : ℕ) :
    ∃ (A : QuantumAlgorithm ι R ℝ),
      A.numQueries ≤ 2048 * Nat.ceil (Real.sqrt ((max r 1 : ℝ) * Fintype.card ι)) + r ∧
      ∀ (f : ι → R),
        (Finset.univ.filter (fun x : ι ↦ P (β (f x)))).card ≤ r →
        (7 / 8 : ℝ) ≤ A.prob f {meanSum (fun x ↦ if P (β (f x)) then val (β (f x)) else 0)} := by
  classical
  let t_ctrl := Nat.clog 2 (Fintype.card ι) + 1
  rcases grover_multi_find (ι := ι) m_star β P r with ⟨L, A_G, hAG_Q, hAG_n, hAG_prob⟩
  let Q₀ := bhmtQuery (ι := ι) m_star t_ctrl β
  let Q_G := iterQuery Q₀ L
  have hQ_m'' : Q_G.m'' = m_star := iterQuery_m'' Q₀ L
  let d : ℕ := r * Q_G.m''
  let Qext := extendQuery Q_G d
  let A₁ : QuantumAlgorithm ι R (Finset ι) := extendAlg A_G d
  have hA₁_Q : A₁.query = Qext := by rw [extendAlg_query, hAG_Q]
  have hA₁_n : A₁.numQueries = A_G.numQueries := extendAlg_numQueries A_G d
  let ptsOf (E : Finset ι) : Fin r → ι := fun j ↦
    if hj : j.val < E.toList.length then E.toList[j.val] else Classical.arbitrary ι
  let φOf (E : Finset ι) (vals : Fin r → Fin (2 ^ Q_G.m'')) : ℝ :=
    (Fintype.card ι : ℝ)⁻¹ * ∑ j : Fin r,
      if j.val < E.toList.length then
        let u : Fin (2 ^ m_star) := Fin.cast (by rw [hQ_m'']) (vals j)
        if P u then val u else 0
      else 0
  have hpts_surj : ∀ (E : Finset ι) (j : Fin r),
      ∃ i : Fin (2 ^ Q_G.m'), ∃ hi : i ∈ Q_G.Z, Q_G.τ ⟨i, hi⟩ = ptsOf E j :=
    fun E j ↦ iterQuery_bhmt_tau_surj m_star t_ctrl L β (ptsOf E j)
  let A₂ (E : Finset ι) : QuantumAlgorithm ι R ℝ :=
    (deterministic_eval_on_extendQuery Q_G r (ptsOf E) (hpts_surj E) (φOf E)).choose
  have hA₂_spec : ∀ E : Finset ι,
      (A₂ E).query = Qext ∧ (A₂ E).numQueries = r ∧
      ∀ (f : ι → R), (A₂ E).prob f {φOf E (fun j ↦ Q_G.β (f (ptsOf E j)))} = 1 :=
    fun E ↦ (deterministic_eval_on_extendQuery Q_G r (ptsOf E) (hpts_surj E) (φOf E)).choose_spec
  let Acomp := composeAdaptive Qext A₁ hA₁_Q hA₁_n A₂ (fun E ↦ (hA₂_spec E).1)
    (fun E ↦ (hA₂_spec E).2.1)
  refine ⟨Acomp, ?_, fun f hcard ↦ ?_⟩
  · rw [composeAdaptive_numQueries]; exact Nat.add_le_add_right hAG_n r
  · let S : Finset ι := Finset.univ.filter (fun x : ι ↦ P (β (f x)))
    have hS_prob : (7 / 8 : ℝ) ≤ A_G.prob f {S} := (hAG_prob f).2 hcard
    have hφ_eq : φOf S (fun j ↦ Q_G.β (f (ptsOf S j))) =
        meanSum (fun x ↦ if P (β (f x)) then val (β (f x)) else 0) := by
      have hlen : S.toList.length = S.card := Finset.length_toList S
      have hlen_le : S.toList.length ≤ r := hlen.symm ▸ hcard
      have hcast_u : ∀ (j : Fin r),
          Fin.cast (by rw [hQ_m'']) (Q_G.β (f (ptsOf S j))) = β (f (ptsOf S j)) :=
        fun j ↦ iterQuery_β_cast Q₀ L (f (ptsOf S j))
      dsimp only [φOf]
      simp_rw [hcast_u]
      rw [meanSum_def]; congr 1
      let term : ι → ℝ := fun x ↦ if P (β (f x)) then val (β (f x)) else 0
      change (∑ j : Fin r, if j.val < S.toList.length then term (ptsOf S j) else 0) =
        ∑ x : ι, term x
      have hsum_fin : (∑ j : Fin r, if j.val < S.toList.length then term (ptsOf S j) else 0) =
          ∑ k : Fin S.toList.length, term (S.toList[k.val]) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hlen_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
          (fun j hj ↦ ?_)
        have hjlt : j.val < S.toList.length := (Finset.mem_filter.mp hj).2
        dsimp only [ptsOf]; simp only [hjlt, ↓reduceDIte]
      rw [hsum_fin, ← List.sum_ofFn]
      have hofFn : List.ofFn (fun k : Fin S.toList.length ↦ term (S.toList[k.val])) =
          S.toList.map term := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2; simp
      rw [hofFn, Finset.sum_map_toList]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ι ↦ P (β (f x)))]
      have hzero : ∑ x ∈ Finset.univ.filter (fun x : ι ↦ ¬ P (β (f x)) = true), term x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by dsimp [term]; simp [(Finset.mem_filter.mp hx).2]
      rw [hzero, add_zero]
    rw [composeAdaptive_prob_fintype]
    have hsingle := Finset.single_le_sum
      (f := fun E : Finset ι ↦ A₁.prob f {E} * (A₂ E).prob f
        {meanSum (fun x ↦ if P (β (f x)) then val (β (f x)) else 0)})
      (fun E _ ↦ mul_nonneg (A₁.prob_nonneg f {E}) ((A₂ E).prob_nonneg f _))
      (Finset.mem_univ S)
    have hA₂S : (A₂ S).prob f
        {meanSum (fun x ↦ if P (β (f x)) then val (β (f x)) else 0)} = 1 := by
      rw [← hφ_eq]; exact (hA₂_spec S).2.2 f
    have hA₁S : A₁.prob f {S} = A_G.prob f {S} := extendAlg_prob A_G d f {S}
    rw [hA₁S, hA₂S, mul_one] at hsingle
    exact hS_prob.trans hsingle

/-- Zero `minQueryErrorStd` when a single-measurement algorithm outputs `S f` with probability at
least `3 / 4` on `F`. -/
theorem minQueryErrorStd_eq_zero_of_prob_singleton {D R : Type*}
    {n : ℕ} {S : (D → R) → ℝ} {F : Set (D → R)}
    (A : QuantumAlgorithm D R ℝ) (hn : A.numQueries ≤ n)
    (hprob : ∀ f ∈ F, (3 / 4 : ℝ) ≤ A.prob f {S f}) :
    minQueryErrorStd n S F = 0 := by
  rw [minQueryErrorStd_def]
  apply le_antisymm _ bot_le
  refine (minQueryError_le_of_alg A hn S F (1 / 4)).trans (iSup₂_le fun f hf ↦ ?_)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  simp only [bot_eq_zero, zero_add]
  have hε : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  have hsub : ({S f} : Set ℝ) ⊆ Metric.closedBall (S f) (δ : ℝ) := by
    intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact Metric.mem_closedBall_self (le_of_lt hε)
  have h14 : 1 - (1 / 4 : ℝ) ≤ A.prob f (Metric.closedBall (S f) (δ : ℝ)) := by
    linarith [(hprob f hf).trans (A.prob_mono f hsub)]
  have hfe := A.funError_le_of_prob S f (1 / 4) hε h14
  rwa [ENNReal.ofReal_coe_nnreal] at hfe

end HeavyElementEvaluation

/-! ### Multi-shell summation combiner on `[-2^K, 2^K]` -/

section MultiShellCombiner

private lemma sum_fin_two_plus_two_mul {α : Type*} [AddCommMonoid α] (K : ℕ)
    (a0 a1 : α) (pos neg : ℕ → α) :
    (∑ ℓ : Fin (2 + 2 * K),
      if ℓ.val = 0 then a0
      else if ℓ.val = 1 then a1
      else if ℓ.val < 2 + K then pos (ℓ.val - 1)
      else neg (ℓ.val - 1 - K)) =
    a0 + a1 + (∑ k ∈ Finset.Icc 1 K, pos k) + (∑ k ∈ Finset.Icc 1 K, neg k) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ if j = 0 then a0 else if j = 1 then a1
      else if j < 2 + K then pos (j - 1) else neg (j - 1 - K))]
  have hr1 : Finset.range (2 + 2 * K) =
      insert 0 (insert 1 (Finset.Ico 2 (2 + K) ∪ Finset.Ico (2 + K) (2 + 2 * K))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hr1,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega),
    Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Ico]; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Ico] at hj1 hj2; omega)]
  have hs1 : (∑ j ∈ Finset.Ico 2 (2 + K),
      (if j = 0 then a0 else if j = 1 then a1
        else if j < 2 + K then pos (j - 1) else neg (j - 1 - K))) =
      ∑ k ∈ Finset.Icc 1 K, pos k := by
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ by
        simp only [Finset.mem_Ico] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨k + 1,
        by simp only [Finset.mem_Icc] at hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        by omega⟩)
      (fun j hj ↦ ?_)
    simp only [Finset.mem_Ico] at hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp [h0, h1, hj.2]
  have hs2 : (∑ j ∈ Finset.Ico (2 + K) (2 + 2 * K),
      (if j = 0 then a0 else if j = 1 then a1
        else if j < 2 + K then pos (j - 1) else neg (j - 1 - K))) =
      ∑ k ∈ Finset.Icc 1 K, neg k := by
    refine Finset.sum_bij (fun j _ ↦ j - 1 - K)
      (fun j hj ↦ by
        simp only [Finset.mem_Ico] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨k + 1 + K,
        by simp only [Finset.mem_Icc] at hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        by omega⟩)
      (fun j hj ↦ ?_)
    simp only [Finset.mem_Ico] at hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    have h2 : ¬ (j < 2 + K) := by omega
    simp [h0, h1, h2]
  rw [hs1, hs2]
  simp [add_assoc]

private lemma toMulti_prob_eq {D R G : Type*} (A : QuantumAlgorithm D R G)
    (f : D → R) (C : Set G) : A.toMulti.prob f C = A.prob f C := by
  classical
  rw [A.toMulti.prob_def, A.prob_def, Finset.sum_filter, Finset.sum_filter]
  let e : Fin (2 ^ A.query.m) ≃ (∀ j : Fin 1, Fin (2 ^ (A.toMulti.stageAlg j).query.m)) :=
    (Equiv.funUnique (Fin 1) (Fin (2 ^ A.query.m))).symm
  refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
  change (if A.output i ∈ C then ‖(A.finalState f).ofLp i‖ ^ 2 else 0) =
    if A.output i ∈ C then ∏ _ : Fin 1, ‖(A.finalState f).ofLp i‖ ^ 2 else 0
  simp

private lemma single_repeat_median_prob_ge {D R : Type*} {ν : ℕ} (hν : 1 ≤ ν)
    (A : QuantumAlgorithm D R ℝ) (f : D → R) (y ε : ℝ)
    (hprob : 1 - 1 / 4 ≤ A.prob f (Metric.closedBall y ε)) :
    1 - Real.exp (-(ν : ℝ) / 8) ≤
      (A.toMulti.repeat ν (realMedian ν)).prob f (Metric.closedBall y ε) := by
  classical
  let M := A.toMulti
  have hM_prob : 1 - 1 / 4 ≤ M.prob f (Metric.closedBall y ε) := by
    rwa [toMulti_prob_eq]
  let X := ∀ j : Fin M.numStages, Fin (2 ^ (M.stageAlg j).query.m)
  let Y :=
    ∀ idx : Fin (ν * M.numStages), Fin (2 ^ (M.stageAlg (finProdFinEquiv.symm idx).2).query.m)
  let e : (Fin ν → X) ≃ Y :=
    { toFun := fun xs idx ↦ xs (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      invFun := fun y r j ↦ Fin.cast (by simp) (y (finProdFinEquiv (r, j)))
      left_inv := fun xs ↦ funext fun r ↦ funext fun j ↦ Fin.ext (by
        simp only [Fin.val_cast]
        exact congrArg (fun p : Fin ν × Fin M.numStages ↦ (xs p.1 p.2).val)
          (finProdFinEquiv.symm_apply_apply (r, j)))
      right_inv := fun y ↦ funext fun idx ↦ Fin.ext (by
        simp only [Fin.val_cast]
        exact congrArg (fun i : Fin (ν * M.numStages) ↦ (y i).val)
          (finProdFinEquiv.apply_symm_apply idx)) }
  have hw : ∀ xs : Fin ν → X,
      (M.repeat ν (realMedian ν)).outcomeWeight f (e xs) =
        ∏ r : Fin ν, M.outcomeWeight f (xs r) := fun xs ↦ by
    change ∏ idx : Fin (ν * M.numStages),
      ‖((M.stageAlg (finProdFinEquiv.symm idx).2).finalState f).ofLp (e xs idx)‖ ^ 2 = _
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hidx : e xs (finProdFinEquiv (r, j)) = xs r j := by
      change xs (finProdFinEquiv.symm (finProdFinEquiv (r, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (r, j))).2 = xs r j
      rw [finProdFinEquiv.symm_apply_apply]
    change ‖((A.mapOutput (fun _ ↦ ())).finalState f).ofLp (e xs (finProdFinEquiv (r, j)))‖ ^ 2 =
      ‖((A.mapOutput (fun _ ↦ ())).finalState f).ofLp (xs r j)‖ ^ 2
    rw [hidx]
  have hpost : ∀ xs : Fin ν → X,
      (M.repeat ν (realMedian ν)).post (e xs) = realMedian ν (fun r ↦ M.post (xs r)) := fun xs ↦
    congrArg (realMedian ν) (funext fun r ↦ congrArg M.post
      (funext (congrFun (congrFun (e.left_inv xs) r))))
  let bad : X → Prop := fun x ↦ ε < |M.post x - y|
  have hp_bad : ∑ x ∈ Finset.univ.filter bad, M.outcomeWeight f x ≤ 1 / 4 := by
    rw [show ∑ x ∈ Finset.univ.filter bad, M.outcomeWeight f x =
        M.prob f (Metric.closedBall y ε)ᶜ by
      rw [M.prob_def]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext x; simp [bad, Metric.mem_closedBall, Real.dist_eq], M.prob_compl]; linarith
  have hfail : (M.repeat ν (realMedian ν)).prob f (Metric.closedBall y ε)ᶜ ≤
      Real.exp (-(ν : ℝ) / 8) := by
    rw [(M.repeat ν (realMedian ν)).prob_def, show
      ∑ a ∈ Finset.univ.filter (fun a ↦ (M.repeat ν (realMedian ν)).post a ∈
        (Metric.closedBall y ε)ᶜ), (M.repeat ν (realMedian ν)).outcomeWeight f a =
      ∑ xs ∈ Finset.univ.filter (fun xs ↦ (M.repeat ν (realMedian ν)).post (e xs) ∈
        (Metric.closedBall y ε)ᶜ), ∏ r : Fin ν, M.outcomeWeight f (xs r) by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine (Fintype.sum_equiv e _ _ fun xs ↦ ?_).symm
      split_ifs <;> simp [hw xs]]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun xs hxs ↦ ?_)
      (fun xs _ _ ↦ Finset.prod_nonneg fun r _ ↦ M.outcomeWeight_nonneg f (xs r))).trans
      (chernoff_bad_count_le ν (M.outcomeWeight f) (M.outcomeWeight_nonneg f)
        (M.sum_outcomeWeight f) bad hp_bad)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
      Metric.mem_closedBall, Real.dist_eq, not_le, hpost] at hxs ⊢
    by_contra hlt; push Not at hlt
    linarith [abs_sub_realMedian_le_of_card_lt (by omega) (fun r ↦ M.post (xs r)) y ε hlt]
  rw [(M.repeat ν (realMedian ν)).prob_compl] at hfail; linarith

private noncomputable def shellMultiSum {D R : Type*} :
    (k : ℕ) → (Fin k → MultiQuantumAlgorithm D R ℝ) → MultiQuantumAlgorithm D R ℝ
  | 0, _ => { numStages := 0, stageAlg := Fin.elim0, post := fun _ ↦ 0 }
  | k + 1, M => (shellMultiSum k (fun ℓ ↦ M ℓ.castSucc)).add (M (Fin.last k))

private lemma totalQueries_shellMultiSum {D R : Type*} :
    (k : ℕ) → (M : Fin k → MultiQuantumAlgorithm D R ℝ) →
    (shellMultiSum k M).totalQueries = ∑ ℓ : Fin k, (M ℓ).totalQueries
  | 0, _ => by simp [shellMultiSum, MultiQuantumAlgorithm.totalQueries]
  | k + 1, M => by
    rw [shellMultiSum, MultiQuantumAlgorithm.totalQueries_add,
      totalQueries_shellMultiSum k (fun ℓ ↦ M ℓ.castSucc), Fin.sum_univ_castSucc]

private lemma add_prob_closedBall_ge {D R : Type*}
    (M₁ M₂ : MultiQuantumAlgorithm D R ℝ) (f : D → R) (y₁ y₂ r₁ r₂ θ₁ θ₂ : ℝ)
    (h₁ : 1 - θ₁ ≤ M₁.prob f (Metric.closedBall y₁ r₁))
    (h₂ : 1 - θ₂ ≤ M₂.prob f (Metric.closedBall y₂ r₂)) :
    1 - (θ₁ + θ₂) ≤ (M₁.add M₂).prob f (Metric.closedBall (y₁ + y₂) (r₁ + r₂)) := by
  classical
  let C₁ := Metric.closedBall y₁ r₁
  let C₂ := Metric.closedBall y₂ r₂
  let C := Metric.closedBall (y₁ + y₂) (r₁ + r₂)
  let X₁ := ∀ j₁ : Fin M₁.numStages, Fin (2 ^ (M₁.stageAlg j₁).query.m)
  let X₂ := ∀ j₂ : Fin M₂.numStages, Fin (2 ^ (M₂.stageAlg j₂).query.m)
  let X := ∀ j : Fin (M₁.numStages + M₂.numStages), Fin (2 ^ ((M₁.add M₂).stageAlg j).query.m)
  have hcast_stage : ∀ {A B : QuantumAlgorithm D R Unit} (h : A = B) (k : Fin (2 ^ A.query.m)),
      ‖(B.finalState f).ofLp (k.cast (by rw [h]))‖ ^ 2 = ‖(A.finalState f).ofLp k‖ ^ 2 := by
    intro A B h k; subst h; rfl
  have hstg_lt : ∀ (j : Fin (M₁.numStages + M₂.numStages)) (h : j.val < M₁.numStages),
      (M₁.add M₂).stageAlg j = M₁.stageAlg ⟨j.val, h⟩ := fun j h ↦ by
    rw [M₁.stageAlg_add M₂ j]; simp only [h, ↓reduceDIte]
  have hstg_ge : ∀ (j : Fin (M₁.numStages + M₂.numStages)) (h : ¬ j.val < M₁.numStages),
      (M₁.add M₂).stageAlg j = M₂.stageAlg ⟨j.val - M₁.numStages, by omega⟩ := fun j h ↦ by
    rw [M₁.stageAlg_add M₂ j]; simp only [h, ↓reduceDIte]
  have hstg_castAdd : ∀ j₁ : Fin M₁.numStages,
      (M₁.add M₂).stageAlg (Fin.castAdd M₂.numStages j₁) = M₁.stageAlg j₁ := fun j₁ ↦ by
    simpa only [Fin.val_castAdd] using hstg_lt (Fin.castAdd M₂.numStages j₁) j₁.isLt
  have hstg_natAdd : ∀ j₂ : Fin M₂.numStages,
      (M₁.add M₂).stageAlg (Fin.natAdd M₁.numStages j₂) = M₂.stageAlg j₂ := fun j₂ ↦ by
    have hnot : ¬ (Fin.natAdd M₁.numStages j₂).val < M₁.numStages := by simp
    rw [hstg_ge _ hnot]
    exact congrArg M₂.stageAlg (Fin.ext (by simp))
  let e : X₁ × X₂ ≃ X :=
    { toFun := fun ⟨x₁, x₂⟩ j ↦
        if h : j.val < M₁.numStages then
          Fin.cast (by rw [hstg_lt j h]) (x₁ ⟨j.val, h⟩)
        else
          Fin.cast (by rw [hstg_ge j h])
            (x₂ ⟨j.val - M₁.numStages, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩)
      invFun := fun x ↦
        (fun j₁ ↦ Fin.cast (by rw [hstg_castAdd j₁]) (x (Fin.castAdd M₂.numStages j₁)),
         fun j₂ ↦ Fin.cast (by rw [hstg_natAdd j₂]) (x (Fin.natAdd M₁.numStages j₂)))
      left_inv := fun ⟨x₁, x₂⟩ ↦ Prod.ext (funext fun j₁ ↦ Fin.ext (by simp [j₁.isLt]))
        (funext fun j₂ ↦ Fin.ext (by
          have hnot : ¬ (M₁.numStages + j₂.val < M₁.numStages) := by omega
          simp only [Fin.val_cast, Fin.val_natAdd, hnot, ↓reduceDIte]
          exact congrArg (fun k ↦ (x₂ k).val) (Fin.ext (by simp))))
      right_inv := fun x ↦ funext fun j ↦ Fin.ext (by
        by_cases h : j.val < M₁.numStages <;> simp only [h, ↓reduceDIte, Fin.val_cast]
        · exact congrArg (fun k ↦ (x k).val) (Fin.ext rfl)
        · exact congrArg (fun k ↦ (x k).val) (Fin.ext (by dsimp; omega))) }
  have hw : ∀ p : X₁ × X₂, (M₁.add M₂).outcomeWeight f (e p) =
      M₁.outcomeWeight f p.1 * M₂.outcomeWeight f p.2 := fun ⟨x₁, x₂⟩ ↦ by
    change ∏ j : Fin (M₁.numStages + M₂.numStages), _ = _
    rw [Fin.prod_univ_add]; congr 1
    · refine Finset.prod_congr rfl fun j₁ _ ↦ ?_
      rw [show e (x₁, x₂) (Fin.castAdd M₂.numStages j₁) =
        Fin.cast (by rw [hstg_castAdd j₁]) (x₁ j₁) by simp [e, j₁.isLt]]
      exact hcast_stage (hstg_castAdd j₁).symm (x₁ j₁)
    · refine Finset.prod_congr rfl fun j₂ _ ↦ ?_
      have hnot : ¬ (M₁.numStages + j₂.val < M₁.numStages) := by omega
      rw [show e (x₁, x₂) (Fin.natAdd M₁.numStages j₂) =
        Fin.cast (by rw [hstg_natAdd j₂]) (x₂ j₂) from Fin.ext (by
          simp only [e, Equiv.coe_fn_mk, Fin.val_natAdd, hnot, ↓reduceDIte, Fin.val_cast]
          exact congrArg (fun k ↦ (x₂ k).val) (Fin.ext (by simp)))]
      exact hcast_stage (hstg_natAdd j₂).symm (x₂ j₂)
  have hmul : M₁.prob f C₁ * M₂.prob f C₂ ≤ (M₁.add M₂).prob f C := by
    rw [M₁.prob_def, M₂.prob_def, (M₁.add M₂).prob_def, Finset.sum_mul_sum, ← Finset.sum_product',
      show ∑ x ∈ Finset.univ.filter (fun x ↦ (M₁.add M₂).post x ∈ C),
        (M₁.add M₂).outcomeWeight f x =
      ∑ p ∈ Finset.univ.filter (fun p ↦ (M₁.add M₂).post (e p) ∈ C),
        (M₁.add M₂).outcomeWeight f (e p) by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm,
      Finset.sum_congr rfl fun p _ ↦ (hw p).symm]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ⟨x₁, x₂⟩ hp ↦ ?_)
      (fun p _ _ ↦ (M₁.add M₂).outcomeWeight_nonneg f (e p))
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hinv := e.left_inv (x₁, x₂)
    rw [show (M₁.add M₂).post (e (x₁, x₂)) = M₁.post x₁ + M₂.post x₂ from
      congrArg₂ (· + ·) (congrArg M₁.post (congrArg Prod.fst hinv))
        (congrArg M₂.post (congrArg Prod.snd hinv))]
    simp only [C₁, C₂, C, Metric.mem_closedBall, Real.dist_eq] at hp ⊢
    calc |(M₁.post x₁ + M₂.post x₂) - (y₁ + y₂)|
        = |(M₁.post x₁ - y₁) + (M₂.post x₂ - y₂)| := by ring_nf
      _ ≤ |M₁.post x₁ - y₁| + |M₂.post x₂ - y₂| := abs_add_le _ _
      _ ≤ r₁ + r₂ := add_le_add hp.1 hp.2
  have hle1 := M₁.prob_le_one f C₁
  have hle2 := M₂.prob_le_one f C₂
  exact (show 1 - (θ₁ + θ₂) ≤ M₁.prob f C₁ * M₂.prob f C₂ by nlinarith).trans hmul

private lemma prob_shellMultiSum_closedBall_ge {D R : Type*} :
    (k : ℕ) → (M : Fin k → MultiQuantumAlgorithm D R ℝ) → (f : D → R) →
    (S : Fin k → ℝ) → (r : Fin k → ℝ) → (θ : Fin k → ℝ) →
    (∀ ℓ, 1 - θ ℓ ≤ (M ℓ).prob f (Metric.closedBall (S ℓ) (r ℓ))) →
    1 - ∑ ℓ : Fin k, θ ℓ ≤
      (shellMultiSum k M).prob f (Metric.closedBall (∑ ℓ : Fin k, S ℓ) (∑ ℓ : Fin k, r ℓ))
  | 0, M, f, _, _, _, _ => by
    classical
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    rw [(shellMultiSum 0 M).prob_def, show Finset.univ.filter
        (fun x ↦ (shellMultiSum 0 M).post x ∈ Metric.closedBall (0 : ℝ) 0) = Finset.univ by
      ext x; simp [shellMultiSum], (shellMultiSum 0 M).sum_outcomeWeight f]
  | k + 1, M, f, S, r, θ, hprob => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact add_prob_closedBall_ge _ _ f _ _ _ _ _ _
      (prob_shellMultiSum_closedBall_ge k (fun ℓ ↦ M ℓ.castSucc) f
        (fun ℓ ↦ S ℓ.castSucc) (fun ℓ ↦ r ℓ.castSucc) (fun ℓ ↦ θ ℓ.castSucc)
        (fun ℓ ↦ hprob ℓ.castSucc))
      (hprob (Fin.last k))

/-- Unified multi-shell BHMT combiner with pointwise per-input shell error aggregation:
combines an exact heavy-mean algorithm `A_H` (`3 / 4 ≤ A_H.prob f {S_H f}` on `F`, repeated
`ν_H ≥ 1` times) with the core (`M_0 ≥ 1`, repeated `ν_0 ≥ 1` times) and the `2 K` signed dyadic
shells (`M k ≥ 1`, repeated `ν k ≥ 1` times) of a coordinatewise map `φ : ℝ → ℝ`.
Crucially, the shell BHMT errors are summed over `k ∈ 1..K` at each fixed input `f ∈ F` before
taking the supremum over `F`, enabling Cauchy–Schwarz across shells in the critical $p = 2$
regime as well as uniform shell bounds for $p \ne 2$. -/
theorem minQueryErrorStd_heavy_plus_shellTrunc_pointwise_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (φ : ℝ → ℝ) (F : Set (ι → ℝ)) (K : ℕ)
    (S_H : (ι → ℝ) → ℝ) (A_H : QuantumAlgorithm ι ℝ ℝ)
    (n_H ν_H M_0 ν_0 m_star : ℕ) (M ν : ℕ → ℕ) (E_sup : ℝ)
    (hAH_n : A_H.numQueries ≤ n_H)
    (hAH_prob : ∀ f ∈ F, (3 / 4 : ℝ) ≤ A_H.prob f {S_H f})
    (hνH : 1 ≤ ν_H) (hM0 : 1 ≤ M_0) (hν0 : 1 ≤ ν_0)
    (hMk : ∀ k ∈ Finset.Icc 1 K, 1 ≤ M k)
    (hνk : ∀ k ∈ Finset.Icc 1 K, 1 ≤ ν k)
    (hchern : Real.exp (-(ν_H : ℝ) / 8) + Real.exp (-(ν_0 : ℝ) / 8) +
      2 * ∑ k ∈ Finset.Icc 1 K, Real.exp (-(ν k : ℝ) / 8) ≤ 1 / 4)
    (hE_nn : 0 ≤ E_sup)
    (hE_bound : ∀ f ∈ F,
      (262 : ℝ) / (4 * M_0) +
        ∑ k ∈ Finset.Icc 1 K,
          ((2 * Real.pi *
              Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) / M k +
            Real.pi ^ 2 * (2 : ℝ) ^ k / (M k : ℝ) ^ 2 +
            (2 : ℝ) ^ k * (2 : ℝ) ^ (-(m_star : ℝ))) +
           (2 * Real.pi *
              Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x)))) / M k +
            Real.pi ^ 2 * (2 : ℝ) ^ k / (M k : ℝ) ^ 2 +
            (2 : ℝ) ^ k * (2 : ℝ) ^ (-(m_star : ℝ)))) ≤ E_sup) :
    minQueryErrorStd
      (2 * (ν_H * n_H + ν_0 * (4 * M_0) + 2 * ∑ k ∈ Finset.Icc 1 K, ν k * (4 * M k)))
      (fun f ↦ S_H f + meanSum (fun x ↦ φ (f x) - shellTail K (φ (f x)))) F ≤
      ENNReal.ofReal E_sup := by
  classical
  rcases amplitudeEstimation_nonneg_bounded (ι := ι) (B := 2) (by norm_num) M_0 hM0 (4 * M_0) with
    ⟨A₀, hA₀_n, hA₀_prob⟩
  let A_core := (A₀.precompVal (fun z ↦ shellCore (φ z) + 1)).mapOutput (fun y ↦ y - 1)
  have hAcore_prob : ∀ f : ι → ℝ,
      (3 / 4 : ℝ) ≤ A_core.prob f
        (Metric.closedBall (meanSum (fun x ↦ shellCore (φ (f x)))) ((262 : ℝ) / (4 * M_0))) := by
    intro f
    rw [QuantumAlgorithm.prob_postcomp,
      show (A₀.precompVal (fun z ↦ shellCore (φ z) + 1)).prob f _ =
        A₀.prob (fun x ↦ shellCore (φ (f x)) + 1) _ from A₀.precompVal_prob _ f _]
    let g : ι → ℝ := fun x ↦ shellCore (φ (f x)) + 1
    have hg : ∀ x, 0 ≤ g x ∧ g x ≤ 2 := fun x ↦ by
      have hx := abs_le.mp (abs_shellCore_le_one (φ (f x)))
      dsimp [g]; constructor <;> linarith
    have hmg : meanSum g = meanSum (fun x ↦ shellCore (φ (f x))) + 1 := by
      change meanSum ((fun x ↦ shellCore (φ (f x))) + fun _ ↦ (1 : ℝ)) = _
      rw [meanSum_add, meanSum_const]
    have hmg_le : meanSum g ≤ 2 := by
      rw [meanSum_def]
      have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      calc (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, g x
          ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, (2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ (hg x).2) (by positivity)
        _ = 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              inv_mul_cancel_left₀ (ne_of_gt hN)]
    have hM0_pos : (0 : ℝ) < M_0 := Nat.cast_pos.mpr hM0
    have hM0_ge1 : (1 : ℝ) ≤ M_0 := by exact_mod_cast hM0
    have h2pow : (2 : ℝ) ^ (-((4 * M_0 : ℕ) : ℝ)) ≤ 1 / (4 * (M_0 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      exact inv_anti₀ (by positivity)
        (by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := 4 * M_0)))
    have hrad : 2 * Real.pi * Real.sqrt (2 * meanSum g) / M_0 +
        Real.pi ^ 2 * 2 / (M_0 : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (-((4 * M_0 : ℕ) : ℝ)) ≤
        (262 : ℝ) / (4 * M_0) := by
      have hsq : Real.sqrt (2 * meanSum g) ≤ 2 := by
        calc Real.sqrt (2 * meanSum g) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 := Real.sqrt_sq (by norm_num)
      have h1 : 2 * Real.pi * Real.sqrt (2 * meanSum g) / M_0 ≤ 16 * Real.pi / (4 * M_0) := by
        calc 2 * Real.pi * Real.sqrt (2 * meanSum g) / M_0 ≤ 2 * Real.pi * 2 / M_0 := by gcongr
          _ = 16 * Real.pi / (4 * M_0) := by ring
      have h2 : Real.pi ^ 2 * 2 / (M_0 : ℝ) ^ 2 ≤ 8 * Real.pi ^ 2 / (4 * M_0) := by
        calc Real.pi ^ 2 * 2 / (M_0 : ℝ) ^ 2 ≤ Real.pi ^ 2 * 2 / M_0 :=
              div_le_div_of_nonneg_left (by positivity) hM0_pos (by nlinarith)
          _ = 8 * Real.pi ^ 2 / (4 * M_0) := by ring
      have h3 : 2 * (2 : ℝ) ^ (-((4 * M_0 : ℕ) : ℝ)) ≤ 2 / (4 * M_0) := by
        calc 2 * (2 : ℝ) ^ (-((4 * M_0 : ℕ) : ℝ)) ≤ 2 * (1 / (4 * (M_0 : ℝ))) :=
              mul_le_mul_of_nonneg_left h2pow (by norm_num)
          _ = 2 / (4 * M_0) := by ring
      have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_lt_d2
      have hsum_c : 16 * Real.pi / (4 * (M_0 : ℝ)) + 8 * Real.pi ^ 2 / (4 * M_0) +
          2 / (4 * M_0) ≤ 262 / (4 * M_0) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by positivity)
      linarith
    have hpre : (fun y : ℝ ↦ y - 1) ⁻¹' Metric.closedBall (meanSum (fun x ↦ shellCore (φ (f x))))
        ((262 : ℝ) / (4 * M_0)) = Metric.closedBall (meanSum g) ((262 : ℝ) / (4 * M_0)) := by
      ext y; simp only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq, hmg]
      rw [show y - 1 - meanSum (fun x ↦ shellCore (φ (f x))) =
        y - (meanSum (fun x ↦ shellCore (φ (f x))) + 1) by ring]
    rw [hpre]
    exact (hA₀_prob g hg).trans (A₀.prob_mono g (Metric.closedBall_subset_closedBall hrad))
  let M_safe (k : ℕ) : ℕ := max (M k) 1
  have hMsafe_ge1 : ∀ k, 1 ≤ M_safe k := fun k ↦ le_max_right _ _
  have hMsafe_eq : ∀ k ∈ Finset.Icc 1 K, M_safe k = M k :=
    fun k hk ↦ max_eq_left (hMk k hk)
  let A_ae (k : ℕ) : QuantumAlgorithm ι ℝ ℝ :=
    (amplitudeEstimation_nonneg_bounded (ι := ι) (B := (2 : ℝ) ^ k) (by positivity)
      (M_safe k) (hMsafe_ge1 k) m_star).choose
  have hAae_spec : ∀ k : ℕ,
      (A_ae k).numQueries ≤ 4 * M_safe k ∧
      ∀ (g : ι → ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ (2 : ℝ) ^ k) →
        (3 / 4 : ℝ) ≤ (A_ae k).prob g (Metric.closedBall (meanSum g)
          (2 * Real.pi * Real.sqrt ((2 : ℝ) ^ k * meanSum g) / M_safe k +
            Real.pi ^ 2 * (2 : ℝ) ^ k / (M_safe k : ℝ) ^ 2 +
            (2 : ℝ) ^ k * (2 : ℝ) ^ (-(m_star : ℝ)))) :=
    fun k ↦ (amplitudeEstimation_nonneg_bounded (ι := ι) (B := (2 : ℝ) ^ k) (by positivity)
      (M_safe k) (hMsafe_ge1 k) m_star).choose_spec
  let A_pos (k : ℕ) : QuantumAlgorithm ι ℝ ℝ :=
    (A_ae k).precompVal (fun z ↦ shellPos k (φ z))
  let A_neg (k : ℕ) : QuantumAlgorithm ι ℝ ℝ :=
    ((A_ae k).precompVal (fun z ↦ shellNeg k (φ z))).mapOutput Neg.neg
  let L : ℕ := 2 + 2 * K
  let alg_arr : Fin L → QuantumAlgorithm ι ℝ ℝ := fun ℓ ↦
    if ℓ.val = 0 then A_H
    else if ℓ.val = 1 then A_core
    else if ℓ.val < 2 + K then A_pos (ℓ.val - 1)
    else A_neg (ℓ.val - 1 - K)
  let ν_arr : Fin L → ℕ := fun ℓ ↦
    if ℓ.val = 0 then ν_H
    else if ℓ.val = 1 then ν_0
    else if ℓ.val < 2 + K then ν (ℓ.val - 1)
    else ν (ℓ.val - 1 - K)
  let M_rep : Fin L → MultiQuantumAlgorithm ι ℝ ℝ := fun ℓ ↦
    (alg_arr ℓ).toMulti.repeat (ν_arr ℓ) (realMedian (ν_arr ℓ))
  let Mtot : MultiQuantumAlgorithm ι ℝ ℝ := shellMultiSum L M_rep
  have hq_le : Mtot.totalQueries ≤
      ν_H * n_H + ν_0 * (4 * M_0) + 2 * ∑ k ∈ Finset.Icc 1 K, ν k * (4 * M k) := by
    rw [totalQueries_shellMultiSum]
    have h1 : ∀ ℓ : Fin L, (M_rep ℓ).totalQueries ≤
        if ℓ.val = 0 then ν_H * n_H
        else if ℓ.val = 1 then ν_0 * (4 * M_0)
        else if ℓ.val < 2 + K then ν (ℓ.val - 1) * (4 * M (ℓ.val - 1))
        else ν (ℓ.val - 1 - K) * (4 * M (ℓ.val - 1 - K)) := by
      intro ℓ
      dsimp only [M_rep, alg_arr, ν_arr]
      rw [MultiQuantumAlgorithm.totalQueries_repeat, QuantumAlgorithm.toMulti_totalQueries]
      split_ifs with h0 h1 hlt
      · exact Nat.mul_le_mul_left _ hAH_n
      · exact Nat.mul_le_mul_left _ hA₀_n
      · have hk : ℓ.val - 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hq := (hAae_spec (ℓ.val - 1)).1
        rw [hMsafe_eq _ hk] at hq
        exact Nat.mul_le_mul_left _ hq
      · have hk : ℓ.val - 1 - K ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hq := (hAae_spec (ℓ.val - 1 - K)).1
        rw [hMsafe_eq _ hk] at hq
        exact Nat.mul_le_mul_left _ hq
    calc ∑ ℓ : Fin L, (M_rep ℓ).totalQueries
        ≤ ∑ ℓ : Fin L,
            (if ℓ.val = 0 then ν_H * n_H
             else if ℓ.val = 1 then ν_0 * (4 * M_0)
             else if ℓ.val < 2 + K then ν (ℓ.val - 1) * (4 * M (ℓ.val - 1))
             else ν (ℓ.val - 1 - K) * (4 * M (ℓ.val - 1 - K))) :=
          Finset.sum_le_sum fun ℓ _ ↦ h1 ℓ
      _ = ν_H * n_H + ν_0 * (4 * M_0) + 2 * ∑ k ∈ Finset.Icc 1 K, ν k * (4 * M k) := by
          have hs := sum_fin_two_plus_two_mul K (ν_H * n_H) (ν_0 * (4 * M_0))
            (fun k ↦ ν k * (4 * M k)) (fun k ↦ ν k * (4 * M k))
          change (∑ ℓ : Fin (2 + 2 * K), _) = _
          rw [hs]; omega
  rw [minQueryErrorStd_def]
  refine (minQueryError_two_mul_le_multiMinQueryError _ _ F (1 / 4)).trans ?_
  refine (iInf₂_le Mtot hq_le).trans (iSup₂_le fun f hf ↦ ?_)
  refine ENNReal.le_of_forall_pos_le_add fun δ_pos hδ_pos _ ↦ ?_
  have hδR : (0 : ℝ) < (δ_pos : ℝ) := NNReal.coe_pos.mpr hδ_pos
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hE_nn (le_of_lt hδR)]
  apply Mtot.funError_le_of_prob _ f (1 / 4) (by positivity)
  let S_arr : Fin L → ℝ := fun ℓ ↦
    if ℓ.val = 0 then S_H f
    else if ℓ.val = 1 then meanSum (fun x ↦ shellCore (φ (f x)))
    else if ℓ.val < 2 + K then meanSum (fun x ↦ shellPos (ℓ.val - 1) (φ (f x)))
    else -meanSum (fun x ↦ shellNeg (ℓ.val - 1 - K) (φ (f x)))
  let errPos (k : ℕ) : ℝ :=
    2 * Real.pi * Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) / M k +
      Real.pi ^ 2 * (2 : ℝ) ^ k / (M k : ℝ) ^ 2 + (2 : ℝ) ^ k * (2 : ℝ) ^ (-(m_star : ℝ))
  let errNeg (k : ℕ) : ℝ :=
    2 * Real.pi * Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x)))) / M k +
      Real.pi ^ 2 * (2 : ℝ) ^ k / (M k : ℝ) ^ 2 + (2 : ℝ) ^ k * (2 : ℝ) ^ (-(m_star : ℝ))
  let r_arr : Fin L → ℝ := fun ℓ ↦
    if ℓ.val = 0 then 0
    else if ℓ.val = 1 then (262 : ℝ) / (4 * M_0)
    else if ℓ.val < 2 + K then errPos (ℓ.val - 1)
    else errNeg (ℓ.val - 1 - K)
  have hprob_each : ∀ ℓ : Fin L,
      1 - Real.exp (-(ν_arr ℓ : ℝ) / 8) ≤
        (M_rep ℓ).prob f (Metric.closedBall (S_arr ℓ) (r_arr ℓ)) := by
    intro ℓ
    have hν_ge1 : 1 ≤ ν_arr ℓ := by
      dsimp only [ν_arr]; split_ifs with h0 h1 hlt
      · exact hνH
      · exact hν0
      · exact hνk _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · exact hνk _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    refine single_repeat_median_prob_ge hν_ge1 (alg_arr ℓ) f (S_arr ℓ) (r_arr ℓ) ?_
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
    dsimp only [alg_arr, S_arr, r_arr]
    split_ifs with h0 h1 hlt
    · have hsub : ({S_H f} : Set ℝ) ⊆ Metric.closedBall (S_H f) 0 := by
        intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact Metric.mem_closedBall_self le_rfl
      exact (hAH_prob f hf).trans (A_H.prob_mono f hsub)
    · exact hAcore_prob f
    · have hk : ℓ.val - 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      dsimp only [A_pos, errPos]
      rw [QuantumAlgorithm.precompVal_prob, ← hMsafe_eq _ hk]
      exact (hAae_spec (ℓ.val - 1)).2 _ fun x ↦ shellPos_mem (φ (f x))
    · have hk : ℓ.val - 1 - K ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hpre : ∀ rad : ℝ,
          Neg.neg ⁻¹' Metric.closedBall
              (-meanSum (fun x ↦ shellNeg (ℓ.val - 1 - K) (φ (f x)))) rad =
            Metric.closedBall (meanSum (fun x ↦ shellNeg (ℓ.val - 1 - K) (φ (f x)))) rad := by
        intro rad; ext y; simp only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq]
        rw [show -y - -meanSum (fun x ↦ shellNeg (ℓ.val - 1 - K) (φ (f x))) =
          -(y - meanSum (fun x ↦ shellNeg (ℓ.val - 1 - K) (φ (f x)))) by ring, abs_neg]
      dsimp only [A_neg, errNeg]
      rw [QuantumAlgorithm.prob_postcomp, QuantumAlgorithm.precompVal_prob, hpre, ← hMsafe_eq _ hk]
      exact (hAae_spec (ℓ.val - 1 - K)).2 _ fun x ↦ shellNeg_mem (φ (f x))
  have hchern_arr : ∑ ℓ : Fin L, Real.exp (-(ν_arr ℓ : ℝ) / 8) ≤ 1 / 4 := by
    have heq : (∑ ℓ : Fin L, Real.exp (-(ν_arr ℓ : ℝ) / 8)) =
        Real.exp (-(ν_H : ℝ) / 8) + Real.exp (-(ν_0 : ℝ) / 8) +
          (∑ k ∈ Finset.Icc 1 K, Real.exp (-(ν k : ℝ) / 8)) +
          (∑ k ∈ Finset.Icc 1 K, Real.exp (-(ν k : ℝ) / 8)) := by
      convert sum_fin_two_plus_two_mul K (Real.exp (-(ν_H : ℝ) / 8)) (Real.exp (-(ν_0 : ℝ) / 8))
        (fun k ↦ Real.exp (-(ν k : ℝ) / 8)) (fun k ↦ Real.exp (-(ν k : ℝ) / 8)) using 2 with ℓ
      dsimp only [ν_arr]; split_ifs <;> rfl
    rw [heq]; linarith
  have hS_eq : ∑ ℓ : Fin L, S_arr ℓ =
      S_H f + meanSum (fun x ↦ φ (f x) - shellTail K (φ (f x))) := by
    have h1 := sum_fin_two_plus_two_mul K (S_H f) (meanSum (fun x ↦ shellCore (φ (f x))))
      (fun k ↦ meanSum (fun x ↦ shellPos k (φ (f x))))
      (fun k ↦ -meanSum (fun x ↦ shellNeg k (φ (f x))))
    change (∑ ℓ : Fin (2 + 2 * K), _) = _
    rw [h1]
    have hpt_eq : (fun x : ι ↦ φ (f x) - shellTail K (φ (f x))) =
        fun x ↦ shellCore (φ (f x)) +
          ∑ k ∈ Finset.Icc 1 K, (shellPos k (φ (f x)) - shellNeg k (φ (f x))) := by
      funext x; linarith [shell_decomp_eq K (φ (f x))]
    rw [hpt_eq]
    have hmean_lin : meanSum (fun x : ι ↦ shellCore (φ (f x)) +
          ∑ k ∈ Finset.Icc 1 K, (shellPos k (φ (f x)) - shellNeg k (φ (f x)))) =
        meanSum (fun x ↦ shellCore (φ (f x))) +
          (∑ k ∈ Finset.Icc 1 K, meanSum (fun x ↦ shellPos k (φ (f x))) +
            ∑ k ∈ Finset.Icc 1 K, -meanSum (fun x ↦ shellNeg k (φ (f x)))) := by
      simp only [meanSum_def, Finset.sum_add_distrib, mul_add]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      ring
    rw [hmean_lin]; ring
  have hr_le : ∑ ℓ : Fin L, r_arr ℓ ≤ E_sup + (δ_pos : ℝ) := by
    have hr_eq := sum_fin_two_plus_two_mul K (0 : ℝ) ((262 : ℝ) / (4 * M_0)) errPos errNeg
    have hr_sum : ∑ ℓ : Fin L, r_arr ℓ =
        (262 : ℝ) / (4 * M_0) + ∑ k ∈ Finset.Icc 1 K, (errPos k + errNeg k) := by
      change (∑ ℓ : Fin (2 + 2 * K), _) = _
      rw [hr_eq, zero_add, add_assoc, ← Finset.sum_add_distrib]
    rw [hr_sum]
    linarith [hE_bound f hf]
  have hprob_sum := prob_shellMultiSum_closedBall_ge L M_rep f S_arr r_arr
    (fun ℓ ↦ Real.exp (-(ν_arr ℓ : ℝ) / 8)) hprob_each
  rw [hS_eq] at hprob_sum
  have h14 : 1 - (1 / 4 : ℝ) ≤ Mtot.prob f
      (Metric.closedBall (S_H f + meanSum (fun x ↦ φ (f x) - shellTail K (φ (f x))))
        (∑ ℓ : Fin L, r_arr ℓ)) := by linarith
  exact h14.trans (Mtot.prob_mono f (Metric.closedBall_subset_closedBall hr_le))

/-- Uniform-variance specialization of `minQueryErrorStd_heavy_plus_shellTrunc_pointwise_le`
when `2^k * meanSum (shellPos k ∘ φ ∘ f) ≤ V k` and `2^k * meanSum (shellNeg k ∘ φ ∘ f) ≤ V k`
uniformly on `F`. -/
theorem minQueryErrorStd_heavy_plus_shellTrunc_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (φ : ℝ → ℝ) (F : Set (ι → ℝ)) (K : ℕ)
    (S_H : (ι → ℝ) → ℝ) (A_H : QuantumAlgorithm ι ℝ ℝ)
    (n_H ν_H M_0 ν_0 m_star : ℕ) (M ν : ℕ → ℕ) (V : ℕ → ℝ)
    (hAH_n : A_H.numQueries ≤ n_H)
    (hAH_prob : ∀ f ∈ F, (3 / 4 : ℝ) ≤ A_H.prob f {S_H f})
    (hνH : 1 ≤ ν_H) (hM0 : 1 ≤ M_0) (hν0 : 1 ≤ ν_0)
    (hMk : ∀ k ∈ Finset.Icc 1 K, 1 ≤ M k)
    (hνk : ∀ k ∈ Finset.Icc 1 K, 1 ≤ ν k)
    (hV_pos : ∀ k ∈ Finset.Icc 1 K, ∀ f ∈ F,
      (2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x))) ≤ V k)
    (hV_neg : ∀ k ∈ Finset.Icc 1 K, ∀ f ∈ F,
      (2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x))) ≤ V k)
    (hchern : Real.exp (-(ν_H : ℝ) / 8) + Real.exp (-(ν_0 : ℝ) / 8) +
      2 * ∑ k ∈ Finset.Icc 1 K, Real.exp (-(ν k : ℝ) / 8) ≤ 1 / 4) :
    minQueryErrorStd
      (2 * (ν_H * n_H + ν_0 * (4 * M_0) + 2 * ∑ k ∈ Finset.Icc 1 K, ν k * (4 * M k)))
      (fun f ↦ S_H f + meanSum (fun x ↦ φ (f x) - shellTail K (φ (f x)))) F ≤
      ENNReal.ofReal ((262 : ℝ) / (4 * M_0) +
        2 * ∑ k ∈ Finset.Icc 1 K,
          (2 * Real.pi * Real.sqrt (V k) / M k +
            Real.pi ^ 2 * (2 : ℝ) ^ k / (M k : ℝ) ^ 2 +
            (2 : ℝ) ^ k * (2 : ℝ) ^ (-(m_star : ℝ)))) := by
  refine minQueryErrorStd_heavy_plus_shellTrunc_pointwise_le φ F K S_H A_H n_H ν_H M_0 ν_0 m_star
    M ν _ hAH_n hAH_prob hνH hM0 hν0 hMk hνk hchern (by positivity) fun f hf ↦ ?_
  have hsum : ∑ k ∈ Finset.Icc 1 K,
      ((2 * Real.pi *
          Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) / M k +
        Real.pi ^ 2 * (2 : ℝ) ^ k / (M k : ℝ) ^ 2 +
        (2 : ℝ) ^ k * (2 : ℝ) ^ (-(m_star : ℝ))) +
       (2 * Real.pi *
          Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x)))) / M k +
        Real.pi ^ 2 * (2 : ℝ) ^ k / (M k : ℝ) ^ 2 +
        (2 : ℝ) ^ k * (2 : ℝ) ^ (-(m_star : ℝ)))) ≤
      ∑ k ∈ Finset.Icc 1 K, 2 *
        (2 * Real.pi * Real.sqrt (V k) / M k +
          Real.pi ^ 2 * (2 : ℝ) ^ k / (M k : ℝ) ^ 2 +
          (2 : ℝ) ^ k * (2 : ℝ) ^ (-(m_star : ℝ))) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hsp := Real.sqrt_le_sqrt (hV_pos k hk f hf)
    have hsn := Real.sqrt_le_sqrt (hV_neg k hk f hf)
    have h1 : 2 * Real.pi *
        Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) / M k ≤
        2 * Real.pi * Real.sqrt (V k) / M k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsp (by positivity)) (by positivity)
    have h2 : 2 * Real.pi *
        Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x)))) / M k ≤
        2 * Real.pi * Real.sqrt (V k) / M k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsn (by positivity)) (by positivity)
    linarith
  rw [← Finset.mul_sum] at hsum
  linarith

end MultiShellCombiner

end QuantumQuery

end

