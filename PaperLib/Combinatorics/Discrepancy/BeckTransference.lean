/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Discrepancy.IteratedThinning
public import PaperLib.Combinatorics.Discrepancy.SetSystem

/-!
# Beck Transference and Cardinality-Controlled Thinning

This module formalizes expected-cardinality identities for independent Bernoulli subset measures,
deterministic and cardinality-controlled vector thinning, and Beck transference from Bernoulli
subset balancing to partial vector colorings:

1. **Expected cardinality of `Discrepancy.bernoulliSubsetMeasure`**: under the independent
   Bernoulli($p$) subset measure on $\mathrm{Finset}\,(\mathrm{Fin}\,N)$ ($0 \le p \le 1$), the
   expected subset size is $N p$, specializing at $p = 2^{-k}$ and $N = n \cdot 2^k$ to $n$.
2. **Deterministic and cardinality-controlled thinning**: assuming
   `Discrepancy.OnlineFisherPartialColoring`, extracts a deterministic subset
   $Q \subseteq \mathrm{Fin}\,(n \cdot 2^k)$ whose average $\frac{1}{n}\sum_{i \in Q} v_i$
   approximates the global average $\frac{1}{N}\sum_{i \in \mathrm{Fin}\,N} v_i$ within
   $(C_{\mathrm{thin}}/n)(k/\delta + \log(2n))$ in $\ell_\infty$; lifting $v_i \in \mathbb{R}^D$
   to $\tilde{v}_i = \frac{1}{\sqrt{2}}(v_i, 1) \in \mathbb{R}^{D+1}$ simultaneously controls
   $\bigl||Q| - n\bigr| \le \sqrt{2}\,C_{\mathrm{thin}}(k/\delta + \log(2n))$.
3. **Beck transference**: combines the expected overlap bound $\mathbb{E}|Q \cap S| \ge
   n(1 - \delta')$ and expected size $\mathbb{E}|S| = n$ at $\delta' = \delta^2 / 2^{k+2}$ to
   extract a pair $(S, Q)$ with $|S \setminus Q| \le n\delta$ and $|Q \cap S| \ge n(1 - \delta)$,
   transferring any $B$-bounded $\pm 1$ balancing of Bernoulli($2^{-k}$) subsets into a partial
   coloring $\chi \in \{-1, 0, 1\}^{\mathrm{Fin}\,N}$ supported on $Q$ that colors at least
   $n(1 - \delta)$ vectors with $\ell_\infty$ discrepancy at most $B + n\delta$ (including the
   $2^k$-fold replication of $n$ input vectors $u_0, \dots, u_{n-1}$).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with deterministic thinning and Beck transference stated conditionally on
`Discrepancy.OnlineFisherPartialColoring`.

## Main results

* `PaperLib.Discrepancy.bernoulliSubsetMeasure_expected_card`,
  `PaperLib.Discrepancy.bernoulliSubsetMeasure_expected_card_half_pow`: expected subset size under
  `Discrepancy.bernoulliSubsetMeasure`.
* `PaperLib.Discrepancy.exists_iteratedThinning_subset_zero`,
  `PaperLib.Discrepancy.exists_iteratedThinning_subset`,
  `PaperLib.Discrepancy.exists_card_controlled_thinning_subset`: deterministic mean-preserving
  thinning and cardinality-controlled thinning subsets.
* `PaperLib.Discrepancy.exists_iteratedThinning_pair`,
  `PaperLib.Discrepancy.beck_transference_partial_coloring`,
  `PaperLib.Discrepancy.beck_transference_replicated_partial_coloring`: Beck transference from
  Bernoulli subset balancing to partial sign vectors supported on a thinning subset.

## References

* J. Beck (1981), *Roth's estimate of the discrepancy of integer sequences is nearly sharp*,
  Combinatorica 1(4), 319–325, doi:10.1007/BF02579452.
* J. Beck (1981), *Balanced two-colorings of finite sets in the square I*, Combinatorica 1(4),
  327–335, doi:10.1007/BF02579453.
* W. Banaszczyk (1998), *Balancing vectors and Gaussian measures of $n$-dimensional convex bodies*,
  Random Structures & Algorithms 12(4), 351–360,
  doi:10.1002/(SICI)1098-2418(199807)12:4<351::AID-RSA3>3.0.CO;2-S.
* J. Matoušek (1999), *Geometric Discrepancy*, Algorithms and Combinatorics, Springer,
  doi:10.1007/978-3-642-03942-3.
* R. Vershynin (2018), *High-Dimensional Probability*, Cambridge University Press,
  doi:10.1017/9781108231596.

## Tags

discrepancy, Beck transference, iterated thinning, Bernoulli subset measure, partial coloring
-/

public section

open MeasureTheory ProbabilityTheory Real Set Discrepancy
open scoped ENNReal NNReal

namespace PaperLib.Discrepancy

/-! ### Finite Discrete Measure Helpers -/

section FiniteMeasureHelpers

private lemma compProd_singleton_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] (a : α) (b : β) :
    (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private lemma compProd_real_singleton_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] (a : α) (b : β) :
    (μ ⊗ₘ κ).real {(a, b)} = μ.real {a} * (κ a).real {b} := by
  simp [measureReal_def, compProd_singleton_apply, ENNReal.toReal_mul]

private lemma abs_units_int_cast_real (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

end FiniteMeasureHelpers

/-! ### Section 1: Expected Cardinality of Bernoulli Subset Measures -/

section BernoulliExpectedCard

/-- Under `Discrepancy.bernoulliSubsetMeasure` with parameter $p \in [0, 1]$, the expected
cardinality of a random subset $S \subseteq \mathrm{Fin}\,N$ is $N p$. -/
theorem bernoulliSubsetMeasure_expected_card {N : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∫ S : Finset (Fin N), (S.card : ℝ) ∂(bernoulliSubsetMeasure N p) = (N : ℝ) * p := by
  classical
  rw [integral_fintype Integrable.of_finite]
  have hcard_sum :
      ∀ S : Finset (Fin N),
        (S.card : ℝ) = ∑ i : Fin N, if i ∈ S then (1 : ℝ) else 0 := by
    intro S
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    have hfilt :
        (∑ _i ∈ S, ((1 : ℕ) : ℝ)) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ i ∈ S), (1 : ℝ) := by
      refine Finset.sum_congr ?_ fun _ _ ↦ by simp
      ext i; simp
    rw [hfilt, Finset.sum_filter]
  simp_rw [smul_eq_mul, hcard_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord :
      ∀ i : Fin N,
        (∑ S : Finset (Fin N),
          (bernoulliSubsetMeasure N p).real {S} * (if i ∈ S then (1 : ℝ) else 0)) = p := by
    intro i
    calc
      (∑ S : Finset (Fin N),
          (bernoulliSubsetMeasure N p).real {S} * (if i ∈ S then (1 : ℝ) else 0)) =
        ∑ S : Finset (Fin N), if i ∈ S then (bernoulliSubsetMeasure N p).real {S} else 0 :=
          Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
      _ = (bernoulliSubsetMeasure N p).real {S : Finset (Fin N) | i ∈ S} := by
          rw [← Finset.sum_filter, MeasureTheory.sum_measureReal_singleton]
          simp
      _ = p := bernoulliSubsetMeasure_real_mem hp₀ hp₁ i
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- At $p = 2^{-k}$ and $N = n \cdot 2^k$, the expected cardinality of a random subset under
`Discrepancy.bernoulliSubsetMeasure` equals $n$. -/
theorem bernoulliSubsetMeasure_expected_card_half_pow (n k : ℕ) :
    ∫ S : Finset (Fin (n * 2 ^ k)), (S.card : ℝ)
        ∂(bernoulliSubsetMeasure (n * 2 ^ k) ((1 / 2 : ℝ) ^ k)) =
      (n : ℝ) := by
  have hp₀ : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
  have hp₁ : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [bernoulliSubsetMeasure_expected_card hp₀ hp₁, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    one_div_pow, mul_assoc, mul_one_div_cancel (pow_ne_zero k two_ne_zero), mul_one]

end BernoulliExpectedCard

/-! ### Section 2: Deterministic and Cardinality-Controlled Thinning -/

section DeterministicThinning

/-- Base-case ($k = 0$) deterministic thinning: taking $Q = \mathrm{Finset.univ}$ gives exact
equality of averages. -/
theorem exists_iteratedThinning_subset_zero {n D : ℕ}
    (v : Fin (n * 2 ^ 0) → EuclideanSpace ℝ (Fin D)) :
    ∃ Q : Finset (Fin (n * 2 ^ 0)),
      ∀ j : Fin D,
        |(1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
          (1 / ((n * 2 ^ 0 : ℕ) : ℝ)) * ∑ i : Fin (n * 2 ^ 0), v i j| = 0 := by
  refine ⟨Finset.univ, fun j ↦ ?_⟩
  simp only [pow_zero, mul_one, abs_eq_zero, sub_self]

/-- Assuming `Discrepancy.OnlineFisherPartialColoring`, deterministic iterated thinning extracts a
subset $Q \subseteq \mathrm{Fin}\,(n \cdot 2^k)$ whose vector average approximates the global
average within $(C_{\mathrm{thin}} / n)(k / \delta + \log(2n))$ in $\ell_\infty$. -/
theorem exists_iteratedThinning_subset (hfisher : OnlineFisherPartialColoring)
    {n k D : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (v : Fin (n * 2 ^ k) → EuclideanSpace ℝ (Fin D)) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ Q : Finset (Fin (n * 2 ^ k)),
      ∀ j : Fin D,
        |(1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
          (1 / ((n * 2 ^ k : ℕ) : ℝ)) * ∑ i : Fin (n * 2 ^ k), v i j| ≤
            (iteratedThinningConst / (n : ℝ)) * ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by
  obtain ⟨κ, hmarkov, _, hae⟩ :=
    exists_iteratedThinning_kernel hfisher hn hδ₀ hδ₁ (v := v) hv
  have : IsProbabilityMeasure (κ Finset.univ) := hmarkov.isProbabilityMeasure Finset.univ
  obtain ⟨Q, hQ⟩ := (hae Finset.univ).exists
  exact ⟨Q, hQ⟩

private noncomputable def liftWithConstantCoord {N D : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    EuclideanSpace ℝ (Fin (D + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun j : Fin D ↦ (1 / Real.sqrt 2) * v i j) (1 / Real.sqrt 2))

private lemma liftWithConstantCoord_castSucc {N D : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) (j : Fin D) :
    liftWithConstantCoord v i j.castSucc = (1 / Real.sqrt 2) * v i j := by
  simp [liftWithConstantCoord]

private lemma liftWithConstantCoord_last {N D : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    liftWithConstantCoord v i (Fin.last D) = 1 / Real.sqrt 2 := by
  simp [liftWithConstantCoord]

private lemma norm_liftWithConstantCoord_le_one {N D : ℕ}
    {v : Fin N → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin N, ‖v i‖ ≤ 1) (i : Fin N) :
    ‖liftWithConstantCoord v i‖ ≤ 1 := by
  have hsq : ‖liftWithConstantCoord v i‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have h1 :
        ∑ j : Fin D, ‖liftWithConstantCoord v i j.castSucc‖ ^ 2 =
          (1 / 2 : ℝ) * ‖v i‖ ^ 2 := by
      simp_rw [liftWithConstantCoord_castSucc, Real.norm_eq_abs, sq_abs, mul_pow,
        one_div_pow, Real.sq_sqrt zero_le_two, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq,
        Real.norm_eq_abs, sq_abs]
    have h2 : ‖liftWithConstantCoord v i (Fin.last D)‖ ^ 2 = 1 / 2 := by
      rw [liftWithConstantCoord_last, Real.norm_eq_abs, sq_abs, one_div_pow,
        Real.sq_sqrt zero_le_two]
    rw [h1, h2]
    have hv_sq : ‖v i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (v i), hv i]
    linarith
  nlinarith [norm_nonneg (liftWithConstantCoord v i)]

/-- Lifting $v_i \in \mathbb{R}^D$ to
$\tilde{v}_i = \frac{1}{\sqrt{2}}(v_i, 1) \in \mathbb{R}^{D+1}$ yields a deterministic thinning
subset $Q \subseteq \mathrm{Fin}\,(n \cdot 2^k)$ that simultaneously approximates the global vector
average in $\ell_\infty$ and controls the deviation $\bigl||Q| - n\bigr|$ within
$\sqrt{2}\,C_{\mathrm{thin}}(k/\delta + \log(2n))$. -/
theorem exists_card_controlled_thinning_subset (hfisher : OnlineFisherPartialColoring)
    {n k D : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (v : Fin (n * 2 ^ k) → EuclideanSpace ℝ (Fin D)) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ Q : Finset (Fin (n * 2 ^ k)),
      (∀ j : Fin D,
        |(1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
          (1 / ((n * 2 ^ k : ℕ) : ℝ)) * ∑ i : Fin (n * 2 ^ k), v i j| ≤
            (Real.sqrt 2 * iteratedThinningConst / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))) ∧
      |(Q.card : ℝ) - (n : ℝ)| ≤
        Real.sqrt 2 * iteratedThinningConst * ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by
  let N := n * 2 ^ k
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < ((N : ℕ) : ℝ) := by dsimp only [N]; positivity
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  obtain ⟨Q, hQ⟩ :=
    exists_iteratedThinning_subset hfisher hn hδ₀ hδ₁ (liftWithConstantCoord v)
      (norm_liftWithConstantCoord_le_one hv)
  refine ⟨Q, fun j ↦ ?_, ?_⟩
  · -- Coordinate `j.castSucc`: rescale by `√2` to recover the mean-approximation bound.
    have hj := hQ j.castSucc
    simp_rw [liftWithConstantCoord_castSucc] at hj
    have hfactor :
        |(1 / (n : ℝ)) * ∑ i ∈ Q, (1 / Real.sqrt 2) * v i j -
          (1 / ((N : ℕ) : ℝ)) * ∑ i : Fin N, (1 / Real.sqrt 2) * v i j| =
          (1 / Real.sqrt 2) *
            |(1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
              (1 / ((N : ℕ) : ℝ)) * ∑ i : Fin N, v i j| := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hsub :
          (1 / (n : ℝ)) * ((1 / Real.sqrt 2) * ∑ i ∈ Q, v i j) -
            (1 / ((N : ℕ) : ℝ)) * ((1 / Real.sqrt 2) * ∑ i : Fin N, v i j) =
            (1 / Real.sqrt 2) *
              ((1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
                (1 / ((N : ℕ) : ℝ)) * ∑ i : Fin N, v i j) := by ring
      rw [hsub, abs_mul, abs_of_pos (one_div_pos.mpr hsqrt2_pos)]
    rw [hfactor] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hsqrt2_pos.le
    have hcancel :
        Real.sqrt 2 *
            ((1 / Real.sqrt 2) *
              |(1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
                (1 / ((N : ℕ) : ℝ)) * ∑ i : Fin N, v i j|) =
          |(1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
            (1 / ((N : ℕ) : ℝ)) * ∑ i : Fin N, v i j| := by
      field_simp [hsqrt2_pos.ne']
    rw [hcancel] at hmul
    refine hmul.trans_eq ?_; ring
  · -- Constant last coordinate `Fin.last D`: rescale by `√2 * n` to bound `||Q| - n|`.
    have hlast := hQ (Fin.last D)
    simp_rw [liftWithConstantCoord_last] at hlast
    have hsumQ :
        (1 / (n : ℝ)) * ∑ _i ∈ Q, (1 / Real.sqrt 2) =
          (1 / Real.sqrt 2) * ((Q.card : ℝ) / (n : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsumN :
        (1 / ((N : ℕ) : ℝ)) * ∑ _i : Fin N, (1 / Real.sqrt 2) = 1 / Real.sqrt 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne', hsqrt2_pos.ne']
    rw [hsumQ, hsumN] at hlast
    have hfactor :
        |(1 / Real.sqrt 2) * ((Q.card : ℝ) / (n : ℝ)) - 1 / Real.sqrt 2| =
          (1 / (Real.sqrt 2 * (n : ℝ))) * |(Q.card : ℝ) - (n : ℝ)| := by
      have hsub :
          (1 / Real.sqrt 2) * ((Q.card : ℝ) / (n : ℝ)) - 1 / Real.sqrt 2 =
            (1 / (Real.sqrt 2 * (n : ℝ))) * ((Q.card : ℝ) - (n : ℝ)) := by
        field_simp [hsqrt2_pos.ne', hn_pos.ne']
      rw [hsub, abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos hsqrt2_pos hn_pos))]
    rw [hfactor] at hlast
    have hmul := mul_le_mul_of_nonneg_left hlast (mul_pos hsqrt2_pos hn_pos).le
    have hcancel :
        (Real.sqrt 2 * (n : ℝ)) *
            ((1 / (Real.sqrt 2 * (n : ℝ))) * |(Q.card : ℝ) - (n : ℝ)|) =
          |(Q.card : ℝ) - (n : ℝ)| := by
      field_simp [hsqrt2_pos.ne', hn_pos.ne']
    rw [hcancel] at hmul
    refine hmul.trans_eq ?_
    field_simp [hn_pos.ne']

end DeterministicThinning

/-! ### Section 3: Beck Transference to Partial Vector Colorings -/

section BeckTransference

/-- Joint extraction of a Bernoulli($2^{-k}$) subset $S$ and a thinning subset $Q$ such that
$|S \setminus Q| \le n\delta$, $|Q \cap S| \ge n(1 - \delta)$, and $Q$ approximates the global
vector average within $(C_{\mathrm{thin}}/n)(k \cdot 2^{k+2}/\delta^2 + \log(2n))$ in
$\ell_\infty$. -/
theorem exists_iteratedThinning_pair (hfisher : OnlineFisherPartialColoring)
    {n k D : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (v : Fin (n * 2 ^ k) → EuclideanSpace ℝ (Fin D)) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hk : k > 0) :
    ∃ (S Q : Finset (Fin (n * 2 ^ k))),
      ((S \ Q).card : ℝ) ≤ (n : ℝ) * δ ∧
      (n : ℝ) * (1 - δ) ≤ ((Q ∩ S).card : ℝ) ∧
      ∀ j : Fin D,
        |(1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
          (1 / ((n * 2 ^ k : ℕ) : ℝ)) * ∑ i : Fin (n * 2 ^ k), v i j| ≤
            (iteratedThinningConst / (n : ℝ)) *
              ((k : ℝ) * (2 : ℝ) ^ (k + 2) / δ ^ 2 + Real.log (2 * (n : ℝ))) := by
  classical
  -- Step 1: Parameter setup at `δ' = δ ^ 2 / 2 ^ (k + 2)` and kernel extraction.
  let N := n * 2 ^ k
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2k_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have hpow : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    exact_mod_cast hpow
  have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have h2k2_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  have hge8 : (8 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    have : 2 ^ 3 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  let δ' : ℝ := δ ^ 2 / (2 : ℝ) ^ (k + 2)
  have hδ'₀ : 0 < δ' := div_pos (sq_pos_of_pos hδ₀) h2k2_pos
  have hδ'₁ : δ' < 1 := by
    rw [div_lt_one h2k2_pos]
    have hsq_lt : δ ^ 2 < 1 := by nlinarith
    linarith
  have hδ'_lt_half : δ' < δ / 2 := by
    have hsq_lt : δ ^ 2 < δ := by nlinarith
    calc
      δ' = δ ^ 2 / (2 : ℝ) ^ (k + 2) := rfl
      _ < δ / 8 := by
          rw [div_lt_div_iff₀ h2k2_pos (by norm_num)]
          nlinarith
      _ < δ / 2 := by linarith
  let μ := bernoulliSubsetMeasure N ((1 / 2 : ℝ) ^ k)
  obtain ⟨κ, hmarkov, hexp, hae⟩ :=
    exists_iteratedThinning_kernel hfisher hn hδ'₀ hδ'₁ (v := v) hv
  have : IsMarkovKernel κ := hmarkov
  have hdiv_eq : (k : ℝ) / δ' = (k : ℝ) * (2 : ℝ) ^ (k + 2) / δ ^ 2 := by
    dsimp only [δ']; field_simp [(sq_pos_of_pos hδ₀).ne', h2k2_pos.ne']
  -- Step 2: Almost-sure support of `κ S` on mean-approximating subsets `Good S`.
  let Good : Finset (Fin N) → Set (Finset (Fin N)) := fun S ↦
    {Q : Finset (Fin N) |
      ∀ j : Fin D,
        |(1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
          (1 / ((N : ℕ) : ℝ)) * ∑ i : Fin N, v i j| ≤
            (iteratedThinningConst / (n : ℝ)) *
              ((k : ℝ) * (2 : ℝ) ^ (k + 2) / δ ^ 2 + Real.log (2 * (n : ℝ)))}
  have hGood_univ : ∀ S : Finset (Fin N), κ S (Good S) = 1 := fun S ↦ by
    have : IsProbabilityMeasure (κ S) := hmarkov.isProbabilityMeasure S
    have hae' : ∀ᵐ Q ∂(κ S), Q ∈ Good S := by
      filter_upwards [hae S] with Q hQ j
      simpa only [Good, hdiv_eq] using hQ j
    rw [ae_iff] at hae'
    exact (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mp hae'
  have hGood_compl_zero : ∀ S Q : Finset (Fin N), Q ∉ Good S → (κ S).real {Q} = 0 := by
    intro S Q hQ
    have : IsProbabilityMeasure (κ S) := hmarkov.isProbabilityMeasure S
    have hzero : κ S (Good S)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff MeasurableSet.of_discrete]; exact hGood_univ S
    have hsub : ({Q} : Set (Finset (Fin N))) ⊆ (Good S)ᶜ := Set.singleton_subset_iff.mpr hQ
    rw [measureReal_def, measure_mono_null hsub hzero, ENNReal.toReal_zero]
  -- Step 3: Joint expectation bounds under `μ ⊗ₘ κ` for `|S|`, `|Q ∩ S|`, and `|S \ Q|`.
  have htot1 :
      (∑ S : Finset (Fin N), ∑ Q : Finset (Fin N), (μ ⊗ₘ κ).real {(S, Q)}) = 1 := by
    rw [← Fintype.sum_prod_type
      (f := fun p : Finset (Fin N) × Finset (Fin N) ↦ (μ ⊗ₘ κ).real {p}),
      MeasureTheory.sum_measureReal_singleton]
    simp [measureReal_def]
  have hS_exp :
      (∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
        (μ ⊗ₘ κ).real {(S, Q)} * (S.card : ℝ)) = (n : ℝ) := by
    have h1 :
        (∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
          (μ ⊗ₘ κ).real {(S, Q)} * (S.card : ℝ)) =
          ∑ S : Finset (Fin N), μ.real {S} * (S.card : ℝ) := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp_rw [compProd_real_singleton_apply, mul_assoc, ← Finset.mul_sum]
      have : IsProbabilityMeasure (κ S) := hmarkov.isProbabilityMeasure S
      rw [← Finset.sum_mul, MeasureTheory.sum_measureReal_singleton]
      simp [measureReal_def]
    rw [h1]
    have h2 := bernoulliSubsetMeasure_expected_card_half_pow n k
    rw [integral_fintype Integrable.of_finite] at h2
    simp_rw [smul_eq_mul] at h2
    exact h2
  have hQS_exp :
      (n : ℝ) * (1 - δ') ≤
        ∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
          (μ ⊗ₘ κ).real {(S, Q)} * ((Q ∩ S).card : ℝ) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type] at hexp
    simp_rw [smul_eq_mul] at hexp
    exact hexp
  have hdiff_exp :
      (∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
        (μ ⊗ₘ κ).real {(S, Q)} * ((S \ Q).card : ℝ)) ≤ (n : ℝ) * δ' := by
    have hsplit :
        ∀ S Q : Finset (Fin N),
          ((S \ Q).card : ℝ) = (S.card : ℝ) - ((Q ∩ S).card : ℝ) := by
      intro S Q
      have hcard : (S \ Q).card + (Q ∩ S).card = S.card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter S Q
      have hcast : ((S \ Q).card : ℝ) + ((Q ∩ S).card : ℝ) = (S.card : ℝ) := by
        exact_mod_cast hcard
      linarith
    simp_rw [hsplit, mul_sub, Finset.sum_sub_distrib]
    linarith [hS_exp, hQS_exp]
  -- Step 4: Markov potential `R S Q = |S \ Q| / A + (N - |Q ∩ S|) / B` satisfies `𝔼[R] < 1`.
  let A : ℝ := (n : ℝ) * δ
  let B : ℝ := (N : ℝ) - (n : ℝ) * (1 - δ)
  have hA_pos : 0 < A := mul_pos hn_pos hδ₀
  have hN_eq : (N : ℝ) = (n : ℝ) * (2 : ℝ) ^ k := by dsimp only [N]; push_cast; rfl
  have hB_pos : 0 < B := by dsimp only [B]; rw [hN_eq]; nlinarith
  have hB_lt : B < (n : ℝ) * (2 : ℝ) ^ k := by dsimp only [B]; rw [hN_eq]; nlinarith
  let R : Finset (Fin N) → Finset (Fin N) → ℝ := fun S Q ↦
    ((S \ Q).card : ℝ) / A + ((N : ℝ) - ((Q ∩ S).card : ℝ)) / B
  have hR_exp_lt_one :
      (∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
        (μ ⊗ₘ κ).real {(S, Q)} * R S Q) < 1 := by
    have hsplit_R :
        (∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
          (μ ⊗ₘ κ).real {(S, Q)} * R S Q) =
          (∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
            (μ ⊗ₘ κ).real {(S, Q)} * ((S \ Q).card : ℝ)) / A +
          ((N : ℝ) -
            ∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
              (μ ⊗ₘ κ).real {(S, Q)} * ((Q ∩ S).card : ℝ)) / B := by
      have hterm :
          ∀ S Q : Finset (Fin N),
            (μ ⊗ₘ κ).real {(S, Q)} * R S Q =
              ((μ ⊗ₘ κ).real {(S, Q)} * ((S \ Q).card : ℝ)) / A +
                ((μ ⊗ₘ κ).real {(S, Q)} * (N : ℝ) -
                  (μ ⊗ₘ κ).real {(S, Q)} * ((Q ∩ S).card : ℝ)) / B := by
        intro S Q; dsimp only [R]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.sum_mul, htot1, one_mul]
    rw [hsplit_R]
    have ht1 :
        (∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
          (μ ⊗ₘ κ).real {(S, Q)} * ((S \ Q).card : ℝ)) / A ≤
          δ / (2 : ℝ) ^ (k + 2) := by
      have h1 :
          (∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
            (μ ⊗ₘ κ).real {(S, Q)} * ((S \ Q).card : ℝ)) / A ≤
            ((n : ℝ) * δ') / A :=
        div_le_div_of_nonneg_right hdiff_exp hA_pos.le
      refine h1.trans_eq ?_
      dsimp only [A, δ']
      field_simp [hn_pos.ne', hδ₀.ne', h2k2_pos.ne']
    have ht2 :
        ((N : ℝ) -
          ∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
            (μ ⊗ₘ κ).real {(S, Q)} * ((Q ∩ S).card : ℝ)) / B <
          1 - δ / (2 : ℝ) ^ (k + 1) := by
      have hnum :
          (N : ℝ) -
            ∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
              (μ ⊗ₘ κ).real {(S, Q)} * ((Q ∩ S).card : ℝ) ≤
            (N : ℝ) - (n : ℝ) * (1 - δ') := by linarith [hQS_exp]
      have h1 := div_le_div_of_nonneg_right hnum hB_pos.le
      have h2 : ((N : ℝ) - (n : ℝ) * (1 - δ')) / B = 1 - (n : ℝ) * (δ - δ') / B := by
        rw [div_eq_iff hB_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hB_pos.ne']
        dsimp only [B]; ring
      have h3 : δ / (2 : ℝ) ^ (k + 1) < (n : ℝ) * (δ - δ') / B := by
        rw [div_lt_div_iff₀ h2k1_pos hB_pos]
        have hdiff_gt : δ / 2 < δ - δ' := by linarith
        have hpow_eq : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
        rw [hpow_eq]
        nlinarith [hdiff_gt]
      linarith
    have hpow_rel : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
    have hhalf_lt : δ / (2 : ℝ) ^ (k + 2) < δ / (2 : ℝ) ^ (k + 1) := by
      rw [hpow_rel, div_lt_div_iff₀ (by linarith) h2k1_pos]
      nlinarith
    linarith
  -- Step 5: Extract a positive-mass pair `(S, Q)` with `Q ∈ Good S` and `R S Q < 1`.
  by_contra hnone
  push Not at hnone
  have hge1 :
      ∀ S Q : Finset (Fin N),
        (μ ⊗ₘ κ).real {(S, Q)} * 1 ≤ (μ ⊗ₘ κ).real {(S, Q)} * R S Q := by
    intro S Q
    by_cases hpos : 0 < (μ ⊗ₘ κ).real {(S, Q)}
    · refine mul_le_mul_of_nonneg_left ?_ hpos.le
      have hQ_good : Q ∈ Good S := by
        by_contra hQ_not
        have hz := hGood_compl_zero S Q hQ_not
        rw [compProd_real_singleton_apply, hz, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      by_cases hSQ : ((S \ Q).card : ℝ) ≤ (n : ℝ) * δ
      · have hQS_lt : ((Q ∩ S).card : ℝ) < (n : ℝ) * (1 - δ) := by
          by_contra hQS_ge
          push Not at hQS_ge
          obtain ⟨j, hj⟩ := hnone S Q hSQ hQS_ge
          exact absurd (hQ_good j) (not_le.mpr hj)
        have hterm2 : 1 ≤ ((N : ℝ) - ((Q ∩ S).card : ℝ)) / B := by
          rw [le_div_iff₀ hB_pos, one_mul]
          dsimp only [B]; linarith
        linarith [div_nonneg (Nat.cast_nonneg (S \ Q).card) hA_pos.le]
      · have hSQ_gt : (n : ℝ) * δ < ((S \ Q).card : ℝ) := lt_of_not_ge hSQ
        have hterm1 : 1 ≤ ((S \ Q).card : ℝ) / A := by
          rw [le_div_iff₀ hA_pos, one_mul]
          dsimp only [A]; linarith [hSQ_gt]
        have hleN : ((Q ∩ S).card : ℝ) ≤ (N : ℝ) := by
          have : (Q ∩ S).card ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
          exact_mod_cast this
        linarith [div_nonneg (sub_nonneg.mpr hleN) hB_pos.le]
    · have hz : (μ ⊗ₘ κ).real {(S, Q)} = 0 :=
        le_antisymm (not_lt.mp hpos) measureReal_nonneg
      simp [hz]
  have hsum_ge :
      (1 : ℝ) ≤ ∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
        (μ ⊗ₘ κ).real {(S, Q)} * R S Q := by
    calc
      (1 : ℝ) = ∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
          (μ ⊗ₘ κ).real {(S, Q)} * 1 := by
        simp_rw [mul_one, htot1]
      _ ≤ ∑ S : Finset (Fin N), ∑ Q : Finset (Fin N),
          (μ ⊗ₘ κ).real {(S, Q)} * R S Q :=
        Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun Q _ ↦ hge1 S Q
  linarith

/-- **Beck Transference to Partial Colorings**: assuming `Discrepancy.OnlineFisherPartialColoring`,
if every subset $S \subseteq \mathrm{Fin}\,(n \cdot 2^k)$ admits a $\pm 1$ coloring $\eta$ with
$\bigl|\sum_{i \in S} \eta_i v_{i,j}\bigr| \le B$ for all $j \in \mathrm{Fin}\,D$, then for any
$0 < \delta < 1$ there exist a thinning subset $Q \subseteq \mathrm{Fin}\,(n \cdot 2^k)$ and a
partial sign vector $\chi \in \{-1, 0, 1\}^{\mathrm{Fin}\,(n \cdot 2^k)}$
(`Discrepancy.IsPartialSignVector`) supported on $Q$ that colors at least $n(1 - \delta)$ vectors
with $\ell_\infty$ discrepancy at most $B + n\delta$ while $Q$ preserves the global vector average
within $(C_{\mathrm{thin}}/n)(k \cdot 2^{k+2}/\delta^2 + \log(2n))$. -/
theorem beck_transference_partial_coloring (hfisher : OnlineFisherPartialColoring)
    {n k D : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (v : Fin (n * 2 ^ k) → EuclideanSpace ℝ (Fin D)) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hk : k > 0) {B : ℝ}
    (hbal : ∀ S : Finset (Fin (n * 2 ^ k)),
      ∃ η : Fin (n * 2 ^ k) → ℤˣ,
        ∀ j : Fin D, |∑ i ∈ S, ((η i : ℤ) : ℝ) * v i j| ≤ B) :
    ∃ (Q : Finset (Fin (n * 2 ^ k))) (χ : Fin (n * 2 ^ k) → ℝ),
      IsPartialSignVector χ ∧
      (∀ i ∉ Q, χ i = 0) ∧
      (n : ℝ) * (1 - δ) ≤ ∑ i ∈ Q, |χ i| ∧
      (∀ j : Fin D, |∑ i ∈ Q, χ i * v i j| ≤ B + (n : ℝ) * δ) ∧
      (∀ j : Fin D,
        |(1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
          (1 / ((n * 2 ^ k : ℕ) : ℝ)) * ∑ i : Fin (n * 2 ^ k), v i j| ≤
            (iteratedThinningConst / (n : ℝ)) *
              ((k : ℝ) * (2 : ℝ) ^ (k + 2) / δ ^ 2 + Real.log (2 * (n : ℝ)))) := by
  classical
  obtain ⟨S, Q, hSQ_le, hQS_ge, hQ_avg⟩ :=
    exists_iteratedThinning_pair hfisher hn hδ₀ hδ₁ v hv hk
  obtain ⟨η, hη⟩ := hbal S
  let χ : Fin (n * 2 ^ k) → ℝ :=
    fun i ↦ if i ∈ Q ∩ S then ((η i : ℤ) : ℝ) else 0
  have hfilt : Q.filter (fun i ↦ i ∈ Q ∩ S) = Q ∩ S := by
    ext i; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
  refine ⟨Q, χ, ?_, ?_, ?_, ?_, hQ_avg⟩
  · -- Partial sign vector in `{-1, 0, 1}`.
    intro i
    dsimp only [χ]
    split_ifs
    · rcases Int.units_eq_one_or (η i) with h1 | hm1
      · left; simp [h1]
      · right; right; simp [hm1]
    · right; left; rfl
  · -- Supported inside `Q`.
    intro i hiQ
    have hnot : i ∉ Q ∩ S := fun hm ↦ hiQ (Finset.mem_inter.mp hm).1
    dsimp only [χ]
    rw [ite_eq_right hnot]
  · -- Colored mass equals `|Q ∩ S| ≥ n(1 - δ)`.
    have hsum_abs : ∑ i ∈ Q, |χ i| = ((Q ∩ S).card : ℝ) := by
      have hterm :
          ∀ i ∈ Q, |χ i| = if i ∈ Q ∩ S then (1 : ℝ) else 0 := by
        intro i _
        dsimp only [χ]
        split_ifs
        · exact abs_units_int_cast_real (η i)
        · simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [hsum_abs]
    exact hQS_ge
  · -- Discrepancy bound: split `S` into `Q ∩ S` and `S \ Q`.
    intro j
    have hsum_Q :
        ∑ i ∈ Q, χ i * v i j = ∑ i ∈ Q ∩ S, ((η i : ℤ) : ℝ) * v i j := by
      have hterm :
          ∀ i ∈ Q,
            χ i * v i j = if i ∈ Q ∩ S then ((η i : ℤ) : ℝ) * v i j else 0 := by
        intro i _
        dsimp only [χ]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt]
    have hsplit_S :
        ∑ i ∈ S, ((η i : ℤ) : ℝ) * v i j =
          ∑ i ∈ Q ∩ S, ((η i : ℤ) : ℝ) * v i j +
            ∑ i ∈ S \ Q, ((η i : ℤ) : ℝ) * v i j := by
      have hdiff_eq : S \ (S ∩ Q) = S \ Q := by ext i; simp
      have hsd := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := Q))
        (f := fun i ↦ ((η i : ℤ) : ℝ) * v i j)
      calc
        ∑ i ∈ S, ((η i : ℤ) : ℝ) * v i j
          = ∑ i ∈ S \ (S ∩ Q), ((η i : ℤ) : ℝ) * v i j +
              ∑ i ∈ S ∩ Q, ((η i : ℤ) : ℝ) * v i j := hsd.symm
        _ = ∑ i ∈ S \ Q, ((η i : ℤ) : ℝ) * v i j +
              ∑ i ∈ Q ∩ S, ((η i : ℤ) : ℝ) * v i j := by rw [hdiff_eq, Finset.inter_comm S Q]
        _ = _ := add_comm _ _
    have hrem_le :
        |∑ i ∈ S \ Q, ((η i : ℤ) : ℝ) * v i j| ≤ ((S \ Q).card : ℝ) := by
      calc
        |∑ i ∈ S \ Q, ((η i : ℤ) : ℝ) * v i j|
          ≤ ∑ i ∈ S \ Q, |((η i : ℤ) : ℝ) * v i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ S \ Q, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hcoord : |v i j| ≤ 1 := by
              calc
                |v i j| = ‖v i j‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖v i‖ := PiLp.norm_apply_le (v i) j
                _ ≤ 1 := hv i
            rw [abs_mul, abs_units_int_cast_real (η i), one_mul]
            exact hcoord
        _ = ((S \ Q).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_Q]
    have heq :
        ∑ i ∈ Q ∩ S, ((η i : ℤ) : ℝ) * v i j =
          (∑ i ∈ S, ((η i : ℤ) : ℝ) * v i j) -
            (∑ i ∈ S \ Q, ((η i : ℤ) : ℝ) * v i j) := by linarith [hsplit_S]
    rw [heq]
    calc
      |(∑ i ∈ S, ((η i : ℤ) : ℝ) * v i j) - (∑ i ∈ S \ Q, ((η i : ℤ) : ℝ) * v i j)|
        ≤ |∑ i ∈ S, ((η i : ℤ) : ℝ) * v i j| + |∑ i ∈ S \ Q, ((η i : ℤ) : ℝ) * v i j| :=
          abs_sub _ _
      _ ≤ B + ((S \ Q).card : ℝ) := add_le_add (hη j) hrem_le
      _ ≤ B + (n : ℝ) * δ := by linarith

/-- **Replicated-Vector Beck Transference**: given $n \ge 1$ vectors
$u_0, \dots, u_{n-1} \in \mathbb{R}^D$ with $\lVert u_r \rVert_2 \le 1$, replicating each $u_r$ into
$2^k$ identical copies $v_i := u_{(\mathrm{finProdFinEquiv}^{-1}\,i).1}$ preserves the global
average $\frac{1}{N}\sum_{i} v_i = \frac{1}{n}\sum_{r} u_r$ and transfers any $B$-bounded
$\pm 1$ balancing on Bernoulli($2^{-k}$) subsets into a partial coloring on a thinning subset
$Q \subseteq \mathrm{Fin}\,(n \cdot 2^k)$ approximating $\frac{1}{n}\sum_{r} u_r$. -/
theorem beck_transference_replicated_partial_coloring (hfisher : OnlineFisherPartialColoring)
    {n k D : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (u : Fin n → EuclideanSpace ℝ (Fin D)) (hu : ∀ r, ‖u r‖ ≤ 1)
    (hk : k > 0) {B : ℝ}
    (hbal : ∀ S : Finset (Fin (n * 2 ^ k)),
      ∃ η : Fin (n * 2 ^ k) → ℤˣ,
        ∀ j : Fin D,
          |∑ i ∈ S, ((η i : ℤ) : ℝ) * u (finProdFinEquiv.symm i).1 j| ≤ B) :
    ∃ (Q : Finset (Fin (n * 2 ^ k))) (χ : Fin (n * 2 ^ k) → ℝ),
      IsPartialSignVector χ ∧
      (∀ i ∉ Q, χ i = 0) ∧
      (n : ℝ) * (1 - δ) ≤ ∑ i ∈ Q, |χ i| ∧
      (∀ j : Fin D,
        |∑ i ∈ Q, χ i * u (finProdFinEquiv.symm i).1 j| ≤ B + (n : ℝ) * δ) ∧
      (∀ j : Fin D,
        |(1 / (n : ℝ)) * ∑ i ∈ Q, u (finProdFinEquiv.symm i).1 j -
          (1 / (n : ℝ)) * ∑ r : Fin n, u r j| ≤
            (iteratedThinningConst / (n : ℝ)) *
              ((k : ℝ) * (2 : ℝ) ^ (k + 2) / δ ^ 2 + Real.log (2 * (n : ℝ)))) := by
  let v : Fin (n * 2 ^ k) → EuclideanSpace ℝ (Fin D) :=
    fun i ↦ u (finProdFinEquiv.symm i).1
  have hv : ∀ i, ‖v i‖ ≤ 1 := fun i ↦ hu (finProdFinEquiv.symm i).1
  obtain ⟨Q, χ, hpart, hsupp, hcard, hdisc, havg⟩ :=
    beck_transference_partial_coloring hfisher hn hδ₀ hδ₁ v hv hk hbal
  refine ⟨Q, χ, hpart, hsupp, hcard, hdisc, fun j ↦ ?_⟩
  have havg_eq :
      (1 / ((n * 2 ^ k : ℕ) : ℝ)) * ∑ i : Fin (n * 2 ^ k), v i j =
        (1 / (n : ℝ)) * ∑ r : Fin n, u r j := by
    have hsum :
        (∑ i : Fin (n * 2 ^ k), v i j) = (2 : ℝ) ^ k * ∑ r : Fin n, u r j := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [v, Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Finset.mul_sum]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hsum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hn_pos.ne', pow_ne_zero k two_ne_zero]
  simpa only [v, havg_eq] using havg j

end BeckTransference

end PaperLib.Discrepancy
