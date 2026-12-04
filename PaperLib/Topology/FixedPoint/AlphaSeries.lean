/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries

/-!
# $\alpha$-Series and AM–GM Prefix-Product Decay

This module develops Sihag–Vats–Vetro $\alpha$-series of nonnegative real numbers, unweighted
arithmetic–geometric mean product bounds over finite index sets, and geometric prefix-product
decay, tail bounds, and weighted summability for $\alpha$-series. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Topology.FixedPoint.AlphaSeries.IsAlphaSeries`: Sihag–Vats–Vetro $\alpha$-series
  predicate on `ℕ → ℝ`.
* `PaperLib.Topology.FixedPoint.AlphaSeries.harmonicSeq`: the zero-indexed harmonic sequence
  $n \mapsto \frac{1}{n + 1}$.

## Main results

* `PaperLib.Topology.FixedPoint.AlphaSeries.isAlphaSeries_iff`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.IsAlphaSeries.nonneg`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.IsAlphaSeries.exists_pos_threshold`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.IsAlphaSeries.mono`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.IsAlphaSeries.of_eventually_le`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.IsAlphaSeries.shift_iff`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.IsAlphaSeries.const_mul`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.isAlphaSeries_shift_one_iff_Icc`: closure of
  $\alpha$-series under domination, eventual domination, index shifts, and scalar scaling,
  together with the one-indexed `Finset.Icc` characterization.
* `PaperLib.Topology.FixedPoint.AlphaSeries.isAlphaSeries_of_summable`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.isAlphaSeries_harmonicSeq`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.not_summable_harmonicSeq`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.not_isAlphaSeries_const_of_one_le`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.not_isAlphaSeries_const_one`: inclusion of convergent
  nonnegative series, the divergent harmonic $\alpha$-series, and constant non-$\alpha$-series
  examples.
* `PaperLib.Topology.FixedPoint.AlphaSeries.prod_le_sum_div_card_pow`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.prod_range_le_sum_div_pow`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.prod_Icc_one_le_sum_div_pow`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.IsAlphaSeries.exists_prod_range_le_pow`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.IsAlphaSeries.exists_prod_Icc_one_le_pow`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.sum_range_prod_range_add_le_div_of_sum_range_le`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.summable_pow_mul_prod_range_of_sum_range_le`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.IsAlphaSeries.summable_prod_range`,
  `PaperLib.Topology.FixedPoint.AlphaSeries.le_prod_range_mul_of_succ_le_mul`: unweighted AM–GM
  product bounds, geometric prefix-product decay, explicit geometric tail bounds, weighted and
  unweighted summability, and multiplicative step-recursion bounds.

## References

* V. Sihag, R. K. Vats, and C. Vetro, *A fixed point theorem in $G$-metric spaces via
  $\alpha$-series*, Quaestiones Mathematicae **37** (2014), 429–434,
  `doi:10.2989/16073606.2013.779604`.
* V. Berinde, *Iterative Approximation of Fixed Points*, Lecture Notes in Mathematics 1912,
  Springer, 2007, ISBN 978-3-540-72233-5, `doi:10.1007/978-3-540-72234-2`.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, New York, 1991, ISBN 0-07-054236-8.

## Tags

alpha-series, AM-GM inequality, prefix product, geometric decay, fixed point iteration
-/

public section

namespace PaperLib.Topology.FixedPoint.AlphaSeries

section AlphaSeries

open Filter

/-- A sequence $a : \mathbb{N} \to \mathbb{R}$ defines a *Sihag–Vats–Vetro $\alpha$-series* if
$a_n \ge 0$ for all $n \in \mathbb{N}$ and there exist $l \in (0, 1)$ and $N \in \mathbb{N}$ such
that $\sum_{i=0}^{L-1} a_i \le l L$ for every $L \ge N$. -/
def IsAlphaSeries (a : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ a n) ∧
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∑ i ∈ Finset.range L, a i ≤ l * (L : ℝ)

/-- Unfolding characterization of `IsAlphaSeries a`. -/
@[grind =]
lemma isAlphaSeries_iff {a : ℕ → ℝ} :
    IsAlphaSeries a ↔
      (∀ n, 0 ≤ a n) ∧
        ∃ l : ℝ, 0 < l ∧ l < 1 ∧
          ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∑ i ∈ Finset.range L, a i ≤ l * (L : ℝ) :=
  Iff.rfl

/-- Every term of an $\alpha$-series is nonnegative. -/
theorem IsAlphaSeries.nonneg {a : ℕ → ℝ} (ha : IsAlphaSeries a) (n : ℕ) : 0 ≤ a n :=
  ha.1 n

/-- Every $\alpha$-series admits an asymptotic density bound $l \in (0, 1)$ with a strictly
positive threshold $N \ge 1$. -/
theorem IsAlphaSeries.exists_pos_threshold {a : ℕ → ℝ} (ha : IsAlphaSeries a) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧
      ∃ N : ℕ, 1 ≤ N ∧ ∀ L : ℕ, N ≤ L → ∑ i ∈ Finset.range L, a i ≤ l * (L : ℝ) := by
  rcases ha.2 with ⟨l, hl0, hl1, N, hN⟩
  exact ⟨l, hl0, hl1, max N 1, le_max_right N 1, fun L hL ↦ hN L ((le_max_left N 1).trans hL)⟩

/-- Pointwise equality preserves the $\alpha$-series property. -/
theorem IsAlphaSeries.congr {a b : ℕ → ℝ} (ha : IsAlphaSeries a) (hab : ∀ n, a n = b n) :
    IsAlphaSeries b := by
  rcases ha with ⟨h0, l, hl0, hl1, N, hN⟩
  refine ⟨fun n ↦ hab n ▸ h0 n, l, hl0, hl1, N, fun L hL ↦ ?_⟩
  rw [← Finset.sum_congr rfl fun i _ ↦ hab i]
  exact hN L hL

/-- Two pointwise-equal sequences simultaneously form or fail to form $\alpha$-series. -/
theorem isAlphaSeries_congr {a b : ℕ → ℝ} (hab : ∀ n, a n = b n) :
    IsAlphaSeries a ↔ IsAlphaSeries b :=
  ⟨fun ha ↦ ha.congr hab, fun hb ↦ hb.congr fun n ↦ (hab n).symm⟩

/-- Nonnegative domination preserves the $\alpha$-series property. -/
theorem IsAlphaSeries.mono {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ b n)
    (hb : IsAlphaSeries b) : IsAlphaSeries a := by
  rcases hb.2 with ⟨l, hl0, hl1, N, hN⟩
  refine ⟨ha0, l, hl0, hl1, N, fun L hL ↦ ?_⟩
  exact (Finset.sum_le_sum fun i _ ↦ hab i).trans (hN L hL)

private lemma le_half_one_sub_mul_natCast {C l : ℝ} {K L : ℕ} (hl1 : l < 1)
    (hK : 2 * C / (1 - l) ≤ (K : ℝ)) (hKL : K ≤ L) :
    C ≤ (1 - l) / 2 * (L : ℝ) := by
  have h1l : 0 < 1 - l := sub_pos.mpr hl1
  have hKL' : 2 * C / (1 - l) ≤ (L : ℝ) := hK.trans (Nat.cast_le.mpr hKL)
  have hmul := (div_le_iff₀ h1l).mp hKL'
  linarith

/-- Eventual domination of a nonnegative sequence by an $\alpha$-series yields an
$\alpha$-series. -/
theorem IsAlphaSeries.of_eventually_le {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hab : ∀ᶠ n in atTop, a n ≤ b n) (hb : IsAlphaSeries b) : IsAlphaSeries a := by
  rw [eventually_atTop] at hab
  rcases hab with ⟨M, hM⟩
  rcases hb with ⟨hb0, l, hl0, hl1, N, hN⟩
  let C : ℝ := ∑ i ∈ Finset.range M, a i
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * C / (1 - l))
  refine ⟨ha0, (l + 1) / 2, by positivity, by linarith, max (max M N) K, fun L hL ↦ ?_⟩
  have hML : M ≤ L := (le_max_left M N).trans ((le_max_left _ K).trans hL)
  have hNL : N ≤ L := (le_max_right M N).trans ((le_max_left _ K).trans hL)
  have hKL : K ≤ L := (le_max_right _ K).trans hL
  have hsplit_a : ∑ i ∈ Finset.range L, a i = C + ∑ i ∈ Finset.Ico M L, a i := by
    simpa [C] using (Finset.sum_range_add_sum_Ico a hML).symm
  have hsplit_b : ∑ i ∈ Finset.Ico M L, b i ≤ ∑ i ∈ Finset.range L, b i := by
    rw [← Finset.sum_range_add_sum_Ico b hML]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range M) ↦ hb0 i]
  have htail : ∑ i ∈ Finset.Ico M L, a i ≤ l * (L : ℝ) :=
    (Finset.sum_le_sum fun i hi ↦ hM i (Finset.mem_Ico.mp hi).1).trans
      (hsplit_b.trans (hN L hNL))
  calc
    ∑ i ∈ Finset.range L, a i = C + ∑ i ∈ Finset.Ico M L, a i := hsplit_a
    _ ≤ (1 - l) / 2 * (L : ℝ) + l * (L : ℝ) :=
      add_le_add (le_half_one_sub_mul_natCast hl1 hK hKL) htail
    _ = (l + 1) / 2 * (L : ℝ) := by ring

/-- Shifting a nonnegative sequence by $k \in \mathbb{N}$ indices preserves the $\alpha$-series
property in both directions. -/
theorem IsAlphaSeries.shift_iff {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (k : ℕ) :
    IsAlphaSeries (fun n ↦ a (n + k)) ↔ IsAlphaSeries a := by
  constructor
  · intro hshift
    rcases hshift.2 with ⟨l, hl0, hl1, N, hN⟩
    let C : ℝ := ∑ i ∈ Finset.range k, a i
    obtain ⟨K, hK⟩ := exists_nat_ge (2 * C / (1 - l))
    refine ⟨ha0, (l + 1) / 2, by positivity, by linarith, max (N + k) K, fun L hL ↦ ?_⟩
    have hNkL : N + k ≤ L := (le_max_left (N + k) K).trans hL
    have hkL : k ≤ L := (Nat.le_add_left k N).trans hNkL
    have hNLk : N ≤ L - k := Nat.le_sub_of_add_le hNkL
    have hKL : K ≤ L := (le_max_right (N + k) K).trans hL
    have hsum_eq : ∑ i ∈ Finset.range L, a i = C + ∑ j ∈ Finset.range (L - k), a (j + k) := by
      have h1 := Finset.sum_range_add a k (L - k)
      rw [Nat.add_sub_of_le hkL] at h1
      simpa [C, add_comm k] using h1
    have hsub : ∑ j ∈ Finset.range (L - k), a (j + k) ≤ l * (L : ℝ) := by
      calc
        ∑ j ∈ Finset.range (L - k), a (j + k) ≤ l * ((L - k : ℕ) : ℝ) := hN (L - k) hNLk
        _ ≤ l * (L : ℝ) := by
          gcongr
          exact Nat.sub_le L k
    calc
      ∑ i ∈ Finset.range L, a i = C + ∑ j ∈ Finset.range (L - k), a (j + k) := hsum_eq
      _ ≤ (1 - l) / 2 * (L : ℝ) + l * (L : ℝ) :=
        add_le_add (le_half_one_sub_mul_natCast hl1 hK hKL) hsub
      _ = (l + 1) / 2 * (L : ℝ) := by ring
  · intro ha
    rcases ha.2 with ⟨l, hl0, hl1, N, hN⟩
    obtain ⟨K, hK⟩ := exists_nat_ge (2 * (l * (k : ℝ)) / (1 - l))
    refine ⟨fun n ↦ ha0 (n + k), (l + 1) / 2, by positivity, by linarith,
      max N K, fun L hL ↦ ?_⟩
    have hNLk : N ≤ L + k := le_trans ((le_max_left N K).trans hL) (Nat.le_add_right L k)
    have hKL : K ≤ L := (le_max_right N K).trans hL
    have hle_full : ∑ j ∈ Finset.range L, a (j + k) ≤ ∑ i ∈ Finset.range (L + k), a i := by
      have h1 := Finset.sum_range_add a k L
      rw [add_comm k L] at h1
      have hpref : 0 ≤ ∑ i ∈ Finset.range k, a i := Finset.sum_nonneg fun i _ ↦ ha0 i
      have hcomm : ∑ i ∈ Finset.range L, a (k + i) = ∑ j ∈ Finset.range L, a (j + k) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
      linarith
    have hLk := le_half_one_sub_mul_natCast hl1 hK hKL
    calc
      ∑ j ∈ Finset.range L, a (j + k) ≤ ∑ i ∈ Finset.range (L + k), a i := hle_full
      _ ≤ l * ((L + k : ℕ) : ℝ) := hN (L + k) hNLk
      _ = l * (L : ℝ) + l * (k : ℝ) := by push_cast; ring
      _ ≤ l * (L : ℝ) + (1 - l) / 2 * (L : ℝ) := by linarith
      _ = (l + 1) / 2 * (L : ℝ) := by ring

/-- Scaling an $\alpha$-series by any factor $c \in [0, 1]$ yields an $\alpha$-series. -/
theorem IsAlphaSeries.const_mul {a : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ha : IsAlphaSeries a) : IsAlphaSeries (fun n ↦ c * a n) := by
  refine ha.mono (fun n ↦ mul_nonneg hc0 (ha.nonneg n)) fun n ↦ ?_
  calc
    c * a n ≤ 1 * a n := mul_le_mul_of_nonneg_right hc1 (ha.nonneg n)
    _ = a n := one_mul (a n)

/-- Every constant sequence with value $c \in [0, 1)$ defines an $\alpha$-series. -/
theorem isAlphaSeries_const {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsAlphaSeries (fun _ ↦ c) := by
  refine ⟨fun _ ↦ hc0, (c + 1) / 2, by linarith, by linarith, 0, fun L _ ↦ ?_⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  nlinarith [Nat.cast_nonneg (α := ℝ) L]

/-- Every nonnegative sequence eventually bounded above by a constant $r \in [0, 1)$ defines an
$\alpha$-series. -/
theorem isAlphaSeries_of_eventually_le_lt_one {a : ℕ → ℝ} {r : ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (har : ∀ᶠ n in atTop, a n ≤ r) : IsAlphaSeries a :=
  (isAlphaSeries_const hr0 hr1).of_eventually_le ha0 har

private lemma Icc_one_succ (k : ℕ) :
    Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Reindexing a one-indexed partial sum over $[1, L]$ as a zero-indexed partial sum over
$\{0, \dots, L - 1\}$. -/
theorem sum_Icc_one_eq_sum_range_shift (b : ℕ → ℝ) (L : ℕ) :
    ∑ i ∈ Finset.Icc 1 L, b i = ∑ n ∈ Finset.range L, b (n + 1) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

/-- One-indexed characterization of Sihag–Vats–Vetro $\alpha$-series on $[1, L]$. -/
theorem isAlphaSeries_shift_one_iff_Icc (b : ℕ → ℝ) :
    ((∀ i ≥ 1, 0 ≤ b i) ∧
      ∃ l : ℝ, 0 < l ∧ l < 1 ∧
        ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∑ i ∈ Finset.Icc 1 L, b i ≤ l * (L : ℝ)) ↔
      IsAlphaSeries (fun n ↦ b (n + 1)) := by
  simp only [isAlphaSeries_iff, sum_Icc_one_eq_sum_range_shift]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hb n
    exact hb (n + 1) (Nat.le_add_left 1 n)
  · intro hb i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact hb n

/-- Every convergent series of nonnegative real numbers is an $\alpha$-series. -/
theorem isAlphaSeries_of_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hs : Summable a) :
    IsAlphaSeries a := by
  let S : ℝ := ∑' n, a n
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * S)
  refine ⟨ha, 1 / 2, by norm_num, by norm_num, N, fun L hL ↦ ?_⟩
  have hpart : ∑ i ∈ Finset.range L, a i ≤ S := hs.sum_le_tsum (Finset.range L) fun i _ ↦ ha i
  have hSL : 2 * S ≤ (L : ℝ) := hN.trans (Nat.cast_le.mpr hL)
  linarith

/-- The zero-indexed harmonic sequence $n \mapsto \frac{1}{n + 1}$ on $\mathbb{R}$. -/
noncomputable def harmonicSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Evaluation of the harmonic sequence at $n \in \mathbb{N}$. -/
@[grind =]
lemma harmonicSeq_apply (n : ℕ) : harmonicSeq n = 1 / ((n : ℝ) + 1) := by rfl

/-- Explicit unfolding formula for the harmonic sequence $n \mapsto \frac{1}{n + 1}$. -/
lemma harmonicSeq_def : harmonicSeq = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by rfl

/-- Every term of `harmonicSeq` is strictly positive. -/
theorem harmonicSeq_pos (n : ℕ) : 0 < harmonicSeq n := by
  rw [harmonicSeq_apply]
  positivity

/-- Every term of `harmonicSeq` is nonnegative. -/
theorem harmonicSeq_nonneg (n : ℕ) : 0 ≤ harmonicSeq n :=
  (harmonicSeq_pos n).le

/-- The harmonic series $\sum_{n=0}^{\infty} \frac{1}{n + 1}$ is an $\alpha$-series. -/
theorem isAlphaSeries_harmonicSeq : IsAlphaSeries harmonicSeq := by
  refine isAlphaSeries_of_eventually_le_lt_one harmonicSeq_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) ?_
  rw [eventually_atTop]
  refine ⟨1, fun n hn ↦ ?_⟩
  rw [harmonicSeq_apply]
  have hn' : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  exact one_div_le_one_div_of_le (by norm_num) hn'

/-- The harmonic series $\sum_{n=0}^{\infty} \frac{1}{n + 1}$ is not summable. -/
theorem not_summable_harmonicSeq : ¬ Summable harmonicSeq := by
  intro hs
  have h1 : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) :=
    hs.congr fun n ↦ by simp [harmonicSeq_apply]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h1)

/-- There exists a sequence of real numbers forming an $\alpha$-series. -/
theorem exists_isAlphaSeries : ∃ a : ℕ → ℝ, IsAlphaSeries a :=
  ⟨harmonicSeq, isAlphaSeries_harmonicSeq⟩

/-- No constant sequence with value $c \ge 1$ forms an $\alpha$-series. -/
theorem not_isAlphaSeries_const_of_one_le {c : ℝ} (hc : 1 ≤ c) :
    ¬ IsAlphaSeries (fun _ ↦ c) := by
  intro h
  rcases h.exists_pos_threshold with ⟨l, _, hl1, N, hN1, hN⟩
  have hsum := hN N le_rfl
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  nlinarith

/-- The constant sequence $n \mapsto 1$ is not an $\alpha$-series. -/
theorem not_isAlphaSeries_const_one : ¬ IsAlphaSeries (fun _ ↦ (1 : ℝ)) :=
  not_isAlphaSeries_const_of_one_le le_rfl

/-- There exists a sequence of real numbers that does not form an $\alpha$-series. -/
theorem exists_not_isAlphaSeries : ∃ a : ℕ → ℝ, ¬ IsAlphaSeries a :=
  ⟨fun _ ↦ 1, not_isAlphaSeries_const_one⟩

end AlphaSeries

section AlphaSeriesProductDecay

open Filter

/-- For any nonempty finite index set $s$ and nonnegative real family $a_i \ge 0$, the unweighted
arithmetic–geometric mean inequality bounds the product by the $|s|$-th power of the arithmetic
mean: $\prod_{i \in s} a_i \le \bigl(\frac{1}{|s|} \sum_{i \in s} a_i\bigr)^{|s|}$. -/
theorem prod_le_sum_div_card_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, a i ≤ ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ s.card := by
  have hc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hw0 : ∀ i ∈ s, 0 ≤ (1 / (s.card : ℝ)) := fun _ _ ↦ by positivity
  have hw1 : ∑ _ ∈ s, (1 / (s.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hc.ne']
  have ham := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ 1 / (s.card : ℝ)) a hw0 hw1 ha
  rw [Real.finsetProd_rpow s a ha (1 / (s.card : ℝ)), ← Finset.mul_sum,
    one_div_mul_eq_div] at ham
  have hprod0 : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg ha
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod0 _) ham s.card
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hprod0,
    one_div_mul_cancel hc.ne', Real.rpow_one] at hpow

/-- For any nonnegative sequence $a : \mathbb{N} \to \mathbb{R}$ and $k \ge 1$, the prefix product
satisfies $\prod_{i=0}^{k-1} a_i \le \bigl(\frac{1}{k} \sum_{i=0}^{k-1} a_i\bigr)^k$. -/
theorem prod_range_le_sum_div_pow {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {k : ℕ} (hk : 1 ≤ k) :
    ∏ i ∈ Finset.range k, a i ≤ ((∑ i ∈ Finset.range k, a i) / (k : ℝ)) ^ k := by
  have hne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  simpa [Finset.card_range] using prod_le_sum_div_card_pow (Finset.range k) hne a fun i _ ↦ ha i

/-- Reindexing a one-indexed finite product over $[1, k]$ as a zero-indexed product over
$\{0, \dots, k - 1\}$. -/
theorem prod_Icc_one_eq_prod_range_shift (b : ℕ → ℝ) (k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, b i = ∏ n ∈ Finset.range k, b (n + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Icc_one_succ, Finset.prod_insert (by simp), ih, Finset.prod_range_succ, mul_comm]

/-- For any one-indexed nonnegative sequence $b : \mathbb{N} \to \mathbb{R}$ and $k \ge 1$, the
prefix product satisfies $\prod_{i=1}^k b_i \le \bigl(\frac{1}{k} \sum_{i=1}^k b_i\bigr)^k$. -/
theorem prod_Icc_one_le_sum_div_pow {b : ℕ → ℝ} (hb : ∀ i ≥ 1, 0 ≤ b i) {k : ℕ} (hk : 1 ≤ k) :
    ∏ i ∈ Finset.Icc 1 k, b i ≤ ((∑ i ∈ Finset.Icc 1 k, b i) / (k : ℝ)) ^ k := by
  rw [prod_Icc_one_eq_prod_range_shift, sum_Icc_one_eq_sum_range_shift]
  exact prod_range_le_sum_div_pow (fun n ↦ hb (n + 1) (Nat.le_add_left 1 n)) hk

/-- If $a_i \ge 0$, $k \ge 1$, and $\sum_{i=0}^{k-1} a_i \le l k$, then
$\prod_{i=0}^{k-1} a_i \le l^k$. -/
theorem prod_range_le_pow_of_sum_range_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {l : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hsum : ∑ i ∈ Finset.range k, a i ≤ l * (k : ℝ)) :
    ∏ i ∈ Finset.range k, a i ≤ l ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdiv : (∑ i ∈ Finset.range k, a i) / (k : ℝ) ≤ l := (div_le_iff₀ hkpos).mpr hsum
  have hdiv0 : 0 ≤ (∑ i ∈ Finset.range k, a i) / (k : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ ha i) hkpos.le
  exact (prod_range_le_sum_div_pow ha hk).trans (pow_le_pow_left₀ hdiv0 hdiv k)

/-- One-indexed prefix-product bound: if $b_i \ge 0$ for $i \ge 1$, $k \ge 1$, and
$\sum_{i=1}^k b_i \le l k$, then $\prod_{i=1}^k b_i \le l^k$. -/
theorem prod_Icc_one_le_pow_of_sum_Icc_le {b : ℕ → ℝ} (hb : ∀ i ≥ 1, 0 ≤ b i) {l : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hsum : ∑ i ∈ Finset.Icc 1 k, b i ≤ l * (k : ℝ)) :
    ∏ i ∈ Finset.Icc 1 k, b i ≤ l ^ k := by
  rw [prod_Icc_one_eq_prod_range_shift]
  rw [sum_Icc_one_eq_sum_range_shift] at hsum
  exact prod_range_le_pow_of_sum_range_le (fun n ↦ hb (n + 1) (Nat.le_add_left 1 n)) hk hsum

/-- Every $\alpha$-series $a : \mathbb{N} \to \mathbb{R}$ admits $l \in (0, 1)$ and $N \ge 1$ such
that $\prod_{i=0}^{k-1} a_i \le l^k$ for all $k \ge N$. -/
theorem IsAlphaSeries.exists_prod_range_le_pow {a : ℕ → ℝ} (ha : IsAlphaSeries a) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ k : ℕ, N ≤ k →
      ∏ i ∈ Finset.range k, a i ≤ l ^ k := by
  rcases ha.exists_pos_threshold with ⟨l, hl0, hl1, N, hN1, hN⟩
  exact ⟨l, hl0, hl1, N, hN1, fun k hk ↦
    prod_range_le_pow_of_sum_range_le ha.nonneg (hN1.trans hk) (hN k hk)⟩

/-- Shifted prefix-product decay: if $n \mapsto b(n + 1)$ is an $\alpha$-series, there exist
$l \in (0, 1)$ and $N \ge 1$ such that $\prod_{i=0}^{k-1} b(i + 1) \le l^k$ for all $k \ge N$. -/
theorem IsAlphaSeries.exists_prod_range_shift_le_pow {b : ℕ → ℝ}
    (hb : IsAlphaSeries (fun n ↦ b (n + 1))) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ k : ℕ, N ≤ k →
      ∏ i ∈ Finset.range k, b (i + 1) ≤ l ^ k :=
  hb.exists_prod_range_le_pow

/-- One-indexed prefix-product decay: if $n \mapsto b(n + 1)$ is an $\alpha$-series, there exist
$l \in (0, 1)$ and $N \ge 1$ such that $\prod_{i=1}^k b_i \le l^k$ for all $k \ge N$. -/
theorem IsAlphaSeries.exists_prod_Icc_one_le_pow {b : ℕ → ℝ}
    (hb : IsAlphaSeries (fun n ↦ b (n + 1))) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ k : ℕ, N ≤ k →
      ∏ i ∈ Finset.Icc 1 k, b i ≤ l ^ k := by
  rcases hb.exists_prod_range_shift_le_pow with ⟨l, hl0, hl1, N, hN1, hN⟩
  refine ⟨l, hl0, hl1, N, hN1, fun k hk ↦ ?_⟩
  rw [prod_Icc_one_eq_prod_range_shift]
  exact hN k hk

/-- Finite geometric tail bound: for $l \in [0, 1)$ and all $n, p \in \mathbb{N}$,
$\sum_{j=0}^{p-1} l^{n + j} \le \frac{l^n}{1 - l}$. -/
theorem sum_range_pow_add_le_div_one_sub {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (n p : ℕ) :
    ∑ j ∈ Finset.range p, l ^ (n + j) ≤ l ^ n / (1 - l) := by
  have h1l : 0 < 1 - l := sub_pos.mpr hl1
  have hgeom : ∑ j ∈ Finset.range p, l ^ j = (1 - l ^ p) / (1 - l) := by
    rw [geom_sum_eq hl1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hle : ∑ j ∈ Finset.range p, l ^ j ≤ 1 / (1 - l) := by
    rw [hgeom]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hl0 p]) h1l.le
  calc
    ∑ j ∈ Finset.range p, l ^ (n + j) = l ^ n * ∑ j ∈ Finset.range p, l ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ pow_add l n j
    _ ≤ l ^ n * (1 / (1 - l)) := mul_le_mul_of_nonneg_left hle (pow_nonneg hl0 n)
    _ = l ^ n / (1 - l) := mul_one_div (l ^ n) (1 - l)

/-- Explicit geometric tail bound for prefix products: if $a_i \ge 0$, $l \in [0, 1)$, $N \ge 1$,
and $\sum_{i=0}^{k-1} a_i \le l k$ for all $k \ge N$, then for all $n \ge N$ and $p \in \mathbb{N}$,
$\sum_{j=0}^{p-1} \prod_{i=0}^{n + j - 1} a_i \le \frac{l^n}{1 - l}$. -/
theorem sum_range_prod_range_add_le_div_of_sum_range_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) {N : ℕ} (hN1 : 1 ≤ N)
    (hsum : ∀ k : ℕ, N ≤ k → ∑ i ∈ Finset.range k, a i ≤ l * (k : ℝ)) {n : ℕ} (hn : N ≤ n)
    (p : ℕ) :
    ∑ j ∈ Finset.range p, (∏ i ∈ Finset.range (n + j), a i) ≤ l ^ n / (1 - l) := by
  calc
    ∑ j ∈ Finset.range p, (∏ i ∈ Finset.range (n + j), a i) ≤
        ∑ j ∈ Finset.range p, l ^ (n + j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hnj : N ≤ n + j := hn.trans (Nat.le_add_right n j)
      exact prod_range_le_pow_of_sum_range_le ha (hN1.trans hnj) (hsum (n + j) hnj)
    _ ≤ l ^ n / (1 - l) := sum_range_pow_add_le_div_one_sub hl0 hl1 n p

/-- Interval-indexed geometric tail bound for prefix products over `Finset.Ico` from $n$ to
$n + p$. -/
theorem sum_Ico_prod_range_le_div_of_sum_range_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) {N : ℕ} (hN1 : 1 ≤ N)
    (hsum : ∀ k : ℕ, N ≤ k → ∑ i ∈ Finset.range k, a i ≤ l * (k : ℝ)) {n : ℕ} (hn : N ≤ n)
    (p : ℕ) :
    ∑ k ∈ Finset.Ico n (n + p), (∏ i ∈ Finset.range k, a i) ≤ l ^ n / (1 - l) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact sum_range_prod_range_add_le_div_of_sum_range_le ha hl0 hl1 hN1 hsum hn p

/-- One-indexed geometric tail bound: if $b_i \ge 0$ for $i \ge 1$, $l \in [0, 1)$, $N \ge 1$, and
$\sum_{i=1}^k b_i \le l k$ for all $k \ge N$, then for every $n \ge N$ and $p \in \mathbb{N}$,
$\sum_{j=0}^{p-1} \prod_{i=1}^{n + j} b_i \le \frac{l^n}{1 - l}$. -/
theorem sum_range_prod_Icc_one_add_le_div_of_sum_Icc_le {b : ℕ → ℝ} (hb : ∀ i ≥ 1, 0 ≤ b i)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) {N : ℕ} (hN1 : 1 ≤ N)
    (hsum : ∀ k : ℕ, N ≤ k → ∑ i ∈ Finset.Icc 1 k, b i ≤ l * (k : ℝ)) {n : ℕ} (hn : N ≤ n)
    (p : ℕ) :
    ∑ j ∈ Finset.range p, (∏ i ∈ Finset.Icc 1 (n + j), b i) ≤ l ^ n / (1 - l) := by
  simp only [prod_Icc_one_eq_prod_range_shift]
  refine sum_range_prod_range_add_le_div_of_sum_range_le
    (fun m ↦ hb (m + 1) (Nat.le_add_left 1 m)) hl0 hl1 hN1 (fun k hk ↦ ?_) hn p
  rw [← sum_Icc_one_eq_sum_range_shift]
  exact hsum k hk

/-- Weighted summability of prefix products: if $a_i \ge 0$, $C \ge 0$, $l \ge 0$, $C l < 1$, and
$\sum_{i=0}^{k-1} a_i \le l k$ for all $k \ge N$, then
$\sum_{k=0}^\infty C^k \prod_{i=0}^{k-1} a_i$ is summable. -/
theorem summable_pow_mul_prod_range_of_sum_range_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    {C l : ℝ} (hC : 0 ≤ C) (hl0 : 0 ≤ l) (hCl : C * l < 1) {N : ℕ}
    (hsum : ∀ k : ℕ, N ≤ k → ∑ i ∈ Finset.range k, a i ≤ l * (k : ℝ)) :
    Summable (fun k ↦ C ^ k * ∏ i ∈ Finset.range k, a i) := by
  have hgeom : Summable (fun k : ℕ ↦ (C * l) ^ k) :=
    summable_geometric_of_lt_one (mul_nonneg hC hl0) hCl
  rw [← summable_nat_add_iff (max N 1)] at hgeom ⊢
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg hC _) (Finset.prod_nonneg fun i _ ↦ ha i)) (fun k ↦ ?_) hgeom
  have hk1 : 1 ≤ k + max N 1 := (le_max_right N 1).trans (Nat.le_add_left _ k)
  have hkN : N ≤ k + max N 1 := (le_max_left N 1).trans (Nat.le_add_left _ k)
  calc
    C ^ (k + max N 1) * ∏ i ∈ Finset.range (k + max N 1), a i ≤
        C ^ (k + max N 1) * l ^ (k + max N 1) :=
      mul_le_mul_of_nonneg_left
        (prod_range_le_pow_of_sum_range_le ha hk1 (hsum _ hkN)) (pow_nonneg hC _)
    _ = (C * l) ^ (k + max N 1) := (mul_pow C l _).symm

/-- One-indexed weighted summability of prefix products: if $b_i \ge 0$ for $i \ge 1$, $C \ge 0$,
$l \ge 0$, $C l < 1$, and $\sum_{i=1}^k b_i \le l k$ for all $k \ge N$, then
$\sum_{k=0}^\infty C^k \prod_{i=1}^k b_i$ is summable. -/
theorem summable_pow_mul_prod_Icc_one_of_sum_Icc_le {b : ℕ → ℝ} (hb : ∀ i ≥ 1, 0 ≤ b i)
    {C l : ℝ} (hC : 0 ≤ C) (hl0 : 0 ≤ l) (hCl : C * l < 1) {N : ℕ}
    (hsum : ∀ k : ℕ, N ≤ k → ∑ i ∈ Finset.Icc 1 k, b i ≤ l * (k : ℝ)) :
    Summable (fun k ↦ C ^ k * ∏ i ∈ Finset.Icc 1 k, b i) := by
  simp only [prod_Icc_one_eq_prod_range_shift]
  refine summable_pow_mul_prod_range_of_sum_range_le (N := N)
    (fun n ↦ hb (n + 1) (Nat.le_add_left 1 n)) hC hl0 hCl fun k hk ↦ ?_
  rw [← sum_Icc_one_eq_sum_range_shift]
  exact hsum k hk

/-- For every $\alpha$-series $a : \mathbb{N} \to \mathbb{R}$, the series of prefix products
$\sum_{k=0}^\infty \prod_{i=0}^{k-1} a_i$ is summable. -/
theorem IsAlphaSeries.summable_prod_range {a : ℕ → ℝ} (ha : IsAlphaSeries a) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, a i) := by
  rcases ha.2 with ⟨l, hl0, hl1, N, hN⟩
  simpa using summable_pow_mul_prod_range_of_sum_range_le ha.nonneg zero_le_one hl0.le
    (by simpa using hl1) hN

/-- For every $\alpha$-series $a : \mathbb{N} \to \mathbb{R}$, the prefix products
$\prod_{i=0}^{k-1} a_i$ converge to $0$ as $k \to \infty$. -/
theorem IsAlphaSeries.tendsto_prod_range_atTop_zero {a : ℕ → ℝ} (ha : IsAlphaSeries a) :
    Tendsto (fun k ↦ ∏ i ∈ Finset.range k, a i) atTop (nhds 0) :=
  ha.summable_prod_range.tendsto_atTop_zero

/-- One-indexed summability: if $n \mapsto b(n + 1)$ is an $\alpha$-series, then
$\sum_{k=0}^\infty \prod_{i=1}^k b_i$ is summable. -/
theorem IsAlphaSeries.summable_prod_Icc_one {b : ℕ → ℝ}
    (hb : IsAlphaSeries (fun n ↦ b (n + 1))) :
    Summable (fun k ↦ ∏ i ∈ Finset.Icc 1 k, b i) := by
  simpa only [prod_Icc_one_eq_prod_range_shift] using hb.summable_prod_range

/-- One-indexed convergence to zero: if $n \mapsto b(n + 1)$ is an $\alpha$-series, then
$\prod_{i=1}^k b_i \to 0$ as $k \to \infty$. -/
theorem IsAlphaSeries.tendsto_prod_Icc_one_atTop_zero {b : ℕ → ℝ}
    (hb : IsAlphaSeries (fun n ↦ b (n + 1))) :
    Tendsto (fun k ↦ ∏ i ∈ Finset.Icc 1 k, b i) atTop (nhds 0) :=
  hb.summable_prod_Icc_one.tendsto_atTop_zero

/-- Multiplicative step-recursion bound: if $a_i \ge 0$ and $u_{i+1} \le a_i u_i$ for all
$i \in \mathbb{N}$, then $u_n \le \bigl(\prod_{i=0}^{n-1} a_i\bigr) u_0$ for all
$n \in \mathbb{N}$. -/
theorem le_prod_range_mul_of_succ_le_mul {u a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hstep : ∀ i, u (i + 1) ≤ a i * u i) (n : ℕ) :
    u n ≤ (∏ i ∈ Finset.range n, a i) * u 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      u (k + 1) ≤ a k * u k := hstep k
      _ ≤ a k * ((∏ i ∈ Finset.range k, a i) * u 0) :=
        mul_le_mul_of_nonneg_left ih (ha k)
      _ = (∏ i ∈ Finset.range (k + 1), a i) * u 0 := by
        rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range k, a i) (a k), mul_assoc]

/-- One-indexed multiplicative step-recursion bound: if $b_i \ge 0$ for $i \ge 1$ and
$u_{i+1} \le b_{i+1} u_i$ for all $i \in \mathbb{N}$, then
$u_n \le \bigl(\prod_{i=1}^n b_i\bigr) u_0$ for all $n \in \mathbb{N}$. -/
theorem le_prod_Icc_one_mul_of_succ_le_mul {u b : ℕ → ℝ} (hb : ∀ i ≥ 1, 0 ≤ b i)
    (hstep : ∀ i, u (i + 1) ≤ b (i + 1) * u i) (n : ℕ) :
    u n ≤ (∏ i ∈ Finset.Icc 1 n, b i) * u 0 := by
  rw [prod_Icc_one_eq_prod_range_shift]
  exact le_prod_range_mul_of_succ_le_mul (fun i ↦ hb (i + 1) (Nat.le_add_left 1 i)) hstep n

end AlphaSeriesProductDecay

end PaperLib.Topology.FixedPoint.AlphaSeries
