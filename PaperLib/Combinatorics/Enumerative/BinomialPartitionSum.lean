module

public import PaperLib.Combinatorics.Enumerative.BinomialConvolution
public import PaperLib.Combinatorics.Enumerative.Partition
public import Mathlib.Data.Finsupp.Weight

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Binomial Partition Sums, Weighted Monomial Bounds, and Pentagonal DP

This module develops the binomial partition sum
$$p(n, k) = \begin{cases}
  \sum_{j = 0}^{k} \binom{n - j}{k - j} p(j), & k \le n, \\
  0, & n < k,
\end{cases}$$
where $p(j) = |\mathcal{P}(j)|$ is the integer partition function `Fintype.card j.Partition`.
It provides the complete boundary, recurrence, binomial-convolution bridge, and finite-difference
API, proves the generating-function bound
$\#\{m : \mathrm{Fin}\, n \to_0 \mathbb{N} \mid \sum_i w_i m_i \le k\} \le p(n, k)$
for weighted monomials when the weights cover $\{1, \dots, k\}$, and constructs a fast computable
pentagonal dynamic-programming evaluator (`PaperLib.Nat.partitionDP` and
`PaperLib.Nat.binomPartitionSumCompute`) suitable for kernel verification via `decide`.

## Main definitions

- `PaperLib.Nat.binomPartitionSum`: guarded binomial partition sum $p(n, k)$.
- `PaperLib.Nat.partitionListAt`, `PaperLib.Nat.partitionDPStep`,
  `PaperLib.Nat.partitionDPTableAux`, `PaperLib.Nat.partitionDPTable`,
  `PaperLib.Nat.partitionDP`: pure list-based pentagonal dynamic-programming evaluator for $p(N)$.
- `PaperLib.Nat.binomPartitionSumLoop`, `PaperLib.Nat.binomPartitionSumCompute`: single-pass
  computable evaluator for $p(n, k)$ using the reversed partition DP table.

## Main results

- `PaperLib.Nat.binomPartitionSum_def`, `PaperLib.Nat.binomPartitionSum_def_of_le`,
  `PaperLib.Nat.binomPartitionSum_eq_zero_of_lt`, `PaperLib.Nat.binomPartitionSum_zero_right`,
  `PaperLib.Nat.binomPartitionSum_zero_left`, `PaperLib.Nat.binomPartitionSum_one_right`,
  `PaperLib.Nat.binomPartitionSum_eq_binomConv`: boundary identities and bridge to
  `PaperLib.Combinatorics.binomConv`.
- `PaperLib.Nat.binomPartitionSum_succ_left`, `PaperLib.Nat.binomPartitionSum_self_succ`,
  `PaperLib.Nat.binomPartitionSum_succ_self`, `PaperLib.Nat.int_mul_binomPartitionSum_sub`:
  Pascal, diagonal, sub-diagonal, and finite-difference recurrences.
- `PaperLib.Nat.coeff_mk_one_pow_mul_partitionSeries`,
  `PaperLib.Nat.card_weighted_finsupp_le_binomPartitionSum`: power-series generating identity and
  weighted monomial count upper bound by $p(n, k)$.
- `PaperLib.Nat.partitionDP_eq`, `PaperLib.Nat.binomPartitionSumCompute_eq`,
  `PaperLib.Nat.card_partition_50`, `PaperLib.Nat.binomPartitionSum_50_26`: correctness theorems
  for the pentagonal DP evaluators and concrete verified evaluations.

## References

- G. E. Andrews, *The Theory of Partitions*, Cambridge Mathematical Library, Cambridge University
  Press, 1984. ISBN `9780521302227`, DOI `10.1017/cbo9780511608650`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997.
  ISBN `9780521553094`, DOI `10.1017/cbo9780511805967`.
- A. Björklund, T. Husfeldt, and M. Koivisto, *Set Partitioning via Inclusion-Exclusion*,
  SIAM Journal on Computing 39(2) (2009), 546–563. DOI `10.1137/070683933`.
- N. Linial and N. Nisan, *Approximate Inclusion-Exclusion*, Combinatorica 10(4) (1990),
  349–365. DOI `10.1007/bf02128670`.
-/

public section

open scoped PowerSeries PowerSeries.WithPiTopology

namespace PaperLib.Nat

/-- The binomial partition sum
$$p(n, k) = \sum_{j = 0}^{k} \binom{n - j}{k - j} p(j)$$
for $k \le n$, guarded to $0$ when $n < k$. -/
def binomPartitionSum (n k : ℕ) : ℕ :=
  if k ≤ n then
    ∑ j ∈ Finset.range (k + 1), (n - j).choose (k - j) * Fintype.card j.Partition
  else 0

/-- Definitional unfolding of `PaperLib.Nat.binomPartitionSum`. -/
theorem binomPartitionSum_def (n k : ℕ) :
    binomPartitionSum n k =
      if k ≤ n then
        ∑ j ∈ Finset.range (k + 1), (n - j).choose (k - j) * Fintype.card j.Partition
      else 0 := by
  rfl

/-- Formula for `PaperLib.Nat.binomPartitionSum n k` when `k ≤ n`. -/
theorem binomPartitionSum_def_of_le {n k : ℕ} (h : k ≤ n) :
    binomPartitionSum n k =
      ∑ j ∈ Finset.range (k + 1), (n - j).choose (k - j) * Fintype.card j.Partition := by
  simp only [binomPartitionSum, h, ↓reduceIte]

/-- `PaperLib.Nat.binomPartitionSum n k` vanishes whenever `n < k`. -/
theorem binomPartitionSum_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    binomPartitionSum n k = 0 := by
  simp only [binomPartitionSum, Nat.not_le_of_lt h, ↓reduceIte]

/-- At `k = 0`, `binomPartitionSum n 0 = 1`. -/
@[simp]
theorem binomPartitionSum_zero_right (n : ℕ) :
    binomPartitionSum n 0 = 1 := by
  rw [binomPartitionSum_def_of_le (Nat.zero_le n), Finset.sum_range_one]
  simp

/-- At `n = 0`, `binomPartitionSum 0 k` equals `1` if `k = 0` and `0` otherwise. -/
@[simp]
theorem binomPartitionSum_zero_left (k : ℕ) :
    binomPartitionSum 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [binomPartitionSum_eq_zero_of_lt (Nat.succ_pos k)]
    simp

/-- At `k = 1` with `1 ≤ n`, `binomPartitionSum n 1 = n + 1`. -/
theorem binomPartitionSum_one_right {n : ℕ} (hn : 1 ≤ n) :
    binomPartitionSum n 1 = n + 1 := by
  rw [binomPartitionSum_def_of_le hn, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Bridge between `PaperLib.Nat.binomPartitionSum n k` and `PaperLib.Combinatorics.binomConv`
of the partition numbers at `l = n - k`. -/
theorem binomPartitionSum_eq_binomConv {n k : ℕ} (hkn : k ≤ n) :
    (binomPartitionSum n k : ℝ) =
      PaperLib.Combinatorics.binomConv (fun j ↦ (Fintype.card j.Partition : ℝ)) n (n - k) := by
  rw [binomPartitionSum_def_of_le hkn, PaperLib.Combinatorics.binomConv_def]
  push_cast
  symm
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ n + 1)]
  have htail : ∑ j ∈ Finset.Ico (k + 1) (n + 1),
      ((n - j).choose (n - k) : ℝ) * (Fintype.card j.Partition : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hsub : n - j - (k - j) = n - k := by omega
  rw [← hsub, Nat.choose_symm (by omega : k - j ≤ n - j)]

/-- Pascal recurrence for `PaperLib.Nat.binomPartitionSum`: for `1 ≤ k` and `k ≤ n`,
`binomPartitionSum (n + 1) k = binomPartitionSum n k + binomPartitionSum n (k - 1)`. -/
theorem binomPartitionSum_succ_left {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    binomPartitionSum (n + 1) k = binomPartitionSum n k + binomPartitionSum n (k - 1) := by
  rw [binomPartitionSum_def_of_le (by omega), binomPartitionSum_def_of_le hkn,
    binomPartitionSum_def_of_le (by omega)]
  have hkm : k - 1 + 1 = k := by omega
  rw [Finset.sum_range_succ _ k, Finset.sum_range_succ _ k, hkm, Nat.sub_self,
    Nat.choose_zero_right]
  have hsum :
      ∑ j ∈ Finset.range k, (n + 1 - j).choose (k - j) * Fintype.card j.Partition =
        ∑ j ∈ Finset.range k, (n - j).choose (k - j) * Fintype.card j.Partition +
          ∑ j ∈ Finset.range k, (n - j).choose (k - 1 - j) * Fintype.card j.Partition := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have h1 : n + 1 - j = (n - j) + 1 := by omega
    have h2 : k - j = (k - 1 - j) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ']
    ring
  rw [hsum]
  simp only [Nat.choose_zero_right, one_mul]
  ring

/-- Diagonal recurrence: `binomPartitionSum (n + 1) (n + 1) = binomPartitionSum n n + p(n + 1)`. -/
theorem binomPartitionSum_self_succ (n : ℕ) :
    binomPartitionSum (n + 1) (n + 1) = binomPartitionSum n n + Fintype.card (n + 1).Partition := by
  rw [binomPartitionSum_def_of_le le_rfl, binomPartitionSum_def_of_le le_rfl,
    Finset.sum_range_succ _ (n + 1), Nat.sub_self, Nat.choose_self, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.choose_self, Nat.choose_self]

/-- Sub-diagonal recurrence: for `1 ≤ n`,
`binomPartitionSum (n + 1) n = binomPartitionSum n n + binomPartitionSum n (n - 1)`. -/
theorem binomPartitionSum_succ_self {n : ℕ} (hn : 1 ≤ n) :
    binomPartitionSum (n + 1) n = binomPartitionSum n n + binomPartitionSum n (n - 1) :=
  binomPartitionSum_succ_left hn le_rfl

/-- Finite-difference identity for consecutive `PaperLib.Nat.binomPartitionSum` values: for
`1 ≤ k ≤ n`, `(n + 1 - k : ℤ) * (p(n, k) - p(n, k - 1)) =
  ∑ j ∈ Finset.range (k + 1), (n + 1 - 2 * k + j) * (n - j).choose (k - j) * p(j)`. -/
theorem int_mul_binomPartitionSum_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n + 1 - k : ℤ) * ((binomPartitionSum n k : ℤ) - (binomPartitionSum n (k - 1) : ℤ)) =
      ∑ j ∈ Finset.range (k + 1),
        ((n + 1 : ℤ) - 2 * k + j) * ((n - j).choose (k - j) : ℤ) *
          (Fintype.card j.Partition : ℤ) := by
  rw [binomPartitionSum_def_of_le hkn, binomPartitionSum_def_of_le (by omega)]
  have hkm : k - 1 + 1 = k := by omega
  rw [hkm]
  push_cast
  rw [Finset.sum_range_succ _ k, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum,
    add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range k,
      (n + 1 - k : ℤ) * (((n - j).choose (k - j) : ℤ) * (Fintype.card j.Partition : ℤ)) -
        (n + 1 - k : ℤ) * (((n - j).choose (k - 1 - j) : ℤ) * (Fintype.card j.Partition : ℤ)) =
      ((n + 1 : ℤ) - 2 * k + j) * ((n - j).choose (k - j) : ℤ) *
        (Fintype.card j.Partition : ℤ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hnat : (n - j).choose (k - 1 - j) * (n + 1 - k) =
        (n - j).choose (k - j) * (k - j) := by
      have hk1 : k - j = (k - 1 - j) + 1 := by omega
      have hsub : n - j - (k - 1 - j) = n + 1 - k := by omega
      rw [← hsub, hk1, Nat.choose_succ_right_eq]
    have hint : ((n - j).choose (k - 1 - j) : ℤ) * ((n + 1 - k : ℕ) : ℤ) =
        ((n - j).choose (k - j) : ℤ) * ((k - j : ℕ) : ℤ) := by
      exact_mod_cast hnat
    have hsub_nk : ((n + 1 - k : ℕ) : ℤ) = (n + 1 : ℤ) - k := by omega
    have hsub_kj : ((k - j : ℕ) : ℤ) = (k : ℤ) - j := by omega
    rw [hsub_nk, hsub_kj] at hint
    calc
      (n + 1 - k : ℤ) * (((n - j).choose (k - j) : ℤ) * (Fintype.card j.Partition : ℤ)) -
          (n + 1 - k : ℤ) * (((n - j).choose (k - 1 - j) : ℤ) * (Fintype.card j.Partition : ℤ))
        = ((n + 1 - k : ℤ) * ((n - j).choose (k - j) : ℤ) -
            ((n - j).choose (k - 1 - j) : ℤ) * ((n + 1 : ℤ) - k)) *
              (Fintype.card j.Partition : ℤ) := by ring
      _ = ((n + 1 - k : ℤ) * ((n - j).choose (k - j) : ℤ) -
            ((n - j).choose (k - j) : ℤ) * ((k : ℤ) - j)) *
              (Fintype.card j.Partition : ℤ) := by rw [hint]
      _ = ((n + 1 : ℤ) - 2 * k + j) * ((n - j).choose (k - j) : ℤ) *
            (Fintype.card j.Partition : ℤ) := by ring
  rw [Finset.sum_range_succ _ k]
  congr 1
  · exact Finset.sum_congr rfl hterm
  · simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    ring

/-! ### Generating-Function Representation and Weighted Monomial Bound -/

/-- Generating-function coefficient identity: for `k ≤ n` and any commutative ring `R`,
`binomPartitionSum n k` is the `k`-th coefficient of `(1 - X) ^ (-(n - k + 1)) * P(X)`. -/
theorem coeff_mk_one_pow_mul_partitionSeries (R : Type*) [CommRing R] {n k : ℕ}
    (hkn : k ≤ n) :
    PowerSeries.coeff k
      ((PowerSeries.mk 1 : R⟦X⟧) ^ (n - k + 1) * Nat.Partition.partitionSeries R) =
      (binomPartitionSum n k : R) := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.mk_one_pow_eq_mk_choose_add, binomPartitionSum_def_of_le hkn]
  push_cast
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simp only [Nat.Partition.coeff_partitionSeries, PowerSeries.coeff_mk]
  have hadd : n - k + (k - j) = n - j := by omega
  have hsub : n - j - (k - j) = n - k := by omega
  rw [hadd, ← hsub, Nat.choose_symm (by omega : k - j ≤ n - j), mul_comm]

private lemma coeff_nonneg_mul {f g : ℤ⟦X⟧}
    (hf : ∀ m, 0 ≤ PowerSeries.coeff m f) (hg : ∀ m, 0 ≤ PowerSeries.coeff m g) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (f * g) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun ab _ ↦ mul_nonneg (hf ab.1) (hg ab.2)

private lemma coeff_nonneg_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ⟦X⟧)
    (hf : ∀ i ∈ s, ∀ m, 0 ≤ PowerSeries.coeff m (f i)) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_nonneg_mul (hf a (Finset.mem_insert_self a s))
      (fun k ↦ ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) k) m

private lemma coeff_le_coeff_mul_of_nonneg {f g : ℤ⟦X⟧}
    (hf : ∀ m, 0 ≤ PowerSeries.coeff m f) (hg : ∀ m, 0 ≤ PowerSeries.coeff m g)
    (hg0 : PowerSeries.constantCoeff g = 1) (k : ℕ) :
    PowerSeries.coeff k f ≤ PowerSeries.coeff k (f * g) := by
  rw [PowerSeries.coeff_mul]
  have hmem : (k, 0) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (add_zero k)
  have hle := Finset.single_le_sum (fun ab _ ↦ mul_nonneg (hf ab.1) (hg ab.2)) hmem
  rwa [PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_one] at hle

private lemma expand_mk_one_mul_geom_sum {d : ℕ} (hd : d ≠ 0) :
    PowerSeries.expand d hd (PowerSeries.mk 1 : ℤ⟦X⟧) *
      (∑ r ∈ Finset.range d, (PowerSeries.X : ℤ⟦X⟧) ^ r) = PowerSeries.mk 1 := by
  have hgeom : (∑ r ∈ Finset.range d, (PowerSeries.X : ℤ⟦X⟧) ^ r) * (1 - PowerSeries.X) =
      1 - (PowerSeries.X : ℤ⟦X⟧) ^ d :=
    geom_sum_mul_neg (PowerSeries.X : ℤ⟦X⟧) d
  have hexp : PowerSeries.expand d hd (1 - PowerSeries.X : ℤ⟦X⟧) =
      1 - (PowerSeries.X : ℤ⟦X⟧) ^ d := by
    rw [map_sub, map_one, PowerSeries.expand_X]
  have h1 : (PowerSeries.mk 1 : ℤ⟦X⟧) * (1 - PowerSeries.X) = 1 := by
    have hmk : (PowerSeries.mk fun _ : ℕ ↦ (1 : ℤ)) = PowerSeries.mk 1 := rfl
    simpa [hmk] using TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (1 : ℤ)
  have hprod :
      (PowerSeries.expand d hd (PowerSeries.mk 1 : ℤ⟦X⟧) *
        ∑ r ∈ Finset.range d, (PowerSeries.X : ℤ⟦X⟧) ^ r) * (1 - PowerSeries.X) = 1 := by
    calc
      (PowerSeries.expand d hd (PowerSeries.mk 1 : ℤ⟦X⟧) *
          ∑ r ∈ Finset.range d, (PowerSeries.X : ℤ⟦X⟧) ^ r) * (1 - PowerSeries.X)
        = PowerSeries.expand d hd (PowerSeries.mk 1 : ℤ⟦X⟧) *
            ((∑ r ∈ Finset.range d, (PowerSeries.X : ℤ⟦X⟧) ^ r) * (1 - PowerSeries.X)) := by
          ring
      _ = PowerSeries.expand d hd (PowerSeries.mk 1 : ℤ⟦X⟧) *
            PowerSeries.expand d hd (1 - PowerSeries.X : ℤ⟦X⟧) := by rw [hgeom, hexp]
      _ = PowerSeries.expand d hd ((PowerSeries.mk 1 : ℤ⟦X⟧) * (1 - PowerSeries.X)) := by
          rw [← map_mul]
      _ = 1 := by rw [h1, map_one]
  calc
    PowerSeries.expand d hd (PowerSeries.mk 1 : ℤ⟦X⟧) *
        ∑ r ∈ Finset.range d, (PowerSeries.X : ℤ⟦X⟧) ^ r
      = (PowerSeries.expand d hd (PowerSeries.mk 1 : ℤ⟦X⟧) *
          ∑ r ∈ Finset.range d, (PowerSeries.X : ℤ⟦X⟧) ^ r) *
            ((1 - PowerSeries.X) * (PowerSeries.mk 1 : ℤ⟦X⟧)) := by
          rw [mul_comm (1 - PowerSeries.X), h1, mul_one]
    _ = ((PowerSeries.expand d hd (PowerSeries.mk 1 : ℤ⟦X⟧) *
          ∑ r ∈ Finset.range d, (PowerSeries.X : ℤ⟦X⟧) ^ r) * (1 - PowerSeries.X)) *
            (PowerSeries.mk 1 : ℤ⟦X⟧) := by ring
    _ = PowerSeries.mk 1 := by rw [hprod, one_mul]

private lemma expand_mk_one_eq_tsum (i : ℕ) :
    let _ : TopologicalSpace ℤ := ⊥
    PowerSeries.expand (i + 1) (Nat.succ_ne_zero i) (PowerSeries.mk 1 : ℤ⟦X⟧) =
      ∑' r : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * r) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hsum : Summable (fun r : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * r)) := by
    apply PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun m ↦ Filter.eventually_atTop.mpr ⟨m + 1, ?_⟩
    intro r hr
    rw [PowerSeries.order_X_pow]
    norm_cast
    nlinarith
  ext m
  rw [PowerSeries.coeff_expand,
    hsum.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℤ m)]
  simp only [PowerSeries.coeff_X_pow]
  by_cases hdvd : i + 1 ∣ m
  · obtain ⟨r₀, rfl⟩ := hdvd
    have hif : (i + 1 ∣ (i + 1) * r₀) := ⟨r₀, rfl⟩
    simp only [hif, ↓reduceIte, PowerSeries.coeff_mk, Pi.one_apply]
    rw [tsum_eq_single r₀]
    · simp
    · intro r hr
      have hne : (i + 1) * r₀ ≠ (i + 1) * r := fun heq ↦
        hr (Nat.mul_left_cancel (Nat.succ_pos i) heq).symm
      simp [hne]
  · simp only [hdvd, ↓reduceIte]
    have hne : ∀ r : ℕ, m ≠ (i + 1) * r := fun r heq ↦ hdvd ⟨r, heq⟩
    simp [hne]

private lemma coeff_prod_range_expand_mk_one {j k : ℕ} (hjk : j ≤ k) :
    PowerSeries.coeff j
      (∏ i ∈ Finset.range k,
        PowerSeries.expand (i + 1) (Nat.succ_ne_zero i) (PowerSeries.mk 1 : ℤ⟦X⟧)) =
      (Fintype.card j.Partition : ℤ) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let m : ℕ → ℕ+ := fun i ↦ ⟨i + 1, Nat.succ_pos i⟩
  have hm : ∀ n : ℕ, {i | (m i : ℕ) ≤ n}.Finite := by
    intro n
    exact (Set.finite_lt_nat n).subset fun i hi ↦ by
      simp only [Set.mem_ofPred_eq, m, PNat.mk_coe] at hi ⊢
      omega
  have htprod :
      (∏' i : ℕ, PowerSeries.expand (m i) (m i).ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧)) =
        Nat.Partition.partitionSeries ℤ := by
    rw [Nat.Partition.partitionSeries_eq_tprod ℤ]
    refine congrArg tprod (funext fun i ↦ ?_)
    exact expand_mk_one_eq_tsum i
  have hsub :
      PowerSeries.coeff j
        (∏' i : ℕ, PowerSeries.expand (m i) (m i).ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧)) =
      PowerSeries.coeff j
        (∏ i ∈ Finset.range k,
          PowerSeries.expand (m i) (m i).ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧)) := by
    refine PowerSeries.coeff_tprod_expand hm (fun _ ↦ by simp) fun i hi ↦ ?_
    simp only [m, PNat.mk_coe] at hi
    rw [Finset.mem_range]
    omega
  rw [htprod, Nat.Partition.coeff_partitionSeries] at hsub
  exact hsub.symm

/-- **Weighted monomial count bound**: if $w : \mathrm{Fin}\, n \to \mathbb{N}$ takes values in
$\{1, \dots, k\}$ (`1 ≤ k`) and attains every value $s \in \{1, \dots, k\}$, then the number of
exponents $m : \mathrm{Fin}\, n \to_0 \mathbb{N}$ of weight $\sum_i w_i m_i \le k$ is at most
$p(n, k)$. -/
theorem card_weighted_finsupp_le_binomPartitionSum {n k : ℕ} (hk : 1 ≤ k)
    (w : Fin n → ℕ) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ k)
    (hrep : ∀ s, 1 ≤ s → s ≤ k → ∃ i, w i = s) :
    Nat.card {m : Fin n →₀ ℕ // Finsupp.weight w m ≤ k} ≤ binomPartitionSum n k := by
  classical
  cases k with
  | zero => exact absurd hk (by omega)
  | succ k' =>
    set k := k' + 1
    let wPlus : Fin n → ℕ+ := fun i ↦ ⟨w i, (hw i).1⟩
    let S : Finset (Fin n →₀ ℕ) :=
      (Finset.range (k + 1)).biUnion (Finset.univ.weightedFinsuppAntidiag wPlus)
    have hmemS : ∀ m : Fin n →₀ ℕ, m ∈ S ↔ Finsupp.weight w m ≤ k := by
      intro m
      dsimp only [S]
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_weightedFinsuppAntidiag,
        Finset.subset_univ, true_and]
      have hwt : ∑ i : Fin n, (wPlus i : ℕ) * m i = Finsupp.weight w m := by
        rw [Finsupp.weight_eq_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_eq_mul, mul_comm]
        rfl
      simp_rw [hwt]
      constructor
      · rintro ⟨j, hj, rfl⟩
        omega
      · intro hle
        exact ⟨Finsupp.weight w m, by omega, rfl⟩
    have hcard_eq : Nat.card {m : Fin n →₀ ℕ // Finsupp.weight w m ≤ k} = S.card := by
      have hcongr := Nat.card_congr (Equiv.subtypeEquivRight hmemS)
      rw [← hcongr, Nat.card_eq_finsetCard]
    have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ)
        (Finset.univ.weightedFinsuppAntidiag wPlus) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro m hm₁ hm₂
      rw [Finset.mem_weightedFinsuppAntidiag] at hm₁ hm₂
      exact hne (hm₁.2.symm.trans hm₂.2)
    have hScard : S.card =
        ∑ j ∈ Finset.range (k + 1), (Finset.univ.weightedFinsuppAntidiag wPlus j).card :=
      Finset.card_biUnion hdisj
    let F : ℤ⟦X⟧ :=
      ∏ i : Fin n, PowerSeries.expand (wPlus i) (wPlus i).ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧)
    have hFcoeff : ∀ j : ℕ,
        PowerSeries.coeff j F = ((Finset.univ.weightedFinsuppAntidiag wPlus j).card : ℤ) := by
      intro j
      dsimp [F]
      rw [PowerSeries.coeff_prod_expand]
      simp [PowerSeries.coeff_mk]
    have hAcoeff : PowerSeries.coeff k ((PowerSeries.mk 1 : ℤ⟦X⟧) * F) = (S.card : ℤ) := by
      rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        hScard]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hFcoeff j, PowerSeries.coeff_mk, Pi.one_apply, mul_one]
    let rep : Fin k → Fin n := fun s ↦ Classical.choose (hrep (s.1 + 1) (Nat.succ_pos _) s.isLt)
    have hrep_val : ∀ s : Fin k, w (rep s) = s.1 + 1 := fun s ↦
      Classical.choose_spec (hrep (s.1 + 1) (Nat.succ_pos _) s.isLt)
    have hrep_inj : Function.Injective rep := by
      intro s₁ s₂ hs
      have hval : w (rep s₁) = w (rep s₂) := congrArg w hs
      rw [hrep_val, hrep_val] at hval
      exact Fin.ext (Nat.succ.inj hval)
    let Rset : Finset (Fin n) := Finset.univ.image rep
    have hRcard : Rset.card = k := by
      rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_fin]
    have hkn : k ≤ n := by
      simpa [hRcard] using Finset.card_le_univ Rset
    let Q : ℤ⟦X⟧ :=
      ∏ i ∈ Finset.univ \ Rset, ∑ r ∈ Finset.range (w i), (PowerSeries.X : ℤ⟦X⟧) ^ r
    have hF_nonneg : ∀ m, 0 ≤ PowerSeries.coeff m F := by
      intro m
      rw [hFcoeff]
      exact Nat.cast_nonneg _
    have hA_nonneg : ∀ m, 0 ≤ PowerSeries.coeff m ((PowerSeries.mk 1 : ℤ⟦X⟧) * F) :=
      coeff_nonneg_mul (fun _ ↦ by simp) hF_nonneg
    have hQ_nonneg : ∀ m, 0 ≤ PowerSeries.coeff m Q := by
      refine coeff_nonneg_prod _ _ fun i _ m ↦ ?_
      rw [map_sum]
      refine Finset.sum_nonneg fun r _ ↦ ?_
      rw [PowerSeries.coeff_X_pow]
      split_ifs <;> norm_num
    have hQ0 : PowerSeries.constantCoeff Q = 1 := by
      dsimp [Q]
      rw [map_prod]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [map_sum, Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0
        rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hr0]
      · intro h0
        exfalso
        exact h0 (Finset.mem_range.mpr (hw i).1)
    have hle_mul : PowerSeries.coeff k ((PowerSeries.mk 1 : ℤ⟦X⟧) * F) ≤
        PowerSeries.coeff k (((PowerSeries.mk 1 : ℤ⟦X⟧) * F) * Q) :=
      coeff_le_coeff_mul_of_nonneg hA_nonneg hQ_nonneg hQ0 k
    have hF_split : F =
        (∏ i ∈ Finset.univ \ Rset,
          PowerSeries.expand (wPlus i) (wPlus i).ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧)) *
        (∏ i ∈ Rset,
          PowerSeries.expand (wPlus i) (wPlus i).ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧)) := by
      dsimp [F]
      rw [← Finset.prod_sdiff (Finset.subset_univ Rset)]
    have hQ_cancel :
        (∏ i ∈ Finset.univ \ Rset,
          PowerSeries.expand (wPlus i) (wPlus i).ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧)) * Q =
        (PowerSeries.mk 1 : ℤ⟦X⟧) ^ (n - k) := by
      dsimp [Q]
      rw [← Finset.prod_mul_distrib]
      have hconst :
          ∏ i ∈ Finset.univ \ Rset,
            (PowerSeries.expand (wPlus i) (wPlus i).ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧) *
              ∑ r ∈ Finset.range (w i), (PowerSeries.X : ℤ⟦X⟧) ^ r) =
          ∏ _i ∈ Finset.univ \ Rset, (PowerSeries.mk 1 : ℤ⟦X⟧) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact expand_mk_one_mul_geom_sum (wPlus i).ne_zero
      rw [hconst, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ Rset),
        Finset.card_univ, Fintype.card_fin, hRcard]
    have hR_prod :
        (∏ i ∈ Rset,
          PowerSeries.expand (wPlus i) (wPlus i).ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧)) =
        ∏ i ∈ Finset.range k,
          PowerSeries.expand (i + 1) (Nat.succ_ne_zero i) (PowerSeries.mk 1 : ℤ⟦X⟧) := by
      dsimp [Rset]
      rw [Finset.prod_image (fun x _ y _ h ↦ hrep_inj h), Finset.prod_range]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      have hws : (wPlus (rep s) : ℕ) = s.1 + 1 := hrep_val s
      have hexp_eq : ∀ a ha b hb, a = b →
          PowerSeries.expand a ha (PowerSeries.mk 1 : ℤ⟦X⟧) =
            PowerSeries.expand b hb (PowerSeries.mk 1 : ℤ⟦X⟧) := by
        rintro a ha _ hb rfl
        rfl
      exact hexp_eq _ _ _ _ hws
    have hprod_eq :
        ((PowerSeries.mk 1 : ℤ⟦X⟧) * F) * Q =
          (PowerSeries.mk 1 : ℤ⟦X⟧) ^ (n - k + 1) *
            ∏ i ∈ Finset.range k,
              PowerSeries.expand (i + 1) (Nat.succ_ne_zero i) (PowerSeries.mk 1 : ℤ⟦X⟧) := by
      calc
        ((PowerSeries.mk 1 : ℤ⟦X⟧) * F) * Q
          = (PowerSeries.mk 1 : ℤ⟦X⟧) *
              (((∏ i ∈ Finset.univ \ Rset,
                PowerSeries.expand (wPlus i) (wPlus i).ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧)) * Q) *
                (∏ i ∈ Rset,
                  PowerSeries.expand (wPlus i) (wPlus i).ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧))) := by
            rw [hF_split]
            ring
        _ = (PowerSeries.mk 1 : ℤ⟦X⟧) *
              ((PowerSeries.mk 1 : ℤ⟦X⟧) ^ (n - k) *
                ∏ i ∈ Finset.range k,
                  PowerSeries.expand (i + 1) (Nat.succ_ne_zero i) (PowerSeries.mk 1 : ℤ⟦X⟧)) := by
            rw [hQ_cancel, hR_prod]
        _ = (PowerSeries.mk 1 : ℤ⟦X⟧) ^ (n - k + 1) *
              ∏ i ∈ Finset.range k,
                PowerSeries.expand (i + 1) (Nat.succ_ne_zero i) (PowerSeries.mk 1 : ℤ⟦X⟧) := by
            ring
    have htarget :
        PowerSeries.coeff k
          ((PowerSeries.mk 1 : ℤ⟦X⟧) ^ (n - k + 1) *
            ∏ i ∈ Finset.range k,
              PowerSeries.expand (i + 1) (Nat.succ_ne_zero i) (PowerSeries.mk 1 : ℤ⟦X⟧)) =
        (binomPartitionSum n k : ℤ) := by
      rw [← coeff_mk_one_pow_mul_partitionSeries ℤ hkn, mul_comm, PowerSeries.coeff_mul,
        mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [coeff_prod_range_expand_mk_one (by omega : j ≤ k), Nat.Partition.coeff_partitionSeries]
    rw [hAcoeff, hprod_eq, htarget] at hle_mul
    rw [hcard_eq]
    exact_mod_cast hle_mul

/-! ### Fast Computable Pentagonal Dynamic-Programming Evaluator -/

/-- Totalized 0-indexed list lookup returning `0` out of bounds. -/
@[expose]
def partitionListAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => partitionListAt xs k

/-- Inner pentagonal recurrence accumulator computing `p(m)` from the reversed prefix table
`prev = [p(m - 1), ..., p(0)]` using pure `ℕ` positive and negative accumulators. -/
@[expose]
def partitionDPStep (m : ℕ) (prev : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, posAcc, negAcc => posAcc - negAcc
  | fuel + 1, s, posAcc, negAcc =>
    let d1 := s * (3 * s - 1) / 2
    if m < d1 then posAcc - negAcc
    else
      let v1 := partitionListAt prev (d1 - 1)
      let d2 := s * (3 * s + 1) / 2
      let v2 := if m < d2 then 0 else partitionListAt prev (d2 - 1)
      if s % 2 = 1 then
        partitionDPStep m prev fuel (s + 1) (posAcc + v1 + v2) negAcc
      else
        partitionDPStep m prev fuel (s + 1) posAcc (negAcc + v1 + v2)

/-- Tail-recursive builder producing `[p(m + rem - 1), ..., p(0)]` while forcing each entry to
a canonical natural-number value before consing. -/
@[expose]
def partitionDPTableAux : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | rem + 1, m, acc =>
    match partitionDPStep m acc (m + 2) 1 0 0 with
    | 0 => partitionDPTableAux rem (m + 1) (0 :: acc)
    | v + 1 => partitionDPTableAux rem (m + 1) ((v + 1) :: acc)

/-- Reversed dynamic-programming list `[p(N), p(N - 1), ..., p(0)]` of partition numbers. -/
@[expose]
def partitionDPTable (N : ℕ) : List ℕ :=
  partitionDPTableAux N 1 [1]

/-- Fast computable partition number evaluator $p(N)$ via Euler's pentagonal recurrence on a
reversed DP list. -/
@[expose]
def partitionDP (N : ℕ) : ℕ :=
  (partitionDPTable N).headD 1

/-- Linear-pass accumulator computing `∑ m, c_m * p(k - m)` along the reversed DP list
`[p(k), ..., p(0)]`, forcing intermediate values to canonical natural numbers at each step. -/
@[expose]
def binomPartitionSumLoop (n k : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ
  | _, _, [], acc => acc
  | m, c, p :: ps, acc =>
    match acc + c * p with
    | 0 =>
      match c * (n - k + m + 1) / (m + 1) with
      | 0 => binomPartitionSumLoop n k (m + 1) 0 ps 0
      | b + 1 => binomPartitionSumLoop n k (m + 1) (b + 1) ps 0
    | a + 1 =>
      match c * (n - k + m + 1) / (m + 1) with
      | 0 => binomPartitionSumLoop n k (m + 1) 0 ps (a + 1)
      | b + 1 => binomPartitionSumLoop n k (m + 1) (b + 1) ps (a + 1)

/-- Fast computable evaluator for `PaperLib.Nat.binomPartitionSum n k` using a single reversed DP
pass of length `k + 1`. -/
@[expose]
def binomPartitionSumCompute (n k : ℕ) : ℕ :=
  if k ≤ n then binomPartitionSumLoop n k 0 1 (partitionDPTable k) 0 else 0

private lemma pentagonal_ge_self {s : ℕ} (hs : 1 ≤ s) : s ≤ pentagonal (s : ℤ) := by
  have h2 : 2 * (s : ℤ) ≤ (s : ℤ) * (3 * (s : ℤ) - 1) := by nlinarith
  have hp := two_mul_natCast_pentagonal (s : ℤ)
  omega

private lemma neg_negOnePow_nat_eq (s : ℕ) :
    -Int.negOnePow (s : ℤ) = if s % 2 = 1 then (1 : ℤ) else -1 := by
  rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 ≠ 1 := by omega
    have h2 : ((k + k : ℕ) : ℤ) = 2 * (k : ℤ) := by omega
    simp only [hmod, ↓reduceIte, h2, Int.negOnePow_two_mul]
    norm_num
  · have hmod : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by omega
    simp only [hmod, ↓reduceIte, h2, Int.negOnePow_two_mul_add_one]
    norm_num

private noncomputable def pentagonalPairTerm (m r : ℕ) : ℤ :=
  (if pentagonal (r : ℤ) ≤ m then
    -Int.negOnePow (r : ℤ) * (Fintype.card (m - pentagonal (r : ℤ)).Partition : ℤ)
  else 0) +
  (if pentagonal (-(r : ℤ)) ≤ m then
    -Int.negOnePow (-(r : ℤ)) * (Fintype.card (m - pentagonal (-(r : ℤ))).Partition : ℤ)
  else 0)

private lemma nat_pentagonal_pos (s : ℕ) : s * (3 * s - 1) / 2 = pentagonal (s : ℤ) := by
  have h1 := two_mul_natCast_pentagonal (s : ℤ)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [pentagonal_def]
  · have hdvd : 2 ∣ s * (3 * s - 1) := by
      rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨3 * k + 1, by omega⟩ _
    have hmul : 2 * (s * (3 * s - 1) / 2) = s * (3 * s - 1) := Nat.mul_div_cancel' hdvd
    have hmulZ : (2 : ℤ) * ((s * (3 * s - 1) / 2 : ℕ) : ℤ) = (s : ℤ) * (3 * (s : ℤ) - 1) := by
      have hcast : ((s * (3 * s - 1) : ℕ) : ℤ) = (s : ℤ) * (3 * (s : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 3 * s)]
        push_cast
        rfl
      rw [← hcast]
      exact_mod_cast hmul
    omega

private lemma nat_pentagonal_neg (s : ℕ) : s * (3 * s + 1) / 2 = pentagonal (-(s : ℤ)) := by
  have h1 := two_mul_natCast_pentagonal_neg (s : ℤ)
  have hdvd : 2 ∣ s * (3 * s + 1) := by
    rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨3 * k + 2, by omega⟩ _
  have hmul : 2 * (s * (3 * s + 1) / 2) = s * (3 * s + 1) := Nat.mul_div_cancel' hdvd
  have hmulZ : (2 : ℤ) * ((s * (3 * s + 1) / 2 : ℕ) : ℤ) = (s : ℤ) * (3 * (s : ℤ) + 1) := by
    exact_mod_cast hmul
  omega

private lemma partitionDPStep_eq (m : ℕ) (prev : List ℕ)
    (hprev : ∀ d, 1 ≤ d → d ≤ m → partitionListAt prev (d - 1) = Fintype.card (m - d).Partition) :
    ∀ fuel s (posAcc negAcc : ℕ), 1 ≤ s → m + 1 ≤ s + fuel →
      (negAcc : ℤ) ≤ (posAcc : ℤ) + ∑ r ∈ Finset.Ico s (m + 1), pentagonalPairTerm m r →
      (partitionDPStep m prev fuel s posAcc negAcc : ℤ) =
        (posAcc : ℤ) - (negAcc : ℤ) + ∑ r ∈ Finset.Ico s (m + 1), pentagonalPairTerm m r := by
  intro fuel
  induction fuel with
  | zero =>
    intro s posAcc negAcc _ hsf hle
    have hIco : Finset.Ico s (m + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hIco, Finset.sum_empty, add_zero] at hle ⊢
    simp only [partitionDPStep]
    omega
  | succ fuel ih =>
    intro s posAcc negAcc hs hsf hle
    unfold partitionDPStep
    dsimp only
    rw [nat_pentagonal_pos, nat_pentagonal_neg]
    by_cases hlt : m < pentagonal (s : ℤ)
    · simp only [hlt, ↓reduceIte]
      have hzero : ∑ r ∈ Finset.Ico s (m + 1), pentagonalPairTerm m r = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_Ico] at hr
        have hmono : pentagonal (s : ℤ) ≤ pentagonal (r : ℤ) :=
          pentagonal_strictMonoOn.monotoneOn (by simp) (by simp) (by exact_mod_cast hr.1)
        have hlt1 : m < pentagonal (r : ℤ) := hlt.trans_le hmono
        have hlt2 : m < pentagonal (-(r : ℤ)) :=
          hlt1.trans (pentagonal_lt_pentagonal_neg (by omega))
        simp [pentagonalPairTerm, Nat.not_le_of_lt hlt1, Nat.not_le_of_lt hlt2]
      rw [hzero, add_zero] at hle ⊢
      omega
    · simp only [hlt, ↓reduceIte]
      have hle1 : pentagonal (s : ℤ) ≤ m := Nat.le_of_not_lt hlt
      have hs_pos : 1 ≤ pentagonal (s : ℤ) := hs.trans (pentagonal_ge_self hs)
      have hsm : s ≤ m := (pentagonal_ge_self hs).trans hle1
      have hIco : ∑ r ∈ Finset.Ico s (m + 1), pentagonalPairTerm m r =
          pentagonalPairTerm m s + ∑ r ∈ Finset.Ico (s + 1) (m + 1), pentagonalPairTerm m r :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega : s < m + 1) (pentagonalPairTerm m)
      have hv1 : partitionListAt prev (pentagonal (s : ℤ) - 1) =
          Fintype.card (m - pentagonal (s : ℤ)).Partition := hprev _ hs_pos hle1
      have hv2 : ((if m < pentagonal (-(s : ℤ)) then 0 else
            partitionListAt prev (pentagonal (-(s : ℤ)) - 1)) : ℤ) =
          if pentagonal (-(s : ℤ)) ≤ m then
            (Fintype.card (m - pentagonal (-(s : ℤ))).Partition : ℤ) else 0 := by
        by_cases hlt2 : m < pentagonal (-(s : ℤ))
        · simp [hlt2, Nat.not_le_of_lt hlt2]
        · have hle2 : pentagonal (-(s : ℤ)) ≤ m := Nat.le_of_not_lt hlt2
          have hs_pos2 : 1 ≤ pentagonal (-(s : ℤ)) :=
            hs_pos.trans (pentagonal_lt_pentagonal_neg (by omega)).le
          simp only [hlt2, ↓reduceIte, hle2]
          exact congrArg Nat.cast (hprev _ hs_pos2 hle2)
      have hsign : -Int.negOnePow (s : ℤ) = if s % 2 = 1 then (1 : ℤ) else -1 :=
        neg_negOnePow_nat_eq s
      have hpair_eq : pentagonalPairTerm m s =
          (if s % 2 = 1 then (1 : ℤ) else -1) *
            ((Fintype.card (m - pentagonal (s : ℤ)).Partition : ℤ) +
              (if pentagonal (-(s : ℤ)) ≤ m then
                (Fintype.card (m - pentagonal (-(s : ℤ))).Partition : ℤ) else 0)) := by
        simp only [pentagonalPairTerm, hle1, ↓reduceIte, Int.negOnePow_neg, hsign]
        split_ifs <;> ring
      by_cases hodd : s % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hpair_odd : pentagonalPairTerm m s =
            (partitionListAt prev (pentagonal (s : ℤ) - 1) : ℤ) +
              ((if m < pentagonal (-(s : ℤ)) then 0 else
                partitionListAt prev (pentagonal (-(s : ℤ)) - 1)) : ℤ) := by
          simp only [hpair_eq, hodd, ↓reduceIte, one_mul, hv1, hv2]
        have hle' : (negAcc : ℤ) ≤
            ((posAcc + partitionListAt prev (pentagonal (s : ℤ) - 1) +
              if m < pentagonal (-(s : ℤ)) then 0 else
                partitionListAt prev (pentagonal (-(s : ℤ)) - 1) : ℕ) : ℤ) +
              ∑ r ∈ Finset.Ico (s + 1) (m + 1), pentagonalPairTerm m r := by
          push_cast
          rw [hIco, hpair_odd] at hle
          linarith
        rw [ih (s + 1) _ _ (by omega) (by omega) hle', hIco, hpair_odd]
        push_cast
        ring
      · simp only [hodd, ↓reduceIte]
        have hpair_even : pentagonalPairTerm m s =
            -((partitionListAt prev (pentagonal (s : ℤ) - 1) : ℤ) +
              ((if m < pentagonal (-(s : ℤ)) then 0 else
                partitionListAt prev (pentagonal (-(s : ℤ)) - 1)) : ℤ)) := by
          simp only [hpair_eq, hodd, ↓reduceIte, neg_one_mul, hv1, hv2]
        have hle' : ((negAcc + partitionListAt prev (pentagonal (s : ℤ) - 1) +
              if m < pentagonal (-(s : ℤ)) then 0 else
                partitionListAt prev (pentagonal (-(s : ℤ)) - 1) : ℕ) : ℤ) ≤
            (posAcc : ℤ) + ∑ r ∈ Finset.Ico (s + 1) (m + 1), pentagonalPairTerm m r := by
          push_cast
          rw [hIco, hpair_even] at hle
          linarith
        rw [ih (s + 1) _ _ (by omega) (by omega) hle', hIco, hpair_even]
        push_cast
        ring

private lemma sum_Ico_pentagonalPairTerm {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.Ico 1 (m + 1), pentagonalPairTerm m r = (Fintype.card m.Partition : ℤ) := by
  rw [Nat.Partition.card_partition_eq_sum_neg_negOnePow hm]
  set S := (Finset.Icc (-(m : ℤ)) m).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ m)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k : ℤ ↦ 0 < k)]
  have hpos :
      ∑ r ∈ Finset.Ico 1 (m + 1),
        (if pentagonal (r : ℤ) ≤ m then
          -Int.negOnePow (r : ℤ) * (Fintype.card (m - pentagonal (r : ℤ)).Partition : ℤ)
        else 0) =
      ∑ k ∈ S.filter (fun k : ℤ ↦ 0 < k),
        -Int.negOnePow k * (Fintype.card (m - pentagonal k).Partition : ℤ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun r ↦ (r : ℤ)) Int.natAbs ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Ico, S, Finset.mem_Icc] at hr ⊢
      exact ⟨⟨⟨by omega, by omega⟩, by omega, hr.2⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, S, Finset.mem_Icc] at hk ⊢
      have hk_nat : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk.2.le
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hk_nat]
      exact hk.1.2.2
    · intro r _
      exact Int.natAbs_natCast r
    · intro k hk
      simp only [Finset.mem_filter] at hk
      exact Int.natAbs_of_nonneg hk.2.le
    · intro r _
      rfl
  have hneg :
      ∑ r ∈ Finset.Ico 1 (m + 1),
        (if pentagonal (-(r : ℤ)) ≤ m then
          -Int.negOnePow (-(r : ℤ)) * (Fintype.card (m - pentagonal (-(r : ℤ))).Partition : ℤ)
        else 0) =
      ∑ k ∈ S.filter (fun k : ℤ ↦ ¬ 0 < k),
        -Int.negOnePow k * (Fintype.card (m - pentagonal k).Partition : ℤ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun r ↦ -(r : ℤ)) Int.natAbs ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Ico, S, Finset.mem_Icc] at hr ⊢
      exact ⟨⟨⟨by omega, by omega⟩, by omega, hr.2⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, S, Finset.mem_Icc] at hk ⊢
      have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.mp hk.2) hk.1.2.1
      have hk_nat : -(k.natAbs : ℤ) = k := by omega
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hk_nat]
      exact hk.1.2.2
    · intro r _
      simp
    · intro k hk
      simp only [Finset.mem_filter] at hk
      omega
    · intro r _
      rfl
  simp_rw [pentagonalPairTerm]
  rw [Finset.sum_add_distrib, hpos, hneg]

private lemma partitionDPTableAux_spec :
    ∀ rem m acc,
      1 ≤ m →
      acc.length = m →
      (∀ i < m, partitionListAt acc i = Fintype.card (m - 1 - i).Partition) →
      (partitionDPTableAux rem m acc).length = m + rem ∧
        ∀ i < m + rem,
          partitionListAt (partitionDPTableAux rem m acc) i =
            Fintype.card (m + rem - 1 - i).Partition := by
  intro rem
  induction rem with
  | zero =>
    intro m acc _ hlen hacc
    exact ⟨hlen, hacc⟩
  | succ rem ih =>
    intro m acc hm hlen hacc
    have hstep : partitionDPStep m acc (m + 2) 1 0 0 = Fintype.card m.Partition := by
      have hsum := sum_Ico_pentagonalPairTerm hm
      have haux := partitionDPStep_eq m acc
        (fun d hd1 hdN ↦ (hacc (d - 1) (by omega)).trans
          (congrArg (fun x ↦ Fintype.card x.Partition) (by omega : m - 1 - (d - 1) = m - d)))
        (m + 2) 1 0 0 le_rfl (by omega) (by rw [hsum]; omega)
      rw [hsum] at haux
      have haux' : ((partitionDPStep m acc (m + 2) 1 0 0 : ℕ) : ℤ) =
          (Fintype.card m.Partition : ℤ) := by
        simpa using haux
      exact_mod_cast haux'
    have hcons : ∀ next, next = Fintype.card m.Partition →
        (partitionDPTableAux rem (m + 1) (next :: acc)).length = m + (rem + 1) ∧
          ∀ i < m + (rem + 1),
            partitionListAt (partitionDPTableAux rem (m + 1) (next :: acc)) i =
              Fintype.card (m + (rem + 1) - 1 - i).Partition := by
      intro next hnext
      have hnext_list : ∀ i < m + 1,
          partitionListAt (next :: acc) i = Fintype.card (m + 1 - 1 - i).Partition := by
        intro i hi
        cases i with
        | zero =>
          simp only [partitionListAt, Nat.add_sub_cancel, Nat.sub_zero]
          exact hnext
        | succ i =>
          simp only [partitionListAt]
          exact (hacc i (by omega)).trans
            (congrArg (fun x ↦ Fintype.card x.Partition)
              (by omega : m - 1 - i = m + 1 - 1 - (i + 1)))
      have hih := ih (m + 1) (next :: acc) (by omega) (by simp [hlen]) hnext_list
      refine ⟨by rw [hih.1]; omega, fun i hi ↦ ?_⟩
      exact (hih.2 i (by omega)).trans
        (congrArg (fun x : ℕ ↦ Fintype.card x.Partition) (by omega))
    cases hval : partitionDPStep m acc (m + 2) 1 0 0 with
    | zero =>
      simp only [partitionDPTableAux, hval]
      exact hcons 0 (hval.symm.trans hstep)
    | succ v =>
      simp only [partitionDPTableAux, hval]
      exact hcons (v + 1) (hval.symm.trans hstep)

private lemma partitionDPTable_spec (N : ℕ) :
    (partitionDPTable N).length = N + 1 ∧
      ∀ i ≤ N, partitionListAt (partitionDPTable N) i = Fintype.card (N - i).Partition := by
  have hbase : ∀ i < 1, partitionListAt [1] i = Fintype.card (1 - 1 - i).Partition := by
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [partitionListAt]
  have haux := partitionDPTableAux_spec N 1 [1] le_rfl rfl hbase
  refine ⟨by rw [partitionDPTable, haux.1]; omega, fun i hi ↦ ?_⟩
  exact (haux.2 i (by omega)).trans
    (congrArg (fun x ↦ Fintype.card x.Partition) (by omega : 1 + N - 1 - i = N - i))

/-- Correctness of the pentagonal dynamic-programming evaluator: `partitionDP N = p(N)`. -/
theorem partitionDP_eq (N : ℕ) :
    partitionDP N = Fintype.card N.Partition := by
  have hspec := partitionDPTable_spec N
  have h0 := hspec.2 0 (Nat.zero_le N)
  rw [Nat.sub_zero] at h0
  cases hlist : partitionDPTable N with
  | nil =>
    have hlen := hspec.1
    rw [hlist] at hlen
    simp at hlen
  | cons x xs =>
    dsimp [partitionDP]
    rw [hlist] at h0 ⊢
    simpa [partitionListAt] using h0

private lemma binomPartitionSumLoop_eq (n k : ℕ) :
    ∀ ps (m c acc : ℕ),
      m + ps.length = k + 1 →
      c = (n - k + m).choose m →
      (∀ i < ps.length, partitionListAt ps i = Fintype.card (k - m - i).Partition) →
      binomPartitionSumLoop n k m c ps acc =
        acc + ∑ i ∈ Finset.range ps.length,
          (n - k + m + i).choose (m + i) * Fintype.card (k - m - i).Partition := by
  intro ps
  induction ps with
  | nil =>
    intro m c acc _ _ _
    simp [binomPartitionSumLoop]
  | cons p ps ih =>
    intro m c acc hlen hc hlist
    have hp_eq : p = Fintype.card (k - m).Partition := by
      have h0 := hlist 0 (by simp)
      simpa [partitionListAt] using h0
    have hc_next : c * (n - k + m + 1) / (m + 1) = (n - k + (m + 1)).choose (m + 1) := by
      rw [hc]
      have hmul := Nat.add_one_mul_choose_eq (n - k + m) m
      have hmul' : (n - k + m).choose m * (n - k + m + 1) =
          (n - k + (m + 1)).choose (m + 1) * (m + 1) := by
        simpa [Nat.mul_comm, Nat.add_assoc] using hmul
      rw [hmul', Nat.mul_div_cancel _ (Nat.succ_pos m)]
    have hps_spec : ∀ i < ps.length,
        partitionListAt ps i = Fintype.card (k - (m + 1) - i).Partition := by
      intro i hi
      have h1 := hlist (i + 1) (by simp only [List.length_cons]; omega)
      simp only [partitionListAt] at h1
      exact h1.trans
        (congrArg (fun x ↦ Fintype.card x.Partition) (by omega : k - m - (i + 1) = k - (m + 1) - i))
    have hih := ih (m + 1) (c * (n - k + m + 1) / (m + 1)) (acc + c * p)
      (by simp only [List.length_cons] at hlen; omega) hc_next hps_spec
    have hmatch : binomPartitionSumLoop n k m c (p :: ps) acc =
        binomPartitionSumLoop n k (m + 1) (c * (n - k + m + 1) / (m + 1)) ps (acc + c * p) := by
      conv_lhs => unfold binomPartitionSumLoop
      cases acc + c * p <;> cases c * (n - k + m + 1) / (m + 1) <;> rfl
    rw [hmatch, hih]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.sub_zero, hc, hp_eq]
    have hcongr :
        ∑ i ∈ Finset.range ps.length,
          (n - k + (m + 1) + i).choose (m + 1 + i) *
            Fintype.card (k - (m + 1) - i).Partition =
        ∑ i ∈ Finset.range ps.length,
          (n - k + m + (i + 1)).choose (m + (i + 1)) *
            Fintype.card (k - m - (i + 1)).Partition := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : n - k + (m + 1) + i = n - k + m + (i + 1) := by omega
      have h2 : m + 1 + i = m + (i + 1) := by omega
      have h3 : Fintype.card (k - (m + 1) - i).Partition =
          Fintype.card (k - m - (i + 1)).Partition :=
        congrArg (fun x : ℕ ↦ Fintype.card x.Partition) (by omega)
      rw [h1, h2, h3]
    rw [hcongr]
    ring

/-- Correctness of the computable binomial partition sum evaluator:
`binomPartitionSumCompute n k = binomPartitionSum n k`. -/
theorem binomPartitionSumCompute_eq (n k : ℕ) :
    binomPartitionSumCompute n k = binomPartitionSum n k := by
  by_cases hkn : k ≤ n
  · simp only [binomPartitionSumCompute, hkn, ↓reduceIte, binomPartitionSum_def_of_le hkn]
    have hspec := partitionDPTable_spec k
    have heval := binomPartitionSumLoop_eq n k (partitionDPTable k) 0 1 0
      (by omega) (by simp) (fun i hi ↦ hspec.2 i (by omega))
    rw [heval, zero_add, hspec.1]
    simp only [Nat.add_zero, Nat.zero_add, Nat.sub_zero]
    rw [← Finset.sum_range_reflect
      (fun j ↦ (n - j).choose (k - j) * Fintype.card j.Partition) (k + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have h2 : k + 1 - 1 - i = k - i := by omega
    have h3 : n - (k - i) = n - k + i := by omega
    have h4 : k - (k - i) = i := by omega
    rw [h2, h3, h4]
  · simp only [binomPartitionSumCompute, hkn, ↓reduceIte,
      binomPartitionSum_eq_zero_of_lt (Nat.lt_of_not_le hkn)]

/-- Concrete witness: `Fintype.card (Nat.Partition 50) = 204226`, verified via `partitionDP`. -/
theorem card_partition_50 : Fintype.card (Nat.Partition 50) = 204226 := by
  rw [← partitionDP_eq]
  decide

/-- Concrete witness: `binomPartitionSum 50 26 = 412637434996367`, verified via
`binomPartitionSumCompute`. -/
theorem binomPartitionSum_50_26 : binomPartitionSum 50 26 = 412637434996367 := by
  rw [← binomPartitionSumCompute_eq]
  decide

end PaperLib.Nat
