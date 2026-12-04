module

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology

import PaperLib.Combinatorics.Enumerative.Partition
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Dyson Rank, Andrews–Garvan Crank, Weakly Unimodal Sequences, and Two-Variable Generating Series

This module develops the combinatorial statistics, symmetries, finite decompositions, and
two-variable generating series for Dyson's rank, the Andrews–Garvan crank, and weakly unimodal
integer sequences under standard Lean axioms:

1. **Dyson rank** (`PaperLib.Nat.Partition.dysonRank`,
   `PaperLib.Nat.Partition.dysonRankCount`): conjugation negation symmetry, bounds, and fiber
   totals.
2. **Andrews–Garvan crank** (`PaperLib.Nat.Partition.andrewsGarvanCrank`,
   `PaperLib.Nat.Partition.crankCountComb`, `PaperLib.Nat.Partition.crankCount`): combinatorial
   crank, weight-$1$ correction, bounds, and fiber totals.
3. **Weakly unimodal sequences** (`PaperLib.Nat.Partition.WeaklyUnimodal`,
   `PaperLib.Nat.Partition.unimodalCount`): finite structure, peak-and-wing decomposition,
   reversal involution, and small-$n$ evaluations.
4. **Two-variable generating series and $q$-series identities** (`PaperLib.PowerSeries.rankSeries`,
   `PaperLib.PowerSeries.crankSeries`, `PaperLib.PowerSeries.unimodalSeries`,
   `PaperLib.PowerSeries.restrictedNumPartsSeries`): Euler product for restricted part-count
   generating series, the Atkin–Swinnerton-Dyer rank identity
   (`PaperLib.PowerSeries.rankSeries_eq`), and the Kim–Lovejoy weakly unimodal identity
   (`PaperLib.PowerSeries.unimodalSeries_eq`).

## Main definitions

- `PaperLib.Nat.Partition.dysonRank`, `PaperLib.Nat.Partition.dysonRankCount`: Dyson's rank and
  rank counts $N(m, n)$.
- `PaperLib.Nat.Partition.andrewsGarvanCrank`, `PaperLib.Nat.Partition.crankCountComb`,
  `PaperLib.Nat.Partition.crankCount`: Andrews–Garvan crank and corrected crank counts $M(m, n)$.
- `PaperLib.Nat.Partition.WeaklyUnimodal`, `PaperLib.Nat.Partition.WeaklyUnimodal.decompEquiv`,
  `PaperLib.Nat.Partition.WeaklyUnimodal.rank`, `PaperLib.Nat.Partition.WeaklyUnimodal.flip`,
  `PaperLib.Nat.Partition.unimodalCount`: weakly unimodal sequences, peak-and-wing decomposition,
  unimodal rank, reversal, and counts $u(m, n)$.
- `PaperLib.PowerSeries.rankSeries`, `PaperLib.PowerSeries.crankSeries`,
  `PaperLib.PowerSeries.unimodalSeries`, `PaperLib.PowerSeries.restrictedNumPartsSeries`:
  two-variable generating series in $(R[T, T^{-1}])\llbracket X\rrbracket$.

## Main results

- `PaperLib.Nat.Partition.dysonRank_conjugate`, `PaperLib.Nat.Partition.dysonRankCount_neg`,
  `PaperLib.Nat.Partition.sum_Icc_dysonRankCount_eq_card`,
  `PaperLib.Nat.Partition.sum_Icc_crankCount_eq_card`,
  `PaperLib.Nat.Partition.unimodalCount_neg`,
  `PaperLib.Nat.Partition.sum_Icc_unimodalCount_eq_card`: conjugation/reversal symmetries, support
  bounds, and fiber totals.
- `PaperLib.PowerSeries.prod_one_sub_mul_restrictedNumPartsSeries`,
  `PaperLib.PowerSeries.restrictedNumPartsSeries_eq_invOfUnit_prod`,
  `PaperLib.PowerSeries.restrictedNumPartsSeries_eq_prod_invOfUnit`,
  `PaperLib.PowerSeries.hasSum_restricted_numParts_mul_T_eq_inv_prod`: Euler product for
  restricted part-count generating series.
- `PaperLib.PowerSeries.hasSum_rankSeries`, `PaperLib.PowerSeries.rankSeries_eq`:
  Atkin–Swinnerton-Dyer rank generating function identity.
- `PaperLib.PowerSeries.hasSum_unimodalSeries`, `PaperLib.PowerSeries.unimodalSeries_eq`:
  Kim–Lovejoy weakly unimodal generating function identity.

## References

- G. E. Andrews, *The Theory of Partitions*, Encyclopedia of Mathematics and its Applications,
  Cambridge University Press, 1984, doi:10.1017/cbo9780511608650.
- G. E. Andrews and K. Eriksson, *Integer Partitions*, Cambridge University Press, 2004,
  doi:10.1017/cbo9781139167239.
- G. E. Andrews and F. G. Garvan, *Dyson’s crank of a partition*, Bull. Amer. Math. Soc. (1988),
  doi:10.1090/s0273-0979-1988-15637-6.
- A. O. L. Atkin and P. Swinnerton-Dyer, *Some Properties of Partitions*, Proc. London Math. Soc.
  (1954), doi:10.1112/plms/s3-4.1.84.
- G. E. Andrews, *Partitions, Durfee symbols, and the Atkin–Garvan moments of ranks*, Invent.
  Math. (2007), doi:10.1007/s00222-007-0043-4.
-/

public section

open scoped Finset LaurentPolynomial PowerSeries PowerSeries.WithPiTopology

/-! ### Section 1: Dyson Rank -/

namespace PaperLib.Nat.Partition

open _root_.Nat.Partition

/-- **Dyson's rank** of an integer partition `p : Nat.Partition n`, defined as its largest part
minus its number of parts (and equal to `0` at `n = 0`). -/
def dysonRank {n : ℕ} (p : Nat.Partition n) : ℤ :=
  (p.largestPart : ℤ) - (p.parts.card : ℤ)

/-- Definitional unfolding of `PaperLib.Nat.Partition.dysonRank`. -/
theorem dysonRank_def {n : ℕ} (p : Nat.Partition n) :
    dysonRank p = (p.largestPart : ℤ) - (p.parts.card : ℤ) := by rw [dysonRank]

/-- The unique partition of `0` has Dyson rank `0`. -/
@[simp]
theorem dysonRank_zero (p : Nat.Partition 0) : dysonRank p = 0 := by simp [dysonRank_def]

/-- Conjugation negates Dyson's rank: `dysonRank p.conjugate = -dysonRank p`. -/
@[simp]
theorem dysonRank_conjugate {n : ℕ} (p : Nat.Partition n) :
    dysonRank p.conjugate = -dysonRank p := by
  rw [dysonRank_def, dysonRank_def, largestPart_conjugate, card_conjugate_parts]; ring

/-- The absolute value of Dyson's rank of a partition of `n` is at most `n`. -/
theorem abs_dysonRank_le {n : ℕ} (p : Nat.Partition n) : (dysonRank p).natAbs ≤ n := by
  rw [dysonRank_def]; have := p.largestPart_le; have := p.card_parts_le; omega

/-- The number `N(m, n)` of partitions of `n` having Dyson rank `m`. -/
noncomputable def dysonRankCount (m : ℤ) (n : ℕ) : ℕ :=
  #{p : Nat.Partition n | dysonRank p = m}

/-- Definitional unfolding of `PaperLib.Nat.Partition.dysonRankCount`. -/
theorem dysonRankCount_def (m : ℤ) (n : ℕ) :
    dysonRankCount m n = #{p : Nat.Partition n | dysonRank p = m} := by rw [dysonRankCount]

/-- At `n = 0`, `N(m, 0)` is `1` for `m = 0` and `0` otherwise. -/
@[simp]
theorem dysonRankCount_zero (m : ℤ) : dysonRankCount m 0 = if m = 0 then 1 else 0 := by
  rw [dysonRankCount_def]; simp only [dysonRank_zero]
  split_ifs with hm
  · subst hm; simp
  · simp [Ne.symm hm]

/-- Conjugation symmetry of Dyson rank counts: `N(-m, n) = N(m, n)`. -/
@[simp]
theorem dysonRankCount_neg (m : ℤ) (n : ℕ) :
    dysonRankCount (-m) n = dysonRankCount m n := by
  rw [dysonRankCount_def, dysonRankCount_def]
  refine Finset.card_bij (fun p _ ↦ p.conjugate)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [dysonRank_conjugate, hp, neg_neg])
    (fun p₁ _ p₂ _ h ↦ by simpa using congrArg Nat.Partition.conjugate h)
    (fun q hq ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact ⟨q.conjugate, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dysonRank_conjugate, hq]⟩,
    conjugate_conjugate q⟩

/-- `dysonRankCount m n = 0` whenever `n < |m|`. -/
theorem dysonRankCount_eq_zero_of_lt {m : ℤ} {n : ℕ} (h : n < m.natAbs) :
    dysonRankCount m n = 0 := by
  rw [dysonRankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - rfl; exact absurd (abs_dysonRank_le p) (not_le.mpr h)

/-- Summing `N(m, n)` over `m ∈ [-n, n]` recovers the partition number `p(n)`. -/
theorem sum_Icc_dysonRankCount_eq_card (n : ℕ) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n, dysonRankCount m n = Fintype.card n.Partition := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset n.Partition),
      dysonRank p ∈ Finset.Icc (-(n : ℤ)) n := fun p _ ↦ by
    have := abs_dysonRank_le p; rw [Finset.mem_Icc]; omega
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun m _ ↦ (dysonRankCount_def m n).symm

/-! ### Section 2: Andrews–Garvan Crank -/

/-- **Andrews–Garvan crank** of an integer partition `p : Nat.Partition n`: if `1` does not
occur in `p`, the crank equals `p.largestPart`; otherwise, letting `ω = p.parts.count 1`, it
equals the number of parts strictly greater than `ω` minus `ω`. -/
def andrewsGarvanCrank {n : ℕ} (p : Nat.Partition n) : ℤ :=
  let ones := p.parts.count 1
  if ones = 0 then (p.largestPart : ℤ)
  else ((p.parts.filter (ones < ·)).card : ℤ) - (ones : ℤ)

/-- Definitional unfolding of `PaperLib.Nat.Partition.andrewsGarvanCrank`. -/
theorem andrewsGarvanCrank_def {n : ℕ} (p : Nat.Partition n) :
    andrewsGarvanCrank p =
      if p.parts.count 1 = 0 then (p.largestPart : ℤ)
      else ((p.parts.filter (p.parts.count 1 < ·)).card : ℤ) - (p.parts.count 1 : ℤ) := by
  rw [andrewsGarvanCrank]

/-- The empty partition of `0` has Andrews–Garvan crank `0`. -/
@[simp]
theorem andrewsGarvanCrank_zero (p : Nat.Partition 0) : andrewsGarvanCrank p = 0 := by
  simp [andrewsGarvanCrank_def]

/-- The unique partition of `1` has Andrews–Garvan crank `-1`. -/
@[simp]
theorem andrewsGarvanCrank_one (p : Nat.Partition 1) : andrewsGarvanCrank p = -1 := by
  have hcnt : p.parts.count 1 = 1 := by simp [partition_one_parts]
  have hflt : p.parts.filter (1 < ·) = 0 := by rw [partition_one_parts]; simp
  rw [andrewsGarvanCrank_def, hcnt, hflt]; simp

/-- The absolute value of the Andrews–Garvan crank of a partition of `n` is at most `n`. -/
theorem abs_andrewsGarvanCrank_le {n : ℕ} (p : Nat.Partition n) :
    (andrewsGarvanCrank p).natAbs ≤ n := by
  rw [andrewsGarvanCrank_def]
  split_ifs with h0
  · have := p.largestPart_le; omega
  · have := p.card_parts_le
    have := Multiset.card_le_card (Multiset.filter_le (p.parts.count 1 < ·) p.parts)
    have := Multiset.count_le_card 1 p.parts
    omega

/-- The combinatorial crank count `M_comb(m, n)` of partitions of `n` with Andrews–Garvan crank
`m`. -/
noncomputable def crankCountComb (m : ℤ) (n : ℕ) : ℕ :=
  #{p : Nat.Partition n | andrewsGarvanCrank p = m}

/-- Definitional unfolding of `PaperLib.Nat.Partition.crankCountComb`. -/
theorem crankCountComb_def (m : ℤ) (n : ℕ) :
    crankCountComb m n = #{p : Nat.Partition n | andrewsGarvanCrank p = m} := by
  rw [crankCountComb]

/-- At `n = 0`, `M_comb(m, 0)` is `1` for `m = 0` and `0` otherwise. -/
@[simp]
theorem crankCountComb_zero (m : ℤ) : crankCountComb m 0 = if m = 0 then 1 else 0 := by
  rw [crankCountComb_def]; simp only [andrewsGarvanCrank_zero]
  split_ifs with hm
  · subst hm; simp
  · simp [Ne.symm hm]

/-- At `n = 1`, `M_comb(m, 1)` is `1` for `m = -1` and `0` otherwise. -/
theorem crankCountComb_one (m : ℤ) : crankCountComb m 1 = if m = -1 then 1 else 0 := by
  rw [crankCountComb_def]; simp only [andrewsGarvanCrank_one]
  split_ifs with hm
  · subst hm; simp
  · simp [Ne.symm hm]

/-- `crankCountComb m n = 0` whenever `n < |m|`. -/
theorem crankCountComb_eq_zero_of_lt {m : ℤ} {n : ℕ} (h : n < m.natAbs) :
    crankCountComb m n = 0 := by
  rw [crankCountComb_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - rfl; exact absurd (abs_andrewsGarvanCrank_le p) (not_le.mpr h)

/-- The Andrews–Garvan crank count `M(m, n)`, incorporating the conventional weight-`1`
correction at `n = 1` (`M(0, 1) = -1`, `M(±1, 1) = 1`, and `M(m, n) = M_comb(m, n)` for
`n ≠ 1`). -/
noncomputable def crankCount (m : ℤ) (n : ℕ) : ℤ :=
  if n = 1 then
    if m = 0 then -1 else if m = 1 ∨ m = -1 then 1 else 0
  else (crankCountComb m n : ℤ)

/-- Definitional unfolding of `PaperLib.Nat.Partition.crankCount`. -/
theorem crankCount_def (m : ℤ) (n : ℕ) :
    crankCount m n =
      if n = 1 then
        if m = 0 then -1 else if m = 1 ∨ m = -1 then 1 else 0
      else (crankCountComb m n : ℤ) := by rw [crankCount]

/-- At `n = 0`, `M(m, 0)` is `1` for `m = 0` and `0` otherwise. -/
@[simp]
theorem crankCount_zero (m : ℤ) : crankCount m 0 = if m = 0 then 1 else 0 := by
  simp [crankCount_def]

/-- At `n = 1`, `M(0, 1) = -1`, `M(±1, 1) = 1`, and `M(m, 1) = 0` otherwise. -/
theorem crankCount_one (m : ℤ) :
    crankCount m 1 = if m = 0 then -1 else if m = 1 ∨ m = -1 then 1 else 0 := by
  simp [crankCount_def]

/-- For `n ≠ 1`, `M(m, n)` equals the combinatorial count `(crankCountComb m n : ℤ)`. -/
theorem crankCount_of_ne_one {n : ℕ} (hn : n ≠ 1) (m : ℤ) :
    crankCount m n = (crankCountComb m n : ℤ) := by simp [crankCount_def, hn]

/-- `crankCount m n = 0` whenever `n < |m|`. -/
theorem crankCount_eq_zero_of_lt {m : ℤ} {n : ℕ} (h : n < m.natAbs) :
    crankCount m n = 0 := by
  by_cases hn : n = 1
  · subst hn; rw [crankCount_one]
    have hm0 : m ≠ 0 := by omega
    have hm1 : ¬ (m = 1 ∨ m = -1) := by omega
    simp [hm0, hm1]
  · rw [crankCount_of_ne_one hn, crankCountComb_eq_zero_of_lt h, Nat.cast_zero]

/-- Summing `M(m, n)` over `m ∈ [-n, n]` recovers `p(n)` for every `n : ℕ` (including `n = 1`). -/
theorem sum_Icc_crankCount_eq_card (n : ℕ) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n, crankCount m n = (Fintype.card n.Partition : ℤ) := by
  by_cases hn : n = 1
  · subst hn; simp_rw [crankCount_one]; rw [Fintype.card_unique]; decide
  · simp_rw [crankCount_of_ne_one hn]; rw [← Nat.cast_sum]; congr 1
    have hmaps : ∀ p ∈ (Finset.univ : Finset n.Partition),
        andrewsGarvanCrank p ∈ Finset.Icc (-(n : ℤ)) n := fun p _ ↦ by
      have := abs_andrewsGarvanCrank_le p; rw [Finset.mem_Icc]; omega
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_congr rfl fun m _ ↦ (crankCountComb_def m n).symm

/-! ### Section 3: Weakly Unimodal Sequences -/

/-- A **weakly unimodal sequence** of weight `n` is a finite tuple of positive integers
$1 \le a_1 \le \dots \le a_r \le c \ge b_1 \ge \dots \ge b_s \ge 1$ with
$\sum a_i + c + \sum b_j = n$, represented by its peak `c` (`0` when `n = 0`), weakly increasing
left wing `left`, and weakly decreasing right wing `right`. -/
@[ext]
structure WeaklyUnimodal (n : ℕ) where
  /-- The peak value `c` (`0` if and only if `n = 0`). -/
  peak : ℕ
  /-- The weakly increasing left wing of positive parts `≤ peak`. -/
  left : List ℕ
  /-- The weakly decreasing right wing of positive parts `≤ peak`. -/
  right : List ℕ
  /-- Left wing is weakly increasing. -/
  left_sorted : left.SortedLE
  /-- Right wing is weakly decreasing. -/
  right_sorted : right.SortedGE
  /-- All left-wing parts are positive. -/
  left_pos : ∀ a ∈ left, 0 < a
  /-- All right-wing parts are positive. -/
  right_pos : ∀ b ∈ right, 0 < b
  /-- All left-wing parts are at most `peak`. -/
  left_le : ∀ a ∈ left, a ≤ peak
  /-- All right-wing parts are at most `peak`. -/
  right_le : ∀ b ∈ right, b ≤ peak
  /-- Total weight equals `n`. -/
  sum_eq : left.sum + peak + right.sum = n

namespace WeaklyUnimodal

instance instDecidableEq (n : ℕ) : DecidableEq (WeaklyUnimodal n) := fun u v ↦
  decidable_of_iff (u.peak = v.peak ∧ u.left = v.left ∧ u.right = v.right)
    ⟨fun ⟨h1, h2, h3⟩ ↦ WeaklyUnimodal.ext h1 h2 h3, fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩⟩

private theorem list_sum_ge_length {l : List ℕ} (hl : ∀ a ∈ l, 0 < a) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 < x := hl x List.mem_cons_self
    have hxs : xs.length ≤ xs.sum := ih fun a ha ↦ hl a (List.mem_cons_of_mem x ha)
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem decomp_sigma_heq {n c₁ c₂ a₁ a₂ : ℕ}
    (hc : c₁ = c₂) (ha : a₁ = a₂)
    (hc1 : c₁ < n + 1) (hc2 : c₂ < n + 1)
    (ha1 : a₁ < n - c₁ + 1) (ha2 : a₂ < n - c₂ + 1)
    {p₁ : ↥(Nat.Partition.restricted a₁ (· ≤ c₁))}
    {p₂ : ↥(Nat.Partition.restricted a₂ (· ≤ c₂))}
    {q₁ : ↥(Nat.Partition.restricted (n - c₁ - a₁) (· ≤ c₁))}
    {q₂ : ↥(Nat.Partition.restricted (n - c₂ - a₂) (· ≤ c₂))}
    (hp : p₁.1.parts = p₂.1.parts) (hq : q₁.1.parts = q₂.1.parts) :
    (⟨⟨c₁, hc1⟩, ⟨a₁, ha1⟩, p₁, q₁⟩ :
      (c : Fin (n + 1)) × (a : Fin (n - c.1 + 1)) ×
        ↥(Nat.Partition.restricted a.1 (· ≤ c.1)) ×
          ↥(Nat.Partition.restricted (n - c.1 - a.1) (· ≤ c.1))) =
    ⟨⟨c₂, hc2⟩, ⟨a₂, ha2⟩, p₂, q₂⟩ := by
  subst hc ha
  congr 2
  exact Prod.ext (Subtype.ext (Nat.Partition.ext hp)) (Subtype.ext (Nat.Partition.ext hq))

/-- Peak-and-wing decomposition equivalence between `WeaklyUnimodal n` and triples
`(c, p₁, p₂)` where `0 ≤ c ≤ n`, `a ≤ n - c`, `p₁` is a partition of `a` into parts `≤ c`, and
`p₂` is a partition of `n - c - a` into parts `≤ c`. -/
noncomputable def decompEquiv (n : ℕ) :
    WeaklyUnimodal n ≃
      (c : Fin (n + 1)) × (a : Fin (n - c.1 + 1)) ×
        ↥(Nat.Partition.restricted a.1 (· ≤ c.1)) ×
          ↥(Nat.Partition.restricted (n - c.1 - a.1) (· ≤ c.1)) where
  toFun u :=
    let c : Fin (n + 1) := ⟨u.peak, Nat.lt_succ_of_le (by have := u.sum_eq; omega)⟩
    let a : Fin (n - c.1 + 1) :=
      ⟨u.left.sum, Nat.lt_succ_of_le (by have := u.sum_eq; change u.left.sum ≤ n - u.peak; omega)⟩
    let p₁ : Nat.Partition a.1 :=
      ⟨(u.left.reverse : Multiset ℕ), fun ha ↦ u.left_pos _ (by simpa using ha), by simp [a]⟩
    let p₂ : Nat.Partition (n - c.1 - a.1) :=
      ⟨(u.right : Multiset ℕ), fun hb ↦ u.right_pos _ (by simpa using hb),
        by have := u.sum_eq; change u.right.sum = n - u.peak - u.left.sum; omega⟩
    ⟨c, a,
      ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun x hx ↦ u.left_le x (by simpa [p₁] using hx)⟩⟩,
      ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun x hx ↦ u.right_le x (by simpa [p₂] using hx)⟩⟩⟩
  invFun x :=
    let c := x.1.1
    let p₁ := x.2.2.1
    let p₂ := x.2.2.2
    { peak := c
      left := (p₁.1.parts.sort (· ≥ ·)).reverse
      right := p₂.1.parts.sort (· ≥ ·)
      left_sorted := List.sortedLE_reverse.mpr (Multiset.pairwise_sort _ _).sortedGE
      right_sorted := (Multiset.pairwise_sort _ _).sortedGE
      left_pos := fun a ha ↦
        p₁.1.parts_pos ((Multiset.mem_sort _).mp (List.mem_reverse.mp ha))
      right_pos := fun b hb ↦ p₂.1.parts_pos ((Multiset.mem_sort _).mp hb)
      left_le := fun a ha ↦
        (Finset.mem_filter.mp p₁.2).2 a ((Multiset.mem_sort _).mp (List.mem_reverse.mp ha))
      right_le := fun b hb ↦ (Finset.mem_filter.mp p₂.2).2 b ((Multiset.mem_sort _).mp hb)
      sum_eq := by
        rw [List.sum_reverse, Nat.Partition.sum_sort_parts, Nat.Partition.sum_sort_parts]
        have h1 : x.1.1 ≤ n := Nat.lt_succ_iff.mp x.1.isLt
        have h2 : x.2.1.1 ≤ n - x.1.1 := Nat.lt_succ_iff.mp x.2.1.isLt
        dsimp only [c]
        omega }
  left_inv u := by
    ext1
    · rfl
    · change ((u.left.reverse : Multiset ℕ).sort (· ≥ ·)).reverse = u.left
      have hperm : List.Perm ((u.left.reverse : Multiset ℕ).sort (· ≥ ·)) u.left.reverse :=
        Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
      have hrev : ((u.left.reverse : Multiset ℕ).sort (· ≥ ·)) = u.left.reverse :=
        List.Perm.eq_of_sortedGE (Multiset.pairwise_sort _ _).sortedGE
          (List.sortedGE_reverse.mpr u.left_sorted) hperm
      rw [hrev, List.reverse_reverse]
    · change ((u.right : Multiset ℕ).sort (· ≥ ·)) = u.right
      have hperm : List.Perm ((u.right : Multiset ℕ).sort (· ≥ ·)) u.right :=
        Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
      exact List.Perm.eq_of_sortedGE (Multiset.pairwise_sort _ _).sortedGE
        u.right_sorted hperm
  right_inv x := by
    rcases x with ⟨c, a, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
    have hsum1 : (p₁.parts.sort (· ≥ ·)).reverse.sum = a.1 := by
      rw [List.sum_reverse, Nat.Partition.sum_sort_parts]
    refine decomp_sigma_heq rfl hsum1 _ c.2 _ a.2 ?_ ?_
    · change ((((p₁.parts.sort (· ≥ ·)).reverse).reverse : List ℕ) : Multiset ℕ) = p₁.parts
      rw [List.reverse_reverse]
      exact Multiset.sort_eq _ _
    · change ((p₂.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = p₂.parts
      exact Multiset.sort_eq _ _

noncomputable instance instFintype (n : ℕ) : Fintype (WeaklyUnimodal n) :=
  Fintype.ofEquiv _ (decompEquiv n).symm

/-- Unimodal rank `u.left.length - u.right.length` of a weakly unimodal sequence. -/
def rank {n : ℕ} (u : WeaklyUnimodal n) : ℤ :=
  (u.left.length : ℤ) - (u.right.length : ℤ)

/-- Definitional unfolding of `PaperLib.Nat.Partition.WeaklyUnimodal.rank`. -/
theorem rank_def {n : ℕ} (u : WeaklyUnimodal n) :
    u.rank = (u.left.length : ℤ) - (u.right.length : ℤ) := by
  rfl

/-- At `n = 0`, the unique weakly unimodal sequence has peak `0`, empty wings, and rank `0`. -/
@[simp]
theorem rank_zero (u : WeaklyUnimodal 0) : u.rank = 0 := by
  have h1 : u.left.sum = 0 := by have := u.sum_eq; omega
  have h2 : u.right.sum = 0 := by have := u.sum_eq; omega
  have hl : u.left.length ≤ u.left.sum := list_sum_ge_length u.left_pos
  have hr : u.right.length ≤ u.right.sum := list_sum_ge_length u.right_pos
  rw [rank_def]
  omega

/-- The absolute value of `u.rank` is at most `n`. -/
theorem abs_rank_le {n : ℕ} (u : WeaklyUnimodal n) : u.rank.natAbs ≤ n := by
  have hl : u.left.length ≤ u.left.sum := list_sum_ge_length u.left_pos
  have hr : u.right.length ≤ u.right.sum := list_sum_ge_length u.right_pos
  have hs := u.sum_eq
  rw [rank_def]
  omega

/-- Reversal involution on weakly unimodal sequences, swapping the left and right wings. -/
def flip {n : ℕ} (u : WeaklyUnimodal n) : WeaklyUnimodal n where
  peak := u.peak
  left := u.right.reverse
  right := u.left.reverse
  left_sorted := List.sortedLE_reverse.mpr u.right_sorted
  right_sorted := List.sortedGE_reverse.mpr u.left_sorted
  left_pos := fun a ha ↦ u.right_pos a (by simpa using ha)
  right_pos := fun b hb ↦ u.left_pos b (by simpa using hb)
  left_le := fun a ha ↦ u.right_le a (by simpa using ha)
  right_le := fun b hb ↦ u.left_le b (by simpa using hb)
  sum_eq := by rw [List.sum_reverse, List.sum_reverse]; have := u.sum_eq; omega

/-- Peak of `u.flip` equals `u.peak`. -/
@[simp]
theorem flip_peak {n : ℕ} (u : WeaklyUnimodal n) : u.flip.peak = u.peak := by rw [flip]

/-- Left wing of `u.flip` equals `u.right.reverse`. -/
@[simp]
theorem flip_left {n : ℕ} (u : WeaklyUnimodal n) : u.flip.left = u.right.reverse := by rw [flip]

/-- Right wing of `u.flip` equals `u.left.reverse`. -/
@[simp]
theorem flip_right {n : ℕ} (u : WeaklyUnimodal n) : u.flip.right = u.left.reverse := by rw [flip]

/-- `WeaklyUnimodal.flip` is an involution. -/
@[simp]
theorem flip_flip {n : ℕ} (u : WeaklyUnimodal n) : u.flip.flip = u := by ext1 <;> simp

/-- Reversal negates unimodal rank: `u.flip.rank = -u.rank`. -/
@[simp]
theorem rank_flip {n : ℕ} (u : WeaklyUnimodal n) : u.flip.rank = -u.rank := by simp [rank_def]

end WeaklyUnimodal

private theorem list_sum_eq_zero {l : List ℕ} (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = 0) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons a _ => have := hl a List.mem_cons_self; simp only [List.sum_cons] at hs; omega

private theorem list_sum_eq_one {l : List ℕ} (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = 1) :
    l = [1] := by
  cases l with
  | nil => simp at hs
  | cons a t =>
    have ha : 0 < a := hl a List.mem_cons_self
    simp only [List.sum_cons] at hs
    obtain rfl := list_sum_eq_zero (fun b hb ↦ hl b (List.mem_cons_of_mem a hb)) (by omega)
    obtain rfl : a = 1 := by simp at hs; omega
    rfl

/-- The number `u(m, n)` of weakly unimodal sequences of weight `n` and unimodal rank `m`. -/
noncomputable def unimodalCount (m : ℤ) (n : ℕ) : ℕ :=
  #{u : WeaklyUnimodal n | u.rank = m}

/-- Definitional unfolding of `PaperLib.Nat.Partition.unimodalCount`. -/
theorem unimodalCount_def (m : ℤ) (n : ℕ) :
    unimodalCount m n = #{u : WeaklyUnimodal n | u.rank = m} := by rw [unimodalCount]

/-- At `n = 0`, `u(m, 0)` is `1` for `m = 0` and `0` otherwise. -/
@[simp]
theorem unimodalCount_zero (m : ℤ) : unimodalCount m 0 = if m = 0 then 1 else 0 := by
  rw [unimodalCount_def]
  have _ : Unique (WeaklyUnimodal 0) :=
    { default :=
        { peak := 0, left := [], right := [], left_sorted := List.sortedLE_nil,
          right_sorted := List.sortedGE_nil, left_pos := by simp,
          right_pos := by simp, left_le := by simp, right_le := by simp, sum_eq := rfl }
      uniq := fun u ↦ by
        have := u.sum_eq
        exact WeaklyUnimodal.ext (by dsimp; omega)
          (list_sum_eq_zero u.left_pos (by omega)) (list_sum_eq_zero u.right_pos (by omega)) }
  simp only [WeaklyUnimodal.rank_zero]
  split_ifs with hm
  · subst hm; simp
  · simp [Ne.symm hm]

/-- Symmetry of weakly unimodal rank counts: `u(-m, n) = u(m, n)`. -/
@[simp]
theorem unimodalCount_neg (m : ℤ) (n : ℕ) :
    unimodalCount (-m) n = unimodalCount m n := by
  rw [unimodalCount_def, unimodalCount_def]
  refine Finset.card_bij (fun u _ ↦ u.flip)
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [WeaklyUnimodal.rank_flip, hu, neg_neg])
    (fun u₁ _ u₂ _ h ↦ by simpa using congrArg WeaklyUnimodal.flip h)
    (fun v hv ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact ⟨v.flip, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [WeaklyUnimodal.rank_flip, hv]⟩,
    v.flip_flip⟩

/-- `unimodalCount m n = 0` whenever `n < |m|`. -/
theorem unimodalCount_eq_zero_of_lt {m : ℤ} {n : ℕ} (h : n < m.natAbs) :
    unimodalCount m n = 0 := by
  rw [unimodalCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u - rfl; exact absurd u.abs_rank_le (not_le.mpr h)

/-- Summing `u(m, n)` over `m ∈ [-n, n]` equals the total number of weakly unimodal sequences
of weight `n`. -/
theorem sum_Icc_unimodalCount_eq_card (n : ℕ) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n, unimodalCount m n = Fintype.card (WeaklyUnimodal n) := by
  have hmaps : ∀ u ∈ (Finset.univ : Finset (WeaklyUnimodal n)),
      u.rank ∈ Finset.Icc (-(n : ℤ)) n := fun u _ ↦ by
    have := u.abs_rank_le; rw [Finset.mem_Icc]; omega
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun m _ ↦ (unimodalCount_def m n).symm

private theorem partition_parts_card_eq_one {n : ℕ} (hn : n ≠ 0) {p : Nat.Partition n}
    (h1 : p.parts.card = 1) : p = Nat.Partition.indiscrete n := by
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
  have hs := p.parts_sum; rw [ha, Multiset.sum_singleton] at hs
  ext1; rw [Nat.Partition.indiscrete_parts hn, ha, hs]

private theorem partition_parts_card_eq_two {n : ℕ} {p : Nat.Partition n}
    (h2 : p.parts.card = 2) :
    ∃ a b : ℕ, 0 < b ∧ b ≤ a ∧ a + b = n ∧ p.parts = {a, b} := by
  have hsort := p.sum_sort_parts
  have hge := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
  set l := p.parts.sort (· ≥ ·)
  have hlen : l.length = 2 := by rw [Multiset.length_sort]; exact h2
  rcases List.length_eq_two.mp hlen with ⟨a, b, hl⟩
  refine ⟨a, b, p.parts_pos ((Multiset.mem_sort _).mp (by change b ∈ l; rw [hl]; simp)),
    ?_, ?_, ?_⟩
  · change l.SortedGE at hge; rw [hl] at hge
    exact (List.pairwise_cons.mp hge.pairwise).1 b List.mem_cons_self
  · rw [hl] at hsort; simpa only [List.sum_cons, List.sum_nil, add_zero] using hsort
  · rw [← Multiset.sort_eq p.parts (· ≥ ·)]; change (l : Multiset ℕ) = _; rw [hl]; rfl

private theorem partition_two_cases (p : Nat.Partition 2) :
    p = Nat.Partition.indiscrete 2 ∨ p = TauCeti.Nat.Partition.ones 2 := by
  have hcard : p.parts.card ≤ 2 := p.card_parts_le
  have hpos : p.parts.card ≠ 0 := fun h0 ↦ by
    have hs := p.parts_sum; rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hs; omega
  rcases (by omega : p.parts.card = 1 ∨ p.parts.card = 2) with h1 | h2
  · exact Or.inl (partition_parts_card_eq_one (by decide) h1)
  · obtain ⟨a, b, hb, hba, hab, hparts⟩ := partition_parts_card_eq_two h2
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    right; ext1; rw [hparts, TauCeti.Nat.Partition.ones_parts]; rfl

private theorem partition_three_cases (p : Nat.Partition 3) :
    p = Nat.Partition.indiscrete 3 ∨ p = TauCeti.Nat.Partition.singletonSecondRow 1 ∨
      p = TauCeti.Nat.Partition.ones 3 := by
  have hcard : p.parts.card ≤ 3 := p.card_parts_le
  have hpos : p.parts.card ≠ 0 := fun h0 ↦ by
    have hs := p.parts_sum; rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hs; omega
  rcases (by omega : p.parts.card = 1 ∨ p.parts.card = 2 ∨ p.parts.card = 3) with h1 | h2 | h3
  · exact Or.inl (partition_parts_card_eq_one (by decide) h1)
  · right; left
    obtain ⟨a, b, hb, hba, hab, hparts⟩ := partition_parts_card_eq_two h2
    obtain rfl : a = 2 := by omega
    obtain rfl : b = 1 := by omega
    ext1; rw [hparts, TauCeti.Nat.Partition.singletonSecondRow_parts]
  · right; right
    have hsort := p.sum_sort_parts
    set l := p.parts.sort (· ≥ ·)
    have hlen : l.length = 3 := by rw [Multiset.length_sort]; exact h3
    rcases List.length_eq_three.mp hlen with ⟨a, b, c, hl⟩
    have ha : 0 < a := p.parts_pos ((Multiset.mem_sort _).mp (by change a ∈ l; rw [hl]; simp))
    have hb : 0 < b := p.parts_pos ((Multiset.mem_sort _).mp (by change b ∈ l; rw [hl]; simp))
    have hc : 0 < c := p.parts_pos ((Multiset.mem_sort _).mp (by change c ∈ l; rw [hl]; simp))
    rw [hl] at hsort; simp only [List.sum_cons, List.sum_nil, add_zero] at hsort
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    obtain rfl : c = 1 := by omega
    ext1; rw [← Multiset.sort_eq p.parts (· ≥ ·)]; change (l : Multiset ℕ) = _
    rw [hl, TauCeti.Nat.Partition.ones_parts]; rfl

private theorem card_filter_eq_one_of_cases {α : Type*} [Fintype α]
    {P : α → Prop} [DecidablePred P] (a : α) (ha : P a)
    (huniq : ∀ b : α, P b → b = a) : #{x : α | P x} = 1 :=
  Finset.card_eq_one.mpr ⟨a, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
      fun b hb ↦ huniq b (Finset.mem_filter.mp hb).2⟩⟩

/-- Small-`n` sanity witnesses for `unimodalCount`, `crankCount`, and `dysonRankCount`. -/
private theorem crank_rank_unimodal_witnesses :
    (unimodalCount (-1) 2 = 1 ∧ unimodalCount 0 2 = 1 ∧ unimodalCount 1 2 = 1) ∧
    (crankCount 0 1 = -1 ∧ crankCount 1 1 = 1 ∧ crankCount (-1) 1 = 1) ∧
    (crankCount 2 2 = 1 ∧ crankCount (-2) 2 = 1 ∧ crankCount 0 2 = 0) ∧
    (dysonRankCount 2 3 = 1 ∧ dysonRankCount 0 3 = 1 ∧ dysonRankCount (-2) 3 = 1 ∧
      dysonRankCount 1 3 = 0) := by
  let u₀ : WeaklyUnimodal 2 :=
    { peak := 2, left := [], right := [], left_sorted := List.sortedLE_nil,
      right_sorted := List.sortedGE_nil, left_pos := by simp,
      right_pos := by simp, left_le := by simp, right_le := by simp, sum_eq := rfl }
  let u₁ : WeaklyUnimodal 2 :=
    { peak := 1, left := [1], right := [],
      left_sorted := (List.pairwise_singleton _ _).sortedLE, right_sorted := List.sortedGE_nil,
      left_pos := by simp, right_pos := by simp, left_le := by simp,
      right_le := by simp, sum_eq := rfl }
  let u₂ : WeaklyUnimodal 2 := u₁.flip
  have hu_cases : ∀ u : WeaklyUnimodal 2, u = u₀ ∨ u = u₁ ∨ u = u₂ := fun u ↦ by
    have hs := u.sum_eq
    rcases (by omega : u.peak = 0 ∨ u.peak = 1 ∨ u.peak = 2) with h0 | h1 | h2
    · have hl : u.left = [] := list_sum_eq_zero u.left_pos (Nat.eq_zero_of_le_zero <| by
        cases h : u.left with
        | nil => simp
        | cons x _ =>
          have := u.left_le x (h ▸ List.mem_cons_self)
          have := u.left_pos x (h ▸ List.mem_cons_self); omega)
      have hr : u.right = [] := list_sum_eq_zero u.right_pos (Nat.eq_zero_of_le_zero <| by
        cases h : u.right with
        | nil => simp
        | cons x _ =>
          have := u.right_le x (h ▸ List.mem_cons_self)
          have := u.right_pos x (h ▸ List.mem_cons_self); omega)
      simp [hl, hr, h0] at hs
    · right
      rcases (by omega : (u.left.sum = 1 ∧ u.right.sum = 0) ∨
          (u.left.sum = 0 ∧ u.right.sum = 1)) with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact Or.inl (WeaklyUnimodal.ext h1 (list_sum_eq_one u.left_pos hl)
          (list_sum_eq_zero u.right_pos hr))
      · exact Or.inr (WeaklyUnimodal.ext h1 (list_sum_eq_zero u.left_pos hl)
          (list_sum_eq_one u.right_pos hr))
    · exact Or.inl (WeaklyUnimodal.ext h2 (list_sum_eq_zero u.left_pos (by omega))
        (list_sum_eq_zero u.right_pos (by omega)))
  have hu0_r : u₀.rank = 0 := by simp [u₀, WeaklyUnimodal.rank_def]
  have hu1_r : u₁.rank = 1 := by simp [u₁, WeaklyUnimodal.rank_def]
  have hu2_r : u₂.rank = -1 := by simp [u₂, u₁, WeaklyUnimodal.rank_def]
  have hu_m1 : unimodalCount (-1) 2 = 1 :=
    card_filter_eq_one_of_cases u₂ hu2_r fun u hu ↦ by
      rcases hu_cases u with rfl | rfl | rfl <;> first | rfl | omega
  have hu_0 : unimodalCount 0 2 = 1 :=
    card_filter_eq_one_of_cases u₀ hu0_r fun u hu ↦ by
      rcases hu_cases u with rfl | rfl | rfl <;> first | rfl | omega
  have hind2 : andrewsGarvanCrank (Nat.Partition.indiscrete 2) = 2 := by
    have hp := Nat.Partition.indiscrete_parts (n := 2) (by decide)
    have h0 : (Nat.Partition.indiscrete 2).parts.count 1 = 0 := by rw [hp]; simp
    rw [andrewsGarvanCrank_def, h0]
    simp [largestPart_indiscrete]
  have hones2 : andrewsGarvanCrank (TauCeti.Nat.Partition.ones 2) = -2 := by
    have hp := TauCeti.Nat.Partition.ones_parts 2
    have hcnt : (TauCeti.Nat.Partition.ones 2).parts.count 1 = 2 := by rw [hp]; simp
    have hflt : (TauCeti.Nat.Partition.ones 2).parts.filter (2 < ·) = 0 :=
      Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
        rw [Multiset.mem_filter, hp, Multiset.mem_replicate] at ha; omega
    rw [andrewsGarvanCrank_def, hcnt, hflt]; simp
  have hM2_2 : crankCount 2 2 = 1 := by
    rw [crankCount_of_ne_one (by decide), crankCountComb_def]; congr 1
    exact card_filter_eq_one_of_cases (Nat.Partition.indiscrete 2) hind2 fun p hp ↦ by
      rcases partition_two_cases p with rfl | rfl <;> first | rfl | omega
  have hM2_m2 : crankCount (-2) 2 = 1 := by
    rw [crankCount_of_ne_one (by decide), crankCountComb_def]; congr 1
    exact card_filter_eq_one_of_cases (TauCeti.Nat.Partition.ones 2) hones2 fun p hp ↦ by
      rcases partition_two_cases p with rfl | rfl <;> first | rfl | omega
  have hM2_0 : crankCount 0 2 = 0 := by
    rw [crankCount_of_ne_one (by decide), crankCountComb_def, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp; rcases partition_two_cases p with rfl | rfl <;> omega
  have hind3 : dysonRank (Nat.Partition.indiscrete 3) = 2 := by
    rw [dysonRank_def, largestPart_indiscrete, Nat.Partition.indiscrete_parts (by decide)]; simp
  have hsec3 : dysonRank (TauCeti.Nat.Partition.singletonSecondRow 1) = 0 := by
    have hp := TauCeti.Nat.Partition.singletonSecondRow_parts 1
    have hlg : (TauCeti.Nat.Partition.singletonSecondRow 1).largestPart = 2 := by
      rw [largestPart_eq_iff (by decide), hp]; simp
    rw [dysonRank_def, hlg, hp]; simp
  have hones3 : dysonRank (TauCeti.Nat.Partition.ones 3) = -2 := by
    rw [dysonRank_def, largestPart_ones (by decide), TauCeti.Nat.Partition.ones_parts]; simp
  have hN3_2 : dysonRankCount 2 3 = 1 :=
    card_filter_eq_one_of_cases (Nat.Partition.indiscrete 3) hind3 fun p hp ↦ by
      rcases partition_three_cases p with rfl | rfl | rfl <;> first | rfl | omega
  have hN3_0 : dysonRankCount 0 3 = 1 :=
    card_filter_eq_one_of_cases (TauCeti.Nat.Partition.singletonSecondRow 1) hsec3 fun p hp ↦ by
      rcases partition_three_cases p with rfl | rfl | rfl <;> first | rfl | omega
  have hN3_1 : dysonRankCount 1 3 = 0 := by
    rw [dysonRankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp; rcases partition_three_cases p with rfl | rfl | rfl <;> omega
  exact ⟨⟨hu_m1, hu_0, by rw [← unimodalCount_neg 1 2]; exact hu_m1⟩, by simp [crankCount_one],
    ⟨hM2_2, hM2_m2, hM2_0⟩, ⟨hN3_2, hN3_0, by rw [dysonRankCount_neg]; exact hN3_2, hN3_1⟩⟩

end PaperLib.Nat.Partition

/-! ### Section 4: Two-Variable Generating Series and $q$-Series Identities -/

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section CommRingSeries

variable {R : Type*} [CommRing R]

private theorem coeff_sum_Icc_C_mul_T (f : ℤ → R) (n : ℕ) (k : ℤ)
    (hf : ∀ m : ℤ, n < m.natAbs → f m = 0) :
    (∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      LaurentPolynomial.C (f m) * LaurentPolynomial.T m).coeff k = f k := by
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, ← LaurentPolynomial.single_eq_C_mul_T]
  change (∑ m ∈ Finset.Icc (-(n : ℤ)) n, (Finsupp.single m (f m) : ℤ →₀ R) k) = f k
  simp_rw [Finsupp.single_apply]
  by_cases hk : k ∈ Finset.Icc (-(n : ℤ)) n
  · rw [Finset.sum_eq_single_of_mem k hk]
    · simp
    · intro b _ hbk; simp [hbk]
  · rw [Finset.sum_eq_zero (fun m hm ↦ by simp [show m ≠ k from fun h ↦ hk (h ▸ hm)]), hf k]
    rw [Finset.mem_Icc] at hk; omega

private theorem invert_sum_Icc_C_mul_T (f : ℤ → R) (n : ℕ) (hneg : ∀ m : ℤ, f (-m) = f m) :
    LaurentPolynomial.invert
        (∑ m ∈ Finset.Icc (-(n : ℤ)) n, LaurentPolynomial.C (f m) * LaurentPolynomial.T m) =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n, LaurentPolynomial.C (f m) * LaurentPolynomial.T m := by
  simp only [map_sum, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
  refine Finset.sum_bij (fun m _ ↦ -m)
    (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
    (fun m₁ _ m₂ _ h ↦ by omega)
    (fun m hm ↦ ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩)
    (fun m _ ↦ by rw [hneg m])

private theorem map_sum_Icc_C_mul_T {S : Type*} [CommRing S] (φ : R →+* S) (f : ℤ → R) (n : ℕ) :
    AddMonoidAlgebra.mapRingHom ℤ φ
        (∑ m ∈ Finset.Icc (-(n : ℤ)) n, LaurentPolynomial.C (f m) * LaurentPolynomial.T m) =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n, LaurentPolynomial.C (φ (f m)) * LaurentPolynomial.T m := by
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
    LaurentPolynomial.single_eq_C_mul_T]

variable (R)

/-- Two-variable generating series for Dyson's rank:
$R(\zeta; q) = \sum_{n=0}^{\infty} \sum_{m=-n}^{n} N(m, n)\,\zeta^m q^n$. -/
noncomputable def rankSeries : (R[T;T⁻¹])⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      LaurentPolynomial.C (PaperLib.Nat.Partition.dysonRankCount m n : R) * LaurentPolynomial.T m

/-- Definitional unfolding of `PaperLib.PowerSeries.rankSeries`. -/
theorem rankSeries_def :
    rankSeries R = PowerSeries.mk fun n ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      LaurentPolynomial.C (PaperLib.Nat.Partition.dysonRankCount m n : R) *
        LaurentPolynomial.T m := by
  rw [rankSeries]

/-- Coefficient of $X^n$ in `rankSeries R`. -/
theorem coeff_rankSeries (n : ℕ) :
    coeff n (rankSeries R) = ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      LaurentPolynomial.C (PaperLib.Nat.Partition.dysonRankCount m n : R) *
        LaurentPolynomial.T m := by
  rw [rankSeries_def, coeff_mk]

/-- Coefficient of $T^m$ inside the $X^n$-coefficient of `rankSeries R`. -/
@[simp]
theorem coeff_rankSeries_coeff (n : ℕ) (m : ℤ) :
    (coeff n (rankSeries R)).coeff m = (PaperLib.Nat.Partition.dysonRankCount m n : R) := by
  rw [coeff_rankSeries]
  exact coeff_sum_Icc_C_mul_T (fun k ↦ (PaperLib.Nat.Partition.dysonRankCount k n : R)) n m
    fun k hk ↦ by rw [PaperLib.Nat.Partition.dysonRankCount_eq_zero_of_lt hk, Nat.cast_zero]

/-- Constant coefficient of `rankSeries R` is `1`. -/
@[simp]
theorem constantCoeff_rankSeries : constantCoeff (rankSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rankSeries]; simp

/-- Base change of `rankSeries` along a ring homomorphism `φ : R →+* S`. -/
theorem map_rankSeries {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ φ) (rankSeries R) = rankSeries S := by
  ext n : 1; rw [coeff_map, coeff_rankSeries, coeff_rankSeries, map_sum_Icc_C_mul_T]; simp

/-- Symmetry of `rankSeries` under $\zeta \mapsto \zeta^{-1}$. -/
theorem rankSeries_invert :
    PowerSeries.map (LaurentPolynomial.invert (R := R)).toRingHom
      (rankSeries R) = rankSeries R := by
  ext n : 1
  rw [coeff_map, coeff_rankSeries]
  exact invert_sum_Icc_C_mul_T (fun m ↦ (PaperLib.Nat.Partition.dysonRankCount m n : R)) n
    fun m ↦ by rw [PaperLib.Nat.Partition.dysonRankCount_neg]

/-- Two-variable generating series for the Andrews–Garvan crank:
$C(\zeta; q) = \sum_{n=0}^{\infty} \sum_{m=-n}^{n} M(m, n)\,\zeta^m q^n$. -/
noncomputable def crankSeries : (R[T;T⁻¹])⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      LaurentPolynomial.C (PaperLib.Nat.Partition.crankCount m n : R) * LaurentPolynomial.T m

/-- Definitional unfolding of `PaperLib.PowerSeries.crankSeries`. -/
theorem crankSeries_def :
    crankSeries R = PowerSeries.mk fun n ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      LaurentPolynomial.C (PaperLib.Nat.Partition.crankCount m n : R) *
        LaurentPolynomial.T m := by
  rw [crankSeries]

/-- Coefficient of $X^n$ in `crankSeries R`. -/
theorem coeff_crankSeries (n : ℕ) :
    coeff n (crankSeries R) = ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      LaurentPolynomial.C (PaperLib.Nat.Partition.crankCount m n : R) *
        LaurentPolynomial.T m := by
  rw [crankSeries_def, coeff_mk]

/-- Coefficient of $T^m$ inside the $X^n$-coefficient of `crankSeries R`. -/
@[simp]
theorem coeff_crankSeries_coeff (n : ℕ) (m : ℤ) :
    (coeff n (crankSeries R)).coeff m = (PaperLib.Nat.Partition.crankCount m n : R) := by
  rw [coeff_crankSeries]
  exact coeff_sum_Icc_C_mul_T (fun k ↦ (PaperLib.Nat.Partition.crankCount k n : R)) n m
    fun k hk ↦ by rw [PaperLib.Nat.Partition.crankCount_eq_zero_of_lt hk, Int.cast_zero]

/-- Constant coefficient of `crankSeries R` is `1`. -/
@[simp]
theorem constantCoeff_crankSeries : constantCoeff (crankSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_crankSeries]; simp

/-- Base change of `crankSeries` along a ring homomorphism `φ : R →+* S`. -/
theorem map_crankSeries {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ φ) (crankSeries R) = crankSeries S := by
  ext n : 1; rw [coeff_map, coeff_crankSeries, coeff_crankSeries, map_sum_Icc_C_mul_T]; simp

/-- Two-variable generating series for weakly unimodal rank counts:
$U(\zeta; q) = \sum_{n=0}^{\infty} \sum_{m=-n}^{n} u(m, n)\,\zeta^m q^n$. -/
noncomputable def unimodalSeries : (R[T;T⁻¹])⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      LaurentPolynomial.C (PaperLib.Nat.Partition.unimodalCount m n : R) * LaurentPolynomial.T m

/-- Definitional unfolding of `PaperLib.PowerSeries.unimodalSeries`. -/
theorem unimodalSeries_def :
    unimodalSeries R = PowerSeries.mk fun n ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      LaurentPolynomial.C (PaperLib.Nat.Partition.unimodalCount m n : R) *
        LaurentPolynomial.T m := by
  rw [unimodalSeries]

/-- Coefficient of $X^n$ in `unimodalSeries R`. -/
theorem coeff_unimodalSeries (n : ℕ) :
    coeff n (unimodalSeries R) = ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      LaurentPolynomial.C (PaperLib.Nat.Partition.unimodalCount m n : R) *
        LaurentPolynomial.T m := by
  rw [unimodalSeries_def, coeff_mk]

/-- Coefficient of $T^m$ inside the $X^n$-coefficient of `unimodalSeries R`. -/
@[simp]
theorem coeff_unimodalSeries_coeff (n : ℕ) (m : ℤ) :
    (coeff n (unimodalSeries R)).coeff m = (PaperLib.Nat.Partition.unimodalCount m n : R) := by
  rw [coeff_unimodalSeries]
  exact coeff_sum_Icc_C_mul_T (fun k ↦ (PaperLib.Nat.Partition.unimodalCount k n : R)) n m
    fun k hk ↦ by rw [PaperLib.Nat.Partition.unimodalCount_eq_zero_of_lt hk, Nat.cast_zero]

/-- Constant coefficient of `unimodalSeries R` is `1`. -/
@[simp]
theorem constantCoeff_unimodalSeries : constantCoeff (unimodalSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_unimodalSeries]; simp

/-- Base change of `unimodalSeries` along a ring homomorphism `φ : R →+* S`. -/
theorem map_unimodalSeries {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ φ) (unimodalSeries R) =
      unimodalSeries S := by
  ext n : 1; rw [coeff_map, coeff_unimodalSeries, coeff_unimodalSeries, map_sum_Icc_C_mul_T]; simp

/-- Symmetry of `unimodalSeries` under $\zeta \mapsto \zeta^{-1}$. -/
theorem unimodalSeries_invert :
    PowerSeries.map (LaurentPolynomial.invert (R := R)).toRingHom
      (unimodalSeries R) = unimodalSeries R := by
  ext n : 1
  rw [coeff_map, coeff_unimodalSeries]
  exact invert_sum_Icc_C_mul_T (fun m ↦ (PaperLib.Nat.Partition.unimodalCount m n : R)) n
    fun m ↦ by rw [PaperLib.Nat.Partition.unimodalCount_neg]

end CommRingSeries

section UnitHelpers

private theorem invOfUnit_mul_invOfUnit {A : Type*} [CommRing A] {φ ψ : A⟦X⟧}
    (hφ : constantCoeff φ = 1) (hψ : constantCoeff ψ = 1) :
    invOfUnit (φ * ψ) 1 = invOfUnit φ 1 * invOfUnit ψ 1 := by
  have h1 : constantCoeff (φ * ψ) = ((1 : Aˣ) : A) := by
    rw [map_mul, hφ, hψ, mul_one, Units.val_one]
  calc
    invOfUnit (φ * ψ) 1 = invOfUnit (φ * ψ) 1 * 1 := (mul_one _).symm
    _ = invOfUnit (φ * ψ) 1 * ((φ * ψ) * (invOfUnit φ 1 * invOfUnit ψ 1)) := by
      congr 1; rw [mul_mul_mul_comm, mul_invOfUnit _ 1 hφ, mul_invOfUnit _ 1 hψ, mul_one]
    _ = (invOfUnit (φ * ψ) 1 * (φ * ψ)) * (invOfUnit φ 1 * invOfUnit ψ 1) := by ring
    _ = invOfUnit φ 1 * invOfUnit ψ 1 := by rw [invOfUnit_mul _ 1 h1, one_mul]

private theorem invOfUnit_prod {ι A : Type*} [CommRing A] (s : Finset ι) (f : ι → A⟦X⟧)
    (hf : ∀ i ∈ s, constantCoeff (f i) = 1) :
    invOfUnit (∏ i ∈ s, f i) 1 = ∏ i ∈ s, invOfUnit (f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h := mul_invOfUnit (1 : A⟦X⟧) 1 rfl
    simpa only [one_mul] using h
  | @insert a s ha ih =>
    have ha1 : constantCoeff (f a) = 1 := hf a (Finset.mem_insert_self a s)
    have hs1 : ∀ i ∈ s, constantCoeff (f i) = 1 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod1 : constantCoeff (∏ i ∈ s, f i) = 1 := by rw [map_prod]; exact Finset.prod_eq_one hs1
    rw [Finset.prod_insert ha, Finset.prod_insert ha, invOfUnit_mul_invOfUnit ha1 hprod1, ih hs1]

private theorem hasSum_of_X_pow_dvd {A : Type*} [CommRing A] [TopologicalSpace A]
    (g : ℕ → A⟦X⟧) (hg : ∀ n : ℕ, (X : A⟦X⟧) ^ n ∣ g n) :
    HasSum g (mk fun d ↦ ∑ n ∈ Finset.range (d + 1), coeff d (g n)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  exact (X_pow_dvd_iff.mp (hg n)) d
    (Nat.lt_of_succ_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hn)))

private theorem prod_range_one_sub_eq_Icc {A : Type*} [CommRing A] (f : ℕ → A) (c : ℕ) :
    (∏ i ∈ Finset.range c, f (i + 1)) = ∏ k ∈ Finset.Icc 1 c, f k := by
  refine Finset.prod_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
    (fun i₁ _ i₂ _ h ↦ by omega)
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

end UnitHelpers

section RestrictedParts

variable (R : Type*) [CommRing R]

/-- Generating series tracking the number of parts in partitions into parts `≤ c`. -/
noncomputable def restrictedNumPartsSeries (c : ℕ) (a : ℤ) : (R[T;T⁻¹])⟦X⟧ :=
  PowerSeries.mk fun w ↦
    ∑ p ∈ Nat.Partition.restricted w (· ≤ c),
      (LaurentPolynomial.T (a * (p.parts.card : ℤ)) : R[T;T⁻¹])

/-- Definitional unfolding of `PaperLib.PowerSeries.restrictedNumPartsSeries`. -/
theorem restrictedNumPartsSeries_def (c : ℕ) (a : ℤ) :
    restrictedNumPartsSeries R c a =
      PowerSeries.mk fun w ↦
        ∑ p ∈ Nat.Partition.restricted w (· ≤ c),
          (LaurentPolynomial.T (a * (p.parts.card : ℤ)) : R[T;T⁻¹]) := by
  rw [restrictedNumPartsSeries]

/-- Coefficient of $X^w$ in `restrictedNumPartsSeries R c a`. -/
@[simp]
theorem coeff_restrictedNumPartsSeries (c : ℕ) (a : ℤ) (w : ℕ) :
    coeff w (restrictedNumPartsSeries R c a) =
      ∑ p ∈ Nat.Partition.restricted w (· ≤ c),
        (LaurentPolynomial.T (a * (p.parts.card : ℤ)) : R[T;T⁻¹]) := by
  rw [restrictedNumPartsSeries_def, coeff_mk]

/-- Constant coefficient of `restrictedNumPartsSeries R c a` is `1`. -/
@[simp]
theorem constantCoeff_restrictedNumPartsSeries (c : ℕ) (a : ℤ) :
    constantCoeff (restrictedNumPartsSeries R c a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_restrictedNumPartsSeries]
  have hr : Nat.Partition.restricted 0 (· ≤ c) = {default} := by
    ext p; simp [Nat.Partition.restricted, Unique.eq_default p]
  rw [hr, Finset.sum_singleton]; simp

private theorem prod_T {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    (∏ x ∈ s, (LaurentPolynomial.T (g x) : R[T;T⁻¹])) = LaurentPolynomial.T (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, LaurentPolynomial.T_add, ih]

private theorem restrictedNumPartsSeries_eq_genFun (c : ℕ) (a : ℤ) :
    restrictedNumPartsSeries R c a =
      Nat.Partition.genFun
        (fun i m ↦ if i ≤ c then (LaurentPolynomial.T (a * (m : ℤ)) : R[T;T⁻¹]) else 0) := by
  let f : ℕ → ℕ → R[T;T⁻¹] := fun i m ↦ if i ≤ c then LaurentPolynomial.T (a * (m : ℤ)) else 0
  ext w : 1
  rw [coeff_restrictedNumPartsSeries, Nat.Partition.coeff_genFun]
  have hcongr : ∑ p ∈ Nat.Partition.restricted w (· ≤ c),
      (LaurentPolynomial.T (a * (p.parts.card : ℤ)) : R[T;T⁻¹]) =
      ∑ p ∈ Nat.Partition.restricted w (· ≤ c), p.parts.toFinsupp.prod f := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Partition.restricted, Finset.mem_filter] at hp
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    have hprod : ∏ x ∈ p.parts.toFinset, f x (p.parts.toFinsupp x) =
        ∏ x ∈ p.parts.toFinset, (LaurentPolynomial.T (a * (p.parts.count x : ℤ)) : R[T;T⁻¹]) :=
      Finset.prod_congr rfl fun x hx ↦ by simp [f, hp.2 x (Multiset.mem_toFinset.mp hx)]
    rw [hprod, prod_T R]
    congr 1; rw [← Finset.mul_sum, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq]
  rw [hcongr]
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
  rw [Nat.Partition.restricted, Finset.mem_filter] at hp; push Not at hp
  obtain ⟨x, hx, hgt⟩ := hp (Finset.mem_univ p)
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hx) (by simp [f, Nat.not_le.mpr hgt])

/-- Multiplying `restrictedNumPartsSeries R c a` by $\prod_{k=1}^{c} (1 - \zeta^a X^k)$ yields
`1`. -/
theorem prod_one_sub_mul_restrictedNumPartsSeries (c : ℕ) (a : ℤ) :
    (∏ k ∈ Finset.Icc 1 c, (1 - C (LaurentPolynomial.T a) * X ^ k)) *
      restrictedNumPartsSeries R c a = 1 := by
  let _ : TopologicalSpace R[T;T⁻¹] := ⊥
  have _ : DiscreteTopology R[T;T⁻¹] := ⟨rfl⟩
  let f : ℕ → ℕ → R[T;T⁻¹] := fun i m ↦ if i ≤ c then LaurentPolynomial.T (a * (m : ℤ)) else 0
  have hprod := Nat.Partition.hasProd_genFun f
  rw [← restrictedNumPartsSeries_eq_genFun R c a] at hprod
  let g : ℕ → (R[T;T⁻¹])⟦X⟧ :=
    fun i ↦ 1 + ∑' j : ℕ, f (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))
  have hg_out : ∀ i ∉ Finset.range c, g i = 1 := fun i hi ↦ by
    simp [g, f, Finset.mem_range.not.mp hi]
  have hfin : (∏ i ∈ Finset.range c, g i) = restrictedNumPartsSeries R c a :=
    (hasProd_prod_of_ne_finset_one hg_out).unique hprod
  rw [← prod_range_one_sub_eq_Icc (fun k ↦ (1 - C (LaurentPolynomial.T a) * X ^ k :
      (R[T;T⁻¹])⟦X⟧)) c, ← hfin, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  have hle : i + 1 ≤ c := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  have hgi : g i = ∑' j : ℕ, (C (LaurentPolynomial.T a) * X ^ (i + 1)) ^ j := by
    have hterm : (fun j : ℕ ↦ f (i + 1) (j + 1) • (X : (R[T;T⁻¹])⟦X⟧) ^ ((i + 1) * (j + 1))) =
        fun j : ℕ ↦ (C (LaurentPolynomial.T a) * X ^ (i + 1)) ^ (j + 1) := by
      ext1 j; simp only [f, hle, ↓reduceIte, Algebra.smul_def, algebraMap_eq]
      rw [mul_pow, ← pow_mul, mul_comm a, ← LaurentPolynomial.T_pow, map_pow]
    change 1 + ∑' j : ℕ, f (i + 1) (j + 1) • (X : (R[T;T⁻¹])⟦X⟧) ^ ((i + 1) * (j + 1)) = _
    rw [hterm]
    have hs : Summable (fun j : ℕ ↦ (C (LaurentPolynomial.T a) *
        (X : (R[T;T⁻¹])⟦X⟧) ^ (i + 1)) ^ j) :=
      (hasSum_of_X_pow_dvd _ fun n ↦ by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow X (by nlinarith)) _).summable
    rw [hs.tsum_eq_zero_add, pow_zero]
  rw [hgi, mul_comm]
  exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

/-- `restrictedNumPartsSeries R c a` equals the unit inverse of
$\prod_{i=0}^{c-1} (1 - \zeta^a X^{i+1})$. -/
theorem restrictedNumPartsSeries_eq_invOfUnit_prod (c : ℕ) (a : ℤ) :
    restrictedNumPartsSeries R c a =
      invOfUnit (∏ i ∈ Finset.range c, (1 - C (LaurentPolynomial.T a) * X ^ (i + 1))) 1 := by
  have hIcc := prod_range_one_sub_eq_Icc (fun k ↦
    (1 - C (LaurentPolynomial.T a) * X ^ k : (R[T;T⁻¹])⟦X⟧)) c
  have hcc : constantCoeff (∏ i ∈ Finset.range c,
      (1 - C (LaurentPolynomial.T a) * X ^ (i + 1) : (R[T;T⁻¹])⟦X⟧)) =
      ((1 : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) := by
    rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp
  have hmul := prod_one_sub_mul_restrictedNumPartsSeries R c a
  rw [← hIcc] at hmul
  calc
    restrictedNumPartsSeries R c a = 1 * restrictedNumPartsSeries R c a := (one_mul _).symm
    _ = (invOfUnit (∏ i ∈ Finset.range c, (1 - C (LaurentPolynomial.T a) * X ^ (i + 1))) 1 *
          ∏ i ∈ Finset.range c, (1 - C (LaurentPolynomial.T a) * X ^ (i + 1))) *
          restrictedNumPartsSeries R c a := by rw [invOfUnit_mul _ 1 hcc]
    _ = invOfUnit (∏ i ∈ Finset.range c, (1 - C (LaurentPolynomial.T a) * X ^ (i + 1))) 1 := by
      rw [mul_assoc, hmul, mul_one]

/-- Product form of `restrictedNumPartsSeries R c a` over `Finset.Icc 1 c`. -/
theorem restrictedNumPartsSeries_eq_prod_invOfUnit (c : ℕ) (a : ℤ) :
    restrictedNumPartsSeries R c a =
      ∏ k ∈ Finset.Icc 1 c, invOfUnit (1 - C (LaurentPolynomial.T a) * X ^ k) 1 := by
  rw [restrictedNumPartsSeries_eq_invOfUnit_prod, invOfUnit_prod _ _ fun _ _ ↦ by simp]
  exact prod_range_one_sub_eq_Icc
    (fun k ↦ invOfUnit (1 - C (LaurentPolynomial.T a) * X ^ k) 1) c

/-- `HasSum` expansion of $\prod_{k=1}^{c} (1 - \zeta^a X^k)^{-1}$. -/
theorem hasSum_restricted_numParts_mul_T_eq_inv_prod
    [TopologicalSpace R[T;T⁻¹]] (c : ℕ) (a : ℤ) :
    HasSum (fun w : ℕ ↦
      C (∑ p ∈ Nat.Partition.restricted w (· ≤ c),
        (LaurentPolynomial.T (a * (p.parts.card : ℤ)) : R[T;T⁻¹])) * X ^ w)
      (∏ k ∈ Finset.Icc 1 c, invOfUnit (1 - C (LaurentPolynomial.T a) * X ^ k) 1) := by
  rw [← restrictedNumPartsSeries_eq_prod_invOfUnit R c a, WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d; rw [coeff_restrictedNumPartsSeries]
  let cTerm (w : ℕ) : R[T;T⁻¹] :=
    ∑ p ∈ Nat.Partition.restricted w (· ≤ c),
      (LaurentPolynomial.T (a * (p.parts.card : ℤ)) : R[T;T⁻¹])
  have hcoeff : ∀ w : ℕ,
      coeff d (C (cTerm w) * X ^ w) = if w = d then cTerm w else 0 := fun w ↦ by
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs with h1 h2
    · exact mul_one _
    · omega
    · omega
    · exact mul_zero _
  change HasSum (fun w : ℕ ↦ coeff d (C (cTerm w) * X ^ w)) (cTerm d)
  simp_rw [hcoeff]
  rw [show cTerm d = (fun w : ℕ ↦ if w = d then cTerm w else 0) d by simp only [↓reduceIte]]
  exact hasSum_single d fun w hwd ↦ by simp only [hwd, ↓reduceIte]

end RestrictedParts

section RankAndUnimodalIdentities

private theorem rowLen_zero_ofDurfeeDecomp (d : ℕ) (α β : YoungDiagram)
    (hα : α.rowLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d) :
    (YoungDiagram.ofDurfeeDecomp d α β hα hβ).rowLen 0 = d + α.colLen 0 := by
  set μ := YoungDiagram.ofDurfeeDecomp d α β hα hβ
  have hmem : ∀ j : ℕ, (0, j) ∈ μ ↔ j < d + α.colLen 0 := fun j ↦ by
    rw [YoungDiagram.mem_ofDurfeeDecomp]; dsimp only at *
    refine ⟨?_, fun hj ↦ ?_⟩
    · rintro (⟨_, hj⟩ | ⟨hj, hja⟩ | ⟨hd, hb⟩)
      · omega
      · rw [YoungDiagram.mem_iff_lt_colLen] at hja; omega
      · have := YoungDiagram.mem_iff_lt_rowLen.mp (β.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hb)
        omega
    · by_cases hjd : j < d
      · exact Or.inl ⟨by omega, hjd⟩
      · exact Or.inr (Or.inl ⟨by omega, YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (YoungDiagram.mem_iff_lt_rowLen.mp ((hmem (μ.rowLen 0)).mpr hlt)).false
  · have := (hmem (d + α.colLen 0)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr hgt); omega

private theorem colLen_zero_ofDurfeeDecomp (d : ℕ) (α β : YoungDiagram)
    (hα : α.rowLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d) :
    (YoungDiagram.ofDurfeeDecomp d α β hα hβ).colLen 0 = d + β.colLen 0 := by
  set μ := YoungDiagram.ofDurfeeDecomp d α β hα hβ
  have hmem : ∀ i : ℕ, (i, 0) ∈ μ ↔ i < d + β.colLen 0 := fun i ↦ by
    rw [YoungDiagram.mem_ofDurfeeDecomp]; dsimp only at *
    refine ⟨?_, fun hi ↦ ?_⟩
    · rintro (⟨hi, _⟩ | ⟨hd, ha⟩ | ⟨hi, hib⟩)
      · omega
      · have := YoungDiagram.mem_iff_lt_rowLen.mp (α.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ha)
        omega
      · rw [YoungDiagram.mem_iff_lt_colLen] at hib; omega
    · by_cases hid : i < d
      · exact Or.inl ⟨hid, by omega⟩
      · exact Or.inr (Or.inr ⟨by omega, YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (YoungDiagram.mem_iff_lt_colLen.mp ((hmem (μ.colLen 0)).mpr hlt)).false
  · have := (hmem (d + β.colLen 0)).mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt); omega

private theorem colLen_zero_ofPartition {n : ℕ} (p : Nat.Partition n) :
    (YoungDiagram.ofPartition p).colLen 0 = p.parts.card := by
  rw [YoungDiagram.colLen_ofPartition, Nat.Partition.filter_pos_parts]

private theorem mem_restricted_le_iff_rowLen_zero_le {m d : ℕ} (p : m.Partition) :
    p ∈ Nat.Partition.restricted m (· ≤ d) ↔ (YoungDiagram.ofPartition p).rowLen 0 ≤ d := by
  rw [← Nat.Partition.largestPart_eq_rowLen_zero]
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hp ↦ ?_, fun hle x hx ↦ (Nat.Partition.le_largestPart_of_mem hx).trans hle⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact hp _ (Nat.Partition.largestPart_mem_parts (Nat.pos_of_ne_zero hm) p)

private def durfeeRankFiberEquiv {n d a b : ℕ} (hab : d ^ 2 + a + b = n) :
    {p : n.Partition // p.durfee = d ∧
      (YoungDiagram.ofPartition p).durfeeRightArm.card = a ∧
      (YoungDiagram.ofPartition p).durfeeBottomLeg.card = b} ≃
    ↥(Nat.Partition.restricted a (· ≤ d)) × ↥(Nat.Partition.restricted b (· ≤ d)) where
  toFun := fun ⟨p, hp, ha, hb⟩ ↦
    (⟨(YoungDiagram.ofPartition p).durfeeRightArm.toPartition ha, by
        rw [mem_restricted_le_iff_rowLen_zero_le, YoungDiagram.ofPartition_toPartition]
        exact (YoungDiagram.ofPartition p).durfeeRightArm_rowLen_zero_le.trans_eq hp⟩,
     ⟨(YoungDiagram.ofPartition p).durfeeBottomLeg.toPartition hb, by
        rw [mem_restricted_le_iff_rowLen_zero_le, YoungDiagram.ofPartition_toPartition]
        exact (YoungDiagram.ofPartition p).durfeeBottomLeg_rowLen_zero_le.trans_eq hp⟩)
  invFun := fun ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩ ↦
    let α := YoungDiagram.ofPartition p₁
    let β := YoungDiagram.ofPartition p₂
    have hα : α.rowLen 0 ≤ d := (mem_restricted_le_iff_rowLen_zero_le p₁).mp hp₁
    have hβ : β.rowLen 0 ≤ d := (mem_restricted_le_iff_rowLen_zero_le p₂).mp hp₂
    let μ := YoungDiagram.ofDurfeeDecomp d α β hα hβ
    have hμcard : μ.card = n := by
      rw [YoungDiagram.card_ofDurfeeDecomp, YoungDiagram.card_ofPartition,
        YoungDiagram.card_ofPartition, hab]
    ⟨μ.toPartition hμcard,
     by rw [Nat.Partition.durfee_def, YoungDiagram.ofPartition_toPartition,
          YoungDiagram.durfee_ofDurfeeDecomp],
     by rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.durfeeRightArm_ofDurfeeDecomp,
          YoungDiagram.card_ofPartition],
     by rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp,
          YoungDiagram.card_ofPartition]⟩
  left_inv := by
    rintro ⟨p, rfl, rfl, rfl⟩
    ext1; apply YoungDiagram.ofPartition_injective; dsimp
    simp only [YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.ofDurfeeDecomp_durfee (YoungDiagram.ofPartition p)
  right_inv := by
    rintro ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
    ext1 <;> ext1 <;> apply YoungDiagram.ofPartition_injective <;> dsimp <;>
      rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition]
    · exact YoungDiagram.durfeeRightArm_ofDurfeeDecomp _ _ _ _ _
    · exact YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp _ _ _ _ _

private theorem coeff_rankSeries_eq_sum_durfee (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (rankSeries R) =
      ∑ d ∈ Finset.range (n + 1),
        coeff n (X ^ (d ^ 2) * restrictedNumPartsSeries R d 1 *
          restrictedNumPartsSeries R d (-1)) := by
  have h1 : coeff n (rankSeries R) =
      ∑ p : Nat.Partition n, (LaurentPolynomial.T (PaperLib.Nat.Partition.dysonRank p) :
        R[T;T⁻¹]) := by
    rw [coeff_rankSeries]
    have hmaps : ∀ p ∈ (Finset.univ : Finset n.Partition),
        PaperLib.Nat.Partition.dysonRank p ∈ Finset.Icc (-(n : ℤ)) n := fun p _ ↦ by
      have := PaperLib.Nat.Partition.abs_dysonRank_le p; rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_congr rfl (fun p hp ↦ by
        rw [(Finset.mem_filter.mp hp).2] : ∀ p ∈ Finset.univ.filter
          (fun p : n.Partition ↦ PaperLib.Nat.Partition.dysonRank p = m),
          (LaurentPolynomial.T (PaperLib.Nat.Partition.dysonRank p) : R[T;T⁻¹]) =
            LaurentPolynomial.T m),
      Finset.sum_const, ← PaperLib.Nat.Partition.dysonRankCount_def, nsmul_eq_mul, map_natCast]
  have hd_maps : ∀ p ∈ (Finset.univ : Finset n.Partition), p.durfee ∈ Finset.range (n + 1) :=
    fun p _ ↦ by rw [Finset.mem_range]; have := p.durfee_sq_le; nlinarith
  rw [h1, ← Finset.sum_fiberwise_of_maps_to hd_maps]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hsq : d ^ 2 ≤ n
  · let armLeg (p : n.Partition) : ℕ × ℕ :=
      ((YoungDiagram.ofPartition p).durfeeRightArm.card,
       (YoungDiagram.ofPartition p).durfeeBottomLeg.card)
    have hmaps : ∀ p ∈ (Finset.univ.filter fun p : n.Partition ↦ p.durfee = d),
        armLeg p ∈ Finset.antidiagonal (n - d ^ 2) := fun p hp ↦ by
      rw [Finset.mem_filter] at hp; rw [Finset.mem_antidiagonal]
      have hc := (YoungDiagram.ofPartition p).card_eq_durfee_sq_add
      rw [YoungDiagram.card_ofPartition, Nat.Partition.durfee_ofPartition, hp.2] at hc
      dsimp [armLeg]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    conv_rhs =>
      rw [mul_assoc, coeff_X_pow_mul', ite_eq_left hsq, coeff_mul]
      simp only [coeff_restrictedNumPartsSeries, one_mul, neg_one_mul]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
    have hab' : d ^ 2 + a + b = n := by rw [Finset.mem_antidiagonal] at hab; omega
    let S : Finset n.Partition := Finset.univ.filter fun p : n.Partition ↦ p.durfee = d ∧
      (YoungDiagram.ofPartition p).durfeeRightArm.card = a ∧
      (YoungDiagram.ofPartition p).durfeeBottomLeg.card = b
    have hfib : (Finset.univ.filter fun p : n.Partition ↦ p.durfee = d).filter
        (fun p ↦ armLeg p = (a, b)) = S := by ext p; simp [S, armLeg, Prod.ext_iff]
    rw [hfib, Finset.sum_mul, ← Finset.sum_coe_sort S]
    simp_rw [Finset.mul_sum]
    have hsum_equiv := Fintype.sum_equiv (durfeeRankFiberEquiv hab')
      (fun x ↦ (LaurentPolynomial.T (PaperLib.Nat.Partition.dysonRank x.1) : R[T;T⁻¹]))
      (fun y ↦ (LaurentPolynomial.T ((y.1.1.parts.card : ℤ) - (y.2.1.parts.card : ℤ)) : R[T;T⁻¹]))
      (fun ⟨p, _, ha, hb⟩ ↦ by
        dsimp [durfeeRankFiberEquiv]; congr 1
        rw [PaperLib.Nat.Partition.dysonRank_def, Nat.Partition.largestPart_eq_rowLen_zero,
          ← colLen_zero_ofPartition p]
        have hdecomp := (YoungDiagram.ofDurfeeDecomp_durfee (YoungDiagram.ofPartition p)).symm
        have hrow : (YoungDiagram.ofPartition p).rowLen 0 =
            (YoungDiagram.ofPartition p).durfee +
              ((YoungDiagram.ofPartition p).durfeeRightArm.toPartition ha).parts.card := by
          conv_lhs => rw [hdecomp]
          rw [rowLen_zero_ofDurfeeDecomp, ← colLen_zero_ofPartition,
            YoungDiagram.ofPartition_toPartition]
        have hcol : (YoungDiagram.ofPartition p).colLen 0 =
            (YoungDiagram.ofPartition p).durfee +
              ((YoungDiagram.ofPartition p).durfeeBottomLeg.toPartition hb).parts.card := by
          conv_lhs => rw [hdecomp]
          rw [colLen_zero_ofDurfeeDecomp, ← colLen_zero_ofPartition,
            YoungDiagram.ofPartition_toPartition]
        rw [hrow, hcol]; omega)
    have hsort : ∑ x : S, (LaurentPolynomial.T (PaperLib.Nat.Partition.dysonRank x.1) : R[T;T⁻¹]) =
        ∑ x : {p : n.Partition // p.durfee = d ∧
          (YoungDiagram.ofPartition p).durfeeRightArm.card = a ∧
          (YoungDiagram.ofPartition p).durfeeBottomLeg.card = b},
          (LaurentPolynomial.T (PaperLib.Nat.Partition.dysonRank x.1) : R[T;T⁻¹]) :=
      Fintype.sum_equiv (Equiv.subtypeEquivRight fun p ↦ by simp [S]) _ _ (fun _ ↦ rfl)
    rw [hsort, hsum_equiv, Fintype.sum_prod_type]
    dsimp only; symm; rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun p₂ _ ↦ (LaurentPolynomial.T_sub _ _).symm
  · have hempty : (Finset.univ.filter fun p : n.Partition ↦ p.durfee = d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; rintro p - rfl; exact absurd p.durfee_sq_le hsq
    rw [hempty, Finset.sum_empty, mul_assoc, coeff_X_pow_mul', ite_eq_right hsq]

/-- `HasSum` version of the Atkin–Swinnerton-Dyer rank generating function identity. -/
theorem hasSum_rankSeries (R : Type*) [CommRing R] [TopologicalSpace R[T;T⁻¹]] :
    HasSum (fun d : ℕ ↦ X ^ (d ^ 2) *
      invOfUnit (∏ i ∈ Finset.range d,
        (1 - C (LaurentPolynomial.T 1) * X ^ (i + 1))) 1 *
      invOfUnit (∏ i ∈ Finset.range d,
        (1 - C (LaurentPolynomial.T (-1)) * X ^ (i + 1))) 1)
      (rankSeries R) := by
  have hdvd : ∀ d : ℕ, (X : (R[T;T⁻¹])⟦X⟧) ^ d ∣
      X ^ (d ^ 2) *
        invOfUnit (∏ i ∈ Finset.range d, (1 - C (LaurentPolynomial.T 1) * X ^ (i + 1))) 1 *
        invOfUnit (∏ i ∈ Finset.range d, (1 - C (LaurentPolynomial.T (-1)) * X ^ (i + 1))) 1 :=
    fun d ↦ by rw [mul_assoc]; exact dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _
  have hsum := hasSum_of_X_pow_dvd _ hdvd
  have heq : (mk fun n ↦ ∑ d ∈ Finset.range (n + 1), coeff n (X ^ (d ^ 2) *
      invOfUnit (∏ i ∈ Finset.range d, (1 - C (LaurentPolynomial.T 1) * X ^ (i + 1))) 1 *
      invOfUnit (∏ i ∈ Finset.range d,
        (1 - C (LaurentPolynomial.T (-1)) * X ^ (i + 1))) 1)) = rankSeries R := by
    ext n : 1; rw [coeff_mk, coeff_rankSeries_eq_sum_durfee]
    simp_rw [restrictedNumPartsSeries_eq_invOfUnit_prod]
  rwa [heq] at hsum

/-- **Atkin–Swinnerton-Dyer generating function identity for Dyson's rank**:
$$R(\zeta; q) = \sum_{d=0}^{\infty} \frac{q^{d^2}}{(\zeta q; q)_d (\zeta^{-1} q; q)_d}.$$ -/
theorem rankSeries_eq (R : Type*) [CommRing R]
    [TopologicalSpace R[T;T⁻¹]] [T2Space R[T;T⁻¹]] :
    rankSeries R = ∑' d : ℕ, X ^ (d ^ 2) *
      invOfUnit (∏ i ∈ Finset.range d, (1 - C (LaurentPolynomial.T 1) * X ^ (i + 1))) 1 *
      invOfUnit (∏ i ∈ Finset.range d, (1 - C (LaurentPolynomial.T (-1)) * X ^ (i + 1))) 1 :=
  (hasSum_rankSeries R).tsum_eq.symm

private theorem coeff_unimodalSeries_eq_sum_peak (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (unimodalSeries R) =
      ∑ c ∈ Finset.range (n + 1),
        coeff n (X ^ c * restrictedNumPartsSeries R c 1 *
          restrictedNumPartsSeries R c (-1)) := by
  have h1 : coeff n (unimodalSeries R) =
      ∑ u : PaperLib.Nat.Partition.WeaklyUnimodal n, (LaurentPolynomial.T u.rank : R[T;T⁻¹]) := by
    rw [coeff_unimodalSeries]
    have hmaps : ∀ u ∈ (Finset.univ : Finset (PaperLib.Nat.Partition.WeaklyUnimodal n)),
        u.rank ∈ Finset.Icc (-(n : ℤ)) n := fun u _ ↦ by
      have := u.abs_rank_le; rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_congr rfl (fun u hu ↦ by
        rw [(Finset.mem_filter.mp hu).2] : ∀ u ∈ Finset.univ.filter
          (fun u : PaperLib.Nat.Partition.WeaklyUnimodal n ↦ u.rank = m),
          (LaurentPolynomial.T u.rank : R[T;T⁻¹]) = LaurentPolynomial.T m),
      Finset.sum_const, ← PaperLib.Nat.Partition.unimodalCount_def, nsmul_eq_mul, map_natCast]
  rw [h1]
  have hde := Fintype.sum_equiv (PaperLib.Nat.Partition.WeaklyUnimodal.decompEquiv n)
    (fun u ↦ (LaurentPolynomial.T u.rank : R[T;T⁻¹]))
    (fun x ↦ (LaurentPolynomial.T
      ((x.2.2.1.1.parts.card : ℤ) - (x.2.2.2.1.parts.card : ℤ)) : R[T;T⁻¹]))
    (fun u ↦ by
      dsimp [PaperLib.Nat.Partition.WeaklyUnimodal.decompEquiv,
        PaperLib.Nat.Partition.WeaklyUnimodal.rank]
      rw [List.length_reverse])
  rw [hde, Fintype.sum_sigma]; dsimp only
  have hinner : ∀ c : Fin (n + 1),
      (∑ y : (a : Fin (n - c.1 + 1)) ×
          ↥(Nat.Partition.restricted a.1 (· ≤ c.1)) ×
            ↥(Nat.Partition.restricted (n - c.1 - a.1) (· ≤ c.1)),
        (LaurentPolynomial.T
          ((y.2.1.1.parts.card : ℤ) - (y.2.2.1.parts.card : ℤ)) : R[T;T⁻¹])) =
      ∑ a ∈ Finset.range (n - c.1 + 1),
        ∑ p₁ ∈ Nat.Partition.restricted a (· ≤ c.1),
          ∑ p₂ ∈ Nat.Partition.restricted (n - c.1 - a) (· ≤ c.1),
            (LaurentPolynomial.T ((p₁.parts.card : ℤ) - (p₂.parts.card : ℤ)) : R[T;T⁻¹]) := by
    intro c; rw [Fintype.sum_sigma]; dsimp only
    have ha : ∀ a : Fin (n - c.1 + 1),
        (∑ pq : ↥(Nat.Partition.restricted a.1 (· ≤ c.1)) ×
            ↥(Nat.Partition.restricted (n - c.1 - a.1) (· ≤ c.1)),
          (LaurentPolynomial.T
            ((pq.1.1.parts.card : ℤ) - (pq.2.1.parts.card : ℤ)) : R[T;T⁻¹])) =
        ∑ p₁ ∈ Nat.Partition.restricted a.1 (· ≤ c.1),
          ∑ p₂ ∈ Nat.Partition.restricted (n - c.1 - a.1) (· ≤ c.1),
            (LaurentPolynomial.T ((p₁.parts.card : ℤ) - (p₂.parts.card : ℤ)) : R[T;T⁻¹]) :=
      fun a ↦ by
        rw [Fintype.sum_prod_type]; dsimp only; symm
        rw [← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_coe_sort _ _).symm
    simp_rw [ha]
    exact Fin.sum_univ_eq_sum_range
      (fun a ↦ ∑ p₁ ∈ Nat.Partition.restricted a (· ≤ c.1),
        ∑ p₂ ∈ Nat.Partition.restricted (n - c.1 - a) (· ≤ c.1),
          (LaurentPolynomial.T ((p₁.parts.card : ℤ) - (p₂.parts.card : ℤ)) : R[T;T⁻¹]))
      (n - c.1 + 1)
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range
    (fun c ↦ ∑ a ∈ Finset.range (n - c + 1),
      ∑ p₁ ∈ Nat.Partition.restricted a (· ≤ c),
        ∑ p₂ ∈ Nat.Partition.restricted (n - c - a) (· ≤ c),
          (LaurentPolynomial.T ((p₁.parts.card : ℤ) - (p₂.parts.card : ℤ)) : R[T;T⁻¹]))
    (n + 1)]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcn : c ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  conv_rhs =>
    rw [mul_assoc, coeff_X_pow_mul', ite_eq_left hcn, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [coeff_restrictedNumPartsSeries, coeff_restrictedNumPartsSeries, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
  simp only [one_mul, neg_one_mul]; exact LaurentPolynomial.T_sub (R := R) _ _

/-- `HasSum` version of the Kim–Lovejoy weakly unimodal generating function identity. -/
theorem hasSum_unimodalSeries (R : Type*) [CommRing R] [TopologicalSpace R[T;T⁻¹]] :
    HasSum (fun c : ℕ ↦ X ^ c *
      invOfUnit (∏ i ∈ Finset.range c, (1 - C (LaurentPolynomial.T 1) * X ^ (i + 1))) 1 *
      invOfUnit (∏ i ∈ Finset.range c, (1 - C (LaurentPolynomial.T (-1)) * X ^ (i + 1))) 1)
      (unimodalSeries R) := by
  have hdvd : ∀ c : ℕ, (X : (R[T;T⁻¹])⟦X⟧) ^ c ∣
      X ^ c *
        invOfUnit (∏ i ∈ Finset.range c, (1 - C (LaurentPolynomial.T 1) * X ^ (i + 1))) 1 *
        invOfUnit (∏ i ∈ Finset.range c, (1 - C (LaurentPolynomial.T (-1)) * X ^ (i + 1))) 1 :=
    fun c ↦ by rw [mul_assoc]; exact dvd_mul_of_dvd_left (dvd_refl _) _
  have hsum := hasSum_of_X_pow_dvd _ hdvd
  have heq : (mk fun n ↦ ∑ c ∈ Finset.range (n + 1), coeff n (X ^ c *
      invOfUnit (∏ i ∈ Finset.range c, (1 - C (LaurentPolynomial.T 1) * X ^ (i + 1))) 1 *
      invOfUnit (∏ i ∈ Finset.range c,
        (1 - C (LaurentPolynomial.T (-1)) * X ^ (i + 1))) 1)) = unimodalSeries R := by
    ext n : 1; rw [coeff_mk, coeff_unimodalSeries_eq_sum_peak]
    simp_rw [restrictedNumPartsSeries_eq_invOfUnit_prod]
  rwa [heq] at hsum

/-- **Kim–Lovejoy generating function identity for weakly unimodal sequences**:
$$U(\zeta; q) = \sum_{c=0}^{\infty} \frac{q^c}{(\zeta q; q)_c (\zeta^{-1} q; q)_c}.$$ -/
theorem unimodalSeries_eq (R : Type*) [CommRing R]
    [TopologicalSpace R[T;T⁻¹]] [T2Space R[T;T⁻¹]] :
    unimodalSeries R = ∑' c : ℕ, X ^ c *
      invOfUnit (∏ i ∈ Finset.range c, (1 - C (LaurentPolynomial.T 1) * X ^ (i + 1))) 1 *
      invOfUnit (∏ i ∈ Finset.range c, (1 - C (LaurentPolynomial.T (-1)) * X ^ (i + 1))) 1 :=
  (hasSum_unimodalSeries R).tsum_eq.symm

end RankAndUnimodalIdentities

end PaperLib.PowerSeries
