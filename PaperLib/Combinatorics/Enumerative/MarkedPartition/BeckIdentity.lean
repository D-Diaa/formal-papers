module

public import PaperLib.Combinatorics.Enumerative.MarkedPartition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Beck's Partition Identity via Marked Partitions

Proof of George Beck's conjecture (first proved by George Andrews) on the excess of the total
number of parts across all odd-part partitions of `n` over the total number of parts across all
distinct-part partitions of `n`:
`totalParts (odds n) - totalParts (distincts n)` equals:
- the number of partitions of `n` having exactly one even part size (possibly repeated),
- the number of partitions of `n` having exactly one repeated part size (all others distinct),
- the number of rectangular pairs `(a, b, λ)` with `a` even, `b ≥ 1`, and `λ ∈ odds (n - a * b)`,
- the number of rectangular pairs `(a, b, λ)` with `a ≥ 1`, `b ≥ 2`, `λ ∈ distincts (n - a * b)`,
  and `a ∉ λ.parts`.

The proof combines the rectangular-pair decomposition from
`PaperLib.Combinatorics.Enumerative.MarkedPartition.Basic`, Euler's partition theorem
(`Nat.Partition.card_odds_eq_card_distincts`), and the pairing recurrence on `distincts`
(`#{λ ∈ distincts m | a ∉ λ.parts} + #{λ ∈ distincts (m - a) | a ∉ λ.parts} = (distincts m).card`
for `1 ≤ a ≤ m`).

## Main definitions

- `PaperLib.Nat.Partition.exactlyOneEvenPart`, `PaperLib.Nat.Partition.exactlyOneRepeatedPart`,
  `PaperLib.Nat.Partition.oddRectPairs`, `PaperLib.Nat.Partition.distinctRepeatRectPairs`:
  canonical finsets of partitions and rectangular pairs witnessing Beck's excess.
- `PaperLib.Nat.Partition.exactlyOneEvenPartEquivOddRectPairs`,
  `PaperLib.Nat.Partition.exactlyOneRepeatedPartEquivDistinctRepeatRectPairs`:
  canonical bijections identifying the two partition families with the two rectangular-pair sets.

## Main results

- `PaperLib.Nat.Partition.card_exactlyOneEvenPart_eq_card_oddRectPairs`,
  `PaperLib.Nat.Partition.card_exactlyOneRepeatedPart_eq_card_distinctRepeatRectPairs`:
  cardinality identities from the canonical rectangular-pair bijections.
- `PaperLib.Nat.Partition.card_distincts_notMem_add_sub`:
  pairing recurrence on distinct partitions omitting part size `a`.
- `PaperLib.Nat.Partition.card_oddRectPairs_eq_card_distinctRepeatRectPairs`,
  `PaperLib.Nat.Partition.card_exactlyOneEvenPart_eq_card_exactlyOneRepeatedPart`,
  `PaperLib.Nat.Partition.totalParts_distincts_add_card_distinctRepeatRectPairs_eq_totalParts_odds`,
  `PaperLib.Nat.Partition.totalParts_distincts_add_card_oddRectPairs_eq_totalParts_odds`,
  `PaperLib.Nat.Partition.totalParts_distincts_add_card_exactlyOneEvenPart_eq_totalParts_odds`,
  `PaperLib.Nat.Partition.totalParts_distincts_add_card_exactlyOneRepeatedPart_eq_totalParts_odds`,
  `PaperLib.Nat.Partition.totalParts_odds_sub_distincts_eq_oddRectPairs`,
  `PaperLib.Nat.Partition.totalParts_odds_sub_distincts_eq_distinctRepeatRectPairs`,
  `PaperLib.Nat.Partition.totalParts_odds_sub_distincts_eq_exactlyOneEvenPart`,
  `PaperLib.Nat.Partition.totalParts_odds_sub_distincts_eq_exactlyOneRepeatedPart`,
  `PaperLib.Nat.Partition.totalParts_distincts_le_totalParts_odds`,
  `PaperLib.Nat.Partition.totalParts_distincts_lt_totalParts_odds_of_two_le`:
  Beck's theorem in natural-number additive form, integer difference form, and strict inequality.

## References

- G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
- G. E. Andrews and K. Eriksson, *Integer Partitions*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9781139167239`.
- G. E. Andrews, *Integer Partitions with Even Parts Below Odd Parts and the Mock Theta Functions*,
  Ann. Comb. **22** (2018), 433–445, `doi:10.1007/s00026-018-0398-9`.
- C. Ballantine and R. Bielak, *Combinatorial Proofs of Two Euler-Type Identities Due to Andrews*,
  Ann. Comb. **23** (2019), 511–525, `doi:10.1007/s00026-019-00449-4`.
- C. Ray and R. Barman, *On Andrews' integer partitions with even parts below odd parts*,
  J. Number Theory **212** (2020), 217–234, `doi:10.1016/j.jnt.2020.02.001`.
-/

public section

open Nat (Partition)
open Nat.Partition

namespace PaperLib.Nat.Partition

/-! ### Private Helpers -/

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem sum_Icc_one_succ (f : ℕ → ℕ) (k : ℕ) :
    ∑ b ∈ Finset.Icc 1 (k + 1), f b = f 1 + ∑ b ∈ Finset.Icc 1 k, f (b + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.add_assoc]

private theorem sum_Icc_two_succ (f : ℕ → ℕ) (k : ℕ) :
    ∑ b ∈ Finset.Icc 2 (k + 2), f b = f 2 + ∑ b ∈ Finset.Icc 2 (k + 1), f (b + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 3), ih,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 2), Nat.add_assoc]

private theorem sum_Icc_one_add_two (f : ℕ → ℕ) (k : ℕ) :
    ∑ b ∈ Finset.Icc 1 (k + 2), f b = f 1 + f 2 + ∑ b ∈ Finset.Icc 1 k, f (b + 2) := by
  rw [sum_Icc_one_succ, sum_Icc_one_succ]
  simp only [Nat.add_assoc]

private theorem sum_Icc_two_add_two (f : ℕ → ℕ) (k : ℕ) :
    ∑ b ∈ Finset.Icc 2 (k + 3), f b = f 2 + f 3 + ∑ b ∈ Finset.Icc 2 (k + 1), f (b + 2) := by
  rw [sum_Icc_two_succ, sum_Icc_two_succ]
  simp only [Nat.add_assoc]

private theorem card_filter_singleton_eq_one_val {s : Finset ℕ} (hs : s.card = 1) :
    s = {∑ x ∈ s, x} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs
  subst ha
  simp

private theorem replicate_count_eq_filter_even {n : ℕ} {p : Nat.Partition n} {a : ℕ}
    (hfin : (p.parts.filter Even).toFinset = {a}) :
    p.parts.filter Even = Multiset.replicate (p.parts.count a) a := by
  have ha_mem : a ∈ p.parts.filter Even := by
    rw [← Multiset.mem_toFinset, hfin]; exact Finset.mem_singleton_self a
  have ha_even : Even a := (Multiset.mem_filter.mp ha_mem).2
  ext x
  by_cases hxa : x = a
  · subst hxa
    simp [ha_even]
  · have hx_not : x ∉ p.parts.filter Even := by
      rw [← Multiset.mem_toFinset, hfin]; exact Finset.notMem_singleton.mpr hxa
    rw [Multiset.count_eq_zero.mpr hx_not]
    simp [Multiset.count_replicate, Ne.symm hxa]

private theorem add_filter_ne_replicate_count {n : ℕ} (p : Nat.Partition n) (a : ℕ) :
    p.parts.filter (· ≠ a) + Multiset.replicate (p.parts.count a) a = p.parts := by
  ext x
  by_cases hxa : x = a
  · subst hxa
    simp
  · simp [Multiset.count_replicate, hxa, Ne.symm hxa]

private theorem sigma_rect_ext {n : ℕ}
    {x y : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b)}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2.parts = y.2.2.parts) : x = y := by
  obtain ⟨a₁, b₁, l₁⟩ := x
  obtain ⟨a₂, b₂, l₂⟩ := y
  dsimp at h1 h2 h3
  subst h1 h2
  exact congrArg
    (fun p : Nat.Partition (n - a₁ * b₁) ↦
      (⟨a₁, b₁, p⟩ : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b)))
    (Nat.Partition.ext h3)

/-! ### Partition Families and Rectangular-Pair Sets -/

/-- Partitions of `n` containing exactly one distinct even part size (possibly repeated). -/
@[expose] def exactlyOneEvenPart (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ (p.parts.filter Even).toFinset.card = 1

/-- Definitional unfolding of `PaperLib.Nat.Partition.exactlyOneEvenPart`. -/
theorem exactlyOneEvenPart_def (n : ℕ) :
    exactlyOneEvenPart n =
      Finset.univ.filter fun p ↦ (p.parts.filter Even).toFinset.card = 1 := rfl

@[simp, grind =]
theorem mem_exactlyOneEvenPart {n : ℕ} {p : Nat.Partition n} :
    p ∈ exactlyOneEvenPart n ↔ (p.parts.filter Even).toFinset.card = 1 := by
  simp [exactlyOneEvenPart_def]

/-- Partitions of `n` having exactly one repeated part size (multiplicity at least `2`), with all
other parts occurring once. -/
@[expose] def exactlyOneRepeatedPart (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ (p.parts.toFinset.filter fun a ↦ 2 ≤ p.parts.count a).card = 1

/-- Definitional unfolding of `PaperLib.Nat.Partition.exactlyOneRepeatedPart`. -/
theorem exactlyOneRepeatedPart_def (n : ℕ) :
    exactlyOneRepeatedPart n =
      Finset.univ.filter fun p ↦
        (p.parts.toFinset.filter fun a ↦ 2 ≤ p.parts.count a).card = 1 := rfl

@[simp, grind =]
theorem mem_exactlyOneRepeatedPart {n : ℕ} {p : Nat.Partition n} :
    p ∈ exactlyOneRepeatedPart n ↔
      (p.parts.toFinset.filter fun a ↦ 2 ≤ p.parts.count a).card = 1 := by
  simp [exactlyOneRepeatedPart_def]

/-- Finite set of rectangular pairs `(a, b, λ)` with `1 ≤ a`, `1 ≤ b`, `a * b ≤ n`, `Even a`,
and `λ ∈ odds (n - a * b)`. -/
@[expose] def oddRectPairs (n : ℕ) :
    Finset ((a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b)) :=
  ((Finset.Icc 1 n).filter Even).sigma fun a ↦
    (Finset.Icc 1 (n / a)).sigma fun b ↦ odds (n - a * b)

/-- Definitional unfolding of `PaperLib.Nat.Partition.oddRectPairs`. -/
theorem oddRectPairs_def (n : ℕ) :
    oddRectPairs n =
      ((Finset.Icc 1 n).filter Even).sigma fun a ↦
        (Finset.Icc 1 (n / a)).sigma fun b ↦ odds (n - a * b) := rfl

@[simp, grind =]
theorem mem_oddRectPairs {n : ℕ} {x : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b)} :
    x ∈ oddRectPairs n ↔
      1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.1 * x.2.1 ≤ n ∧ Even x.1 ∧ x.2.2 ∈ odds (n - x.1 * x.2.1) := by
  rw [oddRectPairs_def]
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, hae⟩, ⟨hb1, hble⟩, hodds⟩
    have hab : x.1 * x.2.1 ≤ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le ha1).mp hble
    exact ⟨ha1, hb1, hab, hae, hodds⟩
  · rintro ⟨ha1, hb1, hab, hae, hodds⟩
    have ha_le : x.1 ≤ n := (Nat.le_mul_of_pos_right x.1 hb1).trans hab
    have hb_le : x.2.1 ≤ n / x.1 := (Nat.le_div_iff_mul_le ha1).mpr (by rw [mul_comm]; exact hab)
    exact ⟨⟨⟨ha1, ha_le⟩, hae⟩, ⟨hb1, hb_le⟩, hodds⟩

/-- Equivalence between `{x // x ∈ oddRectPairs n}` and the corresponding subtype of
`(a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b)`. -/
def oddRectPairsEquivSubtype (n : ℕ) :
    {x // x ∈ oddRectPairs n} ≃
      {x : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b) //
        1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.1 * x.2.1 ≤ n ∧ Even x.1 ∧ x.2.2 ∈ odds (n - x.1 * x.2.1)} where
  toFun x := ⟨x.1, mem_oddRectPairs.mp x.2⟩
  invFun x := ⟨x.1, mem_oddRectPairs.mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite set of rectangular pairs `(a, b, λ)` with `1 ≤ a`, `2 ≤ b`, `a * b ≤ n`,
`λ ∈ distincts (n - a * b)`, and `a ∉ λ.parts`. -/
@[expose] def distinctRepeatRectPairs (n : ℕ) :
    Finset ((a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b)) :=
  (Finset.Icc 1 n).sigma fun a ↦
    (Finset.Icc 2 (n / a)).sigma fun b ↦
      (distincts (n - a * b)).filter fun lam ↦ a ∉ lam.parts

/-- Definitional unfolding of `PaperLib.Nat.Partition.distinctRepeatRectPairs`. -/
theorem distinctRepeatRectPairs_def (n : ℕ) :
    distinctRepeatRectPairs n =
      (Finset.Icc 1 n).sigma fun a ↦
        (Finset.Icc 2 (n / a)).sigma fun b ↦
          (distincts (n - a * b)).filter fun lam ↦ a ∉ lam.parts := rfl

@[simp, grind =]
theorem mem_distinctRepeatRectPairs {n : ℕ}
    {x : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b)} :
    x ∈ distinctRepeatRectPairs n ↔
      1 ≤ x.1 ∧ 2 ≤ x.2.1 ∧ x.1 * x.2.1 ≤ n ∧ x.2.2 ∈ distincts (n - x.1 * x.2.1) ∧
        x.1 ∉ x.2.2.parts := by
  rw [distinctRepeatRectPairs_def]
  simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨⟨ha1, _⟩, ⟨hb2, hble⟩, hdist, hnot⟩
    have hab : x.1 * x.2.1 ≤ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le ha1).mp hble
    exact ⟨ha1, hb2, hab, hdist, hnot⟩
  · rintro ⟨ha1, hb2, hab, hdist, hnot⟩
    have ha_le : x.1 ≤ n := (Nat.le_mul_of_pos_right x.1 (by omega)).trans hab
    have hb_le : x.2.1 ≤ n / x.1 := (Nat.le_div_iff_mul_le ha1).mpr (by rw [mul_comm]; exact hab)
    exact ⟨⟨ha1, ha_le⟩, ⟨hb2, hb_le⟩, hdist, hnot⟩

/-- Equivalence between `{x // x ∈ distinctRepeatRectPairs n}` and the corresponding subtype of
`(a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b)`. -/
def distinctRepeatRectPairsEquivSubtype (n : ℕ) :
    {x // x ∈ distinctRepeatRectPairs n} ≃
      {x : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b) //
        1 ≤ x.1 ∧ 2 ≤ x.2.1 ∧ x.1 * x.2.1 ≤ n ∧ x.2.2 ∈ distincts (n - x.1 * x.2.1) ∧
          x.1 ∉ x.2.2.parts} where
  toFun x := ⟨x.1, mem_distinctRepeatRectPairs.mp x.2⟩
  invFun x := ⟨x.1, mem_distinctRepeatRectPairs.mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Canonical Bijections for `exactlyOneEvenPart` and `exactlyOneRepeatedPart` -/

/-- Canonical bijection separating a partition with exactly one even part size into the repeated
even rectangle `(a^b)` and the remaining odd partition `λ ∈ odds (n - a * b)`. -/
def exactlyOneEvenPartEquivOddRectPairs (n : ℕ) :
    {p // p ∈ exactlyOneEvenPart n} ≃ {x // x ∈ oddRectPairs n} where
  toFun p :=
    let s := (p.1.parts.filter Even).toFinset
    have hs : s.card = 1 := mem_exactlyOneEvenPart.mp p.2
    let a := ∑ y ∈ s, y
    have hfin : s = {a} := card_filter_singleton_eq_one_val hs
    have ha_mem : a ∈ p.1.parts.filter Even := by
      rw [← Multiset.mem_toFinset]; change a ∈ s; rw [hfin]; exact Finset.mem_singleton_self a
    have ha_parts : a ∈ p.1.parts := Multiset.mem_of_mem_filter ha_mem
    have ha_even : Even a := (Multiset.mem_filter.mp ha_mem).2
    let b := p.1.parts.count a
    have hb1 : 1 ≤ b := Multiset.count_pos.mpr ha_parts
    have hfilt_eq : p.1.parts.filter Even = Multiset.replicate b a :=
      replicate_count_eq_filter_even hfin
    have hsum : (p.1.parts.filter (¬ Even ·)).sum + b * a = n := by
      have hs0 : (p.1.parts.filter (¬ Even ·)).sum + (p.1.parts.filter Even).sum = n := by
        rw [← Multiset.sum_add, add_comm, Multiset.filter_add_not, p.1.parts_sum]
      rwa [hfilt_eq, Multiset.sum_replicate, smul_eq_mul] at hs0
    have hab : a * b ≤ n := by rw [Nat.mul_comm] at hsum; omega
    let lam : Nat.Partition (n - a * b) :=
      { parts := p.1.parts.filter (¬ Even ·)
        parts_pos := fun hz ↦ p.1.parts_pos (Multiset.mem_of_mem_filter hz)
        parts_sum := by rw [Nat.mul_comm] at hsum; omega }
    ⟨⟨a, b, lam⟩, mem_oddRectPairs.mpr ⟨p.1.parts_pos ha_parts, hb1, hab, ha_even, by
        simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        intro z hz
        exact (Multiset.mem_filter.mp hz).2⟩⟩
  invFun x :=
    have hx := mem_oddRectPairs.mp x.2
    let a := x.1.1
    let b := x.1.2.1
    let lam := x.1.2.2
    let p : Nat.Partition n :=
      { parts := lam.parts + Multiset.replicate b a
        parts_pos := fun hz ↦ by
          rcases Multiset.mem_add.mp hz with hz | hz
          · exact lam.parts_pos hz
          · rw [(Multiset.mem_replicate.mp hz).2]; exact hx.1
        parts_sum := by
          rw [Multiset.sum_add, lam.parts_sum, Multiset.sum_replicate, smul_eq_mul,
            Nat.mul_comm b a]
          exact Nat.sub_add_cancel hx.2.2.1 }
    have hlam_odd : ∀ z ∈ lam.parts, ¬ Even z := by simpa [odds, restricted] using hx.2.2.2.2
    have hfilt_even : p.parts.filter Even = Multiset.replicate b a := by
      change (lam.parts + Multiset.replicate b a).filter Even = Multiset.replicate b a
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr hlam_odd, zero_add,
        Multiset.filter_eq_self.mpr fun z hz ↦ by
          rw [(Multiset.mem_replicate.mp hz).2]; exact hx.2.2.2.1]
    ⟨p, mem_exactlyOneEvenPart.mpr (by
      rw [hfilt_even]
      have htoFin : (Multiset.replicate b a).toFinset = {a} := by
        ext z
        simp only [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
        exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨Nat.ne_of_gt hx.2.1, hz⟩⟩
      rw [htoFin, Finset.card_singleton])⟩
  left_inv p := by
    obtain ⟨p, hp⟩ := p
    refine Subtype.ext (Nat.Partition.ext ?_)
    dsimp
    set s := (p.parts.filter Even).toFinset
    have hfin : s = {∑ y ∈ s, y} := card_filter_singleton_eq_one_val (mem_exactlyOneEvenPart.mp hp)
    rw [← replicate_count_eq_filter_even hfin, add_comm, Multiset.filter_add_not]
  right_inv x := by
    obtain ⟨⟨a, b, lam⟩, hx⟩ := x
    obtain ⟨_, hb1, _, ha_even, hlam⟩ := mem_oddRectPairs.mp hx
    have hlam_odd : ∀ z ∈ lam.parts, ¬ Even z := by simpa [odds, restricted] using hlam
    have hfilt_even :
        (lam.parts + Multiset.replicate b a).filter Even = Multiset.replicate b a := by
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr hlam_odd, zero_add,
        Multiset.filter_eq_self.mpr fun z hz ↦ by
          rw [(Multiset.mem_replicate.mp hz).2]; exact ha_even]
    have hfilt_odd : (lam.parts + Multiset.replicate b a).filter (¬ Even ·) = lam.parts := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hlam_odd,
        Multiset.filter_eq_nil.mpr (fun z hz ↦ by
          rw [(Multiset.mem_replicate.mp hz).2]; exact not_not.mpr ha_even), add_zero]
    have htoFin : ((lam.parts + Multiset.replicate b a).filter Even).toFinset = {a} := by
      rw [hfilt_even]
      ext z
      simp only [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨Nat.ne_of_gt hb1, hz⟩⟩
    have ha' : ∑ y ∈ ((lam.parts + Multiset.replicate b a).filter Even).toFinset, y = a := by
      rw [htoFin, Finset.sum_singleton]
    have ha_not : a ∉ lam.parts := fun hmem ↦ hlam_odd a hmem ha_even
    have hb' : (lam.parts + Multiset.replicate b a).count
        (∑ y ∈ ((lam.parts + Multiset.replicate b a).filter Even).toFinset, y) = b := by
      rw [ha', Multiset.count_add, Multiset.count_eq_zero.mpr ha_not, zero_add,
        Multiset.count_replicate_self]
    refine Subtype.ext (sigma_rect_ext ha' ?_ ?_)
    · dsimp; exact hb'
    · dsimp; exact hfilt_odd

/-- Cardinality equality between `exactlyOneEvenPart n` and `oddRectPairs n`. -/
theorem card_exactlyOneEvenPart_eq_card_oddRectPairs (n : ℕ) :
    (exactlyOneEvenPart n).card = (oddRectPairs n).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (exactlyOneEvenPartEquivOddRectPairs n)

/-- Canonical bijection separating a partition with exactly one repeated part size into the
repeated rectangle `(a^b)` (`b ≥ 2`) and the remaining distinct partition `λ` omitting `a`. -/
def exactlyOneRepeatedPartEquivDistinctRepeatRectPairs (n : ℕ) :
    {p // p ∈ exactlyOneRepeatedPart n} ≃ {x // x ∈ distinctRepeatRectPairs n} where
  toFun p :=
    let s := p.1.parts.toFinset.filter fun a ↦ 2 ≤ p.1.parts.count a
    have hs : s.card = 1 := mem_exactlyOneRepeatedPart.mp p.2
    let a := ∑ y ∈ s, y
    have hfin : s = {a} := card_filter_singleton_eq_one_val hs
    have ha_mem : a ∈ s := by rw [hfin]; exact Finset.mem_singleton_self a
    have ha_parts : a ∈ p.1.parts := Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha_mem).1
    let b := p.1.parts.count a
    have hb2 : 2 ≤ b := (Finset.mem_filter.mp ha_mem).2
    have hadd := add_filter_ne_replicate_count p.1 a
    have hsum : (p.1.parts.filter (· ≠ a)).sum + b * a = n := by
      have hs0 := congrArg Multiset.sum hadd
      rwa [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.1.parts_sum] at hs0
    have hab : a * b ≤ n := by rw [Nat.mul_comm] at hsum; omega
    let lam : Nat.Partition (n - a * b) :=
      { parts := p.1.parts.filter (· ≠ a)
        parts_pos := fun hz ↦ p.1.parts_pos (Multiset.mem_of_mem_filter hz)
        parts_sum := by rw [Nat.mul_comm] at hsum; omega }
    have hnodup : lam.parts.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro z
      by_cases hza : z = a
      · subst hza; change (p.1.parts.filter (· ≠ a)).count a ≤ 1
        simp
      · change (p.1.parts.filter (· ≠ a)).count z ≤ 1
        simp only [Multiset.count_filter, hza, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hz_mem : z ∈ p.1.parts
        · have hz_not : z ∉ s := by rw [hfin]; exact Finset.notMem_singleton.mpr hza
          simp only [s, Finset.mem_filter, Multiset.mem_toFinset, not_and, not_le] at hz_not
          exact Nat.lt_succ_iff.mp (hz_not hz_mem)
        · rw [Multiset.count_eq_zero.mpr hz_mem]; exact Nat.zero_le 1
    ⟨⟨a, b, lam⟩, mem_distinctRepeatRectPairs.mpr ⟨p.1.parts_pos ha_parts, hb2, hab, by
        simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnodup,
      fun hmem ↦ (Multiset.mem_filter.mp hmem).2 rfl⟩⟩
  invFun x :=
    have hx := mem_distinctRepeatRectPairs.mp x.2
    let a := x.1.1
    let b := x.1.2.1
    let lam := x.1.2.2
    have ha1 : 1 ≤ a := hx.1
    have hb2 : 2 ≤ b := hx.2.1
    have hab : a * b ≤ n := hx.2.2.1
    have hnodup : lam.parts.Nodup := by simpa [distincts] using hx.2.2.2.1
    have ha_not : a ∉ lam.parts := hx.2.2.2.2
    let p : Nat.Partition n :=
      { parts := lam.parts + Multiset.replicate b a
        parts_pos := fun hz ↦ by
          rcases Multiset.mem_add.mp hz with hz | hz
          · exact lam.parts_pos hz
          · rw [(Multiset.mem_replicate.mp hz).2]; exact ha1
        parts_sum := by
          rw [Multiset.sum_add, lam.parts_sum, Multiset.sum_replicate, smul_eq_mul,
            Nat.mul_comm b a]
          exact Nat.sub_add_cancel hab }
    have hs_eq : (p.parts.toFinset.filter fun z ↦ 2 ≤ p.parts.count z) = {a} := by
      ext z
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hcnt⟩
        by_contra hza
        have hcnt_le : p.parts.count z ≤ 1 := by
          change (lam.parts + Multiset.replicate b a).count z ≤ 1
          simp only [Multiset.count_add, Multiset.count_replicate, Ne.symm hza, ↓reduceIte,
            add_zero]
          exact Multiset.nodup_iff_count_le_one.mp hnodup z
        omega
      · rintro rfl
        refine ⟨Multiset.mem_add.mpr
          (Or.inr (Multiset.mem_replicate.mpr ⟨by dsimp [b] at hb2; omega, rfl⟩)), ?_⟩
        change 2 ≤ (lam.parts + Multiset.replicate b a).count a
        rw [Multiset.count_add, Multiset.count_eq_zero.mpr ha_not, zero_add,
          Multiset.count_replicate_self]
        exact hb2
    ⟨p, mem_exactlyOneRepeatedPart.mpr (by rw [hs_eq, Finset.card_singleton])⟩
  left_inv p := by
    obtain ⟨p, _⟩ := p
    refine Subtype.ext (Nat.Partition.ext ?_)
    dsimp
    set s := p.parts.toFinset.filter fun a ↦ 2 ≤ p.parts.count a
    exact add_filter_ne_replicate_count p (∑ y ∈ s, y)
  right_inv x := by
    obtain ⟨⟨a, b, lam⟩, hx⟩ := x
    obtain ⟨ha1, hb2, hab, hdist, ha_not⟩ := mem_distinctRepeatRectPairs.mp hx
    have hnodup : lam.parts.Nodup := by simpa [distincts] using hdist
    let parts := lam.parts + Multiset.replicate b a
    have hs_eq : (parts.toFinset.filter fun z ↦ 2 ≤ parts.count z) = {a} := by
      ext z
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hcnt⟩
        by_contra hza
        have hcnt_le : parts.count z ≤ 1 := by
          dsimp [parts]
          simp only [Multiset.count_add, Multiset.count_replicate, Ne.symm hza, ↓reduceIte,
            add_zero]
          exact Multiset.nodup_iff_count_le_one.mp hnodup z
        omega
      · rintro rfl
        refine ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr
          ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hb2), rfl⟩)), ?_⟩
        dsimp [parts]
        rw [Multiset.count_add, Multiset.count_eq_zero.mpr ha_not, zero_add,
          Multiset.count_replicate_self]
        exact hb2
    have ha' : ∑ y ∈ (parts.toFinset.filter fun z ↦ 2 ≤ parts.count z), y = a := by
      rw [hs_eq, Finset.sum_singleton]
    have hb' : parts.count (∑ y ∈ (parts.toFinset.filter fun z ↦ 2 ≤ parts.count z), y) = b := by
      rw [ha']; dsimp [parts]
      rw [Multiset.count_add, Multiset.count_eq_zero.mpr ha_not, zero_add,
        Multiset.count_replicate_self]
    have hfilt : parts.filter (· ≠ a) = lam.parts := by
      dsimp [parts]
      rw [Multiset.filter_add,
        Multiset.filter_eq_self.mpr (fun z hz ↦ ne_of_mem_of_not_mem hz ha_not),
        Multiset.filter_eq_nil.mpr (fun z hz ↦ by
          have := (Multiset.mem_replicate.mp hz).2; simp [this]), add_zero]
    refine Subtype.ext (sigma_rect_ext ha' ?_ ?_)
    · dsimp; exact hb'
    · dsimp; rw [ha']; exact hfilt

/-- Cardinality equality between `exactlyOneRepeatedPart n` and `distinctRepeatRectPairs n`. -/
theorem card_exactlyOneRepeatedPart_eq_card_distinctRepeatRectPairs (n : ℕ) :
    (exactlyOneRepeatedPart n).card = (distinctRepeatRectPairs n).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (exactlyOneRepeatedPartEquivDistinctRepeatRectPairs n)

/-! ### Pairing Recurrence and Beck's Theorem -/

private theorem card_distincts_mem_eq_card_notMem_sub {m a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) :
    ((distincts m).filter fun lam ↦ a ∈ lam.parts).card =
      ((distincts (m - a)).filter fun lam ↦ a ∉ lam.parts).card := by
  let e : {lam : Nat.Partition m // lam ∈ distincts m ∧ a ∈ lam.parts} ≃
      {lam : Nat.Partition (m - a) // lam ∈ distincts (m - a) ∧ a ∉ lam.parts} :=
    { toFun := fun ⟨lam, hdist, ha⟩ ↦
        let q := partitionWithPartEquiv ha1 ham ⟨lam, ha⟩
        have hnodup : lam.parts.Nodup := by simpa [distincts] using hdist
        ⟨q, by
          simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [show q.parts = lam.parts.erase a from partitionWithPartEquiv_apply_parts _ _ _]
          exact hnodup.erase a,
          by
            rw [show q.parts = lam.parts.erase a from partitionWithPartEquiv_apply_parts _ _ _]
            have hcnt := Multiset.nodup_iff_count_le_one.mp hnodup a
            rw [← Multiset.count_pos, Multiset.count_erase_self]
            omega⟩
      invFun := fun ⟨q, hdist, hnot⟩ ↦
        let p := (partitionWithPartEquiv ha1 ham).symm q
        have hnodup : q.parts.Nodup := by simpa [distincts] using hdist
        ⟨p.1, by
          simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [show p.1.parts = a ::ₘ q.parts from partitionWithPartEquiv_symm_apply_parts _ _ _]
          exact Multiset.nodup_cons.mpr ⟨hnot, hnodup⟩, p.2⟩
      left_inv := fun ⟨lam, _, ha⟩ ↦ Subtype.ext <|
        show ((partitionWithPartEquiv ha1 ham).symm
          (partitionWithPartEquiv ha1 ham ⟨lam, ha⟩)).1 = lam from
          congrArg Subtype.val (Equiv.symm_apply_apply (partitionWithPartEquiv ha1 ham) ⟨lam, ha⟩)
      right_inv := fun ⟨q, _, _⟩ ↦ by
        dsimp
        exact Subtype.ext <| Equiv.apply_symm_apply (partitionWithPartEquiv ha1 ham) q }
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  have h1 :
      Fintype.card {lam : Nat.Partition m // lam ∈ (distincts m).filter fun lam ↦ a ∈ lam.parts} =
        Fintype.card {lam : Nat.Partition m // lam ∈ distincts m ∧ a ∈ lam.parts} := by
    refine Fintype.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mp hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr hx⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h2 : Fintype.card {lam : Nat.Partition (m - a) //
      lam ∈ (distincts (m - a)).filter fun lam ↦ a ∉ lam.parts} =
      Fintype.card {lam : Nat.Partition (m - a) // lam ∈ distincts (m - a) ∧ a ∉ lam.parts} := by
    refine Fintype.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mp hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr hx⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [h1, h2]
  exact Fintype.card_congr e

private theorem card_distincts_mem_add_notMem {m a : ℕ} :
    ((distincts m).filter fun lam ↦ a ∈ lam.parts).card +
      ((distincts m).filter fun lam ↦ a ∉ lam.parts).card = (distincts m).card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  simp only [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  split_ifs <;> omega

/-- Pairing recurrence for distinct partitions omitting a positive part `a ≤ m`:
`#{λ ∈ distincts m | a ∉ λ.parts} + #{λ ∈ distincts (m - a) | a ∉ λ.parts} = (distincts m).card`.
-/
theorem card_distincts_notMem_add_sub {m a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) :
    ((distincts m).filter fun lam ↦ a ∉ lam.parts).card +
      ((distincts (m - a)).filter fun lam ↦ a ∉ lam.parts).card = (distincts m).card := by
  rw [← card_distincts_mem_eq_card_notMem_sub ha1 ham, Nat.add_comm]
  exact card_distincts_mem_add_notMem

private theorem card_distincts_notMem_eq_of_lt {m a : ℕ} (hma : m < a) :
    ((distincts m).filter fun lam ↦ a ∉ lam.parts).card = (distincts m).card := by
  rw [Finset.filter_true_of_mem]
  intro lam _ hmem
  have hle := lam.le_of_mem_parts hmem
  omega

private theorem card_distincts_mem_eq_zero_of_lt {m a : ℕ} (hma : m < a) :
    ((distincts m).filter fun lam ↦ a ∈ lam.parts).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro lam _ hmem
  have hle := lam.le_of_mem_parts hmem
  omega

private theorem abstract_sum_even_eq_sum_sub {a : ℕ} (ha1 : 1 ≤ a) (d f g : ℕ → ℕ)
    (hsum : ∀ m, g m + f m = d m) (hlt : ∀ m < a, g m = 0 ∧ f m = d m)
    (hge : ∀ m, a ≤ m → g m = f (m - a)) :
    ∀ m : ℕ,
      ∑ k ∈ Finset.Icc 1 (m / (2 * a)), d (m - 2 * a * k) =
        ∑ b ∈ Finset.Icc 2 (m / a), f (m - a * b) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm2 : m < 2 * a
    · have hdiv1 : m / (2 * a) = 0 := Nat.div_eq_of_lt hm2
      have hdiv2 : m / a ≤ 1 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul ha1).mpr (by omega))
      rw [hdiv1, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
      rw [Finset.Icc_eq_empty (by omega : ¬ 2 ≤ m / a), Finset.sum_empty]
    · have hm2_le : 2 * a ≤ m := Nat.le_of_not_lt hm2
      have ih' := ih (m - 2 * a) (by omega)
      have hdiv2a : m / (2 * a) = (m - 2 * a) / (2 * a) + 1 := by
        have hpos : 0 < 2 * a := by omega
        have h := Nat.add_div_right (m - 2 * a) hpos
        rwa [Nat.sub_add_cancel hm2_le] at h
      have hLHS :
          ∑ k ∈ Finset.Icc 1 (m / (2 * a)), d (m - 2 * a * k) =
            d (m - 2 * a) +
              ∑ k ∈ Finset.Icc 1 ((m - 2 * a) / (2 * a)), d ((m - 2 * a) - 2 * a * k) := by
        rw [hdiv2a, sum_Icc_one_succ, Nat.mul_one]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ congrArg d ?_
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, ← Nat.sub_add_eq]
      rw [hLHS, ih']
      have hdiv_a : m / a = (m - 2 * a) / a + 2 := by
        have h := Nat.add_div_right (m - 2 * a) ha1
        rw [show m - 2 * a + a = m - a by omega] at h
        have h2 := Nat.add_div_right (m - a) ha1
        rw [Nat.sub_add_cancel (by omega : a ≤ m)] at h2
        omega
      by_cases hm3 : m < 3 * a
      · have hma_lt : m - 2 * a < a := by omega
        have hdiv_a0 : (m - 2 * a) / a = 0 := Nat.div_eq_of_lt hma_lt
        have hm_div_a : m / a = 2 := by rw [hdiv_a, hdiv_a0]
        rw [hdiv_a0, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 0), Finset.sum_empty, add_zero,
          hm_div_a, Finset.Icc_self, Finset.sum_singleton, Nat.mul_two,
          show a + a = 2 * a by omega, (hlt _ hma_lt).2]
      · have hma_le : a ≤ m - 2 * a := by omega
        have hk1 : 1 ≤ (m - 2 * a) / a :=
          (Nat.le_div_iff_mul_le ha1).mpr (by rw [Nat.one_mul]; exact hma_le)
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hk1
        have hRHS :
            ∑ b ∈ Finset.Icc 2 (m / a), f (m - a * b) =
              f (m - 2 * a) + f (m - 3 * a) +
                ∑ b ∈ Finset.Icc 2 ((m - 2 * a) / a), f ((m - 2 * a) - a * b) := by
          rw [hdiv_a, hr, show r + 1 + 2 = r + 3 by omega, sum_Icc_two_add_two,
            Nat.mul_two, show a + a = 2 * a by omega, show a * 3 = 3 * a by omega]
          congr 1
          rw [← hr]
          refine Finset.sum_congr rfl fun b _ ↦ congrArg f ?_
          rw [Nat.mul_add, Nat.mul_two, show a + a = 2 * a by omega, Nat.add_comm,
            ← Nat.sub_add_eq]
        have hrec : f (m - 2 * a) + f (m - 3 * a) = d (m - 2 * a) := by
          rw [show m - 3 * a = (m - 2 * a) - a by
            rw [← Nat.sub_add_eq, show 2 * a + a = 3 * a by omega]]
          rw [← hge (m - 2 * a) hma_le, Nat.add_comm]
          exact hsum (m - 2 * a)
        rw [hRHS, hrec]

private theorem abstract_sum_all_eq_add_two_mul {a : ℕ} (ha1 : 1 ≤ a) (d f g : ℕ → ℕ)
    (hsum : ∀ m, g m + f m = d m) (hlt : ∀ m < a, g m = 0 ∧ f m = d m)
    (hge : ∀ m, a ≤ m → g m = f (m - a)) :
    ∀ m : ℕ,
      ∑ b ∈ Finset.Icc 1 (m / a), d (m - a * b) =
        g m + 2 * ∑ k ∈ Finset.Icc 1 (m / (2 * a)), d (m - 2 * a * k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hma : m < a
    · have hdiv1 : m / a = 0 := Nat.div_eq_of_lt hma
      have hdiv2 : m / (2 * a) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv1, hdiv2, Finset.Icc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty,
        (hlt m hma).1, zero_add, mul_zero]
    · have hma_le : a ≤ m := Nat.le_of_not_lt hma
      by_cases hm2 : m < 2 * a
      · have hdiv1 : m / a = 1 := by
          apply Nat.le_antisymm
          · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul ha1).mpr (by omega))
          · exact (Nat.le_div_iff_mul_le ha1).mpr (by rw [Nat.one_mul]; exact hma_le)
        have hdiv2 : m / (2 * a) = 0 := Nat.div_eq_of_lt hm2
        rw [hdiv1, hdiv2, Finset.Icc_self, Finset.sum_singleton,
          Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero, Nat.mul_one,
          hge m hma_le, (hlt (m - a) (by omega)).2]
      · have hm2_le : 2 * a ≤ m := Nat.le_of_not_lt hm2
        have ih' := ih (m - 2 * a) (by omega)
        have hdiv_a : m / a = (m - 2 * a) / a + 2 := by
          have h := Nat.add_div_right (m - 2 * a) ha1
          rw [show m - 2 * a + a = m - a by omega] at h
          have h2 := Nat.add_div_right (m - a) ha1
          rw [Nat.sub_add_cancel hma_le] at h2
          omega
        have hdiv_2a : m / (2 * a) = (m - 2 * a) / (2 * a) + 1 := by
          have hpos : 0 < 2 * a := by omega
          have h := Nat.add_div_right (m - 2 * a) hpos
          rwa [Nat.sub_add_cancel hm2_le] at h
        have hLHS :
            ∑ b ∈ Finset.Icc 1 (m / a), d (m - a * b) =
              d (m - a) + d (m - 2 * a) +
                ∑ b ∈ Finset.Icc 1 ((m - 2 * a) / a), d ((m - 2 * a) - a * b) := by
          rw [hdiv_a, sum_Icc_one_add_two, Nat.mul_one, Nat.mul_two, show a + a = 2 * a by omega]
          congr 1
          refine Finset.sum_congr rfl fun b _ ↦ congrArg d ?_
          rw [Nat.mul_add, Nat.mul_two, show a + a = 2 * a by omega, Nat.add_comm,
            ← Nat.sub_add_eq]
        have hS2 :
            ∑ k ∈ Finset.Icc 1 (m / (2 * a)), d (m - 2 * a * k) =
              d (m - 2 * a) +
                ∑ k ∈ Finset.Icc 1 ((m - 2 * a) / (2 * a)), d ((m - 2 * a) - 2 * a * k) := by
          rw [hdiv_2a, sum_Icc_one_succ, Nat.mul_one]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ congrArg d ?_
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, ← Nat.sub_add_eq]
        have hrec : d (m - a) = g m + f (m - 2 * a) := by
          rw [← hsum (m - a), hge (m - a) (by omega), show m - a - a = m - 2 * a by omega,
            hge m hma_le, Nat.add_comm]
        have hpart := hsum (m - 2 * a)
        linarith only [hLHS, ih', hS2, hrec, hpart]

private def distCount (k : ℕ) : ℕ := (distincts k).card

private def distNotMemCount (a k : ℕ) : ℕ :=
  ((distincts k).filter fun lam ↦ a ∉ lam.parts).card

private def distMemCount (a k : ℕ) : ℕ :=
  ((distincts k).filter fun lam ↦ a ∈ lam.parts).card

private theorem distMemCount_add_distNotMemCount (a k : ℕ) :
    distMemCount a k + distNotMemCount a k = distCount k :=
  card_distincts_mem_add_notMem

private theorem distCount_lt_spec {a k : ℕ} (hk : k < a) :
    distMemCount a k = 0 ∧ distNotMemCount a k = distCount k :=
  ⟨card_distincts_mem_eq_zero_of_lt hk, card_distincts_notMem_eq_of_lt hk⟩

private theorem distMemCount_eq_distNotMemCount_sub {a k : ℕ} (ha1 : 1 ≤ a) (hk : a ≤ k) :
    distMemCount a k = distNotMemCount a (k - a) :=
  card_distincts_mem_eq_card_notMem_sub ha1 hk

private theorem sum_even_distincts_eq_sum_notMem {a : ℕ} (ha1 : 1 ≤ a) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m / (2 * a)), (distincts (m - 2 * a * k)).card =
      ∑ b ∈ Finset.Icc 2 (m / a),
        ((distincts (m - a * b)).filter fun lam ↦ a ∉ lam.parts).card := by
  simpa only [distCount, distNotMemCount, distMemCount] using
    abstract_sum_even_eq_sum_sub ha1 distCount (distNotMemCount a) (distMemCount a)
      (distMemCount_add_distNotMemCount a) (fun _ hk ↦ distCount_lt_spec hk)
      (fun _ hk ↦ distMemCount_eq_distNotMemCount_sub ha1 hk) m

private theorem sum_all_distincts_eq_mem_add_two_mul_even {a : ℕ} (ha1 : 1 ≤ a) (m : ℕ) :
    ∑ b ∈ Finset.Icc 1 (m / a), (distincts (m - a * b)).card =
      ((distincts m).filter fun lam ↦ a ∈ lam.parts).card +
        2 * ∑ k ∈ Finset.Icc 1 (m / (2 * a)), (distincts (m - 2 * a * k)).card := by
  simpa only [distCount, distNotMemCount, distMemCount] using
    abstract_sum_all_eq_add_two_mul ha1 distCount (distNotMemCount a) (distMemCount a)
      (distMemCount_add_distNotMemCount a) (fun _ hk ↦ distCount_lt_spec hk)
      (fun _ hk ↦ distMemCount_eq_distNotMemCount_sub ha1 hk) m

private theorem card_oddRectPairs_eq_sum_even_distincts (n : ℕ) :
    (oddRectPairs n).card =
      ∑ a ∈ Finset.Icc 1 n,
        ∑ k ∈ Finset.Icc 1 (n / (2 * a)), (distincts (n - 2 * a * k)).card := by
  rw [oddRectPairs_def, Finset.card_sigma]
  simp_rw [Finset.card_sigma, card_odds_eq_card_distincts]
  have hbij :
      ∑ a' ∈ (Finset.Icc 1 n).filter Even,
        ∑ b ∈ Finset.Icc 1 (n / a'), (distincts (n - a' * b)).card =
      ∑ a ∈ Finset.Icc 1 (n / 2),
        ∑ b ∈ Finset.Icc 1 (n / (2 * a)), (distincts (n - 2 * a * b)).card := by
    refine Finset.sum_bij (fun a' _ ↦ a' / 2) ?_ ?_ ?_ ?_
    · intro a' ha'
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha' ⊢
      obtain ⟨⟨h1, hn⟩, k, hk⟩ := ha'
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
      obtain ⟨k₁, hk₁⟩ := ha₁.2
      obtain ⟨k₂, hk₂⟩ := ha₂.2
      omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      refine ⟨2 * a, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, even_two_mul a⟩
    · intro a' ha'
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha'
      obtain ⟨k, hk⟩ := ha'.2
      have h2 : 2 * (a' / 2) = a' := by omega
      rw [h2]
  rw [hbij]
  refine Finset.sum_subset (fun a ha ↦ by
    simp only [Finset.mem_Icc] at ha ⊢; exact ⟨ha.1, by omega⟩) ?_
  intro a ha hnot
  simp only [Finset.mem_Icc] at ha hnot
  have hdiv : n / (2 * a) = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private theorem card_distinctRepeatRectPairs_eq_sum_notMem (n : ℕ) :
    (distinctRepeatRectPairs n).card =
      ∑ a ∈ Finset.Icc 1 n,
        ∑ b ∈ Finset.Icc 2 (n / a),
          ((distincts (n - a * b)).filter fun lam ↦ a ∉ lam.parts).card := by
  rw [distinctRepeatRectPairs_def, Finset.card_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.card_sigma]

private theorem totalParts_odds_add_card_oddRectPairs (n : ℕ) :
    totalParts (odds n) + (oddRectPairs n).card =
      ∑ a ∈ Finset.Icc 1 n,
        ∑ b ∈ Finset.Icc 1 (n / a), (distincts (n - a * b)).card := by
  have hodds : totalParts (odds n) =
      ∑ a ∈ (Finset.Icc 1 n).filter (¬ Even ·),
        ∑ b ∈ Finset.Icc 1 (n / a), (odds (n - a * b)).card := by
    have h_odds_eq : ∀ k : ℕ, restricted k (¬ Even ·) = odds k := fun _ ↦ rfl
    rw [← h_odds_eq n, totalParts_restricted_eq_sum]
    simp_rw [h_odds_eq]
  have hrect : (oddRectPairs n).card =
      ∑ a ∈ (Finset.Icc 1 n).filter Even,
        ∑ b ∈ Finset.Icc 1 (n / a), (odds (n - a * b)).card := by
    rw [oddRectPairs_def, Finset.card_sigma]
    simp_rw [Finset.card_sigma]
  rw [hodds, hrect, add_comm,
    Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Even
      (fun a ↦ ∑ b ∈ Finset.Icc 1 (n / a), (odds (n - a * b)).card)]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact card_odds_eq_card_distincts _

private theorem totalParts_distincts_eq_sum_mem (n : ℕ) :
    totalParts (distincts n) =
      ∑ a ∈ Finset.Icc 1 n, ((distincts n).filter fun lam ↦ a ∈ lam.parts).card := by
  rw [totalParts_eq_sum_totalPartsOf]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [totalPartsOf_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hnodup : p.parts.Nodup := by simpa [distincts] using hp
  by_cases ha : a ∈ p.parts
  · have hle := Multiset.nodup_iff_count_le_one.mp hnodup a
    have hpos := Multiset.count_pos.mpr ha
    simp only [ha, ↓reduceIte]
    omega
  · simp [ha]

/-- Cardinality equality between even-part rectangular pairs and distinct-repeat rectangular pairs.
-/
theorem card_oddRectPairs_eq_card_distinctRepeatRectPairs (n : ℕ) :
    (oddRectPairs n).card = (distinctRepeatRectPairs n).card := by
  rw [card_oddRectPairs_eq_sum_even_distincts, card_distinctRepeatRectPairs_eq_sum_notMem]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  exact sum_even_distincts_eq_sum_notMem (Finset.mem_Icc.mp ha).1 n

/-- Equinumerosity of `exactlyOneEvenPart n` and `exactlyOneRepeatedPart n`. -/
theorem card_exactlyOneEvenPart_eq_card_exactlyOneRepeatedPart (n : ℕ) :
    (exactlyOneEvenPart n).card = (exactlyOneRepeatedPart n).card := by
  rw [card_exactlyOneEvenPart_eq_card_oddRectPairs,
    card_oddRectPairs_eq_card_distinctRepeatRectPairs,
    ← card_exactlyOneRepeatedPart_eq_card_distinctRepeatRectPairs]

/-- Beck's identity (rectangular even-part form):
`totalParts (distincts n) + (oddRectPairs n).card = totalParts (odds n)`. -/
theorem totalParts_distincts_add_card_oddRectPairs_eq_totalParts_odds (n : ℕ) :
    totalParts (distincts n) + (oddRectPairs n).card = totalParts (odds n) := by
  have hsum :
      totalParts (odds n) + (oddRectPairs n).card =
        totalParts (distincts n) + 2 * (oddRectPairs n).card := by
    rw [totalParts_odds_add_card_oddRectPairs, totalParts_distincts_eq_sum_mem,
      card_oddRectPairs_eq_sum_even_distincts, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    exact sum_all_distincts_eq_mem_add_two_mul_even (Finset.mem_Icc.mp ha).1 n
  omega

/-- Beck's identity (rectangular distinct-repeat form):
`totalParts (distincts n) + (distinctRepeatRectPairs n).card = totalParts (odds n)`. -/
theorem totalParts_distincts_add_card_distinctRepeatRectPairs_eq_totalParts_odds (n : ℕ) :
    totalParts (distincts n) + (distinctRepeatRectPairs n).card = totalParts (odds n) := by
  rw [← card_oddRectPairs_eq_card_distinctRepeatRectPairs]
  exact totalParts_distincts_add_card_oddRectPairs_eq_totalParts_odds n

/-- Beck's identity (exactly-one-even-part form):
`totalParts (distincts n) + (exactlyOneEvenPart n).card = totalParts (odds n)`. -/
theorem totalParts_distincts_add_card_exactlyOneEvenPart_eq_totalParts_odds (n : ℕ) :
    totalParts (distincts n) + (exactlyOneEvenPart n).card = totalParts (odds n) := by
  rw [card_exactlyOneEvenPart_eq_card_oddRectPairs]
  exact totalParts_distincts_add_card_oddRectPairs_eq_totalParts_odds n

/-- Beck's identity (exactly-one-repeated-part form):
`totalParts (distincts n) + (exactlyOneRepeatedPart n).card = totalParts (odds n)`. -/
theorem totalParts_distincts_add_card_exactlyOneRepeatedPart_eq_totalParts_odds (n : ℕ) :
    totalParts (distincts n) + (exactlyOneRepeatedPart n).card = totalParts (odds n) := by
  rw [card_exactlyOneRepeatedPart_eq_card_distinctRepeatRectPairs]
  exact totalParts_distincts_add_card_distinctRepeatRectPairs_eq_totalParts_odds n

/-- Integer excess form of Beck's identity via `oddRectPairs`. -/
theorem totalParts_odds_sub_distincts_eq_oddRectPairs (n : ℕ) :
    (totalParts (odds n) : ℤ) - (totalParts (distincts n) : ℤ) = (oddRectPairs n).card := by
  have h := congrArg (Nat.cast (R := ℤ))
    (totalParts_distincts_add_card_oddRectPairs_eq_totalParts_odds n)
  push_cast at h
  omega

/-- Integer excess form of Beck's identity via `distinctRepeatRectPairs`. -/
theorem totalParts_odds_sub_distincts_eq_distinctRepeatRectPairs (n : ℕ) :
    (totalParts (odds n) : ℤ) - (totalParts (distincts n) : ℤ) =
      (distinctRepeatRectPairs n).card := by
  have h := congrArg (Nat.cast (R := ℤ))
    (totalParts_distincts_add_card_distinctRepeatRectPairs_eq_totalParts_odds n)
  push_cast at h
  omega

/-- Integer excess form of Beck's identity via `exactlyOneEvenPart`. -/
theorem totalParts_odds_sub_distincts_eq_exactlyOneEvenPart (n : ℕ) :
    (totalParts (odds n) : ℤ) - (totalParts (distincts n) : ℤ) =
      (exactlyOneEvenPart n).card := by
  have h := congrArg (Nat.cast (R := ℤ))
    (totalParts_distincts_add_card_exactlyOneEvenPart_eq_totalParts_odds n)
  push_cast at h
  omega

/-- Integer excess form of Beck's identity via `exactlyOneRepeatedPart`. -/
theorem totalParts_odds_sub_distincts_eq_exactlyOneRepeatedPart (n : ℕ) :
    (totalParts (odds n) : ℤ) - (totalParts (distincts n) : ℤ) =
      (exactlyOneRepeatedPart n).card := by
  have h := congrArg (Nat.cast (R := ℤ))
    (totalParts_distincts_add_card_exactlyOneRepeatedPart_eq_totalParts_odds n)
  push_cast at h
  omega

/-- The total number of parts in all odd-part partitions of `n` is at least the total number of
parts in all distinct-part partitions of `n`. -/
theorem totalParts_distincts_le_totalParts_odds (n : ℕ) :
    totalParts (distincts n) ≤ totalParts (odds n) := by
  have h := totalParts_distincts_add_card_exactlyOneEvenPart_eq_totalParts_odds n
  omega

/-- For `2 ≤ n`, the total number of parts in `odds n` strictly exceeds that in `distincts n`. -/
theorem totalParts_distincts_lt_totalParts_odds_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    totalParts (distincts n) < totalParts (odds n) := by
  have hpos : 0 < (exactlyOneEvenPart n).card := by
    rw [Finset.card_pos]
    by_cases he : Even n
    · refine ⟨indiscrete n, mem_exactlyOneEvenPart.mpr ?_⟩
      rw [indiscrete_parts (by omega), Multiset.filter_singleton]
      split_ifs
      simp
    · have hn3 : 3 ≤ n := by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
        omega
      let p : Nat.Partition n := ofList n [n - 2, 2] (fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> omega) (by simp; omega)
      refine ⟨p, mem_exactlyOneEvenPart.mpr ?_⟩
      have hne : ¬ Even (n - 2) := by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
        intro ⟨m, hm⟩
        omega
      have hfilt : p.parts.filter Even = {2} := by
        change (↑[n - 2, 2] : Multiset ℕ).filter Even = {2}
        rw [← Multiset.cons_coe, Multiset.filter_cons_of_neg _ hne]
        simp
      rw [hfilt, Multiset.toFinset_singleton, Finset.card_singleton]
  have h := totalParts_distincts_add_card_exactlyOneEvenPart_eq_totalParts_odds n
  omega

/-! ### Non-Vacuity Witnesses (`n = 2` and `n = 4`) -/

example :
    totalParts (odds 2) = 2 ∧
      totalParts (distincts 2) = 1 ∧
      (exactlyOneEvenPart 2).card = 1 ∧
      (exactlyOneRepeatedPart 2).card = 1 ∧
      (oddRectPairs 2).card = 1 ∧
      (distinctRepeatRectPairs 2).card = 1 := by
  have h2_sort :
      (Finset.univ : Finset (Nat.Partition 2)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
        {[2], [1, 1]} := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl⟩
      have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
      have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
      have hsum : (p.parts.sort (· ≥ ·)).sum = 2 := sum_sort_parts p
      generalize p.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega
    · rintro (rfl | rfl) <;> exact ⟨ofList 2 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩
  have hodds2 : odds 2 = {ofList 2 [1, 1] (by decide) rfl} := by
    ext p
    simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hp
      have hw : p.parts.sort (· ≥ ·) ∈ ({[2], [1, 1]} : Finset (List ℕ)) :=
        h2_sort ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h
      · exfalso
        have hm : (2 : ℕ) ∈ p.parts := by rw [← Multiset.mem_sort (· ≥ ·), h]; simp
        exact hp 2 hm (by decide)
      · exact sort_parts_injective (h.trans (sort_coe_of_pairwise (by decide)).symm)
    · rintro rfl; simp [ofList]
  have hdist2 : distincts 2 = {ofList 2 [2] (by decide) rfl} := by
    ext p
    simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hp
      have hw : p.parts.sort (· ≥ ·) ∈ ({[2], [1, 1]} : Finset (List ℕ)) :=
        h2_sort ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h
      · exact sort_parts_injective (h.trans (sort_coe_of_pairwise (by decide)).symm)
      · exfalso
        have hnodup' : (p.parts.sort (· ≥ ·)).Nodup :=
          Multiset.coe_nodup.mp (by rw [Multiset.sort_eq]; exact hp)
        rw [h] at hnodup'
        revert hnodup'; decide
    · rintro rfl; simp [ofList]
  have hot : totalParts (odds 2) = 2 := by rw [totalParts_def, hodds2]; simp [ofList]
  have hdt : totalParts (distincts 2) = 1 := by rw [totalParts_def, hdist2]; simp [ofList]
  have he : (exactlyOneEvenPart 2).card = 1 := by
    have h := totalParts_distincts_add_card_exactlyOneEvenPart_eq_totalParts_odds 2; omega
  have hr : (exactlyOneRepeatedPart 2).card = 1 := by
    have h := totalParts_distincts_add_card_exactlyOneRepeatedPart_eq_totalParts_odds 2; omega
  have ho : (oddRectPairs 2).card = 1 := by
    rw [← card_exactlyOneEvenPart_eq_card_oddRectPairs, he]
  have hd : (distinctRepeatRectPairs 2).card = 1 := by
    rw [← card_exactlyOneRepeatedPart_eq_card_distinctRepeatRectPairs, hr]
  exact ⟨hot, hdt, he, hr, ho, hd⟩

example :
    totalParts (odds 4) = 6 ∧
      totalParts (distincts 4) = 3 ∧
      (exactlyOneEvenPart 4).card = 3 ∧
      (exactlyOneRepeatedPart 4).card = 3 ∧
      (oddRectPairs 4).card = 3 ∧
      (distinctRepeatRectPairs 4).card = 3 ∧
      (∃ p : Nat.Partition 4, p ∈ exactlyOneEvenPart 4) ∧
      (∃ p : Nat.Partition 4, p ∉ exactlyOneEvenPart 4) ∧
      (∃ p : Nat.Partition 4, p ∈ exactlyOneRepeatedPart 4) ∧
      (∃ p : Nat.Partition 4, p ∉ exactlyOneRepeatedPart 4) := by
  have hodds_all := totalParts_odds_four
  have hdist_all := totalParts_distincts_four
  have he : (exactlyOneEvenPart 4).card = 3 := by
    have h := totalParts_distincts_add_card_exactlyOneEvenPart_eq_totalParts_odds 4; omega
  have hr : (exactlyOneRepeatedPart 4).card = 3 := by
    have h := totalParts_distincts_add_card_exactlyOneRepeatedPart_eq_totalParts_odds 4; omega
  have ho : (oddRectPairs 4).card = 3 := by
    rw [← card_exactlyOneEvenPart_eq_card_oddRectPairs, he]
  have hd : (distinctRepeatRectPairs 4).card = 3 := by
    rw [← card_exactlyOneRepeatedPart_eq_card_distinctRepeatRectPairs, hr]
  have hmem_e : ofList 4 [2, 2] (by decide) rfl ∈ exactlyOneEvenPart 4 := by
    rw [mem_exactlyOneEvenPart]; simp only [ofList]; decide
  have hnmem_e : ofList 4 [3, 1] (by decide) rfl ∉ exactlyOneEvenPart 4 := by
    rw [mem_exactlyOneEvenPart]; simp only [ofList]; decide
  have hmem_r : ofList 4 [2, 1, 1] (by decide) rfl ∈ exactlyOneRepeatedPart 4 := by
    rw [mem_exactlyOneRepeatedPart]; simp only [ofList]; decide
  have hnmem_r : ofList 4 [3, 1] (by decide) rfl ∉ exactlyOneRepeatedPart 4 := by
    rw [mem_exactlyOneRepeatedPart]; simp only [ofList]; decide
  exact ⟨hodds_all, hdist_all, he, hr, ho, hd,
    ⟨_, hmem_e⟩, ⟨_, hnmem_e⟩, ⟨_, hmem_r⟩, ⟨_, hnmem_r⟩⟩

end PaperLib.Nat.Partition
