module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Data.Finset.NatDivisors
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Zumkeller Numbers and Divisor Subset-Sum Interval Theory

Foundational theory of Zumkeller numbers (Peng–Bhaskara Rao 2013), subset-sum interval
covering lemmas on `Finset ℕ`, consecutive prime products, and the Somu–Kukla–Tran index
function.

## Main declarations

- `Nat.IsZumkeller`, `Nat.isZumkeller_def`, `Nat.isZumkeller_iff`,
  `Nat.isZumkeller_iff_exists_disjoint_union`, `Nat.isZumkeller_iff_sigma_one`:
  definition, characterizations, decidability, basic obstructions, and concrete witnesses
  (`6`, `12`, `20`, `945`).
- `Nat.exists_subset_powers_two_sum_eq`, `Nat.isZumkeller_two_pow_mul_prime`:
  binary subset representation and Peng–Bhaskara Rao's criterion for `2 ^ k * p`.
- `Nat.IsZumkeller.mul_of_coprime`: coprime multiplicative closure of Zumkeller numbers.
- `Nat.SubsetSum`, `Nat.subsetSum_insert_Icc`, `Nat.subsetSum_union_Icc_of_le_sum`,
  `Nat.subsetSum_mul_union_Icc`, `Nat.exists_subsetSum_modEq_of_coprime`,
  `Nat.subsetSum_Icc_of_ap_and_residues`: subset-sum interval covering and complete residue
  system lemmas.
- `Nat.consecPrimeProd`, `Nat.exists_consecPrimeProd_abundant`, `Nat.zumkellerEndIndex`,
  `Nat.not_isZumkeller_mul_prime_of_small_excess`: consecutive prime products, existence
  of the minimal abundant cutoff index, and the small-excess non-Zumkeller obstruction.
-/

@[expose] public section

namespace Nat

open Finset
open scoped ArithmeticFunction.sigma

/-! ### Definition and Basic Properties of Zumkeller Numbers -/

section ZumkellerBasic

/-- A natural number `n` is a *Zumkeller number* if `0 < n` and its positive divisors can be
partitioned into two disjoint subsets of equal sum. -/
def IsZumkeller (n : ℕ) : Prop :=
  0 < n ∧ ∃ S : Finset ℕ, S ⊆ n.divisors ∧
    2 * (∑ d ∈ S, d) = ∑ d ∈ n.divisors, d

theorem isZumkeller_def (n : ℕ) :
    IsZumkeller n = (0 < n ∧ ∃ S : Finset ℕ, S ⊆ n.divisors ∧
      2 * (∑ d ∈ S, d) = ∑ d ∈ n.divisors, d) := rfl

@[simp, grind =]
theorem isZumkeller_iff {n : ℕ} :
    IsZumkeller n ↔ 0 < n ∧ ∃ S : Finset ℕ, S ⊆ n.divisors ∧
      2 * (∑ d ∈ S, d) = ∑ d ∈ n.divisors, d := Iff.rfl

/-- A natural number `n` is Zumkeller if and only if `0 < n` and `n.divisors` admits a partition
into two disjoint finsets of equal sum. -/
theorem isZumkeller_iff_exists_disjoint_union {n : ℕ} :
    n.IsZumkeller ↔ 0 < n ∧ ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = n.divisors ∧
      ∑ d ∈ A, d = ∑ d ∈ B, d := by
  constructor
  · rintro ⟨hpos, S, hS, hsum⟩
    refine ⟨hpos, S, n.divisors \ S, disjoint_sdiff, union_sdiff_of_subset hS, ?_⟩
    have hadd := sum_sdiff hS (f := id)
    dsimp only [id] at hadd
    omega
  · rintro ⟨hpos, A, B, hdisj, hunion, hsum⟩
    refine ⟨hpos, A, hunion ▸ subset_union_left, ?_⟩
    rw [← hunion, sum_union hdisj, hsum, two_mul]

/-- A natural number `n` is Zumkeller if and only if `0 < n` and some subset of `n.divisors`
has sum equal to half of `σ 1 n`. -/
theorem isZumkeller_iff_sigma_one {n : ℕ} :
    n.IsZumkeller ↔
      0 < n ∧ ∃ S : Finset ℕ, S ⊆ n.divisors ∧ 2 * (∑ d ∈ S, d) = σ 1 n := by
  rw [isZumkeller_iff, ArithmeticFunction.sigma_one_apply]

/-- Computable decidability of `Nat.IsZumkeller` via the powerset of `n.divisors`. -/
instance instDecidablePredIsZumkeller : DecidablePred IsZumkeller := fun n ↦
  decidable_of_iff
    (0 < n ∧ ∃ S ∈ n.divisors.powerset, 2 * (∑ d ∈ S, d) = ∑ d ∈ n.divisors, d)
    (by simp [isZumkeller_iff, mem_powerset])

/-- Every Zumkeller number is positive. -/
theorem IsZumkeller.pos {n : ℕ} (h : n.IsZumkeller) : 0 < n := h.1

/-- The divisor sum `σ 1 n` of a Zumkeller number is even. -/
theorem IsZumkeller.even_sigma_one {n : ℕ} (h : n.IsZumkeller) : Even (σ 1 n) := by
  rcases isZumkeller_iff_sigma_one.mp h with ⟨_, S, _, hsum⟩
  exact ⟨∑ d ∈ S, d, by omega⟩

/-- Every Zumkeller number is abundant or perfect: `2 * n ≤ σ 1 n`. -/
theorem IsZumkeller.two_mul_le_sigma_one {n : ℕ} (h : n.IsZumkeller) : 2 * n ≤ σ 1 n := by
  rcases isZumkeller_iff_exists_disjoint_union.mp h with ⟨hpos, A, B, hdisj, hunion, hsum⟩
  have hn : n ∈ A ∪ B := hunion ▸ mem_divisors_self n hpos.ne'
  have hσ : σ 1 n = ∑ d ∈ A, d + ∑ d ∈ B, d := by
    rw [ArithmeticFunction.sigma_one_apply, ← hunion, sum_union hdisj]
  rcases mem_union.mp hn with hA | hB
  · have hle : n ≤ ∑ d ∈ A, d := single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hA
    omega
  · have hle : n ≤ ∑ d ∈ B, d := single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hB
    omega

/-- `0` is not a Zumkeller number. -/
theorem not_isZumkeller_zero : ¬ IsZumkeller 0 := fun h ↦ by
  have := h.pos; omega

/-- `1` is not a Zumkeller number. -/
theorem not_isZumkeller_one : ¬ IsZumkeller 1 := fun h ↦ by
  have hle := h.two_mul_le_sigma_one
  simp at hle

/-- No deficient number (`σ 1 n < 2 * n`) is a Zumkeller number. -/
theorem not_isZumkeller_of_deficient {n : ℕ} (h : σ 1 n < 2 * n) : ¬ n.IsZumkeller :=
  fun hz ↦ absurd hz.two_mul_le_sigma_one (not_le_of_gt h)

/-- No prime number is a Zumkeller number. -/
theorem not_isZumkeller_of_prime {p : ℕ} (hp : p.Prime) : ¬ p.IsZumkeller := by
  refine not_isZumkeller_of_deficient ?_
  rw [ArithmeticFunction.sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm]
  have := hp.two_le
  omega

/-- `6` is a Zumkeller number. -/
theorem isZumkeller_six : IsZumkeller 6 := by decide

/-- `12` is a Zumkeller number. -/
theorem isZumkeller_twelve : IsZumkeller 12 := by decide

/-- `20` is a Zumkeller number. -/
theorem isZumkeller_twenty : IsZumkeller 20 := by decide

/-- `945` is a Zumkeller number (the smallest odd Zumkeller number), witnessed by the
divisor subset `{945, 15}`. -/
theorem isZumkeller_nine_hundred_forty_five : IsZumkeller 945 := by
  rw [isZumkeller_iff_sigma_one]
  refine ⟨by norm_num, {945, 15}, ?_, ?_⟩
  · intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact mem_divisors.mpr ⟨dvd_refl 945, by norm_num⟩
    · exact mem_divisors.mpr ⟨⟨63, by norm_num⟩, by norm_num⟩
  · have hσ3 : σ 1 (3 ^ 3) = 40 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]; decide
    have hσ5 : σ 1 5 = 6 := by
      rw [ArithmeticFunction.sigma_one_apply, (by decide : Nat.Prime 5).divisors,
        sum_pair (by norm_num)]
    have hσ7 : σ 1 7 = 8 := by
      rw [ArithmeticFunction.sigma_one_apply, (by decide : Nat.Prime 7).divisors,
        sum_pair (by norm_num)]
    have hσ945 : σ 1 945 = 1920 := by
      rw [show (945 : ℕ) = 3 ^ 3 * (5 * 7) by norm_num,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
        hσ3, hσ5, hσ7]
      norm_num
    rw [hσ945, sum_pair (by norm_num)]
    norm_num

end ZumkellerBasic

/-! ### Peng–Bhaskara Rao Criteria -/

section PengRao

/-- Every natural number `m < 2 ^ k` can be written as the sum of a subset of
`{1, 2, 4, ..., 2 ^ (k - 1)}`. -/
theorem exists_subset_powers_two_sum_eq :
    ∀ {k m : ℕ}, m < 2 ^ k → ∃ T ⊆ (range k).image (2 ^ ·), ∑ x ∈ T, x = m
  | 0, m, hm => ⟨∅, empty_subset _, by simp [show m = 0 by simpa using hm]⟩
  | k + 1, m, hm => by
    by_cases hle : m < 2 ^ k
    · rcases exists_subset_powers_two_sum_eq hle with ⟨T, hT, hsum⟩
      exact ⟨T, hT.trans (image_subset_image (range_mono (Nat.le_succ k))), hsum⟩
    · rcases exists_subset_powers_two_sum_eq (show m - 2 ^ k < 2 ^ k by rw [pow_succ] at hm; omega)
        with ⟨T, hT, hsum⟩
      have hnotmem : 2 ^ k ∉ T := fun hmem ↦ by
        rcases mem_image.mp (hT hmem) with ⟨i, hi, heq⟩
        have hlt : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (mem_range.mp hi)
        omega
      refine ⟨insert (2 ^ k) T, insert_subset_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · exact mem_image.mpr ⟨k, mem_range.mpr (Nat.lt_succ_self k), rfl⟩
      · exact hT.trans (image_subset_image (range_mono (Nat.le_succ k)))
      · rw [sum_insert hnotmem, hsum]; omega

/-- If `p` is an odd prime, `1 ≤ k`, and `p ≤ 2 ^ (k + 1) - 1`, then `2 ^ k * p` is a
Zumkeller number. -/
theorem isZumkeller_two_pow_mul_prime {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (hle : p ≤ 2 ^ (k + 1) - 1) : (2 ^ k * p).IsZumkeller := by
  rcases hp.odd_of_ne_two hp2 with ⟨r, rfl⟩
  have hpos : 0 < 2 ^ k * (2 * r + 1) := by positivity
  have h2k_ge : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hq_le : r + 1 ≤ 2 ^ k := by rw [pow_succ] at hle; omega
  rcases exists_subset_powers_two_sum_eq (show 2 ^ k - (r + 1) < 2 ^ k by omega)
    with ⟨T, hT, hTsum⟩
  have hT_sub : T ⊆ (2 ^ k * (2 * r + 1)).divisors := fun d hd ↦ by
    rcases mem_image.mp (hT hd) with ⟨i, hi, rfl⟩
    exact mem_divisors.mpr
      ⟨(Nat.pow_dvd_pow 2 (mem_range.mp hi).le).trans (dvd_mul_right _ _), hpos.ne'⟩
  have hnotmem : 2 ^ k * (2 * r + 1) ∉ T := fun hmem ↦ by
    rcases mem_image.mp (hT hmem) with ⟨i, hi, heq⟩
    have hlt : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (mem_range.mp hi)
    have hge : 2 ^ k ≤ 2 ^ k * (2 * r + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [isZumkeller_iff_sigma_one]
  refine ⟨hpos, insert (2 ^ k * (2 * r + 1)) T,
    insert_subset_iff.mpr ⟨mem_divisors_self _ hpos.ne', hT_sub⟩, ?_⟩
  have hcop : Nat.Coprime (2 ^ k) (2 * r + 1) :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd (by norm_num) hdvd; have := hp.two_le; omega).symm.pow_left k
  have hσ2 : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow prime_two]
    have h := geom_sum_mul_add (1 : ℕ) (k + 1)
    norm_num at h; omega
  have hσp : σ 1 (2 * r + 1) = 2 * r + 2 := by
    rw [ArithmeticFunction.sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm]; omega
  rw [sum_insert hnotmem, hTsum,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hσ2, hσp]
  have h2k_succ : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
  zify [hq_le, h2k_succ]
  rw [pow_succ]; ring

/-- If `n` is a Zumkeller number and `w` is a positive integer coprime to `n`, then `n * w`
is also a Zumkeller number. -/
theorem IsZumkeller.mul_of_coprime {n w : ℕ} (hn : n.IsZumkeller) (hw : 0 < w)
    (hcop : n.Coprime w) : (n * w).IsZumkeller := by
  rcases isZumkeller_iff.mp hn with ⟨hnpos, S, hS, hsum⟩
  let f : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
  have hinj : Set.InjOn f ((S ×ˢ w.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    rw [mem_coe, mem_product] at hp hq
    exact hcop.mul_injOn_divisors (mem_product.mpr ⟨hS hp.1, hp.2⟩)
      (mem_product.mpr ⟨hS hq.1, hq.2⟩) heq
  refine ⟨Nat.mul_pos hnpos hw, (S ×ˢ w.divisors).image f, ?_, ?_⟩
  · intro d hd
    rcases mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
    rw [mem_product] at hab
    exact mem_divisors.mpr ⟨Nat.mul_dvd_mul (dvd_of_mem_divisors (hS hab.1))
      (dvd_of_mem_divisors hab.2), (Nat.mul_pos hnpos hw).ne'⟩
  · rw [sum_image hinj, sum_product]
    dsimp only [f]
    have hinner : ∀ x ∈ S, ∑ y ∈ w.divisors, x * y = x * ∑ y ∈ w.divisors, y :=
      fun x _ ↦ (mul_sum w.divisors id x).symm
    rw [sum_congr rfl hinner, ← sum_mul, ← mul_assoc, hsum, ← hcop.sum_divisors_mul]

end PengRao

/-! ### Subset-Sum Interval Covering and Complete Residue Systems -/

section SubsetSumHelpers

/-- `Nat.SubsetSum A m` asserts that `m` is the sum of some subset of the finset `A`. -/
def SubsetSum (A : Finset ℕ) (m : ℕ) : Prop :=
  ∃ S ⊆ A, ∑ x ∈ S, x = m

theorem subsetSum_def (A : Finset ℕ) (m : ℕ) :
    SubsetSum A m = ∃ S ⊆ A, ∑ x ∈ S, x = m := rfl

@[grind =]
theorem subsetSum_iff {A : Finset ℕ} {m : ℕ} :
    SubsetSum A m ↔ ∃ S ⊆ A, ∑ x ∈ S, x = m := Iff.rfl

/-- `0` is always a subset sum of any finset `A`. -/
@[simp]
theorem subsetSum_zero (A : Finset ℕ) : SubsetSum A 0 :=
  ⟨∅, empty_subset A, sum_empty⟩

/-- Subset-sum representability is monotone in the ambient finset. -/
theorem subsetSum_mono {A B : Finset ℕ} (hAB : A ⊆ B) {m : ℕ} (hm : SubsetSum A m) :
    SubsetSum B m := by
  rcases hm with ⟨S, hS, rfl⟩
  exact ⟨S, hS.trans hAB, rfl⟩

/-- Subset sums of disjoint finsets add under finset union. -/
theorem subsetSum_add_of_disjoint {A B : Finset ℕ} (hdisj : Disjoint A B) {a b : ℕ}
    (ha : SubsetSum A a) (hb : SubsetSum B b) : SubsetSum (A ∪ B) (a + b) := by
  rcases ha with ⟨S, hS, rfl⟩
  rcases hb with ⟨T, hT, rfl⟩
  exact ⟨S ∪ T, union_subset_union hS hT, sum_union (hdisj.mono hS hT)⟩

/-- Extending an interval `[L, U]` covered by subset sums of `A` by inserting an element
`a ∉ A` with `a ≤ U - L + 1` covers `[L, U + a]`. -/
theorem subsetSum_insert_Icc {A : Finset ℕ} {L U a : ℕ}
    (hcov : ∀ m ∈ Icc L U, SubsetSum A m) (ha : a ∉ A) (hLU : L ≤ U)
    (hle : a ≤ U - L + 1) : ∀ m ∈ Icc L (U + a), SubsetSum (insert a A) m := by
  intro m hm
  rw [mem_Icc] at hm
  by_cases hmU : m ≤ U
  · exact subsetSum_mono (subset_insert a A) (hcov m (mem_Icc.mpr ⟨hm.1, hmU⟩))
  · rcases hcov (m - a) (mem_Icc.mpr ⟨by omega, by omega⟩) with ⟨S, hS, hSsum⟩
    refine ⟨insert a S, insert_subset_insert a hS, ?_⟩
    rw [sum_insert (fun h ↦ ha (hS h)), hSsum]; omega

/-- Iterative interval extension: if `A` covers `[L, U]` and every element `b ∈ B`
(disjoint from `A`) satisfies `b ≤ (U - L) + ∑_{e ∈ B, e < b} e + 1`, then `A ∪ B` covers
`[L, U + ∑_{e ∈ B} e]`. -/
theorem subsetSum_union_Icc_of_le_sum {A B : Finset ℕ} {L U : ℕ}
    (hcov : ∀ m ∈ Icc L U, SubsetSum A m) (hLU : L ≤ U) (hdisj : Disjoint A B)
    (hstep : ∀ b ∈ B, b ≤ (U - L) + (∑ e ∈ B.filter (· < b), e) + 1) :
    ∀ m ∈ Icc L (U + ∑ e ∈ B, e), SubsetSum (A ∪ B) m := by
  induction hn : B.card using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simpa using hcov
    · let b := B.max' hne
      have hbB : b ∈ B := max'_mem B hne
      let B' := B.erase b
      have hfilt : B.filter (· < b) = B' := by
        ext x; simp only [mem_filter, B', mem_erase]
        exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨ne_of_lt hlt, hx⟩,
          fun ⟨hne', hx⟩ ↦ ⟨hx, lt_of_le_of_ne (le_max' B x hx) hne'⟩⟩
      have hstep' : ∀ x ∈ B', x ≤ (U - L) + (∑ e ∈ B'.filter (· < x), e) + 1 := by
        intro x hx
        have hxB : x ∈ B := mem_of_mem_erase hx
        have hsub : B.filter (· < x) = B'.filter (· < x) := by
          ext e; simp only [mem_filter, B', mem_erase]
          exact ⟨fun ⟨heB, hex⟩ ↦ ⟨⟨by have := le_max' B x hxB; omega, heB⟩, hex⟩,
            fun ⟨⟨_, heB⟩, hex⟩ ↦ ⟨heB, hex⟩⟩
        rw [← hsub]; exact hstep x hxB
      have hcov' : ∀ m ∈ Icc L (U + ∑ e ∈ B', e), SubsetSum (A ∪ B') m :=
        ih B'.card (hn ▸ card_erase_lt_of_mem hbB)
          (disjoint_of_subset_right (erase_subset b B) hdisj) hstep' rfl
      have hb_notmem : b ∉ A ∪ B' := by
        rw [mem_union]; rintro (hbA | hb')
        · exact disjoint_left.mp hdisj hbA hbB
        · exact (mem_erase.mp hb').1 rfl
      have hb_le : b ≤ (U + ∑ e ∈ B', e) - L + 1 := by
        have h := hstep b hbB; rw [hfilt] at h; omega
      have hcov_ins := subsetSum_insert_Icc hcov' hb_notmem (by omega) hb_le
      have hsumB : ∑ e ∈ B, e = b + ∑ e ∈ B', e := by
        simpa [B'] using (add_sum_erase B id hbB).symm
      rw [show insert b (A ∪ B') = A ∪ B by rw [← union_insert, insert_erase hbB]] at hcov_ins
      exact fun m hm ↦ hcov_ins m (by rw [mem_Icc] at hm ⊢; omega)

/-- Multiplicative scaling of interval coverage: if `A` covers `[L, U]`, `1 ≤ q ≤ U - L + 1`,
and `A` is disjoint from `A.image (q * ·)`, then `A ∪ A.image (q * ·)` covers
`[(q + 1) * L, (q + 1) * U]`. -/
theorem subsetSum_mul_union_Icc {A : Finset ℕ} {L U q : ℕ}
    (hcov : ∀ m ∈ Icc L U, SubsetSum A m) (hLU : L ≤ U) (hq1 : 1 ≤ q) (hq : q ≤ U - L + 1)
    (hdisj : Disjoint A (A.image (q * ·))) :
    ∀ m ∈ Icc ((q + 1) * L) ((q + 1) * U), SubsetSum (A ∪ A.image (q * ·)) m := by
  intro m hm
  rw [mem_Icc] at hm
  let t : ℕ := min U (L + (m - (q + 1) * L) / q)
  have htL : L ≤ t := le_min hLU (Nat.le_add_right _ _)
  have htU : t ≤ U := min_le_left _ _
  have hqt_le : q * t + L ≤ m := by
    have h1 := min_le_right U (L + (m - (q + 1) * L) / q)
    have h2 : q * ((m - (q + 1) * L) / q) ≤ m - (q + 1) * L := Nat.mul_div_le _ _
    have h3 : q * t ≤ q * L + q * ((m - (q + 1) * L) / q) := by
      calc q * t ≤ q * (L + (m - (q + 1) * L) / q) := Nat.mul_le_mul_left q h1
        _ = q * L + q * ((m - (q + 1) * L) / q) := by ring
    have h4 : (q + 1) * L = q * L + L := by ring
    omega
  have hm_le : m ≤ q * t + U := by
    by_cases hmin : U ≤ L + (m - (q + 1) * L) / q
    · rw [show t = U from min_eq_left hmin]
      have h4 : (q + 1) * U = q * U + U := by ring
      omega
    · rw [show t = L + (m - (q + 1) * L) / q from min_eq_right (le_of_not_ge hmin)]
      have hdiv : m - (q + 1) * L < q * ((m - (q + 1) * L) / q + 1) := by
        have := Nat.lt_div_mul_add (a := m - (q + 1) * L) (b := q) (by omega); linarith
      have h4 : (q + 1) * L = q * L + L := by ring
      have h5 : q * (L + (m - (q + 1) * L) / q) + q =
          q * L + q * ((m - (q + 1) * L) / q + 1) := by ring
      omega
  rcases hcov (m - q * t) (mem_Icc.mpr ⟨by omega, by omega⟩) with ⟨S₁, hS₁, hsum₁⟩
  rcases hcov t (mem_Icc.mpr ⟨htL, htU⟩) with ⟨S₂, hS₂, hsum₂⟩
  have hS₂_img : SubsetSum (A.image (q * ·)) (q * t) := by
    refine ⟨S₂.image (q * ·), image_subset_image hS₂, ?_⟩
    have hinj : Set.InjOn (q * ·) (S₂ : Set ℕ) :=
      fun _ _ _ _ hxy ↦ Nat.eq_of_mul_eq_mul_left (by omega) hxy
    rw [sum_image hinj, ← mul_sum, hsum₂]
  have hadd := subsetSum_add_of_disjoint hdisj ⟨S₁, hS₁, hsum₁⟩ hS₂_img
  rwa [show m - q * t + q * t = m by omega] at hadd

private theorem card_subsetSum_mod_ge {d : ℕ} (hd : 1 ≤ d) :
    ∀ T : Finset ℕ, (∀ r ∈ T, Nat.Coprime r d) →
      min d (T.card + 1) ≤ (T.powerset.image fun S ↦ (∑ x ∈ S, x) % d).card := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp [hd]
  | @insert a T ha ih =>
    intro hcopT
    set C : Finset ℕ := T.powerset.image fun S ↦ (∑ x ∈ S, x) % d
    set C' : Finset ℕ := (insert a T).powerset.image fun S ↦ (∑ x ∈ S, x) % d
    have hCsub : C ⊆ C' := fun r hr ↦ by
      rcases mem_image.mp hr with ⟨S, hS, rfl⟩
      exact mem_image.mpr ⟨S, mem_powerset.mpr
        ((mem_powerset.mp hS).trans (subset_insert a T)), rfl⟩
    have hih : min d (T.card + 1) ≤ C.card := ih fun r hr ↦ hcopT r (mem_insert_of_mem hr)
    rw [card_insert_of_notMem ha]
    by_cases hfull : d ≤ C.card
    · exact (min_le_left _ _).trans (hfull.trans (card_le_card hCsub))
    · have hC_ne : C.Nonempty := ⟨0, mem_image.mpr ⟨∅, empty_mem_powerset T, by simp⟩⟩
      have hC_sub_range : C ⊆ range d := fun r hr ↦ by
        rcases mem_image.mp hr with ⟨S, _, rfl⟩
        exact mem_range.mpr (Nat.mod_lt _ (by omega))
      have hstep_mem : ∀ r ∈ C, (r + a) % d ∈ C' := fun r hr ↦ by
        rcases mem_image.mp hr with ⟨S, hS, rfl⟩
        have haS : a ∉ S := fun h ↦ ha (mem_powerset.mp hS h)
        refine mem_image.mpr ⟨insert a S,
          mem_powerset.mpr (insert_subset_insert a (mem_powerset.mp hS)), ?_⟩
        rw [sum_insert haS, add_comm, Nat.mod_add_mod]
      have hnot_closed : ∃ r ∈ C, (r + a) % d ∉ C := by
        by_contra hall
        push Not at hall
        rcases hC_ne with ⟨r₀, hr₀⟩
        have hiter : ∀ k : ℕ, (r₀ + k * a) % d ∈ C := fun k ↦ by
          induction k with
          | zero =>
            simpa [Nat.mod_eq_of_lt (mem_range.mp (hC_sub_range hr₀))] using hr₀
          | succ k ihk =>
            have h1 := hall _ ihk
            rwa [Nat.mod_add_mod, show r₀ + k * a + a = r₀ + (k + 1) * a by ring] at h1
        have hcop_a : Nat.Coprime a d := hcopT a (mem_insert_self a T)
        have hinj : Set.InjOn (fun k : ℕ ↦ (r₀ + k * a) % d) (range d : Set ℕ) := by
          intro i hi j hj hij
          rw [mem_coe, mem_range] at hi hj
          wlog hle : i ≤ j generalizing i j
          · exact (this hj hi hij.symm (le_of_not_ge hle)).symm
          have hdvd : d ∣ (j - i) * a := by
            have hmod : (r₀ + i * a) ≡ (r₀ + j * a) [MOD d] := hij
            have hsub_eq : (r₀ + i * a) + (j - i) * a = r₀ + j * a := by
              have : i * a + (j - i) * a = j * a := by
                rw [← add_mul, Nat.add_sub_of_le hle]
              omega
            have hmod' : (r₀ + i * a) + 0 ≡ (r₀ + i * a) + (j - i) * a [MOD d] := by
              simpa [hsub_eq] using hmod
            exact Nat.dvd_of_mod_eq_zero ((Nat.ModEq.add_left_cancel' _ hmod').symm)
          have hzero : j - i = 0 :=
            Nat.eq_zero_of_dvd_of_lt (hcop_a.symm.dvd_of_dvd_mul_right hdvd) (by omega)
          omega
        have hsub : (range d).image (fun k ↦ (r₀ + k * a) % d) ⊆ C := fun x hx ↦ by
          rcases mem_image.mp hx with ⟨k, _, rfl⟩; exact hiter k
        have hcard_ge : d ≤ C.card := by
          calc d = (range d).card := (card_range d).symm
            _ = ((range d).image (fun k ↦ (r₀ + k * a) % d)).card :=
              (Finset.card_image_of_injOn hinj).symm
            _ ≤ C.card := card_le_card hsub
        omega
      rcases hnot_closed with ⟨r, hrC, hrnot⟩
      have hlt_card : C.card < C'.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hCsub, fun heq ↦ hrnot (heq ▸ hstep_mem r hrC)⟩)
      exact (min_le_right _ _).trans (by omega)

/-- For `1 ≤ d` and a finset `R` of at least `d - 1` natural numbers coprime to `d`,
the subset sums of `R` hit every residue class modulo `d`. -/
theorem exists_subsetSum_modEq_of_coprime {d : ℕ} (hd : 1 ≤ d) {R : Finset ℕ}
    (hcard : d - 1 ≤ R.card) (hcop : ∀ r ∈ R, Nat.Coprime r d) (c : ℕ) :
    ∃ S ⊆ R, (∑ x ∈ S, x) ≡ c [MOD d] := by
  let C : Finset ℕ := R.powerset.image fun S ↦ (∑ x ∈ S, x) % d
  have hC_sub : C ⊆ range d := fun r hr ↦ by
    rcases mem_image.mp hr with ⟨S, _, rfl⟩
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have hC_ge : d ≤ C.card := by
    have h1 := card_subsetSum_mod_ge hd R hcop
    rwa [min_eq_left (show d ≤ R.card + 1 by omega)] at h1
  have hC_eq : C = range d :=
    eq_of_subset_of_card_le hC_sub (by simpa [card_range] using hC_ge)
  have hmem : c % d ∈ C := by rw [hC_eq, mem_range]; exact Nat.mod_lt c (by omega)
  rcases mem_image.mp hmem with ⟨S, hS, hSmod⟩
  exact ⟨S, mem_powerset.mp hS, hSmod⟩

/-- Combining an arithmetic progression of subset sums in `A` with a complete residue system of
subset sums in a disjoint finset `B` covers the full integer interval
`[S₀ + ∑_{x ∈ B} x, S₀ + K * d]`. -/
theorem subsetSum_Icc_of_ap_and_residues {A B : Finset ℕ} (hdisj : Disjoint A B)
    {d S₀ K : ℕ} (hd : 1 ≤ d)
    (hAP : ∀ t ≤ K, SubsetSum A (S₀ + t * d))
    (hRes : ∀ c < d, ∃ S ⊆ B, (∑ x ∈ S, x) ≡ c [MOD d]) :
    ∀ m ∈ Icc (S₀ + ∑ x ∈ B, x) (S₀ + K * d), SubsetSum (A ∪ B) m := by
  intro m hm
  rw [mem_Icc] at hm
  rcases hRes ((m - S₀) % d) (Nat.mod_lt _ (by omega)) with ⟨T, hT, hTmod⟩
  have hTle : ∑ x ∈ T, x ≤ ∑ x ∈ B, x := sum_le_sum_of_subset hT
  have hdvd : d ∣ (m - S₀ - ∑ x ∈ T, x) := by
    have hmod : (∑ x ∈ T, x) ≡ (m - S₀) [MOD d] := by
      simpa [Nat.ModEq, Nat.mod_mod] using hTmod
    have hadd : (∑ x ∈ T, x) + (m - S₀ - ∑ x ∈ T, x) = m - S₀ := by omega
    have hmod' :
        (∑ x ∈ T, x) + 0 ≡ (∑ x ∈ T, x) + (m - S₀ - ∑ x ∈ T, x) [MOD d] := by
      simpa [hadd] using hmod
    exact Nat.dvd_of_mod_eq_zero ((Nat.ModEq.add_left_cancel' _ hmod').symm)
  rcases hdvd with ⟨t, ht⟩
  have htK : t ≤ K := by
    have h1 : t * d ≤ K * d := by rw [mul_comm]; omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hsum : (S₀ + t * d) + (∑ x ∈ T, x) = m := by
    have : t * d = d * t := mul_comm t d; omega
  rw [← hsum]
  exact subsetSum_add_of_disjoint hdisj (hAP t htK) ⟨T, hT, rfl⟩

end SubsetSumHelpers

/-! ### Consecutive Prime Products and the Somu–Kukla–Tran Index -/

section ConsecPrimeProd

/-- The product of consecutive primes `p_k * p_{k+1} * ... * p_m` (0-indexed via
`Nat.nth Nat.Prime`, so `p_0 = 2`, `p_1 = 3`, etc.). -/
noncomputable def consecPrimeProd (k m : ℕ) : ℕ :=
  ∏ j ∈ Icc k m, Nat.nth Nat.Prime j

theorem consecPrimeProd_def (k m : ℕ) :
    consecPrimeProd k m = ∏ j ∈ Icc k m, Nat.nth Nat.Prime j := rfl

private theorem strictMono_nth_prime : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Every consecutive prime product is positive. -/
theorem consecPrimeProd_pos (k m : ℕ) : 0 < consecPrimeProd k m := by
  rw [consecPrimeProd_def]
  exact prod_pos fun j _ ↦ (Nat.prime_nth_prime j).pos

/-- For `1 ≤ k`, the consecutive prime product `consecPrimeProd k m` is odd. -/
theorem consecPrimeProd_odd {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : Odd (consecPrimeProd k m) := by
  rw [consecPrimeProd_def]
  have hodd : ∀ j ∈ Icc k m, Odd (Nat.nth Nat.Prime j) := fun j hj ↦ by
    have hj1 : 1 ≤ j := hk.trans (mem_Icc.mp hj).1
    have hgt : 2 < Nat.nth Nat.Prime j := by
      rw [← nth_prime_zero_eq_two]; exact strictMono_nth_prime (by omega)
    exact (Nat.prime_nth_prime j).odd_of_ne_two (by omega)
  exact Finset.prod_induction (f := Nat.nth Nat.Prime) (p := Odd)
    (fun _ _ ha hb ↦ ha.mul hb) odd_one hodd

/-- Every consecutive prime product is squarefree. -/
theorem squarefree_consecPrimeProd (k m : ℕ) : Squarefree (consecPrimeProd k m) := by
  rw [consecPrimeProd_def]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij ↦ ?_)
    (fun j _ ↦ (Nat.prime_nth_prime j).squarefree)
  have hcop : Nat.Coprime (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime j) :=
    (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)).mpr
      (strictMono_nth_prime.injective.ne hij)
  exact fun d hdi hdj ↦ isUnit_iff_eq_one.mpr (Nat.eq_one_of_dvd_coprimes hcop hdi hdj)

private theorem coprime_prod_Icc_nth_prime_succ (k m : ℕ) :
    Nat.Coprime (∏ j ∈ Icc k m, Nat.nth Nat.Prime j) (Nat.nth Nat.Prime (m + 1)) := by
  refine Nat.Coprime.prod_left fun j hj ↦ ?_
  have hne : Nat.nth Nat.Prime j ≠ Nat.nth Nat.Prime (m + 1) :=
    strictMono_nth_prime.injective.ne (by have := (mem_Icc.mp hj).2; omega)
  exact (Nat.coprime_primes (Nat.prime_nth_prime j) (Nat.prime_nth_prime (m + 1))).mpr hne

/-- The divisor sum of a consecutive prime product equals the product of `(p_j + 1)`. -/
theorem sigma_one_consecPrimeProd (k m : ℕ) :
    σ 1 (consecPrimeProd k m) = ∏ j ∈ Icc k m, (Nat.nth Nat.Prime j + 1) := by
  rw [consecPrimeProd_def]
  induction m with
  | zero =>
    by_cases hk : k = 0
    · subst hk
      simp only [Icc_self, prod_singleton, nth_prime_zero_eq_two]
      rw [ArithmeticFunction.sigma_one_apply, prime_two.divisors, sum_pair (by norm_num)]
    · simp [Icc_eq_empty (by omega : ¬ k ≤ 0)]
  | succ m ih =>
    by_cases hkm : k ≤ m + 1
    · rw [Finset.prod_Icc_succ_top hkm, Finset.prod_Icc_succ_top hkm,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          (coprime_prod_Icc_nth_prime_succ k m), ih]
      congr 1
      have hp := Nat.prime_nth_prime (m + 1)
      rw [ArithmeticFunction.sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm, add_comm]
    · simp [Icc_eq_empty hkm]

/-- Euler's totient of a consecutive prime product equals the product of `(p_j - 1)`. -/
theorem totient_consecPrimeProd (k m : ℕ) :
    (consecPrimeProd k m).totient = ∏ j ∈ Icc k m, (Nat.nth Nat.Prime j - 1) := by
  rw [consecPrimeProd_def]
  induction m with
  | zero =>
    by_cases hk : k = 0
    · subst hk; simp [nth_prime_zero_eq_two]
    · simp [Icc_eq_empty (by omega : ¬ k ≤ 0)]
  | succ m ih =>
    by_cases hkm : k ≤ m + 1
    · rw [Finset.prod_Icc_succ_top hkm, Finset.prod_Icc_succ_top hkm,
        Nat.totient_mul (coprime_prod_Icc_nth_prime_succ k m),
        Nat.totient_prime (Nat.prime_nth_prime (m + 1)), ih]
    · simp [Icc_eq_empty hkm]

private theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hfs
    have hih := ih hfs
    nlinarith

/-- For every starting index `k`, there exists `m ≥ k` such that `consecPrimeProd k m` has
abundancy at least `2`, i.e., `2 * consecPrimeProd k m ≤ σ 1 (consecPrimeProd k m)`. -/
theorem exists_consecPrimeProd_abundant (k : ℕ) :
    ∃ m ≥ k, 2 * consecPrimeProd k m ≤ σ 1 (consecPrimeProd k m) := by
  let T : Finset ℕ := (range k).image (Nat.nth Nat.Prime)
  rcases (Filter.tendsto_atTop.mp (Nat.tendsto_sum_primesLE_filter_notMem_inv_atTop T) 1).exists
    with ⟨N, hN⟩
  let S : Finset ℕ := (primesLE N).filter (· ∉ T)
  let m : ℕ := max k (Nat.count Nat.Prime N + 1)
  refine ⟨m, le_max_left _ _, ?_⟩
  have hsub : S ⊆ (Icc k m).image (Nat.nth Nat.Prime) := fun p hp ↦ by
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    have hp_le : p ≤ N := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
    have hp_notT : p ∉ T := (mem_filter.mp hp).2
    let j := Nat.count Nat.Prime p
    have hj_eq : Nat.nth Nat.Prime j = p := Nat.nth_count hp_prime
    have hkj : k ≤ j := by
      by_contra hlt
      exact hp_notT (mem_image.mpr ⟨j, mem_range.mpr (by omega), hj_eq⟩)
    have hjm : j ≤ m :=
      le_trans (Nat.count_monotone Nat.Prime hp_le) (le_trans (Nat.le_succ _) (le_max_right _ _))
    exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hkj, hjm⟩, hj_eq⟩
  have hsum_le : (1 : ℝ) ≤ ∑ j ∈ Icc k m, ((Nat.nth Nat.Prime j : ℝ))⁻¹ := by
    calc (1 : ℝ) ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := hN
      _ ≤ ∑ p ∈ (Icc k m).image (Nat.nth Nat.Prime), (p : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ j ∈ Icc k m, ((Nat.nth Nat.Prime j : ℝ))⁻¹ :=
        sum_image fun _ _ _ _ h ↦ strictMono_nth_prime.injective h
  have hprod_ge : (2 : ℝ) ≤ ∏ j ∈ Icc k m, (1 + ((Nat.nth Nat.Prime j : ℝ))⁻¹) := by
    have h1 := one_add_sum_le_prod_one_add (Icc k m)
      (f := fun j ↦ ((Nat.nth Nat.Prime j : ℝ))⁻¹) (fun _ _ ↦ by positivity)
    linarith
  have hposR : (0 : ℝ) < (consecPrimeProd k m : ℝ) := by exact_mod_cast consecPrimeProd_pos k m
  have hmul : (2 : ℝ) * (consecPrimeProd k m : ℝ) ≤ (σ 1 (consecPrimeProd k m) : ℝ) := by
    have hratio : (σ 1 (consecPrimeProd k m) : ℝ) =
        (consecPrimeProd k m : ℝ) *
          ∏ j ∈ Icc k m, (1 + ((Nat.nth Nat.Prime j : ℝ))⁻¹) := by
      rw [sigma_one_consecPrimeProd, consecPrimeProd_def]
      push_cast
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      have hp_pos : (Nat.nth Nat.Prime j : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.prime_nth_prime j).ne_zero
      field_simp [hp_pos]
    rw [hratio]; nlinarith
  exact_mod_cast hmul

/-- The smallest index `m ≥ k` such that
`2 * consecPrimeProd k m ≤ σ 1 (consecPrimeProd k m)`. -/
noncomputable def zumkellerEndIndex (k : ℕ) : ℕ :=
  Nat.find (exists_consecPrimeProd_abundant k)

theorem zumkellerEndIndex_def (k : ℕ) :
    zumkellerEndIndex k = Nat.find (exists_consecPrimeProd_abundant k) := rfl

/-- The cutoff index `zumkellerEndIndex k` is at least `k`. -/
theorem le_zumkellerEndIndex (k : ℕ) : k ≤ zumkellerEndIndex k :=
  (Nat.find_spec (exists_consecPrimeProd_abundant k)).1

/-- At `m = zumkellerEndIndex k`, the consecutive prime product has `2 * B ≤ σ 1 B`. -/
theorem two_mul_le_sigma_one_consecPrimeProd_zumkellerEndIndex (k : ℕ) :
    2 * consecPrimeProd k (zumkellerEndIndex k) ≤
      σ 1 (consecPrimeProd k (zumkellerEndIndex k)) :=
  (Nat.find_spec (exists_consecPrimeProd_abundant k)).2

/-- For every `m` with `k ≤ m < zumkellerEndIndex k`, the consecutive prime product is
strictly deficient: `σ 1 (consecPrimeProd k m) < 2 * consecPrimeProd k m`. -/
theorem sigma_one_consecPrimeProd_lt_of_lt_zumkellerEndIndex {k m : ℕ}
    (hkm : k ≤ m) (hm : m < zumkellerEndIndex k) :
    σ 1 (consecPrimeProd k m) < 2 * consecPrimeProd k m := by
  have hnot := Nat.find_min (exists_consecPrimeProd_abundant k) hm
  push Not at hnot
  exact hnot hkm

/-! ### Exact Small-Excess Obstruction -/

/-- Small-excess obstruction to being a Zumkeller number: if `B > 0`, `q` is prime, every
prime factor of `B` is at least `P`, `B * q` has even divisor sum `≥ 2 * B * q`, and the
half-excess `E = (σ 1 (B * q) - 2 * B * q) / 2` satisfies `2 ≤ E < P` and `E < q`, then
`B * q` is not a Zumkeller number. -/
theorem not_isZumkeller_mul_prime_of_small_excess {B q P : ℕ}
    (hBpos : 0 < B) (hq : q.Prime)
    (hP : ∀ p ∈ B.primeFactors, P ≤ p)
    (habund : 2 * B * q ≤ σ 1 (B * q)) (heven : Even (σ 1 (B * q)))
    (hE_ge : 2 ≤ (σ 1 (B * q) - 2 * B * q) / 2)
    (hE_lt_P : (σ 1 (B * q) - 2 * B * q) / 2 < P)
    (hE_lt_q : (σ 1 (B * q) - 2 * B * q) / 2 < q) :
    ¬ (B * q).IsZumkeller := by
  set E := (σ 1 (B * q) - 2 * B * q) / 2
  have hmul : 2 * B * q = 2 * (B * q) := mul_assoc 2 B q
  have h2E : 2 * E = σ 1 (B * q) - 2 * B * q := by
    rcases heven with ⟨t, ht⟩; omega
  intro hz
  rcases isZumkeller_iff_exists_disjoint_union.mp hz with ⟨hpos, X, Y, hdisj, hunion, hXY⟩
  have hσ : σ 1 (B * q) = ∑ d ∈ X, d + ∑ d ∈ Y, d := by
    rw [ArithmeticFunction.sigma_one_apply, ← hunion, sum_union hdisj]
  have hBq_mem : B * q ∈ X ∪ Y := hunion ▸ mem_divisors_self (B * q) hpos.ne'
  have hpart : ∃ Z : Finset ℕ,
      Z ⊆ (B * q).divisors ∧ B * q ∈ Z ∧ ∑ d ∈ Z, d = B * q + E := by
    rcases mem_union.mp hBq_mem with hX | hY
    · exact ⟨X, hunion ▸ subset_union_left, hX, by omega⟩
    · exact ⟨Y, hunion ▸ subset_union_right, hY, by omega⟩
  rcases hpart with ⟨Z, hZsub, hBqZ, hZsum⟩
  let Z' := Z.erase (B * q)
  have hZ'sum : ∑ d ∈ Z', d = E := by
    have h : B * q + ∑ d ∈ Z', d = ∑ d ∈ Z, d := by simpa [Z'] using add_sum_erase Z id hBqZ
    omega
  have hdiv_lt : ∀ d ∈ Z', d = 1 := fun d hd ↦ by
    have hd_le : d ≤ E := hZ'sum ▸ single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hd
    have hd_dvd : d ∣ B * q := dvd_of_mem_divisors (hZsub (mem_of_mem_erase hd))
    have hd_pos : 0 < d := pos_of_mem_divisors (hZsub (mem_of_mem_erase hd))
    by_contra hd1
    have hmin_prime : (Nat.minFac d).Prime := Nat.minFac_prime hd1
    have hmin_le : Nat.minFac d ≤ E := (Nat.minFac_le hd_pos).trans hd_le
    rcases hmin_prime.dvd_mul.mp ((Nat.minFac_dvd d).trans hd_dvd) with hB_dvd | hq_dvd
    · have := hP _ (Nat.mem_primeFactors.mpr ⟨hmin_prime, hB_dvd, hBpos.ne'⟩); omega
    · have := (Nat.prime_dvd_prime_iff_eq hmin_prime hq).mp hq_dvd; omega
  have hE_le : E ≤ 1 := by
    calc E = ∑ d ∈ Z', d := hZ'sum.symm
      _ ≤ ∑ d ∈ ({1} : Finset ℕ), d :=
        sum_le_sum_of_subset fun d hd ↦ mem_singleton.mpr (hdiv_lt d hd)
      _ = 1 := sum_singleton _ _
  omega

end ConsecPrimeProd

end Nat
