module

public import Mathlib.Data.Nat.Totient

import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
import PaperLib.NumberTheory.Cyclotomic.Evaluation
import TauCeti.Data.Nat.Totient

/-!
# Euler Totient Preimages and Carmichael's Totient Conjecture

This module develops reusable Layer 3 infrastructure for the positive preimage sets
`Nat.totientPreimage k = {n : ℕ | 0 < n ∧ n.totient = k}` of Euler's totient function, their
canonical finite computable representation `Nat.totientPreimageFinset k`, elementary doubling and
prime-power divisibility tools for totient equations, and the canonical (under standard Lean axioms)
statement of
Carmichael's Totient Conjecture (`Nat.CarmichaelTotientConjecture`).

Following Mathlib's `RiemannHypothesis` pattern (`PaperLib/CONJECTURES.md`),
`Nat.CarmichaelTotientConjecture` is defined purely as a `Prop` asserting that no totient preimage
has cardinality `1`. Every theorem in this file is proved unconditionally in Lean with standard
axioms, including
five-way `List.TFAE` equivalences (`Nat.carmichaelTotientConjecture_tfae`), (Lean with standard
axioms) conditional
consequences, exact small preimage evaluations for `k ∈ {0, 1, 2, 3, 4, 6}`, and non-tautology
sharpness witnesses.

## Main declarations

- `Nat.totientPreimage`, `Nat.totientPreimage_def`, `Nat.mem_totientPreimage`,
  `Nat.mem_totientPreimage_of_pos`, `Nat.totientPreimage_zero`, `Nat.totientPreimage_one`,
  `Nat.totientPreimage_two`, `Nat.prime_pow_mem_totientPreimage_one_iff`,
  `Nat.totientPreimage_eq_empty_of_odd_of_one_lt`, `Nat.le_two_mul_sq_of_mem_totientPreimage`,
  `Nat.le_sq_of_odd_of_mem_totientPreimage`, `Nat.totientPreimage_subset_Icc`,
  `Nat.finite_totientPreimage`:
  positive totient preimage sets, basic membership API, odd-totient vanishing, and quadratic
  finiteness bounds.
- `Nat.totientPreimageFinset`, `Nat.totientPreimageFinset_def`, `Nat.mem_totientPreimageFinset`,
  `Nat.mem_totientPreimageFinset_iff_mem`, `Nat.coe_totientPreimageFinset`,
  `Nat.ncard_totientPreimage`, `Nat.totientPreimageFinset_zero`, `Nat.totientPreimage_three`,
  `Nat.totientPreimage_four`, `Nat.totientPreimage_six`:
  canonical finite filter representation and exact evaluations for small totient values.
- `Nat.two_mul_mem_totientPreimage_iff`, `Nat.totient_dvd_of_mem_totientPreimage`,
  `Nat.prime_sub_one_dvd_of_mem_totientPreimage`,
  `Nat.prime_pow_totient_dvd_of_mem_totientPreimage`,
  `Nat.prime_pow_mul_sub_one_dvd_of_mem_totientPreimage`,
  `Nat.sq_prime_dvd_of_mem_totientPreimage`, `Nat.factorization_of_mem_totientPreimage`,
  `Nat.prime_dvd_iff_of_mem_totientPreimage`, `Nat.sq_dvd_iff_of_mem_totientPreimage`,
  `Nat.exists_ne_totient_eq_of_not_four_dvd`,
  `Nat.exists_ne_mem_totientPreimage_of_not_four_dvd`:
  odd-doubling invariance, prime and prime-power divisibility constraints, exact valuation
  identities, and automatic non-uniqueness whenever `4 ∤ n`.
- `Nat.CarmichaelTotientConjecture`, `Nat.carmichaelTotientConjecture_def`,
  `Nat.carmichaelTotientConjecture_iff`, `Nat.carmichaelTotientConjecture_iff_finset`,
  `Nat.carmichaelTotientConjecture_iff_forall_exists_ne`,
  `Nat.carmichaelTotientConjecture_iff_forall_four_dvd`, `Nat.carmichaelTotientConjecture_tfae`,
  `Nat.two_le_ncard_totientPreimage_of_nonempty`, `Nat.exists_ne_mem_totientPreimage`,
  `Nat.ncard_raw_totient_zero_eq_one`, `Nat.ncard_preimage_id_eq_one`,
  `Nat.ncard_totientPreimage_one`, `Nat.ncard_totientPreimage_two`,
  `Nat.ncard_totientPreimage_three`, `Nat.ncard_totientPreimage_four`,
  `Nat.ncard_totientPreimage_six`:
  Carmichael's Totient Conjecture, equivalences under standard Lean axioms, conditional
  multiplicity bounds, and
  sharpness / non-tautology witnesses.
-/

@[expose] public section

namespace Nat

section TotientPreimage

/-- The positive Euler totient preimage of `k : ℕ`: `{n : ℕ | 0 < n ∧ n.totient = k}`.
Requiring `0 < n` ensures `totientPreimage 0 = ∅` while agreeing with `{n | n.totient = k}` for
all `k ≥ 1`. -/
def totientPreimage (k : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ n.totient = k}

/-- Definitional equality for `Nat.totientPreimage`. -/
theorem totientPreimage_def (k : ℕ) :
    totientPreimage k = {n : ℕ | 0 < n ∧ n.totient = k} :=
  rfl

/-- Membership characterization for `Nat.totientPreimage`. -/
@[simp, grind =]
theorem mem_totientPreimage {k n : ℕ} :
    n ∈ totientPreimage k ↔ 0 < n ∧ n.totient = k :=
  Iff.rfl

/-- Constructor for membership in `Nat.totientPreimage` from positivity and `n.totient = k`. -/
theorem mem_totientPreimage_of_pos {k n : ℕ} (hn : 0 < n) (hφ : n.totient = k) :
    n ∈ totientPreimage k :=
  ⟨hn, hφ⟩

/-- No positive integer has totient `0`, so `totientPreimage 0 = ∅`. -/
@[simp]
theorem totientPreimage_zero : totientPreimage 0 = ∅ := by
  ext n
  simp only [mem_totientPreimage, Set.mem_empty_iff_false, iff_false, not_and]
  intro hn
  exact (Nat.totient_pos.mpr hn).ne'

/-- Exact evaluation `totientPreimage 1 = {1, 2}`. -/
theorem totientPreimage_one : totientPreimage 1 = {1, 2} := by
  ext n
  simp only [mem_totientPreimage, Nat.totient_eq_one_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  omega

/-- Prime powers in `totientPreimage 1` are precisely `p ^ 0` and `2 ^ 1`. -/
theorem prime_pow_mem_totientPreimage_one_iff {p a : ℕ} (hp : p.Prime) :
    p ^ a ∈ totientPreimage 1 ↔ a = 0 ∨ p = 2 ∧ a = 1 := by
  rw [mem_totientPreimage, TauCeti.Nat.totient_prime_pow_eq_one_iff hp,
    and_iff_right (pow_pos hp.pos a)]

/-- Exact evaluation `totientPreimage 2 = {3, 4, 6}`. -/
theorem totientPreimage_two : totientPreimage 2 = {3, 4, 6} := by
  ext n
  simp only [mem_totientPreimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hφ⟩
    have hle : n.totient ≤ 2 := hφ.le
    rcases TauCeti.Nat.totient_le_two_iff.mp hle with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · simp at hφ
    · simp at hφ
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> exact ⟨by omega, by decide⟩

/-- For every odd `k > 1`, the totient preimage `totientPreimage k` is empty. -/
theorem totientPreimage_eq_empty_of_odd_of_one_lt {k : ℕ} (hk_odd : Odd k) (hk_gt : 1 < k) :
    totientPreimage k = ∅ := by
  ext n
  simp only [mem_totientPreimage, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hφ
  obtain rfl | rfl := Nat.odd_totient_iff.mp (hφ ▸ hk_odd) <;> simp_all

/-- Universal quadratic bound for totient preimages: every `n ∈ totientPreimage k` satisfies
`n ≤ 2 * k ^ 2`. -/
theorem le_two_mul_sq_of_mem_totientPreimage {k n : ℕ} (hn : n ∈ totientPreimage k) :
    n ≤ 2 * k ^ 2 :=
  hn.2 ▸ Nat.le_two_mul_totient_sq n

/-- Sharper quadratic bound for odd elements of a totient preimage: if `n ∈ totientPreimage k` and
`Odd n`, then `n ≤ k ^ 2`. -/
theorem le_sq_of_odd_of_mem_totientPreimage {k n : ℕ} (hn : n ∈ totientPreimage k)
    (hodd : Odd n) : n ≤ k ^ 2 :=
  hn.2 ▸ Nat.le_totient_sq_of_odd hodd

/-- Interval containment `totientPreimage k ⊆ Set.Icc 1 (2 * k ^ 2)`. -/
theorem totientPreimage_subset_Icc (k : ℕ) : totientPreimage k ⊆ Set.Icc 1 (2 * k ^ 2) :=
  fun _ hn ↦ ⟨hn.1, le_two_mul_sq_of_mem_totientPreimage hn⟩

/-- Every Euler totient preimage `totientPreimage k` is finite. -/
theorem finite_totientPreimage (k : ℕ) : (totientPreimage k).Finite :=
  (Set.finite_Icc 1 (2 * k ^ 2)).subset (totientPreimage_subset_Icc k)

/-- Canonical `Finset ℕ` representation of `totientPreimage k` obtained by filtering
`Finset.Icc 1 (2 * k ^ 2)`. -/
def totientPreimageFinset (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * k ^ 2)).filter fun n ↦ n.totient = k

/-- Definitional equality for `Nat.totientPreimageFinset`. -/
theorem totientPreimageFinset_def (k : ℕ) :
    totientPreimageFinset k = (Finset.Icc 1 (2 * k ^ 2)).filter fun n ↦ n.totient = k :=
  rfl

/-- Membership characterization for `Nat.totientPreimageFinset`. -/
@[simp, grind =]
theorem mem_totientPreimageFinset {k n : ℕ} :
    n ∈ totientPreimageFinset k ↔ 0 < n ∧ n.totient = k := by
  simp only [totientPreimageFinset_def, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨hpos, _⟩, hφ⟩ ↦ ⟨hpos, hφ⟩,
    fun ⟨hpos, hφ⟩ ↦ ⟨⟨hpos, hφ ▸ Nat.le_two_mul_totient_sq n⟩, hφ⟩⟩

/-- Equivalence between membership in `Nat.totientPreimageFinset k` and `Nat.totientPreimage k`. -/
theorem mem_totientPreimageFinset_iff_mem {k n : ℕ} :
    n ∈ totientPreimageFinset k ↔ n ∈ totientPreimage k :=
  mem_totientPreimageFinset.trans mem_totientPreimage.symm

/-- Coercion of `Nat.totientPreimageFinset k` to `Set ℕ` equals `Nat.totientPreimage k`. -/
@[simp]
theorem coe_totientPreimageFinset (k : ℕ) :
    (totientPreimageFinset k : Set ℕ) = totientPreimage k :=
  Set.ext fun _ ↦ mem_totientPreimageFinset_iff_mem

/-- The `Set.ncard` of `Nat.totientPreimage k` equals `(Nat.totientPreimageFinset k).card`. -/
theorem ncard_totientPreimage (k : ℕ) :
    (totientPreimage k).ncard = (totientPreimageFinset k).card := by
  rw [← coe_totientPreimageFinset, Set.ncard_coe_finset]

/-- The finite totient preimage at `0` is empty. -/
@[simp]
theorem totientPreimageFinset_zero : totientPreimageFinset 0 = ∅ :=
  Finset.coe_injective (by simp)

end TotientPreimage

section DivisibilityAndDoubling

/-- Odd-doubling invariance on totient preimages: for odd `n`, `2 * n ∈ totientPreimage k` if and
only if `n ∈ totientPreimage k`. -/
theorem two_mul_mem_totientPreimage_iff {k n : ℕ} (hn : Odd n) :
    2 * n ∈ totientPreimage k ↔ n ∈ totientPreimage k := by
  simp only [mem_totientPreimage, Nat.totient_two_mul_of_odd hn]
  constructor <;> rintro ⟨hpos, hφ⟩
  · exact ⟨Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos, hφ⟩
  · exact ⟨Nat.mul_pos (by decide) hpos, hφ⟩

/-- Any divisor `m ∣ n` of `n ∈ totientPreimage k` satisfies `m.totient ∣ k`. -/
theorem totient_dvd_of_mem_totientPreimage {k m n : ℕ} (hn : n ∈ totientPreimage k)
    (hm : m ∣ n) : m.totient ∣ k :=
  hn.2 ▸ Nat.totient_dvd_of_dvd hm

/-- Any prime `ℓ ∣ n` with `n ∈ totientPreimage k` satisfies `ℓ - 1 ∣ k`. -/
theorem prime_sub_one_dvd_of_mem_totientPreimage {k ℓ n : ℕ} (hn : n ∈ totientPreimage k)
    (hℓ : ℓ.Prime) (hℓn : ℓ ∣ n) : ℓ - 1 ∣ k :=
  Nat.totient_prime hℓ ▸ totient_dvd_of_mem_totientPreimage hn hℓn

/-- Any prime-power or arbitrary power divisor `ℓ ^ a ∣ n` of `n ∈ totientPreimage k` satisfies
`(ℓ ^ a).totient ∣ k`. -/
theorem prime_pow_totient_dvd_of_mem_totientPreimage {k ℓ a n : ℕ} (hn : n ∈ totientPreimage k)
    (hℓn : ℓ ^ a ∣ n) : (ℓ ^ a).totient ∣ k :=
  totient_dvd_of_mem_totientPreimage hn hℓn

/-- If `n ∈ totientPreimage k`, `ℓ` is prime, `0 < a`, and `ℓ ^ a ∣ n`, then
`ℓ ^ (a - 1) * (ℓ - 1) ∣ k`. -/
theorem prime_pow_mul_sub_one_dvd_of_mem_totientPreimage {k ℓ a n : ℕ}
    (hn : n ∈ totientPreimage k) (hℓ : ℓ.Prime) (ha : 0 < a) (hℓn : ℓ ^ a ∣ n) :
    ℓ ^ (a - 1) * (ℓ - 1) ∣ k :=
  Nat.totient_prime_pow hℓ ha ▸ prime_pow_totient_dvd_of_mem_totientPreimage hn hℓn

/-- If `n ∈ totientPreimage k`, `ℓ` is prime, and `ℓ ^ 2 ∣ n`, then `ℓ * (ℓ - 1) ∣ k`. -/
theorem sq_prime_dvd_of_mem_totientPreimage {k ℓ n : ℕ} (hn : n ∈ totientPreimage k)
    (hℓ : ℓ.Prime) (hℓn : ℓ ^ 2 ∣ n) : ℓ * (ℓ - 1) ∣ k := by
  simpa using prime_pow_mul_sub_one_dvd_of_mem_totientPreimage hn hℓ (by decide) hℓn

/-- Exact prime-power multiplicity decomposition for `n ∈ totientPreimage k`. -/
theorem factorization_of_mem_totientPreimage {k n : ℕ} (hn : n ∈ totientPreimage k) (q : ℕ) :
    k.factorization q =
      (n.factorization q - 1) + ∑ p ∈ n.primeFactors, (p - 1).factorization q :=
  hn.2 ▸ Nat.factorization_totient hn.1.ne' q

/-- Exact prime divisibility criterion for `n ∈ totientPreimage k`: a prime `q` divides `k` if and
only if `q ^ 2 ∣ n` or some prime factor `p ∣ n` satisfies `q ∣ p - 1`. -/
theorem prime_dvd_iff_of_mem_totientPreimage {k n q : ℕ} (hn : n ∈ totientPreimage k)
    (hq : q.Prime) : q ∣ k ↔ q ^ 2 ∣ n ∨ ∃ p ∈ n.primeFactors, q ∣ p - 1 :=
  hn.2 ▸ Nat.prime_dvd_totient_iff hn.1.ne' hq

/-- Exact prime-square divisibility criterion for `n ∈ totientPreimage k`. -/
theorem sq_dvd_iff_of_mem_totientPreimage {k n q : ℕ} (hn : n ∈ totientPreimage k)
    (hq : q.Prime) :
    q ^ 2 ∣ k ↔
      q ^ 3 ∣ n ∨
        (∃ p₁ ∈ n.primeFactors, ∃ p₂ ∈ n.primeFactors,
          p₁ ≠ p₂ ∧ q ∣ p₁ - 1 ∧ q ∣ p₂ - 1) ∨
        (q ^ 2 ∣ n ∧ ∃ p ∈ n.primeFactors, q ∣ p - 1) ∨
        (∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1) :=
  hn.2 ▸ Nat.sq_dvd_totient_iff hn.1.ne' hq

/-- Every positive integer `n` not divisible by `4` admits a distinct positive integer `m ≠ n`
with `m.totient = n.totient` (taking `m = 2 * n` when `n` is odd, and `m = n / 2` when
`2 ∣ n ∧ ¬ 4 ∣ n`). -/
theorem exists_ne_totient_eq_of_not_four_dvd {n : ℕ} (hn : 0 < n) (h4 : ¬ 4 ∣ n) :
    ∃ m : ℕ, 0 < m ∧ m ≠ n ∧ m.totient = n.totient := by
  by_cases hodd : Odd n
  · exact ⟨2 * n, Nat.mul_pos (by decide) hn, by omega, Nat.totient_two_mul_of_odd hodd⟩
  · have h2 : 2 ∣ n := (Nat.not_odd_iff_even.mp hodd).two_dvd
    have h2_ndvd : ¬ 2 ∣ n / 2 := fun h ↦ h4 (by
      obtain ⟨t, ht⟩ := h
      exact ⟨t, by omega⟩)
    have hm_odd : Odd (n / 2) := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2_ndvd)
    have hm_pos : 0 < n / 2 := Nat.div_pos (Nat.le_of_dvd hn h2) (by decide)
    have hm_eq : 2 * (n / 2) = n := Nat.mul_div_cancel' h2
    refine ⟨n / 2, hm_pos, by omega, ?_⟩
    rw [← Nat.totient_two_mul_of_odd hm_odd, hm_eq]

/-- Any `n ∈ totientPreimage k` with `¬ 4 ∣ n` admits another element `m ∈ totientPreimage k` with
`m ≠ n`. -/
theorem exists_ne_mem_totientPreimage_of_not_four_dvd {k n : ℕ} (hn : n ∈ totientPreimage k)
    (h4 : ¬ 4 ∣ n) : ∃ m ∈ totientPreimage k, m ≠ n := by
  obtain ⟨m, hm_pos, hm_ne, hm_φ⟩ := exists_ne_totient_eq_of_not_four_dvd hn.1 h4
  exact ⟨m, mem_totientPreimage_of_pos hm_pos (hm_φ.trans hn.2), hm_ne⟩

end DivisibilityAndDoubling

section ConcretePreimages

/-- Exact evaluation `totientPreimage 3 = ∅`. -/
theorem totientPreimage_three : totientPreimage 3 = ∅ :=
  totientPreimage_eq_empty_of_odd_of_one_lt (by decide) (by decide)

/-- Exact evaluation `totientPreimage 4 = {5, 8, 10, 12}`. -/
theorem totientPreimage_four : totientPreimage 4 = {5, 8, 10, 12} := by
  ext n
  simp only [mem_totientPreimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hφ⟩
    have hmem : n ∈ totientPreimage 4 := ⟨hn, hφ⟩
    obtain ⟨a, m₁, hm₁_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    obtain ⟨b, m₂, hm₂_ndvd3, rfl⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd hm₁_odd.pos.ne' 3 (by decide)
    have hm₂0 : m₂ ≠ 0 := by rintro rfl; simp at hm₁_odd
    obtain ⟨c, r, hr_ndvd5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm₂0 5 (by decide)
    obtain rfl : r = 1 := by
      refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp hpr ↦ ?_
      have hpn : p ∣ 2 ^ a * (3 ^ b * (5 ^ c * r)) :=
        Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpr _) _) _
      have hp_dvd4 : p - 1 ∣ 4 := prime_sub_one_dvd_of_mem_totientPreimage hmem hp hpn
      have hp_le5 : p ≤ 5 := by
        have := Nat.le_of_dvd (by decide) hp_dvd4
        have := hp.two_le
        omega
      have hp_two_le := hp.two_le
      have hp2 : p ≠ 2 := fun h ↦ hm₁_odd.not_two_dvd_nat <| by
        subst h
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hpr _) _
      have hp3 : p ≠ 3 := fun h ↦ hm₂_ndvd3 <| by
        subst h
        exact Dvd.dvd.mul_left hpr _
      have hp5 : p ≠ 5 := fun h ↦ hr_ndvd5 (h ▸ hpr)
      have hp4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
      omega
    have ha : a ≤ 3 := by
      by_contra! ha
      have h16 : 2 ^ 4 ∣ 2 ^ a * (3 ^ b * (5 ^ c * 1)) :=
        Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 ha) _
      have hdvd := prime_pow_mul_sub_one_dvd_of_mem_totientPreimage hmem prime_two (by decide) h16
      norm_num at hdvd
    have hb : b ≤ 1 := by
      by_contra! hb
      have h9 : 3 ^ 2 ∣ 2 ^ a * (3 ^ b * (5 ^ c * 1)) :=
        Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.pow_dvd_pow 3 hb) _) _
      have hdvd := sq_prime_dvd_of_mem_totientPreimage hmem (by decide) h9
      norm_num at hdvd
    have hc : c ≤ 1 := by
      by_contra! hc
      have h25 : 5 ^ 2 ∣ 2 ^ a * (3 ^ b * (5 ^ c * 1)) :=
        Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.pow_dvd_pow 5 hc) _) _) _
      have hdvd := sq_prime_dvd_of_mem_totientPreimage hmem (by decide) h25
      norm_num at hdvd
    rw [mul_one] at hφ ⊢
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      revert hφ <;> decide
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by omega, by decide⟩

/-- Exact evaluation `totientPreimage 6 = {7, 9, 14, 18}`. -/
theorem totientPreimage_six : totientPreimage 6 = {7, 9, 14, 18} := by
  ext n
  simp only [mem_totientPreimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hφ⟩
    have hmem : n ∈ totientPreimage 6 := ⟨hn, hφ⟩
    obtain ⟨a, m₁, hm₁_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    obtain ⟨b, m₂, hm₂_ndvd3, rfl⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd hm₁_odd.pos.ne' 3 (by decide)
    have hm₂0 : m₂ ≠ 0 := by rintro rfl; simp at hm₁_odd
    obtain ⟨c, r, hr_ndvd7, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm₂0 7 (by decide)
    obtain rfl : r = 1 := by
      refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp hpr ↦ ?_
      have hpn : p ∣ 2 ^ a * (3 ^ b * (7 ^ c * r)) :=
        Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpr _) _) _
      have hp_dvd6 : p - 1 ∣ 6 := prime_sub_one_dvd_of_mem_totientPreimage hmem hp hpn
      have hp_le7 : p ≤ 7 := by
        have := Nat.le_of_dvd (by decide) hp_dvd6
        have := hp.two_le
        omega
      have hp_two_le := hp.two_le
      have hp2 : p ≠ 2 := fun h ↦ hm₁_odd.not_two_dvd_nat <| by
        subst h
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hpr _) _
      have hp3 : p ≠ 3 := fun h ↦ hm₂_ndvd3 <| by
        subst h
        exact Dvd.dvd.mul_left hpr _
      have hp7 : p ≠ 7 := fun h ↦ hr_ndvd7 (h ▸ hpr)
      have hp4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
      have hp5 : p ≠ 5 := fun h ↦ by subst h; norm_num at hp_dvd6
      have hp6 : p ≠ 6 := fun h ↦ absurd (h ▸ hp) (by decide)
      omega
    have ha : a ≤ 2 := by
      by_contra! ha
      have h8 : 2 ^ 3 ∣ 2 ^ a * (3 ^ b * (7 ^ c * 1)) :=
        Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 ha) _
      have hdvd := prime_pow_mul_sub_one_dvd_of_mem_totientPreimage hmem prime_two (by decide) h8
      norm_num at hdvd
    have hb : b ≤ 2 := by
      by_contra! hb
      have h27 : 3 ^ 3 ∣ 2 ^ a * (3 ^ b * (7 ^ c * 1)) :=
        Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.pow_dvd_pow 3 hb) _) _
      have hdvd :=
        prime_pow_mul_sub_one_dvd_of_mem_totientPreimage hmem (by decide) (by decide) h27
      norm_num at hdvd
    have hc : c ≤ 1 := by
      by_contra! hc
      have h49 : 7 ^ 2 ∣ 2 ^ a * (3 ^ b * (7 ^ c * 1)) :=
        Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.pow_dvd_pow 7 hc) _) _) _
      have hdvd := sq_prime_dvd_of_mem_totientPreimage hmem (by decide) h49
      norm_num at hdvd
    rw [mul_one] at hφ ⊢
    have hcop23_7 : (2 ^ a * 3 ^ b).Coprime (7 ^ c) :=
      (((prime_two.coprime_iff_not_dvd.mpr (by decide)).pow_left a).mul_left
        (((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr (by decide)).pow_left b)).pow_right c
    rw [← mul_assoc] at hφ ⊢
    interval_cases c
    · rw [pow_zero, mul_one] at hφ ⊢
      interval_cases a <;> interval_cases b <;> revert hφ <;> decide
    · rw [pow_one] at hφ hcop23_7 ⊢
      rw [Nat.totient_mul hcop23_7, Nat.totient_prime (show Nat.Prime 7 by decide)] at hφ
      have h1 : (2 ^ a * 3 ^ b).totient = 1 := by omega
      obtain h_eq | h_eq := Nat.totient_eq_one_iff.mp h1
      · exact Or.inl (by rw [h_eq]; norm_num)
      · exact Or.inr (Or.inr (Or.inl (by rw [h_eq]; norm_num)))
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by omega, by decide⟩

end ConcretePreimages

section CarmichaelTotientConjecture

/-- **Carmichael's Totient Conjecture** (open): no positive Euler totient value `k` is attained
by a unique positive integer `n` (equivalently, `(totientPreimage k).ncard ≠ 1` for every `k`). -/
def CarmichaelTotientConjecture : Prop :=
  ∀ k : ℕ, (totientPreimage k).ncard ≠ 1

/-- Definitional equality for `Nat.CarmichaelTotientConjecture`. -/
theorem carmichaelTotientConjecture_def :
    CarmichaelTotientConjecture = (∀ k : ℕ, (totientPreimage k).ncard ≠ 1) :=
  rfl

/-- Unfolding characterization of `Nat.CarmichaelTotientConjecture`. -/
theorem carmichaelTotientConjecture_iff :
    CarmichaelTotientConjecture ↔ ∀ k : ℕ, (totientPreimage k).ncard ≠ 1 :=
  Iff.rfl

/-- Equivalent `Finset` formulation of `Nat.CarmichaelTotientConjecture`. -/
theorem carmichaelTotientConjecture_iff_finset :
    CarmichaelTotientConjecture ↔ ∀ k : ℕ, (totientPreimageFinset k).card ≠ 1 := by
  simp only [carmichaelTotientConjecture_iff, ncard_totientPreimage]

/-- Equivalent pointwise formulation of `Nat.CarmichaelTotientConjecture`: every positive integer
`n` has a distinct positive mate `m ≠ n` with `m.totient = n.totient`. -/
theorem carmichaelTotientConjecture_iff_forall_exists_ne :
    CarmichaelTotientConjecture ↔
      ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ m ≠ n ∧ m.totient = n.totient := by
  constructor
  · intro hc n hn
    have hmem : n ∈ totientPreimage n.totient := mem_totientPreimage_of_pos hn rfl
    have hpos : 0 < (totientPreimage n.totient).ncard :=
      (Set.ncard_pos (finite_totientPreimage n.totient)).mpr ⟨n, hmem⟩
    have hne : (totientPreimage n.totient).ncard ≠ 1 := hc n.totient
    have hgt : 1 < (totientPreimage n.totient).ncard := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (finite_totientPreimage n.totient)).mp hgt
    by_cases han : a = n
    · exact ⟨b, hb.1, fun hbn ↦ hab (han.trans hbn.symm), hb.2⟩
    · exact ⟨a, ha.1, han, ha.2⟩
  · intro h k hcard
    obtain ⟨n, hn⟩ := Set.ncard_eq_one.mp hcard
    have hmem : n ∈ totientPreimage k := by rw [hn]; exact Set.mem_singleton n
    obtain ⟨m, hm_pos, hm_ne, hm_φ⟩ := h n hmem.1
    have hmm : m ∈ totientPreimage k := mem_totientPreimage_of_pos hm_pos (hm_φ.trans hmem.2)
    rw [hn, Set.mem_singleton_iff] at hmm
    exact hm_ne hmm

/-- Reduced `4 ∣ n` equivalence for `Nat.CarmichaelTotientConjecture`: it suffices to verify the
conjecture on positive multiples of `4`. -/
theorem carmichaelTotientConjecture_iff_forall_four_dvd :
    CarmichaelTotientConjecture ↔
      ∀ n : ℕ, 0 < n → 4 ∣ n → ∃ m : ℕ, 0 < m ∧ m ≠ n ∧ m.totient = n.totient := by
  rw [carmichaelTotientConjecture_iff_forall_exists_ne]
  refine ⟨fun h n hn _ ↦ h n hn, fun h n hn ↦ ?_⟩
  by_cases h4 : 4 ∣ n
  · exact h n hn h4
  · exact exists_ne_totient_eq_of_not_four_dvd hn h4

/-- Five-way `List.TFAE` equivalence for `Nat.CarmichaelTotientConjecture`. -/
theorem carmichaelTotientConjecture_tfae :
    [CarmichaelTotientConjecture,
      ∀ k : ℕ, (totientPreimage k).ncard ≠ 1,
      ∀ k : ℕ, (totientPreimageFinset k).card ≠ 1,
      ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ m ≠ n ∧ m.totient = n.totient,
      ∀ n : ℕ, 0 < n → 4 ∣ n → ∃ m : ℕ, 0 < m ∧ m ≠ n ∧ m.totient = n.totient].TFAE := by
  tfae_have 1 ↔ 2 := carmichaelTotientConjecture_iff
  tfae_have 1 ↔ 3 := carmichaelTotientConjecture_iff_finset
  tfae_have 1 ↔ 4 := carmichaelTotientConjecture_iff_forall_exists_ne
  tfae_have 1 ↔ 5 := carmichaelTotientConjecture_iff_forall_four_dvd
  tfae_finish

/-- Conditional on `Nat.CarmichaelTotientConjecture`, every nonempty totient preimage has
cardinality at least `2`. -/
theorem two_le_ncard_totientPreimage_of_nonempty {k : ℕ} (hc : CarmichaelTotientConjecture)
    (hk : (totientPreimage k).Nonempty) : 2 ≤ (totientPreimage k).ncard := by
  have hpos : 0 < (totientPreimage k).ncard := (Set.ncard_pos (finite_totientPreimage k)).mpr hk
  have hne : (totientPreimage k).ncard ≠ 1 := hc k
  omega

/-- Conditional on `Nat.CarmichaelTotientConjecture`, every `n ∈ totientPreimage k` admits a
distinct mate `m ∈ totientPreimage k` with `m ≠ n`. -/
theorem exists_ne_mem_totientPreimage {k n : ℕ} (hc : CarmichaelTotientConjecture)
    (hn : n ∈ totientPreimage k) : ∃ m ∈ totientPreimage k, m ≠ n := by
  obtain ⟨m, hm_pos, hm_ne, hm_φ⟩ :=
    carmichaelTotientConjecture_iff_forall_exists_ne.mp hc n hn.1
  exact ⟨m, mem_totientPreimage_of_pos hm_pos (hm_φ.trans hn.2), hm_ne⟩

/-- Sharpness witness for the `0 < n` guard in `Nat.totientPreimage`: without `0 < n`, the raw
preimage `{n : ℕ | n.totient = 0}` is `{0}`, which has cardinality `1`. -/
theorem ncard_raw_totient_zero_eq_one : ({n : ℕ | n.totient = 0}).ncard = 1 := by
  have heq : {n : ℕ | n.totient = 0} = ({0} : Set ℕ) := by
    ext n
    simp [Nat.totient_eq_zero]
  rw [heq, Set.ncard_singleton]

/-- Non-tautology witness: unlike `Nat.totient`, the identity function `ℕ → ℕ` has singleton
preimages `{n : ℕ | n = k}` of cardinality `1` for every `k : ℕ`. -/
theorem ncard_preimage_id_eq_one (k : ℕ) : ({n : ℕ | n = k}).ncard = 1 := by
  have heq : {n : ℕ | n = k} = ({k} : Set ℕ) := rfl
  rw [heq, Set.ncard_singleton]

/-- Exact preimage cardinality `(totientPreimage 1).ncard = 2`. -/
theorem ncard_totientPreimage_one : (totientPreimage 1).ncard = 2 := by
  rw [totientPreimage_one, Set.ncard_pair (by decide)]

/-- Exact preimage cardinality `(totientPreimage 2).ncard = 3`. -/
theorem ncard_totientPreimage_two : (totientPreimage 2).ncard = 3 := by
  rw [totientPreimage_two, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]

/-- Exact preimage cardinality `(totientPreimage 3).ncard = 0`. -/
theorem ncard_totientPreimage_three : (totientPreimage 3).ncard = 0 := by
  rw [totientPreimage_three, Set.ncard_empty]

/-- Exact preimage cardinality `(totientPreimage 4).ncard = 4`. -/
theorem ncard_totientPreimage_four : (totientPreimage 4).ncard = 4 := by
  rw [totientPreimage_four, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]

/-- Exact preimage cardinality `(totientPreimage 6).ncard = 4`. -/
theorem ncard_totientPreimage_six : (totientPreimage 6).ncard = 4 := by
  rw [totientPreimage_six, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]

end CarmichaelTotientConjecture

end Nat

end
