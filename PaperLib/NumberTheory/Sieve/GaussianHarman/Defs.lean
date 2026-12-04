module

public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import PaperLib.NumberTheory.Zsqrtd.GaussianValuation
import Mathlib.Analysis.Real.Sqrt

/-!
# Sifted Finsets, Type I/II Bilinear Sums, and First-Quadrant Gaussian Primes

This module develops the foundational definitions and structural API for Harman's sieve on the
ring of Gaussian integers $\mathbb{Z}[i]$ (`GaussianInt`):

1. **Divisor boxes and bounded divisor finsets**: `GaussianInt.divBox`, `GaussianInt.divisorsLe`,
   and `GaussianInt.divisorsIoc`, enumerating Gaussian integer divisors of a nonzero element `k`
   with norm in `(−∞, M]` or `(L, U]`.
2. **Sifted finsets and counting functions**: `GaussianInt.siftedFinset`,
   `GaussianInt.siftCount`, and `GaussianInt.siftCountPrimes`, counting elements of a finite set
   $A \subset \mathbb{Z}[i]$ indivisible by every Gaussian prime $p \in P$ with
   $\mathcal{N}(p) \le z$, together with full `@[simp, grind =]`, monotonicity, and sub-threshold
   APIs.
3. **Type I and Type II bilinear sums on $\mathbb{Z}[i]$**: `GaussianInt.typeISum` and
   `GaussianInt.typeIISum`, modeling $\sum_{\mathcal{N}(m) \le M,\, mn \in A} a_m$ and
   $\sum_{L < \mathcal{N}(m) \le U,\, mn \in A} a_m b_n$ with zero-guarding, linearity, and exact
   fiber/pair reindexing identities (`GaussianInt.typeISum_eq_sum_mul_card`,
   `GaussianInt.typeISum_eq_sum_pairs`, `GaussianInt.typeIISum_eq_sum_pairs`).
4. **First-quadrant Gaussian primes**: `GaussianInt.IsFirstQuadPrime` and
   `GaussianInt.firstQuadPrimesLe`, showing that every Gaussian prime has a unique first-quadrant
   associate (`Re(q) > 0`, `Im(q) ≥ 0`) of equal norm, establishing the linear cardinality bound
   `#(firstQuadPrimesLe z) ≤ 2 z` for `0 ≤ z`, and reducing prime sifting to first-quadrant
   primes.

## Main declarations

- `GaussianInt.divBox`, `GaussianInt.divisorsLe`, `GaussianInt.divisorsIoc`,
  `GaussianInt.typeISum_eq_divisorsLe`, `GaussianInt.typeIISum_eq_divisorsIoc`
- `GaussianInt.siftedFinset`, `GaussianInt.siftCount`, `GaussianInt.siftCountPrimes`
- `GaussianInt.typeISum`, `GaussianInt.typeIISum`, `GaussianInt.typeISum_eq_sum_mul_card`,
  `GaussianInt.typeISum_eq_sum_pairs`, `GaussianInt.typeIISum_eq_sum_pairs`
- `GaussianInt.IsFirstQuadPrime`, `GaussianInt.firstQuadPrimesLe`,
  `GaussianInt.eq_of_isFirstQuadPrime_dvd`, `GaussianInt.existsUnique_isFirstQuadPrime_associated`,
  `GaussianInt.card_firstQuadPrimesLe_le`
-/

@[expose] public section

namespace GaussianInt

open Complex Finset Zsqrtd

/-! ### Private arithmetic helpers -/

private lemma abs_le_sq_int (a : ℤ) : |a| ≤ a ^ 2 := by
  rcases le_or_gt a 0 with h | h
  · rw [abs_of_nonpos h]
    by_cases h0 : a = 0 <;> nlinarith
  · rw [abs_of_pos h]; nlinarith

private lemma two_le_norm_of_prime {p : GaussianInt} (hp : Prime p) : 2 ≤ p.norm := by
  have hp_pos : 0 < p.norm := GaussianInt.norm_pos.mpr hp.ne_zero
  have hp_ne_one : p.norm ≠ 1 :=
    fun h ↦ hp.not_isUnit ((Zsqrtd.norm_eq_one_iff' (by decide) p).mp h)
  omega

private lemma prime_of_natPrime_norm {p : GaussianInt} (hp : p.norm.natAbs.Prime) : Prime p := by
  refine irreducible_iff_prime.mp
    ⟨fun h ↦ hp.ne_one ((Zsqrtd.norm_eq_one_iff).mpr h), fun a b hab ↦ ?_⟩
  have hnorm : a.norm.natAbs * b.norm.natAbs = p.norm.natAbs := by
    rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab]
  have hunit : ∀ x y : ℕ, x * y = p.norm.natAbs → x = 1 ∨ y = 1 := fun x y hxy ↦ by
    rcases (Nat.dvd_prime hp).mp ⟨y, hxy.symm⟩ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by have := hp.pos; nlinarith)
  rcases hunit _ _ hnorm with h1 | h1
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h1)
  · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h1)

private lemma dvd_mul_div_mem_bij {A : Finset GaussianInt} {m : GaussianInt}
    [DecidableRel (Dvd.dvd : GaussianInt → GaussianInt → Prop)]
    (hA0 : (0 : GaussianInt) ∉ A) :
    Set.BijOn (fun k ↦ k / m)
      ((A.filter (fun k ↦ m ∣ k)) : Set GaussianInt)
      (((A.image (· / m)).filter (fun n ↦ m * n ∈ A)) : Set GaussianInt) := by
  refine ⟨fun k hk ↦ ?_, fun k₁ hk₁ k₂ hk₂ heq ↦ ?_, fun n hn ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at hk
    have hm0 : m ≠ 0 := fun h ↦ hA0 (zero_dvd_iff.mp (h ▸ hk.2) ▸ hk.1)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨k, hk.1, rfl⟩,
        (EuclideanDomain.mul_div_cancel' hm0 hk.2).symm ▸ hk.1⟩)
  · rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    have hm0 : m ≠ 0 := fun h ↦ hA0 (zero_dvd_iff.mp (h ▸ hk₁.2) ▸ hk₁.1)
    calc k₁ = m * (k₁ / m) := (EuclideanDomain.mul_div_cancel' hm0 hk₁.2).symm
      _ = m * (k₂ / m) := by dsimp only at heq; rw [heq]
      _ = k₂ := EuclideanDomain.mul_div_cancel' hm0 hk₂.2
  · rw [Finset.mem_coe, Finset.mem_filter] at hn
    have hm0 : m ≠ 0 := by rintro rfl; rw [zero_mul] at hn; exact hA0 hn.2
    exact ⟨m * n, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hn.2, dvd_mul_right m n⟩),
      (EuclideanDomain.eq_div_of_mul_eq_right hm0 rfl).symm⟩

/-! ### Divisor boxes and bounded divisor finsets -/

/-- Finite coordinate box `[-N(k), N(k)] × [-N(k), N(k)]` containing every divisor of a nonzero
Gaussian integer `k`. -/
noncomputable def divBox (k : GaussianInt) : Finset GaussianInt := by
  classical
  exact (Finset.Icc (-k.norm) k.norm ×ˢ Finset.Icc (-k.norm) k.norm).image
    (fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : GaussianInt))

/-- Every divisor `m` of a nonzero Gaussian integer `k` lies in `divBox k`. -/
theorem mem_divBox_of_dvd {k m : GaussianInt} (hk : k ≠ 0) (hm : m ∣ k) :
    m ∈ divBox k := by
  classical
  rcases hm with ⟨n, rfl⟩
  have hn0 : n ≠ 0 := fun h ↦ hk (by simp [h])
  have hn1 : 1 ≤ n.norm := GaussianInt.norm_pos.mpr hn0
  have hm_nn : 0 ≤ m.norm := GaussianInt.norm_nonneg m
  have hmk : m.norm ≤ (m * n).norm := by rw [Zsqrtd.norm_mul]; nlinarith
  have hre : |m.re| ≤ (m * n).norm := by
    have := abs_le_sq_int m.re
    have hsq : m.re ^ 2 ≤ m.norm := by rw [norm_eq_sq_add_sq]; linarith [sq_nonneg m.im]
    linarith
  have him : |m.im| ≤ (m * n).norm := by
    have := abs_le_sq_int m.im
    have hsq : m.im ^ 2 ≤ m.norm := by rw [norm_eq_sq_add_sq]; linarith [sq_nonneg m.re]
    linarith
  refine Finset.mem_image.mpr ⟨(m.re, m.im), Finset.mem_product.mpr ?_, rfl⟩
  rw [Finset.mem_Icc, Finset.mem_Icc, ← abs_le, ← abs_le]
  exact ⟨hre, him⟩

/-- Finite set of Gaussian integer divisors `m ∣ k` with `N(m) ≤ M` (empty when `k = 0`). -/
noncomputable def divisorsLe (k : GaussianInt) (M : ℝ) : Finset GaussianInt := by
  classical
  exact if k = 0 then ∅ else (divBox k).filter (fun m ↦ m ∣ k ∧ (m.norm : ℝ) ≤ M)

/-- Membership characterization for `GaussianInt.divisorsLe`. -/
@[simp, grind =]
theorem mem_divisorsLe {k m : GaussianInt} {M : ℝ} :
    m ∈ divisorsLe k M ↔ k ≠ 0 ∧ m ∣ k ∧ (m.norm : ℝ) ≤ M := by
  classical
  by_cases hk : k = 0
  · simp [divisorsLe, hk]
  · simp only [divisorsLe, hk, ↓reduceIte, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨hk, h.2⟩, fun h ↦ ⟨mem_divBox_of_dvd hk h.2.1, h.2⟩⟩

/-- `divisorsLe 0 M` is the empty finset. -/
@[simp, grind =]
theorem divisorsLe_zero (M : ℝ) : divisorsLe 0 M = ∅ := by
  ext m; simp

/-- Finite set of Gaussian integer divisors `m ∣ k` with `L < N(m) ≤ U` (empty when `k = 0`). -/
noncomputable def divisorsIoc (k : GaussianInt) (L U : ℝ) : Finset GaussianInt := by
  classical
  exact if k = 0 then ∅ else
    (divBox k).filter (fun m ↦ m ∣ k ∧ L < (m.norm : ℝ) ∧ (m.norm : ℝ) ≤ U)

/-- Membership characterization for `GaussianInt.divisorsIoc`. -/
@[simp, grind =]
theorem mem_divisorsIoc {k m : GaussianInt} {L U : ℝ} :
    m ∈ divisorsIoc k L U ↔ k ≠ 0 ∧ m ∣ k ∧ L < (m.norm : ℝ) ∧ (m.norm : ℝ) ≤ U := by
  classical
  by_cases hk : k = 0
  · simp [divisorsIoc, hk]
  · simp only [divisorsIoc, hk, ↓reduceIte, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨hk, h.2⟩, fun h ↦ ⟨mem_divBox_of_dvd hk h.2.1, h.2⟩⟩

/-- `divisorsIoc 0 L U` is the empty finset. -/
@[simp, grind =]
theorem divisorsIoc_zero (L U : ℝ) : divisorsIoc 0 L U = ∅ := by
  ext m; simp

/-! ### Sifted finsets and counting functions -/

/-- The subset of `A : Finset GaussianInt` consisting of elements `n ∈ A` divisible by no prime
`p ∈ P` with `N(p) ≤ z`. -/
noncomputable def siftedFinset (A : Finset GaussianInt) (P : Set GaussianInt) (z : ℝ) :
    Finset GaussianInt := by
  classical
  exact A.filter (fun n ↦ ∀ p ∈ P, Prime p → (p.norm : ℝ) ≤ z → ¬ (p ∣ n))

/-- Filter expression for `GaussianInt.siftedFinset` given any decidability instance. -/
theorem siftedFinset_eq_filter (A : Finset GaussianInt) (P : Set GaussianInt) (z : ℝ)
    [DecidablePred (fun n ↦ ∀ p ∈ P, Prime p → (p.norm : ℝ) ≤ z → ¬ (p ∣ n))] :
    siftedFinset A P z =
      A.filter (fun n ↦ ∀ p ∈ P, Prime p → (p.norm : ℝ) ≤ z → ¬ (p ∣ n)) := by
  classical
  ext n; simp [siftedFinset]

/-- Membership characterization for `GaussianInt.siftedFinset`. -/
@[simp, grind =]
theorem mem_siftedFinset {A : Finset GaussianInt} {P : Set GaussianInt} {z : ℝ} {n : GaussianInt} :
    n ∈ siftedFinset A P z ↔
      n ∈ A ∧ ∀ p ∈ P, Prime p → (p.norm : ℝ) ≤ z → ¬ (p ∣ n) := by
  classical
  rw [siftedFinset, Finset.mem_filter]

/-- The sifted counting function `S(A, P, z) := #(siftedFinset A P z)`. -/
noncomputable def siftCount (A : Finset GaussianInt) (P : Set GaussianInt) (z : ℝ) : ℕ :=
  (siftedFinset A P z).card

/-- Definitional formula for `GaussianInt.siftCount`. -/
theorem siftCount_def (A : Finset GaussianInt) (P : Set GaussianInt) (z : ℝ) :
    siftCount A P z = (siftedFinset A P z).card := rfl

/-- The prime-sifted counting function `S(A, P_all, z)` sifting `A` by all Gaussian primes of
norm at most `z`. -/
noncomputable def siftCountPrimes (A : Finset GaussianInt) (z : ℝ) : ℕ :=
  siftCount A {p : GaussianInt | Prime p} z

/-- Definitional formula for `GaussianInt.siftCountPrimes`. -/
theorem siftCountPrimes_def (A : Finset GaussianInt) (z : ℝ) :
    siftCountPrimes A z = siftCount A {p : GaussianInt | Prime p} z := rfl

/-- Cardinality representation of `GaussianInt.siftCountPrimes` via `siftedFinset`. -/
theorem siftCountPrimes_eq_card_siftedFinset (A : Finset GaussianInt) (z : ℝ) :
    siftCountPrimes A z = (siftedFinset A {p : GaussianInt | Prime p} z).card := rfl

/-- Sifting the empty finset returns the empty finset. -/
@[simp, grind =]
theorem siftedFinset_empty (P : Set GaussianInt) (z : ℝ) : siftedFinset ∅ P z = ∅ := by
  classical
  simp [siftedFinset]

/-- The sifted count of the empty finset is `0`. -/
@[simp, grind =]
theorem siftCount_empty (P : Set GaussianInt) (z : ℝ) : siftCount ∅ P z = 0 := by
  simp [siftCount_def]

/-- The prime-sifted count of the empty finset is `0`. -/
@[simp, grind =]
theorem siftCountPrimes_empty (z : ℝ) : siftCountPrimes ∅ z = 0 := by simp [siftCountPrimes_def]

/-- Every element of `siftedFinset A P z` belongs to `A`. -/
theorem siftedFinset_subset (A : Finset GaussianInt) (P : Set GaussianInt) (z : ℝ) :
    siftedFinset A P z ⊆ A := fun _ hn ↦ (mem_siftedFinset.mp hn).1

/-- Monotonicity of `GaussianInt.siftedFinset` in `A`. -/
theorem siftedFinset_mono_left {A B : Finset GaussianInt} (hAB : A ⊆ B)
    (P : Set GaussianInt) (z : ℝ) : siftedFinset A P z ⊆ siftedFinset B P z := by
  intro n hn; rw [mem_siftedFinset] at hn ⊢; exact ⟨hAB hn.1, hn.2⟩

/-- Monotonicity of `GaussianInt.siftCount` in `A`. -/
theorem siftCount_mono_left {A B : Finset GaussianInt} (hAB : A ⊆ B)
    (P : Set GaussianInt) (z : ℝ) : siftCount A P z ≤ siftCount B P z :=
  Finset.card_le_card (siftedFinset_mono_left hAB P z)

/-- Monotonicity of `GaussianInt.siftCountPrimes` in `A`. -/
theorem siftCountPrimes_mono_left {A B : Finset GaussianInt} (hAB : A ⊆ B) (z : ℝ) :
    siftCountPrimes A z ≤ siftCountPrimes B z := siftCount_mono_left hAB _ z

/-- The sifted count `siftCount A P z` never exceeds `A.card`. -/
theorem siftCount_le_card (A : Finset GaussianInt) (P : Set GaussianInt) (z : ℝ) :
    siftCount A P z ≤ A.card := Finset.card_le_card (siftedFinset_subset A P z)

/-- The prime-sifted count `siftCountPrimes A z` never exceeds `A.card`. -/
theorem siftCountPrimes_le_card (A : Finset GaussianInt) (z : ℝ) : siftCountPrimes A z ≤ A.card :=
  siftCount_le_card A _ z

/-- Antitonicity of `GaussianInt.siftedFinset` in the norm threshold `z`. -/
theorem siftedFinset_anti_right (A : Finset GaussianInt) (P : Set GaussianInt)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) : siftedFinset A P z₂ ⊆ siftedFinset A P z₁ := by
  intro n hn; rw [mem_siftedFinset] at hn ⊢
  exact ⟨hn.1, fun p hp hprime hpz ↦ hn.2 p hp hprime (hpz.trans hz)⟩

/-- Antitonicity of `GaussianInt.siftCountPrimes` in `z`. -/
theorem siftCountPrimes_anti (A : Finset GaussianInt) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    siftCountPrimes A z₂ ≤ siftCountPrimes A z₁ :=
  Finset.card_le_card (siftedFinset_anti_right A _ hz)

/-- When `z < 2`, no Gaussian prime has norm at most `z`, so `siftedFinset A P z = A`. -/
theorem siftedFinset_eq_of_lt_two (A : Finset GaussianInt) (P : Set GaussianInt)
    {z : ℝ} (hz : z < 2) : siftedFinset A P z = A := by
  ext n; rw [mem_siftedFinset, and_iff_left_iff_imp]
  intro _ p _ hp hpz
  have hp2 : (2 : ℝ) ≤ (p.norm : ℝ) := by exact_mod_cast two_le_norm_of_prime hp
  linarith

/-- When `z < 2`, `siftCount A P z = A.card`. -/
theorem siftCount_eq_card_of_lt_two (A : Finset GaussianInt) (P : Set GaussianInt)
    {z : ℝ} (hz : z < 2) : siftCount A P z = A.card := by
  rw [siftCount_def, siftedFinset_eq_of_lt_two A P hz]

/-- When `z < 2`, `siftCountPrimes A z = A.card`. -/
theorem siftCountPrimes_eq_card_of_lt_two (A : Finset GaussianInt) {z : ℝ} (hz : z < 2) :
    siftCountPrimes A z = A.card := siftCount_eq_card_of_lt_two A _ hz

/-! ### Type I and Type II bilinear sums on $\mathbb{Z}[i]$ -/

/-- Type I bilinear sum `∑_{k ∈ A} ∑_{m ∣ k, N(m) ≤ M} a_m` on `GaussianInt` (skipping `k = 0`, so
for `0 ∉ A` this equals `∑_{0 < N(m) ≤ M, m n ∈ A} a_m`). -/
noncomputable def typeISum (A : Finset GaussianInt) (M : ℝ) (a : GaussianInt → ℂ) : ℂ := by
  classical
  exact ∑ k ∈ A, if k = 0 then 0 else
    ∑ m ∈ ((Finset.Icc (-k.norm) k.norm ×ˢ Finset.Icc (-k.norm) k.norm).image
        (fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : GaussianInt))).filter
        (fun m ↦ m ∣ k ∧ (m.norm : ℝ) ≤ M), a m

/-- Type II bilinear sum `∑_{k ∈ A} ∑_{m ∣ k, L < N(m) ≤ U} a_m b_{k/m}` on `GaussianInt`
(skipping `k = 0`, so for `0 ∉ A` this equals `∑_{L < N(m) ≤ U, m n ∈ A} a_m b_n`). -/
noncomputable def typeIISum (A : Finset GaussianInt) (L U : ℝ) (a b : GaussianInt → ℂ) : ℂ := by
  classical
  exact ∑ k ∈ A, if k = 0 then 0 else
    ∑ m ∈ ((Finset.Icc (-k.norm) k.norm ×ˢ Finset.Icc (-k.norm) k.norm).image
        (fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : GaussianInt))).filter
        (fun m ↦ m ∣ k ∧ L < (m.norm : ℝ) ∧ (m.norm : ℝ) ≤ U), a m * b (k / m)

/-- Expansion of `GaussianInt.typeISum` in terms of `GaussianInt.divisorsLe`. -/
theorem typeISum_eq_divisorsLe (A : Finset GaussianInt) (M : ℝ) (a : GaussianInt → ℂ) :
    typeISum A M a = ∑ k ∈ A, ∑ m ∈ divisorsLe k M, a m := by
  classical
  simp only [typeISum, divisorsLe, divBox]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Expansion of `GaussianInt.typeIISum` in terms of `GaussianInt.divisorsIoc`. -/
theorem typeIISum_eq_divisorsIoc (A : Finset GaussianInt) (L U : ℝ)
    (a b : GaussianInt → ℂ) :
    typeIISum A L U a b = ∑ k ∈ A, ∑ m ∈ divisorsIoc k L U, a m * b (k / m) := by
  classical
  simp only [typeIISum, divisorsIoc, divBox]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- The Type I sum over `∅` is `0`. -/
@[simp, grind =]
theorem typeISum_empty (M : ℝ) (a : GaussianInt → ℂ) : typeISum ∅ M a = 0 := by simp [typeISum]

/-- The Type I sum over `{0}` is `0`. -/
@[simp, grind =]
theorem typeISum_singleton_zero (M : ℝ) (a : GaussianInt → ℂ) : typeISum {0} M a = 0 := by
  simp [typeISum]

/-- The Type I sum of the zero weight is `0`. -/
@[simp, grind =]
theorem typeISum_zero_right (A : Finset GaussianInt) (M : ℝ) : typeISum A M 0 = 0 := by
  simp [typeISum]

/-- The Type II sum over `∅` is `0`. -/
@[simp, grind =]
theorem typeIISum_empty (L U : ℝ) (a b : GaussianInt → ℂ) : typeIISum ∅ L U a b = 0 := by
  simp [typeIISum]

/-- The Type II sum over `{0}` is `0`. -/
@[simp, grind =]
theorem typeIISum_singleton_zero (L U : ℝ) (a b : GaussianInt → ℂ) :
    typeIISum {0} L U a b = 0 := by simp [typeIISum]

/-- The Type II sum with zero left weight is `0`. -/
@[simp, grind =]
theorem typeIISum_zero_mid (A : Finset GaussianInt) (L U : ℝ) (b : GaussianInt → ℂ) :
    typeIISum A L U 0 b = 0 := by simp [typeIISum]

/-- The Type II sum with zero right weight is `0`. -/
@[simp, grind =]
theorem typeIISum_zero_right (A : Finset GaussianInt) (L U : ℝ) (a : GaussianInt → ℂ) :
    typeIISum A L U a 0 = 0 := by simp [typeIISum]

/-- When `M < 1`, `typeISum A M a = 0`. -/
theorem typeISum_of_lt_one (A : Finset GaussianInt) {M : ℝ} (hM : M < 1) (a : GaussianInt → ℂ) :
    typeISum A M a = 0 := by
  rw [typeISum_eq_divisorsLe]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨hk0, hdvd, hmM⟩ := mem_divisorsLe.mp hm
  have hm0 : m ≠ 0 := fun h0 ↦ hk0 (zero_dvd_iff.mp (h0 ▸ hdvd))
  have hm1 : (1 : ℝ) ≤ (m.norm : ℝ) := by exact_mod_cast GaussianInt.norm_pos.mpr hm0
  linarith

/-- When `U ≤ L`, `typeIISum A L U a b = 0`. -/
theorem typeIISum_of_le (A : Finset GaussianInt) {L U : ℝ} (hLU : U ≤ L)
    (a b : GaussianInt → ℂ) : typeIISum A L U a b = 0 := by
  rw [typeIISum_eq_divisorsIoc]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨_, _, hL, hU⟩ := mem_divisorsIoc.mp hm
  linarith

/-- Additivity of `GaussianInt.typeISum`. -/
theorem typeISum_add (A : Finset GaussianInt) (M : ℝ) (a₁ a₂ : GaussianInt → ℂ) :
    typeISum A M (a₁ + a₂) = typeISum A M a₁ + typeISum A M a₂ := by
  simp [typeISum_eq_divisorsLe, Finset.sum_add_distrib]

/-- Scalar homogeneity of `GaussianInt.typeISum`. -/
theorem typeISum_smul (A : Finset GaussianInt) (M : ℝ) (c : ℂ) (a : GaussianInt → ℂ) :
    typeISum A M (fun m ↦ c * a m) = c * typeISum A M a := by
  simp [typeISum_eq_divisorsLe, Finset.mul_sum]

/-- Additivity of `GaussianInt.typeIISum` in the left weight. -/
theorem typeIISum_add_left (A : Finset GaussianInt) (L U : ℝ) (a₁ a₂ b : GaussianInt → ℂ) :
    typeIISum A L U (a₁ + a₂) b = typeIISum A L U a₁ b + typeIISum A L U a₂ b := by
  simp [typeIISum_eq_divisorsIoc, add_mul, Finset.sum_add_distrib]

/-- Additivity of `GaussianInt.typeIISum` in the right weight. -/
theorem typeIISum_add_right (A : Finset GaussianInt) (L U : ℝ) (a b₁ b₂ : GaussianInt → ℂ) :
    typeIISum A L U a (b₁ + b₂) = typeIISum A L U a b₁ + typeIISum A L U a b₂ := by
  simp [typeIISum_eq_divisorsIoc, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `GaussianInt.typeIISum` in the left weight. -/
theorem typeIISum_smul_left (A : Finset GaussianInt) (L U : ℝ) (c : ℂ)
    (a b : GaussianInt → ℂ) :
    typeIISum A L U (fun m ↦ c * a m) b = c * typeIISum A L U a b := by
  simp [typeIISum_eq_divisorsIoc, mul_assoc, Finset.mul_sum]

/-- Scalar homogeneity of `GaussianInt.typeIISum` in the right weight. -/
theorem typeIISum_smul_right (A : Finset GaussianInt) (L U : ℝ) (c : ℂ)
    (a b : GaussianInt → ℂ) :
    typeIISum A L U a (fun n ↦ c * b n) = c * typeIISum A L U a b := by
  simp [typeIISum_eq_divisorsIoc, mul_left_comm, Finset.mul_sum]

/-- Fiber reindexing of `GaussianInt.typeISum`: for `0 ∉ A` and `S` matching nonzero elements of
norm at most `M`, `typeISum A M a = ∑ m ∈ S, a m * #{k ∈ A | m ∣ k}`. -/
theorem typeISum_eq_sum_mul_card {A S : Finset GaussianInt} {M : ℝ}
    [DecidableRel (Dvd.dvd : GaussianInt → GaussianInt → Prop)]
    (hA0 : (0 : GaussianInt) ∉ A)
    (hS : ∀ m : GaussianInt, m ≠ 0 → (m ∈ S ↔ (m.norm : ℝ) ≤ M))
    (a : GaussianInt → ℂ) :
    typeISum A M a = ∑ m ∈ S, a m * ((A.filter (fun k ↦ m ∣ k)).card : ℂ) := by
  rw [typeISum_eq_divisorsLe]
  have hinner : ∀ k ∈ A, (∑ m ∈ divisorsLe k M, a m) = ∑ m ∈ S, if m ∣ k then a m else 0 := by
    intro k hk
    have hk0 : k ≠ 0 := fun h0 ↦ hA0 (h0 ▸ hk)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; rw [mem_divisorsLe, Finset.mem_filter]
    exact ⟨fun ⟨_, hd, hmM⟩ ↦ ⟨(hS m fun h0 ↦ hk0 (zero_dvd_iff.mp (h0 ▸ hd))).mpr hmM, hd⟩,
      fun ⟨hmS, hd⟩ ↦ ⟨hk0, hd, (hS m fun h0 ↦ hk0 (zero_dvd_iff.mp (h0 ▸ hd))).mp hmS⟩⟩
  calc ∑ k ∈ A, ∑ m ∈ divisorsLe k M, a m
      = ∑ k ∈ A, ∑ m ∈ S, if m ∣ k then a m else 0 := Finset.sum_congr rfl hinner
    _ = ∑ m ∈ S, ∑ k ∈ A, if m ∣ k then a m else 0 := Finset.sum_comm
    _ = ∑ m ∈ S, a m * ((A.filter (fun k ↦ m ∣ k)).card : ℂ) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Pair reindexing of `GaussianInt.typeISum`: for `0 ∉ A`,
`typeISum A M a = ∑ m ∈ S, ∑_{n, m * n ∈ A} a m`. -/
theorem typeISum_eq_sum_pairs {A S : Finset GaussianInt} {M : ℝ}
    (hA0 : (0 : GaussianInt) ∉ A)
    (hS : ∀ m : GaussianInt, m ≠ 0 → (m ∈ S ↔ (m.norm : ℝ) ≤ M))
    (a : GaussianInt → ℂ) :
    typeISum A M a =
      ∑ m ∈ S, ∑ _n ∈ (A.image (· / m)).filter (fun n ↦ m * n ∈ A), a m := by
  classical
  rw [typeISum_eq_sum_mul_card hA0 hS a]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hbij := dvd_mul_div_mem_bij (m := m) hA0
  have hcard :
      ((A.image (· / m)).filter (fun n ↦ m * n ∈ A)).card = (A.filter (fun k ↦ m ∣ k)).card :=
    (Finset.card_bij (fun k _ ↦ k / m) (fun _ hk ↦ Finset.mem_coe.mp (hbij.mapsTo hk))
      (fun _ hk₁ _ hk₂ heq ↦ hbij.injOn hk₁ hk₂ heq)
      (fun _ hn ↦ let ⟨k, hk, heq⟩ := hbij.surjOn hn; ⟨k, Finset.mem_coe.mp hk, heq⟩)).symm
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hcard]

/-- Pair reindexing of `GaussianInt.typeIISum`: for `0 ∉ A`,
`typeIISum A L U a b = ∑ m ∈ S, ∑_{n, m * n ∈ A} a m * b n`. -/
theorem typeIISum_eq_sum_pairs {A S : Finset GaussianInt} {L U : ℝ}
    (hA0 : (0 : GaussianInt) ∉ A)
    (hS : ∀ m : GaussianInt, m ≠ 0 → (m ∈ S ↔ L < (m.norm : ℝ) ∧ (m.norm : ℝ) ≤ U))
    (a b : GaussianInt → ℂ) :
    typeIISum A L U a b =
      ∑ m ∈ S, ∑ n ∈ (A.image (· / m)).filter (fun n ↦ m * n ∈ A), a m * b n := by
  classical
  rw [typeIISum_eq_divisorsIoc]
  have hinner : ∀ k ∈ A,
      (∑ m ∈ divisorsIoc k L U, a m * b (k / m)) =
        ∑ m ∈ S, if m ∣ k then a m * b (k / m) else 0 := by
    intro k hk
    have hk0 : k ≠ 0 := fun h0 ↦ hA0 (h0 ▸ hk)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; rw [mem_divisorsIoc, Finset.mem_filter]
    exact ⟨fun ⟨_, hd, hL, hU⟩ ↦
        ⟨(hS m fun h0 ↦ hk0 (zero_dvd_iff.mp (h0 ▸ hd))).mpr ⟨hL, hU⟩, hd⟩,
      fun ⟨hmS, hd⟩ ↦ by
        have hLU := (hS m fun h0 ↦ hk0 (zero_dvd_iff.mp (h0 ▸ hd))).mp hmS
        exact ⟨hk0, hd, hLU.1, hLU.2⟩⟩
  calc ∑ k ∈ A, ∑ m ∈ divisorsIoc k L U, a m * b (k / m)
      = ∑ k ∈ A, ∑ m ∈ S, if m ∣ k then a m * b (k / m) else 0 := Finset.sum_congr rfl hinner
    _ = ∑ m ∈ S, ∑ k ∈ A, if m ∣ k then a m * b (k / m) else 0 := Finset.sum_comm
    _ = ∑ m ∈ S, ∑ n ∈ (A.image (· / m)).filter (fun n ↦ m * n ∈ A), a m * b n := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hbij := dvd_mul_div_mem_bij (m := m) hA0
        rw [← Finset.sum_filter]
        exact Finset.sum_bij (fun k _ ↦ k / m) (fun _ hk ↦ Finset.mem_coe.mp (hbij.mapsTo hk))
          (fun _ hk₁ _ hk₂ heq ↦ hbij.injOn hk₁ hk₂ heq)
          (fun _ hn ↦ let ⟨k, hk, heq⟩ := hbij.surjOn hn; ⟨k, Finset.mem_coe.mp hk, heq⟩)
          (fun _ _ ↦ rfl)

/-! ### First-quadrant Gaussian primes -/

/-- A Gaussian prime normalized into the first quadrant `Re(p) > 0`, `Im(p) ≥ 0`. -/
def IsFirstQuadPrime (p : GaussianInt) : Prop :=
  Prime p ∧ 0 < p.re ∧ 0 ≤ p.im

/-- Unfolding characterization of `GaussianInt.IsFirstQuadPrime`. -/
@[simp, grind =]
theorem isFirstQuadPrime_iff {p : GaussianInt} :
    IsFirstQuadPrime p ↔ Prime p ∧ 0 < p.re ∧ 0 ≤ p.im := Iff.rfl

/-- Witness: `1 + i = ⟨1, 1⟩` is a first-quadrant Gaussian prime. -/
theorem isFirstQuadPrime_one_add_i : IsFirstQuadPrime ⟨1, 1⟩ :=
  ⟨prime_of_natPrime_norm (by decide), by decide, by decide⟩

/-- Non-tautology witness: `-1 - i = ⟨-1, -1⟩` is not a first-quadrant Gaussian prime. -/
theorem not_isFirstQuadPrime_neg_one_sub_i : ¬ IsFirstQuadPrime ⟨-1, -1⟩ := by
  intro h; have : (0 : ℤ) < (-1 : ℤ) := h.2.1; omega

/-- Satisfiability witness for `GaussianInt.IsFirstQuadPrime`. -/
theorem exists_isFirstQuadPrime : ∃ p : GaussianInt, IsFirstQuadPrime p :=
  ⟨⟨1, 1⟩, isFirstQuadPrime_one_add_i⟩

/-- Non-tautology witness for `GaussianInt.IsFirstQuadPrime`. -/
theorem exists_not_isFirstQuadPrime : ∃ p : GaussianInt, ¬ IsFirstQuadPrime p :=
  ⟨⟨-1, -1⟩, not_isFirstQuadPrime_neg_one_sub_i⟩

/-- Distinct first-quadrant Gaussian primes cannot divide each other. -/
theorem eq_of_isFirstQuadPrime_dvd {p q : GaussianInt}
    (hp : IsFirstQuadPrime p) (hq : IsFirstQuadPrime q) (hdvd : p ∣ q) : p = q := by
  rcases hdvd with ⟨u, rfl⟩
  have hu : IsUnit u := (hq.1.irreducible.isUnit_or_isUnit rfl).resolve_left hp.1.not_isUnit
  have hp_re := hp.2.1; have hp_im := hp.2.2; have hq_re := hq.2.1; have hq_im := hq.2.2
  rcases isUnit_iff_eq.mp hu with rfl | rfl | rfl | rfl
  · exact (mul_one p).symm
  · exfalso; simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_one, Zsqrtd.im_neg,
      Zsqrtd.im_one] at hq_re; omega
  · exfalso; simp only [Zsqrtd.re_mul] at hq_re; omega
  · exfalso; simp only [Zsqrtd.im_mul] at hq_im; omega

/-- Every Gaussian prime `p` has a unique associate `q` in the first quadrant (`Re(q) > 0`,
`Im(q) ≥ 0`). -/
theorem existsUnique_isFirstQuadPrime_associated {p : GaussianInt} (hp : Prime p) :
    ∃! q : GaussianInt, IsFirstQuadPrime q ∧ Associated p q := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hcoord : p.re ≠ 0 ∨ p.im ≠ 0 := by
    by_contra h; push Not at h; exact hp0 (by ext <;> [exact h.1; exact h.2])
  have hcases : (0 < p.re ∧ 0 ≤ p.im) ∨ (0 ≤ p.re ∧ p.im < 0) ∨
      (p.re < 0 ∧ p.im ≤ 0) ∨ (p.re ≤ 0 ∧ 0 < p.im) := by omega
  have hex : ∃ q : GaussianInt, IsFirstQuadPrime q ∧ Associated p q := by
    rcases hcases with h1 | h2 | h3 | h4
    · exact ⟨p, ⟨hp, h1⟩, Associated.refl p⟩
    · have hass : Associated p (p * ⟨0, 1⟩) := ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩, rfl⟩
      exact ⟨p * ⟨0, 1⟩,
        ⟨hass.prime hp, by simp only [Zsqrtd.re_mul]; omega,
          by simp only [Zsqrtd.im_mul]; omega⟩, hass⟩
    · have hass : Associated p (p * (-1)) := ⟨(-1 : GaussianIntˣ), by simp⟩
      exact ⟨p * (-1),
        ⟨hass.prime hp, by simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_one,
            Zsqrtd.im_neg, Zsqrtd.im_one]; omega,
          by simp only [Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.re_one, Zsqrtd.im_neg,
            Zsqrtd.im_one]; omega⟩, hass⟩
    · have hass : Associated p (p * ⟨0, -1⟩) := ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩, rfl⟩
      exact ⟨p * ⟨0, -1⟩,
        ⟨hass.prime hp, by simp only [Zsqrtd.re_mul]; omega,
          by simp only [Zsqrtd.im_mul]; omega⟩, hass⟩
  rcases hex with ⟨q, hq, hq_ass⟩
  exact ⟨q, ⟨hq, hq_ass⟩, fun q' ⟨hq', hq'_ass⟩ ↦
    eq_of_isFirstQuadPrime_dvd hq' hq (hq'_ass.symm.trans hq_ass).dvd⟩

/-- Finite set of all first-quadrant Gaussian primes with norm at most `z`. -/
noncomputable def firstQuadPrimesLe (z : ℝ) : Finset GaussianInt := by
  classical
  exact (((Finset.Icc (1 : ℤ) ⌊z⌋₊) ×ˢ (Finset.Icc (0 : ℤ) ⌊z⌋₊)).image
    (fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : GaussianInt))).filter
    (fun p ↦ IsFirstQuadPrime p ∧ (p.norm : ℝ) ≤ z)

/-- Membership characterization for `GaussianInt.firstQuadPrimesLe`. -/
@[simp, grind =]
theorem mem_firstQuadPrimesLe {z : ℝ} {p : GaussianInt} :
    p ∈ firstQuadPrimesLe z ↔ IsFirstQuadPrime p ∧ (p.norm : ℝ) ≤ z := by
  classical
  rw [firstQuadPrimesLe, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hp, hpz⟩
  have hre : 1 ≤ p.re ∧ p.re ≤ (⌊z⌋₊ : ℤ) := by
    have hp1 : 1 ≤ p.re := hp.2.1
    have hre_le : (p.re : ℝ) ≤ z := by
      have : (p.re : ℤ) ≤ p.norm := by rw [norm_eq_sq_add_sq]; nlinarith [sq_nonneg p.im]
      exact (Int.cast_le.mpr this).trans hpz
    have htoNat : p.re.toNat ≤ ⌊z⌋₊ := Nat.le_floor (by
      rwa [show (p.re.toNat : ℝ) = ((p.re.toNat : ℤ) : ℝ) from rfl,
        Int.toNat_of_nonneg (by omega)])
    exact ⟨hp1, by omega⟩
  have him : 0 ≤ p.im ∧ p.im ≤ (⌊z⌋₊ : ℤ) := by
    have him0 : 0 ≤ p.im := hp.2.2
    have him_le : (p.im : ℝ) ≤ z := by
      have hsq := abs_le_sq_int p.im
      rw [abs_of_nonneg him0] at hsq
      have : (p.im : ℤ) ≤ p.norm := by rw [norm_eq_sq_add_sq]; linarith [sq_nonneg p.re]
      exact (Int.cast_le.mpr this).trans hpz
    have htoNat : p.im.toNat ≤ ⌊z⌋₊ := Nat.le_floor (by
      rwa [show (p.im.toNat : ℝ) = ((p.im.toNat : ℤ) : ℝ) from rfl, Int.toNat_of_nonneg him0])
    exact ⟨him0, by omega⟩
  exact Finset.mem_image.mpr ⟨(p.re, p.im),
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hre, Finset.mem_Icc.mpr him⟩, rfl⟩

/-- For `z < 2`, `firstQuadPrimesLe z = ∅`. -/
theorem firstQuadPrimesLe_eq_empty_of_lt_two {z : ℝ} (hz : z < 2) :
    firstQuadPrimesLe z = ∅ := by
  ext p; simp only [mem_firstQuadPrimesLe, Finset.notMem_empty, iff_false, not_and]
  intro hp hpz
  have hp2 : (2 : ℝ) ≤ (p.norm : ℝ) := by exact_mod_cast two_le_norm_of_prime hp.1
  linarith

/-- Linear cardinality bound `((firstQuadPrimesLe z).card : ℝ) ≤ 2 * z` for all `z ≥ 0`. -/
theorem card_firstQuadPrimesLe_le {z : ℝ} (hz : 0 ≤ z) :
    ((firstQuadPrimesLe z).card : ℝ) ≤ 2 * z := by
  set K : ℕ := ⌊Real.sqrt z⌋₊
  have hcard : (firstQuadPrimesLe z).card ≤ K * (K + 1) := by
    have hinj : (firstQuadPrimesLe z).card ≤
        (Finset.Icc (1 : ℤ) K ×ˢ Finset.Icc (0 : ℤ) K).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.re, p.im)) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ heq ↦ by
          ext <;> [exact congr_arg Prod.fst heq; exact congr_arg Prod.snd heq])
      rw [Finset.mem_coe, mem_firstQuadPrimesLe] at hp
      have hre_sq : (p.re : ℝ) ^ 2 ≤ z := by
        have h : (p.re : ℤ) ^ 2 ≤ p.norm := by rw [norm_eq_sq_add_sq]; linarith [sq_nonneg p.im]
        exact le_trans (by exact_mod_cast h) hp.2
      have him_sq : (p.im : ℝ) ^ 2 ≤ z := by
        have h : (p.im : ℤ) ^ 2 ≤ p.norm := by rw [norm_eq_sq_add_sq]; linarith [sq_nonneg p.re]
        exact le_trans (by exact_mod_cast h) hp.2
      have hre_nat : p.re.toNat ≤ K := Nat.le_floor (Real.le_sqrt_of_sq_le (by
        rwa [show (p.re.toNat : ℝ) = ((p.re.toNat : ℤ) : ℝ) from rfl,
          Int.toNat_of_nonneg hp.1.2.1.le]))
      have him_nat : p.im.toNat ≤ K := Nat.le_floor (Real.le_sqrt_of_sq_le (by
        rwa [show (p.im.toNat : ℝ) = ((p.im.toNat : ℤ) : ℝ) from rfl,
          Int.toNat_of_nonneg hp.1.2.2]))
      have hre_le : p.re ≤ (K : ℤ) :=
        (Int.toNat_of_nonneg hp.1.2.1.le).symm.trans_le (Int.ofNat_le.mpr hre_nat)
      have him_le : p.im ≤ (K : ℤ) :=
        (Int.toNat_of_nonneg hp.1.2.2).symm.trans_le (Int.ofNat_le.mpr him_nat)
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.1.2.1, hre_le⟩, Finset.mem_Icc.mpr ⟨hp.1.2.2, him_le⟩⟩)
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hinj
    rwa [show ((K : ℤ) + 1 - 1).toNat = K by omega,
      show ((K : ℤ) + 1 - 0).toNat = K + 1 by omega] at hinj
  have hK_sq : (K : ℝ) ^ 2 ≤ z :=
    (pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (Real.sqrt_nonneg z)) 2).trans_eq
      (Real.sq_sqrt hz)
  have hK_le : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
    exact_mod_cast (by simpa [sq] using Nat.le_mul_self K : K ≤ K ^ 2)
  calc ((firstQuadPrimesLe z).card : ℝ) ≤ ((K * (K + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (K : ℝ) ^ 2 + (K : ℝ) := by push_cast; ring
    _ ≤ 2 * (K : ℝ) ^ 2 := by linarith
    _ ≤ 2 * z := by linarith

/-- Sifting by all Gaussian primes of norm at most `z` agrees with sifting by
`firstQuadPrimesLe z`. -/
theorem siftedFinset_primes_eq_siftedFinset_firstQuadPrimesLe (A : Finset GaussianInt) (z : ℝ) :
    siftedFinset A {p : GaussianInt | Prime p} z =
      siftedFinset A (firstQuadPrimesLe z : Set GaussianInt) z := by
  ext n
  simp only [mem_siftedFinset, Set.mem_ofPred_eq, Finset.mem_coe, mem_firstQuadPrimesLe,
    and_congr_right_iff]
  intro _
  refine ⟨fun h p ⟨hp, _⟩ _ hpz ↦ h p hp.1 hp.1 hpz, fun h p hp _ hpz ↦ ?_⟩
  obtain ⟨q, ⟨hq, hqp⟩, _⟩ := existsUnique_isFirstQuadPrime_associated hp
  have hqn : q.norm = p.norm := Zsqrtd.norm_eq_of_associated (by decide) hqp.symm
  have hndvd : ¬ (q ∣ n) := h q ⟨hq, hqn ▸ hpz⟩ hq.1 (hqn ▸ hpz)
  exact mt hqp.dvd_iff_dvd_left.mp hndvd

/-- `siftCountPrimes A z` equals `siftCount A (firstQuadPrimesLe z) z`. -/
theorem siftCountPrimes_eq_siftCount_firstQuadPrimesLe (A : Finset GaussianInt) (z : ℝ) :
    siftCountPrimes A z = siftCount A (firstQuadPrimesLe z : Set GaussianInt) z := by
  rw [siftCountPrimes_def, siftCount_def, siftCount_def,
    siftedFinset_primes_eq_siftedFinset_firstQuadPrimesLe]

end GaussianInt
