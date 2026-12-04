module

public import PaperLib.NumberTheory.Prime.CongruentPrimeStrings.Basic

import PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift
import PaperLib.NumberTheory.CongruentPrimes.ProgressionClusters
import Mathlib.Data.Nat.Count
import Mathlib.RingTheory.Int.Basic

/-!
# Maynard's Bounded-Gap Congruent Prime Strings Theorem and Shiu's Theorem

This module proves the Maynard--Banks--Freiberg--Turnage-Butterbaugh theorem on bounded-gap
strings of consecutive congruent primes (`PaperLib.Nat.maynard_bounded_gap_congruent_primes`)
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) from
`PaperLib.NumberTheory.CongruentPrimes.ProgressionClusters`
(`Nat.maynard_tao_admissible_prime_clusters_modEq`) and
`PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift`
(`Nat.exists_admissible_mul_finset_zero_mem`, `Nat.exists_bftb_composite_sieve_modulus`), and
derives Shiu's theorem on arbitrary-length strings of consecutive congruent primes together with its
arithmetic-progression realizations.

Elementary base cases (`q = 1`, `q = 2`, `k = 1`) and hypothesis-sharpness counterexamples
(necessity of coprimality and `0 < q`) are proved under standard Lean axioms in
`PaperLib.NumberTheory.Prime.CongruentPrimeStrings.Basic`.

## Main declarations

- `PaperLib.Nat.maynard_bounded_gap_congruent_primes`: bounded-gap existence of `k ≥ 1`
  consecutive primes congruent to `a` modulo `q` (Maynard 2016;
  Banks--Freiberg--Turnage-Butterbaugh 2015), proved unconditionally under standard Lean axioms.
- `PaperLib.Nat.shiu_congruent_primes`: Shiu's theorem (2000) for all `k ≥ 0` and `N ≥ 0`.
- `PaperLib.Nat.exists_isCongruentPrimeString`: unbounded existence of a congruent prime string of
  arbitrary length `k`.
- `PaperLib.Nat.shiu_consecutive_primes_mem_ap`: `k` consecutive primes past `N` all lying in the
  primitive arithmetic progression `A * m + B` (`B < A`, `A.Coprime B`).
- `PaperLib.Nat.maynard_consecutive_primes_mem_ap`: bounded-gap `k ≥ 1` consecutive primes all
  lying in `A * m + B`.
-/

public section

namespace PaperLib.Nat

section MaynardTheorem

/-- **Bounded-gap congruent prime strings theorem** (J. Maynard, *Dense clusters of primes in
subsets*, Compositio Math. 152 (2016), 1517–1554; W. D. Banks, T. Freiberg, and C. L.
Turnage-Butterbaugh, *Consecutive primes in tuples*, Acta Arith. 167 (2015), 261–266): for every
modulus `q > 0`, integer residue `a` coprime to `q`, and length `k ≥ 1`, there exists an absolute
gap bound `B : ℕ` (depending on `q`, `a`, and `k`) such that for every index threshold `N : ℕ`,
there is an index `ℓ ≥ N` with `p_{ℓ + (k - 1)} - p_ℓ ≤ B` and `p_ℓ, ..., p_{ℓ + k - 1}` all
congruent to `a` modulo `q`. Proved unconditionally under standard Lean axioms. -/
theorem maynard_bounded_gap_congruent_primes
    {q : ℕ} (hq : 0 < q) {a : ℤ} (hcop : IsCoprime a (q : ℤ))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ ℓ : ℕ, N ≤ ℓ ∧
      Nat.nth Nat.Prime (ℓ + (k - 1)) - Nat.nth Nat.Prime ℓ ≤ B ∧
      IsCongruentPrimeString q a ℓ k := by
  by_cases hk1 : k = 1
  · subst hk1
    exact maynard_bounded_gap_congruent_primes_one hq hcop
  have hk2 : 2 ≤ k := by omega
  let a₀ : ℕ := (a % (q : ℤ)).toNat
  have ha₀_eq : (a₀ : ℤ) = a % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (by omega : (q : ℤ) ≠ 0))
  have ha₀_mod : (a₀ : ℤ) ≡ a [ZMOD (q : ℤ)] := by
    rw [ha₀_eq]
    exact Int.mod_modEq a (q : ℤ)
  have ha₀_cop : a₀.Coprime q := by
    obtain ⟨u, v, huv⟩ := hcop
    have hdiv : (q : ℤ) * (a / (q : ℤ)) + a % (q : ℤ) = a := Int.mul_ediv_add_emod a (q : ℤ)
    have hcopZ : IsCoprime (a₀ : ℤ) (q : ℤ) := by
      refine ⟨u, u * (a / (q : ℤ)) + v, ?_⟩
      rw [ha₀_eq]
      calc u * (a % (q : ℤ)) + (u * (a / (q : ℤ)) + v) * (q : ℤ)
          = u * ((q : ℤ) * (a / (q : ℤ)) + a % (q : ℤ)) + v * (q : ℤ) := by ring
        _ = u * a + v * (q : ℤ) := by rw [hdiv]
        _ = 1 := huv
    simpa [Int.isCoprime_iff_nat_coprime] using hcopZ
  obtain ⟨K, hkK, hMT⟩ := Nat.maynard_tao_admissible_prime_clusters_modEq k
  have hK2 : 2 ≤ K := le_trans hk2 hkK
  obtain ⟨H, hHcard, hadm, h0H, hdvdH⟩ := Nat.exists_admissible_mul_finset_zero_mem hq hK2
  have hH2 : 2 ≤ H.card := hHcard ▸ hK2
  obtain ⟨W₀, b₀, P_max, hW₀, hqW₀, hb₀a, hb₀cop, hcomp⟩ :=
    Nat.exists_bftb_composite_sieve_modulus hq ha₀_cop h0H hH2 hdvdH
  let B : ℕ := H.max' ⟨0, h0H⟩
  have hnth_inj : Function.Injective (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have hcount_nth : ∀ m : ℕ, Nat.count Nat.Prime (Nat.nth Nat.Prime m) = m := fun m ↦
    hnth_inj (Nat.nth_count (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m))
  refine ⟨B, fun N ↦ ?_⟩
  let M_thr : ℕ := max (Nat.nth Nat.Prime N + 1) P_max
  obtain ⟨x, hxM, hxb₀, hprime_card⟩ := hMT H hHcard hadm hW₀ hb₀cop M_thr
  have hx_gt_N : Nat.nth Nat.Prime N < x :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hxM)
  have hx_ge_P : P_max ≤ x := (le_max_right _ _).trans hxM
  let P_x : Finset ℕ := (Finset.Icc x (x + B)).filter Nat.Prime
  have himg_sub : (H.filter (fun h ↦ (x + h).Prime)).image (x + ·) ⊆ P_x := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hhH, hxh_pr⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right x h, Nat.add_le_add_left (H.le_max' h hhH) x⟩,
        hxh_pr⟩
  have hk_Px : k ≤ P_x.card := by
    calc k ≤ (H.filter (fun h ↦ (x + h).Prime)).card := hprime_card
      _ = ((H.filter (fun h ↦ (x + h).Prime)).image (x + ·)).card :=
          (Finset.card_image_of_injective _ (fun _ _ heq ↦ Nat.add_left_cancel heq)).symm
      _ ≤ P_x.card := Finset.card_le_card himg_sub
  have hy_zmod : ∀ y ∈ P_x, (y : ℤ) ≡ a [ZMOD (q : ℤ)] := by
    intro y hy
    obtain ⟨hy_Icc, hy_pr⟩ := Finset.mem_filter.mp hy
    have hyx_H : y - x ∈ H := hcomp hx_ge_P hxb₀ hy_Icc hy_pr
    have hyx_mod : y - x ≡ 0 [MOD q] := by
      rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd (hdvdH (y - x) hyx_H), Nat.zero_mod]
    have hy_mod : y ≡ a₀ [MOD q] := by
      calc y = x + (y - x) := (Nat.add_sub_of_le (Finset.mem_Icc.mp hy_Icc).1).symm
        _ ≡ a₀ + 0 [MOD q] := ((hxb₀.of_dvd hqW₀).trans hb₀a).add hyx_mod
        _ = a₀ := Nat.add_zero a₀
    exact (Int.natCast_modEq_iff.mpr hy_mod).trans ha₀_mod
  let ℓ : ℕ := Nat.count Nat.Prime x
  have hN_le : N ≤ ℓ := by
    dsimp only [ℓ]
    rw [← hcount_nth N, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hx_gt_N.le))
  have hmem_Px : ∀ j < k, Nat.nth Nat.Prime (ℓ + j) ∈ P_x := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_,
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (ℓ + j)⟩
    set q_j := Nat.nth Nat.Prime (ℓ + j)
    have hq_j_pr : q_j.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (ℓ + j)
    have hcnt_qj : Nat.count Nat.Prime q_j = ℓ + j := hcount_nth (ℓ + j)
    refine ⟨?_, ?_⟩
    · by_contra! hlt_x
      have hsub : insert q_j ((Finset.range q_j).filter Nat.Prime) ⊆
          (Finset.range x).filter Nat.Prime := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu_r
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_x, hq_j_pr⟩
        · obtain ⟨hu_lt, hu_pr⟩ := Finset.mem_filter.mp hu_r
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hu_lt).trans hlt_x), hu_pr⟩
      have hnotMem : q_j ∉ (Finset.range q_j).filter Nat.Prime := fun hm ↦
        (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).false
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotMem, ← Nat.count_eq_card_filter_range,
        ← Nat.count_eq_card_filter_range, hcnt_qj] at hcard_le
      change ℓ + j + 1 ≤ ℓ at hcard_le
      omega
    · by_contra! hgt_max
      have hdisj : Disjoint ((Finset.range x).filter Nat.Prime) P_x :=
        Finset.disjoint_left.mpr fun u hu_r hu_P ↦ by
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hu_r).1
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu_P).1).1
          omega
      have hsub : (Finset.range x).filter Nat.Prime ∪ P_x ⊆
          (Finset.range q_j).filter Nat.Prime := by
        intro u hu
        rcases Finset.mem_union.mp hu with hu_r | hu_P
        · obtain ⟨hu_lt, hu_pr⟩ := Finset.mem_filter.mp hu_r
          have hlt_qj : u < q_j := lt_trans (Finset.mem_range.mp hu_lt)
            (lt_of_le_of_lt (Nat.le_add_right x B) hgt_max)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_qj, hu_pr⟩
        · obtain ⟨hu_Icc, hu_pr⟩ := Finset.mem_filter.mp hu_P
          have hlt_qj : u < q_j := lt_of_le_of_lt (Finset.mem_Icc.mp hu_Icc).2 hgt_max
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_qj, hu_pr⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, ← Nat.count_eq_card_filter_range,
        ← Nat.count_eq_card_filter_range, hcnt_qj] at hcard_le
      change ℓ + P_x.card ≤ ℓ + j at hcard_le
      omega
  have hlo : x ≤ Nat.nth Nat.Prime ℓ := by
    have h0 := hmem_Px 0 hk
    rw [Nat.add_zero] at h0
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h0).1).1
  have hhi : Nat.nth Nat.Prime (ℓ + (k - 1)) ≤ x + B :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem_Px (k - 1) (by omega))).1).2
  refine ⟨ℓ, hN_le, by omega, ?_⟩
  rw [isCongruentPrimeString_iff]
  exact fun j hj ↦ hy_zmod _ (hmem_Px j hj)

end MaynardTheorem

section Corollaries

private lemma eq_mul_add_of_modEq {A B p : ℕ} (hBA : B < A)
    (hmod : (p : ℤ) ≡ (B : ℤ) [ZMOD (A : ℤ)]) :
    ∃ m : ℕ, p = A * m + B := by
  have hnat : p ≡ B [MOD A] := Int.natCast_modEq_iff.mp hmod
  have hrem : p % A = B := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hBA] at hnat
    exact hnat
  refine ⟨p / A, ?_⟩
  have hdiv := Nat.div_add_mod p A
  omega

/-- **Shiu's theorem on strings of congruent primes** (D. K. L. Shiu, *Strings of congruent
primes*, J. Lond. Math. Soc. (2) 61 (2000), 359–373): for every modulus `q > 0`, integer residue
`a` coprime to `q`, string length `k : ℕ`, and index threshold `N : ℕ`, there exists `ℓ ≥ N` such
that the `k` consecutive primes `p_ℓ, ..., p_{ℓ + k - 1}` are all congruent to `a` modulo `q`. -/
theorem shiu_congruent_primes {q : ℕ} (hq : 0 < q) {a : ℤ} (hcop : IsCoprime a (q : ℤ))
    (k N : ℕ) : ∃ ℓ : ℕ, N ≤ ℓ ∧ IsCongruentPrimeString q a ℓ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨N, le_rfl, IsCongruentPrimeString.zero q a N⟩
  · obtain ⟨B, hB⟩ := maynard_bounded_gap_congruent_primes hq hcop hk
    obtain ⟨ℓ, hℓN, -, hstr⟩ := hB N
    exact ⟨ℓ, hℓN, hstr⟩

/-- Unbounded existence of a congruent prime string of any length `k : ℕ` for any modulus `q > 0`
and integer residue `a` coprime to `q`. -/
theorem exists_isCongruentPrimeString {q : ℕ} (hq : 0 < q)
    {a : ℤ} (hcop : IsCoprime a (q : ℤ)) (k : ℕ) :
    ∃ ℓ : ℕ, IsCongruentPrimeString q a ℓ k := by
  obtain ⟨ℓ, -, hℓ⟩ := shiu_congruent_primes hq hcop k 0
  exact ⟨ℓ, hℓ⟩

/-- Shiu's theorem in primitive arithmetic progression form: for `A > 0`, `B < A` with
`A.Coprime B`, and arbitrary `k, N : ℕ`, there exist `k` consecutive primes starting at index
`ℓ ≥ N` each of the form `A * m + B` for some `m : ℕ`. -/
theorem shiu_consecutive_primes_mem_ap {A B : ℕ} (hA : 0 < A) (hcop : A.Coprime B)
    (hBA : B < A) (k N : ℕ) :
    ∃ ℓ : ℕ, N ≤ ℓ ∧ ∀ j : ℕ, j < k → ∃ m : ℕ, Nat.nth Nat.Prime (ℓ + j) = A * m + B := by
  have hcopZ : IsCoprime (B : ℤ) (A : ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime] using hcop.symm
  obtain ⟨ℓ, hℓN, hstr⟩ := shiu_congruent_primes hA hcopZ k N
  exact ⟨ℓ, hℓN, fun j hj ↦ eq_mul_add_of_modEq hBA (hstr.eq_mod hj)⟩

/-- Bounded-gap congruent prime strings in primitive arithmetic progression form: for `A > 0`,
`B < A` with `A.Coprime B`, and `k ≥ 1`, there exists `C : ℕ` such that arbitrarily far along the
primes there are `k` consecutive primes spanning an interval of length at most `C` and all lying
in `A * m + B`. -/
theorem maynard_consecutive_primes_mem_ap {A B : ℕ} (hA : 0 < A) (hcop : A.Coprime B)
    (hBA : B < A) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ ℓ : ℕ, N ≤ ℓ ∧
      Nat.nth Nat.Prime (ℓ + (k - 1)) - Nat.nth Nat.Prime ℓ ≤ C ∧
      ∀ j : ℕ, j < k → ∃ m : ℕ, Nat.nth Nat.Prime (ℓ + j) = A * m + B := by
  have hcopZ : IsCoprime (B : ℤ) (A : ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime] using hcop.symm
  obtain ⟨C, hC⟩ := maynard_bounded_gap_congruent_primes hA hcopZ hk
  refine ⟨C, fun N ↦ ?_⟩
  obtain ⟨ℓ, hℓN, hgap, hstr⟩ := hC N
  exact ⟨ℓ, hℓN, hgap, fun j hj ↦ eq_mul_add_of_modEq hBA (hstr.eq_mod hj)⟩

end Corollaries

end PaperLib.Nat
