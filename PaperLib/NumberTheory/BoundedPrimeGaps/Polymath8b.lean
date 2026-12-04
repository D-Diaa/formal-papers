module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.BoundedPrimeGaps.Basic
public import PaperLib.NumberTheory.BoundedPrimeGaps.ElliottHalberstam

import PaperLib.NumberTheory.BoundedPrimeGaps.MaynardProgressionSieve
import PaperLib.NumberTheory.BoundedPrimeGaps.NumberFieldAdmissible
import PaperLib.NumberTheory.NumberField.PrimeClustersPillar

/-!
# Polymath8b Quantitative Prime Clusters, Bounded Prime Gaps, and Conditional Refinements

This module records the quantitative `k = 50` unconditional, `k = 5` (under
`ElliottHalberstamConjecture`), and `k = 3` (under `GeneralizedElliottHalberstamConjecture`)
bounded-prime-gap results of Maynard (2015) and Polymath8b (2014) on `Finset.IsPrimeAdmissible`,
together with their monotone-cardinality and bounded-gap consequences (`246`, `12`, `6`) and
unmarked witnesses and sharpness bounds under standard Lean axioms:

* **Explicit narrow admissible tuples (`Nat.polymath8bTuple50`, `{0, 2, 6, 8, 12}`, `{0, 2, 6}`)**:
  concrete prime-admissible sets of cardinalities `50`, `5`, and `3` with diameters `246`, `12`,
  and `6`, verified unconditionally from standard Lean axioms.
* **Unmarked sharpness and gap obstructions (standard Lean axioms)**: unconditional lower bound
  `2 ≤ q - p` for odd primes `3 ≤ p < q` (`Nat.not_prime_gap_le_one`), non-admissibility and
  `3`-prime failure of `{0, 2, 4}` (`Nat.not_isPrimeAdmissible_zero_two_four`,
  `Nat.not_prime_clusters_three_zero_two_four`), and failure of `2`-prime clusters for sets of
  cardinality at most `1` (`Nat.not_prime_clusters_two_of_card_le_one`).
* **Maynard `k = 5` conditional prime clusters (proved from standard Lean axioms)**:
  * `Nat.maynard_prime_clusters_five`: `k = 5` prime clusters assuming
    `ElliottHalberstamConjecture` (Maynard 2015, Theorem 1.3; Polymath8b 2014, Theorem 1.4(ii)),
    proved unconditionally from standard Lean axioms via
    `Nat.prime_clusters_five_of_hasPrimeDistributionLevel` at level `40005 / 40006 < 1`, yielding
    `Nat.maynard_prime_clusters_five_ge` and `Nat.maynard_prime_gap_le_12`.
* **Polymath8b `k = 50` specialization and `k = 3` `megatheorem` pillar with
  `@[megatheorem_corollary]` consequences**:
  * `Nat.polymath8b_prime_clusters_fifty`: unconditional `k = 50` prime clusters (Polymath8b 2014,
    Theorem 1.4(i)), derived as a `@[megatheorem_corollary]` by specializing
    `PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty` to `K = ℚ`,
    yielding `Nat.polymath8b_prime_gap_le_246`.
  * `Nat.polymath8b_prime_clusters_three`: `k = 3` prime clusters assuming
    `GeneralizedElliottHalberstamConjecture` (Polymath8b 2014, Theorem 1.4(iii)), yielding
    `Nat.polymath8b_prime_gap_le_6`.

## Main declarations

* `Nat.polymath8bTuple50`, `Nat.polymath8bTuple50_card`,
  `Nat.isPrimeAdmissible_polymath8bTuple50`: explicit `50`-element admissible tuple of diameter
  `246` (`Engelsma` / Polymath8b 2014).
* `Nat.isPrimeAdmissible_five_zero_two_six_eight_twelve`,
  `Nat.isPrimeAdmissible_three_zero_two_six`: explicit admissible `5`-tuple and `3`-tuple of
  diameters `12` and `6`.
* `Nat.not_prime_gap_le_one`, `Nat.not_isPrimeAdmissible_zero_two_four`,
  `Nat.not_prime_clusters_three_zero_two_four`, `Nat.not_prime_clusters_two_of_card_le_one`:
  unmarked base and hypothesis-sharpness results from standard Lean axioms.
* `Nat.maynard_prime_clusters_five`, `Nat.maynard_prime_clusters_five_ge`,
  `Nat.maynard_prime_gap_le_12`: Maynard `k = 5` conditional prime clusters and prime gaps `≤ 12`
  proved from standard Lean axioms.
* `Nat.polymath8b_prime_clusters_fifty`: `@[megatheorem_corollary]` specialization of
  `PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty` at `K = ℚ`, with
  `@[megatheorem_corollary]` consequences `Nat.polymath8b_prime_clusters_fifty_ge` and
  `Nat.polymath8b_prime_gap_le_246`.
* `Nat.polymath8b_prime_clusters_three`: canonical Polymath8b `k = 3` conditional `megatheorem`,
  with `@[megatheorem_corollary]` consequences `Nat.polymath8b_prime_clusters_three_ge` and
  `Nat.polymath8b_prime_gap_le_6`.
-/

public section

namespace Nat

/-! ### 1. Explicit Admissible Tuples and Unmarked Sharpness Obstructions -/

/-- The explicit `50`-element prime-admissible tuple `{0, 2, ..., 246}` of diameter `246`
used in Polymath8b (2014) to obtain prime gaps at most `246`. -/
@[expose] def polymath8bTuple50 : Finset ℕ :=
  {0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 72, 78, 86, 90, 96, 98, 102, 110,
   116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 176, 180, 182, 186, 188, 198, 200, 210,
   212, 216, 218, 230, 240, 242, 246}

/-- Exact cardinality `50` of `Nat.polymath8bTuple50`. -/
theorem polymath8bTuple50_card : polymath8bTuple50.card = 50 := by decide

private lemma isPrimeAdmissible_of_avoid_list (H : Finset ℕ) (L : List (ℕ × ℕ))
    (hcov : ∀ p ∈ Finset.Icc 2 H.card, p.Prime → ∃ pr ∈ L, pr.1 = p)
    (hav : ∀ pr ∈ L, pr.2 < pr.1 ∧ ∀ h ∈ H, h % pr.1 ≠ pr.2) :
    H.IsPrimeAdmissible := by
  rw [Finset.isPrimeAdmissible_iff_le_card]
  intro p hp hp_prime
  obtain ⟨pr, hmem, rfl⟩ := hcov p hp hp_prime
  obtain ⟨hr_lt, hne⟩ := hav pr hmem
  have hsub : H.image (· % pr.1) ⊆ (Finset.range pr.1).erase pr.2 := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨hne h hh, Finset.mem_range.mpr (Nat.mod_lt h hp_prime.pos)⟩
  calc (H.image (· % pr.1)).card
      ≤ ((Finset.range pr.1).erase pr.2).card := Finset.card_le_card hsub
    _ = pr.1 - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hr_lt), Finset.card_range]
    _ < pr.1 := Nat.sub_lt hp_prime.pos zero_lt_one

/-- Unconditional verification (via avoided residue classes modulo all primes `p ≤ 50`) that
`Nat.polymath8bTuple50` is prime-admissible. -/
theorem isPrimeAdmissible_polymath8bTuple50 : polymath8bTuple50.IsPrimeAdmissible := by
  refine isPrimeAdmissible_of_avoid_list polymath8bTuple50
    [(2, 1), (3, 1), (5, 4), (7, 3), (11, 5), (13, 1), (17, 7), (19, 16), (23, 22), (29, 5),
     (31, 15), (37, 7), (41, 3), (43, 21), (47, 13)] ?_ ?_
  · rw [polymath8bTuple50_card]; decide
  · decide

/-- The `5`-element tuple `{0, 2, 6, 8, 12}` of diameter `12` is prime-admissible. -/
theorem isPrimeAdmissible_five_zero_two_six_eight_twelve :
    ({0, 2, 6, 8, 12} : Finset ℕ).IsPrimeAdmissible := by
  decide

/-- The `3`-element tuple `{0, 2, 6}` of diameter `6` is prime-admissible. -/
theorem isPrimeAdmissible_three_zero_two_six : ({0, 2, 6} : Finset ℕ).IsPrimeAdmissible := by
  decide

/-- Gap sharpness above `2`: consecutive primes `3 ≤ p < q` always satisfy `p + 2 ≤ q`, so
bounded prime gaps cannot hold with diameter `≤ 1`. -/
theorem not_prime_gap_le_one {p q : ℕ} (hp3 : 3 ≤ p) (hpq : p < q)
    (hp : p.Prime) (hq : q.Prime) : p + 2 ≤ q := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  omega

/-- The `3`-element tuple `{0, 2, 4}` covers all residues modulo `3` and is not prime-admissible,
explaining why `6` is the minimal diameter of a prime-admissible `3`-tuple. -/
theorem not_isPrimeAdmissible_zero_two_four : ¬ ({0, 2, 4} : Finset ℕ).IsPrimeAdmissible := by
  decide

/-- Consequence of local congruence obstruction: `n + {0, 2, 4}` cannot consist of three primes for
arbitrarily large `n`. -/
theorem not_prime_clusters_three_zero_two_four :
    ¬ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      3 ≤ (({0, 2, 4} : Finset ℕ).filter (fun h ↦ Nat.Prime (n + h))).card := by
  have hnot := not_prime_clusters_card_of_not_isPrimeAdmissible not_isPrimeAdmissible_zero_two_four
  simpa only [show ({0, 2, 4} : Finset ℕ).card = 3 by decide] using hnot

/-- Cardinality sharpness: no `Finset ℕ` with `H.card ≤ 1` can yield `2` primes in `n + H`. -/
theorem not_prime_clusters_two_of_card_le_one {H : Finset ℕ} (hcard : H.card ≤ 1) :
    ¬ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card :=
  not_prime_clusters_of_card_lt (by omega)

/-! ### 2. Polymath8b Quantitative Pillars and Bounded Prime Gaps -/

/-- **Polymath8b `k = 50` Prime Clusters Theorem** (Polymath8b 2014, Theorem 1.4(i)): for every
prime-admissible `H : Finset ℕ` with `H.card = 50` and every `N : ℕ`, there exists `n ≥ N` such
that at least two elements of `{n + h | h ∈ H}` are prime. Derived by specializing
`PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty` to `K = ℚ`. -/
@[megatheorem_corollary]
theorem polymath8b_prime_clusters_fifty (H : Finset ℕ) (hcard : H.card = 50)
    (hadm : H.IsPrimeAdmissible) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  classical
  have hinj : Function.Injective (Nat.cast : ℕ → NumberField.RingOfIntegers ℚ) :=
    fun a b hab ↦ Nat.cast_injective (R := ℚ)
      (by simpa using congrArg (algebraMap (NumberField.RingOfIntegers ℚ) ℚ) hab)
  let H_Q : Finset (NumberField.RingOfIntegers ℚ) := H.image Nat.cast
  have hcard_Q : H_Q.card = 50 := (Finset.card_image_of_injective H hinj).trans hcard
  have hadm_Q : NumberField.RingOfIntegers.IsIdealAdmissible H_Q :=
    NumberField.RingOfIntegers.isIdealAdmissible_natCast_of_isPrimeAdmissible hadm
  obtain ⟨α, htr, _, hfilt⟩ :=
    PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty ℚ hcard_Q hadm_Q N
  let e : NumberField.RingOfIntegers ℚ ≃ₐ[ℤ] ℤ :=
    AlgEquiv.ofRingEquiv (f := Rat.ringOfIntegersEquiv) fun z ↦ by simp
  have htr_eq : Algebra.trace ℤ (NumberField.RingOfIntegers ℚ) α = e α := by
    rw [← Algebra.trace_eq_of_algEquiv e α, Algebra.trace_self, LinearMap.id_apply]
  have hN_le : (N : ℤ) ≤ e α := htr_eq ▸ htr
  have h0_le : 0 ≤ e α := le_trans (Nat.cast_nonneg N) hN_le
  let n : ℕ := (e α).toNat
  have hn_eq : (n : ℤ) = e α := Int.toNat_of_nonneg h0_le
  have hn_ge : N ≤ n := by omega
  refine ⟨n, hn_ge, ?_⟩
  have hsub : H_Q.filter (fun x ↦ Nat.Prime (Algebra.norm ℤ (α + x)).natAbs) ⊆
      (H.filter (fun h ↦ Nat.Prime (n + h))).image Nat.cast := by
    intro x hx
    obtain ⟨hx_mem, hx_prime⟩ := Finset.mem_filter.mp hx
    obtain ⟨h, hhH, rfl⟩ := Finset.mem_image.mp hx_mem
    refine Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhH, ?_⟩, rfl⟩
    have hnorm : Algebra.norm ℤ (α + (h : NumberField.RingOfIntegers ℚ)) = ((n + h : ℕ) : ℤ) := by
      rw [← Algebra.norm_eq_of_algEquiv e (α + (h : NumberField.RingOfIntegers ℚ)),
        Algebra.norm_self, MonoidHom.id_apply, map_add, map_natCast, ← hn_eq]
      push_cast
      rfl
    rwa [hnorm, Int.natAbs_natCast] at hx_prime
  exact hfilt.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

/-- **Maynard `k = 5` Conditional Prime Clusters Theorem** (Maynard 2015, Theorem 1.3; Polymath8b
2014, Theorem 1.4(ii)): assuming `ElliottHalberstamConjecture`, every prime-admissible
`H : Finset ℕ` with `H.card = 5` produces at least two primes in `{n + h | h ∈ H}` for arbitrarily
large `n`. Proved from standard Lean axioms by specializing
`Nat.prime_clusters_five_of_hasPrimeDistributionLevel` at level `40005 / 40006 < 1`. -/
theorem maynard_prime_clusters_five (hEH : ElliottHalberstamConjecture)
    (H : Finset ℕ) (hcard : H.card = 5) (hadm : H.IsPrimeAdmissible) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card :=
  prime_clusters_five_of_hasPrimeDistributionLevel
    (hEH.level (by norm_num : (40005 / 40006 : ℝ) < 1)) H hcard hadm N

/-- **Polymath8b `k = 3` Conditional Prime Clusters Theorem** (Polymath8b 2014, Theorem 1.4(iii)):
assuming `GeneralizedElliottHalberstamConjecture`, every prime-admissible `H : Finset ℕ` with
`H.card = 3` produces at least two primes in `{n + h | h ∈ H}` for arbitrarily large `n`. -/
megatheorem polymath8b_prime_clusters_three (hGEH : GeneralizedElliottHalberstamConjecture)
    (H : Finset ℕ) (hcard : H.card = 3) (hadm : H.IsPrimeAdmissible) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card

private lemma clusters_ge_of_clusters_eq {k : ℕ}
    (hk : ∀ H : Finset ℕ, H.card = k → H.IsPrimeAdmissible →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card)
    {H : Finset ℕ} (hcard : k ≤ H.card) (hadm : H.IsPrimeAdmissible) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  obtain ⟨H₀, hsub, hcard₀⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨n, hnN, h2⟩ := hk H₀ hcard₀ (hadm.subset hsub) N
  exact ⟨n, hnN, h2.trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))⟩

/-- Monotone-cardinality form of `Nat.polymath8b_prime_clusters_fifty` for `50 ≤ H.card`. -/
@[megatheorem_corollary]
theorem polymath8b_prime_clusters_fifty_ge {H : Finset ℕ} (hcard : 50 ≤ H.card)
    (hadm : H.IsPrimeAdmissible) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card :=
  clusters_ge_of_clusters_eq polymath8b_prime_clusters_fifty hcard hadm N

/-- Monotone-cardinality form of `Nat.maynard_prime_clusters_five` for `5 ≤ H.card`. -/
theorem maynard_prime_clusters_five_ge (hEH : ElliottHalberstamConjecture)
    {H : Finset ℕ} (hcard : 5 ≤ H.card) (hadm : H.IsPrimeAdmissible) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card :=
  clusters_ge_of_clusters_eq (maynard_prime_clusters_five hEH) hcard hadm N

/-- Monotone-cardinality form of `Nat.polymath8b_prime_clusters_three` for `3 ≤ H.card`. -/
@[megatheorem_corollary]
theorem polymath8b_prime_clusters_three_ge (hGEH : GeneralizedElliottHalberstamConjecture)
    {H : Finset ℕ} (hcard : 3 ≤ H.card) (hadm : H.IsPrimeAdmissible) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card :=
  clusters_ge_of_clusters_eq (polymath8b_prime_clusters_three hGEH) hcard hadm N

private lemma prime_gap_of_prime_clusters {H : Finset ℕ} {D : ℕ} (hD : ∀ h ∈ H, h ≤ D)
    (hclus : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card) :
    ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ q ≤ p + D ∧ p.Prime ∧ q.Prime := by
  intro N
  obtain ⟨n, hnN, hcard⟩ := hclus N
  let P := H.filter (fun h ↦ Nat.Prime (n + h))
  obtain ⟨a, haP, b, hbP, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hcard)
  let h₁ := min a b
  let h₂ := max a b
  have hh₁P : h₁ ∈ P := by rcases min_choice a b with h | h <;> simpa only [h₁, h]
  have hh₂P : h₂ ∈ P := by rcases max_choice a b with h | h <;> simpa only [h₂, h]
  obtain ⟨hh₁H, hp₁⟩ := Finset.mem_filter.mp hh₁P
  obtain ⟨hh₂H, hp₂⟩ := Finset.mem_filter.mp hh₂P
  have hlt : h₁ < h₂ := min_lt_max.mpr hab
  have hle₂ : h₂ ≤ D := hD h₂ hh₂H
  exact ⟨n + h₁, n + h₂, by omega, by omega, by omega, hp₁, hp₂⟩

/-- Unconditional Polymath8b prime-gap bound: infinitely many prime pairs `p < q` satisfy
`q - p ≤ 246`. -/
@[megatheorem_corollary]
theorem polymath8b_prime_gap_le_246 :
    ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ q ≤ p + 246 ∧ p.Prime ∧ q.Prime :=
  prime_gap_of_prime_clusters (by decide)
    (polymath8b_prime_clusters_fifty polymath8bTuple50 polymath8bTuple50_card
      isPrimeAdmissible_polymath8bTuple50)

/-- Conditional Maynard prime-gap bound: under `ElliottHalberstamConjecture`, infinitely many
prime pairs `p < q` satisfy `q - p ≤ 12`. -/
theorem maynard_prime_gap_le_12 (hEH : ElliottHalberstamConjecture) :
    ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ q ≤ p + 12 ∧ p.Prime ∧ q.Prime :=
  prime_gap_of_prime_clusters (by decide)
    (maynard_prime_clusters_five hEH {0, 2, 6, 8, 12} (by decide)
      isPrimeAdmissible_five_zero_two_six_eight_twelve)

/-- Conditional Polymath8b prime-gap bound: under `GeneralizedElliottHalberstamConjecture`,
infinitely many prime pairs `p < q` satisfy `q - p ≤ 6`. -/
@[megatheorem_corollary]
theorem polymath8b_prime_gap_le_6 (hGEH : GeneralizedElliottHalberstamConjecture) :
    ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ q ≤ p + 6 ∧ p.Prime ∧ q.Prime :=
  prime_gap_of_prime_clusters (by decide)
    (polymath8b_prime_clusters_three hGEH {0, 2, 6} (by decide)
      isPrimeAdmissible_three_zero_two_six)

end Nat
