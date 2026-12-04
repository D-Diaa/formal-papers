/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Enumerative.Mahonian.Basic
public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Combinatorics.Derangements.EulerianSeries
import PaperLib.Combinatorics.PermutationPattern.BackelinWestXin
import PaperLib.Order.Monotone.ErdosSzekeres

/-!
# Lehmer Codes, Worpitzky Polynomial Identities, Length-3 Catalan Avoidance, and Erdős–Szekeres

This module develops combinatorial permutation-statistics results in
`PaperLib.Combinatorics.PermutationStatistics`, building on the permutation statistics and
pattern-avoidance API in `PaperLib`.

## Main definitions

* `PaperLib.Combinatorics.PermutationStatistics.LehmerCode`,
  `PaperLib.Combinatorics.PermutationStatistics.lehmerCode`,
  `PaperLib.Combinatorics.PermutationStatistics.lehmerCodeEquiv`: dependent Lehmer code space
  `(i : Fin n) → Fin (n - i.val)`, encoding map, and canonical bijection
  `Equiv.Perm (Fin n) ≃ LehmerCode n`.
* `PaperLib.Combinatorics.PermutationStatistics.erdosSzekeresSharpPerm`: extremal block-reversal
  permutation on `Fin (a * b)` for the Erdős–Szekeres theorem.

## Main results

* `PaperLib.Combinatorics.PermutationStatistics.excedanceCount_add_excedanceCount_inv`: sum of the
  excedance counts of `σ` and `σ⁻¹` equals the number of non-fixed points of `σ`.
* `PaperLib.Combinatorics.PermutationStatistics.sum_lehmerCode_eq_invCount`,
  `PaperLib.Combinatorics.PermutationStatistics.lehmerCode_injective`,
  `PaperLib.Combinatorics.PermutationStatistics.card_lehmerCode`,
  `PaperLib.Combinatorics.PermutationStatistics.lehmerCode_bijective`,
  `PaperLib.Combinatorics.PermutationStatistics.sum_pow_sum_lehmerCode_eq_prod`,
  `PaperLib.Combinatorics.PermutationStatistics.sum_pow_sum_lehmerCode_eq_qFactorial`: Lehmer code
  bijection and $q$-factorial generating series.
* `PaperLib.Combinatorics.PermutationStatistics.worpitzky_polynomial_rat`,
  `PaperLib.Combinatorics.PermutationStatistics.worpitzky_polynomial_ring`,
  `PaperLib.Combinatorics.PermutationStatistics.worpitzky_ring_eval`,
  `PaperLib.Combinatorics.PermutationStatistics.worpitzky_field_eval`: Worpitzky's polynomial
  identities over `ℚ[X]`, arbitrary commutative rings `R[X]`, and characteristic-zero fields `K`.
* `PaperLib.Combinatorics.PermutationStatistics.card_avoidsFinset_perm123`,
  `PaperLib.Combinatorics.PermutationStatistics.card_avoidsFinset_perm321`,
  `PaperLib.Combinatorics.PermutationStatistics.avoids123_and_321_card_eq_catalan`,
  `PaperLib.Combinatorics.PermutationStatistics.avoids_lengthThree_card_eq_catalan`: Catalan
  enumeration for `123`/`321` and unified Catalan enumeration for all length-$3$ patterns.
* `PaperLib.Combinatorics.PermutationStatistics.containsPattern_increasingPerm_iff`,
  `PaperLib.Combinatorics.PermutationStatistics.containsPattern_decreasingPerm_iff`,
  `PaperLib.Combinatorics.PermutationStatistics.erdosSzekeres_monotone_subsequence`,
  `PaperLib.Combinatorics.PermutationStatistics.erdosSzekeres_contains_monotone_pattern`,
  `PaperLib.Combinatorics.PermutationStatistics.erdosSzekeresSharpPerm_avoids_increasingPerm`,
  `PaperLib.Combinatorics.PermutationStatistics.erdosSzekeresSharpPerm_avoids_decreasingPerm`:
  Erdős–Szekeres theorem for permutations and extremal block-reversal sharpness.

## References

* [M. Aigner, *Combinatorial theory*][aigner1997] (1997), Classics in Mathematics, Chapters II--III,
  doi:10.1007/978-3-642-59101-3, ISBN 3-540-61787-6, MR1434477.
* [D. E. Knuth, *The Art of Computer Programming, Volume 1: Fundamental Algorithms*][knuth1997]
  (1997), Addison-Wesley, Reading, MA, Section 2.2.1, ISBN 0-201-89683-4, Zbl 0895.68055.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), Cambridge Studies in
  Advanced Mathematics 49, Chapter 1, ISBN 978-1-107-60262-5.

## Tags

permutation statistics, excedance, Lehmer code, q-factorial, Worpitzky identity,
pattern avoidance, Catalan numbers, Erdős–Szekeres
-/

public section

open scoped BigOperators Nat Polynomial

namespace PaperLib.Combinatorics.PermutationStatistics

/-! ### Excedance–involution duality -/

section ExcedanceDuality

/-- The sum of the strict excedance counts of `σ` and `σ⁻¹` equals the number of non-fixed
points of `σ`. -/
theorem excedanceCount_add_excedanceCount_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.excedanceCount + σ⁻¹.excedanceCount =
      (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i).card := by
  rw [Equiv.Perm.excedanceCount_inv, Equiv.Perm.excedanceCount_def, Equiv.Perm.deficiencyCount_def]
  have hdisj : Disjoint σ.excedanceSet σ.deficiencySet := by
    rw [Finset.disjoint_left]
    intro i hi hdi
    rw [Equiv.Perm.mem_excedanceSet_iff] at hi
    rw [Equiv.Perm.mem_deficiencySet_iff] at hdi
    exact lt_asymm hi hdi
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  simp only [Finset.mem_union, Equiv.Perm.mem_excedanceSet_iff, Equiv.Perm.mem_deficiencySet_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact or_comm.trans ne_iff_lt_or_gt.symm

end ExcedanceDuality

/-! ### Lehmer code bijection and $q$-factorial generating function -/

section LehmerCode

/-- The codomain of Lehmer codes of length `n`: dependent tuples `(i : Fin n) → Fin (n - i.val)`. -/
abbrev LehmerCode (n : ℕ) := (i : Fin n) → Fin (n - i.val)

/-- The number of indices `j > i` with `σ j < σ i` is strictly bounded by `n - i.val`. -/
theorem lehmerCode_card_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ j < σ i).card < n - i.val := by
  have hsub : (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ j < σ i) ⊆
      Finset.univ.filter fun j : Fin n ↦ i < j := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
  have hcard : (Finset.univ.filter fun j : Fin n ↦ i < j).card = n - (i.val + 1) := by
    have hmap : (Finset.univ.filter fun j : Fin n ↦ i < j) =
        (Finset.Ico (i.val + 1) n).attach.image
          fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      constructor
      · intro hij
        exact ⟨j.val, ⟨hij, j.isLt⟩, Fin.ext rfl⟩
      · rintro ⟨k, ⟨hik, _⟩, rfl⟩
        exact hik
    rw [hmap, Finset.card_image_of_injective]
    · simp only [Finset.card_attach, Nat.card_Ico]
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  have hi := i.isLt
  omega

/-- The Lehmer code of `σ : Equiv.Perm (Fin n)`, sending `i : Fin n` to
`#{j : Fin n | i < j ∧ σ j < σ i}` as an element of `Fin (n - i.val)`. -/
def lehmerCode {n : ℕ} (σ : Equiv.Perm (Fin n)) : LehmerCode n :=
  fun i ↦ ⟨(Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ j < σ i).card, lehmerCode_card_lt σ i⟩

/-- Entrywise formula for `(lehmerCode σ i).val`. -/
@[grind =]
theorem lehmerCode_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (lehmerCode σ i).val =
      (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ j < σ i).card := by
  rfl

/-- Every entry of the Lehmer code of the identity permutation is `0`. -/
@[simp, grind =]
theorem lehmerCode_one {n : ℕ} (i : Fin n) : (lehmerCode (1 : Equiv.Perm (Fin n)) i).val = 0 := by
  rw [lehmerCode_val, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ h
  exact lt_asymm h.1 h.2

/-- Summing the Lehmer code entries recovers the inversion count
`PaperLib.Equiv.Perm.invCount σ`. -/
theorem sum_lehmerCode_eq_invCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, (lehmerCode σ i).val = PaperLib.Equiv.Perm.invCount σ := by
  rw [PaperLib.Equiv.Perm.invCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lehmerCode_val, Finset.card_filter]

private lemma eq_of_card_filter_lt_eq {n : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ S) (hb : b ∈ S)
    (h : (S.filter (· < a)).card = (S.filter (· < b)).card) : a = b := by
  have hlt : ∀ {x y : Fin n}, x ∈ S → x < y →
      (S.filter (· < x)).card < (S.filter (· < y)).card := by
    intro x y hx hxy
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, by simp⟩
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hxy⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact absurd h (hlt ha hab).ne
  · rfl
  · exact absurd h.symm (hlt hb hba).ne

private lemma lehmerCode_val_eq_card_filter_image {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i : Fin n) :
    (lehmerCode ρ i).val =
      ((Finset.univ.filter fun x : Fin n ↦ i.val ≤ (ρ.symm x).val).filter (· < ρ i)).card := by
  rw [lehmerCode_val, ← Finset.card_image_of_injective _ ρ.injective]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨hij, hlt⟩, rfl⟩
    exact ⟨by simpa using (Fin.lt_def.mp hij).le, hlt⟩
  · rintro ⟨hle, hlt⟩
    refine ⟨ρ.symm x, ⟨?_, by simpa using hlt⟩, ρ.apply_symm_apply x⟩
    have hne : ρ.symm x ≠ i := fun heq ↦ by
      have hx : x = ρ i := by rw [← heq, ρ.apply_symm_apply]
      exact (hx ▸ hlt).false
    exact Fin.lt_def.mpr (lt_of_le_of_ne hle fun heq ↦ hne (Fin.ext heq.symm))

/-- **Injectivity of the Lehmer code** via strong induction on the position index `i.val`. -/
theorem lehmerCode_injective {n : ℕ} : Function.Injective (lehmerCode (n := n)) := by
  intro σ τ h
  suffices ∀ m : ℕ, ∀ hm : m < n, σ ⟨m, hm⟩ = τ ⟨m, hm⟩ by
    ext i
    exact congrArg Fin.val (this i.val i.isLt)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let i : Fin n := ⟨m, hm⟩
    let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ m ≤ (σ.symm x).val
    -- Step 1: Identify the remaining value set above index `m` for `σ` and `τ`.
    have hrem : (Finset.univ.filter fun x : Fin n ↦ m ≤ (τ.symm x).val) = S := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      have hlt_iff : ∀ ρ : Equiv.Perm (Fin n),
          (ρ.symm x).val < m ↔ ∃ j : Fin n, j.val < m ∧ ρ j = x := fun ρ ↦
        ⟨fun hlt ↦ ⟨ρ.symm x, hlt, ρ.apply_symm_apply x⟩,
          fun ⟨j, hj, hjeq⟩ ↦ by simpa [← hjeq] using hj⟩
      have hiff : (σ.symm x).val < m ↔ (τ.symm x).val < m := by
        rw [hlt_iff σ, hlt_iff τ]
        exact exists_congr fun j ↦ and_congr_right fun hj ↦ by
          rw [show σ j = τ j from ih j.val hj j.isLt]
      omega
    -- Step 2: Compare the counts of smaller remaining values below `σ i` and `τ i`.
    have hcard : (S.filter (· < σ i)).card = (S.filter (· < τ i)).card := by
      have hσ := lehmerCode_val_eq_card_filter_image σ i
      have hτ := lehmerCode_val_eq_card_filter_image τ i
      change (lehmerCode σ i).val = (S.filter (· < σ i)).card at hσ
      change (lehmerCode τ i).val =
        ((Finset.univ.filter fun x : Fin n ↦ m ≤ (τ.symm x).val).filter (· < τ i)).card at hτ
      rw [hrem] at hτ
      have hi_eq : (lehmerCode σ i).val = (lehmerCode τ i).val :=
        congrArg Fin.val (congrFun h i)
      rw [← hσ, ← hτ, hi_eq]
    have hσ_mem : σ i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i]⟩
    have hτ_mem : τ i ∈ S := by
      rw [← hrem]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i]⟩
    exact eq_of_card_filter_lt_eq hσ_mem hτ_mem hcard

/-- Equivalence characterization `lehmerCode σ = lehmerCode τ ↔ σ = τ`. -/
theorem lehmerCode_eq_iff {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    lehmerCode σ = lehmerCode τ ↔ σ = τ :=
  lehmerCode_injective.eq_iff

private lemma prod_sub_fin (n : ℕ) : (∏ i : Fin n, (n - i.val)) = n.factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]

/-- Cardinality of the Lehmer code space: `Fintype.card (LehmerCode n) = n.factorial`. -/
theorem card_lehmerCode (n : ℕ) : Fintype.card (LehmerCode n) = n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, prod_sub_fin]

/-- Bijectivity of `lehmerCode : Equiv.Perm (Fin n) → LehmerCode n`. -/
theorem lehmerCode_bijective (n : ℕ) : Function.Bijective (lehmerCode (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨lehmerCode_injective, ?_⟩
  rw [Fintype.card_perm, Fintype.card_fin, card_lehmerCode]

/-- Canonical Lehmer code bijection `Equiv.Perm (Fin n) ≃ LehmerCode n`. -/
noncomputable def lehmerCodeEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ LehmerCode n :=
  Equiv.ofBijective lehmerCode (lehmerCode_bijective n)

/-- Forward evaluation of `lehmerCodeEquiv`. -/
@[simp, grind =]
theorem lehmerCodeEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    lehmerCodeEquiv n σ = lehmerCode σ := by
  rw [lehmerCodeEquiv, Equiv.ofBijective_apply]

/-- Right-inverse cancellation for `lehmerCodeEquiv`. -/
@[simp, grind =]
theorem lehmerCode_lehmerCodeEquiv_symm {n : ℕ} (c : LehmerCode n) :
    lehmerCode ((lehmerCodeEquiv n).symm c) = c :=
  (lehmerCodeEquiv n).apply_symm_apply c

/-- **Lehmer-code $q$-factorial generating function**, proved directly via `lehmerCodeEquiv`:
$$\sum_{\sigma \in \mathfrak{S}_n} q^{\sum_i L(\sigma)_i} =
\prod_{k = 1}^n \sum_{j = 0}^{k - 1} q^j$$ over any commutative semiring `R`. -/
theorem sum_pow_sum_lehmerCode_eq_prod {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), q ^ ∑ i : Fin n, (lehmerCode σ i).val) =
      ∏ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range k, q ^ j := by
  calc
    (∑ σ : Equiv.Perm (Fin n), q ^ ∑ i : Fin n, (lehmerCode σ i).val)
      = ∑ c : LehmerCode n, q ^ ∑ i : Fin n, (c i).val :=
          (lehmerCodeEquiv n).sum_comp (fun c : LehmerCode n ↦ q ^ ∑ i : Fin n, (c i).val)
    _ = ∑ c : LehmerCode n, ∏ i : Fin n, q ^ (c i).val := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Finset.prod_pow_eq_pow_sum]
    _ = ∏ i : Fin n, ∑ x : Fin (n - i.val), q ^ x.val :=
          (Fintype.prod_sum fun (i : Fin n) (x : Fin (n - i.val)) ↦ q ^ x.val).symm
    _ = ∏ i : Fin n, ∑ j ∈ Finset.range (n - i.val), q ^ j := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact Fin.sum_univ_eq_sum_range (fun j ↦ q ^ j) (n - i.val)
    _ = ∏ i : Fin n, ∑ j ∈ Finset.range (i.val + 1), q ^ j := by
          refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
            (Equiv.prod_comp Fin.revPerm
              (fun i : Fin n ↦ ∑ j ∈ Finset.range (i.val + 1), q ^ j))
          have hrev : (Fin.revPerm i).val + 1 = n - i.val := by
            simp only [Fin.revPerm_apply, Fin.val_rev]
            omega
          rw [← hrev]
    _ = ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), q ^ j :=
          Fin.prod_univ_eq_prod_range (fun k ↦ ∑ j ∈ Finset.range (k + 1), q ^ j) n
    _ = ∏ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range k, q ^ j := by
          refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_range] at hk
            exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
          · intro a _ b _ hab
            exact Nat.succ.inj hab
          · intro k hk
            rw [Finset.mem_Icc] at hk
            exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k _
            rfl

/-- **Lehmer-code $q$-factorial identity** in terms of `QAnalogue.qFactorial`. -/
theorem sum_pow_sum_lehmerCode_eq_qFactorial {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), q ^ ∑ i : Fin n, (lehmerCode σ i).val) =
      QAnalogue.qFactorial q n := by
  rw [sum_pow_sum_lehmerCode_eq_prod, QAnalogue.qFactorial_eq_prod_Icc]
  simp_rw [QAnalogue.qInt_def]

end LehmerCode

/-! ### Polynomial, ring, and field Worpitzky identities -/

section WorpitzkyPolynomial

/-- **Polynomial Worpitzky identity over `ℚ`**: for `1 ≤ n`, in `Polynomial ℚ`,
$$X^n = \sum_{k = 0}^{n - 1} \frac{E(n, k)}{n!} (X + k)_{(n)},$$
where $(T)_{(n)} = \mathrm{descPochhammer}\,\mathbb{Q}\,n$ is the falling factorial polynomial. -/
theorem worpitzky_polynomial_rat {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.X : Polynomial ℚ) ^ n =
      ∑ k ∈ Finset.range n,
        Polynomial.C ((Nat.eulerianNumber n k : ℚ) / (n.factorial : ℚ)) *
          (descPochhammer ℚ n).comp (Polynomial.X + Polynomial.C (k : ℚ)) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℚ)) ?_
    (Set.infinite_range_of_injective Nat.cast_injective)
  rintro _ ⟨x, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hworp := congrArg (Nat.cast : ℕ → ℚ) (Nat.sum_eulerianNumber_mul_choose hn x).symm
  push_cast at hworp
  rw [hworp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (x : ℚ) + (k : ℚ) = ((x + k : ℕ) : ℚ) by push_cast; rfl,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp [hfac]

/-- **Polynomial Worpitzky identity over any commutative ring `R`** (factorial-cleared form):
$$n! \cdot X^n = \sum_{k = 0}^{n - 1} E(n, k) \cdot (X + k)_{(n)} \in R[X].$$ -/
theorem worpitzky_polynomial_ring {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : R) • (Polynomial.X : Polynomial R) ^ n =
      ∑ k ∈ Finset.range n,
        Polynomial.C (Nat.eulerianNumber n k : R) *
          (descPochhammer R n).comp (Polynomial.X + Polynomial.C (k : R)) := by
  have hq := congrArg (fun p : Polynomial ℚ ↦ Polynomial.C (n.factorial : ℚ) * p)
    (worpitzky_polynomial_rat hn)
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq_clear :
      Polynomial.C (n.factorial : ℚ) * (Polynomial.X : Polynomial ℚ) ^ n =
        ∑ k ∈ Finset.range n,
          Polynomial.C (Nat.eulerianNumber n k : ℚ) *
            (descPochhammer ℚ n).comp (Polynomial.X + Polynomial.C (k : ℚ)) := by
    rw [hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hfac]
  have hz :
      Polynomial.C (n.factorial : ℤ) * (Polynomial.X : Polynomial ℤ) ^ n =
        ∑ k ∈ Finset.range n,
          Polynomial.C (Nat.eulerianNumber n k : ℤ) *
            (descPochhammer ℤ n).comp (Polynomial.X + Polynomial.C (k : ℤ)) := by
    refine Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
    simpa [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_comp, descPochhammer_map] using hq_clear
  have hr := congrArg (Polynomial.map (Int.castRingHom R)) hz
  rw [Polynomial.smul_eq_C_mul]
  simpa [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_comp, descPochhammer_map] using hr

/-- **Commutative-ring evaluation of Worpitzky's identity** (factorial-cleared form):
for every `1 ≤ n` and `x : R`,
$$n! \cdot x^n = \sum_{k = 0}^{n - 1} E(n, k) \prod_{j = 0}^{n - 1} (x + k - j).$$ -/
theorem worpitzky_ring_eval {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (x : R) :
    (n.factorial : R) * x ^ n =
      ∑ k ∈ Finset.range n,
        (Nat.eulerianNumber n k : R) * ∏ j ∈ Finset.range n, (x + (k : R) - (j : R)) := by
  have h := congrArg (Polynomial.eval x) (worpitzky_polynomial_ring (R := R) hn)
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, descPochhammer_eval_eq_prod_range] at h
  exact h

/-- **Field evaluation of Worpitzky's identity** via `Ring.choose` over any characteristic-zero
field `K`: for `1 ≤ n` and `x : K`,
$$x^n = \sum_{k = 0}^{n - 1} E(n, k) \binom{x + k}{n}.$$ -/
theorem worpitzky_field_eval {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) (x : K) :
    x ^ n = ∑ k ∈ Finset.range n, (Nat.eulerianNumber n k : K) * Ring.choose (x + (k : K)) n := by
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine mul_left_cancel₀ hfac ?_
  rw [worpitzky_ring_eval (R := K) hn x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Ring.choose_eq_smul, smul_eq_mul, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
    ← Polynomial.eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range]
  field_simp [hfac]

end WorpitzkyPolynomial

/-! ### Length-3 Catalan pattern avoidance and the Erdős–Szekeres theorem -/

section PatternAvoidanceAndErdosSzekeres

/-- **Catalan enumeration for `123`**: the number of `123`-avoiding permutations of `Fin n` is
`catalan n`, proved via the Backelin–West–Xin equivalence `123 ↔ 132`. -/
theorem card_avoidsFinset_perm123 (n : ℕ) :
    (Equiv.Perm.avoidsFinset n PatternPerm.perm123).card = catalan n := by
  have h123_eq_132 :
      (Equiv.Perm.avoidsFinset n PatternPerm.perm123).card =
        (Equiv.Perm.avoidsFinset n PatternPerm.perm132).card := by
    simp only [Equiv.Perm.avoidsFinset_def]
    have hbw := Equiv.Perm.card_avoidsPattern_increasingPerm_eq_prefixRevPerm (k := 3) (l := 1)
      (by decide) n
    rw [PatternPerm.prefixRevPerm_three_one] at hbw
    exact hbw
  exact h123_eq_132.trans (Equiv.Perm.card_avoidsFinset_perm132 n)

/-- **Catalan enumeration for `321`**: the number of `321`-avoiding permutations of `Fin n` is
`catalan n`, proved via the Backelin–West–Xin equivalence `123 ↔ 321`. -/
theorem card_avoidsFinset_perm321 (n : ℕ) :
    (Equiv.Perm.avoidsFinset n PatternPerm.perm321).card = catalan n := by
  have h123_eq_321 :
      (Equiv.Perm.avoidsFinset n PatternPerm.perm123).card =
        (Equiv.Perm.avoidsFinset n PatternPerm.perm321).card := by
    simp only [Equiv.Perm.avoidsFinset_def]
    have hbw := Equiv.Perm.card_avoidsPattern_increasingPerm_eq_prefixRevPerm (k := 3) (l := 0)
      (by decide) n
    rw [PatternPerm.prefixRevPerm_zero_right] at hbw
    exact hbw
  exact h123_eq_321.symm.trans (card_avoidsFinset_perm123 n)

/-- **Catalan enumeration for `123` and `321`**, combining `card_avoidsFinset_perm123` and
`card_avoidsFinset_perm321`. -/
theorem avoids123_and_321_card_eq_catalan (n : ℕ) :
    (Equiv.Perm.avoidsFinset n PatternPerm.perm123).card = catalan n ∧
      (Equiv.Perm.avoidsFinset n PatternPerm.perm321).card = catalan n :=
  ⟨card_avoidsFinset_perm123 n, card_avoidsFinset_perm321 n⟩

/-- **Unified Catalan avoidance theorem for length-`3` patterns**: for any `n : ℕ` and any
`τ : PatternPerm` with `τ.size = 3`, `(Equiv.Perm.avoidsFinset n τ).card = catalan n`. -/
theorem avoids_lengthThree_card_eq_catalan (n : ℕ) {τ : PatternPerm} (hτ : τ.size = 3) :
    (Equiv.Perm.avoidsFinset n τ).card = catalan n := by
  rcases PatternPerm.eq_of_size_eq_three hτ with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact card_avoidsFinset_perm123 n
  · exact Equiv.Perm.card_avoidsFinset_perm132 n
  · exact Equiv.Perm.card_avoidsFinset_perm213 n
  · exact Equiv.Perm.card_avoidsFinset_perm231 n
  · exact Equiv.Perm.card_avoidsFinset_perm312 n
  · exact card_avoidsFinset_perm321 n

/-- Characterization of containing the increasing pattern `1 2 ... r`: existence of a strictly
increasing order embedding `g : Fin r ↪o Fin N` along which `σ ∘ g` is strictly increasing. -/
theorem containsPattern_increasingPerm_iff {r N : ℕ} (hr : 0 < r) (σ : Equiv.Perm (Fin N)) :
    σ.ContainsPattern (PatternPerm.increasingPerm r hr) ↔
      ∃ g : Fin r ↪o Fin N, StrictMono (σ ∘ g) := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun i j hij ↦ ?_⟩
    exact ((isOrderIsomorphic_def _ _).mp he i j).mpr hij
  · rintro ⟨g, hg⟩
    refine ⟨g, (isOrderIsomorphic_def _ _).mpr fun i j ↦ ?_⟩
    exact hg.lt_iff_lt

/-- Characterization of containing the decreasing pattern `s ... 2 1`: existence of a strictly
increasing order embedding `h : Fin s ↪o Fin N` along which `σ ∘ h` is strictly decreasing. -/
theorem containsPattern_decreasingPerm_iff {s N : ℕ} (hs : 0 < s) (σ : Equiv.Perm (Fin N)) :
    σ.ContainsPattern (PatternPerm.decreasingPerm s hs) ↔
      ∃ h : Fin s ↪o Fin N, StrictAnti (σ ∘ h) := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun i j hij ↦ ?_⟩
    have hrev : (PatternPerm.decreasingPerm s hs).perm j <
        (PatternPerm.decreasingPerm s hs).perm i := by
      change (Fin.revPerm j : Fin s) < (Fin.revPerm i : Fin s)
      simpa [Fin.rev_lt_rev] using hij
    exact ((isOrderIsomorphic_def _ _).mp he j i).mpr hrev
  · rintro ⟨h, hh⟩
    refine ⟨h, (isOrderIsomorphic_def _ _).mpr fun i j ↦ ?_⟩
    have hrev : ((PatternPerm.decreasingPerm s hs).perm i <
        (PatternPerm.decreasingPerm s hs).perm j) ↔ j < i := by
      change Fin.revPerm i < Fin.revPerm j ↔ j < i
      simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
    exact hh.lt_iff_gt.trans hrev.symm

/-- **Erdős–Szekeres theorem for permutations**: every permutation `σ : Equiv.Perm (Fin N)` with
`(r - 1) * (s - 1) + 1 ≤ N` has either a strictly increasing subsequence of length `r` or a
strictly decreasing subsequence of length `s`. -/
theorem erdosSzekeres_monotone_subsequence {r s N : ℕ} (hN : (r - 1) * (s - 1) + 1 ≤ N)
    (σ : Equiv.Perm (Fin N)) :
    (∃ g : Fin r ↪o Fin N, StrictMono (σ ∘ g)) ∨
      (∃ h : Fin s ↪o Fin N, StrictAnti (σ ∘ h)) :=
  exists_strictMono_or_strictAnti_of_injective_of_le hN σ.injective

/-- **Pattern-containment form of Erdős–Szekeres**: for `1 ≤ r`, `1 ≤ s`, and
`(r - 1) * (s - 1) + 1 ≤ N`, every `σ : Equiv.Perm (Fin N)` contains `1 2 ... r` or `s ... 2 1`.
-/
theorem erdosSzekeres_contains_monotone_pattern {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hN : (r - 1) * (s - 1) + 1 ≤ N) (σ : Equiv.Perm (Fin N)) :
    σ.ContainsPattern (PatternPerm.increasingPerm r hr) ∨
      σ.ContainsPattern (PatternPerm.decreasingPerm s hs) := by
  rcases erdosSzekeres_monotone_subsequence hN σ with ⟨g, hg⟩ | ⟨h, hh⟩
  · exact Or.inl ((containsPattern_increasingPerm_iff hr σ).mpr ⟨g, hg⟩)
  · exact Or.inr ((containsPattern_decreasingPerm_iff hs σ).mpr ⟨h, hh⟩)

/-- Extremal Erdős–Szekeres block-reversal permutation on `Fin (a * b)`: reverses each block of
size `b` while ordering the `a` blocks increasingly. -/
def erdosSzekeresSharpPerm (a b : ℕ) : Equiv.Perm (Fin (a * b)) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin a)) Fin.revPerm).trans finProdFinEquiv)

/-- Evaluation of `erdosSzekeresSharpPerm a b` on `finProdFinEquiv (i, j)`. -/
@[simp, grind =]
theorem erdosSzekeresSharpPerm_finProdFinEquiv (a b : ℕ) (i : Fin a) (j : Fin b) :
    erdosSzekeresSharpPerm a b (finProdFinEquiv (i, j)) = finProdFinEquiv (i, j.rev) := by
  simp [erdosSzekeresSharpPerm]

private lemma erdosSzekeresSharpPerm_lt_iff {a b : ℕ} (k₁ k₂ : Fin (a * b)) :
    erdosSzekeresSharpPerm a b k₁ < erdosSzekeresSharpPerm a b k₂ ↔
      erdosSzekeresExtremalSeq a b k₁ < erdosSzekeresExtremalSeq a b k₂ := by
  have h1 : erdosSzekeresSharpPerm a b k₁ =
      finProdLexOrderIso a b
        (toLex ((finProdFinEquiv.symm k₁).1, (finProdFinEquiv.symm k₁).2.rev)) := rfl
  have h2 : erdosSzekeresSharpPerm a b k₂ =
      finProdLexOrderIso a b
        (toLex ((finProdFinEquiv.symm k₂).1, (finProdFinEquiv.symm k₂).2.rev)) := rfl
  rw [h1, h2, (finProdLexOrderIso a b).lt_iff_lt, erdosSzekeresExtremalSeq_def,
    erdosSzekeresExtremalSeq_def, Prod.Lex.lt_iff, Prod.Lex.lt_iff]
  simp only [ofLex_toLex, OrderDual.toDual_lt_toDual, Fin.rev_lt_rev]

/-- `erdosSzekeresSharpPerm a b` avoids the increasing pattern of length `a + 1`. -/
theorem erdosSzekeresSharpPerm_avoids_increasingPerm (a b : ℕ) :
    (erdosSzekeresSharpPerm a b).AvoidsPattern
      (PatternPerm.increasingPerm (a + 1) (Nat.succ_pos a)) := by
  rw [Equiv.Perm.avoidsPattern_iff, containsPattern_increasingPerm_iff]
  rintro ⟨g, hg⟩
  refine not_exists_monotone_erdosSzekeresExtremalSeq a b ⟨g, fun u v huv ↦ ?_⟩
  rcases huv.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact ((erdosSzekeresSharpPerm_lt_iff (g u) (g v)).mp (hg hlt)).le

/-- `erdosSzekeresSharpPerm a b` avoids the decreasing pattern of length `b + 1`. -/
theorem erdosSzekeresSharpPerm_avoids_decreasingPerm (a b : ℕ) :
    (erdosSzekeresSharpPerm a b).AvoidsPattern
      (PatternPerm.decreasingPerm (b + 1) (Nat.succ_pos b)) := by
  rw [Equiv.Perm.avoidsPattern_iff, containsPattern_decreasingPerm_iff]
  rintro ⟨h, hh⟩
  refine not_exists_antitone_erdosSzekeresExtremalSeq a b ⟨h, fun u v huv ↦ ?_⟩
  rcases huv.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact ((erdosSzekeresSharpPerm_lt_iff (h v) (h u)).mp (hh hlt)).le

end PatternAvoidanceAndErdosSzekeres

/-! ### Concrete examples and sharpness checks on `Fin 3`, `Fin 4`, and `Fin 5` -/

section Witnesses

-- Concrete excedance-involution duality witness on `Fin 3`.
example :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    σ.excedanceCount = 2 ∧
      σ⁻¹.excedanceCount = 1 ∧
      σ.excedanceCount + σ⁻¹.excedanceCount =
        (Finset.univ.filter fun i : Fin 3 ↦ σ i ≠ i).card := by
  intro σ
  have hex : σ.excedanceCount = 2 := by
    rw [Equiv.Perm.excedanceCount_eq_card_filter]
    decide
  have hinv : σ⁻¹.excedanceCount = 1 := by
    rw [Equiv.Perm.excedanceCount_eq_card_filter]
    decide
  exact ⟨hex, hinv, excedanceCount_add_excedanceCount_inv σ⟩

-- Concrete Lehmer code witnesses on `Fin 3` and `Fin 4`.
example :
    let σ₃ : Equiv.Perm (Fin 3) := Fin.revPerm
    let σ₄ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    (lehmerCode σ₃ 0).val = 2 ∧
      (lehmerCode σ₃ 1).val = 1 ∧
      (lehmerCode σ₃ 2).val = 0 ∧
      ∑ i : Fin 3, (lehmerCode σ₃ i).val = 3 ∧
      PaperLib.Equiv.Perm.invCount σ₃ = 3 ∧
      Fintype.card (LehmerCode 3) = 6 ∧
      PaperLib.Equiv.Perm.invCount σ₄ = 3 ∧
      ∑ i : Fin 4, (lehmerCode σ₄ i).val = 3 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_lehmerCode_eq_invCount, PaperLib.Equiv.Perm.invCount_revPerm]
    decide
  · simp [PaperLib.Equiv.Perm.invCount_revPerm]
  · rw [card_lehmerCode]
    decide
  · exact (by rw [PaperLib.Equiv.Perm.invCount_eq_card_filter]; decide)
  · rw [sum_lehmerCode_eq_invCount]
    exact (by rw [PaperLib.Equiv.Perm.invCount_eq_card_filter]; decide)

-- Concrete polynomial and field Worpitzky witnesses at `n = 3`, `x = 2`.
example :
    (2 : ℚ) ^ 3 =
        ∑ k ∈ Finset.range 3,
          (Nat.eulerianNumber 3 k : ℚ) * Ring.choose ((2 : ℚ) + (k : ℚ)) 3 ∧
      ((Nat.factorial 3 : ℤ) * (2 : ℤ) ^ 3) =
        ∑ k ∈ Finset.range 3,
          (Nat.eulerianNumber 3 k : ℤ) * ∏ j ∈ Finset.range 3, ((2 : ℤ) + (k : ℤ) - (j : ℤ)) :=
  ⟨worpitzky_field_eval (K := ℚ) (n := 3) (by decide) 2,
    worpitzky_ring_eval (R := ℤ) (n := 3) (by decide) 2⟩

-- Concrete Catalan pattern-avoidance witnesses on `Fin 3` (`C_3 = 5`) and `Fin 4` (`C_4 = 14`).
example :
    (Equiv.Perm.avoidsFinset 3 PatternPerm.perm123).card = 5 ∧
      (Equiv.Perm.avoidsFinset 3 PatternPerm.perm321).card = 5 ∧
      (Equiv.Perm.avoidsFinset 4 PatternPerm.perm123).card = 14 ∧
      (Equiv.Perm.avoidsFinset 4 PatternPerm.perm321).card = 14 := by
  have hc3 : catalan 3 = 5 := catalan_three
  have hc4 : catalan 4 = 14 := by
    rw [catalan_eq_centralBinom_div]
    norm_num [Nat.centralBinom, Nat.choose]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (card_avoidsFinset_perm123 3).trans hc3
  · exact (card_avoidsFinset_perm321 3).trans hc3
  · exact (card_avoidsFinset_perm123 4).trans hc4
  · exact (card_avoidsFinset_perm321 4).trans hc4

-- Concrete Erdős–Szekeres sharpness and containment witness on `Fin 4` and `Fin 5`.
example :
    Nontrivial (Fin 4) ∧
      (erdosSzekeresSharpPerm 2 2).AvoidsPattern PatternPerm.perm123 ∧
      (erdosSzekeresSharpPerm 2 2).AvoidsPattern PatternPerm.perm321 ∧
      ∀ σ : Equiv.Perm (Fin 5),
        σ.ContainsPattern PatternPerm.perm123 ∨ σ.ContainsPattern PatternPerm.perm321 := by
  refine ⟨inferInstance, ?_, ?_, fun σ ↦ ?_⟩
  · exact erdosSzekeresSharpPerm_avoids_increasingPerm 2 2
  · exact erdosSzekeresSharpPerm_avoids_decreasingPerm 2 2
  · exact erdosSzekeres_contains_monotone_pattern (r := 3) (s := 3) (by decide) (by decide)
      (by decide) σ

end Witnesses

end PaperLib.Combinatorics.PermutationStatistics
