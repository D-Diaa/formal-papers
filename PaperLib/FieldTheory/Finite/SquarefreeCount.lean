/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Basic.Real.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible

import Mathlib.FieldTheory.Finite.Basic

/-!
# Enumeration of Monic and Monic Squarefree Polynomials

Over any nontrivial finite semiring `R` of cardinality `q = Nat.card R`, there are `q ^ d` monic
polynomials of natural degree `d`, parametrized by their lower-degree coefficients in `Fin d → R`.
Over any field `K` (of arbitrary characteristic, including characteristic `2`), every monic
polynomial `P ∈ K[X]` factors uniquely as `P = A ^ 2 * B` with `A, B` monic and `B` squarefree.
Grouping this decomposition by `k = A.natDegree` over a finite field `K` yields the convolution
identity `∑ k ∈ Finset.range (n / 2 + 1), q ^ k * monicSquarefreeCount K (n - 2 * k) = q ^ n`, from
which telescoping the `k ≥ 1` tail establishes `monicSquarefreeCount K n = q ^ n - q ^ (n - 1)` for
every `n ≥ 2` together with exact rational and real density formulas. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Polynomial.monicsOfDegree`, `Polynomial.monicDegreeCount`, `Polynomial.monicsFinset`,
  `Polynomial.monicsOfDegreeEquivFin`: the set, `Nat.card` count, canonical `Finset`, and
  lower-degree coefficient bijection `Fin d → R` for monic polynomials of natural degree `d`.
* `Polynomial.monicSquarefreesOfDegree`, `Polynomial.monicSquarefreeCount`,
  `Polynomial.monicSquarefreesFinset`: the set, `Nat.card` count, and canonical `Finset` of monic
  squarefree polynomials of natural degree `d` over a commutative semiring `R`.
* `Polynomial.monicSqMulSquarefreeEquiv`: degree-graded sigma equivalence between triples
  `(k, A, B)` with `A ∈ monicsOfDegree K k`, `B ∈ monicSquarefreesOfDegree K (n - 2 * k)` and
  `monicsOfDegree K n` via `(k, A, B) ↦ A ^ 2 * B`.

## Main results

* `Polynomial.finite_monicsOfDegree`, `Polynomial.monicDegreeCount_eq_natCard_pow`,
  `Polynomial.monicDegreeCount_eq_card_pow`, `Polynomial.card_monicsFinset_eq_natCard_pow`,
  `Polynomial.card_monicsFinset_eq_card_pow`: finiteness and exact cardinality `q ^ d` over
  nontrivial semirings.
* `Polynomial.monicSquarefreesOfDegree_one_eq_monicsOfDegree`,
  `Polynomial.monicSquarefreesOfDegree_one`, `Polynomial.monicSquarefreeCount_one`: degree-`1`
  characterization over integral domains (`X + C a`, count `Nat.card R`).
* `Polynomial.existsUnique_monic_sq_mul_squarefree`,
  `Polynomial.Monic.two_mul_natDegree_add_natDegree_of_sq_mul_eq`: unique decomposition
  `P = A ^ 2 * B` with `A, B` monic and `B` squarefree over an arbitrary field `K`, and its degree
  identity `2 * A.natDegree + B.natDegree = P.natDegree`.
* `Polynomial.sum_natCard_pow_mul_monicSquarefreeCount`,
  `Polynomial.monicSquarefreeCount_add_natCard_pow_pred`,
  `Polynomial.monicSquarefreeCount_of_two_le`,
  `Polynomial.card_monicSquarefreesFinset_of_two_le`,
  `Polynomial.monicSquarefreeCount_eq_card_pow_sub_of_two_le`,
  `Polynomial.card_monicSquarefreesFinset_eq_card_pow_sub_of_two_le`: boundary counts, convolution
  identity, additive recurrence, and closed formula `q ^ n - q ^ (n - 1)` for `2 ≤ n`.
* `Polynomial.ratCast_monicSquarefreeCount_of_two_le`,
  `Polynomial.realCast_monicSquarefreeCount_of_two_le`,
  `Polynomial.ratCast_monicSquarefreeCount`, `Polynomial.realCast_monicSquarefreeCount`,
  `Polynomial.ratCast_monicSquarefreeCount_eq_card_of_two_le`,
  `Polynomial.realCast_monicSquarefreeCount_eq_card_of_two_le`,
  `Polynomial.ratCast_monicSquarefreeCount_eq_card`,
  `Polynomial.realCast_monicSquarefreeCount_eq_card`: multiplicative formulas in `ℚ` and `ℝ` both
  for `2 ≤ n` and uniformly for all `n : ℕ`.
* `Polynomial.monicSquarefreeCount_zmod_two_one`,
  `Polynomial.monicSquarefreeCount_zmod_two_one_ne_sub`,
  `Polynomial.monicSquarefreeCount_zmod_two_two`,
  `Polynomial.monicSquarefreeCount_zmod_three_three`,
  `Polynomial.monicDegreeCount_punit_one`, `Polynomial.monicDegreeCount_punit_one_ne_natCard_pow`,
  `Polynomial.X_sq_sub_one_mem_monicSquarefreesOfDegree_rat`,
  `Polynomial.X_sq_sub_one_notMem_monicIrreduciblesOfDegree_rat`,
  `Polynomial.X_sq_mem_monicsOfDegree_rat`,
  `Polynomial.X_sq_notMem_monicSquarefreesOfDegree_rat`: concrete finite-field evaluations and
  threshold/nontriviality/inclusion separation examples.

## References

* M. Rosen, *Number Theory in Function Fields*, Graduate Texts in Mathematics **210**, Springer,
  New York, 2002, `doi:10.1007/978-1-4757-6046-0`, ISBN 978-0-387-95335-9.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, 1997, `doi:10.1017/cbo9780511525926`.

## Tags

finite field, monic polynomial, squarefree polynomial, polynomial enumeration
-/

public section

namespace Polynomial

/-! ### Monic Polynomials of Prescribed Degree -/

section Semiring

variable (R : Type*) [Semiring R]

/-- The set of monic polynomials of natural degree `d` over a semiring `R`. -/
@[expose] def monicsOfDegree (d : ℕ) : Set R[X] :=
  {f | f.Monic ∧ f.natDegree = d}

/-- Unfolding identity for `Polynomial.monicsOfDegree`. -/
theorem monicsOfDegree_def (d : ℕ) :
    monicsOfDegree R d = {f | f.Monic ∧ f.natDegree = d} := by
  rfl

variable {R} in
/-- Membership in `Polynomial.monicsOfDegree R d` holds precisely when `f` is monic of natural
degree `d`. -/
@[simp, grind =]
theorem mem_monicsOfDegree_iff {d : ℕ} {f : R[X]} :
    f ∈ monicsOfDegree R d ↔ f.Monic ∧ f.natDegree = d := by
  rfl

variable {R} in
/-- Equivalence between membership in `Polynomial.monicsOfDegree R d` and Mathlib's
`Polynomial.IsMonicOfDegree`. -/
theorem mem_monicsOfDegree_iff_isMonicOfDegree {d : ℕ} {f : R[X]} :
    f ∈ monicsOfDegree R d ↔ f.IsMonicOfDegree d := by
  rw [mem_monicsOfDegree_iff, isMonicOfDegree_iff', and_comm]

/-- Over any semiring `R`, the unique monic polynomial of natural degree `0` is `1`. -/
@[simp]
theorem monicsOfDegree_zero : monicsOfDegree R 0 = {1} := by
  ext f
  rw [mem_monicsOfDegree_iff_isMonicOfDegree, isMonicOfDegree_zero_iff, Set.mem_singleton_iff]

/-- The number of monic polynomials of natural degree `d` over `R`, defined via `Nat.card` on
`Polynomial.monicsOfDegree R d` (evaluating to `0` if infinite). -/
@[expose] noncomputable def monicDegreeCount (d : ℕ) : ℕ :=
  Nat.card (monicsOfDegree R d)

/-- Unfolding identity for `Polynomial.monicDegreeCount`. -/
theorem monicDegreeCount_def (d : ℕ) :
    monicDegreeCount R d = Nat.card (monicsOfDegree R d) := by
  rfl

/-- Over any semiring `R`, there is exactly `1` monic polynomial of natural degree `0`. -/
@[simp]
theorem monicDegreeCount_zero : monicDegreeCount R 0 = 1 := by
  simp [monicDegreeCount]

variable {R} in
/-- The sets `monicsOfDegree R d` for distinct degrees `d` are pairwise disjoint. -/
theorem disjoint_monicsOfDegree {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    Disjoint (monicsOfDegree R d₁) (monicsOfDegree R d₂) :=
  Set.disjoint_left.mpr fun _ hf₁ hf₂ ↦
    hne ((mem_monicsOfDegree_iff.mp hf₁).2.symm.trans (mem_monicsOfDegree_iff.mp hf₂).2)

/-- Over any finite semiring `R`, the set of monic polynomials of natural degree `d` is finite,
via `Polynomial.monicEquivDegreeLT` and `Polynomial.degreeLTEquiv`. -/
theorem finite_monicsOfDegree [Finite R] (d : ℕ) : (monicsOfDegree R d).Finite := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Set.toFinite _
  · have : Finite (degreeLT R d) := .of_equiv _ (degreeLTEquiv R d).toEquiv.symm
    exact Set.finite_coe_iff.mp (.of_equiv _ (monicEquivDegreeLT d).symm)

/-- The canonical `Finset R[X]` of monic polynomials of natural degree `d` over a finite semiring
`R`, built from `Polynomial.finite_monicsOfDegree`. -/
@[expose] noncomputable def monicsFinset [Finite R] (d : ℕ) : Finset R[X] :=
  (finite_monicsOfDegree R d).toFinset

/-- Unfolding identity for `Polynomial.monicsFinset`. -/
theorem monicsFinset_def [Finite R] (d : ℕ) :
    monicsFinset R d = (finite_monicsOfDegree R d).toFinset := by
  rfl

variable {R} in
/-- Membership in `Polynomial.monicsFinset R d` characterizes monic polynomials of natural degree
`d`. -/
@[simp, grind =]
theorem mem_monicsFinset [Finite R] {d : ℕ} {f : R[X]} :
    f ∈ monicsFinset R d ↔ f.Monic ∧ f.natDegree = d := by
  simp [monicsFinset]

/-- Coercing `Polynomial.monicsFinset R d` to `Set R[X]` recovers `Polynomial.monicsOfDegree R d`.
-/
@[simp]
theorem coe_monicsFinset [Finite R] (d : ℕ) :
    (monicsFinset R d : Set R[X]) = monicsOfDegree R d :=
  Set.Finite.coe_toFinset (finite_monicsOfDegree R d)

/-- Over any finite semiring `R`, the finset of degree-`0` monic polynomials is `{1}`. -/
@[simp]
theorem monicsFinset_zero [Finite R] : monicsFinset R 0 = {1} := by
  ext f
  rw [mem_monicsFinset, ← mem_monicsOfDegree_iff, monicsOfDegree_zero, Set.mem_singleton_iff,
    Finset.mem_singleton]

/-- The cardinality of `Polynomial.monicsFinset R d` equals `Polynomial.monicDegreeCount R d`. -/
@[simp]
theorem card_monicsFinset [Finite R] (d : ℕ) :
    (monicsFinset R d).card = monicDegreeCount R d := by
  rw [monicsFinset, monicDegreeCount, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (finite_monicsOfDegree R d)]

variable {R} in
/-- The finsets `monicsFinset R d` for distinct degrees `d` are pairwise disjoint. -/
theorem disjoint_monicsFinset [Finite R] {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    Disjoint (monicsFinset R d₁) (monicsFinset R d₂) :=
  Finset.disjoint_left.mpr fun _ hf₁ hf₂ ↦
    hne ((mem_monicsFinset.mp hf₁).2.symm.trans (mem_monicsFinset.mp hf₂).2)

variable {R} in
/-- Over any semiring `R`, if `A` and `B` are monic polynomials satisfying `A ^ 2 * B = P`, then
`2 * A.natDegree + B.natDegree = P.natDegree`. -/
theorem Monic.two_mul_natDegree_add_natDegree_of_sq_mul_eq {A B P : R[X]}
    (hA : A.Monic) (hB : B.Monic) (hP : A ^ 2 * B = P) :
    2 * A.natDegree + B.natDegree = P.natDegree := by
  rw [← hP, (hA.pow 2).natDegree_mul hB, hA.natDegree_pow 2]

end Semiring

section NontrivialSemiring

variable (R : Type*) [Semiring R] [Nontrivial R]

/-- Over a nontrivial semiring `R`, `Polynomial.monicsOfDegree R d` is in bijection with the tuple
space `Fin d → R` of lower-degree coefficients via `Polynomial.monicEquivDegreeLT` and
`Polynomial.degreeLTEquiv`. -/
@[expose] noncomputable def monicsOfDegreeEquivFin (d : ℕ) : monicsOfDegree R d ≃ (Fin d → R) :=
  (monicEquivDegreeLT d).trans (degreeLTEquiv R d).toEquiv

/-- Evaluating `Polynomial.monicsOfDegreeEquivFin R d` at index `i : Fin d` extracts the `i`-th
coefficient of the underlying monic polynomial. -/
@[simp]
theorem monicsOfDegreeEquivFin_apply (d : ℕ) (f : monicsOfDegree R d) (i : Fin d) :
    monicsOfDegreeEquivFin R d f i = (f : R[X]).coeff i := by
  simp only [monicsOfDegreeEquivFin]
  change (f : R[X]).eraseLead.coeff i = (f : R[X]).coeff i
  have hfdeg : (f : R[X]).natDegree = d := (mem_monicsOfDegree_iff.mp f.2).2
  exact eraseLead_coeff_of_ne i (by have := i.isLt; omega)

/-- Over any nontrivial semiring `R`, `Polynomial.monicDegreeCount R d` equals `Nat.card R ^ d`
(both when `R` is finite and when `R` is infinite, where `Nat.card R = 0`). -/
theorem monicDegreeCount_eq_natCard_pow (d : ℕ) :
    monicDegreeCount R d = Nat.card R ^ d := by
  rw [monicDegreeCount, Nat.card_congr (monicsOfDegreeEquivFin R d), Nat.card_fun, Nat.card_fin]

/-- Over a nontrivial semiring `R` with `[Fintype R]`, `Polynomial.monicDegreeCount R d` equals
`Fintype.card R ^ d`. -/
theorem monicDegreeCount_eq_card_pow [Fintype R] (d : ℕ) :
    monicDegreeCount R d = Fintype.card R ^ d := by
  rw [monicDegreeCount_eq_natCard_pow, Nat.card_eq_fintype_card]

/-- Over a nontrivial finite semiring `R`, the cardinality of `Polynomial.monicsFinset R d` equals
`Nat.card R ^ d`. -/
theorem card_monicsFinset_eq_natCard_pow [Finite R] (d : ℕ) :
    (monicsFinset R d).card = Nat.card R ^ d := by
  rw [card_monicsFinset, monicDegreeCount_eq_natCard_pow]

/-- Over a nontrivial semiring `R` with `[Fintype R]`, the cardinality of
`Polynomial.monicsFinset R d` equals `Fintype.card R ^ d`. -/
theorem card_monicsFinset_eq_card_pow [Fintype R] (d : ℕ) :
    (monicsFinset R d).card = Fintype.card R ^ d := by
  rw [card_monicsFinset, monicDegreeCount_eq_card_pow]

end NontrivialSemiring

/-! ### Monic Squarefree Polynomials of Prescribed Degree -/

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The set of monic squarefree polynomials of natural degree `d` over a commutative semiring `R`.
-/
@[expose] def monicSquarefreesOfDegree (d : ℕ) : Set R[X] :=
  {f | f.Monic ∧ Squarefree f ∧ f.natDegree = d}

/-- Unfolding identity for `Polynomial.monicSquarefreesOfDegree`. -/
theorem monicSquarefreesOfDegree_def (d : ℕ) :
    monicSquarefreesOfDegree R d = {f | f.Monic ∧ Squarefree f ∧ f.natDegree = d} := by
  rfl

variable {R} in
/-- Membership in `Polynomial.monicSquarefreesOfDegree R d` holds precisely when `f` is monic,
squarefree in `R[X]`, and of natural degree `d`. -/
@[simp, grind =]
theorem mem_monicSquarefreesOfDegree_iff {d : ℕ} {f : R[X]} :
    f ∈ monicSquarefreesOfDegree R d ↔ f.Monic ∧ Squarefree f ∧ f.natDegree = d := by
  rfl

/-- Every monic squarefree polynomial of degree `d` is a monic polynomial of degree `d`. -/
theorem monicSquarefreesOfDegree_subset_monicsOfDegree (d : ℕ) :
    monicSquarefreesOfDegree R d ⊆ monicsOfDegree R d :=
  fun _ hf ↦ ⟨hf.1, hf.2.2⟩

/-- Every monic irreducible polynomial of degree `d` over a commutative semiring `R` is monic and
squarefree of degree `d`. -/
theorem monicIrreduciblesOfDegree_subset_monicSquarefreesOfDegree (d : ℕ) :
    monicIrreduciblesOfDegree R d ⊆ monicSquarefreesOfDegree R d := by
  intro f hf
  rw [mem_monicIrreduciblesOfDegree_iff] at hf
  exact ⟨hf.1, hf.2.1.squarefree, hf.2.2⟩

/-- Over any commutative semiring `R`, the unique monic squarefree polynomial of natural degree `0`
is `1`. -/
@[simp]
theorem monicSquarefreesOfDegree_zero : monicSquarefreesOfDegree R 0 = {1} := by
  ext f
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hmon : f ∈ monicsOfDegree R 0 := ⟨hf.1, hf.2.2⟩
    rwa [monicsOfDegree_zero] at hmon
  · rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨monic_one, squarefree_one, natDegree_one⟩

/-- The number of monic squarefree polynomials of natural degree `d` over `R`, defined via
`Nat.card` on `Polynomial.monicSquarefreesOfDegree R d` (evaluating to `0` if infinite). -/
@[expose] noncomputable def monicSquarefreeCount (d : ℕ) : ℕ :=
  Nat.card (monicSquarefreesOfDegree R d)

/-- Unfolding identity for `Polynomial.monicSquarefreeCount`. -/
theorem monicSquarefreeCount_def (d : ℕ) :
    monicSquarefreeCount R d = Nat.card (monicSquarefreesOfDegree R d) := by
  rfl

/-- Over any commutative semiring `R`, there is exactly `1` monic squarefree polynomial of natural
degree `0`. -/
@[simp]
theorem monicSquarefreeCount_zero : monicSquarefreeCount R 0 = 1 := by
  simp [monicSquarefreeCount]

variable {R} in
/-- The sets `monicSquarefreesOfDegree R d` for distinct degrees `d` are pairwise disjoint. -/
theorem disjoint_monicSquarefreesOfDegree {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    Disjoint (monicSquarefreesOfDegree R d₁) (monicSquarefreesOfDegree R d₂) :=
  Set.disjoint_left.mpr fun _ hf₁ hf₂ ↦
    hne ((mem_monicSquarefreesOfDegree_iff.mp hf₁).2.2.symm.trans
      (mem_monicSquarefreesOfDegree_iff.mp hf₂).2.2)

/-- Over any finite commutative semiring `R`, the set of monic squarefree polynomials of natural
degree `d` is finite. -/
theorem finite_monicSquarefreesOfDegree [Finite R] (d : ℕ) :
    (monicSquarefreesOfDegree R d).Finite :=
  (finite_monicsOfDegree R d).subset (monicSquarefreesOfDegree_subset_monicsOfDegree R d)

/-- The canonical `Finset R[X]` of monic squarefree polynomials of natural degree `d` over a finite
commutative semiring `R`, built from `Polynomial.finite_monicSquarefreesOfDegree`. -/
@[expose] noncomputable def monicSquarefreesFinset [Finite R] (d : ℕ) : Finset R[X] :=
  (finite_monicSquarefreesOfDegree R d).toFinset

/-- Unfolding identity for `Polynomial.monicSquarefreesFinset`. -/
theorem monicSquarefreesFinset_def [Finite R] (d : ℕ) :
    monicSquarefreesFinset R d = (finite_monicSquarefreesOfDegree R d).toFinset := by
  rfl

variable {R} in
/-- Membership in `Polynomial.monicSquarefreesFinset R d` characterizes monic squarefree
polynomials of natural degree `d`. -/
@[simp, grind =]
theorem mem_monicSquarefreesFinset [Finite R] {d : ℕ} {f : R[X]} :
    f ∈ monicSquarefreesFinset R d ↔ f.Monic ∧ Squarefree f ∧ f.natDegree = d := by
  simp [monicSquarefreesFinset]

/-- Coercing `Polynomial.monicSquarefreesFinset R d` to `Set R[X]` recovers
`Polynomial.monicSquarefreesOfDegree R d`. -/
@[simp]
theorem coe_monicSquarefreesFinset [Finite R] (d : ℕ) :
    (monicSquarefreesFinset R d : Set R[X]) = monicSquarefreesOfDegree R d :=
  Set.Finite.coe_toFinset (finite_monicSquarefreesOfDegree R d)

/-- Over any finite commutative semiring `R`, the finset of degree-`0` monic squarefree polynomials
is `{1}`. -/
@[simp]
theorem monicSquarefreesFinset_zero [Finite R] : monicSquarefreesFinset R 0 = {1} := by
  ext f
  rw [mem_monicSquarefreesFinset, ← mem_monicSquarefreesOfDegree_iff,
    monicSquarefreesOfDegree_zero, Set.mem_singleton_iff, Finset.mem_singleton]

/-- The cardinality of `Polynomial.monicSquarefreesFinset R d` equals
`Polynomial.monicSquarefreeCount R d`. -/
@[simp]
theorem card_monicSquarefreesFinset [Finite R] (d : ℕ) :
    (monicSquarefreesFinset R d).card = monicSquarefreeCount R d := by
  rw [monicSquarefreesFinset, monicSquarefreeCount, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (finite_monicSquarefreesOfDegree R d)]

variable {R} in
/-- The finsets `monicSquarefreesFinset R d` for distinct degrees `d` are pairwise disjoint. -/
theorem disjoint_monicSquarefreesFinset [Finite R] {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    Disjoint (monicSquarefreesFinset R d₁) (monicSquarefreesFinset R d₂) :=
  Finset.disjoint_left.mpr fun _ hf₁ hf₂ ↦
    hne ((mem_monicSquarefreesFinset.mp hf₁).2.2.symm.trans
      (mem_monicSquarefreesFinset.mp hf₂).2.2)

/-- Over a finite commutative semiring `R`, `monicSquarefreesFinset R d` is a sub-finset of
`monicsFinset R d`. -/
theorem monicSquarefreesFinset_subset_monicsFinset [Finite R] (d : ℕ) :
    monicSquarefreesFinset R d ⊆ monicsFinset R d :=
  fun _ hf ↦ mem_monicsFinset.mpr ⟨(mem_monicSquarefreesFinset.mp hf).1,
    (mem_monicSquarefreesFinset.mp hf).2.2⟩

/-- Over a finite commutative semiring `R`, the count of monic squarefree polynomials of degree `d`
is at most the count of all monic polynomials of degree `d`. -/
theorem monicSquarefreeCount_le_monicDegreeCount [Finite R] (d : ℕ) :
    monicSquarefreeCount R d ≤ monicDegreeCount R d := by
  rw [← card_monicSquarefreesFinset, ← card_monicsFinset]
  exact Finset.card_le_card (monicSquarefreesFinset_subset_monicsFinset R d)

end CommSemiring

section Domain

variable (R : Type*) [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, every monic polynomial of degree `1` is irreducible and hence
squarefree, so `monicSquarefreesOfDegree R 1` coincides with `monicsOfDegree R 1`. -/
theorem monicSquarefreesOfDegree_one_eq_monicsOfDegree :
    monicSquarefreesOfDegree R 1 = monicsOfDegree R 1 := by
  refine Set.Subset.antisymm (monicSquarefreesOfDegree_subset_monicsOfDegree R 1) fun f hf ↦ ?_
  obtain ⟨hmon, hdeg⟩ := hf
  have hfeq : f = X - C (-f.coeff 0) := by
    rw [C_neg, sub_neg_eq_add, ← hmon.eq_X_add_C hdeg]
  exact ⟨hmon, hfeq ▸ (irreducible_X_sub_C (-f.coeff 0)).squarefree, hdeg⟩

/-- Over an integral domain `R`, the monic squarefree polynomials of degree `1` are precisely the
polynomials `X + C a` for `a : R`. -/
theorem monicSquarefreesOfDegree_one :
    monicSquarefreesOfDegree R 1 = Set.range fun a : R ↦ X + C a := by
  rw [monicSquarefreesOfDegree_one_eq_monicsOfDegree]
  ext f
  rw [mem_monicsOfDegree_iff_isMonicOfDegree, isMonicOfDegree_one_iff, Set.mem_range]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩

/-- Over any integral domain `R` (in particular over any field), `monicSquarefreeCount R 1` equals
`Nat.card R`. -/
@[simp]
theorem monicSquarefreeCount_one : monicSquarefreeCount R 1 = Nat.card R := by
  rw [monicSquarefreeCount, monicSquarefreesOfDegree_one_eq_monicsOfDegree, ← monicDegreeCount,
    monicDegreeCount_eq_natCard_pow, pow_one]

end Domain

/-! ### Unique Monic Square-Times-Squarefree Decomposition over a Field -/

section FieldDecomposition

private lemma exists_monic_sq_mul_squarefree_aux {K : Type*} [Field K] :
    ∀ (m : ℕ) {P : K[X]}, P.Monic → P.natDegree = m →
      ∃ q : K[X] × K[X], q.1.Monic ∧ q.2.Monic ∧ Squarefree q.2 ∧ q.1 ^ 2 * q.2 = P := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P hP hm
    by_cases hsq : Squarefree P
    · -- Step 1: If `P` is already squarefree, take `(A, B) = (1, P)`.
      exact ⟨(1, P), monic_one, hP, hsq, by simp⟩
    · -- Step 2: Otherwise split off a normalized non-unit squared factor `d₁ ^ 2`.
      rw [Squarefree] at hsq
      push Not at hsq
      obtain ⟨d, hd_dvd, hd_nunit⟩ := hsq
      obtain ⟨R, hPR⟩ := hd_dvd
      have hd0 : d ≠ 0 := by
        rintro rfl
        simp only [zero_mul] at hPR
        exact hP.ne_zero hPR
      have hlc : d.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd0
      set d₁ : K[X] := C d.leadingCoeff⁻¹ * d
      have hd₁_mon : d₁.Monic := by
        dsimp [d₁]
        rw [mul_comm]
        exact monic_mul_leadingCoeff_inv hd0
      have hd₁_deg : 0 < d₁.natDegree := by
        dsimp [d₁]
        rw [natDegree_C_mul (inv_ne_zero hlc)]
        exact Nat.pos_of_ne_zero fun hdeg0 ↦
          hd_nunit (by
            rw [eq_C_of_natDegree_eq_zero hdeg0]
            exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by rwa [← hdeg0, ← leadingCoeff])))
      set P₁ : K[X] := C (d.leadingCoeff ^ 2) * R
      have hfact : d₁ ^ 2 * P₁ = P := by
        dsimp [d₁, P₁]
        calc (C d.leadingCoeff⁻¹ * d) ^ 2 * (C (d.leadingCoeff ^ 2) * R)
            = C (d.leadingCoeff⁻¹ ^ 2 * d.leadingCoeff ^ 2) * (d * d * R) := by
              rw [C_mul, C_pow, C_pow]
              ring
          _ = C 1 * P := by
              rw [← mul_pow, inv_mul_cancel₀ hlc, one_pow, hPR]
          _ = P := by simp
      -- Step 3: Apply strong induction on `P₁` of strictly smaller degree `P₁.natDegree < m`.
      have hP₁_mon : P₁.Monic := (hd₁_mon.pow 2).of_mul_monic_left (hfact ▸ hP)
      have hdeg_eq := hd₁_mon.two_mul_natDegree_add_natDegree_of_sq_mul_eq hP₁_mon hfact
      have hP₁_lt : P₁.natDegree < m := by omega
      obtain ⟨⟨A₁, B⟩, hA₁, hB, hB_sq, hAB⟩ := ih P₁.natDegree hP₁_lt hP₁_mon rfl
      dsimp only at hA₁ hB hB_sq hAB
      refine ⟨(d₁ * A₁, B), hd₁_mon.mul hA₁, hB, hB_sq, ?_⟩
      calc (d₁ * A₁) ^ 2 * B = d₁ ^ 2 * (A₁ ^ 2 * B) := by ring
        _ = d₁ ^ 2 * P₁ := by rw [hAB]
        _ = P := hfact

/-- **Unique Monic Squarefree Decomposition**: over any field `K` (of arbitrary characteristic),
every monic polynomial `P : K[X]` factors uniquely as `P = q.1 ^ 2 * q.2` where `q.1` and `q.2` are
monic and `q.2` is squarefree. -/
theorem existsUnique_monic_sq_mul_squarefree {K : Type*} [Field K] {P : K[X]} (hP : P.Monic) :
    ∃! q : K[X] × K[X], q.1.Monic ∧ q.2.Monic ∧ Squarefree q.2 ∧ q.1 ^ 2 * q.2 = P := by
  classical
  -- Step 1: Extract an existential witness `(A₂, B₂)` from degree induction.
  obtain ⟨⟨A₂, B₂⟩, hA₂, hB₂, hB₂_sq, heq₂⟩ :=
    exists_monic_sq_mul_squarefree_aux P.natDegree hP rfl
  dsimp only at hA₂ hB₂ hB₂_sq heq₂
  refine ⟨(A₂, B₂), ⟨hA₂, hB₂, hB₂_sq, heq₂⟩, ?_⟩
  -- Step 2: Prove uniqueness for any competing monic pair `(A₁, B₁)`.
  rintro ⟨A₁, B₁⟩ ⟨hA₁, hB₁, hB₁_sq, heq₁⟩
  dsimp only at hA₁ hB₁ hB₁_sq heq₁
  have hrel : A₁ ^ 2 * B₁ = A₂ ^ 2 * B₂ := heq₁.trans heq₂.symm
  have hsq_mul : IsSquare ((B₁ * B₂) * A₂ ^ 2) :=
    ⟨A₁ * B₁, by linear_combination B₁ * hrel.symm⟩
  have hsq_B : IsSquare (B₁ * B₂) :=
    IsSquare.of_mul_right (hA₂.pow 2).ne_zero hsq_mul ⟨A₂, sq A₂⟩
  have hB_eq : B₁ = B₂ :=
    eq_of_monic_of_associated hB₁ hB₂ (hB₁_sq.associated_of_isSquare_mul hB₂_sq hsq_B)
  have hAsq : A₁ ^ 2 = A₂ ^ 2 := mul_right_cancel₀ hB₂.ne_zero (hB_eq ▸ hrel)
  -- Step 3: Resolve `A₁ ^ 2 = A₂ ^ 2` by comparing monic leading coefficients (`1 = -1` in char 2).
  have hfac : (A₁ - A₂) * (A₁ + A₂) = 0 := by linear_combination hAsq
  have hA_eq : A₁ = A₂ := by
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · have hneg : A₁ = -A₂ := eq_neg_of_add_eq_zero_left hadd
      have h1 : (1 : K) = -1 := by
        simpa [hA₁.leadingCoeff, hA₂.leadingCoeff] using congrArg leadingCoeff hneg
      rw [hneg, ← neg_one_smul K A₂, ← h1, one_smul]
  exact Prod.ext hA_eq hB_eq

/-- Over any field `K` and degree `n : ℕ`, the multiplication map `(k, A, B) ↦ A ^ 2 * B` is a
bijection from `(k : Fin (n / 2 + 1)) × monicsOfDegree K k × monicSquarefreesOfDegree K (n - 2 * k)`
onto `monicsOfDegree K n`. -/
@[expose] noncomputable def monicSqMulSquarefreeEquiv (K : Type*) [Field K] (n : ℕ) :
    (Σ k : Fin (n / 2 + 1), monicsOfDegree K k × monicSquarefreesOfDegree K (n - 2 * k)) ≃
      monicsOfDegree K n :=
  Equiv.ofBijective
    (fun x ↦ ⟨(x.2.1 : K[X]) ^ 2 * (x.2.2 : K[X]),
      ((mem_monicsOfDegree_iff.mp x.2.1.2).1.pow 2).mul
        (mem_monicSquarefreesOfDegree_iff.mp x.2.2.2).1, by
        have hk : 2 * (x.1 : ℕ) ≤ n := by omega
        have hA := mem_monicsOfDegree_iff.mp x.2.1.2
        have hB := mem_monicSquarefreesOfDegree_iff.mp x.2.2.2
        rw [(hA.1.pow 2).natDegree_mul hB.1, hA.1.natDegree_pow 2, hA.2, hB.2.2]
        omega⟩)
    ⟨by
      -- Step 1: Injectivity via `existsUnique_monic_sq_mul_squarefree`.
      rintro ⟨k₁, ⟨A₁, hA₁'⟩, ⟨B₁, hB₁'⟩⟩ ⟨k₂, ⟨A₂, hA₂'⟩, ⟨B₂, hB₂'⟩⟩ h
      have hA₁ := mem_monicsOfDegree_iff.mp hA₁'
      have hB₁ := mem_monicSquarefreesOfDegree_iff.mp hB₁'
      have hA₂ := mem_monicsOfDegree_iff.mp hA₂'
      have hB₂ := mem_monicSquarefreesOfDegree_iff.mp hB₂'
      have hm : A₁ ^ 2 * B₁ = A₂ ^ 2 * B₂ := Subtype.ext_iff.mp h
      have huniq : (A₁, B₁) = (A₂, B₂) :=
        (existsUnique_monic_sq_mul_squarefree ((hA₁.1.pow 2).mul hB₁.1)).unique
          ⟨hA₁.1, hB₁.1, hB₁.2.1, rfl⟩ ⟨hA₂.1, hB₂.1, hB₂.2.1, hm.symm⟩
      have hA_eq : A₁ = A₂ := congrArg Prod.fst huniq
      have hB_eq : B₁ = B₂ := congrArg Prod.snd huniq
      have hk_eq : k₁ = k₂ := Fin.ext (by rw [← hA₁.2, hA_eq, hA₂.2])
      subst hk_eq
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hA_eq) (Subtype.ext hB_eq))),
    by
      -- Step 2: Surjectivity by decomposing any degree-`n` monic polynomial `P`.
      rintro ⟨P, hP'⟩
      obtain ⟨hP_mon, hP_deg⟩ := mem_monicsOfDegree_iff.mp hP'
      obtain ⟨⟨A, B⟩, ⟨hA, hB, hB_sq, hAB⟩, -⟩ := existsUnique_monic_sq_mul_squarefree hP_mon
      dsimp only at hA hB hB_sq hAB
      have hdeg := hA.two_mul_natDegree_add_natDegree_of_sq_mul_eq hB hAB
      have hk_lt : A.natDegree < n / 2 + 1 := by omega
      have hB_deg : B.natDegree = n - 2 * A.natDegree := by omega
      exact ⟨⟨⟨A.natDegree, hk_lt⟩, ⟨A, mem_monicsOfDegree_iff.mpr ⟨hA, rfl⟩⟩,
        ⟨B, mem_monicSquarefreesOfDegree_iff.mpr ⟨hB, hB_sq, hB_deg⟩⟩⟩, Subtype.ext hAB⟩⟩

/-- Applying `Polynomial.monicSqMulSquarefreeEquiv K n` computes `(A : K[X]) ^ 2 * (B : K[X])`. -/
@[simp]
theorem coe_monicSqMulSquarefreeEquiv_apply (K : Type*) [Field K] (n : ℕ)
    (x : Σ k : Fin (n / 2 + 1), monicsOfDegree K k × monicSquarefreesOfDegree K (n - 2 * k)) :
    (monicSqMulSquarefreeEquiv K n x : K[X]) = (x.2.1 : K[X]) ^ 2 * (x.2.2 : K[X]) := by
  rfl

end FieldDecomposition

/-! ### Exact Enumeration over Finite Fields -/

section FiniteFieldEnumeration

variable (K : Type*) [Field K] [Finite K]

/-- **Squarefree Convolution Identity**: over any finite field `K` and degree `n : ℕ`,
`∑ k ∈ Finset.range (n / 2 + 1), Nat.card K ^ k * monicSquarefreeCount K (n - 2 * k)` equals
`Nat.card K ^ n`. -/
theorem sum_natCard_pow_mul_monicSquarefreeCount (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1), Nat.card K ^ k * monicSquarefreeCount K (n - 2 * k) =
      Nat.card K ^ n := by
  have : ∀ k : Fin (n / 2 + 1), Finite (monicsOfDegree K k) :=
    fun k ↦ finite_monicsOfDegree K k
  have : ∀ k : Fin (n / 2 + 1), Finite (monicSquarefreesOfDegree K (n - 2 * k)) :=
    fun k ↦ finite_monicSquarefreesOfDegree K (n - 2 * k)
  have hcard :
      Nat.card
        (Σ k : Fin (n / 2 + 1), monicsOfDegree K k × monicSquarefreesOfDegree K (n - 2 * k)) =
      Nat.card K ^ n := by
    rw [Nat.card_congr (monicSqMulSquarefreeEquiv K n),
      ← monicDegreeCount_def, monicDegreeCount_eq_natCard_pow]
  rw [← hcard, Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.card_prod, ← monicDegreeCount_def, ← monicSquarefreeCount_def,
    monicDegreeCount_eq_natCard_pow]

/-- **Additive Recurrence for Monic Squarefree Polynomials**: over any finite field `K` and degree
`2 ≤ n`, `monicSquarefreeCount K n + Nat.card K ^ (n - 1) = Nat.card K ^ n`. -/
theorem monicSquarefreeCount_add_natCard_pow_pred {n : ℕ} (hn : 2 ≤ n) :
    monicSquarefreeCount K n + Nat.card K ^ (n - 1) = Nat.card K ^ n := by
  have hconv := sum_natCard_pow_mul_monicSquarefreeCount K n
  have hdiv : n / 2 + 1 = ((n - 2) / 2 + 1) + 1 := by omega
  rw [hdiv, Finset.sum_range_succ', pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero] at hconv
  have htail : ∑ j ∈ Finset.range ((n - 2) / 2 + 1),
      Nat.card K ^ (j + 1) * monicSquarefreeCount K (n - 2 * (j + 1)) =
      Nat.card K ^ (n - 1) := by
    have hcongr : ∑ j ∈ Finset.range ((n - 2) / 2 + 1),
        Nat.card K ^ (j + 1) * monicSquarefreeCount K (n - 2 * (j + 1)) =
        Nat.card K * ∑ j ∈ Finset.range ((n - 2) / 2 + 1),
          Nat.card K ^ j * monicSquarefreeCount K (n - 2 - 2 * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_assoc, show n - 2 * (j + 1) = n - 2 - 2 * j by omega]
    rw [hcongr, sum_natCard_pow_mul_monicSquarefreeCount K (n - 2), ← pow_succ',
      show n - 2 + 1 = n - 1 by omega]
  rw [htail, add_comm] at hconv
  exact hconv

/-- **Exact Count of Monic Squarefree Polynomials**: over any finite field `K` and degree `2 ≤ n`,
there are `Nat.card K ^ n - Nat.card K ^ (n - 1)` monic squarefree polynomials of degree `n`. -/
theorem monicSquarefreeCount_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    monicSquarefreeCount K n = Nat.card K ^ n - Nat.card K ^ (n - 1) := by
  have h := monicSquarefreeCount_add_natCard_pow_pred K hn
  omega

/-- Over any finite field `K` and degree `2 ≤ n`, the cardinality of
`Polynomial.monicSquarefreesFinset K n` equals `Nat.card K ^ n - Nat.card K ^ (n - 1)`. -/
theorem card_monicSquarefreesFinset_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (monicSquarefreesFinset K n).card = Nat.card K ^ n - Nat.card K ^ (n - 1) := by
  rw [card_monicSquarefreesFinset, monicSquarefreeCount_of_two_le K hn]

private lemma cast_monicSquarefreeCount_of_two_le {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 2 ≤ n) :
    ((monicSquarefreeCount K n : ℕ) : F) =
      (1 - 1 / (Nat.card K : F)) * (Nat.card K : F) ^ n := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hq0 : (Nat.card K : F) ≠ 0 := by exact_mod_cast (by omega : Nat.card K ≠ 0)
  have hadd : ((monicSquarefreeCount K n : ℕ) : F) + (Nat.card K : F) ^ (n - 1) =
      (Nat.card K : F) ^ n := by
    exact_mod_cast monicSquarefreeCount_add_natCard_pow_pred K hn
  have hpow : (Nat.card K : F) ^ n = (Nat.card K : F) * (Nat.card K : F) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
  rw [eq_sub_of_add_eq hadd, hpow]
  field_simp

private lemma cast_monicSquarefreeCount {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ((monicSquarefreeCount K n : ℕ) : F) =
      (1 - 1 / (Nat.card K : F)) ^ (if 2 ≤ n then 1 else 0) * (Nat.card K : F) ^ n := by
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [ite_eq_left (by omega : 2 ≤ n + 2), pow_one]
    exact cast_monicSquarefreeCount_of_two_le K (by omega)

/-- **Rational Multiplicative Formula (`2 ≤ n`)**: over any finite field `K` and degree `2 ≤ n`,
`((monicSquarefreeCount K n : ℕ) : ℚ) = (1 - 1 / (Nat.card K : ℚ)) * (Nat.card K : ℚ) ^ n`. -/
theorem ratCast_monicSquarefreeCount_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ((monicSquarefreeCount K n : ℕ) : ℚ) =
      (1 - 1 / (Nat.card K : ℚ)) * (Nat.card K : ℚ) ^ n :=
  cast_monicSquarefreeCount_of_two_le K hn

/-- **Real Multiplicative Formula (`2 ≤ n`)**: over any finite field `K` and degree `2 ≤ n`,
`((monicSquarefreeCount K n : ℕ) : ℝ) = (1 - 1 / (Nat.card K : ℝ)) * (Nat.card K : ℝ) ^ n`. -/
theorem realCast_monicSquarefreeCount_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ((monicSquarefreeCount K n : ℕ) : ℝ) =
      (1 - 1 / (Nat.card K : ℝ)) * (Nat.card K : ℝ) ^ n :=
  cast_monicSquarefreeCount_of_two_le K hn

/-- **Unified Rational Formula for All Degrees**: over any finite field `K` and any `n : ℕ`,
`((monicSquarefreeCount K n : ℕ) : ℚ)` equals
`(1 - 1 / (Nat.card K : ℚ)) ^ (if 2 ≤ n then 1 else 0) * (Nat.card K : ℚ) ^ n`. -/
theorem ratCast_monicSquarefreeCount (n : ℕ) :
    ((monicSquarefreeCount K n : ℕ) : ℚ) =
      (1 - 1 / (Nat.card K : ℚ)) ^ (if 2 ≤ n then 1 else 0) * (Nat.card K : ℚ) ^ n :=
  cast_monicSquarefreeCount K n

/-- **Unified Real Formula for All Degrees**: over any finite field `K` and any `n : ℕ`,
`((monicSquarefreeCount K n : ℕ) : ℝ)` equals
`(1 - 1 / (Nat.card K : ℝ)) ^ (if 2 ≤ n then 1 else 0) * (Nat.card K : ℝ) ^ n`. -/
theorem realCast_monicSquarefreeCount (n : ℕ) :
    ((monicSquarefreeCount K n : ℕ) : ℝ) =
      (1 - 1 / (Nat.card K : ℝ)) ^ (if 2 ≤ n then 1 else 0) * (Nat.card K : ℝ) ^ n :=
  cast_monicSquarefreeCount K n

end FiniteFieldEnumeration

section FintypeFieldEnumeration

variable (K : Type*) [Field K] [Fintype K]

/-- `Fintype.card` variant of `Polynomial.monicSquarefreeCount_of_two_le`: over a field `K` with
`[Fintype K]` and `2 ≤ n`,
`monicSquarefreeCount K n = Fintype.card K ^ n - Fintype.card K ^ (n - 1)`. -/
theorem monicSquarefreeCount_eq_card_pow_sub_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    monicSquarefreeCount K n = Fintype.card K ^ n - Fintype.card K ^ (n - 1) := by
  rw [monicSquarefreeCount_of_two_le K hn, Nat.card_eq_fintype_card]

/-- `Fintype.card` variant of `Polynomial.card_monicSquarefreesFinset_of_two_le`: over a field `K`
with `[Fintype K]` and `2 ≤ n`,
`(monicSquarefreesFinset K n).card = Fintype.card K ^ n - Fintype.card K ^ (n - 1)`. -/
theorem card_monicSquarefreesFinset_eq_card_pow_sub_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (monicSquarefreesFinset K n).card = Fintype.card K ^ n - Fintype.card K ^ (n - 1) := by
  rw [card_monicSquarefreesFinset_of_two_le K hn, Nat.card_eq_fintype_card]

/-- `Fintype.card` rational multiplicative formula for `2 ≤ n`. -/
theorem ratCast_monicSquarefreeCount_eq_card_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ((monicSquarefreeCount K n : ℕ) : ℚ) =
      (1 - 1 / (Fintype.card K : ℚ)) * (Fintype.card K : ℚ) ^ n := by
  rw [ratCast_monicSquarefreeCount_of_two_le K hn, Nat.card_eq_fintype_card]

/-- `Fintype.card` real multiplicative formula for `2 ≤ n`. -/
theorem realCast_monicSquarefreeCount_eq_card_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ((monicSquarefreeCount K n : ℕ) : ℝ) =
      (1 - 1 / (Fintype.card K : ℝ)) * (Fintype.card K : ℝ) ^ n := by
  rw [realCast_monicSquarefreeCount_of_two_le K hn, Nat.card_eq_fintype_card]

/-- `Fintype.card` unified rational formula for all `n : ℕ`. -/
theorem ratCast_monicSquarefreeCount_eq_card (n : ℕ) :
    ((monicSquarefreeCount K n : ℕ) : ℚ) =
      (1 - 1 / (Fintype.card K : ℚ)) ^ (if 2 ≤ n then 1 else 0) * (Fintype.card K : ℚ) ^ n := by
  rw [ratCast_monicSquarefreeCount K n, Nat.card_eq_fintype_card]

/-- `Fintype.card` unified real formula for all `n : ℕ`. -/
theorem realCast_monicSquarefreeCount_eq_card (n : ℕ) :
    ((monicSquarefreeCount K n : ℕ) : ℝ) =
      (1 - 1 / (Fintype.card K : ℝ)) ^ (if 2 ≤ n then 1 else 0) * (Fintype.card K : ℝ) ^ n := by
  rw [realCast_monicSquarefreeCount K n, Nat.card_eq_fintype_card]

end FintypeFieldEnumeration

/-! ### Concrete Benchmarks and Sharpness Witnesses -/

section Witnesses

/-- Over `ZMod 2`, there are `2` monic squarefree polynomials of degree `1` (`X` and `X + 1`). -/
theorem monicSquarefreeCount_zmod_two_one : monicSquarefreeCount (ZMod 2) 1 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [monicSquarefreeCount_one, Nat.card_zmod]

/-- **Threshold Sharpness (`n = 1`)**: at `K = ZMod 2` and `n = 1`,
`monicSquarefreeCount (ZMod 2) 1` equals `2`, whereas
`Nat.card (ZMod 2) ^ 1 - Nat.card (ZMod 2) ^ (1 - 1) = 2 - 1 = 1 ≠ 2`, showing that the hypothesis
`2 ≤ n` in `Polynomial.monicSquarefreeCount_of_two_le` is sharp. -/
theorem monicSquarefreeCount_zmod_two_one_ne_sub :
    monicSquarefreeCount (ZMod 2) 1 ≠
      Nat.card (ZMod 2) ^ 1 - Nat.card (ZMod 2) ^ (1 - 1) := by
  rw [monicSquarefreeCount_zmod_two_one, Nat.card_zmod]
  decide

/-- Over `ZMod 2`, there are `2` monic squarefree polynomials of degree `2` (`2 ^ 2 - 2 ^ 1 = 2`).
-/
theorem monicSquarefreeCount_zmod_two_two : monicSquarefreeCount (ZMod 2) 2 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [monicSquarefreeCount_of_two_le (ZMod 2) (by decide), Nat.card_zmod]
  decide

/-- Over `ZMod 3`, there are `18` monic squarefree polynomials of degree `3`
(`3 ^ 3 - 3 ^ 2 = 18`). -/
theorem monicSquarefreeCount_zmod_three_three : monicSquarefreeCount (ZMod 3) 3 = 18 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [monicSquarefreeCount_of_two_le (ZMod 3) (by decide), Nat.card_zmod]
  decide

/-- **Nontriviality Sharpness**: over the zero ring `PUnit`, there are `0` monic polynomials of
degree `1`, whereas `Nat.card PUnit ^ 1 = 1`, showing that `[Nontrivial R]` in
`Polynomial.monicDegreeCount_eq_natCard_pow` is sharp. -/
theorem monicDegreeCount_punit_one : monicDegreeCount (PUnit : Type) 1 = 0 := by
  have hempty : monicsOfDegree (PUnit : Type) 1 = ∅ := by
    ext f
    rw [mem_monicsOfDegree_iff_isMonicOfDegree, isMonicOfDegree_iff_of_subsingleton]
    simp
  rw [monicDegreeCount_def, hempty]
  simp

/-- Over `PUnit`, `monicDegreeCount PUnit 1 ≠ Nat.card PUnit ^ 1`. -/
theorem monicDegreeCount_punit_one_ne_natCard_pow :
    monicDegreeCount (PUnit : Type) 1 ≠ Nat.card (PUnit : Type) ^ 1 := by
  rw [monicDegreeCount_punit_one]
  simp

/-- Positive reducible-yet-squarefree witness: `X ^ 2 - 1 : ℚ[X]` lies in
`monicSquarefreesOfDegree ℚ 2`. -/
theorem X_sq_sub_one_mem_monicSquarefreesOfDegree_rat :
    (X ^ 2 - 1 : ℚ[X]) ∈ monicSquarefreesOfDegree ℚ 2 := by
  have hfac : (X ^ 2 - 1 : ℚ[X]) = (X - 1) * (X + 1) := by ring
  have hcop : IsRelPrime (X - 1 : ℚ[X]) (X + 1 : ℚ[X]) := by
    refine IsCoprime.isRelPrime ⟨-C (2⁻¹ : ℚ), C (2⁻¹ : ℚ), ?_⟩
    ext k
    rcases k with _ | _ | k
    · simp; ring
    · simp [coeff_one]
    · simp [coeff_one]
  have hsq : Squarefree (X ^ 2 - 1 : ℚ[X]) := by
    rw [hfac, squarefree_mul_iff]
    exact ⟨hcop, (irreducible_X_sub_C 1).squarefree,
      by simpa using (irreducible_X_sub_C (-1 : ℚ)).squarefree⟩
  refine ⟨monic_X_pow_sub_one (by decide), hsq, ?_⟩
  simpa using natDegree_X_pow_sub_C (R := ℚ) (n := 2) 1

/-- Separation witness: `X ^ 2 - 1 : ℚ[X]` is monic and squarefree of degree `2` but reducible, so
`monicIrreduciblesOfDegree ℚ 2 ⊂ monicSquarefreesOfDegree ℚ 2` strictly. -/
theorem X_sq_sub_one_notMem_monicIrreduciblesOfDegree_rat :
    (X ^ 2 - 1 : ℚ[X]) ∉ monicIrreduciblesOfDegree ℚ 2 := by
  intro h
  have hirr := (mem_monicIrreduciblesOfDegree_iff.mp h).2.1
  have hfac : (X ^ 2 - 1 : ℚ[X]) = (X - 1) * (X + 1) := by ring
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · exact not_isUnit_X_pow_sub_one ℚ 1 (by simpa using hu)
  · exact not_isUnit_X_add_C (1 : ℚ) (by simpa using hu)

/-- Positive monic witness: `X ^ 2 : ℚ[X]` lies in `monicsOfDegree ℚ 2`. -/
theorem X_sq_mem_monicsOfDegree_rat : (X ^ 2 : ℚ[X]) ∈ monicsOfDegree ℚ 2 :=
  ⟨monic_X_pow 2, natDegree_X_pow 2⟩

/-- Separation witness: `X ^ 2 : ℚ[X]` is monic of degree `2` but not squarefree, so
`monicSquarefreesOfDegree ℚ 2 ⊂ monicsOfDegree ℚ 2` strictly. -/
theorem X_sq_notMem_monicSquarefreesOfDegree_rat :
    (X ^ 2 : ℚ[X]) ∉ monicSquarefreesOfDegree ℚ 2 := by
  intro h
  exact (not_isUnit_X_add_C (0 : ℚ)) (by simpa using h.2.1 X ⟨1, by ring⟩)

end Witnesses

end Polynomial
