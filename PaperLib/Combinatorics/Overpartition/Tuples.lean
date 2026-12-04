module

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Overpartition $t$-Tuples and Odd-Part Overpartition $t$-Tuples

Enumerative definitions, cardinality recurrences, canonical equivalences, generating series as
`t`-th powers, and denominator-free `q`-Pochhammer / Euler pentagonal relations for overpartition
`t`-tuples (`\overline{p}_t(n)`) and overpartition `t`-tuples into odd parts
(`\overline{OPT}_t(n)`), directly on `Nat.Partition.overpartitions` and
`Nat.Partition.oddOverpartitions`.

## Main declarations

- `Nat.Partition.overpartitionTuples`, `Nat.Partition.overpartitionTupleCount`,
  `Nat.Partition.oddOverpartitionTuples`, `Nat.Partition.oddOverpartitionTupleCount`: canonical
  finite sets of `t`-tuples of overpartitions (respectively odd-part overpartitions) summing to `n`,
  together with their counts, `@[simp]` membership/initial evaluations, `t = 1` equivalences, and
  antidiagonal convolution recurrences (`*_succ`).
- `Nat.Partition.overpartitionTupleSeries`, `Nat.Partition.oddOverpartitionTupleSeries`: ordinary
  generating series in `R⟦X⟧`, proved equal to `overpartitionSeries R ^ t` and
  `oddOverpartitionSeries R ^ t`.
- `Nat.Partition.overpartitionTupleSeries_mul_pentagonalSeries_pow`,
  `Nat.Partition.overpartitionTupleSeries_eq_expand_mul_ringInverse`,
  `Nat.Partition.oddOverpartitionSeries_mul_pentagonalSeries_sq_mul_expand_four`,
  `Nat.Partition.oddOverpartitionTupleSeries_mul_pentagonalSeries_pow`,
  `Nat.Partition.oddOverpartitionTupleSeries_eq_expand_mul_ringInverse`: denominator-free and
  `Ring.inverse` generating-function identities `(X^2; X^2)_\infty^t / (X; X)_\infty^{2t}` and
  `(X^2; X^2)_\infty^{3t} / ((X; X)_\infty^{2t} (X^4; X^4)_\infty^t)`.
- `Nat.Partition.overpartitionTupleCount_two_one`,
  `Nat.Partition.oddOverpartitionTupleCount_two_two`,
  `Nat.Partition.exists_overpartitionTuples_and_not`: exact non-triviality and negative witnesses.
-/

@[expose] public section

open PowerSeries (X expand rescale pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Nat.Partition

/-! ### Private Generic Tuple Convolution Helpers -/

private def tupleFinset {α : ℕ → Type*}
    (F : ∀ m, Finset (α m)) (t n : ℕ) :
    Finset ((s : Fin t → Fin (n + 1)) × (∀ i : Fin t, α (s i).1)) :=
  (Finset.univ.filter fun s : Fin t → Fin (n + 1) ↦ ∑ i, (s i).1 = n).sigma fun s ↦
    Fintype.piFinset fun i ↦ F (s i).1

private lemma mem_tupleFinset {α : ℕ → Type*}
    (F : ∀ m, Finset (α m)) {t n : ℕ}
    {x : (s : Fin t → Fin (n + 1)) × (∀ i : Fin t, α (s i).1)} :
    x ∈ tupleFinset F t n ↔ (∑ i, (x.1 i).1 = n) ∧ ∀ i, x.2 i ∈ F (x.1 i).1 := by
  simp only [tupleFinset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
    Fintype.mem_piFinset]

private lemma card_tupleFinset_zero_left {α : ℕ → Type*}
    (F : ∀ m, Finset (α m)) (n : ℕ) :
    (tupleFinset F 0 n).card = if n = 0 then 1 else 0 := by
  rw [tupleFinset, Finset.card_sigma]
  split_ifs with hn
  · subst hn
    have hfilt : (Finset.univ.filter fun s : Fin 0 → Fin 1 ↦ ∑ i, (s i).1 = 0) =
        Finset.univ := by ext s; simp
    rw [hfilt, Finset.sum_eq_single default]
    · simp
    · intro s _ hs; exact absurd (Subsingleton.elim s default) hs
    · intro h; exact absurd (Finset.mem_univ default) h
  · have hfilt : (Finset.univ.filter fun s : Fin 0 → Fin (n + 1) ↦ ∑ i, (s i).1 = n) = ∅ := by
      ext s; simp [hn, eq_comm]
    rw [hfilt, Finset.sum_empty]

private lemma card_tupleFinset_zero_right {α : ℕ → Type*}
    (F : ∀ m, Finset (α m)) (hF0 : (F 0).card = 1) (t : ℕ) :
    (tupleFinset F t 0).card = 1 := by
  rw [tupleFinset, Finset.card_sigma]
  have hfilt : (Finset.univ.filter fun s : Fin t → Fin 1 ↦ ∑ i, (s i).1 = 0) = {0} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact Subsingleton.elim (s i) 0
    · intro hs; subst hs; simp
  rw [hfilt, Finset.sum_singleton, Fintype.card_piFinset]
  exact Finset.prod_eq_one fun i _ ↦ by
    change (F ((0 : Fin t → Fin 1) i).1).card = 1
    simpa using hF0

private lemma card_tupleFinset_one {α : ℕ → Type*}
    (F : ∀ m, Finset (α m)) (n : ℕ) :
    (tupleFinset F 1 n).card = (F n).card := by
  rw [tupleFinset, Finset.card_sigma]
  let s0 : Fin 1 → Fin (n + 1) := fun _ ↦ ⟨n, Nat.lt_succ_self n⟩
  have hfilt : (Finset.univ.filter fun s : Fin 1 → Fin (n + 1) ↦ ∑ i, (s i).1 = n) = {s0} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hs; ext i; fin_cases i; simpa [s0] using hs
    · intro hs; subst hs; simp [s0]
  rw [hfilt, Finset.sum_singleton, Fintype.card_piFinset, Fin.prod_univ_one]

private lemma card_tupleFinset_succ {α : ℕ → Type*}
    (F : ∀ m, Finset (α m)) (t n : ℕ) :
    (tupleFinset F (t + 1) n).card =
      ∑ x ∈ Finset.antidiagonal n, (tupleFinset F t x.1).card * (F x.2).card := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (tupleFinset F t a).card * (F b).card),
    ← Fin.sum_univ_eq_sum_range (fun a ↦ (tupleFinset F t a).card * (F (n - a)).card)]
  simp only [tupleFinset, Finset.card_sigma, Finset.sum_mul, Fintype.card_piFinset]
  have hrew :
      (∑ x : Fin (n + 1),
          ∑ i ∈ Finset.univ.filter (fun s : Fin t → Fin (x.1 + 1) ↦ ∑ i_1, (s i_1).1 = x.1),
            (∏ i_1, (F (i i_1).1).card) * (F (n - x.1)).card) =
        ∑ p ∈ (Finset.univ : Finset (Fin (n + 1))).sigma (fun m ↦
            Finset.univ.filter fun u : Fin t → Fin (m.1 + 1) ↦ ∑ i, (u i).1 = m.1),
          (∏ i, (F (p.2 i).1).card) * (F (n - p.1.1)).card :=
    Finset.sum_sigma' _ _ _
  rw [hrew]
  refine Finset.sum_bij'
    (fun s hs ↦ ⟨⟨∑ i : Fin t, (s (Fin.castSucc i)).1,
        Nat.lt_succ_of_le (by
          have hs' : ∑ i, (s i).1 = n := (Finset.mem_filter.mp hs).2
          rw [Fin.sum_univ_castSucc] at hs'; omega)⟩,
      fun i ↦ ⟨(s (Fin.castSucc i)).1,
        Nat.lt_succ_of_le (Finset.single_le_sum (f := fun j : Fin t ↦ (s (Fin.castSucc j)).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))⟩⟩)
    (fun p hp ↦ Fin.snoc (fun i ↦ ⟨(p.2 i).1, Nat.lt_succ_of_le <| by
        have hp1 : p.1.1 ≤ n := Nat.lt_succ_iff.mp p.1.2
        have hp2 : ∑ i, (p.2 i).1 = p.1.1 :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        have hle : (p.2 i).1 ≤ ∑ j, (p.2 j).1 :=
          Finset.single_le_sum (f := fun j : Fin t ↦ (p.2 j).1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega⟩)
      ⟨n - p.1.1, Nat.lt_succ_of_le (Nat.sub_le n p.1.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro s _
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · intro p hp
    have hp2 : ∑ i, (p.2 i).1 = p.1.1 :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hp1 : p.1.1 ≤ n := Nat.lt_succ_iff.mp p.1.2
    rw [hp2]
    exact Nat.add_sub_cancel' hp1
  · intro s hs
    have hs' : ∑ i, (s i).1 = n := (Finset.mem_filter.mp hs).2
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      rw [Fin.sum_univ_castSucc] at hs'
      exact Nat.sub_eq_of_eq_add' hs'.symm
    · simp only [Fin.snoc_castSucc]
  · intro p hp
    have hp2 : ∑ i, (p.2 i).1 = p.1.1 :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    refine Sigma.ext (Fin.ext ?_) ?_
    · simp only [Fin.snoc_castSucc, hp2]
    · simp only [Fin.snoc_castSucc]
      refine Function.hfunext rfl fun i j hij ↦ ?_
      cases hij
      apply (Fin.heq_ext_iff _).mpr
      · rfl
      · simp [hp2]
  · intro s hs
    have hs' : ∑ i, (s i).1 = n := (Finset.mem_filter.mp hs).2
    simp only [Fin.prod_univ_castSucc]
    have hlast : n - ∑ i : Fin t, (s (Fin.castSucc i)).1 = (s (Fin.last t)).1 := by
      rw [Fin.sum_univ_castSucc] at hs'; omega
    rw [hlast]

private lemma tupleSeries_eq_pow {α : ℕ → Type*}
    (F : ∀ m, Finset (α m)) (R : Type*) [Semiring R] (t : ℕ) :
    (PowerSeries.mk fun n ↦ ((tupleFinset F t n).card : R)) =
      (PowerSeries.mk fun n ↦ ((F n).card : R)) ^ t := by
  induction t with
  | zero =>
    ext n; simp only [PowerSeries.coeff_mk, pow_zero, PowerSeries.coeff_one,
      card_tupleFinset_zero_left]
    split_ifs <;> simp
  | succ t ih =>
    rw [pow_succ, ← ih]
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, card_tupleFinset_succ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Nat.cast_mul, PowerSeries.coeff_mk]

private lemma isOverpartition_cast_iff {m n : ℕ} (h : m = n) (x : Nat.Partition m × Finset ℕ) :
    IsOverpartition (cast (by rw [h]) x : Nat.Partition n × Finset ℕ).1
      (cast (by rw [h]) x : Nat.Partition n × Finset ℕ).2 ↔ IsOverpartition x.1 x.2 := by
  subst h; rfl

private lemma isOddOverpartition_cast_iff {m n : ℕ} (h : m = n) (x : Nat.Partition m × Finset ℕ) :
    IsOddOverpartition (cast (by rw [h]) x : Nat.Partition n × Finset ℕ).1
      (cast (by rw [h]) x : Nat.Partition n × Finset ℕ).2 ↔ IsOddOverpartition x.1 x.2 := by
  subst h; rfl

/-! ### Overpartition $t$-Tuples -/

section OverpartitionTuples

/-- The finite set of overpartition `t`-tuples of `n`: pairs `(s, π)` where
`s : Fin t → Fin (n + 1)` partitions `n` into `t` ordered summands and each `π i` is an
overpartition of `s i`. -/
def overpartitionTuples (t n : ℕ) :
    Finset ((s : Fin t → Fin (n + 1)) × (∀ i : Fin t, Nat.Partition (s i).1 × Finset ℕ)) :=
  (Finset.univ.filter fun s : Fin t → Fin (n + 1) ↦ ∑ i, (s i).1 = n).sigma fun s ↦
    Fintype.piFinset fun i ↦ overpartitions (s i).1

private lemma overpartitionTuples_eq_tupleFinset (t n : ℕ) :
    overpartitionTuples t n = tupleFinset overpartitions t n := rfl

/-- Defining formula for `Nat.Partition.overpartitionTuples`. -/
theorem overpartitionTuples_def (t n : ℕ) :
    overpartitionTuples t n =
      (Finset.univ.filter fun s : Fin t → Fin (n + 1) ↦ ∑ i, (s i).1 = n).sigma fun s ↦
        Fintype.piFinset fun i ↦ overpartitions (s i).1 :=
  rfl

/-- Membership criterion for `Nat.Partition.overpartitionTuples`. -/
@[simp, grind =]
theorem mem_overpartitionTuples {t n : ℕ}
    {x : (s : Fin t → Fin (n + 1)) × (∀ i : Fin t, Nat.Partition (s i).1 × Finset ℕ)} :
    x ∈ overpartitionTuples t n ↔
      (∑ i, (x.1 i).1 = n) ∧ ∀ i, IsOverpartition (x.2 i).1 (x.2 i).2 := by
  rw [overpartitionTuples_eq_tupleFinset, mem_tupleFinset]
  simp only [mem_overpartitions]

/-- The counting function `\overline{p}_t(n)` of overpartition `t`-tuples of `n`. -/
def overpartitionTupleCount (t n : ℕ) : ℕ := (overpartitionTuples t n).card

/-- Defining formula for `Nat.Partition.overpartitionTupleCount`. -/
theorem overpartitionTupleCount_def (t n : ℕ) :
    overpartitionTupleCount t n = (overpartitionTuples t n).card := rfl

theorem overpartitionTupleCount_zero_left_zero : overpartitionTupleCount 0 0 = 1 := by
  rw [overpartitionTupleCount_def, overpartitionTuples_eq_tupleFinset,
    card_tupleFinset_zero_left]; rfl

@[simp, grind =]
theorem overpartitionTupleCount_zero_left_succ (n : ℕ) :
    overpartitionTupleCount 0 (n + 1) = 0 := by
  rw [overpartitionTupleCount_def, overpartitionTuples_eq_tupleFinset,
    card_tupleFinset_zero_left]
  simp

@[simp, grind =]
theorem overpartitionTupleCount_zero_right (t : ℕ) : overpartitionTupleCount t 0 = 1 :=
  card_tupleFinset_zero_right overpartitions overpartitionCount_zero t

/-- Canonical equivalence identifying overpartition `1`-tuples of `n` with overpartitions of `n`.
-/
noncomputable def overpartitionTuplesEquivOne (n : ℕ) :
    {x // x ∈ overpartitionTuples 1 n} ≃ {y // y ∈ overpartitions n} where
  toFun x :=
    have hsum : (x.1.1 0).1 = n := by simpa using (mem_overpartitionTuples.mp x.2).1
    ⟨cast (by rw [hsum]) (x.1.2 0), by
      have hm := ((mem_overpartitionTuples.mp x.2).2 0)
      rw [mem_overpartitions]
      exact (isOverpartition_cast_iff hsum _).mpr hm⟩
  invFun y := ⟨⟨fun _ ↦ ⟨n, Nat.lt_succ_self n⟩, fun _ ↦ y.1⟩,
    mem_overpartitionTuples.mpr ⟨by simp, fun _ ↦ mem_overpartitions.mp y.2⟩⟩
  left_inv x := by
    obtain ⟨⟨s, π⟩, hx⟩ := x
    have hsum : (s 0).1 = n := by simpa using (mem_overpartitionTuples.mp hx).1
    refine Subtype.ext ?_
    have hs : (fun _ ↦ ⟨n, Nat.lt_succ_self n⟩) = s := by
      ext i; fin_cases i; exact hsum.symm
    refine Sigma.ext hs ?_
    refine Function.hfunext rfl fun i j hij ↦ ?_
    cases hij
    fin_cases i
    dsimp only
    exact cast_heq _ _
  right_inv y := Subtype.ext rfl

@[simp, grind =]
theorem overpartitionTupleCount_one (n : ℕ) :
    overpartitionTupleCount 1 n = overpartitionCount n :=
  (card_tupleFinset_one overpartitions n).trans (overpartitionCount_def n).symm

/-- Antidiagonal convolution recurrence for `\overline{p}_{t + 1}(n)`. -/
theorem overpartitionTupleCount_succ (t n : ℕ) :
    overpartitionTupleCount (t + 1) n =
      ∑ x ∈ Finset.antidiagonal n, overpartitionTupleCount t x.1 * overpartitionCount x.2 := by
  simpa only [overpartitionTupleCount_def, overpartitionTuples_eq_tupleFinset,
    overpartitionCount_def] using card_tupleFinset_succ overpartitions t n

end OverpartitionTuples

/-! ### Odd-Part Overpartition $t$-Tuples -/

section OddOverpartitionTuples

/-- The finite set of odd-part overpartition `t`-tuples of `n`: pairs `(s, π)` where
`s : Fin t → Fin (n + 1)` partitions `n` into `t` ordered summands and each `π i` is an odd
overpartition of `s i`. -/
def oddOverpartitionTuples (t n : ℕ) :
    Finset ((s : Fin t → Fin (n + 1)) × (∀ i : Fin t, Nat.Partition (s i).1 × Finset ℕ)) :=
  (Finset.univ.filter fun s : Fin t → Fin (n + 1) ↦ ∑ i, (s i).1 = n).sigma fun s ↦
    Fintype.piFinset fun i ↦ oddOverpartitions (s i).1

private lemma oddOverpartitionTuples_eq_tupleFinset (t n : ℕ) :
    oddOverpartitionTuples t n = tupleFinset oddOverpartitions t n := rfl

/-- Defining formula for `Nat.Partition.oddOverpartitionTuples`. -/
theorem oddOverpartitionTuples_def (t n : ℕ) :
    oddOverpartitionTuples t n =
      (Finset.univ.filter fun s : Fin t → Fin (n + 1) ↦ ∑ i, (s i).1 = n).sigma fun s ↦
        Fintype.piFinset fun i ↦ oddOverpartitions (s i).1 :=
  rfl

/-- Membership criterion for `Nat.Partition.oddOverpartitionTuples`. -/
@[simp, grind =]
theorem mem_oddOverpartitionTuples {t n : ℕ}
    {x : (s : Fin t → Fin (n + 1)) × (∀ i : Fin t, Nat.Partition (s i).1 × Finset ℕ)} :
    x ∈ oddOverpartitionTuples t n ↔
      (∑ i, (x.1 i).1 = n) ∧ ∀ i, IsOddOverpartition (x.2 i).1 (x.2 i).2 := by
  rw [oddOverpartitionTuples_eq_tupleFinset, mem_tupleFinset]
  simp only [mem_oddOverpartitions]

/-- The counting function `\overline{OPT}_t(n)` of odd-part overpartition `t`-tuples of `n`. -/
def oddOverpartitionTupleCount (t n : ℕ) : ℕ := (oddOverpartitionTuples t n).card

/-- Defining formula for `Nat.Partition.oddOverpartitionTupleCount`. -/
theorem oddOverpartitionTupleCount_def (t n : ℕ) :
    oddOverpartitionTupleCount t n = (oddOverpartitionTuples t n).card := rfl

theorem oddOverpartitionTupleCount_zero_left_zero : oddOverpartitionTupleCount 0 0 = 1 := by
  rw [oddOverpartitionTupleCount_def, oddOverpartitionTuples_eq_tupleFinset,
    card_tupleFinset_zero_left]; rfl

@[simp, grind =]
theorem oddOverpartitionTupleCount_zero_left_succ (n : ℕ) :
    oddOverpartitionTupleCount 0 (n + 1) = 0 := by
  rw [oddOverpartitionTupleCount_def, oddOverpartitionTuples_eq_tupleFinset,
    card_tupleFinset_zero_left]
  simp

@[simp, grind =]
theorem oddOverpartitionTupleCount_zero_right (t : ℕ) : oddOverpartitionTupleCount t 0 = 1 :=
  card_tupleFinset_zero_right oddOverpartitions oddOverpartitionCount_zero t

/-- Canonical equivalence identifying odd-part overpartition `1`-tuples of `n` with odd
overpartitions of `n`. -/
noncomputable def oddOverpartitionTuplesEquivOne (n : ℕ) :
    {x // x ∈ oddOverpartitionTuples 1 n} ≃ {y // y ∈ oddOverpartitions n} where
  toFun x :=
    have hsum : (x.1.1 0).1 = n := by simpa using (mem_oddOverpartitionTuples.mp x.2).1
    ⟨cast (by rw [hsum]) (x.1.2 0), by
      have hm := (mem_oddOverpartitionTuples.mp x.2).2 0
      rw [mem_oddOverpartitions]
      exact (isOddOverpartition_cast_iff hsum _).mpr hm⟩
  invFun y := ⟨⟨fun _ ↦ ⟨n, Nat.lt_succ_self n⟩, fun _ ↦ y.1⟩,
    mem_oddOverpartitionTuples.mpr ⟨by simp, fun _ ↦ mem_oddOverpartitions.mp y.2⟩⟩
  left_inv x := by
    obtain ⟨⟨s, π⟩, hx⟩ := x
    have hsum : (s 0).1 = n := by simpa using (mem_oddOverpartitionTuples.mp hx).1
    refine Subtype.ext ?_
    have hs : (fun _ ↦ ⟨n, Nat.lt_succ_self n⟩) = s := by
      ext i; fin_cases i; exact hsum.symm
    refine Sigma.ext hs ?_
    refine Function.hfunext rfl fun i j hij ↦ ?_
    cases hij
    fin_cases i
    dsimp only
    exact cast_heq _ _
  right_inv y := Subtype.ext rfl

@[simp, grind =]
theorem oddOverpartitionTupleCount_one (n : ℕ) :
    oddOverpartitionTupleCount 1 n = oddOverpartitionCount n :=
  (card_tupleFinset_one oddOverpartitions n).trans (oddOverpartitionCount_def n).symm

/-- Antidiagonal convolution recurrence for `\overline{OPT}_{t + 1}(n)`. -/
theorem oddOverpartitionTupleCount_succ (t n : ℕ) :
    oddOverpartitionTupleCount (t + 1) n =
      ∑ x ∈ Finset.antidiagonal n,
        oddOverpartitionTupleCount t x.1 * oddOverpartitionCount x.2 := by
  simpa only [oddOverpartitionTupleCount_def, oddOverpartitionTuples_eq_tupleFinset,
    oddOverpartitionCount_def] using card_tupleFinset_succ oddOverpartitions t n

end OddOverpartitionTuples

/-! ### Generating Series and Product Identities -/

section TupleSeriesSemiring

/-- Ordinary generating series `∑_{n ≥ 0} overpartitionTupleCount t n X^n ∈ R⟦X⟧`. -/
noncomputable def overpartitionTupleSeries (R : Type*) [Semiring R] (t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (overpartitionTupleCount t n : R)

/-- Defining formula for `Nat.Partition.overpartitionTupleSeries`. -/
theorem overpartitionTupleSeries_def (R : Type*) [Semiring R] (t : ℕ) :
    overpartitionTupleSeries R t = PowerSeries.mk fun n ↦ (overpartitionTupleCount t n : R) := rfl

@[simp, grind =]
theorem coeff_overpartitionTupleSeries (R : Type*) [Semiring R] (t n : ℕ) :
    (overpartitionTupleSeries R t).coeff n = (overpartitionTupleCount t n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_overpartitionTupleSeries (R : Type*) [Semiring R] (t : ℕ) :
    (overpartitionTupleSeries R t).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp, grind =]
theorem map_overpartitionTupleSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (t : ℕ) : PowerSeries.map f (overpartitionTupleSeries R t) = overpartitionTupleSeries S t :=
  PowerSeries.ext fun _ ↦ by simp

/-- Power relation `overpartitionTupleSeries R t = overpartitionSeries R ^ t` over any semiring. -/
theorem overpartitionTupleSeries_eq_pow (R : Type*) [Semiring R] (t : ℕ) :
    overpartitionTupleSeries R t = overpartitionSeries R ^ t := by
  simpa only [overpartitionTupleSeries_def, overpartitionTupleCount_def,
    overpartitionTuples_eq_tupleFinset, overpartitionSeries_def, overpartitionCount_def] using
    tupleSeries_eq_pow overpartitions R t

@[simp, grind =]
theorem overpartitionTupleSeries_zero (R : Type*) [Semiring R] :
    overpartitionTupleSeries R 0 = 1 := by
  rw [overpartitionTupleSeries_eq_pow, pow_zero]

@[simp, grind =]
theorem overpartitionTupleSeries_one (R : Type*) [Semiring R] :
    overpartitionTupleSeries R 1 = overpartitionSeries R := by
  rw [overpartitionTupleSeries_eq_pow, pow_one]

/-- Ordinary generating series `∑_{n ≥ 0} oddOverpartitionTupleCount t n X^n ∈ R⟦X⟧`. -/
noncomputable def oddOverpartitionTupleSeries (R : Type*) [Semiring R] (t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (oddOverpartitionTupleCount t n : R)

/-- Defining formula for `Nat.Partition.oddOverpartitionTupleSeries`. -/
theorem oddOverpartitionTupleSeries_def (R : Type*) [Semiring R] (t : ℕ) :
    oddOverpartitionTupleSeries R t = PowerSeries.mk fun n ↦ (oddOverpartitionTupleCount t n : R) :=
  rfl

@[simp, grind =]
theorem coeff_oddOverpartitionTupleSeries (R : Type*) [Semiring R] (t n : ℕ) :
    (oddOverpartitionTupleSeries R t).coeff n = (oddOverpartitionTupleCount t n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_oddOverpartitionTupleSeries (R : Type*) [Semiring R] (t : ℕ) :
    (oddOverpartitionTupleSeries R t).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp, grind =]
theorem map_oddOverpartitionTupleSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (t : ℕ) :
    PowerSeries.map f (oddOverpartitionTupleSeries R t) = oddOverpartitionTupleSeries S t :=
  PowerSeries.ext fun _ ↦ by simp

/-- Power relation `oddOverpartitionTupleSeries R t = oddOverpartitionSeries R ^ t`. -/
theorem oddOverpartitionTupleSeries_eq_pow (R : Type*) [Semiring R] (t : ℕ) :
    oddOverpartitionTupleSeries R t = oddOverpartitionSeries R ^ t := by
  simpa only [oddOverpartitionTupleSeries_def, oddOverpartitionTupleCount_def,
    oddOverpartitionTuples_eq_tupleFinset, oddOverpartitionSeries_def,
    oddOverpartitionCount_def] using tupleSeries_eq_pow oddOverpartitions R t

@[simp, grind =]
theorem oddOverpartitionTupleSeries_zero (R : Type*) [Semiring R] :
    oddOverpartitionTupleSeries R 0 = 1 := by
  rw [oddOverpartitionTupleSeries_eq_pow, pow_zero]

@[simp, grind =]
theorem oddOverpartitionTupleSeries_one (R : Type*) [Semiring R] :
    oddOverpartitionTupleSeries R 1 = oddOverpartitionSeries R := by
  rw [oddOverpartitionTupleSeries_eq_pow, pow_one]

end TupleSeriesSemiring

section TupleSeriesCommRing

private lemma constantCoeff_pentagonal (R : Type*) [CommRing R] :
    (pentagonalSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hp : pentagonal 0 = 0 := by simp [pentagonal_def]
  simpa [hp] using PowerSeries.coeff_pentagonalSeries_pentagonal R 0

private lemma isUnit_pentagonal (R : Type*) [CommRing R] : IsUnit (pentagonalSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_pentagonal]; exact isUnit_one

private lemma isUnit_expand_pentagonal (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    IsUnit (expand m hm (pentagonalSeries R)) :=
  (expand m hm).isUnit_map (isUnit_pentagonal R)

private lemma ringInverse_pow_cancel {R : Type*} [CommRing R] {a : R⟦X⟧} (ha : IsUnit a)
    (k : ℕ) : Ring.inverse a ^ k * a ^ k = 1 := by
  rw [← mul_pow, Ring.inverse_mul_cancel a ha, one_pow]

/-- Denominator-free generating-function identity for overpartition `t`-tuples:
`overpartitionTupleSeries R t * pentagonalSeries R ^ (2 * t) = (expand 2 pentagonalSeries) ^ t`. -/
theorem overpartitionTupleSeries_mul_pentagonalSeries_pow (R : Type*) [CommRing R] (t : ℕ) :
    overpartitionTupleSeries R t * pentagonalSeries R ^ (2 * t) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ t := by
  rw [overpartitionTupleSeries_eq_pow, pow_mul, ← mul_pow,
    overpartitionSeries_mul_pentagonalSeries_sq]

/-- Generating-function identity for overpartition `t`-tuples using `Ring.inverse`:
`overpartitionTupleSeries R t = (expand 2 f_1)^t * (Ring.inverse f_1)^(2t)`. -/
theorem overpartitionTupleSeries_eq_expand_mul_ringInverse (R : Type*) [CommRing R] (t : ℕ) :
    overpartitionTupleSeries R t =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ t *
        Ring.inverse (pentagonalSeries R) ^ (2 * t) := by
  have hu : IsUnit (pentagonalSeries R ^ (2 * t)) := (isUnit_pentagonal R).pow (2 * t)
  refine hu.mul_right_cancel ?_
  rw [overpartitionTupleSeries_mul_pentagonalSeries_pow, mul_assoc,
    ringInverse_pow_cancel (isUnit_pentagonal R) (2 * t), mul_one]

/-- Field specialization of `overpartitionTupleSeries_eq_expand_mul_ringInverse`. -/
theorem overpartitionTupleSeries_eq_expand_mul_inv (K : Type*) [Field K] (t : ℕ) :
    overpartitionTupleSeries K t =
      expand 2 (NeZero.ne 2) (pentagonalSeries K) ^ t * (pentagonalSeries K ^ (2 * t))⁻¹ := by
  have hcc : (pentagonalSeries K ^ (2 * t)).constantCoeff ≠ 0 := by
    rw [map_pow, constantCoeff_pentagonal, one_pow]; exact one_ne_zero
  rw [← overpartitionTupleSeries_mul_pentagonalSeries_pow, mul_assoc,
    PowerSeries.mul_inv_cancel _ hcc, mul_one]

/-- Denominator-free base generating identity for odd overpartitions:
`oddOverpartitionSeries R * f_1^2 * f_4 = f_2^3`. -/
theorem oddOverpartitionSeries_mul_pentagonalSeries_sq_mul_expand_four (R : Type*) [CommRing R] :
    oddOverpartitionSeries R * pentagonalSeries R ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
  calc oddOverpartitionSeries R * pentagonalSeries R ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R)
      = ((oddOverpartitionSeries R * pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R)) * pentagonalSeries R := by ring
    _ = (oddDistinctsSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
          pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
        rw [oddOverpartitionSeries_mul_pentagonalSeries_eq_oddDistinctsSeries_mul_expand]; ring
    _ = (distinctsSeries R * pentagonalSeries R) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
        rw [oddDistinctsSeries_mul_expand_four_pentagonalSeries]; ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
        rw [distinctsSeries_mul_pentagonalSeries]; ring

/-- Denominator-free generating-function identity for odd-part overpartition `k`-tuples:
`oddOverpartitionTupleSeries R k * f_1^(2k) * f_4^k = f_2^(3k)`. -/
theorem oddOverpartitionTupleSeries_mul_pentagonalSeries_pow (R : Type*) [CommRing R] (k : ℕ) :
    oddOverpartitionTupleSeries R k * pentagonalSeries R ^ (2 * k) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ k =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ (3 * k) := by
  rw [oddOverpartitionTupleSeries_eq_pow, pow_mul (pentagonalSeries R) 2 k,
    pow_mul (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 3 k,
    ← mul_pow, ← mul_pow, oddOverpartitionSeries_mul_pentagonalSeries_sq_mul_expand_four]

/-- Generating-function identity for odd-part overpartition `k`-tuples using `Ring.inverse`:
`oddOverpartitionTupleSeries R k = f_2^(3k) * (Ring.inverse f_1)^(2k) * (Ring.inverse f_4)^k`. -/
theorem oddOverpartitionTupleSeries_eq_expand_mul_ringInverse (R : Type*) [CommRing R] (k : ℕ) :
    oddOverpartitionTupleSeries R k =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ (3 * k) *
        Ring.inverse (pentagonalSeries R) ^ (2 * k) *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ k := by
  have h1 : IsUnit (pentagonalSeries R ^ (2 * k)) := (isUnit_pentagonal R).pow (2 * k)
  have h4 : IsUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ k) :=
    (isUnit_expand_pentagonal R (NeZero.ne 4)).pow k
  refine h4.mul_right_cancel (h1.mul_right_cancel ?_)
  calc oddOverpartitionTupleSeries R k *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ k * pentagonalSeries R ^ (2 * k)
      = oddOverpartitionTupleSeries R k * pentagonalSeries R ^ (2 * k) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ k := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ (3 * k) :=
        oddOverpartitionTupleSeries_mul_pentagonalSeries_pow R k
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ (3 * k) *
          (Ring.inverse (pentagonalSeries R) ^ (2 * k) * pentagonalSeries R ^ (2 * k)) *
          (Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ k *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ k) := by
        rw [ringInverse_pow_cancel (isUnit_pentagonal R) (2 * k),
          ringInverse_pow_cancel (isUnit_expand_pentagonal R (NeZero.ne 4)) k,
          mul_one, mul_one]
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ (3 * k) *
          Ring.inverse (pentagonalSeries R) ^ (2 * k) *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ k *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ k * pentagonalSeries R ^ (2 * k) := by
        ring

/-- Field specialization of `oddOverpartitionTupleSeries_eq_expand_mul_ringInverse`. -/
theorem oddOverpartitionTupleSeries_eq_expand_mul_inv (K : Type*) [Field K] (k : ℕ) :
    oddOverpartitionTupleSeries K k =
      expand 2 (NeZero.ne 2) (pentagonalSeries K) ^ (3 * k) *
        (pentagonalSeries K ^ (2 * k) * expand 4 (NeZero.ne 4) (pentagonalSeries K) ^ k)⁻¹ := by
  have hcc : (pentagonalSeries K ^ (2 * k) *
      expand 4 (NeZero.ne 4) (pentagonalSeries K) ^ k).constantCoeff ≠ 0 := by
    rw [map_mul, map_pow, map_pow, PowerSeries.constantCoeff_expand, constantCoeff_pentagonal,
      one_pow, one_pow, mul_one]
    exact one_ne_zero
  have hmul := PowerSeries.mul_inv_cancel _ hcc
  calc oddOverpartitionTupleSeries K k
      = oddOverpartitionTupleSeries K k *
          ((pentagonalSeries K ^ (2 * k) * expand 4 (NeZero.ne 4) (pentagonalSeries K) ^ k) *
            (pentagonalSeries K ^ (2 * k) *
              expand 4 (NeZero.ne 4) (pentagonalSeries K) ^ k)⁻¹) := by rw [hmul, mul_one]
    _ = (oddOverpartitionTupleSeries K k * pentagonalSeries K ^ (2 * k) *
            expand 4 (NeZero.ne 4) (pentagonalSeries K) ^ k) *
          (pentagonalSeries K ^ (2 * k) *
            expand 4 (NeZero.ne 4) (pentagonalSeries K) ^ k)⁻¹ := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries K) ^ (3 * k) *
          (pentagonalSeries K ^ (2 * k) *
            expand 4 (NeZero.ne 4) (pentagonalSeries K) ^ k)⁻¹ := by
        rw [oddOverpartitionTupleSeries_mul_pentagonalSeries_pow]

end TupleSeriesCommRing

/-! ### Exact Witnesses and Non-Vacuity -/

section TupleWitnesses

/-- Exact evaluation `\overline{p}_2(1) = 4`. -/
theorem overpartitionTupleCount_two_one : overpartitionTupleCount 2 1 = 4 := by
  rw [overpartitionTupleCount_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ overpartitionTupleCount 1 a * overpartitionCount b),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [overpartitionCount_zero, overpartitionCount_one]

/-- Exact evaluation `\overline{OPT}_2(2) = 8`. -/
theorem oddOverpartitionTupleCount_two_two : oddOverpartitionTupleCount 2 2 = 8 := by
  rw [oddOverpartitionTupleCount_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ oddOverpartitionTupleCount 1 a * oddOverpartitionCount b),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [oddOverpartitionCount_zero, oddOverpartitionCount_one, oddOverpartitionCount_two]

/-- Positive and negative membership witnesses for `overpartitionTuples 2 1`. -/
theorem exists_overpartitionTuples_and_not :
    (∃ x, x ∈ overpartitionTuples 2 1) ∧
      (∃ x : (s : Fin 2 → Fin 2) × (∀ i : Fin 2, Nat.Partition (s i).1 × Finset ℕ),
        x ∉ overpartitionTuples 2 1) := by
  let s1 : Fin 2 → Fin 2 := ![1, 0]
  let s0 : Fin 2 → Fin 2 := ![0, 0]
  have hs10 : (s1 0).1 = 1 := rfl
  have hs11 : (s1 1).1 = 0 := rfl
  have hs00 : ∀ i : Fin 2, (s0 i).1 = 0 := fun i ↦ by fin_cases i <;> rfl
  let π1 : ∀ i : Fin 2, Nat.Partition (s1 i).1 × Finset ℕ := fun i ↦
    match i with
    | ⟨0, _⟩ => (hs10.symm ▸ (indiscrete 1, {1}))
    | ⟨1, _⟩ => (hs11.symm ▸ (default, ∅))
  let π0 : ∀ i : Fin 2, Nat.Partition (s0 i).1 × Finset ℕ := fun i ↦
    (hs00 i).symm ▸ (default, ∅)
  refine ⟨⟨⟨s1, π1⟩, ?_⟩, ⟨⟨s0, π0⟩, ?_⟩⟩
  · rw [mem_overpartitionTuples]
    refine ⟨by simp [s1], fun i ↦ ?_⟩
    fin_cases i
    · dsimp only [π1]
      exact (isOverpartition_cast_iff hs10 _).mpr (by rw [isOverpartition_iff]; simp)
    · dsimp only [π1]
      exact (isOverpartition_cast_iff hs11 _).mpr (by rw [isOverpartition_iff]; simp)
  · rw [mem_overpartitionTuples]
    simp [s0]

end TupleWitnesses

end Nat.Partition
