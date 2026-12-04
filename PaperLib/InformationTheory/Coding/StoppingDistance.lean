module

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Stopping Distance and Unique-Neighbor Column Sets for Binary Matrices

This module develops the canonical theory of $1$-free (stopping) column sets, even column sets,
stopping distance $u(A)$, code minimum distance $\varepsilon(A)$, extremal functions $u(m, n)$ and
$\varepsilon(m, n)$, monotonicity and elementary-collapse invariances, the Griesmer upper bound on
even column sets, and the unique-neighbor rate conjecture for binary parity-check matrices over
$\mathbb{F}_2$.

## Main declarations

* `Matrix.rowSumNat`, `Matrix.IsOneFreeColSet`, `Matrix.IsEvenColSet`: integer row weights of a
  column subset $S$, $1$-freeness (no row of weight $1$ in $S$), and parity-check evenness (every
  row of even weight in $S$).
* `BinaryStopping.indicatorVec`, `BinaryStopping.supportFinset`,
  `Matrix.mem_checkedBy_indicatorVec_iff`, `Matrix.evenColDist_eq_hammingMinDist`: canonical
  bijection between nonempty even column sets of $A$ and nonzero codewords of `A.checkedBy`,
  identifying `A.evenColDist` with `(A.checkedBy : Set (ι → ZMod 2)).hammingMinDist`.
* `Matrix.stoppingDist`, `Matrix.evenColDist`: smallest cardinality of a nonempty $1$-free
  (respectively even) set of columns of `A`.
* `Matrix.stoppingDist_submatrix_equiv`, `Matrix.evenColDist_submatrix_equiv`,
  `Matrix.stoppingDist_collapse`, `Matrix.evenColDist_collapse`: row/column permutation invariance
  and invariance under elementary collapse of weight-$1$ rows.
* `BinaryStopping.maxStoppingDist`, `BinaryStopping.maxEvenColDist`: extremal stopping distance
  $u(m, n)$ and code distance $\varepsilon(m, n)$ over all $m \times n$ binary matrices.
* `BinaryStopping.griesmer_evenColDist_le`, `BinaryStopping.two_pow_sub_one_mul_evenColDist_le`,
  `BinaryStopping.evenColDist_le_div`, `BinaryStopping.maxEvenColDist_le_div`: Griesmer-bound upper
  bounds showing that every $n \times (n + k)$ binary matrix ($k \ge 1$) has a nonempty even
  column set of size at most $(2^{k-1}(n + k)) / (2^k - 1)$.
* `BinaryStopping.UniqueNeighborRateConjecture`: canonical statement of the unique-neighbor rate
  conjecture for binary matrices.
-/

public section

open scoped BigOperators

namespace BinaryStopping

section IndicatorVec

variable {ι : Type*}

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have hcast : ((x.val : ℕ) : ZMod 2) = x := ZMod.natCast_zmod_val x
  have h01 : x.val = 0 ∨ x.val = 1 := by omega
  rcases h01 with h0 | h1
  · left
    rw [← hcast, h0, Nat.cast_zero]
  · right
    rw [← hcast, h1, Nat.cast_one]

/-- Indicator binary word `ι → ZMod 2` of a column subset `S : Finset ι`. -/
def indicatorVec [DecidableEq ι] (S : Finset ι) : ι → ZMod 2 :=
  fun j ↦ if j ∈ S then 1 else 0

@[simp]
theorem indicatorVec_apply_of_mem [DecidableEq ι] {S : Finset ι} {j : ι} (hj : j ∈ S) :
    indicatorVec S j = 1 := by
  simp [indicatorVec, hj]

@[simp]
theorem indicatorVec_apply_of_notMem [DecidableEq ι] {S : Finset ι} {j : ι} (hj : j ∉ S) :
    indicatorVec S j = 0 := by
  simp [indicatorVec, hj]

theorem indicatorVec_injective [DecidableEq ι] :
    Function.Injective (indicatorVec : Finset ι → ι → ZMod 2) := by
  intro S T hST
  ext j
  by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T
  · simp [hjS, hjT]
  · have h := congrFun hST j
    simp [hjS, hjT] at h
  · have h := congrFun hST j
    simp [hjS, hjT] at h
  · simp [hjS, hjT]

@[simp]
theorem indicatorVec_ne_zero_iff [DecidableEq ι] (S : Finset ι) :
    indicatorVec S ≠ 0 ↔ S.Nonempty := by
  constructor
  · intro hne
    by_contra hsempty
    rw [Finset.not_nonempty_iff_eq_empty] at hsempty
    apply hne
    ext j
    simp [indicatorVec, hsempty]
  · rintro ⟨j, hj⟩ heq
    have h := congrFun heq j
    simp [hj] at h

/-- Support finset of a binary word `x : ι → ZMod 2`. -/
def supportFinset [Fintype ι] (x : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter fun j ↦ x j ≠ 0

@[simp]
theorem mem_supportFinset [Fintype ι] (x : ι → ZMod 2) (j : ι) :
    j ∈ supportFinset x ↔ x j ≠ 0 := by
  simp [supportFinset]

@[simp]
theorem indicatorVec_supportFinset [Fintype ι] [DecidableEq ι] (x : ι → ZMod 2) :
    indicatorVec (supportFinset x) = x := by
  ext j
  rcases zmod2_eq_zero_or_one (x j) with h | h <;> simp [indicatorVec, supportFinset, h]

@[simp]
theorem supportFinset_indicatorVec [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    supportFinset (indicatorVec S) = S :=
  indicatorVec_injective (indicatorVec_supportFinset _)

@[simp]
theorem hammingNorm_indicatorVec [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    hammingNorm (indicatorVec S) = S.card := by
  rw [hammingNorm, Finset.card_filter]
  have hs : (Finset.univ.filter fun j : ι ↦ indicatorVec S j ≠ 0) = S := by
    ext j
    simp [indicatorVec]
  rw [← Finset.card_filter, hs]

@[simp]
theorem card_supportFinset [Fintype ι] (x : ι → ZMod 2) :
    (supportFinset x).card = hammingNorm x := by
  rw [supportFinset, hammingNorm, Finset.card_filter]

end IndicatorVec

end BinaryStopping

namespace Matrix

open BinaryStopping

section Basic

variable {ρ ι : Type*}

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have hcast : ((x.val : ℕ) : ZMod 2) = x := ZMod.natCast_zmod_val x
  have h01 : x.val = 0 ∨ x.val = 1 := by omega
  rcases h01 with h0 | h1
  · left
    rw [← hcast, h0, Nat.cast_zero]
  · right
    rw [← hcast, h1, Nat.cast_one]

/-- Integer row weight of a column subset `S : Finset ι` in row `r : ρ` of a binary matrix
`A : Matrix ρ ι (ZMod 2)`, defined as the natural-number sum of `(A r j).val` over `j ∈ S`. -/
def rowSumNat (A : Matrix ρ ι (ZMod 2)) (S : Finset ι) (r : ρ) : ℕ :=
  ∑ j ∈ S, (A r j).val

/-- Definitional equation for `Matrix.rowSumNat`. -/
theorem rowSumNat_def (A : Matrix ρ ι (ZMod 2)) (S : Finset ι) (r : ρ) :
    A.rowSumNat S r = ∑ j ∈ S, (A r j).val := (rfl)

@[simp]
theorem rowSumNat_empty (A : Matrix ρ ι (ZMod 2)) (r : ρ) :
    A.rowSumNat ∅ r = 0 := by
  simp [rowSumNat_def]

@[simp]
theorem rowSumNat_singleton (A : Matrix ρ ι (ZMod 2)) (j : ι) (r : ρ) :
    A.rowSumNat {j} r = (A r j).val := by
  simp [rowSumNat_def]

theorem rowSumNat_union_disjoint [DecidableEq ι] (A : Matrix ρ ι (ZMod 2))
    {S T : Finset ι} (hST : Disjoint S T) (r : ρ) :
    A.rowSumNat (S ∪ T) r = A.rowSumNat S r + A.rowSumNat T r := by
  simp only [rowSumNat_def, Finset.sum_union hST]

theorem rowSumNat_insert_of_notMem [DecidableEq ι] (A : Matrix ρ ι (ZMod 2))
    {S : Finset ι} {j : ι} (hj : j ∉ S) (r : ρ) :
    A.rowSumNat (insert j S) r = (A r j).val + A.rowSumNat S r := by
  simp only [rowSumNat_def, Finset.sum_insert hj]

theorem rowSumNat_mono (A : Matrix ρ ι (ZMod 2)) {S T : Finset ι} (hST : S ⊆ T) (r : ρ) :
    A.rowSumNat S r ≤ A.rowSumNat T r := by
  simp only [rowSumNat_def]
  exact Finset.sum_le_sum_of_subset hST

theorem rowSumNat_le_card (A : Matrix ρ ι (ZMod 2)) (S : Finset ι) (r : ρ) :
    A.rowSumNat S r ≤ S.card := by
  calc
    A.rowSumNat S r = ∑ j ∈ S, (A r j).val := rfl
    _ ≤ ∑ _j ∈ S, 1 := Finset.sum_le_sum fun j _ ↦ by
      have hj : (A r j).val < 2 := ZMod.val_lt (A r j)
      omega
    _ = S.card := by simp

theorem rowSumNat_eq_card_filter (A : Matrix ρ ι (ZMod 2)) (S : Finset ι) (r : ρ) :
    A.rowSumNat S r = (S.filter fun j ↦ A r j = 1).card := by
  rw [rowSumNat_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases zmod2_eq_zero_or_one (A r j) with h | h
  · simp [h]
  · rw [h]
    decide

theorem cast_rowSumNat (A : Matrix ρ ι (ZMod 2)) (S : Finset ι) (r : ρ) :
    ((A.rowSumNat S r : ℕ) : ZMod 2) = ∑ j ∈ S, A r j := by
  simp [rowSumNat_def, Nat.cast_sum]

/-- A column subset `S : Finset ι` of `A : Matrix ρ ι (ZMod 2)` is `$1$-free` (a stopping set)
when no row `r : ρ` has integer weight `1` restricted to `S`. -/
def IsOneFreeColSet (A : Matrix ρ ι (ZMod 2)) (S : Finset ι) : Prop :=
  ∀ r : ρ, A.rowSumNat S r ≠ 1

/-- Equivalence unfolding `Matrix.IsOneFreeColSet`. -/
@[simp, grind =]
theorem isOneFreeColSet_iff (A : Matrix ρ ι (ZMod 2)) (S : Finset ι) :
    A.IsOneFreeColSet S ↔ ∀ r : ρ, A.rowSumNat S r ≠ 1 := Iff.rfl

/-- A column subset `S : Finset ι` of `A : Matrix ρ ι (ZMod 2)` is `even` when every row `r : ρ`
has even integer weight restricted to `S` (equivalently, the sum of columns in `S` vanishes
over `ZMod 2`). -/
def IsEvenColSet (A : Matrix ρ ι (ZMod 2)) (S : Finset ι) : Prop :=
  ∀ r : ρ, Even (A.rowSumNat S r)

/-- Equivalence unfolding `Matrix.IsEvenColSet`. -/
@[simp, grind =]
theorem isEvenColSet_iff (A : Matrix ρ ι (ZMod 2)) (S : Finset ι) :
    A.IsEvenColSet S ↔ ∀ r : ρ, Even (A.rowSumNat S r) := Iff.rfl

theorem isEvenColSet_iff_sum_eq_zero (A : Matrix ρ ι (ZMod 2)) (S : Finset ι) :
    A.IsEvenColSet S ↔ ∀ r : ρ, (∑ j ∈ S, A r j) = 0 := by
  refine forall_congr' fun r ↦ ?_
  rw [← cast_rowSumNat, ZMod.natCast_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩⟩

/-- Every even column set is `$1$-free`, because `1` is not even. -/
theorem IsEvenColSet.isOneFreeColSet {A : Matrix ρ ι (ZMod 2)} {S : Finset ι}
    (hS : A.IsEvenColSet S) : A.IsOneFreeColSet S := by
  intro r h1
  obtain ⟨k, hk⟩ := hS r
  omega

theorem mulVec_indicatorVec [Fintype ι] [DecidableEq ι]
    (A : Matrix ρ ι (ZMod 2)) (S : Finset ι) (r : ρ) :
    (A *ᵥ indicatorVec S) r = ∑ j ∈ S, A r j := by
  rw [Matrix.mulVec, dotProduct]
  have hsum : (∑ i : ι, A r i * indicatorVec S i) =
      ∑ i : ι, if i ∈ S then A r i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S <;> simp [indicatorVec, hi]
  rw [hsum, ← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- A column subset `S` is even for `A` if and only if its indicator vector belongs to the
parity-check code `A.checkedBy`. -/
theorem mem_checkedBy_indicatorVec_iff [Fintype ι] [DecidableEq ι]
    (A : Matrix ρ ι (ZMod 2)) (S : Finset ι) :
    indicatorVec S ∈ A.checkedBy ↔ A.IsEvenColSet S := by
  rw [mem_checkedBy_iff, funext_iff, isEvenColSet_iff_sum_eq_zero]
  refine forall_congr' fun r ↦ ?_
  rw [mulVec_indicatorVec, Pi.zero_apply]

end Basic

section StoppingAndEvenDist

variable {ρ ι : Type*}

/-- Stopping distance $u(A)$ of a binary matrix `A : Matrix ρ ι (ZMod 2)`: the smallest
cardinality of a nonempty `$1$-free` set of columns of `A` (or `0` when no nonempty `$1$-free`
column set exists). -/
noncomputable def stoppingDist (A : Matrix ρ ι (ZMod 2)) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ι, S.Nonempty ∧ A.IsOneFreeColSet S ∧ S.card = k}

/-- Definitional equation for `Matrix.stoppingDist`. -/
theorem stoppingDist_def (A : Matrix ρ ι (ZMod 2)) :
    A.stoppingDist =
      sInf {k : ℕ | ∃ S : Finset ι, S.Nonempty ∧ A.IsOneFreeColSet S ∧ S.card = k} :=
  (rfl)

/-- Minimum code distance $\varepsilon(A)$ of the parity-check matrix `A : Matrix ρ ι (ZMod 2)`:
the smallest cardinality of a nonempty even set of columns of `A` (or `0` when no nonempty even
column set exists). -/
noncomputable def evenColDist (A : Matrix ρ ι (ZMod 2)) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ι, S.Nonempty ∧ A.IsEvenColSet S ∧ S.card = k}

/-- Definitional equation for `Matrix.evenColDist`. -/
theorem evenColDist_def (A : Matrix ρ ι (ZMod 2)) :
    A.evenColDist =
      sInf {k : ℕ | ∃ S : Finset ι, S.Nonempty ∧ A.IsEvenColSet S ∧ S.card = k} :=
  (rfl)

theorem stoppingDist_le {A : Matrix ρ ι (ZMod 2)} {S : Finset ι}
    (hS : S.Nonempty) (h1 : A.IsOneFreeColSet S) :
    A.stoppingDist ≤ S.card :=
  Nat.sInf_le ⟨S, hS, h1, rfl⟩

theorem evenColDist_le {A : Matrix ρ ι (ZMod 2)} {S : Finset ι}
    (hS : S.Nonempty) (hE : A.IsEvenColSet S) :
    A.evenColDist ≤ S.card :=
  Nat.sInf_le ⟨S, hS, hE, rfl⟩

theorem exists_stoppingDist {A : Matrix ρ ι (ZMod 2)}
    (hA : ∃ S : Finset ι, S.Nonempty ∧ A.IsOneFreeColSet S) :
    ∃ S : Finset ι, S.Nonempty ∧ A.IsOneFreeColSet S ∧ S.card = A.stoppingDist := by
  obtain ⟨S, hS, h1⟩ := hA
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ T : Finset ι, T.Nonempty ∧ A.IsOneFreeColSet T ∧ T.card = k})
    ⟨S.card, S, hS, h1, rfl⟩

theorem exists_evenColDist {A : Matrix ρ ι (ZMod 2)}
    (hA : ∃ S : Finset ι, S.Nonempty ∧ A.IsEvenColSet S) :
    ∃ S : Finset ι, S.Nonempty ∧ A.IsEvenColSet S ∧ S.card = A.evenColDist := by
  obtain ⟨S, hS, hE⟩ := hA
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ T : Finset ι, T.Nonempty ∧ A.IsEvenColSet T ∧ T.card = k})
    ⟨S.card, S, hS, hE, rfl⟩

theorem le_stoppingDist_iff {A : Matrix ρ ι (ZMod 2)}
    (hA : ∃ S : Finset ι, S.Nonempty ∧ A.IsOneFreeColSet S) {d : ℕ} :
    d ≤ A.stoppingDist ↔ ∀ S : Finset ι, S.Nonempty → A.IsOneFreeColSet S → d ≤ S.card := by
  refine ⟨fun hd S hS h1 ↦ hd.trans (stoppingDist_le hS h1), fun hd ↦ ?_⟩
  obtain ⟨S, hS, h1, hcard⟩ := exists_stoppingDist hA
  exact hcard ▸ hd S hS h1

theorem le_evenColDist_iff {A : Matrix ρ ι (ZMod 2)}
    (hA : ∃ S : Finset ι, S.Nonempty ∧ A.IsEvenColSet S) {d : ℕ} :
    d ≤ A.evenColDist ↔ ∀ S : Finset ι, S.Nonempty → A.IsEvenColSet S → d ≤ S.card := by
  refine ⟨fun hd S hS hE ↦ hd.trans (evenColDist_le hS hE), fun hd ↦ ?_⟩
  obtain ⟨S, hS, hE, hcard⟩ := exists_evenColDist hA
  exact hcard ▸ hd S hS hE

theorem pos_stoppingDist {A : Matrix ρ ι (ZMod 2)}
    (hA : ∃ S : Finset ι, S.Nonempty ∧ A.IsOneFreeColSet S) :
    0 < A.stoppingDist := by
  obtain ⟨S, hS, h1, hcard⟩ := exists_stoppingDist hA
  rw [← hcard]
  exact hS.card_pos

theorem pos_evenColDist {A : Matrix ρ ι (ZMod 2)}
    (hA : ∃ S : Finset ι, S.Nonempty ∧ A.IsEvenColSet S) :
    0 < A.evenColDist := by
  obtain ⟨S, hS, hE, hcard⟩ := exists_evenColDist hA
  rw [← hcard]
  exact hS.card_pos

theorem stoppingDist_le_card [Fintype ι] (A : Matrix ρ ι (ZMod 2)) :
    A.stoppingDist ≤ Fintype.card ι := by
  rcases Set.eq_empty_or_nonempty
      {k : ℕ | ∃ S : Finset ι, S.Nonempty ∧ A.IsOneFreeColSet S ∧ S.card = k} with h0 | hne
  · rw [stoppingDist_def, h0]
    simp
  · obtain ⟨k, S, hS, h1, rfl⟩ := hne
    exact (stoppingDist_le hS h1).trans (Finset.card_le_univ S)

theorem evenColDist_le_card [Fintype ι] (A : Matrix ρ ι (ZMod 2)) :
    A.evenColDist ≤ Fintype.card ι := by
  rcases Set.eq_empty_or_nonempty
      {k : ℕ | ∃ S : Finset ι, S.Nonempty ∧ A.IsEvenColSet S ∧ S.card = k} with h0 | hne
  · rw [evenColDist_def, h0]
    simp
  · obtain ⟨k, S, hS, hE, rfl⟩ := hne
    exact (evenColDist_le hS hE).trans (Finset.card_le_univ S)

/-- Stopping distance never exceeds minimum code distance whenever a nonempty even column set
exists: `A.stoppingDist ≤ A.evenColDist`. -/
theorem stoppingDist_le_evenColDist {A : Matrix ρ ι (ZMod 2)}
    (hA : ∃ S : Finset ι, S.Nonempty ∧ A.IsEvenColSet S) :
    A.stoppingDist ≤ A.evenColDist := by
  obtain ⟨S, hS, hE, hcard⟩ := exists_evenColDist hA
  exact (stoppingDist_le hS hE.isOneFreeColSet).trans_eq hcard

/-- Exact identification between `A.evenColDist` and the Hamming minimum distance of the binary
linear code `A.checkedBy` (`Set.hammingMinDist`). -/
theorem evenColDist_eq_hammingMinDist [Fintype ι] (A : Matrix ρ ι (ZMod 2)) :
    A.evenColDist = (A.checkedBy : Set (ι → ZMod 2)).hammingMinDist := by
  classical
  have hcode : ((A.checkedBy.toAddSubgroup : AddSubgroup (ι → ZMod 2)) : Set (ι → ZMod 2)) =
      (A.checkedBy : Set (ι → ZMod 2)) := rfl
  rw [← hcode, Set.hammingMinDist_eq_sInf_hammingNorm, evenColDist_def]
  congr 1
  ext k
  constructor
  · rintro ⟨S, hS, hE, rfl⟩
    exact ⟨indicatorVec S, (mem_checkedBy_indicatorVec_iff A S).mpr hE,
      (indicatorVec_ne_zero_iff S).mpr hS, hammingNorm_indicatorVec S⟩
  · rintro ⟨x, hx, hx0, rfl⟩
    refine ⟨supportFinset x, ?_, ?_, (card_supportFinset x).symm⟩
    · have h1 : indicatorVec (supportFinset x) ≠ 0 := by simpa using hx0
      exact (indicatorVec_ne_zero_iff (supportFinset x)).mp h1
    · rw [← mem_checkedBy_indicatorVec_iff, indicatorVec_supportFinset]
      exact hx

/-- Any binary matrix with strictly more columns than rows (`Fintype.card ρ < Fintype.card ι`)
admits a nonempty even set of columns. -/
theorem exists_isEvenColSet_of_card_lt [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι (ZMod 2)) (h : Fintype.card ρ < Fintype.card ι) :
    ∃ S : Finset ι, S.Nonempty ∧ A.IsEvenColSet S := by
  classical
  have hrank : A.rank ≤ Fintype.card ρ := A.rank_le_card_height
  have hdim : 0 < Module.finrank (ZMod 2) A.checkedBy := by
    rw [Matrix.finrank_checkedBy]
    omega
  have hne : A.checkedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hadd : A.checkedBy.toAddSubgroup ≠ ⊥ :=
    fun h0 ↦ hne (Submodule.toAddSubgroup_injective h0)
  obtain ⟨x, hx, hx0, _⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd
  refine ⟨supportFinset x, ?_, ?_⟩
  · have h1 : indicatorVec (supportFinset x) ≠ 0 := by simpa using hx0
    exact (indicatorVec_ne_zero_iff (supportFinset x)).mp h1
  · rw [← mem_checkedBy_indicatorVec_iff, indicatorVec_supportFinset]
    exact hx

/-- Any binary matrix with strictly more columns than rows (`Fintype.card ρ < Fintype.card ι`)
admits a nonempty `$1$-free` set of columns. -/
theorem exists_isOneFreeColSet_of_card_lt [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι (ZMod 2)) (h : Fintype.card ρ < Fintype.card ι) :
    ∃ S : Finset ι, S.Nonempty ∧ A.IsOneFreeColSet S := by
  obtain ⟨S, hS, hE⟩ := exists_isEvenColSet_of_card_lt A h
  exact ⟨S, hS, hE.isOneFreeColSet⟩

/-- In particular, whenever `Fintype.card ρ < Fintype.card ι`, `A.stoppingDist ≤ A.evenColDist`
holds unconditionally. -/
theorem stoppingDist_le_evenColDist_of_card_lt [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι (ZMod 2)) (h : Fintype.card ρ < Fintype.card ι) :
    A.stoppingDist ≤ A.evenColDist :=
  stoppingDist_le_evenColDist (exists_isEvenColSet_of_card_lt A h)

end StoppingAndEvenDist

section InvarianceAndCollapse

variable {ρ ρ' ι ι' : Type*}

@[simp]
theorem rowSumNat_submatrix_equiv (A : Matrix ρ ι (ZMod 2)) (e₁ : ρ' ≃ ρ) (e₂ : ι' ≃ ι)
    (S : Finset ι') (r : ρ') :
    (A.submatrix e₁ e₂).rowSumNat S r = A.rowSumNat (S.map e₂.toEmbedding) (e₁ r) := by
  simp [rowSumNat_def]

/-- Permuting rows and columns of a binary matrix preserves `$1$-free` column sets. -/
theorem isOneFreeColSet_submatrix_equiv_iff (A : Matrix ρ ι (ZMod 2))
    (e₁ : ρ' ≃ ρ) (e₂ : ι' ≃ ι) (S : Finset ι') :
    (A.submatrix e₁ e₂).IsOneFreeColSet S ↔ A.IsOneFreeColSet (S.map e₂.toEmbedding) := by
  simp only [isOneFreeColSet_iff, rowSumNat_submatrix_equiv]
  exact ⟨fun h r ↦ by simpa using h (e₁.symm r), fun h r' ↦ h (e₁ r')⟩

/-- Permuting rows and columns of a binary matrix preserves even column sets. -/
theorem isEvenColSet_submatrix_equiv_iff (A : Matrix ρ ι (ZMod 2))
    (e₁ : ρ' ≃ ρ) (e₂ : ι' ≃ ι) (S : Finset ι') :
    (A.submatrix e₁ e₂).IsEvenColSet S ↔ A.IsEvenColSet (S.map e₂.toEmbedding) := by
  simp only [isEvenColSet_iff, rowSumNat_submatrix_equiv]
  exact ⟨fun h r ↦ by simpa using h (e₁.symm r), fun h r' ↦ h (e₁ r')⟩

/-- Stopping distance is invariant under arbitrary row and column permutations. -/
theorem stoppingDist_submatrix_equiv (A : Matrix ρ ι (ZMod 2)) (e₁ : ρ' ≃ ρ) (e₂ : ι' ≃ ι) :
    (A.submatrix e₁ e₂).stoppingDist = A.stoppingDist := by
  simp only [stoppingDist_def]
  congr 1
  ext k
  constructor
  · rintro ⟨S, hS, h1, rfl⟩
    exact ⟨S.map e₂.toEmbedding, hS.map,
      (isOneFreeColSet_submatrix_equiv_iff A e₁ e₂ S).mp h1, Finset.card_map _⟩
  · rintro ⟨T, hT, h1, rfl⟩
    refine ⟨T.map e₂.symm.toEmbedding, hT.map, ?_, Finset.card_map _⟩
    rw [isOneFreeColSet_submatrix_equiv_iff]
    have hmap : (T.map e₂.symm.toEmbedding).map e₂.toEmbedding = T := by
      ext j
      simp
    rwa [hmap]

/-- Code minimum distance is invariant under arbitrary row and column permutations. -/
theorem evenColDist_submatrix_equiv (A : Matrix ρ ι (ZMod 2)) (e₁ : ρ' ≃ ρ) (e₂ : ι' ≃ ι) :
    (A.submatrix e₁ e₂).evenColDist = A.evenColDist := by
  simp only [evenColDist_def]
  congr 1
  ext k
  constructor
  · rintro ⟨S, hS, hE, rfl⟩
    exact ⟨S.map e₂.toEmbedding, hS.map,
      (isEvenColSet_submatrix_equiv_iff A e₁ e₂ S).mp hE, Finset.card_map _⟩
  · rintro ⟨T, hT, hE, rfl⟩
    refine ⟨T.map e₂.symm.toEmbedding, hT.map, ?_, Finset.card_map _⟩
    rw [isEvenColSet_submatrix_equiv_iff]
    have hmap : (T.map e₂.symm.toEmbedding).map e₂.toEmbedding = T := by
      ext j
      simp
    rwa [hmap]

/-- Elementary collapse of a weight-`1` row `(r₀, c₀)` in a binary matrix `A`: deleting row `r₀`
and column `c₀` preserves stopping distance `stoppingDist` whenever `A r₀ c₀ = 1` and
`∀ j ≠ c₀, A r₀ j = 0`. -/
theorem stoppingDist_collapse (A : Matrix ρ ι (ZMod 2))
    (r₀ : ρ) (c₀ : ι) (h1 : A r₀ c₀ = 1) (h0 : ∀ j : ι, j ≠ c₀ → A r₀ j = 0) :
    (A.submatrix (Subtype.val : {r : ρ // r ≠ r₀} → ρ)
      (Subtype.val : {j : ι // j ≠ c₀} → ι)).stoppingDist = A.stoppingDist := by
  classical
  let B := A.submatrix (Subtype.val : {r : ρ // r ≠ r₀} → ρ)
    (Subtype.val : {j : ι // j ≠ c₀} → ι)
  let emb : {j : ι // j ≠ c₀} ↪ ι := Function.Embedding.subtype _
  have hc₀_notMem (S : Finset {j : ι // j ≠ c₀}) : c₀ ∉ S.map emb := by
    intro hmem
    rw [Finset.mem_map] at hmem
    obtain ⟨⟨j, hj⟩, _, hjeq⟩ := hmem
    exact hj hjeq
  have hrowSum (S : Finset {j : ι // j ≠ c₀}) (r : {r : ρ // r ≠ r₀}) :
      B.rowSumNat S r = A.rowSumNat (S.map emb) r.1 := by
    simp [B, rowSumNat_def, emb]
  have h1_iff (S : Finset {j : ι // j ≠ c₀}) :
      B.IsOneFreeColSet S ↔ A.IsOneFreeColSet (S.map emb) := by
    constructor
    · intro hB r
      by_cases hr : r = r₀
      · rw [hr]
        have hsum0 : A.rowSumNat (S.map emb) r₀ = 0 := by
          rw [rowSumNat_def]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjc : j ≠ c₀ := fun heq ↦ hc₀_notMem S (heq ▸ hj)
          rw [h0 j hjc]
          rfl
        omega
      · exact (hrowSum S ⟨r, hr⟩) ▸ hB ⟨r, hr⟩
    · intro hA ⟨r, hr⟩
      rw [hrowSum]
      exact hA r
  simp only [stoppingDist_def]
  congr 1
  ext k
  constructor
  · rintro ⟨S, hS, hB, rfl⟩
    exact ⟨S.map emb, hS.map, (h1_iff S).mp hB, Finset.card_map _⟩
  · rintro ⟨T, hT, hA, rfl⟩
    have hc₀T : c₀ ∉ T := by
      intro hc₀
      have hsum1 : A.rowSumNat T r₀ = 1 := by
        rw [rowSumNat_def, ← Finset.insert_erase hc₀,
          Finset.sum_insert (Finset.notMem_erase c₀ T)]
        have hrest : (∑ j ∈ T.erase c₀, (A r₀ j).val) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [h0 j (Finset.ne_of_mem_erase hj)]
            rfl
        rw [hrest, add_zero, h1]
        rfl
      exact hA r₀ hsum1
    let S : Finset {j : ι // j ≠ c₀} := T.subtype fun j ↦ j ≠ c₀
    have hSmap : S.map emb = T := by
      ext j
      simp only [Finset.mem_map, Finset.mem_subtype, S, emb, Function.Embedding.subtype_apply,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨fun heq ↦ hc₀T (heq ▸ hj), hj⟩⟩
    refine ⟨S, ?_, (h1_iff S).mpr (hSmap ▸ hA), ?_⟩
    · obtain ⟨j, hj⟩ := hT
      have hjc : j ≠ c₀ := fun heq ↦ hc₀T (heq ▸ hj)
      exact ⟨⟨j, hjc⟩, Finset.mem_subtype.mpr hj⟩
    · rw [← Finset.card_map emb, hSmap]

/-- Elementary collapse of a weight-`1` row `(r₀, c₀)` in a binary matrix `A` also preserves code
minimum distance `evenColDist`. -/
theorem evenColDist_collapse (A : Matrix ρ ι (ZMod 2))
    (r₀ : ρ) (c₀ : ι) (h1 : A r₀ c₀ = 1) (h0 : ∀ j : ι, j ≠ c₀ → A r₀ j = 0) :
    (A.submatrix (Subtype.val : {r : ρ // r ≠ r₀} → ρ)
      (Subtype.val : {j : ι // j ≠ c₀} → ι)).evenColDist = A.evenColDist := by
  classical
  let B := A.submatrix (Subtype.val : {r : ρ // r ≠ r₀} → ρ)
    (Subtype.val : {j : ι // j ≠ c₀} → ι)
  let emb : {j : ι // j ≠ c₀} ↪ ι := Function.Embedding.subtype _
  have hc₀_notMem (S : Finset {j : ι // j ≠ c₀}) : c₀ ∉ S.map emb := by
    intro hmem
    rw [Finset.mem_map] at hmem
    obtain ⟨⟨j, hj⟩, _, hjeq⟩ := hmem
    exact hj hjeq
  have hrowSum (S : Finset {j : ι // j ≠ c₀}) (r : {r : ρ // r ≠ r₀}) :
      B.rowSumNat S r = A.rowSumNat (S.map emb) r.1 := by
    simp [B, rowSumNat_def, emb]
  have hE_iff (S : Finset {j : ι // j ≠ c₀}) :
      B.IsEvenColSet S ↔ A.IsEvenColSet (S.map emb) := by
    constructor
    · intro hB r
      by_cases hr : r = r₀
      · rw [hr]
        have hsum0 : A.rowSumNat (S.map emb) r₀ = 0 := by
          rw [rowSumNat_def]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjc : j ≠ c₀ := fun heq ↦ hc₀_notMem S (heq ▸ hj)
          rw [h0 j hjc]
          rfl
        rw [hsum0]
        exact ⟨0, rfl⟩
      · exact (hrowSum S ⟨r, hr⟩) ▸ hB ⟨r, hr⟩
    · intro hA ⟨r, hr⟩
      rw [hrowSum]
      exact hA r
  simp only [evenColDist_def]
  congr 1
  ext k
  constructor
  · rintro ⟨S, hS, hB, rfl⟩
    exact ⟨S.map emb, hS.map, (hE_iff S).mp hB, Finset.card_map _⟩
  · rintro ⟨T, hT, hA, rfl⟩
    have hc₀T : c₀ ∉ T := by
      intro hc₀
      have hsum1 : A.rowSumNat T r₀ = 1 := by
        rw [rowSumNat_def, ← Finset.insert_erase hc₀,
          Finset.sum_insert (Finset.notMem_erase c₀ T)]
        have hrest : (∑ j ∈ T.erase c₀, (A r₀ j).val) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [h0 j (Finset.ne_of_mem_erase hj)]
            rfl
        rw [hrest, add_zero, h1]
        rfl
      obtain ⟨t, ht⟩ := hA r₀
      omega
    let S : Finset {j : ι // j ≠ c₀} := T.subtype fun j ↦ j ≠ c₀
    have hSmap : S.map emb = T := by
      ext j
      simp only [Finset.mem_map, Finset.mem_subtype, S, emb, Function.Embedding.subtype_apply,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨fun heq ↦ hc₀T (heq ▸ hj), hj⟩⟩
    refine ⟨S, ?_, (hE_iff S).mpr (hSmap ▸ hA), ?_⟩
    · obtain ⟨j, hj⟩ := hT
      have hjc : j ≠ c₀ := fun heq ↦ hc₀T (heq ▸ hj)
      exact ⟨⟨j, hjc⟩, Finset.mem_subtype.mpr hj⟩
    · rw [← Finset.card_map emb, hSmap]

end InvarianceAndCollapse

end Matrix

namespace BinaryStopping

open Matrix

/-- Extremal stopping distance $u(m, n)$: the maximum stopping distance `A.stoppingDist` over all
`m × n` binary matrices `A : Matrix (Fin m) (Fin n) (ZMod 2)`. -/
noncomputable def maxStoppingDist (m n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), A.stoppingDist = d}

/-- Definitional equation for `BinaryStopping.maxStoppingDist`. -/
theorem maxStoppingDist_def (m n : ℕ) :
    maxStoppingDist m n =
      sSup {d : ℕ | ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), A.stoppingDist = d} :=
  (rfl)

/-- Extremal code distance $\varepsilon(m, n)$: the maximum minimum code distance `A.evenColDist`
over all `m × n` binary matrices `A : Matrix (Fin m) (Fin n) (ZMod 2)`. -/
noncomputable def maxEvenColDist (m n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), A.evenColDist = d}

/-- Definitional equation for `BinaryStopping.maxEvenColDist`. -/
theorem maxEvenColDist_def (m n : ℕ) :
    maxEvenColDist m n =
      sSup {d : ℕ | ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), A.evenColDist = d} :=
  (rfl)

private lemma bddAbove_stoppingDist (m n : ℕ) :
    BddAbove {d : ℕ | ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), A.stoppingDist = d} := by
  refine ⟨n, ?_⟩
  rintro d ⟨A, rfl⟩
  exact (A.stoppingDist_le_card).trans_eq (Fintype.card_fin n)

private lemma bddAbove_evenColDist (m n : ℕ) :
    BddAbove {d : ℕ | ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), A.evenColDist = d} := by
  refine ⟨n, ?_⟩
  rintro d ⟨A, rfl⟩
  exact (A.evenColDist_le_card).trans_eq (Fintype.card_fin n)

theorem stoppingDist_le_maxStoppingDist {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    A.stoppingDist ≤ maxStoppingDist m n :=
  le_csSup (bddAbove_stoppingDist m n) ⟨A, rfl⟩

theorem evenColDist_le_maxEvenColDist {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    A.evenColDist ≤ maxEvenColDist m n :=
  le_csSup (bddAbove_evenColDist m n) ⟨A, rfl⟩

theorem le_maxStoppingDist {m n d : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hA : d ≤ A.stoppingDist) :
    d ≤ maxStoppingDist m n :=
  hA.trans (stoppingDist_le_maxStoppingDist A)

theorem le_maxEvenColDist {m n d : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hA : d ≤ A.evenColDist) :
    d ≤ maxEvenColDist m n :=
  hA.trans (evenColDist_le_maxEvenColDist A)

theorem exists_matrix_stoppingDist_eq (m n : ℕ) :
    ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), A.stoppingDist = maxStoppingDist m n :=
  Nat.sSup_mem
    (s := {d : ℕ | ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), A.stoppingDist = d})
    ⟨(0 : Matrix (Fin m) (Fin n) (ZMod 2)).stoppingDist, 0, rfl⟩
    (bddAbove_stoppingDist m n)

theorem exists_matrix_evenColDist_eq (m n : ℕ) :
    ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), A.evenColDist = maxEvenColDist m n :=
  Nat.sSup_mem
    (s := {d : ℕ | ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), A.evenColDist = d})
    ⟨(0 : Matrix (Fin m) (Fin n) (ZMod 2)).evenColDist, 0, rfl⟩
    (bddAbove_evenColDist m n)

theorem maxStoppingDist_le_iff {m n d : ℕ} :
    maxStoppingDist m n ≤ d ↔ ∀ A : Matrix (Fin m) (Fin n) (ZMod 2), A.stoppingDist ≤ d := by
  refine ⟨fun h A ↦ (stoppingDist_le_maxStoppingDist A).trans h, fun h ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_matrix_stoppingDist_eq m n
  exact hA ▸ h A

theorem maxEvenColDist_le_iff {m n d : ℕ} :
    maxEvenColDist m n ≤ d ↔ ∀ A : Matrix (Fin m) (Fin n) (ZMod 2), A.evenColDist ≤ d := by
  refine ⟨fun h A ↦ (evenColDist_le_maxEvenColDist A).trans h, fun h ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_matrix_evenColDist_eq m n
  exact hA ▸ h A

/-- For all `m, n : ℕ`, `maxStoppingDist m n ≤ maxEvenColDist m n`. -/
theorem maxStoppingDist_le_maxEvenColDist (m n : ℕ) :
    maxStoppingDist m n ≤ maxEvenColDist m n := by
  by_cases hmn : m < n
  · rw [maxStoppingDist_le_iff]
    intro A
    have hlt : Fintype.card (Fin m) < Fintype.card (Fin n) := by simpa using hmn
    exact (A.stoppingDist_le_evenColDist_of_card_lt hlt).trans (evenColDist_le_maxEvenColDist A)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hu0 : maxStoppingDist m 0 = 0 := Nat.eq_zero_of_le_zero <|
        maxStoppingDist_le_iff.mpr fun A ↦ (A.stoppingDist_le_card).trans_eq (Fintype.card_fin 0)
      rw [hu0]
      exact Nat.zero_le _
    · have hle_u : maxStoppingDist m n ≤ n :=
        maxStoppingDist_le_iff.mpr fun A ↦ (A.stoppingDist_le_card).trans_eq (Fintype.card_fin n)
      let B : Matrix (Fin m) (Fin n) (ZMod 2) := Matrix.of fun i j ↦
        if i.1 + 1 < n ∧ (j.1 = i.1 ∨ j.1 = i.1 + 1) then 1 else 0
      have hrow (r : ℕ) (hr : r + 1 < n) (S : Finset (Fin n)) :
          B.rowSumNat S ⟨r, by omega⟩ =
            (if (⟨r, by omega⟩ : Fin n) ∈ S then 1 else 0) +
            (if (⟨r + 1, hr⟩ : Fin n) ∈ S then 1 else 0) := by
        classical
        rw [rowSumNat_def]
        have hsub : S ∩ {⟨r, by omega⟩, ⟨r + 1, hr⟩} ⊆ S := Finset.inter_subset_left
        rw [← Finset.sum_subset hsub fun j hjS hjnot ↦ by
          have hpair : j ∉ ({⟨r, by omega⟩, ⟨r + 1, hr⟩} : Finset (Fin n)) := fun hm ↦
            hjnot (Finset.mem_inter.mpr ⟨hjS, hm⟩)
          have hj1 : j.1 ≠ r := fun h ↦ hpair (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
          have hj2 : j.1 ≠ r + 1 := fun h ↦
            hpair (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
          simp [B, hj1, hj2]]
        have hv1 : (1 : ZMod 2).val = 1 := by decide
        have h1 : (B ⟨r, by omega⟩ ⟨r, by omega⟩).val = 1 := by simp [B, hr, hv1]
        have h2 : (B ⟨r, by omega⟩ ⟨r + 1, hr⟩).val = 1 := by simp [B, hr, hv1]
        have hne : (⟨r, by omega⟩ : Fin n) ≠ ⟨r + 1, hr⟩ := by simp [Fin.ext_iff]
        by_cases hA : (⟨r, by omega⟩ : Fin n) ∈ S <;>
          by_cases hB : (⟨r + 1, hr⟩ : Fin n) ∈ S
        · have hinter : S ∩ {⟨r, by omega⟩, ⟨r + 1, hr⟩} = {⟨r, by omega⟩, ⟨r + 1, hr⟩} := by
            ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
          rw [hinter, Finset.sum_pair hne, h1, h2]; simp [hA, hB]
        · have hinter : S ∩ {⟨r, by omega⟩, ⟨r + 1, hr⟩} = {⟨r, by omega⟩} := by
            ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hjS, rfl | rfl⟩; exacts [rfl, absurd hjS hB]
            · rintro rfl; exact ⟨hA, Or.inl rfl⟩
          rw [hinter, Finset.sum_singleton, h1]; simp [hA, hB]
        · have hinter : S ∩ {⟨r, by omega⟩, ⟨r + 1, hr⟩} = {⟨r + 1, hr⟩} := by
            ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hjS, rfl | rfl⟩; exacts [absurd hjS hA, rfl]
            · rintro rfl; exact ⟨hB, Or.inr rfl⟩
          rw [hinter, Finset.sum_singleton, h2]; simp [hA, hB]
        · have hinter : S ∩ {⟨r, by omega⟩, ⟨r + 1, hr⟩} = ∅ := by
            ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false]
            rintro ⟨hjS, rfl | rfl⟩; exacts [hA hjS, hB hjS]
          rw [hinter, Finset.sum_empty]; simp [hA, hB]
      have hE_univ : B.IsEvenColSet Finset.univ := by
        rw [isEvenColSet_iff]
        intro i
        by_cases hi : i.1 + 1 < n
        · rw [show i = ⟨i.1, i.isLt⟩ from rfl, hrow i.1 hi]; simp
        · rw [show B.rowSumNat Finset.univ i = 0 by
            rw [rowSumNat_def]
            exact Finset.sum_eq_zero fun j _ ↦ by dsimp [B]; simp [hi]]
          exact ⟨0, rfl⟩
      have hge_n : n ≤ B.evenColDist := by
        rw [le_evenColDist_iff ⟨Finset.univ, ⟨⟨0, hn⟩, Finset.mem_univ _⟩, hE_univ⟩]
        intro S hS hE
        have hsucc (r : ℕ) (hr : r + 1 < n) :
            (⟨r, by omega⟩ : Fin n) ∈ S ↔ (⟨r + 1, hr⟩ : Fin n) ∈ S := by
          have hrE := (isEvenColSet_iff _ _).mp hE ⟨r, by omega⟩
          rw [hrow r hr S] at hrE
          rcases hrE with ⟨k, hk⟩
          by_cases hA : (⟨r, by omega⟩ : Fin n) ∈ S <;>
            by_cases hB : (⟨r + 1, hr⟩ : Fin n) ∈ S <;> simp_all <;> omega
        have h0_mem : ∀ j : Fin n, (⟨0, hn⟩ : Fin n) ∈ S ↔ j ∈ S := fun ⟨j, hj⟩ ↦ by
          induction j with
          | zero => rfl
          | succ j ih => exact (ih (by omega)).trans (hsucc j hj)
        have hSuniv : S = Finset.univ := by
          ext j
          simp only [Finset.mem_univ, iff_true]
          obtain ⟨j₀, hj₀⟩ := hS
          exact (h0_mem j).mp ((h0_mem j₀).mpr hj₀)
        rw [hSuniv, Finset.card_univ, Fintype.card_fin]
      exact hle_u.trans (le_maxEvenColDist B hge_n)

/-- `maxStoppingDist m n` is weakly increasing in the number of rows `m`. -/
theorem maxStoppingDist_mono_left {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂) :
    maxStoppingDist m₁ n ≤ maxStoppingDist m₂ n := by
  rw [maxStoppingDist_le_iff]
  intro A
  let B : Matrix (Fin m₂) (Fin n) (ZMod 2) := Matrix.of fun i j ↦
    if h : i.1 < m₁ then A ⟨i.1, h⟩ j else 0
  have h1_iff (S : Finset (Fin n)) : B.IsOneFreeColSet S ↔ A.IsOneFreeColSet S := by
    simp only [isOneFreeColSet_iff]
    constructor
    · intro hB ⟨i, hi⟩
      have hsum : B.rowSumNat S ⟨i, Nat.lt_of_lt_of_le hi hm⟩ = A.rowSumNat S ⟨i, hi⟩ := by
        simp [B, rowSumNat_def, hi]
      exact hsum ▸ hB ⟨i, Nat.lt_of_lt_of_le hi hm⟩
    · intro hA ⟨i, hi⟩
      by_cases hi1 : i < m₁
      · have hsum : B.rowSumNat S ⟨i, hi⟩ = A.rowSumNat S ⟨i, hi1⟩ := by
          simp [B, rowSumNat_def, hi1]
        exact hsum ▸ hA ⟨i, hi1⟩
      · have hsum : B.rowSumNat S ⟨i, hi⟩ = 0 := by
          simp [B, rowSumNat_def, hi1]
        omega
  have hdist : B.stoppingDist = A.stoppingDist := by
    simp only [stoppingDist_def, h1_iff]
  exact hdist ▸ stoppingDist_le_maxStoppingDist B

/-- `maxEvenColDist m n` is weakly increasing in the number of rows `m`. -/
theorem maxEvenColDist_mono_left {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂) :
    maxEvenColDist m₁ n ≤ maxEvenColDist m₂ n := by
  rw [maxEvenColDist_le_iff]
  intro A
  let B : Matrix (Fin m₂) (Fin n) (ZMod 2) := Matrix.of fun i j ↦
    if h : i.1 < m₁ then A ⟨i.1, h⟩ j else 0
  have hE_iff (S : Finset (Fin n)) : B.IsEvenColSet S ↔ A.IsEvenColSet S := by
    simp only [isEvenColSet_iff]
    constructor
    · intro hB ⟨i, hi⟩
      have hsum : B.rowSumNat S ⟨i, Nat.lt_of_lt_of_le hi hm⟩ = A.rowSumNat S ⟨i, hi⟩ := by
        simp [B, rowSumNat_def, hi]
      exact hsum ▸ hB ⟨i, Nat.lt_of_lt_of_le hi hm⟩
    · intro hA ⟨i, hi⟩
      by_cases hi1 : i < m₁
      · have hsum : B.rowSumNat S ⟨i, hi⟩ = A.rowSumNat S ⟨i, hi1⟩ := by
          simp [B, rowSumNat_def, hi1]
        exact hsum ▸ hA ⟨i, hi1⟩
      · have hsum : B.rowSumNat S ⟨i, hi⟩ = 0 := by
          simp [B, rowSumNat_def, hi1]
        rw [hsum]
        exact ⟨0, rfl⟩
  have hdist : B.evenColDist = A.evenColDist := by
    simp only [evenColDist_def, hE_iff]
  exact hdist ▸ evenColDist_le_maxEvenColDist B

/-- `maxStoppingDist m n` is weakly decreasing in the number of columns `n` for `m < n`. -/
theorem maxStoppingDist_anti_right {m n₁ n₂ : ℕ} (hmn : m < n₁) (hn : n₁ ≤ n₂) :
    maxStoppingDist m n₂ ≤ maxStoppingDist m n₁ := by
  rw [maxStoppingDist_le_iff]
  intro B
  let emb : Fin n₁ ↪ Fin n₂ := Fin.castLEEmb hn
  let A : Matrix (Fin m) (Fin n₁) (ZMod 2) := B.submatrix id emb
  have hlt1 : Fintype.card (Fin m) < Fintype.card (Fin n₁) := by simpa using hmn
  obtain ⟨S, hS, h1, hcard⟩ := exists_stoppingDist (A.exists_isOneFreeColSet_of_card_lt hlt1)
  have h1B : B.IsOneFreeColSet (S.map emb) := by
    intro r
    have hsum : B.rowSumNat (S.map emb) r = A.rowSumNat S r := by
      simp [A, rowSumNat_def, emb]
    exact hsum ▸ h1 r
  have hle : B.stoppingDist ≤ A.stoppingDist := by
    calc
      B.stoppingDist ≤ (S.map emb).card := stoppingDist_le hS.map h1B
      _ = S.card := Finset.card_map emb
      _ = A.stoppingDist := hcard
  exact hle.trans (stoppingDist_le_maxStoppingDist A)

/-- `maxEvenColDist m n` is weakly decreasing in the number of columns `n` for `m < n`. -/
theorem maxEvenColDist_anti_right {m n₁ n₂ : ℕ} (hmn : m < n₁) (hn : n₁ ≤ n₂) :
    maxEvenColDist m n₂ ≤ maxEvenColDist m n₁ := by
  rw [maxEvenColDist_le_iff]
  intro B
  let emb : Fin n₁ ↪ Fin n₂ := Fin.castLEEmb hn
  let A : Matrix (Fin m) (Fin n₁) (ZMod 2) := B.submatrix id emb
  have hlt1 : Fintype.card (Fin m) < Fintype.card (Fin n₁) := by simpa using hmn
  obtain ⟨S, hS, hE, hcard⟩ := exists_evenColDist (A.exists_isEvenColSet_of_card_lt hlt1)
  have hEB : B.IsEvenColSet (S.map emb) := by
    intro r
    have hsum : B.rowSumNat (S.map emb) r = A.rowSumNat S r := by
      simp [A, rowSumNat_def, emb]
    exact hsum ▸ hE r
  have hle : B.evenColDist ≤ A.evenColDist := by
    calc
      B.evenColDist ≤ (S.map emb).card := evenColDist_le hS.map hEB
      _ = S.card := Finset.card_map emb
      _ = A.evenColDist := hcard
  exact hle.trans (evenColDist_le_maxEvenColDist A)

/-- Diagonal monotonicity `maxStoppingDist m n ≤ maxStoppingDist (m + 1) (n + 1)`. -/
theorem maxStoppingDist_succ_succ (m n : ℕ) :
    maxStoppingDist m n ≤ maxStoppingDist (m + 1) (n + 1) := by
  rw [maxStoppingDist_le_iff]
  intro A
  let B : Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod 2) :=
    Matrix.of fun i j ↦
      if hi : i.1 < m then
        if hj : j.1 < n then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if j.1 = n then 1 else 0
  have hcol : (B.submatrix (Subtype.val : {r : Fin (m + 1) // r ≠ Fin.last m} → Fin (m + 1))
      (Subtype.val : {c : Fin (n + 1) // c ≠ Fin.last n} → Fin (n + 1))).stoppingDist =
      B.stoppingDist := by
    apply stoppingDist_collapse B (Fin.last m) (Fin.last n)
    · simp [B]
    · intro j hj
      have hjne : j.1 ≠ n := fun h ↦ hj (Fin.ext h)
      simp [B, hjne]
  let e₁ : Fin m ≃ {r : Fin (m + 1) // r ≠ Fin.last m} :=
    { toFun := fun i ↦ ⟨Fin.castSucc i, Fin.castSucc_ne_last i⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i.1, Fin.val_lt_last hi⟩
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext rfl) }
  let e₂ : Fin n ≃ {c : Fin (n + 1) // c ≠ Fin.last n} :=
    { toFun := fun j ↦ ⟨Fin.castSucc j, Fin.castSucc_ne_last j⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨j.1, Fin.val_lt_last hj⟩
      left_inv := fun j ↦ Fin.ext rfl
      right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.ext rfl) }
  have hsub : (B.submatrix (Subtype.val : {r : Fin (m + 1) // r ≠ Fin.last m} → Fin (m + 1))
      (Subtype.val : {c : Fin (n + 1) // c ≠ Fin.last n} → Fin (n + 1))).submatrix e₁ e₂ = A := by
    ext i j
    simp [B, e₁, e₂, i.isLt, j.isLt]
  have heq : B.stoppingDist = A.stoppingDist := by
    rw [← hcol, ← stoppingDist_submatrix_equiv _ e₁ e₂, hsub]
  exact heq ▸ stoppingDist_le_maxStoppingDist B

/-- Diagonal monotonicity `maxEvenColDist m n ≤ maxEvenColDist (m + 1) (n + 1)`. -/
theorem maxEvenColDist_succ_succ (m n : ℕ) :
    maxEvenColDist m n ≤ maxEvenColDist (m + 1) (n + 1) := by
  rw [maxEvenColDist_le_iff]
  intro A
  let B : Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod 2) :=
    Matrix.of fun i j ↦
      if hi : i.1 < m then
        if hj : j.1 < n then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if j.1 = n then 1 else 0
  have hcol : (B.submatrix (Subtype.val : {r : Fin (m + 1) // r ≠ Fin.last m} → Fin (m + 1))
      (Subtype.val : {c : Fin (n + 1) // c ≠ Fin.last n} → Fin (n + 1))).evenColDist =
      B.evenColDist := by
    apply evenColDist_collapse B (Fin.last m) (Fin.last n)
    · simp [B]
    · intro j hj
      have hjne : j.1 ≠ n := fun h ↦ hj (Fin.ext h)
      simp [B, hjne]
  let e₁ : Fin m ≃ {r : Fin (m + 1) // r ≠ Fin.last m} :=
    { toFun := fun i ↦ ⟨Fin.castSucc i, Fin.castSucc_ne_last i⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i.1, Fin.val_lt_last hi⟩
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext rfl) }
  let e₂ : Fin n ≃ {c : Fin (n + 1) // c ≠ Fin.last n} :=
    { toFun := fun j ↦ ⟨Fin.castSucc j, Fin.castSucc_ne_last j⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨j.1, Fin.val_lt_last hj⟩
      left_inv := fun j ↦ Fin.ext rfl
      right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.ext rfl) }
  have hsub : (B.submatrix (Subtype.val : {r : Fin (m + 1) // r ≠ Fin.last m} → Fin (m + 1))
      (Subtype.val : {c : Fin (n + 1) // c ≠ Fin.last n} → Fin (n + 1))).submatrix e₁ e₂ = A := by
    ext i j
    simp [B, e₁, e₂, i.isLt, j.isLt]
  have heq : B.evenColDist = A.evenColDist := by
    rw [← hcol, ← evenColDist_submatrix_equiv _ e₁ e₂, hsub]
  exact heq ▸ evenColDist_le_maxEvenColDist B

/-- Upper bound `maxEvenColDist m n ≤ m` for every `m ≥ 2` and `n ≥ m + 2`. -/
theorem maxEvenColDist_le_rows {m n : ℕ} (hm : 2 ≤ m) (hn : m + 2 ≤ n) :
    maxEvenColDist m n ≤ m := by
  rw [maxEvenColDist_le_iff]
  intro A
  by_contra! hgt
  have hcol_eq : ∀ j₁ j₂ : Fin n, ∀ i : Fin m, A i j₁ = A i j₂ := by
    intro j₁ j₂
    let base : Finset (Fin n) := {j₁, j₂}
    have hbase_le : base.card ≤ m + 2 := by
      have hle2 : base.card ≤ 2 := Finset.card_le_two
      omega
    have hcard_univ : m + 2 ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
    obtain ⟨V, hVsub, hVcard⟩ :=
      Finset.exists_subset_card_eq (show m + 2 - base.card ≤ (Finset.univ \ base).card by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega)
    let U : Finset (Fin n) := base ∪ V
    have hbaseU : base ⊆ U := Finset.subset_union_left
    have hdisj : Disjoint base V :=
      Finset.disjoint_left.mpr fun x hx hxV ↦ (Finset.mem_sdiff.mp (hVsub hxV)).2 hx
    have hUcard : U.card = m + 2 := by
      rw [Finset.card_union_of_disjoint hdisj, hVcard]
      omega
    have hzero (j : Fin n) (hjU : j ∈ U) : (∑ c ∈ U.erase j, A · c) = 0 := by
      let T : Finset (Fin n) := U.erase j
      have hTcard : T.card = m + 1 := by
        rw [Finset.card_erase_of_mem hjU, hUcard]
        omega
      let emb : ↥T ↪ Fin n := Function.Embedding.subtype _
      let AT : Matrix (Fin m) ↥T (ZMod 2) := A.submatrix id emb
      have hlt : Fintype.card (Fin m) < Fintype.card ↥T := by
        simp [hTcard]
      obtain ⟨S, hS, hE⟩ := AT.exists_isEvenColSet_of_card_lt hlt
      have hEA : A.IsEvenColSet (S.map emb) := by
        intro r
        have hsum : A.rowSumNat (S.map emb) r = AT.rowSumNat S r := by
          simp [AT, rowSumNat_def, emb]
        exact hsum ▸ hE r
      have hSle : S.card ≤ T.card := by simpa using (Finset.card_le_univ S)
      have hge : T.card ≤ S.card := by
        have := (A.evenColDist_le hS.map hEA).trans_eq (Finset.card_map emb)
        omega
      have hScard : S.card = T.card := le_antisymm hSle hge
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
      ext i
      have hEi := (isEvenColSet_iff_sum_eq_zero A (S.map emb)).mp hEA i
      have hmap : S.map emb = T := by
        ext c
        simp [emb, hSuniv]
      rwa [hmap] at hEi
    have hj₁U : j₁ ∈ U := hbaseU (Finset.mem_insert_self j₁ {j₂})
    have hj₂U : j₂ ∈ U := hbaseU (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))
    have h1 := hzero j₁ hj₁U
    have h2 := hzero j₂ hj₂U
    intro i
    have hi1 := congrFun h1 i
    have hi2 := congrFun h2 i
    have hsum1 : (∑ c ∈ U, A i c) = A i j₁ + ∑ c ∈ U.erase j₁, A i c :=
      (Finset.add_sum_erase U (A i ·) hj₁U).symm
    have hsum2 : (∑ c ∈ U, A i c) = A i j₂ + ∑ c ∈ U.erase j₂, A i c :=
      (Finset.add_sum_erase U (A i ·) hj₂U).symm
    have hi1' : (∑ c ∈ U.erase j₁, A i c) = 0 := by simpa using hi1
    have hi2' : (∑ c ∈ U.erase j₂, A i c) = 0 := by simpa using hi2
    rw [hi1', add_zero] at hsum1
    rw [hi2', add_zero] at hsum2
    exact hsum1.symm.trans hsum2
  let c₀ : Fin n := ⟨0, by omega⟩
  let c₁ : Fin n := ⟨1, by omega⟩
  have hcne : c₀ ≠ c₁ := by simp [c₀, c₁]
  have hEpair : A.IsEvenColSet ({c₀, c₁} : Finset (Fin n)) := by
    intro r
    rw [rowSumNat_def, Finset.sum_pair hcne, hcol_eq c₁ c₀ r]
    refine ⟨(A r c₀).val, by ring⟩
  have hle2 : A.evenColDist ≤ 2 :=
    (A.evenColDist_le (Finset.insert_nonempty c₀ {c₁}) hEpair).trans_eq
      (Finset.card_pair hcne)
  omega

/-- Griesmer bound on the even column distance of any `n × (n + k)` binary matrix with `k ≥ 1`:
`TauCeti.griesmerBound 2 k A.evenColDist ≤ n + k`. -/
theorem griesmer_evenColDist_le {n k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin (n + k)) (ZMod 2)) :
    TauCeti.griesmerBound 2 k A.evenColDist ≤ n + k := by
  classical
  have hrank : A.rank ≤ n := by
    simpa using (A.rank_le_card_height : A.rank ≤ Fintype.card (Fin n))
  have hdim : k ≤ Module.finrank (ZMod 2) A.checkedBy := by
    rw [Matrix.finrank_checkedBy, Fintype.card_fin]
    omega
  let b := Module.finBasis (ZMod 2) A.checkedBy
  let D : TauCeti.LinearCode (ZMod 2) (Fin (n + k)) :=
    (Submodule.span (ZMod 2)
      (Set.range fun j : Fin k ↦ b (Fin.castLE hdim j))).map A.checkedBy.subtype
  have hDC : D ≤ A.checkedBy := by
    intro x hx
    rw [Submodule.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hli_sub : LinearIndependent (ZMod 2) fun j : Fin k ↦ b (Fin.castLE hdim j) :=
    b.linearIndependent.comp (Fin.castLE hdim) (Fin.castLE_injective hdim)
  have hli : LinearIndependent (ZMod 2)
      fun j : Fin k ↦ (b (Fin.castLE hdim j) : Fin (n + k) → ZMod 2) :=
    hli_sub.map' A.checkedBy.subtype (Submodule.ker_subtype A.checkedBy)
  have hD_span : D = Submodule.span (ZMod 2)
      (Set.range fun j : Fin k ↦ (b (Fin.castLE hdim j) : Fin (n + k) → ZMod 2)) := by
    change (Submodule.span (ZMod 2)
      (Set.range fun j : Fin k ↦ b (Fin.castLE hdim j))).map A.checkedBy.subtype = _
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hDdim : Module.finrank (ZMod 2) D = k := by
    rw [hD_span, finrank_span_eq_card hli, Fintype.card_fin]
  have hDne : D ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hDdim
    omega
  have hgries := TauCeti.griesmerBound_le_card (C := D) hDne
  rw [ZMod.card, hDdim, Fintype.card_fin] at hgries
  have hDntriv : (D : Set (Fin (n + k) → ZMod 2)).Nontrivial := by
    obtain ⟨x, hxD, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDne
    exact ⟨x, hxD, 0, D.zero_mem, hx0⟩
  have hdist_le : A.evenColDist ≤ (D : Set (Fin (n + k) → ZMod 2)).hammingMinDist := by
    rw [A.evenColDist_eq_hammingMinDist]
    exact Set.hammingMinDist_le_of_subset hDntriv hDC
  exact (TauCeti.griesmerBound_mono_right hdist_le 2 k).trans hgries

private lemma sum_two_pow_sub_one_add (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), 2 ^ (m - j) = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero]
    have hreindex :
        ∑ j ∈ Finset.range (m + 1), 2 ^ (m + 1 - j) =
          2 * ∑ j ∈ Finset.range (m + 1), 2 ^ (m - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']
    rw [hreindex, ih]
    have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    omega

private lemma sum_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) = 2 ^ k - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.add_sub_cancel] using sum_two_pow_sub_one_add m

/-- Multiplication-form parity/Griesmer bound for every `n × (n + k)` binary matrix with `k ≥ 1`:
`(2 ^ k - 1) * A.evenColDist ≤ 2 ^ (k - 1) * (n + k)`. -/
theorem two_pow_sub_one_mul_evenColDist_le {n k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin (n + k)) (ZMod 2)) :
    (2 ^ k - 1) * A.evenColDist ≤ 2 ^ (k - 1) * (n + k) := by
  set d := A.evenColDist
  have hg : TauCeti.griesmerBound 2 k d ≤ n + k := griesmer_evenColDist_le hk A
  have hgeom : ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) = 2 ^ k - 1 := sum_two_pow_sub_one hk
  have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
      2 ^ (k - 1 - j) * d ≤ 2 ^ (k - 1) * ((d + 2 ^ j - 1) / 2 ^ j) := by
    have hjlt : j < k := Finset.mem_range.mp hj
    have hpj : 0 < 2 ^ j := Nat.pow_pos (by decide)
    have hsplit : 2 ^ (k - 1) = 2 ^ (k - 1 - j) * 2 ^ j := by
      rw [← pow_add, show k - 1 - j + j = k - 1 by omega]
    have hceil : d ≤ 2 ^ j * ((d + 2 ^ j - 1) / 2 ^ j) := by
      have hmod := Nat.div_add_mod (d + 2 ^ j - 1) (2 ^ j)
      have hlt : (d + 2 ^ j - 1) % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpj
      omega
    calc
      2 ^ (k - 1 - j) * d ≤ 2 ^ (k - 1 - j) * (2 ^ j * ((d + 2 ^ j - 1) / 2 ^ j)) :=
          Nat.mul_le_mul_left _ hceil
      _ = 2 ^ (k - 1) * ((d + 2 ^ j - 1) / 2 ^ j) := by
          rw [← mul_assoc, ← hsplit]
  calc
    (2 ^ k - 1) * d = ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) * d := by
        rw [← hgeom, Finset.sum_mul]
    _ ≤ ∑ j ∈ Finset.range k, 2 ^ (k - 1) * ((d + 2 ^ j - 1) / 2 ^ j) :=
        Finset.sum_le_sum hterm
    _ = 2 ^ (k - 1) * TauCeti.griesmerBound 2 k d := by
        rw [TauCeti.griesmerBound_def, Finset.mul_sum]
    _ ≤ 2 ^ (k - 1) * (n + k) := Nat.mul_le_mul_left _ hg

/-- Upper bound `A.evenColDist ≤ (2 ^ (k - 1) * (n + k)) / (2 ^ k - 1)` for every `n × (n + k)`
binary matrix with `k ≥ 1`. -/
theorem evenColDist_le_div {n k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin (n + k)) (ZMod 2)) :
    A.evenColDist ≤ 2 ^ (k - 1) * (n + k) / (2 ^ k - 1) := by
  have hpos : 0 < 2 ^ k - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  exact (Nat.le_div_iff_mul_le hpos).mpr
    (by simpa [mul_comm] using two_pow_sub_one_mul_evenColDist_le hk A)

/-- Upper bound `maxEvenColDist n (n + k) ≤ (2 ^ (k - 1) * (n + k)) / (2 ^ k - 1)` for all
`k ≥ 1`. -/
theorem maxEvenColDist_le_div {n k : ℕ} (hk : 1 ≤ k) :
    maxEvenColDist n (n + k) ≤ 2 ^ (k - 1) * (n + k) / (2 ^ k - 1) :=
  maxEvenColDist_le_iff.mpr fun A ↦ evenColDist_le_div hk A

/-- Upper bound `maxStoppingDist n (n + k) ≤ (2 ^ (k - 1) * (n + k)) / (2 ^ k - 1)` for all
`k ≥ 1`. -/
theorem maxStoppingDist_le_div {n k : ℕ} (hk : 1 ≤ k) :
    maxStoppingDist n (n + k) ≤ 2 ^ (k - 1) * (n + k) / (2 ^ k - 1) :=
  (maxStoppingDist_le_maxEvenColDist n (n + k)).trans (maxEvenColDist_le_div hk)

/-- The **Unique-Neighbor Rate Conjecture** (Nati Linial and Edan Orzech, *Bounds on
Unique-Neighbor Codes*, 2025) for binary parity-check matrices: there exist a positive
integer-valued function $f(m) = o(m)$ ($m \ge 1$) and a constant $\varepsilon_0 > 0$ such that
for all $m \ge 1$, every $m \times (m + f(m))$ binary matrix has a nonempty $1$-free set of at
most $(\frac{1}{2} - \varepsilon_0)(m + f(m))$ columns. -/
def UniqueNeighborRateConjecture : Prop :=
  ∃ (f : ℕ → ℕ) (ε₀ : ℝ),
    0 < ε₀ ∧
    (∀ m : ℕ, 0 < m → 0 < f m) ∧
    Filter.Tendsto (fun m : ℕ ↦ (f m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) ∧
    ∀ m : ℕ, 0 < m → ∀ A : Matrix (Fin m) (Fin (m + f m)) (ZMod 2),
      (A.stoppingDist : ℝ) ≤ (1 / 2 - ε₀) * ((m + f m : ℕ) : ℝ)

/-- Equivalence unfolding `BinaryStopping.UniqueNeighborRateConjecture`. -/
@[simp, grind =]
theorem uniqueNeighborRateConjecture_def :
    UniqueNeighborRateConjecture ↔
      ∃ (f : ℕ → ℕ) (ε₀ : ℝ),
        0 < ε₀ ∧
        (∀ m : ℕ, 0 < m → 0 < f m) ∧
        Filter.Tendsto (fun m : ℕ ↦ (f m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) ∧
        ∀ m : ℕ, 0 < m → ∀ A : Matrix (Fin m) (Fin (m + f m)) (ZMod 2),
          (A.stoppingDist : ℝ) ≤ (1 / 2 - ε₀) * ((m + f m : ℕ) : ℝ) :=
  Iff.rfl

end BinaryStopping
