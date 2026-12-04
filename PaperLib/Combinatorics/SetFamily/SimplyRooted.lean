module

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Flag
public import PaperLib.Combinatorics.SetFamily.UnionClosed

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Root Intervals, Adjoint Maps, and Euler–Poincaré for Simply Rooted Families

This module develops the cube-interval and combinatorial Euler–Poincaré theory of simply rooted
set families on `Finset (Finset α)`:

1. **Boolean intervals and cube collections**: `PaperLib.Finset.boolInterval A B`
   (`{C | A ⊆ C ∧ C ⊆ B}`), `PaperLib.Finset.subcubesOf ℱ`,
   `PaperLib.Finset.subcubesOfDim ℱ k`, `PaperLib.Finset.subcubesOfAt ℱ A k`, together with
   their bridge `PaperLib.Finset.subcubesOfEquivSubcube` to `Subcube α`
   (`PaperLib.Combinatorics.CubicalComplex`).
2. **Adjoint exclusion map and root sets**: `PaperLib.Finset.complUnionRoot ℱ A` (the union of all
   non-members `B ⊆ A` of `ℱ`) and `PaperLib.Finset.rootSet ℱ A` (`{i ∈ A | [i, A] ⊆ ℱ}`),
   proving `rootSet ℱ A = A \ complUnionRoot ℱ A` and that `complUnionRoot ℱ A ∉ ℱ` whenever it
   is nonempty and `PaperLib.Finset.IsSimplyRooted ℱ`.
3. **Upper interval decomposition and combinatorial Euler–Poincaré**:
   `PaperLib.Finset.upperSubcubeFamily ℱ A` (`{B ⊆ A | [B, A] ⊆ ℱ}`), its decomposition into
   `[i, A]` over `i ∈ rootSet ℱ A` when `complUnionRoot ℱ A ≠ ∅` (and `A.powerset` when
   `complUnionRoot ℱ A = ∅` and `∅ ∈ ℱ`), decomposition of `subcubesOf ℱ` upon erasing a
   maximal set `A ∈ ℱ`, the vanishing alternating cube-count identity around each nonempty
   `A ∈ ℱ`, the global combinatorial Euler–Poincaré identity `∑ (-1)^k |C_k(ℱ)| = 1` when
   `∅ ∈ ℱ`, and the shifted identity when `∅ ∉ ℱ`.

## Main declarations

* `PaperLib.Finset.boolInterval`, `PaperLib.Finset.subcubesOf`,
  `PaperLib.Finset.subcubesOfDim`, `PaperLib.Finset.subcubesOfAt`.
* `PaperLib.Finset.subcubesOfEquivSubcube`, `PaperLib.Finset.subcubesOfDimEquivSubcube`.
* `PaperLib.Finset.complUnionRoot`, `PaperLib.Finset.rootSet`,
  `PaperLib.Finset.rootSet_eq_sdiff_complUnionRoot`,
  `PaperLib.Finset.IsSimplyRooted.complUnionRoot_notMem_of_nonempty`.
* `PaperLib.Finset.upperSubcubeFamily`,
  `PaperLib.Finset.IsSimplyRooted.upperSubcubeFamily_eq_biUnion_boolInterval`,
  `PaperLib.Finset.upperSubcubeFamily_eq_powerset_of_complUnionRoot_eq_empty`,
  `PaperLib.Finset.subcubesOf_eq_union_erase_upperSubcubeFamily`.
* `PaperLib.Finset.IsSimplyRooted.sum_alternating_subcubesOfAt_eq_zero`,
  `PaperLib.Finset.IsSimplyRooted.sum_alternating_subcubesOfDim_eq_one`,
  `PaperLib.Finset.IsSimplyRooted.sum_alternating_subcubesOfDim_of_empty_notMem`.

## References

* I. Balla, B. Bollobás, and T. Eccles, "Union-closed families of sets",
  *J. Combin. Theory Ser. A* **120** (2013), no. 3, 531–544,
  `doi:10.1016/j.jcta.2012.10.005`.
* H. Bruhn and O. Schaudt, "The journey of the union-closed sets conjecture", *Graphs Combin.*
  **31** (2015), no. 6, 2043–2074, `doi:10.1007/s00373-014-1515-0`.
* B. Poonen, "Union-closed families", *J. Combin. Theory Ser. A* **59** (1992), no. 2, 253–268,
  `doi:10.1016/0097-3165(92)90068-6`.
* R. Morris, "FC-families and improved bounds for Frankl's conjecture", *European J. Combin.*
  (2004), `doi:10.1016/j.ejc.2004.07.012`.
* S. Jukna, *Extremal Combinatorics*, Texts in Theoretical Computer Science, Springer, Berlin,
  2011, `doi:10.1007/978-3-642-17364-6`.
* R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press, 2011,
  `doi:10.1017/cbo9781139058520`.
-/

public section

open Finset Subcube

namespace PaperLib.Finset

section IntervalsAndCubes

variable {α : Type*} [DecidableEq α]

/-- The Boolean interval `[A, B] = {C | A ⊆ C ∧ C ⊆ B}` as a `Finset (Finset α)`. -/
@[expose]
def boolInterval (A B : Finset α) : Finset (Finset α) :=
  B.powerset.filter (fun C ↦ A ⊆ C)

/-- Definitional expansion of `PaperLib.Finset.boolInterval`. -/
lemma boolInterval_def (A B : Finset α) :
    boolInterval A B = B.powerset.filter (fun C ↦ A ⊆ C) := rfl

/-- Membership characterization for `PaperLib.Finset.boolInterval`. -/
@[grind =]
theorem mem_boolInterval_iff {A B C : Finset α} :
    C ∈ boolInterval A B ↔ A ⊆ C ∧ C ⊆ B := by
  simp only [boolInterval_def, mem_filter, mem_powerset]
  exact and_comm

/-- If `¬ A ⊆ B`, the Boolean interval `[A, B]` is empty. -/
theorem boolInterval_eq_empty_of_not_subset {A B : Finset α} (h : ¬ A ⊆ B) :
    boolInterval A B = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro C hC
  rw [mem_boolInterval_iff] at hC
  exact h (hC.1.trans hC.2)

/-- The intersection of two Boolean intervals `[A, B]` and `[C, D]` is `[A ∪ C, B ∩ D]`. -/
theorem boolInterval_inter (A B C D : Finset α) :
    boolInterval A B ∩ boolInterval C D = boolInterval (A ∪ C) (B ∩ D) := by
  ext E
  simp only [mem_inter, mem_boolInterval_iff, union_subset_iff, subset_inter_iff]
  tauto

/-- When `A ⊆ B`, `A ∈ boolInterval A B`. -/
theorem left_mem_boolInterval {A B : Finset α} (hAB : A ⊆ B) : A ∈ boolInterval A B :=
  mem_boolInterval_iff.mpr ⟨Subset.rfl, hAB⟩

/-- When `A ⊆ B`, `B ∈ boolInterval A B`. -/
theorem right_mem_boolInterval {A B : Finset α} (hAB : A ⊆ B) : B ∈ boolInterval A B :=
  mem_boolInterval_iff.mpr ⟨hAB, Subset.rfl⟩

/-- The collection of nonempty subcubes `[A, B]` (`A ⊆ B`) contained in a family `ℱ`, represented
as pairs `(A, B) : Finset α × Finset α`. -/
@[expose]
def subcubesOf (ℱ : Finset (Finset α)) : Finset (Finset α × Finset α) :=
  (ℱ ×ˢ ℱ).filter (fun p ↦ p.1 ⊆ p.2 ∧ boolInterval p.1 p.2 ⊆ ℱ)

/-- Definitional expansion of `PaperLib.Finset.subcubesOf`. -/
lemma subcubesOf_def (ℱ : Finset (Finset α)) :
    subcubesOf ℱ = (ℱ ×ˢ ℱ).filter (fun p ↦ p.1 ⊆ p.2 ∧ boolInterval p.1 p.2 ⊆ ℱ) := rfl

/-- Membership characterization for `PaperLib.Finset.subcubesOf`. -/
@[grind =]
theorem mem_subcubesOf_iff {ℱ : Finset (Finset α)} {p : Finset α × Finset α} :
    p ∈ subcubesOf ℱ ↔ p.1 ⊆ p.2 ∧ boolInterval p.1 p.2 ⊆ ℱ := by
  rw [subcubesOf_def, mem_filter, mem_product]
  constructor
  · rintro ⟨_, hsub, hinter⟩; exact ⟨hsub, hinter⟩
  · rintro ⟨hsub, hinter⟩
    exact ⟨⟨hinter (left_mem_boolInterval hsub), hinter (right_mem_boolInterval hsub)⟩,
      hsub, hinter⟩

/-- `subcubesOf` commutes with intersections of families. -/
theorem subcubesOf_inter (ℱ 𝒢 : Finset (Finset α)) :
    subcubesOf (ℱ ∩ 𝒢) = subcubesOf ℱ ∩ subcubesOf 𝒢 := by
  ext p
  simp only [mem_inter, mem_subcubesOf_iff, subset_inter_iff]
  tauto

/-- `subcubesOf` is monotone with respect to family inclusion. -/
theorem subcubesOf_mono {ℱ 𝒢 : Finset (Finset α)} (h : ℱ ⊆ 𝒢) :
    subcubesOf ℱ ⊆ subcubesOf 𝒢 := by
  intro p hp
  rw [mem_subcubesOf_iff] at hp ⊢
  exact ⟨hp.1, hp.2.trans h⟩

/-- The `k`-dimensional subcubes `[A, B]` (`|B \ A| = k`) contained in `ℱ`. -/
@[expose]
def subcubesOfDim (ℱ : Finset (Finset α)) (k : ℕ) : Finset (Finset α × Finset α) :=
  (subcubesOf ℱ).filter (fun p ↦ (p.2 \ p.1).card = k)

/-- Definitional expansion of `PaperLib.Finset.subcubesOfDim`. -/
lemma subcubesOfDim_def (ℱ : Finset (Finset α)) (k : ℕ) :
    subcubesOfDim ℱ k = (subcubesOf ℱ).filter (fun p ↦ (p.2 \ p.1).card = k) := rfl

/-- Membership characterization for `PaperLib.Finset.subcubesOfDim`. -/
@[grind =]
theorem mem_subcubesOfDim_iff {ℱ : Finset (Finset α)} {k : ℕ} {p : Finset α × Finset α} :
    p ∈ subcubesOfDim ℱ k ↔ p.1 ⊆ p.2 ∧ boolInterval p.1 p.2 ⊆ ℱ ∧ (p.2 \ p.1).card = k := by
  simp only [subcubesOfDim_def, mem_filter, mem_subcubesOf_iff, and_assoc]

/-- The `k`-dimensional subcubes `[C, A]` of `ℱ` with upper endpoint equal to `A`. -/
@[expose]
def subcubesOfAt (ℱ : Finset (Finset α)) (A : Finset α) (k : ℕ) :
    Finset (Finset α × Finset α) :=
  (subcubesOfDim ℱ k).filter (fun p ↦ p.2 = A)

/-- Definitional expansion of `PaperLib.Finset.subcubesOfAt`. -/
lemma subcubesOfAt_def (ℱ : Finset (Finset α)) (A : Finset α) (k : ℕ) :
    subcubesOfAt ℱ A k = (subcubesOfDim ℱ k).filter (fun p ↦ p.2 = A) := rfl

/-- Membership characterization for `PaperLib.Finset.subcubesOfAt`. -/
@[grind =]
theorem mem_subcubesOfAt_iff {ℱ : Finset (Finset α)} {A : Finset α} {k : ℕ}
    {p : Finset α × Finset α} :
    p ∈ subcubesOfAt ℱ A k ↔
      p.1 ⊆ A ∧ boolInterval p.1 A ⊆ ℱ ∧ (A \ p.1).card = k ∧ p.2 = A := by
  simp only [subcubesOfAt_def, mem_filter, mem_subcubesOfDim_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, rfl⟩; exact ⟨h1, h2, h3, rfl⟩
  · rintro ⟨h1, h2, h3, rfl⟩; exact ⟨⟨h1, h2, h3⟩, rfl⟩

/-- Partition of `subcubesOfDim ℱ k` by upper endpoint `A ∈ ℱ`. -/
theorem subcubesOfDim_eq_biUnion_subcubesOfAt (ℱ : Finset (Finset α)) (k : ℕ) :
    subcubesOfDim ℱ k = ℱ.biUnion (fun A ↦ subcubesOfAt ℱ A k) := by
  ext p
  simp only [mem_biUnion, mem_subcubesOfAt_iff, mem_subcubesOfDim_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p.2, h2 (right_mem_boolInterval h1), h1, h2, h3, rfl⟩
  · rintro ⟨A, _, h1, h2, h3, rfl⟩
    exact ⟨h1, h2, h3⟩

/-- `subcubesOfAt` is pairwise disjoint across distinct upper endpoints `A`. -/
theorem pairwiseDisjoint_subcubesOfAt (ℱ : Finset (Finset α)) (k : ℕ) :
    (ℱ : Set (Finset α)).PairwiseDisjoint (fun A ↦ subcubesOfAt ℱ A k) := by
  intro A _ B _ hAB
  rw [Function.onFun, disjoint_left]
  intro p hpA hpB
  rw [mem_subcubesOfAt_iff] at hpA hpB
  exact hAB (hpA.2.2.2.symm.trans hpB.2.2.2)

/-- Cardinality of `subcubesOfDim ℱ k` as the sum of `(subcubesOfAt ℱ A k).card` over `A ∈ ℱ`. -/
theorem card_subcubesOfDim_eq_sum_subcubesOfAt (ℱ : Finset (Finset α)) (k : ℕ) :
    (subcubesOfDim ℱ k).card = ∑ A ∈ ℱ, (subcubesOfAt ℱ A k).card := by
  rw [subcubesOfDim_eq_biUnion_subcubesOfAt, card_biUnion (pairwiseDisjoint_subcubesOfAt ℱ k)]

end IntervalsAndCubes

section SubcubeBridge

section IntervalSubcube

variable {α : Type*} [DecidableEq α]

/-- The `Subcube α` corresponding to a Boolean interval `[A, B]` (`A ⊆ B`), fixing coordinates
in `A` to `true`, leaving coordinates in `B \ A` free (`none`), and fixing coordinates outside `B`
to `false`. -/
@[expose]
def intervalSubcube (A B : Finset α) : Subcube α :=
  ⟨fun i ↦ if i ∈ A then some true else if i ∈ B then none else some false⟩

/-- Definitional expansion of `PaperLib.Finset.intervalSubcube`. -/
lemma intervalSubcube_def (A B : Finset α) :
    intervalSubcube A B =
      ⟨fun i ↦ if i ∈ A then some true else if i ∈ B then none else some false⟩ := rfl

/-- The free coordinate set of `intervalSubcube A B` is `(B \ A : Finset α)`. -/
@[simp]
theorem freeSet_intervalSubcube (A B : Finset α) :
    (intervalSubcube A B).freeSet = ((B \ A : Finset α) : Set α) := by
  ext i
  simp only [Subcube.mem_freeSet_iff, intervalSubcube_def, Subcube.coe_mk, mem_coe, mem_sdiff]
  by_cases hiA : i ∈ A
  · simp [hiA]
  · by_cases hiB : i ∈ B <;> simp [hiA, hiB]

/-- The combinatorial dimension of `intervalSubcube A B` equals `(B \ A).card`. -/
@[simp]
theorem dim_intervalSubcube (A B : Finset α) :
    (intervalSubcube A B).dim = (B \ A).card := by
  rw [Subcube.dim_def, freeSet_intervalSubcube, Set.ncard_coe_finset]

end IntervalSubcube

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Over a finite ground type `α`, the subset family `c.toFinsetFamily` of a subcube `c` coincides
with the Boolean interval `boolInterval c.ones (c.ones ∪ c.twos)`. -/
theorem toFinsetFamily_eq_boolInterval (c : Subcube α) :
    c.toFinsetFamily = boolInterval c.ones (c.ones ∪ c.twos) := by
  ext X
  rw [Subcube.mem_toFinsetFamily_iff, mem_boolInterval_iff]

@[simp]
theorem ones_intervalSubcube (A B : Finset α) : (intervalSubcube A B).ones = A := by
  ext i
  simp only [Subcube.mem_ones_iff, intervalSubcube_def, Subcube.coe_mk]
  by_cases hiA : i ∈ A
  · simp [hiA]
  · by_cases hiB : i ∈ B <;> simp [hiA, hiB]

@[simp]
theorem twos_intervalSubcube (A B : Finset α) :
    (intervalSubcube A B).twos = B \ A := by
  ext i
  simp only [Subcube.mem_twos_iff, intervalSubcube_def, Subcube.coe_mk, mem_sdiff]
  by_cases hiA : i ∈ A
  · simp [hiA]
  · by_cases hiB : i ∈ B <;> simp [hiA, hiB]

/-- When `A ⊆ B`, `(intervalSubcube A B).toFinsetFamily = boolInterval A B`. -/
theorem toFinsetFamily_intervalSubcube {A B : Finset α} (hAB : A ⊆ B) :
    (intervalSubcube A B).toFinsetFamily = boolInterval A B := by
  rw [toFinsetFamily_eq_boolInterval, ones_intervalSubcube, twos_intervalSubcube,
    union_sdiff_of_subset hAB]

/-- For any subcube `c : Subcube α`, `((c.ones ∪ c.twos) \ c.ones).card = c.dim`. -/
theorem card_ones_union_twos_sdiff_ones (c : Subcube α) :
    ((c.ones ∪ c.twos) \ c.ones).card = c.dim := by
  have hsdiff : (c.ones ∪ c.twos) \ c.ones = c.twos := by
    ext i
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1 | h2, hn1⟩
      · exact (hn1 h1).elim
      · exact h2
    · intro h2
      exact ⟨Or.inr h2, disjoint_right.mp c.disjoint_ones_twos h2⟩
  rw [hsdiff, Subcube.card_twos_eq_dim]

/-- Bijection between subcubes `c : Subcube α` satisfying `c.toFinsetFamily ⊆ ℱ` and interval
pairs `(A, B) ∈ subcubesOf ℱ`. -/
@[expose]
def subcubesOfEquivSubcube (ℱ : Finset (Finset α)) :
    {c : Subcube α // c.toFinsetFamily ⊆ ℱ} ≃ subcubesOf ℱ where
  toFun c := ⟨(c.1.ones, c.1.ones ∪ c.1.twos), mem_subcubesOf_iff.mpr
    ⟨subset_union_left, (toFinsetFamily_eq_boolInterval c.1) ▸ c.2⟩⟩
  invFun p := ⟨intervalSubcube p.1.1 p.1.2, by
    have hp := mem_subcubesOf_iff.mp p.2
    rw [toFinsetFamily_intervalSubcube hp.1]
    exact hp.2⟩
  left_inv c := Subtype.ext (Subcube.toFinsetFamily_injective (by
    dsimp only
    rw [toFinsetFamily_intervalSubcube subset_union_left, ← toFinsetFamily_eq_boolInterval]))
  right_inv p := Subtype.ext (by
    have hp := mem_subcubesOf_iff.mp p.2
    dsimp only
    rw [ones_intervalSubcube, twos_intervalSubcube, union_sdiff_of_subset hp.1])

@[simp, grind =]
theorem coe_subcubesOfEquivSubcube (ℱ : Finset (Finset α))
    (c : {c : Subcube α // c.toFinsetFamily ⊆ ℱ}) :
    (subcubesOfEquivSubcube ℱ c).1 = (c.1.ones, c.1.ones ∪ c.1.twos) := rfl

@[simp, grind =]
theorem coe_subcubesOfEquivSubcube_symm (ℱ : Finset (Finset α)) (p : subcubesOf ℱ) :
    ((subcubesOfEquivSubcube ℱ).symm p).1 = intervalSubcube p.1.1 p.1.2 := rfl

/-- Dimension-preserving bijection between `k`-dimensional subcubes `c : Subcube α` contained in
`ℱ` and `subcubesOfDim ℱ k`. -/
@[expose]
def subcubesOfDimEquivSubcube (ℱ : Finset (Finset α)) (k : ℕ) :
    {c : Subcube α // c.toFinsetFamily ⊆ ℱ ∧ c.dim = k} ≃ subcubesOfDim ℱ k where
  toFun c := ⟨(c.1.ones, c.1.ones ∪ c.1.twos), mem_subcubesOfDim_iff.mpr
    ⟨subset_union_left, (toFinsetFamily_eq_boolInterval c.1) ▸ c.2.1,
      (card_ones_union_twos_sdiff_ones c.1).trans c.2.2⟩⟩
  invFun p := ⟨intervalSubcube p.1.1 p.1.2, by
    have hp := mem_subcubesOfDim_iff.mp p.2
    exact ⟨(toFinsetFamily_intervalSubcube hp.1).symm ▸ hp.2.1,
      (dim_intervalSubcube p.1.1 p.1.2).trans hp.2.2⟩⟩
  left_inv c := Subtype.ext (Subcube.toFinsetFamily_injective (by
    dsimp only
    rw [toFinsetFamily_intervalSubcube subset_union_left, ← toFinsetFamily_eq_boolInterval]))
  right_inv p := Subtype.ext (by
    have hp := mem_subcubesOfDim_iff.mp p.2
    dsimp only
    rw [ones_intervalSubcube, twos_intervalSubcube, union_sdiff_of_subset hp.1])

@[simp, grind =]
theorem coe_subcubesOfDimEquivSubcube (ℱ : Finset (Finset α)) (k : ℕ)
    (c : {c : Subcube α // c.toFinsetFamily ⊆ ℱ ∧ c.dim = k}) :
    (subcubesOfDimEquivSubcube ℱ k c).1 = (c.1.ones, c.1.ones ∪ c.1.twos) := rfl

@[simp, grind =]
theorem coe_subcubesOfDimEquivSubcube_symm (ℱ : Finset (Finset α)) (k : ℕ)
    (p : subcubesOfDim ℱ k) :
    ((subcubesOfDimEquivSubcube ℱ k).symm p).1 = intervalSubcube p.1.1 p.1.2 := rfl

end SubcubeBridge

section AdjointAndUpperIntervals

variable {α : Type*} [DecidableEq α]

/-- The union `φ(A) = ⋃_{B ⊆ A, B ∉ ℱ} B` of all subsets of `A` not belonging to `ℱ`.
When `ℱ` is simply rooted, `φ(A)` either lies outside `ℱ` or equals `∅`. -/
@[expose]
def complUnionRoot (ℱ : Finset (Finset α)) (A : Finset α) : Finset α :=
  (A.powerset \ ℱ).sup id

/-- Definitional expansion of `PaperLib.Finset.complUnionRoot`. -/
lemma complUnionRoot_def (ℱ : Finset (Finset α)) (A : Finset α) :
    complUnionRoot ℱ A = (A.powerset \ ℱ).sup id := rfl

/-- Characterization of element membership in `complUnionRoot ℱ A`. -/
@[grind =]
theorem mem_complUnionRoot_iff {ℱ : Finset (Finset α)} {A : Finset α} {i : α} :
    i ∈ complUnionRoot ℱ A ↔ ∃ B ⊆ A, B ∉ ℱ ∧ i ∈ B := by
  simp only [complUnionRoot_def, mem_sup, mem_sdiff, mem_powerset, id_eq]
  tauto

/-- `complUnionRoot ℱ A` is always a subset of `A`. -/
theorem complUnionRoot_subset (ℱ : Finset (Finset α)) (A : Finset α) :
    complUnionRoot ℱ A ⊆ A :=
  fun _ hi ↦ by
    obtain ⟨B, hBA, _, hiB⟩ := mem_complUnionRoot_iff.mp hi
    exact hBA hiB

/-- When `ℱ` is simply rooted and `complUnionRoot ℱ A` is nonempty, `complUnionRoot ℱ A ∉ ℱ`. -/
theorem IsSimplyRooted.complUnionRoot_notMem_of_nonempty {ℱ : Finset (Finset α)}
    (hℱ : IsSimplyRooted ℱ) {A : Finset α} (hne : (complUnionRoot ℱ A).Nonempty) :
    complUnionRoot ℱ A ∉ ℱ := by
  intro hmem
  obtain ⟨i, hi_phi, hroot⟩ := hℱ hmem hne
  obtain ⟨B, hBA, hBnℱ, hiB⟩ := mem_complUnionRoot_iff.mp hi_phi
  have hBsub : B ⊆ complUnionRoot ℱ A := fun _ hx ↦
    mem_complUnionRoot_iff.mpr ⟨B, hBA, hBnℱ, hx⟩
  exact hBnℱ (hroot (singleton_subset_iff.mpr hiB) hBsub)

/-- When `ℱ` is simply rooted, `complUnionRoot ℱ A` either lies outside `ℱ` or equals `∅`. -/
theorem IsSimplyRooted.complUnionRoot_notMem_or_eq_empty {ℱ : Finset (Finset α)}
    (hℱ : IsSimplyRooted ℱ) (A : Finset α) :
    complUnionRoot ℱ A ∉ ℱ ∨ complUnionRoot ℱ A = ∅ := by
  by_cases hne : (complUnionRoot ℱ A).Nonempty
  · exact Or.inl (hℱ.complUnionRoot_notMem_of_nonempty hne)
  · exact Or.inr (not_nonempty_iff_eq_empty.mp hne)

/-- Over a finite type `α`, if `ℱ` is simply rooted then `complUnionRoot ℱ A` lies in
`(Finset.univ \ ℱ) ∪ {∅}`. -/
theorem IsSimplyRooted.complUnionRoot_mem_compl_union [Fintype α] {ℱ : Finset (Finset α)}
    (hℱ : IsSimplyRooted ℱ) (A : Finset α) :
    complUnionRoot ℱ A ∈ (univ \ ℱ) ∪ {(∅ : Finset α)} := by
  rcases hℱ.complUnionRoot_notMem_or_eq_empty A with hnot | hemp
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
  · exact mem_union_right _ (mem_singleton.mpr hemp)

/-- The set of root elements `i ∈ A` such that `[i, A] ⊆ ℱ`. -/
@[expose]
def rootSet (ℱ : Finset (Finset α)) (A : Finset α) : Finset α :=
  A.filter (fun i ↦ boolInterval {i} A ⊆ ℱ)

/-- Definitional expansion of `PaperLib.Finset.rootSet`. -/
lemma rootSet_def (ℱ : Finset (Finset α)) (A : Finset α) :
    rootSet ℱ A = A.filter (fun i ↦ boolInterval {i} A ⊆ ℱ) := rfl

/-- Membership characterization for `PaperLib.Finset.rootSet`. -/
@[grind =]
theorem mem_rootSet_iff {ℱ : Finset (Finset α)} {A : Finset α} {i : α} :
    i ∈ rootSet ℱ A ↔ i ∈ A ∧ ∀ C, i ∈ C → C ⊆ A → C ∈ ℱ := by
  rw [rootSet_def, mem_filter]
  refine and_congr_right fun _ ↦ ?_
  rw [subset_iff]
  simp only [mem_boolInterval_iff, singleton_subset_iff]
  exact ⟨fun h C hiC hCA ↦ h ⟨hiC, hCA⟩, fun h _ hC ↦ h _ hC.1 hC.2⟩

/-- **Adjoint complementation identity**: `{i ∈ A | [i, A] ⊆ ℱ} = A \ φ(A)`. -/
theorem rootSet_eq_sdiff_complUnionRoot (ℱ : Finset (Finset α)) (A : Finset α) :
    rootSet ℱ A = A \ complUnionRoot ℱ A := by
  ext i
  rw [mem_sdiff, mem_rootSet_iff, mem_complUnionRoot_iff]
  constructor
  · rintro ⟨hiA, hroot⟩
    refine ⟨hiA, ?_⟩
    rintro ⟨B, hBA, hBnℱ, hiB⟩
    exact hBnℱ (hroot B hiB hBA)
  · rintro ⟨hiA, hnot⟩
    refine ⟨hiA, fun C hiC hCA ↦ ?_⟩
    by_contra hCnℱ
    exact hnot ⟨C, hCA, hCnℱ, hiC⟩

/-- If `ℱ` is simply rooted and `A ∈ ℱ` is nonempty, then `rootSet ℱ A` is nonempty. -/
theorem IsSimplyRooted.rootSet_nonempty {ℱ : Finset (Finset α)} (hℱ : IsSimplyRooted ℱ)
    {A : Finset α} (hA : A ∈ ℱ) (hAne : A.Nonempty) : (rootSet ℱ A).Nonempty := by
  obtain ⟨i, hiA, hroot⟩ := hℱ hA hAne
  exact ⟨i, mem_rootSet_iff.mpr ⟨hiA, fun C hiC hCA ↦ hroot (singleton_subset_iff.mpr hiC) hCA⟩⟩

/-- The upper subcube family `ℱ_A = {B ⊆ A | [B, A] ⊆ ℱ}` of `ℱ` at `A`. -/
@[expose]
def upperSubcubeFamily (ℱ : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  A.powerset.filter (fun B ↦ boolInterval B A ⊆ ℱ)

/-- Definitional expansion of `PaperLib.Finset.upperSubcubeFamily`. -/
lemma upperSubcubeFamily_def (ℱ : Finset (Finset α)) (A : Finset α) :
    upperSubcubeFamily ℱ A = A.powerset.filter (fun B ↦ boolInterval B A ⊆ ℱ) := rfl

/-- Membership characterization for `PaperLib.Finset.upperSubcubeFamily`. -/
@[grind =]
theorem mem_upperSubcubeFamily_iff {ℱ : Finset (Finset α)} {A B : Finset α} :
    B ∈ upperSubcubeFamily ℱ A ↔ B ⊆ A ∧ boolInterval B A ⊆ ℱ := by
  simp only [upperSubcubeFamily_def, mem_filter, mem_powerset]

/-- `upperSubcubeFamily ℱ A` is contained in `ℱ`. -/
theorem upperSubcubeFamily_subset (ℱ : Finset (Finset α)) (A : Finset α) :
    upperSubcubeFamily ℱ A ⊆ ℱ := by
  intro B hB
  rw [mem_upperSubcubeFamily_iff] at hB
  exact hB.2 (left_mem_boolInterval hB.1)

/-- Alternative filter description of `upperSubcubeFamily ℱ A` as `{B ∈ ℱ | B ⊆ A ∧ [B, A] ⊆ ℱ}`.
-/
theorem upperSubcubeFamily_eq_filter (ℱ : Finset (Finset α)) (A : Finset α) :
    upperSubcubeFamily ℱ A = ℱ.filter (fun B ↦ B ⊆ A ∧ boolInterval B A ⊆ ℱ) := by
  ext B
  rw [mem_upperSubcubeFamily_iff, mem_filter]
  exact ⟨fun ⟨hBA, hinter⟩ ↦ ⟨hinter (left_mem_boolInterval hBA), hBA, hinter⟩,
    fun ⟨_, hBA, hinter⟩ ↦ ⟨hBA, hinter⟩⟩

/-- Every Boolean interval `[i, A] ⊆ ℱ` (`i ∈ rootSet ℱ A`) is contained in
`upperSubcubeFamily ℱ A`. -/
theorem biUnion_rootSet_boolInterval_subset (ℱ : Finset (Finset α)) (A : Finset α) :
    (rootSet ℱ A).biUnion (fun i ↦ boolInterval {i} A) ⊆ upperSubcubeFamily ℱ A := by
  intro C hC
  rw [mem_biUnion] at hC
  obtain ⟨i, hi, hCi⟩ := hC
  rw [mem_rootSet_iff] at hi
  rw [mem_boolInterval_iff, singleton_subset_iff] at hCi
  refine mem_upperSubcubeFamily_iff.mpr ⟨hCi.2, fun D hD ↦ ?_⟩
  rw [mem_boolInterval_iff] at hD
  exact hi.2 D (hD.1 hCi.1) hD.2

/-- When `complUnionRoot ℱ A = ∅` and `∅ ∈ ℱ`, every subset of `A` belongs to `ℱ` and
`upperSubcubeFamily ℱ A = A.powerset`. -/
theorem upperSubcubeFamily_eq_powerset_of_complUnionRoot_eq_empty {ℱ : Finset (Finset α)}
    (hempty : (∅ : Finset α) ∈ ℱ) {A : Finset α} (hphi : complUnionRoot ℱ A = ∅) :
    upperSubcubeFamily ℱ A = A.powerset := by
  have hsub : A.powerset ⊆ ℱ := by
    intro B hB
    rw [mem_powerset] at hB
    rcases B.eq_empty_or_nonempty with rfl | ⟨i, hiB⟩
    · exact hempty
    · by_contra hBnℱ
      have hi : i ∈ complUnionRoot ℱ A := mem_complUnionRoot_iff.mpr ⟨B, hB, hBnℱ, hiB⟩
      rw [hphi] at hi
      exact notMem_empty i hi
  ext B
  rw [mem_upperSubcubeFamily_iff, mem_powerset]
  refine ⟨fun h ↦ h.1, fun hBA ↦ ⟨hBA, fun C hC ↦ ?_⟩⟩
  rw [mem_boolInterval_iff] at hC
  exact hsub (mem_powerset.mpr hC.2)

/-- When `ℱ` is simply rooted and `complUnionRoot ℱ A ≠ ∅`, `upperSubcubeFamily ℱ A` decomposes
as `⋃_{i ∈ rootSet ℱ A} [i, A]`. -/
theorem IsSimplyRooted.upperSubcubeFamily_eq_biUnion_boolInterval {ℱ : Finset (Finset α)}
    (hℱ : IsSimplyRooted ℱ) {A : Finset α} (hphi : complUnionRoot ℱ A ≠ ∅) :
    upperSubcubeFamily ℱ A = (rootSet ℱ A).biUnion (fun i ↦ boolInterval {i} A) := by
  apply Subset.antisymm _ (biUnion_rootSet_boolInterval_subset ℱ A)
  intro C hC
  rw [mem_upperSubcubeFamily_iff] at hC
  have hne_phi : (complUnionRoot ℱ A).Nonempty := nonempty_iff_ne_empty.mpr hphi
  have hnot_mem : complUnionRoot ℱ A ∉ ℱ := hℱ.complUnionRoot_notMem_of_nonempty hne_phi
  by_contra hnot
  have hno_root : ∀ j ∈ rootSet ℱ A, j ∉ C := by
    intro j hj hjC
    apply hnot
    exact mem_biUnion.mpr ⟨j, hj, mem_boolInterval_iff.mpr ⟨singleton_subset_iff.mpr hjC, hC.1⟩⟩
  have hCsub : C ⊆ complUnionRoot ℱ A := by
    intro x hxC
    by_contra hxphi
    have hx_root : x ∈ rootSet ℱ A := by
      rw [rootSet_eq_sdiff_complUnionRoot, mem_sdiff]
      exact ⟨hC.1 hxC, hxphi⟩
    exact hno_root x hx_root hxC
  have hphi_in : complUnionRoot ℱ A ∈ boolInterval C A :=
    mem_boolInterval_iff.mpr ⟨hCsub, complUnionRoot_subset ℱ A⟩
  exact hnot_mem (hC.2 hphi_in)

/-- When `ℱ` is simply rooted and `complUnionRoot ℱ A ≠ ∅`, `B ∈ upperSubcubeFamily ℱ A` iff
`B ⊆ A` and `¬ B ⊆ complUnionRoot ℱ A`, so `upperSubcubeFamily ℱ A = A.powerset \ φ(A).powerset`.
-/
theorem IsSimplyRooted.upperSubcubeFamily_eq_powerset_sdiff {ℱ : Finset (Finset α)}
    (hℱ : IsSimplyRooted ℱ) {A : Finset α} (hphi : complUnionRoot ℱ A ≠ ∅) :
    upperSubcubeFamily ℱ A = A.powerset \ (complUnionRoot ℱ A).powerset := by
  rw [hℱ.upperSubcubeFamily_eq_biUnion_boolInterval hphi]
  ext B
  simp only [mem_biUnion, mem_boolInterval_iff, singleton_subset_iff, mem_sdiff, mem_powerset]
  rw [rootSet_eq_sdiff_complUnionRoot]
  constructor
  · rintro ⟨i, hi, hiB, hBA⟩
    rw [mem_sdiff] at hi
    exact ⟨hBA, fun hsub ↦ hi.2 (hsub hiB)⟩
  · rintro ⟨hBA, hnotsub⟩
    rw [not_subset] at hnotsub
    obtain ⟨i, hiB, hiphi⟩ := hnotsub
    exact ⟨i, mem_sdiff.mpr ⟨hBA hiB, hiphi⟩, hiB, hBA⟩

/-- For a maximal member `A ∈ ℱ` (meaning no strict superset of `A` lies in `ℱ`), erasing `A`
splits the cube set `subcubesOf ℱ` into `subcubesOf (ℱ.erase A)` and
`subcubesOf (upperSubcubeFamily ℱ A)`. -/
theorem subcubesOf_eq_union_erase_upperSubcubeFamily {ℱ : Finset (Finset α)} {A : Finset α}
    (hmax : ∀ B ∈ ℱ, A ⊆ B → B = A) :
    subcubesOf ℱ = subcubesOf (ℱ.erase A) ∪ subcubesOf (upperSubcubeFamily ℱ A) := by
  ext p
  rw [mem_union, mem_subcubesOf_iff, mem_subcubesOf_iff, mem_subcubesOf_iff]
  constructor
  · rintro ⟨hp12, hinter⟩
    by_cases hp2A : p.2 = A
    · refine Or.inr ⟨hp12, fun C hC ↦ ?_⟩
      rw [mem_boolInterval_iff] at hC
      refine mem_upperSubcubeFamily_iff.mpr ⟨hC.2.trans hp2A.le, fun D hD ↦ ?_⟩
      rw [mem_boolInterval_iff] at hD
      exact hinter (mem_boolInterval_iff.mpr ⟨hC.1.trans hD.1, hp2A ▸ hD.2⟩)
    · refine Or.inl ⟨hp12, fun C hC ↦ mem_erase_of_ne_of_mem ?_ (hinter hC)⟩
      intro hCA
      rw [mem_boolInterval_iff] at hC
      have hp2_mem : p.2 ∈ ℱ := hinter (right_mem_boolInterval hp12)
      exact hp2A (hmax p.2 hp2_mem (hCA ▸ hC.2))
  · rintro (⟨hp12, hinter⟩ | ⟨hp12, hinter⟩)
    · exact ⟨hp12, hinter.trans (erase_subset A ℱ)⟩
    · exact ⟨hp12, hinter.trans (upperSubcubeFamily_subset ℱ A)⟩

/-- `(ℱ.erase A) ∩ upperSubcubeFamily ℱ A = (upperSubcubeFamily ℱ A).erase A`. -/
theorem erase_inter_upperSubcubeFamily {ℱ : Finset (Finset α)} (A : Finset α) :
    (ℱ.erase A) ∩ upperSubcubeFamily ℱ A = (upperSubcubeFamily ℱ A).erase A := by
  ext B
  simp only [mem_inter, mem_erase]
  constructor
  · rintro ⟨⟨hne, _⟩, hB⟩; exact ⟨hne, hB⟩
  · rintro ⟨hne, hB⟩; exact ⟨⟨hne, upperSubcubeFamily_subset ℱ A hB⟩, hB⟩

/-- When `complUnionRoot ℱ A = ∅` and `∅ ∈ ℱ`, `(upperSubcubeFamily ℱ A).erase A` decomposes
as `⋃_{i ∈ A} [∅, A \ {i}]`. -/
theorem erase_upperSubcubeFamily_eq_biUnion_of_complUnionRoot_eq_empty {ℱ : Finset (Finset α)}
    (hempty : (∅ : Finset α) ∈ ℱ) {A : Finset α} (hphi : complUnionRoot ℱ A = ∅) :
    (upperSubcubeFamily ℱ A).erase A = A.biUnion (fun i ↦ boolInterval ∅ (A.erase i)) := by
  rw [upperSubcubeFamily_eq_powerset_of_complUnionRoot_eq_empty hempty hphi]
  ext B
  simp only [mem_erase, mem_powerset, mem_biUnion, mem_boolInterval_iff, empty_subset, true_and]
  constructor
  · rintro ⟨hBne, hBA⟩
    have hss : B ⊂ A := _root_.ssubset_iff_subset_ne.mpr ⟨hBA, hBne⟩
    obtain ⟨i, hiA, hiB⟩ := exists_of_ssubset hss
    exact ⟨i, hiA, subset_erase.mpr ⟨hBA, hiB⟩⟩
  · rintro ⟨i, hiA, hBerase⟩
    refine ⟨fun heq ↦ ?_, hBerase.trans (erase_subset i A)⟩
    exact notMem_erase i A (hBerase (heq ▸ hiA))

/-- When `ℱ` is simply rooted and `complUnionRoot ℱ A ≠ ∅`, `(upperSubcubeFamily ℱ A).erase A`
decomposes into intervals `[i, A \ {j}]` over `i ∈ rootSet ℱ A` and `j ∈ A \ {i}`. -/
theorem IsSimplyRooted.erase_upperSubcubeFamily_eq_biUnion {ℱ : Finset (Finset α)}
    (hℱ : IsSimplyRooted ℱ) {A : Finset α} (hphi : complUnionRoot ℱ A ≠ ∅) :
    (upperSubcubeFamily ℱ A).erase A =
      (rootSet ℱ A).biUnion fun i ↦
        (A.erase i).biUnion (fun j ↦ boolInterval {i} (A.erase j)) := by
  rw [hℱ.upperSubcubeFamily_eq_biUnion_boolInterval hphi]
  ext B
  simp only [mem_erase, mem_biUnion, mem_boolInterval_iff, singleton_subset_iff]
  constructor
  · rintro ⟨hBne, i, hi_root, hiB, hBA⟩
    have hss : B ⊂ A := _root_.ssubset_iff_subset_ne.mpr ⟨hBA, hBne⟩
    obtain ⟨j, hjA, hjB⟩ := exists_of_ssubset hss
    have hji : j ≠ i := fun heq ↦ hjB (heq ▸ hiB)
    exact ⟨i, hi_root, j, ⟨hji, hjA⟩, hiB, subset_erase.mpr ⟨hBA, hjB⟩⟩
  · rintro ⟨i, hi_root, j, hj_erase, hiB, hBerase⟩
    refine ⟨fun heq ↦ ?_, i, hi_root, hiB, hBerase.trans (erase_subset j A)⟩
    exact notMem_erase j A (hBerase (heq ▸ hj_erase.2))

end AdjointAndUpperIntervals

section CombinatorialEulerPoincare

variable {α : Type*} [DecidableEq α]

private theorem alternating_sum_choose_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∑ t ∈ range (m + 1), (-1 : ℤ) ^ t * ((m.choose t : ℤ)) = 0 := by
  have h := (add_pow (-1 : ℤ) (1 : ℤ) m).symm
  rw [neg_add_cancel, zero_pow (by omega)] at h
  calc
    ∑ t ∈ range (m + 1), (-1 : ℤ) ^ t * ((m.choose t : ℤ))
        = ∑ t ∈ range (m + 1), (-1 : ℤ) ^ t * (1 : ℤ) ^ (m - t) * (m.choose t : ℤ) := by
          refine sum_congr rfl fun t _ ↦ ?_; rw [one_pow, mul_one]
    _ = 0 := h

private theorem alternating_sum_choose_rev_eq_zero {m p : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) :
    ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * ((p.choose (m - k) : ℤ)) = 0 := by
  rw [← sum_range_reflect (fun t ↦ (-1 : ℤ) ^ t * ((p.choose (m - t) : ℤ))) (m + 1)]
  have hshift :
      (∑ j ∈ range (m + 1),
        (-1 : ℤ) ^ (m + 1 - 1 - j) * ((p.choose (m - (m + 1 - 1 - j)) : ℤ))) =
      (-1 : ℤ) ^ m * ∑ t ∈ range (m + 1), (-1 : ℤ) ^ t * ((p.choose t : ℤ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    have htm : t ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have h1 : m + 1 - 1 - t = m - t := by omega
    have h2 : m - (m - t) = t := by omega
    rw [h1, h2]
    have hsign : (-1 : ℤ) ^ (m - t) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ t := by
      have hpow : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m - t) * (-1 : ℤ) ^ t := by
        rw [← pow_add, Nat.sub_add_cancel htm]
      rw [hpow, mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul t), mul_one]
    rw [hsign, mul_assoc]
  rw [hshift]
  have htrunc :
      ∑ t ∈ range (m + 1), (-1 : ℤ) ^ t * ((p.choose t : ℤ)) =
      ∑ t ∈ range (p + 1), (-1 : ℤ) ^ t * ((p.choose t : ℤ)) := by
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ hpm)) fun t ht htp ↦ ?_
    rw [mem_range] at ht htp
    have hlt : p < t := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  rw [htrunc, alternating_sum_choose_eq_zero hp, mul_zero]

private theorem card_subcubesOfAt_eq_card_filter {ℱ : Finset (Finset α)} (A : Finset α) (k : ℕ) :
    (subcubesOfAt ℱ A k).card =
      ((upperSubcubeFamily ℱ A).filter (fun B ↦ (A \ B).card = k)).card := by
  refine card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun B hB ↦ ?_)
  · rw [mem_subcubesOfAt_iff] at hp
    rw [mem_filter, mem_upperSubcubeFamily_iff]
    exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2.1⟩
  · rw [mem_subcubesOfAt_iff] at hp₁ hp₂
    exact Prod.ext heq (hp₁.2.2.2.symm ▸ hp₂.2.2.2.symm ▸ rfl)
  · rw [mem_filter, mem_upperSubcubeFamily_iff] at hB
    exact ⟨(B, A), mem_subcubesOfAt_iff.mpr ⟨hB.1.1, hB.1.2, hB.2, rfl⟩, rfl⟩

private theorem card_powerset_filter_sdiff_card {S A : Finset α} (hSA : S ⊆ A) {k : ℕ}
    (hk : k ≤ A.card) :
    (S.powerset.filter (fun B ↦ (A \ B).card = k)).card = S.card.choose (A.card - k) := by
  have heq :
      S.powerset.filter (fun B ↦ (A \ B).card = k) = S.powersetCard (A.card - k) := by
    ext B
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    refine and_congr_right fun hBS ↦ ?_
    have hBA : B ⊆ A := hBS.trans hSA
    have hadd := card_sdiff_add_card_eq_card hBA
    omega
  rw [heq, card_powersetCard]

/-- **Rooted Euler–Poincaré identity around a nonempty member `A ∈ ℱ`**: when `ℱ` is simply
rooted and `∅ ∈ ℱ`, the alternating count of subcubes `[C, A] ⊆ ℱ` vanishes for every nonempty
`A ∈ ℱ`. -/
theorem IsSimplyRooted.sum_alternating_subcubesOfAt_eq_zero {ℱ : Finset (Finset α)}
    (hℱ : IsSimplyRooted ℱ) (hempty : (∅ : Finset α) ∈ ℱ) {A : Finset α}
    (hAne : A.Nonempty) :
    ∑ k ∈ range (A.card + 1), (-1 : ℤ) ^ k * ((subcubesOfAt ℱ A k).card : ℤ) = 0 := by
  have hApos : 1 ≤ A.card := card_pos.mpr hAne
  by_cases hphi : complUnionRoot ℱ A = ∅
  · have hterm : ∀ k ∈ range (A.card + 1),
        (-1 : ℤ) ^ k * ((subcubesOfAt ℱ A k).card : ℤ) =
          (-1 : ℤ) ^ k * ((A.card.choose (A.card - k) : ℤ)) := by
      intro k hk
      rw [mem_range] at hk
      rw [card_subcubesOfAt_eq_card_filter,
        upperSubcubeFamily_eq_powerset_of_complUnionRoot_eq_empty hempty hphi,
        card_powerset_filter_sdiff_card Subset.rfl (Nat.lt_succ_iff.mp hk)]
    rw [sum_congr rfl hterm]
    exact alternating_sum_choose_rev_eq_zero hApos le_rfl
  · have hphi_ne : (complUnionRoot ℱ A).Nonempty := nonempty_iff_ne_empty.mpr hphi
    have hphi_pos : 1 ≤ (complUnionRoot ℱ A).card := card_pos.mpr hphi_ne
    have hphi_sub : complUnionRoot ℱ A ⊆ A := complUnionRoot_subset ℱ A
    have hphi_le : (complUnionRoot ℱ A).card ≤ A.card := card_le_card hphi_sub
    have hterm : ∀ k ∈ range (A.card + 1),
        (-1 : ℤ) ^ k * ((subcubesOfAt ℱ A k).card : ℤ) =
          (-1 : ℤ) ^ k * ((A.card.choose (A.card - k) : ℤ)) -
            (-1 : ℤ) ^ k * (((complUnionRoot ℱ A).card.choose (A.card - k) : ℤ)) := by
      intro k hk
      rw [mem_range] at hk
      rw [card_subcubesOfAt_eq_card_filter, hℱ.upperSubcubeFamily_eq_powerset_sdiff hphi]
      have hfilt :
          ((A.powerset \ (complUnionRoot ℱ A).powerset).filter (fun B ↦ (A \ B).card = k)) =
            (A.powerset.filter (fun B ↦ (A \ B).card = k)) \
              ((complUnionRoot ℱ A).powerset.filter (fun B ↦ (A \ B).card = k)) := by
        ext B; simp only [mem_filter, mem_sdiff]; tauto
      have hsub_filt :
          ((complUnionRoot ℱ A).powerset.filter (fun B ↦ (A \ B).card = k)) ⊆
            (A.powerset.filter (fun B ↦ (A \ B).card = k)) := by
        intro B hB
        rw [mem_filter, mem_powerset] at hB ⊢
        exact ⟨hB.1.trans hphi_sub, hB.2⟩
      have hle_choose := Nat.choose_le_choose (A.card - k) hphi_le
      rw [hfilt, card_sdiff_of_subset hsub_filt,
        card_powerset_filter_sdiff_card Subset.rfl (Nat.lt_succ_iff.mp hk),
        card_powerset_filter_sdiff_card hphi_sub (Nat.lt_succ_iff.mp hk),
        Nat.cast_sub hle_choose]
      ring
    rw [sum_congr rfl hterm, sum_sub_distrib,
      alternating_sum_choose_rev_eq_zero hApos le_rfl,
      alternating_sum_choose_rev_eq_zero hphi_pos hphi_le, sub_zero]

/-- **Combinatorial Euler–Poincaré formula for simply rooted families containing `∅`**
(bounded form): if `IsSimplyRooted ℱ`, `∅ ∈ ℱ`, and every `A ∈ ℱ` has `|A| ≤ N`, then
`∑_{k = 0}^N (-1)^k |C_k(ℱ)| = 1`. -/
theorem IsSimplyRooted.sum_alternating_subcubesOfDim_eq_one_of_bound {ℱ : Finset (Finset α)}
    (hℱ : IsSimplyRooted ℱ) (hempty : (∅ : Finset α) ∈ ℱ) {N : ℕ}
    (hN : ∀ A ∈ ℱ, A.card ≤ N) :
    ∑ k ∈ range (N + 1), (-1 : ℤ) ^ k * ((subcubesOfDim ℱ k).card : ℤ) = 1 := by
  have hcast :
      ∑ k ∈ range (N + 1), (-1 : ℤ) ^ k * ((subcubesOfDim ℱ k).card : ℤ) =
        ∑ k ∈ range (N + 1), ∑ A ∈ ℱ, (-1 : ℤ) ^ k * ((subcubesOfAt ℱ A k).card : ℤ) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [card_subcubesOfDim_eq_sum_subcubesOfAt, Nat.cast_sum, mul_sum]
  rw [hcast, sum_comm, ← add_sum_erase ℱ _ hempty]
  have h0 :
      ∑ k ∈ range (N + 1), (-1 : ℤ) ^ k * ((subcubesOfAt ℱ ∅ k).card : ℤ) = 1 := by
    rw [← add_sum_erase (range (N + 1)) _ (mem_range.mpr (Nat.succ_pos N))]
    have h00 : (subcubesOfAt ℱ ∅ 0).card = 1 := by
      have heq : subcubesOfAt ℱ ∅ 0 = {(∅, ∅)} := by
        ext p
        rw [mem_subcubesOfAt_iff, mem_singleton]
        constructor
        · rintro ⟨h1, _, _, h2⟩
          exact Prod.ext (subset_empty.mp h1) h2
        · rintro rfl
          refine ⟨Subset.rfl, fun C hC ↦ ?_, by simp, rfl⟩
          rw [mem_boolInterval_iff] at hC
          exact (subset_empty.mp hC.2).symm ▸ hempty
      rw [heq, card_singleton]
    have h0pos : ∀ k ∈ (range (N + 1)).erase 0,
        (-1 : ℤ) ^ k * ((subcubesOfAt ℱ ∅ k).card : ℤ) = 0 := by
      intro k hk
      rw [mem_erase, mem_range] at hk
      have hemp : subcubesOfAt ℱ ∅ k = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        rw [mem_subcubesOfAt_iff] at hp
        have hp1 : p.1 = ∅ := subset_empty.mp hp.1
        rw [hp1, sdiff_self, bot_eq_empty, card_empty] at hp
        exact hk.1 hp.2.2.1.symm
      rw [hemp, card_empty, Nat.cast_zero, mul_zero]
    rw [sum_eq_zero h0pos, add_zero, h00, pow_zero, Nat.cast_one, mul_one]
  have hrest :
      ∑ A ∈ ℱ.erase ∅, ∑ k ∈ range (N + 1),
        (-1 : ℤ) ^ k * ((subcubesOfAt ℱ A k).card : ℤ) = 0 := by
    refine sum_eq_zero fun A hA ↦ ?_
    rw [mem_erase] at hA
    have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr hA.1
    have hAN : A.card ≤ N := hN A hA.2
    have htrunc :
        ∑ k ∈ range (N + 1), (-1 : ℤ) ^ k * ((subcubesOfAt ℱ A k).card : ℤ) =
          ∑ k ∈ range (A.card + 1), (-1 : ℤ) ^ k * ((subcubesOfAt ℱ A k).card : ℤ) := by
      symm
      refine sum_subset (range_mono (Nat.succ_le_succ hAN)) fun k hk hAk ↦ ?_
      rw [mem_range] at hk hAk
      have hemp : subcubesOfAt ℱ A k = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        rw [mem_subcubesOfAt_iff] at hp
        have hle : (A \ p.1).card ≤ A.card := card_le_card sdiff_subset
        omega
      rw [hemp, card_empty, Nat.cast_zero, mul_zero]
    rw [htrunc]
    exact hℱ.sum_alternating_subcubesOfAt_eq_zero hempty hAne
  rw [h0, hrest, add_zero]

/-- **Combinatorial Euler–Poincaré formula for simply rooted families containing `∅`** on a
finite ground type `α`. -/
theorem IsSimplyRooted.sum_alternating_subcubesOfDim_eq_one [Fintype α] {ℱ : Finset (Finset α)}
    (hℱ : IsSimplyRooted ℱ) (hempty : (∅ : Finset α) ∈ ℱ) :
    ∑ k ∈ range (Fintype.card α + 1), (-1 : ℤ) ^ k * ((subcubesOfDim ℱ k).card : ℤ) = 1 :=
  hℱ.sum_alternating_subcubesOfDim_eq_one_of_bound hempty fun A _ ↦ card_le_univ A

/-- **Euler characteristic shift for simply rooted families omitting `∅`**: if `IsSimplyRooted ℱ`
and `∅ ∉ ℱ`, let `c 0 = 1` and for `k ≥ 1` let `c k` count the sets `A ∈ ℱ` of size `k` such
that `[i, A] ⊆ ℱ` for every `i ∈ A`. Then
`∑_{k = 0}^N (-1)^k |C_k(ℱ)| = 1 - ∑_{k = 0}^N (-1)^k c k`. -/
theorem IsSimplyRooted.sum_alternating_subcubesOfDim_of_empty_notMem {ℱ : Finset (Finset α)}
    (hℱ : IsSimplyRooted ℱ) (hempty : (∅ : Finset α) ∉ ℱ) {N : ℕ}
    (hN : ∀ A ∈ ℱ, A.card ≤ N) :
    let c : ℕ → ℕ := fun k ↦
      if k = 0 then 1
      else (ℱ.filter (fun A ↦ A.card = k ∧ ∀ i ∈ A, boolInterval {i} A ⊆ ℱ)).card
    ∑ k ∈ range (N + 1), (-1 : ℤ) ^ k * ((subcubesOfDim ℱ k).card : ℤ) =
      1 - ∑ k ∈ range (N + 1), (-1 : ℤ) ^ k * (c k : ℤ) := by
  intro c
  let ℱ₀ := insert (∅ : Finset α) ℱ
  have hℱ₀_sr : IsSimplyRooted ℱ₀ := hℱ.insert_empty
  have hℱ₀_mem : (∅ : Finset α) ∈ ℱ₀ := mem_insert_self ∅ ℱ
  have hℱ₀_bound : ∀ A ∈ ℱ₀, A.card ≤ N := by
    intro A hA
    rcases mem_insert.mp hA with rfl | hA'
    · exact Nat.zero_le N
    · exact hN A hA'
  have hsum1 := hℱ₀_sr.sum_alternating_subcubesOfDim_eq_one_of_bound hℱ₀_mem hℱ₀_bound
  have hdiff : ∀ k : ℕ, (subcubesOfDim ℱ₀ k).card = (subcubesOfDim ℱ k).card + c k := by
    intro k
    have hsub : subcubesOfDim ℱ k ⊆ subcubesOfDim ℱ₀ k := by
      intro p hp
      rw [mem_subcubesOfDim_iff] at hp ⊢
      exact ⟨hp.1, hp.2.1.trans (subset_insert ∅ ℱ), hp.2.2⟩
    have hsdiff_card :
        (subcubesOfDim ℱ₀ k \ subcubesOfDim ℱ k).card + (subcubesOfDim ℱ k).card =
          (subcubesOfDim ℱ₀ k).card :=
      card_sdiff_add_card_eq_card hsub
    have hmatch : (subcubesOfDim ℱ₀ k \ subcubesOfDim ℱ k).card = c k := by
      cases k with
      | zero =>
        have hsingleton : subcubesOfDim ℱ₀ 0 \ subcubesOfDim ℱ 0 = {(∅, ∅)} := by
          ext p
          simp only [mem_sdiff, mem_subcubesOfDim_iff, mem_singleton]
          constructor
          · rintro ⟨⟨hp12, hinter, hcard0⟩, hnot⟩
            have hnot_sub : ¬ boolInterval p.1 p.2 ⊆ ℱ := fun h ↦ hnot ⟨hp12, h, hcard0⟩
            rw [not_subset] at hnot_sub
            obtain ⟨C, hC_int, hCnℱ⟩ := hnot_sub
            have hC_mem : C ∈ ℱ₀ := hinter hC_int
            have hCe : C = ∅ := (mem_insert.mp hC_mem).resolve_right hCnℱ
            rw [mem_boolInterval_iff] at hC_int
            have hp1 : p.1 = ∅ := subset_empty.mp (hCe ▸ hC_int.1)
            have hp2 : p.2 = ∅ := by
              rw [hp1, sdiff_empty] at hcard0
              exact card_eq_zero.mp hcard0
            exact Prod.ext hp1 hp2
          · rintro rfl
            refine ⟨⟨Subset.rfl, fun C hC ↦ ?_, by simp⟩,
              fun h ↦ hempty (h.2.1 (left_mem_boolInterval Subset.rfl))⟩
            rw [mem_boolInterval_iff] at hC
            exact (subset_empty.mp hC.2).symm ▸ hℱ₀_mem
        rw [hsingleton, card_singleton]
        rfl
      | succ m =>
        have hp1_empty : ∀ p ∈ subcubesOfDim ℱ₀ (m + 1) \ subcubesOfDim ℱ (m + 1), p.1 = ∅ := by
          intro q hq
          rw [mem_sdiff, mem_subcubesOfDim_iff, mem_subcubesOfDim_iff] at hq
          have hnot_sub : ¬ boolInterval q.1 q.2 ⊆ ℱ := fun h ↦ hq.2 ⟨hq.1.1, h, hq.1.2.2⟩
          rw [not_subset] at hnot_sub
          obtain ⟨C, hC_int, hCnℱ⟩ := hnot_sub
          have hCe : C = ∅ := (mem_insert.mp (hq.1.2.1 hC_int)).resolve_right hCnℱ
          exact subset_empty.mp (hCe ▸ (mem_boolInterval_iff.mp hC_int).1)
        have hbij : (subcubesOfDim ℱ₀ (m + 1) \ subcubesOfDim ℱ (m + 1)).card =
            (ℱ.filter (fun A ↦ A.card = m + 1 ∧ ∀ i ∈ A, boolInterval {i} A ⊆ ℱ)).card := by
          refine card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
            (fun A hA ↦ ?_)
          · have hp1 : p.1 = ∅ := hp1_empty p hp
            rw [mem_sdiff, mem_subcubesOfDim_iff, mem_subcubesOfDim_iff] at hp
            rcases hp with ⟨⟨hp12, hinter, hcard⟩, _⟩
            have hp2_ne : p.2 ≠ ∅ := by
              intro heq
              rw [heq, hp1, sdiff_empty, card_empty] at hcard
              omega
            have hp2_mem : p.2 ∈ ℱ :=
              (mem_insert.mp (hinter (right_mem_boolInterval hp12))).resolve_left hp2_ne
            rw [hp1, sdiff_empty] at hcard
            refine mem_filter.mpr ⟨hp2_mem, hcard, fun i _ D hD ↦ ?_⟩
            rw [mem_boolInterval_iff, singleton_subset_iff] at hD
            have hD_int : D ∈ boolInterval ∅ p.2 := mem_boolInterval_iff.mpr ⟨empty_subset _, hD.2⟩
            have hD0 : D ∈ ℱ₀ := hinter (hp1 ▸ hD_int)
            have hDne : D ≠ ∅ := ne_empty_of_mem hD.1
            exact (mem_insert.mp hD0).resolve_left hDne
          · exact Prod.ext ((hp1_empty p₁ hp₁).trans (hp1_empty p₂ hp₂).symm) heq
          · rw [mem_filter] at hA
            refine ⟨(∅, A), mem_sdiff.mpr ⟨mem_subcubesOfDim_iff.mpr ⟨empty_subset _, fun C hC ↦ ?_,
              by simpa using hA.2.1⟩,
              fun h ↦ hempty ((mem_subcubesOfDim_iff.mp h).2.1
                (left_mem_boolInterval (empty_subset _)))⟩, rfl⟩
            rw [mem_boolInterval_iff] at hC
            rcases C.eq_empty_or_nonempty with rfl | ⟨i, hiC⟩
            · exact hℱ₀_mem
            · exact mem_insert_of_mem (hA.2.2 i (hC.2 hiC)
                (mem_boolInterval_iff.mpr ⟨singleton_subset_iff.mpr hiC, hC.2⟩))
        rw [hbij]
        simp [c]
    omega
  have hsum_eq :
      ∑ k ∈ range (N + 1), (-1 : ℤ) ^ k * ((subcubesOfDim ℱ₀ k).card : ℤ) =
        (∑ k ∈ range (N + 1), (-1 : ℤ) ^ k * ((subcubesOfDim ℱ k).card : ℤ)) +
          ∑ k ∈ range (N + 1), (-1 : ℤ) ^ k * (c k : ℤ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hdiff k, Nat.cast_add, mul_add]
  omega

end CombinatorialEulerPoincare

end PaperLib.Finset
