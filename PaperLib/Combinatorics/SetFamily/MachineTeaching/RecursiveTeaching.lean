module

public import PaperLib.Combinatorics.SetFamily.MachineTeaching.Samples
public import Mathlib.Order.Lattice.Nat

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Teaching Sets, Recursive Teaching Dimension, and Algebraic Sauer Bounds

Combinatorial and algebraic theory of teaching sets and the recursive teaching dimension
(`PaperLib.Finset.recursiveTeachingDim`) for finite binary concept classes `C : Finset (Finset α)`
over a finite domain `X : Finset α` (`C ⊆ X.powerset`):

1. **Teaching sets and teaching dimension** (`PaperLib.Finset.IsTeachingSet`,
   `PaperLib.Finset.teachingDim`, `PaperLib.Finset.minTeachingDim`): teaching sets uniquely
   identifying `c` within `C`, full-sample teaching sets, class/domain/superset monotonicity,
   attainment of `teachingDim`, and boundary evaluations on empty and singleton classes.
2. **Recursive teaching plans and subset-minimax characterization**
   (`PaperLib.Finset.IsRecursiveTeachingPlan`, `PaperLib.Finset.recursiveTeachingDim`,
   `PaperLib.Finset.recursiveTeachingDim_le_iff_forall_subset`,
   `PaperLib.Finset.recursiveTeachingDim_eq_sup_inf'`): sequential peeling plans of bounded sample
   size and equivalence with the Doliwa–Fan–Simon–Zilles subset-minimax formula
   `max_{∅ ≠ D ⊆ C} min_{c ∈ D} TD(c, D)`.
3. **Samei–Semukhin–Yang–Zilles Sauer bound for `RTD`**
   (`PaperLib.Finset.card_le_sum_of_recursiveTeachingDim_le`,
   `PaperLib.Finset.card_le_sum_recursiveTeachingDim`): multilinear indicator linear-independence
   proof in `Finset α → ℚ` bounding `#C` by
   `∑ i ∈ Iic (recursiveTeachingDim X C), (#X).choose i`.
4. **Monotonicity, free-combination additivity, powerset evaluation, and separation**
   (`PaperLib.Finset.IsClassExtension.recursiveTeachingDim_le`,
   `PaperLib.Finset.IsDomainExtension.recursiveTeachingDim_le`,
   `PaperLib.Finset.recursiveTeachingDim_powerset`,
   `PaperLib.Finset.recursiveTeachingDim_freeCombine`): monotonicity under class and domain
   extensions, exact evaluation `recursiveTeachingDim X X.powerset = #X`, additivity under
   `PaperLib.Finset.freeCombine` on disjoint domains, and a separation example
   (`recursiveTeachingDim = 1 < vcDim = 2` achieving equality in Sauer's bound).

## Main definitions

- `PaperLib.Finset.IsTeachingSet`, `PaperLib.Finset.teachingDim`,
  `PaperLib.Finset.minTeachingDim`.
- `PaperLib.Finset.IsRecursiveTeachingPlan`, `PaperLib.Finset.recursiveTeachingDim`.

## Main results

- `PaperLib.Finset.isTeachingSet_fullSample`, `PaperLib.Finset.IsTeachingSet.mono_class`,
  `PaperLib.Finset.exists_isTeachingSet_card_eq_teachingDim`, `PaperLib.Finset.teachingDim_le_iff`,
  `PaperLib.Finset.teachingDim_le_card_domain`, `PaperLib.Finset.teachingDim_singleton`,
  `PaperLib.Finset.teachingDim_mono_class`.
- `PaperLib.Finset.recursiveTeachingDim_empty`, `PaperLib.Finset.recursiveTeachingDim_singleton`,
  `PaperLib.Finset.recursiveTeachingDim_le_card_domain`,
  `PaperLib.Finset.recursiveTeachingDim_le_iff_exists_plan`,
  `PaperLib.Finset.recursiveTeachingDim_le_iff_forall_subset`,
  `PaperLib.Finset.recursiveTeachingDim_eq_sup_inf'`,
  `PaperLib.Finset.recursiveTeachingDim_eq_sup_minTeachingDim`,
  `PaperLib.Finset.exists_subset_forall_le_teachingDim`.
- `PaperLib.Finset.card_le_sum_of_recursiveTeachingDim_le`,
  `PaperLib.Finset.card_le_sum_recursiveTeachingDim`.
- `PaperLib.Finset.recursiveTeachingDim_mono_class`,
  `PaperLib.Finset.IsClassExtension.recursiveTeachingDim_le`,
  `PaperLib.Finset.IsDomainExtension.recursiveTeachingDim_le`,
  `PaperLib.Finset.recursiveTeachingDim_powerset`,
  `PaperLib.Finset.recursiveTeachingDim_freeCombine`.
- `PaperLib.Finset.recursiveTeachingDim_strongShatterSepFamily`,
  `PaperLib.Finset.exists_recursiveTeachingDim_lt_vcDim_int`.

## References

- Thorsten Doliwa, Gaojian Fan, Hans Ulrich Simon, and Sandra Zilles,
  *Recursive teaching dimension, VC-dimension and sample compression*,
  Journal of Machine Learning Research, 2014, doi:10.5555/2627435.2697064.
- Rahim Samei, Pavel Semukhin, Boting Yang, and Sandra Zilles,
  *Algebraic methods proving Sauer's bound for teaching complexity*,
  Theoretical Computer Science, 2014.
- Norbert Sauer, *On the density of families of sets*,
  Journal of Combinatorial Theory, Series A, 1972, doi:10.1016/0097-3165(72)90019-2.
- Saharon Shelah, *A combinatorial problem; stability and order for models and theories in
  infinitary languages*, Pacific Journal of Mathematics, 1972, doi:10.2140/pjm.1972.41.247.
- Béla Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors and Combinatorial
  Probability*, Cambridge University Press, 1986.
- Stasys Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
-/

public section

open Finset

namespace PaperLib.Finset

/-! ### Teaching sets and teaching dimension -/

section TeachingSet
variable {α : Type*} [DecidableEq α] {X X' : Finset α} {C C' : Finset (Finset α)}
  {c c' : Finset α} {S S' : Finset (α × Bool)} {d : ℕ}

/-- A labeled sample `S` over `X` is a teaching set for `c` with respect to `C` if `S` is a labeled
sample over `X`, `c` is consistent with `S`, and no other concept `c' ∈ C` (`c' ≠ c`) is consistent
with `S`. -/
@[expose] def IsTeachingSet (X : Finset α) (C : Finset (Finset α)) (c : Finset α)
    (S : Finset (α × Bool)) : Prop :=
  IsLabeledSample X S ∧ IsConsistent c S ∧ ∀ c' ∈ C, c' ≠ c → ¬ IsConsistent c' S

/-- Definitional unfolding of `PaperLib.Finset.IsTeachingSet`. -/
theorem isTeachingSet_def (X : Finset α) (C : Finset (Finset α)) (c : Finset α)
    (S : Finset (α × Bool)) : IsTeachingSet X C c S =
      (IsLabeledSample X S ∧ IsConsistent c S ∧ ∀ c' ∈ C, c' ≠ c → ¬ IsConsistent c' S) := rfl

/-- Characterization of `PaperLib.Finset.IsTeachingSet X C c S`. -/
@[grind =] theorem isTeachingSet_iff : IsTeachingSet X C c S ↔
    IsLabeledSample X S ∧ IsConsistent c S ∧ ∀ c' ∈ C, c' ≠ c → ¬ IsConsistent c' S := Iff.rfl

/-- Decidability of `PaperLib.Finset.IsTeachingSet X C c`. -/
instance instDecidablePredIsTeachingSet (X : Finset α) (C : Finset (Finset α)) (c : Finset α) :
    DecidablePred (IsTeachingSet X C c) := fun S ↦
  inferInstanceAs
    (Decidable (IsLabeledSample X S ∧ IsConsistent c S ∧ ∀ c' ∈ C, c' ≠ c → ¬ IsConsistent c' S))

/-- A teaching set over `X` is a labeled sample over `X`. -/
theorem IsTeachingSet.isLabeledSample (h : IsTeachingSet X C c S) : IsLabeledSample X S := h.1

/-- A teaching set for `c` is consistent with `c`. -/
theorem IsTeachingSet.isConsistent (h : IsTeachingSet X C c S) : IsConsistent c S := h.2.1

/-- No concept `c' ∈ C` distinct from `c` is consistent with a teaching set for `c` in `C`. -/
theorem IsTeachingSet.not_isConsistent (h : IsTeachingSet X C c S) (hc' : c' ∈ C) (hne : c' ≠ c) :
    ¬ IsConsistent c' S := h.2.2 c' hc' hne

/-- If `S` is a teaching set for `c` in `C`, any `c' ∈ C` consistent with `S` equals `c`. -/
theorem IsTeachingSet.eq_of_isConsistent (h : IsTeachingSet X C c S) (hc' : c' ∈ C)
    (hcons : IsConsistent c' S) : c' = c := by
  by_contra hne; exact h.not_isConsistent hc' hne hcons

/-- Monotonicity of `IsTeachingSet` when shrinking the concept class `C' ⊆ C`. -/
theorem IsTeachingSet.mono_class (hC : C' ⊆ C) (h : IsTeachingSet X C c S) :
    IsTeachingSet X C' c S := ⟨h.1, h.2.1, fun c' hc' hne ↦ h.2.2 c' (hC hc') hne⟩

/-- Monotonicity of `IsTeachingSet` when enlarging the domain `X ⊆ X'`. -/
theorem IsTeachingSet.mono_domain (hX : X ⊆ X') (h : IsTeachingSet X C c S) :
    IsTeachingSet X' C c S := ⟨h.1.mono_domain hX, h.2.1, h.2.2⟩

/-- Enlarging a teaching set `S` to a consistent labeled sample `S' ⊇ S` preserves the teaching-set
property. -/
theorem IsTeachingSet.superset (h : IsTeachingSet X C c S) (hsub : S ⊆ S')
    (hS' : IsLabeledSample X S') (hc : IsConsistent c S') : IsTeachingSet X C c S' :=
  ⟨hS', hc, fun c' hc' hne hcons ↦ h.2.2 c' hc' hne (hcons.subset hsub)⟩

/-- If every concept in `C` equals `c`, the empty sample `∅` is a teaching set for `c` in `C`. -/
theorem isTeachingSet_empty_of_subsingleton (hC : ∀ c' ∈ C, c' = c) : IsTeachingSet X C c ∅ :=
  ⟨isLabeledSample_empty X, isConsistent_empty c, fun c' hc' hne ↦ (hne (hC c' hc')).elim⟩

/-- Whenever `C ⊆ X.powerset` and `c ⊆ X`, `fullSample X c` is a teaching set for `c` in `C`. -/
theorem isTeachingSet_fullSample_of_subset (hC : C ⊆ X.powerset) (hc : c ⊆ X) :
    IsTeachingSet X C c (fullSample X c) :=
  ⟨isLabeledSample_fullSample X c, isConsistent_fullSample X c, fun _ hc' hne hcons ↦
    not_fullSample_subset_of_ne hc (mem_powerset.1 (hC hc')) hne.symm
      ((isConsistent_iff_subset_fullSample (isLabeledSample_fullSample X c).1).1 hcons)⟩

/-- Whenever `C ⊆ X.powerset` and `c ∈ C`, `fullSample X c` is a teaching set for `c` in `C`. -/
theorem isTeachingSet_fullSample (hC : C ⊆ X.powerset) (hc : c ∈ C) :
    IsTeachingSet X C c (fullSample X c) :=
  isTeachingSet_fullSample_of_subset hC (mem_powerset.1 (hC hc))

/-- The teaching dimension `TD(c, C)` of a concept `c` with respect to `C` over domain `X`: the
minimum cardinality `#S` among all teaching sets `S` for `c` with respect to `C` over `X`. -/
@[expose] noncomputable def teachingDim (X : Finset α) (C : Finset (Finset α)) (c : Finset α) : ℕ :=
  sInf (Finset.card '' {S ∈ (labeledSamples X : Set (Finset (α × Bool))) | IsTeachingSet X C c S})

/-- Definitional unfolding of `PaperLib.Finset.teachingDim`. -/
theorem teachingDim_def (X : Finset α) (C : Finset (Finset α)) (c : Finset α) :
    teachingDim X C c = sInf
      (Finset.card '' {S ∈ (labeledSamples X : Set (Finset (α × Bool))) | IsTeachingSet X C c S}) :=
  rfl

/-- Every teaching set `S` for `c` in `C` over `X` satisfies `teachingDim X C c ≤ #S`. -/
theorem teachingDim_le_of_isTeachingSet (hS : IsTeachingSet X C c S) : teachingDim X C c ≤ #S :=
  csInf_le (OrderBot.bddBelow _) ⟨S, ⟨mem_labeledSamples.2 hS.1, hS⟩, rfl⟩

/-- When `C ⊆ X.powerset` and `c ⊆ X`, some teaching set `S` for `c` in `C` attains cardinality
`teachingDim X C c`. -/
theorem exists_isTeachingSet_card_eq_teachingDim_of_subset (hC : C ⊆ X.powerset) (hc : c ⊆ X) :
    ∃ S, IsTeachingSet X C c S ∧ #S = teachingDim X C c := by
  have hfull := isTeachingSet_fullSample_of_subset hC hc
  obtain ⟨S, ⟨_, hS⟩, hcard⟩ := Nat.sInf_mem (s := Finset.card ''
      {S ∈ (labeledSamples X : Set (Finset (α × Bool))) | IsTeachingSet X C c S})
    ⟨#(fullSample X c), fullSample X c, ⟨mem_labeledSamples.2 hfull.1, hfull⟩, rfl⟩
  exact ⟨S, hS, hcard⟩

/-- When `C ⊆ X.powerset` and `c ∈ C`, some teaching set `S` for `c` in `C` attains cardinality
`teachingDim X C c`. -/
theorem exists_isTeachingSet_card_eq_teachingDim (hC : C ⊆ X.powerset) (hc : c ∈ C) :
    ∃ S, IsTeachingSet X C c S ∧ #S = teachingDim X C c :=
  exists_isTeachingSet_card_eq_teachingDim_of_subset hC (mem_powerset.1 (hC hc))

/-- Characterization of `teachingDim X C c ≤ d` when `C ⊆ X.powerset` and `c ∈ C`. -/
theorem teachingDim_le_iff (hC : C ⊆ X.powerset) (hc : c ∈ C) :
    teachingDim X C c ≤ d ↔ ∃ S, IsTeachingSet X C c S ∧ #S ≤ d :=
  ⟨fun hd ↦ let ⟨S, hS, hcard⟩ := exists_isTeachingSet_card_eq_teachingDim hC hc
    ⟨S, hS, hcard.trans_le hd⟩,
   fun ⟨_, hS, hcard⟩ ↦ (teachingDim_le_of_isTeachingSet hS).trans hcard⟩

/-- Characterization of `d ≤ teachingDim X C c` when `C ⊆ X.powerset` and `c ∈ C`. -/
theorem le_teachingDim_iff (hC : C ⊆ X.powerset) (hc : c ∈ C) :
    d ≤ teachingDim X C c ↔ ∀ S, IsTeachingSet X C c S → d ≤ #S :=
  ⟨fun hd _ hS ↦ hd.trans (teachingDim_le_of_isTeachingSet hS),
   fun hall ↦ let ⟨S, hS, hcard⟩ := exists_isTeachingSet_card_eq_teachingDim hC hc
    hcard ▸ hall S hS⟩

/-- For any `C ⊆ X.powerset` and `c ∈ C`, `teachingDim X C c ≤ #X`. -/
theorem teachingDim_le_card_domain (hC : C ⊆ X.powerset) (hc : c ∈ C) :
    teachingDim X C c ≤ #X :=
  (teachingDim_le_of_isTeachingSet (isTeachingSet_fullSample hC hc)).trans_eq (card_fullSample X c)

/-- If every concept in `C` equals `c`, then `teachingDim X C c = 0`. -/
theorem teachingDim_eq_zero_of_subsingleton (hC : ∀ c' ∈ C, c' = c) : teachingDim X C c = 0 :=
  Nat.eq_zero_of_le_zero
    ((teachingDim_le_of_isTeachingSet (isTeachingSet_empty_of_subsingleton hC)).trans_eq card_empty)

/-- The teaching dimension of any concept with respect to the empty class is `0`. -/
@[simp] theorem teachingDim_empty (X c : Finset α) : teachingDim X ∅ c = 0 :=
  teachingDim_eq_zero_of_subsingleton fun _ hc' ↦ (notMem_empty _ hc').elim

/-- The teaching dimension of `c` in the singleton class `{c}` is `0`. -/
@[simp] theorem teachingDim_singleton (X c : Finset α) : teachingDim X {c} c = 0 :=
  teachingDim_eq_zero_of_subsingleton fun _ hc' ↦ mem_singleton.1 hc'

/-- Class monotonicity of `teachingDim`: if `C' ⊆ C ⊆ X.powerset` and `c ∈ C'`, then
`teachingDim X C' c ≤ teachingDim X C c`. -/
theorem teachingDim_mono_class (hsub : C' ⊆ C) (hC : C ⊆ X.powerset) (hc : c ∈ C') :
    teachingDim X C' c ≤ teachingDim X C c := by
  obtain ⟨S, hS, hcard⟩ := exists_isTeachingSet_card_eq_teachingDim hC (hsub hc)
  exact (teachingDim_le_of_isTeachingSet (hS.mono_class hsub)).trans_eq hcard

/-- The minimum teaching dimension `TD_min(C)` over `X`: `min_{c ∈ C} teachingDim X C c` when `C` is
nonempty, and `0` when `C = ∅`. -/
@[expose] noncomputable def minTeachingDim (X : Finset α) (C : Finset (Finset α)) : ℕ :=
  if h : C.Nonempty then C.inf' h (teachingDim X C) else 0

/-- Definitional unfolding of `PaperLib.Finset.minTeachingDim`. -/
theorem minTeachingDim_def (X : Finset α) (C : Finset (Finset α)) :
    minTeachingDim X C = if h : C.Nonempty then C.inf' h (teachingDim X C) else 0 := rfl

/-- The minimum teaching dimension of the empty concept class is `0`. -/
@[simp] theorem minTeachingDim_empty (X : Finset α) : minTeachingDim X ∅ = 0 :=
  dite_eq_right (by simp)

/-- On a nonempty concept class `C`, `minTeachingDim X C = C.inf' h (teachingDim X C)`. -/
theorem minTeachingDim_of_nonempty (h : C.Nonempty) :
    minTeachingDim X C = C.inf' h (teachingDim X C) := dite_eq_left h

/-- The minimum teaching dimension of a singleton concept class `{c}` is `0`. -/
@[simp] theorem minTeachingDim_singleton (X c : Finset α) : minTeachingDim X {c} = 0 := by
  rw [minTeachingDim_of_nonempty (singleton_nonempty c), inf'_singleton, teachingDim_singleton]

end TeachingSet

/-! ### Recursive teaching plans and subset-minimax characterization -/

section RecursivePlan
variable {α : Type*} [DecidableEq α] {X : Finset α} {C : Finset (Finset α)}
  {cs : List (Finset α)} {d d₁ d₂ : ℕ}

/-- A duplicate-free concept list `cs` enumerating `C` is a recursive teaching plan for `C` over `X`
of cost at most `d` if at every step `i < cs.length`, `cs[i]` admits a teaching set `S` of size
`#S ≤ d` with respect to the remaining suffix `(cs.drop i).toFinset`. -/
@[expose] def IsRecursiveTeachingPlan (X : Finset α) (C : Finset (Finset α)) (cs : List (Finset α))
    (d : ℕ) : Prop :=
  cs.Nodup ∧ cs.toFinset = C ∧
    ∀ i (hi : i < cs.length), ∃ S, IsTeachingSet X (cs.drop i).toFinset cs[i] S ∧ #S ≤ d

/-- Definitional unfolding of `PaperLib.Finset.IsRecursiveTeachingPlan`. -/
theorem isRecursiveTeachingPlan_def (X : Finset α) (C : Finset (Finset α)) (cs : List (Finset α))
    (d : ℕ) : IsRecursiveTeachingPlan X C cs d = (cs.Nodup ∧ cs.toFinset = C ∧
      ∀ i (hi : i < cs.length), ∃ S, IsTeachingSet X (cs.drop i).toFinset cs[i] S ∧ #S ≤ d) := rfl

/-- Characterization of `PaperLib.Finset.IsRecursiveTeachingPlan X C cs d`. -/
@[grind =] theorem isRecursiveTeachingPlan_iff : IsRecursiveTeachingPlan X C cs d ↔
    cs.Nodup ∧ cs.toFinset = C ∧
      ∀ i (hi : i < cs.length), ∃ S, IsTeachingSet X (cs.drop i).toFinset cs[i] S ∧ #S ≤ d :=
  Iff.rfl

/-- Monotonicity of `IsRecursiveTeachingPlan` in the cost bound `d`. -/
theorem IsRecursiveTeachingPlan.mono_cost (hd : d₁ ≤ d₂) (h : IsRecursiveTeachingPlan X C cs d₁) :
    IsRecursiveTeachingPlan X C cs d₂ :=
  ⟨h.1, h.2.1, fun i hi ↦ let ⟨S, hS, hcard⟩ := h.2.2 i hi; ⟨S, hS, hcard.trans hd⟩⟩

/-- The empty list `[]` is a recursive teaching plan for `∅` of any cost `d`. -/
theorem isRecursiveTeachingPlan_empty (X : Finset α) (d : ℕ) :
    IsRecursiveTeachingPlan X ∅ [] d :=
  ⟨List.nodup_nil, List.toFinset_nil, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩

/-- The singleton list `[c]` is a recursive teaching plan for `{c}` of any cost `d`. -/
theorem isRecursiveTeachingPlan_singleton (X c : Finset α) (d : ℕ) :
    IsRecursiveTeachingPlan X {c} [c] d := by
  refine ⟨List.nodup_singleton c, by simp, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  exact ⟨∅, isTeachingSet_empty_of_subsingleton fun _ hc' ↦ by simpa using hc', by simp⟩

/-- Any `C ⊆ X.powerset` admits a recursive teaching plan `C.toList` of cost at most `#X`. -/
theorem isRecursiveTeachingPlan_toList_card_domain (hC : C ⊆ X.powerset) :
    IsRecursiveTeachingPlan X C C.toList #X := by
  refine ⟨C.nodup_toList, by ext x; simp, fun i hi ↦ ?_⟩
  have hmem_drop : C.toList[i] ∈ (C.toList.drop i).toFinset := by
    rw [List.mem_toFinset]
    have h0 : 0 < (C.toList.drop i).length := by rw [List.length_drop]; omega
    simpa [List.getElem_drop] using List.getElem_mem h0
  have hsub_drop : (C.toList.drop i).toFinset ⊆ X.powerset := fun a ha ↦
    hC (C.mem_toList.1 (List.mem_of_mem_drop (List.mem_toFinset.1 ha)))
  exact ⟨fullSample X C.toList[i], isTeachingSet_fullSample hsub_drop hmem_drop,
    (card_fullSample X _).le⟩

/-- The recursive teaching dimension `RTD(C)` of `C` over domain `X`: the minimum `d : ℕ` for which
`C` admits a recursive teaching plan of cost at most `d`. -/
@[expose] noncomputable def recursiveTeachingDim (X : Finset α) (C : Finset (Finset α)) : ℕ :=
  sInf {d : ℕ | ∃ cs : List (Finset α), IsRecursiveTeachingPlan X C cs d}

/-- Definitional unfolding of `PaperLib.Finset.recursiveTeachingDim`. -/
theorem recursiveTeachingDim_def (X : Finset α) (C : Finset (Finset α)) :
    recursiveTeachingDim X C =
      sInf {d : ℕ | ∃ cs : List (Finset α), IsRecursiveTeachingPlan X C cs d} := rfl

/-- Any recursive teaching plan of cost at most `d` bounds `recursiveTeachingDim X C ≤ d`. -/
theorem recursiveTeachingDim_le_of_plan (h : IsRecursiveTeachingPlan X C cs d) :
    recursiveTeachingDim X C ≤ d := csInf_le (OrderBot.bddBelow _) ⟨cs, h⟩

/-- Every `C ⊆ X.powerset` admits an optimal recursive teaching plan of cost
`recursiveTeachingDim X C`. -/
theorem exists_isRecursiveTeachingPlan_recursiveTeachingDim (hC : C ⊆ X.powerset) :
    ∃ cs : List (Finset α), IsRecursiveTeachingPlan X C cs (recursiveTeachingDim X C) :=
  Nat.sInf_mem (s := {d : ℕ | ∃ cs : List (Finset α), IsRecursiveTeachingPlan X C cs d})
    ⟨#X, C.toList, isRecursiveTeachingPlan_toList_card_domain hC⟩

/-- Characterization of `recursiveTeachingDim X C ≤ d` via existence of a recursive teaching plan
when `C ⊆ X.powerset`. -/
theorem recursiveTeachingDim_le_iff_exists_plan (hC : C ⊆ X.powerset) :
    recursiveTeachingDim X C ≤ d ↔ ∃ cs : List (Finset α), IsRecursiveTeachingPlan X C cs d :=
  ⟨fun hd ↦ let ⟨cs, hcs⟩ := exists_isRecursiveTeachingPlan_recursiveTeachingDim hC
    ⟨cs, hcs.mono_cost hd⟩,
   fun ⟨_, hcs⟩ ↦ recursiveTeachingDim_le_of_plan hcs⟩

/-- For every `C ⊆ X.powerset`, `recursiveTeachingDim X C ≤ #X`. -/
theorem recursiveTeachingDim_le_card_domain (hC : C ⊆ X.powerset) :
    recursiveTeachingDim X C ≤ #X :=
  recursiveTeachingDim_le_of_plan (isRecursiveTeachingPlan_toList_card_domain hC)

/-- The recursive teaching dimension of the empty concept class is `0`. -/
@[simp] theorem recursiveTeachingDim_empty (X : Finset α) : recursiveTeachingDim X ∅ = 0 :=
  Nat.eq_zero_of_le_zero (recursiveTeachingDim_le_of_plan (isRecursiveTeachingPlan_empty X 0))

/-- The recursive teaching dimension of a singleton concept class `{c}` is `0`. -/
@[simp] theorem recursiveTeachingDim_singleton (X c : Finset α) :
    recursiveTeachingDim X {c} = 0 :=
  Nat.eq_zero_of_le_zero
    (recursiveTeachingDim_le_of_plan (isRecursiveTeachingPlan_singleton X c 0))

/-- When `#C ≤ 1`, `recursiveTeachingDim X C = 0`. -/
theorem recursiveTeachingDim_eq_zero_of_card_le_one (h : #C ≤ 1) :
    recursiveTeachingDim X C = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · rw [card_eq_zero.1 h0, recursiveTeachingDim_empty]
  · obtain ⟨c, rfl⟩ := card_eq_one.1 h1; exact recursiveTeachingDim_singleton X c

private theorem exists_teachingSet_of_suffix_plan :
    ∀ (cs : List (Finset α)),
      (∀ i (hi : i < cs.length), ∃ S, IsTeachingSet X (cs.drop i).toFinset cs[i] S ∧ #S ≤ d) →
      ∀ {D : Finset (Finset α)}, D ⊆ cs.toFinset → D.Nonempty →
        ∃ c ∈ D, ∃ S, IsTeachingSet X D c S ∧ #S ≤ d
  | [], _, _, hDsub, ⟨c, hc⟩ => by
      simp only [List.toFinset_nil, subset_empty] at hDsub
      exact (notMem_empty c (hDsub ▸ hc)).elim
  | a :: l, hplan, D, hDsub, hDne => by
      by_cases ha : a ∈ D
      · obtain ⟨S, hS, hcard⟩ := hplan 0 (by simp)
        exact ⟨a, ha, S, hS.mono_class (by simpa using hDsub), hcard⟩
      · have hDsub' : D ⊆ l.toFinset := fun x hx ↦ by
          have hmem := hDsub hx; simp only [List.toFinset_cons, mem_insert] at hmem
          exact hmem.resolve_left fun hxa ↦ ha (hxa ▸ hx)
        exact exists_teachingSet_of_suffix_plan l
          (fun i hi ↦ by simpa using hplan (i + 1) (Nat.succ_lt_succ hi)) hDsub' hDne

private theorem exists_plan_of_forall_subset (hC : C ⊆ X.powerset)
    (hall : ∀ D ⊆ C, D.Nonempty → ∃ c ∈ D, teachingDim X D c ≤ d) :
    ∀ n {E : Finset (Finset α)}, E ⊆ C → #E = n →
      ∃ cs : List (Finset α), IsRecursiveTeachingPlan X E cs d
  | 0, E, _, hcard => ⟨[], card_eq_zero.1 hcard ▸ isRecursiveTeachingPlan_empty X d⟩
  | n + 1, E, hEC, hcard => by
      obtain ⟨c, hcE, htd⟩ := hall E hEC (card_pos.1 (by omega))
      obtain ⟨S, hS, hScard⟩ := (teachingDim_le_iff (hEC.trans hC) hcE).1 htd
      have hcard' : #(E.erase c) = n := by have := card_erase_of_mem hcE; omega
      obtain ⟨cs', hnd', hset', hstep'⟩ :=
        exists_plan_of_forall_subset hC hall n ((erase_subset c E).trans hEC) hcard'
      refine ⟨c :: cs', List.nodup_cons.2 ⟨fun hmem ↦ ?_, hnd'⟩, ?_, fun i hi ↦ ?_⟩
      · exact notMem_erase c E (hset' ▸ List.mem_toFinset.2 hmem)
      · rw [List.toFinset_cons, hset', insert_erase hcE]
      · cases i with
        | zero =>
            exact ⟨S, by simpa only [List.drop_zero, List.toFinset_cons, hset', insert_erase hcE,
              List.getElem_cons_zero] using hS, hScard⟩
        | succ j => simpa using hstep' j (Nat.lt_of_succ_lt_succ hi)

/-- **Subset-minimax upper-bound characterization** (Doliwa–Fan–Simon–Zilles): for `C ⊆ X.powerset`,
`recursiveTeachingDim X C ≤ d` if and only if every nonempty subclass `D ⊆ C` contains a concept
`c ∈ D` with `teachingDim X D c ≤ d`. -/
theorem recursiveTeachingDim_le_iff_forall_subset (hC : C ⊆ X.powerset) :
    recursiveTeachingDim X C ≤ d ↔
      ∀ D ⊆ C, D.Nonempty → ∃ c ∈ D, teachingDim X D c ≤ d := by
  rw [recursiveTeachingDim_le_iff_exists_plan hC]
  refine ⟨fun ⟨cs, _, hset, hstep⟩ D hDC hDne ↦ ?_,
    fun hall ↦ exists_plan_of_forall_subset hC hall #C Subset.rfl rfl⟩
  obtain ⟨c, hcD, S, hS, hcard⟩ := exists_teachingSet_of_suffix_plan cs hstep (hset.symm ▸ hDC) hDne
  exact ⟨c, hcD, (teachingDim_le_of_isTeachingSet hS).trans hcard⟩

/-- **Subset-minimax characterization of `recursiveTeachingDim`** (Doliwa–Fan–Simon–Zilles): for
`C ⊆ X.powerset`, `recursiveTeachingDim X C` equals the maximum over nonempty subclasses `D ⊆ C`
of `min_{c ∈ D} teachingDim X D c`. -/
theorem recursiveTeachingDim_eq_sup_inf' (hC : C ⊆ X.powerset) :
    recursiveTeachingDim X C =
      C.powerset.sup fun D ↦ if h : D.Nonempty then D.inf' h (teachingDim X D) else 0 := by
  let M := C.powerset.sup fun D ↦ if h : D.Nonempty then D.inf' h (teachingDim X D) else 0
  have hiff : ∀ k : ℕ, M ≤ k ↔ ∀ D ⊆ C, D.Nonempty → ∃ c ∈ D, teachingDim X D c ≤ k := by
    intro k; rw [Finset.sup_le_iff]
    refine ⟨fun hM D hDC hDne ↦ ?_, fun hall D hDC ↦ ?_⟩
    · have hle := hM D (mem_powerset.2 hDC); rw [dite_eq_left hDne] at hle
      obtain ⟨c, hcD, hmin⟩ := exists_mem_eq_inf' hDne (teachingDim X D)
      exact ⟨c, hcD, hmin ▸ hle⟩
    · by_cases hDne : D.Nonempty
      · rw [dite_eq_left hDne]
        obtain ⟨c, hcD, hck⟩ := hall D (mem_powerset.1 hDC) hDne
        exact (inf'_le (teachingDim X D) hcD).trans hck
      · rw [dite_eq_right hDne]; exact Nat.zero_le k
  exact le_antisymm
    ((recursiveTeachingDim_le_iff_forall_subset hC).2 ((hiff M).1 le_rfl))
    ((hiff (recursiveTeachingDim X C)).2 ((recursiveTeachingDim_le_iff_forall_subset hC).1 le_rfl))

/-- **Subset-minimax characterization via `minTeachingDim`**: for `C ⊆ X.powerset`,
`recursiveTeachingDim X C = C.powerset.sup (minTeachingDim X)`. -/
theorem recursiveTeachingDim_eq_sup_minTeachingDim (hC : C ⊆ X.powerset) :
    recursiveTeachingDim X C = C.powerset.sup (minTeachingDim X) :=
  recursiveTeachingDim_eq_sup_inf' hC

/-- On a nonempty concept class `C ⊆ X.powerset`, some nonempty subclass `D ⊆ C` attains
`recursiveTeachingDim X C ≤ teachingDim X D c` for every `c ∈ D`. -/
theorem exists_subset_forall_le_teachingDim (hC : C ⊆ X.powerset) (hne : C.Nonempty) :
    ∃ D ⊆ C, D.Nonempty ∧ ∀ c ∈ D, recursiveTeachingDim X C ≤ teachingDim X D c := by
  by_cases h0 : recursiveTeachingDim X C = 0
  · exact ⟨C, Subset.rfl, hne, fun _ _ ↦ h0 ▸ Nat.zero_le _⟩
  · obtain ⟨D, hDC, hsup⟩ := exists_mem_eq_sup C.powerset ⟨∅, empty_mem_powerset C⟩
      fun D ↦ if h : D.Nonempty then D.inf' h (teachingDim X D) else 0
    rw [← recursiveTeachingDim_eq_sup_inf' hC] at hsup
    have hDne : D.Nonempty := by by_contra hnot; rw [dite_eq_right hnot] at hsup; exact h0 hsup
    rw [dite_eq_left hDne] at hsup
    exact ⟨D, mem_powerset.1 hDC, hDne, fun c hc ↦ hsup ▸ inf'_le (teachingDim X D) hc⟩

end RecursivePlan

/-! ### Samei–Semukhin–Yang–Zilles algebraic Sauer bound for RTD -/

section Sauer
variable {α : Type*} [DecidableEq α] {X : Finset α} {C : Finset (Finset α)} {d : ℕ}

private def subsetMonomial (U : Finset α) : Finset α → ℚ := fun c ↦ if U ⊆ c then 1 else 0

private def sampleIndicator (S : Finset (α × Bool)) : Finset α → ℚ :=
  fun c ↦ ∏ p ∈ S, if p.2 then (if p.1 ∈ c then 1 else 0) else (if p.1 ∉ c then 1 else 0)

private def mulCoord (x : α) : (Finset α → ℚ) →ₗ[ℚ] (Finset α → ℚ) where
  toFun f c := (if x ∈ c then 1 else 0) * f c
  map_add' f g := by ext c; exact mul_add _ (f c) (g c)
  map_smul' r f := by ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem mulCoord_subsetMonomial (x : α) (U : Finset α) :
    mulCoord x (subsetMonomial U) = subsetMonomial (insert x U) := by
  ext c
  change (if x ∈ c then (1 : ℚ) else 0) * (if U ⊆ c then 1 else 0) =
    if insert x U ⊆ c then 1 else 0
  simp only [insert_subset_iff]
  by_cases hx : x ∈ c <;> by_cases hU : U ⊆ c <;> simp [hx, hU]

private theorem sampleIndicator_apply (S : Finset (α × Bool)) (c : Finset α) :
    sampleIndicator S c = if IsConsistent c S then 1 else 0 := by
  by_cases hc : IsConsistent c S
  · rw [ite_eq_left hc]; refine prod_eq_one fun p hp ↦ ?_
    have hp' := isConsistent_iff.1 hc p hp
    cases hp2 : p.2
    · rw [hp2, decide_eq_false_iff_not] at hp'; simp [hp']
    · rw [hp2, decide_eq_true_iff] at hp'; simp [hp']
  · rw [ite_eq_right hc]; rw [isConsistent_iff] at hc; push Not at hc
    obtain ⟨p, hp, hne⟩ := hc; refine prod_eq_zero hp ?_
    cases hp2 : p.2
    · rw [hp2] at hne
      have hmem : p.1 ∈ c := by by_contra h; exact hne (decide_eq_false h)
      simp [hmem]
    · rw [hp2] at hne
      have hnmem : p.1 ∉ c := fun h ↦ hne (decide_eq_true h)
      simp [hnmem]

private theorem sampleIndicator_insert {p : α × Bool} {S : Finset (α × Bool)} (hp : p ∉ S) :
    sampleIndicator (insert p S) =
      if p.2 then mulCoord p.1 (sampleIndicator S)
      else sampleIndicator S - mulCoord p.1 (sampleIndicator S) := by
  ext c
  have hprod : sampleIndicator (insert p S) c =
      (if p.2 then (if p.1 ∈ c then 1 else 0) else (if p.1 ∉ c then 1 else 0)) *
        sampleIndicator S c := prod_insert hp
  cases hp2 : p.2
  · rw [ite_eq_right (by simp), Pi.sub_apply]
    change sampleIndicator (insert p S) c =
      sampleIndicator S c - (if p.1 ∈ c then 1 else 0) * sampleIndicator S c
    rw [hprod, hp2]; by_cases hx : p.1 ∈ c <;> simp [hx]
  · rw [ite_eq_left (by simp)]
    change sampleIndicator (insert p S) c = (if p.1 ∈ c then 1 else 0) * sampleIndicator S c
    rw [hprod, hp2]; simp

private theorem sampleIndicator_mem_span_subsets (S : Finset (α × Bool)) :
    sampleIndicator S ∈
      Submodule.span ℚ (subsetMonomial '' {U : Finset α | U ⊆ S.image Prod.fst}) := by
  induction S using Finset.induction_on with
  | empty =>
      have h0 : sampleIndicator (∅ : Finset (α × Bool)) = subsetMonomial ∅ := by
        ext c; simp [sampleIndicator, subsetMonomial]
      rw [h0]; exact Submodule.subset_span ⟨∅, empty_subset _, rfl⟩
  | @insert p S hp ih =>
      let M₁ := Submodule.span ℚ (subsetMonomial '' {U : Finset α | U ⊆ S.image Prod.fst})
      let M₂ := Submodule.span ℚ
        (subsetMonomial '' {U : Finset α | U ⊆ (insert p S).image Prod.fst})
      have hsub : S.image Prod.fst ⊆ (insert p S).image Prod.fst :=
        image_subset_image (subset_insert p S)
      have hM₁₂ : M₁ ≤ M₂ := Submodule.span_mono (Set.image_mono fun _ hU ↦ hU.trans hsub)
      have hmap : M₁.map (mulCoord p.1) ≤ M₂ := by
        rw [Submodule.map_span_le]; rintro _ ⟨U, hU, rfl⟩; rw [mulCoord_subsetMonomial]
        refine Submodule.subset_span ⟨insert p.1 U, insert_subset_iff.2 ⟨?_, hU.trans hsub⟩, rfl⟩
        exact mem_image_of_mem Prod.fst (mem_insert_self p S)
      have hm_mem : mulCoord p.1 (sampleIndicator S) ∈ M₂ := hmap (Submodule.mem_map_of_mem ih)
      rw [sampleIndicator_insert hp]; split_ifs
      · exact hm_mem
      · exact M₂.sub_mem (hM₁₂ ih) hm_mem

private theorem sampleIndicator_mem_span_powersetCardLe {S : Finset (α × Bool)}
    (hS : IsLabeledSample X S) (hd : #S ≤ d) :
    sampleIndicator S ∈
      Submodule.span ℚ (subsetMonomial '' (powersetCardLe d X : Set (Finset α))) := by
  refine Submodule.span_mono (Set.image_mono fun U hU ↦ ?_) (sampleIndicator_mem_span_subsets S)
  rw [mem_coe, mem_powersetCardLe]
  refine ⟨fun x hx ↦ ?_, (card_le_card hU).trans (card_image_le.trans hd)⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.1 (hU hx); exact hS.1 p hp

/-- **Samei–Semukhin–Yang–Zilles Sauer bound for `recursiveTeachingDim` (parameterized form)**:
if `C ⊆ X.powerset` and `recursiveTeachingDim X C ≤ d`, then
`#C ≤ ∑ i ∈ Iic d, (#X).choose i`. -/
theorem card_le_sum_of_recursiveTeachingDim_le (hC : C ⊆ X.powerset)
    (hd : recursiveTeachingDim X C ≤ d) : #C ≤ ∑ i ∈ Iic d, (#X).choose i := by
  classical
  obtain ⟨cs, hnd, hset, hstep⟩ := (recursiveTeachingDim_le_iff_exists_plan hC).1 hd
  let B : Finset (Finset α → ℚ) := (powersetCardLe d X).image subsetMonomial
  let W : Submodule ℚ (Finset α → ℚ) := Submodule.span ℚ (B : Set (Finset α → ℚ))
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ B.finite_toSet
  have hW_eq : W = Submodule.span ℚ (subsetMonomial '' (powersetCardLe d X : Set (Finset α))) := by
    simp [W, B, coe_image]
  let S : Fin cs.length → Finset (α × Bool) := fun i ↦ (hstep i.1 i.2).choose
  have hS_spec : ∀ i : Fin cs.length,
      IsTeachingSet X (cs.drop i.1).toFinset cs[i.1] (S i) ∧ #(S i) ≤ d :=
    fun i ↦ (hstep i.1 i.2).choose_spec
  let v : Fin cs.length → W := fun i ↦ ⟨sampleIndicator (S i),
    hW_eq ▸ sampleIndicator_mem_span_powersetCardLe (hS_spec i).1.1 (hS_spec i).2⟩
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]; intro g hsum; by_contra hnotall; push Not at hnotall
    obtain ⟨i₀, hi₀⟩ := hnotall
    let nz := univ.filter fun i : Fin cs.length ↦ g i ≠ 0
    have hnz : nz.Nonempty := ⟨i₀, mem_filter.2 ⟨mem_univ i₀, hi₀⟩⟩
    let k := nz.max' hnz
    have hgk : g k ≠ 0 := (mem_filter.1 (max'_mem nz hnz)).2
    let ev : W →ₗ[ℚ] ℚ := (LinearMap.proj cs[k.1]).comp W.subtype
    have hev : ∑ i : Fin cs.length, g i * (v i).1 cs[k.1] = 0 := by
      simpa [ev, map_sum] using congrArg ev hsum
    have hsingle : ∑ i : Fin cs.length, g i * (v i).1 cs[k.1] = g k * (v k).1 cs[k.1] := by
      refine sum_eq_single k (fun i _ hik ↦ ?_) (fun hk ↦ (hk (mem_univ k)).elim)
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · have hmem_drop : cs[k.1] ∈ (cs.drop i.1).toFinset := by
          rw [List.mem_toFinset]
          have hidx : k.1 - i.1 < (cs.drop i.1).length := by rw [List.length_drop]; omega
          have hget : (cs.drop i.1)[k.1 - i.1] = cs[k.1] := by
            rw [List.getElem_drop]; congr 1; omega
          exact hget ▸ List.getElem_mem hidx
        have hne_c : cs[k.1] ≠ cs[i.1] := fun hEq ↦
          (Fin.ne_of_gt hlt) (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hEq))
        have hv0 : (v i).1 cs[k.1] = 0 := by
          change sampleIndicator (S i) cs[k.1] = 0
          rw [sampleIndicator_apply, ite_eq_right ((hS_spec i).1.not_isConsistent hmem_drop hne_c)]
        rw [hv0, mul_zero]
      · have hgi : g i = 0 := by
          by_contra hgi0
          exact not_lt_of_ge (le_max' nz i (mem_filter.2 ⟨mem_univ i, hgi0⟩)) hgt
        rw [hgi, zero_mul]
    have hvk : (v k).1 cs[k.1] = 1 := by
      change sampleIndicator (S k) cs[k.1] = 1
      rw [sampleIndicator_apply, ite_eq_left (hS_spec k).1.isConsistent]
    rw [hsingle, hvk, mul_one] at hev; exact hgk hev
  have hcardC : #C = cs.length := by rw [← hset, List.toFinset_card_of_nodup hnd]
  calc #C = Fintype.card (Fin cs.length) := by rw [hcardC, Fintype.card_fin]
    _ ≤ Module.finrank ℚ W := hli.fintype_card_le_finrank
    _ ≤ #B := finrank_span_finset_le_card B
    _ ≤ #(powersetCardLe d X) := card_image_le
    _ = ∑ i ∈ Iic d, (#X).choose i := card_powersetCardLe_eq_sum_Iic d X

/-- **Samei–Semukhin–Yang–Zilles Sauer bound for `recursiveTeachingDim`**: for every concept class
`C ⊆ X.powerset` over a finite domain `X`,
`#C ≤ ∑ i ∈ Iic (recursiveTeachingDim X C), (#X).choose i`. -/
theorem card_le_sum_recursiveTeachingDim (hC : C ⊆ X.powerset) :
    #C ≤ ∑ i ∈ Iic (recursiveTeachingDim X C), (#X).choose i :=
  card_le_sum_of_recursiveTeachingDim_le hC le_rfl

end Sauer

/-! ### Monotonicity, powerset evaluation, and free-combination additivity -/

section MonotonicityAndAdditivity
variable {α : Type*} [DecidableEq α] {X X' X₁ X₂ : Finset α} {C C' C₁ C₂ : Finset (Finset α)}

/-- Class monotonicity of `recursiveTeachingDim`: if `C ⊆ C' ⊆ X.powerset`, then
`recursiveTeachingDim X C ≤ recursiveTeachingDim X C'`. -/
theorem recursiveTeachingDim_mono_class (hsub : C ⊆ C') (hC' : C' ⊆ X.powerset) :
    recursiveTeachingDim X C ≤ recursiveTeachingDim X C' :=
  (recursiveTeachingDim_le_iff_forall_subset (hsub.trans hC')).2 fun D hDC hDne ↦
    (recursiveTeachingDim_le_iff_forall_subset hC').1 le_rfl D (hDC.trans hsub) hDne

/-- Under a class extension `IsClassExtension X C C'`, `recursiveTeachingDim X C ≤
recursiveTeachingDim X C'`. -/
theorem IsClassExtension.recursiveTeachingDim_le (h : IsClassExtension X C C') :
    recursiveTeachingDim X C ≤ recursiveTeachingDim X C' :=
  let ⟨hsub, hC'⟩ := isClassExtension_iff.1 h; recursiveTeachingDim_mono_class hsub hC'

/-- Under a domain extension `IsDomainExtension X C X' C'`, `recursiveTeachingDim X' C' ≤
recursiveTeachingDim X C`. -/
theorem IsDomainExtension.recursiveTeachingDim_le (h : IsDomainExtension X C X' C') :
    recursiveTeachingDim X' C' ≤ recursiveTeachingDim X C := by
  obtain ⟨hXX', hC'X', hC_eq, _⟩ := isDomainExtension_iff.1 h
  have hinj := h.injOn_inter
  have hCX : C ⊆ X.powerset := fun c hc ↦ by
    rw [hC_eq, mem_trace] at hc; obtain ⟨_, _, rfl⟩ := hc; exact mem_powerset.2 inter_subset_left
  refine (recursiveTeachingDim_le_iff_forall_subset hC'X').2 fun D' hD'C' hD'ne ↦ ?_
  let D := D'.trace X
  have hDC : D ⊆ C := hC_eq ▸ trace_mono_left hD'C' X
  have hDne : D.Nonempty := let ⟨c₀', hc₀'⟩ := hD'ne; ⟨X ∩ c₀', mem_trace.2 ⟨c₀', hc₀', rfl⟩⟩
  obtain ⟨c, hcD, htd⟩ := (recursiveTeachingDim_le_iff_forall_subset hCX).1 le_rfl D hDC hDne
  obtain ⟨S, hS, hScard⟩ := (teachingDim_le_iff (hDC.trans hCX) hcD).1 htd
  obtain ⟨c', hc'D', rfl⟩ := mem_trace.1 hcD
  have hcons_iff : ∀ d' : Finset α, IsConsistent (X ∩ d') S ↔ IsConsistent d' S := fun d' ↦ by
    simp only [isConsistent_iff]
    exact forall₂_congr fun p hp ↦ by simp only [mem_inter, hS.1.1 p hp, true_and]
  have hS' : IsTeachingSet X' D' c' S :=
    ⟨hS.1.mono_domain hXX', (hcons_iff c').1 hS.2.1, fun d' hd' hne hcons ↦
      hS.not_isConsistent (mem_trace.2 ⟨d', hd', rfl⟩)
        (hinj.ne (hD'C' hd') (hD'C' hc'D') hne) ((hcons_iff d').2 hcons)⟩
  exact ⟨c', hc'D', (teachingDim_le_of_isTeachingSet hS').trans hScard⟩

/-- **Powerset evaluation**: for every finite domain `X`,
`recursiveTeachingDim X X.powerset = #X`. -/
theorem recursiveTeachingDim_powerset (X : Finset α) :
    recursiveTeachingDim X X.powerset = #X := by
  apply le_antisymm (recursiveTeachingDim_le_card_domain Subset.rfl)
  by_contra hlt; push Not at hlt
  have hsum := card_le_sum_recursiveTeachingDim (Subset.rfl : X.powerset ⊆ X.powerset)
  rw [← card_powersetCardLe_eq_sum_Iic] at hsum
  have hssub : powersetCardLe (recursiveTeachingDim X X.powerset) X ⊂ X.powerset :=
    ssubset_iff_subset_not_subset.2 ⟨fun U hU ↦ mem_powerset.2 (mem_powersetCardLe.1 hU).1,
      fun hsub ↦ not_le_of_gt hlt (mem_powersetCardLe.1 (hsub (mem_powerset.2 Subset.rfl))).2⟩
  exact not_lt_of_ge hsum (card_lt_card hssub)

private theorem inter_left_of_disjoint {c₁ c₂ : Finset α} (hdisj : Disjoint X₁ X₂)
    (hc₁ : c₁ ⊆ X₁) (hc₂ : c₂ ⊆ X₂) : (c₁ ∪ c₂) ∩ X₁ = c₁ := by
  rw [union_inter_distrib_right, inter_eq_left.2 hc₁,
    disjoint_iff_inter_eq_empty.1 (hdisj.symm.mono_left hc₂), union_empty]

private theorem inter_right_of_disjoint {c₁ c₂ : Finset α} (hdisj : Disjoint X₁ X₂)
    (hc₁ : c₁ ⊆ X₁) (hc₂ : c₂ ⊆ X₂) : (c₁ ∪ c₂) ∩ X₂ = c₂ := by
  rw [union_inter_distrib_right, inter_eq_left.2 hc₂,
    disjoint_iff_inter_eq_empty.1 (hdisj.mono_left hc₁), empty_union]

private theorem mem_freeCombine_decomp {c : Finset α} (hdisj : Disjoint X₁ X₂)
    (h₁ : C₁ ⊆ X₁.powerset) (h₂ : C₂ ⊆ X₂.powerset) (hc : c ∈ freeCombine C₁ C₂) :
    c ∩ X₁ ∈ C₁ ∧ c ∩ X₂ ∈ C₂ ∧ (c ∩ X₁) ∪ (c ∩ X₂) = c := by
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_freeCombine.1 hc
  have hc₁X := mem_powerset.1 (h₁ hc₁); have hc₂X := mem_powerset.1 (h₂ hc₂)
  rw [inter_left_of_disjoint hdisj hc₁X hc₂X, inter_right_of_disjoint hdisj hc₁X hc₂X]
  exact ⟨hc₁, hc₂, rfl⟩

private theorem isConsistent_inter_of_isLabeledSample {S : Finset (α × Bool)} {c : Finset α}
    (hS : IsLabeledSample X S) : IsConsistent (c ∩ X) S ↔ IsConsistent c S := by
  simp only [isConsistent_iff]
  exact forall₂_congr fun p hp ↦ by simp only [mem_inter, hS.1 p hp, and_true]

private theorem isLabeledSample_union_of_disjoint {S₁ S₂ : Finset (α × Bool)}
    (hdisj : Disjoint X₁ X₂) (hS₁ : IsLabeledSample X₁ S₁) (hS₂ : IsLabeledSample X₂ S₂) :
    IsLabeledSample (X₁ ∪ X₂) (S₁ ∪ S₂) := by
  rw [isLabeledSample_iff]
  refine ⟨fun p hp ↦ ?_, fun x b₁ b₂ h₁ h₂ ↦ ?_⟩
  · rcases mem_union.1 hp with hp₁ | hp₂
    · exact mem_union_left X₂ (hS₁.1 p hp₁)
    · exact mem_union_right X₁ (hS₂.1 p hp₂)
  · rcases mem_union.1 h₁ with h₁₁ | h₁₂ <;> rcases mem_union.1 h₂ with h₂₁ | h₂₂
    · exact hS₁.2 x b₁ b₂ h₁₁ h₂₁
    · exact (disjoint_left.1 hdisj (hS₁.1 (x, b₁) h₁₁) (hS₂.1 (x, b₂) h₂₂)).elim
    · exact (disjoint_left.1 hdisj (hS₁.1 (x, b₂) h₂₁) (hS₂.1 (x, b₁) h₁₂)).elim
    · exact hS₂.2 x b₁ b₂ h₁₂ h₂₂

private theorem isConsistent_sample_union_iff {S₁ S₂ : Finset (α × Bool)} {c : Finset α} :
    IsConsistent c (S₁ ∪ S₂) ↔ IsConsistent c S₁ ∧ IsConsistent c S₂ := by
  simp only [isConsistent_iff, mem_union, or_imp, forall_and]

private theorem isTeachingSet_filter_fst_left {D₁ D₂ : Finset (Finset α)} {c₁ c₂ : Finset α}
    {S : Finset (α × Bool)} (hdisj : Disjoint X₁ X₂) (hD₁ : D₁ ⊆ X₁.powerset)
    (hD₂ : D₂ ⊆ X₂.powerset) (hc₁ : c₁ ∈ D₁) (hc₂ : c₂ ∈ D₂)
    (hS : IsTeachingSet (X₁ ∪ X₂) (freeCombine D₁ D₂) (c₁ ∪ c₂) S) :
    IsTeachingSet X₁ D₁ c₁ (S.filter fun p ↦ p.1 ∈ X₁) := by
  let S₁ := S.filter fun p ↦ p.1 ∈ X₁; let S₂ := S.filter fun p ↦ p.1 ∈ X₂
  have hSunion : S₁ ∪ S₂ = S := by
    ext p; simp only [S₁, S₂, mem_union, mem_filter]
    refine ⟨by rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp, fun hp ↦ ?_⟩
    rcases mem_union.1 (hS.1.1 p hp) with hx₁ | hx₂
    · exact Or.inl ⟨hp, hx₁⟩
    · exact Or.inr ⟨hp, hx₂⟩
  have hS₁_lab : IsLabeledSample X₁ S₁ := ⟨fun _ hp ↦ (mem_filter.1 hp).2,
    fun x b₁ b₂ h₁ h₂ ↦ hS.1.2 x b₁ b₂ (mem_filter.1 h₁).1 (mem_filter.1 h₂).1⟩
  have hS₂_lab : IsLabeledSample X₂ S₂ := ⟨fun _ hp ↦ (mem_filter.1 hp).2,
    fun x b₁ b₂ h₁ h₂ ↦ hS.1.2 x b₁ b₂ (mem_filter.1 h₁).1 (mem_filter.1 h₂).1⟩
  have hc₁X := mem_powerset.1 (hD₁ hc₁); have hc₂X := mem_powerset.1 (hD₂ hc₂)
  have hc₁_cons : IsConsistent c₁ S₁ := by
    rw [← inter_left_of_disjoint hdisj hc₁X hc₂X, isConsistent_inter_of_isLabeledSample hS₁_lab]
    exact hS.2.1.subset (filter_subset _ S)
  have hc₂_cons : IsConsistent c₂ S₂ := by
    rw [← inter_right_of_disjoint hdisj hc₁X hc₂X, isConsistent_inter_of_isLabeledSample hS₂_lab]
    exact hS.2.1.subset (filter_subset _ S)
  refine ⟨hS₁_lab, hc₁_cons, fun c₁' hc₁' hne hcons₁' ↦ ?_⟩
  have hc₁'X := mem_powerset.1 (hD₁ hc₁')
  have hcons_u : IsConsistent (c₁' ∪ c₂) S := by
    rw [← hSunion, isConsistent_sample_union_iff,
      ← isConsistent_inter_of_isLabeledSample hS₁_lab, inter_left_of_disjoint hdisj hc₁'X hc₂X,
      ← isConsistent_inter_of_isLabeledSample hS₂_lab, inter_right_of_disjoint hdisj hc₁'X hc₂X]
    exact ⟨hcons₁', hc₂_cons⟩
  have hEq := hS.eq_of_isConsistent (mem_freeCombine.2 ⟨c₁', hc₁', c₂, hc₂, rfl⟩) hcons_u
  have hEq₁ := congrArg (· ∩ X₁) hEq
  rw [inter_left_of_disjoint hdisj hc₁'X hc₂X, inter_left_of_disjoint hdisj hc₁X hc₂X] at hEq₁
  exact hne hEq₁

/-- **Additivity of `recursiveTeachingDim` under `freeCombine`** (Doliwa–Fan–Simon–Zilles): for
nonempty concept classes `C₁ ⊆ X₁.powerset` and `C₂ ⊆ X₂.powerset` on disjoint domains `X₁` and
`X₂`, `recursiveTeachingDim (X₁ ∪ X₂) (freeCombine C₁ C₂) =
recursiveTeachingDim X₁ C₁ + recursiveTeachingDim X₂ C₂`. -/
theorem recursiveTeachingDim_freeCombine (hdisj : Disjoint X₁ X₂) (hC₁ : C₁.Nonempty)
    (hC₂ : C₂.Nonempty) (h₁ : C₁ ⊆ X₁.powerset) (h₂ : C₂ ⊆ X₂.powerset) :
    recursiveTeachingDim (X₁ ∪ X₂) (freeCombine C₁ C₂) =
      recursiveTeachingDim X₁ C₁ + recursiveTeachingDim X₂ C₂ := by
  have hfc := freeCombine_subset_powerset h₁ h₂
  apply le_antisymm
  · refine (recursiveTeachingDim_le_iff_forall_subset hfc).2 fun D hDfc hDne ↦ ?_
    let D₁ := D.image (· ∩ X₁)
    have hD₁C₁ : D₁ ⊆ C₁ := fun _ hx ↦ by
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      exact (mem_freeCombine_decomp hdisj h₁ h₂ (hDfc hc)).1
    obtain ⟨c₁, hc₁D₁, htd₁⟩ :=
      (recursiveTeachingDim_le_iff_forall_subset h₁).1 le_rfl D₁ hD₁C₁ (hDne.image _)
    obtain ⟨S₁, hS₁, hS₁card⟩ := (teachingDim_le_iff (hD₁C₁.trans h₁) hc₁D₁).1 htd₁
    let D₂ := (D.filter fun c ↦ c ∩ X₁ = c₁).image (· ∩ X₂)
    have hD₂C₂ : D₂ ⊆ C₂ := fun _ hx ↦ by
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      exact (mem_freeCombine_decomp hdisj h₁ h₂ (hDfc (mem_filter.1 hc).1)).2.1
    have hD₂ne : D₂.Nonempty := by
      obtain ⟨c₀, hc₀, rfl⟩ := mem_image.1 hc₁D₁
      exact ⟨c₀ ∩ X₂, mem_image_of_mem _ (mem_filter.2 ⟨hc₀, rfl⟩)⟩
    obtain ⟨c₂, hc₂D₂, htd₂⟩ :=
      (recursiveTeachingDim_le_iff_forall_subset h₂).1 le_rfl D₂ hD₂C₂ hD₂ne
    obtain ⟨S₂, hS₂, hS₂card⟩ := (teachingDim_le_iff (hD₂C₂.trans h₂) hc₂D₂).1 htd₂
    obtain ⟨c, hc_filt, hcc₂⟩ := mem_image.1 hc₂D₂; obtain ⟨hcD, hcc₁⟩ := mem_filter.1 hc_filt
    have hts : IsTeachingSet (X₁ ∪ X₂) D c (S₁ ∪ S₂) := by
      refine ⟨isLabeledSample_union_of_disjoint hdisj hS₁.1 hS₂.1, ?_, fun c' hc' hne hcons ↦ ?_⟩
      · rw [isConsistent_sample_union_iff, ← isConsistent_inter_of_isLabeledSample hS₁.1,
          ← isConsistent_inter_of_isLabeledSample hS₂.1, hcc₁, hcc₂]
        exact ⟨hS₁.2.1, hS₂.2.1⟩
      · obtain ⟨hcons₁, hcons₂⟩ := isConsistent_sample_union_iff.1 hcons
        rw [← isConsistent_inter_of_isLabeledSample hS₁.1] at hcons₁
        rw [← isConsistent_inter_of_isLabeledSample hS₂.1] at hcons₂
        have hc'₁ : c' ∩ X₁ = c₁ := hS₁.eq_of_isConsistent (mem_image_of_mem _ hc') hcons₁
        have hc'₂ : c' ∩ X₂ = c₂ :=
          hS₂.eq_of_isConsistent (mem_image_of_mem _ (mem_filter.2 ⟨hc', hc'₁⟩)) hcons₂
        have hc_eq := (mem_freeCombine_decomp hdisj h₁ h₂ (hDfc hcD)).2.2
        have hc'_eq := (mem_freeCombine_decomp hdisj h₁ h₂ (hDfc hc')).2.2
        exact hne (hc'_eq.symm.trans (by rw [hc'₁, hc'₂, ← hcc₁, ← hcc₂, hc_eq]))
    exact ⟨c, hcD, (teachingDim_le_of_isTeachingSet hts).trans
      ((card_union_le S₁ S₂).trans (Nat.add_le_add hS₁card hS₂card))⟩
  · obtain ⟨D₁, hD₁C₁, hD₁ne, hD₁lb⟩ := exists_subset_forall_le_teachingDim h₁ hC₁
    obtain ⟨D₂, hD₂C₂, hD₂ne, hD₂lb⟩ := exists_subset_forall_le_teachingDim h₂ hC₂
    let D := freeCombine D₁ D₂
    have hDsub : D ⊆ freeCombine C₁ C₂ := fun c hc ↦ by
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_freeCombine.1 hc
      exact mem_freeCombine.2 ⟨c₁, hD₁C₁ hc₁, c₂, hD₂C₂ hc₂, rfl⟩
    obtain ⟨c, hcD, htd⟩ := (recursiveTeachingDim_le_iff_forall_subset hfc).1 le_rfl D hDsub
      (freeCombine_nonempty.2 ⟨hD₁ne, hD₂ne⟩)
    obtain ⟨S, hS, hScard⟩ := (teachingDim_le_iff (hDsub.trans hfc) hcD).1 htd
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_freeCombine.1 hcD
    have hD₁X₁ := hD₁C₁.trans h₁; have hD₂X₂ := hD₂C₂.trans h₂
    have hts₁ := isTeachingSet_filter_fst_left hdisj hD₁X₁ hD₂X₂ hc₁ hc₂ hS
    have hcomm_fc : freeCombine D₁ D₂ = freeCombine D₂ D₁ := by
      ext u; simp only [mem_freeCombine]
      exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, union_comm b a ▸ h⟩,
        fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, union_comm a b ▸ h⟩⟩
    have hS' : IsTeachingSet (X₂ ∪ X₁) (freeCombine D₂ D₁) (c₂ ∪ c₁) S := by
      rwa [← union_comm X₁ X₂, ← hcomm_fc, union_comm c₂ c₁]
    have hts₂ := isTeachingSet_filter_fst_left hdisj.symm hD₂X₂ hD₁X₁ hc₂ hc₁ hS'
    let S₁ := S.filter fun p ↦ p.1 ∈ X₁; let S₂ := S.filter fun p ↦ p.1 ∈ X₂
    have hdisjS : Disjoint S₁ S₂ := disjoint_left.2 fun p hp₁ hp₂ ↦
      disjoint_left.1 hdisj (mem_filter.1 hp₁).2 (mem_filter.1 hp₂).2
    have hcard_split : #S₁ + #S₂ ≤ #S := by
      rw [← card_union_of_disjoint hdisjS]
      exact card_le_card (union_subset (filter_subset _ S) (filter_subset _ S))
    have h₁le := (hD₁lb c₁ hc₁).trans (teachingDim_le_of_isTeachingSet hts₁)
    have h₂le := (hD₂lb c₂ hc₂).trans (teachingDim_le_of_isTeachingSet hts₂)
    exact (Nat.add_le_add h₁le h₂le).trans (hcard_split.trans hScard)

end MonotonicityAndAdditivity

/-! ### `[Nontrivial]` and separation witnesses -/

section Witnesses
variable {α : Type*} [DecidableEq α]

private theorem sum_choose_zero (n : ℕ) : ∑ i ∈ Iic 0, n.choose i = 1 := by
  have hIic : (Iic 0 : Finset ℕ) = {0} := by ext k; simp
  rw [hIic, sum_singleton, Nat.choose_zero_right]

/-- On `X = {x₀, x₁, x₂}` with `x₀, x₁, x₂` pairwise distinct, the four-set family
`strongShatterSepFamily x₀ x₁ x₂ = {∅, {x₀}, {x₁}, {x₀, x₁, x₂}}` has
`recursiveTeachingDim {x₀, x₁, x₂} (strongShatterSepFamily x₀ x₁ x₂) = 1` (strictly below its
VC-dimension `2`, while achieving equality `#C = 4 = ∑ i ∈ Iic 1, 3.choose i` in Sauer's bound). -/
theorem recursiveTeachingDim_strongShatterSepFamily {x₀ x₁ x₂ : α} (h01 : x₀ ≠ x₁)
    (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    recursiveTeachingDim {x₀, x₁, x₂} (strongShatterSepFamily x₀ x₁ x₂) = 1 := by
  have hCX : strongShatterSepFamily x₀ x₁ x₂ ⊆ ({x₀, x₁, x₂} : Finset α).powerset := by
    intro c hc; rw [strongShatterSepFamily_def] at hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [mem_powerset]
  apply le_antisymm
  · let cs : List (Finset α) := [{x₀, x₁, x₂}, {x₀}, {x₁}, ∅]
    have hnd : cs.Nodup := by
      simp only [cs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, insert_ne_empty _ _⟩, ⟨singleton_injective.ne h01, singleton_ne_empty x₀⟩,
        singleton_ne_empty x₁⟩
      · intro h; exact h01 (mem_singleton.1 (h ▸ by simp : x₁ ∈ ({x₀} : Finset α))).symm
      · intro h; exact h01 (mem_singleton.1 (h ▸ by simp : x₀ ∈ ({x₁} : Finset α)))
    have hset : cs.toFinset = strongShatterSepFamily x₀ x₁ x₂ := by
      ext c
      simp only [cs, strongShatterSepFamily_def, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, mem_insert, mem_singleton]; tauto
    refine recursiveTeachingDim_le_of_plan ⟨hnd, hset, fun i hi ↦ ?_⟩
    have hi4 : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · refine ⟨{(x₂, true)},
        ⟨by simp [isLabeledSample_iff], by simp [cs, isConsistent_iff], fun c' hc' hne hcons ↦ ?_⟩,
        by simp⟩
      simp only [cs, List.drop_zero, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        mem_insert, mem_singleton] at hc'
      have hx₂ : x₂ ∈ c' := by simpa [isConsistent_iff] using hcons
      rcases hc' with rfl | rfl | rfl | rfl
      exacts [hne rfl, h02 (mem_singleton.1 hx₂).symm, h12 (mem_singleton.1 hx₂).symm,
        notMem_empty x₂ hx₂]
    · refine ⟨{(x₀, true)},
        ⟨by simp [isLabeledSample_iff], by simp [cs, isConsistent_iff], fun c' hc' hne hcons ↦ ?_⟩,
        by simp⟩
      simp only [cs, List.drop_succ_cons, List.drop_zero, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, mem_insert, mem_singleton] at hc'
      have hx₀ : x₀ ∈ c' := by simpa [isConsistent_iff] using hcons
      rcases hc' with rfl | rfl | rfl
      exacts [hne rfl, h01 (mem_singleton.1 hx₀), notMem_empty x₀ hx₀]
    · refine ⟨{(x₁, true)},
        ⟨by simp [isLabeledSample_iff], by simp [cs, isConsistent_iff], fun c' hc' hne hcons ↦ ?_⟩,
        by simp⟩
      simp only [cs, List.drop_succ_cons, List.drop_zero, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, mem_insert, mem_singleton] at hc'
      have hx₁ : x₁ ∈ c' := by simpa [isConsistent_iff] using hcons
      rcases hc' with rfl | rfl; exacts [hne rfl, notMem_empty x₁ hx₁]
    · exact ⟨∅, isTeachingSet_empty_of_subsingleton fun c' hc' ↦ by simpa [cs] using hc', by simp⟩
  · by_contra hlt
    have hsum := card_le_sum_recursiveTeachingDim hCX
    rw [Nat.eq_zero_of_not_pos hlt, sum_choose_zero] at hsum
    have hcardC : #(strongShatterSepFamily x₀ x₁ x₂) ≥ 2 :=
      one_lt_card.2 ⟨∅, by simp [strongShatterSepFamily_def], {x₀},
        by simp [strongShatterSepFamily_def], (singleton_ne_empty x₀).symm⟩
    omega

/- Positive and negative `[Nontrivial α]` witnesses for `IsTeachingSet`, `teachingDim`, and
`recursiveTeachingDim`: on `X = {x, y}` (`x ≠ y`) and `C = {∅, {x}, {y}}`, `{(x, true)}` teaches
`{x}`, `{(x, false)}` does not teach `∅`, `teachingDim X C {x} = 1`, `teachingDim X C ∅ = 2`, and
`recursiveTeachingDim X C = 1`. -/
example [Nontrivial α] :
    ∃ (X : Finset α) (C : Finset (Finset α)) (x : α),
      C ⊆ X.powerset ∧ {x} ∈ C ∧ ∅ ∈ C ∧
        IsTeachingSet X C {x} {(x, true)} ∧ ¬ IsTeachingSet X C ∅ {(x, false)} ∧
        teachingDim X C {x} = 1 ∧ teachingDim X C ∅ = 2 ∧ recursiveTeachingDim X C = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let X : Finset α := {x, y}; let C : Finset (Finset α) := {∅, {x}, {y}}
  have hCX : C ⊆ X.powerset := by
    intro c hc; simp only [C, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp [X, mem_powerset]
  have hxC : ({x} : Finset α) ∈ C := by simp [C]
  have h0C : (∅ : Finset α) ∈ C := by simp [C]
  have hyC : ({y} : Finset α) ∈ C := by simp [C]
  have hts_x : IsTeachingSet X C {x} {(x, true)} := by
    refine ⟨by simp [X, isLabeledSample_iff], by simp [isConsistent_iff], fun c' hc' hne hcons ↦ ?_⟩
    have hxmem : x ∈ c' := by simpa [isConsistent_iff] using hcons
    simp only [C, mem_insert, mem_singleton] at hc'
    rcases hc' with rfl | rfl | rfl
    exacts [notMem_empty x hxmem, hne rfl, hxy (mem_singleton.1 hxmem)]
  have hnts_0 : ¬ IsTeachingSet X C ∅ {(x, false)} := fun h ↦
    h.not_isConsistent hyC (singleton_ne_empty y) (by simp [isConsistent_iff, hxy])
  have htd_x : teachingDim X C {x} = 1 := by
    apply le_antisymm (by simpa using teachingDim_le_of_isTeachingSet hts_x)
    rw [le_teachingDim_iff hCX hxC]; intro S hS; by_contra hlt
    obtain rfl := card_eq_zero.1 (by omega : #S = 0)
    exact hS.not_isConsistent h0C (singleton_ne_empty x).symm (isConsistent_empty ∅)
  have htd_0 : teachingDim X C ∅ = 2 := by
    apply le_antisymm ((teachingDim_le_card_domain hCX h0C).trans_eq (card_pair hxy))
    rw [le_teachingDim_iff hCX h0C]; intro S hS; by_contra hlt
    rcases (by omega : #S = 0 ∨ #S = 1) with h0 | h1
    · obtain rfl := card_eq_zero.1 h0
      exact hS.not_isConsistent hxC (singleton_ne_empty x) (isConsistent_empty {x})
    · obtain ⟨p, rfl⟩ := card_eq_one.1 h1
      have hpX : p.1 ∈ X := hS.1.1 p (mem_singleton_self p)
      have hp2 : p.2 = false := by
        simpa using (isConsistent_iff.1 hS.2.1 p (mem_singleton_self p)).symm
      have hp_eta : p = (p.1, false) := Prod.ext rfl hp2; rw [hp_eta] at hS
      simp only [X, mem_insert, mem_singleton] at hpX
      rcases hpX with hp1 | hp1
      · rw [hp1] at hS; exact hnts_0 hS
      · rw [hp1] at hS
        exact hS.not_isConsistent hxC (singleton_ne_empty x)
          (by simp [isConsistent_iff, hxy.symm])
  have hrtd : recursiveTeachingDim X C = 1 := by
    apply le_antisymm
    · let cs : List (Finset α) := [{x}, {y}, ∅]
      have hnd : cs.Nodup := by simp [cs, singleton_injective.ne hxy, singleton_ne_empty]
      have hset : cs.toFinset = C := by ext c; simp [cs, C]; tauto
      refine recursiveTeachingDim_le_of_plan ⟨hnd, hset, fun i hi ↦ ?_⟩
      have hi3 : i < 3 := hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact ⟨{(x, true)}, hset.symm ▸ hts_x, by simp⟩
      · refine ⟨{(y, true)},
          ⟨by simp [X, isLabeledSample_iff], by simp [cs, isConsistent_iff],
            fun c' hc' hne hcons ↦ ?_⟩, by simp⟩
        simp only [cs, List.drop_succ_cons, List.drop_zero, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, mem_insert, mem_singleton] at hc'
        have hymem : y ∈ c' := by simpa [isConsistent_iff] using hcons
        rcases hc' with rfl | rfl
        · exact hne rfl
        · exact notMem_empty y hymem
      · exact ⟨∅, isTeachingSet_empty_of_subsingleton fun c' hc' ↦ by simpa [cs] using hc', by simp⟩
    · by_contra hlt
      have h0 : recursiveTeachingDim X C = 0 := Nat.eq_zero_of_not_pos hlt
      have hsum := card_le_sum_recursiveTeachingDim hCX; rw [h0, sum_choose_zero] at hsum
      have hcardC : #C ≥ 2 := one_lt_card.2 ⟨∅, h0C, {x}, hxC, (singleton_ne_empty x).symm⟩
      omega
  exact ⟨X, C, x, hCX, hxC, h0C, hts_x, hnts_0, htd_x, htd_0, hrtd⟩

/-- Concrete separation witness on `Finset ℤ`: `strongShatterSepFamily 0 1 2` over `{0, 1, 2}` has
`recursiveTeachingDim = 1 < 2 = vcDim` and achieves exact equality `#C = 4` in Sauer's bound for
`recursiveTeachingDim`. -/
theorem exists_recursiveTeachingDim_lt_vcDim_int :
    ∃ (X : Finset ℤ) (C : Finset (Finset ℤ)),
      C ⊆ X.powerset ∧ recursiveTeachingDim X C = 1 ∧ C.vcDim = 2 ∧
        #C = ∑ i ∈ Iic (recursiveTeachingDim X C), (#X).choose i := by
  refine ⟨{0, 1, 2}, strongShatterSepFamily 0 1 2, ?_,
    recursiveTeachingDim_strongShatterSepFamily (by decide) (by decide) (by decide),
    vcDim_strongShatterSepFamily (by decide) 2, ?_⟩
  · intro c hc; rw [strongShatterSepFamily_def] at hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [mem_powerset]
  · rw [recursiveTeachingDim_strongShatterSepFamily (by decide) (by decide) (by decide),
      strongShatterSepFamily_def]
    decide

end Witnesses

end PaperLib.Finset
