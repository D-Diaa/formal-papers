module

public import PaperLib.Algebra.AffineMonoid.GoodSemigroup.Basic
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat

/-!
# Maximal Points, `(p, q)` Invariants, and Combinatorial Duality for Good Value Sets

This module develops the theory of maximal points of good value sets, finiteness of the set of
maximal points, the combinatorial invariants `pIndex` and `qIndex`, absolute and relative maximal
points, maximals of type `(p, q)`, and the combinatorial duality and symmetry theorems for triples
of good value sets satisfying `E + E' ⊆ EJ`.

## Main declarations

- `GoodSemigroup.IsMaximalPoint`, `GoodSemigroup.maximalPoints`,
  `GoodSemigroup.IsGoodValueSet.mem_box_of_isMaximalPoint`,
  `GoodSemigroup.IsGoodValueSet.finite_maximalPoints`: maximal points, bounding box between
  `minElem` and `conductor`, and finiteness of `maximalPoints E`.
- `GoodSemigroup.pIndex`, `GoodSemigroup.qIndex`, `GoodSemigroup.le_pIndex_iff`,
  `GoodSemigroup.qIndex_le_iff`, `GoodSemigroup.pIndex_lt_qIndex`,
  `GoodSemigroup.mem_iff_qIndex_le_card`,
  `GoodSemigroup.isMaximalPoint_iff_mem_and_one_le_pIndex`: the `(p, q)` invariants and their
  full API (monotonicity, translation invariance, membership and maximality characterizations).
- `GoodSemigroup.IsAbsoluteMaximal`, `GoodSemigroup.IsRelativeMaximal`,
  `GoodSemigroup.IsMaximalOfType`, `GoodSemigroup.isAbsoluteMaximal_iff_pIndex_of_isMaximalPoint`,
  `GoodSemigroup.isAbsoluteMaximal_iff_pIndex`, `GoodSemigroup.isRelativeMaximal_iff_pIndex_qIndex`:
  special classes of maximal points and their `(p, q)` characterizations.
- `GoodSemigroup.subset_fiber_empty_of_add_subset`,
  `GoodSemigroup.not_both_coordClosedFiber_nonempty`,
  `GoodSemigroup.eq_fiber_empty_of_coordClosedFiber_iff`,
  `GoodSemigroup.coordClosedFiber_nonempty_of_eq_fiber_empty`,
  `GoodSemigroup.card_le_pIndex_add_qIndex_sub_one`,
  `GoodSemigroup.pIndex_add_qIndex_sub_one_eq_card_of_coordClosedFiber_iff`,
  `GoodSemigroup.coordClosedFiber_nonempty_of_pIndex_add_qIndex_eq_card`,
  `GoodSemigroup.isMaximalPoint_of_add_subset`: combinatorial duality and symmetry theorems.
- `GoodSemigroup.isMaximalPoint_zero_twoBranchSemigroup`,
  `GoodSemigroup.not_isMaximalPoint_two_twoBranchSemigroup`,
  `GoodSemigroup.threeBranchSemigroup`,
  `GoodSemigroup.isAbsoluteMaximal_zero_threeBranchSemigroup`,
  `GoodSemigroup.not_isRelativeMaximal_zero_threeBranchSemigroup`: concrete witnesses on
  `Fin 2 → ℤ` and `Fin 3 → ℤ`.
-/

public section

namespace GoodSemigroup

section MaximalPoints

variable {ι : Type*}

/-- An element `α : ι → ℤ` is a *maximal point* of `E ⊆ ι → ℤ` if `α ∈ E` and its total fiber
`fiber E α` is empty. -/
def IsMaximalPoint (E : Set (ι → ℤ)) (α : ι → ℤ) : Prop :=
  α ∈ E ∧ fiber E α = ∅

theorem isMaximalPoint_def (E : Set (ι → ℤ)) (α : ι → ℤ) :
    IsMaximalPoint E α ↔ α ∈ E ∧ fiber E α = ∅ := Iff.rfl

/-- Every maximal point of `E` belongs to `E`. -/
theorem IsMaximalPoint.mem {E : Set (ι → ℤ)} {α : ι → ℤ} (hα : IsMaximalPoint E α) :
    α ∈ E := hα.1

/-- The total fiber of a maximal point is empty. -/
theorem IsMaximalPoint.fiber_eq_empty {E : Set (ι → ℤ)} {α : ι → ℤ} (hα : IsMaximalPoint E α) :
    fiber E α = ∅ := hα.2

/-- The set of all maximal points of `E ⊆ ι → ℤ`. -/
@[expose] def maximalPoints (E : Set (ι → ℤ)) : Set (ι → ℤ) :=
  {α | IsMaximalPoint E α}

theorem maximalPoints_def (E : Set (ι → ℤ)) :
    maximalPoints E = {α | IsMaximalPoint E α} := rfl

@[simp]
theorem mem_maximalPoints_iff {E : Set (ι → ℤ)} {α : ι → ℤ} :
    α ∈ maximalPoints E ↔ IsMaximalPoint E α := Iff.rfl

@[simp]
theorem isMaximalPoint_translate_iff (v : ι → ℤ) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    IsMaximalPoint (translate v E) (v + α) ↔ IsMaximalPoint E α := by
  simp only [isMaximalPoint_def, add_mem_translate_iff, fiber_translate]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact h.subset (add_mem_translate_iff.mpr hx)
  · intro h
    ext y
    simp [h]

/-- Every maximal point of a good value set `E` lies in the half-open box
`hE.minElem ≤ α` and `α i < hE.conductor i` for every `i`. -/
theorem IsGoodValueSet.mem_box_of_isMaximalPoint [Finite ι] {E : Set (ι → ℤ)} {α : ι → ℤ}
    (hE : IsGoodValueSet E) (hα : IsMaximalPoint E α) :
    hE.minElem ≤ α ∧ ∀ i, α i < hE.conductor i := by
  classical
  refine ⟨hE.minElem_le hα.mem, fun i ↦ ?_⟩
  by_contra hle
  push Not at hle
  let β : ι → ℤ := fun j ↦ if j = i then α i else max (α j) (hE.conductor j) + 1
  have hβE : β ∈ E := hE.mem_of_conductor_le fun j ↦ by
    dsimp [β]; split_ifs with hji
    · exact hji ▸ hle
    · have := le_max_right (α j) (hE.conductor j); omega
  have hβmem : β ∈ fiber E α := mem_fiber_iff.mpr ⟨i, mem_coordOpenFiber_iff.mpr
    ⟨hβE, by simp [β], fun j hj ↦ by
      simp only [β, hj, ↓reduceIte]; have := le_max_left (α j) (hE.conductor j); omega⟩⟩
  exact hα.fiber_eq_empty.subset hβmem

/-- Every good value set over a finite index type has only finitely many maximal points. -/
theorem IsGoodValueSet.finite_maximalPoints [Finite ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) : (maximalPoints E).Finite := by
  have := Fintype.ofFinite ι
  have hbox : (Set.pi Set.univ fun i : ι ↦ Set.Ico (hE.minElem i) (hE.conductor i)).Finite :=
    Set.Finite.pi fun i ↦ Set.finite_Ico _ _
  refine hbox.subset fun α hα i _ ↦ ?_
  have ⟨hmin, hcond⟩ := hE.mem_box_of_isMaximalPoint hα
  exact ⟨hmin i, hcond i⟩

end MaximalPoints

section PQInvariants

variable {ι : Type*}

private noncomputable def pFinset [Finite ι] (E : Set (ι → ℤ)) (α : ι → ℤ) : Finset ℕ :=
  let _ := Fintype.ofFinite ι
  @Finset.filter ℕ
    (fun n ↦ ∀ J : Finset ι, J.Nonempty → J.card ≤ n → openFiber J E α = ∅)
    (fun _ ↦ Classical.propDecidable _)
    (Finset.range (Fintype.card ι + 1))

private theorem mem_pFinset_iff [Fintype ι] {E : Set (ι → ℤ)} {α : ι → ℤ} {n : ℕ} :
    n ∈ pFinset E α ↔
      n ≤ Fintype.card ι ∧ ∀ J : Finset ι, J.Nonempty → J.card ≤ n → openFiber J E α = ∅ := by
  have hcard : @Fintype.card ι (Fintype.ofFinite ι) = Fintype.card ι :=
    congrArg (@Fintype.card ι) (Subsingleton.elim _ _)
  simp only [pFinset, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, hcard]

private theorem pFinset_nonempty [Finite ι] (E : Set (ι → ℤ)) (α : ι → ℤ) :
    (pFinset E α).Nonempty := by
  have := Fintype.ofFinite ι
  refine ⟨0, mem_pFinset_iff.mpr ⟨Nat.zero_le _, fun J hJ hle ↦ ?_⟩⟩
  exact absurd (Finset.Nonempty.card_pos hJ) (by omega)

private noncomputable def qFinset [Finite ι] (E : Set (ι → ℤ)) (α : ι → ℤ) : Finset ℕ :=
  let _ := Fintype.ofFinite ι
  @Finset.filter ℕ
    (fun n ↦ ∀ J : Finset ι, J.Nonempty → n ≤ J.card → (openFiber J E α).Nonempty)
    (fun _ ↦ Classical.propDecidable _)
    (Finset.Icc 1 (Fintype.card ι + 1))

private theorem mem_qFinset_iff [Fintype ι] {E : Set (ι → ℤ)} {α : ι → ℤ} {n : ℕ} :
    n ∈ qFinset E α ↔
      (1 ≤ n ∧ n ≤ Fintype.card ι + 1) ∧
        ∀ J : Finset ι, J.Nonempty → n ≤ J.card → (openFiber J E α).Nonempty := by
  have hcard : @Fintype.card ι (Fintype.ofFinite ι) = Fintype.card ι :=
    congrArg (@Fintype.card ι) (Subsingleton.elim _ _)
  simp only [qFinset, Finset.mem_filter, Finset.mem_Icc, hcard]

private theorem qFinset_nonempty [Finite ι] (E : Set (ι → ℤ)) (α : ι → ℤ) :
    (qFinset E α).Nonempty := by
  have := Fintype.ofFinite ι
  refine ⟨Fintype.card ι + 1, mem_qFinset_iff.mpr ⟨⟨Nat.succ_pos _, le_rfl⟩, fun J _ hle ↦ ?_⟩⟩
  exact absurd (Finset.card_le_univ J) (by omega)

/-- The combinatorial invariant `p(E, α)`: the largest `n ≤ card ι` such that
`openFiber J E α = ∅` for every nonempty `J : Finset ι` with `J.card ≤ n`. -/
noncomputable def pIndex [Finite ι] (E : Set (ι → ℤ)) (α : ι → ℤ) : ℕ :=
  (pFinset E α).max' (pFinset_nonempty E α)

/-- The combinatorial invariant `q(E, α)`: the least `n ∈ [1, card ι + 1]` such that
`(openFiber J E α).Nonempty` for every nonempty `J : Finset ι` with `n ≤ J.card`. -/
noncomputable def qIndex [Finite ι] (E : Set (ι → ℤ)) (α : ι → ℤ) : ℕ :=
  (qFinset E α).min' (qFinset_nonempty E α)

theorem pIndex_le_card [Fintype ι] (E : Set (ι → ℤ)) (α : ι → ℤ) :
    pIndex E α ≤ Fintype.card ι :=
  (mem_pFinset_iff.mp (Finset.max'_mem (pFinset E α) (pFinset_nonempty E α))).1

theorem le_pIndex_iff [Fintype ι] {E : Set (ι → ℤ)} {α : ι → ℤ} {n : ℕ} :
    n ≤ pIndex E α ↔
      n ≤ Fintype.card ι ∧ ∀ J : Finset ι, J.Nonempty → J.card ≤ n → openFiber J E α = ∅ := by
  constructor
  · intro hn
    have hmem := mem_pFinset_iff.mp (Finset.max'_mem (pFinset E α) (pFinset_nonempty E α))
    exact ⟨le_trans hn hmem.1, fun J hJ hcard ↦ hmem.2 J hJ (le_trans hcard hn)⟩
  · intro h
    exact Finset.le_max' (pFinset E α) n (mem_pFinset_iff.mpr h)

theorem pIndex_lt_iff [Fintype ι] {E : Set (ι → ℤ)} {α : ι → ℤ} {n : ℕ}
    (hn : n ≤ Fintype.card ι) :
    pIndex E α < n ↔
      ∃ J : Finset ι, J.Nonempty ∧ J.card ≤ n ∧ (openFiber J E α).Nonempty := by
  rw [← not_le, le_pIndex_iff]
  simp only [hn, true_and, not_forall, Set.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨J, hJ, hcard, hne⟩; exact ⟨J, hJ, hcard, hne⟩
  · rintro ⟨J, hJ, hcard, hne⟩; exact ⟨J, hJ, hcard, hne⟩

theorem one_le_qIndex [Finite ι] (E : Set (ι → ℤ)) (α : ι → ℤ) :
    1 ≤ qIndex E α := by
  have := Fintype.ofFinite ι
  exact (mem_qFinset_iff.mp (Finset.min'_mem (qFinset E α) (qFinset_nonempty E α))).1.1

theorem qIndex_le_card_add_one [Fintype ι] (E : Set (ι → ℤ)) (α : ι → ℤ) :
    qIndex E α ≤ Fintype.card ι + 1 :=
  (mem_qFinset_iff.mp (Finset.min'_mem (qFinset E α) (qFinset_nonempty E α))).1.2

theorem qIndex_le_iff [Finite ι] {E : Set (ι → ℤ)} {α : ι → ℤ} {n : ℕ} :
    qIndex E α ≤ n ↔
      1 ≤ n ∧ ∀ J : Finset ι, J.Nonempty → n ≤ J.card → (openFiber J E α).Nonempty := by
  have := Fintype.ofFinite ι
  constructor
  · intro hn
    have hmem := mem_qFinset_iff.mp (Finset.min'_mem (qFinset E α) (qFinset_nonempty E α))
    exact ⟨le_trans hmem.1.1 hn, fun J hJ hcard ↦ hmem.2 J hJ (le_trans hn hcard)⟩
  · rintro ⟨h1, hforall⟩
    by_cases hle : n ≤ Fintype.card ι + 1
    · exact Finset.min'_le (qFinset E α) n (mem_qFinset_iff.mpr ⟨⟨h1, hle⟩, hforall⟩)
    · exact le_trans (qIndex_le_card_add_one E α) (by omega)

theorem lt_qIndex_iff [Finite ι] {E : Set (ι → ℤ)} {α : ι → ℤ} {n : ℕ} (hn : 1 ≤ n) :
    n < qIndex E α ↔
      ∃ J : Finset ι, J.Nonempty ∧ n ≤ J.card ∧ openFiber J E α = ∅ := by
  rw [← not_le, qIndex_le_iff]
  simp only [hn, true_and, not_forall, Set.not_nonempty_iff_eq_empty]
  constructor
  · rintro ⟨J, hJ, hcard, hemp⟩; exact ⟨J, hJ, hcard, hemp⟩
  · rintro ⟨J, hJ, hcard, hemp⟩; exact ⟨J, hJ, hcard, hemp⟩

/-- For every subset `E ⊆ ι → ℤ` and `α : ι → ℤ`, one always has `pIndex E α < qIndex E α`. -/
theorem pIndex_lt_qIndex [Finite ι] (E : Set (ι → ℤ)) (α : ι → ℤ) :
    pIndex E α < qIndex E α := by
  have := Fintype.ofFinite ι
  by_contra h
  push Not at h
  have hcard : qIndex E α ≤ (Finset.univ : Finset ι).card :=
    le_trans h (pIndex_le_card E α)
  obtain ⟨J, _, hJcard⟩ := Finset.exists_subset_card_eq hcard
  have hJne : J.Nonempty := Finset.card_pos.mp (hJcard ▸ one_le_qIndex E α)
  have hnonempty : (openFiber J E α).Nonempty :=
    (qIndex_le_iff.mp le_rfl).2 J hJne (le_of_eq hJcard.symm)
  have hempty : openFiber J E α = ∅ :=
    (le_pIndex_iff.mp le_rfl).2 J hJne (hJcard.symm ▸ h)
  rw [hempty] at hnonempty
  exact Set.not_nonempty_empty hnonempty

/-- Over a nonempty finite index type, `α ∈ E` holds if and only if
`qIndex E α ≤ Fintype.card ι`. -/
theorem mem_iff_qIndex_le_card [Fintype ι] [Nonempty ι] {E : Set (ι → ℤ)} {α : ι → ℤ} :
    α ∈ E ↔ qIndex E α ≤ Fintype.card ι := by
  rw [qIndex_le_iff]
  constructor
  · intro hα
    refine ⟨Fintype.card_pos, fun J _ hJcard ↦ ?_⟩
    have hJuniv : J = Finset.univ :=
      Finset.eq_univ_of_card J (le_antisymm (Finset.card_le_univ J) hJcard)
    exact hJuniv ▸ openFiber_univ_nonempty_iff.mpr hα
  · rintro ⟨_, hforall⟩
    exact openFiber_univ_nonempty_iff.mp (hforall Finset.univ Finset.univ_nonempty (by simp))

/-- Over a nonempty finite index type, `α` is a maximal point of `E` if and only if
`α ∈ E` and `1 ≤ pIndex E α`. -/
theorem isMaximalPoint_iff_mem_and_one_le_pIndex [Finite ι] [Nonempty ι]
    {E : Set (ι → ℤ)} {α : ι → ℤ} :
    IsMaximalPoint E α ↔ α ∈ E ∧ 1 ≤ pIndex E α := by
  have := Fintype.ofFinite ι
  rw [isMaximalPoint_def, le_pIndex_iff]
  refine and_congr_right fun _ ↦ ?_
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
  simp only [hpos, true_and]
  constructor
  · intro h J hJ hcard
    have hcard1 : J.card = 1 := le_antisymm hcard (Finset.Nonempty.card_pos hJ)
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact h.subset (mem_fiber_iff.mpr ⟨i, hx⟩)
  · intro h
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, mem_fiber_iff, not_exists]
    intro i hx
    exact (h {i} (Finset.singleton_nonempty i) (by simp)).subset hx

/-- `qIndex` is antitone in the set argument `E`. -/
theorem qIndex_anti [Finite ι] {E₁ E₂ : Set (ι → ℤ)} (h : E₁ ⊆ E₂) (α : ι → ℤ) :
    qIndex E₂ α ≤ qIndex E₁ α := by
  rw [qIndex_le_iff]
  refine ⟨one_le_qIndex E₁ α, fun J hJ hcard ↦ ?_⟩
  exact ((qIndex_le_iff.mp le_rfl).2 J hJ hcard).mono (openFiber_mono h α)

/-- `pIndex` is antitone in the set argument `E`. -/
theorem pIndex_anti [Finite ι] {E₁ E₂ : Set (ι → ℤ)} (h : E₁ ⊆ E₂) (α : ι → ℤ) :
    pIndex E₂ α ≤ pIndex E₁ α := by
  have := Fintype.ofFinite ι
  rw [le_pIndex_iff]
  refine ⟨pIndex_le_card E₂ α, fun J hJ hcard ↦ ?_⟩
  exact Set.eq_empty_of_subset (openFiber_mono h α) ((le_pIndex_iff.mp le_rfl).2 J hJ hcard)

@[simp]
theorem pIndex_translate [Finite ι] (v : ι → ℤ) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    pIndex (translate v E) (v + α) = pIndex E α := by
  have := Fintype.ofFinite ι
  apply le_antisymm
  · rw [le_pIndex_iff]
    refine ⟨pIndex_le_card _ _, fun J hJ hcard ↦ ?_⟩
    have hempty := (le_pIndex_iff.mp le_rfl).2 J hJ hcard
    rw [openFiber_translate] at hempty
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact hempty.subset (add_mem_translate_iff.mpr hx)
  · rw [le_pIndex_iff]
    refine ⟨pIndex_le_card _ _, fun J hJ hcard ↦ ?_⟩
    rw [openFiber_translate, (le_pIndex_iff.mp le_rfl).2 J hJ hcard]
    ext y; simp

@[simp]
theorem qIndex_translate [Finite ι] (v : ι → ℤ) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    qIndex (translate v E) (v + α) = qIndex E α := by
  apply le_antisymm
  · rw [qIndex_le_iff]
    refine ⟨one_le_qIndex E α, fun J hJ hcard ↦ ?_⟩
    obtain ⟨x, hx⟩ := (qIndex_le_iff.mp le_rfl).2 J hJ hcard
    rw [openFiber_translate]
    exact ⟨v + x, add_mem_translate_iff.mpr hx⟩
  · rw [qIndex_le_iff]
    refine ⟨one_le_qIndex _ _, fun J hJ hcard ↦ ?_⟩
    obtain ⟨y, hy⟩ := (qIndex_le_iff.mp le_rfl).2 J hJ hcard
    rw [openFiber_translate, mem_translate_iff] at hy
    exact ⟨y - v, hy⟩

/-- An *absolute maximal* point of `E` is a maximal point `α` whose open fiber `openFiber J E α`
is empty for every proper nonempty subset `J ⊂ Finset.univ`. -/
def IsAbsoluteMaximal [Fintype ι] (E : Set (ι → ℤ)) (α : ι → ℤ) : Prop :=
  IsMaximalPoint E α ∧ ∀ J : Finset ι, J.Nonempty → J ≠ Finset.univ → openFiber J E α = ∅

theorem isAbsoluteMaximal_def [Fintype ι] (E : Set (ι → ℤ)) (α : ι → ℤ) :
    IsAbsoluteMaximal E α ↔
      IsMaximalPoint E α ∧ ∀ J : Finset ι, J.Nonempty → J ≠ Finset.univ → openFiber J E α = ∅ :=
  Iff.rfl

/-- Characterization of absolute maximality among maximal points via `pIndex E α = card ι - 1`. -/
theorem isAbsoluteMaximal_iff_pIndex_of_isMaximalPoint [Fintype ι] [Nonempty ι]
    {E : Set (ι → ℤ)} {α : ι → ℤ} (hα : IsMaximalPoint E α) :
    IsAbsoluteMaximal E α ↔ pIndex E α = Fintype.card ι - 1 := by
  have hlt : pIndex E α < Fintype.card ι :=
    lt_of_lt_of_le (pIndex_lt_qIndex E α) (mem_iff_qIndex_le_card.mp hα.mem)
  have hle : pIndex E α ≤ Fintype.card ι - 1 := Nat.le_sub_one_of_lt hlt
  rw [isAbsoluteMaximal_def]
  simp only [hα, true_and]
  constructor
  · intro h
    apply le_antisymm hle
    rw [le_pIndex_iff]
    refine ⟨Nat.sub_le _ _, fun J hJ hJcard ↦ h J hJ ?_⟩
    intro hEq
    subst hEq
    have := Fintype.card_pos (α := ι)
    simp only [Finset.card_univ] at hJcard
    omega
  · intro hp J hJ hJne
    have hJlt : J.card < Fintype.card ι := lt_of_le_of_ne (Finset.card_le_univ J)
      (fun hcard ↦ hJne (Finset.eq_univ_of_card J hcard))
    exact (le_pIndex_iff.mp (le_of_eq hp.symm)).2 J hJ (Nat.le_sub_one_of_lt hJlt)

/-- When `2 ≤ Fintype.card ι`, `α` is an absolute maximal of `E` if and only if
`α ∈ E` and `pIndex E α = Fintype.card ι - 1`. -/
theorem isAbsoluteMaximal_iff_pIndex [Fintype ι] [Nonempty ι] (hcard : 2 ≤ Fintype.card ι)
    {E : Set (ι → ℤ)} {α : ι → ℤ} :
    IsAbsoluteMaximal E α ↔ α ∈ E ∧ pIndex E α = Fintype.card ι - 1 := by
  constructor
  · intro h
    exact ⟨h.1.mem, (isAbsoluteMaximal_iff_pIndex_of_isMaximalPoint h.1).mp h⟩
  · rintro ⟨hα, hp⟩
    have hmax : IsMaximalPoint E α :=
      isMaximalPoint_iff_mem_and_one_le_pIndex.mpr ⟨hα, by omega⟩
    exact (isAbsoluteMaximal_iff_pIndex_of_isMaximalPoint hmax).mpr hp

/-- A *relative maximal* point of `E` is a maximal point `α` whose open fiber `openFiber J E α`
is nonempty for every subset `J` of cardinality at least `2`. -/
def IsRelativeMaximal (E : Set (ι → ℤ)) (α : ι → ℤ) : Prop :=
  IsMaximalPoint E α ∧ ∀ J : Finset ι, 2 ≤ J.card → (openFiber J E α).Nonempty

theorem isRelativeMaximal_def (E : Set (ι → ℤ)) (α : ι → ℤ) :
    IsRelativeMaximal E α ↔
      IsMaximalPoint E α ∧ ∀ J : Finset ι, 2 ≤ J.card → (openFiber J E α).Nonempty :=
  Iff.rfl

/-- Characterization of relative maximality via membership and `(pIndex, qIndex) = (1, 2)`. -/
theorem isRelativeMaximal_iff_mem_and_pIndex_qIndex [Finite ι] [Nonempty ι]
    {E : Set (ι → ℤ)} {α : ι → ℤ} :
    IsRelativeMaximal E α ↔ α ∈ E ∧ pIndex E α = 1 ∧ qIndex E α = 2 := by
  rw [isRelativeMaximal_def, isMaximalPoint_iff_mem_and_one_le_pIndex]
  constructor
  · rintro ⟨⟨hα, hp1⟩, hrel⟩
    have hq2 : qIndex E α ≤ 2 := qIndex_le_iff.mpr ⟨by omega, fun J _ hJ ↦ hrel J hJ⟩
    have hlt := pIndex_lt_qIndex E α
    exact ⟨hα, by omega, by omega⟩
  · rintro ⟨hα, hp, hq⟩
    refine ⟨⟨hα, by omega⟩, fun J hJcard ↦ ?_⟩
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    exact (qIndex_le_iff.mp (le_of_eq hq)).2 J hJne hJcard

/-- When `2 ≤ Fintype.card ι`, `α` is a relative maximal of `E` if and only if
`pIndex E α = 1` and `qIndex E α = 2`. -/
theorem isRelativeMaximal_iff_pIndex_qIndex [Fintype ι] [Nonempty ι] (hcard : 2 ≤ Fintype.card ι)
    {E : Set (ι → ℤ)} {α : ι → ℤ} :
    IsRelativeMaximal E α ↔ pIndex E α = 1 ∧ qIndex E α = 2 := by
  rw [isRelativeMaximal_iff_mem_and_pIndex_qIndex]
  exact ⟨fun ⟨_, hp, hq⟩ ↦ ⟨hp, hq⟩, fun ⟨hp, hq⟩ ↦
    ⟨mem_iff_qIndex_le_card.mpr (by omega), hp, hq⟩⟩

/-- A maximal point `α` of `E` is *of type `(p, q)`* if `pIndex E α = p` and `qIndex E α = q`. -/
def IsMaximalOfType [Finite ι] (E : Set (ι → ℤ)) (p q : ℕ) (α : ι → ℤ) : Prop :=
  IsMaximalPoint E α ∧ pIndex E α = p ∧ qIndex E α = q

theorem isMaximalOfType_def [Finite ι] (E : Set (ι → ℤ)) (p q : ℕ) (α : ι → ℤ) :
    IsMaximalOfType E p q α ↔ IsMaximalPoint E α ∧ pIndex E α = p ∧ qIndex E α = q :=
  Iff.rfl

end PQInvariants

section Duality

variable {ι : Type*}

/-- If `E + E' ⊆ EJ` for a good value set `EJ`, then every `β ∈ E'` satisfies
`fiber E (hEJ.frobenius - β) = ∅`. -/
theorem subset_fiber_empty_of_add_subset [Finite ι] {E E' EJ : Set (ι → ℤ)}
    (hEJ : IsGoodValueSet EJ) (hadd : ∀ x ∈ E, ∀ y ∈ E', x + y ∈ EJ) :
    E' ⊆ {β : ι → ℤ | fiber E (hEJ.frobenius - β) = ∅} := by
  intro β hβ
  ext α
  simp only [Set.mem_empty_iff_false, iff_false, mem_fiber_iff, not_exists]
  intro i hα
  obtain ⟨hαE, hαi, hαgt⟩ := mem_coordOpenFiber_iff.mp hα
  have hmem : α + β ∈ fiber EJ hEJ.frobenius := mem_fiber_iff.mpr ⟨i, mem_coordOpenFiber_iff.mpr
    ⟨hadd α hαE β hβ,
      by simp only [Pi.add_apply, Pi.sub_apply] at hαi ⊢; omega,
      fun j hj ↦ by
        have := hαgt j hj; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega⟩⟩
  exact hEJ.fiber_frobenius_eq_empty.subset hmem

/-- If `E + E' ⊆ EJ` for a good value set `EJ` and `α + β = hEJ.conductor`, then
`coordClosedFiber i E α` and `coordClosedFiber i E' (β - basisVec i)` cannot both be nonempty. -/
theorem not_both_coordClosedFiber_nonempty [Finite ι] {E E' EJ : Set (ι → ℤ)}
    (hEJ : IsGoodValueSet EJ) (hadd : ∀ x ∈ E, ∀ y ∈ E', x + y ∈ EJ)
    {α β : ι → ℤ} (hαβ : α + β = hEJ.conductor) (i : ι) :
    ¬ ((coordClosedFiber i E α).Nonempty ∧
       (coordClosedFiber i E' (β - basisVec i)).Nonempty) := by
  rintro ⟨⟨θ, hθ⟩, ⟨θ', hθ'⟩⟩
  obtain ⟨hθE, hθi, hθge⟩ := mem_coordClosedFiber_iff.mp hθ
  obtain ⟨hθ'E, hθ'i, hθ'ge⟩ := mem_coordClosedFiber_iff.mp hθ'
  have hmem : θ + θ' ∈ fiber EJ hEJ.frobenius := mem_fiber_iff.mpr ⟨i, mem_coordOpenFiber_iff.mpr
    ⟨hadd θ hθE θ' hθ'E,
      by
        have hci := congrFun hαβ i
        simp only [Pi.add_apply, Pi.sub_apply, basisVec_apply_self,
          IsGoodValueSet.frobenius_apply] at hci hθ'i ⊢
        omega,
      fun j hj ↦ by
        have hcj := congrFun hαβ j
        have h1 := hθge j hj
        have h2 := hθ'ge j hj
        simp only [Pi.add_apply, Pi.sub_apply, basisVec_apply_of_ne hj, sub_zero,
          IsGoodValueSet.frobenius_apply] at hcj h2 ⊢
        omega⟩⟩
  exact hEJ.fiber_frobenius_eq_empty.subset hmem

/-- If `E + E' ⊆ EJ` with `E'` and `EJ` good value sets and complementary coordinate closed fibers
satisfy exact complementarity along `α + β = hEJ.conductor`, then
`E' = {β | fiber E (hEJ.frobenius - β) = ∅}`. -/
theorem eq_fiber_empty_of_coordClosedFiber_iff [Finite ι] [Nonempty ι] {E E' EJ : Set (ι → ℤ)}
    (hE' : IsGoodValueSet E') (hEJ : IsGoodValueSet EJ)
    (hadd : ∀ x ∈ E, ∀ y ∈ E', x + y ∈ EJ)
    (hiff : ∀ α β : ι → ℤ, α + β = hEJ.conductor → ∀ i : ι,
      coordClosedFiber i E α = ∅ ↔ (coordClosedFiber i E' (β - basisVec i)).Nonempty) :
    E' = {β : ι → ℤ | fiber E (hEJ.frobenius - β) = ∅} := by
  refine Set.Subset.antisymm (subset_fiber_empty_of_add_subset hEJ hadd) fun β hβ ↦ ?_
  refine hE'.mem_of_forall_coordClosedFiber_nonempty fun i ↦ ?_
  have hopen : coordOpenFiber i E (hEJ.frobenius - β) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact hβ.subset (mem_fiber_iff.mpr ⟨i, hx⟩)
  rw [coordOpenFiber_eq_coordClosedFiber] at hopen
  have hsum : (hEJ.frobenius - β + 1 - basisVec i) + (β + basisVec i) = hEJ.conductor := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply, IsGoodValueSet.frobenius_apply]
    omega
  have hne := (hiff _ _ hsum i).mp hopen
  simpa [add_sub_cancel_right] using hne

/-- Conversely, if `E' = {γ | fiber E (hEJ.frobenius - γ) = ∅}` for good value sets `E` and `EJ`,
then whenever `α + β = hEJ.conductor` and `coordClosedFiber i E' (β - basisVec i) = ∅`,
the complementary fiber `coordClosedFiber i E α` is nonempty. -/
theorem coordClosedFiber_nonempty_of_eq_fiber_empty [Finite ι] {E E' EJ : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) (hEJ : IsGoodValueSet EJ)
    (heq : E' = {γ : ι → ℤ | fiber E (hEJ.frobenius - γ) = ∅})
    {α β : ι → ℤ} (hαβ : α + β = hEJ.conductor) (i : ι)
    (h : coordClosedFiber i E' (β - basisVec i) = ∅) :
    (coordClosedFiber i E α).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  obtain ⟨u, hui, hult, hufiber⟩ := hE.exists_coord_eq_and_lt_and_fiber_eq_empty i hempty
  let γ : ι → ℤ := hEJ.frobenius - u
  have hγE' : γ ∈ E' := by
    rw [heq]
    change fiber E (hEJ.frobenius - (hEJ.frobenius - u)) = ∅
    simpa [sub_sub_cancel] using hufiber
  have hγmem : γ ∈ coordClosedFiber i E' (β - basisVec i) := mem_coordClosedFiber_iff.mpr
    ⟨hγE',
      by
        have hci := congrFun hαβ i
        simp only [γ, Pi.sub_apply, Pi.add_apply, basisVec_apply_self,
          IsGoodValueSet.frobenius_apply] at hci ⊢
        omega,
      fun j hj ↦ by
        have hcj := congrFun hαβ j
        have hlt := hult j hj
        simp only [γ, Pi.sub_apply, Pi.add_apply, basisVec_apply_of_ne hj, sub_zero,
          IsGoodValueSet.frobenius_apply] at hcj ⊢
        omega⟩
  exact h.subset hγmem

/-- Universal combinatorial lower bound `Fintype.card ι ≤ pIndex E α + qIndex E' (f(EJ) - α) - 1`
whenever `E + E' ⊆ EJ` for a good value set `EJ`. -/
theorem card_le_pIndex_add_qIndex_sub_one [Fintype ι] {E E' EJ : Set (ι → ℤ)}
    (hEJ : IsGoodValueSet EJ) (hadd : ∀ x ∈ E, ∀ y ∈ E', x + y ∈ EJ) (α : ι → ℤ) :
    Fintype.card ι ≤ pIndex E α + qIndex E' (hEJ.frobenius - α) - 1 := by
  classical
  set r := Fintype.card ι
  set q := qIndex E' (hEJ.frobenius - α)
  have hq1 : 1 ≤ q := one_le_qIndex E' (hEJ.frobenius - α)
  have hqr : q ≤ r + 1 := qIndex_le_card_add_one E' (hEJ.frobenius - α)
  set n := r + 1 - q
  have hn_le : n ≤ pIndex E α := by
    rw [le_pIndex_iff]
    refine ⟨by omega, fun J hJ hJcard ↦ ?_⟩
    obtain ⟨i, hiJ⟩ := hJ
    let K : Finset ι := insert i Jᶜ
    have hiJc : i ∉ Jᶜ := by simp [hiJ]
    have hKcard : q ≤ K.card := by
      have hcardK : K.card = Jᶜ.card + 1 := Finset.card_insert_of_notMem hiJc
      have hcardJc : Jᶜ.card = r - J.card := Finset.card_compl J
      have hJr : J.card ≤ r := Finset.card_le_univ J
      omega
    have hKopen : (openFiber K E' (hEJ.frobenius - α)).Nonempty :=
      (qIndex_le_iff.mp le_rfl).2 K (Finset.insert_nonempty i Jᶜ) hKcard
    rw [openFiber_eq_iInter_coordClosedFiber (Finset.insert_nonempty i Jᶜ)] at hKopen
    obtain ⟨θ, hθ⟩ := hKopen
    have hθi : θ ∈ coordClosedFiber i E' (hEJ.frobenius - α + indicatorVec Kᶜ) :=
      (Set.mem_iInter₂.mp hθ) i (Finset.mem_insert_self i Jᶜ)
    have hvec : hEJ.frobenius - α + indicatorVec Kᶜ =
        (hEJ.conductor - (α + indicatorVec Jᶜ)) - basisVec i := by
      ext k
      simp only [Pi.add_apply, Pi.sub_apply, IsGoodValueSet.frobenius_apply]
      by_cases hki : k = i
      · subst hki
        have hkKc : k ∉ Kᶜ := by simp [K]
        have hkJc : k ∉ Jᶜ := by simp [hiJ]
        simp [hkKc, hkJc]; omega
      · by_cases hkJ : k ∈ J
        · have hkKc : k ∈ Kᶜ := by simp [K, hki, hkJ]
          have hkJc : k ∉ Jᶜ := by simp [hkJ]
          simp [hkKc, hkJc, basisVec_apply_of_ne hki]; omega
        · have hkKc : k ∉ Kᶜ := by simp [K, hkJ]
          have hkJc : k ∈ Jᶜ := by simp [hkJ]
          simp [hkKc, hkJc, basisVec_apply_of_ne hki]; omega
    rw [hvec] at hθi
    have hsum : (α + indicatorVec Jᶜ) + (hEJ.conductor - (α + indicatorVec Jᶜ)) = hEJ.conductor :=
      add_sub_cancel _ _
    have hnotboth := not_both_coordClosedFiber_nonempty hEJ hadd hsum i
    have hempty_i : coordClosedFiber i E (α + indicatorVec Jᶜ) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      exact fun hne ↦ hnotboth ⟨hne, ⟨θ, hθi⟩⟩
    rw [openFiber_eq_iInter_coordClosedFiber ⟨i, hiJ⟩]
    exact Set.eq_empty_of_subset (fun _ hx ↦ Set.mem_iInter₂.mp hx i hiJ) hempty_i
  omega

/-- Equality `pIndex E α + qIndex E' (f(EJ) - α) - 1 = Fintype.card ι` holds when complementary
coordinate closed fibers satisfy exact complementarity along `γ + δ = hEJ.conductor`. -/
theorem pIndex_add_qIndex_sub_one_eq_card_of_coordClosedFiber_iff [Fintype ι]
    {E E' EJ : Set (ι → ℤ)} (hE' : IsGoodValueSet E') (hEJ : IsGoodValueSet EJ)
    (hadd : ∀ x ∈ E, ∀ y ∈ E', x + y ∈ EJ)
    (hiff : ∀ γ δ : ι → ℤ, γ + δ = hEJ.conductor → ∀ i : ι,
      coordClosedFiber i E γ = ∅ ↔ (coordClosedFiber i E' (δ - basisVec i)).Nonempty)
    (α : ι → ℤ) :
    pIndex E α + qIndex E' (hEJ.frobenius - α) - 1 = Fintype.card ι := by
  classical
  have hge := card_le_pIndex_add_qIndex_sub_one hEJ hadd α
  set r := Fintype.card ι
  set q := qIndex E' (hEJ.frobenius - α)
  have hq1 : 1 ≤ q := one_le_qIndex E' (hEJ.frobenius - α)
  have hqr : q ≤ r + 1 := qIndex_le_card_add_one E' (hEJ.frobenius - α)
  set n := r + 1 - q
  suffices hp_le : pIndex E α ≤ n by omega
  by_contra hgt
  push Not at hgt
  have hnp : n + 1 ≤ pIndex E α := hgt
  have hnr : n + 1 ≤ r := le_trans hnp (pIndex_le_card E α)
  have hclosed_empty : ∀ J : Finset ι, J.card ≤ n + 1 → ∀ i ∈ J,
      coordClosedFiber i E (α + indicatorVec Jᶜ) = ∅ := by
    intro J hJcard i hiJ
    ext θ
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hθ
    obtain ⟨hθE, hθi, hθge⟩ := mem_coordClosedFiber_iff.mp hθ
    let J' : Finset ι := J.filter fun j ↦ θ j = α j
    have hiJ' : i ∈ J' := by
      refine Finset.mem_filter.mpr ⟨hiJ, ?_⟩
      simpa [show i ∉ Jᶜ by simp [hiJ]] using hθi
    have hJ'card : J'.card ≤ pIndex E α :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ J)) (le_trans hJcard hnp)
    have hθopen : θ ∈ openFiber J' E α := mem_openFiber_iff.mpr
      ⟨hθE, fun j hj ↦ (Finset.mem_filter.mp hj).2, fun j hj ↦ by
        by_cases hjJ : j ∈ J
        · have hne : θ j ≠ α j := fun heq ↦ hj (Finset.mem_filter.mpr ⟨hjJ, heq⟩)
          have hji : j ≠ i := fun h ↦ hj (h ▸ hiJ')
          have hjJc : j ∉ Jᶜ := by simp [hjJ]
          have hle := hθge j hji
          rw [Pi.add_apply, indicatorVec_apply_of_notMem hjJc, add_zero] at hle
          exact lt_of_le_of_ne hle hne.symm
        · have hji : j ≠ i := fun h ↦ hjJ (h ▸ hiJ)
          have hjJc : j ∈ Jᶜ := by simp [hjJ]
          have hle := hθge j hji
          rw [Pi.add_apply, indicatorVec_apply_of_mem hjJc] at hle
          omega⟩
    exact ((le_pIndex_iff.mp le_rfl).2 J' ⟨i, hiJ'⟩ hJ'card).subset hθopen
  have hq_le : q ≤ r - n := by
    rw [qIndex_le_iff]
    refine ⟨by omega, fun K hK hKcard ↦ ?_⟩
    refine hE'.openFiber_nonempty_of_forall_coordClosedFiber_nonempty hK fun i hiK ↦ ?_
    let J : Finset ι := insert i Kᶜ
    have hiKc : i ∉ Kᶜ := by simp [hiK]
    have hJcard : J.card ≤ n + 1 := by
      have h1 : J.card = Kᶜ.card + 1 := Finset.card_insert_of_notMem hiKc
      have h2 : Kᶜ.card = r - K.card := Finset.card_compl K
      have h3 : K.card ≤ r := Finset.card_le_univ K
      omega
    have hempty := hclosed_empty J hJcard i (Finset.mem_insert_self i Kᶜ)
    have hne := (hiff (α + indicatorVec Jᶜ) (hEJ.conductor - (α + indicatorVec Jᶜ))
      (add_sub_cancel _ _) i).mp hempty
    have hvec : (hEJ.conductor - (α + indicatorVec Jᶜ)) - basisVec i =
        hEJ.frobenius - α + indicatorVec Kᶜ := by
      ext k
      simp only [Pi.add_apply, Pi.sub_apply, IsGoodValueSet.frobenius_apply]
      by_cases hki : k = i
      · subst hki
        have hkJc : k ∉ Jᶜ := by simp [J]
        have hkKc : k ∉ Kᶜ := by simp [hiK]
        simp [hkJc, hkKc]; omega
      · by_cases hkK : k ∈ K
        · have hkJc : k ∈ Jᶜ := by simp [J, hki, hkK]
          have hkKc : k ∉ Kᶜ := by simp [hkK]
          simp [hkJc, hkKc, basisVec_apply_of_ne hki]; omega
        · have hkJc : k ∉ Jᶜ := by simp [J, hkK]
          have hkKc : k ∈ Kᶜ := by simp [hkK]
          simp [hkJc, hkKc, basisVec_apply_of_ne hki]; omega
    exact hvec ▸ hne
  omega

/-- If `pIndex E γ + qIndex E' (f(EJ) - γ) - 1 = Fintype.card ι` for all `γ : ι → ℤ`, then
empty coordinate closed fibers of `E` force nonemptiness of the complementary coordinate closed
fibers of `E'`. -/
theorem coordClosedFiber_nonempty_of_pIndex_add_qIndex_eq_card [Fintype ι] [Nonempty ι]
    {E E' EJ : Set (ι → ℤ)} (hE : IsGoodValueSet E) (hEJ : IsGoodValueSet EJ)
    (hρ : ∀ γ : ι → ℤ, pIndex E γ + qIndex E' (hEJ.frobenius - γ) - 1 = Fintype.card ι)
    {α β : ι → ℤ} (hαβ : α + β = hEJ.conductor) (i : ι)
    (hempty : coordClosedFiber i E α = ∅) :
    (coordClosedFiber i E' (β - basisVec i)).Nonempty := by
  obtain ⟨γ, hγi, hγlt, hγfiber⟩ := hE.exists_coord_eq_and_lt_and_fiber_eq_empty i hempty
  have hp1 : 1 ≤ pIndex E γ := by
    rw [le_pIndex_iff]
    refine ⟨Fintype.card_pos, fun J hJ hJcard ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hJcard (Finset.Nonempty.card_pos hJ))
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact hγfiber.subset (mem_fiber_iff.mpr ⟨k, hx⟩)
  have hqle : qIndex E' (hEJ.frobenius - γ) ≤ Fintype.card ι := by
    have := hρ γ; omega
  have hmemE' : hEJ.frobenius - γ ∈ E' := mem_iff_qIndex_le_card.mpr hqle
  refine ⟨hEJ.frobenius - γ, mem_coordClosedFiber_iff.mpr ⟨hmemE', ?_, fun j hj ↦ ?_⟩⟩
  · have hci := congrFun hαβ i
    simp only [Pi.sub_apply, Pi.add_apply, basisVec_apply_self,
      IsGoodValueSet.frobenius_apply] at hci ⊢
    omega
  · have hcj := congrFun hαβ j
    have hlt := hγlt j hj
    simp only [Pi.sub_apply, Pi.add_apply, basisVec_apply_of_ne hj, sub_zero,
      IsGoodValueSet.frobenius_apply] at hcj ⊢
    omega

/-- If `E + E' ⊆ EJ` for a good value set `EJ`, `α ∈ E`, and `hEJ.frobenius - α ∈ E'`, then
`hEJ.frobenius - α` is a maximal point of `E'`. -/
theorem isMaximalPoint_of_add_subset [Finite ι] {E E' EJ : Set (ι → ℤ)}
    (hEJ : IsGoodValueSet EJ) (hadd : ∀ x ∈ E, ∀ y ∈ E', x + y ∈ EJ)
    {α : ι → ℤ} (hα : α ∈ E) (hβ : hEJ.frobenius - α ∈ E') :
    IsMaximalPoint E' (hEJ.frobenius - α) :=
  ⟨hβ, subset_fiber_empty_of_add_subset hEJ (fun x hx y hy ↦ add_comm x y ▸ hadd y hy x hx) hα⟩

end Duality

section Witnesses

/-- `0` is a maximal point of `twoBranchSemigroup`. -/
theorem isMaximalPoint_zero_twoBranchSemigroup :
    IsMaximalPoint twoBranchSemigroup 0 := by
  refine ⟨Or.inl rfl, ?_⟩
  ext x
  simp only [Set.mem_empty_iff_false, iff_false, mem_fiber_iff, not_exists]
  intro i hx
  obtain ⟨hxS, hxi, hxgt⟩ := mem_coordOpenFiber_iff.mp hx
  rcases mem_twoBranchSemigroup_iff.mp hxS with rfl | hxge
  · have hne : (if i = 0 then (1 : Fin 2) else 0) ≠ i := by
      cases i using Fin.cases with
      | zero => decide
      | succ j => cases j using Fin.cases with | zero => decide | succ k => exact k.elim0
    have := hxgt _ hne
    simp at this
  · have := hxge i; simp only [Pi.zero_apply] at hxi; omega

/-- `(2, 2)` is not a maximal point of `twoBranchSemigroup`. -/
theorem not_isMaximalPoint_two_twoBranchSemigroup :
    ¬ IsMaximalPoint twoBranchSemigroup (fun _ ↦ 2) := by
  intro hmax
  let β : Fin 2 → ℤ := fun j ↦ if j = 0 then 2 else 3
  have hβS : β ∈ twoBranchSemigroup := mem_twoBranchSemigroup_iff.mpr
    (Or.inr fun j ↦ by dsimp [β]; split_ifs <;> omega)
  have hβfib : β ∈ fiber twoBranchSemigroup (fun _ ↦ 2) :=
    mem_fiber_iff.mpr ⟨0, mem_coordOpenFiber_iff.mpr
      ⟨hβS, by simp [β], fun j hj ↦ by simp [β, hj]⟩⟩
  exact hmax.fiber_eq_empty.subset hβfib

/-- `pIndex twoBranchSemigroup 0 = 1`. -/
theorem pIndex_zero_twoBranchSemigroup :
    pIndex twoBranchSemigroup 0 = 1 := by
  have hp1 : 1 ≤ pIndex twoBranchSemigroup 0 :=
    (isMaximalPoint_iff_mem_and_one_le_pIndex.mp isMaximalPoint_zero_twoBranchSemigroup).2
  have hlt : pIndex twoBranchSemigroup 0 < 2 := by
    have := pIndex_lt_qIndex twoBranchSemigroup 0
    have := mem_iff_qIndex_le_card.mp isMaximalPoint_zero_twoBranchSemigroup.mem
    simp only [Fintype.card_fin] at this
    omega
  omega

/-- `qIndex twoBranchSemigroup 0 = 2`. -/
theorem qIndex_zero_twoBranchSemigroup :
    qIndex twoBranchSemigroup 0 = 2 := by
  have h1 := pIndex_lt_qIndex twoBranchSemigroup 0
  have h2 := mem_iff_qIndex_le_card.mp isMaximalPoint_zero_twoBranchSemigroup.mem
  rw [pIndex_zero_twoBranchSemigroup] at h1
  simp only [Fintype.card_fin] at h2
  omega

/-- `0` is an absolute maximal point of `twoBranchSemigroup`. -/
theorem isAbsoluteMaximal_zero_twoBranchSemigroup :
    IsAbsoluteMaximal twoBranchSemigroup 0 :=
  (isAbsoluteMaximal_iff_pIndex_of_isMaximalPoint
    isMaximalPoint_zero_twoBranchSemigroup).mpr (by simp [pIndex_zero_twoBranchSemigroup])

/-- `0` is a relative maximal point of `twoBranchSemigroup`. -/
theorem isRelativeMaximal_zero_twoBranchSemigroup :
    IsRelativeMaximal twoBranchSemigroup 0 :=
  (isRelativeMaximal_iff_pIndex_qIndex (by simp)).mpr
    ⟨pIndex_zero_twoBranchSemigroup, qIndex_zero_twoBranchSemigroup⟩

/-- `0` is a maximal point of type `(1, 2)` in `twoBranchSemigroup`. -/
theorem isMaximalOfType_zero_twoBranchSemigroup :
    IsMaximalOfType twoBranchSemigroup 1 2 0 :=
  ⟨isMaximalPoint_zero_twoBranchSemigroup, pIndex_zero_twoBranchSemigroup,
    qIndex_zero_twoBranchSemigroup⟩

/-- Concrete three-branch good semigroup `{(0, 0, 0)} ∪ {x : Fin 3 → ℤ | ∀ i, 2 ≤ x i}`
separating absolute maximal points from relative maximal points. -/
def threeBranchSemigroup : Set (Fin 3 → ℤ) :=
  {x | x = 0 ∨ ∀ i, 2 ≤ x i}

theorem mem_threeBranchSemigroup_iff {x : Fin 3 → ℤ} :
    x ∈ threeBranchSemigroup ↔ x = 0 ∨ ∀ i, 2 ≤ x i := Iff.rfl

/-- `0` is an absolute maximal point of `threeBranchSemigroup`. -/
theorem isAbsoluteMaximal_zero_threeBranchSemigroup :
    IsAbsoluteMaximal threeBranchSemigroup 0 := by
  have hopen_empty : ∀ J : Finset (Fin 3), J.Nonempty → J ≠ Finset.univ →
      openFiber J threeBranchSemigroup 0 = ∅ := by
    intro J hJ hJne
    obtain ⟨i, hiJ⟩ := hJ
    obtain ⟨j, hjJ⟩ : ∃ j : Fin 3, j ∉ J := by
      by_contra hall; push Not at hall
      exact hJne (Finset.eq_univ_of_forall hall)
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨hxS, hxeq, hxgt⟩ := mem_openFiber_iff.mp hx
    rcases mem_threeBranchSemigroup_iff.mp hxS with rfl | hxge
    · have := hxgt j hjJ; simp at this
    · have := hxge i; have := hxeq i hiJ; simp only [Pi.zero_apply] at this; omega
  have hmax : IsMaximalPoint threeBranchSemigroup 0 := by
    refine ⟨Or.inl rfl, ?_⟩
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, mem_fiber_iff, not_exists]
    intro i hx
    have hne : ({i} : Finset (Fin 3)) ≠ Finset.univ := by
      intro heq
      have := congrArg Finset.card heq
      simp at this
    exact (hopen_empty {i} (Finset.singleton_nonempty i) hne).subset hx
  exact ⟨hmax, hopen_empty⟩

/-- `0` is not a relative maximal point of `threeBranchSemigroup`, showing that absolute
maximality does not imply relative maximality in dimension `3`. -/
theorem not_isRelativeMaximal_zero_threeBranchSemigroup :
    ¬ IsRelativeMaximal threeBranchSemigroup 0 := by
  intro hrel
  have hp : pIndex threeBranchSemigroup 0 = 2 :=
    (isAbsoluteMaximal_iff_pIndex_of_isMaximalPoint
      isAbsoluteMaximal_zero_threeBranchSemigroup.1).mp
      isAbsoluteMaximal_zero_threeBranchSemigroup
  have hp1 : pIndex threeBranchSemigroup 0 = 1 :=
    ((isRelativeMaximal_iff_pIndex_qIndex (by simp)).mp hrel).1
  omega

end Witnesses

end GoodSemigroup
