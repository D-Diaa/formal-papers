module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Antichain
public import Mathlib.Order.Minimal

import Mathlib.Data.Set.Finite.Basic

/-!
# Hypergraph Blocker Duality, Involution, and Lehman's Two-Coloring Characterization

This module develops the combinatorial duality of hypergraph blockers (minimal hitting sets /
clutters) due to Lehman:

1. **Hitting sets, blocker, and refinement preorder**: for a family `F : Set (Set α)`, a subset
   `T : Set α` is a hitting set (`Set.IsHittingSet F T`) if `T` meets every `A ∈ F`. The blocker
   `Set.blocker F` consists of all inclusion-minimal hitting sets of `F`, and is always an
   antichain under `⊆`. Every family on a finite ground set satisfies `Set.HasMinimalHittingSets`
   (every hitting set contains a minimal hitting set). We also define the refinement preorder
   `Set.Refines F H` (`∀ A ∈ F, ∃ B ∈ H, B ⊆ A`).
2. **Blocker involution**: whenever `F` is an antichain admitting minimal hitting sets (in
   particular, for every antichain on a finite ground set), `Set.blocker (Set.blocker F) = F`.
3. **Lehman's two-coloring exclusive-or characterization**: for an antichain `H` and a family `F`
   admitting minimal hitting sets, `H = Set.blocker F` if and only if for every two-coloring
   `c : α → Bool`, exclusively either some `A ∈ F` is monochromatic `true` or some `B ∈ H` is
   monochromatic `false`.
4. **Refinement order-reversal**: on antichains admitting minimal hitting sets (and unconditionally
   on antichains over a finite ground set), `Set.Refines F H ↔ Set.Refines (blocker H) (blocker F)`.
5. **Concrete witnesses on `Fin 3`**: for the path clutter `F = {{0, 1}, {1, 2}}`, explicit
   verification of `blocker F = {{1}, {0, 2}}` together with positive and negative witnesses for
   `IsHittingSet`, `blocker`, and `Refines`.

## Main declarations

* `Set.IsHittingSet`, `Set.isHittingSet_def`, `Set.isHittingSet_iff`: hitting sets (transversals)
  of a set family.
* `Set.blocker`, `Set.blocker_def`, `Set.mem_blocker_iff`, `Set.isAntichain_blocker`: the family
  of inclusion-minimal hitting sets and its antichain property.
* `Set.HasMinimalHittingSets`, `Set.hasMinimalHittingSets_def`, `Set.hasMinimalHittingSets_iff`,
  `Set.HasMinimalHittingSets.of_finite`, `Set.exists_not_hasMinimalHittingSets_nat`:
  minimal-hitting-set existence, automatic satisfaction on finite ground sets, and an infinite
  counterexample on `ℕ`.
* `Set.Refines`, `Set.refines_def`, `Set.refines_iff`, `Set.Refines.refl`, `Set.Refines.trans`:
  the refinement preorder on set families.
* `Set.isHittingSet_blocker_iff`, `Set.blocker_blocker`, `Set.blocker_blocker_of_finite`: hitting
  sets of the blocker and the blocker involution `b(b(F)) = F`.
* `Set.xor_exists_forall_eq_true_exists_mem_blocker`, `Set.eq_blocker_iff_forall_two_coloring`,
  `Set.eq_blocker_iff_forall_two_coloring_of_finite`: Lehman's exclusive-or two-coloring
  characterization of the blocker.
* `Set.Refines.blocker_anti`, `Set.blocker_refines_blocker_iff`,
  `Set.blocker_refines_blocker_iff_of_finite`: order-reversing duality of the blocker under
  refinement.

## Source correspondence

* `def:add_blocker`: `Set.IsHittingSet`, `Set.isHittingSet_def`, `Set.isHittingSet_iff`,
  `Set.IsHittingSet.mono`, `Set.blocker`, `Set.blocker_def`, `Set.mem_blocker_iff`,
  `Set.HasMinimalHittingSets`, `Set.hasMinimalHittingSets_def`, `Set.hasMinimalHittingSets_iff`,
  `Set.Refines`, `Set.refines_def`, `Set.refines_iff`, `Set.Refines.refl`, `Set.Refines.trans`
* `thm:add_blocker_duality`: `Set.isAntichain_blocker`, `Set.HasMinimalHittingSets.of_finite`,
  `Set.isHittingSet_blocker_iff`, `Set.xor_exists_forall_eq_true_exists_mem_blocker`,
  `Set.blocker_blocker`, `Set.blocker_blocker_of_finite`,
  `Set.eq_blocker_iff_forall_two_coloring`, `Set.eq_blocker_iff_forall_two_coloring_of_finite`,
  `Set.Refines.blocker_anti`, `Set.blocker_refines_blocker_iff`,
  `Set.blocker_refines_blocker_iff_of_finite`, `Set.exists_isHittingSet_and_not_fin_three`,
  `Set.blocker_pair_fin_three`, `Set.exists_refines_and_not_fin_three`,
  `Set.exists_not_hasMinimalHittingSets_nat`
-/

@[expose] public section

namespace Set

section Definitions

variable {α : Type*}

/-- A subset `T : Set α` is a *hitting set* (or *transversal*) of a set family `F : Set (Set α)`
if `T` intersects every member `A ∈ F`. -/
def IsHittingSet (F : Set (Set α)) (T : Set α) : Prop :=
  ∀ A ∈ F, (A ∩ T).Nonempty

/-- Definitional unfolding of `Set.IsHittingSet`. -/
theorem isHittingSet_def (F : Set (Set α)) (T : Set α) :
    IsHittingSet F T = (∀ A ∈ F, (A ∩ T).Nonempty) :=
  rfl

/-- Logical characterization of `Set.IsHittingSet`. -/
@[simp, grind =]
theorem isHittingSet_iff {F : Set (Set α)} {T : Set α} :
    IsHittingSet F T ↔ ∀ A ∈ F, (A ∩ T).Nonempty :=
  Iff.rfl

/-- Any superset of a hitting set of `F` is again a hitting set of `F`. -/
theorem IsHittingSet.mono {F : Set (Set α)} {S T : Set α}
    (hS : IsHittingSet F S) (hST : S ⊆ T) : IsHittingSet F T :=
  fun A hA ↦ (hS A hA).mono (inter_subset_inter_right A hST)

/-- Every subset of `α` is a hitting set of the empty family. -/
theorem isHittingSet_empty (T : Set α) : IsHittingSet (∅ : Set (Set α)) T :=
  fun _ hA ↦ hA.elim

/-- If `∅ ∈ F`, then `F` admits no hitting set. -/
theorem not_isHittingSet_of_empty_mem {F : Set (Set α)} (h : ∅ ∈ F) (T : Set α) :
    ¬ IsHittingSet F T :=
  fun hT ↦ by simpa using hT ∅ h

/-- The *blocker* `Set.blocker F` of a set family `F : Set (Set α)` is the family of
inclusion-minimal hitting sets of `F`. -/
def blocker (F : Set (Set α)) : Set (Set α) :=
  {H : Set α | Minimal (IsHittingSet F) H}

/-- Definitional unfolding of `Set.blocker`. -/
theorem blocker_def (F : Set (Set α)) :
    blocker F = {H : Set α | Minimal (IsHittingSet F) H} :=
  rfl

/-- Membership characterization for `Set.blocker`. -/
@[simp, grind =]
theorem mem_blocker_iff {F : Set (Set α)} {H : Set α} :
    H ∈ blocker F ↔ Minimal (IsHittingSet F) H :=
  Iff.rfl

/-- The blocker of any set family is an antichain under set inclusion. -/
theorem isAntichain_blocker (F : Set (Set α)) : IsAntichain (· ⊆ ·) (blocker F) := by
  intro H₁ h₁ H₂ h₂ hne hsub
  exact hne (Set.Subset.antisymm hsub (h₂.2 h₁.1 hsub))

/-- The blocker of the empty family is the singleton `{∅}`. -/
@[simp, grind =]
theorem blocker_empty : blocker (∅ : Set (Set α)) = {∅} := by
  ext H
  simp only [mem_blocker_iff, mem_singleton_iff, Minimal, isHittingSet_empty, true_and]
  exact ⟨fun h ↦ Set.subset_empty_iff.mp (h trivial (empty_subset H)),
    fun h _ _ _ ↦ h ▸ empty_subset _⟩

/-- If `∅ ∈ F`, then `blocker F = ∅`. -/
theorem blocker_eq_empty_of_empty_mem {F : Set (Set α)} (h : ∅ ∈ F) : blocker F = ∅ := by
  ext H
  simp only [mem_blocker_iff, mem_empty_iff_false, iff_false]
  exact fun hH ↦ not_isHittingSet_of_empty_mem h H hH.1

/-- A set family `F` *admits minimal hitting sets* if every hitting set of `F` contains an
inclusion-minimal hitting set in `blocker F`. -/
def HasMinimalHittingSets (F : Set (Set α)) : Prop :=
  ∀ T : Set α, IsHittingSet F T → ∃ H ∈ blocker F, H ⊆ T

/-- Definitional unfolding of `Set.HasMinimalHittingSets`. -/
theorem hasMinimalHittingSets_def (F : Set (Set α)) :
    HasMinimalHittingSets F = (∀ T : Set α, IsHittingSet F T → ∃ H ∈ blocker F, H ⊆ T) :=
  rfl

/-- Logical characterization of `Set.HasMinimalHittingSets`. -/
@[simp, grind =]
theorem hasMinimalHittingSets_iff {F : Set (Set α)} :
    HasMinimalHittingSets F ↔ ∀ T : Set α, IsHittingSet F T → ∃ H ∈ blocker F, H ⊆ T :=
  Iff.rfl

/-- Every set family on a finite ground type admits minimal hitting sets. -/
theorem HasMinimalHittingSets.of_finite [Finite α] (F : Set (Set α)) :
    HasMinimalHittingSets F := by
  classical
  intro T hT
  let P : ℕ → Prop := fun n ↦
    ∃ B : Finset α, B.card = n ∧ IsHittingSet F (B : Set α) ∧ (B : Set α) ⊆ T
  have hP : ∃ n, P n := ⟨T.toFinite.toFinset.card, T.toFinite.toFinset, rfl,
    by simpa using hT, by simp⟩
  obtain ⟨B, hB_card, hB_hit, hB_sub⟩ := Nat.find_spec hP
  refine ⟨(B : Set α), ⟨hB_hit, fun H hH hHB ↦ ?_⟩, hB_sub⟩
  have hH_fin : H.Finite := Set.toFinite H
  have hH_le : Nat.find hP ≤ hH_fin.toFinset.card :=
    Nat.find_min' hP ⟨hH_fin.toFinset, rfl, by simpa using hH, by simpa using hHB.trans hB_sub⟩
  have hsub_fin : hH_fin.toFinset ⊆ B := fun x hx ↦ hHB (hH_fin.mem_toFinset.mp hx)
  have heq : hH_fin.toFinset = B := Finset.eq_of_subset_of_card_le hsub_fin (hB_card ▸ hH_le)
  intro x hx
  have hx' : x ∈ hH_fin.toFinset := heq ▸ hx
  exact hH_fin.mem_toFinset.mp hx'

/-- The *refinement preorder* on set families: `Set.Refines F H` holds when every member of `F`
contains some member of `H`. -/
def Refines (F H : Set (Set α)) : Prop :=
  ∀ A ∈ F, ∃ B ∈ H, B ⊆ A

/-- Definitional unfolding of `Set.Refines`. -/
theorem refines_def (F H : Set (Set α)) :
    Refines F H = (∀ A ∈ F, ∃ B ∈ H, B ⊆ A) :=
  rfl

/-- Logical characterization of `Set.Refines`. -/
@[simp, grind =]
theorem refines_iff {F H : Set (Set α)} :
    Refines F H ↔ ∀ A ∈ F, ∃ B ∈ H, B ⊆ A :=
  Iff.rfl

/-- Refinement is reflexive. -/
theorem Refines.refl (F : Set (Set α)) : Refines F F :=
  fun A hA ↦ ⟨A, hA, Subset.rfl⟩

/-- Refinement is transitive. -/
theorem Refines.trans {F G H : Set (Set α)} (hFG : Refines F G) (hGH : Refines G H) :
    Refines F H := by
  intro A hA
  obtain ⟨B, hB, hBA⟩ := hFG A hA
  obtain ⟨C, hC, hCB⟩ := hGH B hB
  exact ⟨C, hC, hCB.trans hBA⟩

end Definitions

section Duality

variable {α : Type*}

/-- If `F` admits minimal hitting sets, then a subset `T` hits `blocker F` if and only if `T`
contains some member of `F`. -/
theorem isHittingSet_blocker_iff {F : Set (Set α)} (hF : HasMinimalHittingSets F) {T : Set α} :
    IsHittingSet (blocker F) T ↔ ∃ A ∈ F, A ⊆ T := by
  constructor
  · intro hT
    by_contra hno
    push Not at hno
    have hcomp : IsHittingSet F Tᶜ := by
      intro A hA
      obtain ⟨x, hxA, hxT⟩ := Set.not_subset.mp (hno A hA)
      exact ⟨x, hxA, hxT⟩
    obtain ⟨H, hH, hHTc⟩ := hF Tᶜ hcomp
    obtain ⟨x, hxH, hxT⟩ := hT H hH
    exact hHTc hxH hxT
  · rintro ⟨A, hA, hAT⟩ H hH
    obtain ⟨x, hxA, hxH⟩ := hH.1 A hA
    exact ⟨x, hxH, hAT hxA⟩

private theorem minimal_exists_subset_iff {F : Set (Set α)} (hanti : IsAntichain (· ⊆ ·) F)
    {A : Set α} :
    Minimal (fun T : Set α ↦ ∃ E ∈ F, E ⊆ T) A ↔ A ∈ F := by
  constructor
  · rintro ⟨⟨E, hE, hEA⟩, hmin⟩
    have hAE : A ⊆ E := hmin ⟨E, hE, Subset.rfl⟩ hEA
    exact Set.Subset.antisymm hEA hAE ▸ hE
  · intro hA
    refine ⟨⟨A, hA, Subset.rfl⟩, ?_⟩
    rintro T ⟨E, hE, hET⟩ hTA
    have hEA : E ⊆ A := hET.trans hTA
    have heq : E = A := hanti.eq hE hA hEA
    exact heq ▸ hET

/-- **Blocker involution**: if `F` is an antichain admitting minimal hitting sets, then
`blocker (blocker F) = F`. -/
theorem blocker_blocker {F : Set (Set α)} (hanti : IsAntichain (· ⊆ ·) F)
    (hF : HasMinimalHittingSets F) :
    blocker (blocker F) = F := by
  ext A
  rw [mem_blocker_iff]
  have hpred : IsHittingSet (blocker F) = fun T ↦ ∃ E ∈ F, E ⊆ T := by
    ext T
    exact isHittingSet_blocker_iff hF
  rw [hpred]
  exact minimal_exists_subset_iff hanti

/-- **Finite blocker involution**: on a finite ground type, `blocker (blocker F) = F` for every
antichain `F`. -/
theorem blocker_blocker_of_finite [Finite α] {F : Set (Set α)} (hanti : IsAntichain (· ⊆ ·) F) :
    blocker (blocker F) = F :=
  blocker_blocker hanti (HasMinimalHittingSets.of_finite F)

/-- **Two-coloring exclusive-or dichotomy for a family and its blocker**: if `F` admits minimal
hitting sets, then for every two-coloring `c : α → Bool`, exclusively either some `A ∈ F` is
monochromatic `true` or some `H ∈ blocker F` is monochromatic `false`. -/
theorem xor_exists_forall_eq_true_exists_mem_blocker {F : Set (Set α)}
    (hF : HasMinimalHittingSets F) (c : α → Bool) :
    Xor (∃ A ∈ F, ∀ x ∈ A, c x = true) (∃ H ∈ blocker F, ∀ x ∈ H, c x = false) := by
  by_cases hred : ∃ A ∈ F, ∀ x ∈ A, c x = true
  · refine Or.inl ⟨hred, ?_⟩
    rintro ⟨H, hH, hblue⟩
    obtain ⟨A, hA, hAred⟩ := hred
    obtain ⟨x, hxA, hxH⟩ := hH.1 A hA
    have ht := hAred x hxA
    have hf := hblue x hxH
    simp [ht] at hf
  · refine Or.inr ⟨?_, hred⟩
    have hhit : IsHittingSet F {x : α | c x = false} := by
      intro A hA
      by_contra hempty
      apply hred
      refine ⟨A, hA, fun x hxA ↦ ?_⟩
      cases hcx : c x with
      | true => rfl
      | false =>
        exfalso
        exact hempty ⟨x, hxA, hcx⟩
    obtain ⟨H, hH, hHsub⟩ := hF _ hhit
    exact ⟨H, hH, fun x hxH ↦ hHsub hxH⟩

/-- **Lehman's two-coloring characterization of the blocker**: if `F` admits minimal hitting sets
and `H` is an antichain, then `H = blocker F` if and only if every two-coloring `c : α → Bool`
satisfies the exclusive-or dichotomy between monochromatic-`true` members of `F` and
monochromatic-`false` members of `H`. -/
theorem eq_blocker_iff_forall_two_coloring {F H : Set (Set α)}
    (hF : HasMinimalHittingSets F) (hH : IsAntichain (· ⊆ ·) H) :
    H = blocker F ↔
      ∀ c : α → Bool,
        Xor (∃ A ∈ F, ∀ x ∈ A, c x = true) (∃ B ∈ H, ∀ x ∈ B, c x = false) := by
  constructor
  · rintro rfl c
    exact xor_exists_forall_eq_true_exists_mem_blocker hF c
  · intro hxor
    classical
    have hhit_iff : ∀ T : Set α, IsHittingSet F T ↔ ∃ B ∈ H, B ⊆ T := by
      intro T
      let c : α → Bool := fun x ↦ decide (x ∉ T)
      have hc := hxor c
      have htrue_iff : (∃ A ∈ F, ∀ x ∈ A, c x = true) ↔ ¬ IsHittingSet F T := by
        constructor
        · rintro ⟨A, hA, hAc⟩ hhit
          obtain ⟨x, hxA, hxT⟩ := hhit A hA
          have hfalse : c x = true := hAc x hxA
          simp [c, hxT] at hfalse
        · intro hnot
          rw [isHittingSet_iff] at hnot
          push Not at hnot
          obtain ⟨A, hA, hAT⟩ := hnot
          refine ⟨A, hA, fun x hxA ↦ ?_⟩
          have hxnot : x ∉ T := fun hxT ↦ by
            have : x ∈ A ∩ T := ⟨hxA, hxT⟩
            simp [hAT] at this
          simp [c, hxnot]
      have hfalse_iff : (∃ B ∈ H, ∀ x ∈ B, c x = false) ↔ ∃ B ∈ H, B ⊆ T := by
        constructor <;> rintro ⟨B, hB, hBT⟩ <;> refine ⟨B, hB, fun x hxB ↦ ?_⟩
        · have := hBT x hxB
          simpa [c] using this
        · simp [c, hBT hxB]
      rw [htrue_iff, hfalse_iff] at hc
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
      · exact ⟨fun _ ↦ h1, fun _ ↦ not_not.mp h2⟩
    ext B
    rw [mem_blocker_iff]
    have hpred : IsHittingSet F = fun T ↦ ∃ E ∈ H, E ⊆ T := by
      ext T
      exact hhit_iff T
    rw [hpred]
    exact (minimal_exists_subset_iff hH).symm

/-- **Finite Lehman two-coloring characterization**: on a finite ground type, an antichain `H`
equals `blocker F` if and only if `(F, H)` satisfies the exclusive-or two-coloring property. -/
theorem eq_blocker_iff_forall_two_coloring_of_finite [Finite α] {F H : Set (Set α)}
    (hH : IsAntichain (· ⊆ ·) H) :
    H = blocker F ↔
      ∀ c : α → Bool,
        Xor (∃ A ∈ F, ∀ x ∈ A, c x = true) (∃ B ∈ H, ∀ x ∈ B, c x = false) :=
  eq_blocker_iff_forall_two_coloring (HasMinimalHittingSets.of_finite F) hH

/-- Forward direction of refinement order-reversal: if `F` refines `H` and `F` admits minimal
hitting sets, then `blocker H` refines `blocker F`. -/
theorem Refines.blocker_anti {F H : Set (Set α)} (hF : HasMinimalHittingSets F)
    (hFH : Refines F H) : Refines (blocker H) (blocker F) := by
  intro B hB
  have hhitF : IsHittingSet F B := by
    intro A hA
    obtain ⟨A', hA', hA'A⟩ := hFH A hA
    exact (hB.1 A' hA').mono (inter_subset_inter_left B hA'A)
  exact hF B hhitF

/-- **Refinement order-reversal for blockers**: for antichains `F` and `H` such that `F`, `H`, and
`blocker H` admit minimal hitting sets, `Refines F H ↔ Refines (blocker H) (blocker F)`. -/
theorem blocker_refines_blocker_iff {F H : Set (Set α)}
    (hantiF : IsAntichain (· ⊆ ·) F) (hantiH : IsAntichain (· ⊆ ·) H)
    (hF : HasMinimalHittingSets F) (hH : HasMinimalHittingSets H)
    (hbH : HasMinimalHittingSets (blocker H)) :
    Refines F H ↔ Refines (blocker H) (blocker F) := by
  constructor
  · exact Refines.blocker_anti hF
  · intro hrev
    have hbb := Refines.blocker_anti hbH hrev
    rwa [blocker_blocker hantiF hF, blocker_blocker hantiH hH] at hbb

/-- **Finite refinement order-reversal**: on a finite ground type, for any antichains `F` and `H`,
`Refines F H ↔ Refines (blocker H) (blocker F)`. -/
theorem blocker_refines_blocker_iff_of_finite [Finite α] {F H : Set (Set α)}
    (hantiF : IsAntichain (· ⊆ ·) F) (hantiH : IsAntichain (· ⊆ ·) H) :
    Refines F H ↔ Refines (blocker H) (blocker F) :=
  blocker_refines_blocker_iff hantiF hantiH
    (HasMinimalHittingSets.of_finite F)
    (HasMinimalHittingSets.of_finite H)
    (HasMinimalHittingSets.of_finite (blocker H))

end Duality

section Witnesses

/-- Positive and negative hitting-set witnesses on `Fin 3` for `F = {{0, 1}, {1, 2}}`:
`{1}` is a hitting set while `{0}` is not. -/
theorem exists_isHittingSet_and_not_fin_three :
    let F : Set (Set (Fin 3)) := {{0, 1}, {1, 2}}
    IsHittingSet F {1} ∧ ¬ IsHittingSet F {0} := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rintro A (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
  · intro h
    obtain ⟨x, hxA, hx0⟩ := h {1, 2} (by simp)
    simp only [mem_singleton_iff] at hx0
    subst hx0
    simp at hxA

/-- Exact blocker computation on `Fin 3`: for the path clutter `F = {{0, 1}, {1, 2}}`,
`blocker F = {{1}, {0, 2}}` (witnessing both membership and non-membership in `blocker F`). -/
theorem blocker_pair_fin_three :
    blocker ({{0, 1}, {1, 2}} : Set (Set (Fin 3))) = {{1}, {0, 2}} := by
  have hanti : IsAntichain (· ⊆ ·) ({{1}, {0, 2}} : Set (Set (Fin 3))) := by
    rintro A (rfl | rfl) B (rfl | rfl) hne hsub
    · exact hne rfl
    · have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := hsub (by simp)
      simp at this
    · have : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hsub (by simp)
      simp at this
    · exact hne rfl
  refine ((eq_blocker_iff_forall_two_coloring_of_finite hanti).mpr fun c ↦ ?_).symm
  cases h1 : c 1 with
  | false =>
    right
    refine ⟨⟨{1}, by simp, fun x hx ↦ by simp [mem_singleton_iff.mp hx, h1]⟩, ?_⟩
    rintro ⟨A, rfl | rfl, hA⟩ <;> [have := hA 1 (by simp); have := hA 1 (by simp)] <;>
      simp [h1] at this
  | true =>
    cases h0 : c 0 with
    | true =>
      left
      refine ⟨⟨{0, 1}, by simp, fun x hx ↦ by rcases hx with rfl | rfl <;> simp [h0, h1]⟩, ?_⟩
      rintro ⟨B, rfl | rfl, hB⟩ <;> [have := hB 1 (by simp); have := hB 0 (by simp)] <;>
        simp [h0, h1] at this
    | false =>
      cases h2 : c 2 with
      | true =>
        left
        refine ⟨⟨{1, 2}, by simp, fun x hx ↦ by rcases hx with rfl | rfl <;> simp [h1, h2]⟩, ?_⟩
        rintro ⟨B, rfl | rfl, hB⟩ <;> [have := hB 1 (by simp); have := hB 2 (by simp)] <;>
          simp [h1, h2] at this
      | false =>
        right
        refine ⟨⟨{0, 2}, by simp, fun x hx ↦ by rcases hx with rfl | rfl <;> simp [h0, h2]⟩, ?_⟩
        rintro ⟨A, rfl | rfl, hA⟩ <;> [have := hA 0 (by simp); have := hA 2 (by simp)] <;>
          simp [h0, h2] at this

/-- Positive and negative witnesses for `Set.Refines` on `Fin 3`: `{{0, 1, 2}}` refines
`{{0, 1}, {1, 2}}`, whereas `{{0}}` does not. -/
theorem exists_refines_and_not_fin_three :
    let F : Set (Set (Fin 3)) := {{0, 1}, {1, 2}}
    Refines {{0, 1, 2}} F ∧ ¬ Refines {{0}} F := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rintro A rfl
    exact ⟨{0, 1}, by simp, fun x hx ↦ by rcases hx with rfl | rfl <;> simp⟩
  · intro h
    obtain ⟨B, rfl | rfl, hB⟩ := h {0} (by simp)
    · have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hB (by simp)
      simp at this
    · have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hB (by simp)
      simp at this

/-- Negative witness for `Set.HasMinimalHittingSets` on an infinite carrier: the tail family
`Set.range Set.Ici` on `ℕ` admits hitting sets (such as `Set.univ`), yet deleting any element from
a hitting set yields another hitting set, so `Set.HasMinimalHittingSets` fails. -/
theorem exists_not_hasMinimalHittingSets_nat :
    ∃ F : Set (Set ℕ), ¬ HasMinimalHittingSets F := by
  let F : Set (Set ℕ) := Set.range (Set.Ici : ℕ → Set ℕ)
  refine ⟨F, fun hmin ↦ ?_⟩
  have huniv : IsHittingSet F Set.univ := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, Nat.le_refl n, trivial⟩
  obtain ⟨H, hH, _⟩ := hmin Set.univ huniv
  obtain ⟨x, _, hxH⟩ := hH.1 (Set.Ici 0) ⟨0, rfl⟩
  have hdel : IsHittingSet F (H \ {x}) := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨y, hy_ge, hyH⟩ := hH.1 (Set.Ici (max n (x + 1))) ⟨max n (x + 1), rfl⟩
    refine ⟨y, le_trans (le_max_left n (x + 1)) hy_ge, hyH, ?_⟩
    intro hyx
    have hgt : x + 1 ≤ y := le_trans (le_max_right n (x + 1)) hy_ge
    simp only [mem_singleton_iff] at hyx
    omega
  have hsub : H ⊆ H \ {x} := hH.2 hdel sdiff_subset
  exact (hsub hxH).2 rfl

end Witnesses

end Set
