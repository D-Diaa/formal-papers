module

public import PaperLib.Logic.ManyValued.Consequence.Defs
public import Mathlib.Data.Finset.Basic

/-!
# Irredundant Sets and List-Based Greedy Core Extraction for Consequence Relations

This module develops irredundancy and computable greedy irredundant core extraction for abstract
consequence relations `PaperLib.ConsequenceRel L` over a universe-polymorphic formula carrier
`L : Type u` (proved under standard Lean axioms):

1. **Irredundant sets (`PaperLib.ConsequenceRel.IsIrredundant`)**: no `a ∈ A` is entailed by
   `A \ {a}`, with subset heredity, minimality, and Tarskian characterizations via strict
   consequence shrinkage.
2. **Greedy core extraction (`PaperLib.ConsequenceRel.greedyCoreStep`,
   `PaperLib.ConsequenceRel.greedyCore`)**: over `[DecidableEq L]` and decidable finite entailment,
   scanning `xs : List L` from left to right starting from `xs.toFinset` drops each formula entailed
   by the remaining elements.
3. **Consequence preservation, irredundancy, and fixpoints**: under `IsTarskian`, `greedyCore`
   preserves `R.conseq`; under `IsMonotone` (even with duplicates), the core is irredundant; and
   any already irredundant finite set is a fixpoint.
4. **Non-vacuity and sharpness witnesses**: `PaperLib.ConsequenceRel.mutualEquivRel` on `Fin 2`
   witnesses order sensitivity (`[0, 1]` vs. `[1, 0]`), and
   `PaperLib.ConsequenceRel.nonMonotoneWitnessRel` shows monotonicity cannot be omitted from
   irredundancy of `greedyCore`.

## Main definitions

- `PaperLib.ConsequenceRel.IsIrredundant`: irredundant premise sets for a consequence relation.
- `PaperLib.ConsequenceRel.greedyCoreStep`, `PaperLib.ConsequenceRel.greedyCore`: single-step and
  list-based greedy irredundant core extraction.
- `PaperLib.ConsequenceRel.mutualEquivRel`, `PaperLib.ConsequenceRel.nonMonotoneWitnessRel`:
  finite-carrier witness relations on `Fin 2`.

## Main results

- `PaperLib.ConsequenceRel.IsIrredundant.eq_of_subset_conseq`,
  `PaperLib.ConsequenceRel.isIrredundant_iff_conseq_sdiff_ne`,
  `PaperLib.ConsequenceRel.isIrredundant_iff_ssubset_conseq_ne`: minimality and Tarskian
  characterizations of irredundant sets.
- `PaperLib.ConsequenceRel.greedyCore_subset`, `PaperLib.ConsequenceRel.conseq_greedyCore_eq`,
  `PaperLib.ConsequenceRel.isIrredundant_greedyCore`,
  `PaperLib.ConsequenceRel.greedyCore_eq_self_of_isIrredundant`,
  `PaperLib.ConsequenceRel.greedyCore_eq_of_toFinset_eq_greedyCore`: consequence preservation,
  irredundancy, fixpoint, and idempotence properties of greedy core extraction.
- `PaperLib.ConsequenceRel.greedyCore_mutualEquivRel_order_sensitive`,
  `PaperLib.ConsequenceRel.not_isIrredundant_greedyCore_nonMonotoneWitnessRel`: order-sensitivity
  and monotonicity-sharpness witnesses.

## References

- R. Wójcicki, *Theory of Logical Calculi*, Kluwer Academic Publishers, Dordrecht (1988),
  DOI: `10.1007/978-94-015-6942-2`.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics, Springer-Verlag, New York (1981), DOI: `10.1007/978-1-4613-8130-3`.
-/

public section

universe u

namespace PaperLib

namespace ConsequenceRel

/-! ### Irredundant premise sets -/

section Irredundancy

variable {L : Type u}

/-- A premise set `A : Set L` is **irredundant** for `R` if no `a ∈ A` is entailed by
`A \ {a}`. -/
@[expose]
def IsIrredundant (R : ConsequenceRel L) (A : Set L) : Prop :=
  ∀ a ∈ A, ¬ R.entails (A \ {a}) a

/-- Definitional unfolding of `PaperLib.ConsequenceRel.IsIrredundant`. -/
theorem isIrredundant_def (R : ConsequenceRel L) (A : Set L) :
    R.IsIrredundant A = ∀ a ∈ A, ¬ R.entails (A \ {a}) a := rfl

/-- Equivalence unfolding `PaperLib.ConsequenceRel.IsIrredundant`. -/
@[grind =]
theorem isIrredundant_iff {R : ConsequenceRel L} {A : Set L} :
    R.IsIrredundant A ↔ ∀ a ∈ A, ¬ R.entails (A \ {a}) a := Iff.rfl

/-- Finite-set characterization of irredundancy via `Finset.erase`. -/
theorem isIrredundant_coe_finset_iff [DecidableEq L] {R : ConsequenceRel L} {A : Finset L} :
    R.IsIrredundant (A : Set L) ↔ ∀ a ∈ A, ¬ R.entails (↑(A.erase a) : Set L) a := by
  simp only [isIrredundant_iff, Finset.mem_coe, Finset.coe_erase]

/-- The empty set is irredundant for every consequence relation. -/
theorem isIrredundant_empty (R : ConsequenceRel L) : R.IsIrredundant (∅ : Set L) :=
  fun _ h ↦ False.elim h

/-- A singleton `{a}` is irredundant for `R` iff `a` is not entailed by `∅`. -/
theorem isIrredundant_singleton_iff {R : ConsequenceRel L} {a : L} :
    R.IsIrredundant ({a} : Set L) ↔ ¬ R.entails ∅ a := by
  simp only [isIrredundant_iff, Set.mem_singleton_iff, forall_eq, Set.sdiff_self]

/-- Antitonicity of irredundancy in `R`: if `R₁ ≤ R₂` and `R₂.IsIrredundant A`, then
`R₁.IsIrredundant A`. -/
theorem IsIrredundant.mono_rel {R₁ R₂ : ConsequenceRel L} (h : R₁ ≤ R₂) {A : Set L}
    (hA : R₂.IsIrredundant A) : R₁.IsIrredundant A :=
  fun a ha h₁ ↦ hA a ha (h _ _ h₁)

/-- For a monotone consequence relation `R`, irredundancy is hereditary under subset inclusion. -/
theorem IsIrredundant.subset_of_isMonotone {R : ConsequenceRel L} (hR : R.IsMonotone)
    {A B : Set L} (hAB : A ⊆ B) (hB : R.IsIrredundant B) : R.IsIrredundant A :=
  fun a ha hent ↦ hB a (hAB ha) (hR (Set.sdiff_subset_sdiff_left hAB) hent)

/-- Every set is irredundant for `purelyReflexive L`. -/
theorem isIrredundant_purelyReflexive (A : Set L) : (purelyReflexive L).IsIrredundant A :=
  fun _ _ h ↦ h.2 rfl

/-- Minimality of irredundant sets: under a monotone relation `R`, no subset `B ⊆ A` of an
irredundant set `A` can entail all of `A` unless `B = A`. -/
theorem IsIrredundant.eq_of_subset_conseq {R : ConsequenceRel L} (hMono : R.IsMonotone)
    {A B : Set L} (hA : R.IsIrredundant A) (hBA : B ⊆ A) (hcon : A ⊆ R.conseq B) : B = A := by
  refine Set.Subset.antisymm hBA fun a ha ↦ ?_
  by_contra haB
  have hsub : B ⊆ A \ {a} := fun x hx ↦ ⟨hBA hx, fun hxa ↦ haB (hxa ▸ hx)⟩
  exact hA a ha (hMono hsub (hcon ha))

/-- Under `R.IsTarskian`, `A` is irredundant iff removing any `a ∈ A` changes `R.conseq A`. -/
theorem isIrredundant_iff_conseq_sdiff_ne {R : ConsequenceRel L} (hR : R.IsTarskian)
    {A : Set L} : R.IsIrredundant A ↔ ∀ a ∈ A, R.conseq (A \ {a}) ≠ R.conseq A := by
  refine ⟨fun hA a ha heq ↦ ?_, fun h a ha hent ↦ ?_⟩
  · have hsub := hA.eq_of_subset_conseq hR.isMonotone
      Set.sdiff_subset (heq.symm ▸ hR.isReflexive.subset_conseq A)
    exact (hsub.symm.subset ha).2 rfl
  · have hsub : A ⊆ R.conseq (A \ {a}) := fun x hx ↦ by
      by_cases hxa : x = a
      · exact hxa ▸ hent
      · exact hR.isReflexive ⟨hx, hxa⟩
    exact h a ha (Set.Subset.antisymm (hR.isMonotone.conseq_mono Set.sdiff_subset)
      (hR.isTransitive.conseq_subset hsub))

/-- Under `R.IsTarskian`, `A` is irredundant iff no `B ⊂ A` satisfies `R.conseq B = R.conseq A`. -/
theorem isIrredundant_iff_ssubset_conseq_ne {R : ConsequenceRel L} (hR : R.IsTarskian)
    {A : Set L} : R.IsIrredundant A ↔ ∀ B ⊂ A, R.conseq B ≠ R.conseq A := by
  refine ⟨fun hA B ⟨hBA, hnot⟩ heq ↦ hnot ?_, fun h ↦ ?_⟩
  · exact (hA.eq_of_subset_conseq hR.isMonotone hBA
      (heq.symm ▸ hR.isReflexive.subset_conseq A)).symm.subset
  · rw [isIrredundant_iff_conseq_sdiff_ne hR]
    exact fun a ha ↦ h (A \ {a}) ⟨Set.sdiff_subset, fun hsub ↦ (hsub ha).2 rfl⟩

end Irredundancy

/-! ### List-based greedy irredundant core extraction -/

section GreedyCoreDefs

variable {L : Type u} [DecidableEq L]

/-- Single elimination step: drop `s` from `A` if `A.erase s` entails `s`, else keep `A`. -/
@[expose]
def greedyCoreStep (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)]
    (A : Finset L) (s : L) : Finset L :=
  if R.entails (↑(A.erase s) : Set L) s then A.erase s else A

/-- Function-level unfolding of `PaperLib.ConsequenceRel.greedyCoreStep`. -/
theorem greedyCoreStep_def (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] : greedyCoreStep R =
      fun A s ↦ if R.entails (↑(A.erase s) : Set L) s then A.erase s else A := rfl

/-- Pointwise evaluation of `PaperLib.ConsequenceRel.greedyCoreStep`. -/
@[grind =]
theorem greedyCoreStep_apply (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] (A : Finset L) (s : L) :
    greedyCoreStep R A s =
      if R.entails (↑(A.erase s) : Set L) s then A.erase s else A := rfl

/-- List-based greedy irredundant core extraction from `xs.toFinset` along `xs`. -/
@[expose]
def greedyCore (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] (xs : List L) : Finset L :=
  xs.foldl (greedyCoreStep R) xs.toFinset

/-- Function-level unfolding of `PaperLib.ConsequenceRel.greedyCore`. -/
theorem greedyCore_def (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] :
    R.greedyCore = fun xs ↦ xs.foldl (greedyCoreStep R) xs.toFinset := rfl

/-- Pointwise evaluation of `PaperLib.ConsequenceRel.greedyCore`. -/
@[grind =]
theorem greedyCore_apply (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] (xs : List L) :
    R.greedyCore xs = xs.foldl (greedyCoreStep R) xs.toFinset := rfl

/-- When `A.erase s` entails `s`, `greedyCoreStep R A s = A.erase s`. -/
theorem greedyCoreStep_eq_erase_of_entails {R : ConsequenceRel L} {A : Finset L} {s : L}
    (h : R.entails (↑(A.erase s) : Set L) s)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] :
    greedyCoreStep R A s = A.erase s := by
  rw [greedyCoreStep_apply]; exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

/-- When `A.erase s` does not entail `s`, `greedyCoreStep R A s = A`. -/
theorem greedyCoreStep_eq_self_of_not_entails {R : ConsequenceRel L} {A : Finset L} {s : L}
    (h : ¬ R.entails (↑(A.erase s) : Set L) s)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] :
    greedyCoreStep R A s = A := by
  rw [greedyCoreStep_apply]; exact ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)

/-- `greedyCore` is independent of the chosen decidability instance on finite entailment. -/
theorem greedyCore_congr_decidable (R : ConsequenceRel L)
    (d₁ d₂ : ∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)) (xs : List L) :
    @greedyCore L _ R d₁ xs = @greedyCore L _ R d₂ xs := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- Membership characterization for a single step `greedyCoreStep R A s`. -/
theorem mem_greedyCoreStep_iff (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] {A : Finset L} {s a : L} :
    a ∈ greedyCoreStep R A s ↔ a ∈ A ∧ (a = s → ¬ R.entails (↑(A.erase s) : Set L) s) := by
  rw [greedyCoreStep_apply]
  split_ifs with h
  · rw [Finset.mem_erase]
    exact ⟨fun ⟨hne, ha⟩ ↦ ⟨ha, fun heq _ ↦ hne heq⟩,
      fun ⟨ha, hne⟩ ↦ ⟨fun heq ↦ hne heq h, ha⟩⟩
  · exact ⟨fun ha ↦ ⟨ha, fun _ ↦ h⟩, fun ⟨ha, _⟩ ↦ ha⟩

/-- Any element `a ∈ A` distinct from `s` is preserved by `greedyCoreStep R A s`. -/
theorem mem_greedyCoreStep_of_ne {R : ConsequenceRel L} {A : Finset L} {s a : L}
    (ha : a ∈ A) (hne : a ≠ s) [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] :
    a ∈ greedyCoreStep R A s :=
  (mem_greedyCoreStep_iff R).mpr ⟨ha, fun heq ↦ False.elim (hne heq)⟩

/-- Every step `greedyCoreStep R A s` produces a subset of `A`. -/
theorem greedyCoreStep_subset (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] (A : Finset L) (s : L) :
    greedyCoreStep R A s ⊆ A :=
  fun _ ha ↦ ((mem_greedyCoreStep_iff R).mp ha).1

/-- Processing an element `s ∉ A` leaves `A` unchanged. -/
theorem greedyCoreStep_eq_self_of_notMem {R : ConsequenceRel L} {A : Finset L} {s : L}
    (hs : s ∉ A) [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] :
    greedyCoreStep R A s = A := by
  rw [greedyCoreStep_apply, Finset.erase_eq_of_notMem hs, ite_self]

private theorem foldl_greedyCoreStep_subset (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)]
    (A : Finset L) (ys : List L) : ys.foldl (greedyCoreStep R) A ⊆ A := by
  induction ys generalizing A with
  | nil => exact Finset.Subset.rfl
  | cons y ys ih => exact (ih (greedyCoreStep R A y)).trans (greedyCoreStep_subset R A y)

/-- The extracted greedy core `R.greedyCore xs` is a subset of `xs.toFinset`. -/
theorem greedyCore_subset (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] (xs : List L) :
    R.greedyCore xs ⊆ xs.toFinset :=
  foldl_greedyCoreStep_subset R xs.toFinset xs

/-- Every element of `R.greedyCore xs` belongs to `xs`. -/
theorem mem_of_mem_greedyCore (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)]
    {xs : List L} {a : L} (ha : a ∈ R.greedyCore xs) : a ∈ xs :=
  List.mem_toFinset.mp (greedyCore_subset R xs ha)

/-- Greedy core extraction on the empty list yields `∅`. -/
@[simp]
theorem greedyCore_nil (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] : R.greedyCore [] = ∅ := by
  rw [greedyCore_apply, List.foldl_nil, List.toFinset_nil]

/-- Greedy core extraction on a singleton `[a]` drops `a` iff `∅` entails `a`. -/
theorem greedyCore_singleton (R : ConsequenceRel L)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] (a : L) :
    R.greedyCore [a] = if R.entails (↑(∅ : Finset L) : Set L) a then ∅ else {a} := by
  rw [greedyCore_apply, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    List.foldl_cons, List.foldl_nil, greedyCoreStep_apply, Finset.erase_singleton]

/-- On a singleton `[a]`, if `∅` entails `a`, then `R.greedyCore [a] = ∅`. -/
theorem greedyCore_singleton_of_entails {R : ConsequenceRel L} {a : L}
    (h : R.entails (∅ : Set L) a) [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] :
    R.greedyCore [a] = ∅ := by
  rw [greedyCore_singleton]
  exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (Finset.coe_empty.symm ▸ h))

/-- On a singleton `[a]`, if `∅` does not entail `a`, then `R.greedyCore [a] = {a}`. -/
theorem greedyCore_singleton_of_not_entails {R : ConsequenceRel L} {a : L}
    (h : ¬ R.entails (∅ : Set L) a)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] :
    R.greedyCore [a] = {a} := by
  rw [greedyCore_singleton]
  exact ite_eq_right_iff.mpr fun hp ↦ False.elim (h (Finset.coe_empty.symm ▸ hp))

end GreedyCoreDefs

/-! ### Consequence preservation, irredundancy, and fixpoints -/

section GreedyCoreTheorems

variable {L : Type u} [DecidableEq L]

/-- Under a Tarskian relation `R`, a single greedy elimination step preserves `R.conseq ↑A`. -/
theorem conseq_greedyCoreStep_eq {R : ConsequenceRel L} (hR : R.IsTarskian)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] (A : Finset L) (s : L) :
    R.conseq (↑(greedyCoreStep R A s) : Set L) = R.conseq (↑A : Set L) := by
  rw [greedyCoreStep_apply]
  split_ifs with hs
  · refine Set.Subset.antisymm
      (hR.isMonotone.conseq_mono (Finset.coe_subset.mpr (Finset.erase_subset s A))) ?_
    refine hR.isTransitive.conseq_subset fun x hx ↦ ?_
    rw [Finset.mem_coe] at hx
    by_cases hxs : x = s
    · exact hxs ▸ hs
    · exact hR.isReflexive (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxs, hx⟩))
  · rfl

private theorem conseq_foldl_greedyCoreStep_eq {R : ConsequenceRel L} (hR : R.IsTarskian)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)]
    (A : Finset L) (ys : List L) :
    R.conseq (↑(ys.foldl (greedyCoreStep R) A) : Set L) = R.conseq (↑A : Set L) := by
  induction ys generalizing A with
  | nil => rfl
  | cons y ys ih => rw [List.foldl_cons, ih, conseq_greedyCoreStep_eq hR]

/-- **Consequence preservation**: for every Tarskian relation `R` and list `xs`, `R.greedyCore xs`
has the exact same consequence set as `xs.toFinset`. -/
theorem conseq_greedyCore_eq {R : ConsequenceRel L} (hR : R.IsTarskian)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] (xs : List L) :
    R.conseq (↑(R.greedyCore xs) : Set L) = R.conseq (↑xs.toFinset : Set L) :=
  conseq_foldl_greedyCoreStep_eq hR xs.toFinset xs

/-- Under `R.IsTarskian`, `R.greedyCore xs` entails the same formulas as `xs.toFinset`. -/
theorem entails_greedyCore_iff {R : ConsequenceRel L} (hR : R.IsTarskian)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] (xs : List L) (α : L) :
    R.entails (↑(R.greedyCore xs) : Set L) α ↔ R.entails (↑xs.toFinset : Set L) α := by
  rw [← mem_conseq_iff, conseq_greedyCore_eq hR, mem_conseq_iff]

/-- Under `R.IsTarskian`, `R.greedyCore xs` entails every element of `xs`. -/
theorem entails_greedyCore_of_mem {R : ConsequenceRel L} (hR : R.IsTarskian)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)]
    {xs : List L} {a : L} (ha : a ∈ xs) : R.entails (↑(R.greedyCore xs) : Set L) a :=
  (entails_greedyCore_iff hR xs a).mpr
    (hR.isReflexive (Finset.mem_coe.mpr (List.mem_toFinset.mpr ha)))

private theorem not_entails_erase_of_mem_foldl {R : ConsequenceRel L} (hR : R.IsMonotone)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)]
    {A : Finset L} {ys : List L} {a : L} (ha_ys : a ∈ ys)
    (ha_fold : a ∈ ys.foldl (greedyCoreStep R) A) :
    ¬ R.entails (↑((ys.foldl (greedyCoreStep R) A).erase a) : Set L) a := by
  induction ys generalizing A with
  | nil => cases ha_ys
  | cons y ys ih =>
    rw [List.foldl_cons] at ha_fold ⊢
    by_cases hmem : a ∈ ys
    · exact ih hmem ha_fold
    · have hay : a = y := (List.mem_cons.mp ha_ys).resolve_right hmem
      subst hay
      have hsub := foldl_greedyCoreStep_subset R (greedyCoreStep R A a) ys
      have hnot := ((mem_greedyCoreStep_iff R).mp (hsub ha_fold)).2 rfl
      have herase :
          (↑((ys.foldl (greedyCoreStep R) (greedyCoreStep R A a)).erase a) : Set L) ⊆
            (↑(A.erase a) : Set L) :=
        Finset.coe_subset.mpr
          (Finset.erase_subset_erase a (hsub.trans (greedyCoreStep_subset R A a)))
      exact fun hent ↦ hnot (hR herase hent)

/-- For a monotone consequence relation `R` (and arbitrary list `xs`, even with duplicates), no
element `a ∈ R.greedyCore xs` is entailed by `(R.greedyCore xs).erase a`. -/
theorem not_entails_erase_of_mem_greedyCore {R : ConsequenceRel L} (hR : R.IsMonotone)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)]
    {xs : List L} {a : L} (ha : a ∈ R.greedyCore xs) :
    ¬ R.entails (↑((R.greedyCore xs).erase a) : Set L) a :=
  not_entails_erase_of_mem_foldl hR (mem_of_mem_greedyCore R ha) (greedyCore_apply R xs ▸ ha)

/-- **Irredundancy of the greedy core**: for every monotone consequence relation `R` and list
`xs`, `(R.greedyCore xs : Set L)` is irredundant for `R`. -/
theorem isIrredundant_greedyCore {R : ConsequenceRel L} (hR : R.IsMonotone)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] (xs : List L) :
    R.IsIrredundant (↑(R.greedyCore xs) : Set L) :=
  isIrredundant_coe_finset_iff.mpr fun _ ha ↦ not_entails_erase_of_mem_greedyCore hR ha

private theorem mem_foldl_greedyCoreStep_of_not_entails {R : ConsequenceRel L}
    (hR : R.IsMonotone) [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)]
    {Γ₀ A : Finset L} (hA : A ⊆ Γ₀) {ys : List L} {a : L} (ha : a ∈ A)
    (hn : ¬ R.entails (↑(Γ₀.erase a) : Set L) a) : a ∈ ys.foldl (greedyCoreStep R) A := by
  induction ys generalizing A with
  | nil => exact ha
  | cons y ys ih =>
    rw [List.foldl_cons]
    refine ih ((greedyCoreStep_subset R A y).trans hA)
      ((mem_greedyCoreStep_iff R).mpr ⟨ha, fun h ↦ ?_⟩)
    subst h
    exact fun hent ↦ hn (hR (Finset.coe_subset.mpr (Finset.erase_subset_erase a hA)) hent)

/-- Under a monotone relation `R`, any `a ∈ xs` not entailed by `(xs.toFinset : Set L) \ {a}`
belongs to `R.greedyCore xs`. -/
theorem mem_greedyCore_of_not_entails {R : ConsequenceRel L} (hR : R.IsMonotone)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)]
    {xs : List L} {a : L} (ha : a ∈ xs) (hn : ¬ R.entails ((↑xs.toFinset : Set L) \ {a}) a) :
    a ∈ R.greedyCore xs := by
  rw [greedyCore_apply]
  refine mem_foldl_greedyCoreStep_of_not_entails hR Finset.Subset.rfl
    (List.mem_toFinset.mpr ha) ?_
  rwa [Finset.coe_erase]

private theorem foldl_greedyCoreStep_eq_self_of_isIrredundant {R : ConsequenceRel L}
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)]
    {A : Finset L} (hA : R.IsIrredundant (A : Set L)) (ys : List L) :
    ys.foldl (greedyCoreStep R) A = A := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons]
    have hstep : greedyCoreStep R A y = A := by
      by_cases hy : y ∈ A
      · exact greedyCoreStep_eq_self_of_not_entails (isIrredundant_coe_finset_iff.mp hA y hy)
      · exact greedyCoreStep_eq_self_of_notMem hy
    rw [hstep, ih]

/-- **Fixpoint property**: if `(xs.toFinset : Set L)` is already irredundant for `R`, then
`R.greedyCore xs = xs.toFinset`. -/
theorem greedyCore_eq_self_of_isIrredundant {R : ConsequenceRel L} {xs : List L}
    (hxs : R.IsIrredundant (↑xs.toFinset : Set L))
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)] :
    R.greedyCore xs = xs.toFinset :=
  foldl_greedyCoreStep_eq_self_of_isIrredundant hxs xs

/-- **Idempotence on equivalent listings**: under `R.IsMonotone`, re-running `greedyCore` on any
list `ys` with `ys.toFinset = R.greedyCore xs` returns `R.greedyCore xs`. -/
theorem greedyCore_eq_of_toFinset_eq_greedyCore {R : ConsequenceRel L} (hR : R.IsMonotone)
    [∀ (Γ : Finset L) (s : L), Decidable (R.entails (Γ : Set L) s)]
    {xs ys : List L} (h : ys.toFinset = R.greedyCore xs) : R.greedyCore ys = R.greedyCore xs := by
  rw [greedyCore_eq_self_of_isIrredundant (h ▸ isIrredundant_greedyCore hR xs), h]

/-- For `purelyReflexive L`, `greedyCore` returns `xs.toFinset`. -/
theorem greedyCore_purelyReflexive (xs : List L)
    [∀ (Γ : Finset L) (s : L), Decidable ((purelyReflexive L).entails (Γ : Set L) s)] :
    (purelyReflexive L).greedyCore xs = xs.toFinset :=
  greedyCore_eq_self_of_isIrredundant (isIrredundant_purelyReflexive (↑xs.toFinset : Set L))

end GreedyCoreTheorems

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- A Tarskian consequence relation on `Fin 2` in which `0` and `1` are mutually derivable while
the empty set entails nothing. -/
@[expose]
def mutualEquivRel : ConsequenceRel (Fin 2) :=
  ofRel fun Γ x ↦ x ∈ Γ ∨ ((0 : Fin 2) ∈ Γ ∧ x = 1) ∨ ((1 : Fin 2) ∈ Γ ∧ x = 0)

/-- Definitional unfolding of `PaperLib.ConsequenceRel.mutualEquivRel`. -/
theorem mutualEquivRel_def : mutualEquivRel =
    ofRel fun Γ x ↦ x ∈ Γ ∨ ((0 : Fin 2) ∈ Γ ∧ x = 1) ∨ ((1 : Fin 2) ∈ Γ ∧ x = 0) := rfl

/-- Entailment characterization of `PaperLib.ConsequenceRel.mutualEquivRel`. -/
@[simp, grind =]
theorem mutualEquivRel_entails (Γ : Set (Fin 2)) (x : Fin 2) :
    mutualEquivRel.entails Γ x ↔
      x ∈ Γ ∨ ((0 : Fin 2) ∈ Γ ∧ x = 1) ∨ ((1 : Fin 2) ∈ Γ ∧ x = 0) := Iff.rfl

/-- Computable decidability of finite-premise entailment for `mutualEquivRel`. -/
instance instDecidableEntailsMutualEquivRel (Γ : Finset (Fin 2)) (x : Fin 2) :
    Decidable (mutualEquivRel.entails (↑Γ : Set (Fin 2)) x) :=
  decidable_of_iff (x ∈ Γ ∨ ((0 : Fin 2) ∈ Γ ∧ x = 1) ∨ ((1 : Fin 2) ∈ Γ ∧ x = 0))
    (mutualEquivRel_entails (↑Γ : Set (Fin 2)) x).symm

/-- `mutualEquivRel` is reflexive. -/
theorem isReflexive_mutualEquivRel : mutualEquivRel.IsReflexive := fun _ _ hx ↦ Or.inl hx

/-- `mutualEquivRel` is monotone. -/
theorem isMonotone_mutualEquivRel : mutualEquivRel.IsMonotone := by
  intro Γ Δ hΓΔ α hα
  rcases hα with h | ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact Or.inl (hΓΔ h)
  · exact Or.inr (Or.inl ⟨hΓΔ h0, h1⟩)
  · exact Or.inr (Or.inr ⟨hΓΔ h1, h0⟩)

/-- `mutualEquivRel` is transitive. -/
theorem isTransitive_mutualEquivRel : mutualEquivRel.IsTransitive := by
  intro Γ Δ α hΔ hα
  rcases hα with h | ⟨h0, rfl⟩ | ⟨h1, rfl⟩
  · exact hΔ α h
  · rcases hΔ 0 h0 with h | ⟨_, h⟩ | ⟨h, _⟩
    · exact Or.inr (Or.inl ⟨h, rfl⟩)
    · cases h
    · exact Or.inl h
  · rcases hΔ 1 h1 with h | ⟨h, _⟩ | ⟨_, h⟩ <;>
      [exact Or.inr (Or.inr ⟨h, rfl⟩); exact Or.inl h; cases h]

/-- `mutualEquivRel` is Tarskian. -/
theorem isTarskian_mutualEquivRel : mutualEquivRel.IsTarskian :=
  ⟨isReflexive_mutualEquivRel, isMonotone_mutualEquivRel, isTransitive_mutualEquivRel⟩

/-- The full set `Set.univ` on `Fin 2` is not irredundant for `mutualEquivRel`. -/
theorem not_isIrredundant_mutualEquivRel_univ :
    ¬ mutualEquivRel.IsIrredundant (Set.univ : Set (Fin 2)) := by
  rw [isIrredundant_iff]; push Not
  exact ⟨0, Set.mem_univ 0, Or.inr (Or.inr ⟨⟨Set.mem_univ 1, by decide⟩, rfl⟩)⟩

/-- Greedy core extraction on `[0, 1]` under `mutualEquivRel` returns `{1}`. -/
theorem greedyCore_mutualEquivRel_zero_one
    [∀ (Γ : Finset (Fin 2)) (x : Fin 2), Decidable (mutualEquivRel.entails (Γ : Set (Fin 2)) x)] :
    mutualEquivRel.greedyCore [0, 1] = {1} := by
  have h0 : mutualEquivRel.entails (↑(({0, 1} : Finset (Fin 2)).erase 0) : Set (Fin 2)) 0 :=
    Or.inr (Or.inr ⟨by decide, rfl⟩)
  rw [greedyCore_apply, show ([0, 1] : List (Fin 2)).toFinset = {0, 1} by decide,
    List.foldl_cons, List.foldl_cons, List.foldl_nil, greedyCoreStep_eq_erase_of_entails h0,
    show ({0, 1} : Finset (Fin 2)).erase 0 = {1} by decide,
    greedyCoreStep_eq_self_of_not_entails (by simp)]

/-- Greedy core extraction on `[1, 0]` under `mutualEquivRel` returns `{0}`. -/
theorem greedyCore_mutualEquivRel_one_zero
    [∀ (Γ : Finset (Fin 2)) (x : Fin 2), Decidable (mutualEquivRel.entails (Γ : Set (Fin 2)) x)] :
    mutualEquivRel.greedyCore [1, 0] = {0} := by
  have h1 : mutualEquivRel.entails (↑(({0, 1} : Finset (Fin 2)).erase 1) : Set (Fin 2)) 1 :=
    Or.inr (Or.inl ⟨by decide, rfl⟩)
  rw [greedyCore_apply, show ([1, 0] : List (Fin 2)).toFinset = {0, 1} by decide,
    List.foldl_cons, List.foldl_cons, List.foldl_nil, greedyCoreStep_eq_erase_of_entails h1,
    show ({0, 1} : Finset (Fin 2)).erase 1 = {0} by decide,
    greedyCoreStep_eq_self_of_not_entails (by simp)]

/-- **Order sensitivity witness**: `[0, 1]` and `[1, 0]` yield distinct greedy irredundant cores
under `mutualEquivRel`. -/
theorem greedyCore_mutualEquivRel_order_sensitive
    [∀ (Γ : Finset (Fin 2)) (x : Fin 2), Decidable (mutualEquivRel.entails (Γ : Set (Fin 2)) x)] :
    mutualEquivRel.greedyCore [0, 1] ≠ mutualEquivRel.greedyCore [1, 0] := by
  rw [greedyCore_mutualEquivRel_zero_one, greedyCore_mutualEquivRel_one_zero]; decide

/-- A reflexive, non-monotone consequence relation on `Fin 2` witnessing that monotonicity cannot
be omitted from `isIrredundant_greedyCore`. -/
@[expose]
def nonMonotoneWitnessRel : ConsequenceRel (Fin 2) :=
  ofRel fun Γ x ↦ x ∈ Γ ∨ ((0 : Fin 2) ∈ Γ ∧ (1 : Fin 2) ∉ Γ ∧ x = 1) ∨
    ((0 : Fin 2) ∉ Γ ∧ (1 : Fin 2) ∉ Γ ∧ x = 0)

/-- Definitional unfolding of `PaperLib.ConsequenceRel.nonMonotoneWitnessRel`. -/
theorem nonMonotoneWitnessRel_def : nonMonotoneWitnessRel =
    ofRel fun Γ x ↦ x ∈ Γ ∨ ((0 : Fin 2) ∈ Γ ∧ (1 : Fin 2) ∉ Γ ∧ x = 1) ∨
      ((0 : Fin 2) ∉ Γ ∧ (1 : Fin 2) ∉ Γ ∧ x = 0) := rfl

/-- Entailment characterization of `PaperLib.ConsequenceRel.nonMonotoneWitnessRel`. -/
@[simp, grind =]
theorem nonMonotoneWitnessRel_entails (Γ : Set (Fin 2)) (x : Fin 2) :
    nonMonotoneWitnessRel.entails Γ x ↔
      x ∈ Γ ∨ ((0 : Fin 2) ∈ Γ ∧ (1 : Fin 2) ∉ Γ ∧ x = 1) ∨
        ((0 : Fin 2) ∉ Γ ∧ (1 : Fin 2) ∉ Γ ∧ x = 0) := Iff.rfl

/-- Computable decidability of finite-premise entailment for `nonMonotoneWitnessRel`. -/
instance instDecidableEntailsNonMonotoneWitnessRel (Γ : Finset (Fin 2)) (x : Fin 2) :
    Decidable (nonMonotoneWitnessRel.entails (↑Γ : Set (Fin 2)) x) :=
  decidable_of_iff
    (x ∈ Γ ∨ ((0 : Fin 2) ∈ Γ ∧ (1 : Fin 2) ∉ Γ ∧ x = 1) ∨
      ((0 : Fin 2) ∉ Γ ∧ (1 : Fin 2) ∉ Γ ∧ x = 0))
    (nonMonotoneWitnessRel_entails (↑Γ : Set (Fin 2)) x).symm

/-- `nonMonotoneWitnessRel` is reflexive. -/
theorem isReflexive_nonMonotoneWitnessRel : nonMonotoneWitnessRel.IsReflexive :=
  fun _ _ hx ↦ Or.inl hx

/-- **Sharpness of monotonicity**: under `nonMonotoneWitnessRel`, `greedyCore [0, 1]` evaluates to
`{0}`, which is not irredundant. -/
theorem not_isIrredundant_greedyCore_nonMonotoneWitnessRel
    [∀ (Γ : Finset (Fin 2)) (x : Fin 2),
      Decidable (nonMonotoneWitnessRel.entails (Γ : Set (Fin 2)) x)] :
    ¬ nonMonotoneWitnessRel.IsIrredundant
      (↑(nonMonotoneWitnessRel.greedyCore [0, 1]) : Set (Fin 2)) := by
  have h0 : ¬ nonMonotoneWitnessRel.entails
      (↑(({0, 1} : Finset (Fin 2)).erase 0) : Set (Fin 2)) 0 := by
    rw [show ({0, 1} : Finset (Fin 2)).erase 0 = {1} by decide]; simp
  have h1 : nonMonotoneWitnessRel.entails
      (↑(({0, 1} : Finset (Fin 2)).erase 1) : Set (Fin 2)) 1 := by
    rw [show ({0, 1} : Finset (Fin 2)).erase 1 = {0} by decide]
    exact Or.inr (Or.inl ⟨by simp, by simp, rfl⟩)
  have hcore : nonMonotoneWitnessRel.greedyCore [0, 1] = {0} := by
    rw [greedyCore_apply, show ([0, 1] : List (Fin 2)).toFinset = {0, 1} by decide,
      List.foldl_cons, List.foldl_cons, List.foldl_nil, greedyCoreStep_eq_self_of_not_entails h0,
      greedyCoreStep_eq_erase_of_entails h1]; decide
  rw [hcore, Finset.coe_singleton, isIrredundant_singleton_iff, nonMonotoneWitnessRel_entails]
  exact fun h ↦ h (Or.inr (Or.inr ⟨by simp, by simp, rfl⟩))

end Witnesses

end ConsequenceRel

end PaperLib
