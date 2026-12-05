module

public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Burstein's Conjecture on Length-4 Descent-Top Wilf-Equivalence Classes

Defines the remaining canonical length-4 permutation patterns (`perm2413`, `perm2314`, `perm3124`,
`perm2431`, `perm3142`, `perm4132`) alongside `PatternPerm.bursteinDestopClasses` and the
canonical open-conjecture predicate `PatternPerm.BursteinDestopConjecture` (Burstein 2025,
Conjecture 11), classifying all non-singleton `descentTopSet`-Wilf-equivalence classes among
patterns of length `4`. Following `PaperLib/CONJECTURES.md`, `BursteinDestopConjecture` is
declared as a (under standard Lean axioms) `Prop` with `_def` unfolding lemmas, structural class
properties, (under standard Lean axioms)
conditional consequences, and unconditional positive/negative separation witnesses.

## Main declarations

- **Canonical length-4 patterns**: `PatternPerm.perm2413`, `PatternPerm.perm2314`,
  `PatternPerm.perm3124`, `PatternPerm.perm2431`, `PatternPerm.perm3142`, `PatternPerm.perm4132`,
  with `size_perm*` and `val_perm_perm*`.
- **Burstein's conjecture**: `PatternPerm.bursteinDestopClasses`,
  `PatternPerm.bursteinDestopClasses_def`, `PatternPerm.card_bursteinDestopClasses`,
  `PatternPerm.subset_permsOfSize_four_of_mem_bursteinDestopClasses`,
  `PatternPerm.two_le_card_of_mem_bursteinDestopClasses`,
  `PatternPerm.pairwiseDisjoint_bursteinDestopClasses`, `PatternPerm.BursteinDestopConjecture`,
  `PatternPerm.bursteinDestopConjecture_def`,
  `PatternPerm.isStatWilfEquivalent_of_bursteinDestopConjecture_of_mem`.
- **Witnesses**: `PatternPerm.bursteinDestopClasses_witness`,
  `PatternPerm.not_isStatWilfEquivalent_descentTopSet_perm1243_perm2143`.
-/

@[expose] public section

namespace PatternPerm

/-! ### Remaining length-4 permutation patterns -/

section BursteinPatterns

/-- The length-4 pattern `2413` (`0 ↦ 1, 1 ↦ 3, 2 ↦ 0, 3 ↦ 2`). -/
def perm2413 : PatternPerm := ofList [2, 4, 1, 3] (by decide) (by decide) (by decide)

/-- The length-4 pattern `2314` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0, 3 ↦ 3`). -/
def perm2314 : PatternPerm := ofList [2, 3, 1, 4] (by decide) (by decide) (by decide)

/-- The length-4 pattern `3124` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1, 3 ↦ 3`). -/
def perm3124 : PatternPerm := ofList [3, 1, 2, 4] (by decide) (by decide) (by decide)

/-- The length-4 pattern `2431` (`0 ↦ 1, 1 ↦ 3, 2 ↦ 2, 3 ↦ 0`). -/
def perm2431 : PatternPerm := ofList [2, 4, 3, 1] (by decide) (by decide) (by decide)

/-- The length-4 pattern `3142` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 3, 3 ↦ 1`). -/
def perm3142 : PatternPerm := ofList [3, 1, 4, 2] (by decide) (by decide) (by decide)

/-- The length-4 pattern `4132` (`0 ↦ 3, 1 ↦ 0, 2 ↦ 2, 3 ↦ 1`). -/
def perm4132 : PatternPerm := ofList [4, 1, 3, 2] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm2413 : perm2413.size = 4 := rfl

@[simp, grind =] theorem size_perm2314 : perm2314.size = 4 := rfl

@[simp, grind =] theorem size_perm3124 : perm3124.size = 4 := rfl

@[simp, grind =] theorem size_perm2431 : perm2431.size = 4 := rfl

@[simp, grind =] theorem size_perm3142 : perm3142.size = 4 := rfl

@[simp, grind =] theorem size_perm4132 : perm4132.size = 4 := rfl

/-- Entry values of the pattern `perm2413`. -/
theorem val_perm_perm2413 (i : Fin 4) :
    (perm2413.perm i).val = ([1, 3, 0, 2] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm2314`. -/
theorem val_perm_perm2314 (i : Fin 4) :
    (perm2314.perm i).val = ([1, 2, 0, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm3124`. -/
theorem val_perm_perm3124 (i : Fin 4) :
    (perm3124.perm i).val = ([2, 0, 1, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm2431`. -/
theorem val_perm_perm2431 (i : Fin 4) :
    (perm2431.perm i).val = ([1, 3, 2, 0] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm3142`. -/
theorem val_perm_perm3142 (i : Fin 4) :
    (perm3142.perm i).val = ([2, 0, 3, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm4132`. -/
theorem val_perm_perm4132 (i : Fin 4) :
    (perm4132.perm i).val = ([3, 0, 2, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl

end BursteinPatterns

/-! ### Burstein's conjecture on length-4 `descentTopSet`-Wilf-equivalence classes -/

section BursteinDestopConjecture

/-- The five conjectural non-singleton `descentTopSet`-Wilf-equivalence classes in `S_4`:
`{1243, 3412}`, `{2413, 1423}`, `{2143, 3421}`, `{2314, 3124}`, and `{2431, 3142, 3241, 4132}`. -/
def bursteinDestopClasses : Finset (Finset PatternPerm) :=
  { {perm1243, perm3412},
    {perm2413, perm1423},
    {perm2143, perm3421},
    {perm2314, perm3124},
    {perm2431, perm3142, perm3241, perm4132} }

theorem bursteinDestopClasses_def :
    bursteinDestopClasses =
      { {perm1243, perm3412},
        {perm2413, perm1423},
        {perm2143, perm3421},
        {perm2314, perm3124},
        {perm2431, perm3142, perm3241, perm4132} } := rfl

/-- There are exactly five classes in `bursteinDestopClasses`. -/
theorem card_bursteinDestopClasses : bursteinDestopClasses.card = 5 := by decide

/-- Membership of the `{1243, 3412}` class in `bursteinDestopClasses`. -/
@[simp] theorem mem_bursteinDestopClasses_perm1243_perm3412 :
    ({perm1243, perm3412} : Finset PatternPerm) ∈ bursteinDestopClasses := by decide

/-- Membership of the `{2143, 3421}` class in `bursteinDestopClasses`. -/
@[simp] theorem mem_bursteinDestopClasses_perm2143_perm3421 :
    ({perm2143, perm3421} : Finset PatternPerm) ∈ bursteinDestopClasses := by decide

/-- Every class in `bursteinDestopClasses` consists of length-4 patterns. -/
theorem subset_permsOfSize_four_of_mem_bursteinDestopClasses {C : Finset PatternPerm}
    (hC : C ∈ bursteinDestopClasses) : C ⊆ permsOfSize 4 := by
  intro π hπ
  simp only [bursteinDestopClasses_def, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Finset.mem_insert, Finset.mem_singleton] at hπ;
     rcases hπ with rfl | rfl | rfl | rfl <;> exact mem_permsOfSize.mpr rfl)

/-- Every class in `bursteinDestopClasses` has cardinality at least `2`. -/
theorem two_le_card_of_mem_bursteinDestopClasses {C : Finset PatternPerm}
    (hC : C ∈ bursteinDestopClasses) : 2 ≤ C.card := by
  simp only [bursteinDestopClasses_def, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The five classes in `bursteinDestopClasses` are pairwise disjoint. -/
theorem pairwiseDisjoint_bursteinDestopClasses :
    Set.PairwiseDisjoint (bursteinDestopClasses : Set (Finset PatternPerm)) id := by
  intro C₁ hC₁ C₂ hC₂ hne
  simp only [Finset.mem_coe, bursteinDestopClasses_def, Finset.mem_insert,
    Finset.mem_singleton] at hC₁ hC₂
  rcases hC₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases hC₂ with rfl | rfl | rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | decide

/-- Burstein's conjecture classifying the non-singleton `descentTopSet`-Wilf-equivalence classes
among patterns of length `4`: two distinct length-4 patterns are `descentTopSet`-Wilf-equivalent
iff they belong to one of the five classes in `bursteinDestopClasses`. -/
def BursteinDestopConjecture : Prop :=
  ∀ σ ∈ permsOfSize 4, ∀ τ ∈ permsOfSize 4, σ ≠ τ →
    (IsStatWilfEquivalent (fun _ ω ↦ ω.descentTopSet) σ τ ↔
      ∃ C ∈ bursteinDestopClasses, σ ∈ C ∧ τ ∈ C)

theorem bursteinDestopConjecture_def :
    BursteinDestopConjecture ↔
      ∀ σ ∈ permsOfSize 4, ∀ τ ∈ permsOfSize 4, σ ≠ τ →
        (IsStatWilfEquivalent (fun _ ω ↦ ω.descentTopSet) σ τ ↔
          ∃ C ∈ bursteinDestopClasses, σ ∈ C ∧ τ ∈ C) := Iff.rfl

/-- Under `BursteinDestopConjecture`, any two patterns in the same class of `bursteinDestopClasses`
are `descentTopSet`-Wilf-equivalent. -/
theorem isStatWilfEquivalent_of_bursteinDestopConjecture_of_mem (hB : BursteinDestopConjecture)
    {C : Finset PatternPerm} (hC : C ∈ bursteinDestopClasses) {σ τ : PatternPerm}
    (hσ : σ ∈ C) (hτ : τ ∈ C) :
    IsStatWilfEquivalent (fun _ ω ↦ ω.descentTopSet) σ τ := by
  by_cases h : σ = τ
  · subst h; exact IsStatWilfEquivalent.refl _ _
  · exact (hB σ (subset_permsOfSize_four_of_mem_bursteinDestopClasses hC hσ)
      τ (subset_permsOfSize_four_of_mem_bursteinDestopClasses hC hτ) h).mpr ⟨C, hC, hσ, hτ⟩

end BursteinDestopConjecture

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Non-triviality witnesses for the length-4 patterns and classes in `bursteinDestopClasses`. -/
theorem bursteinDestopClasses_witness :
    perm2413 ≠ perm1423 ∧ perm2314 ≠ perm3124 ∧ perm2431 ≠ perm3142 ∧
      perm3142 ≠ perm3241 ∧ perm3241 ≠ perm4132 ∧
      ({perm1243, perm2143} : Finset PatternPerm) ∉ bursteinDestopClasses ∧
      bursteinDestopClasses.card = 5 := by decide

/-- Unconditional negative witness: `1243` and `2143` lie in distinct classes of
`bursteinDestopClasses` and are indeed not `descentTopSet`-Wilf-equivalent (detected at `n = 4`
on the descent-top fiber `{1, 3}`). -/
theorem not_isStatWilfEquivalent_descentTopSet_perm1243_perm2143 :
    ¬ IsStatWilfEquivalent (fun _ ω ↦ ω.descentTopSet) perm1243 perm2143 := by
  intro h
  have hcard := (isStatWilfEquivalent_iff_card_filter
    (fun (_ : ℕ) (ω : Equiv.Perm (Fin _)) ↦ ω.descentTopSet) perm1243 perm2143).mp h
    4 ({1, 3} : Finset (Fin 4))
  have hne :
      (Finset.univ.filter (fun ω : Equiv.Perm (Fin 4) ↦
          ω.AvoidsPattern perm1243 ∧ ω.descentTopSet = ({1, 3} : Finset (Fin 4)))).card ≠
        (Finset.univ.filter (fun ω : Equiv.Perm (Fin 4) ↦
          ω.AvoidsPattern perm2143 ∧ ω.descentTopSet = ({1, 3} : Finset (Fin 4)))).card := by
    decide
  exact hne hcard

end Witnesses

end PatternPerm
