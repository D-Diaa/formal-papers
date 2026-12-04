module

public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.Combinatorial.PseudoBoolean.Submodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Supermodular Set Functions, Complement Duality, and Set-System Minimality

This module develops foundational theory for supermodular set functions (reusing the canonical
lattice supermodularity predicate `PaperLib.Optimization.PseudoBoolean.IsSupermodular`), complement
duality between submodular and supermodular set functions, zero-shift normalization, and
subset-minimal
versus cardinally-minimal members of finite set systems:

1. **Supermodular set functions, sign duality, and increasing marginal returns**:
   `Optimization.isSupermodular_finsetSum`, sign duality
   `Optimization.isSupermodular_iff_isSubmodular_neg` and
   `Optimization.isSubmodular_iff_isSupermodular_neg` with `TauCeti.IsSubmodular` over any
   preordered abelian group, `Optimization.marginalReturn_le_of_subset_of_isSupermodular`, and
   the increasing-marginal-returns characterization
   `Optimization.isSupermodular_iff_marginalReturn_monotone`.
2. **Complement duality**: `Optimization.complDual`, involution `Optimization.complDual_complDual`,
   monotonicity preservation `Optimization.monotone_complDual_iff`, and exact duality equivalences
   `Optimization.isSubmodular_complDual_iff`, `Optimization.isSupermodular_complDual_iff`, and
   `Optimization.isPolymatroidFn_complDual_iff` over any preordered abelian group.
3. **Set-system minimality on `Finset E`**: `Optimization.IsSubsetMinimal`,
   `Optimization.IsCardinallyMinimal`, `Optimization.IsCardinallyMinimal.isSubsetMinimal`,
   existence theorems `Optimization.exists_isCardinallyMinimal`,
   `Optimization.exists_isSubsetMinimal`, and `Optimization.exists_isSubsetMinimal_subset`, and
   the single-element-deletion criterion `Optimization.isSubsetMinimal_le_iff_erase_of_monotone`
   for monotone threshold predicates.
4. **Zero-shift normalization**: `Optimization.shiftZero`, preservation of marginal returns,
   monotonicity, submodularity, and supermodularity over any preordered abelian group.
5. **Non-vacuity witnesses**: a monotone supermodular real set function on `Fin 2` and a monotone
   set system on `Fin 3` separating subset-minimality from cardinal minimality.

All results are proved under standard Lean axioms.

## Main declarations

* `Optimization.isSupermodular_finsetSum`, `Optimization.isSupermodular_iff_isSubmodular_neg`,
  `Optimization.isSubmodular_iff_isSupermodular_neg`,
  `Optimization.marginalReturn_le_of_subset_of_isSupermodular`,
  `Optimization.isSupermodular_iff_marginalReturn_monotone`: modular additive set functions,
  sign duality with `TauCeti.IsSubmodular`, and increasing marginal returns.
* `Optimization.complDual`, `Optimization.complDual_complDual`,
  `Optimization.monotone_complDual_iff`, `Optimization.isSubmodular_complDual_iff`,
  `Optimization.isSupermodular_complDual_iff`, `Optimization.isPolymatroidFn_complDual_iff`:
  complement duality on finite ground sets.
* `Optimization.IsSubsetMinimal`, `Optimization.IsCardinallyMinimal`,
  `Optimization.IsCardinallyMinimal.isSubsetMinimal`,
  `Optimization.exists_isCardinallyMinimal`, `Optimization.exists_isSubsetMinimal`,
  `Optimization.exists_isSubsetMinimal_subset`,
  `Optimization.isSubsetMinimal_le_iff_erase_of_monotone`: set-system minimality.
* `Optimization.shiftZero`, `Optimization.marginalReturn_shiftZero`,
  `Optimization.monotone_shiftZero_iff`, `Optimization.isSubmodular_shiftZero_iff`,
  `Optimization.isSupermodular_shiftZero_iff`: zero-shift normalization.
-/

public section

namespace Optimization

/-! ### Supermodular Set Functions, Sign Duality, and Increasing Marginal Returns -/

section SupermodularBasic

/-- Every modular additive set function `S ↦ ∑ v ∈ S, w v` is supermodular. -/
theorem isSupermodular_finsetSum {V K : Type*} [DecidableEq V] [AddCommMonoid K] [Preorder K]
    (w : V → K) :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular (fun S : Finset V ↦ ∑ v ∈ S, w v) := by
  intro A B
  exact le_of_eq (Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)).symm

end SupermodularBasic

section SupermodularDuality

/-- A lattice function `f` is supermodular if and only if `-f` is submodular. -/
theorem isSupermodular_iff_isSubmodular_neg {L K : Type*} [AddCommGroup K] [Preorder K]
    [IsOrderedAddMonoid K] [Lattice L] {f : L → K} :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular f ↔ TauCeti.IsSubmodular (fun a ↦ -f a) := by
  rw [PaperLib.Optimization.PseudoBoolean.isSupermodular_iff, TauCeti.isSubmodular_def]
  constructor <;> intro h a b
  · have hab := h a b
    have hneg : -(f (a ⊔ b) + f (a ⊓ b)) ≤ -(f a + f b) := neg_le_neg_iff.mpr hab
    simpa only [neg_add, add_comm] using hneg
  · have hab := h a b
    have hneg : -f (a ⊔ b) + -f (a ⊓ b) ≤ -f a + -f b := hab
    have hneg' : -(f (a ⊔ b) + f (a ⊓ b)) ≤ -(f a + f b) := by
      simpa only [neg_add, add_comm] using hneg
    exact neg_le_neg_iff.mp hneg'

/-- A lattice function `f` is submodular if and only if `-f` is supermodular. -/
theorem isSubmodular_iff_isSupermodular_neg {L K : Type*} [AddCommGroup K] [Preorder K]
    [IsOrderedAddMonoid K] [Lattice L] {f : L → K} :
    TauCeti.IsSubmodular f ↔ PaperLib.Optimization.PseudoBoolean.IsSupermodular (fun a ↦ -f a) := by
  rw [isSupermodular_iff_isSubmodular_neg]
  simp only [neg_neg]

/-- Supermodular set functions have nondecreasing marginal returns on nested subsets. -/
theorem marginalReturn_le_of_subset_of_isSupermodular {E K : Type*} [DecidableEq E]
    [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K] {f : Finset E → K}
    (hf : PaperLib.Optimization.PseudoBoolean.IsSupermodular f) {S T : Finset E} (hST : S ⊆ T)
    {e : E} (he : e ∉ T) :
    marginalReturn f e S ≤ marginalReturn f e T := by
  have hsub : TauCeti.IsSubmodular (fun A ↦ -f A) := isSupermodular_iff_isSubmodular_neg.mp hf
  have hmr := hsub.marginalReturn_le_of_subset hST he
  rw [marginalReturn_neg, marginalReturn_neg] at hmr
  exact neg_le_neg_iff.mp hmr

/-- A set function on `Finset E` into a preordered abelian group is supermodular if and only if
its discrete marginal returns are monotone in the base set for elements outside the larger set. -/
theorem isSupermodular_iff_marginalReturn_monotone {E K : Type*} [DecidableEq E] [AddCommGroup K]
    [Preorder K] [IsOrderedAddMonoid K] {f : Finset E → K} :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular f ↔
      ∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃e : E⦄, e ∉ T →
        marginalReturn f e S ≤ marginalReturn f e T := by
  refine ⟨fun hf S T hST e he ↦ marginalReturn_le_of_subset_of_isSupermodular hf hST he,
    fun h ↦ ?_⟩
  rw [PaperLib.Optimization.PseudoBoolean.isSupermodular_iff]
  intro A B
  have haux : ∀ D : Finset E, Disjoint A D →
      f ((A ∩ B) ∪ D) - f (A ∩ B) ≤ f (A ∪ D) - f A := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert e D' heD ih =>
      intro hdisj
      rw [Finset.disjoint_insert_right] at hdisj
      have hsub : (A ∩ B) ∪ D' ⊆ A ∪ D' :=
        Finset.union_subset_union Finset.inter_subset_left (Finset.Subset.refl D')
      have heAD : e ∉ A ∪ D' := by simp [hdisj.1, heD]
      have hsum := add_le_add (h hsub heAD) (ih hdisj.2)
      simpa only [marginalReturn_def, sub_add_sub_cancel, Finset.union_insert] using hsum
  have hBA := haux (B \ A) Finset.disjoint_sdiff
  have h2 : (A ∩ B) ∪ (B \ A) = B := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [Finset.union_sdiff_self_eq_union, h2] at hBA
  calc
    f A + f B = (f B - f (A ⊓ B)) + (f A + f (A ⊓ B)) := by abel
    _ ≤ (f (A ⊔ B) - f A) + (f A + f (A ⊓ B)) := add_le_add hBA le_rfl
    _ = f (A ⊔ B) + f (A ⊓ B) := by abel

end SupermodularDuality

/-! ### Complement Duality on Finite Ground Sets -/

section ComplementDuality

/-- The complement dual of a set function `f : Finset E → K` with shift constant `c : K`,
defined by `complDual c f S = c - f Sᶜ`. -/
def complDual {E K : Type*} [Fintype E] [DecidableEq E] [Sub K] (c : K) (f : Finset E → K)
    (S : Finset E) : K :=
  c - f Sᶜ

/-- Definitional formula for `Optimization.complDual`. -/
theorem complDual_def {E K : Type*} [Fintype E] [DecidableEq E] [Sub K] (c : K)
    (f : Finset E → K) : complDual c f = fun S ↦ c - f Sᶜ := by rfl

/-- Evaluation rule for `Optimization.complDual`. -/
@[simp]
theorem complDual_apply {E K : Type*} [Fintype E] [DecidableEq E] [Sub K] (c : K)
    (f : Finset E → K) (S : Finset E) : complDual c f S = c - f Sᶜ := by rfl

/-- Value of `complDual c f` at the empty set. -/
theorem complDual_empty {E K : Type*} [Fintype E] [DecidableEq E] [Sub K] (c : K)
    (f : Finset E → K) : complDual c f ∅ = c - f Finset.univ := by
  rw [complDual_apply, Finset.compl_empty]

/-- Value of `complDual c f` at the full ground set `Finset.univ`. -/
theorem complDual_univ {E K : Type*} [Fintype E] [DecidableEq E] [Sub K] (c : K)
    (f : Finset E → K) : complDual c f Finset.univ = c - f ∅ := by
  rw [complDual_apply, Finset.compl_univ]

/-- Applying `complDual c` twice recovers the original set function. -/
theorem complDual_complDual {E K : Type*} [Fintype E] [DecidableEq E] [AddCommGroup K] (c : K)
    (f : Finset E → K) : complDual c (complDual c f) = f := by
  funext S
  rw [complDual_apply, complDual_apply, compl_compl, sub_sub_cancel]

/-- Complement duality preserves monotonicity of set functions. -/
theorem monotone_complDual_iff {E K : Type*} [Fintype E] [DecidableEq E] [AddCommGroup K]
    [Preorder K] [IsOrderedAddMonoid K] (c : K) {f : Finset E → K} :
    Monotone (complDual c f) ↔ Monotone f := by
  constructor
  · intro hf S T hST
    have hcomp : Tᶜ ⊆ Sᶜ := Finset.compl_subset_compl.mpr hST
    have hle := hf hcomp
    rw [complDual_apply, complDual_apply, compl_compl, compl_compl] at hle
    exact (sub_le_sub_iff_left c).mp hle
  · intro hf S T hST
    have hcomp : Tᶜ ⊆ Sᶜ := Finset.compl_subset_compl.mpr hST
    rw [complDual_apply, complDual_apply]
    exact sub_le_sub_left (hf hcomp) c

/-- The complement dual `complDual c f` is submodular if and only if `f` is supermodular. -/
theorem isSubmodular_complDual_iff {E K : Type*} [Fintype E] [DecidableEq E] [AddCommGroup K]
    [Preorder K] [IsOrderedAddMonoid K] (c : K) {f : Finset E → K} :
    TauCeti.IsSubmodular (complDual c f) ↔
      PaperLib.Optimization.PseudoBoolean.IsSupermodular f := by
  rw [TauCeti.isSubmodular_def, PaperLib.Optimization.PseudoBoolean.isSupermodular_iff]
  constructor
  · intro h A B
    have hAB := h Aᶜ Bᶜ
    simp only [complDual_apply] at hAB
    have hsup : (Aᶜ ⊔ Bᶜ)ᶜ = A ⊓ B := by
      rw [compl_sup, compl_compl, compl_compl]
    have hinf : (Aᶜ ⊓ Bᶜ)ᶜ = A ⊔ B := by
      rw [compl_inf, compl_compl, compl_compl]
    rw [hsup, hinf, compl_compl, compl_compl] at hAB
    have hrew : (c + c) - (f (A ⊔ B) + f (A ⊓ B)) ≤ (c + c) - (f A + f B) := by
      calc
        (c + c) - (f (A ⊔ B) + f (A ⊓ B)) = (c - f (A ⊓ B)) + (c - f (A ⊔ B)) := by abel
        _ ≤ (c - f A) + (c - f B) := by simpa [add_comm] using hAB
        _ = (c + c) - (f A + f B) := by abel
    exact (sub_le_sub_iff_left (c + c)).mp hrew
  · intro h A B
    have hAB := h Aᶜ Bᶜ
    simp only [complDual_apply]
    have hsup : (A ⊔ B)ᶜ = Aᶜ ⊓ Bᶜ := compl_sup
    have hinf : (A ⊓ B)ᶜ = Aᶜ ⊔ Bᶜ := compl_inf
    rw [hsup, hinf]
    have hsub := sub_le_sub_left hAB (c + c)
    calc
      (c - f (Aᶜ ⊓ Bᶜ)) + (c - f (Aᶜ ⊔ Bᶜ)) = (c + c) - (f (Aᶜ ⊔ Bᶜ) + f (Aᶜ ⊓ Bᶜ)) := by abel
      _ ≤ (c + c) - (f Aᶜ + f Bᶜ) := hsub
      _ = (c - f Aᶜ) + (c - f Bᶜ) := by abel

/-- The complement dual `complDual c f` is supermodular if and only if `f` is submodular. -/
theorem isSupermodular_complDual_iff {E K : Type*} [Fintype E] [DecidableEq E] [AddCommGroup K]
    [Preorder K] [IsOrderedAddMonoid K] (c : K) {f : Finset E → K} :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular (complDual c f) ↔
      TauCeti.IsSubmodular f := by
  rw [← isSubmodular_complDual_iff c, complDual_complDual]

/-- Choosing `c = f Finset.univ`, the complement dual `complDual (f Finset.univ) f` is a
polymatroid rank function if and only if `f` is monotone and supermodular. -/
theorem isPolymatroidFn_complDual_iff {E K : Type*} [Fintype E] [DecidableEq E] [AddCommGroup K]
    [Preorder K] [IsOrderedAddMonoid K] {f : Finset E → K} :
    IsPolymatroidFn (complDual (f Finset.univ) f) ↔
      Monotone f ∧ PaperLib.Optimization.PseudoBoolean.IsSupermodular f := by
  rw [isPolymatroidFn_iff, complDual_empty, sub_self, monotone_complDual_iff,
    isSubmodular_complDual_iff]
  simp

end ComplementDuality

/-! ### Set-System Minimality on `Finset E` -/

section SetSystemMinimality

/-- A finite set `S` is subset-minimal for a predicate `P` if `P S` holds and no proper subset of
`S` satisfies `P`. -/
def IsSubsetMinimal {E : Type*} (P : Finset E → Prop) (S : Finset E) : Prop :=
  P S ∧ ∀ S' ⊂ S, ¬ P S'

/-- Definitional formula for `Optimization.IsSubsetMinimal`. -/
theorem isSubsetMinimal_def {E : Type*} (P : Finset E → Prop) (S : Finset E) :
    IsSubsetMinimal P S = (P S ∧ ∀ S' ⊂ S, ¬ P S') := by rfl

/-- Characterization of `Optimization.IsSubsetMinimal`. -/
@[simp]
theorem isSubsetMinimal_iff {E : Type*} {P : Finset E → Prop} {S : Finset E} :
    IsSubsetMinimal P S ↔ P S ∧ ∀ S' ⊂ S, ¬ P S' := Iff.rfl

/-- A finite set `S` is cardinally minimal for a predicate `P` if `P S` holds and every set
satisfying `P` has cardinality at least `S.card`. -/
def IsCardinallyMinimal {E : Type*} (P : Finset E → Prop) (S : Finset E) : Prop :=
  P S ∧ ∀ S', P S' → S.card ≤ S'.card

/-- Definitional formula for `Optimization.IsCardinallyMinimal`. -/
theorem isCardinallyMinimal_def {E : Type*} (P : Finset E → Prop) (S : Finset E) :
    IsCardinallyMinimal P S = (P S ∧ ∀ S', P S' → S.card ≤ S'.card) := by rfl

/-- Characterization of `Optimization.IsCardinallyMinimal`. -/
@[simp]
theorem isCardinallyMinimal_iff {E : Type*} {P : Finset E → Prop} {S : Finset E} :
    IsCardinallyMinimal P S ↔ P S ∧ ∀ S', P S' → S.card ≤ S'.card := Iff.rfl

/-- Every cardinally minimal member of a finite set system is subset-minimal. -/
theorem IsCardinallyMinimal.isSubsetMinimal {E : Type*} {P : Finset E → Prop} {S : Finset E}
    (hS : IsCardinallyMinimal P S) : IsSubsetMinimal P S := by
  refine ⟨hS.1, fun S' hS' hPS' ↦ ?_⟩
  exact Nat.not_lt.mpr (hS.2 S' hPS') (Finset.card_lt_card hS')

/-- Every nonempty predicate on `Finset E` admits a cardinally minimal member. -/
theorem exists_isCardinallyMinimal {E : Type*} {P : Finset E → Prop} (h : ∃ S, P S) :
    ∃ S, IsCardinallyMinimal P S := by
  classical
  have hnat : ∃ n : ℕ, ∃ S : Finset E, S.card = n ∧ P S := by
    rcases h with ⟨S, hPS⟩
    exact ⟨S.card, S, rfl, hPS⟩
  rcases Nat.find_spec hnat with ⟨S, hcard, hPS⟩
  refine ⟨S, hPS, fun S' hPS' ↦ ?_⟩
  rw [hcard]
  exact Nat.find_min' hnat ⟨S', rfl, hPS'⟩

/-- Every nonempty predicate on `Finset E` admits a subset-minimal member. -/
theorem exists_isSubsetMinimal {E : Type*} {P : Finset E → Prop} (h : ∃ S, P S) :
    ∃ S, IsSubsetMinimal P S := by
  rcases exists_isCardinallyMinimal h with ⟨S, hS⟩
  exact ⟨S, hS.isSubsetMinimal⟩

/-- Every set `S` satisfying `P` contains a subset-minimal set `T ⊆ S` satisfying `P`. -/
theorem exists_isSubsetMinimal_subset {E : Type*} {P : Finset E → Prop} {S : Finset E}
    (hPS : P S) : ∃ T ⊆ S, IsSubsetMinimal P T := by
  have hex : ∃ U : Finset E, U ⊆ S ∧ P U := ⟨S, Finset.Subset.rfl, hPS⟩
  rcases exists_isCardinallyMinimal hex with ⟨T, ⟨hTS, hPT⟩, hmin⟩
  refine ⟨T, hTS, hPT, fun T' hT' hPT' ↦ ?_⟩
  have hT'S : T' ⊆ S := hT'.subset.trans hTS
  exact Nat.not_lt.mpr (hmin T' ⟨hT'S, hPT'⟩) (Finset.card_lt_card hT')

/-- For a monotone valuation `v : Finset E → K` and threshold `δ : K`, a finite set `S` is
subset-minimal for `δ ≤ v S` if and only if `δ ≤ v S` and erasing any single element of `S` drops
the value below `δ`. -/
theorem isSubsetMinimal_le_iff_erase_of_monotone {E K : Type*} [DecidableEq E] [Preorder K]
    {v : Finset E → K} (hv : Monotone v) {δ : K} {S : Finset E} :
    IsSubsetMinimal (fun T ↦ δ ≤ v T) S ↔ δ ≤ v S ∧ ∀ i ∈ S, ¬ (δ ≤ v (S.erase i)) := by
  rw [isSubsetMinimal_iff]
  constructor
  · rintro ⟨hS, hmin⟩
    exact ⟨hS, fun i hi ↦ hmin (S.erase i) (Finset.erase_ssubset hi)⟩
  · rintro ⟨hS, herase⟩
    refine ⟨hS, fun S' hS' hδ ↦ ?_⟩
    have hnot : ¬ S ⊆ S' := hS'.not_subset
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨i, hiS, hiS'⟩
    have hsub : S' ⊆ S.erase i := Finset.subset_erase.mpr ⟨hS'.subset, hiS'⟩
    exact herase i hiS (hδ.trans (hv hsub))

end SetSystemMinimality

/-! ### Zero-Shift Normalization -/

section ShiftZero

/-- The zero-shifted set function `S ↦ f S - f ∅`, which vanishes at `∅`. -/
def shiftZero {E K : Type*} [Sub K] (f : Finset E → K) (S : Finset E) : K :=
  f S - f ∅

/-- Definitional formula for `Optimization.shiftZero`. -/
theorem shiftZero_def {E K : Type*} [Sub K] (f : Finset E → K) :
    shiftZero f = fun S ↦ f S - f ∅ := by rfl

/-- Evaluation rule for `Optimization.shiftZero`. -/
@[simp]
theorem shiftZero_apply {E K : Type*} [Sub K] (f : Finset E → K) (S : Finset E) :
    shiftZero f S = f S - f ∅ := by rfl

/-- The zero-shifted set function vanishes at the empty set. -/
theorem shiftZero_empty {E K : Type*} [AddGroup K] (f : Finset E → K) :
    shiftZero f ∅ = 0 := sub_self (f ∅)

/-- Shifting a set function by `f ∅` preserves all discrete marginal returns. -/
theorem marginalReturn_shiftZero {E K : Type*} [DecidableEq E] [AddCommGroup K] (f : Finset E → K)
    (e : E) (S : Finset E) :
    marginalReturn (shiftZero f) e S = marginalReturn f e S := by
  rw [marginalReturn_def, marginalReturn_def, shiftZero_apply, shiftZero_apply,
    sub_sub_sub_cancel_right]

/-- Shifting a set function by `f ∅` preserves monotonicity. -/
theorem monotone_shiftZero_iff {E K : Type*} [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} : Monotone (shiftZero f) ↔ Monotone f := by
  constructor <;> intro hf S T hST
  · have h := hf hST
    rw [shiftZero_apply, shiftZero_apply] at h
    exact sub_le_sub_iff_right (f ∅) |>.mp h
  · rw [shiftZero_apply, shiftZero_apply]
    exact sub_le_sub_right (hf hST) (f ∅)

/-- Shifting a set function by `f ∅` preserves submodularity. -/
theorem isSubmodular_shiftZero_iff {E K : Type*} [DecidableEq E] [AddCommGroup K] [Preorder K]
    [IsOrderedAddMonoid K] {f : Finset E → K} :
    TauCeti.IsSubmodular (shiftZero f) ↔ TauCeti.IsSubmodular f := by
  rw [TauCeti.isSubmodular_def, TauCeti.isSubmodular_def]
  constructor <;> intro hf A B
  · have h := hf A B
    simp only [shiftZero_apply] at h
    have h' : (f (A ⊔ B) + f (A ⊓ B)) - (f ∅ + f ∅) ≤ (f A + f B) - (f ∅ + f ∅) := by
      calc
        (f (A ⊔ B) + f (A ⊓ B)) - (f ∅ + f ∅) = (f (A ⊔ B) - f ∅) + (f (A ⊓ B) - f ∅) := by abel
        _ ≤ (f A - f ∅) + (f B - f ∅) := h
        _ = (f A + f B) - (f ∅ + f ∅) := by abel
    exact sub_le_sub_iff_right (f ∅ + f ∅) |>.mp h'
  · simp only [shiftZero_apply]
    have h := sub_le_sub_right (hf A B) (f ∅ + f ∅)
    calc
      (f (A ⊔ B) - f ∅) + (f (A ⊓ B) - f ∅) = (f (A ⊔ B) + f (A ⊓ B)) - (f ∅ + f ∅) := by abel
      _ ≤ (f A + f B) - (f ∅ + f ∅) := h
      _ = (f A - f ∅) + (f B - f ∅) := by abel

/-- Shifting a set function by `f ∅` preserves supermodularity. -/
theorem isSupermodular_shiftZero_iff {E K : Type*} [DecidableEq E] [AddCommGroup K] [Preorder K]
    [IsOrderedAddMonoid K] {f : Finset E → K} :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular (shiftZero f) ↔
      PaperLib.Optimization.PseudoBoolean.IsSupermodular f := by
  rw [isSupermodular_iff_isSubmodular_neg, isSupermodular_iff_isSubmodular_neg]
  have hneg : (fun A ↦ -shiftZero f A) = shiftZero (fun A ↦ -f A) := by
    funext A
    rw [shiftZero_apply, shiftZero_apply]
    abel
  rw [hneg, isSubmodular_shiftZero_iff]

end ShiftZero

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- The real squared-cardinality function `S ↦ (S.card : ℝ)^2` on `Finset (Fin 2)`. -/
def cardSqRealFinTwo (S : Finset (Fin 2)) : ℝ :=
  (S.card : ℝ) ^ 2

/-- Definitional formula for `Optimization.cardSqRealFinTwo`. -/
theorem cardSqRealFinTwo_def :
    cardSqRealFinTwo = fun S : Finset (Fin 2) ↦ (S.card : ℝ) ^ 2 := by rfl

/-- Evaluation rule for `Optimization.cardSqRealFinTwo`. -/
@[simp]
theorem cardSqRealFinTwo_apply (S : Finset (Fin 2)) :
    cardSqRealFinTwo S = (S.card : ℝ) ^ 2 := by rfl

/-- `cardSqRealFinTwo` is monotone on `Finset (Fin 2)`. -/
theorem monotone_cardSqRealFinTwo : Monotone cardSqRealFinTwo := by
  intro S T hST
  simp only [cardSqRealFinTwo_apply]
  have hcard : (S.card : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hST)
  have hnonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg S.card
  nlinarith [hnonneg]

/-- `cardSqRealFinTwo` is supermodular on `Finset (Fin 2)`. -/
theorem isSupermodular_cardSqRealFinTwo :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular cardSqRealFinTwo := by
  intro A B
  simp only [cardSqRealFinTwo_apply]
  have hsum : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  have hA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have hsumR : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast hsum
  have hAR : ((A ∩ B).card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr hA
  have hBR : ((A ∩ B).card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr hB
  nlinarith

/-- `cardSqRealFinTwo` is not submodular on `Finset (Fin 2)`. -/
theorem not_isSubmodular_cardSqRealFinTwo : ¬ TauCeti.IsSubmodular cardSqRealFinTwo := by
  intro hsub
  have h := hsub.apply ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
  have hunion : ({0} : Finset (Fin 2)) ⊔ ({1} : Finset (Fin 2)) = {0, 1} := rfl
  have hinter : ({0} : Finset (Fin 2)) ⊓ ({1} : Finset (Fin 2)) = ∅ := by decide
  rw [hunion, hinter] at h
  simp only [cardSqRealFinTwo_apply] at h
  have hc0 : ({0} : Finset (Fin 2)).card = 1 := by decide
  have hc1 : ({1} : Finset (Fin 2)).card = 1 := by decide
  have hc01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  have hce : (∅ : Finset (Fin 2)).card = 0 := by decide
  rw [hc0, hc1, hc01, hce] at h
  norm_num at h

/-- Non-vacuity witness: there exists a monotone, supermodular, non-submodular real set function on
`Finset (Fin 2)`. -/
theorem exists_monotone_isSupermodular_real_fin_two :
    ∃ f : Finset (Fin 2) → ℝ,
      Monotone f ∧ PaperLib.Optimization.PseudoBoolean.IsSupermodular f ∧
        ¬ TauCeti.IsSubmodular f :=
  ⟨cardSqRealFinTwo, monotone_cardSqRealFinTwo, isSupermodular_cardSqRealFinTwo,
    not_isSubmodular_cardSqRealFinTwo⟩

/-- Separation witness on `Fin 3`: there exists a set system `P` and a finite subset `S` that is
subset-minimal for `P` but not cardinally minimal for `P`. -/
theorem exists_isSubsetMinimal_not_isCardinallyMinimal :
    ∃ (P : Finset (Fin 3) → Prop) (S : Finset (Fin 3)),
      IsSubsetMinimal P S ∧ ¬ IsCardinallyMinimal P S := by
  let P : Finset (Fin 3) → Prop :=
    fun T ↦ ({0} : Finset (Fin 3)) ⊆ T ∨ ({1, 2} : Finset (Fin 3)) ⊆ T
  refine ⟨P, {1, 2}, ?_, ?_⟩
  · rw [isSubsetMinimal_iff]
    refine ⟨Or.inr Finset.Subset.rfl, fun S' hS' hPS' ↦ ?_⟩
    rcases hPS' with h0 | h12
    · have h0in : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) :=
        hS'.subset (h0 (by simp))
      exact absurd h0in (by decide)
    · exact hS'.not_subset h12
  · rw [isCardinallyMinimal_iff]
    rintro ⟨_, hcard⟩
    have hP0 : P {0} := Or.inl Finset.Subset.rfl
    have hle := hcard {0} hP0
    have hc12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    have hc0 : ({0} : Finset (Fin 3)).card = 1 := by decide
    omega

end Witnesses

end Optimization
