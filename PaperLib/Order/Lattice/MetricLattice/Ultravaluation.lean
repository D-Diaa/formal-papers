/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Lattice.MetricLattice.Basic
public import Mathlib.Order.Sublattice
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Ultravaluations, Ultrametrics, and Finite Subset-Lattice Representation

This module develops difference ultravaluations (`PaperLib.Order.IsUltravaluation`) on distributive
lattices, the induced pseudo-ultrametrics and ultrametrics (`PaperLib.Order.ultravaluationDist`),
function-supremum ultravaluations on subset lattices (`PaperLib.Order.functionSupUltravaluation`),
representation of every ultravaluation on a sublattice of subsets of a finite set, and the sharp
lower-set inequality for `d`-irreducible elements under ultravaluation metrics:

1. **Ultravaluations and ultrametrics**: `PaperLib.Order.IsUltravaluation`,
   `PaperLib.Order.IsUltravaluation.IsPositive`, `PaperLib.Order.ultravaluationDist`,
   `PaperLib.Order.IsUltravaluation.pseudoMetricSpace`,
   `PaperLib.Order.IsUltravaluation.isUltrametricDist`,
   `PaperLib.Order.IsUltravaluation.metricSpace`, and
   `PaperLib.Order.IsUltravaluation.ultravaluationDist_eq_zero_iff_isPositive`.
2. **Function-supremum ultravaluations and finite representation**:
   `PaperLib.Order.functionSupUltravaluation`, `PaperLib.Order.isUltravaluation_functionSup`,
   `PaperLib.Order.isPositive_functionSup_of_pos`, and
   `PaperLib.Order.IsUltravaluation.exists_eq_functionSup_of_finite`.
3. **Sharp inequality for `d`-irreducibles**:
   `PaperLib.Order.IsUltravaluation.min_le_dist_sup_of_isDistIrredOn` proving
   `min (w f g) (w g f) ≤ ultravaluationDist w p (f ⊔ g)` for `d`-irreducible `p` and
   `f, g < p` on a distributive lattice.

## Main declarations

- `PaperLib.Order.IsUltravaluation`, `PaperLib.Order.IsUltravaluation.IsPositive`,
  `PaperLib.Order.ultravaluationDist`, `PaperLib.Order.IsUltravaluation.pseudoMetricSpace`,
  `PaperLib.Order.IsUltravaluation.isUltrametricDist`,
  `PaperLib.Order.IsUltravaluation.metricSpace`,
  `PaperLib.Order.IsUltravaluation.ultravaluationDist_eq_zero_iff_isPositive`.
- `PaperLib.Order.functionSupUltravaluation`, `PaperLib.Order.isUltravaluation_functionSup`,
  `PaperLib.Order.isPositive_functionSup_of_pos`,
  `PaperLib.Order.IsUltravaluation.exists_eq_functionSup_of_finite`.
- `PaperLib.Order.IsUltravaluation.min_le_dist_sup_of_isDistIrredOn`.

## References

- Garrett Birkhoff, *Lattice Theory*, AMS Colloquium Publications, vol. 25, American Mathematical
  Society, 1940, `doi:10.1090/coll/025`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`.
-/

public section

open Set

namespace PaperLib.Order

/-! ### Difference ultravaluations and induced pseudo-ultrametrics -/

section Ultravaluation

variable {α : Type*}

/-- A function `w : α → α → ℝ` on a lattice `α` is a *difference ultravaluation* (or
*ultravaluation*) if it is nonnegative, vanishes whenever `f ≤ g`, and satisfies
`w f g = max (w (f ⊓ h) g) (w f (g ⊔ h))` for all `f, g, h : α`. -/
@[expose]
def IsUltravaluation [Lattice α] (w : α → α → ℝ) : Prop :=
  (∀ f g : α, 0 ≤ w f g) ∧
    (∀ f g : α, f ≤ g → w f g = 0) ∧
    (∀ f g h : α, w f g = max (w (f ⊓ h) g) (w f (g ⊔ h)))

/-- Definitional unfolding of `PaperLib.Order.IsUltravaluation`. -/
lemma isUltravaluation_def [Lattice α] (w : α → α → ℝ) :
    IsUltravaluation w =
      ((∀ f g : α, 0 ≤ w f g) ∧ (∀ f g : α, f ≤ g → w f g = 0) ∧
        (∀ f g h : α, w f g = max (w (f ⊓ h) g) (w f (g ⊔ h)))) := rfl

/-- An ultravaluation `w` is *positive* if `w f g = 0 → f ≤ g`. -/
@[expose]
def IsUltravaluation.IsPositive [LE α] (w : α → α → ℝ) : Prop :=
  ∀ f g : α, w f g = 0 → f ≤ g

/-- Definitional unfolding of `PaperLib.Order.IsUltravaluation.IsPositive`. -/
lemma isUltravaluation_isPositive_def [LE α] (w : α → α → ℝ) :
    IsUltravaluation.IsPositive w = ∀ f g : α, w f g = 0 → f ≤ g := rfl

/-- The symmetric distance `max (w f g) (w g f)` induced by an ultravaluation `w`. -/
@[expose]
def ultravaluationDist (w : α → α → ℝ) (f g : α) : ℝ :=
  max (w f g) (w g f)

/-- Definitional unfolding of `PaperLib.Order.ultravaluationDist`. -/
lemma ultravaluationDist_def (w : α → α → ℝ) (f g : α) :
    ultravaluationDist w f g = max (w f g) (w g f) := rfl

variable [Lattice α]

lemma IsUltravaluation.nonneg {w : α → α → ℝ} (hw : IsUltravaluation w) (f g : α) :
    0 ≤ w f g :=
  hw.1 f g

lemma IsUltravaluation.le_eq_zero {w : α → α → ℝ} (hw : IsUltravaluation w) {f g : α}
    (hfg : f ≤ g) : w f g = 0 :=
  hw.2.1 f g hfg

lemma IsUltravaluation.self {w : α → α → ℝ} (hw : IsUltravaluation w) (f : α) :
    w f f = 0 :=
  hw.le_eq_zero le_rfl

lemma IsUltravaluation.cut {w : α → α → ℝ} (hw : IsUltravaluation w) (f g h : α) :
    w f g = max (w (f ⊓ h) g) (w f (g ⊔ h)) :=
  hw.2.2 f g h

/-- Monotonicity of an ultravaluation in its first argument. -/
theorem IsUltravaluation.le_left {w : α → α → ℝ} (hw : IsUltravaluation w)
    {f₁ f₂ : α} (h : f₁ ≤ f₂) (g : α) :
    w f₁ g ≤ w f₂ g := by
  have hcut := hw.cut f₂ g f₁
  rw [inf_eq_right.mpr h] at hcut
  exact hcut ▸ le_max_left _ _

/-- Antitonicity of an ultravaluation in its second argument. -/
theorem IsUltravaluation.le_right {w : α → α → ℝ} (hw : IsUltravaluation w)
    (f : α) {g₁ g₂ : α} (h : g₁ ≤ g₂) :
    w f g₂ ≤ w f g₁ := by
  have hcut := hw.cut f g₁ g₂
  rw [sup_eq_right.mpr h] at hcut
  exact hcut ▸ le_max_right _ _

/-- Cut-law simplification `w (f ⊔ g) g = w f g`. -/
theorem IsUltravaluation.sup_left_eq {w : α → α → ℝ} (hw : IsUltravaluation w) (f g : α) :
    w (f ⊔ g) g = w f g := by
  have hcut := hw.cut (f ⊔ g) g f
  rw [sup_comm g f, hw.self, (inf_eq_right.mpr le_sup_left),
    max_eq_left (hw.nonneg f g)] at hcut
  exact hcut

/-- Cut-law simplification `w f (f ⊓ g) = w f g`. -/
theorem IsUltravaluation.inf_right_eq {w : α → α → ℝ} (hw : IsUltravaluation w) (f g : α) :
    w f (f ⊓ g) = w f g := by
  have hcut := hw.cut f (f ⊓ g) g
  have hsup : (f ⊓ g) ⊔ g = g := sup_eq_right.mpr inf_le_right
  rw [hsup, hw.le_eq_zero le_rfl, max_eq_right (hw.nonneg f g)] at hcut
  exact hcut

/-- Ultrametric inequality `w f h ≤ max (w f g) (w g h)` for any ultravaluation `w`. -/
theorem IsUltravaluation.ultra_triangle {w : α → α → ℝ} (hw : IsUltravaluation w) (f g h : α) :
    w f h ≤ max (w f g) (w g h) := by
  rw [hw.cut f h g]
  exact max_le ((hw.le_left inf_le_right h).trans (le_max_right _ _))
    ((hw.le_right f le_sup_right).trans (le_max_left _ _))

/-- Symmetrized ultrametric inequality for `PaperLib.Order.ultravaluationDist`. -/
theorem IsUltravaluation.dist_triangle_max {w : α → α → ℝ} (hw : IsUltravaluation w)
    (f g h : α) :
    ultravaluationDist w f h ≤ max (ultravaluationDist w f g) (ultravaluationDist w g h) := by
  simp only [ultravaluationDist_def]
  refine max_le ?_ ?_
  · exact (hw.ultra_triangle f g h).trans
      (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hw.ultra_triangle h g f).trans
      (max_le ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_left _ _)))

/-- Any ultravaluation on a lattice induces a `PseudoMetricSpace` via
`PaperLib.Order.ultravaluationDist`. -/
@[expose, instance_reducible]
noncomputable def IsUltravaluation.pseudoMetricSpace {w : α → α → ℝ} (hw : IsUltravaluation w) :
    PseudoMetricSpace α where
  dist := ultravaluationDist w
  dist_self f := by simp [ultravaluationDist_def, hw.self]
  dist_comm f g := by simp [ultravaluationDist_def, max_comm]
  dist_triangle x y z := by
    have hmax := hw.dist_triangle_max x y z
    have hxy : 0 ≤ ultravaluationDist w x y := le_max_of_le_left (hw.nonneg x y)
    have hyz : 0 ≤ ultravaluationDist w y z := le_max_of_le_left (hw.nonneg y z)
    exact hmax.trans (max_le (le_add_of_nonneg_right hyz) (le_add_of_nonneg_left hxy))
  edist_dist x y := (ENNReal.coe_nnreal_eq _).symm

/-- `PaperLib.Order.ultravaluationDist` satisfies Mathlib's `IsUltrametricDist` inequality. -/
theorem IsUltravaluation.isUltrametricDist {w : α → α → ℝ} (hw : IsUltravaluation w) :
    @IsUltrametricDist α hw.pseudoMetricSpace.toDist :=
  @IsUltrametricDist.mk α hw.pseudoMetricSpace.toDist hw.dist_triangle_max

/-- Point separation for `PaperLib.Order.ultravaluationDist` holds if and only if `w` is
positive. -/
theorem IsUltravaluation.ultravaluationDist_eq_zero_iff_isPositive {w : α → α → ℝ}
    (hw : IsUltravaluation w) :
    (∀ f g : α, ultravaluationDist w f g = 0 → f = g) ↔ IsUltravaluation.IsPositive w := by
  refine ⟨fun hsep f g hw0 ↦ ?_, fun hpos f g h0 ↦ ?_⟩
  · have hd : ultravaluationDist w f (f ⊓ g) = 0 := by
      rw [ultravaluationDist_def, hw.inf_right_eq, hw0, hw.le_eq_zero inf_le_left, max_self]
    exact (hsep f (f ⊓ g) hd).le.trans inf_le_right
  · rw [ultravaluationDist_def, max_eq_iff] at h0
    rcases h0 with ⟨hwfg, hle⟩ | ⟨hwgf, hle⟩
    · have hgf : w g f = 0 := le_antisymm (hle.trans hwfg.le) (hw.nonneg g f)
      exact le_antisymm (hpos f g hwfg) (hpos g f hgf)
    · have hfg : w f g = 0 := le_antisymm (hle.trans hwgf.le) (hw.nonneg f g)
      exact le_antisymm (hpos f g hfg) (hpos g f hwgf)

/-- Any positive ultravaluation on a lattice induces a `MetricSpace` via
`PaperLib.Order.ultravaluationDist`. -/
@[expose, instance_reducible]
noncomputable def IsUltravaluation.metricSpace {w : α → α → ℝ} (hw : IsUltravaluation w)
    (hpos : IsUltravaluation.IsPositive w) : MetricSpace α :=
  { hw.pseudoMetricSpace with
    eq_of_dist_eq_zero := fun {f g} h ↦ by
      change ultravaluationDist w f g = 0 at h
      exact hw.ultravaluationDist_eq_zero_iff_isPositive.mpr hpos f g h }

end Ultravaluation

/-! ### Function-supremum ultravaluations and finite representation -/

section FunctionSup

/-- Weight-function supremum ultravaluation `max 0 (sSup (κ '' (A \ B)))` on subsets of `X`. -/
@[expose]
noncomputable def functionSupUltravaluation {X : Type*} (κ : X → ℝ) (A B : Set X) : ℝ :=
  max 0 (sSup (κ '' (A \ B)))

/-- Definitional unfolding of `PaperLib.Order.functionSupUltravaluation`. -/
lemma functionSupUltravaluation_def {X : Type*} (κ : X → ℝ) (A B : Set X) :
    functionSupUltravaluation κ A B = max 0 (sSup (κ '' (A \ B))) := rfl

@[simp, grind =]
lemma functionSupUltravaluation_self {X : Type*} (κ : X → ℝ) (A : Set X) :
    functionSupUltravaluation κ A A = 0 := by
  simp [functionSupUltravaluation_def]

@[simp, grind =]
lemma functionSupUltravaluation_empty_left {X : Type*} (κ : X → ℝ) (B : Set X) :
    functionSupUltravaluation κ ∅ B = 0 := by
  simp [functionSupUltravaluation_def]

private lemma functionSup_cut {X : Type*} (κ : X → ℝ) (A B C : Set X)
    (hb1 : BddAbove (κ '' ((A ∩ C) \ B))) (hb2 : BddAbove (κ '' (A \ (B ∪ C)))) :
    functionSupUltravaluation κ A B =
      max (functionSupUltravaluation κ (A ∩ C) B) (functionSupUltravaluation κ A (B ∪ C)) := by
  have hsplit : A \ B = (A ∩ C) \ B ∪ A \ (B ∪ C) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
    tauto
  have him : κ '' (A \ B) = κ '' ((A ∩ C) \ B) ∪ κ '' (A \ (B ∪ C)) := by
    rw [hsplit, Set.image_union]
  rw [functionSupUltravaluation_def, functionSupUltravaluation_def,
    functionSupUltravaluation_def]
  rcases ((A ∩ C) \ B).eq_empty_or_nonempty with h1 | h1 <;>
    rcases (A \ (B ∪ C)).eq_empty_or_nonempty with h2 | h2
  · have hAB : A \ B = ∅ := by rw [hsplit, h1, h2, Set.empty_union]
    simp [h1, h2, hAB]
  · have hAB : A \ B = A \ (B ∪ C) := by rw [hsplit, h1, Set.empty_union]
    simp [h1, hAB]
  · have hAB : A \ B = (A ∩ C) \ B := by rw [hsplit, h2, Set.union_empty]
    simp [h2, hAB]
  · rw [him, csSup_union hb1 (h1.image κ) hb2 (h2.image κ)]
    ac_rfl

/-- On any set `X`, `PaperLib.Order.functionSupUltravaluation` defines an ultravaluation on `Set X`
whenever `κ` is bounded above on every `A \ B` (in particular whenever `κ` is bounded above
or `X` is finite). -/
theorem isUltravaluation_functionSup_set {X : Type*} (κ : X → ℝ)
    (hbdd : ∀ A B : Set X, BddAbove (κ '' (A \ B))) :
    IsUltravaluation (functionSupUltravaluation κ) :=
  ⟨fun _ _ ↦ le_max_left _ _, fun _ _ hAB ↦ by
    simp [functionSupUltravaluation_def, Set.sdiff_eq_empty.mpr hAB],
   fun A B C ↦ functionSup_cut κ A B C (hbdd (A ∩ C) B) (hbdd A (B ∪ C))⟩

/-- Restriction of `PaperLib.Order.functionSupUltravaluation` to any sublattice
`L : Sublattice (Set X)` is an ultravaluation. -/
theorem isUltravaluation_functionSup {X : Type*} (L : Sublattice (Set X)) (κ : X → ℝ)
    (hbdd : ∀ A B : L, BddAbove (κ '' ((A : Set X) \ B))) :
    IsUltravaluation (fun A B : L ↦ functionSupUltravaluation κ (A : Set X) (B : Set X)) :=
  ⟨fun _ _ ↦ le_max_left _ _, fun _ _ hAB ↦ by
    simp [functionSupUltravaluation_def, Set.sdiff_eq_empty.mpr hAB],
   fun A B C ↦ by
    dsimp only
    rw [Sublattice.coe_inf, Sublattice.coe_sup]
    exact functionSup_cut κ A B C
      (by simpa only [Sublattice.coe_inf] using hbdd (A ⊓ C) B)
      (by simpa only [Sublattice.coe_sup] using hbdd A (B ⊔ C))⟩

/-- If `κ` is strictly positive and bounded above on differences in `L`, then
`PaperLib.Order.functionSupUltravaluation` is a positive ultravaluation on `L`. -/
theorem isPositive_functionSup_of_pos {X : Type*} (L : Sublattice (Set X)) {κ : X → ℝ}
    (hpos : ∀ x : X, 0 < κ x) (hbdd : ∀ A B : L, BddAbove (κ '' ((A : Set X) \ B))) :
    IsUltravaluation.IsPositive
      (fun A B : L ↦ functionSupUltravaluation κ (A : Set X) (B : Set X)) := by
  intro A B h0
  by_contra hnot
  obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hnot
  have hx_mem : κ x ∈ κ '' ((A : Set X) \ B) := ⟨x, ⟨hxA, hxB⟩, rfl⟩
  have hle : κ x ≤ functionSupUltravaluation κ (A : Set X) (B : Set X) :=
    (le_csSup (hbdd A B) hx_mem).trans (le_max_right _ _)
  linarith [hpos x]

/-- On a finite set `X`, every ultravaluation `w` on a sublattice `L` of `Set X` has the form
`functionSupUltravaluation κ` for a nonnegative weight `κ : X → ℝ`. -/
theorem IsUltravaluation.exists_eq_functionSup_of_finite {X : Type*} [Finite X]
    (L : Sublattice (Set X)) {w : L → L → ℝ} (hw : IsUltravaluation w) :
    ∃ κ : X → ℝ, (∀ x : X, 0 ≤ κ x) ∧
      ∀ A B : L, w A B = functionSupUltravaluation κ (A : Set X) (B : Set X) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let κ : X → ℝ := fun x ↦
    sInf {r : ℝ | ∃ C D : L, x ∈ (C : Set X) ∧ x ∉ (D : Set X) ∧ r = w C D}
  have hκ_nonneg : ∀ x : X, 0 ≤ κ x := fun x ↦
    Real.sInf_nonneg fun r ⟨C, D, _, _, hr⟩ ↦ hr ▸ hw.nonneg C D
  refine ⟨κ, hκ_nonneg, fun A B ↦ ?_⟩
  have hupper : ∀ A B : L, functionSupUltravaluation κ (A : Set X) (B : Set X) ≤ w A B := by
    intro A B
    rw [functionSupUltravaluation_def]
    refine max_le (hw.nonneg A B) ?_
    rcases ((A : Set X) \ B).eq_empty_or_nonempty with hemp | hne
    · simp [hemp, hw.nonneg A B]
    · refine csSup_le (hne.image κ) ?_
      rintro _ ⟨y, ⟨hyA, hyB⟩, rfl⟩
      have hbdd_y :
          BddBelow {r : ℝ | ∃ C D : L, y ∈ (C : Set X) ∧ y ∉ (D : Set X) ∧ r = w C D} :=
        ⟨0, fun _ ⟨C, D, _, _, hr⟩ ↦ hr ▸ hw.nonneg C D⟩
      exact csInf_le hbdd_y ⟨A, B, hyA, hyB, rfl⟩
  have hlower : ∀ n : ℕ, ∀ A B : L, ((A : Set X) \ B).toFinset.card = n →
      w A B ≤ functionSupUltravaluation κ (A : Set X) (B : Set X) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A B hcard
      by_contra! hlt
      have hwpos : 0 < w A B :=
        (le_max_left 0 (sSup (κ '' ((A : Set X) \ B)))).trans_lt hlt
      have hdiff_ne : ((A : Set X) \ B).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hw0 : w A B = 0 := hw.le_eq_zero hemp
        linarith
      obtain ⟨y, hyA, hyB⟩ := hdiff_ne
      have hκy_lt : κ y < w A B := by
        have hbdd : BddAbove (κ '' ((A : Set X) \ B)) := Set.toFinite _ |>.bddAbove
        have hle : κ y ≤ functionSupUltravaluation κ (A : Set X) (B : Set X) :=
          (le_csSup hbdd ⟨y, ⟨hyA, hyB⟩, rfl⟩).trans (le_max_right _ _)
        exact hle.trans_lt hlt
      have hne_y : {r : ℝ | ∃ C D : L, y ∈ (C : Set X) ∧ y ∉ (D : Set X) ∧ r = w C D}.Nonempty :=
        ⟨w A B, A, B, hyA, hyB, rfl⟩
      have hbdd_y :
          BddBelow {r : ℝ | ∃ C D : L, y ∈ (C : Set X) ∧ y ∉ (D : Set X) ∧ r = w C D} :=
        ⟨0, fun _ ⟨C, D, _, _, hr⟩ ↦ hr ▸ hw.nonneg C D⟩
      obtain ⟨_, ⟨C, D, hyC, hyD, rfl⟩, hCD_lt⟩ := (csInf_lt_iff hbdd_y hne_y).mp hκy_lt
      let C' : L := C ⊓ A
      let D' : L := D ⊔ B
      have hC'D'_lt : w C' D' < w A B := by
        have h1 : w C' D' ≤ w C D' := hw.le_left inf_le_left D'
        have h2 : w C D' ≤ w C D := hw.le_right C le_sup_left
        linarith
      have hyC' : y ∈ (C' : Set X) := ⟨hyC, hyA⟩
      have hyD' : y ∉ (D' : Set X) := fun h ↦ h.elim hyD hyB
      have hcut1 : w A B = max (w C' B) (w A (B ⊔ C')) := by
        have h := hw.cut A B C'
        have hAC' : A ⊓ C' = C' := inf_eq_right.mpr inf_le_right
        rwa [hAC'] at h
      have hcut2 : w C' B = max (w (C' ⊓ D') B) (w C' D') := by
        have h := hw.cut C' B D'
        have hBD' : B ⊔ D' = D' := sup_eq_right.mpr le_sup_right
        rwa [hBD'] at h
      have hcut3 : w A (B ⊔ C') = max (w (A ⊓ D') (B ⊔ C')) (w A (C' ⊔ D')) := by
        have h := hw.cut A (B ⊔ C') D'
        have hBCD' : (B ⊔ C') ⊔ D' = C' ⊔ D' := by
          rw [sup_assoc, sup_comm C' D', ← sup_assoc, sup_eq_right.mpr le_sup_right, sup_comm]
        rwa [hBCD'] at h
      have hcard_lt : ∀ P Q : L, (P : Set X) \ Q ⊂ (A : Set X) \ B →
          ((P : Set X) \ Q).toFinset.card < n := by
        intro P Q hss
        rw [← hcard]
        refine Finset.card_lt_card ?_
        simpa only [Set.toFinset_ssubset_toFinset] using hss
      have hsub1 : ((C' ⊓ D' : L) : Set X) \ B ⊂ (A : Set X) \ B := by
        refine ⟨fun z hz ↦ ⟨hz.1.1.2, hz.2⟩, ?_⟩
        intro hmem
        exact hyD' (hmem ⟨hyA, hyB⟩).1.2
      have hsub2 : ((A ⊓ D' : L) : Set X) \ ((B ⊔ C' : L) : Set X) ⊂ (A : Set X) \ B := by
        refine ⟨fun z hz ↦ ⟨hz.1.1, fun hzB ↦ hz.2 (Or.inl hzB)⟩, ?_⟩
        intro hmem
        exact (hmem ⟨hyA, hyB⟩).2 (Or.inr hyC')
      have hsub3 : (A : Set X) \ ((C' ⊔ D' : L) : Set X) ⊂ (A : Set X) \ B := by
        refine ⟨fun z hz ↦ ⟨hz.1, fun hzB ↦ hz.2 (Or.inr (Or.inr hzB))⟩, ?_⟩
        intro hmem
        exact (hmem ⟨hyA, hyB⟩).2 (Or.inl hyC')
      have hbound : ∀ P Q : L, (P : Set X) \ Q ⊆ (A : Set X) \ B →
          functionSupUltravaluation κ (P : Set X) (Q : Set X) ≤
            functionSupUltravaluation κ (A : Set X) (B : Set X) := by
        intro P Q hsub
        rw [functionSupUltravaluation_def, functionSupUltravaluation_def]
        rcases ((P : Set X) \ Q).eq_empty_or_nonempty with hemp | hne
        · simp [hemp]
        · refine max_le (le_max_left _ _) ((csSup_le (hne.image κ) ?_).trans (le_max_right _ _))
          rintro _ ⟨z, hz, rfl⟩
          have hbdd : BddAbove (κ '' ((A : Set X) \ B)) := Set.toFinite _ |>.bddAbove
          exact le_csSup hbdd ⟨z, hsub hz, rfl⟩
      have hw1 : w (C' ⊓ D') B < w A B :=
        (ih _ (hcard_lt _ _ hsub1) _ _ rfl).trans_lt
          ((hbound _ _ hsub1.subset).trans_lt hlt)
      have hw2 : w (A ⊓ D') (B ⊔ C') < w A B :=
        (ih _ (hcard_lt _ _ hsub2) _ _ rfl).trans_lt
          ((hbound _ _ hsub2.subset).trans_lt hlt)
      have hw3 : w A (C' ⊔ D') < w A B :=
        (ih _ (hcard_lt _ _ hsub3) _ _ rfl).trans_lt
          ((hbound _ _ hsub3.subset).trans_lt hlt)
      have hcut_eq :
          w A B = max (max (w (C' ⊓ D') B) (w C' D'))
            (max (w (A ⊓ D') (B ⊔ C')) (w A (C' ⊔ D'))) := by
        rw [hcut1, hcut2, hcut3]
      have hmax_lt :
          max (max (w (C' ⊓ D') B) (w C' D'))
            (max (w (A ⊓ D') (B ⊔ C')) (w A (C' ⊔ D'))) < w A B :=
        max_lt (max_lt hw1 hC'D'_lt) (max_lt hw2 hw3)
      linarith
  exact le_antisymm (hlower _ A B rfl) (hupper A B)

end FunctionSup

/-! ### Sharp inequality for `d`-irreducible elements under ultravaluation metrics -/

section UltraIrred

/-- For an ultravaluation `w` on a distributive lattice, if `p` is `d_w`-irreducible and
`f, g < p`, then `min (w f g) (w g f) ≤ ultravaluationDist w p (f ⊔ g)`. -/
theorem IsUltravaluation.min_le_dist_sup_of_isDistIrredOn {α : Type*} [DistribLattice α]
    {w : α → α → ℝ} (hw : IsUltravaluation w)
    {p f g : α} (hp : PaperLib.Metric.IsDistIrredOn (ultravaluationDist w) p)
    (hf : f < p) (hg : g < p) :
    min (w f g) (w g f) ≤ ultravaluationDist w p (f ⊔ g) := by
  have hpf : ultravaluationDist w p f = w p f := by
    rw [ultravaluationDist_def, hw.le_eq_zero hf.le, max_eq_left (hw.nonneg p f)]
  have hpg : ultravaluationDist w p g = w p g := by
    rw [ultravaluationDist_def, hw.le_eq_zero hg.le, max_eq_left (hw.nonneg p g)]
  have hpfg : ultravaluationDist w p (f ⊔ g) = w p (f ⊔ g) := by
    rw [ultravaluationDist_def, hw.le_eq_zero (sup_le hf.le hg.le),
      max_eq_left (hw.nonneg p (f ⊔ g))]
  have hcf := hw.cut p f g
  rw [inf_eq_right.mpr hg.le] at hcf
  have hcg := hw.cut p g f
  rw [inf_eq_right.mpr hf.le, sup_comm g f] at hcg
  have hdist := hp f g
  rw [hpf, hpg, hpfg, hcf, hcg] at hdist
  have hle1 : min (w g f) (w f g) ≤ max (w g f) (w p (f ⊔ g)) :=
    (min_le_left _ _).trans (le_max_left _ _)
  have hle2 : min (w g f) (w f g) ≤ max (w f g) (w p (f ⊔ g)) :=
    (min_le_right _ _).trans (le_max_left _ _)
  rw [min_comm (w f g) (w g f), hpfg]
  exact (le_min hle1 hle2).trans hdist

end UltraIrred

end PaperLib.Order
