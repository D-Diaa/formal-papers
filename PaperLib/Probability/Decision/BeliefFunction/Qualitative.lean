module

public import PaperLib.Probability.Decision.BeliefFunction.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qualitative Uncertainty Orderings and Finite Representations

This module formalizes qualitative uncertainty orderings on `Set W` over an arbitrary
universe-polymorphic carrier `W : Type*` and proves complete finite characterizations for
normalized capacities, Dempster–Shafer belief functions (Wong–Yao–Bollmann), and finitely additive
probability measures (Kraft–Pratt–Seidenberg / Scott), together with strict `Fin 3` separations:

- **Qualitative axioms and measures** (`PaperLib.ProbabilityTheory.IsTotalPreorderRel`,
  `PaperLib.ProbabilityTheory.IsLinearOrderRel`, `PaperLib.ProbabilityTheory.measurePreorder`,
  `PaperLib.ProbabilityTheory.SatisfiesQualBounds`,
  `PaperLib.ProbabilityTheory.SatisfiesQualNontriv`,
  `PaperLib.ProbabilityTheory.SatisfiesQualMono`, `PaperLib.ProbabilityTheory.SatisfiesQualPM`,
  `PaperLib.ProbabilityTheory.SatisfiesQualKPS`, `PaperLib.ProbabilityTheory.IsUncertaintyMeasure`,
  `PaperLib.ProbabilityTheory.IsCapacity`, `PaperLib.ProbabilityTheory.IsFiniteAdditiveProb`,
  `PaperLib.ProbabilityTheory.AgreesWith`, `PaperLib.ProbabilityTheory.SatisfiesMeasurePM`,
  `PaperLib.ProbabilityTheory.SatisfiesMeasureKPS`).
- **Finite characterizations** (`PaperLib.ProbabilityTheory.exists_capacity_agreesWith_iff`,
  `PaperLib.ProbabilityTheory.exists_uncertaintyMeasure_agreesWith_iff`,
  `PaperLib.ProbabilityTheory.exists_beliefFn_agreesWith_iff`,
  `PaperLib.ProbabilityTheory.exists_probMeasure_agreesWith_iff`,
  `PaperLib.ProbabilityTheory.exists_isProbDist_agreesWith_iff`,
  `PaperLib.ProbabilityTheory.exists_finiteAdditiveProb_agreesWith_iff`,
  `PaperLib.ProbabilityTheory.exists_probMeasure_agreesWith_linear_iff`, and `Fin 3` separations).
-/

public section

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Qualitative uncertainty orderings and axioms -/

section QualitativeOrderings

/-- Total preorder relation on `α`: total (`r x y ∨ r y x`) and transitive. -/
def IsTotalPreorderRel {α : Type*} (r : α → α → Prop) : Prop :=
  (∀ x y, r x y ∨ r y x) ∧ ∀ x y z, r x y → r y z → r x z

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsTotalPreorderRel`. -/
theorem isTotalPreorderRel_def {α : Type*} (r : α → α → Prop) :
    IsTotalPreorderRel r = ((∀ x y, r x y ∨ r y x) ∧ ∀ x y z, r x y → r y z → r x z) := (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsTotalPreorderRel`. -/
@[grind =] theorem isTotalPreorderRel_iff {α : Type*} (r : α → α → Prop) :
    IsTotalPreorderRel r ↔ (∀ x y, r x y ∨ r y x) ∧ ∀ x y z, r x y → r y z → r x z := (Iff.rfl)

/-- Totality of a total preorder relation. -/
theorem IsTotalPreorderRel.total {α : Type*} {r : α → α → Prop}
    (hr : IsTotalPreorderRel r) (x y : α) : r x y ∨ r y x := hr.1 x y

/-- Transitivity of a total preorder relation. -/
theorem IsTotalPreorderRel.trans {α : Type*} {r : α → α → Prop}
    (hr : IsTotalPreorderRel r) {x y z : α} (hxy : r x y) (hyz : r y z) : r x z :=
  hr.2 x y z hxy hyz

/-- Reflexivity of a total preorder relation. -/
theorem IsTotalPreorderRel.refl {α : Type*} {r : α → α → Prop}
    (hr : IsTotalPreorderRel r) (x : α) : r x x := (hr.total x x).elim id id

/-- The order relation `(· ≤ ·)` on any `LinearOrder` is a total preorder. -/
theorem isTotalPreorderRel_le {α : Type*} [LinearOrder α] :
    IsTotalPreorderRel (fun x y : α ↦ x ≤ y) := ⟨le_total, fun _ _ _ ↦ le_trans⟩

/-- Antisymmetric total preorder relation on `α`. -/
def IsLinearOrderRel {α : Type*} (r : α → α → Prop) : Prop :=
  IsTotalPreorderRel r ∧ ∀ ⦃x y⦄, r x y → r y x → x = y

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsLinearOrderRel`. -/
theorem isLinearOrderRel_def {α : Type*} (r : α → α → Prop) :
    IsLinearOrderRel r = (IsTotalPreorderRel r ∧ ∀ ⦃x y⦄, r x y → r y x → x = y) := (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsLinearOrderRel`. -/
@[grind =] theorem isLinearOrderRel_iff {α : Type*} (r : α → α → Prop) :
    IsLinearOrderRel r ↔ IsTotalPreorderRel r ∧ ∀ ⦃x y⦄, r x y → r y x → x = y := (Iff.rfl)

/-- Underlying total preorder of a linear order relation. -/
theorem IsLinearOrderRel.isTotalPreorderRel {α : Type*} {r : α → α → Prop}
    (hr : IsLinearOrderRel r) : IsTotalPreorderRel r := hr.1

/-- Antisymmetry of a linear order relation. -/
theorem IsLinearOrderRel.antisymm {α : Type*} {r : α → α → Prop}
    (hr : IsLinearOrderRel r) {x y : α} (hxy : r x y) (hyx : r y x) : x = y := hr.2 hxy hyx

/-- The order relation `(· ≤ ·)` on any `LinearOrder` is a linear order relation. -/
theorem isLinearOrderRel_le {α : Type*} [LinearOrder α] :
    IsLinearOrderRel (fun x y : α ↦ x ≤ y) := ⟨isTotalPreorderRel_le, fun _ _ ↦ le_antisymm⟩

/-- Measure-induced preorder `X ≼_μ Y ↔ μ X ≤ μ Y` associated to `μ : α → ℝ`. -/
def measurePreorder {α : Type*} (μ : α → ℝ) (X Y : α) : Prop := μ X ≤ μ Y

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.measurePreorder`. -/
theorem measurePreorder_def {α : Type*} (μ : α → ℝ) :
    measurePreorder μ = fun X Y ↦ μ X ≤ μ Y := (rfl)

/-- Evaluation characterization of `PaperLib.ProbabilityTheory.measurePreorder`. -/
@[simp, grind =] theorem measurePreorder_iff {α : Type*} (μ : α → ℝ) (X Y : α) :
    measurePreorder μ X Y ↔ μ X ≤ μ Y := (Iff.rfl)

/-- Any real-valued function induces a total preorder via `measurePreorder`. -/
theorem isTotalPreorderRel_measurePreorder {α : Type*} (μ : α → ℝ) :
    IsTotalPreorderRel (measurePreorder μ) :=
  ⟨fun X Y ↦ le_total (μ X) (μ Y), fun _ _ _ ↦ le_trans⟩

section QualAxioms
variable {W : Type*}

/-- Qualitative bounds (`Q1`): `∅` is minimum and `Set.univ` is maximum under `r`. -/
def SatisfiesQualBounds (r : Set W → Set W → Prop) : Prop := ∀ X, r ∅ X ∧ r X Set.univ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.SatisfiesQualBounds`. -/
theorem satisfiesQualBounds_def (r : Set W → Set W → Prop) :
    SatisfiesQualBounds r = (∀ X, r ∅ X ∧ r X Set.univ) := (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.SatisfiesQualBounds`. -/
@[grind =] theorem satisfiesQualBounds_iff (r : Set W → Set W → Prop) :
    SatisfiesQualBounds r ↔ ∀ X, r ∅ X ∧ r X Set.univ := (Iff.rfl)

/-- Qualitative nontriviality (`Q2`): `Set.univ` strictly exceeds `∅` (`¬ r Set.univ ∅`). -/
def SatisfiesQualNontriv (r : Set W → Set W → Prop) : Prop := ¬ r Set.univ ∅

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.SatisfiesQualNontriv`. -/
theorem satisfiesQualNontriv_def (r : Set W → Set W → Prop) :
    SatisfiesQualNontriv r = ¬ r Set.univ ∅ := (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.SatisfiesQualNontriv`. -/
@[simp, grind =] theorem satisfiesQualNontriv_iff (r : Set W → Set W → Prop) :
    SatisfiesQualNontriv r ↔ ¬ r Set.univ ∅ := (Iff.rfl)

/-- Qualitative monotonicity (`Q3`): subset inclusion implies `r`-precedence. -/
def SatisfiesQualMono (r : Set W → Set W → Prop) : Prop := ∀ ⦃X Y⦄, X ⊆ Y → r X Y

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.SatisfiesQualMono`. -/
theorem satisfiesQualMono_def (r : Set W → Set W → Prop) :
    SatisfiesQualMono r = ∀ ⦃X Y⦄, X ⊆ Y → r X Y := (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.SatisfiesQualMono`. -/
@[grind =] theorem satisfiesQualMono_iff (r : Set W → Set W → Prop) :
    SatisfiesQualMono r ↔ ∀ ⦃X Y⦄, X ⊆ Y → r X Y := (Iff.rfl)

/-- Wong–Yao–Bollmann pre-monotonicity (`PM`): strict nested precedence `X ⊂ Y`, `X ≺ Y`
is preserved under adjoining any set `Z` disjoint from `Y`. -/
def SatisfiesQualPM (r : Set W → Set W → Prop) : Prop :=
  ∀ ⦃X Y Z⦄, X ⊂ Y → (r X Y ∧ ¬ r Y X) → Disjoint Y Z →
    (r (X ∪ Z) (Y ∪ Z) ∧ ¬ r (Y ∪ Z) (X ∪ Z))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.SatisfiesQualPM`. -/
theorem satisfiesQualPM_def (r : Set W → Set W → Prop) :
    SatisfiesQualPM r = ∀ ⦃X Y Z⦄, X ⊂ Y → (r X Y ∧ ¬ r Y X) → Disjoint Y Z →
      (r (X ∪ Z) (Y ∪ Z) ∧ ¬ r (Y ∪ Z) (X ∪ Z)) := (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.SatisfiesQualPM`. -/
@[grind =] theorem satisfiesQualPM_iff (r : Set W → Set W → Prop) :
    SatisfiesQualPM r ↔ ∀ ⦃X Y Z⦄, X ⊂ Y → (r X Y ∧ ¬ r Y X) → Disjoint Y Z →
      (r (X ∪ Z) (Y ∪ Z) ∧ ¬ r (Y ∪ Z) (X ∪ Z)) := (Iff.rfl)

/-- Kraft–Pratt–Seidenberg cancellation (`KPS_m`): balanced pairs with prefix `X_i ≼ Y_i`
satisfy `Y_m ≼ X_m`. -/
def SatisfiesQualKPS (r : Set W → Set W → Prop) (m : ℕ) : Prop :=
  ∀ (X Y : Fin (m + 1) → Set W), (∀ i : Fin m, r (X i.castSucc) (Y i.castSucc)) →
    (∀ w : W, Nat.card {i : Fin (m + 1) // w ∈ X i} =
      Nat.card {i : Fin (m + 1) // w ∈ Y i}) → r (Y (Fin.last m)) (X (Fin.last m))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.SatisfiesQualKPS`. -/
theorem satisfiesQualKPS_def (r : Set W → Set W → Prop) (m : ℕ) :
    SatisfiesQualKPS r m = (∀ (X Y : Fin (m + 1) → Set W),
      (∀ i : Fin m, r (X i.castSucc) (Y i.castSucc)) →
      (∀ w : W, Nat.card {i : Fin (m + 1) // w ∈ X i} =
        Nat.card {i : Fin (m + 1) // w ∈ Y i}) → r (Y (Fin.last m)) (X (Fin.last m))) := (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.SatisfiesQualKPS`. -/
@[grind =] theorem satisfiesQualKPS_iff (r : Set W → Set W → Prop) (m : ℕ) :
    SatisfiesQualKPS r m ↔ ∀ (X Y : Fin (m + 1) → Set W),
      (∀ i : Fin m, r (X i.castSucc) (Y i.castSucc)) →
      (∀ w : W, Nat.card {i : Fin (m + 1) // w ∈ X i} =
        Nat.card {i : Fin (m + 1) // w ∈ Y i}) → r (Y (Fin.last m)) (X (Fin.last m)) := (Iff.rfl)

/-- Any qualitative monotonicity relation satisfying `KPS_1` also satisfies `PM`. -/
theorem satisfiesQualPM_of_kps_one {r : Set W → Set W → Prop}
    (hmono : SatisfiesQualMono r) (hkps : SatisfiesQualKPS r 1) : SatisfiesQualPM r := by
  classical
  intro X Y Z hXY hstrict hdisj
  refine ⟨hmono (Set.union_subset_union_left Z hXY.subset), fun hYXZ ↦ ?_⟩
  let Xseq : Fin 2 → Set W := Fin.cons (Y ∪ Z) (Fin.cons X finZeroElim)
  let Yseq : Fin 2 → Set W := Fin.cons (X ∪ Z) (Fin.cons Y finZeroElim)
  have hbal : ∀ w : W, Nat.card {i : Fin 2 // w ∈ Xseq i} =
      Nat.card {i : Fin 2 // w ∈ Yseq i} := fun w ↦ by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Fin.sum_univ_two, Xseq, Yseq, Fin.cons_zero, Fin.cons_one]
    by_cases hwZ : w ∈ Z
    · have hwY : w ∉ Y := fun h ↦ Set.disjoint_left.mp hdisj h hwZ
      have hwX : w ∉ X := fun h ↦ hwY (hXY.subset h)
      simp [hwZ, hwX, hwY]
    · simp [hwZ, add_comm]
  exact hstrict.2 (hkps Xseq Yseq (fun i ↦ by fin_cases i; exact hYXZ) hbal)

end QualAxioms
end QualitativeOrderings

/-! ### 2. Quantitative uncertainty measures, capacities, and agreement -/

section QuantitativeMeasures
variable {W : Type*}

/-- Monotone `[0, 1]`-valued set function satisfying `μ ∅ < μ Set.univ`. -/
def IsUncertaintyMeasure (μ : Set W → ℝ) : Prop :=
  (∀ X, 0 ≤ μ X ∧ μ X ≤ 1) ∧ (∀ ⦃X Y⦄, X ⊆ Y → μ X ≤ μ Y) ∧ μ ∅ < μ Set.univ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsUncertaintyMeasure`. -/
theorem isUncertaintyMeasure_def (μ : Set W → ℝ) : IsUncertaintyMeasure μ =
    ((∀ X, 0 ≤ μ X ∧ μ X ≤ 1) ∧ (∀ ⦃X Y⦄, X ⊆ Y → μ X ≤ μ Y) ∧ μ ∅ < μ Set.univ) := (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsUncertaintyMeasure`. -/
@[grind =] theorem isUncertaintyMeasure_iff (μ : Set W → ℝ) : IsUncertaintyMeasure μ ↔
    (∀ X, 0 ≤ μ X ∧ μ X ≤ 1) ∧ (∀ ⦃X Y⦄, X ⊆ Y → μ X ≤ μ Y) ∧ μ ∅ < μ Set.univ := (Iff.rfl)

/-- Range bound `0 ≤ μ X ≤ 1` for an uncertainty measure. -/
theorem IsUncertaintyMeasure.mem_Icc {μ : Set W → ℝ} (hμ : IsUncertaintyMeasure μ) (X : Set W) :
    μ X ∈ Set.Icc 0 1 := hμ.1 X

/-- Monotonicity of an uncertainty measure. -/
theorem IsUncertaintyMeasure.mono {μ : Set W → ℝ} (hμ : IsUncertaintyMeasure μ) {X Y : Set W}
    (hXY : X ⊆ Y) : μ X ≤ μ Y := hμ.2.1 hXY

/-- Strict boundary gap `μ ∅ < μ Set.univ` of an uncertainty measure. -/
theorem IsUncertaintyMeasure.empty_lt_univ {μ : Set W → ℝ} (hμ : IsUncertaintyMeasure μ) :
    μ ∅ < μ Set.univ := hμ.2.2

/-- Any carrier admitting an uncertainty measure is nonempty. -/
theorem IsUncertaintyMeasure.nonempty {μ : Set W → ℝ} (hμ : IsUncertaintyMeasure μ) :
    Nonempty W := by
  by_contra h; rw [not_nonempty_iff] at h
  exact hμ.empty_lt_univ.ne (congrArg μ (Set.eq_univ_of_forall fun x ↦ (IsEmpty.false x).elim))

/-- Monotone set function satisfying `μ ∅ = 0` and `μ Set.univ = 1`. -/
def IsCapacity (μ : Set W → ℝ) : Prop :=
  (∀ ⦃X Y⦄, X ⊆ Y → μ X ≤ μ Y) ∧ μ ∅ = 0 ∧ μ Set.univ = 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsCapacity`. -/
theorem isCapacity_def (μ : Set W → ℝ) :
    IsCapacity μ = ((∀ ⦃X Y⦄, X ⊆ Y → μ X ≤ μ Y) ∧ μ ∅ = 0 ∧ μ Set.univ = 1) := (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsCapacity`. -/
@[grind =] theorem isCapacity_iff (μ : Set W → ℝ) :
    IsCapacity μ ↔ (∀ ⦃X Y⦄, X ⊆ Y → μ X ≤ μ Y) ∧ μ ∅ = 0 ∧ μ Set.univ = 1 := (Iff.rfl)

/-- Monotonicity of a capacity. -/
theorem IsCapacity.mono {μ : Set W → ℝ} (hμ : IsCapacity μ) {X Y : Set W} (hXY : X ⊆ Y) :
    μ X ≤ μ Y := hμ.1 hXY

/-- Value of a capacity at `∅`. -/
theorem IsCapacity.map_empty {μ : Set W → ℝ} (hμ : IsCapacity μ) : μ ∅ = 0 := hμ.2.1

/-- Value of a capacity at `Set.univ`. -/
theorem IsCapacity.map_univ {μ : Set W → ℝ} (hμ : IsCapacity μ) : μ Set.univ = 1 := hμ.2.2

/-- Nonnegativity of a capacity. -/
theorem IsCapacity.nonneg {μ : Set W → ℝ} (hμ : IsCapacity μ) (X : Set W) : 0 ≤ μ X :=
  hμ.map_empty ▸ hμ.mono (Set.empty_subset X)

/-- Upper bound `μ X ≤ 1` for a capacity. -/
theorem IsCapacity.le_one {μ : Set W → ℝ} (hμ : IsCapacity μ) (X : Set W) : μ X ≤ 1 :=
  hμ.map_univ ▸ hμ.mono (Set.subset_univ X)

/-- Every capacity takes values in `[0, 1]`. -/
theorem IsCapacity.mem_Icc {μ : Set W → ℝ} (hμ : IsCapacity μ) (X : Set W) :
    μ X ∈ Set.Icc 0 1 := ⟨hμ.nonneg X, hμ.le_one X⟩

/-- Every capacity is an uncertainty measure. -/
theorem IsCapacity.isUncertaintyMeasure {μ : Set W → ℝ} (hμ : IsCapacity μ) :
    IsUncertaintyMeasure μ :=
  ⟨hμ.mem_Icc, fun _ _ h ↦ hμ.mono h, by rw [hμ.map_empty, hμ.map_univ]; exact zero_lt_one⟩

/-- Any carrier admitting a capacity is nonempty. -/
theorem IsCapacity.nonempty {μ : Set W → ℝ} (hμ : IsCapacity μ) : Nonempty W :=
  hμ.isUncertaintyMeasure.nonempty

/-- Nonnegative, normalized, finitely additive probability measure on `Set W`. -/
def IsFiniteAdditiveProb (μ : Set W → ℝ) : Prop :=
  (∀ X, 0 ≤ μ X) ∧ μ Set.univ = 1 ∧ ∀ ⦃X Y⦄, Disjoint X Y → μ (X ∪ Y) = μ X + μ Y

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsFiniteAdditiveProb`. -/
theorem isFiniteAdditiveProb_def (μ : Set W → ℝ) : IsFiniteAdditiveProb μ =
    ((∀ X, 0 ≤ μ X) ∧ μ Set.univ = 1 ∧ ∀ ⦃X Y⦄, Disjoint X Y → μ (X ∪ Y) = μ X + μ Y) := (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsFiniteAdditiveProb`. -/
@[grind =] theorem isFiniteAdditiveProb_iff (μ : Set W → ℝ) : IsFiniteAdditiveProb μ ↔
    (∀ X, 0 ≤ μ X) ∧ μ Set.univ = 1 ∧ ∀ ⦃X Y⦄, Disjoint X Y → μ (X ∪ Y) = μ X + μ Y := (Iff.rfl)

/-- Nonnegativity of a finitely additive probability measure. -/
theorem IsFiniteAdditiveProb.nonneg {μ : Set W → ℝ} (hμ : IsFiniteAdditiveProb μ) (X : Set W) :
    0 ≤ μ X := hμ.1 X

/-- Unit total mass of a finitely additive probability measure. -/
theorem IsFiniteAdditiveProb.map_univ {μ : Set W → ℝ} (hμ : IsFiniteAdditiveProb μ) :
    μ Set.univ = 1 := hμ.2.1

/-- Binary disjoint additivity of a finitely additive probability measure. -/
theorem IsFiniteAdditiveProb.map_union {μ : Set W → ℝ} (hμ : IsFiniteAdditiveProb μ)
    {X Y : Set W} (hdisj : Disjoint X Y) : μ (X ∪ Y) = μ X + μ Y := hμ.2.2 hdisj

/-- A finitely additive probability measure assigns `0` to `∅`. -/
theorem IsFiniteAdditiveProb.map_empty {μ : Set W → ℝ} (hμ : IsFiniteAdditiveProb μ) :
    μ ∅ = 0 := by
  have h := hμ.map_union (Set.empty_disjoint (∅ : Set W)); rw [Set.empty_union] at h; linarith

/-- Monotonicity of a finitely additive probability measure. -/
theorem IsFiniteAdditiveProb.mono {μ : Set W → ℝ} (hμ : IsFiniteAdditiveProb μ)
    {X Y : Set W} (hXY : X ⊆ Y) : μ X ≤ μ Y := by
  rw [← Set.union_sdiff_cancel hXY, hμ.map_union disjoint_sdiff_self_right]
  exact le_add_of_nonneg_right (hμ.nonneg _)

/-- Every finitely additive probability measure is a capacity. -/
theorem IsFiniteAdditiveProb.isCapacity {μ : Set W → ℝ} (hμ : IsFiniteAdditiveProb μ) :
    IsCapacity μ := ⟨fun _ _ h ↦ hμ.mono h, hμ.map_empty, hμ.map_univ⟩

/-- Every finitely additive probability measure takes values at most `1`. -/
theorem IsFiniteAdditiveProb.le_one {μ : Set W → ℝ} (hμ : IsFiniteAdditiveProb μ) (X : Set W) :
    μ X ≤ 1 := hμ.isCapacity.le_one X

/-- Finite disjoint additivity over an arbitrary finite index set `S : Finset ι`. -/
theorem IsFiniteAdditiveProb.sum_biUnion {ι : Type*} {μ : Set W → ℝ}
    (hμ : IsFiniteAdditiveProb μ) {S : Finset ι} {f : ι → Set W}
    (hdisj : (S : Set ι).PairwiseDisjoint f) : μ (⋃ i ∈ S, f i) = ∑ i ∈ S, μ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hμ.map_empty]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hda : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]; intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (ne_of_mem_of_not_mem hb ha).symm
    rw [hμ.map_union hda, ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _)))]

/-- For any finite subset `S : Finset W`, `μ (S : Set W) = ∑ w ∈ S, μ {w}`. -/
theorem IsFiniteAdditiveProb.sum_finset {μ : Set W → ℝ} (hμ : IsFiniteAdditiveProb μ)
    (S : Finset W) : μ (S : Set W) = ∑ w ∈ S, μ {w} := by
  rw [show (S : Set W) = ⋃ w ∈ S, ({w} : Set W) by ext x; simp]
  exact hμ.sum_biUnion fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy

/-- On finite `W`, `IsFiniteAdditiveProb μ` holds iff `μ` is summed from `IsProbDist p`. -/
theorem isFiniteAdditiveProb_iff_exists_isProbDist [Fintype W] (μ : Set W → ℝ) :
    IsFiniteAdditiveProb μ ↔
      ∃ p : W → ℝ, IsProbDist p ∧ ∀ S : Set W, μ S = ∑ w ∈ (Set.toFinite S).toFinset, p w := by
  classical
  constructor
  · intro hμ
    refine ⟨fun w ↦ μ {w}, isProbDist_iff.mpr ⟨fun w ↦ hμ.nonneg {w}, by
      have h1 := hμ.sum_finset Finset.univ; rw [Finset.coe_univ, hμ.map_univ] at h1; exact h1.symm⟩,
      fun S ↦ by conv_lhs => rw [show S = ((Set.toFinite S).toFinset : Set W) from by ext w; simp]
                 exact hμ.sum_finset _⟩
  · rintro ⟨p, hp, hμ⟩
    refine ⟨fun X ↦ (hμ X).symm ▸ Finset.sum_nonneg fun w _ ↦ hp.nonneg w,
      by rw [hμ Set.univ]; simpa using hp.sum_eq_one, fun X Y hdisj ↦ ?_⟩
    rw [hμ (X ∪ Y), hμ X, hμ Y, show (Set.toFinite (X ∪ Y)).toFinset =
      (Set.toFinite X).toFinset ∪ (Set.toFinite Y).toFinset from by ext w; simp, Finset.sum_union
      (Finset.disjoint_left.mpr fun w hwX hwY ↦ Set.disjoint_left.mp hdisj
        ((Set.Finite.mem_toFinset _).mp hwX) ((Set.Finite.mem_toFinset _).mp hwY))]

/-- Agreement between `μ : Set W → ℝ` and a qualitative ordering `r` on `Set W`. -/
def AgreesWith (μ : Set W → ℝ) (r : Set W → Set W → Prop) : Prop := ∀ X Y, r X Y ↔ μ X ≤ μ Y

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.AgreesWith`. -/
theorem agreesWith_def (μ : Set W → ℝ) (r : Set W → Set W → Prop) :
    AgreesWith μ r = ∀ X Y, r X Y ↔ μ X ≤ μ Y := (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.AgreesWith`. -/
@[grind =] theorem agreesWith_iff (μ : Set W → ℝ) (r : Set W → Set W → Prop) :
    AgreesWith μ r ↔ ∀ X Y, r X Y ↔ μ X ≤ μ Y := (Iff.rfl)

/-- Strict-order equivalence for any set function agreeing with `r`. -/
theorem AgreesWith.strict_iff {μ : Set W → ℝ} {r : Set W → Set W → Prop}
    (h : AgreesWith μ r) (X Y : Set W) : (r X Y ∧ ¬ r Y X) ↔ μ X < μ Y := by
  rw [h X Y, h Y X, lt_iff_le_not_ge]

/-- For a linear order relation, `AgreesWith μ r` is equivalent to strict agreement. -/
theorem agreesWith_iff_strict_of_isLinearOrderRel {μ : Set W → ℝ}
    {r : Set W → Set W → Prop} (hr : IsLinearOrderRel r) :
    AgreesWith μ r ↔ ∀ X Y, (r X Y ∧ ¬ r Y X) ↔ μ X < μ Y := by
  refine ⟨fun h ↦ h.strict_iff, fun hs X Y ↦ ⟨fun hXY ↦ ?_, fun hle ↦ ?_⟩⟩
  · by_cases hYX : r Y X
    · obtain rfl := hr.antisymm hXY hYX; exact le_rfl
    · exact ((hs X Y).mp ⟨hXY, hYX⟩).le
  · rcases hr.isTotalPreorderRel.total X Y with hXY | hYX
    · exact hXY
    · by_cases hXY : r X Y
      · exact hXY
      · exact absurd ((hs Y X).mp ⟨hYX, hXY⟩) (not_lt.mpr hle)

/-- Measure-level pre-monotonicity (`PM`): `SatisfiesQualPM (measurePreorder μ)`. -/
def SatisfiesMeasurePM (μ : Set W → ℝ) : Prop := SatisfiesQualPM (measurePreorder μ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.SatisfiesMeasurePM`. -/
theorem satisfiesMeasurePM_def (μ : Set W → ℝ) :
    SatisfiesMeasurePM μ = SatisfiesQualPM (measurePreorder μ) := (rfl)

/-- Quantitative characterization of `PaperLib.ProbabilityTheory.SatisfiesMeasurePM`. -/
@[grind =] theorem satisfiesMeasurePM_iff (μ : Set W → ℝ) : SatisfiesMeasurePM μ ↔
    ∀ ⦃X Y Z⦄, X ⊂ Y → μ X < μ Y → Disjoint Y Z → μ (X ∪ Z) < μ (Y ∪ Z) := by
  rw [satisfiesMeasurePM_def, satisfiesQualPM_iff]
  simp only [measurePreorder_iff, ← lt_iff_le_not_ge]

/-- Measure-level Kraft–Pratt–Seidenberg cancellation (`KPS_m`). -/
def SatisfiesMeasureKPS (μ : Set W → ℝ) (m : ℕ) : Prop :=
  SatisfiesQualKPS (measurePreorder μ) m

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.SatisfiesMeasureKPS`. -/
theorem satisfiesMeasureKPS_def (μ : Set W → ℝ) (m : ℕ) :
    SatisfiesMeasureKPS μ m = SatisfiesQualKPS (measurePreorder μ) m := (rfl)

/-- Quantitative characterization of `PaperLib.ProbabilityTheory.SatisfiesMeasureKPS`. -/
@[grind =] theorem satisfiesMeasureKPS_iff (μ : Set W → ℝ) (m : ℕ) :
    SatisfiesMeasureKPS μ m ↔ ∀ (X Y : Fin (m + 1) → Set W),
      (∀ i : Fin m, μ (X i.castSucc) ≤ μ (Y i.castSucc)) →
      (∀ w : W, Nat.card {i : Fin (m + 1) // w ∈ X i} =
        Nat.card {i : Fin (m + 1) // w ∈ Y i}) →
      μ (Y (Fin.last m)) ≤ μ (X (Fin.last m)) := (Iff.rfl)

/-- Any qualitative ordering represented by a real-valued function is a total preorder. -/
theorem isTotalPreorderRel_of_agreesWith {μ : Set W → ℝ} {r : Set W → Set W → Prop}
    (h : AgreesWith μ r) : IsTotalPreorderRel r :=
  ⟨fun X Y ↦ by rw [h X Y, h Y X]; exact le_total (μ X) (μ Y),
   fun X Y Z hXY hYZ ↦ by rw [h X Y] at hXY; rw [h Y Z] at hYZ; rw [h X Z]; exact hXY.trans hYZ⟩

/-- Forward soundness for uncertainty measures: any agreeing `r` satisfies `Q1`–`Q3`. -/
theorem IsUncertaintyMeasure.qual_axioms_of_agreesWith {μ : Set W → ℝ}
    (hμ : IsUncertaintyMeasure μ) {r : Set W → Set W → Prop} (h : AgreesWith μ r) :
    IsTotalPreorderRel r ∧ SatisfiesQualBounds r ∧
      SatisfiesQualNontriv r ∧ SatisfiesQualMono r := by
  refine ⟨isTotalPreorderRel_of_agreesWith h, fun X ↦ ?_, ?_, fun X Y hXY ↦ ?_⟩
  · rw [h ∅ X, h X Set.univ]; exact ⟨hμ.mono (Set.empty_subset X), hμ.mono (Set.subset_univ X)⟩
  · rw [satisfiesQualNontriv_iff, h Set.univ ∅]; exact not_le.mpr hμ.empty_lt_univ
  · rw [h X Y]; exact hμ.mono hXY

/-- Forward soundness for capacities: any agreeing `r` satisfies `Q1`–`Q3`. -/
theorem IsCapacity.qual_axioms_of_agreesWith {μ : Set W → ℝ} (hμ : IsCapacity μ)
    {r : Set W → Set W → Prop} (h : AgreesWith μ r) :
    IsTotalPreorderRel r ∧ SatisfiesQualBounds r ∧
      SatisfiesQualNontriv r ∧ SatisfiesQualMono r :=
  hμ.isUncertaintyMeasure.qual_axioms_of_agreesWith h

/-- Transfer of `SatisfiesMeasurePM` along `AgreesWith`. -/
theorem satisfiesQualPM_of_agreesWith {μ : Set W → ℝ} {r : Set W → Set W → Prop}
    (hμ : SatisfiesMeasurePM μ) (h : AgreesWith μ r) : SatisfiesQualPM r :=
  fun X Y Z hXY hs hd ↦ by
    rw [h.strict_iff X Y] at hs
    rw [h (X ∪ Z) (Y ∪ Z), h (Y ∪ Z) (X ∪ Z), ← lt_iff_le_not_ge]
    exact (satisfiesMeasurePM_iff μ).mp hμ hXY hs hd

/-- Transfer of `SatisfiesMeasureKPS` along `AgreesWith`. -/
theorem satisfiesQualKPS_of_agreesWith {μ : Set W → ℝ} {r : Set W → Set W → Prop} {m : ℕ}
    (hμ : SatisfiesMeasureKPS μ m) (h : AgreesWith μ r) : SatisfiesQualKPS r m := by
  intro X Y hle hbal; rw [h (Y (Fin.last m)) (X (Fin.last m))]
  exact (satisfiesMeasureKPS_iff μ m).mp hμ X Y (fun i ↦ (h _ _).mp (hle i)) hbal

/-- Every finitely additive probability measure satisfies `SatisfiesMeasureKPS μ m` for all `m`. -/
theorem IsFiniteAdditiveProb.satisfiesMeasureKPS {μ : Set W → ℝ}
    (hμ : IsFiniteAdditiveProb μ) (m : ℕ) : SatisfiesMeasureKPS μ m := by
  classical
  rw [satisfiesMeasureKPS_iff]; intro X Y hle hbal
  let Ω := (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)
  let sig : W → Ω := fun w ↦ (fun i ↦ decide (w ∈ X i), fun i ↦ decide (w ∈ Y i))
  let atom : Ω → Set W := fun s ↦ {w : W | sig w = s}
  have hdisj : (Set.univ : Set Ω).PairwiseDisjoint atom := fun s _ t _ hst ↦
    Set.disjoint_left.mpr fun w hws hwt ↦ hst (hws.symm.trans hwt)
  have hsum_fn : ∀ (f : Fin (m + 1) → Set W) (sel : Ω → Fin (m + 1) → Bool),
      (∀ i, f i = ⋃ s ∈ Finset.univ.filter (fun s : Ω ↦ sel s i = true), atom s) →
      ∑ i : Fin (m + 1), μ (f i) = ∑ s : Ω,
        ((Finset.univ.filter fun i : Fin (m + 1) ↦ sel s i = true).card : ℝ) * μ (atom s) :=
    fun f sel hpart ↦ calc
      ∑ i : Fin (m + 1), μ (f i)
          = ∑ i : Fin (m + 1), ∑ s ∈ Finset.univ.filter (fun s : Ω ↦ sel s i = true), μ (atom s) :=
            Finset.sum_congr rfl fun i _ ↦
              (hpart i).symm ▸ hμ.sum_biUnion (hdisj.subset (Set.subset_univ _))
      _ = ∑ s : Ω, ∑ i : Fin (m + 1), (if sel s i = true then μ (atom s) else 0) := by
            simp only [Finset.sum_filter]; exact Finset.sum_comm
      _ = ∑ s : Ω, ((Finset.univ.filter fun i : Fin (m + 1) ↦ sel s i = true).card : ℝ) *
            μ (atom s) :=
          Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have heq : ∑ i : Fin (m + 1), μ (X i) = ∑ i : Fin (m + 1), μ (Y i) := by
    rw [hsum_fn X Prod.fst fun i ↦ by ext w; simp [atom, sig],
      hsum_fn Y Prod.snd fun i ↦ by ext w; simp [atom, sig]]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rcases (atom s).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
    · simp [hemp, hμ.map_empty]
    · have hws : sig w = s := hw
      have hbal' : (Finset.univ.filter fun i ↦ w ∈ X i).card =
          (Finset.univ.filter fun i ↦ w ∈ Y i).card := by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hbal w
      rw [show (Finset.univ.filter fun i : Fin (m + 1) ↦ s.1 i = true) =
          Finset.univ.filter fun i ↦ w ∈ X i from by ext i; rw [← hws]; simp [sig],
        show (Finset.univ.filter fun i : Fin (m + 1) ↦ s.2 i = true) =
          Finset.univ.filter fun i ↦ w ∈ Y i from by ext i; rw [← hws]; simp [sig], hbal']
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i]

/-- Every finitely additive probability measure satisfies `SatisfiesMeasurePM`. -/
theorem IsFiniteAdditiveProb.satisfiesMeasurePM {μ : Set W → ℝ}
    (hμ : IsFiniteAdditiveProb μ) : SatisfiesMeasurePM μ :=
  satisfiesQualPM_of_kps_one (fun _ _ h ↦ hμ.mono h) (hμ.satisfiesMeasureKPS 1)

/-- On finite `W`, any mass function induces a capacity `S ↦ beliefFn m S.toFinset`
satisfying `SatisfiesMeasurePM`. -/
theorem IsMassFunction.isCapacity_and_satisfiesMeasurePM [Fintype W] {m : Finset W → ℝ}
    (hm : IsMassFunction m) :
    IsCapacity (fun S : Set W ↦ beliefFn m (Set.toFinite S).toFinset) ∧
      SatisfiesMeasurePM (fun S : Set W ↦ beliefFn m (Set.toFinite S).toFinset) := by
  classical
  refine ⟨⟨fun X Y hXY ↦ beliefFn_mono hm.nonneg fun w hw ↦
      (Set.Finite.mem_toFinset _).mpr (hXY ((Set.Finite.mem_toFinset _).mp hw)), ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [show (Set.toFinite (∅ : Set W)).toFinset = ∅ from by ext w; simp, hm.beliefFn_empty]
  · dsimp only
    rw [show (Set.toFinite (Set.univ : Set W)).toFinset = Finset.univ from by ext w; simp,
      hm.beliefFn_univ]
  · rw [satisfiesMeasurePM_iff]; intro X Y Z hXY hlt hdisj
    let A := (Set.toFinite X).toFinset; let B := (Set.toFinite Y).toFinset
    let C := (Set.toFinite Z).toFinset
    have hAB : A ⊆ B := fun w hw ↦
      (Set.Finite.mem_toFinset _).mpr (hXY.subset ((Set.Finite.mem_toFinset _).mp hw))
    have hBC : Disjoint B C := Finset.disjoint_left.mpr fun w hwB hwC ↦
      Set.disjoint_left.mp hdisj ((Set.Finite.mem_toFinset _).mp hwB)
        ((Set.Finite.mem_toFinset _).mp hwC)
    change beliefFn m A < beliefFn m B at hlt
    rw [show (Set.toFinite (X ∪ Z)).toFinset = A ∪ C from by ext w; simp [A, C],
      show (Set.toFinite (Y ∪ Z)).toFinset = B ∪ C from by ext w; simp [B, C]]
    have hdiff_sub : B.powerset \ A.powerset ⊆ (B ∪ C).powerset \ (A ∪ C).powerset := by
      intro D hD; rw [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_powerset] at hD ⊢
      refine ⟨hD.1.trans Finset.subset_union_left, fun hDAC ↦ hD.2 fun w hwD ↦
        (Finset.mem_union.mp (hDAC hwD)).elim id fun hwC ↦
          absurd hwC (Finset.disjoint_left.mp hBC (hD.1 hwD))⟩
    have hdiff_pos : 0 < ∑ D ∈ B.powerset \ A.powerset, m D := by
      rw [Finset.sum_sdiff_eq_sub (Finset.powerset_mono.mpr hAB), ← beliefFn_apply,
        ← beliefFn_apply]
      linarith
    have hdiff_le := Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub fun D _ _ ↦ hm.nonneg D
    rw [Finset.sum_sdiff_eq_sub (Finset.powerset_mono.mpr (Finset.union_subset_union_left hAB)),
      ← beliefFn_apply, ← beliefFn_apply] at hdiff_le
    linarith

end QuantitativeMeasures

/-! ### 3. Finite characterization theorems -/

section FiniteCharacterizations
variable {W : Type*}

private noncomputable def preorderRank {α : Type*} [Fintype α] (r : α → α → Prop)
    (X : α) : ℕ := by
  classical exact (Finset.univ.filter fun Y : α ↦ ¬ r X Y).card

private lemma preorderRank_le_iff {α : Type*} [Fintype α] {r : α → α → Prop}
    (hr : IsTotalPreorderRel r) (X Y : α) : preorderRank r X ≤ preorderRank r Y ↔ r X Y := by
  classical
  refine ⟨fun hle ↦ by_contra fun hnot ↦ not_lt_of_ge hle (Finset.card_lt_card ?_), fun hXY ↦ ?_⟩
  · have hYX := (hr.total X Y).resolve_left hnot
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨Y, by simp [hr.refl Y, hnot]⟩
    · intro Z hZ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
      exact fun hXZ ↦ hZ (hr.trans hYX hXZ)
  · refine Finset.card_le_card fun Z hZ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
    exact fun hYZ ↦ hZ (hr.trans hXY hYZ)

private lemma preorderRank_empty_eq_zero {α : Type*} [Fintype α] {r : α → α → Prop}
    {bot : α} (hbot : ∀ Z, r bot Z) : preorderRank r bot = 0 := by
  classical simp [preorderRank, hbot]

/-- **Finite representation theorem for normalized capacities**: on a finite type `W`, `r` is
represented by some `IsCapacity μ` iff `r` is a total preorder satisfying `Q1`–`Q3`. -/
theorem exists_capacity_agreesWith_iff [Finite W] (r : Set W → Set W → Prop) :
    (∃ μ : Set W → ℝ, IsCapacity μ ∧ AgreesWith μ r) ↔
      IsTotalPreorderRel r ∧ SatisfiesQualBounds r ∧
        SatisfiesQualNontriv r ∧ SatisfiesQualMono r := by
  classical
  let _ := Fintype.ofFinite W
  refine ⟨fun ⟨_, hμ, ha⟩ ↦ hμ.qual_axioms_of_agreesWith ha, fun ⟨hr, hQ1, hQ2, hQ3⟩ ↦ ?_⟩
  let K : ℕ := preorderRank r (Set.univ : Set W)
  have hK_pos : 0 < K := Finset.card_pos.mpr
    ⟨(∅ : Set W), by simpa [satisfiesQualNontriv_iff] using hQ2⟩
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have h0 : preorderRank r (∅ : Set W) = 0 := preorderRank_empty_eq_zero fun Z ↦ (hQ1 Z).1
  let μ : Set W → ℝ := fun X ↦ (preorderRank r X : ℝ) / (K : ℝ)
  refine ⟨μ, ⟨fun X Y hXY ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((preorderRank_le_iff hr X Y).mpr (hQ3 hXY))) hK_real_pos.le,
    by simp [μ, h0], by simp [μ, K, hK_real_pos.ne']⟩, fun X Y ↦ ?_⟩
  simp only [μ, div_le_div_iff_of_pos_right hK_real_pos, Nat.cast_le, preorderRank_le_iff hr]

/-- **Finite representation theorem for uncertainty measures**: on a finite type `W`, `r` is
represented by an uncertainty measure iff `r` is a total preorder satisfying `Q1`–`Q3`. -/
theorem exists_uncertaintyMeasure_agreesWith_iff [Finite W] (r : Set W → Set W → Prop) :
    (∃ μ : Set W → ℝ, IsUncertaintyMeasure μ ∧ AgreesWith μ r) ↔
      IsTotalPreorderRel r ∧ SatisfiesQualBounds r ∧
        SatisfiesQualNontriv r ∧ SatisfiesQualMono r := by
  refine ⟨fun ⟨_, hμ, ha⟩ ↦ hμ.qual_axioms_of_agreesWith ha, fun h ↦ ?_⟩
  obtain ⟨μ, hcap, ha⟩ := (exists_capacity_agreesWith_iff r).mpr h
  exact ⟨μ, hcap.isUncertaintyMeasure, ha⟩

section WongYaoBollmannHelpers

private def IsMinInClass [Fintype W] (r : Finset W → Finset W → Prop) (A : Finset W) : Prop :=
  ∀ B : Finset W, B ⊂ A → preorderRank r B < preorderRank r A

private noncomputable def wybStage [Fintype W] (r : Finset W → Finset W → Prop) :
    ℕ → ℝ × (Finset W → ℝ)
  | 0 => (0, fun _ ↦ 0)
  | k + 1 => by
    classical
    let prev := wybStage r k
    let lowerBel : Finset W → ℝ := fun A ↦ ∑ B ∈ A.powerset, prev.2 B
    let vNext : ℝ := 1 + prev.1 + ∑ A ∈ Finset.univ.filter (preorderRank r · = k + 1), lowerBel A
    exact (vNext, fun A ↦ if preorderRank r A = k + 1 then
      (if IsMinInClass r A then vNext - lowerBel A else 0) else prev.2 A)

private lemma wybStage_nonneg_and_support [Fintype W] (r : Finset W → Finset W → Prop) :
    ∀ k : ℕ, 0 ≤ (wybStage r k).1 ∧ (∀ A, 0 ≤ (wybStage r k).2 A) ∧
      (∀ A, preorderRank r A = 0 ∨ k < preorderRank r A ∨ ¬ IsMinInClass r A →
        (wybStage r k).2 A = 0)
  | 0 => ⟨le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  | k + 1 => by
    classical
    obtain ⟨hv_prev, hm_prev, hsupp_prev⟩ := wybStage_nonneg_and_support r k
    set prev := wybStage r k
    let lowerBel : Finset W → ℝ := fun A ↦ ∑ B ∈ A.powerset, prev.2 B
    let classElems := Finset.univ.filter fun A : Finset W ↦ preorderRank r A = k + 1
    have hlow_nonneg : ∀ A, 0 ≤ lowerBel A := fun A ↦ Finset.sum_nonneg fun B _ ↦ hm_prev B
    have hs : 0 ≤ ∑ A ∈ classElems, lowerBel A := Finset.sum_nonneg fun A _ ↦ hlow_nonneg A
    refine ⟨by dsimp [wybStage]; linarith, fun A ↦ ?_, fun A hA ↦ ?_⟩
    · dsimp only [wybStage]; split_ifs with hcls hmin
      · have hmem : A ∈ classElems := Finset.mem_filter.mpr ⟨Finset.mem_univ A, hcls⟩
        linarith [Finset.single_le_sum (fun B _ ↦ hlow_nonneg B) hmem]
      · exact le_rfl
      · exact hm_prev A
    · dsimp only [wybStage]; split_ifs with hcls hmin
      · rcases hA with h0 | hgt | hnmin <;> [omega; omega; exact absurd hmin hnmin]
      · rfl
      · exact hsupp_prev A (hA.elim Or.inl (fun h ↦ h.elim (fun h' ↦ Or.inr (Or.inl (by omega)))
          (fun h' ↦ Or.inr (Or.inr h'))))

private lemma wybStage_fst_strictMono [Fintype W] (r : Finset W → Finset W → Prop) :
    StrictMono (fun k ↦ (wybStage r k).1) := strictMono_nat_of_lt_succ fun k ↦ by
  classical
  obtain ⟨_, hm_prev, _⟩ := wybStage_nonneg_and_support r k
  have hs : 0 ≤ ∑ A ∈ Finset.univ.filter (fun A : Finset W ↦ preorderRank r A = k + 1),
      ∑ B ∈ A.powerset, (wybStage r k).2 B :=
    Finset.sum_nonneg fun A _ ↦ Finset.sum_nonneg fun B _ ↦ hm_prev B
  change (wybStage r k).1 < 1 + (wybStage r k).1 + _
  linarith

private lemma wybStage_eq_of_rank_le [Fintype W] (r : Finset W → Finset W → Prop)
    (k : ℕ) {A : Finset W} (hA : preorderRank r A ≤ k) :
    (wybStage r (k + 1)).2 A = (wybStage r k).2 A := by
  classical dsimp only [wybStage]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma wybStage_belief [Fintype W] [DecidableEq W] {r : Finset W → Finset W → Prop}
    (hr : IsTotalPreorderRel r) (hmono : ∀ ⦃A B : Finset W⦄, A ⊆ B → r A B)
    (hpm : ∀ ⦃A B C : Finset W⦄, A ⊂ B → (r A B ∧ ¬ r B A) → Disjoint B C →
      (r (A ∪ C) (B ∪ C) ∧ ¬ r (B ∪ C) (A ∪ C)))
    (k : ℕ) :
    ∀ A : Finset W, preorderRank r A ≤ k →
      ∑ B ∈ A.powerset, (wybStage r k).2 B = (wybStage r (preorderRank r A)).1 := by
  classical
  induction k with
  | zero => intro A hA; rw [Nat.eq_zero_of_le_zero hA]; exact Finset.sum_eq_zero fun _ _ ↦ rfl
  | succ k ih =>
    intro A hA
    rcases Nat.lt_or_eq_of_le hA with hlt | heq
    · have hk : preorderRank r A ≤ k := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_congr rfl fun B hB ↦ wybStage_eq_of_rank_le r k
        (((preorderRank_le_iff hr B A).mpr (hmono (Finset.mem_powerset.mp hB))).trans hk),
        ih A hk]
    · rw [heq]
      obtain ⟨M, hMmem, hMmin_card⟩ :=
        Finset.exists_min_image (A.powerset.filter fun B ↦ preorderRank r B = k + 1) Finset.card
          ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, heq⟩⟩
      obtain ⟨hMA, hMrank⟩ := Finset.mem_filter.mp hMmem
      rw [Finset.mem_powerset] at hMA
      have hMmin : IsMinInClass r M := fun B hBM ↦ by
        have hBA := hBM.subset.trans hMA
        have hle := ((preorderRank_le_iff hr B A).mpr (hmono hBA)).trans_eq heq
        refine lt_of_le_of_ne (hle.trans_eq hMrank.symm) fun hBeq ↦
          (Finset.card_lt_card hBM).not_ge (hMmin_card B
            (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBA, hBeq.trans hMrank⟩))
      have hsub_of_min : ∀ B ⊆ A, IsMinInClass r B → B ⊆ M :=
        fun B hBA hBmin ↦ by_contra fun hnot ↦ by
          have hBM_ssub : B ∩ M ⊂ B := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, fun h ↦ hnot (Finset.inter_eq_left.mp h)⟩
          have hlt_rank := hBmin (B ∩ M) hBM_ssub
          have hstrict : r (B ∩ M) B ∧ ¬ r B (B ∩ M) := by
            rw [← preorderRank_le_iff hr (B ∩ M) B, ← preorderRank_le_iff hr B (B ∩ M)]
            exact ⟨hlt_rank.le, not_le_of_gt hlt_rank⟩
          have hpm_res := hpm hBM_ssub hstrict (disjoint_sdiff_self_right : Disjoint B (M \ B))
          rw [show (B ∩ M) ∪ (M \ B) = M from by
            ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto]
            at hpm_res
          have h2 : ¬ preorderRank r (B ∪ (M \ B)) ≤ preorderRank r M := by
            rw [preorderRank_le_iff hr]; exact hpm_res.2
          have h3 : preorderRank r (B ∪ (M \ B)) ≤ preorderRank r M :=
            ((preorderRank_le_iff hr _ A).mpr
              (hmono (Finset.union_subset hBA (Finset.sdiff_subset.trans hMA)))).trans_eq
              (heq.trans hMrank.symm)
          exact h2 h3
      have hsplit : A.powerset =
          (A.powerset.filter fun B ↦ preorderRank r B = k + 1) ∪
            (A.powerset.filter fun B ↦ preorderRank r B ≤ k) := by
        ext B; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun hBA ↦ by
          have hrankB : preorderRank r B ≤ k + 1 :=
            ((preorderRank_le_iff hr B A).mpr (hmono hBA)).trans_eq heq
          exact (Nat.eq_or_lt_of_le hrankB).elim (fun h ↦ Or.inl ⟨hBA, h⟩)
            (fun h ↦ Or.inr ⟨hBA, Nat.lt_succ_iff.mp h⟩), fun h ↦ h.elim And.left And.left⟩
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun B h1 h2 ↦ by
        rw [Finset.mem_filter] at h1 h2; omega)]
      have hsum_top : ∑ B ∈ A.powerset.filter (fun B ↦ preorderRank r B = k + 1),
          (wybStage r (k + 1)).2 B = (wybStage r (k + 1)).2 M := by
        refine Finset.sum_eq_single M (fun B hB hne ↦ ?_) (fun h ↦ False.elim (h ?_))
        · rw [Finset.mem_filter, Finset.mem_powerset] at hB
          dsimp only [wybStage]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hB.2 h]
          split_ifs with hmin
          · have hltM := hMmin B (Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub_of_min B hB.1 hmin, hne⟩)
            rw [hB.2, hMrank] at hltM; exact absurd hltM (lt_irrefl _)
          · rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMA, hMrank⟩
      have hsum_bot : ∑ B ∈ A.powerset.filter (fun B ↦ preorderRank r B ≤ k),
          (wybStage r (k + 1)).2 B = ∑ B ∈ M.powerset, (wybStage r k).2 B := by
        rw [Finset.sum_congr rfl fun B hB ↦
          wybStage_eq_of_rank_le r k (Finset.mem_filter.mp hB).2,
          show ∑ B ∈ M.powerset, (wybStage r k).2 B =
            ∑ B ∈ M.powerset.erase M, (wybStage r k).2 B from by
          rw [← Finset.add_sum_erase M.powerset _ (Finset.mem_powerset.mpr Finset.Subset.rfl),
            (wybStage_nonneg_and_support r k).2.2 M (Or.inr (Or.inl (by omega))), zero_add]]
        refine (Finset.sum_subset_zero_on_sdiff (fun B hBM ↦ ?_) (fun B hBsdiff ↦ ?_)
          (fun _ _ ↦ rfl)).symm
        · obtain ⟨hne, hBsub⟩ := Finset.mem_erase.mp hBM; rw [Finset.mem_powerset] at hBsub
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hBsub.trans hMA),
            Nat.lt_succ_iff.mp ((hMmin B (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, hne⟩)).trans_eq
              hMrank)⟩
        · rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset] at hBsdiff
          by_contra hnz
          have hsupp := (wybStage_nonneg_and_support r k).2.2 B
          have hBmin : IsMinInClass r B := fun C hCB ↦ by_contra fun hnot ↦
            hnz (hsupp (Or.inr (Or.inr fun h' ↦ hnot (h' C hCB))))
          exact hBsdiff.2 (Finset.mem_erase.mpr ⟨fun hBM_eq ↦ by
            have := hBsdiff.1.2; rw [hBM_eq, hMrank] at this; omega,
            Finset.mem_powerset.mpr (hsub_of_min B hBsdiff.1.1 hBmin)⟩)
      rw [hsum_top, hsum_bot]; dsimp only [wybStage]; simp [hMrank, hMmin]

end WongYaoBollmannHelpers

/-- **Wong–Yao–Bollmann finite characterization of belief functions**: on a finite type `W`, `r`
is represented by `beliefFn m` for some `IsMassFunction m` iff `r` is a total preorder
satisfying `Q1`, `Q2`, `Q3`, and pre-monotonicity `PM`. -/
theorem exists_beliefFn_agreesWith_iff [Fintype W] (r : Set W → Set W → Prop) :
    (∃ m : Finset W → ℝ, IsMassFunction m ∧
        AgreesWith (fun S : Set W ↦ beliefFn m (Set.toFinite S).toFinset) r) ↔
      IsTotalPreorderRel r ∧ SatisfiesQualBounds r ∧
        SatisfiesQualNontriv r ∧ SatisfiesQualMono r ∧ SatisfiesQualPM r := by
  classical
  constructor
  · rintro ⟨m, hm, ha⟩
    obtain ⟨hcap, hpm⟩ := hm.isCapacity_and_satisfiesMeasurePM
    obtain ⟨htot, hQ1, hQ2, hQ3⟩ := hcap.qual_axioms_of_agreesWith ha
    exact ⟨htot, hQ1, hQ2, hQ3, satisfiesQualPM_of_agreesWith hpm ha⟩
  · rintro ⟨hr, hQ1, hQ2, hQ3, hPM⟩
    let rF : Finset W → Finset W → Prop := fun A B ↦ r (A : Set W) (B : Set W)
    have hrF : IsTotalPreorderRel rF :=
      ⟨fun A B ↦ hr.total (A : Set W) (B : Set W), fun _ _ _ h1 h2 ↦ hr.trans h1 h2⟩
    have hmonoF : ∀ ⦃A B : Finset W⦄, A ⊆ B → rF A B := fun _ _ hAB ↦
      hQ3 (Finset.coe_subset.mpr hAB)
    have hpmF : ∀ ⦃A B C : Finset W⦄, A ⊂ B → (rF A B ∧ ¬ rF B A) → Disjoint B C →
        (rF (A ∪ C) (B ∪ C) ∧ ¬ rF (B ∪ C) (A ∪ C)) := fun A B C hAB hs hdisj ↦ by
      simpa [rF, Finset.coe_union] using
        hPM (Finset.coe_ssubset.mpr hAB) hs (Finset.disjoint_coe.mpr hdisj)
    let K : ℕ := preorderRank rF (Finset.univ : Finset W)
    have hK_pos : 0 < K := Finset.card_pos.mpr ⟨(∅ : Finset W), by simpa [rF] using hQ2⟩
    have hvK_pos : 0 < (wybStage rF K).1 :=
      (show (wybStage rF 0).1 = 0 from rfl) ▸ wybStage_fst_strictMono rF hK_pos
    have h0_rank : preorderRank rF (∅ : Finset W) = 0 :=
      preorderRank_empty_eq_zero fun B ↦ by simpa [rF] using (hQ1 (B : Set W)).1
    let m : Finset W → ℝ := fun A ↦ (wybStage rF K).2 A / (wybStage rF K).1
    refine ⟨m, ?_, fun X Y ↦ ?_⟩
    · rw [isMassFunction_iff]
      have hsupp := (wybStage_nonneg_and_support rF K).2
      refine ⟨fun A ↦ div_nonneg (hsupp.1 A) hvK_pos.le,
        by simp [m, hsupp.2 ∅ (Or.inl h0_rank)], ?_⟩
      rw [show (Finset.univ : Finset (Finset W)) = (Finset.univ : Finset W).powerset from by
        ext A; simp, ← Finset.sum_div, wybStage_belief hrF hmonoF hpmF K Finset.univ le_rfl]
      exact div_self hvK_pos.ne'
    · let A := (Set.toFinite X).toFinset; let B := (Set.toFinite Y).toFinset
      have hbel : ∀ C : Finset W,
          beliefFn m C = (wybStage rF (preorderRank rF C)).1 / (wybStage rF K).1 := fun C ↦ by
        simp only [beliefFn_apply, m, ← Finset.sum_div]
        rw [wybStage_belief hrF hmonoF hpmF K C
          ((preorderRank_le_iff hrF C Finset.univ).mpr (hmonoF (Finset.subset_univ C)))]
      change r X Y ↔ beliefFn m A ≤ beliefFn m B
      rw [hbel A, hbel B, div_le_div_iff_of_pos_right hvK_pos,
        (wybStage_fst_strictMono rF).le_iff_le, preorderRank_le_iff hrF]
      simp [rF, A, B]

/-- **Kraft–Pratt–Seidenberg / Scott finite probability characterization**: on a finite type `W`,
`r` is represented by a probability distribution `p : W → ℝ` (`0 ≤ p`, `∑ p = 1`) iff `r` is a
total preorder satisfying `Q1`–`Q3` and `SatisfiesQualKPS r m` for every `m : ℕ`. -/
theorem exists_probMeasure_agreesWith_iff [Fintype W] (r : Set W → Set W → Prop) :
    (∃ p : W → ℝ, (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1 ∧
        AgreesWith (fun S : Set W ↦ ∑ w ∈ (Set.toFinite S).toFinset, p w) r) ↔
      IsTotalPreorderRel r ∧ SatisfiesQualBounds r ∧
        SatisfiesQualNontriv r ∧ SatisfiesQualMono r ∧ ∀ m, SatisfiesQualKPS r m := by
  classical
  constructor
  · rintro ⟨p, hp0, hp1, ha⟩
    let μ : Set W → ℝ := fun S ↦ ∑ w ∈ (Set.toFinite S).toFinset, p w
    have hμ : IsFiniteAdditiveProb μ :=
      (isFiniteAdditiveProb_iff_exists_isProbDist μ).mpr ⟨p, ⟨hp0, hp1⟩, fun _ ↦ rfl⟩
    obtain ⟨htot, hQ1, hQ2, hQ3⟩ := hμ.isCapacity.qual_axioms_of_agreesWith ha
    exact ⟨htot, hQ1, hQ2, hQ3, fun m ↦ satisfiesQualKPS_of_agreesWith
      (hμ.satisfiesMeasureKPS m) ha⟩
  · rintro ⟨hr, hQ1, hQ2, _hQ3, hKPS⟩
    let I := {p : Set W × Set W // r p.1 p.2}
    let D : Matrix I W ℚ := Matrix.of fun i w ↦
      (if w ∈ i.1.1 then (1 : ℚ) else 0) - if w ∈ i.1.2 then 1 else 0
    let d : I → ℚ := fun i ↦ if r i.1.2 i.1.1 then 0 else -1
    have hfeas : ∃ x : W → ℚ, Matrix.mulVec D x ≤ d := by
      rw [Matrix.exists_mulVec_le_iff_not_exists_dual]
      rintro ⟨w, hw0, hDw, hwd⟩
      have hneg : ∃ i₀ : I, ¬ r i₀.1.2 i₀.1.1 ∧ 0 < w i₀ := by
        by_contra hnone; push Not at hnone
        exact not_lt_of_ge (Finset.sum_nonneg fun i _ ↦ by
          dsimp only [d]; split_ifs with hrev
          · simp
          · simp [le_antisymm (hnone i hrev) (hw0 i)]) hwd
      obtain ⟨i₀, hi₀_strict, hi₀_pos⟩ := hneg
      let M : ℕ := ∏ i : I, (w i).den
      have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ (w i).den_pos
      let c : I → ℕ := fun i ↦ (w i).num.toNat * (M / (w i).den)
      have hc_eq : ∀ i : I, (c i : ℚ) = (M : ℚ) * w i := fun i ↦ by
        have hdvd := Finset.dvd_prod_of_mem (fun j : I ↦ (w j).den) (Finset.mem_univ i)
        have hnum : ((w i).num.toNat : ℚ) = (w i).num := by
          exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hw0 i))
        have hne : ((w i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w i).den_ne_zero
        calc
          (c i : ℚ) = ((w i).num.toNat : ℚ) * ((M / (w i).den : ℕ) : ℚ) := by simp [c]
          _ = ((w i).num : ℚ) * ((M : ℚ) / ((w i).den : ℚ)) := by rw [hnum, Nat.cast_div hdvd hne]
          _ = (M : ℚ) * (((w i).num : ℚ) / ((w i).den : ℚ)) := by ring
          _ = (M : ℚ) * w i := by rw [Rat.num_div_den]
      have hci₀_pos : 0 < c i₀ :=
        Nat.cast_pos.mp ((hc_eq i₀).symm ▸ mul_pos (Nat.cast_pos.mpr hM_pos) hi₀_pos)
      have hbal_c : ∀ u : W, (∑ i : I, if u ∈ i.1.1 then c i else 0) =
          ∑ i : I, if u ∈ i.1.2 then c i else 0 := fun u ↦ by
        have hDu : (Matrix.mulVec D.transpose w) u = 0 := congrFun hDw u
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, D, Matrix.of_apply] at hDu
        have hDq : ∑ i : I, (c i : ℚ) * ((if u ∈ i.1.1 then (1 : ℚ) else 0) -
            if u ∈ i.1.2 then 1 else 0) = 0 := calc
          _ = (M : ℚ) * ∑ i : I, ((if u ∈ i.1.1 then (1 : ℚ) else 0) -
              if u ∈ i.1.2 then 1 else 0) * w i := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hc_eq i]; ring
          _ = 0 := by rw [hDu, mul_zero]
        have hsub : (∑ i : I, (if u ∈ i.1.1 then (c i : ℚ) else 0)) -
            (∑ i : I, (if u ∈ i.1.2 then (c i : ℚ) else 0)) = 0 := by
          rw [← Finset.sum_sub_distrib]
          calc
            _ = ∑ i : I, (c i : ℚ) * ((if u ∈ i.1.1 then (1 : ℚ) else 0) -
                if u ∈ i.1.2 then 1 else 0) :=
              Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
            _ = 0 := hDq
        exact Nat.cast_injective (R := ℚ) (by push_cast; linarith)
      let J := Σ i : I, Fin (if i = i₀ then c i - 1 else c i)
      let m := Fintype.card J
      let e : J ≃ Fin m := Fintype.equivFin J
      let idx : Fin (m + 1) → I := fun j ↦
        if h : j.val < m then (e.symm ⟨j.val, h⟩).1 else i₀
      let Xseq : Fin (m + 1) → Set W := fun j ↦ (idx j).1.1
      let Yseq : Fin (m + 1) → Set W := fun j ↦ (idx j).1.2
      have hsum_idx : ∀ P : I → Prop,
          Nat.card {j : Fin (m + 1) // P (idx j)} = ∑ i : I, if P i then c i else 0 := fun P ↦ by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
          Fin.sum_univ_castSucc]
        have hpref : ∑ j : Fin m, (if P (idx j.castSucc) then 1 else 0) =
            ∑ i : I, if P i then (if i = i₀ then c i - 1 else c i) else 0 := by
          rw [Finset.sum_congr rfl (fun j _ ↦ show
              (if P (idx j.castSucc) then (1 : ℕ) else 0) = if P (e.symm j).1 then 1 else 0 from by
              simp [idx, Fin.val_castSucc, j.isLt]),
            Fintype.sum_equiv e.symm (fun j : Fin m ↦ if P (e.symm j).1 then 1 else 0)
              (fun x : J ↦ if P x.1 then 1 else 0) (fun _ ↦ rfl),
            Fintype.sum_sigma]
          exact Finset.sum_congr rfl fun i _ ↦ by by_cases hPi : P i <;> simp [hPi]
        rw [hpref, show (if P (idx (Fin.last m)) then 1 else 0) = if P i₀ then 1 else 0 from by
            simp [idx], ← Finset.add_sum_erase (Finset.univ : Finset I) _ (Finset.mem_univ i₀)]
        symm; rw [← Finset.add_sum_erase (Finset.univ : Finset I) _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀,
            (if P i then (if i = i₀ then c i - 1 else c i) else 0) =
            ∑ i ∈ Finset.univ.erase i₀, (if P i then c i else 0) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)]
        rw [hrest]; by_cases hPi₀ : P i₀ <;> simp [hPi₀]; omega
      have hres := hKPS m Xseq Yseq
        (fun j ↦ by
          simp only [Xseq, Yseq, idx, Fin.val_castSucc, j.isLt, ↓reduceDIte]
          exact (e.symm j).1.2)
        (fun u ↦ by rw [hsum_idx (fun i ↦ u ∈ i.1.1), hsum_idx (fun i ↦ u ∈ i.1.2), hbal_c u])
      simp only [Xseq, Yseq, idx, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hres
      exact hi₀_strict hres
    obtain ⟨x, hx⟩ := hfeas
    have hx_eval : ∀ X Y : Set W, r X Y →
        (∑ w ∈ (Set.toFinite X).toFinset, x w) -
          (∑ w ∈ (Set.toFinite Y).toFinset, x w) ≤ if r Y X then 0 else -1 := fun X Y hXY ↦ by
      have hrow := hx ⟨(X, Y), hXY⟩
      simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, d] at hrow
      have hsum_set : ∀ S : Set W, (∑ w : W, (if w ∈ S then (1 : ℚ) else 0) * x w) =
          ∑ w ∈ (Set.toFinite S).toFinset, x w := fun S ↦ by
        simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext w; simp) fun _ _ ↦ rfl
      have hsum_diff : (∑ w : W, ((if w ∈ X then (1 : ℚ) else 0) -
          if w ∈ Y then 1 else 0) * x w) =
          (∑ w ∈ (Set.toFinite X).toFinset, x w) - (∑ w ∈ (Set.toFinite Y).toFinset, x w) := by
        simp only [sub_mul, Finset.sum_sub_distrib, hsum_set]
      rwa [← hsum_diff]
    have hx_nonneg : ∀ w : W, 0 ≤ x w := fun w ↦ by
      have hrow := hx_eval ∅ {w} (hQ1 {w}).1
      rw [show (Set.toFinite (∅ : Set W)).toFinset = ∅ from by ext u; simp,
        show (Set.toFinite ({w} : Set W)).toFinset = {w} from by ext u; simp,
        Finset.sum_empty, Finset.sum_singleton, zero_sub] at hrow
      have hrhs : (if r {w} ∅ then (0 : ℚ) else -1) ≤ 0 := by split_ifs <;> norm_num
      linarith
    have hx_sum_pos : 1 ≤ ∑ w : W, x w := by
      have hrow := hx_eval ∅ Set.univ (hQ1 Set.univ).1
      rw [show (Set.toFinite (∅ : Set W)).toFinset = ∅ from by ext u; simp,
        show (Set.toFinite (Set.univ : Set W)).toFinset = Finset.univ from by ext u; simp,
        Finset.sum_empty, zero_sub, ite_eq_right_iff.mpr (fun h ↦ absurd h hQ2)] at hrow
      linarith
    let S_tot : ℚ := ∑ w : W, x w
    have hS_pos : (0 : ℝ) < (S_tot : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hx_sum_pos
    let p : W → ℝ := fun w ↦ (x w : ℝ) / (S_tot : ℝ)
    refine ⟨p, fun w ↦ div_nonneg (by exact_mod_cast hx_nonneg w) hS_pos.le,
      by simp only [p, ← Finset.sum_div]; rw [show (∑ w : W, (x w : ℝ)) = (S_tot : ℝ) from by
        norm_cast, div_self hS_pos.ne'], fun X Y ↦ ?_⟩
    have hsum_p : ∀ S : Set W, (∑ w ∈ (Set.toFinite S).toFinset, p w) =
        ((∑ w ∈ (Set.toFinite S).toFinset, x w : ℚ) : ℝ) / (S_tot : ℝ) := fun S ↦ by
      simp only [p, ← Finset.sum_div]; norm_cast
    dsimp only; rw [hsum_p X, hsum_p Y, div_le_div_iff_of_pos_right hS_pos, Rat.cast_le]
    refine ⟨fun hXY ↦ ?_, fun hle ↦ by_contra fun hnot ↦ ?_⟩
    · have hrow := hx_eval X Y hXY
      have hrhs : (if r Y X then (0 : ℚ) else -1) ≤ 0 := by split_ifs <;> norm_num
      linarith
    · have hrow := hx_eval Y X ((hr.total X Y).resolve_left hnot)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hrow; linarith

/-- Equivalence with `IsProbDist` in `exists_probMeasure_agreesWith_iff`. -/
theorem exists_isProbDist_agreesWith_iff [Fintype W] (r : Set W → Set W → Prop) :
    (∃ p : W → ℝ, IsProbDist p ∧
        AgreesWith (fun S : Set W ↦ ∑ w ∈ (Set.toFinite S).toFinset, p w) r) ↔
      IsTotalPreorderRel r ∧ SatisfiesQualBounds r ∧
        SatisfiesQualNontriv r ∧ SatisfiesQualMono r ∧ ∀ m, SatisfiesQualKPS r m := by
  refine ⟨fun ⟨p, hp, ha⟩ ↦ (exists_probMeasure_agreesWith_iff r).mp ⟨p, (isProbDist_iff.mp hp).1,
      (isProbDist_iff.mp hp).2, ha⟩, fun h ↦ ?_⟩
  obtain ⟨p, hp0, hp1, ha⟩ := (exists_probMeasure_agreesWith_iff r).mpr h
  exact ⟨p, isProbDist_iff.mpr ⟨hp0, hp1⟩, ha⟩

/-- Specialization of `exists_probMeasure_agreesWith_iff` to `IsFiniteAdditiveProb`. -/
theorem exists_finiteAdditiveProb_agreesWith_iff [Finite W] (r : Set W → Set W → Prop) :
    (∃ μ : Set W → ℝ, IsFiniteAdditiveProb μ ∧ AgreesWith μ r) ↔
      IsTotalPreorderRel r ∧ SatisfiesQualBounds r ∧
        SatisfiesQualNontriv r ∧ SatisfiesQualMono r ∧ ∀ m, SatisfiesQualKPS r m := by
  let _ := Fintype.ofFinite W
  constructor
  · rintro ⟨μ, hμ, ha⟩
    obtain ⟨p, hp, hμ_eq⟩ := (isFiniteAdditiveProb_iff_exists_isProbDist μ).mp hμ
    exact (exists_isProbDist_agreesWith_iff r).mp
      ⟨p, hp, fun X Y ↦ by rw [ha X Y, hμ_eq X, hμ_eq Y]⟩
  · intro h
    obtain ⟨p, hp, ha⟩ := (exists_isProbDist_agreesWith_iff r).mpr h
    let μ : Set W → ℝ := fun S ↦ ∑ w ∈ (Set.toFinite S).toFinset, p w
    exact ⟨μ, (isFiniteAdditiveProb_iff_exists_isProbDist μ).mpr ⟨p, hp, fun _ ↦ rfl⟩, ha⟩

/-- Strict-order specialization of `exists_probMeasure_agreesWith_iff` for linear orders. -/
theorem exists_probMeasure_agreesWith_linear_iff [Fintype W]
    {r : Set W → Set W → Prop} (hr : IsLinearOrderRel r) :
    (∃ p : W → ℝ, IsProbDist p ∧
        ∀ X Y : Set W, (r X Y ∧ ¬ r Y X) ↔
          (∑ w ∈ (Set.toFinite X).toFinset, p w) <
            (∑ w ∈ (Set.toFinite Y).toFinset, p w)) ↔
      SatisfiesQualBounds r ∧ SatisfiesQualNontriv r ∧
        SatisfiesQualMono r ∧ ∀ m, SatisfiesQualKPS r m := by
  refine ⟨fun ⟨p, hp, hs⟩ ↦ ((exists_isProbDist_agreesWith_iff r).mp
      ⟨p, hp, (agreesWith_iff_strict_of_isLinearOrderRel hr).mpr hs⟩).2,
    fun ⟨hQ1, hQ2, hQ3, hKPS⟩ ↦ ?_⟩
  obtain ⟨p, hp, ha⟩ :=
    (exists_isProbDist_agreesWith_iff r).mpr ⟨hr.isTotalPreorderRel, hQ1, hQ2, hQ3, hKPS⟩
  exact ⟨p, hp, (agreesWith_iff_strict_of_isLinearOrderRel hr).mp ha⟩

/-- Strict separation on `Fin 3`: capacity satisfying `Q1`–`Q3` failing `SatisfiesMeasurePM`. -/
theorem exists_capacity_not_beliefFn_fin3 :
    ∃ μ : Set (Fin 3) → ℝ, IsCapacity μ ∧ ¬ SatisfiesMeasurePM μ ∧
      ¬ ∃ m : Finset (Fin 3) → ℝ, IsMassFunction m ∧
        AgreesWith (fun S ↦ beliefFn m (Set.toFinite S).toFinset) (measurePreorder μ) := by
  classical
  let μ : Set (Fin 3) → ℝ := fun S ↦
    if S = Set.univ then 1 else if (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S then 1 / 2
    else if (0 : Fin 3) ∈ S then 1 / 4 else 0
  have h0u : (∅ : Set (Fin 3)) ≠ Set.univ := fun h ↦ by
    have : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ Set.mem_univ 0; simp at this
  have h1u : ({(1 : Fin 3)} : Set (Fin 3)) ≠ Set.univ := fun h ↦ by
    have : (2 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) := h ▸ Set.mem_univ 2; simp at this
  have h01u : ({(0 : Fin 3), 1} : Set (Fin 3)) ≠ Set.univ := fun h ↦ by
    have : (2 : Fin 3) ∈ ({(0 : Fin 3), 1} : Set (Fin 3)) := h ▸ Set.mem_univ 2; simp at this
  have hcap : IsCapacity μ := ⟨fun X Y hXY ↦ by
    by_cases hYu : Y = Set.univ
    · dsimp only [μ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hYu h]; split_ifs <;> norm_num
    · have hXu : X ≠ Set.univ := fun h ↦ hYu (Set.univ_subset_iff.mp (h ▸ hXY))
      dsimp only [μ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hXu,
        ite_eq_right_iff.mpr fun h ↦ absurd h hYu]
      by_cases hY12 : (1 : Fin 3) ∈ Y ∨ (2 : Fin 3) ∈ Y
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hY12 h]; split_ifs <;> norm_num
      · have hX12 : ¬ ((1 : Fin 3) ∈ X ∨ (2 : Fin 3) ∈ X) :=
          fun h ↦ hY12 (h.elim (fun hx ↦ Or.inl (hXY hx)) (fun hx ↦ Or.inr (hXY hx)))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hX12,
          ite_eq_right_iff.mpr fun h ↦ absurd h hY12]
        by_cases hY0 : (0 : Fin 3) ∈ Y
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hY0 h]; split_ifs <;> norm_num
        · have hX0 : (0 : Fin 3) ∉ X := fun hx ↦ hY0 (hXY hx)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hX0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hY0], by simp [μ, h0u], by simp [μ]⟩
  have hnotPM : ¬ SatisfiesMeasurePM μ := by
    rw [satisfiesMeasurePM_iff]; push Not
    refine ⟨∅, {(0 : Fin 3)}, {(1 : Fin 3)},
      Set.empty_ssubset.mpr (Set.singleton_nonempty (0 : Fin 3)), ?_, by simp, ?_⟩
    · have h0ne : ({(0 : Fin 3)} : Set (Fin 3)) ≠ Set.univ := fun h ↦ by
        have : (1 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3)) := h ▸ Set.mem_univ 1; simp at this
      dsimp only [μ]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0u),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0ne)]
      simp only [Fin.reduceEq, or_self, ↓reduceIte, Set.mem_singleton_iff, Set.notMem_empty]
      norm_num
    · rw [Set.empty_union, Set.singleton_union]
      simp [μ, h1u, h01u]
  refine ⟨μ, hcap, hnotPM, fun ⟨m, hm, ha⟩ ↦
    hnotPM (satisfiesQualPM_of_agreesWith hm.isCapacity_and_satisfiesMeasurePM.2 ha)⟩

/-- Strict separation on `Fin 3`: `twoFocalMassFin3` violates `SatisfiesMeasureKPS _ 1`. -/
theorem twoFocalMassFin3_not_kps_one :
    ¬ SatisfiesMeasureKPS
        (fun S : Set (Fin 3) ↦ beliefFn twoFocalMassFin3 (Set.toFinite S).toFinset) 1 ∧
      ¬ ∃ p : Fin 3 → ℝ, IsProbDist p ∧
        AgreesWith (fun S : Set (Fin 3) ↦ ∑ w ∈ (Set.toFinite S).toFinset, p w)
          (measurePreorder
            (fun S : Set (Fin 3) ↦ beliefFn twoFocalMassFin3 (Set.toFinite S).toFinset)) := by
  classical
  let bel : Set (Fin 3) → ℝ := fun S ↦ beliefFn twoFocalMassFin3 (Set.toFinite S).toFinset
  have hbv := beliefFn_eq_sum_focalSets isMassFunction_twoFocalMassFin3.nonneg
  have hnot : ¬ SatisfiesMeasureKPS bel 1 := by
    rw [satisfiesMeasureKPS_iff]; push Not
    let X : Fin 2 → Set (Fin 3) := Fin.cons {1} (Fin.cons {2} finZeroElim)
    let Y : Fin 2 → Set (Fin 3) := Fin.cons ∅ (Fin.cons {1, 2} finZeroElim)
    have h0 : bel ∅ = 0 := by
      dsimp only [bel]
      rw [show (Set.toFinite (∅ : Set (Fin 3))).toFinset = ∅ from by ext x; simp,
        hbv ∅, focalSets_twoFocalMassFin3,
        show (({({0} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))).filter
          (· ⊆ ∅)) = ∅ by decide]; simp
    have h1 : bel {1} = 0 := by
      dsimp only [bel]
      rw [show (Set.toFinite ({(1 : Fin 3)} : Set (Fin 3))).toFinset = {1} from by ext x; simp,
        hbv {1}, focalSets_twoFocalMassFin3,
        show (({({0} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))).filter
          (· ⊆ {1})) = ∅ by decide]; simp
    have h2 : bel {2} = 0 := by
      dsimp only [bel]
      rw [show (Set.toFinite ({(2 : Fin 3)} : Set (Fin 3))).toFinset = {2} from by ext x; simp,
        hbv {2}, focalSets_twoFocalMassFin3,
        show (({({0} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))).filter
          (· ⊆ {2})) = ∅ by decide]; simp
    have h12 : bel {1, 2} = 1 / 2 := by
      dsimp only [bel]
      rw [show (Set.toFinite ({(1 : Fin 3), 2} : Set (Fin 3))).toFinset = {1, 2} from by
          ext x; simp, hbv {1, 2}, focalSets_twoFocalMassFin3,
        show (({({0} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))).filter
          (· ⊆ {1, 2})) = {{1, 2}} by decide]
      simp [twoFocalMassFin3_apply, show ({1, 2} : Finset (Fin 3)) ≠ {0} by decide]
    refine ⟨X, Y, fun i ↦ ?_, fun w ↦ ?_, ?_⟩
    · fin_cases i; change bel {1} ≤ bel ∅; rw [h1, h0]
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Fintype.card_subtype, Finset.card_filter, Finset.card_filter,
        Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases w <;> simp [X, Y]
    · change bel {2} < bel {1, 2}; rw [h2, h12]; norm_num
  refine ⟨hnot, fun ⟨p, hp, ha⟩ ↦
    hnot (satisfiesMeasureKPS_def bel 1 ▸
      ((exists_isProbDist_agreesWith_iff (measurePreorder bel)).mp ⟨p, hp, ha⟩).2.2.2.2 1)⟩

end FiniteCharacterizations

end PaperLib.ProbabilityTheory
