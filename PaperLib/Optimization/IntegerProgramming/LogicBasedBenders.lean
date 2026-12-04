module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Logic-Based Benders Decomposition: Bounding Functions, Cut Linearization, and Finite Termination

This module develops the foundational mathematical theory of Logic-Based Benders Decomposition
(LBBD) for coupled optimization problems of the form
$$\min_{x \in D_x,\, y \in D_y(x)} \bigl(f(x) + g(y)\bigr)$$
over arbitrary master and subproblem domains `X` and `Y`:

- **Valid bounding functions and feasibility cuts** (`Optimization.IsLBBDValidBoundingFunction`,
  `Optimization.IsLBBDFeasibilityCut`), establishing lower bounds on subproblem infimal values and
  infeasibility pruning rules.
- **Point indicator cuts and continuous linearization** (`Optimization.lbbdPointIndicatorCut`,
  `Optimization.lbbdLinearizedCutValue`, `Optimization.max_zero_lbbdLinearizedCutValue_eq`,
  `Optimization.lbbdLinearizedCutValue_le_iff`), proving exact epigraphical equivalence between the
  pointwise indicator cut and its continuous linear relaxation over binary indicator variables.
- **No-good binary feasibility cuts** (`Optimization.noGoodBinaryCut`,
  `Optimization.noGoodBinaryCut_iff_not_forall_one`,
  `Optimization.isLBBDFeasibilityCut_noGoodBinaryCut`), characterizing exclusion of all-one binary
  assignments on nonempty finite index sets.
- **Master relaxation lower bounds, optimality, and infeasibility certificates**
  (`Optimization.lbbdMasterLowerBound`, `Optimization.lbbdMasterLowerBound_of_cuts`,
  `Optimization.lbbdOptimality_of_zeroGap`, `Optimization.lbbdInfeasible_of_masterInfeasible`).
- **Finite convergence over finite master domains**
  (`Optimization.lbbdFiniteTermination_of_distinct_trials`, `Optimization.lbbdFiniteTermination`),
  together with concrete convergence and no-good separation witnesses on `Fin 2` and `Fin 3`
  (`Optimization.exists_lbbd_convergence_witness_fin2`,
  `Optimization.exists_noGoodBinaryCut_witness_fin3`).

## Main declarations

- `Optimization.IsLBBDValidBoundingFunction`, `Optimization.isLBBDValidBoundingFunction_def`,
  `Optimization.isLBBDValidBoundingFunction_iff`,
  `Optimization.IsLBBDValidBoundingFunction.le_obj`,
  `Optimization.IsLBBDValidBoundingFunction.le_inf_subproblem`.
- `Optimization.IsLBBDFeasibilityCut`, `Optimization.isLBBDFeasibilityCut_def`,
  `Optimization.isLBBDFeasibilityCut_iff`.
- `Optimization.lbbdPointIndicatorCut`, `Optimization.lbbdPointIndicatorCut_def`,
  `Optimization.lbbdPointIndicatorCut_of_forall`,
  `Optimization.lbbdPointIndicatorCut_of_exists_ne`.
- `Optimization.lbbdLinearizedCutValue`, `Optimization.lbbdLinearizedCutValue_def`,
  `Optimization.lbbdLinearizedCutValue_apply`,
  `Optimization.max_zero_lbbdLinearizedCutValue_eq`,
  `Optimization.lbbdLinearizedCutValue_le_iff`.
- `Optimization.noGoodBinaryCut`, `Optimization.noGoodBinaryCut_def`,
  `Optimization.noGoodBinaryCut_iff`, `Optimization.noGoodBinaryCut_iff_not_forall_one`,
  `Optimization.isLBBDFeasibilityCut_noGoodBinaryCut`.
- `Optimization.lbbdMasterLowerBound`, `Optimization.lbbdMasterLowerBound_def`,
  `Optimization.lbbdMasterLowerBound_iff`, `Optimization.lbbdMasterLowerBound_of_cuts`,
  `Optimization.lbbdOptimality_of_zeroGap`, `Optimization.lbbdInfeasible_of_masterInfeasible`.
- `Optimization.lbbdFiniteTermination_of_distinct_trials`, `Optimization.lbbdFiniteTermination`.
- `Optimization.exists_lbbd_convergence_witness_fin2`,
  `Optimization.exists_noGoodBinaryCut_witness_fin3`.
-/

public section

namespace Optimization

/-! ### 1. Valid Bounding Functions and Feasibility Cuts -/

section BoundingAndFeasibility

/-- A function `B : X → ℝ` is a **valid Logic-Based Benders bounding function** at `(xHat, eps)`
for the coupled problem `min_{x ∈ D_x, y ∈ D_y x} (f x + g y)` if `B xHat = f xHat + eps` and
`B x ≤ f x + g y` for every globally feasible pair `(x, y)`. -/
def IsLBBDValidBoundingFunction {X Y : Type*} (D_x : Set X) (D_y : X → Set Y)
    (f : X → ℝ) (g : Y → ℝ) (xHat : X) (eps : ℝ) (B : X → ℝ) : Prop :=
  B xHat = f xHat + eps ∧ ∀ x ∈ D_x, ∀ y ∈ D_y x, B x ≤ f x + g y

/-- Definitional equality for `Optimization.IsLBBDValidBoundingFunction`. -/
theorem isLBBDValidBoundingFunction_def {X Y : Type*} (D_x : Set X) (D_y : X → Set Y)
    (f : X → ℝ) (g : Y → ℝ) (xHat : X) (eps : ℝ) (B : X → ℝ) :
    IsLBBDValidBoundingFunction D_x D_y f g xHat eps B =
      (B xHat = f xHat + eps ∧ ∀ x ∈ D_x, ∀ y ∈ D_y x, B x ≤ f x + g y) := by
  unfold IsLBBDValidBoundingFunction
  rfl

/-- Unfolding equivalence for `Optimization.IsLBBDValidBoundingFunction`. -/
@[simp, grind =]
theorem isLBBDValidBoundingFunction_iff {X Y : Type*} {D_x : Set X} {D_y : X → Set Y}
    {f : X → ℝ} {g : Y → ℝ} {xHat : X} {eps : ℝ} {B : X → ℝ} :
    IsLBBDValidBoundingFunction D_x D_y f g xHat eps B ↔
      B xHat = f xHat + eps ∧ ∀ x ∈ D_x, ∀ y ∈ D_y x, B x ≤ f x + g y := by
  unfold IsLBBDValidBoundingFunction
  rfl

/-- A valid bounding function at `(xHat, eps)` evaluates to `f xHat + eps` at `xHat`. -/
theorem IsLBBDValidBoundingFunction.apply_self {X Y : Type*} {D_x : Set X} {D_y : X → Set Y}
    {f : X → ℝ} {g : Y → ℝ} {xHat : X} {eps : ℝ} {B : X → ℝ}
    (hB : IsLBBDValidBoundingFunction D_x D_y f g xHat eps B) :
    B xHat = f xHat + eps :=
  hB.1

/-- A valid bounding function lower-bounds `f x + g y` for every `x ∈ D_x` and `y ∈ D_y x`. -/
theorem IsLBBDValidBoundingFunction.le_obj {X Y : Type*} {D_x : Set X} {D_y : X → Set Y}
    {f : X → ℝ} {g : Y → ℝ} {xHat : X} {eps : ℝ} {B : X → ℝ}
    (hB : IsLBBDValidBoundingFunction D_x D_y f g xHat eps B)
    {x : X} (hx : x ∈ D_x) {y : Y} (hy : y ∈ D_y x) :
    B x ≤ f x + g y :=
  hB.2 x hx y hy

/-- At any master candidate `x ∈ D_x` with nonempty subproblem feasible set `D_y x`, a valid
bounding function lower-bounds the infimal coupled objective
`sInf ((fun y ↦ f x + g y) '' D_y x)`. -/
theorem IsLBBDValidBoundingFunction.le_inf_subproblem {X Y : Type*} {D_x : Set X}
    {D_y : X → Set Y} {f : X → ℝ} {g : Y → ℝ} {xHat : X} {eps : ℝ} {B : X → ℝ}
    (hB : IsLBBDValidBoundingFunction D_x D_y f g xHat eps B)
    {x : X} (hx : x ∈ D_x) (hne : (D_y x).Nonempty) :
    B x ≤ sInf ((fun y ↦ f x + g y) '' D_y x) :=
  le_csInf (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hB.2 x hx y hy)

/-- At any master candidate `x ∈ D_x` with nonempty subproblem feasible set `D_y x`, a valid
bounding function satisfies `B x ≤ f x + sInf (g '' D_y x)`. -/
theorem IsLBBDValidBoundingFunction.le_add_sInf {X Y : Type*} {D_x : Set X}
    {D_y : X → Set Y} {f : X → ℝ} {g : Y → ℝ} {xHat : X} {eps : ℝ} {B : X → ℝ}
    (hB : IsLBBDValidBoundingFunction D_x D_y f g xHat eps B)
    {x : X} (hx : x ∈ D_x) (hne : (D_y x).Nonempty) :
    B x ≤ f x + sInf (g '' D_y x) := by
  have hle : B x - f x ≤ sInf (g '' D_y x) :=
    le_csInf (hne.image g) (by rintro _ ⟨y, hy, rfl⟩; linarith [hB.2 x hx y hy])
  linarith

/-- Any function `B₂ ≤ B₁` on `D_x` that agrees with `B₁` at `xHat` inherits validity as a
bounding function at `(xHat, eps)`. -/
theorem IsLBBDValidBoundingFunction.of_le {X Y : Type*} {D_x : Set X} {D_y : X → Set Y}
    {f : X → ℝ} {g : Y → ℝ} {xHat : X} {eps : ℝ} {B₁ B₂ : X → ℝ}
    (hB₁ : IsLBBDValidBoundingFunction D_x D_y f g xHat eps B₁)
    (hself : B₂ xHat = f xHat + eps) (hle : ∀ x ∈ D_x, B₂ x ≤ B₁ x) :
    IsLBBDValidBoundingFunction D_x D_y f g xHat eps B₂ :=
  ⟨hself, fun x hx y hy ↦ (hle x hx).trans (hB₁.2 x hx y hy)⟩

/-- A predicate `F : X → Prop` is a **valid Logic-Based Benders feasibility cut** for
`(D_x, D_y)` if every `x ∈ D_x` whose subproblem `D_y x` is nonempty satisfies `F x`. -/
def IsLBBDFeasibilityCut {X Y : Type*} (D_x : Set X) (D_y : X → Set Y) (F : X → Prop) : Prop :=
  ∀ x ∈ D_x, (D_y x).Nonempty → F x

/-- Definitional equality for `Optimization.IsLBBDFeasibilityCut`. -/
theorem isLBBDFeasibilityCut_def {X Y : Type*} (D_x : Set X) (D_y : X → Set Y) (F : X → Prop) :
    IsLBBDFeasibilityCut D_x D_y F = (∀ x ∈ D_x, (D_y x).Nonempty → F x) := by
  unfold IsLBBDFeasibilityCut
  rfl

/-- Unfolding equivalence for `Optimization.IsLBBDFeasibilityCut`. -/
@[simp, grind =]
theorem isLBBDFeasibilityCut_iff {X Y : Type*} {D_x : Set X} {D_y : X → Set Y} {F : X → Prop} :
    IsLBBDFeasibilityCut D_x D_y F ↔ ∀ x ∈ D_x, (D_y x).Nonempty → F x := by
  unfold IsLBBDFeasibilityCut
  rfl

/-- Every globally feasible pair `x ∈ D_x`, `y ∈ D_y x` satisfies any valid feasibility cut `F`.
-/
theorem IsLBBDFeasibilityCut.apply {X Y : Type*} {D_x : Set X} {D_y : X → Set Y} {F : X → Prop}
    (hF : IsLBBDFeasibilityCut D_x D_y F) {x : X} (hx : x ∈ D_x) {y : Y} (hy : y ∈ D_y x) :
    F x :=
  hF x hx ⟨y, hy⟩

/-- If `x ∈ D_x` violates a valid feasibility cut `F`, then its subproblem feasible set `D_y x`
is empty. -/
theorem IsLBBDFeasibilityCut.empty_of_not {X Y : Type*} {D_x : Set X} {D_y : X → Set Y}
    {F : X → Prop} (hF : IsLBBDFeasibilityCut D_x D_y F) {x : X} (hx : x ∈ D_x)
    (hnF : ¬ F x) :
    D_y x = ∅ :=
  Set.eq_empty_of_forall_notMem fun y hy ↦ hnF (hF x hx ⟨y, hy⟩)

/-- The conjunction of two valid feasibility cuts is a valid feasibility cut. -/
theorem IsLBBDFeasibilityCut.and {X Y : Type*} {D_x : Set X} {D_y : X → Set Y}
    {F₁ F₂ : X → Prop} (hF₁ : IsLBBDFeasibilityCut D_x D_y F₁)
    (hF₂ : IsLBBDFeasibilityCut D_x D_y F₂) :
    IsLBBDFeasibilityCut D_x D_y (fun x ↦ F₁ x ∧ F₂ x) :=
  fun x hx hne ↦ ⟨hF₁ x hx hne, hF₂ x hx hne⟩

end BoundingAndFeasibility

/-! ### 2. Point Indicator Cuts and Continuous Linearization -/

section LinearizedCut

/-- The **pointwise indicator cut** over a finite index set `U : Finset I` with value `ζ : ℝ`
takes value `ζ` when `h i = 1` for all `i ∈ U`, and `0` otherwise. -/
def lbbdPointIndicatorCut {I : Type*} (U : Finset I) (ζ : ℝ) (h : I → ℕ) : ℝ := by
  classical exact if ∀ i ∈ U, h i = 1 then ζ else 0

/-- Definitional equality for `Optimization.lbbdPointIndicatorCut`. -/
theorem lbbdPointIndicatorCut_def {I : Type*} (U : Finset I) (ζ : ℝ) (h : I → ℕ) :
    lbbdPointIndicatorCut U ζ h =
      by classical exact if ∀ i ∈ U, h i = 1 then ζ else 0 := by
  unfold lbbdPointIndicatorCut
  rfl

/-- Evaluation of `Optimization.lbbdPointIndicatorCut` when `h i = 1` for every `i ∈ U`. -/
@[simp, grind =]
theorem lbbdPointIndicatorCut_of_forall {I : Type*} {U : Finset I} {ζ : ℝ} {h : I → ℕ}
    (hh : ∀ i ∈ U, h i = 1) :
    lbbdPointIndicatorCut U ζ h = ζ := by
  unfold lbbdPointIndicatorCut
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hh hnot

/-- Evaluation of `Optimization.lbbdPointIndicatorCut` when `¬ ∀ i ∈ U, h i = 1`. -/
@[simp, grind =]
theorem lbbdPointIndicatorCut_of_not_forall {I : Type*} {U : Finset I} {ζ : ℝ} {h : I → ℕ}
    (hh : ¬ ∀ i ∈ U, h i = 1) :
    lbbdPointIndicatorCut U ζ h = 0 := by
  unfold lbbdPointIndicatorCut
  exact ite_eq_right_iff.mpr fun hall ↦ absurd hall hh

/-- Evaluation of `Optimization.lbbdPointIndicatorCut` when `h i ≠ 1` for some `i ∈ U`. -/
theorem lbbdPointIndicatorCut_of_exists_ne {I : Type*} {U : Finset I} {ζ : ℝ} {h : I → ℕ}
    (hex : ∃ i ∈ U, h i ≠ 1) :
    lbbdPointIndicatorCut U ζ h = 0 := by
  apply lbbdPointIndicatorCut_of_not_forall
  intro hall
  obtain ⟨i, hiU, hne⟩ := hex
  exact hne (hall i hiU)

/-- For `0 ≤ ζ`, the pointwise indicator cut is everywhere nonnegative. -/
theorem lbbdPointIndicatorCut_nonneg {I : Type*} {U : Finset I} {ζ : ℝ} (hζ : 0 ≤ ζ)
    (h : I → ℕ) :
    0 ≤ lbbdPointIndicatorCut U ζ h := by
  by_cases hh : ∀ i ∈ U, h i = 1
  · rw [lbbdPointIndicatorCut_of_forall hh]
    exact hζ
  · rw [lbbdPointIndicatorCut_of_not_forall hh]

/-- For `0 ≤ ζ`, the pointwise indicator cut never exceeds `ζ`. -/
theorem lbbdPointIndicatorCut_le {I : Type*} {U : Finset I} {ζ : ℝ} (hζ : 0 ≤ ζ) (h : I → ℕ) :
    lbbdPointIndicatorCut U ζ h ≤ ζ := by
  by_cases hh : ∀ i ∈ U, h i = 1
  · rw [lbbdPointIndicatorCut_of_forall hh]
  · rw [lbbdPointIndicatorCut_of_not_forall hh]
    exact hζ

/-- The **continuous linearized Logic-Based Benders cut** over `U : Finset I` with magnitude
`ζ : ℝ`:
$$\zeta - \zeta\Bigl(|U| - \sum_{i \in U} h_i\Bigr).$$ -/
def lbbdLinearizedCutValue {I : Type*} (U : Finset I) (ζ : ℝ) (h : I → ℕ) : ℝ :=
  ζ - ζ * ((U.card : ℝ) - ∑ i ∈ U, (h i : ℝ))

/-- Definitional equality for `Optimization.lbbdLinearizedCutValue`. -/
theorem lbbdLinearizedCutValue_def {I : Type*} (U : Finset I) (ζ : ℝ) (h : I → ℕ) :
    lbbdLinearizedCutValue U ζ h = ζ - ζ * ((U.card : ℝ) - ∑ i ∈ U, (h i : ℝ)) := by
  unfold lbbdLinearizedCutValue
  rfl

/-- Evaluation formula for `Optimization.lbbdLinearizedCutValue`. -/
@[simp, grind =]
theorem lbbdLinearizedCutValue_apply {I : Type*} (U : Finset I) (ζ : ℝ) (h : I → ℕ) :
    lbbdLinearizedCutValue U ζ h = ζ - ζ * ((U.card : ℝ) - ∑ i ∈ U, (h i : ℝ)) := by
  unfold lbbdLinearizedCutValue
  rfl

private lemma sum_natCast_real_eq {I : Type*} (U : Finset I) (h : I → ℕ) :
    ∑ i ∈ U, (h i : ℝ) = ((∑ i ∈ U, h i : ℕ) : ℝ) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

private lemma sum_nat_le_card_of_binary {I : Type*} {U : Finset I} {h : I → ℕ}
    (hh : ∀ i ∈ U, h i = 0 ∨ h i = 1) :
    ∑ i ∈ U, h i ≤ U.card := by
  calc
    ∑ i ∈ U, h i ≤ ∑ _i ∈ U, 1 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rcases hh i hi with h0 | h1 <;> omega
    _ = U.card := by simp

private lemma sum_nat_eq_card_iff_forall_one {I : Type*} {U : Finset I} {h : I → ℕ}
    (hh : ∀ i ∈ U, h i = 0 ∨ h i = 1) :
    ∑ i ∈ U, h i = U.card ↔ ∀ i ∈ U, h i = 1 := by
  constructor
  · intro hsum i hi
    have hle : ∀ j ∈ U, h j ≤ 1 := fun j hj ↦ by rcases hh j hj with h0 | h1 <;> omega
    have hsum' : ∑ j ∈ U, h j = ∑ _j ∈ U, 1 := by simpa using hsum
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum' i hi
  · intro hall
    calc
      ∑ i ∈ U, h i = ∑ _i ∈ U, 1 := Finset.sum_congr rfl hall
      _ = U.card := by simp

/-- When `h i = 1` for all `i ∈ U`, `lbbdLinearizedCutValue U ζ h = ζ`. -/
theorem lbbdLinearizedCutValue_of_forall {I : Type*} {U : Finset I} {ζ : ℝ} {h : I → ℕ}
    (hh : ∀ i ∈ U, h i = 1) :
    lbbdLinearizedCutValue U ζ h = ζ := by
  have hnat : ∑ i ∈ U, h i = U.card := (sum_nat_eq_card_iff_forall_one
    (fun i hi ↦ Or.inr (hh i hi))).mpr hh
  have hsum : ∑ i ∈ U, (h i : ℝ) = (U.card : ℝ) := by
    rw [sum_natCast_real_eq, hnat]
  simp [lbbdLinearizedCutValue_apply, hsum]

/-- When `0 ≤ ζ`, `h` takes binary values `{0, 1}` on `U`, and not all `h i` equal `1`, the
linearized cut value `lbbdLinearizedCutValue U ζ h` is nonpositive. -/
theorem lbbdLinearizedCutValue_nonpos_of_not_forall {I : Type*} {U : Finset I} {ζ : ℝ}
    (hζ : 0 ≤ ζ) {h : I → ℕ} (hh : ∀ i ∈ U, h i = 0 ∨ h i = 1)
    (hnot : ¬ ∀ i ∈ U, h i = 1) :
    lbbdLinearizedCutValue U ζ h ≤ 0 := by
  have hle : ∑ i ∈ U, h i ≤ U.card := sum_nat_le_card_of_binary hh
  have hne : ∑ i ∈ U, h i ≠ U.card := fun heq ↦
    hnot ((sum_nat_eq_card_iff_forall_one hh).mp heq)
  have hlt : ∑ i ∈ U, h i + 1 ≤ U.card := by omega
  have hreal : (∑ i ∈ U, (h i : ℝ)) + 1 ≤ (U.card : ℝ) := by
    rw [sum_natCast_real_eq]
    exact_mod_cast hlt
  have hdiff : (1 : ℝ) ≤ (U.card : ℝ) - ∑ i ∈ U, (h i : ℝ) := by linarith
  simp only [lbbdLinearizedCutValue_apply]
  nlinarith

/-- **Exact epigraphical max-identity for linearized Logic-Based Benders cuts.** For any `0 ≤ ζ`
and binary assignment `h : I → {0, 1}` on `U`,
$$\max\bigl(0,\, \zeta - \zeta(|U| - \sum_{i \in U} h_i)\bigr)
  = \begin{cases} \zeta & \text{if } h_i = 1 \text{ for all } i \in U,\\ 0 & \text{otherwise.}
  \end{cases}$$ -/
theorem max_zero_lbbdLinearizedCutValue_eq {I : Type*} {U : Finset I} {ζ : ℝ} (hζ : 0 ≤ ζ)
    {h : I → ℕ} (hh : ∀ i ∈ U, h i = 0 ∨ h i = 1) :
    max 0 (lbbdLinearizedCutValue U ζ h) = lbbdPointIndicatorCut U ζ h := by
  by_cases hall : ∀ i ∈ U, h i = 1
  · rw [lbbdLinearizedCutValue_of_forall hall, lbbdPointIndicatorCut_of_forall hall,
      max_eq_right hζ]
  · rw [lbbdPointIndicatorCut_of_not_forall hall, max_eq_left]
    exact lbbdLinearizedCutValue_nonpos_of_not_forall hζ hh hall

/-- **Epigraphical equivalence of linearized and indicator cuts.** For `0 ≤ ζ`, `0 ≤ z`, and
binary `h` on `U`, the linear inequality `lbbdLinearizedCutValue U ζ h ≤ z` holds if and only if
the indicator inequality `lbbdPointIndicatorCut U ζ h ≤ z` holds. -/
theorem lbbdLinearizedCutValue_le_iff {I : Type*} {U : Finset I} {ζ z : ℝ} (hζ : 0 ≤ ζ)
    (hz : 0 ≤ z) {h : I → ℕ} (hh : ∀ i ∈ U, h i = 0 ∨ h i = 1) :
    lbbdLinearizedCutValue U ζ h ≤ z ↔ lbbdPointIndicatorCut U ζ h ≤ z := by
  rw [← max_zero_lbbdLinearizedCutValue_eq hζ hh, max_le_iff]
  exact ⟨fun hle ↦ ⟨hz, hle⟩, fun hboth ↦ hboth.2⟩

/-- Whenever `h : X → I → ℕ` is binary on `U` over `D_x`, equals `1` on `U` at `xHat`, and the
coupled objective `f x + g y` is nonnegative on feasible pairs and at least `f xHat + eps ≥ 0`
whenever `h x = 1` on `U`, the continuous linearized cut
`x ↦ lbbdLinearizedCutValue U (f xHat + eps) (h x)` is a valid Logic-Based Benders bounding
function at `(xHat, eps)`. -/
theorem isLBBDValidBoundingFunction_lbbdLinearizedCutValue {X Y I : Type*} {D_x : Set X}
    {D_y : X → Set Y} {f : X → ℝ} {g : Y → ℝ} {xHat : X} {eps : ℝ}
    {U : Finset I} {h : X → I → ℕ}
    (hbin : ∀ x ∈ D_x, ∀ i ∈ U, h x i = 0 ∨ h x i = 1)
    (hhat : ∀ i ∈ U, h xHat i = 1)
    (hnonneg_val : 0 ≤ f xHat + eps)
    (hnonneg_obj : ∀ x ∈ D_x, ∀ y ∈ D_y x, 0 ≤ f x + g y)
    (hdom : ∀ x ∈ D_x, ∀ y ∈ D_y x, (∀ i ∈ U, h x i = 1) → f xHat + eps ≤ f x + g y) :
    IsLBBDValidBoundingFunction D_x D_y f g xHat eps
      (fun x ↦ lbbdLinearizedCutValue U (f xHat + eps) (h x)) := by
  refine ⟨lbbdLinearizedCutValue_of_forall hhat, fun x hx y hy ↦ ?_⟩
  rw [lbbdLinearizedCutValue_le_iff hnonneg_val (hnonneg_obj x hx y hy) (hbin x hx)]
  by_cases hall : ∀ i ∈ U, h x i = 1
  · rw [lbbdPointIndicatorCut_of_forall hall]
    exact hdom x hx y hy hall
  · rw [lbbdPointIndicatorCut_of_not_forall hall]
    exact hnonneg_obj x hx y hy

end LinearizedCut

/-! ### 3. No-Good Binary Feasibility Cuts -/

section NoGoodCut

/-- The **no-good binary feasibility cut** on a finite index set `U : Finset I`:
$$\sum_{i \in U} h_i \le |U| - 1.$$ -/
def noGoodBinaryCut {I : Type*} (U : Finset I) (h : I → ℕ) : Prop :=
  ∑ i ∈ U, h i ≤ U.card - 1

/-- Definitional equality for `Optimization.noGoodBinaryCut`. -/
theorem noGoodBinaryCut_def {I : Type*} (U : Finset I) (h : I → ℕ) :
    noGoodBinaryCut U h = (∑ i ∈ U, h i ≤ U.card - 1) := by
  unfold noGoodBinaryCut
  rfl

/-- Unfolding equivalence for `Optimization.noGoodBinaryCut`. -/
@[simp, grind =]
theorem noGoodBinaryCut_iff {I : Type*} {U : Finset I} {h : I → ℕ} :
    noGoodBinaryCut U h ↔ ∑ i ∈ U, h i ≤ U.card - 1 := by
  unfold noGoodBinaryCut
  rfl

/-- On a nonempty finite index set `U`, a binary assignment `h : I → {0, 1}` satisfies the
no-good cut `∑ i ∈ U, h i ≤ |U| - 1` if and only if not all `h i` (`i ∈ U`) equal `1`. -/
theorem noGoodBinaryCut_iff_not_forall_one {I : Type*} {U : Finset I} (hU : U.Nonempty)
    {h : I → ℕ} (hh : ∀ i ∈ U, h i = 0 ∨ h i = 1) :
    noGoodBinaryCut U h ↔ ¬ ∀ i ∈ U, h i = 1 := by
  have hcard : 1 ≤ U.card := Finset.card_pos.mpr hU
  have hle : ∑ i ∈ U, h i ≤ U.card := sum_nat_le_card_of_binary hh
  rw [noGoodBinaryCut_iff, ← sum_nat_eq_card_iff_forall_one hh]
  omega

/-- Equivalently, on a nonempty finite index set `U`, a binary assignment `h` satisfies
`noGoodBinaryCut U h` if and only if `h i = 0` for at least one `i ∈ U`. -/
theorem noGoodBinaryCut_iff_exists_eq_zero {I : Type*} {U : Finset I} (hU : U.Nonempty)
    {h : I → ℕ} (hh : ∀ i ∈ U, h i = 0 ∨ h i = 1) :
    noGoodBinaryCut U h ↔ ∃ i ∈ U, h i = 0 := by
  rw [noGoodBinaryCut_iff_not_forall_one hU hh]
  push Not
  refine ⟨fun ⟨i, hi, hne⟩ ↦ ⟨i, hi, ?_⟩, fun ⟨i, hi, h0⟩ ↦ ⟨i, hi, by omega⟩⟩
  rcases hh i hi with h0 | h1
  · exact h0
  · exact absurd h1 hne

/-- If `h : X → I → ℕ` is binary on a nonempty finite set `U` over `D_x` and every `x ∈ D_x`
with `∀ i ∈ U, h x i = 1` has infeasible subproblem `D_y x = ∅`, then `x ↦ noGoodBinaryCut U (h x)`
is a valid Logic-Based Benders feasibility cut. -/
theorem isLBBDFeasibilityCut_noGoodBinaryCut {X Y I : Type*} {D_x : Set X} {D_y : X → Set Y}
    {h : X → I → ℕ} {U : Finset I} (hU : U.Nonempty)
    (hbin : ∀ x ∈ D_x, ∀ i ∈ U, h x i = 0 ∨ h x i = 1)
    (hmono : ∀ x ∈ D_x, (∀ i ∈ U, h x i = 1) → D_y x = ∅) :
    IsLBBDFeasibilityCut D_x D_y (fun x ↦ noGoodBinaryCut U (h x)) := by
  intro x hx hne
  rw [noGoodBinaryCut_iff_not_forall_one hU (hbin x hx)]
  intro hall
  have hemp : D_y x = ∅ := hmono x hx hall
  rw [hemp] at hne
  exact Set.not_nonempty_empty hne

end NoGoodCut

/-! ### 4. Master Lower Bounds, Global Optimality, and Infeasibility Certificates -/

section MasterAndOptimality

/-- A scalar `z : ℝ` is a **valid Logic-Based Benders master lower bound** for `(D_x, D_y, f, g)`
if `z ≤ f x + g y` for every globally feasible pair `(x, y)` (`x ∈ D_x`, `y ∈ D_y x`). -/
def lbbdMasterLowerBound {X Y : Type*} (D_x : Set X) (D_y : X → Set Y)
    (f : X → ℝ) (g : Y → ℝ) (z : ℝ) : Prop :=
  ∀ x ∈ D_x, ∀ y ∈ D_y x, z ≤ f x + g y

/-- Definitional equality for `Optimization.lbbdMasterLowerBound`. -/
theorem lbbdMasterLowerBound_def {X Y : Type*} (D_x : Set X) (D_y : X → Set Y)
    (f : X → ℝ) (g : Y → ℝ) (z : ℝ) :
    lbbdMasterLowerBound D_x D_y f g z = (∀ x ∈ D_x, ∀ y ∈ D_y x, z ≤ f x + g y) := by
  unfold lbbdMasterLowerBound
  rfl

/-- Unfolding equivalence for `Optimization.lbbdMasterLowerBound`. -/
@[simp, grind =]
theorem lbbdMasterLowerBound_iff {X Y : Type*} {D_x : Set X} {D_y : X → Set Y}
    {f : X → ℝ} {g : Y → ℝ} {z : ℝ} :
    lbbdMasterLowerBound D_x D_y f g z ↔ ∀ x ∈ D_x, ∀ y ∈ D_y x, z ≤ f x + g y := by
  unfold lbbdMasterLowerBound
  rfl

/-- **Master relaxation validity.** Given a baseline lower-bounding function `B_base`, valid
bounding functions `B r` (`r : Fin k`), and valid feasibility cuts `F j` (`j : Fin m`), any
lower bound `zStar` on the master objective over `{ (x, z) | x ∈ D_x, B_base x ≤ z, ∀ r, B r x ≤ z,
∀ j, F j x }` is a valid global lower bound `lbbdMasterLowerBound D_x D_y f g zStar`. -/
theorem lbbdMasterLowerBound_of_cuts {X Y : Type*} {D_x : Set X} {D_y : X → Set Y}
    {f : X → ℝ} {g : Y → ℝ} {k m : ℕ}
    {B_base : X → ℝ} {xHat : Fin k → X} {eps : Fin k → ℝ} {B : Fin k → X → ℝ}
    {F : Fin m → X → Prop} {zStar : ℝ}
    (hbase : ∀ x ∈ D_x, ∀ y ∈ D_y x, B_base x ≤ f x + g y)
    (hB : ∀ r : Fin k, IsLBBDValidBoundingFunction D_x D_y f g (xHat r) (eps r) (B r))
    (hF : ∀ j : Fin m, IsLBBDFeasibilityCut D_x D_y (F j))
    (hmin : ∀ x ∈ D_x, ∀ z : ℝ,
      B_base x ≤ z → (∀ r : Fin k, B r x ≤ z) → (∀ j : Fin m, F j x) → zStar ≤ z) :
    lbbdMasterLowerBound D_x D_y f g zStar := by
  intro x hx y hy
  refine hmin x hx (f x + g y) (hbase x hx y hy) (fun r ↦ (hB r).2 x hx y hy) ?_
  intro j
  exact hF j x hx ⟨y, hy⟩

/-- Specialization of `Optimization.lbbdMasterLowerBound_of_cuts` with a constant baseline lower
bound `z₀ ≤ z` in the master problem. -/
theorem lbbdMasterLowerBound_of_const_and_cuts {X Y : Type*} {D_x : Set X} {D_y : X → Set Y}
    {f : X → ℝ} {g : Y → ℝ} {k m : ℕ}
    {z₀ : ℝ} {xHat : Fin k → X} {eps : Fin k → ℝ} {B : Fin k → X → ℝ}
    {F : Fin m → X → Prop} {zStar : ℝ}
    (hbase : lbbdMasterLowerBound D_x D_y f g z₀)
    (hB : ∀ r : Fin k, IsLBBDValidBoundingFunction D_x D_y f g (xHat r) (eps r) (B r))
    (hF : ∀ j : Fin m, IsLBBDFeasibilityCut D_x D_y (F j))
    (hmin : ∀ x ∈ D_x, ∀ z : ℝ,
      z₀ ≤ z → (∀ r : Fin k, B r x ≤ z) → (∀ j : Fin m, F j x) → zStar ≤ z) :
    lbbdMasterLowerBound D_x D_y f g zStar :=
  lbbdMasterLowerBound_of_cuts hbase hB hF hmin

/-- **Zero-gap global optimality certificate.** If `(xHat, yHat)` is globally feasible
(`xHat ∈ D_x`, `yHat ∈ D_y xHat`), `zHat` is a valid master lower bound, and
`f xHat + g yHat ≤ zHat`, then `(xHat, yHat)` is globally optimal with optimal value
`f xHat + g yHat = zHat`. -/
theorem lbbdOptimality_of_zeroGap {X Y : Type*} {D_x : Set X} {D_y : X → Set Y}
    {f : X → ℝ} {g : Y → ℝ} {xHat : X} {yHat : Y} {zHat : ℝ}
    (hx : xHat ∈ D_x) (hy : yHat ∈ D_y xHat)
    (hLB : lbbdMasterLowerBound D_x D_y f g zHat)
    (hgap : f xHat + g yHat ≤ zHat) :
    (∀ x ∈ D_x, ∀ y ∈ D_y x, f xHat + g yHat ≤ f x + g y) ∧ f xHat + g yHat = zHat := by
  have hz : zHat ≤ f xHat + g yHat := hLB xHat hx yHat hy
  refine ⟨fun x hx' y hy' ↦ ?_, le_antisymm hgap hz⟩
  exact hgap.trans (hLB x hx' y hy')

/-- **Master infeasibility certificate.** If every globally feasible pair `(x, y)` satisfies the
baseline bound `B_base`, valid bounding functions `B r`, and valid feasibility cuts `F j`, while no
`(x, z)` with `x ∈ D_x` satisfies the accumulated master constraints, then `D_y x = ∅` for every
`x ∈ D_x`. -/
theorem lbbdInfeasible_of_masterInfeasible {X Y : Type*} {D_x : Set X} {D_y : X → Set Y}
    {f : X → ℝ} {g : Y → ℝ} {k m : ℕ}
    {B_base : X → ℝ} {xHat : Fin k → X} {eps : Fin k → ℝ} {B : Fin k → X → ℝ}
    {F : Fin m → X → Prop}
    (hbase : ∀ x ∈ D_x, ∀ y ∈ D_y x, B_base x ≤ f x + g y)
    (hB : ∀ r : Fin k, IsLBBDValidBoundingFunction D_x D_y f g (xHat r) (eps r) (B r))
    (hF : ∀ j : Fin m, IsLBBDFeasibilityCut D_x D_y (F j))
    (hinfeas : ∀ x ∈ D_x, ∀ z : ℝ,
      ¬ (B_base x ≤ z ∧ (∀ r : Fin k, B r x ≤ z) ∧ (∀ j : Fin m, F j x))) :
    ∀ x ∈ D_x, D_y x = ∅ := by
  intro x hx
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  exact hinfeas x hx (f x + g y)
    ⟨hbase x hx y hy, fun r ↦ (hB r).2 x hx y hy, fun j ↦ hF j x hx ⟨y, hy⟩⟩

end MasterAndOptimality

/-! ### 5. Finite Termination over Finite Master Domains -/

section FiniteTermination

private lemma card_fin_le_of_injective_into_set {X : Type*} {D_x : Set X} [Fintype D_x]
    {k : ℕ} {xHat : Fin k → X} (hx : ∀ r : Fin k, xHat r ∈ D_x) (hinj : Function.Injective xHat) :
    k ≤ Fintype.card D_x := by
  let φ : Fin k → D_x := fun r ↦ ⟨xHat r, hx r⟩
  have hφ : Function.Injective φ := fun i j hij ↦ hinj (congrArg Subtype.val hij)
  simpa using Fintype.card_le_of_injective φ hφ

/-- **Finite termination for optimality-cut iterations.** If `D_x` is finite and at each step
`r : Fin k` the master candidate `xHat r ∈ D_x` has a feasible subproblem response
`yHat r ∈ D_y (xHat r)`, a valid bounding function `B r` at `(xHat r, g (yHat r))` enforced in all
subsequent master steps `j > r` (`B r (xHat j) ≤ zHat j`), and a positive optimality gap at step `r`
(`∀ y ∈ D_y (xHat r), zHat r < f (xHat r) + g y`), then all `k` trial points `xHat r` are distinct
and `k ≤ Fintype.card D_x`. -/
theorem lbbdFiniteTermination_of_distinct_trials {X Y : Type*}
    {D_x : Set X} [Fintype D_x] {D_y : X → Set Y} {f : X → ℝ} {g : Y → ℝ} {k : ℕ}
    (xHat : Fin k → X) (yHat : Fin k → Y) (zHat : Fin k → ℝ) (B : Fin k → X → ℝ)
    (hx : ∀ r : Fin k, xHat r ∈ D_x)
    (hy : ∀ r : Fin k, yHat r ∈ D_y (xHat r))
    (hvalid : ∀ r : Fin k, IsLBBDValidBoundingFunction D_x D_y f g (xHat r) (g (yHat r)) (B r))
    (hcut : ∀ i j : Fin k, i < j → B i (xHat j) ≤ zHat j)
    (hgap : ∀ r : Fin k, ∀ y ∈ D_y (xHat r), zHat r < f (xHat r) + g y) :
    k ≤ Fintype.card D_x := by
  refine card_fin_le_of_injective_into_set hx fun i j heq ↦ ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hyj : yHat i ∈ D_y (xHat j) := heq ▸ hy i
    have hlt : zHat j < f (xHat j) + g (yHat i) := hgap j (yHat i) hyj
    have hle : f (xHat j) + g (yHat i) ≤ zHat j := by
      calc
        f (xHat j) + g (yHat i) = f (xHat i) + g (yHat i) := by rw [heq]
        _ = B i (xHat i) := (hvalid i).1.symm
        _ = B i (xHat j) := by rw [heq]
        _ ≤ zHat j := hcut i j hij
    linarith
  · have hyi : yHat j ∈ D_y (xHat i) := heq.symm ▸ hy j
    have hlt : zHat i < f (xHat i) + g (yHat j) := hgap i (yHat j) hyi
    have hle : f (xHat i) + g (yHat j) ≤ zHat i := by
      calc
        f (xHat i) + g (yHat j) = f (xHat j) + g (yHat j) := by rw [heq]
        _ = B j (xHat j) := (hvalid j).1.symm
        _ = B j (xHat i) := by rw [heq]
        _ ≤ zHat i := hcut j i hji
    linarith

/-- **General finite termination of Logic-Based Benders Decomposition.** Suppose `D_x` is finite
and at each step `r : Fin k` with candidate `xHat r ∈ D_x`:
1. Either step `r` generates a valid bounding function `B r` at `(xHat r, g (yHat r))` for some
   `yHat r ∈ D_y (xHat r)` that is enforced at all later steps `j > r` (`B r (xHat j) ≤ zHat j`),
2. Or step `r` generates a feasibility cut `F r` violated at `xHat r` (`¬ F r (xHat r)`) and
   enforced at all later steps `j > r` (`F r (xHat j)`).
If every step `r` terminates with a positive optimality gap
(`∀ y ∈ D_y (xHat r), zHat r < f (xHat r) + g y`), then `xHat` is injective and
`k ≤ Fintype.card D_x`. -/
theorem lbbdFiniteTermination {X Y : Type*}
    {D_x : Set X} [Fintype D_x] {D_y : X → Set Y} {f : X → ℝ} {g : Y → ℝ} {k : ℕ}
    (xHat : Fin k → X) (zHat : Fin k → ℝ)
    (hx : ∀ r : Fin k, xHat r ∈ D_x)
    (hstep : ∀ i : Fin k,
      (∃ (yHat : Y) (B : X → ℝ),
        yHat ∈ D_y (xHat i) ∧
        IsLBBDValidBoundingFunction D_x D_y f g (xHat i) (g yHat) B ∧
        ∀ j : Fin k, i < j → B (xHat j) ≤ zHat j) ∨
      (∃ F : X → Prop, ¬ F (xHat i) ∧ ∀ j : Fin k, i < j → F (xHat j)))
    (hgap : ∀ r : Fin k, ∀ y ∈ D_y (xHat r), zHat r < f (xHat r) + g y) :
    k ≤ Fintype.card D_x := by
  have hneq_of_lt : ∀ i j : Fin k, i < j → xHat i ≠ xHat j := by
    intro i j hij heq
    rcases hstep i with ⟨yHat, B, hyi, hvalid, hcut⟩ | ⟨F, hnF, hcutF⟩
    · have hyj : yHat ∈ D_y (xHat j) := heq ▸ hyi
      have hlt : zHat j < f (xHat j) + g yHat := hgap j yHat hyj
      have hle : f (xHat j) + g yHat ≤ zHat j := by
        calc
          f (xHat j) + g yHat = f (xHat i) + g yHat := by rw [heq]
          _ = B (xHat i) := hvalid.1.symm
          _ = B (xHat j) := by rw [heq]
          _ ≤ zHat j := hcut j hij
      linarith
    · exact hnF (heq ▸ hcutF j hij)
  refine card_fin_le_of_injective_into_set hx fun i j heq ↦ ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hneq_of_lt i j hij heq
  · exact hneq_of_lt j i hji heq.symm

end FiniteTermination

/-! ### 6. Concrete Separation and Convergence Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- **Concrete 2-iteration LBBD convergence witness on `Fin 2`.** On `X = Fin 2`, `Y = Fin 2` with
master costs `f = (1, 2)` and subproblem costs `g = (1, 4)` (`D_y 0 = {1}`, `D_y 1 = Set.univ`),
two linearized LBBD optimality cuts certify global optimality of `(1, 0)` with optimal objective
value `3` (strictly separating the myopic master minimum `x = 0` of value `5`). -/
theorem exists_lbbd_convergence_witness_fin2 :
    ∃ (f g : Fin 2 → ℝ) (D_y : Fin 2 → Set (Fin 2)) (B₀ B₁ : Fin 2 → ℝ),
      IsLBBDValidBoundingFunction Set.univ D_y f g 0 (g 1) B₀ ∧
      IsLBBDValidBoundingFunction Set.univ D_y f g 1 (g 0) B₁ ∧
      lbbdMasterLowerBound Set.univ D_y f g 3 ∧
      (0 : Fin 2) ∈ D_y 1 ∧
      (∀ x ∈ (Set.univ : Set (Fin 2)), ∀ y ∈ D_y x, f 1 + g 0 ≤ f x + g y) ∧
      f 1 + g 0 = 3 := by
  let f : Fin 2 → ℝ := ![1, 2]
  let g : Fin 2 → ℝ := ![1, 4]
  let D_y : Fin 2 → Set (Fin 2) := fun x ↦ if x = 0 then {1} else Set.univ
  let U : Finset (Fin 1) := {0}
  let h₀ : Fin 2 → Fin 1 → ℕ := fun x _ ↦ if x = 0 then 1 else 0
  let h₁ : Fin 2 → Fin 1 → ℕ := fun x _ ↦ if x = 1 then 1 else 0
  let B₀ : Fin 2 → ℝ := fun x ↦ lbbdLinearizedCutValue U (f 0 + g 1) (h₀ x)
  let B₁ : Fin 2 → ℝ := fun x ↦ lbbdLinearizedCutValue U (f 1 + g 0) (h₁ x)
  have hB₀ : IsLBBDValidBoundingFunction Set.univ D_y f g 0 (g 1) B₀ := by
    refine isLBBDValidBoundingFunction_lbbdLinearizedCutValue
      (fun x _ i _ ↦ by fin_cases x <;> simp [h₀])
      (fun i _ ↦ by simp [h₀])
      (by norm_num [f, g])
      (fun x _ y _ ↦ by fin_cases x <;> fin_cases y <;> norm_num [f, g])
      (fun x _ y hy hall ↦ ?_)
    fin_cases x
    · simp only [D_y] at hy
      subst hy
      exact le_rfl
    · have h0 := hall 0 (Finset.mem_singleton_self 0)
      simp [h₀] at h0
  have hB₁ : IsLBBDValidBoundingFunction Set.univ D_y f g 1 (g 0) B₁ := by
    refine isLBBDValidBoundingFunction_lbbdLinearizedCutValue
      (fun x _ i _ ↦ by fin_cases x <;> simp [h₁])
      (fun i _ ↦ by simp [h₁])
      (by norm_num [f, g])
      (fun x _ y _ ↦ by fin_cases x <;> fin_cases y <;> norm_num [f, g])
      (fun x _ y _ hall ↦ ?_)
    fin_cases x
    · have h0 := hall 0 (Finset.mem_singleton_self 0)
      simp [h₁] at h0
    · fin_cases y <;> norm_num [f, g]
  have hLB : lbbdMasterLowerBound Set.univ D_y f g 3 := by
    let Bseq : Fin 2 → Fin 2 → ℝ := ![B₀, B₁]
    let xSeq : Fin 2 → Fin 2 := ![0, 1]
    let epsSeq : Fin 2 → ℝ := ![g 1, g 0]
    refine lbbdMasterLowerBound_of_cuts
      (k := 2) (m := 0) (B_base := f) (xHat := xSeq) (eps := epsSeq) (B := Bseq)
      (F := Fin.elim0)
      (fun x _ y _ ↦ by fin_cases x <;> fin_cases y <;> norm_num [f, g])
      (fun r ↦ ?_)
      (fun j ↦ Fin.elim0 j)
      (fun x _ z _ hcuts _ ↦ ?_)
    · fin_cases r
      · simpa [Bseq, xSeq, epsSeq] using hB₀
      · simpa [Bseq, xSeq, epsSeq] using hB₁
    fin_cases x
    · have hc₀ : B₀ 0 ≤ z := by simpa [Bseq] using hcuts 0
      have hb₀_val : B₀ 0 = 5 := by
        rw [show B₀ 0 = f 0 + g 1 from hB₀.1]
        norm_num [f, g]
      linarith
    · have hc₁ : B₁ 1 ≤ z := by simpa [Bseq] using hcuts 1
      have hb₁_val : B₁ 1 = 3 := by
        rw [show B₁ 1 = f 1 + g 0 from hB₁.1]
        norm_num [f, g]
      linarith
  have hy10 : (0 : Fin 2) ∈ D_y 1 := by simp [D_y]
  obtain ⟨hopt, heq3⟩ := lbbdOptimality_of_zeroGap (Set.mem_univ (1 : Fin 2)) hy10 hLB
    (by norm_num [f, g])
  exact ⟨f, g, D_y, B₀, B₁, hB₀, hB₁, hLB, hy10, hopt, heq3⟩

/-- **Concrete no-good binary cut separation witness on `Fin 3`.** Over binary vectors
`x : Fin 3 → ℕ` (`x i ∈ {0, 1}`) with subproblem feasibility excluding `x 0 = 1 ∧ x 2 = 1`, the
no-good cut on `U = {0, 2}` is a valid LBBD feasibility cut that admits feasible `(1, 1, 0)` while
simultaneously cutting off both infeasible points `(1, 0, 1)` and `(1, 1, 1)`. -/
theorem exists_noGoodBinaryCut_witness_fin3 :
    ∃ (D_x : Set (Fin 3 → ℕ)) (D_y : (Fin 3 → ℕ) → Set Unit) (U : Finset (Fin 3)),
      U.Nonempty ∧
      IsLBBDFeasibilityCut D_x D_y (fun x ↦ noGoodBinaryCut U x) ∧
      (![1, 1, 0] : Fin 3 → ℕ) ∈ D_x ∧
      noGoodBinaryCut U ![1, 1, 0] ∧
      (![1, 0, 1] : Fin 3 → ℕ) ∈ D_x ∧
      ¬ noGoodBinaryCut U ![1, 0, 1] ∧
      (![1, 1, 1] : Fin 3 → ℕ) ∈ D_x ∧
      ¬ noGoodBinaryCut U ![1, 1, 1] := by
  let D_x : Set (Fin 3 → ℕ) := {x | ∀ i : Fin 3, x i = 0 ∨ x i = 1}
  let D_y : (Fin 3 → ℕ) → Set Unit := fun x ↦ if x 0 = 1 ∧ x 2 = 1 then ∅ else Set.univ
  let U : Finset (Fin 3) := {0, 2}
  have hU : U.Nonempty := ⟨0, by simp [U]⟩
  have hcut : IsLBBDFeasibilityCut D_x D_y (fun x ↦ noGoodBinaryCut U x) := by
    refine isLBBDFeasibilityCut_noGoodBinaryCut hU (fun x hx i _ ↦ hx i) (fun x _ hall ↦ ?_)
    have h0 : x 0 = 1 := hall 0 (by simp [U])
    have h2 : x 2 = 1 := hall 2 (by simp [U])
    simp [D_y, h0, h2]
  refine ⟨D_x, D_y, U, hU, hcut, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · simp [noGoodBinaryCut_iff, U]
  · intro i; fin_cases i <;> simp
  · simp [noGoodBinaryCut_iff, U]
  · intro i; fin_cases i <;> simp
  · simp [noGoodBinaryCut_iff, U]

end Witnesses

end Optimization

end
