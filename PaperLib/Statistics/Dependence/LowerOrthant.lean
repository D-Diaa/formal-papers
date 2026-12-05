module

public import PaperLib.Statistics.Dependence.Quadrant.Basic
public import PaperLib.Statistics.InferentialModel.Efficiency

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Independence.Basic

/-!
# Multidimensional Lower and Upper Orthant Dependence

This module develops multidimensional positive and negative lower and upper orthant dependence
(`PLOD`, `NLOD`, `PUOD`, `NUOD`) for measures on `ι → ℝ` and random vectors `X : Ω → ι → ℝ`
indexed by an arbitrary finite type `ι`:

1. **Definitions & Equivalences**: `IsPosLowerOrthantDep`, `IsNegLowerOrthantDep`,
   `IsPosUpperOrthantDepMeasure`, `IsNegUpperOrthantDepMeasure`, and `*Fun` forms, with `_def`,
   `_iff`, `cdf`, `congr_ae`, and `_iff_map` bridges.
2. **Bivariate Quadrant Bridges**: `finTwoMeasurableEquiv` and equivalences with bivariate
   `IsPosQuadrantDep`, `IsNegQuadrantDep`, `IsPosQuadrantDepFun`, and `IsNegQuadrantDepFun`.
3. **Association, Product Measures & Independence**: Esary–Proschan–Walkup induction
   (`IsAssociated` implies `PUOD` and `PLOD`), `Measure.pi` / `iIndepFun` factorization, and
   mutual independence as `PLOD ∧ NLOD`.
4. **Stochastic Dominance & Witnesses**: orthant bounds under `StochasticallyLe`, plus 3D diagonal
   (`PLOD`, `PUOD`, not `NLOD`) and 2D antithetic (`NLOD`, not `PLOD`) witnesses.

## Main declarations

* `ProbabilityTheory.IsPosLowerOrthantDep`, `ProbabilityTheory.IsNegLowerOrthantDep`,
  `ProbabilityTheory.IsPosUpperOrthantDepMeasure`, `ProbabilityTheory.IsNegUpperOrthantDepMeasure`,
  `ProbabilityTheory.IsPosLowerOrthantDepFun`, `ProbabilityTheory.IsNegLowerOrthantDepFun`,
  `ProbabilityTheory.IsPosUpperOrthantDepFun`, `ProbabilityTheory.IsNegUpperOrthantDepFun`.
* `ProbabilityTheory.finTwoMeasurableEquiv`, `ProbabilityTheory.isPosLowerOrthantDep_finTwo_iff`,
  `ProbabilityTheory.isNegLowerOrthantDep_finTwo_iff`,
  `ProbabilityTheory.isPosUpperOrthantDepMeasure_finTwo_iff`,
  `ProbabilityTheory.isNegUpperOrthantDepMeasure_finTwo_iff`,
  `ProbabilityTheory.isPosLowerOrthantDepFun_finTwo_iff`,
  `ProbabilityTheory.isNegLowerOrthantDepFun_finTwo_iff`.
* `ProbabilityTheory.IsAssociated.isPosUpperOrthantDepMeasure`,
  `ProbabilityTheory.IsAssociated.isPosLowerOrthantDep`,
  `ProbabilityTheory.IsAssociated.isPosUpperOrthantDepFun`,
  `ProbabilityTheory.IsAssociated.isPosLowerOrthantDepFun`.
* `ProbabilityTheory.isPosLowerOrthantDep_pi`, `ProbabilityTheory.isNegLowerOrthantDep_pi`,
  `ProbabilityTheory.IsPosLowerOrthantDepFun.of_iIndepFun`,
  `ProbabilityTheory.IsNegLowerOrthantDepFun.of_iIndepFun`,
  `ProbabilityTheory.isPosLowerOrthantDep_and_isNegLowerOrthantDep_iff_pi`,
  `ProbabilityTheory.isPosLowerOrthantDepFun_and_isNegLowerOrthantDepFun_iff_iIndepFun`.
* `ProbabilityTheory.IsPosLowerOrthantDep.prod_cdf_le_of_stochasticallyLe`,
  `ProbabilityTheory.exists_isPosLowerOrthantDep_finThree`,
  `ProbabilityTheory.exists_not_isPosLowerOrthantDep_finTwo`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Definitions, CDF Equivalences, and Pushforward Bridges -/

/-- A measure `π` on `ι → ℝ` is **positively lower orthant dependent** (`PLOD`) if
`∏ i, π.real {x | x i ≤ z i} ≤ π.real {x | ∀ i, x i ≤ z i}` for every `z : ι → ℝ`. -/
def IsPosLowerOrthantDep {ι : Type*} [Fintype ι] (π : Measure (ι → ℝ)) : Prop :=
  ∀ z : ι → ℝ, (∏ i : ι, π.real {x | x i ≤ z i}) ≤ π.real {x | ∀ i, x i ≤ z i}

/-- Definitional unfolding of `ProbabilityTheory.IsPosLowerOrthantDep`. -/
theorem isPosLowerOrthantDep_def {ι : Type*} [Fintype ι] (π : Measure (ι → ℝ)) :
    IsPosLowerOrthantDep π =
      (∀ z : ι → ℝ, (∏ i : ι, π.real {x | x i ≤ z i}) ≤ π.real {x | ∀ i, x i ≤ z i}) := by rfl

@[simp, grind =] theorem isPosLowerOrthantDep_iff {ι : Type*} [Fintype ι] {π : Measure (ι → ℝ)} :
    IsPosLowerOrthantDep π ↔
      ∀ z : ι → ℝ, (∏ i : ι, π.real {x | x i ≤ z i}) ≤ π.real {x | ∀ i, x i ≤ z i} := Iff.rfl

/-- A measure `π` on `ι → ℝ` is **negatively lower orthant dependent** (`NLOD`) if
`π.real {x | ∀ i, x i ≤ z i} ≤ ∏ i, π.real {x | x i ≤ z i}` for every `z : ι → ℝ`. -/
def IsNegLowerOrthantDep {ι : Type*} [Fintype ι] (π : Measure (ι → ℝ)) : Prop :=
  ∀ z : ι → ℝ, π.real {x | ∀ i, x i ≤ z i} ≤ ∏ i : ι, π.real {x | x i ≤ z i}

/-- Definitional unfolding of `ProbabilityTheory.IsNegLowerOrthantDep`. -/
theorem isNegLowerOrthantDep_def {ι : Type*} [Fintype ι] (π : Measure (ι → ℝ)) :
    IsNegLowerOrthantDep π =
      (∀ z : ι → ℝ, π.real {x | ∀ i, x i ≤ z i} ≤ ∏ i : ι, π.real {x | x i ≤ z i}) := by rfl

@[simp, grind =] theorem isNegLowerOrthantDep_iff {ι : Type*} [Fintype ι] {π : Measure (ι → ℝ)} :
    IsNegLowerOrthantDep π ↔
      ∀ z : ι → ℝ, π.real {x | ∀ i, x i ≤ z i} ≤ ∏ i : ι, π.real {x | x i ≤ z i} := Iff.rfl

/-- A measure `π` on `ι → ℝ` is **positively upper orthant dependent** (`PUOD`) if
`∏ i, π.real {x | z i < x i} ≤ π.real {x | ∀ i, z i < x i}` for every `z : ι → ℝ`. -/
def IsPosUpperOrthantDepMeasure {ι : Type*} [Fintype ι] (π : Measure (ι → ℝ)) : Prop :=
  ∀ z : ι → ℝ, (∏ i : ι, π.real {x | z i < x i}) ≤ π.real {x | ∀ i, z i < x i}

/-- Definitional unfolding of `ProbabilityTheory.IsPosUpperOrthantDepMeasure`. -/
theorem isPosUpperOrthantDepMeasure_def {ι : Type*} [Fintype ι] (π : Measure (ι → ℝ)) :
    IsPosUpperOrthantDepMeasure π =
      (∀ z : ι → ℝ, (∏ i : ι, π.real {x | z i < x i}) ≤ π.real {x | ∀ i, z i < x i}) := by rfl

@[simp, grind =] theorem isPosUpperOrthantDepMeasure_iff {ι : Type*} [Fintype ι]
    {π : Measure (ι → ℝ)} : IsPosUpperOrthantDepMeasure π ↔
      ∀ z : ι → ℝ, (∏ i : ι, π.real {x | z i < x i}) ≤ π.real {x | ∀ i, z i < x i} := Iff.rfl

/-- A measure `π` on `ι → ℝ` is **negatively upper orthant dependent** (`NUOD`) if
`π.real {x | ∀ i, z i < x i} ≤ ∏ i, π.real {x | z i < x i}` for every `z : ι → ℝ`. -/
def IsNegUpperOrthantDepMeasure {ι : Type*} [Fintype ι] (π : Measure (ι → ℝ)) : Prop :=
  ∀ z : ι → ℝ, π.real {x | ∀ i, z i < x i} ≤ ∏ i : ι, π.real {x | z i < x i}

/-- Definitional unfolding of `ProbabilityTheory.IsNegUpperOrthantDepMeasure`. -/
theorem isNegUpperOrthantDepMeasure_def {ι : Type*} [Fintype ι] (π : Measure (ι → ℝ)) :
    IsNegUpperOrthantDepMeasure π =
      (∀ z : ι → ℝ, π.real {x | ∀ i, z i < x i} ≤ ∏ i : ι, π.real {x | z i < x i}) := by rfl

@[simp, grind =] theorem isNegUpperOrthantDepMeasure_iff {ι : Type*} [Fintype ι]
    {π : Measure (ι → ℝ)} : IsNegUpperOrthantDepMeasure π ↔
      ∀ z : ι → ℝ, π.real {x | ∀ i, z i < x i} ≤ ∏ i : ι, π.real {x | z i < x i} := Iff.rfl

/-- A random vector `X : Ω → ι → ℝ` on `(Ω, μ)` is **positively lower orthant dependent** if
`∏ i, μ.real {ω | X ω i ≤ z i} ≤ μ.real {ω | ∀ i, X ω i ≤ z i}` for every `z : ι → ℝ`. -/
def IsPosLowerOrthantDepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) : Prop :=
  ∀ z : ι → ℝ, (∏ i : ι, μ.real {ω | X ω i ≤ z i}) ≤ μ.real {ω | ∀ i, X ω i ≤ z i}

/-- Definitional unfolding of `ProbabilityTheory.IsPosLowerOrthantDepFun`. -/
theorem isPosLowerOrthantDepFun_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) : IsPosLowerOrthantDepFun X μ =
      (∀ z : ι → ℝ, (∏ i : ι, μ.real {ω | X ω i ≤ z i}) ≤ μ.real {ω | ∀ i, X ω i ≤ z i}) := by rfl

@[simp, grind =] theorem isPosLowerOrthantDepFun_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} : IsPosLowerOrthantDepFun X μ ↔
      ∀ z : ι → ℝ, (∏ i : ι, μ.real {ω | X ω i ≤ z i}) ≤ μ.real {ω | ∀ i, X ω i ≤ z i} := Iff.rfl

/-- A random vector `X : Ω → ι → ℝ` on `(Ω, μ)` is **negatively lower orthant dependent** if
`μ.real {ω | ∀ i, X ω i ≤ z i} ≤ ∏ i, μ.real {ω | X ω i ≤ z i}` for every `z : ι → ℝ`. -/
def IsNegLowerOrthantDepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) : Prop :=
  ∀ z : ι → ℝ, μ.real {ω | ∀ i, X ω i ≤ z i} ≤ ∏ i : ι, μ.real {ω | X ω i ≤ z i}

/-- Definitional unfolding of `ProbabilityTheory.IsNegLowerOrthantDepFun`. -/
theorem isNegLowerOrthantDepFun_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) : IsNegLowerOrthantDepFun X μ =
      (∀ z : ι → ℝ, μ.real {ω | ∀ i, X ω i ≤ z i} ≤ ∏ i : ι, μ.real {ω | X ω i ≤ z i}) := by rfl

@[simp, grind =] theorem isNegLowerOrthantDepFun_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} : IsNegLowerOrthantDepFun X μ ↔
      ∀ z : ι → ℝ, μ.real {ω | ∀ i, X ω i ≤ z i} ≤ ∏ i : ι, μ.real {ω | X ω i ≤ z i} := Iff.rfl

/-- A random vector `X : Ω → ι → ℝ` on `(Ω, μ)` is **positively upper orthant dependent** if
`∏ i, μ.real {ω | z i < X ω i} ≤ μ.real {ω | ∀ i, z i < X ω i}` for every `z : ι → ℝ`. -/
def IsPosUpperOrthantDepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) : Prop :=
  ∀ z : ι → ℝ, (∏ i : ι, μ.real {ω | z i < X ω i}) ≤ μ.real {ω | ∀ i, z i < X ω i}

/-- Definitional unfolding of `ProbabilityTheory.IsPosUpperOrthantDepFun`. -/
theorem isPosUpperOrthantDepFun_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) : IsPosUpperOrthantDepFun X μ =
      (∀ z : ι → ℝ, (∏ i : ι, μ.real {ω | z i < X ω i}) ≤ μ.real {ω | ∀ i, z i < X ω i}) := by rfl

@[simp, grind =] theorem isPosUpperOrthantDepFun_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} : IsPosUpperOrthantDepFun X μ ↔
      ∀ z : ι → ℝ, (∏ i : ι, μ.real {ω | z i < X ω i}) ≤ μ.real {ω | ∀ i, z i < X ω i} := Iff.rfl

/-- A random vector `X : Ω → ι → ℝ` on `(Ω, μ)` is **negatively upper orthant dependent** if
`μ.real {ω | ∀ i, z i < X ω i} ≤ ∏ i, μ.real {ω | z i < X ω i}` for every `z : ι → ℝ`. -/
def IsNegUpperOrthantDepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) : Prop :=
  ∀ z : ι → ℝ, μ.real {ω | ∀ i, z i < X ω i} ≤ ∏ i : ι, μ.real {ω | z i < X ω i}

/-- Definitional unfolding of `ProbabilityTheory.IsNegUpperOrthantDepFun`. -/
theorem isNegUpperOrthantDepFun_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) : IsNegUpperOrthantDepFun X μ =
      (∀ z : ι → ℝ, μ.real {ω | ∀ i, z i < X ω i} ≤ ∏ i : ι, μ.real {ω | z i < X ω i}) := by rfl

@[simp, grind =] theorem isNegUpperOrthantDepFun_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} : IsNegUpperOrthantDepFun X μ ↔
      ∀ z : ι → ℝ, μ.real {ω | ∀ i, z i < X ω i} ≤ ∏ i : ι, μ.real {ω | z i < X ω i} := Iff.rfl

private lemma measurableSet_coord_Iic {ι : Type*} (i : ι) (r : ℝ) :
    MeasurableSet {x : ι → ℝ | x i ≤ r} := (measurable_pi_apply i) measurableSet_Iic

private lemma measurableSet_coord_Ioi {ι : Type*} (i : ι) (r : ℝ) :
    MeasurableSet {x : ι → ℝ | r < x i} := (measurable_pi_apply i) measurableSet_Ioi

private lemma measurableSet_forall_Iic {ι : Type*} [Countable ι] (z : ι → ℝ) :
    MeasurableSet {x : ι → ℝ | ∀ i, x i ≤ z i} := by
  have h : {x : ι → ℝ | ∀ i, x i ≤ z i} = Set.univ.pi fun i ↦ Set.Iic (z i) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies]
  rw [h]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic

private lemma measurableSet_forall_Ioi {ι : Type*} [Countable ι] (z : ι → ℝ) :
    MeasurableSet {x : ι → ℝ | ∀ i, z i < x i} := by
  have h : {x : ι → ℝ | ∀ i, z i < x i} = Set.univ.pi fun i ↦ Set.Ioi (z i) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, true_implies]
  rw [h]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

private lemma measureReal_coord_congr_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X X' : Ω → ι → ℝ} {μ : Measure Ω} (hX : X =ᵐ[μ] X') (P : ι → ℝ → Prop) :
    (∏ i : ι, μ.real {ω | P i (X ω i)}) = ∏ i : ι, μ.real {ω | P i (X' ω i)} :=
  Finset.prod_congr rfl fun _ _ ↦ measureReal_congr (hX.mono fun _ hω ↦ by simp [hω])

private lemma measureReal_forall_congr_ae {Ω ι : Type*} [MeasurableSpace Ω]
    {X X' : Ω → ι → ℝ} {μ : Measure Ω} (hX : X =ᵐ[μ] X') (P : ι → ℝ → Prop) :
    μ.real {ω | ∀ i, P i (X ω i)} = μ.real {ω | ∀ i, P i (X' ω i)} :=
  measureReal_congr (hX.mono fun _ hω ↦ by simp [hω])

/-- Positive lower orthant dependence is invariant under almost-everywhere equality. -/
theorem IsPosLowerOrthantDepFun.congr_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X X' : Ω → ι → ℝ} {μ : Measure Ω} (h : IsPosLowerOrthantDepFun X μ) (hX : X =ᵐ[μ] X') :
    IsPosLowerOrthantDepFun X' μ := fun z ↦ by
  rw [← measureReal_coord_congr_ae hX fun i r ↦ r ≤ z i,
    ← measureReal_forall_congr_ae hX fun i r ↦ r ≤ z i]
  exact h z

/-- Equivalence of `IsPosLowerOrthantDepFun` under almost-everywhere equality. -/
theorem isPosLowerOrthantDepFun_congr_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X X' : Ω → ι → ℝ} {μ : Measure Ω} (hX : X =ᵐ[μ] X') :
    IsPosLowerOrthantDepFun X μ ↔ IsPosLowerOrthantDepFun X' μ :=
  ⟨fun h ↦ h.congr_ae hX, fun h ↦ h.congr_ae hX.symm⟩

/-- Negative lower orthant dependence is invariant under almost-everywhere equality. -/
theorem IsNegLowerOrthantDepFun.congr_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X X' : Ω → ι → ℝ} {μ : Measure Ω} (h : IsNegLowerOrthantDepFun X μ) (hX : X =ᵐ[μ] X') :
    IsNegLowerOrthantDepFun X' μ := fun z ↦ by
  rw [← measureReal_coord_congr_ae hX fun i r ↦ r ≤ z i,
    ← measureReal_forall_congr_ae hX fun i r ↦ r ≤ z i]
  exact h z

/-- Equivalence of `IsNegLowerOrthantDepFun` under almost-everywhere equality. -/
theorem isNegLowerOrthantDepFun_congr_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X X' : Ω → ι → ℝ} {μ : Measure Ω} (hX : X =ᵐ[μ] X') :
    IsNegLowerOrthantDepFun X μ ↔ IsNegLowerOrthantDepFun X' μ :=
  ⟨fun h ↦ h.congr_ae hX, fun h ↦ h.congr_ae hX.symm⟩

/-- Positive upper orthant dependence is invariant under almost-everywhere equality. -/
theorem IsPosUpperOrthantDepFun.congr_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X X' : Ω → ι → ℝ} {μ : Measure Ω} (h : IsPosUpperOrthantDepFun X μ) (hX : X =ᵐ[μ] X') :
    IsPosUpperOrthantDepFun X' μ := fun z ↦ by
  rw [← measureReal_coord_congr_ae hX fun i r ↦ z i < r,
    ← measureReal_forall_congr_ae hX fun i r ↦ z i < r]
  exact h z

/-- Equivalence of `IsPosUpperOrthantDepFun` under almost-everywhere equality. -/
theorem isPosUpperOrthantDepFun_congr_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X X' : Ω → ι → ℝ} {μ : Measure Ω} (hX : X =ᵐ[μ] X') :
    IsPosUpperOrthantDepFun X μ ↔ IsPosUpperOrthantDepFun X' μ :=
  ⟨fun h ↦ h.congr_ae hX, fun h ↦ h.congr_ae hX.symm⟩

/-- Negative upper orthant dependence is invariant under almost-everywhere equality. -/
theorem IsNegUpperOrthantDepFun.congr_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X X' : Ω → ι → ℝ} {μ : Measure Ω} (h : IsNegUpperOrthantDepFun X μ) (hX : X =ᵐ[μ] X') :
    IsNegUpperOrthantDepFun X' μ := fun z ↦ by
  rw [← measureReal_coord_congr_ae hX fun i r ↦ z i < r,
    ← measureReal_forall_congr_ae hX fun i r ↦ z i < r]
  exact h z

/-- Equivalence of `IsNegUpperOrthantDepFun` under almost-everywhere equality. -/
theorem isNegUpperOrthantDepFun_congr_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X X' : Ω → ι → ℝ} {μ : Measure Ω} (hX : X =ᵐ[μ] X') :
    IsNegUpperOrthantDepFun X μ ↔ IsNegUpperOrthantDepFun X' μ :=
  ⟨fun h ↦ h.congr_ae hX, fun h ↦ h.congr_ae hX.symm⟩

private lemma map_measureReal_coord_Iic {Ω ι : Type*} [MeasurableSpace Ω]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) (i : ι) (r : ℝ) :
    (μ.map X).real {x | x i ≤ r} = μ.real {ω | X ω i ≤ r} := by
  rw [map_measureReal_apply_of_aemeasurable hX (measurableSet_coord_Iic i r)]; rfl

private lemma map_measureReal_forall_Iic {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) (z : ι → ℝ) :
    (μ.map X).real {x | ∀ i, x i ≤ z i} = μ.real {ω | ∀ i, X ω i ≤ z i} := by
  rw [map_measureReal_apply_of_aemeasurable hX (measurableSet_forall_Iic z)]; rfl

private lemma map_measureReal_coord_Ioi {Ω ι : Type*} [MeasurableSpace Ω]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) (i : ι) (r : ℝ) :
    (μ.map X).real {x | r < x i} = μ.real {ω | r < X ω i} := by
  rw [map_measureReal_apply_of_aemeasurable hX (measurableSet_coord_Ioi i r)]; rfl

private lemma map_measureReal_forall_Ioi {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) (z : ι → ℝ) :
    (μ.map X).real {x | ∀ i, z i < x i} = μ.real {ω | ∀ i, z i < X ω i} := by
  rw [map_measureReal_apply_of_aemeasurable hX (measurableSet_forall_Ioi z)]; rfl

/-- An `AEMeasurable` random vector `X` is `PLOD` iff its law `μ.map X` is `PLOD`. -/
theorem isPosLowerOrthantDepFun_iff_map {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    IsPosLowerOrthantDepFun X μ ↔ IsPosLowerOrthantDep (μ.map X) := by
  rw [isPosLowerOrthantDepFun_iff, isPosLowerOrthantDep_iff]; refine forall_congr' fun _ ↦ ?_
  simp_rw [map_measureReal_coord_Iic hX, map_measureReal_forall_Iic hX]

/-- An `AEMeasurable` random vector `X` is `NLOD` iff its law `μ.map X` is `NLOD`. -/
theorem isNegLowerOrthantDepFun_iff_map {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    IsNegLowerOrthantDepFun X μ ↔ IsNegLowerOrthantDep (μ.map X) := by
  rw [isNegLowerOrthantDepFun_iff, isNegLowerOrthantDep_iff]; refine forall_congr' fun _ ↦ ?_
  simp_rw [map_measureReal_coord_Iic hX, map_measureReal_forall_Iic hX]

/-- An `AEMeasurable` random vector `X` is `PUOD` iff its law `μ.map X` is `PUOD`. -/
theorem isPosUpperOrthantDepFun_iff_map {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    IsPosUpperOrthantDepFun X μ ↔ IsPosUpperOrthantDepMeasure (μ.map X) := by
  rw [isPosUpperOrthantDepFun_iff, isPosUpperOrthantDepMeasure_iff]
  refine forall_congr' fun _ ↦ ?_
  simp_rw [map_measureReal_coord_Ioi hX, map_measureReal_forall_Ioi hX]

/-- An `AEMeasurable` random vector `X` is `NUOD` iff its law `μ.map X` is `NUOD`. -/
theorem isNegUpperOrthantDepFun_iff_map {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    IsNegUpperOrthantDepFun X μ ↔ IsNegUpperOrthantDepMeasure (μ.map X) := by
  rw [isNegUpperOrthantDepFun_iff, isNegUpperOrthantDepMeasure_iff]
  refine forall_congr' fun _ ↦ ?_
  simp_rw [map_measureReal_coord_Ioi hX, map_measureReal_forall_Ioi hX]

private lemma measureReal_coord_Iic_eq_cdf {ι : Type*} {π : Measure (ι → ℝ)}
    [IsProbabilityMeasure π] (i : ι) (r : ℝ) :
    π.real {x | x i ≤ r} = cdf (π.map fun x ↦ x i) r :=
  (π.cdf_map (fun x ↦ x i) (measurable_pi_apply i).aemeasurable r).symm

private lemma measureReal_coord_Ioi_eq_one_sub_cdf {ι : Type*} {π : Measure (ι → ℝ)}
    [IsProbabilityMeasure π] (i : ι) (r : ℝ) :
    π.real {x | r < x i} = 1 - cdf (π.map fun x ↦ x i) r := by
  rw [← (π.map fun x ↦ x i).measureReal_Ioi_eq_one_sub_cdf r,
    map_measureReal_apply (measurable_pi_apply i) measurableSet_Ioi]; rfl

/-- Marginal `cdf` characterization of `ProbabilityTheory.IsPosLowerOrthantDep`. -/
theorem isPosLowerOrthantDep_iff_cdf {ι : Type*} [Fintype ι] {π : Measure (ι → ℝ)}
    [IsProbabilityMeasure π] : IsPosLowerOrthantDep π ↔
      ∀ z : ι → ℝ, (∏ i : ι, cdf (π.map fun x ↦ x i) (z i)) ≤ π.real {x | ∀ i, x i ≤ z i} := by
  rw [isPosLowerOrthantDep_iff]; refine forall_congr' fun _ ↦ ?_
  simp_rw [measureReal_coord_Iic_eq_cdf]

/-- Marginal `cdf` characterization of `ProbabilityTheory.IsNegLowerOrthantDep`. -/
theorem isNegLowerOrthantDep_iff_cdf {ι : Type*} [Fintype ι] {π : Measure (ι → ℝ)}
    [IsProbabilityMeasure π] : IsNegLowerOrthantDep π ↔
      ∀ z : ι → ℝ, π.real {x | ∀ i, x i ≤ z i} ≤ ∏ i : ι, cdf (π.map fun x ↦ x i) (z i) := by
  rw [isNegLowerOrthantDep_iff]; refine forall_congr' fun _ ↦ ?_
  simp_rw [measureReal_coord_Iic_eq_cdf]

/-- Marginal survival-`cdf` characterization of `ProbabilityTheory.IsPosUpperOrthantDepMeasure`. -/
theorem isPosUpperOrthantDepMeasure_iff_cdf {ι : Type*} [Fintype ι] {π : Measure (ι → ℝ)}
    [IsProbabilityMeasure π] : IsPosUpperOrthantDepMeasure π ↔ ∀ z : ι → ℝ,
      (∏ i : ι, (1 - cdf (π.map fun x ↦ x i) (z i))) ≤ π.real {x | ∀ i, z i < x i} := by
  rw [isPosUpperOrthantDepMeasure_iff]; refine forall_congr' fun _ ↦ ?_
  simp_rw [measureReal_coord_Ioi_eq_one_sub_cdf]

/-- Marginal survival-`cdf` characterization of `ProbabilityTheory.IsNegUpperOrthantDepMeasure`. -/
theorem isNegUpperOrthantDepMeasure_iff_cdf {ι : Type*} [Fintype ι] {π : Measure (ι → ℝ)}
    [IsProbabilityMeasure π] : IsNegUpperOrthantDepMeasure π ↔ ∀ z : ι → ℝ,
      π.real {x | ∀ i, z i < x i} ≤ ∏ i : ι, (1 - cdf (π.map fun x ↦ x i) (z i)) := by
  rw [isNegUpperOrthantDepMeasure_iff]; refine forall_congr' fun _ ↦ ?_
  simp_rw [measureReal_coord_Ioi_eq_one_sub_cdf]

/-! ### 2. Bridges to Bivariate Quadrant Dependence -/

/-- Canonical measurable equivalence between `Fin 2 → ℝ` and `ℝ × ℝ`, sending `x ↦ (x 0, x 1)`. -/
def finTwoMeasurableEquiv : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow

/-- Definitional unfolding of `ProbabilityTheory.finTwoMeasurableEquiv`. -/
theorem finTwoMeasurableEquiv_def :
    finTwoMeasurableEquiv = MeasurableEquiv.finTwoArrow := by rfl

@[simp, grind =] theorem finTwoMeasurableEquiv_apply (x : Fin 2 → ℝ) :
    finTwoMeasurableEquiv x = (x 0, x 1) := by rfl

@[simp, grind =] theorem finTwoMeasurableEquiv_symm_apply (p : ℝ × ℝ) :
    finTwoMeasurableEquiv.symm p = ![p.1, p.2] := by ext i; fin_cases i <;> rfl

/-- In dimension two, `IsPosLowerOrthantDepFun X μ` coincides with `IsPosQuadrantDepFun`. -/
theorem isPosLowerOrthantDepFun_finTwo_iff {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → Fin 2 → ℝ} {μ : Measure Ω} :
    IsPosLowerOrthantDepFun X μ ↔ IsPosQuadrantDepFun (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) μ := by
  rw [isPosLowerOrthantDepFun_iff, isPosQuadrantDepFun_iff]; refine ⟨fun h x y ↦ ?_, fun h z ↦ ?_⟩
  · simpa only [Fin.prod_univ_two, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h ![x, y]
  · simpa only [Fin.prod_univ_two, Fin.forall_fin_two] using h (z 0) (z 1)

/-- In dimension two, `IsNegLowerOrthantDepFun X μ` coincides with `IsNegQuadrantDepFun`. -/
theorem isNegLowerOrthantDepFun_finTwo_iff {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → Fin 2 → ℝ} {μ : Measure Ω} :
    IsNegLowerOrthantDepFun X μ ↔ IsNegQuadrantDepFun (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) μ := by
  rw [isNegLowerOrthantDepFun_iff, isNegQuadrantDepFun_iff]; refine ⟨fun h x y ↦ ?_, fun h z ↦ ?_⟩
  · simpa only [Fin.prod_univ_two, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h ![x, y]
  · simpa only [Fin.prod_univ_two, Fin.forall_fin_two] using h (z 0) (z 1)

/-- A probability measure `π` on `Fin 2 → ℝ` is `PLOD` iff its `ℝ × ℝ` pushforward is `PQD`. -/
theorem isPosLowerOrthantDep_finTwo_iff {π : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure π] :
    IsPosLowerOrthantDep π ↔ IsPosQuadrantDep (π.map fun x ↦ (x 0, x 1)) := by
  have hid : IsPosLowerOrthantDep π ↔ IsPosLowerOrthantDepFun id π := Iff.rfl
  rw [hid, isPosLowerOrthantDepFun_finTwo_iff]
  exact isPosQuadrantDepFun_iff_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_apply 1).aemeasurable

/-- A probability measure `π` on `Fin 2 → ℝ` is `NLOD` iff its `ℝ × ℝ` pushforward is `NQD`. -/
theorem isNegLowerOrthantDep_finTwo_iff {π : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure π] :
    IsNegLowerOrthantDep π ↔ IsNegQuadrantDep (π.map fun x ↦ (x 0, x 1)) := by
  have hid : IsNegLowerOrthantDep π ↔ IsNegLowerOrthantDepFun id π := Iff.rfl
  rw [hid, isNegLowerOrthantDepFun_finTwo_iff]
  exact isNegQuadrantDepFun_iff_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_apply 1).aemeasurable

private lemma upperOrthant_finTwo_iff_jointSurvival {π : Measure (Fin 2 → ℝ)} (z : Fin 2 → ℝ) :
    ((∏ i : Fin 2, (1 - cdf (π.map fun x ↦ x i) (z i))) =
      (1 - cdf (π.map fun x ↦ (x 0, x 1)).fst (z 0)) *
        (1 - cdf (π.map fun x ↦ (x 0, x 1)).snd (z 1))) ∧
      π.real {x | ∀ i, z i < x i} = jointSurvival (π.map fun x ↦ (x 0, x 1)) (z 0) (z 1) := by
  have hm : Measurable (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hfst : (π.map fun x ↦ (x 0, x 1)).fst = π.map fun x ↦ x 0 := by
    rw [Measure.fst, Measure.map_map measurable_fst hm]; rfl
  have hsnd : (π.map fun x ↦ (x 0, x 1)).snd = π.map fun x ↦ x 1 := by
    rw [Measure.snd, Measure.map_map measurable_snd hm]; rfl
  refine ⟨by rw [Fin.prod_univ_two, hfst, hsnd], ?_⟩
  rw [jointSurvival_def, map_measureReal_apply hm (measurableSet_Ioi.prod measurableSet_Ioi)]
  exact measureReal_congr (.of_forall fun _ ↦ Fin.forall_fin_two)

/-- A probability measure `π` on `Fin 2 → ℝ` is `PUOD` iff its `ℝ × ℝ` pushforward is `PQD`. -/
theorem isPosUpperOrthantDepMeasure_finTwo_iff {π : Measure (Fin 2 → ℝ)}
    [IsProbabilityMeasure π] :
    IsPosUpperOrthantDepMeasure π ↔ IsPosQuadrantDep (π.map fun x ↦ (x 0, x 1)) := by
  rw [isPosUpperOrthantDepMeasure_iff_cdf, isPosQuadrantDep_iff_jointSurvival]
  refine ⟨fun h x y ↦ ?_, fun h z ↦ ?_⟩
  · obtain ⟨hp, hj⟩ := upperOrthant_finTwo_iff_jointSurvival (π := π) ![x, y]
    have hxy := h ![x, y]
    rw [hp, hj, Matrix.cons_val_zero, Matrix.cons_val_one] at hxy; exact hxy
  · obtain ⟨hp, hj⟩ := upperOrthant_finTwo_iff_jointSurvival (π := π) z
    rw [hp, hj]; exact h (z 0) (z 1)

/-- A probability measure `π` on `Fin 2 → ℝ` is `NUOD` iff its `ℝ × ℝ` pushforward is `NQD`. -/
theorem isNegUpperOrthantDepMeasure_finTwo_iff {π : Measure (Fin 2 → ℝ)}
    [IsProbabilityMeasure π] :
    IsNegUpperOrthantDepMeasure π ↔ IsNegQuadrantDep (π.map fun x ↦ (x 0, x 1)) := by
  rw [isNegUpperOrthantDepMeasure_iff_cdf, isNegQuadrantDep_iff_jointSurvival]
  refine ⟨fun h x y ↦ ?_, fun h z ↦ ?_⟩
  · obtain ⟨hp, hj⟩ := upperOrthant_finTwo_iff_jointSurvival (π := π) ![x, y]
    have hxy := h ![x, y]
    rw [hp, hj, Matrix.cons_val_zero, Matrix.cons_val_one] at hxy; exact hxy
  · obtain ⟨hp, hj⟩ := upperOrthant_finTwo_iff_jointSurvival (π := π) z
    rw [hp, hj]; exact h (z 0) (z 1)

/-- In dimension two, `PUOD` and `PLOD` coincide for every probability measure on `Fin 2 → ℝ`. -/
theorem isPosUpperOrthantDepMeasure_finTwo_iff_lower {π : Measure (Fin 2 → ℝ)}
    [IsProbabilityMeasure π] : IsPosUpperOrthantDepMeasure π ↔ IsPosLowerOrthantDep π :=
  isPosUpperOrthantDepMeasure_finTwo_iff.trans isPosLowerOrthantDep_finTwo_iff.symm

/-- In dimension two, `NUOD` and `NLOD` coincide for every probability measure on `Fin 2 → ℝ`. -/
theorem isNegUpperOrthantDepMeasure_finTwo_iff_lower {π : Measure (Fin 2 → ℝ)}
    [IsProbabilityMeasure π] : IsNegUpperOrthantDepMeasure π ↔ IsNegLowerOrthantDep π :=
  isNegUpperOrthantDepMeasure_finTwo_iff.trans isNegLowerOrthantDep_finTwo_iff.symm

/-! ### 3. Positive Association, Product Measures, and Mutual Independence -/

private lemma memLp_indicator_one {α : Type*} [MeasurableSpace α] {π : Measure α}
    [IsFiniteMeasure π] {S : Set α} (hS : MeasurableSet S) :
    MemLp (S.indicator (1 : α → ℝ)) 2 π :=
  MemLp.of_bound (measurable_const.indicator hS).aestronglyMeasurable 1
    (.of_forall fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])

private lemma monotone_indicator_upperBox {ι : Type*} (z : ι → ℝ) (s : Set ι) :
    Monotone ((s.pi fun i ↦ Set.Ioi (z i)).indicator (1 : (ι → ℝ) → ℝ)) := by
  intro x y hxy; by_cases hx : x ∈ s.pi fun i ↦ Set.Ioi (z i)
  · have hy : y ∈ s.pi fun i ↦ Set.Ioi (z i) := fun i hi ↦ lt_of_lt_of_le (hx i hi) (hxy i)
    simp [hx, hy]
  · by_cases hy : y ∈ s.pi fun i ↦ Set.Ioi (z i) <;> simp [hx, hy]

private lemma antitone_indicator_lowerBox {ι : Type*} (z : ι → ℝ) (s : Set ι) :
    Antitone ((s.pi fun i ↦ Set.Iic (z i)).indicator (1 : (ι → ℝ) → ℝ)) := by
  intro x y hxy; by_cases hy : y ∈ s.pi fun i ↦ Set.Iic (z i)
  · have hx : x ∈ s.pi fun i ↦ Set.Iic (z i) := fun i hi ↦ (hxy i).trans (hy i hi)
    simp [hx, hy]
  · by_cases hx : x ∈ s.pi fun i ↦ Set.Iic (z i) <;> simp [hx, hy]

private lemma cov_indicator_nonneg_implies_mul_le {α : Type*} [MeasurableSpace α]
    {π : Measure α} [IsProbabilityMeasure π] {T S : Set α} (hT : MeasurableSet T)
    (hS : MeasurableSet S)
    (hcov : 0 ≤ cov[T.indicator (1 : α → ℝ), S.indicator (1 : α → ℝ); π]) :
    π.real T * π.real S ≤ π.real (T ∩ S) := by
  have hmul : (T.indicator (1 : α → ℝ)) * (S.indicator (1 : α → ℝ)) =
      (T ∩ S).indicator (1 : α → ℝ) := by
    ext x; by_cases hxT : x ∈ T <;> by_cases hxS : x ∈ S <;> simp [hxT, hxS]
  rw [covariance_eq_sub (memLp_indicator_one hT) (memLp_indicator_one hS), hmul,
    integral_indicator_one (hT.inter hS), integral_indicator_one hT, integral_indicator_one hS]
    at hcov
  linarith

private lemma finset_prod_measureReal_le_pi {ι : Type*} [Fintype ι] {π : Measure (ι → ℝ)}
    [IsProbabilityMeasure π] (A : ι → Set ℝ) (hstep : ∀ i (s : Finset ι), i ∉ s →
      π.real {x : ι → ℝ | x i ∈ A i} * π.real ((s : Set ι).pi A) ≤
        π.real ({x : ι → ℝ | x i ∈ A i} ∩ (s : Set ι).pi A)) :
    (∏ i : ι, π.real {x : ι → ℝ | x i ∈ A i}) ≤ π.real {x : ι → ℝ | ∀ i, x i ∈ A i} := by
  classical
  have hind : ∀ s : Finset ι,
      (∏ i ∈ s, π.real {x : ι → ℝ | x i ∈ A i}) ≤ π.real ((s : Set ι).pi A) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [probReal_univ]
    | @insert i s hi ih =>
      have hinter : {x : ι → ℝ | x i ∈ A i} ∩ (s : Set ι).pi A =
          ((insert i s : Finset ι) : Set ι).pi A := by ext x; simp
      rw [Finset.prod_insert hi, ← hinter]
      exact (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans (hstep i s hi)
  have hset : ((Finset.univ : Finset ι) : Set ι).pi A = {x : ι → ℝ | ∀ i, x i ∈ A i} := by
    ext x; simp only [Finset.coe_univ, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  rw [← hset]; exact hind Finset.univ

/-- **Positive association implies `PUOD` (measure form)**: if `id : (ι → ℝ) → (ι → ℝ)` is
positively associated under a probability measure `π`, then `π` is `PUOD`. -/
theorem IsAssociated.isPosUpperOrthantDepMeasure {ι : Type*} [Fintype ι] {π : Measure (ι → ℝ)}
    [IsProbabilityMeasure π] (h : IsAssociated (id : (ι → ℝ) → (ι → ℝ)) π) :
    IsPosUpperOrthantDepMeasure π := fun z ↦ by
  refine finset_prod_measureReal_le_pi (fun i ↦ Set.Ioi (z i)) fun i s _ ↦ ?_
  let T : Set (ι → ℝ) := {x | z i < x i}
  have hTi : T = ({i} : Set ι).pi fun j ↦ Set.Ioi (z j) := by ext x; simp [T]
  have hT : MeasurableSet T := measurableSet_coord_Ioi i (z i)
  have hS : MeasurableSet ((s : Set ι).pi fun j ↦ Set.Ioi (z j)) :=
    MeasurableSet.pi s.countable_toSet fun _ _ ↦ measurableSet_Ioi
  exact cov_indicator_nonneg_implies_mul_le hT hS
    (h.covariance_comp_nonneg (hTi ▸ monotone_indicator_upperBox z {i})
      (monotone_indicator_upperBox z s) (measurable_const.indicator hT)
      (measurable_const.indicator hS) (memLp_indicator_one hT) (memLp_indicator_one hS))

/-- **Positive association implies `PLOD` (measure form)**: if `id : (ι → ℝ) → (ι → ℝ)` is
positively associated under a probability measure `π`, then `π` is `PLOD`. -/
theorem IsAssociated.isPosLowerOrthantDep {ι : Type*} [Fintype ι] {π : Measure (ι → ℝ)}
    [IsProbabilityMeasure π] (h : IsAssociated (id : (ι → ℝ) → (ι → ℝ)) π) :
    IsPosLowerOrthantDep π := fun z ↦ by
  refine finset_prod_measureReal_le_pi (fun i ↦ Set.Iic (z i)) fun i s _ ↦ ?_
  let T : Set (ι → ℝ) := {x | x i ≤ z i}
  let S : Set (ι → ℝ) := (s : Set ι).pi fun j ↦ Set.Iic (z j)
  have hTi : T = ({i} : Set ι).pi fun j ↦ Set.Iic (z j) := by ext x; simp [T]
  have hT : MeasurableSet T := measurableSet_coord_Iic i (z i)
  have hS : MeasurableSet S := MeasurableSet.pi s.countable_toSet fun _ _ ↦ measurableSet_Iic
  have hcov_neg :
      0 ≤ cov[-(T.indicator (1 : (ι → ℝ) → ℝ)), -(S.indicator (1 : (ι → ℝ) → ℝ)); π] :=
    h.covariance_comp_nonneg (hTi ▸ (antitone_indicator_lowerBox z {i}).neg)
      (antitone_indicator_lowerBox z s).neg (measurable_const.indicator hT).neg
      (measurable_const.indicator hS).neg (memLp_indicator_one hT).neg
      (memLp_indicator_one hS).neg
  rw [covariance_neg_left, covariance_neg_right, neg_neg] at hcov_neg
  exact cov_indicator_nonneg_implies_mul_le hT hS hcov_neg

/-- **Positive association implies `PUOD` (random-vector form)**: every positively associated
random vector `Z : Ω → ι → ℝ` with `AEMeasurable` coordinates is `PUOD`. -/
theorem IsAssociated.isPosUpperOrthantDepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {Z : Ω → ι → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hZ : IsAssociated Z μ)
    (hZm : ∀ i, AEMeasurable (fun ω ↦ Z ω i) μ) : IsPosUpperOrthantDepFun Z μ :=
  (isPosUpperOrthantDepFun_iff_map (AEMeasurable.of_eval hZm)).mpr
    ((isAssociated_map_iff (AEMeasurable.of_eval hZm)).mp hZ).isPosUpperOrthantDepMeasure

/-- **Positive association implies `PLOD` (random-vector form)**: every positively associated
random vector `Z : Ω → ι → ℝ` with `AEMeasurable` coordinates is `PLOD`. -/
theorem IsAssociated.isPosLowerOrthantDepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {Z : Ω → ι → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hZ : IsAssociated Z μ)
    (hZm : ∀ i, AEMeasurable (fun ω ↦ Z ω i) μ) : IsPosLowerOrthantDepFun Z μ :=
  (isPosLowerOrthantDepFun_iff_map (AEMeasurable.of_eval hZm)).mpr
    ((isAssociated_map_iff (AEMeasurable.of_eval hZm)).mp hZ).isPosLowerOrthantDep

private lemma measureReal_pi_coord {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {s : Set ℝ} (hs : MeasurableSet s) :
    (Measure.pi μ).real {x | x i ∈ s} = (μ i).real s := by
  have hpre : {x : ι → ℝ | x i ∈ s} = (fun x : ι → ℝ ↦ x i) ⁻¹' s := rfl
  rw [hpre, ← map_measureReal_apply (measurable_pi_apply i) hs,
    (measurePreserving_eval μ i).map_eq]

private lemma measureReal_pi_forall {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (A : ι → Set ℝ) :
    (Measure.pi μ).real {x | ∀ i, x i ∈ A i} = ∏ i : ι, (μ i).real (A i) := by
  have hset : {x : ι → ℝ | ∀ i, x i ∈ A i} = Set.univ.pi A := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]; rfl

/-- Any finite product `Measure.pi μ` of probability measures on `ℝ` is `PLOD`. -/
theorem isPosLowerOrthantDep_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : IsPosLowerOrthantDep (Measure.pi μ) := fun z ↦ by
  have hc : ∀ i, (Measure.pi μ).real {x | x i ≤ z i} = (μ i).real (Set.Iic (z i)) :=
    fun i ↦ measureReal_pi_coord μ i measurableSet_Iic
  simp_rw [hc]; exact (measureReal_pi_forall μ fun i ↦ Set.Iic (z i)).ge

/-- Any finite product `Measure.pi μ` of probability measures on `ℝ` is `NLOD`. -/
theorem isNegLowerOrthantDep_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : IsNegLowerOrthantDep (Measure.pi μ) := fun z ↦ by
  have hc : ∀ i, (Measure.pi μ).real {x | x i ≤ z i} = (μ i).real (Set.Iic (z i)) :=
    fun i ↦ measureReal_pi_coord μ i measurableSet_Iic
  simp_rw [hc]; exact (measureReal_pi_forall μ fun i ↦ Set.Iic (z i)).le

/-- Any finite product `Measure.pi μ` of probability measures on `ℝ` is `PUOD`. -/
theorem isPosUpperOrthantDepMeasure_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : IsPosUpperOrthantDepMeasure (Measure.pi μ) := fun z ↦ by
  have hc : ∀ i, (Measure.pi μ).real {x | z i < x i} = (μ i).real (Set.Ioi (z i)) :=
    fun i ↦ measureReal_pi_coord μ i measurableSet_Ioi
  simp_rw [hc]; exact (measureReal_pi_forall μ fun i ↦ Set.Ioi (z i)).ge

/-- Any finite product `Measure.pi μ` of probability measures on `ℝ` is `NUOD`. -/
theorem isNegUpperOrthantDepMeasure_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : IsNegUpperOrthantDepMeasure (Measure.pi μ) := fun z ↦ by
  have hc : ∀ i, (Measure.pi μ).real {x | z i < x i} = (μ i).real (Set.Ioi (z i)) :=
    fun i ↦ measureReal_pi_coord μ i measurableSet_Ioi
  simp_rw [hc]; exact (measureReal_pi_forall μ fun i ↦ Set.Ioi (z i)).le

private lemma iIndepFun_measureReal_forall {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : iIndepFun (fun i ω ↦ X ω i) μ)
    (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    μ.real {ω | ∀ i, X ω i ∈ A i} = ∏ i : ι, μ.real {ω | X ω i ∈ A i} := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hInter : ({ω | ∀ i, X ω i ∈ A i} : Set Ω) =
      ⋂ i ∈ (Finset.univ : Finset ι), (fun ω ↦ X ω i) ⁻¹' A i := by ext ω; simp
  have hm := hX.measure_inter_preimage_eq_mul Finset.univ (sets := A) fun i _ ↦ hA i
  rw [← hInter] at hm; rw [measureReal_def, hm, ENNReal.toReal_prod]; rfl

/-- Mutually independent coordinates form a `PLOD` random vector. -/
theorem IsPosLowerOrthantDepFun.of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : iIndepFun (fun i ω ↦ X ω i) μ) :
    IsPosLowerOrthantDepFun X μ := fun z ↦
  (iIndepFun_measureReal_forall hX (fun i ↦ Set.Iic (z i)) fun _ ↦ measurableSet_Iic).ge

/-- Mutually independent coordinates form an `NLOD` random vector. -/
theorem IsNegLowerOrthantDepFun.of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : iIndepFun (fun i ω ↦ X ω i) μ) :
    IsNegLowerOrthantDepFun X μ := fun z ↦
  (iIndepFun_measureReal_forall hX (fun i ↦ Set.Iic (z i)) fun _ ↦ measurableSet_Iic).le

/-- Mutually independent coordinates form a `PUOD` random vector. -/
theorem IsPosUpperOrthantDepFun.of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : iIndepFun (fun i ω ↦ X ω i) μ) :
    IsPosUpperOrthantDepFun X μ := fun z ↦
  (iIndepFun_measureReal_forall hX (fun i ↦ Set.Ioi (z i)) fun _ ↦ measurableSet_Ioi).ge

/-- Mutually independent coordinates form an `NUOD` random vector. -/
theorem IsNegUpperOrthantDepFun.of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : Measure Ω} (hX : iIndepFun (fun i ω ↦ X ω i) μ) :
    IsNegUpperOrthantDepFun X μ := fun z ↦
  (iIndepFun_measureReal_forall hX (fun i ↦ Set.Ioi (z i)) fun _ ↦ measurableSet_Ioi).le

private lemma eq_of_lowerOrthant_eq {ι : Type*} [Finite ι] {π₁ π₂ : Measure (ι → ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h : ∀ z : ι → ℝ, π₁ {x | ∀ i, x i ≤ z i} = π₂ {x | ∀ i, x i ≤ z i}) : π₁ = π₂ := by
  classical
  let C : Set (Set (ι → ℝ)) := Set.range fun z : ι → ℝ ↦ Set.univ.pi fun i ↦ Set.Iic (z i)
  have hpi : IsPiSystem C := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ _; refine ⟨fun i ↦ min (z₁ i) (z₂ i), ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies, le_min_iff]
    exact forall_and
  have hR : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (Set.range Set.Iic) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic (α := ℝ))
  have hgen : (inferInstance : MeasurableSpace (ι → ℝ)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup_le fun i ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · change MeasurableSpace.comap (fun b : ι → ℝ ↦ b i) (inferInstance : MeasurableSpace ℝ) ≤ _
      rw [hR, MeasurableSpace.comap_generateFrom]; refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      have hunion : (fun x : ι → ℝ ↦ x i) ⁻¹' Set.Iic a =
          ⋃ n : ℕ, Set.univ.pi fun j ↦ Set.Iic (if j = i then a else (n : ℝ)) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_pi, Set.mem_univ,
          true_implies]
        refine ⟨fun hxa ↦ ?_, fun ⟨n, hn⟩ ↦ by simpa using hn i⟩
        obtain ⟨M, hM⟩ := (Set.finite_range x).bddAbove; obtain ⟨N, hN⟩ := exists_nat_ge M
        refine ⟨N, fun j ↦ ?_⟩; split_ifs with hj
        · exact hj ▸ hxa
        · exact (hM ⟨j, rfl⟩).trans hN
      rw [hunion]; exact MeasurableSet.iUnion fun n ↦
        MeasurableSpace.measurableSet_generateFrom ⟨fun j ↦ if j = i then a else (n : ℝ), rfl⟩
    · rintro _ ⟨z, rfl⟩; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  refine ext_of_generate_finite C hgen hpi (fun s hs ↦ ?_) (by simp)
  rcases hs with ⟨z, rfl⟩; dsimp only
  have hset : (Set.univ.pi fun i ↦ Set.Iic (z i)) = {x : ι → ℝ | ∀ i, x i ≤ z i} := by
    ext x; simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies, Set.mem_ofPred_eq]
  rw [hset]; exact h z

/-- **Independence intersection (measure form)**: a probability measure `π` on `ι → ℝ` is both
`PLOD` and `NLOD` iff `π` equals the product of its one-dimensional marginal distributions. -/
theorem isPosLowerOrthantDep_and_isNegLowerOrthantDep_iff_pi {ι : Type*} [Fintype ι]
    {π : Measure (ι → ℝ)} [IsProbabilityMeasure π] :
    IsPosLowerOrthantDep π ∧ IsNegLowerOrthantDep π ↔
      π = Measure.pi fun i ↦ π.map fun x ↦ x i := by
  refine ⟨fun ⟨hpos, hneg⟩ ↦ eq_of_lowerOrthant_eq fun z ↦ ?_, fun hπ ↦ ?_⟩
  · have heq : π.real {x | ∀ i, x i ≤ z i} = ∏ i : ι, π.real {x | x i ≤ z i} :=
      le_antisymm (hneg z) (hpos z)
    have hpi_real : (Measure.pi fun i ↦ π.map fun x : ι → ℝ ↦ x i).real {x | ∀ i, x i ≤ z i} =
        ∏ i : ι, π.real {x | x i ≤ z i} :=
      (measureReal_pi_forall _ fun i ↦ Set.Iic (z i)).trans <| Finset.prod_congr rfl fun i _ ↦ by
        rw [map_measureReal_apply (measurable_pi_apply i) measurableSet_Iic]; rfl
    have heq' := heq.trans hpi_real.symm
    rw [← ofReal_measureReal (μ := π), ← ofReal_measureReal
      (μ := Measure.pi fun i ↦ π.map fun x : ι → ℝ ↦ x i), heq']
  · rw [hπ]; exact ⟨isPosLowerOrthantDep_pi _, isNegLowerOrthantDep_pi _⟩

/-- **Independence intersection (random-vector form)**: an `AEMeasurable` random vector
`X : Ω → ι → ℝ` is both `PLOD` and `NLOD` iff its coordinates are mutually independent. -/
theorem isPosLowerOrthantDepFun_and_isNegLowerOrthantDepFun_iff_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : Ω → ι → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : ∀ i, AEMeasurable (fun ω ↦ X ω i) μ) :
    IsPosLowerOrthantDepFun X μ ∧ IsNegLowerOrthantDepFun X μ ↔
      iIndepFun (fun i ω ↦ X ω i) μ := by
  refine ⟨fun ⟨hpos, hneg⟩ ↦ ?_, fun h ↦
    ⟨IsPosLowerOrthantDepFun.of_iIndepFun h, IsNegLowerOrthantDepFun.of_iIndepFun h⟩⟩
  have hX_ae : AEMeasurable X μ := AEMeasurable.of_eval hX
  have hpi := isPosLowerOrthantDep_and_isNegLowerOrthantDep_iff_pi.mp
    ⟨(isPosLowerOrthantDepFun_iff_map hX_ae).mp hpos,
      (isNegLowerOrthantDepFun_iff_map hX_ae).mp hneg⟩
  have hmap_eq : (fun i ↦ (μ.map X).map fun x : ι → ℝ ↦ x i) = fun i ↦ μ.map fun ω ↦ X ω i := by
    ext1 i; exact AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX_ae
  rw [hmap_eq] at hpi; exact (iIndepFun_iff_map_fun_eq_pi_map hX).mpr hpi

/-! ### 4. First-Order Stochastic Dominance Bounds -/

/-- Under `PLOD` and coordinatewise dominance `StochasticallyLe (π.map (· i)) (ν i)`,
`∏ i, cdf (ν i) (z i) ≤ π.real {x | ∀ i, x i ≤ z i}`. -/
theorem IsPosLowerOrthantDep.prod_cdf_le_of_forall_stochasticallyLe {ι : Type*} [Fintype ι]
    {π : Measure (ι → ℝ)} [IsProbabilityMeasure π] (hπ : IsPosLowerOrthantDep π)
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hdom : ∀ i, StochasticallyLe (π.map fun x ↦ x i) (ν i)) (z : ι → ℝ) :
    (∏ i : ι, cdf (ν i) (z i)) ≤ π.real {x | ∀ i, x i ≤ z i} :=
  (Finset.prod_le_prod₀ (fun i _ ↦ cdf_nonneg (ν i) (z i))
    (fun i _ ↦ (stochasticallyLe_iff_cdf_le.mp (hdom i)) (z i))).trans
    (isPosLowerOrthantDep_iff_cdf.mp hπ z)

/-- Under `PLOD` and uniform dominance `∀ i, StochasticallyLe (π.map (· i)) ν`,
`∏ i, cdf ν (z i) ≤ π.real {x | ∀ i, x i ≤ z i}`. -/
theorem IsPosLowerOrthantDep.prod_cdf_le_of_stochasticallyLe {ι : Type*} [Fintype ι]
    {π : Measure (ι → ℝ)} [IsProbabilityMeasure π] (hπ : IsPosLowerOrthantDep π)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hdom : ∀ i, StochasticallyLe (π.map fun x ↦ x i) ν) (z : ι → ℝ) :
    (∏ i : ι, cdf ν (z i)) ≤ π.real {x | ∀ i, x i ≤ z i} :=
  hπ.prod_cdf_le_of_forall_stochasticallyLe (fun _ ↦ ν) hdom z

/-- Random-vector form of
`ProbabilityTheory.IsPosLowerOrthantDep.prod_cdf_le_of_stochasticallyLe`. -/
theorem IsPosLowerOrthantDepFun.prod_cdf_le_of_stochasticallyLe {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {X : Ω → ι → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsPosLowerOrthantDepFun X μ) (hXm : ∀ i, AEMeasurable (fun ω ↦ X ω i) μ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hdom : ∀ i, StochasticallyLe (μ.map fun ω ↦ X ω i) ν) (z : ι → ℝ) :
    (∏ i : ι, cdf ν (z i)) ≤ μ.real {ω | ∀ i, X ω i ≤ z i} := by
  have hX_ae : AEMeasurable X μ := AEMeasurable.of_eval hXm
  have hdom' : ∀ i, StochasticallyLe ((μ.map X).map fun x : ι → ℝ ↦ x i) ν := fun i ↦ by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX_ae]
    exact hdom i
  rw [← map_measureReal_forall_Iic hX_ae z]
  exact ((isPosLowerOrthantDepFun_iff_map hX_ae).mp hX).prod_cdf_le_of_stochasticallyLe ν hdom' z

/-- Under `PUOD` and `∀ i, StochasticallyLe ν (π.map (· i))`,
`∏ i, (1 - cdf ν (z i)) ≤ π.real {x | ∀ i, z i < x i}`. -/
theorem IsPosUpperOrthantDepMeasure.prod_one_sub_cdf_le_of_stochasticallyLe
    {ι : Type*} [Fintype ι] {π : Measure (ι → ℝ)} [IsProbabilityMeasure π]
    (hπ : IsPosUpperOrthantDepMeasure π) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hdom : ∀ i, StochasticallyLe ν (π.map fun x ↦ x i)) (z : ι → ℝ) :
    (∏ i : ι, (1 - cdf ν (z i))) ≤ π.real {x | ∀ i, z i < x i} :=
  (Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (cdf_le_one ν (z i)))
    (fun i _ ↦ sub_le_sub_left ((stochasticallyLe_iff_cdf_le.mp (hdom i)) (z i)) 1)).trans
    (isPosUpperOrthantDepMeasure_iff_cdf.mp hπ z)

/-- Under `NLOD` and `∀ i, StochasticallyLe ν (π.map (· i))`,
`π.real {x | ∀ i, x i ≤ z i} ≤ ∏ i, cdf ν (z i)`. -/
theorem IsNegLowerOrthantDep.le_prod_cdf_of_stochasticallyLe {ι : Type*} [Fintype ι]
    {π : Measure (ι → ℝ)} [IsProbabilityMeasure π] (hπ : IsNegLowerOrthantDep π)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hdom : ∀ i, StochasticallyLe ν (π.map fun x ↦ x i)) (z : ι → ℝ) :
    π.real {x | ∀ i, x i ≤ z i} ≤ ∏ i : ι, cdf ν (z i) :=
  (isNegLowerOrthantDep_iff_cdf.mp hπ z).trans
    (Finset.prod_le_prod₀ (fun _ _ ↦ cdf_nonneg _ _)
      fun i _ ↦ (stochasticallyLe_iff_cdf_le.mp (hdom i)) (z i))

/-! ### 5. Nontrivial Witnesses -/

private def diagBoolFinThree (b : Bool) : Fin 3 → ℝ := fun _ ↦ if b then 1 else 0

private def antitheticBoolFinTwo (b : Bool) : Fin 2 → ℝ := if b then ![1, 0] else ![0, 1]

private lemma monotone_diagBoolFinThree : Monotone diagBoolFinThree := by
  intro b₁ b₂ hb i; cases b₁ <;> cases b₂ <;> simp only [diagBoolFinThree, Bool.false_eq_true,
    ↓reduceIte, le_refl, zero_le_one]
  exact absurd hb (by decide)

private lemma fairBoolMeasure_real_eq (S : Set Bool) : fairBoolMeasure.real S =
    (S.indicator (1 : Bool → ℝ) false + S.indicator (1 : Bool → ℝ) true) / 2 := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_fairBoolMeasure]

private lemma isPosLowerOrthantDep_diagBoolFinThree :
    IsPosLowerOrthantDep (fairBoolMeasure.map diagBoolFinThree) :=
  ((isAssociated_map_iff Measurable.of_discrete.aemeasurable).mp
    ((isAssociated_of_linearOrder id).comp_monotone monotone_diagBoolFinThree
      Measurable.of_discrete)).isPosLowerOrthantDep

private lemma isPosUpperOrthantDepMeasure_diagBoolFinThree :
    IsPosUpperOrthantDepMeasure (fairBoolMeasure.map diagBoolFinThree) :=
  ((isAssociated_map_iff Measurable.of_discrete.aemeasurable).mp
    ((isAssociated_of_linearOrder id).comp_monotone monotone_diagBoolFinThree
      Measurable.of_discrete)).isPosUpperOrthantDepMeasure

private lemma not_isNegLowerOrthantDep_diagBoolFinThree :
    ¬ IsNegLowerOrthantDep (fairBoolMeasure.map diagBoolFinThree) := fun hneg ↦ by
  let z : Fin 3 → ℝ := fun _ ↦ 0
  have hz := hneg z
  have hjoint : (fairBoolMeasure.map diagBoolFinThree).real {x | ∀ i, x i ≤ z i} = 1 / 2 := by
    rw [map_measureReal_apply Measurable.of_discrete (measurableSet_forall_Iic z)]
    have hpre : diagBoolFinThree ⁻¹' {x | ∀ i, x i ≤ z i} = {false} := by
      ext b; cases b <;> simp [diagBoolFinThree, z]
    rw [hpre, fairBoolMeasure_real_eq]; norm_num
  have hmarg : ∀ i : Fin 3,
      (fairBoolMeasure.map diagBoolFinThree).real {x | x i ≤ z i} = 1 / 2 := fun i ↦ by
    rw [map_measureReal_apply Measurable.of_discrete (measurableSet_coord_Iic i (z i))]
    have hpre : diagBoolFinThree ⁻¹' {x | x i ≤ z i} = {false} := by
      ext b; cases b <;> simp [diagBoolFinThree, z]
    rw [hpre, fairBoolMeasure_real_eq]; norm_num
  rw [hjoint, Finset.prod_congr rfl fun i _ ↦ hmarg i] at hz; norm_num at hz

/-- Nontrivial 3-dimensional witness: there exists a probability measure on `Fin 3 → ℝ` that is
positively lower orthant dependent. -/
theorem exists_isPosLowerOrthantDep_finThree :
    ∃ π : Measure (Fin 3 → ℝ), IsProbabilityMeasure π ∧ IsPosLowerOrthantDep π :=
  ⟨fairBoolMeasure.map diagBoolFinThree, inferInstance, isPosLowerOrthantDep_diagBoolFinThree⟩

/-- Separation witness in dimension 3: there exists a probability measure on `Fin 3 → ℝ` that is
both `PLOD` and `PUOD` yet fails `NLOD`. -/
theorem exists_isPosLowerOrthantDep_not_isNegLowerOrthantDep_finThree :
    ∃ π : Measure (Fin 3 → ℝ), IsProbabilityMeasure π ∧
      IsPosLowerOrthantDep π ∧ IsPosUpperOrthantDepMeasure π ∧ ¬ IsNegLowerOrthantDep π :=
  ⟨fairBoolMeasure.map diagBoolFinThree, inferInstance, isPosLowerOrthantDep_diagBoolFinThree,
    isPosUpperOrthantDepMeasure_diagBoolFinThree, not_isNegLowerOrthantDep_diagBoolFinThree⟩

private lemma not_isPosLowerOrthantDep_antitheticBoolFinTwo :
    ¬ IsPosLowerOrthantDep (fairBoolMeasure.map antitheticBoolFinTwo) := fun hpos ↦ by
  let z : Fin 2 → ℝ := fun _ ↦ 0
  have hz := hpos z
  have hjoint : (fairBoolMeasure.map antitheticBoolFinTwo).real {x | ∀ i, x i ≤ z i} = 0 := by
    rw [map_measureReal_apply Measurable.of_discrete (measurableSet_forall_Iic z)]
    have hpre : antitheticBoolFinTwo ⁻¹' {x | ∀ i, x i ≤ z i} = ∅ :=
      Set.eq_empty_of_forall_notMem fun b hb ↦ by
        cases b
        · have h := hb 1; simp [antitheticBoolFinTwo, z] at h; linarith
        · have h := hb 0; simp [antitheticBoolFinTwo, z] at h; linarith
    rw [hpre, measureReal_empty]
  have hmarg0 : (fairBoolMeasure.map antitheticBoolFinTwo).real {x | x 0 ≤ z 0} = 1 / 2 := by
    rw [map_measureReal_apply Measurable.of_discrete (measurableSet_coord_Iic 0 (z 0))]
    have hp : antitheticBoolFinTwo ⁻¹' {x | x 0 ≤ z 0} = {false} := by
      ext b; cases b <;> simp [antitheticBoolFinTwo, z]
    rw [hp, fairBoolMeasure_real_eq]; norm_num
  have hmarg1 : (fairBoolMeasure.map antitheticBoolFinTwo).real {x | x 1 ≤ z 1} = 1 / 2 := by
    rw [map_measureReal_apply Measurable.of_discrete (measurableSet_coord_Iic 1 (z 1))]
    have hp : antitheticBoolFinTwo ⁻¹' {x | x 1 ≤ z 1} = {true} := by
      ext b; cases b <;> simp [antitheticBoolFinTwo, z]
    rw [hp, fairBoolMeasure_real_eq]; norm_num
  rw [Fin.prod_univ_two, hmarg0, hmarg1, hjoint] at hz; norm_num at hz

private lemma isNegLowerOrthantDep_antitheticBoolFinTwo :
    IsNegLowerOrthantDep (fairBoolMeasure.map antitheticBoolFinTwo) := fun z ↦ by
  rw [Fin.prod_univ_two,
    map_measureReal_apply Measurable.of_discrete (measurableSet_forall_Iic z),
    map_measureReal_apply Measurable.of_discrete (measurableSet_coord_Iic 0 (z 0)),
    map_measureReal_apply Measurable.of_discrete (measurableSet_coord_Iic 1 (z 1))]
  let S : Set Bool := antitheticBoolFinTwo ⁻¹' {x | ∀ i, x i ≤ z i}
  let S₀ : Set Bool := antitheticBoolFinTwo ⁻¹' {x | x 0 ≤ z 0}
  let S₁ : Set Bool := antitheticBoolFinTwo ⁻¹' {x | x 1 ≤ z 1}
  change fairBoolMeasure.real S ≤ fairBoolMeasure.real S₀ * fairBoolMeasure.real S₁
  by_cases h01 : 1 ≤ z 0
  · have hS0 : S₀ = Set.univ := by ext b; cases b <;> simp [S₀, antitheticBoolFinTwo] <;> linarith
    rw [hS0, probReal_univ, one_mul]; exact measureReal_mono fun b hb ↦ hb 1
  · by_cases h11 : 1 ≤ z 1
    · have hS1 : S₁ = Set.univ := by
        ext b; cases b <;> simp [S₁, antitheticBoolFinTwo] <;> linarith
      rw [hS1, probReal_univ, mul_one]; exact measureReal_mono fun b hb ↦ hb 0
    · have hS : S = ∅ := Set.eq_empty_of_forall_notMem fun b hb ↦ by
        cases b
        · have h := hb 1; simp [antitheticBoolFinTwo] at h; linarith
        · have h := hb 0; simp [antitheticBoolFinTwo] at h; linarith
      rw [hS, measureReal_empty]; exact mul_nonneg measureReal_nonneg measureReal_nonneg

/-- Negative witness in dimension 2: the antithetic two-point law supported on `(0, 1)` and
`(1, 0)` fails positive lower orthant dependence. -/
theorem exists_not_isPosLowerOrthantDep_finTwo :
    ∃ π : Measure (Fin 2 → ℝ), IsProbabilityMeasure π ∧ ¬ IsPosLowerOrthantDep π :=
  ⟨fairBoolMeasure.map antitheticBoolFinTwo, inferInstance,
    not_isPosLowerOrthantDep_antitheticBoolFinTwo⟩

/-- Separation witness in dimension 2: the antithetic two-point law is `NLOD` while failing
`PLOD`. -/
theorem exists_isNegLowerOrthantDep_not_isPosLowerOrthantDep_finTwo :
    ∃ π : Measure (Fin 2 → ℝ), IsProbabilityMeasure π ∧
      IsNegLowerOrthantDep π ∧ ¬ IsPosLowerOrthantDep π :=
  ⟨fairBoolMeasure.map antitheticBoolFinTwo, inferInstance,
    isNegLowerOrthantDep_antitheticBoolFinTwo, not_isPosLowerOrthantDep_antitheticBoolFinTwo⟩

end ProbabilityTheory
end
end
