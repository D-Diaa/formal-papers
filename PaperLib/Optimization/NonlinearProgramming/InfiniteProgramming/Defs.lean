/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
public import PaperLib.Optimization.VariationalAnalysis.WeakStarCone

/-!
# Infinite-Programming Feasible Sets, Perturbed Cones, PMFCQ, and NFMCQ

Constraint geometry, uniform differentiability predicates, perturbed and unperturbed gradient
cones, Perturbed Mangasarian–Fromovitz Constraint Qualification (PMFCQ), Nonlinear
Farkas–Minkowski Constraint Qualification (NFMCQ), Karush–Kuhn–Tucker stationarity, coercivity,
weak-* closedness, and intersection–sum interchange for nonconvex infinite programs on real normed
and Banach spaces with an arbitrary constraint index type `T`:

1. **Constraint geometry, bounds, and uniform differentiability**: `ineqFeasibleSet`, `feasibleSet`,
   `activeIndexSet`, `perturbedActiveIndexSet`, `HasBoundedGradientsAt`,
   `HasPerturbedGradientBoundAt`, `IsUniformlyFDerivAt`, `IsUniformlyStrictFDerivAt`, and
   `StandingAssumptionsAt`.
2. **Gradient cones, PMFCQ, NFMCQ, and KKT**: `ineqPerturbedGradientCone`,
   `perturbedGradientCone`, `ineqUnperturbedGradientCone`, `unperturbedGradientCone`,
   `IsIneqPMFCQAt`, `IsPMFCQAt` (with `iInf`/`sSup` characterizations), `nfmcqGenerator`,
   `unshiftedNfmcqGenerator`, `nfmcqCone`, `IsNFMCQAt`, and `SatisfiesKKTAt`.
3. **PMFCQ coercivity, weak-\* closedness, and intersection–sum interchange**:
   `coercive_of_isPMFCQAt`, `isClosed_preimage_perturbedGradientCone`, and
   `iInter_perturbedGradientCone_eq_add_range_adjointCLM`.

## Main definitions

- `PaperLib.Optimization.InfiniteProgram.ineqFeasibleSet`,
  `PaperLib.Optimization.InfiniteProgram.feasibleSet`,
  `PaperLib.Optimization.InfiniteProgram.activeIndexSet`,
  `PaperLib.Optimization.InfiniteProgram.perturbedActiveIndexSet`,
  `PaperLib.Optimization.InfiniteProgram.HasBoundedGradientsAt`,
  `PaperLib.Optimization.InfiniteProgram.HasPerturbedGradientBoundAt`,
  `PaperLib.Optimization.InfiniteProgram.IsUniformlyFDerivAt`,
  `PaperLib.Optimization.InfiniteProgram.IsUniformlyStrictFDerivAt`,
  `PaperLib.Optimization.InfiniteProgram.StandingAssumptionsAt`.
- `PaperLib.Optimization.InfiniteProgram.ineqPerturbedGradientCone`,
  `PaperLib.Optimization.InfiniteProgram.perturbedGradientCone`,
  `PaperLib.Optimization.InfiniteProgram.ineqUnperturbedGradientCone`,
  `PaperLib.Optimization.InfiniteProgram.unperturbedGradientCone`,
  `PaperLib.Optimization.InfiniteProgram.IsIneqPMFCQAt`,
  `PaperLib.Optimization.InfiniteProgram.IsPMFCQAt`,
  `PaperLib.Optimization.InfiniteProgram.nfmcqGenerator`,
  `PaperLib.Optimization.InfiniteProgram.unshiftedNfmcqGenerator`,
  `PaperLib.Optimization.InfiniteProgram.nfmcqCone`,
  `PaperLib.Optimization.InfiniteProgram.IsNFMCQAt`,
  `PaperLib.Optimization.InfiniteProgram.SatisfiesKKTAt`.

## Main results

- `PaperLib.Optimization.InfiniteProgram.coercive_of_isPMFCQAt`,
  `PaperLib.Optimization.InfiniteProgram.isClosed_preimage_perturbedGradientCone`,
  `PaperLib.Optimization.InfiniteProgram.iInter_perturbedGradientCone_eq_add_range_adjointCLM`.

## References

- B. S. Mordukhovich and T. T. A. Nghia, *Constraint qualifications and optimality conditions for
  nonconvex semi-infinite and infinite programs*, Math. Program. 139 (2013), 271–300.
-/

public section

noncomputable section

open Filter Function Metric Set VariationalAnalysis
open scoped Topology Pointwise NNReal

namespace PaperLib.Optimization.InfiniteProgram

/-! ### Part 1: Feasible Sets, Active Indices, Gradient Bounds, and Uniform Differentiability -/

section BasicSets
variable {T X Y : Type*}

/-- The inequality feasible set `{x | ∀ t, g t x ≤ 0}`. -/
def ineqFeasibleSet (g : T → X → ℝ) : Set X := {x | ∀ t, g t x ≤ 0}

theorem ineqFeasibleSet_def (g : T → X → ℝ) : ineqFeasibleSet g = {x | ∀ t, g t x ≤ 0} := by rfl

@[grind =] theorem mem_ineqFeasibleSet_iff {g : T → X → ℝ} {x : X} :
    x ∈ ineqFeasibleSet g ↔ ∀ t, g t x ≤ 0 := Iff.rfl

/-- The feasible set `{x | h x = 0 ∧ ∀ t, g t x ≤ 0}`. -/
def feasibleSet [Zero Y] (g : T → X → ℝ) (h : X → Y) : Set X := {x | h x = 0 ∧ ∀ t, g t x ≤ 0}

theorem feasibleSet_def [Zero Y] (g : T → X → ℝ) (h : X → Y) :
    feasibleSet g h = {x | h x = 0 ∧ ∀ t, g t x ≤ 0} := by rfl

@[grind =] theorem mem_feasibleSet_iff [Zero Y] {g : T → X → ℝ} {h : X → Y} {x : X} :
    x ∈ feasibleSet g h ↔ h x = 0 ∧ ∀ t, g t x ≤ 0 := Iff.rfl

/-- Every point of `feasibleSet g h` belongs to `ineqFeasibleSet g`. -/
theorem feasibleSet_subset_ineqFeasibleSet [Zero Y] (g : T → X → ℝ) (h : X → Y) :
    feasibleSet g h ⊆ ineqFeasibleSet g := fun _ hx ↦ hx.2

@[simp] theorem feasibleSet_zero_eq_ineqFeasibleSet [Zero Y] (g : T → X → ℝ) :
    feasibleSet g (0 : X → Y) = ineqFeasibleSet g := by
  ext x; simp [mem_feasibleSet_iff, mem_ineqFeasibleSet_iff]

/-- The active inequality index set `{t | g t xBar = 0}` at `xBar`. -/
def activeIndexSet (g : T → X → ℝ) (xBar : X) : Set T := {t | g t xBar = 0}

theorem activeIndexSet_def (g : T → X → ℝ) (xBar : X) :
    activeIndexSet g xBar = {t | g t xBar = 0} := by rfl

@[simp, grind =] theorem mem_activeIndexSet_iff {g : T → X → ℝ} {xBar : X} {t : T} :
    t ∈ activeIndexSet g xBar ↔ g t xBar = 0 := Iff.rfl

/-- The `ε`-perturbed active index set `{t | -ε ≤ g t xBar}` at `xBar`. -/
def perturbedActiveIndexSet (g : T → X → ℝ) (xBar : X) (ε : ℝ) : Set T := {t | -ε ≤ g t xBar}

theorem perturbedActiveIndexSet_def (g : T → X → ℝ) (xBar : X) (ε : ℝ) :
    perturbedActiveIndexSet g xBar ε = {t | -ε ≤ g t xBar} := by rfl

@[simp, grind =] theorem mem_perturbedActiveIndexSet_iff {g : T → X → ℝ} {xBar : X} {ε : ℝ}
    {t : T} : t ∈ perturbedActiveIndexSet g xBar ε ↔ -ε ≤ g t xBar := Iff.rfl

/-- `activeIndexSet g xBar ⊆ perturbedActiveIndexSet g xBar ε` when `0 ≤ ε`. -/
theorem activeIndexSet_subset_perturbedActiveIndexSet {g : T → X → ℝ} {xBar : X} {ε : ℝ}
    (hε : 0 ≤ ε) : activeIndexSet g xBar ⊆ perturbedActiveIndexSet g xBar ε := fun _ ht ↦ by
  rw [mem_activeIndexSet_iff] at ht; rw [mem_perturbedActiveIndexSet_iff, ht]; linarith

/-- Monotonicity of `perturbedActiveIndexSet` in `ε`. -/
theorem perturbedActiveIndexSet_mono {g : T → X → ℝ} {xBar : X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    perturbedActiveIndexSet g xBar ε₁ ⊆ perturbedActiveIndexSet g xBar ε₂ := fun _ ht ↦
  le_trans (neg_le_neg hε) ht

@[simp] theorem perturbedActiveIndexSet_zero_eq_activeIndexSet_of_mem {g : T → X → ℝ} {xBar : X}
    (hx : xBar ∈ ineqFeasibleSet g) : perturbedActiveIndexSet g xBar 0 = activeIndexSet g xBar := by
  ext t; simp only [mem_perturbedActiveIndexSet_iff, neg_zero, mem_activeIndexSet_iff]
  exact ⟨fun h ↦ le_antisymm (hx t) h, fun h ↦ h.ge⟩

end BasicSets

section DifferentiabilityAndBounds
variable {T X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform norm boundedness of the gradient family `g' : T → StrongDual ℝ X`. -/
def HasBoundedGradientsAt (g' : T → StrongDual ℝ X) : Prop := ∃ M > (0 : ℝ), ∀ t, ‖g' t‖ ≤ M

theorem hasBoundedGradientsAt_def (g' : T → StrongDual ℝ X) :
    HasBoundedGradientsAt g' = (∃ M > (0 : ℝ), ∀ t, ‖g' t‖ ≤ M) := by rfl

@[grind =] theorem hasBoundedGradientsAt_iff {g' : T → StrongDual ℝ X} :
    HasBoundedGradientsAt g' ↔ ∃ M > (0 : ℝ), ∀ t, ‖g' t‖ ≤ M := Iff.rfl

/-- Uniform norm boundedness of `g'` over `perturbedActiveIndexSet g xBar ε` for some `ε > 0`. -/
def HasPerturbedGradientBoundAt (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) : Prop :=
  ∃ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ t ∈ perturbedActiveIndexSet g xBar ε, ‖g' t‖ ≤ M

theorem hasPerturbedGradientBoundAt_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) :
    HasPerturbedGradientBoundAt g g' xBar =
      (∃ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ t ∈ perturbedActiveIndexSet g xBar ε, ‖g' t‖ ≤ M) := by rfl

@[grind =] theorem hasPerturbedGradientBoundAt_iff {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {xBar : X} : HasPerturbedGradientBoundAt g g' xBar ↔
      ∃ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ t ∈ perturbedActiveIndexSet g xBar ε, ‖g' t‖ ≤ M := Iff.rfl

/-- Global gradient boundedness implies perturbed gradient boundedness at any point. -/
theorem HasBoundedGradientsAt.hasPerturbedGradientBoundAt {g : T → X → ℝ}
    {g' : T → StrongDual ℝ X} (hbd : HasBoundedGradientsAt g') (xBar : X) :
    HasPerturbedGradientBoundAt g g' xBar :=
  let ⟨M, hM, hle⟩ := hbd; ⟨1, zero_lt_one, M, hM, fun t _ ↦ hle t⟩

/-- Uniform Fréchet differentiability of `g : T → X → ℝ` at `xBar` with derivatives `g'`. -/
def IsUniformlyFDerivAt (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) : Prop :=
  ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ, ∀ t : T,
    |g t x - g t xBar - g' t (x - xBar)| ≤ η * ‖x - xBar‖

theorem isUniformlyFDerivAt_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) :
    IsUniformlyFDerivAt g g' xBar = (∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ,
      ∀ t : T, |g t x - g t xBar - g' t (x - xBar)| ≤ η * ‖x - xBar‖) := by rfl

@[grind =] theorem isUniformlyFDerivAt_iff {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {xBar : X} : IsUniformlyFDerivAt g g' xBar ↔ ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.ball xBar δ, ∀ t : T, |g t x - g t xBar - g' t (x - xBar)| ≤ η * ‖x - xBar‖ :=
  Iff.rfl

/-- Uniform Fréchet differentiability implies pointwise Fréchet differentiability of each `g t`. -/
theorem IsUniformlyFDerivAt.hasFDerivAt {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {xBar : X}
    (hunif : IsUniformlyFDerivAt g g' xBar) (t : T) : HasFDerivAt (g t) (g' t) xBar := by
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
  obtain ⟨δ, hδ, hball⟩ := hunif c hc
  filter_upwards [Metric.ball_mem_nhds xBar hδ] with x hx
  rw [Real.norm_eq_abs]; exact hball x hx t

/-- Uniform strict Fréchet differentiability of `g : T → X → ℝ` at `xBar` with derivatives `g'`. -/
def IsUniformlyStrictFDerivAt (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) : Prop :=
  ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ, ∀ x' ∈ Metric.ball xBar δ, ∀ t : T,
    |g t x - g t x' - g' t (x - x')| ≤ η * ‖x - x'‖

theorem isUniformlyStrictFDerivAt_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) :
    IsUniformlyStrictFDerivAt g g' xBar = (∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ,
      ∀ x' ∈ Metric.ball xBar δ, ∀ t : T, |g t x - g t x' - g' t (x - x')| ≤ η * ‖x - x'‖) := by rfl

@[grind =] theorem isUniformlyStrictFDerivAt_iff {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {xBar : X} : IsUniformlyStrictFDerivAt g g' xBar ↔ ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.ball xBar δ, ∀ x' ∈ Metric.ball xBar δ, ∀ t : T,
        |g t x - g t x' - g' t (x - x')| ≤ η * ‖x - x'‖ := Iff.rfl

/-- Uniform strict Fréchet differentiability implies uniform Fréchet differentiability. -/
theorem IsUniformlyStrictFDerivAt.isUniformlyFDerivAt {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {xBar : X} (hunif : IsUniformlyStrictFDerivAt g g' xBar) : IsUniformlyFDerivAt g g' xBar :=
  fun η hη ↦ let ⟨δ, hδ, hball⟩ := hunif η hη
  ⟨δ, hδ, fun x hx t ↦ hball x hx xBar (Metric.mem_ball_self hδ) t⟩

/-- Uniform strict Fréchet differentiability implies pointwise strict differentiability of `g t`. -/
theorem IsUniformlyStrictFDerivAt.hasStrictFDerivAt {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {xBar : X} (hunif : IsUniformlyStrictFDerivAt g g' xBar) (t : T) :
    HasStrictFDerivAt (g t) (g' t) xBar := by
  refine HasStrictFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
  obtain ⟨δ, hδ, hball⟩ := hunif c hc
  have hmem : Metric.ball xBar δ ×ˢ Metric.ball xBar δ ∈ 𝓝 (xBar, xBar) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod (Metric.ball_mem_nhds xBar hδ)
      (Metric.ball_mem_nhds xBar hδ)
  filter_upwards [hmem] with p hp
  rw [Real.norm_eq_abs]; exact hball p.1 hp.1 p.2 hp.2 t

variable [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Standing assumptions at `xBar`: feasibility, strict differentiability of `h` with derivative
`A`, pointwise Fréchet differentiability of `g t` with derivative `g' t`, and boundedness of
`{g' t | t : T}`. -/
def StandingAssumptionsAt (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (h : X → Y)
    (A : X →L[ℝ] Y) (xBar : X) : Prop :=
  xBar ∈ feasibleSet g h ∧ HasStrictFDerivAt h A xBar ∧ (∀ t, HasFDerivAt (g t) (g' t) xBar) ∧
    HasBoundedGradientsAt g'

theorem standingAssumptionsAt_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (h : X → Y)
    (A : X →L[ℝ] Y) (xBar : X) : StandingAssumptionsAt g g' h A xBar =
      (xBar ∈ feasibleSet g h ∧ HasStrictFDerivAt h A xBar ∧ (∀ t, HasFDerivAt (g t) (g' t) xBar) ∧
        HasBoundedGradientsAt g') := by rfl

@[grind =] theorem standingAssumptionsAt_iff {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {h : X → Y} {A : X →L[ℝ] Y} {xBar : X} : StandingAssumptionsAt g g' h A xBar ↔
      xBar ∈ feasibleSet g h ∧ HasStrictFDerivAt h A xBar ∧ (∀ t, HasFDerivAt (g t) (g' t) xBar) ∧
        HasBoundedGradientsAt g' := Iff.rfl

/-- Under `StandingAssumptionsAt`, `xBar ∈ ineqFeasibleSet g`. -/
theorem StandingAssumptionsAt.mem_ineqFeasibleSet {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {h : X → Y} {A : X →L[ℝ] Y} {xBar : X} (hsa : StandingAssumptionsAt g g' h A xBar) :
    xBar ∈ ineqFeasibleSet g := hsa.1.2

/-- Under `StandingAssumptionsAt`, `HasPerturbedGradientBoundAt g g' xBar` holds. -/
theorem StandingAssumptionsAt.hasPerturbedGradientBoundAt {g : T → X → ℝ}
    {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hsa : StandingAssumptionsAt g g' h A xBar) : HasPerturbedGradientBoundAt g g' xBar :=
  hsa.2.2.2.hasPerturbedGradientBoundAt xBar

end DifferentiabilityAndBounds

/-! ### Part 2: Gradient Cones, PMFCQ, NFMCQ, and KKT Predicates -/

section ConesAndCQ
variable {T X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The weak-\* closure of the conic hull of inequality gradients over `T_ε(xBar)`. -/
def ineqPerturbedGradientCone (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X)
    (ε : ℝ) : Set (StrongDual ℝ X) :=
  weakStarClosure (indexedConicHull g' (perturbedActiveIndexSet g xBar ε))

theorem ineqPerturbedGradientCone_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X)
    (ε : ℝ) : ineqPerturbedGradientCone g g' xBar ε =
      weakStarClosure (indexedConicHull g' (perturbedActiveIndexSet g xBar ε)) := by rfl

@[grind =] theorem mem_ineqPerturbedGradientCone_iff {g : T → X → ℝ}
    {g' : T → StrongDual ℝ X} {xBar : X} {ε : ℝ} {ξ : StrongDual ℝ X} :
    ξ ∈ ineqPerturbedGradientCone g g' xBar ε ↔
      StrongDual.toWeakDual ξ ∈ closure ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹'
        indexedConicHull g' (perturbedActiveIndexSet g xBar ε)) := mem_weakStarClosure_iff

/-- Monotonicity of `ineqPerturbedGradientCone` in `ε`. -/
theorem ineqPerturbedGradientCone_mono (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    ineqPerturbedGradientCone g g' xBar ε₁ ⊆ ineqPerturbedGradientCone g g' xBar ε₂ :=
  weakStarClosure_mono (indexedConicHull_mono (perturbedActiveIndexSet_mono hε))

/-- Zero belongs to `ineqPerturbedGradientCone g g' xBar ε`. -/
theorem zero_mem_ineqPerturbedGradientCone (g : T → X → ℝ) (g' : T → StrongDual ℝ X)
    (xBar : X) (ε : ℝ) : (0 : StrongDual ℝ X) ∈ ineqPerturbedGradientCone g g' xBar ε :=
  subset_weakStarClosure (zero_mem_indexedConicHull g' (perturbedActiveIndexSet g xBar ε))

/-- `ineqPerturbedGradientCone` is closed under addition. -/
theorem add_mem_ineqPerturbedGradientCone {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {xBar : X}
    {ε : ℝ} {ξ₁ ξ₂ : StrongDual ℝ X} (h₁ : ξ₁ ∈ ineqPerturbedGradientCone g g' xBar ε)
    (h₂ : ξ₂ ∈ ineqPerturbedGradientCone g g' xBar ε) :
    ξ₁ + ξ₂ ∈ ineqPerturbedGradientCone g g' xBar ε :=
  add_mem_weakStarClosure (fun _ ha _ hb ↦ add_mem_indexedConicHull ha hb) h₁ h₂

/-- `ineqPerturbedGradientCone` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_ineqPerturbedGradientCone {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {xBar : X} {ε c : ℝ} (hc : 0 ≤ c) {ξ : StrongDual ℝ X}
    (hξ : ξ ∈ ineqPerturbedGradientCone g g' xBar ε) :
    c • ξ ∈ ineqPerturbedGradientCone g g' xBar ε :=
  smul_mem_weakStarClosure (fun _ ha ↦ smul_mem_indexedConicHull hc ha) hξ

/-- `ineqPerturbedGradientCone` is convex. -/
theorem convex_ineqPerturbedGradientCone (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X)
    (ε : ℝ) : Convex ℝ (ineqPerturbedGradientCone g g' xBar ε) :=
  convex_weakStarClosure (convex_indexedConicHull g' (perturbedActiveIndexSet g xBar ε))

/-- `ineqPerturbedGradientCone` has closed preimage in `WeakDual ℝ X`. -/
theorem isClosed_preimage_ineqPerturbedGradientCone (g : T → X → ℝ) (g' : T → StrongDual ℝ X)
    (xBar : X) (ε : ℝ) : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹'
      ineqPerturbedGradientCone g g' xBar ε) := isClosed_preimage_toStrongDual_weakStarClosure _

/-- The unperturbed inequality gradient cone `indexedConicHull g' (activeIndexSet g xBar)`. -/
def ineqUnperturbedGradientCone (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) :
    Set (StrongDual ℝ X) := indexedConicHull g' (activeIndexSet g xBar)

theorem ineqUnperturbedGradientCone_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) :
    ineqUnperturbedGradientCone g g' xBar = indexedConicHull g' (activeIndexSet g xBar) := by rfl

@[grind =] theorem mem_ineqUnperturbedGradientCone_iff {g : T → X → ℝ}
    {g' : T → StrongDual ℝ X} {xBar : X} {ξ : StrongDual ℝ X} :
    ξ ∈ ineqUnperturbedGradientCone g g' xBar ↔
      ∃ μ ∈ posMultiplierCone T, (μ.support : Set T) ⊆ activeIndexSet g xBar ∧
        finsuppCombo g' μ = ξ := Iff.rfl

/-- `ineqUnperturbedGradientCone` is contained in `ineqPerturbedGradientCone` for `0 ≤ ε`. -/
theorem ineqUnperturbedGradientCone_subset_ineqPerturbedGradientCone (g : T → X → ℝ)
    (g' : T → StrongDual ℝ X) (xBar : X) {ε : ℝ} (hε : 0 ≤ ε) :
    ineqUnperturbedGradientCone g g' xBar ⊆ ineqPerturbedGradientCone g g' xBar ε :=
  (indexedConicHull_mono (activeIndexSet_subset_perturbedActiveIndexSet hε)).trans
    subset_weakStarClosure

/-- `ineqUnperturbedGradientCone` lies in the intersection of `ineqPerturbedGradientCone`. -/
theorem ineqUnperturbedGradientCone_subset_iInter (g : T → X → ℝ) (g' : T → StrongDual ℝ X)
    (xBar : X) : ineqUnperturbedGradientCone g g' xBar ⊆
      ⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1 :=
  subset_iInter fun ε ↦
    ineqUnperturbedGradientCone_subset_ineqPerturbedGradientCone g g' xBar ε.2.le

section MixedCones
variable [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The `ε`-perturbed gradient cone `ineqPerturbedGradientCone + range (adjointCLM A)`. -/
def perturbedGradientCone (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (A : X →L[ℝ] Y)
    (xBar : X) (ε : ℝ) : Set (StrongDual ℝ X) :=
  ineqPerturbedGradientCone g g' xBar ε + Set.range (adjointCLM A)

theorem perturbedGradientCone_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (A : X →L[ℝ] Y)
    (xBar : X) (ε : ℝ) : perturbedGradientCone g g' A xBar ε =
      ineqPerturbedGradientCone g g' xBar ε + Set.range (adjointCLM A) := by rfl

@[grind =] theorem mem_perturbedGradientCone_iff {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {A : X →L[ℝ] Y} {xBar : X} {ε : ℝ} {ξ : StrongDual ℝ X} :
    ξ ∈ perturbedGradientCone g g' A xBar ε ↔ ∃ η ∈ ineqPerturbedGradientCone g g' xBar ε,
      ∃ yStar : StrongDual ℝ Y, η + adjointCLM A yStar = ξ := by
  simp [perturbedGradientCone, Set.mem_add]

/-- Monotonicity of `perturbedGradientCone` in `ε`. -/
theorem perturbedGradientCone_mono (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (A : X →L[ℝ] Y)
    (xBar : X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    perturbedGradientCone g g' A xBar ε₁ ⊆ perturbedGradientCone g g' A xBar ε₂ :=
  Set.add_subset_add_right (ineqPerturbedGradientCone_mono g g' xBar hε)

/-- Zero belongs to `perturbedGradientCone`. -/
theorem zero_mem_perturbedGradientCone (g : T → X → ℝ) (g' : T → StrongDual ℝ X)
    (A : X →L[ℝ] Y) (xBar : X) (ε : ℝ) :
    (0 : StrongDual ℝ X) ∈ perturbedGradientCone g g' A xBar ε :=
  ⟨0, zero_mem_ineqPerturbedGradientCone g g' xBar ε, 0, ⟨0, map_zero _⟩, zero_add 0⟩

/-- `perturbedGradientCone` is closed under addition. -/
theorem add_mem_perturbedGradientCone {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {A : X →L[ℝ] Y}
    {xBar : X} {ε : ℝ} {ξ₁ ξ₂ : StrongDual ℝ X} (h₁ : ξ₁ ∈ perturbedGradientCone g g' A xBar ε)
    (h₂ : ξ₂ ∈ perturbedGradientCone g g' A xBar ε) :
    ξ₁ + ξ₂ ∈ perturbedGradientCone g g' A xBar ε := by
  rcases mem_perturbedGradientCone_iff.1 h₁ with ⟨η₁, hη₁, y₁, rfl⟩
  rcases mem_perturbedGradientCone_iff.1 h₂ with ⟨η₂, hη₂, y₂, rfl⟩
  exact mem_perturbedGradientCone_iff.2 ⟨η₁ + η₂, add_mem_ineqPerturbedGradientCone hη₁ hη₂,
    y₁ + y₂, by rw [map_add]; abel⟩

/-- `perturbedGradientCone` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_perturbedGradientCone {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {A : X →L[ℝ] Y}
    {xBar : X} {ε c : ℝ} (hc : 0 ≤ c) {ξ : StrongDual ℝ X}
    (hξ : ξ ∈ perturbedGradientCone g g' A xBar ε) :
    c • ξ ∈ perturbedGradientCone g g' A xBar ε := by
  rcases mem_perturbedGradientCone_iff.1 hξ with ⟨η, hη, yStar, rfl⟩
  exact mem_perturbedGradientCone_iff.2 ⟨c • η, smul_mem_ineqPerturbedGradientCone hc hη,
    c • yStar, by rw [smul_add, map_smul]⟩

/-- `perturbedGradientCone` is convex. -/
theorem convex_perturbedGradientCone (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (A : X →L[ℝ] Y)
    (xBar : X) (ε : ℝ) : Convex ℝ (perturbedGradientCone g g' A xBar ε) :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦ add_mem_perturbedGradientCone
    (smul_mem_perturbedGradientCone ha h₁) (smul_mem_perturbedGradientCone hb h₂)

/-- The unperturbed gradient cone `ineqUnperturbedGradientCone + range (adjointCLM A)`. -/
def unperturbedGradientCone (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (A : X →L[ℝ] Y)
    (xBar : X) : Set (StrongDual ℝ X) :=
  ineqUnperturbedGradientCone g g' xBar + Set.range (adjointCLM A)

theorem unperturbedGradientCone_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (A : X →L[ℝ] Y)
    (xBar : X) : unperturbedGradientCone g g' A xBar =
      ineqUnperturbedGradientCone g g' xBar + Set.range (adjointCLM A) := by rfl

@[grind =] theorem mem_unperturbedGradientCone_iff {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {A : X →L[ℝ] Y} {xBar : X} {ξ : StrongDual ℝ X} :
    ξ ∈ unperturbedGradientCone g g' A xBar ↔
      ∃ μ ∈ posMultiplierCone T, (μ.support : Set T) ⊆ activeIndexSet g xBar ∧
        ∃ yStar : StrongDual ℝ Y, finsuppCombo g' μ + adjointCLM A yStar = ξ := by
  simp only [unperturbedGradientCone, Set.mem_add, mem_ineqUnperturbedGradientCone_iff,
    Set.mem_range]
  exact ⟨fun ⟨_, ⟨μ, hμ, hsupp, hξ⟩, _, ⟨yStar, rfl⟩, hsum⟩ ↦
      ⟨μ, hμ, hsupp, yStar, by rw [hξ]; exact hsum⟩,
    fun ⟨μ, hμ, hsupp, yStar, hsum⟩ ↦
      ⟨finsuppCombo g' μ, ⟨μ, hμ, hsupp, rfl⟩, adjointCLM A yStar, ⟨yStar, rfl⟩, hsum⟩⟩

/-- `unperturbedGradientCone` is contained in the perturbed intersection plus adjoint range. -/
theorem unperturbedGradientCone_subset_iInter_add_range (g : T → X → ℝ) (g' : T → StrongDual ℝ X)
    (A : X →L[ℝ] Y) (xBar : X) : unperturbedGradientCone g g' A xBar ⊆
      (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
        Set.range (adjointCLM A) :=
  Set.add_subset_add_right (ineqUnperturbedGradientCone_subset_iInter g g' xBar)

end MixedCones

/-- Inequality-only Perturbed Mangasarian–Fromovitz Constraint Qualification at `xBar`. -/
def IsIneqPMFCQAt (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) : Prop :=
  ∃ d : X, ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ t ∈ perturbedActiveIndexSet g xBar ε, g' t d ≤ -c

theorem isIneqPMFCQAt_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) :
    IsIneqPMFCQAt g g' xBar = (∃ d : X, ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ t ∈ perturbedActiveIndexSet g xBar ε, g' t d ≤ -c) := by rfl

@[grind =] theorem isIneqPMFCQAt_iff {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {xBar : X} :
    IsIneqPMFCQAt g g' xBar ↔ ∃ d : X, ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ t ∈ perturbedActiveIndexSet g xBar ε, g' t d ≤ -c := Iff.rfl

private lemma pmfcq_dir_iff_iInf_sSup_lt_zero {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {xBar : X} (hbd : HasPerturbedGradientBoundAt g g' xBar)
    (hne : ∀ ε > (0 : ℝ), (perturbedActiveIndexSet g xBar ε).Nonempty) (d : X) :
    (∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ t ∈ perturbedActiveIndexSet g xBar ε, g' t d ≤ -c) ↔
      (⨅ ε : {ε : ℝ // 0 < ε},
        sSup ((fun t ↦ g' t d) '' perturbedActiveIndexSet g xBar ε.1)) < 0 := by
  let φ : ℝ → ℝ := fun ε ↦ sSup ((fun t ↦ g' t d) '' perturbedActiveIndexSet g xBar ε)
  obtain ⟨ε₀, hε₀, M, hM, hMbd⟩ := hbd
  have hBddBelow : BddBelow (Set.range fun e : {ε : ℝ // 0 < ε} ↦ φ e.1) := by
    refine ⟨-(M * ‖d‖), ?_⟩; rintro _ ⟨e, rfl⟩
    by_cases hbdd : BddAbove ((fun t ↦ g' t d) '' perturbedActiveIndexSet g xBar e.1)
    · obtain ⟨t, ht⟩ := hne (min e.1 ε₀) (lt_min e.2 hε₀)
      have h1 : -(g' t d) ≤ ‖g' t‖ * ‖d‖ :=
        (neg_le_abs _).trans ((Real.norm_eq_abs _).symm ▸ (g' t).le_opNorm d)
      have h2 := mul_le_mul_of_nonneg_right
        (hMbd t (perturbedActiveIndexSet_mono (min_le_right _ _) ht)) (norm_nonneg d)
      exact (by linarith : -(M * ‖d‖) ≤ g' t d).trans (le_csSup hbdd (Set.mem_image_of_mem _
        (perturbedActiveIndexSet_mono (min_le_left _ _) ht)))
    · change -(M * ‖d‖) ≤ sSup ((fun t ↦ g' t d) '' perturbedActiveIndexSet g xBar e.1)
      rw [Real.sSup_of_not_bddAbove hbdd]; exact neg_nonpos.2 (mul_nonneg hM.le (norm_nonneg d))
  constructor
  · rintro ⟨ε₁, hε₁, c, hc, hle⟩
    have hsup_le : φ (min ε₁ ε₀) ≤ -c := csSup_le ((hne _ (lt_min hε₁ hε₀)).image _)
      fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hle t (perturbedActiveIndexSet_mono (min_le_left _ _) ht)
    linarith [ciInf_le hBddBelow ⟨min ε₁ ε₀, lt_min hε₁ hε₀⟩]
  · intro hinf
    have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, zero_lt_one⟩⟩
    obtain ⟨⟨ε, hε⟩, hφ⟩ := (ciInf_lt_iff hBddBelow).1 hinf
    have hbdd_im : BddAbove ((fun t ↦ g' t d) '' perturbedActiveIndexSet g xBar ε) := by
      by_contra hnb
      change sSup ((fun t ↦ g' t d) '' perturbedActiveIndexSet g xBar ε) < 0 at hφ
      rw [Real.sSup_of_not_bddAbove hnb] at hφ; exact lt_irrefl 0 hφ
    exact ⟨ε, hε, -φ ε, neg_pos.mpr hφ, fun t ht ↦
      by rw [neg_neg]; exact le_csSup hbdd_im (Set.mem_image_of_mem _ ht)⟩

/-- Equivalent `iInf`/`sSup` characterization of `IsIneqPMFCQAt`. -/
theorem isIneqPMFCQAt_iff_iInf_sSup_lt_zero {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {xBar : X} (hbd : HasPerturbedGradientBoundAt g g' xBar)
    (hne : ∀ ε > (0 : ℝ), (perturbedActiveIndexSet g xBar ε).Nonempty) :
    IsIneqPMFCQAt g g' xBar ↔ ∃ d : X, (⨅ ε : {ε : ℝ // 0 < ε},
      sSup ((fun t ↦ g' t d) '' perturbedActiveIndexSet g xBar ε.1)) < 0 :=
  exists_congr fun d ↦ pmfcq_dir_iff_iInf_sSup_lt_zero hbd hne d

section MixedPMFCQ
variable [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Perturbed Mangasarian–Fromovitz Constraint Qualification (PMFCQ) at `xBar`. -/
def IsPMFCQAt (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (A : X →L[ℝ] Y) (xBar : X) : Prop :=
  Surjective A ∧ ∃ d : X, A d = 0 ∧ ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ t ∈ perturbedActiveIndexSet g xBar ε, g' t d ≤ -c

theorem isPMFCQAt_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (A : X →L[ℝ] Y) (xBar : X) :
    IsPMFCQAt g g' A xBar = (Surjective A ∧ ∃ d : X, A d = 0 ∧ ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ t ∈ perturbedActiveIndexSet g xBar ε, g' t d ≤ -c) := by rfl

@[grind =] theorem isPMFCQAt_iff {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {A : X →L[ℝ] Y}
    {xBar : X} : IsPMFCQAt g g' A xBar ↔ Surjective A ∧ ∃ d : X, A d = 0 ∧ ∃ ε > (0 : ℝ),
      ∃ c > (0 : ℝ), ∀ t ∈ perturbedActiveIndexSet g xBar ε, g' t d ≤ -c := Iff.rfl

/-- `IsPMFCQAt` implies `IsIneqPMFCQAt`. -/
theorem IsPMFCQAt.isIneqPMFCQAt {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {A : X →L[ℝ] Y}
    {xBar : X} (hpmfcq : IsPMFCQAt g g' A xBar) : IsIneqPMFCQAt g g' xBar :=
  let ⟨_, d, _, ε, hε, c, hc, hd⟩ := hpmfcq; ⟨d, ε, hε, c, hc, hd⟩

/-- Equivalent `iInf`/`sSup` characterization of `IsPMFCQAt`. -/
theorem isPMFCQAt_iff_iInf_sSup_lt_zero {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {A : X →L[ℝ] Y} {xBar : X} (hbd : HasPerturbedGradientBoundAt g g' xBar)
    (hne : ∀ ε > (0 : ℝ), (perturbedActiveIndexSet g xBar ε).Nonempty) :
    IsPMFCQAt g g' A xBar ↔ Surjective A ∧ ∃ d : X, A d = 0 ∧ (⨅ ε : {ε : ℝ // 0 < ε},
      sSup ((fun t ↦ g' t d) '' perturbedActiveIndexSet g xBar ε.1)) < 0 :=
  and_congr_right'
    (exists_congr fun d ↦ and_congr_right' (pmfcq_dir_iff_iInf_sSup_lt_zero hbd hne d))

/-- For a trivial `PUnit` equality constraint, `IsPMFCQAt` reduces to `IsIneqPMFCQAt`. -/
theorem isPMFCQAt_zero_punit_iff {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {xBar : X} :
    IsPMFCQAt g g' (0 : X →L[ℝ] PUnit) xBar ↔ IsIneqPMFCQAt g g' xBar := by
  simp [IsPMFCQAt, IsIneqPMFCQAt, Function.Surjective]

end MixedPMFCQ

/-- The shifted NFMCQ generator `(g' t, g' t xBar - g t xBar)` in `StrongDual ℝ X × ℝ`. -/
def nfmcqGenerator (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) (t : T) :
    StrongDual ℝ X × ℝ := (g' t, g' t xBar - g t xBar)

theorem nfmcqGenerator_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) (t : T) :
    nfmcqGenerator g g' xBar t = (g' t, g' t xBar - g t xBar) := by rfl

@[simp, grind =] theorem nfmcqGenerator_apply (g : T → X → ℝ) (g' : T → StrongDual ℝ X)
    (xBar : X) (t : T) : nfmcqGenerator g g' xBar t = (g' t, g' t xBar - g t xBar) := by rfl

/-- The unshifted NFMCQ generator `(g' t, -g t xBar)` in `StrongDual ℝ X × ℝ`. -/
def unshiftedNfmcqGenerator (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) (t : T) :
    StrongDual ℝ X × ℝ := (g' t, -g t xBar)

theorem unshiftedNfmcqGenerator_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X)
    (t : T) : unshiftedNfmcqGenerator g g' xBar t = (g' t, -g t xBar) := by rfl

@[simp, grind =] theorem unshiftedNfmcqGenerator_apply (g : T → X → ℝ) (g' : T → StrongDual ℝ X)
    (xBar : X) (t : T) : unshiftedNfmcqGenerator g g' xBar t = (g' t, -g t xBar) := by rfl

/-- The NFMCQ conic hull generated by `nfmcqGenerator g g' xBar` over `Set.univ`. -/
def nfmcqCone (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) :
    Set (StrongDual ℝ X × ℝ) := indexedConicHull (nfmcqGenerator g g' xBar) Set.univ

theorem nfmcqCone_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) :
    nfmcqCone g g' xBar = indexedConicHull (nfmcqGenerator g g' xBar) Set.univ := by rfl

@[grind =] theorem mem_nfmcqCone_iff {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {xBar : X}
    {p : StrongDual ℝ X × ℝ} : p ∈ nfmcqCone g g' xBar ↔
      ∃ μ ∈ posMultiplierCone T, finsuppCombo (nfmcqGenerator g g' xBar) μ = p := by
  simp [nfmcqCone]

/-- Nonlinear Farkas–Minkowski Constraint Qualification (NFMCQ) at `xBar`. -/
def IsNFMCQAt (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) : Prop :=
  IsClosed ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹' nfmcqCone g g' xBar)

theorem isNFMCQAt_def (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) :
    IsNFMCQAt g g' xBar = IsClosed ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹'
      nfmcqCone g g' xBar) := by rfl

@[grind =] theorem isNFMCQAt_iff {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {xBar : X} :
    IsNFMCQAt g g' xBar ↔ IsClosed ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹'
      nfmcqCone g g' xBar) := Iff.rfl

private def weakDualProdShear (xBar : X) : (WeakDual ℝ X × ℝ) ≃L[ℝ] (WeakDual ℝ X × ℝ) where
  toFun p := (p.1, p.2 + p.1 xBar)
  invFun p := (p.1, p.2 - p.1 xBar)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := Prod.ext rfl (by change p.2 + q.2 + (p.1 xBar + q.1 xBar) =
    (p.2 + p.1 xBar) + (q.2 + q.1 xBar); ring)
  map_smul' c p := Prod.ext rfl (by change c * p.2 + c * p.1 xBar = c * (p.2 + p.1 xBar); ring)
  continuous_toFun :=
    continuous_fst.prodMk (continuous_snd.add ((WeakDual.eval_continuous xBar).comp continuous_fst))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_snd.sub ((WeakDual.eval_continuous xBar).comp continuous_fst))

private def weakDualProdFlip : (WeakDual ℝ X × ℝ) ≃L[ℝ] (WeakDual ℝ X × ℝ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := Prod.ext rfl (neg_add p.2 q.2)
  map_smul' c p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

private lemma isClosed_preimage_prod_iff_of_equiv (e : (WeakDual ℝ X × ℝ) ≃L[ℝ] (WeakDual ℝ X × ℝ))
    (v₁ v₂ : T → StrongDual ℝ X × ℝ)
    (hv : ∀ t, (StrongDual.toWeakDual (v₁ t).1, (v₁ t).2) =
      e.symm (StrongDual.toWeakDual (v₂ t).1, (v₂ t).2)) :
    IsClosed ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹'
        indexedConicHull v₂ Set.univ) ↔
      IsClosed ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹'
        indexedConicHull v₁ Set.univ) := by
  let j : (WeakDual ℝ X × ℝ) ≃ₗ[ℝ] (StrongDual ℝ X × ℝ) :=
    LinearEquiv.prodCongr (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) (LinearEquiv.refl ℝ ℝ)
  have hpre (v : T → StrongDual ℝ X × ℝ) :
      (Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹' indexedConicHull v Set.univ =
        indexedConicHull (fun t ↦ (StrongDual.toWeakDual (v t).1, (v t).2)) Set.univ := by
    change j ⁻¹' indexedConicHull v Set.univ = _
    have hc₁ : (fun t ↦ (StrongDual.toWeakDual (v t).1, (v t).2)) = j.symm.toLinearMap ∘ v := by
      ext t <;> rfl
    have hc₂ : v = j.toLinearMap ∘ (fun t ↦ (StrongDual.toWeakDual (v t).1, (v t).2)) := by
      ext t <;> simp [j]
    ext p; simp only [Set.mem_preimage, mem_indexedConicHull_iff, subset_univ, true_and]
    exact ⟨fun ⟨μ, hμ, hsum⟩ ↦ ⟨μ, hμ, by
        rw [hc₁, ← map_finsuppCombo j.symm.toLinearMap v μ, hsum]; exact j.symm_apply_apply p⟩,
      fun ⟨μ, hμ, hsum⟩ ↦ ⟨μ, hμ, by
        conv_lhs => rw [hc₂]
        rw [← map_finsuppCombo j.toLinearMap _ μ, hsum]; rfl⟩⟩
  have h1 : (fun t ↦ (StrongDual.toWeakDual (v₁ t).1, (v₁ t).2)) =
      (e.symm : (WeakDual ℝ X × ℝ) →ₗ[ℝ] (WeakDual ℝ X × ℝ)) ∘
        (fun t ↦ (StrongDual.toWeakDual (v₂ t).1, (v₂ t).2)) := funext hv
  have h2 : (fun t ↦ (StrongDual.toWeakDual (v₂ t).1, (v₂ t).2)) =
      (e : (WeakDual ℝ X × ℝ) →ₗ[ℝ] (WeakDual ℝ X × ℝ)) ∘
        (fun t ↦ (StrongDual.toWeakDual (v₁ t).1, (v₁ t).2)) :=
    funext fun t ↦ by
      change (StrongDual.toWeakDual (v₂ t).1, (v₂ t).2) =
        e (StrongDual.toWeakDual (v₁ t).1, (v₁ t).2)
      rw [hv t, e.apply_symm_apply]
  have himg : indexedConicHull (fun t ↦ (StrongDual.toWeakDual (v₁ t).1, (v₁ t).2)) Set.univ =
      e ⁻¹' indexedConicHull (fun t ↦ (StrongDual.toWeakDual (v₂ t).1, (v₂ t).2)) Set.univ := by
    ext p; simp only [Set.mem_preimage, mem_indexedConicHull_iff, subset_univ, true_and]
    exact ⟨fun ⟨μ, hμ, hsum⟩ ↦ ⟨μ, hμ, by
        conv_lhs => rw [h2]
        rw [← map_finsuppCombo _ _ μ, hsum]; rfl⟩,
      fun ⟨μ, hμ, hsum⟩ ↦ ⟨μ, hμ, by
        rw [h1, ← map_finsuppCombo _ _ μ, hsum]; exact e.symm_apply_apply p⟩⟩
  rw [hpre v₁, hpre v₂, himg]
  exact ⟨fun h ↦ h.preimage e.continuous, fun h ↦ by
    simpa [Set.preimage_preimage] using h.preimage e.symm.continuous⟩

/-- Equivalent unshifted formulation of `IsNFMCQAt`. -/
theorem isNFMCQAt_iff_isClosed_unshifted {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {xBar : X} :
    IsNFMCQAt g g' xBar ↔ IsClosed ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹'
      indexedConicHull (unshiftedNfmcqGenerator g g' xBar) Set.univ) :=
  isClosed_preimage_prod_iff_of_equiv (weakDualProdShear xBar) _ _ fun t ↦ Prod.ext rfl (by
    change -g t xBar = (g' t xBar - g t xBar) - (StrongDual.toWeakDual (g' t)) xBar
    simp [StrongDual.toWeakDual_apply])

/-- Sign-flipped unshifted formulation of `IsNFMCQAt`. -/
theorem isNFMCQAt_iff_isClosed_valPair {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {xBar : X} :
    IsNFMCQAt g g' xBar ↔ IsClosed ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹'
      indexedConicHull (fun t ↦ (g' t, g t xBar)) Set.univ) :=
  isNFMCQAt_iff_isClosed_unshifted.trans <|
    isClosed_preimage_prod_iff_of_equiv weakDualProdFlip _ _ fun t ↦
      Prod.ext rfl (neg_neg (g t xBar)).symm

/-- Any finite-index constraint system automatically satisfies `IsNFMCQAt`. -/
theorem isNFMCQAt_of_finite [Finite T] (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (xBar : X) :
    IsNFMCQAt g g' xBar := isClosed_preimage_prod_indexedConicHull_of_finite Set.finite_univ

/-- KKT stationarity at `xBar` for `f'`, `g'`, and `A`. -/
def SatisfiesKKTAt [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (f' : StrongDual ℝ X)
    (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (A : X →L[ℝ] Y) (xBar : X) : Prop :=
  ∃ μ ∈ posMultiplierCone T, (μ.support : Set T) ⊆ activeIndexSet g xBar ∧
    ∃ yStar : StrongDual ℝ Y, f' + finsuppCombo g' μ + adjointCLM A yStar = 0

theorem satisfiesKKTAt_def [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (f' : StrongDual ℝ X)
    (g : T → X → ℝ) (g' : T → StrongDual ℝ X) (A : X →L[ℝ] Y) (xBar : X) :
    SatisfiesKKTAt f' g g' A xBar = (∃ μ ∈ posMultiplierCone T,
      (μ.support : Set T) ⊆ activeIndexSet g xBar ∧
      ∃ yStar : StrongDual ℝ Y, f' + finsuppCombo g' μ + adjointCLM A yStar = 0) := by rfl

@[simp, grind =] theorem satisfiesKKTAt_iff_zero_mem [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f' : StrongDual ℝ X} {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {A : X →L[ℝ] Y}
    {xBar : X} : SatisfiesKKTAt f' g g' A xBar ↔
      (0 : StrongDual ℝ X) ∈ ({f'} : Set (StrongDual ℝ X)) + ineqUnperturbedGradientCone g g' xBar +
        Set.range (adjointCLM A) := by
  simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left,
    mem_ineqUnperturbedGradientCone_iff, Set.mem_range, SatisfiesKKTAt]
  exact ⟨fun ⟨μ, hμ, hsupp, yStar, hzero⟩ ↦ ⟨f' + finsuppCombo g' μ,
      ⟨finsuppCombo g' μ, ⟨μ, hμ, hsupp, rfl⟩, rfl⟩, adjointCLM A yStar, ⟨yStar, rfl⟩, hzero⟩,
    fun ⟨_, ⟨_, ⟨μ, hμ, hsupp, rfl⟩, rfl⟩, _, ⟨yStar, rfl⟩, hzero⟩ ↦ ⟨μ, hμ, hsupp, yStar, hzero⟩⟩

end ConesAndCQ

/-! ### Part 3: PMFCQ Coercivity, Weak-* Closedness, and Intersection–Sum Interchange -/

section InterchangeAndClosedness
variable {T X Y : Type*}

/-- **PMFCQ coercivity** on `ineqPerturbedGradientCone` for sufficiently small `ε > 0`. -/
theorem coercive_of_isPMFCQAt [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {A : X →L[ℝ] Y} {xBar : X} (hbd : HasPerturbedGradientBoundAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) :
    ∃ ε₀ > (0 : ℝ), ∃ d : X, A d = 0 ∧ ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ ξ ∈ ineqPerturbedGradientCone g g' xBar ε, κ * ‖ξ‖ ≤ -(ξ d) := by
  obtain ⟨ε₁, hε₁, M, hM, hMbd⟩ := hbd
  obtain ⟨_, d, hd, ε₂, hε₂, c, hc, hdc⟩ := hpmfcq
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, d, hd, c / M, div_pos hc hM, fun ε _ hεle ξ hξ ↦
    mul_norm_le_neg_apply_of_mem_weakStarClosure_indexedConicHull (div_pos hc hM).le
      (fun t ht ↦ ?_) ξ hξ⟩
  have h1 := hMbd t (perturbedActiveIndexSet_mono (hεle.trans (min_le_left _ _)) ht)
  have h2 := hdc t (perturbedActiveIndexSet_mono (hεle.trans (min_le_right _ _)) ht)
  calc (c / M) * ‖g' t‖ ≤ (c / M) * M := mul_le_mul_of_nonneg_left h1 (div_pos hc hM).le
    _ = c := div_mul_cancel₀ c hM.ne'
    _ ≤ -(g' t d) := by linarith

/-- **Weak-\* closedness of `perturbedGradientCone`** for sufficiently small `ε > 0`. -/
theorem isClosed_preimage_perturbedGradientCone
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {A : X →L[ℝ] Y} {xBar : X}
    (hbd : HasPerturbedGradientBoundAt g g' xBar) (hpmfcq : IsPMFCQAt g g' A xBar) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹'
        perturbedGradientCone g g' A xBar ε) :=
  let ⟨ε₀, hε₀, _, hd, _, hκ, hcoerc⟩ := coercive_of_isPMFCQAt hbd hpmfcq
  ⟨ε₀, hε₀, fun ε hε hεle ↦ isClosed_preimage_add_range_adjointCLM_of_coercive hpmfcq.1
    (isClosed_preimage_ineqPerturbedGradientCone g g' xBar ε) hd hκ (hcoerc ε hε hεle)⟩

/-- **Intersection–sum interchange** under `HasPerturbedGradientBoundAt` and `IsPMFCQAt`. -/
theorem iInter_perturbedGradientCone_eq_add_range_adjointCLM
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {A : X →L[ℝ] Y} {xBar : X}
    (hbd : HasPerturbedGradientBoundAt g g' xBar) (hpmfcq : IsPMFCQAt g g' A xBar) :
    (⋂ ε : {ε : ℝ // 0 < ε}, perturbedGradientCone g g' A xBar ε.1) =
      (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
        Set.range (adjointCLM A) := by
  refine Subset.antisymm (fun xStar hxStar ↦ ?_) ?_
  swap
  · rintro _ ⟨ξ, hξ, _, ⟨yStar, rfl⟩, rfl⟩
    exact mem_iInter.2 fun ε ↦ ⟨ξ, mem_iInter.1 hξ ε, adjointCLM A yStar, ⟨yStar, rfl⟩, rfl⟩
  obtain ⟨ε₀, hε₀, d, hd, κ, hκ, hcoerc⟩ := coercive_of_isPMFCQAt hbd hpmfcq
  set R : ℝ := -(xStar d) / κ
  let K : ℕ → Set (WeakDual ℝ X) := fun n ↦
    (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹'
        ineqPerturbedGradientCone g g' xBar (ε₀ / ((n : ℝ) + 1)) ∩
      (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) R ∩
      (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹'
        {ξ : StrongDual ℝ X | xStar - ξ ∈ Set.range (adjointCLM A)}
  have hK_ne : ∀ n, (K n).Nonempty := fun n ↦ by
    have hn_pos : 0 < ε₀ / ((n : ℝ) + 1) := div_pos hε₀ (by positivity)
    have hn_le : ε₀ / ((n : ℝ) + 1) ≤ ε₀ :=
      div_le_self hε₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨ξ, hξ, yStar, hsum⟩ :=
      mem_perturbedGradientCone_iff.1 (mem_iInter.1 hxStar ⟨ε₀ / ((n : ℝ) + 1), hn_pos⟩)
    have hξd : ξ d = xStar d := by simpa [hd] using congrArg (fun f : StrongDual ℝ X ↦ f d) hsum
    have hξnorm : ‖ξ‖ ≤ R := by
      rw [le_div_iff₀ hκ, mul_comm, ← hξd]; exact hcoerc _ hn_pos hn_le ξ hξ
    exact ⟨StrongDual.toWeakDual ξ, ⟨⟨by simpa [StrongDual.toStrongDual_toWeakDual] using hξ,
      by simpa [Metric.mem_closedBall, dist_zero_right, StrongDual.toStrongDual_toWeakDual]
        using hξnorm⟩,
      by simpa [StrongDual.toStrongDual_toWeakDual] using
        (⟨yStar, by rw [← hsum]; abel⟩ : xStar - ξ ∈ Set.range (adjointCLM A))⟩⟩
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦ by
    have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹'
        {ξ : StrongDual ℝ X | xStar - ξ ∈ Set.range (adjointCLM A)} =
        (fun φ : WeakDual ℝ X ↦ StrongDual.toWeakDual xStar - φ) ⁻¹'
          ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' Set.range (adjointCLM A)) := by
      ext φ; simp [map_sub, StrongDual.toStrongDual_toWeakDual]
    exact ((isClosed_preimage_ineqPerturbedGradientCone g g' xBar _).inter
      (WeakDual.isClosed_closedBall (0 : StrongDual ℝ X) R)).inter
      (heq ▸ (isClosed_preimage_toStrongDual_range_adjointCLM hpmfcq.1).preimage
        (continuous_const.sub continuous_id))
  obtain ⟨φ, hφ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n _ ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨ineqPerturbedGradientCone_mono g g' xBar (by gcongr; omega) h1,
      h2⟩, h3⟩) hK_ne
    ((WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) R).of_isClosed_subset
      (hK_closed 0) fun _ hφ ↦ hφ.1.2) hK_closed
  set ξ : StrongDual ℝ X := WeakDual.toStrongDual φ
  have hξ_inter : ξ ∈ ⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1 :=
    mem_iInter.2 fun ⟨ε, hε⟩ ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt (ε₀ / ε)
      exact ineqPerturbedGradientCone_mono g g' xBar
        ((div_lt_iff₀ (by positivity)).2 (by linarith [(div_lt_iff₀ hε).1 hn])).le
        (mem_iInter.1 hφ n).1.1
  obtain ⟨yStar, hyStar⟩ := (mem_iInter.1 hφ 0).2
  exact ⟨ξ, hξ_inter, adjointCLM A yStar, ⟨yStar, rfl⟩, by
    change ξ + adjointCLM A yStar = xStar; rw [hyStar]; dsimp [ξ]; abel⟩

end InterchangeAndClosedness

end PaperLib.Optimization.InfiniteProgram

end
