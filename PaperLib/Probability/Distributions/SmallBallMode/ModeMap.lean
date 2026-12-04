module

public import PaperLib.Geometry.Metric.FermatSteiner.Basic
public import PaperLib.Probability.Distributions.SmallBallMode.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Axiomatic Mode Maps and Classical Small-Ball Mode Definitions

Axiomatic framework for set-valued mode maps on separable metric probability spaces, canonical
mixture and translation-cloning constructions, counterexample mode maps, and the classical
strong, weak, and generalized strong small-ball mode definitions.

## Main declarations

- `ProbabilityTheory.ModeMap`, `ProbabilityTheory.ModeMap.Implies`,
  `ProbabilityTheory.ModeMap.Equiv`.
- `ProbabilityTheory.atomicMixture`, `ProbabilityTheory.clonedMeasure`.
- `ProbabilityTheory.ModeMap.SatisfiesLP`, `ProbabilityTheory.ModeMap.SatisfiesAP`,
  `ProbabilityTheory.ModeMap.SatisfiesCP`, `ProbabilityTheory.ModeMap.IsMeaningful`,
  `ProbabilityTheory.ModeMap.SatisfiesSP`, `ProbabilityTheory.ModeMap.SatisfiesMP`.
- `ProbabilityTheory.emptyModeMap`, `ProbabilityTheory.fixedRadiusModeMap`.
- `ProbabilityTheory.IsStrongMode`, `ProbabilityTheory.IsWeakMode`,
  `ProbabilityTheory.IsGenStrongMode`, `ProbabilityTheory.strongModeMap`,
  `ProbabilityTheory.weakModeMap`, `ProbabilityTheory.genStrongModeMap`.
-/

open Filter MeasureTheory Metric Topology
open scoped ENNReal

namespace ProbabilityTheory

public section

section ModeMapCore

/-- A mode map assigns a subset of modes `M X μ ⊆ X` to every separable Borel metric probability
space `(X, μ)`. -/
abbrev ModeMap.{u} : Type (u + 1) :=
  ∀ (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ], Set X

/-- `M₁` implies `M₂` if `M₁ X μ ⊆ M₂ X μ` for every separable Borel metric probability space. -/
def ModeMap.Implies.{u} (M₁ M₂ : ModeMap.{u}) : Prop :=
  ∀ (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ],
    M₁ X μ ⊆ M₂ X μ

/-- Definitional unfolding of `ProbabilityTheory.ModeMap.Implies`. -/
theorem ModeMap.implies_def.{u} (M₁ M₂ : ModeMap.{u}) :
    M₁.Implies M₂ ↔
      ∀ (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
        [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ],
        M₁ X μ ⊆ M₂ X μ := Iff.rfl

/-- Reflexivity of mode-map implication. -/
theorem ModeMap.Implies.refl.{u} (M : ModeMap.{u}) : M.Implies M :=
  fun _ _ _ _ _ _ _ ↦ Set.Subset.rfl

/-- Transitivity of mode-map implication. -/
theorem ModeMap.Implies.trans.{u} {M₁ M₂ M₃ : ModeMap.{u}}
    (h₁₂ : M₁.Implies M₂) (h₂₃ : M₂.Implies M₃) : M₁.Implies M₃ :=
  fun X _ _ _ _ μ _ ↦ (h₁₂ X μ).trans (h₂₃ X μ)

/-- Two mode maps are equivalent if they coincide on every separable Borel metric probability
space. -/
def ModeMap.Equiv.{u} (M₁ M₂ : ModeMap.{u}) : Prop :=
  ∀ (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ],
    M₁ X μ = M₂ X μ

/-- Definitional unfolding of `ProbabilityTheory.ModeMap.Equiv`. -/
theorem ModeMap.equiv_def.{u} (M₁ M₂ : ModeMap.{u}) :
    M₁.Equiv M₂ ↔
      ∀ (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
        [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ],
        M₁ X μ = M₂ X μ := Iff.rfl

/-- Equivalence of mode maps is mutual implication. -/
theorem ModeMap.equiv_iff_implies_and_implies.{u} (M₁ M₂ : ModeMap.{u}) :
    M₁.Equiv M₂ ↔ M₁.Implies M₂ ∧ M₂.Implies M₁ :=
  ⟨fun h ↦ ⟨fun X _ _ _ _ μ _ ↦ (h X μ).subset, fun X _ _ _ _ μ _ ↦ (h X μ).symm.subset⟩,
    fun ⟨h₁₂, h₂₁⟩ X _ _ _ _ μ _ ↦ Set.Subset.antisymm (h₁₂ X μ) (h₂₁ X μ)⟩

/-- Reflexivity of mode-map equivalence. -/
theorem ModeMap.Equiv.refl.{u} (M : ModeMap.{u}) : M.Equiv M := fun _ _ _ _ _ _ _ ↦ rfl

/-- Symmetry of mode-map equivalence. -/
theorem ModeMap.Equiv.symm.{u} {M₁ M₂ : ModeMap.{u}} (h : M₁.Equiv M₂) : M₂.Equiv M₁ :=
  fun X _ _ _ _ μ _ ↦ (h X μ).symm

/-- Transitivity of mode-map equivalence. -/
theorem ModeMap.Equiv.trans.{u} {M₁ M₂ M₃ : ModeMap.{u}}
    (h₁₂ : M₁.Equiv M₂) (h₂₃ : M₂.Equiv M₃) : M₁.Equiv M₃ :=
  fun X _ _ _ _ μ _ ↦ (h₁₂ X μ).trans (h₂₃ X μ)

end ModeMapCore

section MeasureConstructions

/-- Convex mixture of `μ₀` with finitely many Dirac point masses at `x k` of weights `α k`. -/
noncomputable def atomicMixture {X : Type*} [MeasurableSpace X] {K : ℕ}
    (μ₀ : Measure X) (x : Fin K → X) (α₀ : ℝ) (α : Fin K → ℝ) : Measure X :=
  ENNReal.ofReal α₀ • μ₀ + ∑ k : Fin K, ENNReal.ofReal (α k) • Measure.dirac (x k)

/-- Definitional unfolding of `ProbabilityTheory.atomicMixture`. -/
theorem atomicMixture_def {X : Type*} [MeasurableSpace X] {K : ℕ}
    (μ₀ : Measure X) (x : Fin K → X) (α₀ : ℝ) (α : Fin K → ℝ) :
    atomicMixture μ₀ x α₀ α =
      ENNReal.ofReal α₀ • μ₀ + ∑ k : Fin K, ENNReal.ofReal (α k) • Measure.dirac (x k) := by
  rw [atomicMixture]

/-- Evaluation of `atomicMixture` on any set `s`. -/
theorem atomicMixture_apply {X : Type*} [MeasurableSpace X] {K : ℕ}
    (μ₀ : Measure X) (x : Fin K → X) (α₀ : ℝ) (α : Fin K → ℝ) (s : Set X) :
    atomicMixture μ₀ x α₀ α s =
      ENNReal.ofReal α₀ * μ₀ s + ∑ k : Fin K, ENNReal.ofReal (α k) * Measure.dirac (x k) s := by
  simp [atomicMixture_def]

/-- An `atomicMixture` of a probability measure with nonnegative weights summing to `1` is a
probability measure. -/
theorem isProbabilityMeasure_atomicMixture {X : Type*} [MeasurableSpace X] {K : ℕ}
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (x : Fin K → X) (α₀ : ℝ) (α : Fin K → ℝ)
    (hα₀ : 0 ≤ α₀) (hα : ∀ k, 0 ≤ α k) (hsum : α₀ + ∑ k, α k = 1) :
    IsProbabilityMeasure (atomicMixture μ₀ x α₀ α) := by
  refine ⟨?_⟩
  rw [atomicMixture_apply]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hα k),
    ← ENNReal.ofReal_add hα₀ (Finset.sum_nonneg fun k _ ↦ hα k), hsum, ENNReal.ofReal_one]

/-- Convex combination `α μ + (1 - α) (μ ∘ (· - b))` of `μ` with its translate by `b`. -/
noncomputable def clonedMeasure {X : Type*} [AddCommGroup X] [MeasurableSpace X]
    (μ : Measure X) (α : ℝ) (b : X) : Measure X :=
  ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • μ.map (fun x ↦ x + b)

/-- Definitional unfolding of `ProbabilityTheory.clonedMeasure`. -/
theorem clonedMeasure_def {X : Type*} [AddCommGroup X] [MeasurableSpace X]
    (μ : Measure X) (α : ℝ) (b : X) :
    clonedMeasure μ α b =
      ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • μ.map (fun x ↦ x + b) := by
  rw [clonedMeasure]

private lemma measurable_add_right_of_isometricVAdd {X : Type*} [AddCommGroup X] [MetricSpace X]
    [IsIsometricVAdd X X] [MeasurableSpace X] [BorelSpace X] (b : X) :
    Measurable (fun x : X ↦ x + b) := by
  have heq : (fun x : X ↦ x + b) = fun x : X ↦ b +ᵥ x := funext fun x ↦ by
    rw [vadd_eq_add, add_comm]
  rw [heq]
  exact (isometry_vadd X b).continuous.measurable

/-- A `clonedMeasure` of a probability measure with `0 ≤ α ≤ 1` is a probability measure. -/
theorem isProbabilityMeasure_clonedMeasure {X : Type*} [AddCommGroup X] [MetricSpace X]
    [IsIsometricVAdd X X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (b : X) :
    IsProbabilityMeasure (clonedMeasure μ α b) := by
  have hmeas := measurable_add_right_of_isometricVAdd b
  refine ⟨?_⟩
  rw [clonedMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hα₀ (sub_nonneg.mpr hα₁), add_sub_cancel, ENNReal.ofReal_one]

/-- Pushing `μ` forward by translation `x ↦ x + b` shifts open-ball evaluations by `-b`. -/
theorem clonedMeasure_ball_eq {X : Type*} [AddCommGroup X] [MetricSpace X] [IsIsometricVAdd X X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (b u : X) (r : ℝ) :
    (μ.map (fun x ↦ x + b)) (Metric.ball u r) = μ (Metric.ball (u - b) r) := by
  rw [Measure.map_apply (measurable_add_right_of_isometricVAdd b) Metric.isOpen_ball.measurableSet]
  congr 1; ext x
  simp only [Set.mem_preimage, Metric.mem_ball]
  have hdist : dist (x + b) u = dist x (u - b) := by
    calc dist (x + b) u = dist (b +ᵥ x) (b +ᵥ (u - b)) := by
          rw [vadd_eq_add, vadd_eq_add, add_comm b x, add_sub_cancel]
      _ = dist x (u - b) := (isometry_vadd X b).dist_eq x (u - b)
  rw [hdist]

/-- Open-ball evaluation formula for `clonedMeasure`. -/
theorem clonedMeasure_apply_ball {X : Type*} [AddCommGroup X] [MetricSpace X]
    [IsIsometricVAdd X X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (α : ℝ)
    (b u : X) (r : ℝ) :
    clonedMeasure μ α b (Metric.ball u r) =
      ENNReal.ofReal α * μ (Metric.ball u r) +
        ENNReal.ofReal (1 - α) * μ (Metric.ball (u - b) r) := by
  rw [clonedMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    clonedMeasure_ball_eq]

end MeasureConstructions

section ModeMapAxioms

/-- The Lebesgue property (LP): on `ℝᵐ`, the modes of a probability measure with continuous
nonnegative Lebesgue density `ρ` are precisely the global maximizers of `ρ`. -/
def ModeMap.SatisfiesLP (M : ModeMap.{0}) : Prop :=
  ∀ (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ]
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ),
    Continuous ρ → (∀ x, 0 ≤ ρ x) →
    μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) →
    M (EuclideanSpace ℝ (Fin m)) μ = {x | IsMaxOn ρ Set.univ x}

/-- Definitional unfolding of `ProbabilityTheory.ModeMap.SatisfiesLP`. -/
theorem ModeMap.satisfiesLP_def (M : ModeMap.{0}) :
    M.SatisfiesLP ↔
      ∀ (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ]
        (ρ : EuclideanSpace ℝ (Fin m) → ℝ),
        Continuous ρ → (∀ x, 0 ≤ ρ x) →
        μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) →
        M (EuclideanSpace ℝ (Fin m)) μ = {x | IsMaxOn ρ Set.univ x} := Iff.rfl

/-- The atomic property (AP): for a mixture of a non-atomic probability measure with finitely many
distinct atoms of positive total weight, the modes are the atoms of maximal weight. -/
def ModeMap.SatisfiesAP.{u} (M : ModeMap.{u}) : Prop :=
  ∀ (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (K : ℕ) (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    (x : Fin K → X), Function.Injective x → ∀ (α₀ : ℝ) (α : Fin K → ℝ)
    (hα₀ : 0 ≤ α₀), α₀ < 1 → ∀ (hα : ∀ k, 0 ≤ α k) (hsum : α₀ + ∑ k, α k = 1),
    have : IsProbabilityMeasure (atomicMixture μ₀ x α₀ α) :=
      isProbabilityMeasure_atomicMixture μ₀ x α₀ α hα₀ hα hsum
    M X (atomicMixture μ₀ x α₀ α) = {u : X | ∃ k : Fin K, u = x k ∧ ∀ j : Fin K, α j ≤ α k}

/-- Definitional unfolding of `ProbabilityTheory.ModeMap.SatisfiesAP`. -/
theorem ModeMap.satisfiesAP_def.{u} (M : ModeMap.{u}) :
    M.SatisfiesAP ↔
      ∀ (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
        [MeasurableSpace X] [BorelSpace X] (K : ℕ) (μ₀ : Measure X)
        [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
        (x : Fin K → X), Function.Injective x → ∀ (α₀ : ℝ) (α : Fin K → ℝ)
        (hα₀ : 0 ≤ α₀), α₀ < 1 → ∀ (hα : ∀ k, 0 ≤ α k) (hsum : α₀ + ∑ k, α k = 1),
        have : IsProbabilityMeasure (atomicMixture μ₀ x α₀ α) :=
          isProbabilityMeasure_atomicMixture μ₀ x α₀ α hα₀ hα hsum
        M X (atomicMixture μ₀ x α₀ α) =
          {u : X | ∃ k : Fin K, u = x k ∧ ∀ j : Fin K, α j ≤ α k} := Iff.rfl

/-- The cloning property (CP): mixing `μ` with a positively-separated translate `μ(· - b)` yields
the original modes for `α > 1/2`, the union for `α = 1/2`, and the shifted modes for `α < 1/2`. -/
def ModeMap.SatisfiesCP.{u} (M : ModeMap.{u}) : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module ℝ X] [MetricSpace X] [IsIsometricVAdd X X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (b : X),
    0 < PaperLib.Metric.setDist μ.support ((fun x ↦ x + b) '' μ.support) →
    have : IsProbabilityMeasure (clonedMeasure μ α b) :=
      isProbabilityMeasure_clonedMeasure μ hα₀ hα₁ b
    M X (clonedMeasure μ α b) =
      if (1 / 2 : ℝ) < α then M X μ
      else if α = 1 / 2 then M X μ ∪ (fun x ↦ x + b) '' (M X μ)
      else (fun x ↦ x + b) '' (M X μ)

/-- Definitional unfolding of `ProbabilityTheory.ModeMap.SatisfiesCP`. -/
theorem ModeMap.satisfiesCP_def.{u} (M : ModeMap.{u}) :
    M.SatisfiesCP ↔
      ∀ (X : Type u) [AddCommGroup X] [Module ℝ X] [MetricSpace X] [IsIsometricVAdd X X]
        [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
        (μ : Measure X) [IsProbabilityMeasure μ] (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (b : X),
        0 < PaperLib.Metric.setDist μ.support ((fun x ↦ x + b) '' μ.support) →
        have : IsProbabilityMeasure (clonedMeasure μ α b) :=
          isProbabilityMeasure_clonedMeasure μ hα₀ hα₁ b
        M X (clonedMeasure μ α b) =
          if (1 / 2 : ℝ) < α then M X μ
          else if α = 1 / 2 then M X μ ∪ (fun x ↦ x + b) '' (M X μ)
          else (fun x ↦ x + b) '' (M X μ) := Iff.rfl

/-- A mode map is meaningful if it satisfies LP, AP, and CP. -/
def ModeMap.IsMeaningful (M : ModeMap.{0}) : Prop :=
  M.SatisfiesLP ∧ M.SatisfiesAP ∧ M.SatisfiesCP

/-- Definitional unfolding of `ProbabilityTheory.ModeMap.IsMeaningful`. -/
theorem ModeMap.isMeaningful_def (M : ModeMap.{0}) :
    M.IsMeaningful ↔ M.SatisfiesLP ∧ M.SatisfiesAP ∧ M.SatisfiesCP := Iff.rfl

/-- The support property (SP): every mode of `μ` lies in the topological support of `μ`. -/
def ModeMap.SatisfiesSP.{u} (M : ModeMap.{u}) : Prop :=
  ∀ (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ],
    M X μ ⊆ μ.support

/-- Definitional unfolding of `ProbabilityTheory.ModeMap.SatisfiesSP`. -/
theorem ModeMap.satisfiesSP_def.{u} (M : ModeMap.{u}) :
    M.SatisfiesSP ↔
      ∀ (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
        [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ],
        M X μ ⊆ μ.support := Iff.rfl

/-- The merging property (MP): if conditioning on two positively-separated measurable sets `A`, `B`
of positive measure each admits a mode, then conditioning on `A ∪ B` also admits a mode. -/
def ModeMap.SatisfiesMP.{u} (M : ModeMap.{u}) : Prop :=
  ∀ (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (A B : Set X), MeasurableSet A → MeasurableSet B →
    ∀ (hμA : 0 < μ A) (hμB : 0 < μ B), 0 < PaperLib.Metric.setDist A B →
    have : IsProbabilityMeasure (ProbabilityTheory.cond μ A) :=
      cond_isProbabilityMeasure (ne_of_gt hμA)
    have : IsProbabilityMeasure (ProbabilityTheory.cond μ B) :=
      cond_isProbabilityMeasure (ne_of_gt hμB)
    have : IsProbabilityMeasure (ProbabilityTheory.cond μ (A ∪ B)) :=
      cond_isProbabilityMeasure
        (ne_of_gt (lt_of_lt_of_le hμA (measure_mono Set.subset_union_left)))
    (M X (ProbabilityTheory.cond μ A)).Nonempty →
      (M X (ProbabilityTheory.cond μ B)).Nonempty →
      (M X (ProbabilityTheory.cond μ (A ∪ B))).Nonempty

/-- Definitional unfolding of `ProbabilityTheory.ModeMap.SatisfiesMP`. -/
theorem ModeMap.satisfiesMP_def.{u} (M : ModeMap.{u}) :
    M.SatisfiesMP ↔
      ∀ (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
        [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (A B : Set X), MeasurableSet A → MeasurableSet B →
        ∀ (hμA : 0 < μ A) (hμB : 0 < μ B), 0 < PaperLib.Metric.setDist A B →
        have : IsProbabilityMeasure (ProbabilityTheory.cond μ A) :=
          cond_isProbabilityMeasure (ne_of_gt hμA)
        have : IsProbabilityMeasure (ProbabilityTheory.cond μ B) :=
          cond_isProbabilityMeasure (ne_of_gt hμB)
        have : IsProbabilityMeasure (ProbabilityTheory.cond μ (A ∪ B)) :=
          cond_isProbabilityMeasure
            (ne_of_gt (lt_of_lt_of_le hμA (measure_mono Set.subset_union_left)))
        (M X (ProbabilityTheory.cond μ A)).Nonempty →
          (M X (ProbabilityTheory.cond μ B)).Nonempty →
          (M X (ProbabilityTheory.cond μ (A ∪ B))).Nonempty := Iff.rfl

/-- Equivalent mode maps satisfy LP together. -/
theorem ModeMap.Equiv.satisfiesLP_iff {M₁ M₂ : ModeMap.{0}} (h : M₁.Equiv M₂) :
    M₁.SatisfiesLP ↔ M₂.SatisfiesLP := by
  suffices ∀ {A B : ModeMap.{0}}, A.Equiv B → A.SatisfiesLP → B.SatisfiesLP from
    ⟨this h, this h.symm⟩
  intro A B hAB hA m μ _ ρ hρc hρn hμ
  rw [← hAB (EuclideanSpace ℝ (Fin m)) μ]
  exact hA m μ ρ hρc hρn hμ

/-- Equivalent mode maps satisfy AP together. -/
theorem ModeMap.Equiv.satisfiesAP_iff.{u} {M₁ M₂ : ModeMap.{u}} (h : M₁.Equiv M₂) :
    M₁.SatisfiesAP ↔ M₂.SatisfiesAP := by
  suffices ∀ {A B : ModeMap.{u}}, A.Equiv B → A.SatisfiesAP → B.SatisfiesAP from
    ⟨this h, this h.symm⟩
  intro A B hAB hA X _ _ _ _ K μ₀ _ _ x hx α₀ α hα₀ hα₀_lt hα hsum
  have hres := hA X K μ₀ x hx α₀ α hα₀ hα₀_lt hα hsum
  dsimp only at hres ⊢
  have : IsProbabilityMeasure (atomicMixture μ₀ x α₀ α) :=
    isProbabilityMeasure_atomicMixture μ₀ x α₀ α hα₀ hα hsum
  rw [← hAB X (atomicMixture μ₀ x α₀ α)]
  exact hres

/-- Equivalent mode maps satisfy CP together. -/
theorem ModeMap.Equiv.satisfiesCP_iff.{u} {M₁ M₂ : ModeMap.{u}} (h : M₁.Equiv M₂) :
    M₁.SatisfiesCP ↔ M₂.SatisfiesCP := by
  suffices ∀ {A B : ModeMap.{u}}, A.Equiv B → A.SatisfiesCP → B.SatisfiesCP from
    ⟨this h, this h.symm⟩
  intro A B hAB hA X _ _ _ _ _ _ _ μ _ α hα₀ hα₁ b hdist
  have hres := hA X μ α hα₀ hα₁ b hdist
  dsimp only at hres ⊢
  have : IsProbabilityMeasure (clonedMeasure μ α b) :=
    isProbabilityMeasure_clonedMeasure μ hα₀ hα₁ b
  rw [← hAB X (clonedMeasure μ α b), ← hAB X μ]
  exact hres

/-- Equivalent mode maps are meaningful together. -/
theorem ModeMap.Equiv.isMeaningful_iff {M₁ M₂ : ModeMap.{0}} (h : M₁.Equiv M₂) :
    M₁.IsMeaningful ↔ M₂.IsMeaningful := by
  simp only [ModeMap.isMeaningful_def, h.satisfiesLP_iff, h.satisfiesAP_iff, h.satisfiesCP_iff]

/-- Equivalent mode maps satisfy SP together. -/
theorem ModeMap.Equiv.satisfiesSP_iff.{u} {M₁ M₂ : ModeMap.{u}} (h : M₁.Equiv M₂) :
    M₁.SatisfiesSP ↔ M₂.SatisfiesSP := by
  suffices ∀ {A B : ModeMap.{u}}, A.Equiv B → A.SatisfiesSP → B.SatisfiesSP from
    ⟨this h, this h.symm⟩
  intro A B hAB hA X _ _ _ _ μ _
  rw [← hAB X μ]
  exact hA X μ

/-- Equivalent mode maps satisfy MP together. -/
theorem ModeMap.Equiv.satisfiesMP_iff.{u} {M₁ M₂ : ModeMap.{u}} (h : M₁.Equiv M₂) :
    M₁.SatisfiesMP ↔ M₂.SatisfiesMP := by
  suffices ∀ {A B : ModeMap.{u}}, A.Equiv B → A.SatisfiesMP → B.SatisfiesMP from
    ⟨this h, this h.symm⟩
  intro A B hAB hA X _ _ _ _ μ _ S T hS hT hμS hμT hdist
  have hres := hA X μ S T hS hT hμS hμT hdist
  dsimp only at hres ⊢
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ S) :=
    cond_isProbabilityMeasure (ne_of_gt hμS)
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ T) :=
    cond_isProbabilityMeasure (ne_of_gt hμT)
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ (S ∪ T)) :=
    cond_isProbabilityMeasure
      (ne_of_gt (lt_of_lt_of_le hμS (measure_mono Set.subset_union_left)))
  rw [← hAB X (ProbabilityTheory.cond μ S), ← hAB X (ProbabilityTheory.cond μ T),
    ← hAB X (ProbabilityTheory.cond μ (S ∪ T))]
  exact hres

end ModeMapAxioms

section ElementaryModeMaps

/-- The trivial mode map assigning the empty set to every probability measure. -/
def emptyModeMap.{u} : ModeMap.{u} := fun _ _ _ _ _ _ _ ↦ ∅

/-- Evaluation of `emptyModeMap`. -/
@[simp]
theorem emptyModeMap_apply.{u} (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    emptyModeMap X μ = ∅ := by
  rw [emptyModeMap]

/-- `emptyModeMap` vacuously satisfies the cloning property CP. -/
theorem emptyModeMap_satisfiesCP.{u} : emptyModeMap.{u}.SatisfiesCP := by
  intro X _ _ _ _ _ _ _ μ _ α hα₀ hα₁ b _
  dsimp only
  have : IsProbabilityMeasure (clonedMeasure μ α b) :=
    isProbabilityMeasure_clonedMeasure μ hα₀ hα₁ b
  simp only [emptyModeMap_apply]
  split_ifs <;> simp

/-- `emptyModeMap` vacuously satisfies the support property SP. -/
theorem emptyModeMap_satisfiesSP.{u} : emptyModeMap.{u}.SatisfiesSP :=
  fun _ _ _ _ _ _ _ ↦ Set.empty_subset _

/-- `emptyModeMap` fails the atomic property AP. -/
theorem emptyModeMap_not_satisfiesAP : ¬ emptyModeMap.{0}.SatisfiesAP := by
  intro hAP
  have : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have h := hAP ℝ 1 (gaussianReal 0 1) (fun _ ↦ (0 : ℝ))
    (fun i j _ ↦ Subsingleton.elim i j) 0 (fun _ ↦ (1 : ℝ))
    le_rfl zero_lt_one (fun _ ↦ zero_le_one) (by simp)
  dsimp only at h
  rw [emptyModeMap_apply] at h
  have h0 : (0 : ℝ) ∈ {u : ℝ | ∃ _ : Fin 1, u = 0 ∧ ∀ _ : Fin 1, (1 : ℝ) ≤ 1} :=
    ⟨0, rfl, fun _ ↦ le_rfl⟩
  rw [← h] at h0
  exact h0

/-- `emptyModeMap` fails the Lebesgue property LP. -/
theorem emptyModeMap_not_satisfiesLP : ¬ emptyModeMap.{0}.SatisfiesLP := by
  intro hLP
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ gaussianPDFReal 0 1 (x 0)
  have hρ_cont : Continuous ρ := by
    have hpdf : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
    exact hpdf.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    have hdens : ∀ x, ENNReal.ofReal (ρ x) = gaussianPDF 0 1 (e x) := fun x ↦ by
      simp [ρ, e, gaussianPDF]
    rw [show μ Set.univ = ∫⁻ x, ENNReal.ofReal (ρ x) ∂volume from by
      simp [μ, withDensity_apply _ MeasurableSet.univ]]
    simp_rw [hdens]
    rw [hmp.lintegral_comp (measurable_gaussianPDF 0 1)]
    exact lintegral_gaussianPDF_eq_one 0 one_ne_zero⟩
  have h := hLP 1 μ ρ hρ_cont (fun x ↦ gaussianPDFReal_nonneg 0 1 (x 0)) rfl
  rw [emptyModeMap_apply] at h
  have hmax : (0 : EuclideanSpace ℝ (Fin 1)) ∈ {x | IsMaxOn ρ Set.univ x} := by
    intro x _
    simp only [ρ, gaussianPDFReal_def, PiLp.zero_apply, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
    have hexp : Real.exp (-(x 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; push_cast; nlinarith [sq_nonneg (x 0)]
    have hpos : 0 ≤ (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ := by positivity
    simpa using mul_le_mul_of_nonneg_left hexp hpos
  rw [← h] at hmax
  exact hmax

/-- The fixed-radius mode map at radius `r`: points maximizing the `r`-ball probability mass. -/
noncomputable def fixedRadiusModeMap.{u} (r : ℝ) : ModeMap.{u} :=
  fun X _ _ _ _ μ _ ↦ {u : X | μ (Metric.ball u r) = supBallMass μ r}

/-- Membership characterization for `fixedRadiusModeMap`. -/
@[simp]
theorem mem_fixedRadiusModeMap_iff.{u} (r : ℝ) (X : Type u) [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (u : X) :
    u ∈ fixedRadiusModeMap r X μ ↔ μ (Metric.ball u r) = supBallMass μ r := by
  rw [fixedRadiusModeMap]; rfl

/-- For every `r > 0`, `fixedRadiusModeMap r` fails the atomic property AP (witnessed by
`(1/2) δ_{-2r/3} + (1/2) δ_{2r/3}` on `ℝ`). -/
theorem fixedRadiusModeMap_not_satisfiesAP {r : ℝ} (hr : 0 < r) :
    ¬ (fixedRadiusModeMap.{0} r).SatisfiesAP := by
  intro hAP
  have : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  let x : Fin 2 → ℝ := ![-2 * r / 3, 2 * r / 3]
  let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> linarith
  have hα_nonneg : ∀ k : Fin 2, 0 ≤ α k := fun k ↦ by fin_cases k <;> simp [α]
  have hsum : (0 : ℝ) + ∑ k : Fin 2, α k = 1 := by simp [α, Fin.sum_univ_two]; norm_num
  have h := hAP ℝ 2 (gaussianReal 0 1) x hx_inj 0 α le_rfl zero_lt_one hα_nonneg hsum
  dsimp only at h
  let μ := atomicMixture (gaussianReal 0 1) x 0 α
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_atomicMixture (gaussianReal 0 1) x 0 α le_rfl hα_nonneg hsum
  have hball0 : μ (Metric.ball (0 : ℝ) r) = 1 := by
    rw [atomicMixture_apply, ENNReal.ofReal_zero, zero_mul, zero_add, Fin.sum_univ_two]
    have hmem0 : x 0 ∈ Metric.ball (0 : ℝ) r := by
      simp only [x, Matrix.cons_val_zero, Metric.mem_ball, Real.dist_eq, sub_zero]
      rw [abs_of_neg (by linarith)]; linarith
    have hmem1 : x 1 ∈ Metric.ball (0 : ℝ) r := by
      simp only [x, Matrix.cons_val_one, Matrix.cons_val_fin_one, Metric.mem_ball, Real.dist_eq,
        sub_zero]
      rw [abs_of_pos (by linarith)]; linarith
    rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      Set.indicator_of_mem hmem0, Set.indicator_of_mem hmem1]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hsup : supBallMass μ r = 1 :=
    le_antisymm (supBallMass_le_one μ r) (hball0 ▸ measure_ball_le_supBallMass μ 0 r)
  have h0_mem : (0 : ℝ) ∈ fixedRadiusModeMap r ℝ μ := by
    rw [mem_fixedRadiusModeMap_iff, hball0, hsup]
  rw [h] at h0_mem
  rcases h0_mem with ⟨k, hk, _⟩
  fin_cases k <;> simp [x] at hk <;> linarith

/-- For every `r > 0`, `fixedRadiusModeMap r` fails the cloning property CP (witnessed by
`(3/4) δ_0 + (1/4) δ_{3r/2}` on `ℝ`). -/
theorem fixedRadiusModeMap_not_satisfiesCP {r : ℝ} (hr : 0 < r) :
    ¬ (fixedRadiusModeMap.{0} r).SatisfiesCP := by
  intro hCP
  let μ : Measure ℝ := Measure.dirac (0 : ℝ)
  let b : ℝ := 3 * r / 2
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hsupp : μ.support = {0} := by simp [μ, Measure.support_dirac]
  have hdist : 0 < PaperLib.Metric.setDist μ.support ((fun x ↦ x + b) '' μ.support) := by
    rw [hsupp, Set.image_singleton, zero_add, PaperLib.Metric.setDist_singleton_left,
      Metric.infDist_singleton, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hb_pos]
    exact hb_pos
  have h := hCP ℝ μ (3 / 4 : ℝ) (by norm_num) (by norm_num) b hdist
  dsimp only at h
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd (by norm_num : (1 / 2 : ℝ) < 3 / 4) hn] at h
  let ν := clonedMeasure μ (3 / 4 : ℝ) b
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_clonedMeasure μ (by norm_num) (by norm_num) b
  have h0_in_μ : (0 : ℝ) ∈ fixedRadiusModeMap r ℝ μ := by
    have hball : μ (Metric.ball (0 : ℝ) r) = 1 := by
      rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
        Set.indicator_of_mem (Metric.mem_ball_self hr)]; simp
    rw [mem_fixedRadiusModeMap_iff, hball,
      le_antisymm (supBallMass_le_one μ r) (hball ▸ measure_ball_le_supBallMass μ 0 r)]
  have h0_in_ν : (0 : ℝ) ∈ fixedRadiusModeMap r ℝ ν := h ▸ h0_in_μ
  rw [mem_fixedRadiusModeMap_iff] at h0_in_ν
  have hν_mid : ν (Metric.ball (3 * r / 4 : ℝ) r) = 1 := by
    rw [clonedMeasure_apply_ball]
    have h1 : (0 : ℝ) ∈ Metric.ball (3 * r / 4 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith
    have h2 : (0 : ℝ) ∈ Metric.ball (3 * r / 4 - b) r := by
      rw [Metric.mem_ball, Real.dist_eq]; simp only [b]
      rw [show (0 : ℝ) - (3 * r / 4 - 3 * r / 2) = 3 * r / 4 by ring, abs_of_pos (by linarith)]
      linarith
    rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    simp only [Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hsup_ν : supBallMass ν r = 1 :=
    le_antisymm (supBallMass_le_one ν r) (hν_mid ▸ measure_ball_le_supBallMass ν (3 * r / 4) r)
  have hν_zero : ν (Metric.ball (0 : ℝ) r) = ENNReal.ofReal (3 / 4 : ℝ) := by
    rw [clonedMeasure_apply_ball]
    have h2 : (0 : ℝ) ∉ Metric.ball ((0 : ℝ) - b) r := by
      rw [Metric.mem_ball, Real.dist_eq]; simp only [b, zero_sub, sub_neg_eq_add, zero_add]
      rw [abs_of_pos (by linarith)]; linarith
    rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      Set.indicator_of_mem (Metric.mem_ball_self hr), Set.indicator_of_notMem h2]; simp
  rw [hν_zero, hsup_ν, ← ENNReal.ofReal_one] at h0_in_ν
  have heq : (3 / 4 : ℝ) = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h0_in_ν
  norm_num at heq

/-- For every `r > 0`, `fixedRadiusModeMap r` fails the Lebesgue property LP (witnessed by a
symmetric bimodal continuous tent density on `ℝ` supported in `(-r, r)` and vanishing at `0`). -/
theorem fixedRadiusModeMap_not_satisfiesLP {r : ℝ} (hr : 0 < r) :
    ¬ (fixedRadiusModeMap.{0} r).SatisfiesLP := by
  intro hLP
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  let f : ℝ → ℝ := fun t ↦ max (r / 4 - |t + r / 2|) 0 + max (r / 4 - |t - r / 2|) 0
  have hf_cont : Continuous f := by fun_prop
  have hf_nonneg : ∀ t, 0 ≤ f t := fun t ↦ add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hf_zero_out : ∀ t, r ≤ |t| → f t = 0 := by
    intro t ht
    have h1 : r / 4 - |t + r / 2| ≤ 0 := by
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at ht; rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg ht0] at ht; rw [abs_of_neg (by linarith)]; linarith
    have h2 : r / 4 - |t - r / 2| ≤ 0 := by
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at ht; rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg ht0] at ht; rw [abs_of_neg (by linarith)]; linarith
    simp [f, max_eq_right h1, max_eq_right h2]
  have hf_le : ∀ t, f t ≤ r / 2 := by
    intro t
    have h1 : max (r / 4 - |t + r / 2|) 0 ≤ r / 4 :=
      max_le (by linarith [abs_nonneg (t + r / 2)]) (by linarith)
    have h2 : max (r / 4 - |t - r / 2|) 0 ≤ r / 4 :=
      max_le (by linarith [abs_nonneg (t - r / 2)]) (by linarith)
    dsimp only [f]; linarith
  have hf_half : f (r / 2) = r / 4 := by
    dsimp only [f]
    rw [show r / 2 + r / 2 = r by ring, abs_of_pos hr, sub_self, abs_zero, sub_zero,
      max_eq_right (by linarith), max_eq_left (by linarith), zero_add]
  have hf_zero : f 0 = 0 := by
    dsimp only [f]
    rw [zero_add, zero_sub, abs_neg, abs_of_pos (by linarith), max_eq_right (by linarith), add_zero]
  set Z : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (f t) ∂volume
  have hZ_pos : 0 < Z := by
    refine pos_iff_ne_zero.mpr fun hZ0 ↦ ?_
    have hne : ENNReal.ofReal (f (r / 2)) ≠ 0 := by
      rw [hf_half]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hcont : Continuous (fun t ↦ ENNReal.ofReal (f t)) :=
      ENNReal.continuous_ofReal.comp hf_cont
    have hopen : IsOpen {t : ℝ | ENNReal.ofReal (f t) ≠ 0} :=
      isOpen_ne_fun hcont continuous_const
    have hae : (fun t ↦ ENNReal.ofReal (f t)) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff hcont.measurable).mp hZ0
    have hnull : volume {t : ℝ | ENNReal.ofReal (f t) ≠ 0} = 0 := ae_iff.mp hae
    exact (hopen.measure_pos volume ⟨r / 2, hne⟩).ne' hnull
  have hZ_ne_top : Z ≠ ⊤ := by
    have hle : Z ≤ ∫⁻ t,
        (Metric.ball (0 : ℝ) r).indicator (fun _ ↦ ENNReal.ofReal (r / 2)) t ∂volume := by
      refine lintegral_mono fun t ↦ ?_
      by_cases ht : t ∈ Metric.ball (0 : ℝ) r
      · rw [Set.indicator_of_mem ht]; exact ENNReal.ofReal_le_ofReal (hf_le t)
      · rw [Set.indicator_of_notMem ht]
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt] at ht
        rw [hf_zero_out t ht, ENNReal.ofReal_zero]
    refine ne_top_of_le_ne_top ?_ hle
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_ball]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hZ_toReal_pos : 0 < Z.toReal := ENNReal.toReal_pos hZ_pos.ne' hZ_ne_top
  let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Z.toReal⁻¹ * f (x 0)
  have hρ_cont : Continuous ρ :=
    continuous_const.mul (hf_cont.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0))
  have hρ_nonneg : ∀ x, 0 ≤ ρ x :=
    fun x ↦ mul_nonneg (inv_nonneg.mpr hZ_toReal_pos.le) (hf_nonneg _)
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have hdens : ∀ x, ENNReal.ofReal (ρ x) = Z⁻¹ * ENNReal.ofReal (f (e x)) := fun x ↦ by
    dsimp only [ρ, e]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hZ_toReal_pos.le),
      ENNReal.ofReal_inv_of_pos hZ_toReal_pos, ENNReal.ofReal_toReal hZ_ne_top]
    rfl
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    have hmeas_f : Measurable (fun t : ℝ ↦ ENNReal.ofReal (f t)) :=
      ENNReal.continuous_ofReal.measurable.comp hf_cont.measurable
    rw [show μ Set.univ = ∫⁻ x, ENNReal.ofReal (ρ x) ∂volume from by
      simp [μ, withDensity_apply _ MeasurableSet.univ]]
    simp_rw [hdens]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hZ_pos.ne'), hmp.lintegral_comp hmeas_f]
    exact ENNReal.inv_mul_cancel hZ_pos.ne' hZ_ne_top⟩
  have hball_eq_one : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r) = 1 := by
    have hcompl : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)ᶜ = 0 := by
      rw [withDensity_apply _ Metric.isOpen_ball.measurableSet.compl]
      refine setLIntegral_eq_zero Metric.isOpen_ball.measurableSet.compl fun x hx ↦ ?_
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
      have habs : r ≤ |x 0| := by
        simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hx
      simp [ρ, hf_zero_out (x 0) habs]
    have hadd := measure_add_measure_compl (μ := μ)
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r) Metric.isOpen_ball.measurableSet
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have hsup : supBallMass μ r = 1 :=
    le_antisymm (supBallMass_le_one μ r) (hball_eq_one ▸ measure_ball_le_supBallMass μ 0 r)
  have h0_mem :
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ fixedRadiusModeMap r (EuclideanSpace ℝ (Fin 1)) μ := by
    rw [mem_fixedRadiusModeMap_iff, hball_eq_one, hsup]
  have h := hLP 1 μ ρ hρ_cont hρ_nonneg rfl
  rw [h] at h0_mem
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ r / 2)
  have hle_max : ρ x₁ ≤ ρ 0 := h0_mem (Set.mem_univ x₁)
  have hρ0 : ρ 0 = 0 := by simp [ρ, hf_zero]
  have hρ1 : 0 < ρ x₁ := by
    dsimp only [ρ, x₁]
    simp only [hf_half]
    positivity
  linarith

end ElementaryModeMaps

section ClassicalSmallBallPredicates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A point `u` is a strong mode of `μ` if for every positive null sequence `(rₙ)`,
`liminf_{n → ∞} μ(B_{rₙ}(u)) / M_{rₙ}^μ ≥ 1`. -/
def IsStrongMode (μ : Measure X) (u : X) : Prop :=
  ∀ r : ℕ → ℝ, IsNullSeq r → 1 ≤ Filter.liminf (fun n ↦ supBallMassRatio μ u (r n)) atTop

/-- Definitional unfolding of `ProbabilityTheory.IsStrongMode`. -/
theorem isStrongMode_def (μ : Measure X) (u : X) :
    IsStrongMode μ u ↔
      ∀ r : ℕ → ℝ, IsNullSeq r →
        1 ≤ Filter.liminf (fun n ↦ supBallMassRatio μ u (r n)) atTop := Iff.rfl

/-- Characterization of `IsStrongMode` via the continuous right-hand `liminf` as `r → 0⁺`. -/
theorem isStrongMode_iff_nhdsWithin (μ : Measure X) (u : X) :
    IsStrongMode μ u ↔ 1 ≤ Filter.liminf (fun r ↦ supBallMassRatio μ u r) (𝓝[>] (0 : ℝ)) :=
  (one_le_liminf_nhdsWithin_Ioi_iff_forall_isNullSeq (fun r ↦ supBallMassRatio μ u r)).symm

/-- A point `u` is a weak mode of `μ` if for every positive null sequence `(rₙ)` and every `v ≠ u`,
`liminf_{n → ∞} μ(B_{rₙ}(u)) / μ(B_{rₙ}(v)) ≥ 1`. -/
def IsWeakMode (μ : Measure X) (u : X) : Prop :=
  ∀ r : ℕ → ℝ, IsNullSeq r → ∀ v : X, v ≠ u →
    1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ u v (r n)) atTop

/-- Definitional unfolding of `ProbabilityTheory.IsWeakMode`. -/
theorem isWeakMode_def (μ : Measure X) (u : X) :
    IsWeakMode μ u ↔
      ∀ r : ℕ → ℝ, IsNullSeq r → ∀ v : X, v ≠ u →
        1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ u v (r n)) atTop := Iff.rfl

/-- Characterization of `IsWeakMode` via the continuous right-hand `liminf` as `r → 0⁺`. -/
theorem isWeakMode_iff_nhdsWithin (μ : Measure X) (u : X) :
    IsWeakMode μ u ↔
      ∀ v : X, v ≠ u → 1 ≤ Filter.liminf (fun r ↦ ballMassRatio μ u v r) (𝓝[>] (0 : ℝ)) :=
  ⟨fun h v hv ↦ (one_le_liminf_nhdsWithin_Ioi_iff_forall_isNullSeq _).mpr fun r hr ↦ h r hr v hv,
    fun h r hr v hv ↦ (one_le_liminf_nhdsWithin_Ioi_iff_forall_isNullSeq _).mp (h v hv) r hr⟩

/-- A point `u` is a generalized strong mode of `μ` if for every positive null sequence `(rₙ)`
there exists `uSeq → u` with `liminf_{n → ∞} μ(B_{rₙ}(uSeq n)) / M_{rₙ}^μ ≥ 1`. -/
def IsGenStrongMode (μ : Measure X) (u : X) : Prop :=
  ∀ r : ℕ → ℝ, IsNullSeq r → ∃ uSeq : ℕ → X, IsApproxSeq u uSeq ∧
    1 ≤ Filter.liminf (fun n ↦ supBallMassRatio μ (uSeq n) (r n)) atTop

/-- Definitional unfolding of `ProbabilityTheory.IsGenStrongMode`. -/
theorem isGenStrongMode_def (μ : Measure X) (u : X) :
    IsGenStrongMode μ u ↔
      ∀ r : ℕ → ℝ, IsNullSeq r → ∃ uSeq : ℕ → X, IsApproxSeq u uSeq ∧
        1 ≤ Filter.liminf (fun n ↦ supBallMassRatio μ (uSeq n) (r n)) atTop := Iff.rfl

end ClassicalSmallBallPredicates

section ClassicalSmallBallModeMaps

/-- The strong small-ball mode map. -/
def strongModeMap.{u} : ModeMap.{u} := fun X _ _ _ _ μ _ ↦ {u : X | IsStrongMode μ u}

/-- The weak small-ball mode map. -/
def weakModeMap.{u} : ModeMap.{u} := fun X _ _ _ _ μ _ ↦ {u : X | IsWeakMode μ u}

/-- The generalized strong small-ball mode map. -/
def genStrongModeMap.{u} : ModeMap.{u} := fun X _ _ _ _ μ _ ↦ {u : X | IsGenStrongMode μ u}

/-- Membership characterization for `strongModeMap`. -/
@[simp]
theorem mem_strongModeMap_iff.{u} (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (u : X) :
    u ∈ strongModeMap X μ ↔ IsStrongMode μ u := by
  rw [strongModeMap]; rfl

/-- Membership characterization for `weakModeMap`. -/
@[simp]
theorem mem_weakModeMap_iff.{u} (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (u : X) :
    u ∈ weakModeMap X μ ↔ IsWeakMode μ u := by
  rw [weakModeMap]; rfl

/-- Membership characterization for `genStrongModeMap`. -/
@[simp]
theorem mem_genStrongModeMap_iff.{u} (X : Type u) [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (u : X) :
    u ∈ genStrongModeMap X μ ↔ IsGenStrongMode μ u := by
  rw [genStrongModeMap]; rfl

/-- Every strong mode is a weak mode. -/
theorem strongModeMap_implies_weakModeMap.{u} : strongModeMap.{u}.Implies weakModeMap.{u} := by
  intro X _ _ _ _ μ _ u hu r hr v _
  exact (hu r hr).trans (Filter.liminf_le_liminf
    (Eventually.of_forall fun n ↦ supBallMassRatio_le_ballMassRatio μ u v (r n)))

/-- Every strong mode is a generalized strong mode (via the constant approximating sequence). -/
theorem strongModeMap_implies_genStrongModeMap.{u} :
    strongModeMap.{u}.Implies genStrongModeMap.{u} :=
  fun _ _ _ _ _ _ _ u hu r hr ↦ ⟨fun _ ↦ u, isApproxSeq_const u, hu r hr⟩

/-- Concrete witness: `0` is a strong mode of the Dirac measure `δ₀` on `ℝ`. -/
theorem zero_mem_strongModeMap_dirac_zero :
    (0 : ℝ) ∈ strongModeMap ℝ (Measure.dirac (0 : ℝ)) := by
  rw [mem_strongModeMap_iff]
  intro r hr
  have heq : (fun n ↦ supBallMassRatio (Measure.dirac (0 : ℝ)) 0 (r n)) = fun _ ↦ (1 : ℝ≥0∞) := by
    ext n
    have h0 : Measure.dirac (0 : ℝ) (Metric.ball 0 (r n)) = 1 := by
      rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
        Set.indicator_of_mem (Metric.mem_ball_self (hr.pos n))]; simp
    have hsup : supBallMass (Measure.dirac (0 : ℝ)) (r n) = 1 :=
      le_antisymm (supBallMass_le_one _ (r n)) (h0 ▸ measure_ball_le_supBallMass _ 0 (r n))
    rw [supBallMassRatio_eq_div (by simp [hsup]), h0, hsup, div_one]
  rw [heq, Filter.liminf_const]

end ClassicalSmallBallModeMaps

end

end ProbabilityTheory
