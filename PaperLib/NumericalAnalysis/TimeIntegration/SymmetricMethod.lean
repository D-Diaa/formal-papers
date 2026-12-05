module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Symmetric One-Step Methods, Adjoints, and Even-Order Theorem

Implicit one-step relations, relational and functional adjoints, symmetric one-step methods, the
Hairer–Lubich–Wanner even-order theorem for symmetric methods, smooth `ContDiff` specializations,
second-order global convergence via
`RungeKutta.norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope`, and non-vacuity and sharpness
witnesses on the linear exponential ODE `y' = y`.

## Main declarations

- `NumericalAnalysis.StepRelation`, `NumericalAnalysis.adjointStepRel`,
  `NumericalAnalysis.IsSymmetricStepRelation`,
  `NumericalAnalysis.isSymmetricStepRelation_iff_adjointStepRel_eq`,
  `NumericalAnalysis.isSymmetricStepRelation_of_residual_eq`,
  `NumericalAnalysis.isSymmetricStepRelation_of_residual_neg`.
- `NumericalAnalysis.IsAdjointMethod`, `NumericalAnalysis.IsSymmetricMethod`,
  `NumericalAnalysis.IsGlobalAdjointMethod`, `NumericalAnalysis.IsGlobalSymmetricMethod`,
  `NumericalAnalysis.isSymmetricMethod_iff_isAdjointMethod_self`,
  `NumericalAnalysis.isGlobalAdjointMethod_comp`,
  `NumericalAnalysis.isGlobalSymmetricMethod_comp_adjoint_left`,
  `NumericalAnalysis.isAdjointMethod_of_stepRel`,
  `NumericalAnalysis.isSymmetricMethod_of_isSymmetricStepRelation`,
  `NumericalAnalysis.isGlobalSymmetricMethod_of_isSymmetricStepRelation`,
  `NumericalAnalysis.exists_pos_isSymmetricMethod_of_isSymmetricStepRelation`.
- `NumericalAnalysis.even_order_of_isSymmetricMethod`,
  `NumericalAnalysis.isLittleO_localTruncationDefect_of_isSymmetricMethod`,
  `NumericalAnalysis.even_order_of_isSymmetricMethod_increment`,
  `NumericalAnalysis.even_order_of_isSymmetricMethod_of_hasLipschitzIncrement`.
- `NumericalAnalysis.exists_lipschitz_increment_of_contDiffAt`,
  `NumericalAnalysis.hasLocalOrder_even_of_contDiffAt_isSymmetricMethod`,
  `NumericalAnalysis.hasLocalOrder_even_of_contDiff_isSymmetricMethod`,
  `NumericalAnalysis.order_two_of_isSymmetricMethod_order_one`,
  `NumericalAnalysis.order_two_of_contDiff_isSymmetricMethod_order_one`.
- `NumericalAnalysis.norm_iterate_sub_flowOfLipschitz_le_of_isSymmetricMethod`,
  `NumericalAnalysis.exists_global_order_two_of_isSymmetricMethod`.
- `NumericalAnalysis.cayleyStep`, `NumericalAnalysis.linearExpStepRel`,
  `NumericalAnalysis.isSymmetricMethod_cayleyStep`,
  `NumericalAnalysis.cayleyStep_local_order_three`,
  `NumericalAnalysis.cayleyStep_global_order_two`,
  `NumericalAnalysis.cayleyStep_third_deriv_ne_zero`,
  `NumericalAnalysis.forwardEulerStep_id_consistent_order_one`,
  `NumericalAnalysis.not_isSymmetricMethod_forwardEulerStep_id`,
  `NumericalAnalysis.forwardEulerStep_id_second_deriv_ne_zero`,
  `NumericalAnalysis.forwardEulerStep_id_not_local_order_three`.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics NNReal

namespace NumericalAnalysis

/-! ### 1. Implicit Step Relations and Functional Adjoints -/

section StepRelations
variable {E : Type*}

/-- An implicit one-step relation `R τ y₁ y₀` relating step size `τ : ℝ`, target state `y₁ : E`,
and initial state `y₀ : E`. -/
abbrev StepRelation (E : Type*) : Type _ := ℝ → E → E → Prop

/-- The relational adjoint `R^* τ y₁ y₀ := R (-τ) y₀ y₁` of an implicit step relation `R`. -/
def adjointStepRel (R : StepRelation E) (τ : ℝ) (y₁ y₀ : E) : Prop := R (-τ) y₀ y₁

/-- Definitional unfolding of `adjointStepRel`. -/
lemma adjointStepRel_def (R : StepRelation E) :
    adjointStepRel R = fun τ y₁ y₀ ↦ R (-τ) y₀ y₁ := rfl

/-- Characterization of `adjointStepRel` via reversed step size and swapped states. -/
@[simp, grind =] lemma adjointStepRel_iff {R : StepRelation E} {τ : ℝ} {y₁ y₀ : E} :
    adjointStepRel R τ y₁ y₀ ↔ R (-τ) y₀ y₁ := Iff.rfl

/-- Taking the relational adjoint twice recovers the original step relation. -/
theorem adjointStepRel_adjointStepRel (R : StepRelation E) :
    adjointStepRel (adjointStepRel R) = R := by funext τ y₁ y₀; simp

/-- A step relation `R` is symmetric if `R τ y₁ y₀ ↔ R (-τ) y₀ y₁` for all `τ, y₁, y₀`. -/
def IsSymmetricStepRelation (R : StepRelation E) : Prop :=
  ∀ τ y₁ y₀, R τ y₁ y₀ ↔ R (-τ) y₀ y₁

/-- Definitional unfolding of `IsSymmetricStepRelation`. -/
lemma isSymmetricStepRelation_def (R : StepRelation E) :
    IsSymmetricStepRelation R = ∀ τ y₁ y₀, R τ y₁ y₀ ↔ R (-τ) y₀ y₁ := rfl

/-- Characterization of `IsSymmetricStepRelation`. -/
@[simp, grind =] lemma isSymmetricStepRelation_iff {R : StepRelation E} :
    IsSymmetricStepRelation R ↔ ∀ τ y₁ y₀, R τ y₁ y₀ ↔ R (-τ) y₀ y₁ := Iff.rfl

/-- A step relation is symmetric if and only if it equals its relational adjoint. -/
theorem isSymmetricStepRelation_iff_adjointStepRel_eq {R : StepRelation E} :
    IsSymmetricStepRelation R ↔ adjointStepRel R = R := by
  refine ⟨fun hR ↦ funext fun τ ↦ funext fun y₁ ↦ funext fun y₀ ↦
    propext (hR τ y₁ y₀).symm, fun hR τ y₁ y₀ ↦ ?_⟩
  simpa [adjointStepRel_iff] using (congrFun (congrFun (congrFun hR τ) y₁) y₀).symm

/-- A symmetric step relation equals its relational adjoint. -/
theorem IsSymmetricStepRelation.adjointStepRel_eq {R : StepRelation E}
    (hR : IsSymmetricStepRelation R) :
    adjointStepRel R = R := isSymmetricStepRelation_iff_adjointStepRel_eq.mp hR

/-- Forward-to-backward transfer along a symmetric step relation. -/
theorem IsSymmetricStepRelation.symm {R : StepRelation E} (hR : IsSymmetricStepRelation R)
    {τ : ℝ} {y₁ y₀ : E} (h : R τ y₁ y₀) : R (-τ) y₀ y₁ := (hR τ y₁ y₀).mp h

/-- Symmetry of a step relation is preserved by taking its relational adjoint. -/
theorem isSymmetricStepRelation_adjointStepRel_iff {R : StepRelation E} :
    IsSymmetricStepRelation (adjointStepRel R) ↔ IsSymmetricStepRelation R := by
  simp only [isSymmetricStepRelation_iff_adjointStepRel_eq, adjointStepRel_adjointStepRel]
  exact ⟨Eq.symm, Eq.symm⟩

/-- An implicit residual equation `F τ y₁ y₀ = 0` is symmetric whenever `F (-τ) y₀ y₁ = F τ y₁ y₀`
for all `τ, y₁, y₀`. -/
theorem isSymmetricStepRelation_of_residual_eq {W : Type*} [Zero W] (F : ℝ → E → E → W)
    (hF : ∀ τ y₁ y₀, F (-τ) y₀ y₁ = F τ y₁ y₀) :
    IsSymmetricStepRelation (fun τ y₁ y₀ ↦ F τ y₁ y₀ = 0) := fun τ y₁ y₀ ↦ by
  dsimp only; rw [hF]

/-- An implicit residual equation `F τ y₁ y₀ = 0` is symmetric whenever `F (-τ) y₀ y₁ = -F τ y₁ y₀`
for all `τ, y₁, y₀`. -/
theorem isSymmetricStepRelation_of_residual_neg {W : Type*} [AddGroup W] (F : ℝ → E → E → W)
    (hF : ∀ τ y₁ y₀, F (-τ) y₀ y₁ = -F τ y₁ y₀) :
    IsSymmetricStepRelation (fun τ y₁ y₀ ↦ F τ y₁ y₀ = 0) := fun τ y₁ y₀ ↦ by
  dsimp only; rw [hF, neg_eq_zero]

/-- Two functional one-step methods `Φ, ΦStar : ℝ → E → E` are local adjoints on `U` for
`|τ| < τ₀` if `Φ (-τ) (ΦStar τ y) = y` and `ΦStar (-τ) (Φ τ y) = y` for all `|τ| < τ₀` and
`y ∈ U`. -/
def IsAdjointMethod (Φ ΦStar : ℝ → E → E) (U : Set E) (τ₀ : ℝ) : Prop :=
  ∀ τ, |τ| < τ₀ → ∀ y ∈ U, Φ (-τ) (ΦStar τ y) = y ∧ ΦStar (-τ) (Φ τ y) = y

/-- Definitional unfolding of `IsAdjointMethod`. -/
lemma isAdjointMethod_def (Φ ΦStar : ℝ → E → E) (U : Set E) (τ₀ : ℝ) :
    IsAdjointMethod Φ ΦStar U τ₀ =
      ∀ τ, |τ| < τ₀ → ∀ y ∈ U, Φ (-τ) (ΦStar τ y) = y ∧ ΦStar (-τ) (Φ τ y) = y := rfl

/-- Characterization of `IsAdjointMethod`. -/
@[simp, grind =] lemma isAdjointMethod_iff {Φ ΦStar : ℝ → E → E} {U : Set E} {τ₀ : ℝ} :
    IsAdjointMethod Φ ΦStar U τ₀ ↔
      ∀ τ, |τ| < τ₀ → ∀ y ∈ U, Φ (-τ) (ΦStar τ y) = y ∧ ΦStar (-τ) (Φ τ y) = y := Iff.rfl

/-- Local adjointness is symmetric between `Φ` and `ΦStar`. -/
theorem isAdjointMethod_symm {Φ ΦStar : ℝ → E → E} {U : Set E} {τ₀ : ℝ} :
    IsAdjointMethod Φ ΦStar U τ₀ ↔ IsAdjointMethod ΦStar Φ U τ₀ := by
  simp [isAdjointMethod_iff, and_comm]

/-- Symmetry transfer for `IsAdjointMethod`. -/
theorem IsAdjointMethod.symm {Φ ΦStar : ℝ → E → E} {U : Set E} {τ₀ : ℝ}
    (h : IsAdjointMethod Φ ΦStar U τ₀) : IsAdjointMethod ΦStar Φ U τ₀ :=
  isAdjointMethod_symm.mp h

/-- Monotonicity of `IsAdjointMethod` under shrinking the spatial domain and step bound. -/
theorem IsAdjointMethod.mono {Φ ΦStar : ℝ → E → E} {U U' : Set E} {τ₀ τ₁ : ℝ}
    (h : IsAdjointMethod Φ ΦStar U τ₀) (hU : U' ⊆ U) (hτ : τ₁ ≤ τ₀) :
    IsAdjointMethod Φ ΦStar U' τ₁ := fun τ hτ₁ y hy ↦ h τ (lt_of_lt_of_le hτ₁ hτ) y (hU hy)

/-- A one-step method `Φ : ℝ → E → E` is symmetric on `U` for `|τ| < τ₀` if
`Φ (-τ) (Φ τ y) = y` for every `|τ| < τ₀` and `y ∈ U`. -/
def IsSymmetricMethod (Φ : ℝ → E → E) (U : Set E) (τ₀ : ℝ) : Prop :=
  ∀ τ, |τ| < τ₀ → ∀ y ∈ U, Φ (-τ) (Φ τ y) = y

/-- Definitional unfolding of `IsSymmetricMethod`. -/
lemma isSymmetricMethod_def (Φ : ℝ → E → E) (U : Set E) (τ₀ : ℝ) :
    IsSymmetricMethod Φ U τ₀ = ∀ τ, |τ| < τ₀ → ∀ y ∈ U, Φ (-τ) (Φ τ y) = y := rfl

/-- Characterization of `IsSymmetricMethod`. -/
@[simp, grind =] lemma isSymmetricMethod_iff {Φ : ℝ → E → E} {U : Set E} {τ₀ : ℝ} :
    IsSymmetricMethod Φ U τ₀ ↔ ∀ τ, |τ| < τ₀ → ∀ y ∈ U, Φ (-τ) (Φ τ y) = y := Iff.rfl

/-- A one-step method is symmetric on `(U, τ₀)` if and only if it is self-adjoint on `(U, τ₀)`. -/
theorem isSymmetricMethod_iff_isAdjointMethod_self {Φ : ℝ → E → E} {U : Set E} {τ₀ : ℝ} :
    IsSymmetricMethod Φ U τ₀ ↔ IsAdjointMethod Φ Φ U τ₀ := by
  simp [isSymmetricMethod_iff, isAdjointMethod_iff]

/-- Monotonicity of `IsSymmetricMethod` under shrinking the spatial domain and step bound. -/
theorem IsSymmetricMethod.mono {Φ : ℝ → E → E} {U U' : Set E} {τ₀ τ₁ : ℝ}
    (h : IsSymmetricMethod Φ U τ₀) (hU : U' ⊆ U) (hτ : τ₁ ≤ τ₀) :
    IsSymmetricMethod Φ U' τ₁ := fun τ hτ₁ y hy ↦ h τ (lt_of_lt_of_le hτ₁ hτ) y (hU hy)

/-- Pointwise evaluation of a symmetric method identity `Φ (-τ) (Φ τ y) = y`. -/
theorem IsSymmetricMethod.at {Φ : ℝ → E → E} {U : Set E} {τ₀ : ℝ}
    (h : IsSymmetricMethod Φ U τ₀) {τ : ℝ} (hτ : |τ| < τ₀) {y : E} (hy : y ∈ U) :
    Φ (-τ) (Φ τ y) = y := h τ hτ y hy

/-- Global adjointness of two one-step methods `Φ, ΦStar : ℝ → E → E`. -/
def IsGlobalAdjointMethod (Φ ΦStar : ℝ → E → E) : Prop :=
  ∀ τ y, Φ (-τ) (ΦStar τ y) = y ∧ ΦStar (-τ) (Φ τ y) = y

/-- Definitional unfolding of `IsGlobalAdjointMethod`. -/
lemma isGlobalAdjointMethod_def (Φ ΦStar : ℝ → E → E) :
    IsGlobalAdjointMethod Φ ΦStar =
      ∀ τ y, Φ (-τ) (ΦStar τ y) = y ∧ ΦStar (-τ) (Φ τ y) = y := rfl

/-- Characterization of `IsGlobalAdjointMethod`. -/
@[simp, grind =] lemma isGlobalAdjointMethod_iff {Φ ΦStar : ℝ → E → E} :
    IsGlobalAdjointMethod Φ ΦStar ↔
      ∀ τ y, Φ (-τ) (ΦStar τ y) = y ∧ ΦStar (-τ) (Φ τ y) = y := Iff.rfl

/-- A global adjoint pair restricts to a local adjoint pair on any `(U, τ₀)`. -/
theorem IsGlobalAdjointMethod.isAdjointMethod {Φ ΦStar : ℝ → E → E}
    (h : IsGlobalAdjointMethod Φ ΦStar) (U : Set E) (τ₀ : ℝ) :
    IsAdjointMethod Φ ΦStar U τ₀ := fun τ _ y _ ↦ h τ y

/-- Global adjointness is symmetric between `Φ` and `ΦStar`. -/
theorem isGlobalAdjointMethod_symm {Φ ΦStar : ℝ → E → E} :
    IsGlobalAdjointMethod Φ ΦStar ↔ IsGlobalAdjointMethod ΦStar Φ := by
  simp [isGlobalAdjointMethod_iff, and_comm]

/-- Adjoint of a composition `(Ψ τ ∘ Φ τ)^* = Φ^* τ ∘ Ψ^* τ`. -/
theorem isGlobalAdjointMethod_comp {Φ ΦStar Ψ ΨStar : ℝ → E → E}
    (hΦ : IsGlobalAdjointMethod Φ ΦStar) (hΨ : IsGlobalAdjointMethod Ψ ΨStar) :
    IsGlobalAdjointMethod (fun τ y ↦ Ψ τ (Φ τ y)) (fun τ y ↦ ΦStar τ (ΨStar τ y)) :=
  fun τ y ↦ ⟨by dsimp only; rw [(hΦ τ (ΨStar τ y)).1, (hΨ τ y).1],
    by dsimp only; rw [(hΨ τ (Φ τ y)).2, (hΦ τ y).2]⟩

/-- Global symmetry of a one-step method `Φ : ℝ → E → E`: `Φ (-τ) (Φ τ y) = y` for all
`τ : ℝ` and `y : E`. -/
def IsGlobalSymmetricMethod (Φ : ℝ → E → E) : Prop := ∀ τ y, Φ (-τ) (Φ τ y) = y

/-- Definitional unfolding of `IsGlobalSymmetricMethod`. -/
lemma isGlobalSymmetricMethod_def (Φ : ℝ → E → E) :
    IsGlobalSymmetricMethod Φ = ∀ τ y, Φ (-τ) (Φ τ y) = y := rfl

/-- Characterization of `IsGlobalSymmetricMethod`. -/
@[simp, grind =] lemma isGlobalSymmetricMethod_iff {Φ : ℝ → E → E} :
    IsGlobalSymmetricMethod Φ ↔ ∀ τ y, Φ (-τ) (Φ τ y) = y := Iff.rfl

/-- A one-step method is globally symmetric if and only if it is globally self-adjoint. -/
theorem isGlobalSymmetricMethod_iff_isGlobalAdjointMethod_self {Φ : ℝ → E → E} :
    IsGlobalSymmetricMethod Φ ↔ IsGlobalAdjointMethod Φ Φ := by
  simp [isGlobalSymmetricMethod_iff, isGlobalAdjointMethod_iff]

/-- A globally symmetric method restricts to a symmetric method on any `(U, τ₀)`. -/
theorem IsGlobalSymmetricMethod.isSymmetricMethod {Φ : ℝ → E → E}
    (h : IsGlobalSymmetricMethod Φ) (U : Set E) (τ₀ : ℝ) : IsSymmetricMethod Φ U τ₀ :=
  fun τ _ y _ ↦ h τ y

/-- Palindromic composition `Φ (τ / 2) (ΦStar (τ / 2) y)` of a global adjoint pair is globally
symmetric. -/
theorem isGlobalSymmetricMethod_comp_adjoint_left {Φ ΦStar : ℝ → E → E}
    (h : IsGlobalAdjointMethod Φ ΦStar) :
    IsGlobalSymmetricMethod (fun τ y ↦ Φ (τ / 2) (ΦStar (τ / 2) y)) := fun τ y ↦ by
  dsimp only
  rw [neg_div 2 τ, (h (τ / 2) (ΦStar (τ / 2) y)).2, (h (τ / 2) y).1]

/-- Dual palindromic composition `ΦStar (τ / 2) (Φ (τ / 2) y)` of a global adjoint pair is
globally symmetric. -/
theorem isGlobalSymmetricMethod_comp_adjoint_right {Φ ΦStar : ℝ → E → E}
    (h : IsGlobalAdjointMethod Φ ΦStar) :
    IsGlobalSymmetricMethod (fun τ y ↦ ΦStar (τ / 2) (Φ (τ / 2) y)) :=
  isGlobalSymmetricMethod_comp_adjoint_left (isGlobalAdjointMethod_symm.mp h)

/-- Transfer from relational adjointness on `V` to functional adjointness on `U ⊆ V`. -/
theorem isAdjointMethod_of_stepRel {R : StepRelation E} {Φ ΦStar : ℝ → E → E}
    {U V : Set E} {τ₀ : ℝ} (hUV : U ⊆ V)
    (hΦ_sol : ∀ τ, |τ| < τ₀ → ∀ z ∈ V, R τ (Φ τ z) z)
    (hΦStar_sol : ∀ τ, |τ| < τ₀ → ∀ z ∈ V, adjointStepRel R τ (ΦStar τ z) z)
    (hmaps_Φ : ∀ τ, |τ| < τ₀ → Set.MapsTo (Φ τ) U V)
    (hmaps_ΦStar : ∀ τ, |τ| < τ₀ → Set.MapsTo (ΦStar τ) U V)
    (huniq_R : ∀ τ, |τ| < τ₀ → ∀ y₀ ∈ V, ∀ y₁ y₂, R τ y₁ y₀ → R τ y₂ y₀ → y₁ = y₂)
    (huniq_adj : ∀ τ, |τ| < τ₀ → ∀ y₀ ∈ V, ∀ y₁ y₂,
      adjointStepRel R τ y₁ y₀ → adjointStepRel R τ y₂ y₀ → y₁ = y₂) :
    IsAdjointMethod Φ ΦStar U τ₀ := by
  intro τ hτ y hy
  have hτ_neg : |-τ| < τ₀ := by simpa [abs_neg] using hτ
  refine ⟨huniq_R (-τ) hτ_neg (ΦStar τ y) (hmaps_ΦStar τ hτ hy) _ _
      (hΦ_sol (-τ) hτ_neg (ΦStar τ y) (hmaps_ΦStar τ hτ hy))
      (adjointStepRel_iff.mp (hΦStar_sol τ hτ y (hUV hy))),
    huniq_adj (-τ) hτ_neg (Φ τ y) (hmaps_Φ τ hτ hy) _ _
      (hΦStar_sol (-τ) hτ_neg (Φ τ y) (hmaps_Φ τ hτ hy)) ?_⟩
  rw [adjointStepRel_iff, neg_neg]
  exact hΦ_sol τ hτ y (hUV hy)

/-- Transfer from a symmetric step relation `R` with local uniqueness on `V` to functional
symmetry `IsSymmetricMethod Φ U τ₀` when `U ⊆ V` and `Φ τ` maps `U` into `V` for `|τ| < τ₀`. -/
theorem isSymmetricMethod_of_isSymmetricStepRelation {R : StepRelation E} {Φ : ℝ → E → E}
    {U V : Set E} {τ₀ : ℝ} (hUV : U ⊆ V) (hR_sym : IsSymmetricStepRelation R)
    (hΦ_sol : ∀ τ, |τ| < τ₀ → ∀ z ∈ V, R τ (Φ τ z) z)
    (hmaps : ∀ τ, |τ| < τ₀ → Set.MapsTo (Φ τ) U V)
    (huniq : ∀ τ, |τ| < τ₀ → ∀ y₀ ∈ V, ∀ y₁ y₂, R τ y₁ y₀ → R τ y₂ y₀ → y₁ = y₂) :
    IsSymmetricMethod Φ U τ₀ := by
  intro τ hτ y hy
  have hτ_neg : |-τ| < τ₀ := by simpa [abs_neg] using hτ
  exact huniq (-τ) hτ_neg (Φ τ y) (hmaps τ hτ hy) _ _
    (hΦ_sol (-τ) hτ_neg (Φ τ y) (hmaps τ hτ hy)) (hR_sym.symm (hΦ_sol τ hτ y (hUV hy)))

/-- Global transfer from a symmetric step relation `R` with uniqueness to `IsGlobalSymmetricMethod`.
-/
theorem isGlobalSymmetricMethod_of_isSymmetricStepRelation {R : StepRelation E} {Φ : ℝ → E → E}
    (hR_sym : IsSymmetricStepRelation R) (hΦ_sol : ∀ τ y, R τ (Φ τ y) y)
    (huniq : ∀ τ y₀ y₁ y₂, R τ y₁ y₀ → R τ y₂ y₀ → y₁ = y₂) :
    IsGlobalSymmetricMethod Φ := fun τ y ↦
  huniq (-τ) (Φ τ y) _ _ (hΦ_sol (-τ) (Φ τ y)) (hR_sym.symm (hΦ_sol τ y))

/-- On a topological space `E`, if `Φ` is jointly continuous at `(0, y₀)` with `Φ 0 y₀ = y₀` and
uniquely solves a symmetric step relation `R` on an open neighborhood `V` of `y₀` for `|τ| < τ₀`,
then `Φ` is symmetric on some open neighborhood `U ⊆ V` of `y₀` for sufficiently small `|τ| < δ`.
-/
theorem exists_pos_isSymmetricMethod_of_isSymmetricStepRelation [TopologicalSpace E]
    {R : StepRelation E} {Φ : ℝ → E → E} {V : Set E} {y₀ : E} {τ₀ : ℝ}
    (hV : IsOpen V) (hy₀ : y₀ ∈ V) (hτ₀ : 0 < τ₀) (hR_sym : IsSymmetricStepRelation R)
    (hΦ_cont : ContinuousAt (Function.uncurry Φ) (0, y₀)) (hΦ₀ : Φ 0 y₀ = y₀)
    (hΦ_sol : ∀ τ, |τ| < τ₀ → ∀ z ∈ V, R τ (Φ τ z) z)
    (huniq : ∀ τ, |τ| < τ₀ → ∀ z ∈ V, ∀ y₁ y₂, R τ y₁ z → R τ y₂ z → y₁ = y₂) :
    ∃ δ > 0, δ ≤ τ₀ ∧ ∃ U : Set E, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ V ∧ IsSymmetricMethod Φ U δ := by
  have hmem : Function.uncurry Φ ⁻¹' V ∈ 𝓝 ((0 : ℝ), y₀) :=
    hΦ_cont.preimage_mem_nhds (by simpa [hΦ₀] using hV.mem_nhds hy₀)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  rcases hmem with ⟨s, hs, t, ht, hst⟩
  rcases Metric.mem_nhds_iff.mp hs with ⟨δ₁, hδ₁_pos, hδ₁_sub⟩
  rcases mem_nhds_iff.mp ht with ⟨W, hWt, hW_open, hy₀W⟩
  exact ⟨min δ₁ τ₀, lt_min hδ₁_pos hτ₀, min_le_right _ _, W ∩ V, hW_open.inter hV,
    ⟨hy₀W, hy₀⟩, inter_subset_right,
    isSymmetricMethod_of_isSymmetricStepRelation inter_subset_right hR_sym
      (fun τ hτ z hz ↦ hΦ_sol τ (lt_of_lt_of_le hτ (min_le_right _ _)) z hz)
      (fun τ hτ _ hy ↦ hst (mk_mem_prod (hδ₁_sub (by
        simpa [Metric.mem_ball, Real.dist_eq] using lt_of_lt_of_le hτ (min_le_left _ _)))
        (hWt hy.1)))
      (fun τ hτ z hz ↦ huniq τ (lt_of_lt_of_le hτ (min_le_right _ _)) z hz)⟩

end StepRelations

/-! ### 2. Hairer–Lubich–Wanner Even-Order Theorem -/

section EvenOrderTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma even_order_of_isSymmetricMethod_pos {Φ φ : ℝ → E → E} {y₀ c : E} {τ₀ : ℝ} {p : ℕ}
    (hp : Odd p) (hτ₀ : 0 < τ₀)
    (hΦ_sym : ∀ τ, |τ| < τ₀ → Φ (-τ) (Φ τ y₀) = y₀)
    (hφ_sym : ∀ τ, |τ| < τ₀ → φ (-τ) (φ τ y₀) = y₀)
    (hφ_cont : Tendsto (fun τ ↦ φ τ y₀) (𝓝 0) (𝓝 y₀))
    (hΦ_lip : ∃ r > 0, ∃ C : ℝ, ∀ τ ∈ Set.Ioc 0 r, ∀ u ∈ Metric.ball y₀ r,
      ∀ v ∈ Metric.ball y₀ r, ‖(Φ τ u - u) - (Φ τ v - v)‖ ≤ C * τ * ‖u - v‖)
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ τ, |τ| < δ → ∀ y ∈ Metric.ball y₀ δ,
      ‖Φ τ y - φ τ y - τ ^ (p + 1) • c‖ ≤ ε * |τ| ^ (p + 1)) :
    c = 0 := by
  rcases hΦ_lip with ⟨r, hr_pos, C, hlip⟩
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hp_even : Even (p + 1) := hp.add_one
  have hp_pos : 0 < p + 1 := Nat.succ_pos p
  have hc_bound : ∀ ε > 0, 2 * ‖c‖ ≤ 3 * ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hexp ε hε
    let δC : ℝ := ε / (C' * (‖c‖ + ε) + 1)
    have hδC_pos : 0 < δC := div_pos hε (by positivity)
    have hm_pos : 0 < min (min τ₀ δ) (min r δC) :=
      lt_min (lt_min hτ₀ hδ_pos) (lt_min hr_pos hδC_pos)
    have hneg_cont : Tendsto (fun h : ℝ ↦ φ (-h) y₀) (𝓝 0) (𝓝 y₀) :=
      hφ_cont.comp (by simpa using continuous_neg.tendsto (0 : ℝ))
    have hpow_tend : Tendsto (fun h : ℝ ↦ h ^ (p + 1) • c) (𝓝 0) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (p + 1) • c = 0 := by rw [zero_pow hp_pos.ne', zero_smul]
      exact h0 ▸ ((continuous_pow (p + 1)).smul continuous_const).tendsto 0
    have hrem_tend : Tendsto (fun h : ℝ ↦ ε * |h| ^ (p + 1)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun h : ℝ ↦ ε * |h| ^ (p + 1)) := by fun_prop
      simpa using hcont.tendsto 0
    have hpos_ev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    have hr3_pos : 0 < r / 3 := by positivity
    have hnhds_ev : ∀ᶠ h : ℝ in 𝓝 0, h < min (min τ₀ δ) (min r δC) ∧
        φ (-h) y₀ ∈ Metric.ball y₀ (min δ r) ∧ ‖h ^ (p + 1) • c‖ < r / 3 ∧
        ε * |h| ^ (p + 1) < r / 3 ∧ dist (φ (-h) y₀) y₀ < r / 3 := by
      filter_upwards [Iio_mem_nhds hm_pos,
        hneg_cont (Metric.ball_mem_nhds y₀ (lt_min hδ_pos hr_pos)),
        hpow_tend (Metric.ball_mem_nhds (0 : E) hr3_pos),
        hrem_tend (Metric.ball_mem_nhds (0 : ℝ) hr3_pos),
        hneg_cont (Metric.ball_mem_nhds y₀ hr3_pos)] with h h1 h2 h3 h4 h5
      exact ⟨h1, h2, by simpa [dist_zero_right] using h3,
        by simpa [Real.dist_eq, abs_of_pos hε] using h4, h5⟩
    rcases (hpos_ev.and (nhdsWithin_le_nhds hnhds_ev)).exists with
      ⟨h, hh_pos, hh_lt, hφ_neg_mem, hb2, hb3, hb3'⟩
    have hh_τ₀ : |-h| < τ₀ := by
      rw [abs_neg, abs_of_pos hh_pos]
      exact hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hh_δ : h < δ := hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hh_r : h < r := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hh_δC : h < δC := hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hΦ_sym_neg : Φ h (Φ (-h) y₀) = y₀ := by simpa using hΦ_sym (-h) hh_τ₀
    have hφ_sym_neg : φ h (φ (-h) y₀) = y₀ := by simpa using hφ_sym (-h) hh_τ₀
    have he₁ : ‖Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c‖ ≤ ε * h ^ (p + 1) := by
      have h1 := hδ (-h) (by simpa [abs_neg, abs_of_pos hh_pos] using hh_δ) y₀
        (Metric.mem_ball_self hδ_pos)
      rwa [hp_even.neg_pow, abs_neg, abs_of_pos hh_pos] at h1
    have he₂ : ‖Φ h (φ (-h) y₀) - y₀ - h ^ (p + 1) • c‖ ≤ ε * h ^ (p + 1) := by
      have h2 := hδ h (by simpa [abs_of_pos hh_pos] using hh_δ) (φ (-h) y₀)
        (Metric.ball_subset_ball (min_le_left _ _) hφ_neg_mem)
      rwa [hφ_sym_neg, abs_of_pos hh_pos] at h2
    have hΦ_neg_r : Φ (-h) y₀ ∈ Metric.ball y₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsplit : Φ (-h) y₀ - y₀ =
          ((Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c) + h ^ (p + 1) • c) + (φ (-h) y₀ - y₀) := by
        abel
      have hb1 : ‖Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c‖ < r / 3 :=
        he₁.trans_lt (by simpa [abs_of_pos hh_pos] using hb3)
      have hb3'' : ‖φ (-h) y₀ - y₀‖ < r / 3 := by simpa [dist_eq_norm] using hb3'
      have htri : ‖Φ (-h) y₀ - y₀‖ ≤ ‖Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c‖ +
          ‖h ^ (p + 1) • c‖ + ‖φ (-h) y₀ - y₀‖ := calc
        ‖Φ (-h) y₀ - y₀‖
            = ‖((Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c) + h ^ (p + 1) • c) +
                (φ (-h) y₀ - y₀)‖ := by rw [hsplit]
        _ ≤ ‖(Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c) + h ^ (p + 1) • c‖ +
              ‖φ (-h) y₀ - y₀‖ := norm_add_le _ _
        _ ≤ ‖Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c‖ + ‖h ^ (p + 1) • c‖ +
              ‖φ (-h) y₀ - y₀‖ := add_le_add (norm_add_le _ _) le_rfl
      linarith
    have he₃ : ‖(y₀ - Φ (-h) y₀) - (Φ h (φ (-h) y₀) - φ (-h) y₀)‖ ≤
        C' * h * ‖Φ (-h) y₀ - φ (-h) y₀‖ := by
      have h1 := hlip h ⟨hh_pos, hh_r.le⟩ (Φ (-h) y₀) hΦ_neg_r (φ (-h) y₀)
        (Metric.ball_subset_ball (min_le_right _ _) hφ_neg_mem)
      rw [hΦ_sym_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) hh_pos.le) (norm_nonneg _))
    have hdiff_le : ‖Φ (-h) y₀ - φ (-h) y₀‖ ≤ (‖c‖ + ε) * h ^ (p + 1) := by
      have hsplit : Φ (-h) y₀ - φ (-h) y₀ =
          (Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c) + h ^ (p + 1) • c := by abel
      have hnorm : ‖Φ (-h) y₀ - φ (-h) y₀‖ ≤
          ‖Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c‖ + ‖h ^ (p + 1) • c‖ := calc
        ‖Φ (-h) y₀ - φ (-h) y₀‖
            = ‖(Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c) + h ^ (p + 1) • c‖ := by nth_rw 1 [hsplit]
        _ ≤ ‖Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c‖ + ‖h ^ (p + 1) • c‖ := norm_add_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hh_pos (p + 1))] at hnorm
      linarith
    have he₃'' : ‖(y₀ - Φ (-h) y₀) - (Φ h (φ (-h) y₀) - φ (-h) y₀)‖ ≤ ε * h ^ (p + 1) := by
      have hden : 0 < C' * (‖c‖ + ε) + 1 := by positivity
      have hCh : C' * (‖c‖ + ε) * h ≤ ε := by
        have h2 : (C' * (‖c‖ + ε) + 1) * h < ε := by
          have hmul := mul_lt_mul_of_pos_left hh_δC hden
          rwa [mul_div_cancel₀ _ hden.ne'] at hmul
        exact (mul_le_mul_of_nonneg_right (by linarith) hh_pos.le).trans h2.le
      exact he₃.trans ((mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hC'_nn hh_pos.le)).trans
        ((by ring : C' * h * ((‖c‖ + ε) * h ^ (p + 1)) = (C' * (‖c‖ + ε) * h) * h ^ (p + 1)) ▸
          mul_le_mul_of_nonneg_right hCh (pow_nonneg hh_pos.le _)))
    have hid : -((2 : ℝ) • (h ^ (p + 1) • c)) =
        ((Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c) + (Φ h (φ (-h) y₀) - y₀ - h ^ (p + 1) • c)) +
          ((y₀ - Φ (-h) y₀) - (Φ h (φ (-h) y₀) - φ (-h) y₀)) := by
      rw [two_smul]; abel
    have hnorm_lhs : ‖-((2 : ℝ) • (h ^ (p + 1) • c))‖ = (2 * ‖c‖) * h ^ (p + 1) := by
      rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos zero_lt_two, abs_of_pos (pow_pos hh_pos (p + 1))]
      ring
    have htri : ‖-((2 : ℝ) • (h ^ (p + 1) • c))‖ ≤
        ‖Φ (-h) y₀ - φ (-h) y₀ - h ^ (p + 1) • c‖ +
          ‖Φ h (φ (-h) y₀) - y₀ - h ^ (p + 1) • c‖ +
          ‖(y₀ - Φ (-h) y₀) - (Φ h (φ (-h) y₀) - φ (-h) y₀)‖ := by
      rw [hid]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    exact le_of_mul_le_mul_right (by linarith) (pow_pos hh_pos (p + 1))
  by_contra hc_ne
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  linarith [hpos, hc_bound (‖c‖ / 2) (half_pos hpos)]

/-- **Hairer–Lubich–Wanner Even-Order Theorem**: if `Φ` is symmetric at `y₀` for `|τ| < τ₀`,
`φ` is locally reversible at `y₀` and continuous at `0`, `Φ τ y - y` is locally Lipschitz in `y`
with constant `C * |τ|` near `(0, y₀)`, and `Φ` has odd-order `p` uniform leading local error
expansion `Φ τ y - φ τ y = τ ^ (p + 1) • c + o(|τ| ^ (p + 1))` near `(0, y₀)`, then `c = 0`. -/
theorem even_order_of_isSymmetricMethod {Φ φ : ℝ → E → E} {y₀ c : E} {τ₀ : ℝ} {p : ℕ}
    (hp : Odd p) (hτ₀ : 0 < τ₀)
    (hΦ_sym : ∀ τ, |τ| < τ₀ → Φ (-τ) (Φ τ y₀) = y₀)
    (hφ_sym : ∀ τ, |τ| < τ₀ → φ (-τ) (φ τ y₀) = y₀)
    (hφ_cont : Tendsto (fun τ ↦ φ τ y₀) (𝓝 0) (𝓝 y₀))
    (hΦ_lip : ∃ r > 0, ∃ C : ℝ, ∀ τ, |τ| < r → ∀ u ∈ Metric.ball y₀ r,
      ∀ v ∈ Metric.ball y₀ r, ‖(Φ τ u - u) - (Φ τ v - v)‖ ≤ C * |τ| * ‖u - v‖)
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ τ, |τ| < δ → ∀ y ∈ Metric.ball y₀ δ,
      ‖Φ τ y - φ τ y - τ ^ (p + 1) • c‖ ≤ ε * |τ| ^ (p + 1)) :
    c = 0 := by
  obtain ⟨r, hr, C, hlip⟩ := hΦ_lip
  refine even_order_of_isSymmetricMethod_pos hp hτ₀ hΦ_sym hφ_sym hφ_cont
    ⟨r / 2, half_pos hr, C, fun τ hτ u hu v hv ↦ ?_⟩ hexp
  have hτ_lt : |τ| < r := by rw [abs_of_pos hτ.1]; linarith [hτ.2]
  simpa [abs_of_pos hτ.1] using hlip τ hτ_lt u (Metric.ball_subset_ball (by linarith) hu) v
    (Metric.ball_subset_ball (by linarith) hv)

/-- Under the hypotheses of `even_order_of_isSymmetricMethod`, the local truncation defect at `y₀`
satisfies `‖Φ τ y₀ - φ τ y₀‖ = o(|τ| ^ (p + 1))` as `τ → 0`. -/
theorem isLittleO_localTruncationDefect_of_isSymmetricMethod {Φ φ : ℝ → E → E} {y₀ c : E}
    {τ₀ : ℝ} {p : ℕ} (hp : Odd p) (hτ₀ : 0 < τ₀)
    (hΦ_sym : ∀ τ, |τ| < τ₀ → Φ (-τ) (Φ τ y₀) = y₀)
    (hφ_sym : ∀ τ, |τ| < τ₀ → φ (-τ) (φ τ y₀) = y₀)
    (hφ_cont : Tendsto (fun τ ↦ φ τ y₀) (𝓝 0) (𝓝 y₀))
    (hΦ_lip : ∃ r > 0, ∃ C : ℝ, ∀ τ, |τ| < r → ∀ u ∈ Metric.ball y₀ r,
      ∀ v ∈ Metric.ball y₀ r, ‖(Φ τ u - u) - (Φ τ v - v)‖ ≤ C * |τ| * ‖u - v‖)
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ τ, |τ| < δ → ∀ y ∈ Metric.ball y₀ δ,
      ‖Φ τ y - φ τ y - τ ^ (p + 1) • c‖ ≤ ε * |τ| ^ (p + 1)) :
    (fun τ ↦ Φ τ y₀ - φ τ y₀) =o[𝓝 (0 : ℝ)] fun τ ↦ |τ| ^ (p + 1) := by
  have hc0 := even_order_of_isSymmetricMethod hp hτ₀ hΦ_sym hφ_sym hφ_cont hΦ_lip hexp
  subst hc0
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hexp ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with τ hτ
  simpa [Real.norm_eq_abs] using
    hδ τ (by simpa [Real.dist_eq] using hτ) y₀ (Metric.mem_ball_self hδ_pos)

/-- Increment-form variant of `even_order_of_isSymmetricMethod` where `Φ τ y = y + τ • Ψ τ y` with
locally uniformly Lipschitz increment map `Ψ`. -/
theorem even_order_of_isSymmetricMethod_increment {Φ Ψ φ : ℝ → E → E} {y₀ c : E} {τ₀ : ℝ}
    {p : ℕ} (hp : Odd p) (hτ₀ : 0 < τ₀)
    (hΦ_sym : ∀ τ, |τ| < τ₀ → Φ (-τ) (Φ τ y₀) = y₀)
    (hφ_sym : ∀ τ, |τ| < τ₀ → φ (-τ) (φ τ y₀) = y₀)
    (hφ_cont : Tendsto (fun τ ↦ φ τ y₀) (𝓝 0) (𝓝 y₀))
    (hΦ_eq : ∃ r > 0, ∀ τ, |τ| < r → ∀ y ∈ Metric.ball y₀ r, Φ τ y = y + τ • Ψ τ y)
    (hΨ_lip : ∃ r > 0, ∃ C : ℝ, ∀ τ, |τ| < r → ∀ u ∈ Metric.ball y₀ r,
      ∀ v ∈ Metric.ball y₀ r, ‖Ψ τ u - Ψ τ v‖ ≤ C * ‖u - v‖)
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ τ, |τ| < δ → ∀ y ∈ Metric.ball y₀ δ,
      ‖Φ τ y - φ τ y - τ ^ (p + 1) • c‖ ≤ ε * |τ| ^ (p + 1)) :
    c = 0 := by
  rcases hΦ_eq with ⟨r₁, hr₁, hEq⟩
  rcases hΨ_lip with ⟨r₂, hr₂, C, hLip⟩
  refine even_order_of_isSymmetricMethod hp hτ₀ hΦ_sym hφ_sym hφ_cont
    ⟨min r₁ r₂, lt_min hr₁ hr₂, C, fun τ hτ u hu v hv ↦ ?_⟩ hexp
  rw [hEq τ (hτ.trans_le (min_le_left _ _)) u (Metric.ball_subset_ball (min_le_left _ _) hu),
    hEq τ (hτ.trans_le (min_le_left _ _)) v (Metric.ball_subset_ball (min_le_left _ _) hv),
    add_sub_cancel_left, add_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_eq_abs]
  calc
    |τ| * ‖Ψ τ u - Ψ τ v‖
        ≤ |τ| * (C * ‖u - v‖) :=
      mul_le_mul_of_nonneg_left
        (hLip τ (hτ.trans_le (min_le_right _ _)) u (Metric.ball_subset_ball (min_le_right _ _) hu) v
          (Metric.ball_subset_ball (min_le_right _ _) hv)) (abs_nonneg τ)
    _ = C * |τ| * ‖u - v‖ := by ring

private lemma lip_pos_of_hasLipschitzIncrement {Φ : ℝ → E → E} {h₀ Λ : ℝ}
    (hΦ_lip : HasLipschitzIncrement Φ h₀ Λ) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 h₀) (u v : E) :
    ‖(Φ τ u - u) - (Φ τ v - v)‖ ≤ Λ * τ * ‖u - v‖ := by
  have h1 := (hasLipschitzIncrement_iff.mp hΦ_lip) τ hτ u v
  rw [oneStepIncrement_of_ne_zero _ hτ.1.ne', oneStepIncrement_of_ne_zero _ hτ.1.ne',
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτ.1] at h1
  calc
    ‖(Φ τ u - u) - (Φ τ v - v)‖
        = τ * (τ⁻¹ * ‖(Φ τ u - u) - (Φ τ v - v)‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hτ.1.ne', one_mul]
    _ ≤ τ * (Λ * ‖u - v‖) := mul_le_mul_of_nonneg_left h1 hτ.1.le
    _ = Λ * τ * ‖u - v‖ := by ring

/-- Even-order cancellation when increment regularity is supplied directly by
`RungeKutta.HasLipschitzIncrement Φ h₀ Λ` on `(0, h₀]`. -/
theorem even_order_of_isSymmetricMethod_of_hasLipschitzIncrement {Φ φ : ℝ → E → E} {y₀ c : E}
    {τ₀ h₀ Λ : ℝ} {p : ℕ} (hp : Odd p) (hτ₀ : 0 < τ₀) (hh₀ : 0 < h₀)
    (hΦ_sym : ∀ τ, |τ| < τ₀ → Φ (-τ) (Φ τ y₀) = y₀)
    (hφ_sym : ∀ τ, |τ| < τ₀ → φ (-τ) (φ τ y₀) = y₀)
    (hφ_cont : Tendsto (fun τ ↦ φ τ y₀) (𝓝 0) (𝓝 y₀))
    (hΦ_lip : HasLipschitzIncrement Φ h₀ Λ)
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ τ, |τ| < δ → ∀ y ∈ Metric.ball y₀ δ,
      ‖Φ τ y - φ τ y - τ ^ (p + 1) • c‖ ≤ ε * |τ| ^ (p + 1)) :
    c = 0 :=
  even_order_of_isSymmetricMethod_pos hp hτ₀ hΦ_sym hφ_sym hφ_cont
    ⟨h₀, hh₀, Λ, fun _ hτ u _ v _ ↦ lip_pos_of_hasLipschitzIncrement hΦ_lip hτ u v⟩ hexp

end EvenOrderTheorem

/-! ### 3. Smooth (`ContDiff`) Even-Order and Order-Two Theorems -/

section ContDiffEvenOrder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma iteratedDeriv_uncurry_eq (k : ℕ) {F : ℝ × E → E} {s : ℝ} {y : E}
    (hF : ContDiffAt ℝ k F (s, y)) :
    iteratedDeriv k (fun t ↦ F (t, y)) s = iteratedFDeriv ℝ k F (s, y) (fun _ ↦ (1, 0)) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hcont : ∀ᶠ q in 𝓝 (s, y), ContDiffAt ℝ (k + 1) F q := hF.eventually (by simp)
    have hline : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ (k + 1) F (t, y) :=
      ((continuous_id.prodMk continuous_const).continuousAt).tendsto hcont
    have hev : (fun t ↦ iteratedDeriv k (fun u ↦ F (u, y)) t) =ᶠ[𝓝 s]
        fun t ↦ iteratedFDeriv ℝ k F ((0, y) + t • (1, 0)) (fun _ ↦ (1, 0)) := by
      filter_upwards [hline] with t ht
      simpa using ih (ht.of_le (Nat.cast_le.mpr (Nat.le_succ k)))
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hF' : ContDiffAt ℝ (k + 1) F ((0, y) + s • (1, 0)) := by simpa using hF
    simpa using ContDiffAt.deriv_fderiv_add_smul (x := ((0 : ℝ), y)) (y := ((1 : ℝ), (0 : E)))
      (t := s) hF'

private lemma norm_sub_taylor_Icc_zero_le {g : ℝ → E} {C b : ℝ} {n : ℕ} (hb : 0 ≤ b)
    (hg : ∀ s ∈ Set.Icc 0 b, ContDiffAt ℝ (n + 1) g s)
    (hgz : ∀ k ≤ n, iteratedDeriv k g 0 = 0)
    (hgC : ∀ s ∈ Set.Icc 0 b, ‖iteratedDeriv (n + 1) g s‖ ≤ C) :
    ‖g b‖ ≤ C * b ^ (n + 1) / Nat.factorial n := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [show g 0 = 0 by simpa using hgz 0 (Nat.zero_le n)]
  · have huniq : UniqueDiffOn ℝ (Set.Icc 0 b) := uniqueDiffOn_Icc hb_pos
    have htaylor : taylorWithinEval g n (Set.Icc 0 b) 0 b = 0 := by
      rw [taylor_within_apply]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcd_k : ContDiffAt ℝ k g 0 :=
        (hg 0 ⟨le_rfl, hb_pos.le⟩).of_le (Nat.cast_le.mpr (hk_le.trans (Nat.le_succ n)))
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq hcd_k ⟨le_rfl, hb_pos.le⟩,
        hgz k hk_le, smul_zero]
    have hbound : ∀ s ∈ Set.Icc 0 b, ‖iteratedDerivWithin (n + 1) g (Set.Icc 0 b) s‖ ≤ C :=
      fun s hs ↦ (iteratedDerivWithin_eq_iteratedDeriv huniq (hg s hs) hs).symm ▸ hgC s hs
    have hrem := taylor_mean_remainder_bound (fun s hs ↦ (hg s hs).contDiffWithinAt)
      (right_mem_Icc.mpr hb_pos.le) hbound
    rwa [htaylor, sub_zero, sub_zero] at hrem

private lemma norm_sub_taylor_zero_le {f : ℝ → E} {δ C τ : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hτ : |τ| < δ)
    (hf : ∀ s ∈ Set.Ioo (-δ) δ, ContDiffAt ℝ (n + 1) f s)
    (hzero : ∀ k ≤ n, iteratedDeriv k f 0 = 0)
    (hC : ∀ s ∈ Set.Ioo (-δ) δ, ‖iteratedDeriv (n + 1) f s‖ ≤ C) :
    ‖f τ‖ ≤ C * |τ| ^ (n + 1) / Nat.factorial n := by
  rcases le_total 0 τ with hτ_nn | hτ_np
  · rw [abs_of_nonneg hτ_nn] at hτ ⊢
    exact norm_sub_taylor_Icc_zero_le hτ_nn
      (fun s hs ↦ hf s ⟨by linarith [hs.1], hs.2.trans_lt hτ⟩)
      hzero (fun s hs ↦ hC s ⟨by linarith [hs.1], hs.2.trans_lt hτ⟩)
  · let b : ℝ := -τ
    have hb_lt : b < δ := by simpa [b, abs_of_nonpos hτ_np] using hτ
    have hgb : ‖f (-b)‖ ≤ C * b ^ (n + 1) / Nat.factorial n := by
      refine norm_sub_taylor_Icc_zero_le (g := fun s ↦ f (-s)) (neg_nonneg.mpr hτ_np)
        (fun s hs ↦ (hf (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
          contDiff_neg.contDiffAt)
        (fun k hk ↦ by rw [iteratedDeriv_comp_neg, neg_zero, hzero k hk, smul_zero])
        (fun s hs ↦ ?_)
      rw [iteratedDeriv_comp_neg, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
      exact hC (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [b, abs_of_nonpos hτ_np] using hgb

private lemma exists_ball_contDiffAt_of_contDiffAt {F : ℝ × E → E} {y₀ : E} {m : ℕ}
    (hF : ContDiffAt ℝ m F (0, y₀)) :
    ∃ r > 0, ∀ s ∈ Set.Ioo (-r) r, ∀ y ∈ Metric.ball y₀ r, ContDiffAt ℝ m F (s, y) := by
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), y₀), ContDiffAt ℝ m F q := hF.eventually (by simp)
  rw [nhds_prod_eq, Filter.eventually_iff, Filter.mem_prod_iff] at hev
  rcases hev with ⟨s, hs, t, ht, hst⟩
  rcases Metric.mem_nhds_iff.mp hs with ⟨r₁, hr₁, hr₁_sub⟩
  rcases Metric.mem_nhds_iff.mp ht with ⟨r₂, hr₂, hr₂_sub⟩
  let r : ℝ := min r₁ r₂
  refine ⟨r, lt_min hr₁ hr₂, fun τ hτ y hy ↦ hst (mk_mem_prod ?_ ?_)⟩
  · exact hr₁_sub (by
      simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using
        ⟨(neg_le_neg (min_le_left r₁ r₂)).trans_lt hτ.1, hτ.2.trans_le (min_le_left r₁ r₂)⟩)
  · exact hr₂_sub (Metric.ball_subset_ball (min_le_right r₁ r₂) hy)

/-- If `(τ, y) ↦ Φ τ y` is `C^2` at `(0, y₀)` and `Φ 0 y = y` on a neighborhood of `y₀`, then
`Φ τ y - y` is locally Lipschitz in `y` with constant `C * |τ|` near `(0, y₀)`. -/
theorem exists_lipschitz_increment_of_contDiffAt {Φ : ℝ → E → E} {y₀ : E}
    (hΦ_cd : ContDiffAt ℝ 2 (Function.uncurry Φ) (0, y₀))
    (hΦ_zero : ∀ᶠ y in 𝓝 y₀, Φ 0 y = y) :
    ∃ r > 0, ∃ C : ℝ, ∀ τ, |τ| < r → ∀ u ∈ Metric.ball y₀ r,
      ∀ v ∈ Metric.ball y₀ r, ‖(Φ τ u - u) - (Φ τ v - v)‖ ≤ C * |τ| * ‖u - v‖ := by
  let G : ℝ × E → E := fun q ↦ Φ q.1 q.2 - q.2
  have hG_cd : ContDiffAt ℝ 2 G (0, y₀) := hΦ_cd.sub contDiffAt_snd
  obtain ⟨K, t, ht, hK⟩ := (hG_cd.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hcomb : t ∩ {q : ℝ × E | ContDiffAt ℝ 2 G q} ∈ 𝓝 ((0 : ℝ), y₀) :=
    Filter.inter_mem ht (hG_cd.eventually (by simp))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hcomb
  rcases hcomb with ⟨s₁, hs₁, s₂, hs₂, hprod⟩
  rcases Metric.mem_nhds_iff.mp hs₁ with ⟨r₁, hr₁, hr₁_sub⟩
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hs₂ hΦ_zero) with ⟨r₂, hr₂, hr₂_sub⟩
  let r : ℝ := min r₁ r₂
  refine ⟨r, lt_min hr₁ hr₂, (K : ℝ), fun τ hτ u hu v hv ↦ ?_⟩
  have hball_sub : Metric.ball y₀ r ⊆ s₂ ∩ {y | Φ 0 y = y} :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂_sub
  have hτ_s₁ : τ ∈ s₁ :=
    hr₁_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hτ.trans_le (min_le_left _ _))
  have h0_s₁ : (0 : ℝ) ∈ s₁ := hr₁_sub (Metric.mem_ball_self hr₁)
  have hderiv_at : ∀ τ' ∈ s₁, ∀ y ∈ Metric.ball y₀ r,
      HasFDerivAt (fun z ↦ G (τ', z))
        ((fderiv ℝ G (τ', y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y := by
    intro τ' hτ' y hy
    have hGt : ContDiffAt ℝ 2 G (τ', y) := (hprod (mk_mem_prod hτ' (hball_sub hy).1)).2
    have hGd : DifferentiableAt ℝ G (τ', y) := hGt.differentiableAt (by norm_num)
    exact HasFDerivAt.comp y hGd.hasFDerivAt (hasFDerivAt_prodMk_right τ' y)
  have hinr_norm : ‖ContinuousLinearMap.inr ℝ ℝ E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hbound : ∀ y ∈ Metric.ball y₀ r, ‖fderiv ℝ (fun z ↦ G (τ, z)) y‖ ≤ (K : ℝ) * |τ| := by
    intro y hy
    have hconst0 : (fun z ↦ G (0, z)) =ᶠ[𝓝 y] fun _ ↦ (0 : E) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      dsimp only [G]; rw [(hball_sub hz).2, sub_self]
    have h0_zero : (fderiv ℝ G (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) = 0 :=
      (hderiv_at 0 h0_s₁ y hy).unique ((hasFDerivAt_const (0 : E) y).congr_of_eventuallyEq hconst0)
    rw [(hderiv_at τ hτ_s₁ y hy).fderiv]
    have hsub : (fderiv ℝ G (τ, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) =
        (fderiv ℝ G (τ, y) - fderiv ℝ G (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
      rw [ContinuousLinearMap.sub_comp, h0_zero, sub_zero]
    have hlip_y := hK.dist_le_mul (τ, y) (hprod (mk_mem_prod hτ_s₁ (hball_sub hy).1)).1
      (0, y) (hprod (mk_mem_prod h0_s₁ (hball_sub hy).1)).1
    rw [dist_eq_norm, show dist (τ, y) (0, y) = |τ| by simp [Prod.dist_eq]] at hlip_y
    rw [hsub]
    calc
      ‖(fderiv ℝ G (τ, y) - fderiv ℝ G (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖
          ≤ ‖fderiv ℝ G (τ, y) - fderiv ℝ G (0, y)‖ * ‖ContinuousLinearMap.inr ℝ ℝ E‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((K : ℝ) * |τ|) * 1 := mul_le_mul hlip_y hinr_norm (norm_nonneg _) (by positivity)
      _ = (K : ℝ) * |τ| := mul_one _
  simpa [G] using (convex_ball y₀ r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy ↦ (hderiv_at τ hτ_s₁ y hy).differentiableAt) hbound hv hu

private lemma even_order_of_contDiffAt_pos {Φ φ : ℝ → E → E} {U : Set E} {y₀ : E} {τ₀ : ℝ}
    {p : ℕ} (hp : Odd p) (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hτ₀ : 0 < τ₀)
    (hΦ_sym : ∀ τ, |τ| < τ₀ → Φ (-τ) (Φ τ y₀) = y₀)
    (hφ_sym : ∀ τ, |τ| < τ₀ → φ (-τ) (φ τ y₀) = y₀)
    (hφ_cont : Tendsto (fun τ ↦ φ τ y₀) (𝓝 0) (𝓝 y₀))
    (hΦ_lip : ∃ r > 0, ∃ C : ℝ, ∀ τ ∈ Set.Ioc 0 r, ∀ u ∈ Metric.ball y₀ r,
      ∀ v ∈ Metric.ball y₀ r, ‖(Φ τ u - u) - (Φ τ v - v)‖ ≤ C * τ * ‖u - v‖)
    (he_cd : ContDiffAt ℝ (p + 2) (fun q : ℝ × E ↦ Φ q.1 q.2 - φ q.1 q.2) (0, y₀))
    (hzero : ∀ y ∈ U, ∀ k ≤ p, iteratedDeriv k (fun τ ↦ Φ τ y - φ τ y) 0 = 0) :
    iteratedDeriv (p + 1) (fun τ ↦ Φ τ y₀ - φ τ y₀) 0 = 0 ∧
      ∃ δ > 0, ∃ M ≥ 0, ∀ τ, |τ| < δ → ‖Φ τ y₀ - φ τ y₀‖ ≤ M * |τ| ^ (p + 2) := by
  let F : ℝ × E → E := fun q ↦ Φ q.1 q.2 - φ q.1 q.2
  let c : E := ((Nat.factorial (p + 1) : ℝ)⁻¹) • iteratedDeriv (p + 1) (fun τ ↦ F (τ, y₀)) 0
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_ball_contDiffAt_of_contDiffAt he_cd
  obtain ⟨r_U, hr_U_pos, hr_U_sub⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
  let r₁ : ℝ := min r₀ r_U
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos hr_U_pos
  have hF_cont : ContinuousAt (fun q : ℝ × E ↦ iteratedFDeriv ℝ (p + 1) F q (fun _ ↦ (1, 0)))
      (0, y₀) := by
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ ℝ × E) E →L[ℝ] E :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (p + 1) ↦ ℝ × E) E (fun _ ↦ (1, 0))
    exact ev.continuous.continuousAt.comp
      (he_cd.continuousAt_iteratedFDeriv (by exact_mod_cast Nat.le_succ (p + 1)))
  have hF_zero_val : iteratedFDeriv ℝ (p + 1) F (0, y₀) (fun _ ↦ (1, 0)) =
      iteratedDeriv (p + 1) (fun τ ↦ F (τ, y₀)) 0 :=
    (iteratedDeriv_uncurry_eq (p + 1)
      (he_cd.of_le (by exact_mod_cast Nat.le_succ (p + 1)))).symm
  have hexp : ∀ ε > 0, ∃ δ > 0, ∀ τ, |τ| < δ → ∀ y ∈ Metric.ball y₀ δ,
      ‖Φ τ y - φ τ y - τ ^ (p + 1) • c‖ ≤ ε * |τ| ^ (p + 1) := by
    intro ε hε
    have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), y₀),
        ‖iteratedFDeriv ℝ (p + 1) F q (fun _ ↦ (1, 0)) -
          iteratedFDeriv ℝ (p + 1) F (0, y₀) (fun _ ↦ (1, 0))‖ < ε :=
      (hF_cont.tendsto.eventually (Metric.ball_mem_nhds _ hε)).mono fun _ hq ↦ by
        simpa [dist_eq_norm] using hq
    rw [nhds_prod_eq, Filter.eventually_iff, Filter.mem_prod_iff] at hev
    rcases hev with ⟨s, hs, t, ht, hst⟩
    rcases Metric.mem_nhds_iff.mp hs with ⟨δ₁, hδ₁_pos, hδ₁_sub⟩
    rcases Metric.mem_nhds_iff.mp ht with ⟨δ₂, hδ₂_pos, hδ₂_sub⟩
    let δ : ℝ := min r₁ (min δ₁ δ₂)
    have hδ_pos : 0 < δ := lt_min hr₁_pos (lt_min hδ₁_pos hδ₂_pos)
    refine ⟨δ, hδ_pos, fun τ hτ y hy ↦ ?_⟩
    let g : ℝ → E := fun s ↦ F (s, y) - s ^ (p + 1) • c
    have hy_r₀ : y ∈ Metric.ball y₀ r₀ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy
    have hy_U : y ∈ U :=
      hr_U_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hy)
    have hs_r₀_fn : ∀ s ∈ Set.Ioo (-δ) δ, s ∈ Set.Ioo (-r₀) r₀ := fun s hs ↦ by
      have hdr : δ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
      exact ⟨(neg_le_neg hdr).trans_lt hs.1, hs.2.trans_le hdr⟩
    have hg_cd : ∀ s ∈ Set.Ioo (-δ) δ, ContDiffAt ℝ (p + 1) g s := fun s hs ↦
      ((hr₀ s (hs_r₀_fn s hs) y hy_r₀).of_le (by exact_mod_cast Nat.le_succ (p + 1))).comp s
        (contDiff_id.prodMk contDiff_const).contDiffAt |>.sub
        ((contDiff_id.pow (p + 1)).smul contDiff_const).contDiffAt
    have hg_zero : ∀ k ≤ p, iteratedDeriv k g 0 = 0 := fun k hk ↦ by
      have hFs0 : ContDiffAt ℝ k (fun t ↦ F (t, y)) 0 :=
        ((hr₀ 0 ⟨neg_lt_zero.mpr hr₀_pos, hr₀_pos⟩ y hy_r₀).comp 0
          (contDiff_id.prodMk contDiff_const).contDiffAt).of_le
          (by exact_mod_cast hk.trans ((Nat.le_succ p).trans (Nat.le_succ (p + 1))))
      have hpow_cd : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ (p + 1) • c) 0 :=
        ((contDiff_id.pow (p + 1)).smul contDiff_const).contDiffAt
      change iteratedDeriv k (fun s ↦ F (s, y) - s ^ (p + 1) • c) 0 = 0
      rw [iteratedDeriv_fun_sub (f := fun s ↦ F (s, y)) (g := fun s ↦ s ^ (p + 1) • c)
        hFs0 hpow_cd, hzero y hy_U k hk, zero_sub, neg_eq_zero,
        iteratedDeriv_smul_const (contDiff_id.pow (p + 1)).contDiffAt, iteratedDeriv_fun_pow_zero,
        ite_eq_right_iff.mpr (by intro h; omega)]
      simp
    have hg_bound : ∀ s ∈ Set.Ioo (-δ) δ, ‖iteratedDeriv (p + 1) g s‖ ≤ ε := fun s hs ↦ by
      have hFs : ContDiffAt ℝ (p + 1) F (s, y) :=
        (hr₀ s (hs_r₀_fn s hs) y hy_r₀).of_le (by exact_mod_cast Nat.le_succ (p + 1))
      have hpow_val : iteratedDeriv (p + 1) (fun t : ℝ ↦ t ^ (p + 1) • c) s =
          iteratedDeriv (p + 1) (fun τ ↦ F (τ, y₀)) 0 := by
        rw [iteratedDeriv_smul_const (contDiff_id.pow (p + 1)).contDiffAt, iteratedDeriv_pow,
          Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + 1))), one_smul]
      change ‖iteratedDeriv (p + 1) (fun s ↦ F (s, y) - s ^ (p + 1) • c) s‖ ≤ ε
      rw [iteratedDeriv_fun_sub (f := fun s ↦ F (s, y)) (g := fun s ↦ s ^ (p + 1) • c)
        (hFs.comp s (contDiff_id.prodMk contDiff_const).contDiffAt)
        ((contDiff_id.pow (p + 1)).smul contDiff_const).contDiffAt,
        iteratedDeriv_uncurry_eq (p + 1) hFs, hpow_val, ← hF_zero_val]
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ₁ := by
        simpa [Metric.mem_ball, Real.dist_eq] using
          (abs_lt.mpr hs).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hy_ball : y ∈ Metric.ball y₀ δ₂ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy
      exact (hst (mk_mem_prod (hδ₁_sub hs_ball) (hδ₂_sub hy_ball))).le
    have hrem := norm_sub_taylor_zero_le hδ_pos hτ hg_cd hg_zero hg_bound
    have hfac_ge : (1 : ℝ) ≤ (Nat.factorial p : ℝ) := by exact_mod_cast Nat.factorial_pos p
    exact hrem.trans (div_le_self (mul_nonneg hε.le (pow_nonneg (abs_nonneg τ) _)) hfac_ge)
  have hc0 : c = 0 := even_order_of_isSymmetricMethod_pos hp hτ₀ hΦ_sym hφ_sym hφ_cont hΦ_lip hexp
  have hderiv0 : iteratedDeriv (p + 1) (fun τ ↦ Φ τ y₀ - φ τ y₀) 0 = 0 := by
    have hfac_ne : (Nat.factorial (p + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + 1))
    simpa [c, F, smul_smul, mul_inv_cancel₀ hfac_ne] using
      congrArg ((Nat.factorial (p + 1) : ℝ) • ·) hc0
  refine ⟨hderiv0, ?_⟩
  let δ_tail : ℝ := r₀ / 2
  have hδ_tail_pos : 0 < δ_tail := half_pos hr₀_pos
  have hδr : δ_tail < r₀ := half_lt_self hr₀_pos
  have hcont_top : ContinuousOn (fun s ↦ iteratedFDeriv ℝ (p + 2) F (s, y₀) (fun _ ↦ (1, 0)))
      (Set.Icc (-δ_tail) δ_tail) := fun s hs ↦ by
    have hFs := hr₀ s ⟨by linarith [hs.1], by linarith [hs.2]⟩ y₀ (Metric.mem_ball_self hr₀_pos)
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 2) ↦ ℝ × E) E →L[ℝ] E :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (p + 2) ↦ ℝ × E) E (fun _ ↦ (1, 0))
    have hc : ContinuousAt (fun q : ℝ × E ↦ ev (iteratedFDeriv ℝ (p + 2) F q)) (s, y₀) :=
      ev.continuous.continuousAt.comp (hFs.continuousAt_iteratedFDeriv le_rfl)
    have hpair : ContinuousAt (fun x : ℝ ↦ (x, y₀)) s :=
      continuousAt_id.prodMk (continuousAt_const (y := y₀))
    exact (hc.comp_of_eq hpair rfl).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -δ_tail) (b := δ_tail)).exists_bound_of_continuousOn
    hcont_top
  let M : ℝ := max M₀ 0 / (Nat.factorial (p + 1) : ℝ)
  refine ⟨δ_tail, hδ_tail_pos, M, by positivity, fun τ hτ ↦ ?_⟩
  have hrem := norm_sub_taylor_zero_le hδ_tail_pos hτ
    (fun s hs ↦ (hr₀ s ⟨by linarith [hs.1], by linarith [hs.2]⟩ y₀
      (Metric.mem_ball_self hr₀_pos)).comp s (contDiff_id.prodMk contDiff_const).contDiffAt)
    (fun k hk ↦ by
      rcases hk.lt_or_eq with hlt | rfl
      · exact hzero y₀ hy₀ k (Nat.lt_succ_iff.mp hlt)
      · exact hderiv0)
    (fun s hs ↦ by
      have hFs := hr₀ s ⟨by linarith [hs.1], by linarith [hs.2]⟩ y₀ (Metric.mem_ball_self hr₀_pos)
      dsimp only [Function.comp_def, id_eq]
      rw [iteratedDeriv_uncurry_eq (p + 2) hFs]
      exact (hM₀ s ⟨hs.1.le, hs.2.le⟩).trans (le_max_left M₀ 0))
  have hmul : max M₀ 0 * |τ| ^ (p + 2) / (Nat.factorial (p + 1) : ℝ) = M * |τ| ^ (p + 2) := by
    dsimp only [M]; ring
  exact hrem.trans_eq hmul

/-- **Smooth (`ContDiffAt`) Even-Order Theorem for Symmetric Methods**: if
`e(τ, y) := Φ τ y - φ τ y` is `C^{p+2}` at `(0, y₀)` with `Odd p`, `e(·, y)` vanishes to order
`p` at `0` for `y` in an open neighborhood `U` of `y₀`, `Φ` and `φ` are symmetric at `y₀`,
`φ τ y₀ → y₀`, and `Φ τ y - y` is locally Lipschitz in `y` of order `|τ|`, then the `(p + 1)`-th
derivative of `e(·, y₀)` at `0` vanishes and `‖Φ τ y₀ - φ τ y₀‖ ≤ M * |τ| ^ (p + 2)` near `0`. -/
theorem hasLocalOrder_even_of_contDiffAt_isSymmetricMethod {Φ φ : ℝ → E → E} {U : Set E}
    {y₀ : E} {τ₀ : ℝ} {p : ℕ} (hp : Odd p) (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hτ₀ : 0 < τ₀)
    (hΦ_sym : ∀ τ, |τ| < τ₀ → Φ (-τ) (Φ τ y₀) = y₀)
    (hφ_sym : ∀ τ, |τ| < τ₀ → φ (-τ) (φ τ y₀) = y₀)
    (hφ_cont : Tendsto (fun τ ↦ φ τ y₀) (𝓝 0) (𝓝 y₀))
    (hΦ_lip : ∃ r > 0, ∃ C : ℝ, ∀ τ, |τ| < r → ∀ u ∈ Metric.ball y₀ r,
      ∀ v ∈ Metric.ball y₀ r, ‖(Φ τ u - u) - (Φ τ v - v)‖ ≤ C * |τ| * ‖u - v‖)
    (he_cd : ContDiffAt ℝ (p + 2) (fun q : ℝ × E ↦ Φ q.1 q.2 - φ q.1 q.2) (0, y₀))
    (hzero : ∀ y ∈ U, ∀ k ≤ p, iteratedDeriv k (fun τ ↦ Φ τ y - φ τ y) 0 = 0) :
    iteratedDeriv (p + 1) (fun τ ↦ Φ τ y₀ - φ τ y₀) 0 = 0 ∧
      ∃ δ > 0, ∃ M ≥ 0, ∀ τ, |τ| < δ → ‖Φ τ y₀ - φ τ y₀‖ ≤ M * |τ| ^ (p + 2) := by
  obtain ⟨r, hr, C, hlip⟩ := hΦ_lip
  refine even_order_of_contDiffAt_pos hp hU hy₀ hτ₀ hΦ_sym hφ_sym hφ_cont
    ⟨r / 2, half_pos hr, C, fun τ hτ u hu v hv ↦ ?_⟩ he_cd hzero
  have hτ_lt : |τ| < r := by rw [abs_of_pos hτ.1]; linarith [hτ.2]
  simpa [abs_of_pos hτ.1] using hlip τ hτ_lt u (Metric.ball_subset_ball (by linarith) hu) v
    (Metric.ball_subset_ball (by linarith) hv)

/-- **Smooth (`ContDiffOn`) Even-Order Theorem for Symmetric Methods**: `ContDiffOn` version on
`Ioo (-τ₁) τ₁ ×ˢ U`. -/
theorem hasLocalOrder_even_of_contDiff_isSymmetricMethod {Φ φ : ℝ → E → E} {U : Set E}
    {y₀ : E} {τ₀ τ₁ : ℝ} {p : ℕ} (hp : Odd p) (hU : IsOpen U) (hy₀ : y₀ ∈ U)
    (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁)
    (hΦ_sym : ∀ τ, |τ| < τ₀ → Φ (-τ) (Φ τ y₀) = y₀)
    (hφ_sym : ∀ τ, |τ| < τ₀ → φ (-τ) (φ τ y₀) = y₀)
    (hφ_cont : Tendsto (fun τ ↦ φ τ y₀) (𝓝 0) (𝓝 y₀))
    (hΦ_lip : ∃ r > 0, ∃ C : ℝ, ∀ τ, |τ| < r → ∀ u ∈ Metric.ball y₀ r,
      ∀ v ∈ Metric.ball y₀ r, ‖(Φ τ u - u) - (Φ τ v - v)‖ ≤ C * |τ| * ‖u - v‖)
    (he_cd : ContDiffOn ℝ (p + 2) (fun q : ℝ × E ↦ Φ q.1 q.2 - φ q.1 q.2)
      (Set.Ioo (-τ₁) τ₁ ×ˢ U))
    (hzero : ∀ y ∈ U, ∀ k ≤ p, iteratedDeriv k (fun τ ↦ Φ τ y - φ τ y) 0 = 0) :
    iteratedDeriv (p + 1) (fun τ ↦ Φ τ y₀ - φ τ y₀) 0 = 0 ∧
      ∃ δ > 0, ∃ M ≥ 0, ∀ τ, |τ| < δ → ‖Φ τ y₀ - φ τ y₀‖ ≤ M * |τ| ^ (p + 2) :=
  hasLocalOrder_even_of_contDiffAt_isSymmetricMethod hp hU hy₀ hτ₀ hΦ_sym hφ_sym hφ_cont hΦ_lip
    (he_cd.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨neg_lt_zero.mpr hτ₁, hτ₁⟩, hy₀⟩)) hzero

/-- **Order-Two Upgrade for First-Order Consistent Symmetric Methods** (`p = 1`): if `Φ` is
symmetric near `(0, y₀)` (`IsSymmetricMethod Φ U τ₀`), `Φ 0 y = φ 0 y` and
`deriv (fun τ ↦ Φ τ y - φ τ y) 0 = 0` on `U`, `Φ τ y - φ τ y` is `C^3` on `Ioo (-τ₁) τ₁ ×ˢ U`,
and `Φ τ y - y` is locally Lipschitz in `y` of order `|τ|`, then `iteratedDeriv 2` vanishes at `0`
and `‖Φ τ y₀ - φ τ y₀‖ ≤ M * |τ| ^ 3` near `0`. -/
theorem order_two_of_isSymmetricMethod_order_one {Φ φ : ℝ → E → E} {U : Set E}
    {y₀ : E} {τ₀ τ₁ : ℝ} (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁)
    (hΦ_sym : IsSymmetricMethod Φ U τ₀)
    (hφ_sym : ∀ τ, |τ| < τ₀ → φ (-τ) (φ τ y₀) = y₀)
    (hφ_cont : Tendsto (fun τ ↦ φ τ y₀) (𝓝 0) (𝓝 y₀))
    (hΦ_lip : ∃ r > 0, ∃ C : ℝ, ∀ τ, |τ| < r → ∀ u ∈ Metric.ball y₀ r,
      ∀ v ∈ Metric.ball y₀ r, ‖(Φ τ u - u) - (Φ τ v - v)‖ ≤ C * |τ| * ‖u - v‖)
    (he_cd : ContDiffOn ℝ 3 (fun q : ℝ × E ↦ Φ q.1 q.2 - φ q.1 q.2) (Set.Ioo (-τ₁) τ₁ ×ˢ U))
    (hcons₀ : ∀ y ∈ U, Φ 0 y = φ 0 y)
    (hcons₁ : ∀ y ∈ U, deriv (fun τ ↦ Φ τ y - φ τ y) 0 = 0) :
    iteratedDeriv 2 (fun τ ↦ Φ τ y₀ - φ τ y₀) 0 = 0 ∧
      ∃ δ > 0, ∃ M ≥ 0, ∀ τ, |τ| < δ → ‖Φ τ y₀ - φ τ y₀‖ ≤ M * |τ| ^ 3 := by
  refine hasLocalOrder_even_of_contDiff_isSymmetricMethod (p := 1) odd_one hU hy₀ hτ₀ hτ₁
    (fun τ hτ ↦ hΦ_sym.at hτ hy₀) hφ_sym hφ_cont hΦ_lip he_cd (fun y hy k hk ↦ ?_)
  interval_cases k
  · simp [hcons₀ y hy]
  · simpa [iteratedDeriv_one] using hcons₁ y hy

/-- Automatic-Lipschitz `ContDiffOn ℝ 3` order-two upgrade: when both `Φ` and `φ` are `C^3` on
`Ioo (-τ₁) τ₁ ×ˢ U` with `Φ 0 y = y` on `U`, local Lipschitz regularity of `Φ τ y - y` is derived
automatically via `exists_lipschitz_increment_of_contDiffAt`. -/
theorem order_two_of_contDiff_isSymmetricMethod_order_one {Φ φ : ℝ → E → E} {U : Set E}
    {y₀ : E} {τ₀ τ₁ : ℝ} (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁)
    (hΦ_sym : IsSymmetricMethod Φ U τ₀)
    (hφ_sym : ∀ τ, |τ| < τ₀ → φ (-τ) (φ τ y₀) = y₀)
    (hφ_cont : Tendsto (fun τ ↦ φ τ y₀) (𝓝 0) (𝓝 y₀))
    (hΦ_cd : ContDiffOn ℝ 3 (Function.uncurry Φ) (Set.Ioo (-τ₁) τ₁ ×ˢ U))
    (hφ_cd : ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioo (-τ₁) τ₁ ×ˢ U))
    (hΦ₀ : ∀ y ∈ U, Φ 0 y = y)
    (hcons₀ : ∀ y ∈ U, Φ 0 y = φ 0 y)
    (hcons₁ : ∀ y ∈ U, deriv (fun τ ↦ Φ τ y - φ τ y) 0 = 0) :
    iteratedDeriv 2 (fun τ ↦ Φ τ y₀ - φ τ y₀) 0 = 0 ∧
      ∃ δ > 0, ∃ M ≥ 0, ∀ τ, |τ| < δ → ‖Φ τ y₀ - φ τ y₀‖ ≤ M * |τ| ^ 3 := by
  have hmem : (Set.Ioo (-τ₁) τ₁ ×ˢ U) ∈ 𝓝 ((0 : ℝ), y₀) :=
    (isOpen_Ioo.prod hU).mem_nhds ⟨⟨neg_lt_zero.mpr hτ₁, hτ₁⟩, hy₀⟩
  have hΦ_zero_ev : ∀ᶠ y in 𝓝 y₀, Φ 0 y = y :=
    Filter.eventually_of_mem (hU.mem_nhds hy₀) fun y hy ↦ hΦ₀ y hy
  exact order_two_of_isSymmetricMethod_order_one hU hy₀ hτ₀ hτ₁ hΦ_sym hφ_sym hφ_cont
    (exists_lipschitz_increment_of_contDiffAt ((hΦ_cd.contDiffAt hmem).of_le (by norm_num))
      hΦ_zero_ev)
    (hΦ_cd.sub hφ_cd) hcons₀ hcons₁

end ContDiffEvenOrder

/-! ### 4. Second-Order Global Convergence via Grönwall Envelope -/

section GlobalConvergence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **$O(h^2)$ Global Convergence of Consistent Symmetric One-Step Methods**: let `v : E → E` be
globally `K`-Lipschitz and `C^3`, with exact flow `φ := TauCeti.flowOfLipschitz v hv`. Suppose `Φ`
is symmetric on open `U` for `|τ| < τ₁`, `C^3` on `Ioo (-τ₁) τ₁ ×ˢ U`, satisfies
`HasLipschitzIncrement Φ h₀ Λ` (`0 ≤ Λ`, `0 < h₀`), and is first-order consistent with `v`
(`Φ 0 y = y` and `deriv (fun τ ↦ Φ τ y) 0 = v y` on `U`). If the exact trajectory
`t ↦ φ t x₀` stays in `U` for `t ∈ [0, T]`, then there exist `h₁ ∈ (0, h₀]` and `C_loc ≥ 0` such
that for every `h ∈ (0, h₁]`, every `y₀ : E`, and `n * h ≤ T`,
`‖(Φ h)^[n] y₀ - φ (n * h) x₀‖ ≤ exp(Λ * (n * h)) * ‖y₀ - x₀‖ + C_loc * h ^ 2 * ψ_Λ(n * h)`. -/
theorem norm_iterate_sub_flowOfLipschitz_le_of_isSymmetricMethod {v : E → E} {K : NNReal}
    (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ 3 v)
    {Φ : ℝ → E → E} {U : Set E} {τ₁ h₀ Λ T : ℝ} (x₀ : E)
    (hU : IsOpen U) (hτ₁ : 0 < τ₁) (hh₀ : 0 < h₀) (hΛ : 0 ≤ Λ)
    (hΦ_sym : IsSymmetricMethod Φ U τ₁)
    (hΦ_lip : HasLipschitzIncrement Φ h₀ Λ)
    (hΦ_cd : ContDiffOn ℝ 3 (Function.uncurry Φ) (Set.Ioo (-τ₁) τ₁ ×ˢ U))
    (hΦ_cons₀ : ∀ y ∈ U, Φ 0 y = y)
    (hΦ_cons₁ : ∀ y ∈ U, deriv (fun τ ↦ Φ τ y) 0 = v y)
    (horbit : ∀ t ∈ Set.Icc 0 T, TauCeti.flowOfLipschitz v hv t x₀ ∈ U) :
    ∃ h₁ ∈ Set.Ioc 0 h₀, ∃ C_loc ≥ 0, ∀ {h : ℝ}, h ∈ Set.Ioc 0 h₁ →
      ∀ (y₀ : E) {n : ℕ}, (n : ℝ) * h ≤ T →
        ‖(Φ h)^[n] y₀ - TauCeti.flowOfLipschitz v hv (n * h) x₀‖ ≤
          Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ +
            C_loc * h ^ 2 * gronwallEnvelope Λ (n * h) := by
  let φ : ℝ → E → E := fun τ z ↦ TauCeti.flowOfLipschitz v hv τ z
  let F : ℝ × E → E := fun q ↦ Φ q.1 q.2 - φ q.1 q.2
  have hF_cd : ContDiffOn ℝ 3 F (Set.Ioo (-τ₁) τ₁ ×ˢ U) :=
    hΦ_cd.sub (TauCeti.contDiff_flowOfLipschitz 2 v hv (by exact_mod_cast hv_cd)).contDiffOn
  have hcons₀ : ∀ y ∈ U, Φ 0 y = φ 0 y := fun y hy ↦
    (hΦ_cons₀ y hy).trans (Flow.map_zero_apply (TauCeti.flowOfLipschitz v hv) y).symm
  have hcons₁ : ∀ y ∈ U, deriv (fun τ ↦ Φ τ y - φ τ y) 0 = 0 := fun y hy ↦ by
    have hmem := (isOpen_Ioo.prod hU).mem_nhds (x := ((0 : ℝ), y))
      ⟨⟨neg_lt_zero.mpr hτ₁, hτ₁⟩, hy⟩
    have hΦ_diff : DifferentiableAt ℝ (fun τ ↦ Φ τ y) 0 := by
      have h1 : DifferentiableAt ℝ (Function.uncurry Φ) (0, y) :=
        (hΦ_cd.contDiffAt hmem).differentiableAt (by norm_num)
      have hpair : DifferentiableAt ℝ (fun τ : ℝ ↦ (τ, y)) 0 := by fun_prop
      exact h1.comp 0 hpair
    have hφ_deriv : HasDerivAt (fun τ ↦ φ τ y) (v y) 0 := by
      have hd := TauCeti.hasDerivAt_flowOfLipschitz hv y 0
      rwa [Flow.map_zero_apply] at hd
    rw [deriv_fun_sub hΦ_diff hφ_deriv.differentiableAt, hΦ_cons₁ y hy, hφ_deriv.deriv, sub_self]
  have hderiv2_zero : ∀ y ∈ U, iteratedDeriv 2 (fun τ ↦ Φ τ y - φ τ y) 0 = 0 := fun y hy ↦
    (even_order_of_contDiffAt_pos (p := 1) odd_one hU hy hτ₁
      (fun _ hτ ↦ hΦ_sym.at hτ hy)
      (fun τ _ ↦ by dsimp only [φ]; rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply])
      (by
        have h0 : φ 0 y = y := Flow.map_zero_apply (TauCeti.flowOfLipschitz v hv) y
        have hcont : Continuous (fun τ : ℝ ↦ φ τ y) :=
          (TauCeti.flowOfLipschitz v hv).continuous continuous_id continuous_const
        have ht := hcont.continuousAt.tendsto (x := (0 : ℝ))
        rwa [h0] at ht)
      ⟨h₀, hh₀, Λ, fun _ hτ u _ v _ ↦ lip_pos_of_hasLipschitzIncrement hΦ_lip hτ u v⟩
      (hF_cd.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds (x := ((0 : ℝ), y))
        ⟨⟨neg_lt_zero.mpr hτ₁, hτ₁⟩, hy⟩))
      (fun z hz k hk ↦ by
        interval_cases k
        · simp [hcons₀ z hz]
        · simpa [iteratedDeriv_one] using hcons₁ z hz)).1
  let h₁ : ℝ := min (τ₁ / 2) h₀
  have hh₁_pos : 0 < h₁ := lt_min (half_pos hτ₁) hh₀
  let K_orb : Set E := (fun t ↦ φ t x₀) '' Set.Icc 0 T
  have hK_compact : IsCompact K_orb :=
    isCompact_Icc.image
      ((TauCeti.flowOfLipschitz v hv).continuous continuous_id continuous_const)
  have hprod_sub : Set.Icc 0 h₁ ×ˢ K_orb ⊆ Set.Ioo (-τ₁) τ₁ ×ˢ U := by
    rintro ⟨s, y⟩ ⟨hs, t, ht, rfl⟩
    have hh₁_lt : h₁ < τ₁ := (min_le_left _ _).trans_lt (half_lt_self hτ₁)
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, horbit t ht⟩
  have hF3_cont : ContinuousOn (iteratedFDeriv ℝ 3 F) (Set.Icc 0 h₁ ×ˢ K_orb) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hF_cd (isOpen_Ioo.prod hU) le_rfl).mono hprod_sub
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod hK_compact).exists_bound_of_continuousOn hF3_cont
  let M : ℝ := max M₀ 0
  let C_loc : ℝ := M / 2
  have hC_nn : 0 ≤ C_loc := div_nonneg (le_max_right _ _) zero_le_two
  have hΦ_lip₁ : HasLipschitzIncrement Φ h₁ Λ := fun τ hτ u v ↦
    (hasLipschitzIncrement_iff.mp hΦ_lip) τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩ u v
  refine ⟨h₁, ⟨hh₁_pos, min_le_right _ _⟩, C_loc, hC_nn, fun {h} hh y₀ {n} hnT ↦ ?_⟩
  refine norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope (p := 2) hv y₀ x₀ hΦ_lip₁ hΛ
    hC_nn (fun τ hτ t ht ↦ ?_) hh hnT
  have ht_T : t ∈ Set.Icc 0 T := ⟨ht.1, by linarith [ht.2, hτ.1]⟩
  let y : E := φ t x₀
  have hy_K : y ∈ K_orb := ⟨t, ht_T, rfl⟩
  have hy_U : y ∈ U := horbit t ht_T
  have hrem := norm_sub_taylor_Icc_zero_le (g := fun s ↦ F (s, y)) (C := M) (n := 2) hτ.1.le
    (fun s hs ↦ (hF_cd.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds
      (hprod_sub ⟨⟨hs.1, hs.2.trans hτ.2⟩, hy_K⟩))).comp s
      (contDiff_id.prodMk contDiff_const).contDiffAt)
    (fun k hk ↦ by
      interval_cases k
      · simp [F, hcons₀ y hy_U]
      · simpa [F, iteratedDeriv_one] using hcons₁ y hy_U
      · exact hderiv2_zero y hy_U)
    (fun s hs ↦ by
      have hs_mem : (s, y) ∈ Set.Icc 0 h₁ ×ˢ K_orb := ⟨⟨hs.1, hs.2.trans hτ.2⟩, hy_K⟩
      have hFs := hF_cd.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds (hprod_sub hs_mem))
      change ‖iteratedDeriv 3 (fun u ↦ F (u, y)) s‖ ≤ M
      rw [iteratedDeriv_uncurry_eq 3 hFs]
      have h1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 3 F (s, y))
        (fun _ : Fin 3 ↦ ((1 : ℝ), (0 : E)))
      have hprod1 : (∏ _ : Fin 3, ‖((1 : ℝ), (0 : E))‖) = 1 := by simp
      rw [hprod1, mul_one] at h1
      exact h1.trans ((hM₀ (s, y) hs_mem).trans (le_max_left _ _)))
  rw [localTruncationDefect_apply]
  dsimp only [F, φ, y] at hrem
  exact hrem.trans_eq (by dsimp only [C_loc]; norm_num [Nat.factorial]; ring)

/-- Uniform $O(h^2)$ global error bound on a compact horizon `[0, T]` under the hypotheses of
`norm_iterate_sub_flowOfLipschitz_le_of_isSymmetricMethod`. -/
theorem exists_global_order_two_of_isSymmetricMethod {v : E → E} {K : NNReal}
    (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ 3 v)
    {Φ : ℝ → E → E} {U : Set E} {τ₁ h₀ Λ T : ℝ} (x₀ : E)
    (hU : IsOpen U) (hτ₁ : 0 < τ₁) (hh₀ : 0 < h₀) (hΛ : 0 ≤ Λ)
    (hΦ_sym : IsSymmetricMethod Φ U τ₁)
    (hΦ_lip : HasLipschitzIncrement Φ h₀ Λ)
    (hΦ_cd : ContDiffOn ℝ 3 (Function.uncurry Φ) (Set.Ioo (-τ₁) τ₁ ×ˢ U))
    (hΦ_cons₀ : ∀ y ∈ U, Φ 0 y = y)
    (hΦ_cons₁ : ∀ y ∈ U, deriv (fun τ ↦ Φ τ y) 0 = v y)
    (horbit : ∀ t ∈ Set.Icc 0 T, TauCeti.flowOfLipschitz v hv t x₀ ∈ U) :
    ∃ h₁ ∈ Set.Ioc 0 h₀, ∃ C ≥ 0, ∀ {h : ℝ}, h ∈ Set.Ioc 0 h₁ →
      ∀ (y₀ : E) {n : ℕ}, (n : ℝ) * h ≤ T →
        ‖(Φ h)^[n] y₀ - TauCeti.flowOfLipschitz v hv (n * h) x₀‖ ≤
          Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ + C * h ^ 2 := by
  obtain ⟨h₁, hh₁, C_loc, hC_loc, hbound⟩ :=
    norm_iterate_sub_flowOfLipschitz_le_of_isSymmetricMethod hv hv_cd x₀ hU hτ₁ hh₀ hΛ
      hΦ_sym hΦ_lip hΦ_cd hΦ_cons₀ hΦ_cons₁ horbit
  refine ⟨h₁, hh₁, C_loc * gronwallEnvelope Λ (max T 0),
    mul_nonneg hC_loc (gronwallEnvelope_nonneg hΛ (le_max_right _ _)), fun {h} hh y₀ {n} hnT ↦ ?_⟩
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hh.1.le).trans hnT
  have henv : gronwallEnvelope Λ (n * h) ≤ gronwallEnvelope Λ (max T 0) := by
    rw [max_eq_left hT_nn]
    rcases hΛ.eq_or_lt with hΛ0 | hΛ_pos
    · simp [← hΛ0, hnT]
    · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnT hΛ)) 1) hΛ
  have hmul : C_loc * h ^ 2 * gronwallEnvelope Λ (n * h) ≤
      C_loc * gronwallEnvelope Λ (max T 0) * h ^ 2 := by
    rw [mul_assoc, mul_comm (h ^ 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left henv hC_loc) (sq_nonneg h)
  exact (hbound hh y₀ hnT).trans (add_le_add le_rfl hmul)

end GlobalConvergence

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Trapezoidal / implicit midpoint (Cayley) one-step map `((1 + τ / 2) / (1 - τ / 2)) • y` for
the linear ODE `y' = y`. -/
noncomputable def cayleyStep {E : Type*} [SMul ℝ E] (τ : ℝ) (y : E) : E :=
  ((1 + τ / 2) / (1 - τ / 2)) • y

/-- Definitional unfolding of `cayleyStep`. -/
lemma cayleyStep_def {E : Type*} [SMul ℝ E] (τ : ℝ) (y : E) :
    cayleyStep τ y = ((1 + τ / 2) / (1 - τ / 2)) • y := rfl

/-- Evaluation formula for `cayleyStep`. -/
@[simp, grind =] lemma cayleyStep_apply {E : Type*} [SMul ℝ E] (τ : ℝ) (y : E) :
    cayleyStep τ y = ((1 + τ / 2) / (1 - τ / 2)) • y := rfl

/-- Implicit trapezoidal step relation `y₁ - y₀ = (τ / 2) • (y₀ + y₁)` for `y' = y`. -/
def linearExpStepRel {E : Type*} [AddCommGroup E] [Module ℝ E] (τ : ℝ) (y₁ y₀ : E) : Prop :=
  y₁ - y₀ = (τ / 2) • (y₀ + y₁)

/-- Definitional unfolding of `linearExpStepRel`. -/
lemma linearExpStepRel_def {E : Type*} [AddCommGroup E] [Module ℝ E] (τ : ℝ) (y₁ y₀ : E) :
    linearExpStepRel τ y₁ y₀ = (y₁ - y₀ = (τ / 2) • (y₀ + y₁)) := rfl

/-- Characterization of `linearExpStepRel`. -/
@[simp, grind =] lemma linearExpStepRel_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℝ} {y₁ y₀ : E} : linearExpStepRel τ y₁ y₀ ↔ y₁ - y₀ = (τ / 2) • (y₀ + y₁) := Iff.rfl

/-- The implicit trapezoidal step relation `linearExpStepRel` is symmetric. -/
theorem isSymmetricStepRelation_linearExpStepRel {E : Type*} [AddCommGroup E] [Module ℝ E] :
    IsSymmetricStepRelation (linearExpStepRel (E := E)) := fun τ y₁ y₀ ↦ by
  simp only [linearExpStepRel_iff]
  constructor <;> intro h <;>
    simpa [neg_div, neg_smul, add_comm] using congrArg Neg.neg h

/-- For `|τ| < 2`, `linearExpStepRel τ y₁ y₀` holds if and only if `y₁ = cayleyStep τ y₀`. -/
theorem linearExpStepRel_iff_eq_cayleyStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℝ} (hτ : |τ| < 2) (y₁ y₀ : E) :
    linearExpStepRel τ y₁ y₀ ↔ y₁ = cayleyStep τ y₀ := by
  have hden : 1 - τ / 2 ≠ 0 := by linarith [(abs_lt.mp hτ).2]
  have h2τ : 2 - τ ≠ 0 := by linarith [(abs_lt.mp hτ).2]
  rw [linearExpStepRel_iff, cayleyStep_apply]
  constructor
  · intro h
    have hlin : (1 - τ / 2) • y₁ = (1 + τ / 2) • y₀ := by
      rw [sub_smul, add_smul, one_smul, one_smul]
      rw [smul_add] at h
      calc
        y₁ - (τ / 2) • y₁ = (y₁ - y₀) - (τ / 2) • y₁ + y₀ := by abel
        _ = ((τ / 2) • y₀ + (τ / 2) • y₁) - (τ / 2) • y₁ + y₀ := by rw [h]
        _ = y₀ + (τ / 2) • y₀ := by abel
    have hinv := congrArg ((1 - τ / 2)⁻¹ • ·) hlin
    rw [smul_smul, inv_mul_cancel₀ hden, one_smul, smul_smul, mul_comm _ (1 + τ / 2)] at hinv
    simpa [div_eq_mul_inv] using hinv
  · rintro rfl
    have hleft : ((1 + τ / 2) / (1 - τ / 2)) • y₀ - y₀ =
        ((1 + τ / 2) / (1 - τ / 2) - 1) • y₀ := by rw [sub_smul, one_smul]
    have hright : (τ / 2) • (y₀ + ((1 + τ / 2) / (1 - τ / 2)) • y₀) =
        (τ / 2 * (1 + (1 + τ / 2) / (1 - τ / 2))) • y₀ := by
      rw [smul_add, smul_smul, mul_add, mul_one, add_smul]
    rw [hleft, hright]
    congr 1
    field_simp [h2τ]
    ring

/-- Positive witness: `cayleyStep` is a symmetric one-step method on `Set.univ` for `|τ| < 2`,
derived via `isSymmetricMethod_of_isSymmetricStepRelation`. -/
theorem isSymmetricMethod_cayleyStep {E : Type*} [AddCommGroup E] [Module ℝ E] :
    IsSymmetricMethod (cayleyStep (E := E)) Set.univ 2 :=
  isSymmetricMethod_of_isSymmetricStepRelation Subset.rfl isSymmetricStepRelation_linearExpStepRel
    (fun _ hτ _ _ ↦ (linearExpStepRel_iff_eq_cayleyStep hτ _ _).mpr rfl)
    (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun _ hτ _ _ _ _ h1 h2 ↦
      ((linearExpStepRel_iff_eq_cayleyStep hτ _ _).mp h1).trans
        ((linearExpStepRel_iff_eq_cayleyStep hτ _ _).mp h2).symm)

section NormedWitnesses
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `cayleyStep` satisfies `HasLipschitzIncrement (cayleyStep (E := E)) 1 2` on `(0, 1]`. -/
theorem hasLipschitzIncrement_cayleyStep :
    HasLipschitzIncrement (cayleyStep (E := E)) 1 2 := by
  rw [hasLipschitzIncrement_iff]
  intro τ hτ u v
  rw [oneStepIncrement_of_ne_zero _ hτ.1.ne', oneStepIncrement_of_ne_zero _ hτ.1.ne',
    cayleyStep_apply, cayleyStep_apply]
  have h2τ : 2 - τ ≠ 0 := by linarith [hτ.2]
  have hcoeff : ∀ y : E, τ⁻¹ • (((1 + τ / 2) / (1 - τ / 2)) • y - y) = (1 - τ / 2)⁻¹ • y :=
    fun y ↦ by
      have hsub : ((1 + τ / 2) / (1 - τ / 2)) • y - y = (τ / (1 - τ / 2)) • y := by
        nth_rw 2 [← one_smul ℝ y]
        rw [← sub_smul]
        congr 1
        field_simp [h2τ]
        ring
      rw [hsub, smul_smul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hτ.1.ne', one_mul]
  rw [hcoeff u, hcoeff v, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv]
  have hden_pos : 0 < 1 - τ / 2 := by linarith [hτ.2]
  rw [abs_of_pos hden_pos]
  exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hden_pos).mpr (by linarith [hτ.2]))
    (norm_nonneg _)

private lemma cayley_contDiffOn :
    ContDiffOn ℝ 3 (fun q : ℝ × E ↦ cayleyStep q.1 q.2) (Set.Ioo (-2 : ℝ) 2 ×ˢ Set.univ) := by
  have hscalar : ContDiffOn ℝ 3 (fun q : ℝ × E ↦ (1 + q.1 / 2) / (1 - q.1 / 2))
      (Set.Ioo (-2 : ℝ) 2 ×ˢ Set.univ) :=
    ContDiffOn.div (contDiff_const.add (contDiff_fst.div_const 2)).contDiffOn
      (contDiff_const.sub (contDiff_fst.div_const 2)).contDiffOn (fun _ hq ↦ by linarith [hq.1.2])
  exact hscalar.smul contDiff_snd.contDiffOn

private lemma cayley_scalar_deriv_zero :
    deriv (fun τ : ℝ ↦ (1 + τ / 2) / (1 - τ / 2)) 0 = 1 := by
  have hd : HasDerivAt (fun τ : ℝ ↦ (1 + τ / 2) / (1 - τ / 2)) 1 0 := by
    have hnum : HasDerivAt (fun τ : ℝ ↦ 1 + τ / 2) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1
    have hden : HasDerivAt (fun τ : ℝ ↦ 1 - τ / 2) (-(1 / 2)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub 1
    convert hnum.div hden (by norm_num) using 1
    norm_num
  exact hd.deriv

private lemma deriv_cayleyStep_zero (y : E) : deriv (fun τ ↦ cayleyStep τ y) 0 = (1 : ℝ) • y := by
  have hc_diff : DifferentiableAt ℝ (fun τ : ℝ ↦ (1 + τ / 2) / (1 - τ / 2)) 0 :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hd1 : HasDerivAt (fun τ ↦ cayleyStep τ y) ((1 : ℝ) • y) 0 := by
    simpa [cayleyStep_apply] using
      (hc_diff.hasDerivAt.congr_deriv cayley_scalar_deriv_zero).smul_const y
  exact hd1.deriv

/-- Positive witness: `cayleyStep` on `y' = y` (`φ τ y = Real.exp τ • y`) is symmetric and has
vanishing second-order local truncation derivative and `O(|τ|^3)` local truncation error via
`order_two_of_isSymmetricMethod_order_one`. -/
theorem cayleyStep_local_order_three (y₀ : E) :
    iteratedDeriv 2 (fun τ ↦ cayleyStep τ y₀ - Real.exp τ • y₀) 0 = 0 ∧
      ∃ δ > 0, ∃ M ≥ 0, ∀ τ, |τ| < δ → ‖cayleyStep τ y₀ - Real.exp τ • y₀‖ ≤ M * |τ| ^ 3 := by
  let φ : ℝ → E → E := fun τ y ↦ Real.exp τ • y
  refine order_two_of_contDiff_isSymmetricMethod_order_one (φ := φ) isOpen_univ (Set.mem_univ y₀)
    zero_lt_two zero_lt_two isSymmetricMethod_cayleyStep
    (fun τ _ ↦ by simp [φ, smul_smul, ← Real.exp_add])
    (by
      have hcont : Continuous (fun τ : ℝ ↦ Real.exp τ • y₀) :=
        Real.continuous_exp.smul continuous_const
      simpa [φ] using hcont.tendsto 0)
    cayley_contDiffOn
    ((Real.contDiff_exp.comp contDiff_fst).smul contDiff_snd).contDiffOn
    (fun y _ ↦ by simp [cayleyStep_apply])
    (fun y _ ↦ by simp [cayleyStep_apply, φ])
    (fun y _ ↦ ?_)
  have hc_diff : DifferentiableAt ℝ (fun τ : ℝ ↦ (1 + τ / 2) / (1 - τ / 2)) 0 :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h1 : DifferentiableAt ℝ (fun τ ↦ cayleyStep τ y) 0 := hc_diff.smul_const y
  have hd2 : HasDerivAt (fun τ ↦ φ τ y) ((1 : ℝ) • y) 0 := by
    simpa [φ] using (Real.hasDerivAt_exp 0).smul_const y
  rw [deriv_fun_sub h1 hd2.differentiableAt, deriv_cayleyStep_zero y, hd2.deriv, sub_self]

/-- Positive global witness: on any complete real normed space `E`, `cayleyStep` achieves
$O(h^2)$ global convergence along the exact flow `Real.exp (n * h) • x₀` of `y' = y`. -/
theorem cayleyStep_global_order_two [CompleteSpace E] (T : ℝ) (x₀ : E) :
    ∃ h₁ ∈ Set.Ioc (0 : ℝ) 1, ∃ C ≥ 0, ∀ {h : ℝ}, h ∈ Set.Ioc 0 h₁ →
      ∀ (y₀ : E) {n : ℕ}, (n : ℝ) * h ≤ T →
        ‖(cayleyStep h)^[n] y₀ - Real.exp (n * h) • x₀‖ ≤
          Real.exp (2 * (n * h)) * ‖y₀ - x₀‖ + C * h ^ 2 := by
  have hv : LipschitzWith (1 : NNReal) (id : E → E) := LipschitzWith.id
  have hflow_eq : ∀ t : ℝ, TauCeti.flowOfLipschitz (id : E → E) hv t x₀ = Real.exp t • x₀ :=
    fun t ↦ by
      have h := TauCeti.eq_flowOfLipschitz hv (fun s ↦ by
        simpa using (Real.hasDerivAt_exp s).smul_const x₀) t
      simpa using h.symm
  obtain ⟨h₁, hh₁, C, hC, hconv⟩ := exists_global_order_two_of_isSymmetricMethod hv contDiff_id x₀
    isOpen_univ zero_lt_two zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
    isSymmetricMethod_cayleyStep hasLipschitzIncrement_cayleyStep cayley_contDiffOn
    (fun y _ ↦ by simp [cayleyStep_apply]) (fun y _ ↦ by simpa using deriv_cayleyStep_zero y)
    (fun _ _ ↦ Set.mem_univ _)
  refine ⟨h₁, hh₁, C, hC, fun {h} hh y₀ {n} hnT ↦ ?_⟩
  have hc := hconv hh y₀ hnT
  rwa [hflow_eq] at hc

/-- Sharpness of `Odd p` in `even_order_of_isSymmetricMethod`: at even order `p = 2`, the symmetric
`cayleyStep` has nonzero cubic error derivative `iteratedDeriv 3 = (1 / 2) • y₀ ≠ 0`. -/
theorem cayleyStep_third_deriv_ne_zero [Nontrivial E] :
    ∃ y₀ : E, iteratedDeriv 3 (fun τ ↦ cayleyStep τ y₀ - Real.exp τ • y₀) 0 = (1 / 2 : ℝ) • y₀ ∧
      iteratedDeriv 3 (fun τ ↦ cayleyStep τ y₀ - Real.exp τ • y₀) 0 ≠ 0 := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  let P : ℝ → ℝ := fun τ ↦ 1 + τ + τ ^ 2 / 2 + τ ^ 3 / 4
  let R : ℝ → ℝ := fun τ ↦ τ ^ 4 * ((1 / 8 : ℝ) / (1 - τ / 2))
  have heq : iteratedDeriv 3 (fun τ ↦ cayleyStep τ y₀ - Real.exp τ • y₀) 0 = (1 / 2 : ℝ) • y₀ := by
    have hev : (fun τ ↦ (1 + τ / 2) / (1 - τ / 2)) =ᶠ[𝓝 (0 : ℝ)] fun τ ↦ P τ + R τ := by
      filter_upwards [IsOpen.mem_nhds (isOpen_Iio' (2 : ℝ)) (by norm_num : (0 : ℝ) < 2)] with τ hτ
      have h2τ : 2 - τ ≠ 0 := by linarith [Set.mem_Iio.mp hτ]
      dsimp only [P, R]
      field_simp [h2τ]
      ring
    have hden_cd : ContDiffAt ℝ 3 (fun τ : ℝ ↦ (1 / 8 : ℝ) / (1 - τ / 2)) 0 :=
      contDiffAt_const.div (contDiffAt_const.sub (contDiffAt_id.div_const 2)) (by norm_num)
    have hP_cd : ContDiffAt ℝ 3 P 0 := by dsimp only [P]; fun_prop
    have hR_cd : ContDiffAt ℝ 3 R 0 := (contDiff_id.pow 4).contDiffAt.mul hden_cd
    have hP3 : iteratedDeriv 3 P 0 = 3 / 2 := by
      have hP_eq : P = fun τ : ℝ ↦ (1 + τ + τ ^ 2 / 2) + (1 / 4 : ℝ) * τ ^ 3 := by
        ext τ; dsimp only [P]; ring
      rw [hP_eq, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
        iteratedDeriv_const_mul (1 / 4 : ℝ) (by fun_prop), iteratedDeriv_fun_pow_zero]
      simp only [ite_true]
      have hdeg2 : iteratedDeriv 3 (fun τ : ℝ ↦ 1 + τ + τ ^ 2 / 2) 0 = 0 := by
        rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
          iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const,
          iteratedDeriv_fun_id_zero, ite_eq_right_iff.mpr (by decide), iteratedDeriv_div_const,
          iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr (by decide)]
        norm_num
      rw [hdeg2]
      norm_num [Nat.factorial]
    have hR3 : iteratedDeriv 3 R 0 = 0 := by
      have hmul := iteratedDeriv_mul (n := 3) (x := (0 : ℝ))
        (contDiff_id.pow 4).contDiffAt hden_cd
      change iteratedDeriv 3 R 0 = _ at hmul
      rw [hmul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < 4 := Nat.lt_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      simp only [id_eq]
      rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hi_lt.ne)]
      simp
    have hC3 : iteratedDeriv 3 (fun τ : ℝ ↦ (1 + τ / 2) / (1 - τ / 2)) 0 = 3 / 2 := by
      rw [hev.iteratedDeriv_eq 3, iteratedDeriv_fun_add hP_cd hR_cd, hP3, hR3, add_zero]
    have hC_cd : ContDiffAt ℝ 3 (fun τ : ℝ ↦ (1 + τ / 2) / (1 - τ / 2)) 0 :=
      (contDiffAt_const.add (contDiffAt_id.div_const 2)).div
        (contDiffAt_const.sub (contDiffAt_id.div_const 2)) (by norm_num)
    have hfunc_eq : (fun τ ↦ cayleyStep τ y₀ - Real.exp τ • y₀) =
        fun τ ↦ ((1 + τ / 2) / (1 - τ / 2) - Real.exp τ) • y₀ := by
      ext τ; simp [cayleyStep_apply, sub_smul]
    rw [hfunc_eq, iteratedDeriv_smul_const (hC_cd.sub Real.contDiff_exp.contDiffAt),
      iteratedDeriv_fun_sub hC_cd Real.contDiff_exp.contDiffAt, hC3,
      iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    norm_num
  refine ⟨y₀, heq, ?_⟩
  rw [heq]
  intro hzero
  exact hy₀ (by simpa [smul_smul] using congrArg ((2 : ℝ) • ·) hzero)

/-- Sharpness counterexample: Forward Euler `forwardEulerStep id τ y = y + τ • y` is
first-order consistent with `Real.exp τ • y`. -/
theorem forwardEulerStep_id_consistent_order_one (y₀ : E) :
    forwardEulerStep (id : E → E) 0 y₀ = Real.exp 0 • y₀ ∧
      deriv (fun τ ↦ forwardEulerStep (id : E → E) τ y₀ - Real.exp τ • y₀) 0 = 0 := by
  refine ⟨by simp [forwardEulerStep_apply], ?_⟩
  have h1 : HasDerivAt (fun τ : ℝ ↦ forwardEulerStep (id : E → E) τ y₀) (1 • y₀) 0 := by
    simpa [forwardEulerStep_apply] using ((hasDerivAt_id (0 : ℝ)).smul_const y₀).const_add y₀
  have h2 : HasDerivAt (fun τ ↦ Real.exp τ • y₀) (1 • y₀) 0 := by
    simpa using (Real.hasDerivAt_exp 0).smul_const y₀
  simpa using (h1.sub h2).deriv

/-- Sharpness counterexample: on any nontrivial normed space `E`, Forward Euler
`forwardEulerStep id` fails symmetry on every nonempty `{y₀}` (`y₀ ≠ 0`) and on `Set.univ` for
every `τ₀ > 0`. -/
theorem not_isSymmetricMethod_forwardEulerStep_id [Nontrivial E] :
    (∃ y₀ : E, ∀ τ₀ > 0, ¬ IsSymmetricMethod (forwardEulerStep (id : E → E)) {y₀} τ₀) ∧
      (∀ τ₀ > 0, ¬ IsSymmetricMethod (forwardEulerStep (id : E → E)) Set.univ τ₀) := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  have hpt : ∀ τ₀ > 0, ¬ IsSymmetricMethod (forwardEulerStep (id : E → E)) {y₀} τ₀ := by
    intro τ₀ hτ₀ hsym
    let τ : ℝ := min (τ₀ / 2) (1 / 2)
    have hτ_pos : 0 < τ := lt_min (half_pos hτ₀) (by norm_num)
    have hτ_lt : |τ| < τ₀ := by
      rw [abs_of_pos hτ_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hτ₀)
    have hid := hsym.at hτ_lt (Set.mem_singleton y₀)
    have hcalc : forwardEulerStep (id : E → E) (-τ) (forwardEulerStep (id : E → E) τ y₀) - y₀ =
        (-(τ ^ 2)) • y₀ := by
      simp only [forwardEulerStep_apply, id_eq]
      rw [smul_add, smul_smul, neg_mul, neg_smul, neg_smul, neg_smul, sq]
      abel
    rw [hid, sub_self] at hcalc
    exact hy₀ (smul_eq_zero.mp hcalc.symm |>.resolve_left
      (neg_ne_zero.mpr (pow_ne_zero 2 hτ_pos.ne')))
  exact ⟨⟨y₀, hpt⟩, fun τ₀ hτ₀ hsym ↦ hpt τ₀ hτ₀ (hsym.mono (Set.subset_univ _) le_rfl)⟩

/-- Forward Euler on `y' = y` has nonzero second derivative `-y₀` of local truncation error at
`τ = 0`. -/
theorem forwardEulerStep_id_second_deriv_ne_zero [Nontrivial E] :
    ∃ y₀ : E,
      iteratedDeriv 2 (fun τ ↦ forwardEulerStep (id : E → E) τ y₀ - Real.exp τ • y₀) 0 = -y₀ ∧
      iteratedDeriv 2 (fun τ ↦ forwardEulerStep (id : E → E) τ y₀ - Real.exp τ • y₀) 0 ≠ 0 := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  have heq : iteratedDeriv 2 (fun τ ↦ forwardEulerStep (id : E → E) τ y₀ - Real.exp τ • y₀) 0 =
      -y₀ := by
    have hfunc : (fun τ ↦ forwardEulerStep (id : E → E) τ y₀ - Real.exp τ • y₀) =
        fun τ ↦ (1 + τ - Real.exp τ) • y₀ := by
      ext τ; simp only [forwardEulerStep_apply, id_eq, sub_smul, add_smul, one_smul]
    have hcd : ContDiffAt ℝ 2 (fun τ : ℝ ↦ 1 + τ - Real.exp τ) 0 := by fun_prop
    rw [hfunc, iteratedDeriv_smul_const hcd,
      iteratedDeriv_fun_sub (by fun_prop) Real.contDiff_exp.contDiffAt,
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const,
      iteratedDeriv_fun_id_zero, ite_eq_right_iff.mpr (by decide),
      iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    simp
  exact ⟨y₀, heq, heq.symm ▸ neg_ne_zero.mpr hy₀⟩

/-- Forward Euler on `y' = y` fails `O(|τ|^3)` local truncation error despite being consistent of
odd order `1`. -/
theorem forwardEulerStep_id_not_local_order_three [Nontrivial E] :
    ∃ y₀ : E, ¬ ∃ δ > 0, ∃ M : ℝ,
      ∀ τ, |τ| < δ → ‖forwardEulerStep (id : E → E) τ y₀ - Real.exp τ • y₀‖ ≤ M * |τ| ^ 3 := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  refine ⟨y₀, ?_⟩
  rintro ⟨δ, hδ, M, hM⟩
  have hy_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let τ : ℝ := min (δ / 2) (‖y₀‖ / (4 * M'))
  have hτ_pos : 0 < τ := lt_min (half_pos hδ) (div_pos hy_pos (by positivity))
  have hτ_lt : |τ| < δ := by
    rw [abs_of_pos hτ_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hbound := hM τ hτ_lt
  have hfunc : forwardEulerStep (id : E → E) τ y₀ - Real.exp τ • y₀ =
      (1 + τ - Real.exp τ) • y₀ := by
    simp only [forwardEulerStep_apply, id_eq, sub_smul, add_smul, one_smul]
  rw [hfunc, norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos] at hbound
  have hexp_ge : 1 + τ + τ ^ 2 / 2 ≤ Real.exp τ := by
    have hsum := Real.sum_le_exp_of_nonneg hτ_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have habs_ge : τ ^ 2 / 2 ≤ |1 + τ - Real.exp τ| := by
    rw [abs_of_neg (by linarith [sq_pos_of_pos hτ_pos])]; linarith
  have hlow : (τ ^ 2 / 2) * ‖y₀‖ ≤ M' * τ ^ 3 := calc
    (τ ^ 2 / 2) * ‖y₀‖ ≤ |1 + τ - Real.exp τ| * ‖y₀‖ :=
      mul_le_mul_of_nonneg_right habs_ge (norm_nonneg _)
    _ ≤ M * τ ^ 3 := hbound
    _ ≤ M' * τ ^ 3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hτ_pos.le 3)
  have hdiv : ‖y₀‖ / 2 ≤ M' * τ := le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos hτ_pos)
  have h4 : M' * τ ≤ ‖y₀‖ / 4 := calc
    M' * τ ≤ M' * (‖y₀‖ / (4 * M')) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM'_pos.le
    _ = ‖y₀‖ / 4 := by field_simp [hM'_pos.ne']
  linarith

end NormedWitnesses

end Witnesses

end NumericalAnalysis
