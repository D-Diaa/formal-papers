module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Adjoint and Symmetric One-Step Flows and Logarithmic Divided Differences

Local adjointness, time-reversal symmetry, swap-symmetric implicit step relations, the
Hairer–Lubich–Wanner even-order theorem for symmetric one-step numerical flows on real normed
spaces, scalar Padé-$(1, 1)$ trapezoidal and Forward Euler sharpness witnesses, and the logarithmic
divided-difference kernel for entropy- and positivity-preserving discretizations.

## Main declarations

- `NumericalAnalysis.IsAdjointOneStepOn`, `NumericalAnalysis.IsSymmetricOneStepOn`,
  `NumericalAnalysis.IsSymmetricStepRel`, `NumericalAnalysis.IsSwapSymmetricOneStep`,
  `NumericalAnalysis.IsOfOrderOn`, `NumericalAnalysis.IsExactOrderOn`: local adjoint pairs,
  time-symmetric one-step numerical flows, time-reversal symmetric step relations, swap-symmetric
  discrete vector fields, and local/exact order of accuracy on open state sets.
- `NumericalAnalysis.IsSwapSymmetricOneStep.isSymmetricStepRel_oneStepEq`,
  `NumericalAnalysis.isSymmetricOneStepOn_of_locallyUnique_oneStep`: relational step symmetry and
  local flow symmetry from swap-symmetric implicit one-step discretizations.
- `NumericalAnalysis.IsSymmetricOneStepOn.isOfOrderOn_succ_of_odd`,
  `NumericalAnalysis.IsSymmetricOneStepOn.isOfOrderOn_two_of_one`,
  `NumericalAnalysis.IsSymmetricOneStepOn.even_of_isExactOrderOn`: Hairer–Lubich–Wanner even-order
  promotion for jointly $C^{p+2}$ locally time-symmetric one-step flows on real normed spaces.
- `NumericalAnalysis.expLinearFlow`, `NumericalAnalysis.trapezoidalLinearStep`,
  `NumericalAnalysis.eulerLinearStep`,
  `NumericalAnalysis.isExactOrderOn_trapezoidalLinearStep_two`,
  `NumericalAnalysis.not_isSymmetricOneStepOn_eulerLinearStep`,
  `NumericalAnalysis.isExactOrderOn_eulerLinearStep_one`: scalar benchmark witnesses contrasting
  even exact order of symmetric Padé-$(1, 1)$ steps with odd exact order of asymmetric Forward
  Euler steps.
- `NumericalAnalysis.logDivDiff`, `NumericalAnalysis.logDivDiff_pos`,
  `NumericalAnalysis.min_le_logDivDiff`, `NumericalAnalysis.logDivDiff_le_max`,
  `NumericalAnalysis.abs_logDivDiff_sub_one_le`, `NumericalAnalysis.continuousOn_logDivDiff`,
  `NumericalAnalysis.sub_mul_inv_mul_logDivDiff_div`,
  `NumericalAnalysis.inv_mul_logDivDiff_div_comm`,
  `NumericalAnalysis.complex_inv_mul_div_sub_one_ne_of_exp_eq_neg_one`: logarithmic
  divided-difference kernel, reciprocal sandwich and consistency bounds, telescoping identity,
  reciprocal swap symmetry, and opposite-sign complex obstruction.
-/

@[expose] public section

open scoped Topology

namespace NumericalAnalysis

/-! ### 1. Adjoint and Time-Symmetric One-Step Flows and Relational Step Symmetry -/

section RelationalStep

/-- A non-autonomous one-step relation `R τ t x₁ x₀` is time-reversal symmetric if reversing the
step size `τ ↦ -τ`, advancing the base time `t ↦ t + τ`, and exchanging the endpoints `(x₁, x₀)`
preserves the relation. -/
def IsSymmetricStepRel {α : Type*} (R : ℝ → ℝ → α → α → Prop) : Prop :=
  ∀ τ t x₁ x₀, R (-τ) (t + τ) x₀ x₁ ↔ R τ t x₁ x₀

/-- Definitional unfolding of `IsSymmetricStepRel`. -/
lemma isSymmetricStepRel_def {α : Type*} (R : ℝ → ℝ → α → α → Prop) :
    IsSymmetricStepRel R = (∀ τ t x₁ x₀, R (-τ) (t + τ) x₀ x₁ ↔ R τ t x₁ x₀) := rfl

@[simp, grind =] lemma isSymmetricStepRel_iff {α : Type*} {R : ℝ → ℝ → α → α → Prop} :
    IsSymmetricStepRel R ↔ ∀ τ t x₁ x₀, R (-τ) (t + τ) x₀ x₁ ↔ R τ t x₁ x₀ := Iff.rfl

/-- A non-autonomous discrete one-step vector field `fDisc τ t x₁ x₀` is swap-symmetric if
`fDisc (-τ) (t + τ) x₀ x₁ = fDisc τ t x₁ x₀` for all `τ, t` and endpoints `x₁, x₀`. -/
def IsSwapSymmetricOneStep {α β : Type*} (fDisc : ℝ → ℝ → α → α → β) : Prop :=
  ∀ τ t x₁ x₀, fDisc (-τ) (t + τ) x₀ x₁ = fDisc τ t x₁ x₀

/-- Definitional unfolding of `IsSwapSymmetricOneStep`. -/
lemma isSwapSymmetricOneStep_def {α β : Type*} (fDisc : ℝ → ℝ → α → α → β) :
    IsSwapSymmetricOneStep fDisc = (∀ τ t x₁ x₀, fDisc (-τ) (t + τ) x₀ x₁ = fDisc τ t x₁ x₀) := rfl

@[simp, grind =] lemma isSwapSymmetricOneStep_iff {α β : Type*} {fDisc : ℝ → ℝ → α → α → β} :
    IsSwapSymmetricOneStep fDisc ↔ ∀ τ t x₁ x₀, fDisc (-τ) (t + τ) x₀ x₁ = fDisc τ t x₁ x₀ :=
  Iff.rfl

/-- If a discrete vector field `fDisc` is swap-symmetric on an `ℝ`-module `E`, then the implicit
one-step equation `τ⁻¹ • (x₁ - x₀) = fDisc τ t x₁ x₀` defines a time-reversal symmetric step
relation. -/
theorem IsSwapSymmetricOneStep.isSymmetricStepRel_oneStepEq {E : Type*} [AddCommGroup E]
    [Module ℝ E] {fDisc : ℝ → ℝ → E → E → E} (hf : IsSwapSymmetricOneStep fDisc) :
    IsSymmetricStepRel (fun τ t x₁ x₀ ↦ τ⁻¹ • (x₁ - x₀) = fDisc τ t x₁ x₀) := by
  intro τ t x₁ x₀
  dsimp only
  have hlhs : (-τ)⁻¹ • (x₀ - x₁) = τ⁻¹ • (x₁ - x₀) := by
    rw [inv_neg, ← neg_sub x₁ x₀, neg_smul_neg]
  rw [hlhs, hf τ t x₁ x₀]

end RelationalStep

section AdjointAndSymmetric

variable {E : Type*} [PseudoMetricSpace E]

/-- Two step-size-indexed maps `Φ, Ψ : ℝ → E → E` are locally adjoint on `U` if around every
`x₀ ∈ U` there exist `r > 0` and `δ > 0` with `Metric.ball x₀ r ⊆ U` such that `Ψ (-τ) (Φ τ x) = x`
and `Φ (-τ) (Ψ τ x) = x` for all `x ∈ Metric.ball x₀ r` and `|τ| < δ`. -/
def IsAdjointOneStepOn (Φ Ψ : ℝ → E → E) (U : Set E) : Prop :=
  ∀ x₀ ∈ U, ∃ r > 0, ∃ δ > 0, Metric.ball x₀ r ⊆ U ∧
    ∀ x ∈ Metric.ball x₀ r, ∀ τ, |τ| < δ → Ψ (-τ) (Φ τ x) = x ∧ Φ (-τ) (Ψ τ x) = x

/-- Definitional unfolding of `IsAdjointOneStepOn`. -/
lemma isAdjointOneStepOn_def (Φ Ψ : ℝ → E → E) (U : Set E) :
    IsAdjointOneStepOn Φ Ψ U = (∀ x₀ ∈ U, ∃ r > 0, ∃ δ > 0, Metric.ball x₀ r ⊆ U ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ τ, |τ| < δ → Ψ (-τ) (Φ τ x) = x ∧ Φ (-τ) (Ψ τ x) = x) := rfl

@[simp, grind =] lemma isAdjointOneStepOn_iff {Φ Ψ : ℝ → E → E} {U : Set E} :
    IsAdjointOneStepOn Φ Ψ U ↔ ∀ x₀ ∈ U, ∃ r > 0, ∃ δ > 0, Metric.ball x₀ r ⊆ U ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ τ, |τ| < δ → Ψ (-τ) (Φ τ x) = x ∧ Φ (-τ) (Ψ τ x) = x := Iff.rfl

/-- Local adjointness of one-step families on `U` is a symmetric relation. -/
theorem IsAdjointOneStepOn.symm {Φ Ψ : ℝ → E → E} {U : Set E} (h : IsAdjointOneStepOn Φ Ψ U) :
    IsAdjointOneStepOn Ψ Φ U := by
  intro x₀ hx₀
  obtain ⟨r, hr, δ, hδ, hball, hadj⟩ := h x₀ hx₀
  exact ⟨r, hr, δ, hδ, hball, fun x hx τ hτ ↦ (hadj x hx τ hτ).symm⟩

/-- Symmetry equivalence for `IsAdjointOneStepOn`. -/
@[grind =] theorem isAdjointOneStepOn_comm {Φ Ψ : ℝ → E → E} {U : Set E} :
    IsAdjointOneStepOn Φ Ψ U ↔ IsAdjointOneStepOn Ψ Φ U :=
  ⟨IsAdjointOneStepOn.symm, IsAdjointOneStepOn.symm⟩

/-- Local germ uniqueness of the adjoint one-step flow: if `Ψ₁` and `Ψ₂` are both locally adjoint
to `Φ` on `U`, and `Function.uncurry Ψ₁` is continuous at `(0, x₀)` with `Ψ₁ 0 x₀ = x₀` for
`x₀ ∈ U`, then `Ψ₁ τ x = Ψ₂ τ x` for all `(τ, x)` sufficiently close to `(0, x₀)`. -/
theorem IsAdjointOneStepOn.exists_ball_eq_of_continuousAt {Φ Ψ₁ Ψ₂ : ℝ → E → E} {U : Set E}
    {x₀ : E} (h₁ : IsAdjointOneStepOn Φ Ψ₁ U) (h₂ : IsAdjointOneStepOn Φ Ψ₂ U) (hx₀ : x₀ ∈ U)
    (hΨ₁_zero : Ψ₁ 0 x₀ = x₀) (hΨ₁_cont : ContinuousAt (Function.uncurry Ψ₁) (0, x₀)) :
    ∃ r > 0, ∃ δ > 0, Metric.ball x₀ r ⊆ U ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ τ, |τ| < δ → Ψ₁ τ x = Ψ₂ τ x := by
  obtain ⟨r₁, hr₁, δ₁, hδ₁, hball₁, hadj₁⟩ := h₁ x₀ hx₀
  obtain ⟨r₂, hr₂, δ₂, hδ₂, _, hadj₂⟩ := h₂ x₀ hx₀
  have hmem : Function.uncurry Ψ₁ ⁻¹' Metric.ball x₀ r₂ ∈ 𝓝 (0, x₀) := by
    apply hΨ₁_cont.preimage_mem_nhds
    rw [Function.uncurry_apply_pair, hΨ₁_zero]
    exact Metric.ball_mem_nhds x₀ hr₂
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨min r₁ η, lt_min hr₁ hη, min (min δ₁ δ₂) η, lt_min (lt_min hδ₁ hδ₂) hη,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁, fun x hx τ hτ ↦ ?_⟩
  have hx₁ : x ∈ Metric.ball x₀ r₁ := Metric.ball_subset_ball (min_le_left _ _) hx
  have hxη : dist x x₀ < η := lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
  have hτ₁ : |τ| < δ₁ := lt_of_lt_of_le hτ ((min_le_left _ _).trans (min_le_left _ _))
  have hτ₂ : |-τ| < δ₂ := by
    rw [abs_neg]
    exact lt_of_lt_of_le hτ ((min_le_left _ _).trans (min_le_right _ _))
  have hpair : (τ, x) ∈ Metric.ball ((0 : ℝ), x₀) η := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using lt_of_lt_of_le hτ (min_le_right _ _), hxη⟩
  have hinv₁ : Φ (-τ) (Ψ₁ τ x) = x := (hadj₁ x hx₁ τ hτ₁).2
  have hinv₂ : Ψ₂ (-(-τ)) (Φ (-τ) (Ψ₁ τ x)) = Ψ₁ τ x := (hadj₂ (Ψ₁ τ x) (hη_sub hpair) (-τ) hτ₂).1
  simpa [neg_neg, hinv₁] using hinv₂.symm

/-- A one-step numerical flow `Φ : ℝ → E → E` is locally time-symmetric on `U` if `Φ 0 x = x` on
`U` and around every `x₀ ∈ U` there exist `r > 0` and `δ > 0` with `Metric.ball x₀ r ⊆ U` such
that `Φ (-τ) (Φ τ x) = x` for all `x ∈ Metric.ball x₀ r` and `|τ| < δ`. -/
def IsSymmetricOneStepOn (Φ : ℝ → E → E) (U : Set E) : Prop :=
  (∀ x ∈ U, Φ 0 x = x) ∧ ∀ x₀ ∈ U, ∃ r > 0, ∃ δ > 0, Metric.ball x₀ r ⊆ U ∧
    ∀ x ∈ Metric.ball x₀ r, ∀ τ, |τ| < δ → Φ (-τ) (Φ τ x) = x

/-- Definitional unfolding of `IsSymmetricOneStepOn`. -/
lemma isSymmetricOneStepOn_def (Φ : ℝ → E → E) (U : Set E) :
    IsSymmetricOneStepOn Φ U = ((∀ x ∈ U, Φ 0 x = x) ∧
      ∀ x₀ ∈ U, ∃ r > 0, ∃ δ > 0, Metric.ball x₀ r ⊆ U ∧
        ∀ x ∈ Metric.ball x₀ r, ∀ τ, |τ| < δ → Φ (-τ) (Φ τ x) = x) := rfl

@[simp, grind =] lemma isSymmetricOneStepOn_iff {Φ : ℝ → E → E} {U : Set E} :
    IsSymmetricOneStepOn Φ U ↔ (∀ x ∈ U, Φ 0 x = x) ∧
      ∀ x₀ ∈ U, ∃ r > 0, ∃ δ > 0, Metric.ball x₀ r ⊆ U ∧
        ∀ x ∈ Metric.ball x₀ r, ∀ τ, |τ| < δ → Φ (-τ) (Φ τ x) = x := Iff.rfl

/-- Every locally time-symmetric one-step flow on `U` is locally self-adjoint on `U`. -/
theorem IsSymmetricOneStepOn.isAdjointOneStepOn {Φ : ℝ → E → E} {U : Set E}
    (h : IsSymmetricOneStepOn Φ U) : IsAdjointOneStepOn Φ Φ U := by
  intro x₀ hx₀
  obtain ⟨r, hr, δ, hδ, hball, hsym⟩ := h.2 x₀ hx₀
  exact ⟨r, hr, δ, hδ, hball, fun x hx τ hτ ↦ ⟨hsym x hx τ hτ, hsym x hx τ hτ⟩⟩

/-- A locally self-adjoint one-step flow on `U` satisfying `Φ 0 x = x` on `U` is locally
time-symmetric on `U`. -/
theorem IsAdjointOneStepOn.isSymmetricOneStepOn {Φ : ℝ → E → E} {U : Set E}
    (hadj : IsAdjointOneStepOn Φ Φ U) (hzero : ∀ x ∈ U, Φ 0 x = x) :
    IsSymmetricOneStepOn Φ U := by
  refine ⟨hzero, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r, hr, δ, hδ, hball, h⟩ := hadj x₀ hx₀
  exact ⟨r, hr, δ, hδ, hball, fun x hx τ hτ ↦ (h x hx τ hτ).1⟩

/-- Restriction of `IsSymmetricOneStepOn` to an open subset `V ⊆ U`. -/
theorem IsSymmetricOneStepOn.mono_open {Φ : ℝ → E → E} {U V : Set E} (hV : IsOpen V) (hVU : V ⊆ U)
    (h : IsSymmetricOneStepOn Φ U) : IsSymmetricOneStepOn Φ V := by
  refine ⟨fun x hx ↦ h.1 x (hVU hx), fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r₁, hr₁, δ, hδ, _, hsym⟩ := h.2 x₀ (hVU hx₀)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, δ, hδ,
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂, fun x hx τ hτ ↦ ?_⟩
  exact hsym x (Metric.ball_subset_ball (min_le_left _ _) hx) τ hτ

end AdjointAndSymmetric

section ImplicitOneStepSymmetry

/-- If an autonomous discrete vector field `fDisc : ℝ → E → E → E` is swap-symmetric
(`fDisc (-τ) x₀ x₁ = fDisc τ x₁ x₀`) and `Φ : ℝ → E → E` satisfies `Φ 0 x = x` on `U` while
locally uniquely solving `τ⁻¹ • (x₁ - x) = fDisc τ x₁ x` near `(0, x₀)` for every `x₀ ∈ U`, then
`Φ` is locally time-symmetric on `U`. -/
theorem isSymmetricOneStepOn_of_locallyUnique_oneStep {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] {Φ : ℝ → E → E} {fDisc : ℝ → E → E → E} {U : Set E}
    (hf : ∀ τ x₁ x₀, fDisc (-τ) x₀ x₁ = fDisc τ x₁ x₀)
    (hzero : ∀ x ∈ U, Φ 0 x = x)
    (huniq : ∀ x₀ ∈ U, ∃ R₀ > 0, ∃ r > 0, ∃ δ > 0, Metric.ball x₀ R₀ ⊆ U ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ τ, 0 < |τ| → |τ| < δ →
        Φ τ x ∈ Metric.ball x₀ R₀ ∧ τ⁻¹ • (Φ τ x - x) = fDisc τ (Φ τ x) x) ∧
      (∀ τ, 0 < |τ| → |τ| < δ → ∀ y ∈ Metric.ball x₀ R₀, ∀ z ∈ Metric.ball x₀ R₀,
        τ⁻¹ • (y - z) = fDisc τ y z → y = Φ τ z)) :
    IsSymmetricOneStepOn Φ U := by
  refine ⟨hzero, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨R₀, hR₀, r, hr, δ, hδ, hballU, hsol, heq⟩ := huniq x₀ hx₀
  refine ⟨min r R₀, lt_min hr hR₀, δ, hδ,
    (Metric.ball_subset_ball (min_le_right _ _)).trans hballU, fun x hx τ hτ ↦ ?_⟩
  have hxR : x ∈ Metric.ball x₀ R₀ := Metric.ball_subset_ball (min_le_right _ _) hx
  have hxr : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (min_le_left _ _) hx
  rcases eq_or_ne τ 0 with rfl | hτ0
  · simp [hzero x (hballU hxR)]
  · have hτpos : 0 < |τ| := abs_pos.mpr hτ0
    obtain ⟨hΦ_mem, hΦ_eq⟩ := hsol x hxr τ hτpos hτ
    have hneg_eq : (-τ)⁻¹ • (x - Φ τ x) = fDisc (-τ) x (Φ τ x) := by
      rw [inv_neg, ← neg_sub (Φ τ x) x, neg_smul_neg, hΦ_eq, hf τ (Φ τ x) x]
    exact (heq (-τ) (by simpa using hτpos) (by simpa using hτ) x hxR (Φ τ x) hΦ_mem hneg_eq).symm

end ImplicitOneStepSymmetry

/-! ### 2. Local Order of Accuracy and the Hairer–Lubich–Wanner Even-Order Theorem -/

section LocalOrder

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A one-step family `Φ : ℝ → E → E` has local order of accuracy at least `p` on `U` relative to a
reference flow `φ : ℝ → E → E` if around each `x₀ ∈ U` there exist `r > 0`, `δ > 0`, and `C ≥ 0`
with `Metric.ball x₀ r ⊆ U` such that `‖Φ τ x - φ τ x‖ ≤ C * |τ| ^ (p + 1)` for all
`x ∈ Metric.ball x₀ r` and `|τ| < δ`. -/
def IsOfOrderOn (Φ φ : ℝ → E → E) (p : ℕ) (U : Set E) : Prop :=
  ∀ x₀ ∈ U, ∃ r > 0, ∃ δ > 0, ∃ C ≥ 0, Metric.ball x₀ r ⊆ U ∧
    ∀ x ∈ Metric.ball x₀ r, ∀ τ, |τ| < δ → ‖Φ τ x - φ τ x‖ ≤ C * |τ| ^ (p + 1)

/-- Definitional unfolding of `IsOfOrderOn`. -/
lemma isOfOrderOn_def (Φ φ : ℝ → E → E) (p : ℕ) (U : Set E) :
    IsOfOrderOn Φ φ p U = (∀ x₀ ∈ U, ∃ r > 0, ∃ δ > 0, ∃ C ≥ 0, Metric.ball x₀ r ⊆ U ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ τ, |τ| < δ → ‖Φ τ x - φ τ x‖ ≤ C * |τ| ^ (p + 1)) := rfl

@[simp, grind =] lemma isOfOrderOn_iff {Φ φ : ℝ → E → E} {p : ℕ} {U : Set E} :
    IsOfOrderOn Φ φ p U ↔ ∀ x₀ ∈ U, ∃ r > 0, ∃ δ > 0, ∃ C ≥ 0, Metric.ball x₀ r ⊆ U ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ τ, |τ| < δ → ‖Φ τ x - φ τ x‖ ≤ C * |τ| ^ (p + 1) := Iff.rfl

/-- A one-step family `Φ` has exact local order `p` on `U` relative to `φ` if it has local order at
least `p` on `U` and does not have local order at least `p + 1` on `U`. -/
def IsExactOrderOn (Φ φ : ℝ → E → E) (p : ℕ) (U : Set E) : Prop :=
  IsOfOrderOn Φ φ p U ∧ ¬ IsOfOrderOn Φ φ (p + 1) U

/-- Definitional unfolding of `IsExactOrderOn`. -/
lemma isExactOrderOn_def (Φ φ : ℝ → E → E) (p : ℕ) (U : Set E) :
    IsExactOrderOn Φ φ p U = (IsOfOrderOn Φ φ p U ∧ ¬ IsOfOrderOn Φ φ (p + 1) U) := rfl

@[simp, grind =] lemma isExactOrderOn_iff {Φ φ : ℝ → E → E} {p : ℕ} {U : Set E} :
    IsExactOrderOn Φ φ p U ↔ IsOfOrderOn Φ φ p U ∧ ¬ IsOfOrderOn Φ φ (p + 1) U := Iff.rfl

/-- Local order of accuracy is monotone downward in the order exponent: if `q ≤ p` and `Φ` has
local order at least `p` relative to `φ` on `U`, then `Φ` has local order at least `q` on `U`. -/
theorem IsOfOrderOn.mono_order {Φ φ : ℝ → E → E} {U : Set E} {p q : ℕ} (hpq : q ≤ p)
    (h : IsOfOrderOn Φ φ p U) : IsOfOrderOn Φ φ q U := by
  intro x₀ hx₀
  obtain ⟨r, hr, δ, hδ, C, hC, hball, hbound⟩ := h x₀ hx₀
  refine ⟨r, hr, min δ 1, lt_min hδ zero_lt_one, C, hC, hball, fun x hx τ hτ ↦ ?_⟩
  have hτδ : |τ| < δ := lt_of_lt_of_le hτ (min_le_left _ _)
  have hτ1 : |τ| ≤ 1 := (lt_of_lt_of_le hτ (min_le_right _ _)).le
  calc
    ‖Φ τ x - φ τ x‖ ≤ C * |τ| ^ (p + 1) := hbound x hx τ hτδ
    _ ≤ C * |τ| ^ (q + 1) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (abs_nonneg τ) hτ1 (Nat.add_le_add_right hpq 1)) hC

/-- Restriction of `IsOfOrderOn` to an open subset `V ⊆ U`. -/
theorem IsOfOrderOn.mono_open {Φ φ : ℝ → E → E} {p : ℕ} {U V : Set E} (hV : IsOpen V)
    (hVU : V ⊆ U) (h : IsOfOrderOn Φ φ p U) : IsOfOrderOn Φ φ p V := by
  intro x₀ hx₀
  obtain ⟨r₁, hr₁, δ, hδ, C, hC, _, hbound⟩ := h x₀ (hVU hx₀)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, δ, hδ, C, hC,
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂, fun x hx τ hτ ↦ ?_⟩
  exact hbound x (Metric.ball_subset_ball (min_le_left _ _) hx) τ hτ

end LocalOrder

section EvenOrderTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vanishing of the first `n` one-dimensional derivatives at `0` for a `C^(n+1)` vector-valued
curve satisfying `‖g τ‖ ≤ C * |τ| ^ (n + 1)` near `0`. -/
private theorem iteratedDeriv_eq_zero_of_norm_le_pow {g : ℝ → E} {δ C : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hg : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g (Set.Ioo (-δ) δ))
    (hbound : ∀ τ, |τ| < δ → ‖g τ‖ ≤ C * |τ| ^ (n + 1)) :
    ∀ k ≤ n, iteratedDeriv k g 0 = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hδ₁ : 0 < δ / 2 := half_pos hδ
    have hsub : Set.Icc (0 : ℝ) (δ / 2) ⊆ Set.Ioo (-δ) δ := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hg_k : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g (Set.Icc 0 (δ / 2)) :=
      (hg.of_le (by norm_cast; omega)).mono hsub
    obtain ⟨M, hM⟩ := exists_taylor_mean_remainder_bound hg_k
    have hderiv_at_zero : ∀ j ≤ n, iteratedDerivWithin j g (Set.Icc 0 (δ / 2)) 0 =
        iteratedDeriv j g 0 := fun j hj ↦ by
      refine iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ₁) ?_ ⟨le_rfl, hδ₁.le⟩
      exact (hg.of_le (by norm_cast; omega)).contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))
    have htaylor : ∀ τ ∈ Set.Icc (0 : ℝ) (δ / 2),
        taylorWithinEval g k (Set.Icc 0 (δ / 2)) 0 τ =
          ((k.factorial : ℝ)⁻¹ * τ ^ k) • iteratedDeriv k g 0 := fun τ _ ↦ by
      rw [taylor_within_apply, Finset.sum_range_succ]
      have hsum_zero : (∑ j ∈ Finset.range k,
          ((j.factorial : ℝ)⁻¹ * (τ - 0) ^ j) • iteratedDerivWithin j g (Set.Icc 0 (δ / 2)) 0) =
          0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [hderiv_at_zero j (hjk.le.trans hk), ih j hjk (hjk.le.trans hk), smul_zero]
      rw [hsum_zero, zero_add, sub_zero, hderiv_at_zero k hk]
    have hle : ∀ τ ∈ Set.Ioo (0 : ℝ) (δ / 2),
        (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k g 0‖ ≤ C * τ ^ (n + 1 - k) + |M| * τ := by
      intro τ hτ
      have hτ0 : 0 < τ := hτ.1
      have hτ_icc : τ ∈ Set.Icc (0 : ℝ) (δ / 2) := ⟨hτ0.le, hτ.2.le⟩
      have hτ_lt : |τ| < δ := by rw [abs_of_pos hτ0]; linarith [hτ.2]
      have h1 : ‖((k.factorial : ℝ)⁻¹ * τ ^ k) • iteratedDeriv k g 0‖ ≤
          C * τ ^ (n + 1) + |M| * τ ^ (k + 1) := calc
        ‖((k.factorial : ℝ)⁻¹ * τ ^ k) • iteratedDeriv k g 0‖
            = ‖g τ - (g τ - taylorWithinEval g k (Set.Icc 0 (δ / 2)) 0 τ)‖ := by
              rw [← htaylor τ hτ_icc, sub_sub_cancel]
        _ ≤ ‖g τ‖ + ‖g τ - taylorWithinEval g k (Set.Icc 0 (δ / 2)) 0 τ‖ := norm_sub_le _ _
        _ ≤ C * |τ| ^ (n + 1) + M * (τ - 0) ^ (k + 1) := add_le_add (hbound τ hτ_lt) (hM τ hτ_icc)
        _ ≤ C * τ ^ (n + 1) + |M| * τ ^ (k + 1) := by
              rw [abs_of_pos hτ0, sub_zero]
              exact add_le_add_right
                (mul_le_mul_of_nonneg_right (le_abs_self M) (pow_nonneg hτ0.le _)) _
      have hnorm_lhs : ‖((k.factorial : ℝ)⁻¹ * τ ^ k) • iteratedDeriv k g 0‖ =
          τ ^ k * ((k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k g 0‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring
      have hrhs_eq : C * τ ^ (n + 1) + |M| * τ ^ (k + 1) =
          τ ^ k * (C * τ ^ (n + 1 - k) + |M| * τ) := by
        have hpow : τ ^ (n + 1) = τ ^ k * τ ^ (n + 1 - k) := by
          rw [← pow_add, Nat.add_sub_of_le (hk.trans (Nat.le_succ n))]
        rw [hpow, pow_succ]; ring
      rw [hnorm_lhs, hrhs_eq] at h1
      exact le_of_mul_le_mul_left h1 (pow_pos hτ0 k)
    have hlim : Filter.Tendsto (fun τ : ℝ ↦ C * τ ^ (n + 1 - k) + |M| * τ) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun τ : ℝ ↦ C * τ ^ (n + 1 - k) + |M| * τ) :=
        (continuous_const.mul (continuous_pow _)).add (continuous_const.mul continuous_id)
      have hval : C * (0 : ℝ) ^ (n + 1 - k) + |M| * 0 = 0 := by
        rw [zero_pow (by omega), mul_zero, mul_zero, add_zero]
      have ht0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [hval] at ht0
    have hconst_le : (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k g 0‖ ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hδ₁] with τ hτ using hle τ hτ
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hconst_le hfact_pos)

/-- Slice smoothness for a jointly `C^n` map on `Set.Ioo (-δ₀) δ₀ ×ˢ U`. -/
private theorem contDiffOn_slice_of_uncurry {F : ℝ × E → E} {U : Set E} {δ₀ : ℝ} {n : ℕ}
    (hF : ContDiffOn ℝ ((n : ℕ) : WithTop ℕ∞) F (Set.Ioo (-δ₀) δ₀ ×ˢ U)) {y : E} (hy : y ∈ U) :
    ContDiffOn ℝ ((n : ℕ) : WithTop ℕ∞) (fun s ↦ F (s, y)) (Set.Ioo (-δ₀) δ₀) :=
  hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hs ↦ ⟨hs, hy⟩

/-- Representation of `iteratedDeriv k (s ↦ F (s, y)) t` via `iteratedFDerivWithin` of `F` on
`Set.Ioo (-δ₀) δ₀ ×ˢ U`. -/
private theorem iteratedDeriv_slice_eq_iteratedFDerivWithin {F : ℝ × E → E} {U : Set E}
    {δ₀ : ℝ} {n k : ℕ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ((n : ℕ) : WithTop ℕ∞) F (Set.Ioo (-δ₀) δ₀ ×ˢ U))
    (hk : k ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo (-δ₀) δ₀) {y : E} (hy : y ∈ U) :
    iteratedDeriv k (fun s ↦ F (s, y)) t =
      iteratedFDerivWithin ℝ k F (Set.Ioo (-δ₀) δ₀ ×ˢ U) (t, y) (fun _ ↦ (1, 0)) := by
  let W : Set (ℝ × E) := Set.Ioo (-δ₀) δ₀ ×ˢ U
  have hW : IsOpen W := isOpen_Ioo.prod hU
  let Fy : ℝ × E → E := fun z ↦ F (z + (0, y))
  let Wy : Set (ℝ × E) := (· + (0, y)) ⁻¹' W
  have hWy : IsOpen Wy := hW.preimage (continuous_id.add continuous_const)
  have hFy : ContDiffOn ℝ ((n : ℕ) : WithTop ℕ∞) Fy Wy :=
    hF.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hz ↦ hz
  let g : ℝ →L[ℝ] ℝ × E := ContinuousLinearMap.inl ℝ ℝ E
  have hg_pre : g ⁻¹' Wy = Set.Ioo (-δ₀) δ₀ := by ext s; simp [Wy, W, g, hy]
  have hgt : g t ∈ Wy := by change (t, (0 : E)) + (0, y) ∈ W; simpa [W] using And.intro ht hy
  have hcomp := g.iteratedFDerivWithin_comp_right hFy hWy.uniqueDiffOn
    (hg_pre ▸ isOpen_Ioo.uniqueDiffOn) hgt (by norm_cast) (i := k)
  have hlhs : iteratedFDerivWithin ℝ k (Fy ∘ g) (g ⁻¹' Wy) t (fun _ ↦ 1) =
      iteratedDeriv k (fun s ↦ F (s, y)) t := by
    have hfg : Fy ∘ g = fun s : ℝ ↦ F (s, y) := by ext s; simp [Fy, g]
    rw [hfg, hg_pre, iteratedFDerivWithin_of_isOpen k isOpen_Ioo ht,
      ← iteratedDeriv_eq_iteratedFDeriv]
  rw [← hlhs, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDerivWithin_of_isOpen k hWy hgt, iteratedFDeriv_comp_add_right k (0, y) (g t)]
  have hpt : g t + (0, y) = (t, y) := by simp [g]
  rw [hpt, ← iteratedFDerivWithin_of_isOpen k hW ⟨ht, hy⟩]
  rfl

/-- Joint continuity of `(t, y) ↦ iteratedDeriv k (fun s ↦ F (s, y)) t` on `Set.Ioo (-δ₀) δ₀ ×ˢ U`
for a `C^n` map `F` and `k ≤ n`. -/
private theorem continuousOn_iteratedDeriv_slice {F : ℝ × E → E} {U : Set E} {δ₀ : ℝ} {n k : ℕ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ((n : ℕ) : WithTop ℕ∞) F (Set.Ioo (-δ₀) δ₀ ×ˢ U))
    (hk : k ≤ n) :
    ContinuousOn (fun z : ℝ × E ↦ iteratedDeriv k (fun s ↦ F (s, z.2)) z.1)
      (Set.Ioo (-δ₀) δ₀ ×ˢ U) := by
  let W : Set (ℝ × E) := Set.Ioo (-δ₀) δ₀ ×ˢ U
  have hW : IsOpen W := isOpen_Ioo.prod hU
  have hcont_fderiv : ContinuousOn (iteratedFDerivWithin ℝ k F W) W :=
    hF.continuousOn_iteratedFDerivWithin (by norm_cast) hW.uniqueDiffOn
  have heval : Continuous (fun L : (ℝ × E) [×k]→L[ℝ] E ↦ L (fun _ ↦ (1, 0))) :=
    continuous_eval_const (fun _ ↦ ((1 : ℝ), (0 : E)))
  refine (heval.comp_continuousOn hcont_fderiv).congr fun z hz ↦ ?_
  exact iteratedDeriv_slice_eq_iteratedFDerivWithin hU hF hk hz.1 hz.2

/-- Mean-value Taylor remainder bound of order `p + 1` at `0` when all derivatives up to `p`
vanish. -/
private theorem norm_sub_leading_taylor_le_of_vanishing {g : ℝ → E} {δ₀ δ₁ M : ℝ} {p : ℕ}
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < δ₀)
    (hg : ContDiffOn ℝ ((p + 2 : ℕ) : WithTop ℕ∞) g (Set.Ioo (-δ₀) δ₀))
    (hvanish : ∀ k ≤ p, iteratedDeriv k g 0 = 0)
    (hM : ∀ s ∈ Set.Icc (-δ₁) δ₁, ‖iteratedDeriv (p + 2) g s‖ ≤ M) :
    ∀ τ ∈ Set.Icc (0 : ℝ) δ₁,
      ‖g τ - τ ^ (p + 1) • (((p + 1).factorial : ℝ)⁻¹ • iteratedDeriv (p + 1) g 0)‖ ≤
        M * τ ^ (p + 2) / (p + 1).factorial := by
  intro τ hτ
  have hsub : Set.Icc (0 : ℝ) δ₁ ⊆ Set.Ioo (-δ₀) δ₀ := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg_icc : ContDiffOn ℝ ((p + 1 + 1 : ℕ) : WithTop ℕ∞) g (Set.Icc 0 δ₁) := hg.mono hsub
  have hderiv_eq : ∀ j ≤ p + 2, ∀ s ∈ Set.Icc (0 : ℝ) δ₁,
      iteratedDerivWithin j g (Set.Icc 0 δ₁) s = iteratedDeriv j g s := fun j hj s hs ↦ by
    refine iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ₁_pos) ?_ hs
    exact (hg.of_le (by norm_cast)).contDiffAt (isOpen_Ioo.mem_nhds (hsub hs))
  have htaylor : taylorWithinEval g (p + 1) (Set.Icc 0 δ₁) 0 τ =
      τ ^ (p + 1) • (((p + 1).factorial : ℝ)⁻¹ • iteratedDeriv (p + 1) g 0) := by
    rw [taylor_within_apply, Finset.sum_range_succ]
    have hsum0 : (∑ j ∈ Finset.range (p + 1),
        ((j.factorial : ℝ)⁻¹ * (τ - 0) ^ j) • iteratedDerivWithin j g (Set.Icc 0 δ₁) 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hderiv_eq j (by omega) 0 ⟨le_rfl, hδ₁_pos.le⟩, hvanish j hjp, smul_zero]
    rw [hsum0, zero_add, sub_zero, hderiv_eq (p + 1) (by omega) 0 ⟨le_rfl, hδ₁_pos.le⟩,
      smul_smul, mul_comm]
  rw [← htaylor]
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) δ₁,
      ‖iteratedDerivWithin (p + 1 + 1) g (Set.Icc 0 δ₁) s‖ ≤ M := fun s hs ↦ by
    rw [hderiv_eq (p + 2) le_rfl s hs]
    exact hM s ⟨by linarith [hs.1], hs.2⟩
  simpa [sub_zero] using taylor_mean_remainder_bound hg_icc hτ hbound

/-- Leading `(p + 1)`-st Taylor defect coefficient `((p + 1)!)⁻¹ • ∂_s^(p+1) (e s y)|_{s=0}`. -/
private noncomputable def leadingDefectCoeff (e : ℝ → E → E) (p : ℕ) (y : E) : E :=
  ((p + 1).factorial : ℝ)⁻¹ • iteratedDeriv (p + 1) (fun s ↦ e s y) 0

/-- Local uniform positive- and negative-step Taylor remainder bounds for an odd-order defect
family `e τ y`. -/
private theorem exists_local_taylor_defect_bounds {e : ℝ → E → E} {U : Set E} {δ₀ : ℝ} {p : ℕ}
    (hU : IsOpen U) (hδ₀ : 0 < δ₀) (hp : Odd p)
    (hF_smooth : ContDiffOn ℝ ((p + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry e)
      (Set.Ioo (-δ₀) δ₀ ×ˢ U))
    (hvanish : ∀ y ∈ U, ∀ k ≤ p, iteratedDeriv k (fun s ↦ e s y) 0 = 0)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r₁ > 0, ∃ δ₁ > 0, ∃ M ≥ 0, Metric.ball x₀ r₁ ⊆ U ∧
      (∀ y ∈ Metric.ball x₀ r₁, ∀ τ ∈ Set.Icc (0 : ℝ) δ₁,
        ‖e τ y - τ ^ (p + 1) • leadingDefectCoeff e p y‖ ≤
          M * τ ^ (p + 2) / (p + 1).factorial) ∧
      (∀ y ∈ Metric.ball x₀ r₁, ∀ τ ∈ Set.Icc (0 : ℝ) δ₁,
        ‖e (-τ) y - τ ^ (p + 1) • leadingDefectCoeff e p y‖ ≤
          M * τ ^ (p + 2) / (p + 1).factorial) := by
  let W : Set (ℝ × E) := Set.Ioo (-δ₀) δ₀ ×ˢ U
  have hW : IsOpen W := isOpen_Ioo.prod hU
  have hx₀W : ((0 : ℝ), x₀) ∈ W := ⟨⟨by linarith, hδ₀⟩, hx₀⟩
  have hd2_cont := continuousOn_iteratedDeriv_slice hU hF_smooth le_rfl
  let M : ℝ := ‖iteratedDeriv (p + 2) (fun s ↦ e s x₀) 0‖ + 1
  have hnhds : {z : ℝ × E | ‖iteratedDeriv (p + 2) (fun s ↦ e s z.2) z.1‖ < M} ∈ 𝓝 (0, x₀) := by
    change (fun z : ℝ × E ↦ ‖iteratedDeriv (p + 2) (fun s ↦ e s z.2) z.1‖) ⁻¹' Set.Iio M ∈
      𝓝 (0, x₀)
    exact (hd2_cont.continuousAt (hW.mem_nhds hx₀W)).norm.preimage_mem_nhds
      (Iio_mem_nhds (by dsimp [M]; linarith))
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hW.mem_nhds hx₀W) hnhds)
  let δ₁ : ℝ := min η δ₀ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos (lt_min hη hδ₀)
  have hδ₁_lt_η : δ₁ < η := lt_of_lt_of_le (half_lt_self (lt_min hη hδ₀)) (min_le_left _ _)
  have hδ₁_lt_δ₀ : δ₁ < δ₀ := lt_of_lt_of_le (half_lt_self (lt_min hη hδ₀)) (min_le_right _ _)
  have hball_U : Metric.ball x₀ η ⊆ U := fun y hy ↦ by
    have hp_mem : ((0 : ℝ), y) ∈ Metric.ball ((0 : ℝ), x₀) η := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hη, Metric.mem_ball.mp hy⟩
    exact (hη_sub hp_mem).1.2
  have hM_bound : ∀ y ∈ Metric.ball x₀ η, ∀ s ∈ Set.Icc (-δ₁) δ₁,
      ‖iteratedDeriv (p + 2) (fun t ↦ e t y) s‖ ≤ M := fun y hy s hs ↦ by
    have hp_mem : (s, y) ∈ Metric.ball ((0 : ℝ), x₀) η := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, Metric.mem_ball.mp hy⟩
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (hη_sub hp_mem).2.le
  refine ⟨η, hη, δ₁, hδ₁_pos, M, by positivity, hball_U, ?_, ?_⟩
  · intro y hy τ hτ
    exact norm_sub_leading_taylor_le_of_vanishing hδ₁_pos hδ₁_lt_δ₀
      (contDiffOn_slice_of_uncurry hF_smooth (hball_U hy))
      (hvanish y (hball_U hy)) (hM_bound y hy) τ hτ
  · intro y hy τ hτ
    have hgneg_smooth : ContDiffOn ℝ ((p + 2 : ℕ) : WithTop ℕ∞) (fun s ↦ e (-s) y)
        (Set.Ioo (-δ₀) δ₀) :=
      (contDiffOn_slice_of_uncurry hF_smooth (hball_U hy)).comp contDiff_neg.contDiffOn fun _ hs ↦
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hgneg_vanish : ∀ k ≤ p, iteratedDeriv k (fun s ↦ e (-s) y) 0 = 0 := fun k hk ↦ by
      rw [iteratedDeriv_comp_neg k (fun s ↦ e s y) 0, neg_zero,
        hvanish y (hball_U hy) k hk, smul_zero]
    have hgneg_lead : ((p + 1).factorial : ℝ)⁻¹ •
        iteratedDeriv (p + 1) (fun s ↦ e (-s) y) 0 = leadingDefectCoeff e p y := by
      rw [iteratedDeriv_comp_neg (p + 1) (fun s ↦ e s y) 0, neg_zero,
        hp.add_one.neg_one_pow, one_smul]
      rfl
    have hgneg_M : ∀ s ∈ Set.Icc (-δ₁) δ₁,
        ‖iteratedDeriv (p + 2) (fun t ↦ e (-t) y) s‖ ≤ M := fun s hs ↦ by
      rw [iteratedDeriv_comp_neg (p + 2) (fun t ↦ e t y) s, norm_smul, Real.norm_eq_abs, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
      exact hM_bound y hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hrem := norm_sub_leading_taylor_le_of_vanishing hδ₁_pos hδ₁_lt_δ₀
      hgneg_smooth hgneg_vanish hgneg_M τ hτ
    rwa [hgneg_lead] at hrem

/-- Rescaled right-hand limit `(τ ^ (p + 1))⁻¹ • d τ - v τ → 0` as `τ → 0⁺` from a `τ ^ (p + 2)`
remainder bound. -/
private theorem tendsto_inv_pow_smul_sub_zero_of_bound {d v : ℝ → E} {K : ℝ} {p : ℕ}
    (hbound : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖d τ - τ ^ (p + 1) • v τ‖ ≤ K * τ ^ (p + 2)) :
    Filter.Tendsto (fun τ : ℝ ↦ (τ ^ (p + 1))⁻¹ • d τ - v τ) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun τ : ℝ ↦ K * τ)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hbound] with τ hτ_mem hrem
    have hτ : 0 < τ := hτ_mem
    have hne : τ ^ (p + 1) ≠ 0 := (pow_pos hτ (p + 1)).ne'
    have hrew : (τ ^ (p + 1))⁻¹ • d τ - v τ =
        (τ ^ (p + 1))⁻¹ • (d τ - τ ^ (p + 1) • v τ) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hτ (p + 1)))]
    calc
      (τ ^ (p + 1))⁻¹ * ‖d τ - τ ^ (p + 1) • v τ‖
          ≤ (τ ^ (p + 1))⁻¹ * (K * τ ^ (p + 2)) := by gcongr
      _ = K * τ := by rw [pow_succ _ (p + 1)]; field_simp [hne]
  · have hcont : Continuous (fun τ : ℝ ↦ K * τ) := continuous_const.mul continuous_id
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

/-- Small-step superlinear bound for the spatial perturbation of `G(s, z) = Φ s z - z` when
`Φ 0 z = z` on `U` and `Φ` is `C¹` near `(0, x₀)`. -/
private theorem tendsto_inv_pow_smul_perturbation_zero {Φ φ : ℝ → E → E} {U : Set E} {δ₀ : ℝ}
    {p : ℕ} {x₀ : E} (hU : IsOpen U) (hδ₀ : 0 < δ₀) (hx₀ : x₀ ∈ U)
    (hΦ_zero : ∀ z ∈ U, Φ 0 z = z) (hφ_zero : φ 0 x₀ = x₀)
    (hΦ_c1 : ContDiffOn ℝ (1 : WithTop ℕ∞) (Function.uncurry Φ) (Set.Ioo (-δ₀) δ₀ ×ˢ U))
    (hφ_cont : ContinuousAt (Function.uncurry φ) (0, x₀))
    (hOrd : IsOfOrderOn Φ φ p U) :
    Filter.Tendsto (fun τ : ℝ ↦ (τ ^ (p + 1))⁻¹ •
      ((Φ (-τ) (Φ τ x₀) - Φ τ x₀) - (Φ (-τ) (φ τ x₀) - φ τ x₀))) (𝓝[>] 0) (𝓝 0) := by
  let W : Set (ℝ × E) := Set.Ioo (-δ₀) δ₀ ×ˢ U
  have hW : IsOpen W := isOpen_Ioo.prod hU
  have hx₀W : ((0 : ℝ), x₀) ∈ W := ⟨⟨by linarith, hδ₀⟩, hx₀⟩
  let G : ℝ × E → E := fun z ↦ Φ z.1 z.2 - z.2
  have hG_c1 : ContDiffOn ℝ (1 : WithTop ℕ∞) G W := hΦ_c1.sub contDiff_snd.contDiffOn
  let inrMap : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let D₂G : ℝ × E → (E →L[ℝ] E) := fun z ↦ (fderiv ℝ G z).comp inrMap
  have hD₂G_cont : ContinuousAt D₂G (0, x₀) := by
    have hcont_fderiv : ContinuousOn (fderiv ℝ G) W :=
      hG_c1.continuousOn_fderiv_of_isOpen hW le_rfl
    have hcomp_cont : Continuous (fun L : (ℝ × E) →L[ℝ] E ↦ L.comp inrMap) :=
      ContinuousLinearMap.compL ℝ E (ℝ × E) E |>.flip inrMap |>.continuous
    exact (hcomp_cont.comp_continuousOn hcont_fderiv).continuousAt (hW.mem_nhds hx₀W)
  have hD₂G_zero : D₂G (0, x₀) = 0 := by
    have hslice_diff : HasFDerivAt (G ∘ inrMap) (D₂G (0, x₀)) x₀ := by
      have hG_diff : DifferentiableAt ℝ G (0, x₀) :=
        (hG_c1.contDiffAt (hW.mem_nhds hx₀W)).differentiableAt one_ne_zero
      exact hG_diff.hasFDerivAt.comp x₀ inrMap.hasFDerivAt
    have hslice_eq : (G ∘ inrMap) =ᶠ[𝓝 x₀] 0 := by
      filter_upwards [hU.mem_nhds hx₀] with z hz
      simp [G, inrMap, hΦ_zero z hz]
    exact (hslice_diff.congr_of_eventuallyEq hslice_eq.symm).unique (hasFDerivAt_const 0 x₀)
  obtain ⟨r_ord, hr_ord, δ_ord, hδ_ord, C₀, hC₀, _, hbound_ord⟩ := hOrd x₀ hx₀
  let ιx₀ : ℝ → ℝ × E := fun τ ↦ (τ, x₀)
  have hιx₀_cont : ContinuousAt ιx₀ 0 := (continuous_id.prodMk continuous_const).continuousAt
  have hΦ_cont_slice : Filter.Tendsto (fun τ : ℝ ↦ Φ τ x₀) (𝓝 0) (𝓝 x₀) := by
    have hcont : ContinuousAt (Function.uncurry Φ) (0, x₀) :=
      hΦ_c1.continuousOn.continuousAt (hW.mem_nhds hx₀W)
    have h1 : Filter.Tendsto (Function.uncurry Φ ∘ ιx₀) (𝓝 0) (𝓝 (Function.uncurry Φ (0, x₀))) :=
      hcont.tendsto.comp hιx₀_cont
    rw [Function.uncurry_apply_pair, hΦ_zero x₀ hx₀] at h1
    exact h1
  have hφ_cont_slice : Filter.Tendsto (fun τ : ℝ ↦ φ τ x₀) (𝓝 0) (𝓝 x₀) := by
    have h1 : Filter.Tendsto (Function.uncurry φ ∘ ιx₀) (𝓝 0) (𝓝 (Function.uncurry φ (0, x₀))) :=
      hφ_cont.tendsto.comp hιx₀_cont
    rw [Function.uncurry_apply_pair, hφ_zero] at h1
    exact h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' : ℝ := ε / (2 * (C₀ + 1))
  have hε' : 0 < ε' := div_pos hε (by positivity)
  have hD₂G_nhds : {z : ℝ × E | ‖D₂G z‖ < ε'} ∈ 𝓝 (0, x₀) := by
    change (fun z ↦ ‖D₂G z‖) ⁻¹' Set.Iio ε' ∈ 𝓝 (0, x₀)
    exact hD₂G_cont.norm.preimage_mem_nhds (by simpa [hD₂G_zero] using Iio_mem_nhds hε')
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hW.mem_nhds hx₀W) hD₂G_nhds)
  have hΦ_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Φ τ x₀ ∈ Metric.ball x₀ η :=
    (hΦ_cont_slice.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds x₀ hη)
  have hφ_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), φ τ x₀ ∈ Metric.ball x₀ η :=
    (hφ_cont_slice.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds x₀ hη)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη hδ_ord), hΦ_ev, hφ_ev] with τ hτ hΦ_mem hφ_mem
  have hτ_pos : 0 < τ := hτ.1
  have hτ_η : τ < η := lt_of_lt_of_le hτ.2 (min_le_left _ _)
  have hτ_ord : |τ| < δ_ord := by
    rw [abs_of_pos hτ_pos]; exact lt_of_lt_of_le hτ.2 (min_le_right _ _)
  have hmvt : ‖G (-τ, Φ τ x₀) - G (-τ, φ τ x₀)‖ ≤ ε' * ‖Φ τ x₀ - φ τ x₀‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w ↦ G (-τ, w)) (f' := fun w ↦ D₂G (-τ, w))
      (s := Metric.ball x₀ η) ?_ (fun w hw ↦ ?_) (convex_ball x₀ η) hφ_mem hΦ_mem
    · intro w hw
      have hpair : (-τ, w) ∈ Metric.ball ((0 : ℝ), x₀) η := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq, abs_of_pos hτ_pos] using hτ_η, Metric.mem_ball.mp hw⟩
      have hwW : (-τ, w) ∈ W := (hη_sub hpair).1
      have hG_diff : DifferentiableAt ℝ G (-τ, w) :=
        (hG_c1.contDiffAt (hW.mem_nhds hwW)).differentiableAt one_ne_zero
      have hmap : HasFDerivAt (fun z : E ↦ (-τ, z)) inrMap w :=
        ((hasFDerivAt_const (-τ) w).prodMk (hasFDerivAt_id w)).congr_fderiv (by ext v <;> rfl)
      exact (hG_diff.hasFDerivAt.comp w hmap).hasFDerivWithinAt
    · have hpair : (-τ, w) ∈ Metric.ball ((0 : ℝ), x₀) η := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq, abs_of_pos hτ_pos] using hτ_η, Metric.mem_ball.mp hw⟩
      exact (hη_sub hpair).2.le
  have hord_x₀ : ‖Φ τ x₀ - φ τ x₀‖ ≤ C₀ * τ ^ (p + 1) := by
    simpa [abs_of_pos hτ_pos] using hbound_ord x₀ (Metric.mem_ball_self hr_ord) τ hτ_ord
  have hprod : ‖(τ ^ (p + 1))⁻¹ • (G (-τ, Φ τ x₀) - G (-τ, φ τ x₀))‖ ≤ ε' * C₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hτ_pos (p + 1)))]
    calc
      (τ ^ (p + 1))⁻¹ * ‖G (-τ, Φ τ x₀) - G (-τ, φ τ x₀)‖
          ≤ (τ ^ (p + 1))⁻¹ * (ε' * (C₀ * τ ^ (p + 1))) := by
            gcongr; exact hmvt.trans (mul_le_mul_of_nonneg_left hord_x₀ hε'.le)
      _ = ε' * C₀ := by field_simp [(pow_pos hτ_pos (p + 1)).ne']
  rw [dist_zero_right]
  have hlt : ε' * C₀ < ε := by
    dsimp [ε']
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact lt_of_le_of_lt hprod hlt

/-- **Hairer–Lubich–Wanner Even-Order Theorem for Symmetric One-Step Flows**: if `p` is odd and
`Φ, φ : ℝ → E → E` are locally time-symmetric on an open set `U ⊆ E`, jointly `C^(p+2)` on
`(-δ₀, δ₀) × U`, and `Φ` has local order at least `p` relative to `φ` on `U`, then `Φ` has local
order at least `p + 1` relative to `φ` on `U`. -/
theorem IsSymmetricOneStepOn.isOfOrderOn_succ_of_odd {Φ φ : ℝ → E → E} {U : Set E} {δ₀ : ℝ}
    {p : ℕ} (hSym : IsSymmetricOneStepOn Φ U) (hU : IsOpen U) (hδ₀ : 0 < δ₀) (hp : Odd p)
    (hFlow : IsSymmetricOneStepOn φ U)
    (hΦ_smooth : ContDiffOn ℝ ((p + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry Φ)
      (Set.Ioo (-δ₀) δ₀ ×ˢ U))
    (hφ_smooth : ContDiffOn ℝ ((p + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
      (Set.Ioo (-δ₀) δ₀ ×ˢ U))
    (hOrd : IsOfOrderOn Φ φ p U) :
    IsOfOrderOn Φ φ (p + 1) U := by
  let W : Set (ℝ × E) := Set.Ioo (-δ₀) δ₀ ×ˢ U
  have hW : IsOpen W := isOpen_Ioo.prod hU
  let e : ℝ → E → E := fun τ y ↦ Φ τ y - φ τ y
  have hF_smooth : ContDiffOn ℝ ((p + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry e) W :=
    hΦ_smooth.sub hφ_smooth
  have hvanish : ∀ y ∈ U, ∀ k ≤ p, iteratedDeriv k (fun s ↦ e s y) 0 = 0 := by
    intro y hy
    obtain ⟨r_y, hr_y, δ_y, hδ_y, _, _, _, hbound_y⟩ := hOrd y hy
    have hδ_min : 0 < min δ₀ δ_y := lt_min hδ₀ hδ_y
    have hslice_y : ContDiffOn ℝ ((p + 1 : ℕ) : WithTop ℕ∞) (fun s ↦ e s y)
        (Set.Ioo (-(min δ₀ δ_y)) (min δ₀ δ_y)) :=
      ((contDiffOn_slice_of_uncurry hF_smooth hy).of_le (by norm_cast; omega)).mono
        (Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
    exact iteratedDeriv_eq_zero_of_norm_le_pow hδ_min hslice_y fun τ hτ ↦
      hbound_y y (Metric.mem_ball_self hr_y) τ (lt_of_lt_of_le hτ (min_le_right _ _))
  have hc_cont : ContinuousOn (leadingDefectCoeff e p) U := by
    have h1 := continuousOn_iteratedDeriv_slice hU hF_smooth (Nat.le_succ (p + 1))
    have hι₀ : ContinuousOn (fun y : E ↦ ((0 : ℝ), y)) U :=
      ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousOn
    have hcomp := h1.comp hι₀ fun y hy ↦ ⟨⟨by linarith, hδ₀⟩, hy⟩
    have h2 : ContinuousOn (fun y : E ↦ iteratedDeriv (p + 1) (fun s ↦ e s y) 0) U :=
      hcomp.congr fun y _ ↦ by dsimp only [Function.comp_def]; congr 1
    exact ((continuousOn_const (c := ((p + 1).factorial : ℝ)⁻¹)).smul h2).congr fun y _ ↦ rfl
  have hc_zero : ∀ x₀ ∈ U, leadingDefectCoeff e p x₀ = 0 := by
    intro x₀ hx₀
    obtain ⟨r₁, hr₁, δ₁, hδ₁_pos, M, _, _, hpos_rem, hneg_rem⟩ :=
      exists_local_taylor_defect_bounds hU hδ₀ hp hF_smooth hvanish hx₀
    obtain ⟨r_sym, hr_sym, δ_sym, hδ_sym, _, hΦ_inv⟩ := hSym.2 x₀ hx₀
    obtain ⟨r_flw, hr_flw, δ_flw, hδ_flw, _, hφ_inv⟩ := hFlow.2 x₀ hx₀
    have hφ_cont : ContinuousAt (Function.uncurry φ) (0, x₀) :=
      hφ_smooth.continuousOn.continuousAt (hW.mem_nhds ⟨⟨by linarith, hδ₀⟩, hx₀⟩)
    let ιx₀ : ℝ → ℝ × E := fun τ ↦ (τ, x₀)
    have hφ_slice_cont : Filter.Tendsto (fun τ : ℝ ↦ φ τ x₀) (𝓝 0) (𝓝 x₀) := by
      have h1 : Filter.Tendsto (Function.uncurry φ ∘ ιx₀) (𝓝 0)
          (𝓝 (Function.uncurry φ (0, x₀))) :=
        hφ_cont.tendsto.comp (continuous_id.prodMk continuous_const).continuousAt
      rw [Function.uncurry_apply_pair, hFlow.1 x₀ hx₀] at h1
      exact h1
    have hlim1 : Filter.Tendsto (fun τ : ℝ ↦ (τ ^ (p + 1))⁻¹ • e τ x₀)
        (𝓝[>] 0) (𝓝 (leadingDefectCoeff e p x₀)) := by
      rw [← tendsto_sub_nhds_zero_iff]
      refine tendsto_inv_pow_smul_sub_zero_of_bound (K := M / (p + 1).factorial) ?_
      filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with τ hτ
      rw [div_mul_eq_mul_div]
      exact hpos_rem x₀ (Metric.mem_ball_self hr₁) τ ⟨hτ.1.le, hτ.2.le⟩
    have hlim2 : Filter.Tendsto (fun τ : ℝ ↦ (τ ^ (p + 1))⁻¹ • e (-τ) (φ τ x₀))
        (𝓝[>] 0) (𝓝 (leadingDefectCoeff e p x₀)) := by
      have hdiff_zero : Filter.Tendsto
          (fun τ : ℝ ↦ (τ ^ (p + 1))⁻¹ • e (-τ) (φ τ x₀) - leadingDefectCoeff e p (φ τ x₀))
          (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_inv_pow_smul_sub_zero_of_bound (K := M / (p + 1).factorial) ?_
        have hφ_in_r₁ : ∀ᶠ τ in 𝓝[>] (0 : ℝ), φ τ x₀ ∈ Metric.ball x₀ r₁ :=
          (hφ_slice_cont.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds x₀ hr₁)
        filter_upwards [Ioo_mem_nhdsGT hδ₁_pos, hφ_in_r₁] with τ hτ hφ_mem
        rw [div_mul_eq_mul_div]
        exact hneg_rem (φ τ x₀) hφ_mem τ ⟨hτ.1.le, hτ.2.le⟩
      have hc_φ : Filter.Tendsto (fun τ : ℝ ↦ leadingDefectCoeff e p (φ τ x₀))
          (𝓝[>] 0) (𝓝 (leadingDefectCoeff e p x₀)) :=
        (hc_cont.continuousAt (hU.mem_nhds hx₀)).tendsto.comp
          (hφ_slice_cont.mono_left nhdsWithin_le_nhds)
      simpa using hdiff_zero.add hc_φ
    have hlim3 := tendsto_inv_pow_smul_perturbation_zero hU hδ₀ hx₀ hSym.1 (hFlow.1 x₀ hx₀)
      (hΦ_smooth.of_le (by norm_cast; omega)) hφ_cont hOrd
    have hsum_ev_zero : (fun τ : ℝ ↦
        ((τ ^ (p + 1))⁻¹ • e τ x₀ + (τ ^ (p + 1))⁻¹ • e (-τ) (φ τ x₀)) +
          (τ ^ (p + 1))⁻¹ • ((Φ (-τ) (Φ τ x₀) - Φ τ x₀) - (Φ (-τ) (φ τ x₀) - φ τ x₀)))
        =ᶠ[𝓝[>] 0] 0 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_sym hδ_flw)] with τ hτ
      have h1 := hΦ_inv x₀ (Metric.mem_ball_self hr_sym) τ
        (by rw [abs_of_pos hτ.1]; exact lt_of_lt_of_le hτ.2 (min_le_left _ _))
      have h2 := hφ_inv x₀ (Metric.mem_ball_self hr_flw) τ
        (by rw [abs_of_pos hτ.1]; exact lt_of_lt_of_le hτ.2 (min_le_right _ _))
      have htel : e τ x₀ + e (-τ) (φ τ x₀) +
          ((Φ (-τ) (Φ τ x₀) - Φ τ x₀) - (Φ (-τ) (φ τ x₀) - φ τ x₀)) = 0 := by
        dsimp [e]; rw [h1, h2]; abel
      rw [← smul_add, ← smul_add, htel, smul_zero, Pi.zero_apply]
    have hzero_lim : Filter.Tendsto (fun _ : ℝ ↦ (0 : E)) (𝓝[>] 0)
        (𝓝 ((leadingDefectCoeff e p x₀ + leadingDefectCoeff e p x₀) + 0)) :=
      ((hlim1.add hlim2).add hlim3).congr' hsum_ev_zero
    have heq := tendsto_nhds_unique hzero_lim tendsto_const_nhds
    rw [add_zero, ← two_smul ℝ (leadingDefectCoeff e p x₀)] at heq
    exact (smul_eq_zero.mp heq).resolve_left two_ne_zero
  intro x₀ hx₀
  obtain ⟨r₁, hr₁, δ₁, hδ₁_pos, M, hM_nonneg, hball₁, hpos_rem, hneg_rem⟩ :=
    exists_local_taylor_defect_bounds hU hδ₀ hp hF_smooth hvanish hx₀
  refine ⟨r₁, hr₁, δ₁, hδ₁_pos, M / (p + 1).factorial, by positivity, hball₁, fun y hy τ hτ ↦ ?_⟩
  have hcy : leadingDefectCoeff e p y = 0 := hc_zero y (hball₁ hy)
  rcases le_or_gt 0 τ with hτ0 | hτ0
  · have hrem := hpos_rem y hy τ ⟨hτ0, (abs_lt.mp hτ).2.le⟩
    rw [hcy, smul_zero, sub_zero, div_eq_mul_inv, mul_right_comm] at hrem
    simpa [e, abs_of_nonneg hτ0, div_eq_mul_inv] using hrem
  · have hrem := hneg_rem y hy (-τ) ⟨by linarith, by linarith [(abs_lt.mp hτ).1]⟩
    rw [neg_neg, hcy, smul_zero, sub_zero, div_eq_mul_inv, mul_right_comm] at hrem
    simpa [e, abs_of_neg hτ0, div_eq_mul_inv] using hrem

/-- Specialization of the Hairer–Lubich–Wanner Even-Order Theorem to `p = 1`: every jointly `C³`
locally time-symmetric one-step numerical flow of order `1` relative to a jointly `C³` locally
time-symmetric reference flow on an open set `U` has local order at least `2` on `U`. -/
theorem IsSymmetricOneStepOn.isOfOrderOn_two_of_one {Φ φ : ℝ → E → E} {U : Set E} {δ₀ : ℝ}
    (hSym : IsSymmetricOneStepOn Φ U) (hU : IsOpen U) (hδ₀ : 0 < δ₀)
    (hFlow : IsSymmetricOneStepOn φ U)
    (hΦ_smooth : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) (Function.uncurry Φ)
      (Set.Ioo (-δ₀) δ₀ ×ˢ U))
    (hφ_smooth : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
      (Set.Ioo (-δ₀) δ₀ ×ˢ U))
    (hOrd : IsOfOrderOn Φ φ 1 U) :
    IsOfOrderOn Φ φ 2 U :=
  hSym.isOfOrderOn_succ_of_odd hU hδ₀ odd_one hFlow hΦ_smooth hφ_smooth hOrd

/-- Parity corollary of the Hairer–Lubich–Wanner Even-Order Theorem: if a jointly `C^(p+2)` locally
time-symmetric one-step flow has exact local order `p` relative to a jointly `C^(p+2)` locally
time-symmetric reference flow on an open set `U`, then `p` is even. -/
theorem IsSymmetricOneStepOn.even_of_isExactOrderOn {Φ φ : ℝ → E → E} {U : Set E} {δ₀ : ℝ}
    {p : ℕ} (hSym : IsSymmetricOneStepOn Φ U) (hU : IsOpen U) (hδ₀ : 0 < δ₀)
    (hFlow : IsSymmetricOneStepOn φ U)
    (hΦ_smooth : ContDiffOn ℝ ((p + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry Φ)
      (Set.Ioo (-δ₀) δ₀ ×ˢ U))
    (hφ_smooth : ContDiffOn ℝ ((p + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
      (Set.Ioo (-δ₀) δ₀ ×ˢ U))
    (hExact : IsExactOrderOn Φ φ p U) :
    Even p := by
  rcases Nat.even_or_odd p with hp | hp
  · exact hp
  · exact False.elim (hExact.2
      (hSym.isOfOrderOn_succ_of_odd hU hδ₀ hp hFlow hΦ_smooth hφ_smooth hExact.1))

end EvenOrderTheorem

/-! ### 3. Scalar Linear Benchmark Witnesses: Padé-(1,1) Trapezoidal vs. Forward Euler -/

section LinearBenchmarks

/-- Exact scalar linear exponential flow `expLinearFlow τ x = exp τ * x`. -/
noncomputable def expLinearFlow (τ x : ℝ) : ℝ := Real.exp τ * x

/-- Definitional unfolding of `expLinearFlow`. -/
lemma expLinearFlow_def (τ x : ℝ) : expLinearFlow τ x = Real.exp τ * x := rfl

@[simp, grind =] lemma expLinearFlow_apply (τ x : ℝ) : expLinearFlow τ x = Real.exp τ * x := rfl

/-- Zero-step identity `expLinearFlow 0 x = x`. -/
@[grind =] lemma expLinearFlow_zero (x : ℝ) : expLinearFlow 0 x = x := by
  simp [expLinearFlow]

/-- Padé-$(1, 1)$ trapezoidal / implicit-midpoint scalar linear step
`trapezoidalLinearStep τ x = ((1 + τ / 2) / (1 - τ / 2)) * x`. -/
noncomputable def trapezoidalLinearStep (τ x : ℝ) : ℝ := ((1 + τ / 2) / (1 - τ / 2)) * x

/-- Definitional unfolding of `trapezoidalLinearStep`. -/
lemma trapezoidalLinearStep_def (τ x : ℝ) :
    trapezoidalLinearStep τ x = ((1 + τ / 2) / (1 - τ / 2)) * x := rfl

@[simp, grind =] lemma trapezoidalLinearStep_apply (τ x : ℝ) :
    trapezoidalLinearStep τ x = ((1 + τ / 2) / (1 - τ / 2)) * x := rfl

/-- Zero-step identity `trapezoidalLinearStep 0 x = x`. -/
@[grind =] lemma trapezoidalLinearStep_zero (x : ℝ) : trapezoidalLinearStep 0 x = x := by
  simp [trapezoidalLinearStep]

/-- Forward Euler scalar linear step `eulerLinearStep τ x = (1 + τ) * x`. -/
def eulerLinearStep (τ x : ℝ) : ℝ := (1 + τ) * x

/-- Definitional unfolding of `eulerLinearStep`. -/
lemma eulerLinearStep_def (τ x : ℝ) : eulerLinearStep τ x = (1 + τ) * x := rfl

@[simp, grind =] lemma eulerLinearStep_apply (τ x : ℝ) : eulerLinearStep τ x = (1 + τ) * x := rfl

/-- Zero-step identity `eulerLinearStep 0 x = x`. -/
@[grind =] lemma eulerLinearStep_zero (x : ℝ) : eulerLinearStep 0 x = x := by
  simp [eulerLinearStep]

/-- The exact scalar exponential flow `expLinearFlow` is locally time-symmetric on every open
subset `U ⊆ ℝ`. -/
theorem isSymmetricOneStepOn_expLinearFlow {U : Set ℝ} (hU : IsOpen U) :
    IsSymmetricOneStepOn expLinearFlow U := by
  refine ⟨fun x _ ↦ expLinearFlow_zero x, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  refine ⟨r, hr, 1, zero_lt_one, hball, fun x _ τ _ ↦ ?_⟩
  simp [expLinearFlow, ← mul_assoc, ← Real.exp_add]

/-- The Padé-$(1, 1)$ trapezoidal step `trapezoidalLinearStep` is locally time-symmetric on every
open subset `U ⊆ ℝ` (with inversion radius `|τ| < 2`). -/
theorem isSymmetricOneStepOn_trapezoidalLinearStep {U : Set ℝ} (hU : IsOpen U) :
    IsSymmetricOneStepOn trapezoidalLinearStep U := by
  refine ⟨fun x _ ↦ trapezoidalLinearStep_zero x, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  refine ⟨r, hr, 2, zero_lt_two, hball, fun x _ τ hτ ↦ ?_⟩
  have h1 : 1 - τ / 2 ≠ 0 := by linarith [(abs_lt.mp hτ).2]
  have h2 : 1 + τ / 2 ≠ 0 := by linarith [(abs_lt.mp hτ).1]
  have h2m : 2 - τ ≠ 0 := by linarith [(abs_lt.mp hτ).2]
  have h2p : 2 + τ ≠ 0 := by linarith [(abs_lt.mp hτ).1]
  dsimp [trapezoidalLinearStep]
  have hneg1 : 1 + -τ / 2 = 1 - τ / 2 := by ring
  have hneg2 : 1 - -τ / 2 = 1 + τ / 2 := by ring
  rw [hneg1, hneg2]
  field_simp [h1, h2, h2m, h2p]

private lemma abs_exp_sub_one_add_le_sq {τ : ℝ} (hτ : |τ| ≤ 1) :
    |Real.exp τ - (1 + τ)| ≤ (Real.exp 1 / 2) * |τ| ^ 2 := by
  have hlow : 0 ≤ Real.exp τ - (1 + τ) := by linarith [Real.add_one_le_exp τ]
  rw [abs_of_nonneg hlow, sq_abs]
  let w : ℝ → ℝ := fun s ↦ (Real.exp 1 / 2) * s ^ 2 - (Real.exp s - (1 + s))
  suffices hw : 0 ≤ w τ by dsimp [w] at hw; linarith
  let w' : ℝ → ℝ := fun s ↦ Real.exp 1 * s - (Real.exp s - 1)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (w' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (Real.exp 1 / 2) * t ^ 2) (Real.exp 1 * s) s :=
      ((hasDerivAt_pow 2 s).const_mul (Real.exp 1 / 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp t - (1 + t)) (Real.exp s - 1) s :=
      ((Real.hasDerivAt_exp s).sub ((hasDerivAt_id s).const_add 1)).congr_deriv (by ring)
    exact h1.sub h2
  have hw'_deriv : ∀ s : ℝ, HasDerivAt w' (Real.exp 1 - Real.exp s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp 1 * t) (Real.exp 1) s :=
      ((hasDerivAt_id s).const_mul (Real.exp 1)).congr_deriv (by ring)
    exact h1.sub ((Real.hasDerivAt_exp s).sub_const 1)
  have hw'_mono : MonotoneOn w' (Set.Iic 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 1)
      (fun s _ ↦ (hw'_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hw'_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Iic] at hs
    rw [(hw'_deriv s).deriv]
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr hs.le)
  have hw'0 : w' 0 = 0 := by simp [w']
  rcases le_or_gt 0 τ with hτ0 | hτ0
  · have hmono : MonotoneOn w (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s _ ↦ (hw_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hw_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hw_deriv s).deriv, ← hw'0]
      exact hw'_mono (by simp : (0 : ℝ) ∈ Set.Iic 1) hs.2.le hs.1.le
    have h0 : w 0 = 0 := by simp [w]
    rw [← h0]
    exact hmono ⟨le_rfl, zero_le_one⟩ ⟨hτ0, (abs_le.mp hτ).2⟩ hτ0
  · have hanti : AntitoneOn w (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun s _ ↦ (hw_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hw_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Iic] at hs
      rw [(hw_deriv s).deriv, ← hw'0]
      exact hw'_mono (hs.le.trans zero_le_one) (zero_le_one : (0 : ℝ) ∈ Set.Iic 1) hs.le
    have h0 : w 0 = 0 := by simp [w]
    rw [← h0]
    exact hanti hτ0.le le_rfl hτ0.le

/-- Forward Euler has local order at least `1` relative to `expLinearFlow` on every open subset
`U ⊆ ℝ`. -/
theorem isOfOrderOn_eulerLinearStep_one {U : Set ℝ} (hU : IsOpen U) :
    IsOfOrderOn eulerLinearStep expLinearFlow 1 U := by
  intro x₀ hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let C : ℝ := (Real.exp 1 / 2) * (|x₀| + r)
  refine ⟨r, hr, 1, zero_lt_one, C, by positivity, hball, fun x hx τ hτ ↦ ?_⟩
  have hx_abs : |x| ≤ |x₀| + r := by
    have hd : |x - x₀| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
    linarith [abs_sub_abs_le_abs_sub x x₀]
  have heq : ‖eulerLinearStep τ x - expLinearFlow τ x‖ = |Real.exp τ - (1 + τ)| * |x| := by
    rw [Real.norm_eq_abs, eulerLinearStep_apply, expLinearFlow_apply, ← sub_mul, abs_mul,
      abs_sub_comm]
  rw [heq]
  calc
    |Real.exp τ - (1 + τ)| * |x| ≤ ((Real.exp 1 / 2) * |τ| ^ 2) * (|x₀| + r) :=
      mul_le_mul (abs_exp_sub_one_add_le_sq hτ.le) hx_abs (abs_nonneg x) (by positivity)
    _ = C * |τ| ^ 2 := by dsimp [C]; ring

/-- Padé-$(1, 1)$ trapezoidal step has local order at least `1` relative to `expLinearFlow` on
every open subset `U ⊆ ℝ`. -/
theorem isOfOrderOn_trapezoidalLinearStep_one {U : Set ℝ} (hU : IsOpen U) :
    IsOfOrderOn trapezoidalLinearStep expLinearFlow 1 U := by
  intro x₀ hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let C : ℝ := (1 + Real.exp 1 / 2) * (|x₀| + r)
  refine ⟨r, hr, 1, zero_lt_one, C, by positivity, hball, fun x hx τ hτ ↦ ?_⟩
  have hx_abs : |x| ≤ |x₀| + r := by
    have hd : |x - x₀| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
    linarith [abs_sub_abs_le_abs_sub x x₀]
  have hdenom_ge : 1 / 2 ≤ 1 - τ / 2 := by linarith [(abs_lt.mp hτ).2]
  have hdenom_pos : 0 < 1 - τ / 2 := by linarith
  have h2m : 2 - τ ≠ 0 := by linarith
  have hrat_diff : |(1 + τ / 2) / (1 - τ / 2) - (1 + τ)| ≤ |τ| ^ 2 := by
    have hid : (1 + τ / 2) / (1 - τ / 2) - (1 + τ) = τ ^ 2 / (2 * (1 - τ / 2)) := by
      field_simp [hdenom_pos.ne', h2m]; ring
    rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2 * (1 - τ / 2)), abs_pow,
      div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg |τ|]
  have htri : |(1 + τ / 2) / (1 - τ / 2) - Real.exp τ| ≤ (1 + Real.exp 1 / 2) * |τ| ^ 2 := calc
    |(1 + τ / 2) / (1 - τ / 2) - Real.exp τ|
        = |((1 + τ / 2) / (1 - τ / 2) - (1 + τ)) - (Real.exp τ - (1 + τ))| := by ring_nf
    _ ≤ |(1 + τ / 2) / (1 - τ / 2) - (1 + τ)| + |Real.exp τ - (1 + τ)| := abs_sub _ _
    _ ≤ |τ| ^ 2 + (Real.exp 1 / 2) * |τ| ^ 2 :=
          add_le_add hrat_diff (abs_exp_sub_one_add_le_sq hτ.le)
    _ = (1 + Real.exp 1 / 2) * |τ| ^ 2 := by ring
  have heq : ‖trapezoidalLinearStep τ x - expLinearFlow τ x‖ =
      |(1 + τ / 2) / (1 - τ / 2) - Real.exp τ| * |x| := by
    rw [Real.norm_eq_abs, trapezoidalLinearStep_apply, expLinearFlow_apply, ← sub_mul, abs_mul]
  rw [heq]
  calc
    |(1 + τ / 2) / (1 - τ / 2) - Real.exp τ| * |x|
        ≤ ((1 + Real.exp 1 / 2) * |τ| ^ 2) * (|x₀| + r) :=
          mul_le_mul htri hx_abs (abs_nonneg x) (by positivity)
    _ = C * |τ| ^ 2 := by dsimp [C]; ring

/-- Joint smoothness of `Function.uncurry trapezoidalLinearStep` on `(-2, 2) × U`. -/
theorem contDiffOn_uncurry_trapezoidalLinearStep (n : WithTop ℕ∞) (U : Set ℝ) :
    ContDiffOn ℝ n (Function.uncurry trapezoidalLinearStep) (Set.Ioo (-2) 2 ×ˢ U) := by
  have hnum : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ 1 + z.1 / 2) (Set.Ioo (-2) 2 ×ˢ U) :=
    contDiffOn_const.add (contDiff_fst.contDiffOn.div_const 2)
  have hden : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ 1 - z.1 / 2) (Set.Ioo (-2) 2 ×ˢ U) :=
    contDiffOn_const.sub (contDiff_fst.contDiffOn.div_const 2)
  exact (hnum.div hden fun z hz ↦ by linarith [hz.1.2]).mul contDiff_snd.contDiffOn

/-- Joint smoothness of `Function.uncurry expLinearFlow` on any subset `W ⊆ ℝ × ℝ`. -/
theorem contDiffOn_uncurry_expLinearFlow (n : WithTop ℕ∞) (W : Set (ℝ × ℝ)) :
    ContDiffOn ℝ n (Function.uncurry expLinearFlow) W :=
  ((Real.contDiff_exp.comp contDiff_fst).mul contDiff_snd).contDiffOn

/-- By the Hairer–Lubich–Wanner Even-Order Theorem (`isOfOrderOn_two_of_one`), symmetry and order
`1` consistency automatically promote `trapezoidalLinearStep` to local order `2` relative to
`expLinearFlow` on every open subset `U ⊆ ℝ`. -/
theorem isOfOrderOn_trapezoidalLinearStep_two {U : Set ℝ} (hU : IsOpen U) :
    IsOfOrderOn trapezoidalLinearStep expLinearFlow 2 U :=
  (isSymmetricOneStepOn_trapezoidalLinearStep hU).isOfOrderOn_two_of_one hU zero_lt_two
    (isSymmetricOneStepOn_expLinearFlow hU)
    (contDiffOn_uncurry_trapezoidalLinearStep ((3 : ℕ) : WithTop ℕ∞) U)
    (contDiffOn_uncurry_expLinearFlow ((3 : ℕ) : WithTop ℕ∞) (Set.Ioo (-2) 2 ×ˢ U))
    (isOfOrderOn_trapezoidalLinearStep_one hU)

/-- Padé-$(1, 1)$ trapezoidal step does not have local order `3` relative to `expLinearFlow` on
`{x : ℝ | x ≠ 0}`. -/
theorem not_isOfOrderOn_trapezoidalLinearStep_three :
    ¬ IsOfOrderOn trapezoidalLinearStep expLinearFlow 3 {x : ℝ | x ≠ 0} := by
  intro hord
  obtain ⟨r, hr, δ, hδ, C, hC, _, hbound⟩ := hord 1 one_ne_zero
  let q : ℝ → ℝ := fun s ↦ (1 + s / 2) - (1 - s / 2) * Real.exp s - s ^ 3 / 12
  let q' : ℝ → ℝ := fun s ↦ 1 / 2 - (1 / 2 - s / 2) * Real.exp s - s ^ 2 / 4
  have hq_deriv : ∀ s : ℝ, HasDerivAt q (q' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t / 2) (1 / 2) s :=
      (((hasDerivAt_id s).div_const 2).const_add 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t / 2) * Real.exp t)
        ((-1 / 2) * Real.exp s + (1 - s / 2) * Real.exp s) s :=
      ((((hasDerivAt_id s).div_const 2).const_sub 1).mul (Real.hasDerivAt_exp s)).congr_deriv
        (by dsimp only [id]; ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 12) (s ^ 2 / 4) s :=
      ((hasDerivAt_pow 3 s).div_const 12).congr_deriv (by ring)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hq'_deriv : ∀ s : ℝ, HasDerivAt q' ((s / 2) * (Real.exp s - 1)) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 - t / 2) * Real.exp t)
        ((-1 / 2) * Real.exp s + (1 / 2 - s / 2) * Real.exp s) s :=
      ((((hasDerivAt_id s).div_const 2).const_sub (1 / 2)).mul (Real.hasDerivAt_exp s)).congr_deriv
        (by dsimp only [id]; ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (s / 2) s :=
      ((hasDerivAt_pow 2 s).div_const 4).congr_deriv (by ring)
    exact ((h1.const_sub (1 / 2)).sub h2).congr_deriv (by ring)
  have hq'_nonneg : ∀ s ≥ 0, 0 ≤ q' s := by
    have hmono : MonotoneOn q' (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ ↦ (hq'_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hq'_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Ici] at hs; rw [(hq'_deriv s).deriv]
      have hs0 : 0 < s := hs
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp hs0.le))
    intro s hs
    have h0 : q' 0 = 0 := by norm_num [q']
    rw [← h0]; exact hmono le_rfl hs hs
  have hq_nonneg : ∀ s ≥ 0, 0 ≤ q s := by
    have hmono : MonotoneOn q (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ ↦ (hq_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hq_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Ici] at hs; rw [(hq_deriv s).deriv]
      exact hq'_nonneg s (le_of_lt hs)
    intro s hs
    have h0 : q 0 = 0 := by norm_num [q]
    rw [← h0]; exact hmono le_rfl hs hs
  let τ : ℝ := min (min δ 1 / 2) (1 / (24 * (C + 1)))
  have hτ_pos : 0 < τ := lt_min (half_pos (lt_min hδ zero_lt_one)) (by positivity)
  have hτ_δ : |τ| < δ := by
    rw [abs_of_pos hτ_pos]
    exact lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _) (half_lt_self (lt_min hδ zero_lt_one)))
      (min_le_left _ _)
  have hτ_1 : τ ≤ 1 :=
    ((min_le_left _ _).trans (half_le_self (lt_min hδ zero_lt_one).le)).trans (min_le_right _ _)
  have hden_pos : 0 < 1 - τ / 2 := by linarith
  have h2m : 2 - τ ≠ 0 := by linarith
  have hden_le : 1 - τ / 2 ≤ 1 := by linarith
  have hlow : τ ^ 3 / 12 ≤ ‖trapezoidalLinearStep τ 1 - expLinearFlow τ 1‖ := by
    have hqτ := hq_nonneg τ hτ_pos.le
    have hdiv_ge : τ ^ 3 / 12 ≤ (1 + τ / 2) / (1 - τ / 2) - Real.exp τ := by
      have hid : (1 + τ / 2) / (1 - τ / 2) - Real.exp τ =
          ((1 + τ / 2) - (1 - τ / 2) * Real.exp τ) / (1 - τ / 2) := by
        field_simp [hden_pos.ne', h2m]
      rw [hid, le_div_iff₀ hden_pos]
      calc
        (τ ^ 3 / 12) * (1 - τ / 2) ≤ (τ ^ 3 / 12) * 1 :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ ≤ (1 + τ / 2) - (1 - τ / 2) * Real.exp τ := by dsimp [q] at hqτ; linarith
    rw [Real.norm_eq_abs, trapezoidalLinearStep_apply, expLinearFlow_apply, mul_one, mul_one]
    exact hdiv_ge.trans (le_abs_self _)
  have hupp : ‖trapezoidalLinearStep τ 1 - expLinearFlow τ 1‖ ≤ C * τ ^ 4 := by
    simpa [abs_of_pos hτ_pos] using hbound 1 (Metric.mem_ball_self hr) τ hτ_δ
  have h12 : (1 : ℝ) / 12 ≤ C * τ := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hτ_pos 3)
    calc
      τ ^ 3 * (1 / 12) = τ ^ 3 / 12 := by ring
      _ ≤ C * τ ^ 4 := hlow.trans hupp
      _ = τ ^ 3 * (C * τ) := by ring
  have hτ_small : C * τ ≤ 1 / 24 := calc
    C * τ ≤ C * (1 / (24 * (C + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    _ ≤ (C + 1) * (1 / (24 * (C + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / 24 := by field_simp [show C + 1 ≠ 0 by positivity]
  linarith

/-- Padé-$(1, 1)$ trapezoidal step has exact even local order `2` relative to `expLinearFlow` on
`{x : ℝ | x ≠ 0}`. -/
theorem isExactOrderOn_trapezoidalLinearStep_two :
    IsExactOrderOn trapezoidalLinearStep expLinearFlow 2 {x : ℝ | x ≠ 0} :=
  ⟨isOfOrderOn_trapezoidalLinearStep_two isOpen_ne, not_isOfOrderOn_trapezoidalLinearStep_three⟩

/-- Forward Euler is not locally time-symmetric on `{x : ℝ | x ≠ 0}`. -/
theorem not_isSymmetricOneStepOn_eulerLinearStep :
    ¬ IsSymmetricOneStepOn eulerLinearStep {x : ℝ | x ≠ 0} := by
  intro hsym
  obtain ⟨r, hr, δ, hδ, _, hinv⟩ := hsym.2 1 one_ne_zero
  let τ : ℝ := min (δ / 2) (1 / 2)
  have hτ_pos : 0 < τ := lt_min (half_pos hδ) (by positivity)
  have hτ_lt : |τ| < δ := by
    rw [abs_of_pos hτ_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have heq := hinv 1 (Metric.mem_ball_self hr) τ hτ_lt
  dsimp [eulerLinearStep] at heq
  nlinarith [sq_pos_of_pos hτ_pos]

/-- Forward Euler does not have local order `2` relative to `expLinearFlow` on `{x : ℝ | x ≠ 0}`. -/
theorem not_isOfOrderOn_eulerLinearStep_two :
    ¬ IsOfOrderOn eulerLinearStep expLinearFlow 2 {x : ℝ | x ≠ 0} := by
  intro hord
  obtain ⟨r, hr, δ, hδ, C, hC, _, hbound⟩ := hord 1 one_ne_zero
  let τ : ℝ := min (δ / 2) (1 / (4 * (C + 1)))
  have hτ_pos : 0 < τ := lt_min (half_pos hδ) (by positivity)
  have hτ_lt : |τ| < δ := by
    rw [abs_of_pos hτ_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hexp_ge : 1 + τ + τ ^ 2 / 2 ≤ Real.exp τ := by
    have hsum := Real.sum_le_exp_of_nonneg hτ_pos.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hsum
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rwa [hfac2] at hsum
  have hlow : τ ^ 2 / 2 ≤ ‖eulerLinearStep τ 1 - expLinearFlow τ 1‖ := by
    rw [Real.norm_eq_abs, eulerLinearStep_apply, expLinearFlow_apply, mul_one, mul_one,
      abs_sub_comm]
    exact (by linarith : τ ^ 2 / 2 ≤ Real.exp τ - (1 + τ)).trans (le_abs_self _)
  have hupp : ‖eulerLinearStep τ 1 - expLinearFlow τ 1‖ ≤ C * τ ^ 3 := by
    simpa [abs_of_pos hτ_pos] using hbound 1 (Metric.mem_ball_self hr) τ hτ_lt
  have hhalf : (1 : ℝ) / 2 ≤ C * τ := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hτ_pos 2)
    calc
      τ ^ 2 * (1 / 2) = τ ^ 2 / 2 := by ring
      _ ≤ C * τ ^ 3 := hlow.trans hupp
      _ = τ ^ 2 * (C * τ) := by ring
  have hτ_small : C * τ ≤ 1 / 4 := calc
    C * τ ≤ C * (1 / (4 * (C + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    _ ≤ (C + 1) * (1 / (4 * (C + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / 4 := by field_simp [show C + 1 ≠ 0 by positivity]
  linarith

/-- Forward Euler has exact odd local order `1` relative to `expLinearFlow` on `{x : ℝ | x ≠ 0}`. -/
theorem isExactOrderOn_eulerLinearStep_one :
    IsExactOrderOn eulerLinearStep expLinearFlow 1 {x : ℝ | x ≠ 0} :=
  ⟨isOfOrderOn_eulerLinearStep_one isOpen_ne, not_isOfOrderOn_eulerLinearStep_two⟩

end LinearBenchmarks

/-! ### 4. The Logarithmic Divided-Difference Kernel -/

section LogDivDiff

/-- The logarithmic divided-difference kernel `logDivDiff z`, equal to `1` at `z = 1` and
`Real.log z / (z - 1)` for `z ≠ 1`. -/
noncomputable def logDivDiff (z : ℝ) : ℝ := if z = 1 then 1 else Real.log z / (z - 1)

/-- Definitional unfolding of `logDivDiff`. -/
lemma logDivDiff_def (z : ℝ) : logDivDiff z = if z = 1 then 1 else Real.log z / (z - 1) := rfl

@[simp, grind =] lemma logDivDiff_one : logDivDiff 1 = 1 := by simp [logDivDiff]

@[simp, grind =] lemma logDivDiff_of_ne_one {z : ℝ} (hz : z ≠ 1) :
    logDivDiff z = Real.log z / (z - 1) := by simp [logDivDiff, hz]

/-- Lower reciprocal sandwich bound `min 1 z⁻¹ ≤ logDivDiff z` for all `z > 0`. -/
theorem min_le_logDivDiff {z : ℝ} (hz : 0 < z) : min 1 z⁻¹ ≤ logDivDiff z := by
  rcases lt_trichotomy z 1 with hlt | rfl | hgt
  · rw [logDivDiff_of_ne_one hlt.ne, min_eq_left (one_le_inv₀ hz |>.mpr hlt.le),
      le_div_iff_of_neg (sub_neg.mpr hlt), one_mul]
    exact Real.log_le_sub_one_of_pos hz
  · simp
  · rw [logDivDiff_of_ne_one hgt.ne', min_eq_right (inv_le_one_of_one_le₀ hgt.le),
      le_div_iff₀ (sub_pos.mpr hgt)]
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [Real.log_inv] at hlog_inv
    have h2 : z⁻¹ * (z - 1) = 1 - z⁻¹ := by field_simp [hz.ne']
    linarith

/-- Upper reciprocal sandwich bound `logDivDiff z ≤ max 1 z⁻¹` for all `z > 0`. -/
theorem logDivDiff_le_max {z : ℝ} (hz : 0 < z) : logDivDiff z ≤ max 1 z⁻¹ := by
  rcases lt_trichotomy z 1 with hlt | rfl | hgt
  · rw [logDivDiff_of_ne_one hlt.ne, max_eq_right (one_le_inv₀ hz |>.mpr hlt.le),
      div_le_iff_of_neg (sub_neg.mpr hlt)]
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [Real.log_inv] at hlog_inv
    have h2 : z⁻¹ * (z - 1) = 1 - z⁻¹ := by field_simp [hz.ne']
    linarith
  · simp
  · rw [logDivDiff_of_ne_one hgt.ne', max_eq_left (inv_le_one_of_one_le₀ hgt.le),
      div_le_iff₀ (sub_pos.mpr hgt), one_mul]
    exact Real.log_le_sub_one_of_pos hz

/-- Strict positivity `0 < logDivDiff z` for all `z > 0`. -/
theorem logDivDiff_pos {z : ℝ} (hz : 0 < z) : 0 < logDivDiff z :=
  lt_of_lt_of_le (lt_min zero_lt_one (inv_pos.mpr hz)) (min_le_logDivDiff hz)

/-- Sharp first-order consistency bound `|logDivDiff z - 1| ≤ |z - 1| / z` for all `z > 0`. -/
theorem abs_logDivDiff_sub_one_le {z : ℝ} (hz : 0 < z) :
    |logDivDiff z - 1| ≤ |z - 1| / z := by
  have hmin := min_le_logDivDiff hz
  have hmax := logDivDiff_le_max hz
  have hid : |z⁻¹ - 1| = |z - 1| / z := by
    have h1 : z⁻¹ - 1 = -(z - 1) / z := by field_simp [hz.ne']; ring
    rw [h1, abs_div, abs_neg, abs_of_pos hz]
  rw [← hid, abs_sub_le_iff]
  rcases le_total 1 z⁻¹ with hle | hle
  · rw [min_eq_left hle] at hmin
    rw [max_eq_right hle] at hmax
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hle] at hmin
    rw [max_eq_left hle] at hmax
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    exact ⟨by linarith, by linarith⟩

/-- Uniform Lipschitz consistency bound `|logDivDiff z - 1| ≤ 2 * |z - 1|` for all `z ≥ 1 / 2`. -/
theorem abs_logDivDiff_sub_one_le_two_mul {z : ℝ} (hz : 1 / 2 ≤ z) :
    |logDivDiff z - 1| ≤ 2 * |z - 1| := by
  have hz_pos : 0 < z := by linarith
  calc
    |logDivDiff z - 1| ≤ |z - 1| / z := abs_logDivDiff_sub_one_le hz_pos
    _ ≤ 2 * |z - 1| := by rw [div_le_iff₀ hz_pos]; nlinarith [abs_nonneg (z - 1)]

/-- Removable-singularity limit `lim_{z → 1} logDivDiff z = 1`. -/
theorem tendsto_logDivDiff_one : Filter.Tendsto logDivDiff (𝓝 1) (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun z : ℝ ↦ 2 * |z - 1|)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)] with z hz
    simpa [Real.norm_eq_abs] using abs_logDivDiff_sub_one_le_two_mul hz.le
  · have hcont : Continuous (fun z : ℝ ↦ 2 * |z - 1|) :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    simpa using hcont.tendsto 1

/-- Continuity of `logDivDiff` on the positive half-line `(0, ∞)`. -/
theorem continuousOn_logDivDiff : ContinuousOn logDivDiff (Set.Ioi 0) := by
  intro z₀ hz₀
  by_cases hz1 : z₀ = 1
  · subst hz1
    have hca : ContinuousAt logDivDiff 1 := by
      rw [ContinuousAt, logDivDiff_one]
      exact tendsto_logDivDiff_one
    exact hca.continuousWithinAt
  · have hmem : {z : ℝ | 0 < z ∧ z ≠ 1} ∈ 𝓝 z₀ :=
      (isOpen_Ioi.inter isOpen_ne).mem_nhds ⟨hz₀, hz1⟩
    have hcont_div : ContinuousAt (fun z : ℝ ↦ Real.log z / (z - 1)) z₀ :=
      (Real.continuousAt_log hz₀.ne').div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr hz1)
    have heq : logDivDiff =ᶠ[𝓝 z₀] fun z : ℝ ↦ Real.log z / (z - 1) := by
      filter_upwards [hmem] with z hz using logDivDiff_of_ne_one hz.2
    exact (hcont_div.congr_of_eventuallyEq heq).continuousWithinAt

/-- Telescoping logarithmic divided-difference identity: for all `a, b > 0`,
`(b - a) * (a⁻¹ * logDivDiff (b / a)) = Real.log b - Real.log a`. -/
theorem sub_mul_inv_mul_logDivDiff_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) * (a⁻¹ * logDivDiff (b / a)) = Real.log b - Real.log a := by
  rcases eq_or_ne b a with rfl | hba
  · simp
  · have hdiv_ne : b / a ≠ 1 := fun h ↦ hba ((div_eq_one_iff_eq ha.ne').mp h)
    rw [logDivDiff_of_ne_one hdiv_ne, ← Real.log_div hb.ne' ha.ne']
    have hfactor : (b - a) * a⁻¹ = b / a - 1 := by field_simp [ha.ne']
    calc
      (b - a) * (a⁻¹ * (Real.log (b / a) / (b / a - 1)))
          = ((b - a) * a⁻¹) * (Real.log (b / a) / (b / a - 1)) := by ring
      _ = (b / a - 1) * (Real.log (b / a) / (b / a - 1)) := by rw [hfactor]
      _ = Real.log (b / a) := mul_div_cancel₀ _ (sub_ne_zero.mpr hdiv_ne)

/-- Positive-argument specialization of reciprocal swap symmetry: for all `a, b > 0`,
`a⁻¹ * logDivDiff (b / a) = b⁻¹ * logDivDiff (a / b)`. -/
theorem inv_mul_logDivDiff_div_comm_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a⁻¹ * logDivDiff (b / a) = b⁻¹ * logDivDiff (a / b) := by
  rcases eq_or_ne b a with rfl | hba
  · simp
  · have htel₁ := sub_mul_inv_mul_logDivDiff_div ha hb
    have htel₂ := sub_mul_inv_mul_logDivDiff_div hb ha
    exact mul_left_cancel₀ (sub_ne_zero.mpr hba) (by linarith)

/-- Reciprocal swap symmetry of the logarithmic divided-difference kernel for nonzero same-sign
arguments (`b / a > 0`): `a⁻¹ * logDivDiff (b / a) = b⁻¹ * logDivDiff (a / b)`. -/
theorem inv_mul_logDivDiff_div_comm {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : 0 < b / a) :
    a⁻¹ * logDivDiff (b / a) = b⁻¹ * logDivDiff (a / b) := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hna : 0 < -a := neg_pos.mpr ha_neg
    have hnb_div : 0 < (-b) / (-a) := by rwa [neg_div_neg_eq]
    have hnb : 0 < -b := by
      rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
      · exact neg_pos.mpr hb_neg
      · exact False.elim (not_lt_of_gt hab (div_neg_of_pos_of_neg hb_pos ha_neg))
    have hpos := inv_mul_logDivDiff_div_comm_of_pos hna hnb
    rw [neg_div_neg_eq b a, neg_div_neg_eq a b, inv_neg, inv_neg, neg_mul, neg_mul, neg_inj] at hpos
    exact hpos
  · have hb_pos : 0 < b := by
      rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
      · exact False.elim (not_lt_of_gt hab (div_neg_of_neg_of_pos hb_neg ha_pos))
      · exact hb_pos
    exact inv_mul_logDivDiff_div_comm_of_pos ha_pos hb_pos

/-- Opposite-sign complex obstruction: for `a = 1` and `b = -1`, no complex logarithm `c ∈ ℂ`
satisfying `Complex.exp c = -1` satisfies the swap identity
`a⁻¹ * (c / (b / a - 1)) = b⁻¹ * (c / (a / b - 1))`. -/
theorem complex_inv_mul_div_sub_one_ne_of_exp_eq_neg_one {c : ℂ} (hc : Complex.exp c = -1) :
    (1 : ℂ)⁻¹ * (c / ((-1 : ℂ) / 1 - 1)) ≠ (-1 : ℂ)⁻¹ * (c / ((1 : ℂ) / (-1) - 1)) := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, Complex.exp_zero] at hc
    norm_num at hc
  intro heq
  have h1 : (1 : ℂ)⁻¹ * (c / ((-1 : ℂ) / 1 - 1)) = -c / 2 := by ring
  have h2 : (-1 : ℂ)⁻¹ * (c / ((1 : ℂ) / (-1) - 1)) = c / 2 := by ring
  rw [h1, h2] at heq
  have hsum : (-c / 2) + (c / 2) = (c / 2) + (c / 2) := congrArg (· + c / 2) heq
  exact hc0 (by linear_combination -hsum)

end LogDivDiff

end NumericalAnalysis
