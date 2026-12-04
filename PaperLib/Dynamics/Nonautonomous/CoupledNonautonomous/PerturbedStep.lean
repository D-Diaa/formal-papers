module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global Parametric Perturbed Linear Step Inversion

This module develops reusable infrastructure for globally inverting a parametric perturbed
linear step $x \mapsto A x + f(x, y)$ on a real Banach space $X$ with parameter $y \in Y$:

- `PaperLib.Dynamics.perturbedLinearStep`, `PaperLib.Dynamics.perturbedStepFixedOp`, and the
  canonical global inverse `PaperLib.Dynamics.perturbedLinearStepInv` defined whenever the fiber
  map is bijective (and `0` otherwise).
- Contraction, global fiberwise bijectivity, explicit two-point Lipschitz/difference stability,
  fiberwise global homeomorphism `PaperLib.Dynamics.perturbedHomeomorphStep` (requiring no topology
  on $Y$), Lipschitz dependence on $y$ for pseudometric $Y$, and joint continuity on $X \times Y$
  for topological $Y$ when $\|A^{-1}\| \gamma < 1$.
- Neumann-series invertibility `PaperLib.Dynamics.smallPerturbLinearEquiv` for small bounded linear
  perturbations $A + L$ with $\|A^{-1}\| \|L\| < 1$, together with its operator-norm bound and
  convergent Neumann series expansion.
- Fiberwise $C^r$-regularity and joint $C^r$-regularity ($r \in \mathbb{N} \cup \{\infty, \omega\}$,
  $r \ge 1$) of `PaperLib.Dynamics.perturbedLinearStepInv` together with exact Fr\'echet derivative
  formulas.
- Concrete counterexample `PaperLib.Dynamics.separateSmoothCounterexampleFn` demonstrating that
  separate $C^\infty$-smoothness in $x$ and $y$, joint continuity, and uniform
  $\frac{1}{4}$-Lipschitzness in $x$ do not suffice for joint Fr\'echet differentiability of the
  parametric inverse at $(0, 0)$.

## Main declarations

- `PaperLib.Dynamics.perturbedLinearStep`, `PaperLib.Dynamics.perturbedLinearStep_def`,
  `PaperLib.Dynamics.perturbedLinearStep_apply`.
- `PaperLib.Dynamics.perturbedStepFixedOp`, `PaperLib.Dynamics.perturbedStepFixedOp_def`,
  `PaperLib.Dynamics.perturbedStepFixedOp_apply`,
  `PaperLib.Dynamics.isFixedPt_perturbedStepFixedOp_iff`.
- `PaperLib.Dynamics.perturbedLinearStepInv`, `PaperLib.Dynamics.perturbedLinearStepInv_def`,
  `PaperLib.Dynamics.perturbedLinearStep_perturbedLinearStepInv_of_bijective`,
  `PaperLib.Dynamics.perturbedLinearStepInv_perturbedLinearStep_of_bijective`,
  `PaperLib.Dynamics.perturbedLinearStepInv_eq_iff_of_bijective`,
  `PaperLib.Dynamics.perturbedLinearStepInv_eq_fixedOp_of_bijective`.
- `PaperLib.Dynamics.contractingWith_perturbedStepFixedOp`,
  `PaperLib.Dynamics.bijective_perturbedLinearStep`,
  `PaperLib.Dynamics.perturbedLinearStep_inv_apply`,
  `PaperLib.Dynamics.inv_perturbedLinearStep_apply`,
  `PaperLib.Dynamics.perturbedLinearStepInv_fixed`,
  `PaperLib.Dynamics.norm_perturbedLinearStepInv_sub_le`,
  `PaperLib.Dynamics.lipschitzWith_perturbedLinearStepInv_fst`,
  `PaperLib.Dynamics.perturbedHomeomorphStep`,
  `PaperLib.Dynamics.perturbedHomeomorphStep_apply`,
  `PaperLib.Dynamics.perturbedHomeomorphStep_symm_apply`,
  `PaperLib.Dynamics.norm_perturbedLinearStepInv_sub_le_of_lipschitz_snd`,
  `PaperLib.Dynamics.lipschitzWith_perturbedLinearStepInv_snd`,
  `PaperLib.Dynamics.continuous_perturbedLinearStepInv`.
- `PaperLib.Dynamics.smallPerturbLinearEquiv`, `PaperLib.Dynamics.coe_smallPerturbLinearEquiv`,
  `PaperLib.Dynamics.smallPerturbLinearEquiv_apply`,
  `PaperLib.Dynamics.norm_smallPerturbLinearEquiv_symm_le`,
  `PaperLib.Dynamics.hasSum_smallPerturbLinearEquiv_symm`.
- `PaperLib.Dynamics.norm_symm_mul_fderiv_fst_lt_one`,
  `PaperLib.Dynamics.hasFDerivAt_perturbedLinearStepInv_fst`,
  `PaperLib.Dynamics.contDiff_perturbedLinearStepInv_fst`,
  `PaperLib.Dynamics.contDiff_perturbedLinearStepInv`,
  `PaperLib.Dynamics.contDiff_perturbedLinearStepInv_snd`,
  `PaperLib.Dynamics.hasFDerivAt_perturbedLinearStepInv_snd`.
- `PaperLib.Dynamics.separateSmoothCounterexampleFn`,
  `PaperLib.Dynamics.contDiff_separateSmoothCounterexampleFn_fst`,
  `PaperLib.Dynamics.contDiff_separateSmoothCounterexampleFn_snd`,
  `PaperLib.Dynamics.continuous_separateSmoothCounterexampleFn`,
  `PaperLib.Dynamics.lipschitz_separateSmoothCounterexampleFn_fst`,
  `PaperLib.Dynamics.not_differentiableAt_perturbedLinearStepInv_counterexample`.
-/

public section

open Filter Function
open scoped ContDiff NNReal Topology

namespace PaperLib.Dynamics

/-! ### Parametric perturbed linear step and canonical inverse -/

section Defs

variable {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]

/-- Parametric perturbed linear step `(x, y) ↦ A x + f (x, y)` associated to a linear
automorphism `A : X ≃L[ℝ] X` and nonlinear perturbation `f : X × Y → X`. -/
def perturbedLinearStep (A : X ≃L[ℝ] X) (f : X × Y → X) (x : X) (y : Y) : X :=
  A x + f (x, y)

/-- Definitional formula for `perturbedLinearStep`. -/
lemma perturbedLinearStep_def (A : X ≃L[ℝ] X) (f : X × Y → X) :
    perturbedLinearStep A f = fun x y ↦ A x + f (x, y) := by rfl

@[simp, grind =]
lemma perturbedLinearStep_apply (A : X ≃L[ℝ] X) (f : X × Y → X) (x : X) (y : Y) :
    perturbedLinearStep A f x y = A x + f (x, y) := by rfl

/-- Canonical inverse step `T_{A, f}(ξ, y)` returning the unique `x` solving
`perturbedLinearStep A f x y = ξ` whenever `x ↦ perturbedLinearStep A f x y` is bijective, and
`0` otherwise. -/
noncomputable def perturbedLinearStepInv
    (A : X ≃L[ℝ] X) (f : X × Y → X) (ξ : X) (y : Y) : X := by
  classical
  exact if h : Function.Bijective (fun x ↦ perturbedLinearStep A f x y) then
    Function.surjInv h.surjective ξ
  else 0

/-- Definitional formula for `perturbedLinearStepInv`. -/
lemma perturbedLinearStepInv_def (A : X ≃L[ℝ] X) (f : X × Y → X) (ξ : X) (y : Y) :
    perturbedLinearStepInv A f ξ y =
      (by classical
        exact if h : Function.Bijective (fun x ↦ perturbedLinearStep A f x y) then
          Function.surjInv h.surjective ξ
        else 0) := by rfl

/-- Right-inverse identity for `perturbedLinearStepInv` when the fiber step at `y` is bijective. -/
lemma perturbedLinearStep_perturbedLinearStepInv_of_bijective
    (A : X ≃L[ℝ] X) (f : X × Y → X) {y : Y}
    (h : Function.Bijective (fun x ↦ perturbedLinearStep A f x y)) (ξ : X) :
    perturbedLinearStep A f (perturbedLinearStepInv A f ξ y) y = ξ := by
  classical
  rw [perturbedLinearStepInv_def, dite_eq_left h]
  exact Function.surjInv_eq h.surjective ξ

/-- Left-inverse identity for `perturbedLinearStepInv` when the fiber step at `y` is bijective. -/
lemma perturbedLinearStepInv_perturbedLinearStep_of_bijective
    (A : X ≃L[ℝ] X) (f : X × Y → X) {y : Y}
    (h : Function.Bijective (fun x ↦ perturbedLinearStep A f x y)) (x : X) :
    perturbedLinearStepInv A f (perturbedLinearStep A f x y) y = x := by
  classical
  rw [perturbedLinearStepInv_def, dite_eq_left h]
  exact Function.leftInverse_surjInv h x

/-- Characterization of `perturbedLinearStepInv A f ξ y = x` under fiberwise bijectivity. -/
lemma perturbedLinearStepInv_eq_iff_of_bijective
    (A : X ≃L[ℝ] X) (f : X × Y → X) {y : Y}
    (h : Function.Bijective (fun x ↦ perturbedLinearStep A f x y)) (ξ x : X) :
    perturbedLinearStepInv A f ξ y = x ↔ perturbedLinearStep A f x y = ξ := by
  constructor
  · intro hTx
    rw [← hTx]
    exact perturbedLinearStep_perturbedLinearStepInv_of_bijective A f h ξ
  · intro hFx
    rw [← hFx]
    exact perturbedLinearStepInv_perturbedLinearStep_of_bijective A f h x

end Defs

section FixedOp

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Fixed-point contraction operator `Φ_{ξ, y}(x) = A⁻¹ (ξ - f (x, y))` whose fixed points solve
`perturbedLinearStep A f x y = ξ`. -/
def perturbedStepFixedOp (A : X ≃L[ℝ] X) (f : X × Y → X) (ξ : X) (y : Y) (x : X) : X :=
  A.symm (ξ - f (x, y))

/-- Definitional formula for `perturbedStepFixedOp`. -/
lemma perturbedStepFixedOp_def (A : X ≃L[ℝ] X) (f : X × Y → X) (ξ : X) (y : Y) :
    perturbedStepFixedOp A f ξ y = fun x ↦ A.symm (ξ - f (x, y)) := by rfl

@[simp, grind =]
lemma perturbedStepFixedOp_apply
    (A : X ≃L[ℝ] X) (f : X × Y → X) (ξ : X) (y : Y) (x : X) :
    perturbedStepFixedOp A f ξ y x = A.symm (ξ - f (x, y)) := by rfl

/-- A point `x` is a fixed point of `perturbedStepFixedOp A f ξ y` if and only if
`perturbedLinearStep A f x y = ξ`. -/
lemma isFixedPt_perturbedStepFixedOp_iff
    (A : X ≃L[ℝ] X) (f : X × Y → X) (ξ : X) (y : Y) (x : X) :
    IsFixedPt (perturbedStepFixedOp A f ξ y) x ↔ perturbedLinearStep A f x y = ξ := by
  rw [IsFixedPt, perturbedStepFixedOp_apply, perturbedLinearStep_apply]
  constructor
  · intro hx
    have hAx : ξ - f (x, y) = A x := (ContinuousLinearEquiv.symm_apply_eq A).mp hx
    rw [← hAx, sub_add_cancel]
  · intro hx
    apply (ContinuousLinearEquiv.symm_apply_eq A).mpr
    exact (eq_sub_of_add_eq hx).symm

/-- Fixed-point equation satisfied by `perturbedLinearStepInv` whenever the fiber step at `y` is
bijective. -/
lemma perturbedLinearStepInv_eq_fixedOp_of_bijective
    (A : X ≃L[ℝ] X) (f : X × Y → X) {y : Y}
    (h : Function.Bijective (fun x ↦ perturbedLinearStep A f x y)) (ξ : X) :
    perturbedLinearStepInv A f ξ y =
      perturbedStepFixedOp A f ξ y (perturbedLinearStepInv A f ξ y) :=
  ((isFixedPt_perturbedStepFixedOp_iff A f ξ y _).mpr
    (perturbedLinearStep_perturbedLinearStepInv_of_bijective A f h ξ)).symm

/-- Whenever `f (·, y)` is uniformly `γ`-Lipschitz with `‖(A.symm : X →L[ℝ] X)‖ * γ < 1`,
`perturbedStepFixedOp A f ξ y` is a global strict contraction with constant `‖A⁻¹‖ * γ`. -/
theorem contractingWith_perturbedStepFixedOp
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1) (ξ : X) (y : Y) :
    ContractingWith
      ⟨‖(A.symm : X →L[ℝ] X)‖ * γ, mul_nonneg (norm_nonneg _) hγ₀⟩
      (perturbedStepFixedOp A f ξ y) := by
  refine ⟨by exact_mod_cast hγ, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, perturbedStepFixedOp_apply, perturbedStepFixedOp_apply, ← map_sub]
  have hsub : ξ - f (x₁, y) - (ξ - f (x₂, y)) = f (x₂, y) - f (x₁, y) := by abel
  rw [hsub]
  calc
    ‖A.symm (f (x₂, y) - f (x₁, y))‖
      ≤ ‖(A.symm : X →L[ℝ] X)‖ * ‖f (x₂, y) - f (x₁, y)‖ :=
        (A.symm : X →L[ℝ] X).le_opNorm _
    _ ≤ ‖(A.symm : X →L[ℝ] X)‖ * (γ * ‖x₂ - x₁‖) :=
        mul_le_mul_of_nonneg_left (hf y x₂ x₁) (norm_nonneg _)
    _ = (‖(A.symm : X →L[ℝ] X)‖ * γ) * ‖x₁ - x₂‖ := by rw [norm_sub_rev, mul_assoc]

private lemma norm_fderiv_fst_le
    (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (y : Y) (x : X) :
    ‖fderiv ℝ (fun z ↦ f (z, y)) x‖ ≤ γ := by
  have hlip : LipschitzWith ⟨γ, hγ₀⟩ (fun z ↦ f (z, y)) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hf y x₁ x₂
  change ‖fderiv ℝ (fun z ↦ f (z, y)) x‖ ≤ (⟨γ, hγ₀⟩ : ℝ≥0)
  exact norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)

/-- Under `‖A⁻¹‖ * γ < 1` and uniform fiberwise `γ`-Lipschitzness of `f`, the first partial
Fr\'echet derivative `D₁ f(x, y)` satisfies `‖A⁻¹‖ * ‖D₁ f(x, y)‖ < 1`. -/
lemma norm_symm_mul_fderiv_fst_lt_one
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1) (y : Y) (x : X) :
    ‖(A.symm : X →L[ℝ] X)‖ * ‖fderiv ℝ (fun z ↦ f (z, y)) x‖ < 1 :=
  lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (norm_fderiv_fst_le f hf hγ₀ y x) (norm_nonneg _)) hγ

end FixedOp

/-! ### Global bijectivity, Lipschitz stability, and joint continuity -/

section LipschitzStability

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Under `‖A⁻¹‖ * γ < 1`, the fiber map `x ↦ perturbedLinearStep A f x y` is globally
bijective on the Banach space `X` for every `y : Y`. -/
theorem bijective_perturbedLinearStep
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1) (y : Y) :
    Function.Bijective (fun x ↦ perturbedLinearStep A f x y) := by
  constructor
  · intro x₁ x₂ hEq
    have hc := contractingWith_perturbedStepFixedOp A f hf hγ₀ hγ
      (perturbedLinearStep A f x₁ y) y
    have hx₁ : IsFixedPt (perturbedStepFixedOp A f (perturbedLinearStep A f x₁ y) y) x₁ :=
      (isFixedPt_perturbedStepFixedOp_iff A f _ y x₁).mpr rfl
    have hx₂ : IsFixedPt (perturbedStepFixedOp A f (perturbedLinearStep A f x₁ y) y) x₂ :=
      (isFixedPt_perturbedStepFixedOp_iff A f _ y x₂).mpr hEq.symm
    exact hc.fixedPoint_unique' hx₁ hx₂
  · intro ξ
    have hc := contractingWith_perturbedStepFixedOp A f hf hγ₀ hγ ξ y
    refine ⟨hc.fixedPoint _, ?_⟩
    exact (isFixedPt_perturbedStepFixedOp_iff A f ξ y _).mp hc.fixedPoint_isFixedPt

/-- Right-inverse identity `perturbedLinearStep A f (perturbedLinearStepInv A f ξ y) y = ξ`
under the contraction hypothesis `‖A⁻¹‖ * γ < 1`. -/
lemma perturbedLinearStep_inv_apply
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1) (ξ : X) (y : Y) :
    perturbedLinearStep A f (perturbedLinearStepInv A f ξ y) y = ξ :=
  perturbedLinearStep_perturbedLinearStepInv_of_bijective A f
    (bijective_perturbedLinearStep A f hf hγ₀ hγ y) ξ

/-- Left-inverse identity `perturbedLinearStepInv A f (perturbedLinearStep A f x y) y = x`
under the contraction hypothesis `‖A⁻¹‖ * γ < 1`. -/
lemma inv_perturbedLinearStep_apply
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1) (x : X) (y : Y) :
    perturbedLinearStepInv A f (perturbedLinearStep A f x y) y = x :=
  perturbedLinearStepInv_perturbedLinearStep_of_bijective A f
    (bijective_perturbedLinearStep A f hf hγ₀ hγ y) x

/-- Fixed-point identity `T_{A, f}(ξ, y) = A⁻¹ (ξ - f(T_{A, f}(ξ, y), y))` under the contraction
hypothesis `‖A⁻¹‖ * γ < 1`. -/
theorem perturbedLinearStepInv_fixed
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1) (ξ : X) (y : Y) :
    perturbedLinearStepInv A f ξ y =
      A.symm (ξ - f (perturbedLinearStepInv A f ξ y, y)) := by
  simpa only [perturbedStepFixedOp_apply] using
    perturbedLinearStepInv_eq_fixedOp_of_bijective A f
      (bijective_perturbedLinearStep A f hf hγ₀ hγ y) ξ

/-- Joint two-point difference bound for `perturbedLinearStepInv` on `X × Y` under `‖A⁻¹‖ * γ < 1`,
requiring no topological or metric structure on `Y`. -/
theorem norm_perturbedLinearStepInv_sub_le
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1) (ξ₁ ξ₂ : X) (y₁ y₂ : Y) :
    ‖perturbedLinearStepInv A f ξ₁ y₁ - perturbedLinearStepInv A f ξ₂ y₂‖ ≤
      (‖(A.symm : X →L[ℝ] X)‖ / (1 - ‖(A.symm : X →L[ℝ] X)‖ * γ)) *
        (‖ξ₁ - ξ₂‖ +
          ‖f (perturbedLinearStepInv A f ξ₂ y₂, y₁) -
            f (perturbedLinearStepInv A f ξ₂ y₂, y₂)‖) := by
  set x₁ := perturbedLinearStepInv A f ξ₁ y₁
  set x₂ := perturbedLinearStepInv A f ξ₂ y₂
  have hx₁ : x₁ = A.symm (ξ₁ - f (x₁, y₁)) := perturbedLinearStepInv_fixed A f hf hγ₀ hγ ξ₁ y₁
  have hx₂ : x₂ = A.symm (ξ₂ - f (x₂, y₂)) := perturbedLinearStepInv_fixed A f hf hγ₀ hγ ξ₂ y₂
  have hdiff : x₁ - x₂ = A.symm ((ξ₁ - ξ₂) - (f (x₁, y₁) - f (x₂, y₂))) := by
    calc
      x₁ - x₂ = A.symm (ξ₁ - f (x₁, y₁)) - A.symm (ξ₂ - f (x₂, y₂)) := by
        conv_lhs => rw [hx₁, hx₂]
      _ = A.symm ((ξ₁ - f (x₁, y₁)) - (ξ₂ - f (x₂, y₂))) := (map_sub A.symm _ _).symm
      _ = A.symm ((ξ₁ - ξ₂) - (f (x₁, y₁) - f (x₂, y₂))) := by congr 1; abel
  have htri : ‖ξ₁ - ξ₂ - (f (x₁, y₁) - f (x₂, y₂))‖ ≤
      ‖ξ₁ - ξ₂‖ + γ * ‖x₁ - x₂‖ + ‖f (x₂, y₁) - f (x₂, y₂)‖ := by
    have h1 : ‖ξ₁ - ξ₂ - (f (x₁, y₁) - f (x₂, y₂))‖ ≤
        ‖ξ₁ - ξ₂‖ + ‖f (x₁, y₁) - f (x₂, y₂)‖ := norm_sub_le _ _
    have h2 : ‖f (x₁, y₁) - f (x₂, y₂)‖ ≤
        ‖f (x₁, y₁) - f (x₂, y₁)‖ + ‖f (x₂, y₁) - f (x₂, y₂)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith [hf y₁ x₁ x₂]
  have hnorm : ‖x₁ - x₂‖ ≤
      ‖(A.symm : X →L[ℝ] X)‖ *
        (‖ξ₁ - ξ₂‖ + γ * ‖x₁ - x₂‖ + ‖f (x₂, y₁) - f (x₂, y₂)‖) := by
    calc
      ‖x₁ - x₂‖ = ‖A.symm ((ξ₁ - ξ₂) - (f (x₁, y₁) - f (x₂, y₂)))‖ := by rw [hdiff]
      _ ≤ ‖(A.symm : X →L[ℝ] X)‖ * ‖(ξ₁ - ξ₂) - (f (x₁, y₁) - f (x₂, y₂))‖ :=
          (A.symm : X →L[ℝ] X).le_opNorm _
      _ ≤ ‖(A.symm : X →L[ℝ] X)‖ *
            (‖ξ₁ - ξ₂‖ + γ * ‖x₁ - x₂‖ + ‖f (x₂, y₁) - f (x₂, y₂)‖) :=
          mul_le_mul_of_nonneg_left htri (norm_nonneg _)
  have hden : 0 < 1 - ‖(A.symm : X →L[ℝ] X)‖ * γ := sub_pos.mpr hγ
  have hmul : (1 - ‖(A.symm : X →L[ℝ] X)‖ * γ) * ‖x₁ - x₂‖ ≤
      ‖(A.symm : X →L[ℝ] X)‖ * (‖ξ₁ - ξ₂‖ + ‖f (x₂, y₁) - f (x₂, y₂)‖) := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden, mul_comm]
  exact hmul

/-- Uniform global Lipschitzness of `ξ ↦ perturbedLinearStepInv A f ξ y` with constant
`‖A⁻¹‖ / (1 - ‖A⁻¹‖ * γ)` for every fixed `y : Y`. -/
theorem lipschitzWith_perturbedLinearStepInv_fst
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1) (y : Y) :
    LipschitzWith
      ⟨‖(A.symm : X →L[ℝ] X)‖ / (1 - ‖(A.symm : X →L[ℝ] X)‖ * γ),
        div_nonneg (norm_nonneg _) (sub_pos.mpr hγ).le⟩
      (fun ξ ↦ perturbedLinearStepInv A f ξ y) := by
  refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖perturbedLinearStepInv A f ξ₁ y - perturbedLinearStepInv A f ξ₂ y‖ ≤
    (‖(A.symm : X →L[ℝ] X)‖ / (1 - ‖(A.symm : X →L[ℝ] X)‖ * γ)) * ‖ξ₁ - ξ₂‖
  simpa only [sub_self, norm_zero, add_zero] using
    norm_perturbedLinearStepInv_sub_le A f hf hγ₀ hγ ξ₁ ξ₂ y y

/-- Global self-homeomorphism `X ≃ₜ X` realized by `x ↦ perturbedLinearStep A f x y` with
inverse `ξ ↦ perturbedLinearStepInv A f ξ y`, requiring no topology on `Y`. -/
noncomputable def perturbedHomeomorphStep
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1) (y : Y) : X ≃ₜ X where
  toFun := fun x ↦ perturbedLinearStep A f x y
  invFun := fun ξ ↦ perturbedLinearStepInv A f ξ y
  left_inv := fun x ↦ inv_perturbedLinearStep_apply A f hf hγ₀ hγ x y
  right_inv := fun ξ ↦ perturbedLinearStep_inv_apply A f hf hγ₀ hγ ξ y
  continuous_toFun := by
    have hflip : LipschitzWith ⟨γ, hγ₀⟩ (fun x ↦ f (x, y)) :=
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact hf y x₁ x₂
    exact (A : X →L[ℝ] X).continuous.add hflip.continuous
  continuous_invFun := (lipschitzWith_perturbedLinearStepInv_fst A f hf hγ₀ hγ y).continuous

@[simp]
lemma perturbedHomeomorphStep_apply
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1) (y : Y) (x : X) :
    perturbedHomeomorphStep A f hf hγ₀ hγ y x = perturbedLinearStep A f x y := by rfl

@[simp]
lemma perturbedHomeomorphStep_symm_apply
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1) (y : Y) (ξ : X) :
    (perturbedHomeomorphStep A f hf hγ₀ hγ y).symm ξ =
      perturbedLinearStepInv A f ξ y := by rfl

/-- Joint Lipschitz estimate for `perturbedLinearStepInv` when `Y` is a pseudometric space and
`y ↦ f (x, y)` is uniformly `ρ`-Lipschitz. -/
theorem norm_perturbedLinearStepInv_sub_le_of_lipschitz_snd
    [PseudoMetricSpace Y]
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ ρ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1)
    (hf_snd : ∀ x y₁ y₂, ‖f (x, y₁) - f (x, y₂)‖ ≤ ρ * dist y₁ y₂)
    (ξ₁ ξ₂ : X) (y₁ y₂ : Y) :
    ‖perturbedLinearStepInv A f ξ₁ y₁ - perturbedLinearStepInv A f ξ₂ y₂‖ ≤
      (‖(A.symm : X →L[ℝ] X)‖ / (1 - ‖(A.symm : X →L[ℝ] X)‖ * γ)) *
        (‖ξ₁ - ξ₂‖ + ρ * dist y₁ y₂) := by
  have hbase := norm_perturbedLinearStepInv_sub_le A f hf hγ₀ hγ ξ₁ ξ₂ y₁ y₂
  have hC : 0 ≤ ‖(A.symm : X →L[ℝ] X)‖ / (1 - ‖(A.symm : X →L[ℝ] X)‖ * γ) :=
    div_nonneg (norm_nonneg _) (sub_pos.mpr hγ).le
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_ hC)
  gcongr
  exact hf_snd _ y₁ y₂

/-- Uniform Lipschitzness of `y ↦ perturbedLinearStepInv A f ξ y` on a pseudometric parameter
space `Y` when `y ↦ f (x, y)` is uniformly `ρ`-Lipschitz. -/
theorem lipschitzWith_perturbedLinearStepInv_snd
    [PseudoMetricSpace Y]
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ ρ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1)
    (hf_snd : ∀ x y₁ y₂, ‖f (x, y₁) - f (x, y₂)‖ ≤ ρ * dist y₁ y₂) (ξ : X) :
    LipschitzWith
      (‖(A.symm : X →L[ℝ] X)‖ * ρ / (1 - ‖(A.symm : X →L[ℝ] X)‖ * γ)).toNNReal
      (fun y ↦ perturbedLinearStepInv A f ξ y) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm]
  have h := norm_perturbedLinearStepInv_sub_le_of_lipschitz_snd
    A f hf hγ₀ hγ hf_snd ξ ξ y₁ y₂
  rw [sub_self, norm_zero, zero_add] at h
  have hmul : (‖(A.symm : X →L[ℝ] X)‖ / (1 - ‖(A.symm : X →L[ℝ] X)‖ * γ)) * (ρ * dist y₁ y₂) =
      (‖(A.symm : X →L[ℝ] X)‖ * ρ / (1 - ‖(A.symm : X →L[ℝ] X)‖ * γ)) * dist y₁ y₂ := by
    ring
  rw [hmul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)

private lemma continuousAt_perturbedLinearStepInv_of_continuousAt_snd
    [TopologicalSpace Y]
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1)
    {ξ₀ : X} {y₀ : Y}
    (hf_cont : ContinuousAt (fun y ↦ f (perturbedLinearStepInv A f ξ₀ y₀, y)) y₀) :
    ContinuousAt (fun p : X × Y ↦ perturbedLinearStepInv A f p.1 p.2) (ξ₀, y₀) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set C : ℝ := ‖(A.symm : X →L[ℝ] X)‖ / (1 - ‖(A.symm : X →L[ℝ] X)‖ * γ)
  have hC₀ : 0 ≤ C := div_nonneg (norm_nonneg _) (sub_pos.mpr hγ).le
  rcases eq_or_lt_of_le hC₀ with hCzero | hCpos
  · refine Eventually.of_forall fun p ↦ ?_
    rw [dist_eq_norm]
    have hle : ‖perturbedLinearStepInv A f p.1 p.2 - perturbedLinearStepInv A f ξ₀ y₀‖ ≤
        C * (‖p.1 - ξ₀‖ + ‖f (perturbedLinearStepInv A f ξ₀ y₀, p.2) -
          f (perturbedLinearStepInv A f ξ₀ y₀, y₀)‖) :=
      norm_perturbedLinearStepInv_sub_le A f hf hγ₀ hγ p.1 ξ₀ p.2 y₀
    rw [← hCzero, zero_mul] at hle
    exact hle.trans_lt hε
  · set x₀ := perturbedLinearStepInv A f ξ₀ y₀
    have hδ : 0 < ε / (2 * C) := div_pos hε (mul_pos two_pos hCpos)
    have hy_ev : ∀ᶠ y in 𝓝 y₀, ‖f (x₀, y) - f (x₀, y₀)‖ < ε / (2 * C) := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hf_cont _ hδ
    have hx_ev : ∀ᶠ ξ in 𝓝 ξ₀, ‖ξ - ξ₀‖ < ε / (2 * C) := by
      rw [Metric.eventually_nhds_iff]
      refine ⟨ε / (2 * C), hδ, fun ξ hξ ↦ ?_⟩
      rwa [← dist_eq_norm]
    rw [nhds_prod_eq]
    filter_upwards [hx_ev.prod_mk hy_ev] with p hp
    rcases hp with ⟨hp₁, hp₂⟩
    rw [dist_eq_norm]
    have hle : ‖perturbedLinearStepInv A f p.1 p.2 - x₀‖ ≤
        C * (‖p.1 - ξ₀‖ + ‖f (x₀, p.2) - f (x₀, y₀)‖) :=
      norm_perturbedLinearStepInv_sub_le A f hf hγ₀ hγ p.1 ξ₀ p.2 y₀
    have hhalf : C * (ε / (2 * C) + ε / (2 * C)) = ε := by
      field_simp
      ring
    calc
      ‖perturbedLinearStepInv A f p.1 p.2 - x₀‖
        ≤ C * (‖p.1 - ξ₀‖ + ‖f (x₀, p.2) - f (x₀, y₀)‖) := hle
      _ < C * (ε / (2 * C) + ε / (2 * C)) :=
          mul_lt_mul_of_pos_left (add_lt_add hp₁ hp₂) hCpos
      _ = ε := hhalf

/-- Joint continuity of `(ξ, y) ↦ perturbedLinearStepInv A f ξ y` on `X × Y` for any topological
space `Y`, assuming `y ↦ f (x, y)` is continuous for each fixed `x : X`. -/
theorem continuous_perturbedLinearStepInv
    [TopologicalSpace Y]
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1)
    (hf_cont : ∀ x, Continuous (fun y ↦ f (x, y))) :
    Continuous (fun p : X × Y ↦ perturbedLinearStepInv A f p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_perturbedLinearStepInv_of_continuousAt_snd A f hf hγ₀ hγ
      (hf_cont _).continuousAt

end LipschitzStability

/-! ### Invertibility of small bounded linear perturbations -/

section SmallLinearPerturb

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Continuous linear automorphism `A + L : X ≃L[ℝ] X` constructed via Neumann series whenever
`L : X →L[ℝ] X` satisfies `‖A⁻¹‖ * ‖L‖ < 1`. -/
noncomputable def smallPerturbLinearEquiv
    (A : X ≃L[ℝ] X) (L : X →L[ℝ] X) (hL : ‖(A.symm : X →L[ℝ] X)‖ * ‖L‖ < 1) :
    X ≃L[ℝ] X :=
  (ContinuousLinearEquiv.unitsEquiv ℝ X
    (Units.oneSub (-((A.symm : X →L[ℝ] X).comp L)) (by
      rw [norm_neg]
      exact ((A.symm : X →L[ℝ] X).opNorm_comp_le L).trans_lt hL))).trans A

/-- The underlying continuous linear map of `smallPerturbLinearEquiv A L hL` is `A + L`. -/
lemma coe_smallPerturbLinearEquiv
    (A : X ≃L[ℝ] X) (L : X →L[ℝ] X) (hL : ‖(A.symm : X →L[ℝ] X)‖ * ‖L‖ < 1) :
    (smallPerturbLinearEquiv A L hL : X →L[ℝ] X) = (A : X →L[ℝ] X) + L := by
  ext x
  have hK : ‖-((A.symm : X →L[ℝ] X).comp L)‖ < 1 := by
    rw [norm_neg]
    exact ((A.symm : X →L[ℝ] X).opNorm_comp_le L).trans_lt hL
  change A (((Units.oneSub (-((A.symm : X →L[ℝ] X).comp L)) hK) : X →L[ℝ] X) x) = A x + L x
  rw [Units.val_oneSub, sub_apply, one_apply_eq_self, neg_apply, sub_neg_eq_add,
    ContinuousLinearMap.comp_apply, map_add]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

@[simp]
lemma smallPerturbLinearEquiv_apply
    (A : X ≃L[ℝ] X) (L : X →L[ℝ] X) (hL : ‖(A.symm : X →L[ℝ] X)‖ * ‖L‖ < 1) (x : X) :
    smallPerturbLinearEquiv A L hL x = A x + L x :=
  DFunLike.congr_fun (coe_smallPerturbLinearEquiv A L hL) x

private lemma coe_smallPerturbLinearEquiv_symm
    (A : X ≃L[ℝ] X) (L : X →L[ℝ] X) (hL : ‖(A.symm : X →L[ℝ] X)‖ * ‖L‖ < 1) :
    ((smallPerturbLinearEquiv A L hL).symm : X →L[ℝ] X) =
      (∑' m : ℕ, (-((A.symm : X →L[ℝ] X).comp L)) ^ m).comp (A.symm : X →L[ℝ] X) := by
  have hK : ‖-((A.symm : X →L[ℝ] X).comp L)‖ < 1 := by
    rw [norm_neg]
    exact ((A.symm : X →L[ℝ] X).opNorm_comp_le L).trans_lt hL
  set u := Units.oneSub (-((A.symm : X →L[ℝ] X).comp L)) hK
  ext x
  change ((ContinuousLinearEquiv.unitsEquiv ℝ X u).symm) (A.symm x) =
    (∑' m : ℕ, (-((A.symm : X →L[ℝ] X).comp L)) ^ m) (A.symm x)
  have hinv : (ContinuousLinearEquiv.unitsEquiv ℝ X u).symm =
      ContinuousLinearEquiv.unitsEquiv ℝ X u⁻¹ := by
    change (ContinuousLinearEquiv.unitsEquiv ℝ X u)⁻¹ = _
    exact (map_inv (ContinuousLinearEquiv.unitsEquiv ℝ X) u).symm
  rw [hinv, ContinuousLinearEquiv.unitsEquiv_apply]
  rfl

/-- Operator-norm bound `‖(A + L)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖L‖)` for small linear
perturbations. -/
theorem norm_smallPerturbLinearEquiv_symm_le
    (A : X ≃L[ℝ] X) (L : X →L[ℝ] X) (hL : ‖(A.symm : X →L[ℝ] X)‖ * ‖L‖ < 1) :
    ‖((smallPerturbLinearEquiv A L hL).symm : X →L[ℝ] X)‖ ≤
      ‖(A.symm : X →L[ℝ] X)‖ / (1 - ‖(A.symm : X →L[ℝ] X)‖ * ‖L‖) := by
  nontriviality X
  set K : X →L[ℝ] X := -((A.symm : X →L[ℝ] X).comp L)
  have hK : ‖K‖ < 1 := by
    rw [norm_neg]
    exact ((A.symm : X →L[ℝ] X).opNorm_comp_le L).trans_lt hL
  have hK_le : ‖K‖ ≤ ‖(A.symm : X →L[ℝ] X)‖ * ‖L‖ := by
    rw [norm_neg]
    exact (A.symm : X →L[ℝ] X).opNorm_comp_le L
  have h1 : ‖(1 : X →L[ℝ] X)‖ = 1 := ContinuousLinearMap.norm_id
  have htsum : ‖∑' m : ℕ, K ^ m‖ ≤ (1 - ‖K‖)⁻¹ := by
    simpa only [h1, sub_self, zero_add] using tsum_geometric_le_of_norm_lt_one K hK
  have hinv_le : (1 - ‖K‖)⁻¹ ≤ (1 - ‖(A.symm : X →L[ℝ] X)‖ * ‖L‖)⁻¹ := by gcongr
  rw [coe_smallPerturbLinearEquiv_symm]
  calc
    ‖(∑' m : ℕ, K ^ m).comp (A.symm : X →L[ℝ] X)‖
      ≤ ‖∑' m : ℕ, K ^ m‖ * ‖(A.symm : X →L[ℝ] X)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - ‖(A.symm : X →L[ℝ] X)‖ * ‖L‖)⁻¹ * ‖(A.symm : X →L[ℝ] X)‖ :=
        mul_le_mul_of_nonneg_right (htsum.trans hinv_le) (norm_nonneg _)
    _ = ‖(A.symm : X →L[ℝ] X)‖ / (1 - ‖(A.symm : X →L[ℝ] X)‖ * ‖L‖) := by
        rw [div_eq_mul_inv, mul_comm]

/-- Convergent Neumann series representation `(A + L)⁻¹ = ∑' m, (-A⁻¹ ∘ L)^m ∘ A⁻¹` in operator
norm. -/
theorem hasSum_smallPerturbLinearEquiv_symm
    (A : X ≃L[ℝ] X) (L : X →L[ℝ] X) (hL : ‖(A.symm : X →L[ℝ] X)‖ * ‖L‖ < 1) :
    HasSum
      (fun m : ℕ ↦ ((-((A.symm : X →L[ℝ] X).comp L)) ^ m).comp (A.symm : X →L[ℝ] X))
      ((smallPerturbLinearEquiv A L hL).symm : X →L[ℝ] X) := by
  have hK : ‖-((A.symm : X →L[ℝ] X).comp L)‖ < 1 := by
    rw [norm_neg]
    exact ((A.symm : X →L[ℝ] X).opNorm_comp_le L).trans_lt hL
  have hgeom : Summable (fun m : ℕ ↦ (-((A.symm : X →L[ℝ] X).comp L)) ^ m) :=
    summable_geometric_of_norm_lt_one hK
  let R : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
    ContinuousLinearMap.compL ℝ X X X |>.flip (A.symm : X →L[ℝ] X)
  have hsum := R.hasSum hgeom.hasSum
  rw [coe_smallPerturbLinearEquiv_symm]
  simpa only [R, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] using hsum

end SmallLinearPerturb

/-! ### Fiberwise and joint $C^r$-regularity -/

section SmoothnessFst

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Fiberwise Fr\'echet derivative of `ξ ↦ perturbedLinearStepInv A f ξ y` for arbitrary
parameter type `Y` (requiring no topology on `Y`). -/
theorem hasFDerivAt_perturbedLinearStepInv_fst
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1)
    (y : Y) (ξ : X)
    (hfd : DifferentiableAt ℝ (fun x ↦ f (x, y)) (perturbedLinearStepInv A f ξ y)) :
    HasFDerivAt (fun ξ' ↦ perturbedLinearStepInv A f ξ' y)
      ((smallPerturbLinearEquiv A
        (fderiv ℝ (fun x ↦ f (x, y)) (perturbedLinearStepInv A f ξ y))
        (norm_symm_mul_fderiv_fst_lt_one A f hf hγ₀ hγ y _)).symm : X →L[ℝ] X) ξ := by
  let H := perturbedHomeomorphStep A f hf hγ₀ hγ y
  have hF : HasFDerivAt (H : X → X)
      ((smallPerturbLinearEquiv A
        (fderiv ℝ (fun x ↦ f (x, y)) (H.symm ξ))
        (norm_symm_mul_fderiv_fst_lt_one A f hf hγ₀ hγ y _)) : X →L[ℝ] X) (H.symm ξ) := by
    rw [coe_smallPerturbLinearEquiv]
    exact (A : X →L[ℝ] X).hasFDerivAt.add hfd.hasFDerivAt
  exact HasFDerivAt.of_local_left_inverse H.continuous_symm.continuousAt hF
    (Eventually.of_forall H.right_inv)

/-- Fiberwise $C^r$-regularity (`1 ≤ r`) of `ξ ↦ perturbedLinearStepInv A f ξ y` for an
arbitrary parameter set `Y` with no topological or smooth structure on `Y`. -/
theorem contDiff_perturbedLinearStepInv_fst
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1)
    (y : Y) {r : ℕ∞ω} (hr : 1 ≤ r) (hfr : ContDiff ℝ r (fun x ↦ f (x, y))) :
    ContDiff ℝ r (fun ξ ↦ perturbedLinearStepInv A f ξ y) := by
  let H := perturbedHomeomorphStep A f hf hγ₀ hγ y
  have hr₀ : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
  have hdiff : ∀ x : X, DifferentiableAt ℝ (fun z ↦ f (z, y)) x :=
    fun x ↦ hfr.differentiable hr₀ x
  have hderiv : ∀ x : X, HasFDerivAt (H : X → X)
      ((smallPerturbLinearEquiv A
        (fderiv ℝ (fun z ↦ f (z, y)) x)
        (norm_symm_mul_fderiv_fst_lt_one A f hf hγ₀ hγ y x)) : X →L[ℝ] X) x := by
    intro x
    rw [coe_smallPerturbLinearEquiv]
    exact (A : X →L[ℝ] X).hasFDerivAt.add (hdiff x).hasFDerivAt
  have hH_cr : ContDiff ℝ r (H : X → X) := (A : X →L[ℝ] X).contDiff.add hfr
  exact H.contDiff_symm hderiv hH_cr

end SmoothnessFst

section SmoothnessJointAux

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def blockTriangEquiv
    (B : X ≃L[ℝ] X) (C : Y →L[ℝ] X) : (X × Y) ≃L[ℝ] (X × Y) where
  toFun := fun p ↦ (B p.1 + C p.2, p.2)
  invFun := fun q ↦ (B.symm (q.1 - C q.2), q.2)
  left_inv := fun p ↦ by simp
  right_inv := fun q ↦ by simp
  map_add' := fun p₁ p₂ ↦ by
    ext
    · simp
      abel
    · simp
  map_smul' := fun c p ↦ by ext <;> simp [smul_add]
  continuous_toFun :=
    (((B : X →L[ℝ] X).continuous.comp continuous_fst).add (C.continuous.comp continuous_snd)).prodMk
      continuous_snd
  continuous_invFun :=
    ((B.symm : X →L[ℝ] X).continuous.comp
      (continuous_fst.sub (C.continuous.comp continuous_snd))).prodMk continuous_snd

private lemma blockTriangEquiv_apply
    (B : X ≃L[ℝ] X) (C : Y →L[ℝ] X) (u : X) (v : Y) :
    blockTriangEquiv B C (u, v) = (B u + C v, v) := rfl

private lemma blockTriangEquiv_symm_apply
    (B : X ≃L[ℝ] X) (C : Y →L[ℝ] X) (w : X) (v : Y) :
    (blockTriangEquiv B C).symm (w, v) = (B.symm (w - C v), v) := rfl

private lemma fderiv_fst_eq_comp_inl
    {f : X × Y → X} {x : X} {y : Y} (hfd : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun z ↦ f (z, y)) x =
      (fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ X Y) := by
  have hcomp : HasFDerivAt (fun z ↦ f (z, y))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ X Y)) x :=
    hfd.hasFDerivAt.comp x (hasFDerivAt_id x |>.prodMk (hasFDerivAt_const y x))
  exact hcomp.fderiv

private lemma fderiv_snd_eq_comp_inr
    {f : X × Y → X} {x : X} {y : Y} (hfd : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun z ↦ f (x, z)) y =
      (fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ X Y) := by
  have hcomp : HasFDerivAt (fun z ↦ f (x, z))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ X Y)) y :=
    hfd.hasFDerivAt.comp y (hasFDerivAt_const x y |>.prodMk (hasFDerivAt_id y))
  exact hcomp.fderiv

end SmoothnessJointAux

section SmoothnessJoint

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma hasFDerivAt_jointStep
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1)
    {x : X} {y : Y} (hfd : DifferentiableAt ℝ f (x, y)) :
    HasFDerivAt (fun p : X × Y ↦ (perturbedLinearStep A f p.1 p.2, p.2))
      (blockTriangEquiv
        (smallPerturbLinearEquiv A (fderiv ℝ (fun z ↦ f (z, y)) x)
          (norm_symm_mul_fderiv_fst_lt_one A f hf hγ₀ hγ y x))
        (fderiv ℝ (fun z ↦ f (x, z)) y) : (X × Y) →L[ℝ] (X × Y))
      (x, y) := by
  have hF : HasFDerivAt (fun p : X × Y ↦ (A p.1 + f p, p.2))
      ((((A : X →L[ℝ] X).comp (ContinuousLinearMap.fst ℝ X Y)) + fderiv ℝ f (x, y)).prod
        (ContinuousLinearMap.snd ℝ X Y)) (x, y) :=
    (((A : X →L[ℝ] X).hasFDerivAt.comp (x, y) hasFDerivAt_fst).add
      hfd.hasFDerivAt).prodMk hasFDerivAt_snd
  have hmap :
      (blockTriangEquiv
        (smallPerturbLinearEquiv A (fderiv ℝ (fun z ↦ f (z, y)) x)
          (norm_symm_mul_fderiv_fst_lt_one A f hf hγ₀ hγ y x))
        (fderiv ℝ (fun z ↦ f (x, z)) y) : (X × Y) →L[ℝ] (X × Y)) =
      (((A : X →L[ℝ] X).comp (ContinuousLinearMap.fst ℝ X Y)) + fderiv ℝ f (x, y)).prod
        (ContinuousLinearMap.snd ℝ X Y) := by
    refine DFunLike.ext _ _ fun p ↦ Prod.ext ?_ rfl
    change (smallPerturbLinearEquiv A (fderiv ℝ (fun z ↦ f (z, y)) x) _ p.1) +
        (fderiv ℝ (fun z ↦ f (x, z)) y p.2) =
      A p.1 + fderiv ℝ f (x, y) p
    rw [smallPerturbLinearEquiv_apply, fderiv_fst_eq_comp_inl hfd, fderiv_snd_eq_comp_inr hfd,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      add_assoc, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hmap]
  exact hF

/-- Partial Fr\'echet derivative of `y ↦ perturbedLinearStepInv A f ξ y` with respect to the
parameter `y` at any point `(T_{A, f}(ξ, y), y)` where `f` is jointly Fr\'echet differentiable:
`D₂ T_{A, f}(ξ, y) = -(A + D₁ f(T_{A, f}(ξ, y), y))⁻¹ ∘ D₂ f(T_{A, f}(ξ, y), y)`. -/
theorem hasFDerivAt_perturbedLinearStepInv_snd
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1)
    (ξ : X) (y : Y)
    (hfd : DifferentiableAt ℝ f (perturbedLinearStepInv A f ξ y, y)) :
    HasFDerivAt (fun y' ↦ perturbedLinearStepInv A f ξ y')
      (-((smallPerturbLinearEquiv A
        (fderiv ℝ (fun z ↦ f (z, y)) (perturbedLinearStepInv A f ξ y))
        (norm_symm_mul_fderiv_fst_lt_one A f hf hγ₀ hγ y _)).symm : X →L[ℝ] X).comp
        (fderiv ℝ (fun z ↦ f (perturbedLinearStepInv A f ξ y, z)) y))
      y := by
  set x₀ := perturbedLinearStepInv A f ξ y
  have hcont_snd : ContinuousAt (fun y' ↦ f (x₀, y')) y :=
    hfd.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hcont_inv : ContinuousAt (fun p : X × Y ↦ perturbedLinearStepInv A f p.1 p.2) (ξ, y) :=
    continuousAt_perturbedLinearStepInv_of_continuousAt_snd A f hf hγ₀ hγ hcont_snd
  have hTtilde_cont :
      ContinuousAt (fun p : X × Y ↦ (perturbedLinearStepInv A f p.1 p.2, p.2)) (ξ, y) :=
    hcont_inv.prodMk continuousAt_snd
  have hG := hasFDerivAt_jointStep A f hf hγ₀ hγ hfd
  have hTtilde_fderiv := HasFDerivAt.of_local_left_inverse hTtilde_cont hG
    (Eventually.of_forall fun p ↦ by
      ext
      · exact perturbedLinearStep_inv_apply A f hf hγ₀ hγ p.1 p.2
      · rfl)
  have hcomp := (hTtilde_fderiv.comp y (hasFDerivAt_const ξ y |>.prodMk (hasFDerivAt_id y))).fst
  have hderiv_eq :
      (-((smallPerturbLinearEquiv A
        (fderiv ℝ (fun z ↦ f (z, y)) x₀)
        (norm_symm_mul_fderiv_fst_lt_one A f hf hγ₀ hγ y x₀)).symm : X →L[ℝ] X).comp
        (fderiv ℝ (fun z ↦ f (x₀, z)) y)) =
      (ContinuousLinearMap.fst ℝ X Y).comp
        (((blockTriangEquiv
          (smallPerturbLinearEquiv A (fderiv ℝ (fun z ↦ f (z, y)) x₀)
            (norm_symm_mul_fderiv_fst_lt_one A f hf hγ₀ hγ y x₀))
          (fderiv ℝ (fun z ↦ f (x₀, z)) y)).symm : (X × Y) →L[ℝ] (X × Y)).comp
          ((0 : Y →L[ℝ] X).prod (ContinuousLinearMap.id ℝ Y))) := by
    ext v
    change -((smallPerturbLinearEquiv A (fderiv ℝ (fun z ↦ f (z, y)) x₀)
        (norm_symm_mul_fderiv_fst_lt_one A f hf hγ₀ hγ y x₀)).symm
        (fderiv ℝ (fun z ↦ f (x₀, z)) y v)) =
      ((blockTriangEquiv
        (smallPerturbLinearEquiv A (fderiv ℝ (fun z ↦ f (z, y)) x₀)
          (norm_symm_mul_fderiv_fst_lt_one A f hf hγ₀ hγ y x₀))
        (fderiv ℝ (fun z ↦ f (x₀, z)) y)).symm (0, v)).1
    rw [blockTriangEquiv_symm_apply, zero_sub, map_neg]
  change HasFDerivAt (fun y' ↦ perturbedLinearStepInv A f ξ y') _ y
  rw [hderiv_eq]
  exact hcomp

/-- Joint $C^r$-regularity (`1 ≤ r`) of `(ξ, y) ↦ perturbedLinearStepInv A f ξ y` on `X × Y`
for real Banach spaces `X` and `Y` when `f : X × Y → X` is jointly `C^r`. -/
theorem contDiff_perturbedLinearStepInv
    [CompleteSpace Y]
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1)
    {r : ℕ∞ω} (hr : 1 ≤ r) (hfr : ContDiff ℝ r f) :
    ContDiff ℝ r (fun p : X × Y ↦ perturbedLinearStepInv A f p.1 p.2) := by
  let Φ : (X × Y) ≃ₜ (X × Y) :=
    { toFun := fun p ↦ (perturbedLinearStep A f p.1 p.2, p.2)
      invFun := fun q ↦ (perturbedLinearStepInv A f q.1 q.2, q.2)
      left_inv := fun p ↦ Prod.ext (inv_perturbedLinearStep_apply A f hf hγ₀ hγ p.1 p.2) rfl
      right_inv := fun q ↦ Prod.ext (perturbedLinearStep_inv_apply A f hf hγ₀ hγ q.1 q.2) rfl
      continuous_toFun :=
        (((A : X →L[ℝ] X).continuous.comp continuous_fst).add hfr.continuous).prodMk
          continuous_snd
      continuous_invFun :=
        (continuous_perturbedLinearStepInv A f hf hγ₀ hγ
          (fun x ↦ hfr.continuous.comp (continuous_const.prodMk continuous_id))).prodMk
          continuous_snd }
  have hr₀ : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
  have hdiff : ∀ p : X × Y, DifferentiableAt ℝ f p := fun p ↦ hfr.differentiable hr₀ p
  have hderiv : ∀ p : X × Y,
      HasFDerivAt (Φ : X × Y → X × Y)
        (blockTriangEquiv
          (smallPerturbLinearEquiv A (fderiv ℝ (fun z ↦ f (z, p.2)) p.1)
            (norm_symm_mul_fderiv_fst_lt_one A f hf hγ₀ hγ p.2 p.1))
          (fderiv ℝ (fun z ↦ f (p.1, z)) p.2) : (X × Y) →L[ℝ] (X × Y)) p :=
    fun p ↦ hasFDerivAt_jointStep A f hf hγ₀ hγ (hdiff p)
  have hΦ_cr : ContDiff ℝ r (Φ : X × Y → X × Y) :=
    (((A : X →L[ℝ] X).contDiff.comp contDiff_fst).add hfr).prodMk contDiff_snd
  have hsymm_cr : ContDiff ℝ r (Φ.symm : X × Y → X × Y) := Φ.contDiff_symm hderiv hΦ_cr
  exact contDiff_fst.comp hsymm_cr

/-- Fiberwise $C^r$-regularity (`1 ≤ r`) of `y ↦ perturbedLinearStepInv A f ξ y` in the Banach
parameter `y : Y` when `f : X × Y → X` is jointly `C^r`. -/
theorem contDiff_perturbedLinearStepInv_snd
    [CompleteSpace Y]
    (A : X ≃L[ℝ] X) (f : X × Y → X) {γ : ℝ}
    (hf : ∀ y x₁ x₂, ‖f (x₁, y) - f (x₂, y)‖ ≤ γ * ‖x₁ - x₂‖)
    (hγ₀ : 0 ≤ γ) (hγ : ‖(A.symm : X →L[ℝ] X)‖ * γ < 1)
    {r : ℕ∞ω} (hr : 1 ≤ r) (hfr : ContDiff ℝ r f) (ξ : X) :
    ContDiff ℝ r (fun y ↦ perturbedLinearStepInv A f ξ y) :=
  (contDiff_perturbedLinearStepInv A f hf hγ₀ hγ hr hfr).comp
    (contDiff_const.prodMk contDiff_id)

end SmoothnessJoint

/-! ### Separate smoothness counterexample -/

section Counterexample

/-- Counterexample perturbation `f(x, y) = (1 / 4) * x^2 * y / (x^2 + y^2)` away from `(0, 0)`
and `f(0, 0) = 0`, which is separately $C^\infty$, jointly continuous, and uniformly
`(1 / 4)`-Lipschitz in `x`, yet whose inverse `T_{Id, f}` fails to be jointly Fr\'echet
differentiable at `(0, 0)`. -/
noncomputable def separateSmoothCounterexampleFn (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 ∧ p.2 = 0 then 0 else (1 / 4 : ℝ) * (p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2))

private lemma separateSmoothCounterexampleFn_of_ne
    {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    separateSmoothCounterexampleFn (x, y) = (1 / 4 : ℝ) * (x ^ 2 * y / (x ^ 2 + y ^ 2)) := by
  have hn : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl⟩
    exact h.elim (· rfl) (· rfl)
  simp [separateSmoothCounterexampleFn, hn]

private lemma separateSmoothCounterexampleFn_zero_left (y : ℝ) :
    separateSmoothCounterexampleFn (0, y) = 0 := by
  by_cases hy : y = 0
  · subst hy; simp [separateSmoothCounterexampleFn]
  · simp [separateSmoothCounterexampleFn, hy]

private lemma separateSmoothCounterexampleFn_zero_right (x : ℝ) :
    separateSmoothCounterexampleFn (x, 0) = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [separateSmoothCounterexampleFn]
  · simp [separateSmoothCounterexampleFn, hx]

/-- For every fixed `y : ℝ`, `x ↦ separateSmoothCounterexampleFn (x, y)` is of class `C^r` for
every `r : ℕ∞ω` (in particular `C^∞` and real-analytic). -/
theorem contDiff_separateSmoothCounterexampleFn_fst (y : ℝ) {r : ℕ∞ω} :
    ContDiff ℝ r (fun x ↦ separateSmoothCounterexampleFn (x, y)) := by
  by_cases hy : y = 0
  · subst hy
    simpa only [separateSmoothCounterexampleFn_zero_right] using contDiff_const
  · have heq : (fun x ↦ separateSmoothCounterexampleFn (x, y)) =
        fun x ↦ (1 / 4 : ℝ) * (x ^ 2 * y / (x ^ 2 + y ^ 2)) := by
      ext x
      exact separateSmoothCounterexampleFn_of_ne (Or.inr hy)
    rw [heq]
    have hden : ∀ x : ℝ, x ^ 2 + y ^ 2 ≠ 0 := fun x ↦ by positivity
    exact contDiff_const.mul
      (((contDiff_id.pow 2).mul contDiff_const).div ((contDiff_id.pow 2).add contDiff_const) hden)

/-- For every fixed `x : ℝ`, `y ↦ separateSmoothCounterexampleFn (x, y)` is of class `C^r` for
every `r : ℕ∞ω` (in particular `C^∞` and real-analytic). -/
theorem contDiff_separateSmoothCounterexampleFn_snd (x : ℝ) {r : ℕ∞ω} :
    ContDiff ℝ r (fun y ↦ separateSmoothCounterexampleFn (x, y)) := by
  by_cases hx : x = 0
  · subst hx
    simpa only [separateSmoothCounterexampleFn_zero_left] using contDiff_const
  · have heq : (fun y ↦ separateSmoothCounterexampleFn (x, y)) =
        fun y ↦ (1 / 4 : ℝ) * (x ^ 2 * y / (x ^ 2 + y ^ 2)) := by
      ext y
      exact separateSmoothCounterexampleFn_of_ne (Or.inl hx)
    rw [heq]
    have hden : ∀ y : ℝ, x ^ 2 + y ^ 2 ≠ 0 := fun y ↦ by positivity
    exact contDiff_const.mul
      ((contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2)) hden)

private lemma abs_separateSmoothCounterexampleFn_le (p : ℝ × ℝ) :
    |separateSmoothCounterexampleFn p| ≤ (1 / 4 : ℝ) * |p.2| := by
  by_cases hp : p.1 = 0 ∧ p.2 = 0
  · simp [separateSmoothCounterexampleFn, hp]
  · have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      rcases not_and_or.mp hp with h₁ | h₂
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
    have hfrac : p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) ≤ 1 :=
      (div_le_one hpos).mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hval : separateSmoothCounterexampleFn p =
        (1 / 4 : ℝ) * (p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2)) := by
      simp [separateSmoothCounterexampleFn, hp]
    have habs : |(1 / 4 : ℝ) * (p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2))| =
        (1 / 4 : ℝ) * ((p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)) * |p.2|) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_div, abs_mul,
        abs_of_nonneg (sq_nonneg _), abs_of_pos hpos]
      ring
    rw [hval, habs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) hfrac) (by norm_num)

/-- The counterexample function `separateSmoothCounterexampleFn` is jointly continuous on
`ℝ × ℝ`. -/
theorem continuous_separateSmoothCounterexampleFn :
    Continuous separateSmoothCounterexampleFn := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases hp : p = (0, 0)
  · subst hp
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hball : Metric.ball (0 : ℝ × ℝ) (4 * ε) ∈ 𝓝 (0, 0) :=
      Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [hball] with q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    have hq2 : |q.2| < 4 * ε := (abs_le.mpr (by
      have hle := norm_snd_le q
      rw [Real.norm_eq_abs] at hle
      exact abs_le.mp hle)).trans_lt hq
    rw [dist_eq_norm, separateSmoothCounterexampleFn_zero_left, sub_zero, Real.norm_eq_abs]
    exact (abs_separateSmoothCounterexampleFn_le q).trans_lt (by linarith)
  · have hp' : ¬ (p.1 = 0 ∧ p.2 = 0) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
    have hpos : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
      rcases not_and_or.mp hp' with h1 | h2
      · positivity
      · positivity
    have hcont : ContinuousAt
        (fun q : ℝ × ℝ ↦ (1 / 4 : ℝ) * (q.1 ^ 2 * q.2 / (q.1 ^ 2 + q.2 ^ 2))) p := by
      refine ContinuousAt.mul continuousAt_const ?_
      refine ContinuousAt.div ?_ ?_ hpos
      · exact ((continuousAt_fst.pow 2).mul continuousAt_snd)
      · exact ((continuousAt_fst.pow 2).add (continuousAt_snd.pow 2))
    refine hcont.congr ?_
    have hopen : {q : ℝ × ℝ | q ≠ (0, 0)} ∈ 𝓝 p := isOpen_ne.mem_nhds hp
    filter_upwards [hopen] with q hq
    have hq' : ¬ (q.1 = 0 ∧ q.2 = 0) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
    simp [separateSmoothCounterexampleFn, hq']

/-- Uniform `(1 / 4)`-Lipschitzness of `x ↦ separateSmoothCounterexampleFn (x, y)` in `x`. -/
theorem lipschitz_separateSmoothCounterexampleFn_fst :
    ∀ y x₁ x₂ : ℝ,
      ‖separateSmoothCounterexampleFn (x₁, y) - separateSmoothCounterexampleFn (x₂, y)‖ ≤
        (1 / 4 : ℝ) * ‖x₁ - x₂‖ := by
  intro y x₁ x₂
  by_cases hy : y = 0
  · subst hy
    simp [separateSmoothCounterexampleFn_zero_right]
  · have hbound : ∀ x : ℝ,
        ‖fderiv ℝ (fun z ↦ separateSmoothCounterexampleFn (z, y)) x‖ ≤ (1 / 4 : ℝ) := by
      intro x
      have hderiv : HasDerivAt (fun z ↦ separateSmoothCounterexampleFn (z, y))
          ((1 / 4 : ℝ) * ((2 * x * y * (x ^ 2 + y ^ 2) - x ^ 2 * y * (2 * x)) /
            (x ^ 2 + y ^ 2) ^ 2)) x := by
        have heq : (fun z ↦ separateSmoothCounterexampleFn (z, y)) =
            fun z ↦ (1 / 4 : ℝ) * (z ^ 2 * y / (z ^ 2 + y ^ 2)) := by
          ext z; exact separateSmoothCounterexampleFn_of_ne (Or.inr hy)
        rw [heq]
        have h1 : HasDerivAt (fun z ↦ z ^ 2 * y) (2 * x * y) x := by
          simpa using ((hasDerivAt_pow 2 x).mul_const y)
        have h2 : HasDerivAt (fun z ↦ z ^ 2 + y ^ 2) (2 * x) x := by
          simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2))
        exact (HasDerivAt.div h1 h2 (by positivity)).const_mul (1 / 4 : ℝ)
      have hfderiv_eq :
          ‖fderiv ℝ (fun z ↦ separateSmoothCounterexampleFn (z, y)) x‖ =
            |(1 / 4 : ℝ) * ((2 * x * y * (x ^ 2 + y ^ 2) - x ^ 2 * y * (2 * x)) /
              (x ^ 2 + y ^ 2) ^ 2)| := by
        rw [← norm_deriv_eq_norm_fderiv, hderiv.deriv, Real.norm_eq_abs]
      have hsimp : (1 / 4 : ℝ) * ((2 * x * y * (x ^ 2 + y ^ 2) - x ^ 2 * y * (2 * x)) /
          (x ^ 2 + y ^ 2) ^ 2) =
          (1 / 4 : ℝ) * (2 * x * y ^ 3 / (x ^ 2 + y ^ 2) ^ 2) := by ring
      rw [hfderiv_eq, hsimp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_div,
        abs_of_pos (by positivity : 0 < (x ^ 2 + y ^ 2) ^ 2)]
      have h2xy : 2 * |x| * |y| ≤ x ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
      have hy2 : y ^ 2 ≤ x ^ 2 + y ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      have hnum : |2 * x * y ^ 3| ≤ (x ^ 2 + y ^ 2) ^ 2 := by
        calc
          |2 * x * y ^ 3| = (2 * |x| * |y|) * y ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow, show |y| ^ 3 = |y| * y ^ 2 by
              rw [pow_succ', sq_abs]]
            ring
          _ ≤ (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2) :=
            mul_le_mul h2xy hy2 (sq_nonneg _) (by positivity)
          _ = (x ^ 2 + y ^ 2) ^ 2 := (sq _).symm
      have hdiv : |2 * x * y ^ 3| / (x ^ 2 + y ^ 2) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr hnum
      linarith
    have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (fun z ↦ separateSmoothCounterexampleFn (z, y)) x :=
      fun x ↦ (contDiff_separateSmoothCounterexampleFn_fst y (r := 1)).differentiable
        one_ne_zero x
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff x)
      (fun x _ ↦ hbound x) (Set.mem_univ x₂) (Set.mem_univ x₁)

/-- For the identity linear part `ContinuousLinearEquiv.refl ℝ ℝ` and
`separateSmoothCounterexampleFn`, the parametric inverse `perturbedLinearStepInv` fails to be
jointly Fr\'echet differentiable at `(0, 0)`. -/
theorem not_differentiableAt_perturbedLinearStepInv_counterexample :
    ¬ DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦
        perturbedLinearStepInv (ContinuousLinearEquiv.refl ℝ ℝ)
          separateSmoothCounterexampleFn p.1 p.2)
      (0, 0) := by
  intro hdiff
  obtain ⟨L, hL⟩ := hdiff
  set A := ContinuousLinearEquiv.refl ℝ ℝ
  set f := separateSmoothCounterexampleFn
  have hnormA : ‖(A.symm : ℝ →L[ℝ] ℝ)‖ * (1 / 4 : ℝ) < 1 := by
    have hid : (A.symm : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ := rfl
    rw [hid, ContinuousLinearMap.norm_id]
    norm_num
  have hinv := inv_perturbedLinearStep_apply A f lipschitz_separateSmoothCounterexampleFn_fst
    (by norm_num) hnormA
  have h0y : ∀ y : ℝ, perturbedLinearStepInv A f 0 y = 0 := fun y ↦ by
    have hstep : perturbedLinearStep A f 0 y = 0 := by
      simp [A, f, separateSmoothCounterexampleFn_zero_left]
    simpa only [hstep] using hinv 0 y
  have hx0 : ∀ x : ℝ, perturbedLinearStepInv A f x 0 = x := fun x ↦ by
    have hstep : perturbedLinearStep A f x 0 = x := by
      simp [A, f, separateSmoothCounterexampleFn_zero_right]
    simpa only [hstep] using hinv x 0
  have hdiag : ∀ y : ℝ, perturbedLinearStepInv A f ((9 / 8 : ℝ) * y) y = y := fun y ↦ by
    have hstep : perturbedLinearStep A f y y = (9 / 8 : ℝ) * y := by
      by_cases hy : y = 0
      · subst hy; simp [A, f, separateSmoothCounterexampleFn_zero_left]
      · have hne : y ≠ 0 ∨ y ≠ 0 := Or.inl hy
        rw [perturbedLinearStep_apply, ContinuousLinearEquiv.refl_apply]
        dsimp only [f]
        rw [separateSmoothCounterexampleFn_of_ne hne]
        field_simp
        ring
    simpa only [hstep] using hinv y y
  have hL01 : L (0, 1) = 0 := by
    have hc : HasDerivAt (fun y : ℝ ↦ ((0 : ℝ), y)) (0, 1) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const 0 (0 : ℝ)) (hasDerivAt_id (0 : ℝ))
    have hcomp : HasDerivAt (fun y : ℝ ↦ perturbedLinearStepInv A f 0 y) (L (0, 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hL hc rfl
    have hconst : (fun y : ℝ ↦ perturbedLinearStepInv A f 0 y) = fun _ ↦ (0 : ℝ) := funext h0y
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const 0 (0 : ℝ))
  have hL10 : L (1, 0) = 1 := by
    have hc : HasDerivAt (fun x : ℝ ↦ (x, (0 : ℝ))) (1, 0) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const 0 (0 : ℝ))
    have hcomp : HasDerivAt (fun x : ℝ ↦ perturbedLinearStepInv A f x 0) (L (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hL hc rfl
    have hid : (fun x : ℝ ↦ perturbedLinearStepInv A f x 0) = id := funext hx0
    rw [hid] at hcomp
    exact hcomp.unique (hasDerivAt_id (0 : ℝ))
  have hLdiag : L (9 / 8, 1) = 1 := by
    have hmul : HasDerivAt (fun y : ℝ ↦ (9 / 8 : ℝ) * y) (9 / 8 : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (9 / 8 : ℝ)
    have hc : HasDerivAt (fun y : ℝ ↦ ((9 / 8 : ℝ) * y, y)) (9 / 8, 1) 0 :=
      HasDerivAt.prodMk hmul (hasDerivAt_id (0 : ℝ))
    have hcomp : HasDerivAt (fun y : ℝ ↦ perturbedLinearStepInv A f ((9 / 8 : ℝ) * y) y)
        (L (9 / 8, 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hL hc (by simp)
    have hid : (fun y : ℝ ↦ perturbedLinearStepInv A f ((9 / 8 : ℝ) * y) y) = id :=
      funext hdiag
    rw [hid] at hcomp
    exact hcomp.unique (hasDerivAt_id (0 : ℝ))
  have hlin : L (9 / 8, 1) = (9 / 8 : ℝ) * L (1, 0) + L (0, 1) := by
    have hvec : ((9 / 8 : ℝ), (1 : ℝ)) = (9 / 8 : ℝ) • (1, 0) + (0, 1) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul]
  rw [hLdiag, hL10, hL01] at hlin
  norm_num at hlin

end Counterexample

end PaperLib.Dynamics

