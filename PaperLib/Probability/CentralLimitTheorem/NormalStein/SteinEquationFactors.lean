module

public import PaperLib.Probability.Distributions.ChenStein.Approximation
public import PaperLib.Probability.Distributions.ChenStein.Basic
public import PaperLib.Probability.SteinMethod.NormalEquation.Basic
public import PaperLib.Probability.SteinMethod.NormalEquation.Characterization
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Moments

import PaperLib.Probability.SteinMethod.NormalEquation.Regularity

/-!
# Normal Stein Operator, Gaussian Characterization, and Sharp Regularity Factors

Foundational normal Stein operators, Gaussian characterization (`Z ~ N(0, 1)` iff
`E[f'(Z) - Z f(Z)] = 0` for `C¹` functions with bounded derivative, bridging directly to
`ProbabilityTheory.SatisfiesGaussianStein`), the canonical normal Stein ODE solution
`f_h(x) = exp(x ^ 2 / 2) * ∫ u in Iic x, (h u - E[h(Z)]) * exp(-(u ^ 2 / 2))`, and Stein's
sharp regularity factors for bounded and `1`-Lipschitz test functions (`‖f_h'‖_∞ ≤ √(2 / π)`,
`‖f_h''‖_∞ ≤ 2`, `‖f_h‖_∞ ≤ √(π / 2) ‖h - Eh‖_∞`, `‖f_h'‖_∞ ≤ 2 ‖h - Eh‖_∞`).

## Main declarations

* `ProbabilityTheory.NormalStein.steinOp`,
  `ProbabilityTheory.NormalStein.SatisfiesSteinIdentity`: standard normal Stein differential
  operator and Stein identity predicate.
* `ProbabilityTheory.NormalStein.gaussian_characterization_iff`: Stein's characterization of
  `gaussianReal 0 1` (`μ = gaussianReal 0 1 ↔ SatisfiesSteinIdentity μ`).
* `ProbabilityTheory.NormalStein.steinSolution`,
  `ProbabilityTheory.NormalStein.steinSolution_solves_eq`: explicit canonical Stein solution and
  exact `C¹` Stein differential equation identity.
* `ProbabilityTheory.NormalStein.steinSolution_deriv_lipschitz_bounds`,
  `ProbabilityTheory.NormalStein.steinSolution_bounded_bounds`: sharp Stein regularity bounds for
  `1`-Lipschitz and bounded test functions.
* `ProbabilityTheory.NormalStein.exists_satisfiesSteinIdentity_witness`,
  `ProbabilityTheory.NormalStein.not_satisfiesSteinIdentity_rademacher`: positive and negative
  non-vacuity witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory

namespace NormalStein

/-! ### 1. Standard Normal Stein Operator and Gaussian Characterization -/

section SteinOperatorAndCharacterization

/-- The standard normal Stein differential operator `f ↦ (x ↦ deriv f x - x * f x)` associated
with `gaussianReal 0 1`. -/
abbrev steinOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.normalSteinOp f x

/-- Definitional unfolding of `ProbabilityTheory.NormalStein.steinOp`. -/
lemma steinOp_def (f : ℝ → ℝ) :
    steinOp f = fun x ↦ deriv f x - x * f x :=
  ProbabilityTheory.normalSteinOp_def f

/-- Pointwise evaluation of `ProbabilityTheory.NormalStein.steinOp`. -/
@[simp, grind =]
theorem steinOp_apply (f : ℝ → ℝ) (x : ℝ) :
    steinOp f x = deriv f x - x * f x :=
  ProbabilityTheory.normalSteinOp_apply f x

/-- Action of `steinOp` on the zero function. -/
@[simp]
theorem steinOp_zero : steinOp 0 = 0 :=
  ProbabilityTheory.normalSteinOp_zero

/-- Action of `steinOp` on constant functions. -/
@[simp]
theorem steinOp_const (c : ℝ) : steinOp (fun _ ↦ c) = fun x ↦ -x * c :=
  ProbabilityTheory.normalSteinOp_const c

/-- Action of `steinOp` on the identity function. -/
@[simp]
theorem steinOp_id : steinOp id = fun x ↦ 1 - x ^ 2 :=
  ProbabilityTheory.normalSteinOp_id

/-- Pointwise linearity of `steinOp` under scalar multiplication. -/
theorem steinOp_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    steinOp (fun y ↦ c * f y) x = c * steinOp f x :=
  ProbabilityTheory.normalSteinOp_const_mul c f x

/-- Pointwise additivity of `steinOp` at differentiable points. -/
theorem steinOp_add {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    steinOp (fun y ↦ f y + g y) x = steinOp f x + steinOp g x :=
  ProbabilityTheory.normalSteinOp_add hf hg

/-- A Borel probability measure `μ` on `ℝ` satisfies the standard normal Stein identity if
`id` is `μ`-integrable and `∫ x, steinOp f x ∂μ = 0` for every bounded `f ∈ C¹(ℝ)` with
bounded derivative. -/
abbrev SatisfiesSteinIdentity (μ : Measure ℝ) : Prop :=
  ProbabilityTheory.SatisfiesGaussianStein 0 1 μ

/-- Definitional unfolding of `ProbabilityTheory.NormalStein.SatisfiesSteinIdentity`. -/
lemma satisfiesSteinIdentity_def (μ : Measure ℝ) :
    SatisfiesSteinIdentity μ = (Integrable id μ ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) → (∃ B, ∀ x, |deriv f x| ≤ B) →
        ∫ x, steinOp f x ∂μ = 0) := by
  rw [SatisfiesSteinIdentity, ProbabilityTheory.satisfiesGaussianStein_def]
  simp only [ProbabilityTheory.gaussianSteinOp_zero_one]

/-- Logical equivalence characterizing `SatisfiesSteinIdentity μ`. -/
theorem satisfiesSteinIdentity_iff {μ : Measure ℝ} :
    SatisfiesSteinIdentity μ ↔ Integrable id μ ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) → (∃ B, ∀ x, |deriv f x| ≤ B) →
        ∫ x, steinOp f x ∂μ = 0 := by
  rw [satisfiesSteinIdentity_def]

/-- **Stein's Characterization of the Standard Normal Law**: a Borel probability measure `μ` on `ℝ`
equals `gaussianReal 0 1` if and only if `id` is `μ`-integrable and `∫ x, steinOp f x ∂μ = 0`
for all bounded `f ∈ C¹(ℝ)` with bounded derivative. -/
theorem gaussian_characterization_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    μ = gaussianReal 0 1 ↔ SatisfiesSteinIdentity μ :=
  ProbabilityTheory.eq_gaussianReal_iff_satisfiesGaussianStein 0 1

end SteinOperatorAndCharacterization

/-! ### 2. Canonical Normal Stein Equation Solution and Sharp Regularity Bounds -/

section SteinSolutionAndBounds

/-- The canonical solution `f_h(x) = exp(x^2 / 2) * ∫ u in Iic x, (h u - E[h(Z)]) * exp(-(u^2 / 2))`
to the standard normal Stein differential equation `f'(x) - x * f(x) = h(x) - E[h(Z)]`. -/
abbrev steinSolution (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.normalSteinSol h x

/-- Definitional unfolding of `ProbabilityTheory.NormalStein.steinSolution`. -/
lemma steinSolution_def (h : ℝ → ℝ) :
    steinSolution h = fun x ↦
      exp (x ^ 2 / 2) * ∫ u in Iic x, (h u - ∫ z, h z ∂gaussianReal 0 1) * exp (-(u ^ 2 / 2)) := by
  ext x
  exact ProbabilityTheory.normalSteinSol_apply h x

/-- Pointwise evaluation of `ProbabilityTheory.NormalStein.steinSolution`. -/
@[simp, grind =]
theorem steinSolution_apply (h : ℝ → ℝ) (x : ℝ) :
    steinSolution h x =
      exp (x ^ 2 / 2) * ∫ u in Iic x, (h u - ∫ z, h z ∂gaussianReal 0 1) * exp (-(u ^ 2 / 2)) :=
  ProbabilityTheory.normalSteinSol_apply h x

/-- Action of `steinSolution` on constant functions. -/
@[simp]
theorem steinSolution_const (c : ℝ) : steinSolution (fun _ ↦ c) = 0 :=
  ProbabilityTheory.normalSteinSol_const c

/-- Action of `steinSolution` on the identity function. -/
@[simp]
theorem steinSolution_id : steinSolution id = fun _ ↦ -1 :=
  ProbabilityTheory.normalSteinSol_id

/-- **Canonical Normal Stein ODE Solution**: for every continuous `gaussianReal 0 1`-integrable
function `h : ℝ → ℝ`, `steinSolution h` belongs to `C¹(ℝ)` and solves
`steinOp (steinSolution h) x = h x - ∫ z, h z ∂gaussianReal 0 1` everywhere on `ℝ`. -/
theorem steinSolution_solves_eq {h : ℝ → ℝ} (hcont : Continuous h)
    (hh : Integrable h (gaussianReal 0 1)) :
    ContDiff ℝ 1 (steinSolution h) ∧
      ∀ x : ℝ, steinOp (steinSolution h) x = h x - ∫ z, h z ∂gaussianReal 0 1 := by
  refine ⟨ProbabilityTheory.contDiff_one_normalSteinSol hcont hh, fun x ↦ ?_⟩
  exact ProbabilityTheory.normalSteinOp_normalSteinSol hcont hh x

/-- **Stein's Sharp Regularity Factors for `1`-Lipschitz Test Functions**: if `h : ℝ → ℝ` is
`1`-Lipschitz, then `steinSolution h ∈ C¹(ℝ)` solves the normal Stein ODE everywhere and obeys:
1. `|steinSolution h x| ≤ 1`,
2. `|deriv (steinSolution h) x| ≤ √(2 / π)`,
3. `|deriv (steinSolution h) x - deriv (steinSolution h) y| ≤ 2 * |x - y|` (and when `h` is
   differentiable with `|deriv h| ≤ 1`, `|deriv (deriv (steinSolution h)) x| ≤ 2`; see
   `abs_second_deriv_steinSolution_le`). -/
theorem steinSolution_deriv_lipschitz_bounds {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    ContDiff ℝ 1 (steinSolution h) ∧
      (∀ x : ℝ, steinOp (steinSolution h) x = h x - ∫ z, h z ∂gaussianReal 0 1) ∧
      (∀ x : ℝ, |steinSolution h x| ≤ 1) ∧
      (∀ x : ℝ, |deriv (steinSolution h) x| ≤ sqrt (2 / π)) ∧
      (∀ x y : ℝ, |deriv (steinSolution h) x - deriv (steinSolution h) y| ≤ 2 * |x - y|) := by
  refine ⟨ProbabilityTheory.contDiff_one_normalSteinSol_of_lipschitzWith hh,
    fun x ↦ ProbabilityTheory.normalSteinOp_normalSteinSol_of_lipschitzWith hh x,
    fun x ↦ by simpa using ProbabilityTheory.abs_normalSteinSol_le_of_lipschitzWith hh x,
    fun x ↦ by
      simpa using
        ProbabilityTheory.abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith hh x,
    fun x y ↦ by
      simpa using
        ProbabilityTheory.abs_deriv_normalSteinSol_sub_le_of_lipschitzWith hh x y⟩

/-- **Second-Derivative Factor `2` for Differentiable `1`-Lipschitz Test Functions**: if
`h : ℝ → ℝ` is differentiable with `|deriv h w| ≤ 1` for all `w`, then
`|deriv (deriv (steinSolution h)) x| ≤ 2` for every `x : ℝ`. -/
theorem abs_second_deriv_steinSolution_le {h : ℝ → ℝ} (hd : Differentiable ℝ h)
    (h1 : ∀ w : ℝ, |deriv h w| ≤ 1) (x : ℝ) :
    |deriv (deriv (steinSolution h)) x| ≤ 2 := by
  simpa using ProbabilityTheory.abs_deriv_deriv_normalSteinSol_le hd (L := 1) (by simpa using h1) x

/-- **Stein's Regularity Factors for Bounded Centered Test Functions**: if `h : ℝ → ℝ` is continuous
and satisfies `|h u - ∫ z, h z ∂gaussianReal 0 1| ≤ M` everywhere, then for all `x : ℝ`,
`|steinSolution h x| ≤ √(π / 2) * M` and `|deriv (steinSolution h) x| ≤ 2 * M`. -/
theorem steinSolution_bounded_bounds {h : ℝ → ℝ} (hcont : Continuous h) {M : ℝ}
    (hM : ∀ u : ℝ, |h u - ∫ z, h z ∂gaussianReal 0 1| ≤ M) (x : ℝ) :
    |steinSolution h x| ≤ sqrt (π / 2) * M ∧ |deriv (steinSolution h) x| ≤ 2 * M :=
  ⟨ProbabilityTheory.abs_normalSteinSol_le_of_abs_sub_integral_le hcont hM x,
    ProbabilityTheory.abs_deriv_normalSteinSol_le_of_abs_sub_integral_le hcont hM x⟩

end SteinSolutionAndBounds

/-! ### 3. Non-Vacuity Witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `SatisfiesSteinIdentity`: `gaussianReal 0 1`. -/
theorem exists_satisfiesSteinIdentity_witness :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ SatisfiesSteinIdentity μ :=
  ⟨gaussianReal 0 1, inferInstance, ProbabilityTheory.satisfiesGaussianStein_gaussianReal 0 1⟩

/-- Negative non-vacuity witness for `SatisfiesSteinIdentity`: the symmetric Rademacher measure
`(2⁻¹) • dirac (-1) + (2⁻¹) • dirac 1` has mean `0` and variance `1` yet fails
`SatisfiesSteinIdentity`. -/
theorem not_satisfiesSteinIdentity_rademacher :
    ¬ SatisfiesSteinIdentity
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
  ProbabilityTheory.not_satisfiesGaussianStein_rademacher

end Witnesses

end NormalStein

end ProbabilityTheory
