module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Annealed and Quenched Franz–Parisi Potentials and Discrete Forward Differences

This module formalizes the annealed and quenched discrete Franz–Parisi potentials, the
one-dimensional discrete forward difference operator, and their first-order monotonicity
and difference identities.

## Main declarations

* `ProbabilityTheory.annealedFranzParisi`, `ProbabilityTheory.annealedFranzParisi_def`,
  `ProbabilityTheory.annealedFranzParisi_apply`: annealed Franz–Parisi potential
  `q ↦ -lam * q - Real.log (f_ov q)`.
* `ProbabilityTheory.annealedFranzParisi_discrete_eq_neg_log_integral`: identification of the
  single-atom exponential expectation `-Real.log (∫ t, Set.indicator {q} ... ∂ν)` with
  `annealedFranzParisi (fun t ↦ ν.real {t}) lam q`.
* `ProbabilityTheory.differentiableAt_annealedFranzParisi`,
  `ProbabilityTheory.deriv_annealedFranzParisi`,
  `ProbabilityTheory.deriv_annealedFranzParisi_eq_neg_sub_div`,
  `ProbabilityTheory.add_deriv_annealedFranzParisi`,
  `ProbabilityTheory.deriv_annealedFranzParisi_nonneg_iff`,
  `ProbabilityTheory.deriv_annealedFranzParisi_nonpos_iff`: differentiability and derivative
  sign criteria for the annealed Franz–Parisi potential.
* `ProbabilityTheory.discreteForwardDiff`, `ProbabilityTheory.discreteForwardDiff_def`,
  `ProbabilityTheory.discreteForwardDiff_apply`, `ProbabilityTheory.discreteForwardDiff_add`,
  `ProbabilityTheory.discreteForwardDiff_sub`, `ProbabilityTheory.discreteForwardDiff_neg`,
  `ProbabilityTheory.discreteForwardDiff_const_mul`,
  `ProbabilityTheory.discreteForwardDiff_const`, `ProbabilityTheory.discreteForwardDiff_neg_mul`,
  `ProbabilityTheory.discreteForwardDiff_annealedFranzParisi`,
  `ProbabilityTheory.add_discreteForwardDiff_annealedFranzParisi`,
  `ProbabilityTheory.discreteForwardDiff_annealedFranzParisi_nonneg_iff`,
  `ProbabilityTheory.discreteForwardDiff_annealedFranzParisi_nonpos_iff`: discrete forward
  difference operator and annealed potential difference identities.
* `ProbabilityTheory.quenchedFranzParisiDiscrete`,
  `ProbabilityTheory.quenchedFranzParisiDiscrete_def`,
  `ProbabilityTheory.quenchedFranzParisiDiscrete_apply`,
  `ProbabilityTheory.quenchedFranzParisiDiscrete_sub_eq_neg_integral_log_div`,
  `ProbabilityTheory.discreteForwardDiff_quenchedFranzParisiDiscrete`: quenched discrete
  Franz–Parisi potential on real inner product spaces and its log-ratio difference formula.
* `ProbabilityTheory.deriv_annealedFranzParisi_gaussian`,
  `ProbabilityTheory.deriv_annealedFranzParisi_gaussian_nonneg_iff`,
  `ProbabilityTheory.deriv_annealedFranzParisi_gaussian_nonpos_iff`,
  `ProbabilityTheory.discreteForwardDiff_annealedFranzParisi_rademacher`,
  `ProbabilityTheory.exists_signChange_discreteForwardDiff_rademacher`,
  `ProbabilityTheory.exists_signChange_discreteForwardDiff_symmetricOverlap`,
  `ProbabilityTheory.exists_quenchedFranzParisiDiscrete_sub_witness`: Gaussian, discrete
  symmetric overlap, and two-dimensional quenched inner-product witnesses.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### Annealed Franz–Parisi potential -/

section AnnealedFranzParisi

/-- The annealed Franz–Parisi potential `q ↦ -lam * q - Real.log (f_ov q)` associated with
an overlap weight function `f_ov : ℝ → ℝ` and coupling parameter `lam : ℝ`. -/
noncomputable def annealedFranzParisi (f_ov : ℝ → ℝ) (lam q : ℝ) : ℝ :=
  -lam * q - Real.log (f_ov q)

/-- Function-level unfolding of `ProbabilityTheory.annealedFranzParisi`. -/
theorem annealedFranzParisi_def (f_ov : ℝ → ℝ) (lam : ℝ) :
    annealedFranzParisi f_ov lam = fun q ↦ -lam * q - Real.log (f_ov q) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.annealedFranzParisi`. -/
@[simp, grind =]
theorem annealedFranzParisi_apply (f_ov : ℝ → ℝ) (lam q : ℝ) :
    annealedFranzParisi f_ov lam q = -lam * q - Real.log (f_ov q) := by
  rfl

/-- On any measure `ν` on `ℝ` assigning positive mass to `{q}`, the negative logarithm of the
singleton-restricted exponential expectation equals
`annealedFranzParisi (fun t ↦ ν.real {t}) lam q`. -/
theorem annealedFranzParisi_discrete_eq_neg_log_integral
    (ν : Measure ℝ) {lam q : ℝ} (hq : 0 < ν.real {q}) :
    -Real.log (∫ t : ℝ, Set.indicator {q} (fun s ↦ Real.exp (lam * s)) t ∂ν) =
      annealedFranzParisi (fun t ↦ ν.real {t}) lam q := by
  have hsingle :
      ∫ t : ℝ, Set.indicator {q} (fun s ↦ Real.exp (lam * s)) t ∂ν =
        ν.real {q} * Real.exp (lam * q) := by
    rw [integral_indicator (MeasurableSet.singleton q)]
    have hcongr :
        ∫ t in ({q} : Set ℝ), Real.exp (lam * t) ∂ν =
          ∫ _ in ({q} : Set ℝ), Real.exp (lam * q) ∂ν := by
      refine setIntegral_congr_fun (MeasurableSet.singleton q) ?_
      intro t ht
      rw [Set.mem_singleton_iff] at ht
      rw [ht]
    rw [hcongr, setIntegral_const, smul_eq_mul]
  rw [hsingle, Real.log_mul hq.ne' (Real.exp_pos _).ne', Real.log_exp,
    annealedFranzParisi_apply]
  ring

/-- Differentiability of `annealedFranzParisi f_ov lam` at `q` when `f_ov q > 0` and `f_ov` is
differentiable at `q`. -/
theorem differentiableAt_annealedFranzParisi {f_ov : ℝ → ℝ} {lam q : ℝ}
    (hf_pos : 0 < f_ov q) (hf_diff : DifferentiableAt ℝ f_ov q) :
    DifferentiableAt ℝ (annealedFranzParisi f_ov lam) q := by
  rw [annealedFranzParisi_def]
  exact ((differentiableAt_const (-lam)).mul differentiableAt_id).sub
    (hf_diff.log hf_pos.ne')

/-- Derivative formula `deriv (annealedFranzParisi f_ov lam) q = -lam - deriv (log ∘ f_ov) q`
when `f_ov q > 0` and `f_ov` is differentiable at `q`. -/
theorem deriv_annealedFranzParisi {f_ov : ℝ → ℝ} {lam q : ℝ}
    (hf_pos : 0 < f_ov q) (hf_diff : DifferentiableAt ℝ f_ov q) :
    deriv (annealedFranzParisi f_ov lam) q = -lam - deriv (fun t ↦ Real.log (f_ov t)) q := by
  rw [annealedFranzParisi_def]
  have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ -lam * t) q :=
    (differentiableAt_const (-lam)).mul differentiableAt_id
  have hlog : DifferentiableAt ℝ (fun t ↦ Real.log (f_ov t)) q := hf_diff.log hf_pos.ne'
  rw [deriv_fun_sub hlin hlog, deriv_const_mul_field, deriv_id'', mul_one]

/-- Derivative formula expressing `deriv (annealedFranzParisi f_ov lam) q` via the logarithmic
derivative `-lam - deriv f_ov q / f_ov q`. -/
theorem deriv_annealedFranzParisi_eq_neg_sub_div {f_ov : ℝ → ℝ} {lam q : ℝ}
    (hf_pos : 0 < f_ov q) (hf_diff : DifferentiableAt ℝ f_ov q) :
    deriv (annealedFranzParisi f_ov lam) q = -lam - deriv f_ov q / f_ov q := by
  rw [deriv_annealedFranzParisi hf_pos hf_diff, deriv.log hf_diff hf_pos.ne']

/-- Shifted derivative identity `lam + deriv (annealedFranzParisi f_ov lam) q =
-deriv (log ∘ f_ov) q`. -/
theorem add_deriv_annealedFranzParisi {f_ov : ℝ → ℝ} {lam q : ℝ}
    (hf_pos : 0 < f_ov q) (hf_diff : DifferentiableAt ℝ f_ov q) :
    lam + deriv (annealedFranzParisi f_ov lam) q = -deriv (fun t ↦ Real.log (f_ov t)) q := by
  rw [deriv_annealedFranzParisi hf_pos hf_diff]
  ring

/-- Nonnegativity criterion for the derivative of the annealed Franz–Parisi potential. -/
theorem deriv_annealedFranzParisi_nonneg_iff {f_ov : ℝ → ℝ} {lam q : ℝ}
    (hf_pos : 0 < f_ov q) (hf_diff : DifferentiableAt ℝ f_ov q) :
    0 ≤ deriv (annealedFranzParisi f_ov lam) q ↔ deriv (fun t ↦ Real.log (f_ov t)) q ≤ -lam := by
  rw [deriv_annealedFranzParisi hf_pos hf_diff]
  exact sub_nonneg

/-- Nonpositivity criterion for the derivative of the annealed Franz–Parisi potential. -/
theorem deriv_annealedFranzParisi_nonpos_iff {f_ov : ℝ → ℝ} {lam q : ℝ}
    (hf_pos : 0 < f_ov q) (hf_diff : DifferentiableAt ℝ f_ov q) :
    deriv (annealedFranzParisi f_ov lam) q ≤ 0 ↔ -lam ≤ deriv (fun t ↦ Real.log (f_ov t)) q := by
  rw [deriv_annealedFranzParisi hf_pos hf_diff]
  exact sub_nonpos

end AnnealedFranzParisi

/-! ### Discrete forward difference operator -/

section DiscreteForwardDiff

/-- One-dimensional discrete forward difference operator with step function `a : ℝ → ℝ`,
defined by `(f (q + a q) - f q) / a q`. -/
noncomputable def discreteForwardDiff (a f : ℝ → ℝ) (q : ℝ) : ℝ :=
  (f (q + a q) - f q) / a q

/-- Function-level unfolding of `ProbabilityTheory.discreteForwardDiff`. -/
theorem discreteForwardDiff_def (a f : ℝ → ℝ) :
    discreteForwardDiff a f = fun q ↦ (f (q + a q) - f q) / a q := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.discreteForwardDiff`. -/
@[simp, grind =]
theorem discreteForwardDiff_apply (a f : ℝ → ℝ) (q : ℝ) :
    discreteForwardDiff a f q = (f (q + a q) - f q) / a q := by
  rfl

/-- Additivity of `ProbabilityTheory.discreteForwardDiff`. -/
theorem discreteForwardDiff_add (a f g : ℝ → ℝ) (q : ℝ) :
    discreteForwardDiff a (fun t ↦ f t + g t) q =
      discreteForwardDiff a f q + discreteForwardDiff a g q := by
  simp only [discreteForwardDiff_apply]
  ring

/-- Subtractivity of `ProbabilityTheory.discreteForwardDiff`. -/
theorem discreteForwardDiff_sub (a f g : ℝ → ℝ) (q : ℝ) :
    discreteForwardDiff a (fun t ↦ f t - g t) q =
      discreteForwardDiff a f q - discreteForwardDiff a g q := by
  simp only [discreteForwardDiff_apply]
  ring

/-- Negation equivariance of `ProbabilityTheory.discreteForwardDiff`. -/
theorem discreteForwardDiff_neg (a f : ℝ → ℝ) (q : ℝ) :
    discreteForwardDiff a (fun t ↦ -f t) q = -discreteForwardDiff a f q := by
  simp only [discreteForwardDiff_apply]
  ring

/-- Scalar multiplication equivariance of `ProbabilityTheory.discreteForwardDiff`. -/
theorem discreteForwardDiff_const_mul (a : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (q : ℝ) :
    discreteForwardDiff a (fun t ↦ c * f t) q = c * discreteForwardDiff a f q := by
  simp only [discreteForwardDiff_apply]
  ring

/-- Vanishing of `ProbabilityTheory.discreteForwardDiff` on constant functions. -/
theorem discreteForwardDiff_const (a : ℝ → ℝ) (c q : ℝ) :
    discreteForwardDiff a (fun _ ↦ c) q = 0 := by
  simp only [discreteForwardDiff_apply, sub_self, zero_div]

/-- Forward difference of the linear coupling term `t ↦ -lam * t` at a point with nonzero step
`a q ≠ 0`. -/
theorem discreteForwardDiff_neg_mul {a : ℝ → ℝ} {lam q : ℝ} (ha : a q ≠ 0) :
    discreteForwardDiff a (fun t ↦ -lam * t) q = -lam := by
  simp only [discreteForwardDiff_apply]
  have hnum : -lam * (q + a q) - -lam * q = -lam * a q := by ring
  rw [hnum, mul_div_cancel_right₀ _ ha]

/-- Forward difference formula for `annealedFranzParisi f_ov lam` when `a q ≠ 0`. -/
theorem discreteForwardDiff_annealedFranzParisi {a f_ov : ℝ → ℝ} {lam q : ℝ} (ha : a q ≠ 0) :
    discreteForwardDiff a (annealedFranzParisi f_ov lam) q =
      -lam - discreteForwardDiff a (fun t ↦ Real.log (f_ov t)) q := by
  rw [annealedFranzParisi_def, discreteForwardDiff_sub, discreteForwardDiff_neg_mul ha]

/-- Shifted forward difference identity for `annealedFranzParisi f_ov lam` when `a q ≠ 0`. -/
theorem add_discreteForwardDiff_annealedFranzParisi {a f_ov : ℝ → ℝ} {lam q : ℝ}
    (ha : a q ≠ 0) :
    lam + discreteForwardDiff a (annealedFranzParisi f_ov lam) q =
      -discreteForwardDiff a (fun t ↦ Real.log (f_ov t)) q := by
  rw [discreteForwardDiff_annealedFranzParisi ha]
  ring

/-- Nonnegativity criterion for the discrete forward difference of `annealedFranzParisi`
when `a q ≠ 0`. -/
theorem discreteForwardDiff_annealedFranzParisi_nonneg_iff {a f_ov : ℝ → ℝ} {lam q : ℝ}
    (ha : a q ≠ 0) :
    0 ≤ discreteForwardDiff a (annealedFranzParisi f_ov lam) q ↔
      discreteForwardDiff a (fun t ↦ Real.log (f_ov t)) q ≤ -lam := by
  rw [discreteForwardDiff_annealedFranzParisi ha]
  exact sub_nonneg

/-- Nonpositivity criterion for the discrete forward difference of `annealedFranzParisi`
when `a q ≠ 0`. -/
theorem discreteForwardDiff_annealedFranzParisi_nonpos_iff {a f_ov : ℝ → ℝ} {lam q : ℝ}
    (ha : a q ≠ 0) :
    discreteForwardDiff a (annealedFranzParisi f_ov lam) q ≤ 0 ↔
      -lam ≤ discreteForwardDiff a (fun t ↦ Real.log (f_ov t)) q := by
  rw [discreteForwardDiff_annealedFranzParisi ha]
  exact sub_nonpos

end DiscreteForwardDiff

/-! ### Quenched discrete Franz–Parisi potential -/

section QuenchedFranzParisi

/-- Quenched discrete Franz–Parisi potential at overlap `q` and coupling `lam` for a reference
measure `P₀` on a real inner product space `E` and joint disorder-observation law `Pjoint` on
`E × E`. -/
noncomputable def quenchedFranzParisiDiscrete {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (P₀ : Measure E) (Pjoint : Measure (E × E))
    (lam q : ℝ) : ℝ :=
  -∫ xy : E × E, Real.log (∫ x' : E,
    Set.indicator {x' : E | @inner ℝ _ _ xy.1 x' = q}
      (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀) ∂Pjoint

/-- Function-level unfolding of `ProbabilityTheory.quenchedFranzParisiDiscrete`. -/
theorem quenchedFranzParisiDiscrete_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (P₀ : Measure E) (Pjoint : Measure (E × E))
    (lam : ℝ) :
    quenchedFranzParisiDiscrete P₀ Pjoint lam = fun q ↦
      -∫ xy : E × E, Real.log (∫ x' : E,
        Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q}
          (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀)
        ∂Pjoint := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.quenchedFranzParisiDiscrete`. -/
@[simp, grind =]
theorem quenchedFranzParisiDiscrete_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (P₀ : Measure E) (Pjoint : Measure (E × E))
    (lam q : ℝ) :
    quenchedFranzParisiDiscrete P₀ Pjoint lam q =
      -∫ xy : E × E, Real.log (∫ x' : E,
        Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q}
          (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀)
        ∂Pjoint := by
  rfl

/-- Difference of `quenchedFranzParisiDiscrete` at two overlap levels `q₁` and `q₀` expressed
as the negative expectation of the logarithm of the partition ratio, under integrability and
`Pjoint`-a.e. strict positivity of both partition integrals. -/
theorem quenchedFranzParisiDiscrete_sub_eq_neg_integral_log_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {P₀ : Measure E} {Pjoint : Measure (E × E)} {lam q₁ q₀ : ℝ}
    (hInt₁ : Integrable (fun xy : E × E ↦ Real.log (∫ x' : E,
      Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q₁}
        (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀)) Pjoint)
    (hInt₀ : Integrable (fun xy : E × E ↦ Real.log (∫ x' : E,
      Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q₀}
        (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀)) Pjoint)
    (hpos₁ : ∀ᵐ xy : E × E ∂Pjoint, 0 < ∫ x' : E,
      Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q₁}
        (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀)
    (hpos₀ : ∀ᵐ xy : E × E ∂Pjoint, 0 < ∫ x' : E,
      Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q₀}
        (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀) :
    quenchedFranzParisiDiscrete P₀ Pjoint lam q₁ -
      quenchedFranzParisiDiscrete P₀ Pjoint lam q₀ =
      -∫ xy : E × E, Real.log
        ((∫ x' : E, Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q₁}
            (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀) /
         (∫ x' : E, Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q₀}
            (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀))
        ∂Pjoint := by
  rw [quenchedFranzParisiDiscrete_apply, quenchedFranzParisiDiscrete_apply]
  have hneg :
      (-∫ xy : E × E, Real.log (∫ x' : E,
          Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q₁}
            (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀)
          ∂Pjoint) -
      (-∫ xy : E × E, Real.log (∫ x' : E,
          Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q₀}
            (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀)
          ∂Pjoint) =
      -(∫ xy : E × E, Real.log (∫ x' : E,
          Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q₁}
            (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀)
          ∂Pjoint -
        ∫ xy : E × E, Real.log (∫ x' : E,
          Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q₀}
            (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀)
          ∂Pjoint) := by
    ring
  rw [hneg, ← integral_sub hInt₁ hInt₀]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hpos₁, hpos₀] with xy h1 h0
  exact (Real.log_div h1.ne' h0.ne').symm

/-- Discrete forward difference of `quenchedFranzParisiDiscrete` expressed as the normalized
negative expectation of the logarithm of the partition ratio. -/
theorem discreteForwardDiff_quenchedFranzParisiDiscrete
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {P₀ : Measure E} {Pjoint : Measure (E × E)} {a : ℝ → ℝ} {lam q : ℝ}
    (hInt₁ : Integrable (fun xy : E × E ↦ Real.log (∫ x' : E,
      Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q + a q}
        (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀)) Pjoint)
    (hInt₀ : Integrable (fun xy : E × E ↦ Real.log (∫ x' : E,
      Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q}
        (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀)) Pjoint)
    (hpos₁ : ∀ᵐ xy : E × E ∂Pjoint, 0 < ∫ x' : E,
      Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q + a q}
        (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀)
    (hpos₀ : ∀ᵐ xy : E × E ∂Pjoint, 0 < ∫ x' : E,
      Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q}
        (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀) :
    discreteForwardDiff a (quenchedFranzParisiDiscrete P₀ Pjoint lam) q =
      (-∫ xy : E × E, Real.log
        ((∫ x' : E, Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q + a q}
            (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀) /
         (∫ x' : E, Set.indicator {x' : E | ⟪xy.1, x'⟫_ℝ = q}
            (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀))
        ∂Pjoint) / a q := by
  rw [discreteForwardDiff_apply,
    quenchedFranzParisiDiscrete_sub_eq_neg_integral_log_div hInt₁ hInt₀ hpos₁ hpos₀]

end QuenchedFranzParisi

/-! ### Concrete witnesses -/

section Witnesses

/-- Derivative of the annealed Franz–Parisi potential for the standard Gaussian overlap density
`f_ov t = Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi)`. -/
theorem deriv_annealedFranzParisi_gaussian (lam q : ℝ) :
    deriv (annealedFranzParisi
      (fun t ↦ Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi)) lam) q = q - lam := by
  let f_ov : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi)
  have hf_pos : 0 < f_ov q := by
    dsimp [f_ov]
    positivity
  have hpow : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-q) q := by
    have hsq := ((hasDerivAt_pow 2 q).neg).div_const (2 : ℝ)
    convert hsq using 1
    ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
      (Real.exp (-q ^ 2 / 2) * (-q)) q :=
    hpow.exp
  have hf_has : HasDerivAt f_ov (-q * f_ov q) q := by
    convert hexp.div_const (Real.sqrt (2 * Real.pi)) using 1
    dsimp [f_ov]
    ring
  rw [deriv_annealedFranzParisi_eq_neg_sub_div hf_pos hf_has.differentiableAt, hf_has.deriv,
    mul_div_cancel_right₀ _ hf_pos.ne']
  ring

/-- For the standard Gaussian overlap density, the annealed Franz–Parisi potential has
nonnegative derivative at `q` if and only if `lam ≤ q`. -/
theorem deriv_annealedFranzParisi_gaussian_nonneg_iff (lam q : ℝ) :
    0 ≤ deriv (annealedFranzParisi
      (fun t ↦ Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi)) lam) q ↔ lam ≤ q := by
  rw [deriv_annealedFranzParisi_gaussian]
  exact sub_nonneg

/-- For the standard Gaussian overlap density, the annealed Franz–Parisi potential has
nonpositive derivative at `q` if and only if `q ≤ lam`. -/
theorem deriv_annealedFranzParisi_gaussian_nonpos_iff (lam q : ℝ) :
    deriv (annealedFranzParisi
      (fun t ↦ Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi)) lam) q ≤ 0 ↔ q ≤ lam := by
  rw [deriv_annealedFranzParisi_gaussian]
  exact sub_nonpos

/-- For the two-point symmetric Rademacher law on `{-1, 1}`, the discrete forward difference of
`annealedFranzParisi` from `q = -1` to `q + 2 = 1` equals `-lam`. -/
theorem discreteForwardDiff_annealedFranzParisi_rademacher (lam : ℝ) :
    discreteForwardDiff (fun _ ↦ (2 : ℝ))
      (annealedFranzParisi (fun t ↦ TauCeti.Probability.rademacherMeasure.real {t}) lam) (-1) =
      -lam := by
  have ha : (fun _ : ℝ ↦ (2 : ℝ)) (-1) ≠ 0 := by norm_num
  rw [discreteForwardDiff_annealedFranzParisi ha, discreteForwardDiff_apply]
  have h1 : TauCeti.Probability.rademacherMeasure.real {(1 : ℝ)} = 1 / 2 := by
    rw [Measure.real_def, TauCeti.Probability.rademacherMeasure_singleton]
    simp
  have hm1 : TauCeti.Probability.rademacherMeasure.real {(-1 : ℝ)} = 1 / 2 := by
    rw [Measure.real_def, TauCeti.Probability.rademacherMeasure_singleton]
    simp
  norm_num [h1, hm1]

/-- Two-point symmetric Rademacher overlap witness exhibiting sign reversal of the discrete
forward difference of `annealedFranzParisi` across `lam₁ < 0 < lam₂` on the positive-mass
support `{-1, 1}`. -/
theorem exists_signChange_discreteForwardDiff_rademacher :
    ∃ (ν : Measure ℝ) (a : ℝ → ℝ) (q lam₁ lam₂ : ℝ),
      IsProbabilityMeasure ν ∧
      (∀ t : ℝ, ν.real {-t} = ν.real {t}) ∧
      a q ≠ 0 ∧ 0 < ν.real {q} ∧ 0 < ν.real {q + a q} ∧
      lam₁ < 0 ∧ 0 < lam₂ ∧
      0 < discreteForwardDiff a (annealedFranzParisi (fun t ↦ ν.real {t}) lam₁) q ∧
      discreteForwardDiff a (annealedFranzParisi (fun t ↦ ν.real {t}) lam₂) q < 0 := by
  refine ⟨TauCeti.Probability.rademacherMeasure, fun _ ↦ 2, -1, -1, 1,
    inferInstance, ?_, by norm_num, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro t
    simp only [Measure.real_def, TauCeti.Probability.rademacherMeasure_singleton]
    by_cases h1 : t = 1
    · subst h1
      simp
    · by_cases hm1 : t = -1
      · subst hm1
        simp
      · have hneg1 : ¬(-t = -1) := fun h ↦ h1 (by linarith)
        have hneg2 : ¬(-t = 1) := fun h ↦ hm1 (by linarith)
        simp [h1, hm1, hneg1, hneg2]
  · rw [Measure.real_def, TauCeti.Probability.rademacherMeasure_singleton]
    norm_num
  · rw [Measure.real_def, TauCeti.Probability.rademacherMeasure_singleton]
    norm_num
  · rw [discreteForwardDiff_annealedFranzParisi_rademacher]
    norm_num
  · rw [discreteForwardDiff_annealedFranzParisi_rademacher]
    norm_num

/-- Symmetric overlap witness at fixed positive coupling `lam = 1 / 4` realizing both negative
and positive discrete forward differences of `annealedFranzParisi` on the support `{-1, 0, 1}`
of the symmetric law `(1 / 4) δ_{-1} + (1 / 2) δ₀ + (1 / 4) δ₁`. -/
theorem exists_signChange_discreteForwardDiff_symmetricOverlap :
    ∃ (ν : Measure ℝ) (a : ℝ → ℝ) (lam q₁ q₂ : ℝ),
      IsProbabilityMeasure ν ∧
      (∀ t : ℝ, ν.real {-t} = ν.real {t}) ∧
      0 < lam ∧ a q₁ ≠ 0 ∧ a q₂ ≠ 0 ∧
      0 < ν.real {q₁} ∧ 0 < ν.real {q₁ + a q₁} ∧
      0 < ν.real {q₂} ∧ 0 < ν.real {q₂ + a q₂} ∧
      discreteForwardDiff a (annealedFranzParisi (fun t ↦ ν.real {t}) lam) q₁ < 0 ∧
      0 < discreteForwardDiff a (annealedFranzParisi (fun t ↦ ν.real {t}) lam) q₂ := by
  let w₁ : ℝ≥0 := 1 / 4
  let w₀ : ℝ≥0 := 1 / 2
  let ν : Measure ℝ :=
    w₁ • Measure.dirac (-1) + w₀ • Measure.dirac 0 + w₁ • Measure.dirac 1
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
      ENNReal.smul_def, smul_eq_mul, mul_one]
    have hwsum : (w₁ : ℝ≥0∞) + (w₀ : ℝ≥0∞) + (w₁ : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
      congr 1
      norm_num [w₁, w₀]
    exact hwsum
  have hreal (t : ℝ) :
      ν.real {t} = if t = -1 ∨ t = 1 then (1 / 4 : ℝ) else if t = 0 then (1 / 2 : ℝ) else 0 := by
    have hdirac (c : ℝ) : (Measure.dirac c).real {t} = if c = t then 1 else 0 := by
      rw [Measure.real_def, Measure.dirac_apply' _ (MeasurableSet.singleton t)]
      by_cases hct : c = t
      · simp [hct]
      · simp [hct]
    have hadd (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
        (μ₁ + μ₂).real {t} = μ₁.real {t} + μ₂.real {t} := by
      simp only [Measure.real_def, FunLike.coe_add, Pi.add_apply]
      exact ENNReal.toReal_add (measure_ne_top μ₁ {t}) (measure_ne_top μ₂ {t})
    have hsmul (w : ℝ≥0) (c : ℝ) :
        (w • Measure.dirac c).real {t} = (w : ℝ) * (Measure.dirac c).real {t} := by
      simp only [Measure.real_def, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    have hsum : ν.real {t} =
        (w₁ : ℝ) * (Measure.dirac (-1 : ℝ)).real {t} +
        (w₀ : ℝ) * (Measure.dirac (0 : ℝ)).real {t} +
        (w₁ : ℝ) * (Measure.dirac (1 : ℝ)).real {t} := by
      dsimp only [ν]
      rw [hadd, hadd, hsmul, hsmul, hsmul]
    rw [hsum, hdirac (-1), hdirac 0, hdirac 1]
    by_cases hm1 : t = -1
    · subst hm1
      norm_num [w₁, w₀]
    · by_cases h1 : t = 1
      · subst h1
        norm_num [w₁, w₀]
      · by_cases h0 : t = 0
        · subst h0
          norm_num [w₁, w₀]
        · have hm1' : (-1 : ℝ) ≠ t := fun h ↦ hm1 h.symm
          have h0' : (0 : ℝ) ≠ t := fun h ↦ h0 h.symm
          have h1' : (1 : ℝ) ≠ t := fun h ↦ h1 h.symm
          simp [hm1, h1, h0, hm1', h0', h1']
  have hsym : ∀ t : ℝ, ν.real {-t} = ν.real {t} := by
    intro t
    rw [hreal (-t), hreal t]
    by_cases ht1 : t = 1
    · subst ht1
      norm_num
    · by_cases htm1 : t = -1
      · subst htm1
        norm_num
      · by_cases ht0 : t = 0
        · subst ht0
          norm_num
        · have hn1 : ¬(-t = -1) := fun h ↦ ht1 (by linarith)
          have hn2 : ¬(-t = 1) := fun h ↦ htm1 (by linarith)
          have hn0 : ¬(-t = 0) := fun h ↦ ht0 (by linarith)
          simp [ht1, htm1, ht0, hn1, hn2, hn0]
  have hm1_val : ν.real {(-1 : ℝ)} = 1 / 4 := by
    rw [hreal]
    norm_num
  have h0_val : ν.real {(0 : ℝ)} = 1 / 2 := by
    rw [hreal]
    norm_num
  have h1_val : ν.real {(1 : ℝ)} = 1 / 4 := by
    rw [hreal]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 4 : ℝ) < Real.log 2 := by
    have hexp_neg : (3 / 4 : ℝ) < Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 4 : ℝ) ≠ 0)]
    have hexp_pos : Real.exp (1 / 4 : ℝ) < 2 := by
      rw [Real.exp_neg] at hexp_neg
      have hinv := inv_strictAnti₀ (by norm_num) hexp_neg
      rw [inv_inv] at hinv
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_pos
  refine ⟨ν, fun _ ↦ 1, 1 / 4, -1, 0, hprob, hsym, by norm_num, by norm_num, by norm_num,
    by rw [hm1_val]; norm_num, by norm_num [h0_val], by rw [h0_val]; norm_num,
    by norm_num [h1_val], ?_, ?_⟩
  · have ha : (fun _ : ℝ ↦ (1 : ℝ)) (-1) ≠ 0 := by norm_num
    rw [discreteForwardDiff_annealedFranzParisi ha, discreteForwardDiff_apply]
    norm_num [hm1_val, h0_val]
    rw [one_div, Real.log_inv]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  · have ha : (fun _ : ℝ ↦ (1 : ℝ)) 0 ≠ 0 := by norm_num
    rw [discreteForwardDiff_annealedFranzParisi ha, discreteForwardDiff_apply]
    norm_num [h0_val, h1_val]
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      Real.log_inv, Real.log_inv]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith

/-- Two-dimensional quenched inner-product witness on `EuclideanSpace ℝ (Fin 2)` jointly
inhabiting the hypotheses of `quenchedFranzParisiDiscrete_sub_eq_neg_integral_log_div` and
evaluating the difference across overlaps `1` and `0` to `-Real.sqrt lam`. -/
theorem exists_quenchedFranzParisiDiscrete_sub_witness (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ (mE : MeasurableSpace (EuclideanSpace ℝ (Fin 2)))
      (P₀ : @Measure (EuclideanSpace ℝ (Fin 2)) mE)
      (Pjoint : @Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (@Prod.instMeasurableSpace _ _ mE mE)),
      @IsProbabilityMeasure _ mE P₀ ∧
      @IsProbabilityMeasure _ (@Prod.instMeasurableSpace _ _ mE mE) Pjoint ∧
      @Integrable ℝ _ _ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (@Prod.instMeasurableSpace _ _ mE mE)
        (fun xy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          Real.log (@MeasureTheory.integral (EuclideanSpace ℝ (Fin 2)) ℝ _ _ mE P₀
            (Set.indicator {x' : EuclideanSpace ℝ (Fin 2) | ⟪xy.1, x'⟫_ℝ = 1}
              (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)))))
        Pjoint ∧
      @Integrable ℝ _ _ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (@Prod.instMeasurableSpace _ _ mE mE)
        (fun xy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          Real.log (@MeasureTheory.integral (EuclideanSpace ℝ (Fin 2)) ℝ _ _ mE P₀
            (Set.indicator {x' : EuclideanSpace ℝ (Fin 2) | ⟪xy.1, x'⟫_ℝ = 0}
              (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)))))
        Pjoint ∧
      (∀ᵐ xy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ∂Pjoint,
        0 < @MeasureTheory.integral (EuclideanSpace ℝ (Fin 2)) ℝ _ _ mE P₀
          (Set.indicator {x' : EuclideanSpace ℝ (Fin 2) | ⟪xy.1, x'⟫_ℝ = 1}
            (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)))) ∧
      (∀ᵐ xy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ∂Pjoint,
        0 < @MeasureTheory.integral (EuclideanSpace ℝ (Fin 2)) ℝ _ _ mE P₀
          (Set.indicator {x' : EuclideanSpace ℝ (Fin 2) | ⟪xy.1, x'⟫_ℝ = 0}
            (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)))) ∧
      @quenchedFranzParisiDiscrete (EuclideanSpace ℝ (Fin 2)) _ _ mE P₀ Pjoint lam 1 -
        @quenchedFranzParisiDiscrete (EuclideanSpace ℝ (Fin 2)) _ _ mE P₀ Pjoint lam 0 =
        -Real.sqrt lam := by
  let mE : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel (EuclideanSpace ℝ (Fin 2))
  have _ : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let w : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := w • Measure.dirac e₀ + w • Measure.dirac e₁
  let Pjoint : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    Measure.dirac (e₀, e₀)
  have hP₀ : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    simp only [P₀, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one, w]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hPjoint : IsProbabilityMeasure Pjoint := inferInstance
  have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := by
    simp [e₀]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [e₀, e₁, PiLp.inner_apply]
  have hnorm0 : ‖e₀ - Real.sqrt lam • e₀‖ ^ 2 = (1 - Real.sqrt lam) ^ 2 := by
    rw [show e₀ - Real.sqrt lam • e₀ = (1 - Real.sqrt lam) • e₀ by module]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have he₀n : ‖e₀‖ = 1 := by simp [e₀]
    rw [he₀n, one_pow, mul_one]
  have hnorm1 : ‖e₀ - Real.sqrt lam • e₁‖ ^ 2 = 1 + lam := by
    rw [norm_sub_sq_real, inner_smul_right, he₀₁, mul_zero, mul_zero, sub_zero, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have he₀n : ‖e₀‖ = 1 := by simp [e₀]
    have he₁n : ‖e₁‖ = 1 := by simp [e₁]
    rw [he₀n, he₁n, one_pow, mul_one, Real.sq_sqrt hlam]
  let Z (q : ℝ) (xy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
    ∫ x' : EuclideanSpace ℝ (Fin 2),
      Set.indicator {x' : EuclideanSpace ℝ (Fin 2) | ⟪xy.1, x'⟫_ℝ = q}
        (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖xy.2 - Real.sqrt lam • x'‖ ^ 2)) x' ∂P₀
  have hZ_eval (q : ℝ) :
      Z q (e₀, e₀) =
        (1 / 2 : ℝ) * Set.indicator {x' : EuclideanSpace ℝ (Fin 2) | ⟪e₀, x'⟫_ℝ = q}
          (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖e₀ - Real.sqrt lam • x'‖ ^ 2)) e₀ +
        (1 / 2 : ℝ) * Set.indicator {x' : EuclideanSpace ℝ (Fin 2) | ⟪e₀, x'⟫_ℝ = q}
          (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖e₀ - Real.sqrt lam • x'‖ ^ 2)) e₁ := by
    dsimp [Z, P₀]
    have hwt : w ≠ ⊤ := ENNReal.ofReal_ne_top
    have hi₀ : Integrable
        (Set.indicator {x' : EuclideanSpace ℝ (Fin 2) | ⟪e₀, x'⟫_ℝ = q}
          (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖e₀ - Real.sqrt lam • x'‖ ^ 2)))
        (w • Measure.dirac e₀) :=
      (integrable_dirac (by simp)).smul_measure hwt
    have hi₁ : Integrable
        (Set.indicator {x' : EuclideanSpace ℝ (Fin 2) | ⟪e₀, x'⟫_ℝ = q}
          (fun x' ↦ Real.exp (-(1 / 2 : ℝ) * ‖e₀ - Real.sqrt lam • x'‖ ^ 2)))
        (w • Measure.dirac e₁) :=
      (integrable_dirac (by simp)).smul_measure hwt
    rw [integral_add_measure hi₀ hi₁, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [w]
  have hZ1 : Z 1 (e₀, e₀) = (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 - Real.sqrt lam) ^ 2) := by
    rw [hZ_eval 1, Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, he₀₀]),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, he₀₁]; norm_num), mul_zero, add_zero,
      hnorm0]
  have hZ0 : Z 0 (e₀, e₀) = (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 + lam)) := by
    rw [hZ_eval 0, Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, he₀₀]; norm_num),
      Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, he₀₁]), mul_zero, zero_add, hnorm1]
  have hInt1 : Integrable (fun xy ↦ Real.log (Z 1 xy)) Pjoint :=
    integrable_dirac (by simp)
  have hInt0 : Integrable (fun xy ↦ Real.log (Z 0 xy)) Pjoint :=
    integrable_dirac (by simp)
  have hpos1 : ∀ᵐ xy ∂Pjoint, 0 < Z 1 xy := by
    rw [ae_iff]
    refine measure_mono_null (t := ({(e₀, e₀)} : Set _)ᶜ) (fun xy hxy hmem ↦ ?_)
      (by simp [Pjoint])
    exact hxy (by rw [Set.mem_singleton_iff.mp hmem, hZ1]; positivity)
  have hpos0 : ∀ᵐ xy ∂Pjoint, 0 < Z 0 xy := by
    rw [ae_iff]
    refine measure_mono_null (t := ({(e₀, e₀)} : Set _)ᶜ) (fun xy hxy hmem ↦ ?_)
      (by simp [Pjoint])
    exact hxy (by rw [Set.mem_singleton_iff.mp hmem, hZ0]; positivity)
  refine ⟨mE, P₀, Pjoint, hP₀, hPjoint, hInt1, hInt0, hpos1, hpos0, ?_⟩
  rw [quenchedFranzParisiDiscrete_sub_eq_neg_integral_log_div hInt1 hInt0 hpos1 hpos0,
    integral_dirac]
  change -Real.log (Z 1 (e₀, e₀) / Z 0 (e₀, e₀)) = -Real.sqrt lam
  rw [hZ1, hZ0]
  have hdiv :
      ((1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 - Real.sqrt lam) ^ 2)) /
        ((1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 + lam))) =
        Real.exp (Real.sqrt lam) := by
    rw [mul_div_mul_left _ _ (by norm_num), ← Real.exp_sub]
    congr 1
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam
    linarith [show (1 - Real.sqrt lam) ^ 2 = 1 - 2 * Real.sqrt lam + Real.sqrt lam ^ 2 by ring]
  rw [hdiv, Real.log_exp]

end Witnesses

end ProbabilityTheory
