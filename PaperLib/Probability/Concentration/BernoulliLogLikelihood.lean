module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Sym.Card
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Concentration of the Bernoulli Log-Likelihood

This module formalizes the concentration inequality for sums of centered Bernoulli log-likelihood
terms due to Y. Zhao (*A note on the concentration of Bernoulli log-likelihood*, 2020,
Corollary 1):

1. **Pointwise log-likelihood and negative binary entropy**:
   `ProbabilityTheory.bernoulliLogLikTerm` and `ProbabilityTheory.bernoulliNegEntropy`, with
   boundary evaluations at `0` and `1`, symmetry, nonpositivity on `[0, 1]`, and exact
   expectation identity under `bernoulliMeasure (1 : ℝ) 0 p`.
2. **Sharp sub-quadratic cumulant generating function bound**: for every `p : unitInterval` and
   `t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)`,
   `cgf (fun x ↦ bernoulliLogLikTerm (p : ℝ) x - bernoulliNegEntropy (p : ℝ))`
   `(bernoulliMeasure 1 0 p) t ≤ t ^ 2`, proved on `(0, 1)` by twice differentiating the tilted
   log-MGF and bounding its second derivative via `(exp (w / 2) + exp (-w / 2)) ^ 2 ≥ 2 * w ^ 2`.
3. **General Chernoff concentration**: one-sided upper, one-sided lower, and two-sided tail
   inequalities `≤ Real.exp (-η ^ 2 / (4 * s.card + 2 * η))` (respectively `2 * Real.exp (...)`)
   for finite sums of independent centered Bernoulli log-likelihood variables.
4. **Symmetric graph specialization**: specialization to independent unordered edge indicators
   indexed by `{e : Sym2 V // ¬ e.IsDiag}` on a finite vertex set `V`, yielding both the tighter
   factor-`2` bound and the factor-`4` bound `ProbabilityTheory.rdpgBernoulliLogLik_tail` for
   ordered off-diagonal pairs `i ≠ j`.
5. **Sharpness without centering**: a concrete product-space Bernoulli counterexample showing
   failure of the two-sided tail bound without centering by `bernoulliNegEntropy`.

## Main declarations

* `ProbabilityTheory.bernoulliLogLikTerm`, `ProbabilityTheory.bernoulliNegEntropy`
* `ProbabilityTheory.integral_bernoulliLogLikTerm_of_hasLaw`
* `ProbabilityTheory.cgf_bernoulliLogLikTerm_sub_le`,
  `ProbabilityTheory.mgf_bernoulliLogLikTerm_sub_le`,
  `ProbabilityTheory.cgf_bernoulliLogLikTerm_sub_le_of_hasLaw`,
  `ProbabilityTheory.mgf_bernoulliLogLikTerm_sub_le_of_hasLaw`
* `ProbabilityTheory.iIndepFun.measureReal_sum_bernoulliLogLik_ge_le`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_bernoulliLogLik_le_neg_le`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_sum_bernoulliLogLik_ge_le`
* `ProbabilityTheory.rdpgBernoulliLogLik_tail_two`,
  `ProbabilityTheory.rdpgBernoulliLogLik_tail`
* `ProbabilityTheory.exists_uncentered_bernoulliLogLik_fails_tail`
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 1. Pointwise log-likelihood and negative binary entropy -/

section Definitions

/-- Pointwise Bernoulli log-likelihood contribution
`x * Real.log p + (1 - x) * Real.log (1 - p)`. -/
noncomputable def bernoulliLogLikTerm (p x : ℝ) : ℝ :=
  x * Real.log p + (1 - x) * Real.log (1 - p)

/-- Definitional equality for `bernoulliLogLikTerm`. -/
theorem bernoulliLogLikTerm_def :
    bernoulliLogLikTerm = fun p x : ℝ ↦ x * Real.log p + (1 - x) * Real.log (1 - p) := by
  rfl

/-- Application form of `bernoulliLogLikTerm`. -/
theorem bernoulliLogLikTerm_apply (p x : ℝ) :
    bernoulliLogLikTerm p x = x * Real.log p + (1 - x) * Real.log (1 - p) := by
  rfl

/-- At `p = 0`, `bernoulliLogLikTerm 0 x = 0` under Lean's totalized `Real.log 0 = 0`. -/
@[simp, grind =]
theorem bernoulliLogLikTerm_zero_left (x : ℝ) : bernoulliLogLikTerm 0 x = 0 := by
  simp [bernoulliLogLikTerm_apply]

/-- At `p = 1`, `bernoulliLogLikTerm 1 x = 0` under Lean's totalized `Real.log 0 = 0`. -/
@[simp, grind =]
theorem bernoulliLogLikTerm_one_left (x : ℝ) : bernoulliLogLikTerm 1 x = 0 := by
  simp [bernoulliLogLikTerm_apply]

/-- At `x = 0`, `bernoulliLogLikTerm p 0 = Real.log (1 - p)`. -/
@[simp, grind =]
theorem bernoulliLogLikTerm_zero_right (p : ℝ) :
    bernoulliLogLikTerm p 0 = Real.log (1 - p) := by
  simp [bernoulliLogLikTerm_apply]

/-- At `x = 1`, `bernoulliLogLikTerm p 1 = Real.log p`. -/
@[simp, grind =]
theorem bernoulliLogLikTerm_one_right (p : ℝ) : bernoulliLogLikTerm p 1 = Real.log p := by
  simp [bernoulliLogLikTerm_apply]

/-- Negative binary Shannon entropy `p * Real.log p + (1 - p) * Real.log (1 - p)`. -/
noncomputable def bernoulliNegEntropy (p : ℝ) : ℝ :=
  p * Real.log p + (1 - p) * Real.log (1 - p)

/-- Definitional equality for `bernoulliNegEntropy`. -/
theorem bernoulliNegEntropy_def :
    bernoulliNegEntropy = fun p : ℝ ↦ p * Real.log p + (1 - p) * Real.log (1 - p) := by
  rfl

/-- Application form of `bernoulliNegEntropy`. -/
theorem bernoulliNegEntropy_apply (p : ℝ) :
    bernoulliNegEntropy p = p * Real.log p + (1 - p) * Real.log (1 - p) := by
  rfl

/-- At `p = 0`, `bernoulliNegEntropy 0 = 0`. -/
@[simp, grind =]
theorem bernoulliNegEntropy_zero : bernoulliNegEntropy 0 = 0 := by
  simp [bernoulliNegEntropy_apply]

/-- At `p = 1`, `bernoulliNegEntropy 1 = 0`. -/
@[simp, grind =]
theorem bernoulliNegEntropy_one : bernoulliNegEntropy 1 = 0 := by
  simp [bernoulliNegEntropy_apply]

/-- Symmetry `bernoulliNegEntropy (1 - p) = bernoulliNegEntropy p`. -/
theorem bernoulliNegEntropy_symm (p : ℝ) :
    bernoulliNegEntropy (1 - p) = bernoulliNegEntropy p := by
  simp only [bernoulliNegEntropy_apply, sub_sub_cancel]
  ring

/-- Evaluation of `bernoulliNegEntropy` at `1 / 2`. -/
theorem bernoulliNegEntropy_one_half : bernoulliNegEntropy (1 / 2) = -Real.log 2 := by
  rw [bernoulliNegEntropy_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    Real.log_div one_ne_zero two_ne_zero, Real.log_one]
  ring

private lemma mul_log_nonpos_of_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.log t ≤ 0 := by
  rcases eq_or_lt_of_le ht0 with rfl | _
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos ht0 (Real.log_nonpos ht0 ht1)

/-- Nonpositivity of `bernoulliNegEntropy p` for `p ∈ [0, 1]`. -/
theorem bernoulliNegEntropy_le_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliNegEntropy p ≤ 0 := by
  rw [bernoulliNegEntropy_apply]
  exact add_nonpos (mul_log_nonpos_of_unit hp0 hp1)
    (mul_log_nonpos_of_unit (sub_nonneg.mpr hp1) (by linarith))

/-- Nonpositivity of `bernoulliNegEntropy (p : ℝ)` for any `p : unitInterval`. -/
@[simp]
theorem bernoulliNegEntropy_nonpos (p : unitInterval) :
    bernoulliNegEntropy (p : ℝ) ≤ 0 :=
  bernoulliNegEntropy_le_zero p.2.1 p.2.2

/-- Continuity of `x ↦ bernoulliLogLikTerm p x` for any fixed parameter `p : ℝ`. -/
theorem continuous_bernoulliLogLikTerm (p : ℝ) :
    Continuous (fun x ↦ bernoulliLogLikTerm p x) := by
  simp only [bernoulliLogLikTerm_def]
  fun_prop

/-- Integrability of `ω ↦ bernoulliLogLikTerm (p : ℝ) (X ω)` under
`HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) μ`. -/
theorem integrable_bernoulliLogLikTerm_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : unitInterval} {X : Ω → ℝ}
    (h_law : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) μ) :
    Integrable (fun ω ↦ bernoulliLogLikTerm (p : ℝ) (X ω)) μ :=
  h_law.integrable_comp
    (integrable_bernoulliMeasure (1 : ℝ) 0 p (fun x ↦ bernoulliLogLikTerm (p : ℝ) x))

/-- Expectation of `ω ↦ bernoulliLogLikTerm (p : ℝ) (X ω)` under
`HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) μ` equals `bernoulliNegEntropy (p : ℝ)`. -/
theorem integral_bernoulliLogLikTerm_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : unitInterval} {X : Ω → ℝ}
    (h_law : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) μ) :
    ∫ ω, bernoulliLogLikTerm (p : ℝ) (X ω) ∂μ = bernoulliNegEntropy (p : ℝ) := by
  have hint : ∫ ω, bernoulliLogLikTerm (p : ℝ) (X ω) ∂μ =
      ∫ x, bernoulliLogLikTerm (p : ℝ) x ∂bernoulliMeasure (1 : ℝ) 0 p :=
    h_law.integral_comp (continuous_bernoulliLogLikTerm (p : ℝ)).aestronglyMeasurable
  rw [hint, integral_bernoulliMeasure]
  simp [bernoulliNegEntropy_apply]

end Definitions

/-! ### 2. Sharp sub-quadratic CGF bound on `[-1 / 2, 1 / 2]` -/

section CumulantBound

private lemma two_add_sq_le_exp_add_exp_neg (y : ℝ) :
    2 + y ^ 2 ≤ Real.exp y + Real.exp (-y) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp u + Real.exp (-u) - 2 - u ^ 2
  let g' : ℝ → ℝ := fun u ↦ Real.exp u - Real.exp (-u) - 2 * u
  have hg : ∀ u : ℝ, HasDerivAt g (g' u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp x) (Real.exp u) u := Real.hasDerivAt_exp u
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
      simpa [pow_one] using hasDerivAt_pow 2 u
    convert (((h1.add h2).sub_const 2).sub h3) using 1
  have hg' : ∀ u : ℝ, HasDerivAt g' (Real.exp u + Real.exp (-u) - 2) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp x) (Real.exp u) u := Real.hasDerivAt_exp u
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    have h3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    convert ((h1.sub h2).sub h3) using 1
    ring
  have hg'_mono : Monotone g' := by
    refine monotone_of_deriv_nonneg (fun u ↦ (hg' u).differentiableAt) fun u ↦ ?_
    rw [(hg' u).deriv]
    have hsq : Real.exp u + Real.exp (-u) - 2 =
        (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := by
      rw [sub_sq, sq, sq, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      have h1 : u / 2 + u / 2 = u := by ring
      have h2 : u / 2 + -(u / 2) = 0 := by ring
      have h3 : -(u / 2) + -(u / 2) = -u := by ring
      rw [h1, h2, h3, Real.exp_zero]
      ring
    rw [hsq]
    exact sq_nonneg _
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u _ ↦ (hg u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hg u).hasDerivWithinAt) ?_
    intro u hu
    have hu0 : 0 ≤ u := interior_subset hu
    have h0 : g' 0 ≤ g' u := hg'_mono hu0
    have hg'0 : g' 0 = 0 := by dsimp [g']; norm_num
    linarith
  have hnonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ g u := by
    intro u hu
    have h0 : g 0 ≤ g u := hg_mono (Set.mem_Ici.mpr le_rfl) hu hu
    have hg0 : g 0 = 0 := by dsimp [g]; norm_num
    linarith
  rcases le_total 0 y with hy | hy
  · have := hnonneg y hy
    dsimp [g] at this
    linarith
  · have := hnonneg (-y) (neg_nonneg.mpr hy)
    dsimp [g] at this
    rw [neg_neg, neg_sq] at this
    linarith

private lemma two_mul_sq_le_exp_half_add_sq (w : ℝ) :
    2 * w ^ 2 ≤ (Real.exp (w / 2) + Real.exp (-w / 2)) ^ 2 := by
  have h1 : 2 + (w / 2) ^ 2 ≤ Real.exp (w / 2) + Real.exp (-(w / 2)) :=
    two_add_sq_le_exp_add_exp_neg (w / 2)
  have h2 : 0 ≤ 2 + (w / 2) ^ 2 := by positivity
  have h3 : (2 + (w / 2) ^ 2) ^ 2 ≤ (Real.exp (w / 2) + Real.exp (-(w / 2))) ^ 2 :=
    pow_le_pow_left₀ h2 h1 2
  have h4 : 2 * w ^ 2 ≤ (2 + (w / 2) ^ 2) ^ 2 := by
    have hexp : (2 + (w / 2) ^ 2) ^ 2 - 2 * w ^ 2 = (2 - w ^ 2 / 4) ^ 2 := by ring
    nlinarith [sq_nonneg (2 - w ^ 2 / 4)]
  simpa [neg_div] using h4.trans h3

/-- Exponential integrability of the centered Bernoulli log-likelihood under
`bernoulliMeasure (1 : ℝ) 0 p` for every `t : ℝ`. -/
theorem integrable_exp_mul_bernoulliLogLikTerm_sub (p : unitInterval) (t : ℝ) :
    Integrable
      (fun x : ℝ ↦ Real.exp (t * (bernoulliLogLikTerm (p : ℝ) x - bernoulliNegEntropy (p : ℝ))))
      (bernoulliMeasure (1 : ℝ) 0 p) :=
  integrable_bernoulliMeasure (1 : ℝ) 0 p _

/-- Exponential integrability of the centered Bernoulli log-likelihood under any variable
`X` with law `bernoulliMeasure (1 : ℝ) 0 p`. -/
theorem integrable_exp_mul_bernoulliLogLikTerm_sub_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : unitInterval} {X : Ω → ℝ}
    (h_law : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) μ) (t : ℝ) :
    Integrable
      (fun ω ↦ Real.exp (t * (bernoulliLogLikTerm (p : ℝ) (X ω) - bernoulliNegEntropy (p : ℝ))))
      μ :=
  h_law.integrable_comp (integrable_exp_mul_bernoulliLogLikTerm_sub p t)

/-- Exact MGF formula for the centered Bernoulli log-likelihood when `0 < (p : ℝ) < 1`. -/
theorem mgf_bernoulliLogLikTerm_sub_eq {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (t : ℝ) :
    mgf (fun x : ℝ ↦ bernoulliLogLikTerm (p : ℝ) x - bernoulliNegEntropy (p : ℝ))
        (bernoulliMeasure (1 : ℝ) 0 p) t =
      (Real.exp ((1 + t) * Real.log (p : ℝ)) +
        Real.exp ((1 + t) * Real.log (1 - (p : ℝ)))) *
          Real.exp (-t * bernoulliNegEntropy (p : ℝ)) := by
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  rw [mgf, integral_bernoulliMeasure]
  simp only [smul_eq_mul, bernoulliLogLikTerm_one_right, bernoulliLogLikTerm_zero_right]
  calc (p : ℝ) * Real.exp (t * (Real.log (p : ℝ) - bernoulliNegEntropy (p : ℝ))) +
        (1 - (p : ℝ)) * Real.exp (t * (Real.log (1 - (p : ℝ)) - bernoulliNegEntropy (p : ℝ)))
      = Real.exp (Real.log (p : ℝ)) *
          Real.exp (t * Real.log (p : ℝ) + -t * bernoulliNegEntropy (p : ℝ)) +
        Real.exp (Real.log (1 - (p : ℝ))) *
          Real.exp (t * Real.log (1 - (p : ℝ)) + -t * bernoulliNegEntropy (p : ℝ)) := by
          rw [Real.exp_log hp0, Real.exp_log h1p]
          ring_nf
    _ = Real.exp ((1 + t) * Real.log (p : ℝ) + -t * bernoulliNegEntropy (p : ℝ)) +
        Real.exp ((1 + t) * Real.log (1 - (p : ℝ)) + -t * bernoulliNegEntropy (p : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2 <;> ring
    _ = (Real.exp ((1 + t) * Real.log (p : ℝ)) +
          Real.exp ((1 + t) * Real.log (1 - (p : ℝ)))) *
            Real.exp (-t * bernoulliNegEntropy (p : ℝ)) := by
          rw [Real.exp_add, Real.exp_add]
          ring

/-- Exact CGF formula for the centered Bernoulli log-likelihood when `0 < (p : ℝ) < 1`. -/
theorem cgf_bernoulliLogLikTerm_sub_eq {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (t : ℝ) :
    cgf (fun x : ℝ ↦ bernoulliLogLikTerm (p : ℝ) x - bernoulliNegEntropy (p : ℝ))
        (bernoulliMeasure (1 : ℝ) 0 p) t =
      Real.log (Real.exp ((1 + t) * Real.log (p : ℝ)) +
        Real.exp ((1 + t) * Real.log (1 - (p : ℝ)))) -
          t * bernoulliNegEntropy (p : ℝ) := by
  rw [cgf, mgf_bernoulliLogLikTerm_sub_eq hp0 hp1 t,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma bernoulliLogMGF_sub_le_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    Real.log (Real.exp ((1 + t) * Real.log a) + Real.exp ((1 + t) * Real.log b)) -
      t * (a * Real.log a + b * Real.log b) ≤ t ^ 2 := by
  let l1 : ℝ := Real.log a
  let l2 : ℝ := Real.log b
  let H : ℝ := a * l1 + b * l2
  let u : ℝ → ℝ := fun s ↦ Real.exp ((1 + s) * l1)
  let v : ℝ → ℝ := fun s ↦ Real.exp ((1 + s) * l2)
  let S : ℝ → ℝ := fun s ↦ u s + v s
  let ψ : ℝ → ℝ := fun s ↦ Real.log (S s) - s * H
  let ψ' : ℝ → ℝ := fun s ↦ (l1 * u s + l2 * v s) / S s - H
  let h : ℝ → ℝ := fun s ↦ ψ s - s ^ 2
  let h' : ℝ → ℝ := fun s ↦ ψ' s - 2 * s
  have hu_pos : ∀ s : ℝ, 0 < u s := fun s ↦ Real.exp_pos _
  have hv_pos : ∀ s : ℝ, 0 < v s := fun s ↦ Real.exp_pos _
  have hS_pos : ∀ s : ℝ, 0 < S s := fun s ↦ add_pos (hu_pos s) (hv_pos s)
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (l1 * u s) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ ↦ (1 + x) * l1) l1 s := by
      simpa using ((hasDerivAt_id s).const_add 1).mul_const l1
    simpa [u, mul_comm] using hlin.exp
  have hv_deriv : ∀ s : ℝ, HasDerivAt v (l2 * v s) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ ↦ (1 + x) * l2) l2 s := by
      simpa using ((hasDerivAt_id s).const_add 1).mul_const l2
    simpa [v, mul_comm] using hlin.exp
  have hS_deriv : ∀ s : ℝ, HasDerivAt S (l1 * u s + l2 * v s) s := fun s ↦
    (hu_deriv s).add (hv_deriv s)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := by
    intro s
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (S x)) ((l1 * u s + l2 * v s) / S s) s :=
      (hS_deriv s).log (hS_pos s).ne'
    have hmul : HasDerivAt (fun x : ℝ ↦ x * H) H s := by
      simpa using (hasDerivAt_id s).mul_const H
    exact hlog.sub hmul
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (h' s) s := by
    intro s
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      simpa [pow_one] using hasDerivAt_pow 2 s
    exact (hψ_deriv s).sub hsq
  have hh'_deriv : ∀ s : ℝ,
      HasDerivAt h' ((u s * v s * (l1 - l2) ^ 2) / S s ^ 2 - 2) s := by
    intro s
    have hnum : HasDerivAt (fun x : ℝ ↦ l1 * u x + l2 * v x)
        (l1 * (l1 * u s) + l2 * (l2 * v s)) s :=
      ((hu_deriv s).const_mul l1).add ((hv_deriv s).const_mul l2)
    have hdiv : HasDerivAt (fun x : ℝ ↦ (l1 * u x + l2 * v x) / S x)
        (((l1 * (l1 * u s) + l2 * (l2 * v s)) * S s -
          (l1 * u s + l2 * v s) * (l1 * u s + l2 * v s)) / S s ^ 2) s :=
      hnum.div (hS_deriv s) (hS_pos s).ne'
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
      simpa using (hasDerivAt_id s).const_mul 2
    convert ((hdiv.sub_const H).sub hlin) using 1
    dsimp [S]
    ring
  have hsecond_nonpos : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      (u s * v s * (l1 - l2) ^ 2) / S s ^ 2 - 2 ≤ 0 := by
    intro s hs
    let w : ℝ := (1 + s) * (l1 - l2)
    have hS_sq_id : S s ^ 2 = u s * v s * (Real.exp (w / 2) + Real.exp (-w / 2)) ^ 2 := by
      have hexp_add : u s * v s * Real.exp w = u s ^ 2 := by
        dsimp [u, v, w]
        rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
        congr 1
        ring
      have hexp_sub : u s * v s * Real.exp (-w) = v s ^ 2 := by
        dsimp [u, v, w]
        rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
        congr 1
        ring
      have hsq : (Real.exp (w / 2) + Real.exp (-w / 2)) ^ 2 =
          Real.exp w + 2 + Real.exp (-w) := by
        rw [add_sq, sq, sq, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        have ha1 : w / 2 + w / 2 = w := by ring
        have ha2 : w / 2 + -w / 2 = 0 := by ring
        have ha3 : -w / 2 + -w / 2 = -w := by ring
        rw [ha1, ha2, ha3, Real.exp_zero]
        ring
      calc S s ^ 2 = u s ^ 2 + 2 * (u s * v s) + v s ^ 2 := by dsimp [S]; ring
        _ = u s * v s * (Real.exp w + 2 + Real.exp (-w)) := by
            rw [← hexp_add, ← hexp_sub]; ring
        _ = u s * v s * (Real.exp (w / 2) + Real.exp (-w / 2)) ^ 2 := by rw [← hsq]
    have hw_bound : 2 * w ^ 2 ≤ (Real.exp (w / 2) + Real.exp (-w / 2)) ^ 2 :=
      two_mul_sq_le_exp_half_add_sq w
    have huv_pos : 0 < u s * v s := mul_pos (hu_pos s) (hv_pos s)
    have hs_one_add : 1 ≤ 4 * (1 + s) ^ 2 := by
      have hs1 : (1 / 2 : ℝ) ≤ 1 + s := by linarith [hs.1]
      nlinarith
    have hnum_le : u s * v s * (l1 - l2) ^ 2 ≤ 2 * S s ^ 2 := by
      calc u s * v s * (l1 - l2) ^ 2
          ≤ (4 * (1 + s) ^ 2) * (u s * v s * (l1 - l2) ^ 2) :=
            le_mul_of_one_le_left (by positivity) hs_one_add
        _ = 2 * (u s * v s * (2 * w ^ 2)) := by dsimp [w]; ring
        _ ≤ 2 * (u s * v s * (Real.exp (w / 2) + Real.exp (-w / 2)) ^ 2) := by
            gcongr
        _ = 2 * S s ^ 2 := by rw [← hS_sq_id]
    have hdiv_le : (u s * v s * (l1 - l2) ^ 2) / S s ^ 2 ≤ 2 :=
      (div_le_iff₀ (sq_pos_of_pos (hS_pos s))).mpr hnum_le
    linarith
  have hh'_anti : AntitoneOn h' (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-1 / 2 : ℝ) (1 / 2))
      (fun s _ ↦ (hh'_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hh'_deriv s).hasDerivWithinAt) ?_
    intro s hs
    exact hsecond_nonpos s (interior_subset hs)
  have hu0 : u 0 = a := by simp [u, l1, Real.exp_log ha]
  have hv0 : v 0 = b := by simp [v, l2, Real.exp_log hb]
  have hS0 : S 0 = 1 := by simp [S, hu0, hv0, hab]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hh0 : h 0 = 0 := by simp [h, ψ, hS0]
  have hh'0 : h' 0 = 0 := by
    dsimp [h', ψ', H]
    rw [hu0, hv0, hS0]
    ring
  have hh_anti_right : AntitoneOn h (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) (1 / 2))
      (fun s _ ↦ (hh_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hh_deriv s).hasDerivWithinAt) ?_
    intro s hs
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hs
    have hs_big : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hs_mem.1], hs_mem.2⟩
    have hle := hh'_anti h0_mem hs_big hs_mem.1
    linarith
  have hh_mono_left : MonotoneOn h (Set.Icc (-1 / 2 : ℝ) 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-1 / 2 : ℝ) 0)
      (fun s _ ↦ (hh_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hh_deriv s).hasDerivWithinAt) ?_
    intro s hs
    have hs_mem : s ∈ Set.Icc (-1 / 2 : ℝ) 0 := interior_subset hs
    have hs_big : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hs_mem.1, by linarith [hs_mem.2]⟩
    have hle := hh'_anti hs_big h0_mem hs_mem.2
    linarith
  have hh_nonpos : h t ≤ 0 := by
    rcases le_total 0 t with ht0 | ht0
    · have ht_right : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht0, ht.2⟩
      have := hh_anti_right ⟨le_rfl, by norm_num⟩ ht_right ht0
      linarith
    · have ht_left : t ∈ Set.Icc (-1 / 2 : ℝ) 0 := ⟨ht.1, ht0⟩
      have := hh_mono_left ht_left ⟨by norm_num, le_rfl⟩ ht0
      linarith
  dsimp [h, ψ, S, u, v, l1, l2, H] at hh_nonpos
  linarith

/-- **Sharp sub-quadratic CGF bound (Zhao 2020)**: for any `p : unitInterval` and any
`t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)`, the centered log-likelihood under
`bernoulliMeasure (1 : ℝ) 0 p` satisfies `cgf ... t ≤ t ^ 2`. -/
theorem cgf_bernoulliLogLikTerm_sub_le (p : unitInterval) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    cgf (fun x : ℝ ↦ bernoulliLogLikTerm (p : ℝ) x - bernoulliNegEntropy (p : ℝ))
        (bernoulliMeasure (1 : ℝ) 0 p) t ≤ t ^ 2 := by
  rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
  · have hp_zero : p = 0 := Subtype.ext hp0.symm
    subst hp_zero
    simp only [Set.Icc.coe_zero, bernoulliLogLikTerm_zero_left, bernoulliNegEntropy_zero,
      sub_self, bernoulliMeasure_zero, cgf, mgf, integral_dirac, mul_zero, Real.exp_zero,
      Real.log_one]
    exact sq_nonneg t
  · rcases eq_or_lt_of_le p.2.2 with hp1 | hp1
    · have hp_one : p = 1 := Subtype.ext hp1
      subst hp_one
      simp only [Set.Icc.coe_one, bernoulliLogLikTerm_one_left, bernoulliNegEntropy_one,
        sub_self, bernoulliMeasure_one, cgf, mgf, integral_dirac, mul_zero, Real.exp_zero,
        Real.log_one]
      exact sq_nonneg t
    · rw [cgf_bernoulliLogLikTerm_sub_eq hp0 hp1 t]
      simpa [bernoulliNegEntropy_apply] using
        bernoulliLogMGF_sub_le_sq hp0 (sub_pos.mpr hp1) (by ring) ht

/-- **Sharp sub-quadratic MGF bound**: for any `p : unitInterval` and any
`t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)`, the centered log-likelihood under
`bernoulliMeasure (1 : ℝ) 0 p` satisfies `mgf ... t ≤ Real.exp (t ^ 2)`. -/
theorem mgf_bernoulliLogLikTerm_sub_le (p : unitInterval) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    mgf (fun x : ℝ ↦ bernoulliLogLikTerm (p : ℝ) x - bernoulliNegEntropy (p : ℝ))
        (bernoulliMeasure (1 : ℝ) 0 p) t ≤ Real.exp (t ^ 2) := by
  rw [← exp_cgf (integrable_exp_mul_bernoulliLogLikTerm_sub p t)]
  exact Real.exp_le_exp.mpr (cgf_bernoulliLogLikTerm_sub_le p ht)

/-- Sharp sub-quadratic MGF bound transferred along
`HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) μ`. -/
theorem mgf_bernoulliLogLikTerm_sub_le_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : unitInterval} {X : Ω → ℝ}
    (h_law : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) μ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    mgf (fun ω ↦ bernoulliLogLikTerm (p : ℝ) (X ω) - bernoulliNegEntropy (p : ℝ)) μ t ≤
      Real.exp (t ^ 2) := by
  have hmap := h_law.map_eq
  have hm : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.exp (t * (bernoulliLogLikTerm (p : ℝ) x - bernoulliNegEntropy (p : ℝ))))
      (μ.map X) := by
    rw [hmap]
    exact (integrable_exp_mul_bernoulliLogLikTerm_sub p t).aestronglyMeasurable
  have heq :
      mgf (fun x : ℝ ↦ bernoulliLogLikTerm (p : ℝ) x - bernoulliNegEntropy (p : ℝ))
          (bernoulliMeasure (1 : ℝ) 0 p) t =
        mgf (fun ω ↦ bernoulliLogLikTerm (p : ℝ) (X ω) - bernoulliNegEntropy (p : ℝ)) μ t := by
    rw [← hmap, mgf_map h_law.aemeasurable hm]
    rfl
  rw [← heq]
  exact mgf_bernoulliLogLikTerm_sub_le p ht

/-- Sharp sub-quadratic CGF bound transferred along
`HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) μ`. -/
theorem cgf_bernoulliLogLikTerm_sub_le_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : unitInterval} {X : Ω → ℝ}
    (h_law : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) μ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    cgf (fun ω ↦ bernoulliLogLikTerm (p : ℝ) (X ω) - bernoulliNegEntropy (p : ℝ)) μ t ≤
      t ^ 2 := by
  have hprob : IsProbabilityMeasure μ := h_law.isProbabilityMeasure
  rw [← Real.exp_le_exp, exp_cgf (integrable_exp_mul_bernoulliLogLikTerm_sub_of_hasLaw h_law t)]
  exact mgf_bernoulliLogLikTerm_sub_le_of_hasLaw h_law ht

end CumulantBound

/-! ### 3. General Chernoff concentration for independent Bernoulli log-likelihood sums -/

section GeneralConcentration

private lemma bernoulliLogLik_chernoff_opt {n : ℕ} {η : ℝ} (hη : 0 ≤ η) :
    ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), -t * η + (n : ℝ) * t ^ 2 ≤
      -η ^ 2 / (4 * (n : ℝ) + 2 * η) := by
  by_cases hle : η ≤ (n : ℝ)
  · rcases eq_or_ne n 0 with rfl | hn0
    · have hη0 : η = 0 := le_antisymm (by simpa using hle) hη
      subst hη0
      exact ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      refine ⟨η / (2 * (n : ℝ)), ?_, ?_⟩
      · constructor
        · positivity
        · rw [div_le_iff₀ (by positivity)]
          linarith
      · have hsimp : -(η / (2 * (n : ℝ))) * η + (n : ℝ) * (η / (2 * (n : ℝ))) ^ 2 =
            -η ^ 2 / (4 * (n : ℝ)) := by
          field_simp
          ring
        rw [hsimp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg η) (by positivity) (by linarith)
  · have hlt : (n : ℝ) < η := lt_of_not_ge hle
    have hη_pos : 0 < η := lt_of_le_of_lt (Nat.cast_nonneg n) hlt
    have hden_pos : 0 < 4 * (n : ℝ) + 2 * η := by positivity
    refine ⟨1 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [le_div_iff₀ hden_pos]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

private lemma iIndepFun_centeredBernoulliLogLik {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ι → unitInterval} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) :
    iIndepFun
      (fun i ω ↦ bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i)) μ :=
  h_indep.comp (fun i x ↦ bernoulliLogLikTerm (p i) x - bernoulliNegEntropy (p i))
    fun i ↦ ((continuous_bernoulliLogLikTerm (p i)).sub continuous_const).measurable

private lemma aemeasurable_centeredBernoulliLogLik {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Finset ι} {p : ι → unitInterval} {X : ι → Ω → ℝ}
    (h_law : ∀ i ∈ s, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 (p i)) μ) :
    ∀ i ∈ s, AEMeasurable
      (fun ω ↦ bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i)) μ := by
  intro i hi
  have hm : Measurable (fun x : ℝ ↦ bernoulliLogLikTerm (p i) x - bernoulliNegEntropy (p i)) :=
    ((continuous_bernoulliLogLikTerm (p i)).sub continuous_const).measurable
  exact hm.comp_aemeasurable (h_law i hi).aemeasurable

private lemma integrable_exp_mul_sum_centeredBernoulliLogLik {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} {p : ι → unitInterval}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_law : ∀ i ∈ s, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 (p i)) μ) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s,
      (bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i)))) μ :=
  (iIndepFun_centeredBernoulliLogLik h_indep).integrable_exp_mul_sum_of_aemeasurable
    (aemeasurable_centeredBernoulliLogLik h_law)
    fun i hi ↦ integrable_exp_mul_bernoulliLogLikTerm_sub_of_hasLaw (h_law i hi) t

/-- Sum-MGF bound for independent centered Bernoulli log-likelihood variables on
`t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)`. -/
theorem iIndepFun.mgf_sum_bernoulliLogLik_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Finset ι} {p : ι → unitInterval}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_law : ∀ i ∈ s, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 (p i)) μ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    mgf (fun ω ↦ ∑ i ∈ s,
        (bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i))) μ t ≤
      Real.exp ((s.card : ℝ) * t ^ 2) := by
  rw [(iIndepFun_centeredBernoulliLogLik h_indep).mgf_sum_of_aemeasurable
    (aemeasurable_centeredBernoulliLogLik h_law)]
  calc ∏ i ∈ s, mgf
        (fun ω ↦ bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i)) μ t
      ≤ ∏ _i ∈ s, Real.exp (t ^ 2) := Finset.prod_le_prod₀
          (fun _ _ ↦ mgf_nonneg)
          (fun i hi ↦ mgf_bernoulliLogLikTerm_sub_le_of_hasLaw (h_law i hi) ht)
    _ = (Real.exp (t ^ 2)) ^ s.card := Finset.prod_const _
    _ = Real.exp ((s.card : ℝ) * t ^ 2) := by rw [← Real.exp_nat_mul]

/-- **General upper-tail Chernoff concentration** for sums of independent centered Bernoulli
log-likelihood terms. -/
theorem iIndepFun.measureReal_sum_bernoulliLogLik_ge_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} {p : ι → unitInterval}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_law : ∀ i ∈ s, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 (p i)) μ)
    {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | η ≤ ∑ i ∈ s,
        (bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i))} ≤
      Real.exp (-η ^ 2 / (4 * (s.card : ℝ) + 2 * η)) := by
  rcases bernoulliLogLik_chernoff_opt (n := s.card) hη with ⟨t, ht, hopt⟩
  have ht_big : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [ht.1], ht.2⟩
  have h_int := integrable_exp_mul_sum_centeredBernoulliLogLik h_indep h_law t
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := μ)
    (X := fun ω ↦ ∑ i ∈ s, (bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i)))
    η ht.1 h_int
  have hmgf := h_indep.mgf_sum_bernoulliLogLik_le h_law ht_big
  calc μ.real {ω | η ≤ ∑ i ∈ s,
          (bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i))}
      ≤ Real.exp (-t * η) * mgf (fun ω ↦ ∑ i ∈ s,
          (bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i))) μ t := hmarkov
    _ ≤ Real.exp (-t * η) * Real.exp ((s.card : ℝ) * t ^ 2) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-t * η + (s.card : ℝ) * t ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-η ^ 2 / (4 * (s.card : ℝ) + 2 * η)) := Real.exp_le_exp.mpr hopt

/-- **General lower-tail Chernoff concentration** for sums of independent centered Bernoulli
log-likelihood terms. -/
theorem iIndepFun.measureReal_sum_bernoulliLogLik_le_neg_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} {p : ι → unitInterval}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_law : ∀ i ∈ s, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 (p i)) μ)
    {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | ∑ i ∈ s,
        (bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i)) ≤ -η} ≤
      Real.exp (-η ^ 2 / (4 * (s.card : ℝ) + 2 * η)) := by
  rcases bernoulliLogLik_chernoff_opt (n := s.card) hη with ⟨t, ht, hopt⟩
  have hnt_big : -t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h_int := integrable_exp_mul_sum_centeredBernoulliLogLik h_indep h_law (-t)
  have hmarkov := measure_le_le_exp_mul_mgf (μ := μ)
    (X := fun ω ↦ ∑ i ∈ s, (bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i)))
    (-η) (neg_nonpos.mpr ht.1) h_int
  have hmgf := h_indep.mgf_sum_bernoulliLogLik_le h_law hnt_big
  rw [neg_sq] at hmgf
  calc μ.real {ω | ∑ i ∈ s,
          (bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i)) ≤ -η}
      ≤ Real.exp (-(-t) * (-η)) * mgf (fun ω ↦ ∑ i ∈ s,
          (bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i))) μ (-t) := hmarkov
    _ ≤ Real.exp (-t * η) * Real.exp ((s.card : ℝ) * t ^ 2) := by
        rw [show -(-t) * (-η) = -t * η by ring]
        exact mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-t * η + (s.card : ℝ) * t ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-η ^ 2 / (4 * (s.card : ℝ) + 2 * η)) := Real.exp_le_exp.mpr hopt

/-- **General two-sided Chernoff concentration** for sums of independent centered Bernoulli
log-likelihood terms. -/
theorem iIndepFun.measureReal_abs_sum_bernoulliLogLik_ge_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} {p : ι → unitInterval}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_law : ∀ i ∈ s, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 (p i)) μ)
    {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | η ≤ |∑ i ∈ s,
        (bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i))|} ≤
      2 * Real.exp (-η ^ 2 / (4 * (s.card : ℝ) + 2 * η)) := by
  let S : Ω → ℝ := fun ω ↦
    ∑ i ∈ s, (bernoulliLogLikTerm (p i) (X i ω) - bernoulliNegEntropy (p i))
  have h1 : μ.real {ω | η ≤ |S ω|} ≤ μ.real {ω | η ≤ S ω} + μ.real {ω | η ≤ -S ω} :=
    TauCeti.measureReal_le_abs_le_add
  have hset : {ω | η ≤ -S ω} = {ω | S ω ≤ -η} := by
    ext ω
    simp [le_neg]
  rw [hset] at h1
  have hu := h_indep.measureReal_sum_bernoulliLogLik_ge_le h_law hη
  have hl := h_indep.measureReal_sum_bernoulliLogLik_le_neg_le h_law hη
  linarith

end GeneralConcentration

/-! ### 4. Symmetric graph specialization (Zhao 2020, Corollary 1) -/

section SymmetricGraph

/-- Double-counting identity for unordered non-diagonal pairs in `Sym2 V`: summing a symmetric
edge function over all ordered distinct vertex pairs `(i, j)` (`i ≠ j`) gives twice the sum over
unordered edges `{e : Sym2 V // ¬ e.IsDiag}`. -/
theorem sum_offDiag_sym2_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (f : {e : Sym2 V // ¬ e.IsDiag} → ℝ) :
    (∑ i : V, ∑ j : V,
        if h : i = j then 0 else f ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩) =
      2 * ∑ e : {e : Sym2 V // ¬ e.IsDiag}, f e := by
  let toEdge : {q : V × V // q.1 ≠ q.2} → {e : Sym2 V // ¬ e.IsDiag} :=
    fun q ↦ ⟨s(q.1.1, q.1.2), Sym2.mk_isDiag_iff.not.mpr q.2⟩
  have hleft :
      (∑ i : V, ∑ j : V,
          if h : i = j then 0 else f ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩) =
        ∑ q : {q : V × V // q.1 ≠ q.2}, f (toEdge q) := by
    rw [← Fintype.sum_prod_type']
    have hfilt :
        (∑ q : V × V,
          if h : q.1 = q.2 then 0 else f ⟨s(q.1, q.2), Sym2.mk_isDiag_iff.not.mpr h⟩) =
        ∑ q ∈ (Finset.univ : Finset (V × V)).filter (fun q ↦ q.1 ≠ q.2),
          if h : q.1 = q.2 then 0 else f ⟨s(q.1, q.2), Sym2.mk_isDiag_iff.not.mpr h⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp_all
    rw [hfilt]
    have hmap :
        (Finset.univ : Finset {q : V × V // q.1 ≠ q.2}).map
            ⟨Subtype.val, Subtype.val_injective⟩ =
          (Finset.univ : Finset (V × V)).filter (fun q ↦ q.1 ≠ q.2) := by
      ext q
      simp
    rw [← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [toEdge, q.2]
  rw [hleft, ← Fintype.sum_fiberwise' toEdge f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases e with ⟨⟨a, b⟩, hab⟩
  have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp hab
  let equivBool : {q : {q : V × V // q.1 ≠ q.2} // toEdge q = ⟨s(a, b), hab⟩} ≃ Bool :=
    { toFun := fun q ↦ decide (q.1.1 = (a, b))
      invFun := fun t ↦ if t then ⟨⟨(a, b), hne⟩, Subtype.ext (by simp [toEdge])⟩
        else ⟨⟨(b, a), hne.symm⟩, Subtype.ext (by simp [toEdge, Sym2.eq_swap])⟩
      left_inv := by
        rintro ⟨⟨⟨u, v⟩, huv⟩, hq⟩
        have heq : s(u, v) = s(a, b) := congrArg Subtype.val hq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp [hne.symm]
      right_inv := by
        rintro (_ | _)
        · simp [hne.symm]
        · simp }
  rw [Fintype.card_congr equivBool, Fintype.card_bool, Nat.cast_ofNat]

private lemma two_mul_card_sym2_not_diag (V : Type*) [Fintype V] [DecidableEq V] :
    4 * (Fintype.card {e : Sym2 V // ¬ e.IsDiag} : ℝ) =
      2 * ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
  rw [Sym2.card_subtype_not_diag, Nat.choose_two_right]
  have hdvd : 2 ∣ Fintype.card V * (Fintype.card V - 1) := by
    rcases Nat.even_or_odd (Fintype.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (Fintype.card V - 1), ?_⟩
      rw [hk]
      ring
    · refine ⟨Fintype.card V * k, ?_⟩
      have hsub : Fintype.card V - 1 = 2 * k := by omega
      rw [hsub]
      ring
  have hnat : 2 * (Fintype.card V * (Fintype.card V - 1) / 2) =
      Fintype.card V * (Fintype.card V - 1) :=
    Nat.mul_div_cancel' hdvd
  have hreal : 2 * ((Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) : ℝ) =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Unordered-edge two-sided Chernoff bound (doubled) with the sharp factor `2`. -/
theorem iIndepFun.measureReal_abs_two_mul_sum_sym2_bernoulliLogLik_ge_le
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : {e : Sym2 V // ¬ e.IsDiag} → unitInterval}
    {X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ}
    (h_indep : iIndepFun X μ)
    (h_law : ∀ e, HasLaw (X e) (bernoulliMeasure (1 : ℝ) 0 (p e)) μ)
    {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | η ≤ |2 * ∑ e : {e : Sym2 V // ¬ e.IsDiag},
        (bernoulliLogLikTerm (p e) (X e ω) - bernoulliNegEntropy (p e))|} ≤
      2 * Real.exp
        (-η ^ 2 / (4 * (2 * ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) + η))) := by
  let S : Ω → ℝ := fun ω ↦ ∑ e : {e : Sym2 V // ¬ e.IsDiag},
    (bernoulliLogLikTerm (p e) (X e ω) - bernoulliNegEntropy (p e))
  have hset : {ω | η ≤ |2 * S ω|} = {ω | η / 2 ≤ |S ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> intro h <;> linarith
  rw [hset]
  have hbase := h_indep.measureReal_abs_sum_bernoulliLogLik_ge_le (s := Finset.univ)
    (fun e _ ↦ h_law e) (by positivity : 0 ≤ η / 2)
  have hcard : (Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}).card =
      Fintype.card {e : Sym2 V // ¬ e.IsDiag} := Finset.card_univ
  have hexp :
      -(η / 2) ^ 2 /
          (4 * ((Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}).card : ℝ) + 2 * (η / 2)) =
        -η ^ 2 / (4 * (2 * ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) + η)) := by
    rw [hcard, two_mul_card_sym2_not_diag]
    by_cases hden : (2 * ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) + η) = 0
    · have hη0 : η = 0 := by
        have hnn : (0 : ℝ) ≤ (Fintype.card V * (Fintype.card V - 1) : ℕ) := Nat.cast_nonneg _
        linarith
      simp [hη0]
    · field_simp
      ring
  rw [hexp] at hbase
  exact hbase

/-- **Symmetric graph Bernoulli log-likelihood concentration (tight factor `2`)**:
for independent Bernoulli edge variables indexed by unordered distinct pairs
`{e : Sym2 V // ¬ e.IsDiag}` on a finite vertex set `V`, the ordered off-diagonal log-likelihood
sum obeys a two-sided tail bound with prefactor `2`. -/
theorem rdpgBernoulliLogLik_tail_two
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : {e : Sym2 V // ¬ e.IsDiag} → unitInterval}
    {X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ}
    (h_indep : iIndepFun X μ)
    (h_law : ∀ e, HasLaw (X e) (bernoulliMeasure (1 : ℝ) 0 (p e)) μ)
    {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | η ≤ |∑ i : V, ∑ j : V,
      if h : i = j then 0
      else bernoulliLogLikTerm (p ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩)
          (X ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ ω) -
        bernoulliNegEntropy (p ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩)|} ≤
      2 * Real.exp
        (-η ^ 2 / (4 * (2 * ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) + η))) := by
  have hsum : ∀ ω : Ω, (∑ i : V, ∑ j : V,
      if h : i = j then 0
      else bernoulliLogLikTerm (p ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩)
          (X ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ ω) -
        bernoulliNegEntropy (p ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩)) =
      2 * ∑ e : {e : Sym2 V // ¬ e.IsDiag},
        (bernoulliLogLikTerm (p e) (X e ω) - bernoulliNegEntropy (p e)) :=
    fun ω ↦ sum_offDiag_sym2_eq_two_mul fun e ↦
      bernoulliLogLikTerm (p e) (X e ω) - bernoulliNegEntropy (p e)
  simp_rw [hsum]
  exact h_indep.measureReal_abs_two_mul_sum_sym2_bernoulliLogLik_ge_le h_law hη

/-- **Symmetric graph Bernoulli log-likelihood concentration (Zhao 2020, Corollary 1)**:
for independent Bernoulli edge variables indexed by unordered distinct pairs
`{e : Sym2 V // ¬ e.IsDiag}` on a finite vertex set `V`, the ordered off-diagonal log-likelihood
sum obeys the concentration bound with prefactor `4`. -/
theorem rdpgBernoulliLogLik_tail
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : {e : Sym2 V // ¬ e.IsDiag} → unitInterval}
    {X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ}
    (h_indep : iIndepFun X μ)
    (h_law : ∀ e, HasLaw (X e) (bernoulliMeasure (1 : ℝ) 0 (p e)) μ)
    {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | η ≤ |∑ i : V, ∑ j : V,
      if h : i = j then 0
      else bernoulliLogLikTerm (p ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩)
          (X ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ ω) -
        bernoulliNegEntropy (p ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩)|} ≤
      4 * Real.exp
        (-η ^ 2 / (4 * (2 * ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) + η))) := by
  have h2 := rdpgBernoulliLogLik_tail_two h_indep h_law hη
  linarith [Real.exp_pos
    (-η ^ 2 / (4 * (2 * ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) + η)))]

end SymmetricGraph

/-! ### 5. Sharpness without centering -/

section Witnesses

/-- **Sharpness witness showing centering by `bernoulliNegEntropy` is essential**: on
`Fin 10 → ℕ` with independent fair Bernoulli trials `p i = 1 / 2`, the uncentered log-likelihood
sum equals `-10 * Real.log 2` deterministically, so at threshold `η = 10 * Real.log 2 > 0` the
uncentered tail probability is `1` while even the two-sided concentration bound
`2 * exp (-η ^ 2 / (40 + 2 * η))` is strictly less than `1`. -/
theorem exists_uncentered_bernoulliLogLik_fails_tail :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (p : Fin 10 → unitInterval) (X : Fin 10 → Ω → ℝ) (η : ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (∀ i : Fin 10, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 (p i)) μ) ∧
      0 < η ∧
      (∫ ω, ∑ i : Fin 10, bernoulliLogLikTerm (p i) (X i ω) ∂μ) = -η ∧
      μ.real {ω | η ≤ |∑ i : Fin 10, bernoulliLogLikTerm (p i) (X i ω)|} = 1 ∧
      2 * Real.exp (-η ^ 2 / (4 * (10 : ℝ) + 2 * η)) < 1 := by
  let p : Fin 10 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (Fin 10 → ℕ) := Measure.pi fun i ↦ bernoulliMeasure (1 : ℕ) 0 (p i)
  let X : Fin 10 → (Fin 10 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
  let η : ℝ := 10 * Real.log 2
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hindep : iIndepFun X μ :=
    iIndepFun_pi (X := fun (_ : Fin 10) (n : ℕ) ↦ (n : ℝ)) fun _ ↦
      measurable_from_top.aemeasurable
  have hlaw : ∀ i : Fin 10, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 (p i)) μ :=
    TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure p
  have hη_pos : 0 < η := by
    dsimp [η]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hterm : ∀ i : Fin 10, ∀ x : ℝ, bernoulliLogLikTerm (p i) x = -Real.log 2 := by
    intro i x
    have hp_val : (p i : ℝ) = 1 / 2 := rfl
    rw [hp_val, bernoulliLogLikTerm_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
      Real.log_div one_ne_zero two_ne_zero, Real.log_one]
    ring
  have hsum_val : ∀ ω : Fin 10 → ℕ,
      ∑ i : Fin 10, bernoulliLogLikTerm (p i) (X i ω) = -η := by
    intro ω
    simp [hterm, η]
  have hint : (∫ ω, ∑ i : Fin 10, bernoulliLogLikTerm (p i) (X i ω) ∂μ) = -η := by
    simp [hsum_val]
  have hprob_one : μ.real {ω | η ≤ |∑ i : Fin 10, bernoulliLogLikTerm (p i) (X i ω)|} = 1 := by
    have hset : {ω | η ≤ |∑ i : Fin 10, bernoulliLogLikTerm (p i) (X i ω)|} = Set.univ := by
      ext ω
      simp [hsum_val, abs_neg, abs_of_pos hη_pos]
    rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hlt1 : 2 * Real.exp (-η ^ 2 / (4 * (10 : ℝ) + 2 * η)) < 1 := by
    have hlog_lo : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog_hi : Real.log 2 < (0.694 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hη_lo : (6.93 : ℝ) < η := by dsimp [η]; linarith
    have hη_hi : η < (6.94 : ℝ) := by dsimp [η]; linarith
    have hden_pos : 0 < 4 * (10 : ℝ) + 2 * η := by linarith
    have hnum_lt : Real.log 2 < η ^ 2 / (4 * (10 : ℝ) + 2 * η) := by
      rw [lt_div_iff₀ hden_pos]
      nlinarith
    have hexp_lt : Real.exp (-η ^ 2 / (4 * (10 : ℝ) + 2 * η)) < 1 / 2 := by
      have heq : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      rw [heq, Real.exp_lt_exp, neg_div]
      linarith
    linarith
  exact ⟨Fin 10 → ℕ, inferInstance, μ, p, X, η, inferInstance, hprob, hindep, hlaw,
    hη_pos, hint, hprob_one, hlt1⟩

end Witnesses

end ProbabilityTheory
