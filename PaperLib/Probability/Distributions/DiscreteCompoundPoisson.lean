/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.DiscreteLaplace.Basic

import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Distributions.DiscreteLaplace.Transforms
import TauCeti.Probability.Distributions.Sums

/-!
# Finite-Order Discrete Compound Poisson, Hermite, and Discrete Laplace Distributions

This module develops finite-order discrete compound Poisson (`DCP`), Hermite, and centered
discrete Laplace distributions on top of `TauCeti.Probability.compoundPoissonMeasure` and
`PaperLib.Probability.Concentration.SubGamma`:

1. **Finite-order discrete compound Poisson laws (`DCP`)**:
   `ProbabilityTheory.finiteDCPJumpMeasure` and `ProbabilityTheory.finiteDCPMeasure` specialize
   `TauCeti.Probability.compoundPoissonMeasure` to jump laws supported on `{1, …, r}`. We record
   their normalization, moment-generating and characteristic functions, mean and variance, and the
   weighted Poisson decomposition via `Measure.ext_of_charFun`.
2. **Hermite distributions**:
   `ProbabilityTheory.hermiteMeasure` models `N₁ + 2 * N₂` for independent Poisson counts
   `N₁ ~ Po(lam * a₁)` and `N₂ ~ Po(lam * a₂)`, agrees with `finiteDCPMeasure lam ![a₁, a₂]` when
   `a₁ + a₂ = 1`, and has explicit mean, variance, MGF, and characteristic function.
3. **Discrete Laplace distributions on `ℤ`**:
   `ProbabilityTheory.discreteLaplaceMeasure` models the difference of two i.i.d. geometric random
   variables with parameter `unitInterval.symm p` (`1 - p`), bridges to
   `TauCeti.Probability.discreteLaplaceMeasure 0 (p : ℝ)` for `p < 1`, inherits its PMF, mean,
   variance, and MGF, and satisfies two-sided sub-gamma MGF control with parameters
   `(2 * p / (1 - p) ^ 2, (1 - p)⁻¹)` while failing sub-Gaussian MGF control for `0 < p < 1`.
4. **Sub-gamma concentration for weighted DCP and Hermite sums**:
   Using the elementary exponential-quadratic remainder bound
   `ProbabilityTheory.exp_sub_sub_one_le_sq_div_two_mul_one_sub`, centered weighted finite-order
   DCP random variables satisfy `HasTwoSidedSubGammaMGF`, yielding non-asymptotic sub-gamma tail
   concentration for independent weighted DCP sums and i.i.d. Hermite averages, together with
   non-vacuity and sharpness witnesses at `hermiteMeasure 2 (4 / 5) (1 / 5)` and
   `discreteLaplaceMeasure ⟨1 / 2, _⟩`.

## Main declarations

* `ProbabilityTheory.exp_sub_sub_one_le_sq_div_two_mul_one_sub`
* `ProbabilityTheory.finiteDCPJumpMeasure`, `ProbabilityTheory.finiteDCPJumpMeasure_def`,
  `ProbabilityTheory.finiteDCPJumpMeasure_univ`,
  `ProbabilityTheory.isProbabilityMeasure_finiteDCPJumpMeasure`,
  `ProbabilityTheory.finiteDCPMeasure`, `ProbabilityTheory.finiteDCPMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_finiteDCPMeasure`,
  `ProbabilityTheory.mgf_map_cast_finiteDCPMeasure`,
  `ProbabilityTheory.charFun_map_cast_finiteDCPMeasure`,
  `ProbabilityTheory.integral_natCast_finiteDCPMeasure`,
  `ProbabilityTheory.variance_natCast_finiteDCPMeasure`,
  `ProbabilityTheory.map_sum_pi_poissonMeasure_eq_finiteDCPMeasure`
* `ProbabilityTheory.hermiteMeasure`, `ProbabilityTheory.hermiteMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_hermiteMeasure`,
  `ProbabilityTheory.hermiteMeasure_eq_finiteDCPMeasure`,
  `ProbabilityTheory.mgf_map_cast_hermiteMeasure`,
  `ProbabilityTheory.charFun_map_cast_hermiteMeasure`,
  `ProbabilityTheory.integral_natCast_hermiteMeasure`,
  `ProbabilityTheory.variance_natCast_hermiteMeasure`
* `ProbabilityTheory.discreteLaplaceMeasure`, `ProbabilityTheory.discreteLaplaceMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_discreteLaplaceMeasure`,
  `ProbabilityTheory.discreteLaplaceMeasure_eq_tauCeti`,
  `ProbabilityTheory.discreteLaplaceMeasure_real_singleton`,
  `ProbabilityTheory.integral_intCast_discreteLaplaceMeasure`,
  `ProbabilityTheory.variance_intCast_discreteLaplaceMeasure`,
  `ProbabilityTheory.mgf_map_intCast_discreteLaplaceMeasure`,
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_intCast_discreteLaplaceMeasure`,
  `ProbabilityTheory.not_hasSubgaussianMGF_intCast_discreteLaplaceMeasure`
* `ProbabilityTheory.hasTwoSidedSubGammaMGF_mul_sub_of_hasLaw_finiteDCPMeasure`,
  `ProbabilityTheory.measureReal_abs_sum_sub_ge_le_of_finiteDCP_of_le`,
  `ProbabilityTheory.measureReal_abs_sum_sub_ge_le_of_finiteDCP`,
  `ProbabilityTheory.measureReal_abs_inv_mul_sum_sub_ge_le_of_hermite`
* `ProbabilityTheory.hermite_subGamma_concentration_witness`,
  `ProbabilityTheory.not_hasSubgaussianMGF_hermiteMeasure_witness`,
  `ProbabilityTheory.discreteLaplace_half_witness`,
  `ProbabilityTheory.not_isProbabilityMeasure_finiteDCPJumpMeasure_witness`,
  `ProbabilityTheory.discreteLaplaceMeasure_one_singleton_zero_ne`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### 1. Elementary exponential-quadratic bounds -/

/-- For `|x| < 3`, the second-order exponential Taylor remainder satisfies
`exp x - x - 1 ≤ x ^ 2 / (2 * (1 - |x| / 3))`. -/
theorem exp_sub_sub_one_le_sq_div_two_mul_one_sub {x : ℝ} (hx : |x| < 3) :
    Real.exp x - x - 1 ≤ x ^ 2 / (2 * (1 - |x| / 3)) := by
  linarith [Real.exp_le_one_add_add_sq_div_of_le (le_abs_self x) (abs_nonneg x) hx]

private lemma two_div_two_mul_add_two_factorial_le (m : ℕ) :
    (2 : ℝ) / ((2 * m + 2)! : ℝ) ≤ (1 / 12 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hfac : (2 * (m + 1) + 2)! = (2 * m + 4) * (2 * m + 3) * (2 * m + 2)! := by
      have : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by ring
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hfac' :
        ((2 * (m + 1) + 2)! : ℝ) =
          ((2 * m + 4 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2)! : ℝ) := by
      exact_mod_cast hfac
    have h12 : (12 : ℝ) ≤ ((2 * m + 4 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast
      nlinarith
    calc (2 : ℝ) / ((2 * (m + 1) + 2)! : ℝ)
        = ((2 : ℝ) / ((2 * m + 2)! : ℝ)) / (((2 * m + 4 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ)) := by
          rw [hfac']; ring
      _ ≤ (1 / 12 : ℝ) ^ m / 12 := div_le_div₀ (by positivity) ih (by positivity) h12
      _ = (1 / 12 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma exp_add_exp_neg_sub_two_le {u : ℝ} (hu : |u| < 1) :
    Real.exp u + Real.exp (-u) - 2 ≤ u ^ 2 / (1 - u ^ 2 / 12) := by
  have h1 : HasSum (fun n : ℕ ↦ u ^ n / n !) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have h2 : HasSum (fun n : ℕ ↦ (-u) ^ n / n !) (Real.exp (-u)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-u)
  have hadd : HasSum (fun n : ℕ ↦ (u ^ n + (-u) ^ n) / n !) (Real.exp u + Real.exp (-u)) := by
    simpa only [add_div] using h1.add h2
  have hshift :
      HasSum (fun n : ℕ ↦ (u ^ (n + 2) + (-u) ^ (n + 2)) / (n + 2)!)
        (Real.exp u + Real.exp (-u) - 2) := by
    have hs := (hasSum_nat_add_iff' 2).2 hadd
    simpa [Finset.sum_range_succ, sub_sub, one_add_one_eq_two] using hs
  have heven :
      HasSum (fun m : ℕ ↦ 2 * u ^ (2 * m + 2) / (2 * m + 2)!)
        (Real.exp u + Real.exp (-u) - 2) := by
    have hzero : ∀ n ∉ Set.range (2 * · : ℕ → ℕ),
        (u ^ (n + 2) + (-u) ^ (n + 2)) / ((n + 2)! : ℝ) = 0 := by
      intro n hn
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact absurd ⟨m, two_mul m⟩ hn
      · have hodd : Odd (2 * m + 1 + 2) := ⟨m + 1, by ring⟩
        rw [neg_pow, hodd.neg_one_pow]
        ring
    have hcomp :=
      (Function.Injective.hasSum_iff (mul_right_injective₀ two_ne_zero) hzero).mpr hshift
    refine hcomp.congr_fun fun m ↦ ?_
    have hev : Even (2 * m + 2) := ⟨m + 1, by ring⟩
    rw [Function.comp_apply, hev.neg_pow]
    ring
  have hu2_lt : u ^ 2 / 12 < 1 := by
    have hsq : u ^ 2 < 1 := by nlinarith [abs_lt.mp hu]
    linarith
  have hgeom :
      HasSum (fun m : ℕ ↦ u ^ 2 * (u ^ 2 / 12) ^ m) (u ^ 2 * (1 - u ^ 2 / 12)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hu2_lt).mul_left (u ^ 2)
  have hterm : ∀ m : ℕ, 2 * u ^ (2 * m + 2) / (2 * m + 2)! ≤ u ^ 2 * (u ^ 2 / 12) ^ m := by
    intro m
    calc 2 * u ^ (2 * m + 2) / (2 * m + 2)!
        = u ^ 2 * (u ^ 2) ^ m * ((2 : ℝ) / ((2 * m + 2)! : ℝ)) := by
          rw [pow_add, pow_mul]
          ring
      _ ≤ u ^ 2 * (u ^ 2) ^ m * (1 / 12 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (two_div_two_mul_add_two_factorial_le m) (by positivity)
      _ = u ^ 2 * (u ^ 2 * (1 / 12 : ℝ)) ^ m := by
          rw [mul_assoc (u ^ 2), ← mul_pow]
      _ = u ^ 2 * (u ^ 2 / 12) ^ m := by
          rw [mul_one_div]
  simpa [div_eq_mul_inv] using hasSum_le hterm heven hgeom

/-! ### 2. Finite-order discrete compound Poisson (`DCP`) distribution -/

/-- The unnormalized jump measure `∑ k : Fin r, α k • δ_{k + 1}` on `ℕ` supported on
`{1, …, r}`. When `∑ k, α k = 1`, this is a probability measure. -/
def finiteDCPJumpMeasure {r : ℕ} (α : Fin r → ℝ≥0) : Measure ℕ :=
  ∑ k : Fin r, (α k : ℝ≥0∞) • Measure.dirac (k.1 + 1)

/-- Definitional unfolding of `finiteDCPJumpMeasure`. -/
theorem finiteDCPJumpMeasure_def {r : ℕ} (α : Fin r → ℝ≥0) :
    finiteDCPJumpMeasure α = ∑ k : Fin r, (α k : ℝ≥0∞) • Measure.dirac (k.1 + 1) := rfl

/-- Total mass of `finiteDCPJumpMeasure α` is `∑ k, α k`. -/
@[simp, grind =]
theorem finiteDCPJumpMeasure_univ {r : ℕ} (α : Fin r → ℝ≥0) :
    finiteDCPJumpMeasure α Set.univ = ((∑ k : Fin r, α k : ℝ≥0) : ℝ≥0∞) := by
  rw [finiteDCPJumpMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
    tsum_fintype]
  push_cast
  rfl

/-- `finiteDCPJumpMeasure α` expressed as a countable `Measure.sum` of weighted Diracs. -/
theorem finiteDCPJumpMeasure_eq_sum {r : ℕ} (α : Fin r → ℝ≥0) :
    finiteDCPJumpMeasure α =
      Measure.sum fun k : Fin r ↦ (α k : ℝ≥0∞) • Measure.dirac (k.1 + 1) := by
  rw [finiteDCPJumpMeasure_def, Measure.sum_fintype]

/-- `finiteDCPJumpMeasure α` is always a finite measure. -/
instance isFiniteMeasure_finiteDCPJumpMeasure {r : ℕ} (α : Fin r → ℝ≥0) :
    IsFiniteMeasure (finiteDCPJumpMeasure α) where
  measure_univ_lt_top := by
    rw [finiteDCPJumpMeasure_univ]
    exact ENNReal.coe_lt_top

/-- When `∑ k, α k = 1`, `finiteDCPJumpMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_finiteDCPJumpMeasure {r : ℕ} {α : Fin r → ℝ≥0}
    (hα : ∑ k : Fin r, α k = 1) : IsProbabilityMeasure (finiteDCPJumpMeasure α) where
  measure_univ := by simp [hα]

/-- Every function on `ℕ` is integrable against `finiteDCPJumpMeasure α`. -/
theorem integrable_finiteDCPJumpMeasure {r : ℕ} (α : Fin r → ℝ≥0) {E : Type*}
    [NormedAddCommGroup E] (f : ℕ → E) : Integrable f (finiteDCPJumpMeasure α) := by
  rw [finiteDCPJumpMeasure_eq_sum]
  exact integrable_sum_dirac (fun _ ↦ ENNReal.coe_ne_top) (Summable.of_finite)

/-- Every function on `ℕ` lies in `L^p(finiteDCPJumpMeasure α)` for every `p : ℝ≥0∞`. -/
theorem memLp_finiteDCPJumpMeasure {r : ℕ} (α : Fin r → ℝ≥0) {E : Type*}
    [NormedAddCommGroup E] (f : ℕ → E) (p : ℝ≥0∞) :
    MemLp f p (finiteDCPJumpMeasure α) := by
  refine MemLp.of_bound (integrable_finiteDCPJumpMeasure α f).aestronglyMeasurable
    ((Finset.univ.sup fun k : Fin r ↦ ‖f (k.1 + 1)‖₊ : ℝ≥0) : ℝ) ?_
  rw [ae_iff, finiteDCPJumpMeasure_eq_sum,
    Measure.sum_apply _ MeasurableSet.of_discrete, tsum_eq_zero_iff]
  intro k
  rw [smul_apply, Measure.dirac_apply]
  have hk :
      ‖f (k.1 + 1)‖ ≤ ((Finset.univ.sup fun j : Fin r ↦ ‖f (j.1 + 1)‖₊ : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin r ↦ ‖f (j.1 + 1)‖₊)
      (Finset.mem_univ k))
  simp [hk]

/-- Integration against `finiteDCPJumpMeasure α` is the finite weighted sum over `k : Fin r`. -/
theorem integral_finiteDCPJumpMeasure {r : ℕ} (α : Fin r → ℝ≥0) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℕ → E) :
    ∫ n, f n ∂finiteDCPJumpMeasure α = ∑ k : Fin r, (α k : ℝ) • f (k.1 + 1) := by
  rw [finiteDCPJumpMeasure_eq_sum, integral_sum_measure]
  · simp [tsum_fintype, NNReal.smul_def]
  · rw [← finiteDCPJumpMeasure_eq_sum]
    exact integrable_finiteDCPJumpMeasure α f

/-- The finite-order discrete compound Poisson (`DCP`) distribution on `ℕ` with intensity `lam`
and jump weights `α : Fin r → ℝ≥0`, defined as
`compoundPoissonMeasure lam (finiteDCPJumpMeasure α)`. -/
def finiteDCPMeasure {r : ℕ} (lam : ℝ≥0) (α : Fin r → ℝ≥0) : Measure ℕ :=
  TauCeti.Probability.compoundPoissonMeasure lam (finiteDCPJumpMeasure α)

/-- Definitional unfolding of `finiteDCPMeasure`. -/
theorem finiteDCPMeasure_def {r : ℕ} (lam : ℝ≥0) (α : Fin r → ℝ≥0) :
    finiteDCPMeasure lam α =
      TauCeti.Probability.compoundPoissonMeasure lam (finiteDCPJumpMeasure α) := rfl

/-- At intensity zero, `finiteDCPMeasure 0 α` is concentrated at `0`. -/
@[simp]
theorem finiteDCPMeasure_zero {r : ℕ} (α : Fin r → ℝ≥0) :
    finiteDCPMeasure 0 α = Measure.dirac 0 := by
  rw [finiteDCPMeasure_def, TauCeti.Probability.compoundPoissonMeasure_zero]

/-- When `∑ k, α k = 1`, `finiteDCPMeasure lam α` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_finiteDCPMeasure {r : ℕ} (lam : ℝ≥0) {α : Fin r → ℝ≥0}
    (hα : ∑ k : Fin r, α k = 1) : IsProbabilityMeasure (finiteDCPMeasure lam α) := by
  let _ := isProbabilityMeasure_finiteDCPJumpMeasure hα
  rw [finiteDCPMeasure_def]
  infer_instance

/-- Pushing `finiteDCPMeasure lam α` forward along `Nat.cast : ℕ → ℝ` pushes forward its jump
measure while preserving `lam`. -/
theorem map_natCast_finiteDCPMeasure {r : ℕ} (lam : ℝ≥0) (α : Fin r → ℝ≥0) :
    (finiteDCPMeasure lam α).map (Nat.cast : ℕ → ℝ) =
      TauCeti.Probability.compoundPoissonMeasure lam
        ((finiteDCPJumpMeasure α).map (Nat.cast : ℕ → ℝ)) := by
  rw [finiteDCPMeasure_def, ← Nat.coe_castAddMonoidHom]
  exact TauCeti.Probability.map_compoundPoissonMeasure lam (finiteDCPJumpMeasure α)
    (Nat.castAddMonoidHom ℝ) measurable_from_top

/-- Every real exponential moment of a finite-order DCP count is integrable. -/
theorem integrable_exp_mul_natCast_finiteDCPMeasure {r : ℕ} (lam : ℝ≥0) (α : Fin r → ℝ≥0)
    (t : ℝ) : Integrable (fun n : ℕ ↦ Real.exp (t * (n : ℝ))) (finiteDCPMeasure lam α) := by
  rw [finiteDCPMeasure_def]
  exact TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure lam
    (f := Nat.castAddMonoidHom ℝ) measurable_from_top
    (integrable_finiteDCPJumpMeasure α (fun n : ℕ ↦ Real.exp (t * (n : ℝ))))

/-- Every real exponential moment of the real-cast finite-order DCP law is integrable. -/
theorem integrable_exp_mul_id_map_cast_finiteDCPMeasure {r : ℕ} (lam : ℝ≥0) (α : Fin r → ℝ≥0)
    (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) ((finiteDCPMeasure lam α).map (Nat.cast : ℕ → ℝ)) :=
  (integrable_map_measure (by fun_prop) measurable_from_top.aemeasurable).mpr
    (integrable_exp_mul_natCast_finiteDCPMeasure lam α t)

/-- The moment-generating function of the native count under `finiteDCPMeasure lam α` when
`∑ k, α k = 1`. -/
theorem mgf_natCast_finiteDCPMeasure {r : ℕ} (lam : ℝ≥0) {α : Fin r → ℝ≥0}
    (hα : ∑ k : Fin r, α k = 1) (t : ℝ) :
    mgf (Nat.cast : ℕ → ℝ) (finiteDCPMeasure lam α) t =
      Real.exp ((lam : ℝ) * ∑ k : Fin r, (α k : ℝ) * (Real.exp (((k.1 : ℝ) + 1) * t) - 1)) := by
  have hint : t ∈ integrableExpSet (Nat.castAddMonoidHom ℝ) (finiteDCPMeasure lam α) :=
    integrable_exp_mul_natCast_finiteDCPMeasure lam α t
  rw [finiteDCPMeasure_def, ← Nat.coe_castAddMonoidHom,
    TauCeti.Probability.mgf_compoundPoissonMeasure lam measurable_from_top hint]
  congr 2
  have hjump :
      mgf (Nat.cast : ℕ → ℝ) (finiteDCPJumpMeasure α) t =
        ∑ k : Fin r, (α k : ℝ) * Real.exp (((k.1 : ℝ) + 1) * t) := by
    rw [mgf, integral_finiteDCPJumpMeasure]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hsum_α : ∑ k : Fin r, (α k : ℝ) = 1 := by exact_mod_cast hα
  rw [Nat.coe_castAddMonoidHom, hjump]
  calc (∑ k : Fin r, (α k : ℝ) * Real.exp (((k.1 : ℝ) + 1) * t)) - 1
      = (∑ k : Fin r, (α k : ℝ) * Real.exp (((k.1 : ℝ) + 1) * t)) -
          ∑ k : Fin r, (α k : ℝ) := by rw [hsum_α]
    _ = ∑ k : Fin r, (α k : ℝ) * (Real.exp (((k.1 : ℝ) + 1) * t) - 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- The moment-generating function of the real-cast finite-order DCP law when `∑ k, α k = 1`. -/
theorem mgf_map_cast_finiteDCPMeasure {r : ℕ} (lam : ℝ≥0) {α : Fin r → ℝ≥0}
    (hα : ∑ k : Fin r, α k = 1) (t : ℝ) :
    mgf id ((finiteDCPMeasure lam α).map (Nat.cast : ℕ → ℝ)) t =
      Real.exp ((lam : ℝ) * ∑ k : Fin r, (α k : ℝ) * (Real.exp (((k.1 : ℝ) + 1) * t) - 1)) := by
  rw [mgf_id_map measurable_from_top.aemeasurable, mgf_natCast_finiteDCPMeasure lam hα t]

/-- The characteristic function of the real-cast finite-order DCP law when `∑ k, α k = 1`. -/
theorem charFun_map_cast_finiteDCPMeasure {r : ℕ} (lam : ℝ≥0) {α : Fin r → ℝ≥0}
    (hα : ∑ k : Fin r, α k = 1) (t : ℝ) :
    charFun ((finiteDCPMeasure lam α).map (Nat.cast : ℕ → ℝ)) t =
      Complex.exp ((lam : ℂ) * ∑ k : Fin r,
        (α k : ℂ) * (Complex.exp (Complex.I * ((k.1 : ℂ) + 1) * t) - 1)) := by
  let _ := isProbabilityMeasure_finiteDCPJumpMeasure hα
  rw [map_natCast_finiteDCPMeasure, TauCeti.Probability.charFun_compoundPoissonMeasure]
  congr 2
  have hjump :
      charFun ((finiteDCPJumpMeasure α).map (Nat.cast : ℕ → ℝ)) t =
        ∑ k : Fin r, (α k : ℂ) * Complex.exp (Complex.I * ((k.1 : ℂ) + 1) * t) := by
    rw [charFun_apply_real, integral_map measurable_from_top.aemeasurable (by fun_prop),
      integral_finiteDCPJumpMeasure]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.real_smul, Nat.cast_add, Nat.cast_one]
    congr 2
    push_cast
    ring
  have hsum_α : ∑ k : Fin r, (α k : ℂ) = 1 := by exact_mod_cast hα
  rw [hjump]
  calc (∑ k : Fin r, (α k : ℂ) * Complex.exp (Complex.I * ((k.1 : ℂ) + 1) * t)) - 1
      = (∑ k : Fin r, (α k : ℂ) * Complex.exp (Complex.I * ((k.1 : ℂ) + 1) * t)) -
          ∑ k : Fin r, (α k : ℂ) := by rw [hsum_α]
    _ = ∑ k : Fin r, (α k : ℂ) * (Complex.exp (Complex.I * ((k.1 : ℂ) + 1) * t) - 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Mean of the native count under `finiteDCPMeasure lam α` when `∑ k, α k = 1`. -/
theorem integral_natCast_finiteDCPMeasure {r : ℕ} (lam : ℝ≥0) {α : Fin r → ℝ≥0}
    (hα : ∑ k : Fin r, α k = 1) :
    ∫ n : ℕ, (n : ℝ) ∂finiteDCPMeasure lam α =
      (lam : ℝ) * ∑ k : Fin r, ((k.1 : ℝ) + 1) * (α k : ℝ) := by
  let _ := isProbabilityMeasure_finiteDCPJumpMeasure hα
  calc ∫ n : ℕ, (n : ℝ) ∂finiteDCPMeasure lam α
      = ∫ x : ℝ, x ∂(finiteDCPMeasure lam α).map (Nat.cast : ℕ → ℝ) :=
        (integral_map measurable_from_top.aemeasurable aestronglyMeasurable_id).symm
    _ = (lam : ℝ) * ∫ x : ℝ, x ∂(finiteDCPJumpMeasure α).map (Nat.cast : ℕ → ℝ) := by
        rw [map_natCast_finiteDCPMeasure,
          TauCeti.Probability.integral_id_compoundPoissonMeasure lam, smul_eq_mul]
    _ = (lam : ℝ) * ∫ n : ℕ, (n : ℝ) ∂finiteDCPJumpMeasure α := by
        congr 1
        exact integral_map measurable_from_top.aemeasurable aestronglyMeasurable_id
    _ = (lam : ℝ) * ∑ k : Fin r, ((k.1 : ℝ) + 1) * (α k : ℝ) := by
        rw [integral_finiteDCPJumpMeasure]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

/-- Variance of the native count under `finiteDCPMeasure lam α` when `∑ k, α k = 1`. -/
theorem variance_natCast_finiteDCPMeasure {r : ℕ} (lam : ℝ≥0) {α : Fin r → ℝ≥0}
    (hα : ∑ k : Fin r, α k = 1) :
    variance (fun n : ℕ ↦ (n : ℝ)) (finiteDCPMeasure lam α) =
      (lam : ℝ) * ∑ k : Fin r, ((k.1 : ℝ) + 1) ^ 2 * (α k : ℝ) := by
  let _ := isProbabilityMeasure_finiteDCPJumpMeasure hα
  have hvar := TauCeti.Probability.variance_id_compoundPoissonMeasure
    (ν := (finiteDCPJumpMeasure α).map (Nat.cast : ℕ → ℝ)) lam
  rw [← map_natCast_finiteDCPMeasure, variance_map aemeasurable_id
      measurable_from_top.aemeasurable,
    integral_map measurable_from_top.aemeasurable (by fun_prop)] at hvar
  simp only [Function.comp_def, id_eq] at hvar
  rw [hvar, integral_finiteDCPJumpMeasure]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- **Weighted Poisson decomposition**: a finite-order DCP law `finiteDCPMeasure lam α` equals
the law of `∑ k : Fin r, (k + 1) * N k` for independent `N k ~ Po(lam * α k)`. -/
theorem map_sum_pi_poissonMeasure_eq_finiteDCPMeasure {r : ℕ} (lam : ℝ≥0) {α : Fin r → ℝ≥0}
    (hα : ∑ k : Fin r, α k = 1) :
    (Measure.pi fun k : Fin r ↦ poissonMeasure (lam * α k)).map
        (fun N ↦ ∑ k : Fin r, (k.1 + 1) * N k) =
      finiteDCPMeasure lam α := by
  let _ := isProbabilityMeasure_finiteDCPMeasure lam hα
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  apply Measure.ext_of_charFun
  funext t
  have hmN : Measurable (fun N : Fin r → ℕ ↦ ∑ k : Fin r, (k.1 + 1) * N k) :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).const_mul _
  have hmComp : Measurable (fun N : Fin r → ℕ ↦ ((∑ k : Fin r, (k.1 + 1) * N k : ℕ) : ℝ)) :=
    measurable_from_top.comp hmN
  rw [charFun_map_cast_finiteDCPMeasure lam hα t,
    Measure.map_map measurable_from_top hmN]
  simp_rw [Function.comp_def]
  rw [charFun_apply_real, integral_map hmComp.aemeasurable (by fun_prop)]
  have hfun :
      (fun N : Fin r → ℕ ↦
          Complex.exp ((t : ℂ) * ((∑ k : Fin r, (k.1 + 1) * N k : ℕ) : ℝ) * Complex.I)) =
        fun N : Fin r → ℕ ↦
          ∏ k : Fin r, Complex.exp (((t * ((k.1 : ℝ) + 1) : ℝ) : ℂ) * (N k : ℝ) * Complex.I) := by
    funext N
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, integral_fintype_prod_eq_prod
    (f := fun (k : Fin r) (n : ℕ) ↦
      Complex.exp (((t * ((k.1 : ℝ) + 1) : ℝ) : ℂ) * (n : ℝ) * Complex.I))]
  have hfac (k : Fin r) :
      ∫ n : ℕ, Complex.exp (((t * ((k.1 : ℝ) + 1) : ℝ) : ℂ) * (n : ℝ) * Complex.I)
          ∂poissonMeasure (lam * α k) =
        Complex.exp ((lam : ℂ) * (α k : ℂ) *
          (Complex.exp (Complex.I * ((k.1 : ℂ) + 1) * t) - 1)) := by
    have hpo := charFun_map_cast_poissonMeasure (lam * α k) (t * ((k.1 : ℝ) + 1))
    rw [charFun_apply_real, integral_map measurable_from_top.aemeasurable (by fun_prop)] at hpo
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one] at hpo ⊢
    convert hpo using 2
    push_cast
    ring_nf
  simp_rw [hfac, ← Complex.exp_sum, mul_assoc, ← Finset.mul_sum]

/-! ### 3. Hermite distribution (`Herm(Λ, a₁, a₂)`) -/

/-- The Hermite distribution `Herm(lam, a₁, a₂)` on `ℕ`, defined as the law of `N₁ + 2 * N₂`
for independent `N₁ ~ Po(lam * a₁)` and `N₂ ~ Po(lam * a₂)`. -/
def hermiteMeasure (lam a₁ a₂ : ℝ≥0) : Measure ℕ :=
  ((poissonMeasure (lam * a₁)).prod (poissonMeasure (lam * a₂))).map
    (fun xy : ℕ × ℕ ↦ xy.1 + 2 * xy.2)

/-- Definitional unfolding of `hermiteMeasure`. -/
theorem hermiteMeasure_def (lam a₁ a₂ : ℝ≥0) :
    hermiteMeasure lam a₁ a₂ =
      ((poissonMeasure (lam * a₁)).prod (poissonMeasure (lam * a₂))).map
        (fun xy : ℕ × ℕ ↦ xy.1 + 2 * xy.2) := rfl

/-- `hermiteMeasure lam a₁ a₂` is always a probability measure on `ℕ`. -/
instance isProbabilityMeasure_hermiteMeasure (lam a₁ a₂ : ℝ≥0) :
    IsProbabilityMeasure (hermiteMeasure lam a₁ a₂) := by
  rw [hermiteMeasure_def]
  infer_instance

/-- At `lam = 0`, `hermiteMeasure 0 a₁ a₂` is concentrated at `0`. -/
@[simp]
theorem hermiteMeasure_zero_left (a₁ a₂ : ℝ≥0) :
    hermiteMeasure 0 a₁ a₂ = Measure.dirac 0 := by
  have hm : Measurable (fun xy : ℕ × ℕ ↦ xy.1 + 2 * xy.2) :=
    measurable_fst.add (measurable_snd.const_mul 2)
  rw [hermiteMeasure_def]
  simp only [zero_mul, TauCeti.Probability.poissonMeasure_zero, Measure.dirac_prod_dirac,
    Measure.map_dirac' hm]

/-- The moment-generating function of the real-cast Hermite law. -/
@[simp]
theorem mgf_map_cast_hermiteMeasure (lam a₁ a₂ : ℝ≥0) (t : ℝ) :
    mgf id ((hermiteMeasure lam a₁ a₂).map (Nat.cast : ℕ → ℝ)) t =
      Real.exp ((lam : ℝ) * ((a₁ : ℝ) * (Real.exp t - 1) + (a₂ : ℝ) * (Real.exp (2 * t) - 1))) := by
  have hm : Measurable (fun xy : ℕ × ℕ ↦ xy.1 + 2 * xy.2) :=
    measurable_fst.add (measurable_snd.const_mul 2)
  rw [hermiteMeasure_def, Measure.map_map measurable_from_top hm,
    mgf_id_map (measurable_from_top.comp hm).aemeasurable, mgf]
  simp only [Function.comp_apply]
  have hfun :
      (fun xy : ℕ × ℕ ↦ Real.exp (t * ((xy.1 + 2 * xy.2 : ℕ) : ℝ))) =
        fun xy : ℕ × ℕ ↦ Real.exp (t * (xy.1 : ℝ)) * Real.exp ((2 * t) * (xy.2 : ℝ)) := by
    funext xy
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun, integral_prod_mul (fun x : ℕ ↦ Real.exp (t * (x : ℝ)))
      (fun y : ℕ ↦ Real.exp ((2 * t) * (y : ℝ)))]
  have hpo (r : ℝ≥0) (s : ℝ) :
      ∫ n : ℕ, Real.exp (s * (n : ℝ)) ∂poissonMeasure r =
        Real.exp ((r : ℝ) * (Real.exp s - 1)) := by
    have h := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) s
    change mgf id Po(ℝ, r) s = Real.exp ((r : ℝ) * (Real.exp s - 1)) at h
    rwa [mgf_id_map measurable_from_top.aemeasurable, mgf] at h
  rw [hpo (lam * a₁) t, hpo (lam * a₂) (2 * t), ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Every real exponential moment of a Hermite count is integrable. -/
theorem integrable_exp_mul_natCast_hermiteMeasure (lam a₁ a₂ : ℝ≥0) (t : ℝ) :
    Integrable (fun n : ℕ ↦ Real.exp (t * (n : ℝ))) (hermiteMeasure lam a₁ a₂) := by
  have hmgf :
      mgf (Nat.cast : ℕ → ℝ) (hermiteMeasure lam a₁ a₂) t =
        Real.exp ((lam : ℝ) *
          ((a₁ : ℝ) * (Real.exp t - 1) + (a₂ : ℝ) * (Real.exp (2 * t) - 1))) := by
    rw [← mgf_id_map measurable_from_top.aemeasurable, mgf_map_cast_hermiteMeasure]
  rw [← mgf_pos_iff (X := (Nat.cast : ℕ → ℝ)), hmgf]
  exact Real.exp_pos _

/-- The characteristic function of the real-cast Hermite law. -/
@[simp]
theorem charFun_map_cast_hermiteMeasure (lam a₁ a₂ : ℝ≥0) (t : ℝ) :
    charFun ((hermiteMeasure lam a₁ a₂).map (Nat.cast : ℕ → ℝ)) t =
      Complex.exp ((lam : ℂ) * ((a₁ : ℂ) * (Complex.exp (Complex.I * t) - 1) +
        (a₂ : ℂ) * (Complex.exp (Complex.I * 2 * t) - 1))) := by
  have hm : Measurable (fun xy : ℕ × ℕ ↦ xy.1 + 2 * xy.2) :=
    measurable_fst.add (measurable_snd.const_mul 2)
  rw [hermiteMeasure_def, Measure.map_map measurable_from_top hm,
    charFun_apply_real, integral_map (measurable_from_top.comp hm).aemeasurable (by fun_prop)]
  simp only [Function.comp_apply]
  have hfun :
      (fun xy : ℕ × ℕ ↦ Complex.exp ((t : ℂ) * ((xy.1 + 2 * xy.2 : ℕ) : ℝ) * Complex.I)) =
        fun xy : ℕ × ℕ ↦
          Complex.exp ((t : ℂ) * (xy.1 : ℝ) * Complex.I) *
            Complex.exp (((2 * t : ℝ) : ℂ) * (xy.2 : ℝ) * Complex.I) := by
    funext xy
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun, integral_prod_mul (fun x : ℕ ↦ Complex.exp ((t : ℂ) * (x : ℝ) * Complex.I))
      (fun y : ℕ ↦ Complex.exp (((2 * t : ℝ) : ℂ) * (y : ℝ) * Complex.I))]
  have hpo (r : ℝ≥0) (s : ℝ) :
      ∫ n : ℕ, Complex.exp ((s : ℂ) * (n : ℝ) * Complex.I) ∂poissonMeasure r =
        Complex.exp ((r : ℂ) * (Complex.exp (s * Complex.I) - 1)) := by
    have h := charFun_map_cast_poissonMeasure r s
    rwa [charFun_apply_real, integral_map measurable_from_top.aemeasurable (by fun_prop)] at h
  rw [hpo (lam * a₁) t, hpo (lam * a₂) (2 * t), ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

/-- When `a₁ + a₂ = 1`, `hermiteMeasure lam a₁ a₂` equals `finiteDCPMeasure lam ![a₁, a₂]`. -/
theorem hermiteMeasure_eq_finiteDCPMeasure (lam : ℝ≥0) {a₁ a₂ : ℝ≥0} (ha : a₁ + a₂ = 1) :
    hermiteMeasure lam a₁ a₂ = finiteDCPMeasure lam ![a₁, a₂] := by
  have hsum : ∑ k : Fin 2, ![a₁, a₂] k = 1 := by simpa [Fin.sum_univ_two] using ha
  let _ := isProbabilityMeasure_finiteDCPMeasure lam hsum
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_cast_hermiteMeasure, charFun_map_cast_finiteDCPMeasure lam hsum t]
  simp [Fin.sum_univ_two]
  congr 2
  ring_nf

/-- Mean of the native Hermite count `N₁ + 2 * N₂`. -/
@[simp]
theorem integral_natCast_hermiteMeasure (lam a₁ a₂ : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂hermiteMeasure lam a₁ a₂ = (lam : ℝ) * ((a₁ : ℝ) + 2 * (a₂ : ℝ)) := by
  have hm : Measurable (fun xy : ℕ × ℕ ↦ xy.1 + 2 * xy.2) :=
    measurable_fst.add (measurable_snd.const_mul 2)
  rw [hermiteMeasure_def, integral_map hm.aemeasurable (by fun_prop)]
  have hcast :
      (fun xy : ℕ × ℕ ↦ ((xy.1 + 2 * xy.2 : ℕ) : ℝ)) =
        fun xy : ℕ × ℕ ↦ (xy.1 : ℝ) + 2 * (xy.2 : ℝ) := by
    funext xy; push_cast; ring
  rw [hcast]
  have h1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (lam * a₁)) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (lam * a₁) zero_le_one
  have h2 : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (lam * a₂)) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (lam * a₂) zero_le_one
  have hmp1 := measurePreserving_fst (μ := poissonMeasure (lam * a₁))
    (ν := poissonMeasure (lam * a₂))
  have hmp2 := measurePreserving_snd (μ := poissonMeasure (lam * a₁))
    (ν := poissonMeasure (lam * a₂))
  have h1p : Integrable (fun xy : ℕ × ℕ ↦ (xy.1 : ℝ))
      ((poissonMeasure (lam * a₁)).prod (poissonMeasure (lam * a₂))) :=
    (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp
      (by simpa [hmp1.map_eq] using h1)
  have h2p : Integrable (fun xy : ℕ × ℕ ↦ 2 * (xy.2 : ℝ))
      ((poissonMeasure (lam * a₁)).prod (poissonMeasure (lam * a₂))) :=
    ((integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mp
      (by simpa [hmp2.map_eq] using h2)).const_mul 2
  rw [integral_add h1p h2p, integral_const_mul]
  have hi1 :
      ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂((poissonMeasure (lam * a₁)).prod (poissonMeasure (lam * a₂))) =
        ∫ n : ℕ, (n : ℝ) ∂poissonMeasure (lam * a₁) := by
    rw [← integral_map measurable_fst.aemeasurable (by fun_prop), hmp1.map_eq]
  have hi2 :
      ∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂((poissonMeasure (lam * a₁)).prod (poissonMeasure (lam * a₂))) =
        ∫ n : ℕ, (n : ℝ) ∂poissonMeasure (lam * a₂) := by
    rw [← integral_map measurable_snd.aemeasurable (by fun_prop), hmp2.map_eq]
  rw [hi1, hi2, TauCeti.Probability.integral_natCast_poissonMeasure,
    TauCeti.Probability.integral_natCast_poissonMeasure]
  push_cast
  ring

/-- Variance of the native Hermite count `N₁ + 2 * N₂`. -/
@[simp]
theorem variance_natCast_hermiteMeasure (lam a₁ a₂ : ℝ≥0) :
    variance (fun n : ℕ ↦ (n : ℝ)) (hermiteMeasure lam a₁ a₂) =
      (lam : ℝ) * ((a₁ : ℝ) + 4 * (a₂ : ℝ)) := by
  have hm : Measurable (fun xy : ℕ × ℕ ↦ xy.1 + 2 * xy.2) :=
    measurable_fst.add (measurable_snd.const_mul 2)
  rw [hermiteMeasure_def, variance_map measurable_from_top.aemeasurable hm.aemeasurable]
  have hcast :
      ((fun n : ℕ ↦ (n : ℝ)) ∘ fun xy : ℕ × ℕ ↦ xy.1 + 2 * xy.2) =
        fun xy : ℕ × ℕ ↦ (xy.1 : ℝ) + 2 * (xy.2 : ℝ) := by
    funext xy; simp
  have hm1 : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure (lam * a₁)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_from_top.aemeasurable).mp
      (TauCeti.Probability.memLp_id_map_cast_poissonMeasure (lam * a₁) 2)
  have hm2 : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure (lam * a₂)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_from_top.aemeasurable).mp
      (TauCeti.Probability.memLp_id_map_cast_poissonMeasure (lam * a₂) 2)
  rw [hcast, variance_add_prod hm1 (hm2.const_mul 2), variance_const_mul,
    TauCeti.Probability.variance_natCast_poissonMeasure,
    TauCeti.Probability.variance_natCast_poissonMeasure]
  push_cast
  ring

/-! ### 4. Discrete Laplace distribution (`DL(p)`) on `ℤ` -/

/-- The centered discrete Laplace distribution `DL(p)` on `ℤ` for `p : unitInterval`, defined as
the difference of two independent `geometricMeasure (unitInterval.symm p)` random variables. For
`p < 1`, its PMF is `(1 - p) / (1 + p) * p ^ |k|`. -/
def discreteLaplaceMeasure (p : unitInterval) : Measure ℤ :=
  ((geometricMeasure (unitInterval.symm p)).prod (geometricMeasure (unitInterval.symm p))).map
    (fun xy : ℕ × ℕ ↦ (xy.1 : ℤ) - (xy.2 : ℤ))

/-- Definitional unfolding of `discreteLaplaceMeasure`. -/
theorem discreteLaplaceMeasure_def (p : unitInterval) :
    discreteLaplaceMeasure p =
      ((geometricMeasure (unitInterval.symm p)).prod
        (geometricMeasure (unitInterval.symm p))).map
        (fun xy : ℕ × ℕ ↦ (xy.1 : ℤ) - (xy.2 : ℤ)) := rfl

/-- `discreteLaplaceMeasure p` is always a probability measure on `ℤ`. -/
instance isProbabilityMeasure_discreteLaplaceMeasure (p : unitInterval) :
    IsProbabilityMeasure (discreteLaplaceMeasure p) := by
  rw [discreteLaplaceMeasure_def]
  infer_instance

/-- At `p = 0`, `discreteLaplaceMeasure 0` is the Dirac mass at `0`. -/
@[simp]
theorem discreteLaplaceMeasure_zero : discreteLaplaceMeasure 0 = Measure.dirac 0 := by
  rw [discreteLaplaceMeasure_def, unitInterval.symm_zero,
    TauCeti.Probability.geometricMeasure_one, Measure.dirac_prod_dirac,
    Measure.map_dirac' (by fun_prop)]
  simp

/-- At `p = 1`, `discreteLaplaceMeasure 1` is the Dirac mass at `0`. -/
@[simp]
theorem discreteLaplaceMeasure_one : discreteLaplaceMeasure 1 = Measure.dirac 0 := by
  rw [discreteLaplaceMeasure_def, unitInterval.symm_one,
    TauCeti.Probability.geometricMeasure_zero, Measure.dirac_prod_dirac,
    Measure.map_dirac' (by fun_prop)]
  simp

/-- For `(p : ℝ) < 1`, `ProbabilityTheory.discreteLaplaceMeasure p` coincides with
`TauCeti.Probability.discreteLaplaceMeasure 0 (p : ℝ)`. -/
theorem discreteLaplaceMeasure_eq_tauCeti {p : unitInterval} (hp : (p : ℝ) < 1) :
    discreteLaplaceMeasure p = TauCeti.Probability.discreteLaplaceMeasure 0 (p : ℝ) := by
  have hsymm : unitInterval.symm p ≠ 0 := by
    intro h
    rw [unitInterval.symm_eq_zero] at h
    subst h
    simp at hp
  have h := TauCeti.Probability.map_sub_prod_geometricMeasure hsymm
  rw [unitInterval.coe_symm_eq, sub_sub_cancel] at h
  exact h

/-- Singleton PMF of `discreteLaplaceMeasure p` when `(p : ℝ) < 1`. -/
theorem discreteLaplaceMeasure_real_singleton {p : unitInterval} (hp : (p : ℝ) < 1) (k : ℤ) :
    (discreteLaplaceMeasure p).real {k} = ((1 - (p : ℝ)) / (1 + (p : ℝ))) * (p : ℝ) ^ k.natAbs := by
  rw [discreteLaplaceMeasure_eq_tauCeti hp,
    TauCeti.Probability.discreteLaplaceMeasure_real_singleton 0 p.2.1 hp.le k,
    TauCeti.Probability.discreteLaplaceWeightReal_def]
  simp only [sub_zero]
  ring

/-- Mean of `discreteLaplaceMeasure p` is `0` for every `p : unitInterval`. -/
@[simp]
theorem integral_intCast_discreteLaplaceMeasure (p : unitInterval) :
    ∫ k : ℤ, (k : ℝ) ∂discreteLaplaceMeasure p = 0 := by
  by_cases hp : (p : ℝ) < 1
  · rw [discreteLaplaceMeasure_eq_tauCeti hp,
      TauCeti.Probability.integral_intCast_discreteLaplaceMeasure 0 p.2.1 hp, Int.cast_zero]
  · have hp1 : p = 1 := Subtype.ext (le_antisymm p.2.2 (not_lt.mp hp))
    subst hp1
    simp

/-- Variance of `discreteLaplaceMeasure p` is `2 * p / (1 - p) ^ 2` when `(p : ℝ) < 1`. -/
theorem variance_intCast_discreteLaplaceMeasure {p : unitInterval} (hp : (p : ℝ) < 1) :
    variance (fun k : ℤ ↦ (k : ℝ)) (discreteLaplaceMeasure p) =
      2 * (p : ℝ) / (1 - (p : ℝ)) ^ 2 := by
  rw [discreteLaplaceMeasure_eq_tauCeti hp,
    TauCeti.Probability.variance_intCast_discreteLaplaceMeasure 0 p.2.1 hp]

/-- Exponential integrability of `discreteLaplaceMeasure p` for `p < 1` and `p * exp |t| < 1`. -/
theorem integrable_exp_mul_intCast_discreteLaplaceMeasure {p : unitInterval} (hp : (p : ℝ) < 1)
    {t : ℝ} (ht : (p : ℝ) * Real.exp |t| < 1) :
    Integrable (fun k : ℤ ↦ Real.exp (t * (k : ℝ))) (discreteLaplaceMeasure p) := by
  rw [discreteLaplaceMeasure_eq_tauCeti hp,
    TauCeti.Probability.integrable_exp_mul_intCast_discreteLaplaceMeasure_iff 0 p.2.1 hp t]
  exact ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self t)) p.2.1).trans_lt ht,
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_abs t)) p.2.1).trans_lt ht⟩

/-- Moment-generating function of the real-cast `discreteLaplaceMeasure p` when `p < 1` and
`p * exp |t| < 1`. -/
theorem mgf_map_intCast_discreteLaplaceMeasure {p : unitInterval} (hp : (p : ℝ) < 1) {t : ℝ}
    (ht : (p : ℝ) * Real.exp |t| < 1) :
    mgf id ((discreteLaplaceMeasure p).map (Int.cast : ℤ → ℝ)) t =
      (1 - (p : ℝ)) ^ 2 / ((1 - (p : ℝ) * Real.exp t) * (1 - (p : ℝ) * Real.exp (-t))) := by
  have ht1 : (p : ℝ) * Real.exp t < 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self t)) p.2.1).trans_lt ht
  have ht2 : (p : ℝ) * Real.exp (-t) < 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_abs t)) p.2.1).trans_lt ht
  rw [mgf_id_map measurable_from_top.aemeasurable, discreteLaplaceMeasure_eq_tauCeti hp,
    TauCeti.Probability.mgf_intCast_discreteLaplaceMeasure 0 p.2.1 ⟨ht1, ht2⟩]
  simp

/-- **Sub-Gamma MGF of the discrete Laplace distribution**: for `p < 1`, `Int.cast : ℤ → ℝ` under
`discreteLaplaceMeasure p` satisfies `HasTwoSidedSubGammaMGF` with variance factor
`2 * p / (1 - p) ^ 2` and scale parameter `(1 - p)⁻¹`. -/
theorem hasTwoSidedSubGammaMGF_intCast_discreteLaplaceMeasure {p : unitInterval}
    (hp : (p : ℝ) < 1) :
    HasTwoSidedSubGammaMGF (Int.cast : ℤ → ℝ)
      (Real.toNNReal (2 * (p : ℝ) / (1 - (p : ℝ)) ^ 2))
      (Real.toNNReal (1 - (p : ℝ))⁻¹)
      (discreteLaplaceMeasure p) := by
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  have h1p0 : 0 ≤ 1 - (p : ℝ) := h1p.le
  have hc_coe : (Real.toNNReal (1 - (p : ℝ))⁻¹ : ℝ) = (1 - (p : ℝ))⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr h1p0)
  have hv_coe :
      (Real.toNNReal (2 * (p : ℝ) / (1 - (p : ℝ)) ^ 2) : ℝ) =
        2 * (p : ℝ) / (1 - (p : ℝ)) ^ 2 :=
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg zero_le_two p.2.1) (sq_nonneg _))
  have hp_exp_lt {t : ℝ} (hct : (Real.toNNReal (1 - (p : ℝ))⁻¹ : ℝ) * |t| < 1) :
      (p : ℝ) * Real.exp |t| < 1 := by
    rw [hc_coe, inv_mul_lt_one₀ h1p] at hct
    rcases eq_or_lt_of_le p.2.1 with hp0 | hp_pos
    · simp [← hp0]
    · have hexp_neg : (p : ℝ) < Real.exp (-|t|) := by
        have h1 : (p : ℝ) < 1 - |t| := by linarith
        exact h1.trans_le (by linarith [Real.add_one_le_exp (-|t|)])
      calc (p : ℝ) * Real.exp |t| = (p : ℝ) / Real.exp (-|t|) := by
            rw [Real.exp_neg, div_inv_eq_mul]
        _ < 1 := (div_lt_one (Real.exp_pos _)).mpr hexp_neg
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun t hct ↦ integrable_exp_mul_intCast_discreteLaplaceMeasure hp (hp_exp_lt hct),
    fun t hct ↦ ?_⟩
  have hlt1 : (p : ℝ) * Real.exp |t| < 1 := hp_exp_lt hct
  have hlt1' : |t| < 1 - (p : ℝ) := by rwa [hc_coe, inv_mul_lt_one₀ h1p] at hct
  have hu_lt : |t| < 1 := hlt1'.trans_le (by linarith [p.2.1])
  have hmgf :
      mgf (Int.cast : ℤ → ℝ) (discreteLaplaceMeasure p) t =
        (1 - (p : ℝ)) ^ 2 / ((1 - (p : ℝ) * Real.exp t) * (1 - (p : ℝ) * Real.exp (-t))) := by
    rw [← mgf_id_map measurable_from_top.aemeasurable,
      mgf_map_intCast_discreteLaplaceMeasure hp hlt1]
  rw [hmgf]
  set q : ℝ := (p : ℝ) / (1 - (p : ℝ)) ^ 2
  set y : ℝ := q * (Real.exp |t| + Real.exp (-|t|) - 2)
  have hq0 : 0 ≤ q := div_nonneg p.2.1 (sq_nonneg _)
  have hexp_pair : Real.exp t + Real.exp (-t) = Real.exp |t| + Real.exp (-|t|) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, neg_neg, add_comm]
  have hdenom :
      (1 - (p : ℝ) * Real.exp t) * (1 - (p : ℝ) * Real.exp (-t)) =
        (1 - (p : ℝ)) ^ 2 * (1 - y) := by
    dsimp [y, q]
    have hexp_mul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (1 - (p : ℝ) * Real.exp t) * (1 - (p : ℝ) * Real.exp (-t))
        = 1 - (p : ℝ) * (Real.exp t + Real.exp (-t)) +
            (p : ℝ) ^ 2 * (Real.exp t * Real.exp (-t)) := by ring
      _ = 1 - (p : ℝ) * (Real.exp |t| + Real.exp (-|t|)) + (p : ℝ) ^ 2 := by
          rw [hexp_pair, hexp_mul, mul_one]
      _ = (1 - (p : ℝ)) ^ 2 *
            (1 - (p : ℝ) / (1 - (p : ℝ)) ^ 2 * (Real.exp |t| + Real.exp (-|t|) - 2)) := by
          field_simp [h1p.ne']; ring
  have hpos1 : 0 < 1 - (p : ℝ) * Real.exp t :=
    sub_pos.mpr
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self t)) p.2.1).trans_lt hlt1)
  have hpos2 : 0 < 1 - (p : ℝ) * Real.exp (-t) :=
    sub_pos.mpr
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_abs t)) p.2.1).trans_lt hlt1)
  have hy_lt1 : 0 < 1 - y := by
    have hm : 0 < (1 - (p : ℝ)) ^ 2 * (1 - y) := by
      rw [← hdenom]
      exact mul_pos hpos1 hpos2
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos h1p)).mp hm
  have hy0 : 0 ≤ y := by
    have hge2 : 2 ≤ Real.exp |t| + Real.exp (-|t|) := by
      linarith [Real.add_one_le_exp |t|, Real.add_one_le_exp (-|t|)]
    exact mul_nonneg hq0 (sub_nonneg.mpr hge2)
  have hfrac :
      (1 - (p : ℝ)) ^ 2 / ((1 - (p : ℝ)) ^ 2 * (1 - y)) = 1 / (1 - y) := by
    field_simp [h1p.ne']
  rw [hdenom, hfrac]
  have hstep1 : 1 / (1 - y) ≤ Real.exp (y / (1 - y)) := by
    have hadd : 1 / (1 - y) = 1 + y / (1 - y) := by field_simp; ring
    rw [hadd]
    linarith [Real.add_one_le_exp (y / (1 - y))]
  refine hstep1.trans (Real.exp_le_exp.mpr ?_)
  have h_cosh := exp_add_exp_neg_sub_two_le (u := |t|) (by simpa using hu_lt)
  have h_u2 : 0 < 1 - |t| ^ 2 / 12 := by
    have hsq : |t| ^ 2 < 1 := by nlinarith [abs_nonneg t]
    linarith
  have h_cu : 0 < 1 - (1 - (p : ℝ))⁻¹ * |t| := by
    rwa [← hc_coe, sub_pos]
  have h_quad :
      (q + 1 / 12 : ℝ) * |t| ^ 2 ≤ (1 - (p : ℝ))⁻¹ * |t| := by
    have hcoeff : (q + 1 / 12 : ℝ) * (1 - (p : ℝ)) ≤ (1 - (p : ℝ))⁻¹ := by
      dsimp [q]
      have hdiff :
          (1 - (p : ℝ))⁻¹ - ((p : ℝ) / (1 - (p : ℝ)) ^ 2 + 1 / 12) * (1 - (p : ℝ)) =
            1 - (1 - (p : ℝ)) / 12 := by
        field_simp [h1p.ne']
        ring
      have hnonneg : 0 ≤ 1 - (1 - (p : ℝ)) / 12 := by linarith [p.2.1]
      linarith
    calc (q + 1 / 12 : ℝ) * |t| ^ 2
        = (q + 1 / 12 : ℝ) * |t| * |t| := by ring
      _ ≤ (q + 1 / 12 : ℝ) * (1 - (p : ℝ)) * |t| := by gcongr
      _ ≤ (1 - (p : ℝ))⁻¹ * |t| := by gcongr
  have hy_le : y ≤ q * (|t| ^ 2 / (1 - |t| ^ 2 / 12)) := by
    dsimp [y]
    exact mul_le_mul_of_nonneg_left h_cosh hq0
  have h_den_le : 1 - (1 - (p : ℝ))⁻¹ * |t| ≤ 1 - |t| ^ 2 / 12 - q * |t| ^ 2 := by
    linarith
  have h_den_pos : 0 < 1 - |t| ^ 2 / 12 - q * |t| ^ 2 := h_cu.trans_le h_den_le
  have h12 : 12 - |t| ^ 2 ≠ 0 := by linarith
  have h_pos_den : 0 < 1 - q * (|t| ^ 2 / (1 - |t| ^ 2 / 12)) := by
    have h1 : 1 - q * (|t| ^ 2 / (1 - |t| ^ 2 / 12)) =
        (1 - |t| ^ 2 / 12 - q * |t| ^ 2) / (1 - |t| ^ 2 / 12) := by
      field_simp [h12]
    rw [h1]
    exact div_pos h_den_pos h_u2
  calc y / (1 - y)
      ≤ (q * (|t| ^ 2 / (1 - |t| ^ 2 / 12))) /
          (1 - q * (|t| ^ 2 / (1 - |t| ^ 2 / 12))) :=
        div_le_div₀ (by positivity) hy_le h_pos_den (by linarith)
    _ = q * |t| ^ 2 / (1 - |t| ^ 2 / 12 - q * |t| ^ 2) := by
        field_simp [h12]
    _ ≤ q * |t| ^ 2 / (1 - (1 - (p : ℝ))⁻¹ * |t|) :=
        div_le_div_of_nonneg_left (by positivity) h_cu h_den_le
    _ = (Real.toNNReal (2 * (p : ℝ) / (1 - (p : ℝ)) ^ 2) : ℝ) * t ^ 2 /
          (2 * (1 - (Real.toNNReal (1 - (p : ℝ))⁻¹ : ℝ) * |t|)) := by
        rw [hv_coe, hc_coe, sq_abs]
        dsimp [q]
        field_simp [h1p.ne']

/-- For `0 < p < 1`, the centered discrete Laplace variable is strictly sub-gamma and fails
`HasSubgaussianMGF` for every variance proxy `σ : ℝ≥0`. -/
theorem not_hasSubgaussianMGF_intCast_discreteLaplaceMeasure {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (σ : ℝ≥0) :
    ¬ HasSubgaussianMGF (Int.cast : ℤ → ℝ) σ (discreteLaplaceMeasure p) := by
  intro hsub
  have hint := hsub.integrable_exp_mul (-Real.log (p : ℝ))
  rw [discreteLaplaceMeasure_eq_tauCeti hp1,
    TauCeti.Probability.integrable_exp_mul_intCast_discreteLaplaceMeasure_iff 0 p.2.1 hp1] at hint
  have h1 : (p : ℝ) * Real.exp (-Real.log (p : ℝ)) = 1 := by
    rw [Real.exp_neg, Real.exp_log hp0, mul_inv_cancel₀ hp0.ne']
  linarith [hint.1]

/-! ### 5. Sub-Gamma concentration for weighted DCP and Hermite sums -/

/-- A centered weighted finite-order DCP random variable satisfies `HasTwoSidedSubGammaMGF`
with variance factor `w ^ 2 * σ²` and scale parameter `r * w / 3`. -/
theorem hasTwoSidedSubGammaMGF_mul_sub_of_hasLaw_finiteDCPMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} {lam : ℝ≥0} {α : Fin r → ℝ≥0} {Y : Ω → ℕ}
    (hY : HasLaw Y (finiteDCPMeasure lam α) P) (hα : ∑ k : Fin r, α k = 1)
    (wᵢ : ℝ) {w : ℝ≥0} (hw : |wᵢ| ≤ (w : ℝ)) :
    HasTwoSidedSubGammaMGF (fun ω ↦ wᵢ * ((Y ω : ℝ) - ∫ ω', (Y ω' : ℝ) ∂P))
      (w ^ 2 * (lam * ∑ k : Fin r, ((k.1 : ℝ≥0) + 1) ^ 2 * α k))
      ((r : ℝ≥0) * w / 3) P := by
  let _ := isProbabilityMeasure_finiteDCPMeasure lam hα
  let _ := hY.isProbabilityMeasure
  have hmean : ∫ ω', (Y ω' : ℝ) ∂P = (lam : ℝ) * ∑ k : Fin r, ((k.1 : ℝ) + 1) * (α k : ℝ) := by
    have hc := hY.integral_comp (f := (Nat.cast : ℕ → ℝ)) measurable_from_top.aestronglyMeasurable
    simpa only [Function.comp_def, integral_natCast_finiteDCPMeasure lam hα] using hc
  let X : Ω → ℝ := fun ω ↦ wᵢ * ((Y ω : ℝ) - ∫ ω', (Y ω' : ℝ) ∂P)
  change HasTwoSidedSubGammaMGF X _ _ P
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun t _ ↦ ?_, fun t hct ↦ ?_⟩
  · have hcomp : Integrable (fun ω ↦ Real.exp ((t * wᵢ) * (Y ω : ℝ))) P :=
      hY.integrable_comp (integrable_exp_mul_natCast_finiteDCPMeasure lam α (t * wᵢ))
    have hfun : (fun ω ↦ Real.exp (t * X ω)) =
        fun ω ↦ Real.exp (-(t * wᵢ * ∫ ω', (Y ω' : ℝ) ∂P)) * Real.exp ((t * wᵢ) * (Y ω : ℝ)) := by
      funext ω
      rw [← Real.exp_add]
      congr 1
      dsimp [X]
      ring
    rw [hfun]
    exact hcomp.const_mul _
  · have hmgf_Y :
        mgf (fun ω ↦ (Y ω : ℝ)) P (t * wᵢ) =
          Real.exp ((lam : ℝ) * ∑ k : Fin r,
            (α k : ℝ) * (Real.exp (((k.1 : ℝ) + 1) * (t * wᵢ)) - 1)) := by
      rw [← mgf_natCast_finiteDCPMeasure lam hα (t * wᵢ), mgf, mgf,
        ← hY.integral_comp (f := fun n : ℕ ↦ Real.exp ((t * wᵢ) * (n : ℝ)))
          measurable_from_top.aestronglyMeasurable]
      rfl
    have hmgf_X :
        mgf X P t =
          Real.exp ((lam : ℝ) * ∑ k : Fin r,
            (α k : ℝ) * (Real.exp (((k.1 : ℝ) + 1) * (t * wᵢ)) -
              ((k.1 : ℝ) + 1) * (t * wᵢ) - 1)) := by
      have hfun : (fun ω ↦ Real.exp (t * X ω)) =
          fun ω ↦ Real.exp (-(t * wᵢ * ∫ ω', (Y ω' : ℝ) ∂P)) *
            Real.exp ((t * wᵢ) * (Y ω : ℝ)) := by
        funext ω
        rw [← Real.exp_add]
        congr 1
        dsimp [X]
        ring
      rw [mgf, hfun, integral_const_mul, ← mgf, hmgf_Y, ← Real.exp_add, hmean]
      congr 1
      have hlin : t * wᵢ * ((lam : ℝ) * ∑ k : Fin r, ((k.1 : ℝ) + 1) * (α k : ℝ)) =
          (lam : ℝ) * ∑ k : Fin r, (α k : ℝ) * (((k.1 : ℝ) + 1) * (t * wᵢ)) := by
        rw [mul_left_comm (t * wᵢ) (lam : ℝ), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hlin, ← mul_neg, ← Finset.sum_neg_distrib, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmgf_X]
    refine Real.exp_le_exp.mpr ?_
    have hden_pos : 0 < 1 - (((r : ℝ≥0) * w / 3 : ℝ≥0) : ℝ) * |t| := sub_pos.mpr hct
    have hrwt : (r : ℝ) * (w : ℝ) * |t| < 3 := by
      push_cast at hct
      linarith
    have hterm (k : Fin r) :
        (α k : ℝ) * (Real.exp (((k.1 : ℝ) + 1) * (t * wᵢ)) - ((k.1 : ℝ) + 1) * (t * wᵢ) - 1) ≤
          (α k : ℝ) * (((k.1 : ℝ) + 1) ^ 2 * (w : ℝ) ^ 2 * t ^ 2 /
            (2 * (1 - (((r : ℝ≥0) * w / 3 : ℝ≥0) : ℝ) * |t|))) := by
      have hk_le : (k.1 : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast k.isLt
      have hk_nonneg : 0 ≤ (k.1 : ℝ) + 1 := by positivity
      have habs_arg : |((k.1 : ℝ) + 1) * (t * wᵢ)| ≤ (r : ℝ) * (w : ℝ) * |t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hk_nonneg]
        calc ((k.1 : ℝ) + 1) * (|t| * |wᵢ|)
            ≤ (r : ℝ) * (|t| * (w : ℝ)) := by gcongr
          _ = (r : ℝ) * (w : ℝ) * |t| := by ring
      have hlt3 : |((k.1 : ℝ) + 1) * (t * wᵢ)| < 3 := habs_arg.trans_lt hrwt
      have hexp := exp_sub_sub_one_le_sq_div_two_mul_one_sub hlt3
      have hnum_le :
          (((k.1 : ℝ) + 1) * (t * wᵢ)) ^ 2 ≤ ((k.1 : ℝ) + 1) ^ 2 * (w : ℝ) ^ 2 * t ^ 2 := by
        calc (((k.1 : ℝ) + 1) * (t * wᵢ)) ^ 2
            = ((k.1 : ℝ) + 1) ^ 2 * |wᵢ| ^ 2 * t ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
          _ ≤ ((k.1 : ℝ) + 1) ^ 2 * (w : ℝ) ^ 2 * t ^ 2 := by gcongr
      have hden_le :
          1 - (((r : ℝ≥0) * w / 3 : ℝ≥0) : ℝ) * |t| ≤
            1 - |((k.1 : ℝ) + 1) * (t * wᵢ)| / 3 := by
        push_cast
        linarith
      refine mul_le_mul_of_nonneg_left (hexp.trans ?_) (α k).2
      exact div_le_div₀ (by positivity) hnum_le (by positivity) (by linarith)
    calc (lam : ℝ) * ∑ k : Fin r, (α k : ℝ) *
          (Real.exp (((k.1 : ℝ) + 1) * (t * wᵢ)) - ((k.1 : ℝ) + 1) * (t * wᵢ) - 1)
        ≤ (lam : ℝ) * ∑ k : Fin r, (α k : ℝ) * (((k.1 : ℝ) + 1) ^ 2 * (w : ℝ) ^ 2 * t ^ 2 /
            (2 * (1 - (((r : ℝ≥0) * w / 3 : ℝ≥0) : ℝ) * |t|))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) lam.2
      _ = ((w ^ 2 * (lam * ∑ k : Fin r, ((k.1 : ℝ≥0) + 1) ^ 2 * α k) : ℝ≥0) : ℝ) * t ^ 2 /
            (2 * (1 - (((r : ℝ≥0) * w / 3 : ℝ≥0) : ℝ) * |t|)) := by
          push_cast
          simp only [mul_div_assoc', ← Finset.sum_div]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- General weighted sub-gamma concentration for independent finite-order DCP sums under a uniform
weight bound `|wVec i| ≤ w`. -/
theorem measureReal_abs_sum_sub_ge_le_of_finiteDCP_of_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n r : ℕ} (hr : 1 ≤ r) {Y : Fin n → Ω → ℕ} {lam : Fin n → ℝ≥0} {α : Fin n → Fin r → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (finiteDCPMeasure (lam i) (α i)) P)
    (hα : ∀ i, ∑ k : Fin r, α i k = 1)
    (wVec : Fin n → ℝ) {w : ℝ≥0} (hw_pos : 0 < w) (hw : ∀ i, |wVec i| ≤ (w : ℝ))
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | (w : ℝ) *
        (√(2 * x * ∑ i, (lam i : ℝ) * ∑ k : Fin r, ((k.1 : ℝ) + 1) ^ 2 * (α i k : ℝ)) +
          (r : ℝ) * x / 3) ≤
        |∑ i, wVec i * ((Y i ω : ℝ) -
          (lam i : ℝ) * ∑ k : Fin r, ((k.1 : ℝ) + 1) * (α i k : ℝ))|} ≤
      2 * Real.exp (-x) := by
  let _ := h_indep.isProbabilityMeasure
  let μ : Fin n → ℝ := fun i ↦ (lam i : ℝ) * ∑ k : Fin r, ((k.1 : ℝ) + 1) * (α i k : ℝ)
  let σSq : Fin n → ℝ≥0 := fun i ↦ lam i * ∑ k : Fin r, ((k.1 : ℝ≥0) + 1) ^ 2 * α i k
  let X : Fin n → Ω → ℝ := fun i ω ↦ wVec i * ((Y i ω : ℝ) - μ i)
  have hX_indep : iIndepFun X P :=
    h_indep.comp (fun i y ↦ wVec i * ((y : ℝ) - μ i)) (fun _ ↦ measurable_from_top)
  have hX_sg (i : Fin n) :
      HasTwoSidedSubGammaMGF (X i) (w ^ 2 * σSq i) ((r : ℝ≥0) * w / 3) P := by
    have hmean : ∫ ω', (Y i ω' : ℝ) ∂P = μ i := by
      let _ := isProbabilityMeasure_finiteDCPMeasure (lam i) (hα i)
      have hc := (hY i).integral_comp (f := (Nat.cast : ℕ → ℝ))
        measurable_from_top.aestronglyMeasurable
      simpa only [Function.comp_def, integral_natCast_finiteDCPMeasure (lam i) (hα i)] using hc
    simpa only [X, ← hmean] using
      hasTwoSidedSubGammaMGF_mul_sub_of_hasLaw_finiteDCPMeasure (hY i) (hα i) (wVec i) (hw i)
  have hsum_sg :
      HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i, X i ω) (w ^ 2 * ∑ i, σSq i)
        ((r : ℝ≥0) * w / 3) P := by
    have h := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hX_indep (s := Finset.univ)
      (fun i _ ↦ hX_sg i)
    rw [← Finset.mul_sum] at h
    exact h.mono le_rfl (Finset.sup_le fun _ _ ↦ le_rfl)
  have hc_pos : 0 < (r : ℝ≥0) * w / 3 := by
    have hr0 : (0 : ℝ≥0) < r := Nat.cast_pos.mpr hr
    positivity
  have htail := hsum_sg.measureReal_abs_ge_quantile_le (Or.inr hc_pos) hx
  have hq :
      √(2 * ((w ^ 2 * ∑ i, σSq i : ℝ≥0) : ℝ) * x) + (((r : ℝ≥0) * w / 3 : ℝ≥0) : ℝ) * x =
        (w : ℝ) * (√(2 * x * ∑ i, (lam i : ℝ) * ∑ k : Fin r, ((k.1 : ℝ) + 1) ^ 2 * (α i k : ℝ)) +
          (r : ℝ) * x / 3) := by
    have hσ : (∑ i, (σSq i : ℝ)) =
        ∑ i, (lam i : ℝ) * ∑ k : Fin r, ((k.1 : ℝ) + 1) ^ 2 * (α i k : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [σSq]
      push_cast
      rfl
    have hsqrt : √((w : ℝ) ^ 2) = (w : ℝ) := Real.sqrt_sq w.2
    push_cast [hσ]
    rw [show 2 * ((w : ℝ) ^ 2 * ∑ i, (lam i : ℝ) *
          ∑ k : Fin r, ((k.1 : ℝ) + 1) ^ 2 * (α i k : ℝ)) * x =
        (w : ℝ) ^ 2 * (2 * x * ∑ i, (lam i : ℝ) *
          ∑ k : Fin r, ((k.1 : ℝ) + 1) ^ 2 * (α i k : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg (w : ℝ)), hsqrt]
    ring
  simpa only [hq, X, μ] using htail

/-- **Weighted sum concentration for independent finite-order DCP variables**: with
`w = max_i |wVec i| > 0`, the weighted centered sum satisfies two-sided sub-gamma concentration. -/
theorem measureReal_abs_sum_sub_ge_le_of_finiteDCP
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n r : ℕ} {Y : Fin n → Ω → ℕ} {lam : Fin n → ℝ≥0} {α : Fin n → Fin r → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (finiteDCPMeasure (lam i) (α i)) P)
    (hα : ∀ i, ∑ k : Fin r, α i k = 1)
    (wVec : Fin n → ℝ)
    (hw : 0 < Finset.univ.sup fun i ↦ ‖wVec i‖₊)
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ((Finset.univ.sup fun i ↦ ‖wVec i‖₊ : ℝ≥0) : ℝ) *
        (√(2 * x * ∑ i, (lam i : ℝ) * ∑ k : Fin r, ((k.1 : ℝ) + 1) ^ 2 * (α i k : ℝ)) +
          (r : ℝ) * x / 3) ≤
        |∑ i, wVec i * ((Y i ω : ℝ) -
          (lam i : ℝ) * ∑ k : Fin r, ((k.1 : ℝ) + 1) * (α i k : ℝ))|} ≤
      2 * Real.exp (-x) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hw
  obtain ⟨i₀, _⟩ := hne
  have hr : 1 ≤ r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    subst h0
    have h := hα i₀
    simp at h
  exact measureReal_abs_sum_sub_ge_le_of_finiteDCP_of_le hr h_indep hY hα wVec hw
    (fun i ↦ by
      simpa only [Real.norm_eq_abs, coe_nnNorm] using
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖wVec j‖₊) (Finset.mem_univ i)))
    hx

/-- **Hermite i.i.d. empirical-mean concentration**: for `n ≥ 1` independent random variables
distributed as `hermiteMeasure lam a₁ a₂` (without requiring `a₁ + a₂ = 1`), the sample average
concentrates around `lam * (a₁ + 2 * a₂)` with sub-gamma tail `2 * exp (-x)`. -/
theorem measureReal_abs_inv_mul_sum_sub_ge_le_of_hermite
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → ℕ} {lam a₁ a₂ : ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (hermiteMeasure lam a₁ a₂) P)
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | √(2 * x * (lam : ℝ) * ((a₁ : ℝ) + 4 * (a₂ : ℝ)) / (n : ℝ)) +
        2 * x / (3 * (n : ℝ)) ≤
        |(n : ℝ)⁻¹ * ∑ i, (Y i ω : ℝ) - (lam : ℝ) * ((a₁ : ℝ) + 2 * (a₂ : ℝ))|} ≤
      2 * Real.exp (-x) := by
  let _ := h_indep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  by_cases ha0 : a₁ + a₂ = 0
  · have ha1 : a₁ = 0 := by
      have : a₁ ≤ a₁ + a₂ := le_self_add
      exact le_antisymm (this.trans_eq ha0) bot_le
    have ha2 : a₂ = 0 := by
      have : a₂ ≤ a₁ + a₂ := le_add_self
      exact le_antisymm (this.trans_eq ha0) bot_le
    subst ha1; subst ha2
    have hdirac : hermiteMeasure lam 0 0 = Measure.dirac 0 := by
      rw [hermiteMeasure_def, mul_zero, TauCeti.Probability.poissonMeasure_zero,
        Measure.dirac_prod_dirac, Measure.map_dirac' (by fun_prop)]
      simp
    have hae : ∀ᵐ ω ∂P, ∀ i : Fin n, Y i ω = 0 := by
      rw [ae_all_iff]
      intro i
      exact (hdirac ▸ hY i).ae_eq_of_dirac
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp only [mul_zero, zero_mul, zero_div, Real.sqrt_zero, add_zero, neg_zero, Real.exp_zero,
        mul_one]
      exact measureReal_le_one.trans (by norm_num)
    · have hnull :
          P.real {ω | √(2 * x * (lam : ℝ) * ((0 : ℝ≥0) + 4 * (0 : ℝ≥0)) / (n : ℝ)) +
              2 * x / (3 * (n : ℝ)) ≤
              |(n : ℝ)⁻¹ * ∑ i, (Y i ω : ℝ) - (lam : ℝ) * ((0 : ℝ≥0) + 2 * (0 : ℝ≥0))|} = 0 := by
        rw [measureReal_eq_zero_iff]
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
        simp only [Set.mem_ofPred_eq, NNReal.coe_zero, mul_zero, add_zero, zero_div, Real.sqrt_zero,
          zero_add, sub_zero] at hω ⊢
        by_contra hzero
        simp only [hzero, Nat.cast_zero, Finset.sum_const_zero, mul_zero, abs_zero] at hω
        linarith [show 0 < 2 * x / (3 * (n : ℝ)) by positivity]
      rw [hnull]
      positivity
  · let s : ℝ≥0 := a₁ + a₂
    let α : Fin 2 → ℝ≥0 := ![a₁ / s, a₂ / s]
    have hα : ∑ k : Fin 2, α k = 1 := by
      simp only [α, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← add_div, div_self ha0]
    have hHerm : hermiteMeasure lam a₁ a₂ = finiteDCPMeasure (lam * s) α := by
      have hlam1 : lam * a₁ = (lam * s) * (a₁ / s) := by
        rw [mul_assoc, mul_div_cancel₀ _ ha0]
      have hlam2 : lam * a₂ = (lam * s) * (a₂ / s) := by
        rw [mul_assoc, mul_div_cancel₀ _ ha0]
      rw [← hermiteMeasure_eq_finiteDCPMeasure (lam * s) (a₁ := a₁ / s) (a₂ := a₂ / s)
        (by rw [← add_div, div_self ha0])]
      rw [hermiteMeasure_def, hermiteMeasure_def, hlam1, hlam2]
    have hY' (i : Fin n) : HasLaw (Y i) (finiteDCPMeasure (lam * s) α) P :=
      hHerm ▸ hY i
    have hconc := measureReal_abs_sum_sub_ge_le_of_finiteDCP_of_le (r := 2) (by norm_num)
      h_indep hY' (fun _ ↦ hα) (fun _ ↦ (n : ℝ)⁻¹) (w := ((n : ℝ≥0)⁻¹))
      (by positivity) (fun _ ↦ by simp [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]) hx
    have hμ :
        ((lam * s : ℝ≥0) : ℝ) * ∑ k : Fin 2, ((k.1 : ℝ) + 1) * (α k : ℝ) =
          (lam : ℝ) * ((a₁ : ℝ) + 2 * (a₂ : ℝ)) := by
      simp only [α, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_zero, Fin.val_one]
      push_cast [s]
      have hs_ne : (a₁ : ℝ) + (a₂ : ℝ) ≠ 0 := by exact_mod_cast ha0
      field_simp
      ring
    have hσ :
        ∑ _ : Fin n, ((lam * s : ℝ≥0) : ℝ) * ∑ k : Fin 2, ((k.1 : ℝ) + 1) ^ 2 * (α k : ℝ) =
          (n : ℝ) * ((lam : ℝ) * ((a₁ : ℝ) + 4 * (a₂ : ℝ))) := by
      simp only [α, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_zero, Fin.val_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast [s]
      have hs_ne : (a₁ : ℝ) + (a₂ : ℝ) ≠ 0 := by exact_mod_cast ha0
      field_simp
      ring
    have hleft :
        (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
            (√(2 * x * ∑ _ : Fin n,
                ((lam * s : ℝ≥0) : ℝ) * ∑ k : Fin 2, ((k.1 : ℝ) + 1) ^ 2 * (α k : ℝ)) +
              ((2 : ℕ) : ℝ) * x / 3) =
          √(2 * x * (lam : ℝ) * ((a₁ : ℝ) + 4 * (a₂ : ℝ)) / (n : ℝ)) + 2 * x / (3 * (n : ℝ)) := by
      rw [hσ]
      push_cast
      have hsq :
          (n : ℝ)⁻¹ * √(2 * x * ((n : ℝ) * ((lam : ℝ) * ((a₁ : ℝ) + 4 * (a₂ : ℝ))))) =
            √(2 * x * (lam : ℝ) * ((a₁ : ℝ) + 4 * (a₂ : ℝ)) / (n : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ)⁻¹), ← Real.sqrt_mul (sq_nonneg _)]
        congr 1
        field_simp
      rw [mul_add, hsq]
      congr 1
      ring
    have hsum_eq (ω : Ω) :
        ∑ i : Fin n, (n : ℝ)⁻¹ * ((Y i ω : ℝ) -
            ((lam * s : ℝ≥0) : ℝ) * ∑ k : Fin 2, ((k.1 : ℝ) + 1) * (α k : ℝ)) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i ω : ℝ) - (lam : ℝ) * ((a₁ : ℝ) + 2 * (a₂ : ℝ)) := by
      simp_rw [hμ]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub]
      congr 1
      field_simp
    simpa only [hleft, hsum_eq] using hconc

/-! ### 6. Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for Hermite sub-gamma concentration at `hermiteMeasure 2 (4 / 5) (1 / 5)`
with mean `12 / 5` and variance `16 / 5`. -/
theorem hermite_subGamma_concentration_witness {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    let P : Measure (Fin n → ℕ) := Measure.pi fun _ ↦ hermiteMeasure 2 (4 / 5) (1 / 5)
    P.real {ω | √(32 * x / (5 * (n : ℝ))) + 2 * x / (3 * (n : ℝ)) ≤
        |(n : ℝ)⁻¹ * ∑ i, (ω i : ℝ) - 12 / 5|} ≤
      2 * Real.exp (-x) := by
  intro P
  have hindep : iIndepFun (fun i (ω : Fin n → ℕ) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
  have hlaw (i : Fin n) : HasLaw (fun ω : Fin n → ℕ ↦ ω i) (hermiteMeasure 2 (4 / 5) (1 / 5)) P :=
    (measurePreserving_eval (fun _ : Fin n ↦ hermiteMeasure 2 (4 / 5) (1 / 5)) i).hasLaw
  have hconc := measureReal_abs_inv_mul_sum_sub_ge_le_of_hermite hn hindep hlaw hx
  have hmean :
      ((2 : ℝ≥0) : ℝ) * (((4 / 5 : ℝ≥0) : ℝ) + 2 * ((1 / 5 : ℝ≥0) : ℝ)) = 12 / 5 := by
    push_cast; norm_num
  have hvar :
      2 * x * ((2 : ℝ≥0) : ℝ) * (((4 / 5 : ℝ≥0) : ℝ) + 4 * ((1 / 5 : ℝ≥0) : ℝ)) / (n : ℝ) =
        32 * x / (5 * (n : ℝ)) := by
    push_cast; ring
  simpa only [hmean, hvar] using hconc

/-- Sharpness witness: `hermiteMeasure 2 (4 / 5) (1 / 5)` has strictly positive variance `16 / 5`
and fails `HasSubgaussianMGF` for every variance proxy `σ : ℝ≥0`. -/
theorem not_hasSubgaussianMGF_hermiteMeasure_witness (σ : ℝ≥0) :
    ¬ HasSubgaussianMGF (fun k : ℕ ↦ (k : ℝ) - 12 / 5) σ (hermiteMeasure 2 (4 / 5) (1 / 5)) := by
  intro hsub
  have hmgf (t : ℝ) :
      mgf (fun k : ℕ ↦ (k : ℝ) - 12 / 5) (hermiteMeasure 2 (4 / 5) (1 / 5)) t =
        Real.exp (2 * ((4 / 5 : ℝ) * (Real.exp t - 1) +
          (1 / 5 : ℝ) * (Real.exp (2 * t) - 1)) - (12 / 5 : ℝ) * t) := by
    rw [show (fun k : ℕ ↦ (k : ℝ) - 12 / 5) = fun k : ℕ ↦ (k : ℝ) + (-(12 / 5 : ℝ)) by
        funext k; ring,
      mgf_add_const, ← mgf_id_map measurable_from_top.aemeasurable, mgf_map_cast_hermiteMeasure]
    push_cast
    rw [← Real.exp_add]
    congr 1
    ring
  have hσ0 : (0 : ℝ) ≤ (σ : ℝ) := σ.2
  let t : ℝ := 10 + (σ : ℝ)
  have ht : 10 ≤ t := by dsimp [t]; linarith
  have hbound := hsub.mgf_le t
  rw [hmgf t] at hbound
  have hle := Real.exp_le_exp.mp hbound
  have hexp2t : (2 * t) ^ 3 / 6 ≤ Real.exp (2 * t) := by
    have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * t) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hs
    have h3! : (3 ! : ℝ) = 6 := by norm_num
    rw [h3!] at hs
    linarith [show 0 ≤ 1 + 2 * t + (2 * t) ^ 2 / 2 by positivity]
  have hexp_t : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
  have hbig :
      (σ : ℝ) * t ^ 2 / 2 <
        2 * ((4 / 5 : ℝ) * (Real.exp t - 1) + (1 / 5 : ℝ) * (Real.exp (2 * t) - 1)) -
          (12 / 5 : ℝ) * t := by
    have hdiff : 0 < t ^ 3 / 30 + 5 * t ^ 2 - 12 / 5 * t - 2 / 5 := by nlinarith
    have hσ_le : (σ : ℝ) ≤ t - 10 := by dsimp [t]; linarith
    have h1 : (σ : ℝ) * t ^ 2 / 2 ≤ (t - 10) * t ^ 2 / 2 := by gcongr
    nlinarith
  linarith

/-- Non-vacuity and strict separation witness for `discreteLaplaceMeasure ⟨1 / 2, _⟩`:
it is a probability measure on `ℤ` with PMF `(1 / 3) * (1 / 2) ^ |k|`, mean `0`, variance `4`,
two-sided sub-gamma parameters `(4, 2)`, and fails `HasSubgaussianMGF` for every `σ : ℝ≥0`. -/
theorem discreteLaplace_half_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    IsProbabilityMeasure (discreteLaplaceMeasure p) ∧
      (∀ k : ℤ, (discreteLaplaceMeasure p).real {k} = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k.natAbs) ∧
      ∫ k : ℤ, (k : ℝ) ∂discreteLaplaceMeasure p = 0 ∧
      variance (fun k : ℤ ↦ (k : ℝ)) (discreteLaplaceMeasure p) = 4 ∧
      HasTwoSidedSubGammaMGF (Int.cast : ℤ → ℝ) 4 2 (discreteLaplaceMeasure p) ∧
      ∀ σ : ℝ≥0, ¬ HasSubgaussianMGF (Int.cast : ℤ → ℝ) σ (discreteLaplaceMeasure p) := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp0 : (0 : ℝ) < (p : ℝ) := by dsimp [p]; norm_num
  have hp1 : (p : ℝ) < 1 := by dsimp [p]; norm_num
  refine ⟨inferInstance, fun k ↦ ?_, integral_intCast_discreteLaplaceMeasure p, ?_, ?_,
    fun σ ↦ not_hasSubgaussianMGF_intCast_discreteLaplaceMeasure hp0 hp1 σ⟩
  · rw [discreteLaplaceMeasure_real_singleton hp1 k]
    dsimp [p]
    norm_num
  · rw [variance_intCast_discreteLaplaceMeasure hp1]
    dsimp [p]
    norm_num
  · have hsg := hasTwoSidedSubGammaMGF_intCast_discreteLaplaceMeasure hp1
    have hv : Real.toNNReal (2 * (p : ℝ) / (1 - (p : ℝ)) ^ 2) = 4 := by
      ext; dsimp [p]; norm_num
    have hc : Real.toNNReal (1 - (p : ℝ))⁻¹ = 2 := by
      ext; dsimp [p]; norm_num
    simpa only [hv, hc] using hsg

/-- Sharpness witness for `isProbabilityMeasure_finiteDCPJumpMeasure`: when `∑ k, α k ≠ 1`,
`finiteDCPJumpMeasure α` need not be a probability measure. -/
theorem not_isProbabilityMeasure_finiteDCPJumpMeasure_witness :
    ¬ IsProbabilityMeasure (finiteDCPJumpMeasure ![((1 / 2 : ℝ≥0)), (1 / 4 : ℝ≥0)]) := by
  intro hprob
  have h := hprob.measure_univ
  rw [finiteDCPJumpMeasure_univ] at h
  have hsum : ∑ k : Fin 2, ![(1 / 2 : ℝ≥0), (1 / 4 : ℝ≥0)] k = 3 / 4 := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hsum] at h
  have hreal := congrArg ENNReal.toReal h
  norm_num at hreal

/-- Sharpness witness for the `p < 1` guard on `discreteLaplaceMeasure_real_singleton`:
at the totalized boundary `p = 1`, `(discreteLaplaceMeasure 1).real {0} = 1`, whereas the
formula `((1 - p) / (1 + p)) * p ^ 0` evaluates to `0`. -/
theorem discreteLaplaceMeasure_one_singleton_zero_ne :
    (discreteLaplaceMeasure 1).real {0} ≠
      ((1 - ((1 : unitInterval) : ℝ)) / (1 + ((1 : unitInterval) : ℝ))) *
        ((1 : unitInterval) : ℝ) ^ (0 : ℤ).natAbs := by
  simp

end ProbabilityTheory

end
