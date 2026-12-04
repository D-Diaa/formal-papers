module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ScaleFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Strict

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Branching Mechanisms for Continuous-State Branching Processes

This module develops the analytic foundations of Lévy–Khintchine branching mechanisms for
continuous-state branching processes (CSBPs) under standard Lean axioms.

## Main definitions

- `ProbabilityTheory.BranchingMechanism`: a Lévy–Khintchine branching mechanism specified by a
  linear drift $\alpha \in \mathbb{R}$, a Gaussian diffusion coefficient $\beta \ge 0$, and a
  spectrally positive Lévy measure $\pi$ on $(0, \infty)$.
- `ProbabilityTheory.BranchingMechanism.feller`, `ProbabilityTheory.BranchingMechanism.linear`:
  Feller diffusion and pure linear drift constructors.
- `ProbabilityTheory.BranchingMechanism.jumpIntegrand`,
  `ProbabilityTheory.BranchingMechanism.eval`: the jump kernel
  $e^{-\lambda r} - 1 + \lambda \min(r, 1)$ and the branching mechanism evaluation
  $\psi(\lambda) = -\alpha \lambda + \beta \lambda^2 + \int_{(0, \infty)}
  (e^{-\lambda r} - 1 + \lambda \min(r, 1))\,\pi(\mathrm{d}r)$.
- `ProbabilityTheory.BranchingMechanism.evalDeriv`,
  `ProbabilityTheory.BranchingMechanism.evalDeriv2`: first and second derivatives of $\psi$ on
  $(0, \infty)$.
- `ProbabilityTheory.BranchingMechanism.IsNonlinear`: condition $\beta > 0 \lor \pi \ne 0$.
- `ProbabilityTheory.BranchingMechanism.largestRoot`: right-most root $\theta = \Phi(0)$ of $\psi$.
- `ProbabilityTheory.BranchingMechanism.greyIntegral`,
  `ProbabilityTheory.BranchingMechanism.IsGreyExtinguishing`: Grey's integral
  $\int_a^\infty \psi(u)^{-1}\,\mathrm{d}u$ and the extinction criterion.

## Main results

- Continuity of $\psi$ on $[0, \infty)$, $C^2$ regularity on $(0, \infty)$, convexity on
  $[0, \infty)$, and strict convexity when $\psi$ is nonlinear.
- Characterization $\lim_{\lambda \to \infty} \psi(\lambda) = \infty \iff \exists \lambda > 0,\,
  \psi(\lambda) > 0$, positivity of $\psi'(\theta)$ when $\theta > 0$, cutoff independence of
  Grey's integral, and its equivalence with Bochner integrability of $\psi^{-1}$ on $(a, \infty)$.

## Source correspondence

- Standard textbook references: A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*
  (2nd ed., Springer, 2014, Ch. 12); K. Sato, *Lévy Processes and Infinitely Divisible
  Distributions* (Cambridge, 1999); Z. Li, *Measure-Valued Branching Markov Processes*
  (Springer, 2011, Ch. 3).
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Branching Mechanism Structure -/

/-- A Lévy–Khintchine branching mechanism for a continuous-state branching process,
consisting of a linear drift $\alpha \in \mathbb{R}$, a Gaussian diffusion coefficient
$\beta \ge 0$, and a spectrally positive Lévy measure $\pi$ supported on $(0, \infty)$. -/
@[ext]
structure BranchingMechanism where
  /-- Linear drift parameter $\alpha \in \mathbb{R}$. -/
  drift : ℝ
  /-- Gaussian (Feller diffusion) coefficient $\beta \ge 0$. -/
  diffusion : ℝ
  /-- Nonnegativity of the Gaussian diffusion coefficient. -/
  diffusion_nonneg : 0 ≤ diffusion
  /-- Spectrally positive Lévy measure $\pi$ on $(0, \infty)$. -/
  levyMeasure : Measure ℝ
  /-- Proof that `levyMeasure` is a spectrally positive Lévy measure. -/
  isSpectrallyPositive : IsSpectrallyPositiveLevyMeasure levyMeasure

namespace BranchingMechanism

private theorem isSpectrallyPositiveLevyMeasure_zero :
    IsSpectrallyPositiveLevyMeasure (0 : Measure ℝ) := by
  rw [isSpectrallyPositiveLevyMeasure_iff, isLevyMeasure_iff]
  simp

/-- Feller diffusion branching mechanism with drift `α`, diffusion `β ≥ 0`, and zero Lévy
measure. -/
def feller (α β : ℝ) (hβ : 0 ≤ β) : BranchingMechanism where
  drift := α
  diffusion := β
  diffusion_nonneg := hβ
  levyMeasure := 0
  isSpectrallyPositive := isSpectrallyPositiveLevyMeasure_zero

/-- Pure linear branching mechanism with drift `α`, zero diffusion, and zero Lévy measure. -/
def linear (α : ℝ) : BranchingMechanism :=
  feller α 0 le_rfl

@[simp, grind =]
theorem feller_drift (α β : ℝ) (hβ : 0 ≤ β) : (feller α β hβ).drift = α := by rfl

@[simp, grind =]
theorem feller_diffusion (α β : ℝ) (hβ : 0 ≤ β) : (feller α β hβ).diffusion = β := by rfl

@[simp, grind =]
theorem feller_levyMeasure (α β : ℝ) (hβ : 0 ≤ β) : (feller α β hβ).levyMeasure = 0 := by rfl

@[simp, grind =]
theorem linear_drift (α : ℝ) : (linear α).drift = α := by rfl

@[simp, grind =]
theorem linear_diffusion (α : ℝ) : (linear α).diffusion = 0 := by rfl

@[simp, grind =]
theorem linear_levyMeasure (α : ℝ) : (linear α).levyMeasure = 0 := by rfl

/-! ### 2. Jump Kernel and Lévy–Khintchine Evaluation -/

/-- Jump integrand $e^{-\lambda r} - 1 + \lambda \min(r, 1)$ in the Lévy–Khintchine
representation of a branching mechanism. -/
def jumpIntegrand (lam r : ℝ) : ℝ :=
  Real.exp (-lam * r) - 1 + lam * min r 1

theorem jumpIntegrand_def (lam r : ℝ) :
    jumpIntegrand lam r = Real.exp (-lam * r) - 1 + lam * min r 1 := by rfl

@[simp, grind =]
theorem jumpIntegrand_zero_left (r : ℝ) : jumpIntegrand 0 r = 0 := by
  simp [jumpIntegrand_def]

@[simp, grind =]
theorem jumpIntegrand_zero_right (lam : ℝ) : jumpIntegrand lam 0 = 0 := by
  simp [jumpIntegrand_def]

private theorem exp_neg_sub_one_add_nonneg {x : ℝ} : 0 ≤ Real.exp (-x) - 1 + x := by
  have h := Real.add_one_le_exp (-x)
  linarith

private theorem exp_neg_sub_one_add_le_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - 1 + x ≤ x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t + Real.exp (-t) - 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have hc := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using hc
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - 1 + s) (-Real.exp (-t) + 1) t :=
      (h2.sub_const 1).add (hasDerivAt_id t)
    convert h1.sub h3 using 1
    ring
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    · exact (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
    · intro t _
      rw [(hg_deriv t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h0x : g 0 ≤ g x := hmono self_mem_Ici hx hx
  simp only [g, neg_zero, Real.exp_zero, sq, mul_zero, zero_div, sub_self, add_zero] at h0x
  linarith

private theorem sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Uniform domination bound for `jumpIntegrand` on `[0, ∞) × (0, ∞)`. -/
theorem abs_jumpIntegrand_le {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 < r) :
    |jumpIntegrand lam r| ≤ (1 + lam + lam ^ 2 / 2) * min (r ^ 2) 1 := by
  rw [jumpIntegrand_def]
  by_cases hr1 : r ≤ 1
  · have hminr : min r 1 = r := min_eq_left hr1
    have hminr2 : min (r ^ 2) 1 = r ^ 2 := min_eq_left (by nlinarith)
    rw [hminr, hminr2]
    have hnn : 0 ≤ Real.exp (-(lam * r)) - 1 + lam * r := exp_neg_sub_one_add_nonneg
    have hup : Real.exp (-(lam * r)) - 1 + lam * r ≤ (lam * r) ^ 2 / 2 :=
      exp_neg_sub_one_add_le_sq_div_two (mul_nonneg hlam hr.le)
    have heq : Real.exp (-lam * r) - 1 + lam * r = Real.exp (-(lam * r)) - 1 + lam * r := by
      ring_nf
    rw [heq, abs_of_nonneg hnn]
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    nlinarith
  · push Not at hr1
    have hminr : min r 1 = 1 := min_eq_right hr1.le
    have hminr2 : min (r ^ 2) 1 = 1 := min_eq_right (by nlinarith)
    rw [hminr, hminr2, mul_one, mul_one]
    have hexp_pos : 0 < Real.exp (-lam * r) := Real.exp_pos _
    have hexp_le : Real.exp (-lam * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have habs : |Real.exp (-lam * r) - 1 + lam| ≤ |Real.exp (-lam * r) - 1| + |lam| :=
      abs_add_le _ _
    have h1 : |Real.exp (-lam * r) - 1| ≤ 1 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [abs_of_nonneg hlam] at habs
    nlinarith [sq_nonneg lam]

private theorem jumpIntegrand_ge_neg_min_sq {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 < r) :
    -min (r ^ 2) 1 ≤ jumpIntegrand lam r := by
  rw [jumpIntegrand_def]
  by_cases hr1 : r ≤ 1
  · rw [min_eq_left hr1, min_eq_left (by nlinarith : r ^ 2 ≤ 1)]
    have hnn : 0 ≤ Real.exp (-(lam * r)) - 1 + lam * r := exp_neg_sub_one_add_nonneg
    have heq : Real.exp (-lam * r) - 1 + lam * r = Real.exp (-(lam * r)) - 1 + lam * r := by
      ring_nf
    rw [heq]
    nlinarith [sq_nonneg r]
  · push Not at hr1
    rw [min_eq_right hr1.le, min_eq_right (by nlinarith : 1 ≤ r ^ 2), mul_one]
    linarith [Real.exp_pos (-lam * r)]

private theorem integrableOn_min_sq_one (bm : BranchingMechanism) :
    IntegrableOn (fun r : ℝ ↦ min (r ^ 2) 1) (Ioi 0) bm.levyMeasure := by
  have hlevy : IsLevyMeasure bm.levyMeasure :=
    (isSpectrallyPositiveLevyMeasure_iff.mp bm.isSpectrallyPositive).1
  have hfin : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂bm.levyMeasure < ∞ :=
    (isLevyMeasure_iff.mp hlevy).2
  have hcont : Continuous (fun r : ℝ ↦ min (r ^ 2) 1) :=
    (continuous_pow 2).min continuous_const
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hle : ∫⁻ r in Ioi (0 : ℝ), ‖min (r ^ 2) 1‖ₑ ∂bm.levyMeasure ≤
      ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂bm.levyMeasure := by
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    congr 1 with r
    have hnn : 0 ≤ min (r ^ 2) 1 := le_min (sq_nonneg r) zero_le_one
    rw [Real.eNorm_eq_ofReal hnn, Real.norm_eq_abs, sq_abs]
  exact hle.trans_lt hfin

/-- The jump kernel `jumpIntegrand lam` is integrable on `(0, ∞)` with respect to `bm.levyMeasure`
for every `lam ≥ 0`. -/
theorem integrableOn_jumpIntegrand (bm : BranchingMechanism) {lam : ℝ} (hlam : 0 ≤ lam) :
    IntegrableOn (jumpIntegrand lam) (Ioi 0) bm.levyMeasure := by
  refine ((bm.integrableOn_min_sq_one).const_mul (1 + lam + lam ^ 2 / 2)).mono' ?_ ?_
  · have hcont : Continuous (jumpIntegrand lam) := by
      have : jumpIntegrand lam = fun r ↦ Real.exp (-lam * r) - 1 + lam * min r 1 :=
        funext (jumpIntegrand_def lam)
      rw [this]
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs]
    exact abs_jumpIntegrand_le hlam hr

/-- Evaluation of the branching mechanism $\psi(\lambda) = -\alpha \lambda + \beta \lambda^2 +
\int_{(0, \infty)} (e^{-\lambda r} - 1 + \lambda \min(r, 1))\,\pi(\mathrm{d}r)$. -/
def eval (bm : BranchingMechanism) (lam : ℝ) : ℝ :=
  -bm.drift * lam + bm.diffusion * lam ^ 2 +
    ∫ r in Set.Ioi (0 : ℝ), jumpIntegrand lam r ∂bm.levyMeasure

theorem eval_def (bm : BranchingMechanism) (lam : ℝ) :
    bm.eval lam = -bm.drift * lam + bm.diffusion * lam ^ 2 +
      ∫ r in Set.Ioi (0 : ℝ), jumpIntegrand lam r ∂bm.levyMeasure := by rfl

@[simp, grind =]
theorem eval_zero (bm : BranchingMechanism) : bm.eval 0 = 0 := by
  simp [eval_def]

@[simp, grind =]
theorem eval_feller (α β : ℝ) (hβ : 0 ≤ β) (lam : ℝ) :
    (feller α β hβ).eval lam = -α * lam + β * lam ^ 2 := by
  simp [eval_def]

@[simp, grind =]
theorem eval_linear (α lam : ℝ) : (linear α).eval lam = -α * lam := by
  simp [eval_def]

/-- The branching mechanism evaluation $\psi$ is continuous on $[0, \infty)$. -/
theorem continuousOn_eval (bm : BranchingMechanism) : ContinuousOn bm.eval (Ici 0) := by
  intro lam₀ hlam₀
  have hpoly : ContinuousWithinAt (fun lam : ℝ ↦ -bm.drift * lam + bm.diffusion * lam ^ 2)
      (Ici 0) lam₀ := by
    fun_prop
  have hint : ContinuousWithinAt
      (fun lam : ℝ ↦ ∫ r in Ioi (0 : ℝ), jumpIntegrand lam r ∂bm.levyMeasure) (Ici 0) lam₀ := by
    let M : ℝ := lam₀ + 1
    let C : ℝ := 1 + M + M ^ 2 / 2
    refine continuousWithinAt_of_dominated
      (bound := fun r : ℝ ↦ C * min (r ^ 2) 1) ?_ ?_
      ((bm.integrableOn_min_sq_one).const_mul C) ?_
    · refine Filter.Eventually.of_forall fun lam ↦ ?_
      have hcont : Continuous (jumpIntegrand lam) := by
        have : jumpIntegrand lam = fun r ↦ Real.exp (-lam * r) - 1 + lam * min r 1 :=
          funext (jumpIntegrand_def lam)
        rw [this]
        fun_prop
      exact hcont.aestronglyMeasurable
    · have hmem : Ico (0 : ℝ) M ∈ 𝓝[Ici 0] lam₀ := by
        rw [← Ici_inter_Iio]
        exact inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by dsimp [M]; linarith))
      filter_upwards [hmem] with lam hlam
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_eq_abs]
      refine (abs_jumpIntegrand_le hlam.1 hr).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (le_min (sq_nonneg r) zero_le_one)
      have hlamM : lam ≤ M := hlam.2.le
      dsimp [C]
      nlinarith [hlam.1]
    · filter_upwards with r
      have hcont : Continuous (fun lam : ℝ ↦ jumpIntegrand lam r) := by
        have : (fun lam : ℝ ↦ jumpIntegrand lam r) =
            fun lam ↦ Real.exp (-lam * r) - 1 + lam * min r 1 :=
          funext fun lam ↦ jumpIntegrand_def lam r
        rw [this]
        fun_prop
      exact hcont.continuousWithinAt
  have heq : bm.eval = (fun lam : ℝ ↦ -bm.drift * lam + bm.diffusion * lam ^ 2) +
      (fun lam : ℝ ↦ ∫ r in Ioi (0 : ℝ), jumpIntegrand lam r ∂bm.levyMeasure) :=
    funext bm.eval_def
  rw [heq]
  exact hpoly.add hint

/-! ### 3. Smoothness ($C^2$ on $(0, \infty)$), Convexity, and Strict Convexity -/

/-- First derivative $\psi'(\lambda) = -\alpha + 2\beta \lambda +
\int_{(0, \infty)} (\min(r, 1) - r e^{-\lambda r})\,\pi(\mathrm{d}r)$ for $\lambda > 0$. -/
def evalDeriv (bm : BranchingMechanism) (lam : ℝ) : ℝ :=
  -bm.drift + 2 * bm.diffusion * lam +
    ∫ r in Set.Ioi (0 : ℝ), (min r 1 - r * Real.exp (-lam * r)) ∂bm.levyMeasure

theorem evalDeriv_def (bm : BranchingMechanism) (lam : ℝ) :
    bm.evalDeriv lam = -bm.drift + 2 * bm.diffusion * lam +
      ∫ r in Set.Ioi (0 : ℝ), (min r 1 - r * Real.exp (-lam * r)) ∂bm.levyMeasure := by rfl

/-- Second derivative $\psi''(\lambda) = 2\beta +
\int_{(0, \infty)} r^2 e^{-\lambda r}\,\pi(\mathrm{d}r)$ for $\lambda > 0$. -/
def evalDeriv2 (bm : BranchingMechanism) (lam : ℝ) : ℝ :=
  2 * bm.diffusion +
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-lam * r) ∂bm.levyMeasure

theorem evalDeriv2_def (bm : BranchingMechanism) (lam : ℝ) :
    bm.evalDeriv2 lam = 2 * bm.diffusion +
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-lam * r) ∂bm.levyMeasure := by rfl

private theorem abs_deriv_jumpIntegrand_le {a b u r : ℝ} (ha : 0 < a) (hau : a ≤ u)
    (hub : u ≤ b) (hr : 0 < r) :
    |min r 1 - r * Real.exp (-u * r)| ≤ max b (1 + 1 / a) * min (r ^ 2) 1 := by
  have hu_pos : 0 < u := ha.trans_le hau
  by_cases hr1 : r ≤ 1
  · rw [min_eq_left hr1, min_eq_left (by nlinarith : r ^ 2 ≤ 1)]
    have h1 : 0 ≤ 1 - Real.exp (-u * r) := by
      have : Real.exp (-u * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    have h2 : 1 - Real.exp (-u * r) ≤ u * r := by
      have h := Real.add_one_le_exp (-u * r)
      linarith
    have heq : r - r * Real.exp (-u * r) = r * (1 - Real.exp (-u * r)) := by ring
    rw [heq, abs_of_nonneg (mul_nonneg hr.le h1)]
    have hstep : r * (1 - Real.exp (-u * r)) ≤ u * r ^ 2 := by nlinarith
    have hbu : u * r ^ 2 ≤ max b (1 + 1 / a) * r ^ 2 := by
      have hle : u ≤ max b (1 + 1 / a) := hub.trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg r)
    exact hstep.trans hbu
  · push Not at hr1
    rw [min_eq_right hr1.le, min_eq_right (by nlinarith : 1 ≤ r ^ 2), mul_one]
    have hprod : a * r ≤ Real.exp (a * r) := by
      linarith [Real.add_one_le_exp (a * r)]
    have hexp_le : r * Real.exp (-u * r) ≤ 1 / a := by
      have h1 : Real.exp (-u * r) ≤ Real.exp (-(a * r)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2 : r * Real.exp (-(a * r)) ≤ 1 / a := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]
        linarith
      exact (mul_le_mul_of_nonneg_left h1 hr.le).trans h2
    have hpos : 0 ≤ r * Real.exp (-u * r) := mul_nonneg hr.le (Real.exp_pos _).le
    have habs : |1 - r * Real.exp (-u * r)| ≤ 1 + 1 / a := by
      rw [abs_le]
      constructor <;> linarith
    exact habs.trans (le_max_right _ _)

private theorem abs_deriv2_jumpIntegrand_le {a u r : ℝ} (ha : 0 < a) (hau : a ≤ u)
    (hr : 0 < r) :
    |r ^ 2 * Real.exp (-u * r)| ≤ max 1 (2 / a ^ 2) * min (r ^ 2) 1 := by
  have hnn : 0 ≤ r ^ 2 * Real.exp (-u * r) := mul_nonneg (sq_nonneg r) (Real.exp_pos _).le
  rw [abs_of_nonneg hnn]
  have hmono : r ^ 2 * Real.exp (-u * r) ≤ r ^ 2 * Real.exp (-(a * r)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg r)
  by_cases hr1 : r ≤ 1
  · rw [min_eq_left (by nlinarith : r ^ 2 ≤ 1)]
    have hle1 : Real.exp (-(a * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : r ^ 2 * Real.exp (-(a * r)) ≤ 1 * r ^ 2 := by nlinarith [sq_nonneg r]
    exact hmono.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)))
  · push Not at hr1
    rw [min_eq_right (by nlinarith : 1 ≤ r ^ 2), mul_one]
    have hsq : (a * r) ^ 2 / 2 ≤ Real.exp (a * r) :=
      sq_div_two_le_exp (mul_nonneg ha.le hr.le)
    have hbound : r ^ 2 * Real.exp (-(a * r)) ≤ 2 / a ^ 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos ha)]
      nlinarith
    exact hmono.trans (hbound.trans (le_max_right _ _))

private theorem integrableOn_evalDeriv_integrand (bm : BranchingMechanism) {lam : ℝ}
    (hlam : 0 < lam) :
    IntegrableOn (fun r : ℝ ↦ min r 1 - r * Real.exp (-lam * r)) (Ioi 0) bm.levyMeasure := by
  let C : ℝ := max lam (1 + 1 / lam)
  refine ((bm.integrableOn_min_sq_one).const_mul C).mono' ?_ ?_
  · have hcont : Continuous (fun r : ℝ ↦ min r 1 - r * Real.exp (-lam * r)) := by fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs]
    exact abs_deriv_jumpIntegrand_le hlam le_rfl le_rfl hr

private theorem integrableOn_evalDeriv2_integrand (bm : BranchingMechanism) {lam : ℝ}
    (hlam : 0 < lam) :
    IntegrableOn (fun r : ℝ ↦ r ^ 2 * Real.exp (-lam * r)) (Ioi 0) bm.levyMeasure := by
  let C : ℝ := max 1 (2 / lam ^ 2)
  refine ((bm.integrableOn_min_sq_one).const_mul C).mono' ?_ ?_
  · have hcont : Continuous (fun r : ℝ ↦ r ^ 2 * Real.exp (-lam * r)) := by fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs]
    exact abs_deriv2_jumpIntegrand_le hlam le_rfl hr

/-- First derivative of `bm.eval` on `(0, ∞)`. -/
theorem hasDerivAt_eval (bm : BranchingMechanism) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt bm.eval (bm.evalDeriv lam) lam := by
  have hpoly : HasDerivAt (fun u : ℝ ↦ -bm.drift * u + bm.diffusion * u ^ 2)
      (-bm.drift + 2 * bm.diffusion * lam) lam := by
    have h1 : HasDerivAt (fun u : ℝ ↦ -bm.drift * u) (-bm.drift) lam := by
      simpa using (hasDerivAt_id lam).const_mul (-bm.drift)
    have h2 : HasDerivAt (fun u : ℝ ↦ bm.diffusion * u ^ 2) (2 * bm.diffusion * lam) lam := by
      convert (hasDerivAt_pow 2 lam).const_mul bm.diffusion using 1
      ring
    exact h1.add h2
  have hint : HasDerivAt
      (fun u : ℝ ↦ ∫ r in Ioi (0 : ℝ), jumpIntegrand u r ∂bm.levyMeasure)
      (∫ r in Ioi (0 : ℝ), (min r 1 - r * Real.exp (-lam * r)) ∂bm.levyMeasure) lam := by
    let a : ℝ := lam / 2
    let b : ℝ := 2 * lam
    let C : ℝ := max b (1 + 1 / a)
    have ha : 0 < a := half_pos hlam
    have hs : Ioo a b ∈ 𝓝 lam := Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u r ↦ jumpIntegrand u r)
      (F' := fun u r ↦ min r 1 - r * Real.exp (-u * r))
      (bound := fun r : ℝ ↦ C * min (r ^ 2) 1) hs ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      have hcont : Continuous (jumpIntegrand u) := by
        have : jumpIntegrand u = fun r ↦ Real.exp (-u * r) - 1 + u * min r 1 :=
          funext (jumpIntegrand_def u)
        rw [this]
        fun_prop
      exact hcont.aestronglyMeasurable
    · exact bm.integrableOn_jumpIntegrand hlam.le
    · have hcont : Continuous (fun r : ℝ ↦ min r 1 - r * Real.exp (-lam * r)) := by fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr u hu
      rw [Real.norm_eq_abs]
      exact abs_deriv_jumpIntegrand_le ha hu.1.le hu.2.le hr
    · exact (bm.integrableOn_min_sq_one).const_mul C
    · filter_upwards with r u _
      have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v * r)) (-r * Real.exp (-u * r)) u := by
        have hlin : HasDerivAt (fun v : ℝ ↦ -v * r) (-r) u := by
          simpa using (hasDerivAt_neg u).mul_const r
        simpa [mul_comm] using hlin.exp
      have hmul : HasDerivAt (fun v : ℝ ↦ v * min r 1) (min r 1) u := by
        simpa using (hasDerivAt_id u).mul_const (min r 1)
      have htot := (hexp.sub_const 1).add hmul
      have hfun : (fun v : ℝ ↦ jumpIntegrand v r) =
          fun v ↦ Real.exp (-v * r) - 1 + v * min r 1 :=
        funext fun v ↦ jumpIntegrand_def v r
      rw [hfun]
      convert htot using 1
      ring
  have heq : bm.eval = (fun u : ℝ ↦ -bm.drift * u + bm.diffusion * u ^ 2) +
      (fun u : ℝ ↦ ∫ r in Ioi (0 : ℝ), jumpIntegrand u r ∂bm.levyMeasure) :=
    funext bm.eval_def
  rw [heq, evalDeriv_def]
  exact hpoly.add hint

/-- Second derivative of `bm.eval` on `(0, ∞)`. -/
theorem hasDerivAt_evalDeriv (bm : BranchingMechanism) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt bm.evalDeriv (bm.evalDeriv2 lam) lam := by
  have hpoly : HasDerivAt (fun u : ℝ ↦ -bm.drift + 2 * bm.diffusion * u)
      (2 * bm.diffusion) lam := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * bm.diffusion * u) (2 * bm.diffusion) lam := by
      simpa using (hasDerivAt_id lam).const_mul (2 * bm.diffusion)
    simpa using h1.const_add (-bm.drift)
  have hint : HasDerivAt
      (fun u : ℝ ↦ ∫ r in Ioi (0 : ℝ), (min r 1 - r * Real.exp (-u * r)) ∂bm.levyMeasure)
      (∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-lam * r) ∂bm.levyMeasure) lam := by
    let a : ℝ := lam / 2
    let b : ℝ := 2 * lam
    let C : ℝ := max 1 (2 / a ^ 2)
    have ha : 0 < a := half_pos hlam
    have hs : Ioo a b ∈ 𝓝 lam := Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u r ↦ min r 1 - r * Real.exp (-u * r))
      (F' := fun u r ↦ r ^ 2 * Real.exp (-u * r))
      (bound := fun r : ℝ ↦ C * min (r ^ 2) 1) hs ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      have hcont : Continuous (fun r : ℝ ↦ min r 1 - r * Real.exp (-u * r)) := by fun_prop
      exact hcont.aestronglyMeasurable
    · exact bm.integrableOn_evalDeriv_integrand hlam
    · have hcont : Continuous (fun r : ℝ ↦ r ^ 2 * Real.exp (-lam * r)) := by fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr u hu
      rw [Real.norm_eq_abs]
      exact abs_deriv2_jumpIntegrand_le ha hu.1.le hr
    · exact (bm.integrableOn_min_sq_one).const_mul C
    · filter_upwards with r u _
      have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v * r)) (-r * Real.exp (-u * r)) u := by
        have hlin : HasDerivAt (fun v : ℝ ↦ -v * r) (-r) u := by
          simpa using (hasDerivAt_neg u).mul_const r
        simpa [mul_comm] using hlin.exp
      have htot := (hasDerivAt_const u (min r 1)).sub (hexp.const_mul r)
      convert htot using 1
      ring
  have heq : bm.evalDeriv = (fun u : ℝ ↦ -bm.drift + 2 * bm.diffusion * u) +
      (fun u : ℝ ↦ ∫ r in Ioi (0 : ℝ), (min r 1 - r * Real.exp (-u * r)) ∂bm.levyMeasure) :=
    funext bm.evalDeriv_def
  rw [heq, evalDeriv2_def]
  exact hpoly.add hint

/-- The first derivative $\psi'$ is continuous on $(0, \infty)$. -/
theorem continuousOn_evalDeriv (bm : BranchingMechanism) : ContinuousOn bm.evalDeriv (Ioi 0) :=
  fun _ hlam ↦ (bm.hasDerivAt_evalDeriv hlam).continuousAt.continuousWithinAt

/-- A branching mechanism is nonlinear when it has either a positive Gaussian diffusion
coefficient or a nonzero Lévy measure. -/
def IsNonlinear (bm : BranchingMechanism) : Prop :=
  0 < bm.diffusion ∨ bm.levyMeasure ≠ 0

@[simp, grind =]
theorem isNonlinear_iff (bm : BranchingMechanism) :
    bm.IsNonlinear ↔ 0 < bm.diffusion ∨ bm.levyMeasure ≠ 0 := by rfl

/-- A nonlinear branching mechanism has strictly positive second derivative on $(0, \infty)$. -/
theorem evalDeriv2_pos (bm : BranchingMechanism) (hnl : bm.IsNonlinear) {lam : ℝ}
    (hlam : 0 < lam) : 0 < bm.evalDeriv2 lam := by
  rw [evalDeriv2_def]
  rcases hnl with hβ | hπ
  · have hint : 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-lam * r) ∂bm.levyMeasure :=
      integral_nonneg fun r ↦ mul_nonneg (sq_nonneg r) (Real.exp_pos _).le
    linarith
  · have hμ_pos : 0 < bm.levyMeasure (Ioi 0) := by
      by_contra hle
      push Not at hle
      have hIoi0 : bm.levyMeasure (Ioi 0) = 0 := nonpos_iff_eq_zero.mp hle
      have hIic0 : bm.levyMeasure (Iic 0) = 0 :=
        (isSpectrallyPositiveLevyMeasure_iff.mp bm.isSpectrallyPositive).2
      have huniv : bm.levyMeasure univ = 0 := by
        have hcov : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
        rw [hcov]
        exact measure_union_null hIic0 hIoi0
      exact hπ (Measure.measure_univ_eq_zero.mp huniv)
    have hint_pos : 0 < ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-lam * r) ∂bm.levyMeasure := by
      have hint := bm.integrableOn_evalDeriv2_integrand hlam
      have hsupp : Ioi (0 : ℝ) ⊆
          Function.support (fun r : ℝ ↦ r ^ 2 * Real.exp (-lam * r)) := by
        intro r hr
        exact ne_of_gt (mul_pos (sq_pos_of_pos hr) (Real.exp_pos _))
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun r ↦ mul_nonneg (sq_nonneg r) (Real.exp_pos _).le) hint]
      rw [inter_eq_right.mpr hsupp]
      exact hμ_pos
    linarith [bm.diffusion_nonneg]

/-- The second derivative $\psi''(\lambda)$ is nonnegative for every $\lambda > 0$. -/
theorem evalDeriv2_nonneg (bm : BranchingMechanism) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ bm.evalDeriv2 lam := by
  by_cases hnl : bm.IsNonlinear
  · exact (bm.evalDeriv2_pos hnl hlam).le
  · rw [isNonlinear_iff, not_or, not_lt, not_ne_iff] at hnl
    have hβ0 : bm.diffusion = 0 := le_antisymm hnl.1 bm.diffusion_nonneg
    rw [evalDeriv2_def, hβ0, hnl.2]
    simp

private theorem hasDerivAt_deriv_eval (bm : BranchingMechanism) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (deriv bm.eval) (bm.evalDeriv2 lam) lam := by
  refine (bm.hasDerivAt_evalDeriv hlam).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hlam] with x hx
  exact (bm.hasDerivAt_eval hx).deriv

/-- The branching mechanism $\psi$ is convex on $[0, \infty)$. -/
theorem convexOn_eval (bm : BranchingMechanism) : ConvexOn ℝ (Ici 0) bm.eval := by
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) bm.continuousOn_eval ?_ ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (bm.hasDerivAt_eval hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (bm.hasDerivAt_deriv_eval hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 0 ≤ deriv (deriv bm.eval) x
    rw [(bm.hasDerivAt_deriv_eval hx).deriv]
    exact bm.evalDeriv2_nonneg hx

/-- For a nonlinear branching mechanism, $\psi'$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_evalDeriv (bm : BranchingMechanism) (hnl : bm.IsNonlinear) :
    StrictMonoOn bm.evalDeriv (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) bm.continuousOn_evalDeriv
  intro x hx
  rw [interior_Ioi] at hx
  rw [(bm.hasDerivAt_evalDeriv hx).deriv]
  exact bm.evalDeriv2_pos hnl hx

/-- For a nonlinear branching mechanism, $\psi$ is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_eval_Ioi (bm : BranchingMechanism) (hnl : bm.IsNonlinear) :
    StrictConvexOn ℝ (Ioi 0) bm.eval := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0)
    (bm.continuousOn_eval.mono Ioi_subset_Ici_self) ?_
  intro x hx
  rw [interior_Ioi] at hx
  change 0 < deriv (deriv bm.eval) x
  rw [(bm.hasDerivAt_deriv_eval hx).deriv]
  exact bm.evalDeriv2_pos hnl hx

/-- For a nonlinear branching mechanism, $\psi$ is strictly convex on $[0, \infty)$. -/
theorem strictConvexOn_eval_Ici (bm : BranchingMechanism) (hnl : bm.IsNonlinear) :
    StrictConvexOn ℝ (Ici 0) bm.eval := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) bm.continuousOn_eval ?_
  intro x hx
  rw [interior_Ici] at hx
  change 0 < deriv (deriv bm.eval) x
  rw [(bm.hasDerivAt_deriv_eval hx).deriv]
  exact bm.evalDeriv2_pos hnl hx

/-! ### 4. Right-Most Root $\Phi(0)$ -/

/-- The right-most root $\theta = \Phi(0) = \sup\{w \ge 0 : \psi(w) \le 0\}$ of the branching
mechanism $\psi$. -/
def largestRoot (bm : BranchingMechanism) : ℝ :=
  laplaceRightInverse bm.eval 0

theorem largestRoot_def (bm : BranchingMechanism) :
    bm.largestRoot = laplaceRightInverse bm.eval 0 := by rfl

/-- Divergence $\psi(\lambda) \to +\infty$ holds if and only if $\psi$ is strictly positive at
some $\lambda > 0$. -/
theorem tendsto_eval_atTop_iff (bm : BranchingMechanism) :
    Tendsto bm.eval atTop atTop ↔ ∃ lam > 0, 0 < bm.eval lam := by
  constructor
  · intro htop
    have h1 : ∀ᶠ lam in atTop, 1 ≤ bm.eval lam := (tendsto_atTop.mp htop) 1
    have h2 : ∀ᶠ lam in atTop, (1 : ℝ) ≤ lam := eventually_ge_atTop 1
    obtain ⟨lam, hlam1, hlam2⟩ := (h1.and h2).exists
    exact ⟨lam, by linarith, by linarith⟩
  · rintro ⟨lam₀, hlam₀_pos, hval_pos⟩
    have hbound : ∀ᶠ lam in atTop, (bm.eval lam₀ / lam₀) * lam ≤ bm.eval lam := by
      filter_upwards [eventually_ge_atTop lam₀] with lam hlam
      have hlam_pos : 0 < lam := hlam₀_pos.trans_le hlam
      have ht0 : 0 ≤ lam₀ / lam := div_nonneg hlam₀_pos.le hlam_pos.le
      have ht1 : 0 ≤ 1 - lam₀ / lam := by
        rw [sub_nonneg, div_le_one hlam_pos]
        exact hlam
      have hcomb : (1 - lam₀ / lam) • (0 : ℝ) + (lam₀ / lam) • lam = lam₀ := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        exact div_mul_cancel₀ lam₀ hlam_pos.ne'
      have hconv := bm.convexOn_eval.2 self_mem_Ici hlam_pos.le ht1 ht0 (by ring)
      rw [hcomb, bm.eval_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hconv
      calc (bm.eval lam₀ / lam₀) * lam
          = (lam / lam₀) * bm.eval lam₀ := by ring
        _ ≤ (lam / lam₀) * (lam₀ / lam * bm.eval lam) :=
            mul_le_mul_of_nonneg_left hconv (div_nonneg hlam_pos.le hlam₀_pos.le)
        _ = bm.eval lam := by field_simp
    have hlin : Tendsto (fun lam : ℝ ↦ (bm.eval lam₀ / lam₀) * lam) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos hval_pos hlam₀_pos) tendsto_id
    exact tendsto_atTop_mono' atTop hbound hlin

/-- Any branching mechanism with strictly positive diffusion coefficient diverges to $+\infty$. -/
theorem tendsto_eval_atTop_of_diffusion_pos (bm : BranchingMechanism) (hβ : 0 < bm.diffusion) :
    Tendsto bm.eval atTop atTop := by
  let C : ℝ := ∫ r in Ioi (0 : ℝ), min (r ^ 2) 1 ∂bm.levyMeasure
  have hbound : ∀ᶠ lam in atTop, -bm.drift * lam + bm.diffusion * lam ^ 2 - C ≤ bm.eval lam := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    rw [eval_def]
    have hle : -C ≤ ∫ r in Ioi (0 : ℝ), jumpIntegrand lam r ∂bm.levyMeasure := by
      have hneg : -C = ∫ r in Ioi (0 : ℝ), (-min (r ^ 2) 1) ∂bm.levyMeasure := by
        simp [C, integral_neg]
      rw [hneg]
      refine setIntegral_mono_on bm.integrableOn_min_sq_one.neg
        (bm.integrableOn_jumpIntegrand hlam) measurableSet_Ioi fun r hr ↦ ?_
      exact jumpIntegrand_ge_neg_min_sq hlam hr
    linarith
  have hquad : Tendsto (fun lam : ℝ ↦ -bm.drift * lam + bm.diffusion * lam ^ 2 - C)
      atTop atTop := by
    have hfact : ∀ lam : ℝ, -bm.drift * lam + bm.diffusion * lam ^ 2 - C =
        lam * (bm.diffusion * lam - bm.drift) - C := fun lam ↦ by ring
    simp_rw [hfact]
    have h1 : Tendsto (fun lam : ℝ ↦ bm.diffusion * lam - bm.drift) atTop atTop :=
      (Tendsto.const_mul_atTop hβ tendsto_id).atTop_add tendsto_const_nhds
    exact (tendsto_id.atTop_mul_atTop₀ h1).atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono' atTop hbound hquad

/-- The largest root $\Phi(0)$ is nonnegative whenever $\psi(\lambda) \to \infty$. -/
theorem largestRoot_nonneg (bm : BranchingMechanism) (htop : Tendsto bm.eval atTop atTop) :
    0 ≤ bm.largestRoot :=
  laplaceRightInverse_nonneg bm.eval_zero htop le_rfl

/-- The branching mechanism vanishes at its largest root $\Phi(0)$. -/
theorem eval_largestRoot (bm : BranchingMechanism) (htop : Tendsto bm.eval atTop atTop) :
    bm.eval bm.largestRoot = 0 :=
  psi_laplaceRightInverse_eq bm.continuousOn_eval bm.eval_zero htop le_rfl

/-- Strictly above $\Phi(0)$, the branching mechanism is strictly positive. -/
theorem eval_pos_of_gt_largestRoot (bm : BranchingMechanism) (htop : Tendsto bm.eval atTop atTop)
    {lam : ℝ} (h : bm.largestRoot < lam) : 0 < bm.eval lam :=
  psi_gt_of_gt_laplaceRightInverse bm.eval_zero htop le_rfl h

/-- The branching mechanism is strictly increasing on $[\Phi(0), \infty)$. -/
theorem strictMonoOn_eval_Ici_largestRoot (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) : StrictMonoOn bm.eval (Ici bm.largestRoot) :=
  strictMonoOn_psi_Ici_laplaceRightInverse_zero bm.convexOn_eval bm.continuousOn_eval
    bm.eval_zero htop

/-- If $\psi(\lambda) \to \infty$ and $\theta = \Phi(0) > 0$, then $\psi$ is automatically
nonlinear. -/
theorem isNonlinear_of_largestRoot_pos (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) (hpos : 0 < bm.largestRoot) : bm.IsNonlinear := by
  by_contra hlin
  rw [isNonlinear_iff] at hlin
  push Not at hlin
  have hβ0 : bm.diffusion = 0 := le_antisymm hlin.1 bm.diffusion_nonneg
  have hπ0 : bm.levyMeasure = 0 := hlin.2
  have heval_lin : ∀ lam : ℝ, bm.eval lam = -bm.drift * lam := fun lam ↦ by
    simp [eval_def, hβ0, hπ0]
  have hroot : -bm.drift * bm.largestRoot = 0 := by
    rw [← heval_lin, bm.eval_largestRoot htop]
  have hα0 : bm.drift = 0 := by
    rcases mul_eq_zero.mp hroot with h | h
    · linarith
    · linarith
  have heval0 : ∀ lam : ℝ, bm.eval lam = 0 := fun lam ↦ by simp [heval_lin, hα0]
  obtain ⟨lam, _, hpos'⟩ := (bm.tendsto_eval_atTop_iff).mp htop
  rw [heval0] at hpos'
  exact lt_irrefl 0 hpos'

/-- On $(0, \Phi(0))$, the branching mechanism is strictly negative. -/
theorem eval_neg_of_lt_largestRoot (bm : BranchingMechanism) (htop : Tendsto bm.eval atTop atTop)
    {lam : ℝ} (h0 : 0 < lam) (hlt : lam < bm.largestRoot) : bm.eval lam < 0 := by
  have hθ_pos : 0 < bm.largestRoot := h0.trans hlt
  have hnl : bm.IsNonlinear := bm.isNonlinear_of_largestRoot_pos htop hθ_pos
  have ha : 0 < 1 - lam / bm.largestRoot := by
    rw [sub_pos, div_lt_one hθ_pos]; exact hlt
  have hb : 0 < lam / bm.largestRoot := div_pos h0 hθ_pos
  have hcomb : (1 - lam / bm.largestRoot) • (0 : ℝ) +
      (lam / bm.largestRoot) • bm.largestRoot = lam := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ lam hθ_pos.ne'
  have hstrict := (bm.strictConvexOn_eval_Ici hnl).2 self_mem_Ici hθ_pos.le hθ_pos.ne ha hb
    (by ring)
  rw [hcomb, bm.eval_zero, bm.eval_largestRoot htop] at hstrict
  simpa using hstrict

/-- When $\theta = \Phi(0) > 0$, the derivative $\psi'(\theta)$ is strictly positive. -/
theorem evalDeriv_largestRoot_pos (bm : BranchingMechanism) (htop : Tendsto bm.eval atTop atTop)
    (hpos : 0 < bm.largestRoot) : 0 < bm.evalDeriv bm.largestRoot := by
  have hnl : bm.IsNonlinear := bm.isNonlinear_of_largestRoot_pos htop hpos
  let a : ℝ := bm.largestRoot / 2
  have ha_pos : 0 < a := half_pos hpos
  have ha_lt : a < bm.largestRoot := half_lt_self hpos
  have hfa_neg : bm.eval a < 0 := bm.eval_neg_of_lt_largestRoot htop ha_pos ha_lt
  have hcont : ContinuousOn bm.eval (Icc a bm.largestRoot) :=
    bm.continuousOn_eval.mono fun x hx ↦ (ha_pos.le.trans hx.1)
  have hdiff : ∀ x ∈ Ioo a bm.largestRoot, HasDerivAt bm.eval (bm.evalDeriv x) x :=
    fun x hx ↦ bm.hasDerivAt_eval (ha_pos.trans hx.1)
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope bm.eval bm.evalDeriv ha_lt hcont hdiff
  have hc_pos : 0 < bm.evalDeriv c := by
    rw [hceq, bm.eval_largestRoot htop]
    exact div_pos (by linarith) (by linarith)
  exact hc_pos.trans (bm.strictMonoOn_evalDeriv hnl (ha_pos.trans hc.1) hpos hc.2)

/-! ### 5. Grey's Integral and Extinction Criterion -/

/-- Grey's integral $\int_a^\infty \psi(u)^{-1}\,\mathrm{d}u$ in $[0, \infty]$. -/
def greyIntegral (bm : BranchingMechanism) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioi a, ENNReal.ofReal ((bm.eval u)⁻¹)

theorem greyIntegral_def (bm : BranchingMechanism) (a : ℝ) :
    bm.greyIntegral a = ∫⁻ u in Set.Ioi a, ENNReal.ofReal ((bm.eval u)⁻¹) := by rfl

/-- Grey's extinction condition: $\psi(\lambda) \to +\infty$ and
$\int_{\Phi(0) + 1}^\infty \psi(u)^{-1}\,\mathrm{d}u < \infty$. -/
def IsGreyExtinguishing (bm : BranchingMechanism) : Prop :=
  Tendsto bm.eval atTop atTop ∧ bm.greyIntegral (bm.largestRoot + 1) < ⊤

@[simp, grind =]
theorem isGreyExtinguishing_iff (bm : BranchingMechanism) :
    bm.IsGreyExtinguishing ↔
      Tendsto bm.eval atTop atTop ∧ bm.greyIntegral (bm.largestRoot + 1) < ⊤ := by rfl

/-- The reciprocal $\psi^{-1}$ is continuous on $(\Phi(0), \infty)$. -/
theorem continuousOn_inv_eval (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) :
    ContinuousOn (fun u : ℝ ↦ (bm.eval u)⁻¹) (Ioi bm.largestRoot) := by
  refine ContinuousOn.inv₀ ?_ fun u hu ↦ (bm.eval_pos_of_gt_largestRoot htop hu).ne'
  exact bm.continuousOn_eval.mono fun u hu ↦ (bm.largestRoot_nonneg htop).trans (le_of_lt hu)

private theorem greyIntegral_Ioc_lt_top (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {a b : ℝ} (ha : bm.largestRoot < a) :
    ∫⁻ u in Ioc a b, ENNReal.ofReal ((bm.eval u)⁻¹) < ⊤ := by
  by_cases hab : a ≤ b
  · have hsub : Icc a b ⊆ Ioi bm.largestRoot := fun u hu ↦ ha.trans_le hu.1
    have hcont : ContinuousOn (fun u : ℝ ↦ (bm.eval u)⁻¹) (Icc a b) :=
      (bm.continuousOn_inv_eval htop).mono hsub
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    have hle : ∫⁻ u in Ioc a b, ENNReal.ofReal ((bm.eval u)⁻¹) ≤
        ∫⁻ _ in Ioc a b, ENNReal.ofReal (max M 0) := by
      refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
      have hnorm := hM u ⟨hu.1.le, hu.2⟩
      rw [Real.norm_eq_abs] at hnorm
      exact (le_abs_self _).trans (hnorm.trans (le_max_left _ _))
    calc ∫⁻ u in Ioc a b, ENNReal.ofReal ((bm.eval u)⁻¹)
        ≤ ∫⁻ _ in Ioc a b, ENNReal.ofReal (max M 0) := hle
      _ = ENNReal.ofReal (max M 0) * volume (Ioc a b) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioc])
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hab), setLIntegral_empty]
    exact ENNReal.zero_lt_top

/-- Cutoff independence of Grey's integral: for any $a > \Phi(0)$, finiteness of
$\int_a^\infty \psi(u)^{-1}\,\mathrm{d}u$ is equivalent to finiteness at cutoff $\Phi(0) + 1$. -/
theorem greyIntegral_lt_top_iff (bm : BranchingMechanism) (htop : Tendsto bm.eval atTop atTop)
    {a : ℝ} (ha : bm.largestRoot < a) :
    bm.greyIntegral a < ⊤ ↔ bm.greyIntegral (bm.largestRoot + 1) < ⊤ := by
  have hshift : ∀ {x y : ℝ}, bm.largestRoot < x → x ≤ y →
      (bm.greyIntegral x < ⊤ ↔ bm.greyIntegral y < ⊤) := by
    intro x y hx hxy
    have hunion : Ioi x = Ioc x y ∪ Ioi y := (Ioc_union_Ioi_eq_Ioi hxy).symm
    have hdisj : Disjoint (Ioc x y) (Ioi y) := Set.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge h1.2 h2
    have hsplit : bm.greyIntegral x =
        (∫⁻ u in Ioc x y, ENNReal.ofReal ((bm.eval u)⁻¹)) + bm.greyIntegral y := by
      simp only [greyIntegral_def, hunion]
      exact lintegral_union measurableSet_Ioi hdisj
    rw [hsplit, ENNReal.add_lt_top]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨bm.greyIntegral_Ioc_lt_top htop hx, h⟩⟩
  rcases le_total a (bm.largestRoot + 1) with hle | hge
  · exact hshift ha hle
  · exact (hshift (by linarith) hge).symm

/-- Bridge between finiteness of Grey's integral and Bochner integrability of $\psi^{-1}$ on
$(a, \infty)$. -/
theorem greyIntegral_lt_top_iff_integrableOn (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {a : ℝ} (ha : bm.largestRoot < a) :
    bm.greyIntegral a < ⊤ ↔ IntegrableOn (fun u : ℝ ↦ (bm.eval u)⁻¹) (Ioi a) volume := by
  have hsub : Ioi a ⊆ Ioi bm.largestRoot := fun u hu ↦ ha.trans hu
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (bm.eval u)⁻¹) (volume.restrict (Ioi a)) :=
    ((bm.continuousOn_inv_eval htop).mono hsub).aestronglyMeasurable measurableSet_Ioi
  have hlint : ∫⁻ u in Ioi a, ‖(bm.eval u)⁻¹‖ₑ = bm.greyIntegral a := by
    rw [greyIntegral_def]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hpos : 0 ≤ (bm.eval u)⁻¹ :=
      inv_nonneg.mpr (bm.eval_pos_of_gt_largestRoot htop (ha.trans hu)).le
    rw [Real.eNorm_eq_ofReal hpos]
  constructor
  · intro hlt
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, hlint]
    exact hlt
  · intro hint
    rw [← hlint, ← hasFiniteIntegral_iff_eNorm]
    exact hint.2

end BranchingMechanism

end ProbabilityTheory
