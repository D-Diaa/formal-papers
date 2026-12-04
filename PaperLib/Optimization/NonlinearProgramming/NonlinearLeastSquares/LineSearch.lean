/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.NonlinearLeastSquares.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Backtracking-Armijo Gauss–Newton and Zoutendijk Global Convergence

Coordinate-free globalization of the Gauss–Newton method via geometric Armijo backtracking on real
Hilbert spaces `E` and `F`, proved under standard Lean axioms, covering the nonlinear least-squares
Armijo sufficient-decrease condition, finite backtracking termination along descent and
Gauss–Newton steps, sublevel-set invariance and strict objective decrease, global `L`-smooth and
local `δ`-thickened stepsize lower bounds, Zoutendijk directional and angle-squared summability,
global gradient and step convergence to zero, resolution of the undamped Gauss–Newton oscillation
benchmark, and sharpness counterexamples when backtracking is omitted.

## Main definitions

* `PaperLib.Optimization.NlsArmijoCond`, `PaperLib.Optimization.nlsArmijoExp`,
  `PaperLib.Optimization.nlsArmijoStepsize`, `PaperLib.Optimization.gaussNewtonArmijoSeq`:
  Armijo sufficient-decrease condition, smallest backtracking exponent, accepted backtracking
  stepsize, and backtracking-Armijo Gauss–Newton iterate sequence.

## Main results

* `PaperLib.Optimization.exists_nlsArmijoCond`,
  `PaperLib.Optimization.exists_nlsArmijoCond_of_isGaussNewtonStep`,
  `PaperLib.Optimization.exists_nlsArmijoCond_nlsGaussNewtonStep`,
  `PaperLib.Optimization.nlsArmijoCond_nlsArmijoStepsize`,
  `PaperLib.Optimization.nlsObjective_gaussNewtonArmijoSeq_succ_le`,
  `PaperLib.Optimization.nlsObjective_gaussNewtonArmijoSeq_succ_lt`,
  `PaperLib.Optimization.gaussNewtonArmijoSeq_mem_nlsLevelSet`,
  `PaperLib.Optimization.antitone_nlsObjective_gaussNewtonArmijoSeq`: finite backtracking
  termination, strict objective decrease, and sublevel-set invariance.
* `PaperLib.Optimization.min_le_nlsArmijoStepsize_nlsGaussNewtonStep`,
  `PaperLib.Optimization.min_le_nlsArmijoStepsize_of_lipschitz`,
  `PaperLib.Optimization.min_le_nlsArmijoStepsize_of_thickening`: uniform global and local
  `δ`-thickened backtracking stepsize lower bounds.
* `PaperLib.Optimization.summable_descentCosine_mul_norm_gaussNewtonArmijoSeq`,
  `PaperLib.Optimization.summable_descentCosine_sq_mul_norm_sq_gaussNewtonArmijoSeq`,
  `PaperLib.Optimization.summable_norm_nlsGrad_sq_gaussNewtonArmijoSeq`,
  `PaperLib.Optimization.tendsto_nlsGrad_gaussNewtonArmijoSeq_zero`,
  `PaperLib.Optimization.tendsto_nlsGaussNewtonStep_gaussNewtonArmijoSeq_zero`,
  `PaperLib.Optimization.tendsto_nlsGrad_gaussNewtonArmijoSeq_zero_of_thickening`,
  `PaperLib.Optimization.tendsto_nlsGrad_gaussNewtonArmijoSeq_zero_of_isCompact`: Zoutendijk
  summability and global stationarity convergence under global, thickened, and compact regimes.
* `PaperLib.Optimization.exists_gaussNewtonArmijoSeq_converges_on_oscillating`,
  `PaperLib.Optimization.exists_armijo_without_backtracking_not_tendsto_zero`,
  `PaperLib.Optimization.exists_bounded_armijo_without_backtracking_not_tendsto_zero`:
  oscillation resolution and stepsize lower-bound sharpness witnesses.

## References

* L. Armijo, *Minimization of functions having Lipschitz continuous first partial derivatives*,
  Pacific J. Math. (1966), `doi:10.2140/pjm.1966.16.1`.
* G. Zoutendijk, *Nonlinear programming, computational methods*, in *Integer and Nonlinear
  Programming*, North-Holland, 1970.
* G. H. Golub and V. Pereyra, *The differentiation of pseudo-inverses and nonlinear least squares
  problems whose variables separate*, SIAM J. Numer. Anal. **10** (1973), 413–432,
  `doi:10.1137/0710036`.
* J. J. Moré, *The Levenberg–Marquardt algorithm: Implementation and theory*, in *Numerical
  Analysis*, Lecture Notes in Mathematics **630**, Springer, 1978, 105–116,
  `doi:10.1007/bfb0067700`.
* L. Grippo, F. Lampariello, and S. Lucidi, *A nonmonotone line search technique for Newton's
  method*, SIAM J. Numer. Anal. (1986), `doi:10.1137/0723046`.
* Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, 1996,
  `doi:10.1137/1.9781611971484`.
* J. M. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  `doi:10.1007/978-0-387-40065-5`.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Backtracking-Armijo definitions, termination, and sublevel invariance -/

section ArmijoDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Armijo sufficient-decrease condition for `nlsObjective r` with gradient `nlsGrad r J` and
parameter `β : ℝ` at `v : E` along direction `s : E` with stepsize `α : ℝ`:
`nlsObjective r (v + α • s) ≤ nlsObjective r v + β * α * ⟪nlsGrad r J v, s⟫`. -/
def NlsArmijoCond (r : E → F) (J : E → E →L[ℝ] F) (β : ℝ) (v s : E) (α : ℝ) : Prop :=
  nlsObjective r (v + α • s) ≤ nlsObjective r v + β * α * ⟪nlsGrad r J v, s⟫

/-- Defining formula for `PaperLib.Optimization.NlsArmijoCond`. -/
theorem nlsArmijoCond_def (r : E → F) (J : E → E →L[ℝ] F) (β : ℝ) (v s : E) (α : ℝ) :
    NlsArmijoCond r J β v s α =
      (nlsObjective r (v + α • s) ≤ nlsObjective r v + β * α * ⟪nlsGrad r J v, s⟫) := by rfl

/-- Unfolding equivalence for `PaperLib.Optimization.NlsArmijoCond`. -/
@[simp, grind =]
theorem nlsArmijoCond_iff {r : E → F} {J : E → E →L[ℝ] F} {β : ℝ} {v s : E} {α : ℝ} :
    NlsArmijoCond r J β v s α ↔
      nlsObjective r (v + α • s) ≤ nlsObjective r v + β * α * ⟪nlsGrad r J v, s⟫ := by rfl

/-- A zero search direction `s = 0` satisfies `NlsArmijoCond` for every stepsize `α : ℝ`. -/
theorem nlsArmijoCond_zero_step (r : E → F) (J : E → E →L[ℝ] F) (β : ℝ) (v : E) (α : ℝ) :
    NlsArmijoCond r J β v 0 α := by
  simp

/-- Smallest backtracking exponent `m : ℕ` such that `τ ^ m * α₀` satisfies
`NlsArmijoCond r J β v s`, defaulting to `0` when no such exponent exists. -/
noncomputable def nlsArmijoExp (r : E → F) (J : E → E →L[ℝ] F) (τ β α₀ : ℝ) (v s : E) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, NlsArmijoCond r J β v s (τ ^ m * α₀) then Nat.find h else 0

/-- Defining formula for `PaperLib.Optimization.nlsArmijoExp`. -/
theorem nlsArmijoExp_def (r : E → F) (J : E → E →L[ℝ] F) (τ β α₀ : ℝ) (v s : E) :
    nlsArmijoExp r J τ β α₀ v s =
      @dite ℕ (∃ m : ℕ, NlsArmijoCond r J β v s (τ ^ m * α₀)) (Classical.propDecidable _)
        (fun h ↦ @Nat.find (fun m : ℕ ↦ NlsArmijoCond r J β v s (τ ^ m * α₀))
          (fun _ ↦ Classical.propDecidable _) h)
        (fun _ ↦ 0) := by
  rfl

/-- Finite backtracking termination: if `r` has Fréchet derivative `J v` at `v`, `0 < τ < 1`,
`β < 1`, `0 < α₀`, and either `s = 0` or `⟪nlsGrad r J v, s⟫ < 0`, then some exponent `m : ℕ`
satisfies `NlsArmijoCond r J β v s (τ ^ m * α₀)`. -/
theorem exists_nlsArmijoCond {r : E → F} {J : E → E →L[ℝ] F} {τ β α₀ : ℝ} {v s : E}
    (hr : HasFDerivAt r (J v) v) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hs : s = 0 ∨ ⟪nlsGrad r J v, s⟫ < 0) :
    ∃ m : ℕ, NlsArmijoCond r J β v s (τ ^ m * α₀) := by
  rcases hs with rfl | hlt
  · exact ⟨0, nlsArmijoCond_zero_step r J β v (τ ^ 0 * α₀)⟩
  · let φ : ℝ → ℝ := fun t ↦ nlsObjective r (v + t • s)
    have hpath : HasDerivAt (fun t : ℝ ↦ v + t • s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add v
    have hf0 : HasFDerivAt (nlsObjective r) (innerSL ℝ (nlsGrad r J v)) (v + (0 : ℝ) • s) := by
      simpa only [zero_smul, add_zero] using hasFDerivAt_nlsObjective hr
    have hderiv : HasDerivAt φ ⟪nlsGrad r J v, s⟫ 0 := by
      simpa only [φ, Function.comp_def, innerSL_apply_apply] using hf0.comp_hasDerivAt (0 : ℝ) hpath
    have hpow₀ : Tendsto (fun m : ℕ ↦ τ ^ m * α₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hτ₀.le hτ₁).mul_const α₀
    have hpow : Tendsto (fun m : ℕ ↦ τ ^ m * α₀) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow₀
        (Eventually.of_forall fun m ↦ mul_pos (pow_pos hτ₀ m) hα₀)
    have hcomp := hderiv.tendsto_slope_zero_right.comp hpow
    have hstrict : ⟪nlsGrad r J v, s⟫ < β * ⟪nlsGrad r J v, s⟫ := by nlinarith
    obtain ⟨m, hm⟩ := (hcomp.eventually (Iio_mem_nhds hstrict)).exists
    refine ⟨m, nlsArmijoCond_iff.2 ?_⟩
    have hα : 0 < τ ^ m * α₀ := mul_pos (pow_pos hτ₀ m) hα₀
    have hslope : (τ ^ m * α₀)⁻¹ *
        (nlsObjective r (v + (τ ^ m * α₀) • s) - nlsObjective r v) < β * ⟪nlsGrad r J v, s⟫ := by
      simpa [φ] using hm
    have hmul := mul_lt_mul_of_pos_left hslope hα
    rw [mul_inv_cancel_left₀ hα.ne'] at hmul
    linarith

/-- Finite backtracking termination along any Gauss–Newton step under Jacobian coercivity
`∀ z, ν * ‖z‖ ≤ ‖J v z‖` (`0 < ν`). -/
theorem exists_nlsArmijoCond_of_isGaussNewtonStep {r : E → F} {J : E → E →L[ℝ] F}
    {τ β α₀ ν : ℝ} {v s : E}
    (hr : HasFDerivAt r (J v) v) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hν : 0 < ν) (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖) (hs : IsGaussNewtonStep (J v) (r v) s) :
    ∃ m : ℕ, NlsArmijoCond r J β v s (τ ^ m * α₀) := by
  refine exists_nlsArmijoCond hr hτ₀ hτ₁ hβ₁ hα₀ ?_
  by_cases hg : nlsGrad r J v = 0
  · left
    have hg' : (J v).adjoint (r v) = 0 := by rwa [← nlsGrad_def]
    rw [eq_nlsGaussNewtonStep_of_isGaussNewtonStep hν hJ hs,
      nlsGaussNewtonStep_eq_zero_of_grad_eq_zero hν hJ hg']
  · right
    rw [nlsGrad_def] at hg ⊢
    exact inner_grad_lt_zero hν hJ hg hs

/-- Finite backtracking termination along `nlsGaussNewtonStep (J v) (r v)` under Jacobian coercivity
`∀ z, ν * ‖z‖ ≤ ‖J v z‖` (`0 < ν`). -/
theorem exists_nlsArmijoCond_nlsGaussNewtonStep {r : E → F} {J : E → E →L[ℝ] F}
    {τ β α₀ ν : ℝ} {v : E}
    (hr : HasFDerivAt r (J v) v) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hν : 0 < ν) (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖) :
    ∃ m : ℕ, NlsArmijoCond r J β v (nlsGaussNewtonStep (J v) (r v)) (τ ^ m * α₀) :=
  exists_nlsArmijoCond_of_isGaussNewtonStep hr hτ₀ hτ₁ hβ₁ hα₀ hν hJ
    (isGaussNewtonStep_nlsGaussNewtonStep hν hJ)

/-- When an Armijo exponent exists, `τ ^ nlsArmijoExp r J τ β α₀ v s * α₀` satisfies
`NlsArmijoCond r J β v s`. -/
theorem nlsArmijoCond_pow_nlsArmijoExp {r : E → F} {J : E → E →L[ℝ] F} {τ β α₀ : ℝ} {v s : E}
    (hex : ∃ m : ℕ, NlsArmijoCond r J β v s (τ ^ m * α₀)) :
    NlsArmijoCond r J β v s (τ ^ nlsArmijoExp r J τ β α₀ v s * α₀) := by
  classical
  rw [nlsArmijoExp_def]
  simp only [hex, ↓reduceDIte]
  exact @Nat.find_spec (fun m : ℕ ↦ NlsArmijoCond r J β v s (τ ^ m * α₀))
    (fun _ ↦ Classical.propDecidable _) hex

/-- Minimality of `PaperLib.Optimization.nlsArmijoExp`: every strictly smaller exponent fails
Armijo. -/
theorem not_nlsArmijoCond_of_lt_nlsArmijoExp {r : E → F} {J : E → E →L[ℝ] F} {τ β α₀ : ℝ}
    {v s : E} {m : ℕ} (hm : m < nlsArmijoExp r J τ β α₀ v s) :
    ¬ NlsArmijoCond r J β v s (τ ^ m * α₀) := by
  classical
  by_cases hex : ∃ n : ℕ, NlsArmijoCond r J β v s (τ ^ n * α₀)
  · rw [nlsArmijoExp_def] at hm
    simp only [hex, ↓reduceDIte] at hm
    exact @Nat.find_min (fun n : ℕ ↦ NlsArmijoCond r J β v s (τ ^ n * α₀))
      (fun _ ↦ Classical.propDecidable _) hex m hm
  · rw [nlsArmijoExp_def] at hm
    simp only [hex, ↓reduceDIte] at hm
    exact absurd hm (Nat.not_lt_zero m)

/-- If the initial trial stepsize `α₀` satisfies `NlsArmijoCond`, then `nlsArmijoExp = 0`. -/
theorem nlsArmijoExp_eq_zero_of_init {r : E → F} {J : E → E →L[ℝ] F} {τ β α₀ : ℝ} {v s : E}
    (h0 : NlsArmijoCond r J β v s α₀) :
    nlsArmijoExp r J τ β α₀ v s = 0 := by
  have h0' : NlsArmijoCond r J β v s (τ ^ 0 * α₀) := by simpa using h0
  have hex : ∃ m : ℕ, NlsArmijoCond r J β v s (τ ^ m * α₀) := ⟨0, h0'⟩
  classical
  rw [nlsArmijoExp_def]
  simp only [hex, ↓reduceDIte]
  exact Nat.eq_zero_of_le_zero
    (@Nat.find_min' (fun m : ℕ ↦ NlsArmijoCond r J β v s (τ ^ m * α₀))
      (fun _ ↦ Classical.propDecidable _) hex 0 h0')

/-- Along a zero search direction `s = 0`, the backtracking exponent is `0`. -/
@[simp, grind =]
theorem nlsArmijoExp_zero_dir (r : E → F) (J : E → E →L[ℝ] F) (τ β α₀ : ℝ) (v : E) :
    nlsArmijoExp r J τ β α₀ v 0 = 0 :=
  nlsArmijoExp_eq_zero_of_init (nlsArmijoCond_zero_step r J β v α₀)

/-- Backtracking-Armijo stepsize `τ ^ nlsArmijoExp r J τ β α₀ v s * α₀`. -/
noncomputable def nlsArmijoStepsize (r : E → F) (J : E → E →L[ℝ] F) (τ β α₀ : ℝ) (v s : E) : ℝ :=
  τ ^ nlsArmijoExp r J τ β α₀ v s * α₀

/-- Defining formula for `PaperLib.Optimization.nlsArmijoStepsize`. -/
theorem nlsArmijoStepsize_def (r : E → F) (J : E → E →L[ℝ] F) (τ β α₀ : ℝ) (v s : E) :
    nlsArmijoStepsize r J τ β α₀ v s = τ ^ nlsArmijoExp r J τ β α₀ v s * α₀ := by rfl

/-- Positivity of `PaperLib.Optimization.nlsArmijoStepsize` whenever `0 < τ` and `0 < α₀`. -/
theorem nlsArmijoStepsize_pos {r : E → F} {J : E → E →L[ℝ] F} {τ β α₀ : ℝ} {v s : E}
    (hτ : 0 < τ) (hα₀ : 0 < α₀) :
    0 < nlsArmijoStepsize r J τ β α₀ v s := by
  rw [nlsArmijoStepsize_def]
  exact mul_pos (pow_pos hτ _) hα₀

/-- When an Armijo exponent exists, `nlsArmijoStepsize r J τ β α₀ v s` satisfies `NlsArmijoCond`. -/
theorem nlsArmijoCond_nlsArmijoStepsize {r : E → F} {J : E → E →L[ℝ] F} {τ β α₀ : ℝ} {v s : E}
    (hex : ∃ m : ℕ, NlsArmijoCond r J β v s (τ ^ m * α₀)) :
    NlsArmijoCond r J β v s (nlsArmijoStepsize r J τ β α₀ v s) := by
  rw [nlsArmijoStepsize_def]
  exact nlsArmijoCond_pow_nlsArmijoExp hex

/-- If the initial trial stepsize `α₀` satisfies `NlsArmijoCond`, then
`nlsArmijoStepsize r J τ β α₀ v s = α₀`. -/
theorem nlsArmijoStepsize_eq_init_of_nlsArmijoCond {r : E → F} {J : E → E →L[ℝ] F}
    {τ β α₀ : ℝ} {v s : E} (h0 : NlsArmijoCond r J β v s α₀) :
    nlsArmijoStepsize r J τ β α₀ v s = α₀ := by
  rw [nlsArmijoStepsize_def, nlsArmijoExp_eq_zero_of_init h0, pow_zero, one_mul]

/-- Along a zero search direction `s = 0`, `nlsArmijoStepsize` equals the initial stepsize `α₀`. -/
@[simp, grind =]
theorem nlsArmijoStepsize_zero_dir (r : E → F) (J : E → E →L[ℝ] F) (τ β α₀ : ℝ) (v : E) :
    nlsArmijoStepsize r J τ β α₀ v 0 = α₀ :=
  nlsArmijoStepsize_eq_init_of_nlsArmijoCond (nlsArmijoCond_zero_step r J β v α₀)

/-- Backtracking-Armijo Gauss–Newton iterate sequence starting at `v₀`:
`v_{k+1} = v_k + α_k • s_k` where `s_k = nlsGaussNewtonStep (J v_k) (r v_k)` and
`α_k = nlsArmijoStepsize r J τ β α₀ v_k s_k`. -/
noncomputable def gaussNewtonArmijoSeq (r : E → F) (J : E → E →L[ℝ] F)
    (τ β α₀ : ℝ) (v₀ : E) : ℕ → E
  | 0 => v₀
  | k + 1 =>
    let vk := gaussNewtonArmijoSeq r J τ β α₀ v₀ k
    let sk := nlsGaussNewtonStep (J vk) (r vk)
    vk + nlsArmijoStepsize r J τ β α₀ vk sk • sk

/-- Initial iterate of `PaperLib.Optimization.gaussNewtonArmijoSeq`. -/
@[simp, grind =]
theorem gaussNewtonArmijoSeq_zero (r : E → F) (J : E → E →L[ℝ] F) (τ β α₀ : ℝ) (v₀ : E) :
    gaussNewtonArmijoSeq r J τ β α₀ v₀ 0 = v₀ := by rfl

/-- One-step recurrence for `PaperLib.Optimization.gaussNewtonArmijoSeq`. -/
@[grind =]
theorem gaussNewtonArmijoSeq_succ (r : E → F) (J : E → E →L[ℝ] F)
    (τ β α₀ : ℝ) (v₀ : E) (k : ℕ) :
    gaussNewtonArmijoSeq r J τ β α₀ v₀ (k + 1) =
      gaussNewtonArmijoSeq r J τ β α₀ v₀ k +
        nlsArmijoStepsize r J τ β α₀ (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)
          (nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
            (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))) •
          nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
            (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)) := by rfl

/-- When `α₀ = 1` satisfies `NlsArmijoCond` at iterate `k`, the damped step coincides with the
undamped Gauss–Newton step `v_k + nlsGaussNewtonStep (J v_k) (r v_k)`. -/
theorem gaussNewtonArmijoSeq_succ_eq_add_nlsGaussNewtonStep {r : E → F} {J : E → E →L[ℝ] F}
    {τ β : ℝ} {v₀ : E} {k : ℕ}
    (h1 : NlsArmijoCond r J β (gaussNewtonArmijoSeq r J τ β 1 v₀ k)
      (nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β 1 v₀ k))
        (r (gaussNewtonArmijoSeq r J τ β 1 v₀ k))) 1) :
    gaussNewtonArmijoSeq r J τ β 1 v₀ (k + 1) =
      gaussNewtonArmijoSeq r J τ β 1 v₀ k +
        nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β 1 v₀ k))
          (r (gaussNewtonArmijoSeq r J τ β 1 v₀ k)) := by
  rw [gaussNewtonArmijoSeq_succ, nlsArmijoStepsize_eq_init_of_nlsArmijoCond h1, one_smul]

/-- At a stationary iterate (`nlsGrad r J v_k = 0`) under Jacobian coercivity, the next
backtracking-Armijo Gauss–Newton iterate remains fixed at `v_k`. -/
theorem gaussNewtonArmijoSeq_succ_eq_self_of_grad_eq_zero {r : E → F} {J : E → E →L[ℝ] F}
    {τ β α₀ ν : ℝ} {v₀ : E} {k : ℕ} (hν : 0 < ν)
    (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) z‖)
    (hg : nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) = 0) :
    gaussNewtonArmijoSeq r J τ β α₀ v₀ (k + 1) = gaussNewtonArmijoSeq r J τ β α₀ v₀ k := by
  have hg' : (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)).adjoint
      (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)) = 0 := by rwa [← nlsGrad_def]
  rw [gaussNewtonArmijoSeq_succ, nlsGaussNewtonStep_eq_zero_of_grad_eq_zero hν hJ hg', smul_zero,
    add_zero]

/-- Monotonic one-step objective decrease along `PaperLib.Optimization.gaussNewtonArmijoSeq` under
Fréchet differentiability and Jacobian coercivity at iterate `k`. -/
theorem nlsObjective_gaussNewtonArmijoSeq_succ_le {r : E → F} {J : E → E →L[ℝ] F}
    {τ β α₀ ν : ℝ} {v₀ : E} {k : ℕ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hα₀ : 0 < α₀) (hν : 0 < ν)
    (hr : HasFDerivAt r (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
      (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
    (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) z‖) :
    nlsObjective r (gaussNewtonArmijoSeq r J τ β α₀ v₀ (k + 1)) ≤
      nlsObjective r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) := by
  set vk := gaussNewtonArmijoSeq r J τ β α₀ v₀ k
  set sk := nlsGaussNewtonStep (J vk) (r vk)
  have hex := exists_nlsArmijoCond_nlsGaussNewtonStep hr hτ₀ hτ₁ hβ₁ hα₀ hν hJ
  have harm := nlsArmijoCond_iff.1 (nlsArmijoCond_nlsArmijoStepsize hex)
  have hinner : ⟪nlsGrad r J vk, sk⟫ = -‖J vk sk‖ ^ 2 := by
    rw [nlsGrad_def]
    exact inner_grad_eq_neg_norm_apply_sq (isGaussNewtonStep_nlsGaussNewtonStep (r := r vk) hν hJ)
  have hα : 0 < nlsArmijoStepsize r J τ β α₀ vk sk := nlsArmijoStepsize_pos hτ₀ hα₀
  have hnonpos : β * nlsArmijoStepsize r J τ β α₀ vk sk * ⟪nlsGrad r J vk, sk⟫ ≤ 0 := by
    rw [hinner]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hβ₀ hα).le (neg_nonpos.2 (sq_nonneg _))
  rw [gaussNewtonArmijoSeq_succ]
  linarith

/-- Strict one-step objective decrease along `PaperLib.Optimization.gaussNewtonArmijoSeq` at any
non-stationary iterate (`nlsGrad r J v_k ≠ 0`) under Fréchet differentiability and Jacobian
coercivity. -/
theorem nlsObjective_gaussNewtonArmijoSeq_succ_lt {r : E → F} {J : E → E →L[ℝ] F}
    {τ β α₀ ν : ℝ} {v₀ : E} {k : ℕ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hα₀ : 0 < α₀) (hν : 0 < ν)
    (hr : HasFDerivAt r (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
      (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
    (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) z‖)
    (hg : nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) ≠ 0) :
    nlsObjective r (gaussNewtonArmijoSeq r J τ β α₀ v₀ (k + 1)) <
      nlsObjective r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) := by
  set vk := gaussNewtonArmijoSeq r J τ β α₀ v₀ k
  set sk := nlsGaussNewtonStep (J vk) (r vk)
  have hex := exists_nlsArmijoCond_nlsGaussNewtonStep hr hτ₀ hτ₁ hβ₁ hα₀ hν hJ
  have harm := nlsArmijoCond_iff.1 (nlsArmijoCond_nlsArmijoStepsize hex)
  have hg' : (J vk).adjoint (r vk) ≠ 0 := by rwa [← nlsGrad_def]
  have hlt : ⟪nlsGrad r J vk, sk⟫ < 0 := by
    rw [nlsGrad_def]
    exact inner_grad_lt_zero hν hJ hg' (isGaussNewtonStep_nlsGaussNewtonStep (r := r vk) hν hJ)
  have hα : 0 < nlsArmijoStepsize r J τ β α₀ vk sk := nlsArmijoStepsize_pos hτ₀ hα₀
  have hneg : β * nlsArmijoStepsize r J τ β α₀ vk sk * ⟪nlsGrad r J vk, sk⟫ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hβ₀ hα) hlt
  rw [gaussNewtonArmijoSeq_succ]
  linarith

/-- Sublevel-set invariance: if `r` is Fréchet differentiable with `ν`-coercive Jacobian across
`nlsLevelSet r v₀`, then every iterate of `gaussNewtonArmijoSeq r J τ β α₀ v₀` remains in
`nlsLevelSet r v₀`. -/
theorem gaussNewtonArmijoSeq_mem_nlsLevelSet {r : E → F} {J : E → E →L[ℝ] F}
    {τ β α₀ ν : ℝ} {v₀ : E}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hα₀ : 0 < α₀) (hν : 0 < ν)
    (hr : ∀ v ∈ nlsLevelSet r v₀, HasFDerivAt r (J v) v)
    (hJ : ∀ v ∈ nlsLevelSet r v₀, ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖) :
    ∀ k : ℕ, gaussNewtonArmijoSeq r J τ β α₀ v₀ k ∈ nlsLevelSet r v₀ := by
  intro k
  induction k with
  | zero =>
    rw [gaussNewtonArmijoSeq_zero]
    exact self_mem_nlsLevelSet r v₀
  | succ k ih =>
    have hle := nlsObjective_gaussNewtonArmijoSeq_succ_le hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hν
      (hr _ ih) (hJ _ ih)
    exact (mem_nlsLevelSet_iff r v₀ _).2 (hle.trans ((mem_nlsLevelSet_iff r v₀ _).1 ih))

/-- Under Fréchet differentiability and Jacobian coercivity on `nlsLevelSet r v₀`, the objective
sequence `k ↦ nlsObjective r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)` is nonincreasing. -/
theorem antitone_nlsObjective_gaussNewtonArmijoSeq {r : E → F} {J : E → E →L[ℝ] F}
    {τ β α₀ ν : ℝ} {v₀ : E}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hα₀ : 0 < α₀) (hν : 0 < ν)
    (hr : ∀ v ∈ nlsLevelSet r v₀, HasFDerivAt r (J v) v)
    (hJ : ∀ v ∈ nlsLevelSet r v₀, ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖) :
    Antitone (fun k : ℕ ↦ nlsObjective r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hmem := gaussNewtonArmijoSeq_mem_nlsLevelSet hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hν hr hJ k
  exact nlsObjective_gaussNewtonArmijoSeq_succ_le hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hν (hr _ hmem) (hJ _ hmem)

end ArmijoDefs

/-! ### Uniform stepsize lower bounds -/

section StepsizeLowerBounds

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma lt_of_not_nlsArmijoCond_of_quad_upper {r : E → F} {J : E → E →L[ℝ] F}
    {v s : E} {β L_g ν α' : ℝ}
    (hβ₁ : β < 1) (hLg : 0 < L_g) (hν : 0 < ν) (hα' : 0 < α')
    (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖) (hs : IsGaussNewtonStep (J v) (r v) s)
    (hfail : ¬ NlsArmijoCond r J β v s α')
    (hquad : nlsObjective r (v + α' • s) ≤
      nlsObjective r v + ⟪nlsGrad r J v, α' • s⟫ + (L_g / 2) * ‖α' • s‖ ^ 2) :
    2 * (1 - β) * ν ^ 2 / L_g < α' := by
  have hs0 : s ≠ 0 := by
    intro h0
    exact hfail (h0 ▸ nlsArmijoCond_zero_step r J β v α')
  have hgt : nlsObjective r v + β * α' * ⟪nlsGrad r J v, s⟫ < nlsObjective r (v + α' • s) :=
    not_le.1 (mt nlsArmijoCond_iff.2 hfail)
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα'.le, mul_pow] at hquad
  have hdesc : ⟪nlsGrad r J v, s⟫ ≤ -(ν ^ 2) * ‖s‖ ^ 2 := by
    rw [nlsGrad_def]
    exact inner_grad_le_neg_sq_mul_norm_sq hν.le hJ hs
  have h1 : (1 - β) * α' * (ν ^ 2 * ‖s‖ ^ 2) ≤ (1 - β) * α' * (-⟪nlsGrad r J v, s⟫) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sub_pos.2 hβ₁).le hα'.le)
  have h2 : (1 - β) * α' * (-⟪nlsGrad r J v, s⟫) < (L_g / 2) * (α' ^ 2 * ‖s‖ ^ 2) := by
    linarith [hgt, hquad]
  have hpos : 0 < α' * ‖s‖ ^ 2 := mul_pos hα' (sq_pos_of_pos (norm_pos_iff.2 hs0))
  have hcanc : 2 * (1 - β) * ν ^ 2 < α' * L_g := by
    have hmul : (2 * (1 - β) * ν ^ 2) * (α' * ‖s‖ ^ 2) < (α' * L_g) * (α' * ‖s‖ ^ 2) := by
      linarith [h1.trans_lt h2]
    exact lt_of_mul_lt_mul_right hmul hpos.le
  exact (div_lt_iff₀ hLg).2 hcanc

/-- Uniform positive lower bound on the backtracking-Armijo stepsize along the Gauss–Newton step
under global `L_g`-smoothness (`TauCeti.HasLipschitzGrad L_g (nlsObjective r) (nlsGrad r J)`) and
pointwise Jacobian coercivity `∀ z, ν * ‖z‖ ≤ ‖J v z‖` (`0 < ν`):
`min α₀ (2 * τ * (1 - β) * ν ^ 2 / L_g) ≤ nlsArmijoStepsize r J τ β α₀ v (nlsGaussNewtonStep ...)`.
-/
theorem min_le_nlsArmijoStepsize_nlsGaussNewtonStep {r : E → F} {J : E → E →L[ℝ] F}
    {v : E} {τ β α₀ L_g ν : ℝ}
    (hτ₀ : 0 < τ) (hβ₁ : β < 1) (hα₀ : 0 < α₀) (hLg : 0 < L_g)
    (hsmooth : TauCeti.HasLipschitzGrad L_g (nlsObjective r) (nlsGrad r J))
    (hν : 0 < ν) (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖) :
    min α₀ (2 * τ * (1 - β) * ν ^ 2 / L_g) ≤
      nlsArmijoStepsize r J τ β α₀ v (nlsGaussNewtonStep (J v) (r v)) := by
  set s := nlsGaussNewtonStep (J v) (r v)
  cases hm : nlsArmijoExp r J τ β α₀ v s with
  | zero =>
    rw [nlsArmijoStepsize_def, hm, pow_zero, one_mul]
    exact min_le_left _ _
  | succ n =>
    have hfail := not_nlsArmijoCond_of_lt_nlsArmijoExp
      (show n < nlsArmijoExp r J τ β α₀ v s by omega)
    have hα' : 0 < τ ^ n * α₀ := mul_pos (pow_pos hτ₀ n) hα₀
    have hquad : nlsObjective r (v + (τ ^ n * α₀) • s) ≤
        nlsObjective r v + ⟪nlsGrad r J v, (τ ^ n * α₀) • s⟫ +
          (L_g / 2) * ‖(τ ^ n * α₀) • s‖ ^ 2 := by
      simpa [add_sub_cancel_left] using
        hsmooth.apply_le_add_inner_add_div_norm_sq v (v + (τ ^ n * α₀) • s)
    have hgt := lt_of_not_nlsArmijoCond_of_quad_upper hβ₁ hLg hν hα' hJ
      (isGaussNewtonStep_nlsGaussNewtonStep hν hJ) hfail hquad
    have hmul : τ * (2 * (1 - β) * ν ^ 2 / L_g) < τ ^ (n + 1) * α₀ := by
      calc
        τ * (2 * (1 - β) * ν ^ 2 / L_g) < τ * (τ ^ n * α₀) := mul_lt_mul_of_pos_left hgt hτ₀
        _ = τ ^ (n + 1) * α₀ := by rw [pow_succ]; ring
    rw [nlsArmijoStepsize_def, hm]
    refine (min_le_right _ _).trans ?_
    linarith [show 2 * τ * (1 - β) * ν ^ 2 / L_g = τ * (2 * (1 - β) * ν ^ 2 / L_g) by ring]

/-- Global nonlinear least-squares stepsize lower bound: under `‖r w‖ ≤ ω`, global `L_r`- and
`L_J`-Lipschitz continuity of `r` and `J` (`0 < L_r`, `0 ≤ ω`, `0 ≤ L_J`), and `ν`-coercivity at
`v`, the accepted backtracking-Armijo stepsize is bounded below by
`min α₀ (2 * τ * (1 - β) * ν ^ 2 / (L_r ^ 2 + ω * L_J))`. -/
theorem min_le_nlsArmijoStepsize_of_lipschitz {r : E → F} {J : E → E →L[ℝ] F}
    {v : E} {τ β α₀ ω L_r L_J ν : ℝ}
    (hτ₀ : 0 < τ) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hω : 0 ≤ ω) (hLr : 0 < L_r) (hLJ : 0 ≤ L_J) (hν : 0 < ν)
    (hr_bdd : ∀ w : E, ‖r w‖ ≤ ω)
    (hr_deriv : ∀ w : E, HasFDerivAt r (J w) w)
    (hr_lip : ∀ x y : E, ‖r x - r y‖ ≤ L_r * ‖x - y‖)
    (hJ_lip : ∀ x y : E, ‖J x - J y‖ ≤ L_J * ‖x - y‖)
    (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖) :
    min α₀ (2 * τ * (1 - β) * ν ^ 2 / (L_r ^ 2 + ω * L_J)) ≤
      nlsArmijoStepsize r J τ β α₀ v (nlsGaussNewtonStep (J v) (r v)) := by
  have hLg : 0 < L_r ^ 2 + ω * L_J := by nlinarith [sq_pos_of_pos hLr]
  have hsmooth := hasLipschitzGrad_nlsObjective hω hLr.le hLJ hr_bdd hr_deriv hr_lip hJ_lip
  exact min_le_nlsArmijoStepsize_nlsGaussNewtonStep hτ₀ hβ₁ hα₀ hLg hsmooth hν hJ

end StepsizeLowerBounds

section BallHelpers

section MetricBall

variable {E : Type*} [PseudoMetricSpace E]

private lemma ball_half_subset_of_ball_subset {N : Set E} {u w : E} {δ : ℝ}
    (hball : Metric.ball u δ ⊆ N) (hw : w ∈ Metric.ball u (δ / 2)) :
    Metric.ball w (δ / 2) ⊆ N := by
  intro z hz
  refine hball (Metric.mem_ball.2 ?_)
  calc
    dist z u ≤ dist z w + dist w u := dist_triangle z w u
    _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.1 hz) (Metric.mem_ball.1 hw)
    _ = δ := add_halves δ

end MetricBall

section NormedBall

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma norm_J_le_on_ball_half {r : E → F} {J : E → E →L[ℝ] F} {N : Set E}
    {u w : E} {δ L_r : ℝ} (hδ : 0 < δ) (hLr : 0 ≤ L_r)
    (hball : Metric.ball u δ ⊆ N) (hw : w ∈ Metric.ball u (δ / 2))
    (hr_deriv : ∀ x ∈ N, HasFDerivAt r (J x) x)
    (hr_lip : ∀ x ∈ N, ∀ y ∈ N, ‖r x - r y‖ ≤ L_r * ‖x - y‖) :
    ‖J w‖ ≤ L_r := by
  have hsub := ball_half_subset_of_ball_subset hball hw
  exact norm_fderiv_le_of_lipschitzOn_ball (half_pos hδ) hLr
    (hr_deriv w (hsub (Metric.mem_ball_self (half_pos hδ))))
    fun x hx y hy ↦ hr_lip x (hsub hx) y (hsub hy)

end NormedBall

end BallHelpers

section ThickenedStepsize

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Local `δ`-thickened sublevel stepsize lower bound: if `Metric.ball u δ ⊆ N` (`0 < δ`) at
`u ∈ nlsLevelSet r v₀`, where `r` is Fréchet differentiable and `L_r`-Lipschitz on `N` (`0 < L_r`),
`J` is `L_J`-Lipschitz on `N` (`0 ≤ L_J`), and `J u` is `ν`-coercive (`0 < ν`), then
`nlsArmijoStepsize r J τ β α₀ u (nlsGaussNewtonStep (J u) (r u))` is bounded below by an explicit
positive constant depending only on `(α₀, τ, β, δ, L_r, L_J, ν, ‖r v₀‖)`. -/
theorem min_le_nlsArmijoStepsize_of_thickening {r : E → F} {J : E → E →L[ℝ] F}
    {N : Set E} {v₀ u : E} {τ β α₀ δ L_r L_J ν : ℝ}
    (hτ₀ : 0 < τ) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hδ : 0 < δ) (hLr : 0 < L_r) (hLJ : 0 ≤ L_J) (hν : 0 < ν)
    (hu : u ∈ nlsLevelSet r v₀) (hball : Metric.ball u δ ⊆ N)
    (hr_deriv : ∀ v ∈ N, HasFDerivAt r (J v) v)
    (hr_lip : ∀ x ∈ N, ∀ y ∈ N, ‖r x - r y‖ ≤ L_r * ‖x - y‖)
    (hJ_lip : ∀ x ∈ N, ∀ y ∈ N, ‖J x - J y‖ ≤ L_J * ‖x - y‖)
    (hJ_coerc : ∀ z : E, ν * ‖z‖ ≤ ‖J u z‖) :
    min α₀ (min (2 * τ * (1 - β) * ν ^ 2 / (L_r ^ 2 + (‖r v₀‖ + L_r * δ) * L_J))
      (τ * (δ / 2) / max (L_r * ‖r v₀‖ / ν ^ 2) 1)) ≤
      nlsArmijoStepsize r J τ β α₀ u (nlsGaussNewtonStep (J u) (r u)) := by
  set s := nlsGaussNewtonStep (J u) (r u)
  set ω_δ := ‖r v₀‖ + L_r * δ
  set L_g := L_r ^ 2 + ω_δ * L_J
  set M_s := max (L_r * ‖r v₀‖ / ν ^ 2) 1
  have hω_nonneg : 0 ≤ ω_δ := by positivity
  have hLg_pos : 0 < L_g := by nlinarith [sq_pos_of_pos hLr]
  have hMs_pos : 0 < M_s := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  cases hm : nlsArmijoExp r J τ β α₀ u s with
  | zero =>
    rw [nlsArmijoStepsize_def, hm, pow_zero, one_mul]
    exact min_le_left _ _
  | succ n =>
    have hfail := not_nlsArmijoCond_of_lt_nlsArmijoExp
      (show n < nlsArmijoExp r J τ β α₀ u s by omega)
    set α' := τ ^ n * α₀
    have hα' : 0 < α' := mul_pos (pow_pos hτ₀ n) hα₀
    have hhs := isGaussNewtonStep_nlsGaussNewtonStep (r := r u) hν hJ_coerc
    have hu_half : u ∈ Metric.ball u (δ / 2) := Metric.mem_ball_self (half_pos hδ)
    have hJu : ‖J u‖ ≤ L_r := norm_J_le_on_ball_half hδ hLr.le hball hu_half hr_deriv hr_lip
    have hru : ‖r u‖ ≤ ‖r v₀‖ := (mem_nlsLevelSet_iff_norm_le r v₀ u).1 hu
    have hs_le : ‖s‖ ≤ M_s := by
      have h1 : ‖s‖ ≤ ‖(J u).adjoint (r u)‖ / ν ^ 2 := norm_step_le_of_coercive hν hJ_coerc hhs
      have h2 : ‖(J u).adjoint (r u)‖ ≤ L_r * ‖r v₀‖ := by
        calc
          ‖(J u).adjoint (r u)‖ ≤ ‖(J u).adjoint‖ * ‖r u‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖J u‖ * ‖r u‖ := by simp only [LinearIsometryEquiv.norm_map]
          _ ≤ L_r * ‖r v₀‖ := mul_le_mul hJu hru (norm_nonneg _) hLr.le
      exact (h1.trans (div_le_div_of_nonneg_right h2 (sq_pos_of_pos hν).le)).trans (le_max_left _ 1)
    by_cases hseg : δ / 2 ≤ α' * ‖s‖
    · have h1 : δ / 2 ≤ α' * M_s := hseg.trans (mul_le_mul_of_nonneg_left hs_le hα'.le)
      have h2 : (δ / 2) / M_s ≤ α' := (div_le_iff₀ hMs_pos).2 h1
      have h3 : τ * (δ / 2) / M_s ≤ τ ^ (n + 1) * α₀ := by
        calc
          τ * (δ / 2) / M_s = τ * ((δ / 2) / M_s) := by ring
          _ ≤ τ * α' := mul_le_mul_of_nonneg_left h2 hτ₀.le
          _ = τ ^ (n + 1) * α₀ := by dsimp only [α']; rw [pow_succ]; ring
      rw [nlsArmijoStepsize_def, hm]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans h3
    · push Not at hseg
      have hmem_half : ∀ t ∈ Icc (0 : ℝ) 1, u + t • (α' • s) ∈ Metric.ball u (δ / 2) := by
        intro t ht
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
          Real.norm_of_nonneg ht.1, Real.norm_of_nonneg hα'.le]
        calc
          t * (α' * ‖s‖) ≤ 1 * (α' * ‖s‖) :=
            mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hα'.le (norm_nonneg s))
          _ = α' * ‖s‖ := one_mul _
          _ < δ / 2 := hseg
      have hquad : nlsObjective r (u + α' • s) ≤
          nlsObjective r u + ⟪nlsGrad r J u, α' • s⟫ + (L_g / 2) * ‖α' • s‖ ^ 2 := by
        refine nlsObjective_add_le_of_lipschitzOn_segment
          (fun t ht ↦ hr_deriv _ ((ball_half_subset_of_ball_subset hball hu_half) (hmem_half t ht)))
          fun t ht ↦ ?_
        set w := u + t • (α' • s)
        have hw_half : w ∈ Metric.ball u (δ / 2) := hmem_half t ht
        have hwN : w ∈ N := (ball_half_subset_of_ball_subset hball hu_half) hw_half
        have huN : u ∈ N := hball (Metric.mem_ball_self hδ)
        have hJw : ‖J w‖ ≤ L_r := norm_J_le_on_ball_half hδ hLr.le hball hw_half hr_deriv hr_lip
        have hru_ω : ‖r u‖ ≤ ω_δ := by
          dsimp only [ω_δ]
          linarith [hru, mul_pos hLr hδ]
        have hsplit : nlsGrad r J w - nlsGrad r J u =
            (J w).adjoint (r w - r u) + (J w - J u).adjoint (r u) := by
          simp only [nlsGrad_def, map_sub, FunLike.coe_sub, Pi.sub_apply]
          abel
        have hwu_norm : ‖w - u‖ = t * ‖α' • s‖ := by
          dsimp only [w]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        rw [hsplit]
        calc
          ‖(J w).adjoint (r w - r u) + (J w - J u).adjoint (r u)‖
              ≤ ‖(J w).adjoint (r w - r u)‖ + ‖(J w - J u).adjoint (r u)‖ := norm_add_le _ _
          _ ≤ ‖(J w).adjoint‖ * ‖r w - r u‖ + ‖(J w - J u).adjoint‖ * ‖r u‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
          _ = ‖J w‖ * ‖r w - r u‖ + ‖J w - J u‖ * ‖r u‖ := by
            simp only [LinearIsometryEquiv.norm_map]
          _ ≤ L_r * (L_r * ‖w - u‖) + (L_J * ‖w - u‖) * ω_δ :=
            add_le_add
              (mul_le_mul hJw (hr_lip w hwN u huN) (norm_nonneg _) hLr.le)
              (mul_le_mul (hJ_lip w hwN u huN) hru_ω (norm_nonneg _)
                (mul_nonneg hLJ (norm_nonneg _)))
          _ = L_g * (t * ‖α' • s‖) := by rw [hwu_norm]; dsimp only [L_g]; ring
      have hgt := lt_of_not_nlsArmijoCond_of_quad_upper hβ₁ hLg_pos hν hα' hJ_coerc hhs hfail hquad
      have hmul : 2 * τ * (1 - β) * ν ^ 2 / L_g ≤ τ ^ (n + 1) * α₀ := by
        have hlt : τ * (2 * (1 - β) * ν ^ 2 / L_g) < τ ^ (n + 1) * α₀ := by
          calc
            τ * (2 * (1 - β) * ν ^ 2 / L_g) < τ * α' := mul_lt_mul_of_pos_left hgt hτ₀
            _ = τ ^ (n + 1) * α₀ := by dsimp only [α']; rw [pow_succ]; ring
        linarith [show 2 * τ * (1 - β) * ν ^ 2 / L_g = τ * (2 * (1 - β) * ν ^ 2 / L_g) by ring]
      rw [nlsArmijoStepsize_def, hm]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans hmul

end ThickenedStepsize

/-! ### Zoutendijk summability and global convergence -/

section ZoutendijkConvergence

section NormedTendsto

variable {E : Type*} [NormedAddCommGroup E]

private lemma tendsto_zero_of_summable_norm_sq {a : ℕ → E}
    (hsum : Summable (fun k : ℕ ↦ ‖a k‖ ^ 2)) :
    Tendsto a atTop (𝓝 0) := by
  have hsq : Tendsto (fun k : ℕ ↦ ‖a k‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (‖a k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  have hnorm : Tendsto (fun k : ℕ ↦ ‖a k‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm

end NormedTendsto

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma summable_descentCosine_mul_norm_of_stepsize_lb {r : E → F} {J : E → E →L[ℝ] F}
    {v₀ : E} {τ β α₀ ν α_min : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hν : 0 < ν) (hα_min : 0 < α_min)
    (hr_deriv : ∀ k : ℕ, HasFDerivAt r (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
      (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
    (hJ_coerc : ∀ k : ℕ, ∀ z : E, ν * ‖z‖ ≤ ‖J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) z‖)
    (hα_lb : ∀ k : ℕ, α_min ≤ nlsArmijoStepsize r J τ β α₀ (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)
      (nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
        (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)))) :
    Summable (fun k : ℕ ↦
      descentCosine (nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
        (nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
          (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))) *
      ‖nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)‖ *
      ‖nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
        (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))‖) := by
  let vk : ℕ → E := gaussNewtonArmijoSeq r J τ β α₀ v₀
  let gk : ℕ → E := fun k ↦ nlsGrad r J (vk k)
  let sk : ℕ → E := fun k ↦ nlsGaussNewtonStep (J (vk k)) (r (vk k))
  let tk : ℕ → ℝ := fun k ↦ descentCosine (gk k) (sk k) * ‖gk k‖ * ‖sk k‖
  have htk_eq : ∀ k : ℕ, tk k = ‖J (vk k) (sk k)‖ ^ 2 := fun k ↦ by
    dsimp only [tk, gk, sk]
    rw [descentCosine_mul_norm_mul_norm, inner_neg_left, nlsGrad_def,
      inner_grad_eq_neg_norm_apply_sq (isGaussNewtonStep_nlsGaussNewtonStep hν (hJ_coerc k)),
      neg_neg]
  have htk_nonneg : ∀ k : ℕ, 0 ≤ tk k := fun k ↦ by rw [htk_eq k]; positivity
  have hstep_le : ∀ k : ℕ,
      tk k ≤ (nlsObjective r (vk k) - nlsObjective r (vk (k + 1))) / (β * α_min) := fun k ↦ by
    have hex := exists_nlsArmijoCond_nlsGaussNewtonStep (hr_deriv k) hτ₀ hτ₁ hβ₁ hα₀ hν (hJ_coerc k)
    have harm : nlsObjective r (vk k + nlsArmijoStepsize r J τ β α₀ (vk k) (sk k) • sk k) ≤
        nlsObjective r (vk k) +
          β * nlsArmijoStepsize r J τ β α₀ (vk k) (sk k) * ⟪gk k, sk k⟫ :=
      nlsArmijoCond_iff.1 (nlsArmijoCond_nlsArmijoStepsize hex)
    have hinner : ⟪gk k, sk k⟫ = -tk k := by
      rw [htk_eq k]
      dsimp only [gk, sk]
      rw [nlsGrad_def]
      exact inner_grad_eq_neg_norm_apply_sq
        (isGaussNewtonStep_nlsGaussNewtonStep (r := r (vk k)) hν (hJ_coerc k))
    have h1 : β * nlsArmijoStepsize r J τ β α₀ (vk k) (sk k) * tk k ≤
        nlsObjective r (vk k) - nlsObjective r (vk (k + 1)) := by
      have hsucc : vk (k + 1) = vk k + nlsArmijoStepsize r J τ β α₀ (vk k) (sk k) • sk k :=
        gaussNewtonArmijoSeq_succ r J τ β α₀ v₀ k
      rw [hsucc]
      rw [hinner, mul_neg] at harm
      linarith
    have h2 : (β * α_min) * tk k ≤ β * nlsArmijoStepsize r J τ β α₀ (vk k) (sk k) * tk k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hα_lb k) hβ₀.le) (htk_nonneg k)
    exact (le_div_iff₀' (mul_pos hβ₀ hα_min)).2 (h2.trans h1)
  refine summable_of_sum_range_le htk_nonneg (c := nlsObjective r v₀ / (β * α_min)) fun n ↦ ?_
  calc
    ∑ k ∈ Finset.range n, tk k
        ≤ ∑ k ∈ Finset.range n,
          (nlsObjective r (vk k) - nlsObjective r (vk (k + 1))) / (β * α_min) :=
      Finset.sum_le_sum fun k _ ↦ hstep_le k
    _ = (∑ k ∈ Finset.range n,
          (nlsObjective r (vk k) - nlsObjective r (vk (k + 1)))) / (β * α_min) :=
      (Finset.sum_div _ _ _).symm
    _ = (nlsObjective r (vk 0) - nlsObjective r (vk n)) / (β * α_min) := by
      rw [Finset.sum_range_sub']
    _ ≤ nlsObjective r v₀ / (β * α_min) := by
      have hv0 : vk 0 = v₀ := gaussNewtonArmijoSeq_zero r J τ β α₀ v₀
      rw [hv0]
      exact div_le_div_of_nonneg_right (sub_le_self _ (nlsObjective_nonneg r (vk n)))
        (mul_pos hβ₀ hα_min).le

private lemma summable_descentCosine_sq_of_summable_mul_norm {r : E → F} {J : E → E →L[ℝ] F}
    {v₀ : E} {τ β α₀ L_r ν : ℝ} (hν : 0 < ν)
    (hJ_up : ∀ k : ℕ, ‖J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)‖ ≤ L_r)
    (hJ_coerc : ∀ k : ℕ, ∀ z : E, ν * ‖z‖ ≤ ‖J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) z‖)
    (hsum : Summable (fun k : ℕ ↦
      descentCosine (nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
        (nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
          (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))) *
      ‖nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)‖ *
      ‖nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
        (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))‖)) :
    Summable (fun k : ℕ ↦
      descentCosine (nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
        (nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
          (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))) ^ 2 *
      ‖nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (hsum.mul_left (L_r ^ 2))
  set vk := gaussNewtonArmijoSeq r J τ β α₀ v₀ k
  set gk := nlsGrad r J vk
  set sk := nlsGaussNewtonStep (J vk) (r vk)
  set ck := descentCosine gk sk
  have hhs := isGaussNewtonStep_nlsGaussNewtonStep (r := r vk) hν (hJ_coerc k)
  have hck_nonneg : 0 ≤ ck := by
    dsimp only [ck]
    rw [descentCosine_def, inner_neg_left, show gk = (J vk).adjoint (r vk) from nlsGrad_def r J vk,
      inner_grad_eq_neg_norm_apply_sq hhs, neg_neg]
    exact div_nonneg (sq_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hck_le_one : ck ≤ 1 := (le_abs_self ck).trans (abs_descentCosine_le_one gk sk)
  have hgk_le : ‖gk‖ ≤ L_r ^ 2 * ‖sk‖ := by
    have h1 : ‖gk‖ ≤ ‖J vk‖ ^ 2 * ‖sk‖ := by
      rw [show gk = (J vk).adjoint (r vk) from nlsGrad_def r J vk]
      exact norm_grad_le_opNorm_sq_mul_norm hhs
    have h2 : ‖J vk‖ ^ 2 ≤ L_r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hJ_up k) 2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg sk))
  calc
    ck ^ 2 * ‖gk‖ ^ 2 = (ck * ‖gk‖) * (ck * ‖gk‖) := by ring
    _ ≤ (1 * (L_r ^ 2 * ‖sk‖)) * (ck * ‖gk‖) :=
      mul_le_mul (mul_le_mul hck_le_one hgk_le (norm_nonneg gk) zero_le_one)
        (le_refl _) (mul_nonneg hck_nonneg (norm_nonneg gk))
        (mul_nonneg zero_le_one (mul_nonneg (sq_nonneg L_r) (norm_nonneg sk)))
    _ = L_r ^ 2 * (ck * ‖gk‖ * ‖sk‖) := by ring

private lemma summable_norm_nlsGrad_sq_of_summable_cosine_sq {r : E → F} {J : E → E →L[ℝ] F}
    {v₀ : E} {τ β α₀ L_r ν : ℝ} (hLr : 0 < L_r) (hν : 0 < ν)
    (hJ_up : ∀ k : ℕ, ‖J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)‖ ≤ L_r)
    (hJ_coerc : ∀ k : ℕ, ∀ z : E, ν * ‖z‖ ≤ ‖J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) z‖)
    (hsum : Summable (fun k : ℕ ↦
      descentCosine (nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
        (nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
          (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))) ^ 2 *
      ‖nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)‖ ^ 2)) :
    Summable (fun k : ℕ ↦ ‖nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
    (hsum.mul_left ((L_r / ν) ^ 2))
  set vk := gaussNewtonArmijoSeq r J τ β α₀ v₀ k
  set gk := nlsGrad r J vk
  set sk := nlsGaussNewtonStep (J vk) (r vk)
  by_cases hgk : gk = 0
  · simp [hgk]
  · have hgk' : (J vk).adjoint (r vk) ≠ 0 := by rwa [← nlsGrad_def]
    have hcos : ν / L_r ≤ descentCosine gk sk := by
      rw [show gk = (J vk).adjoint (r vk) from nlsGrad_def r J vk]
      exact div_le_descentCosine_of_isGaussNewtonStep hν hLr (hJ_coerc k) (hJ_up k) hgk'
        (isGaussNewtonStep_nlsGaussNewtonStep hν (hJ_coerc k))
    have hsq : (ν / L_r) ^ 2 ≤ descentCosine gk sk ^ 2 :=
      pow_le_pow_left₀ (div_pos hν hLr).le hcos 2
    have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖gk‖)
    calc
      ‖gk‖ ^ 2 = (L_r / ν) ^ 2 * ((ν / L_r) ^ 2 * ‖gk‖ ^ 2) := by
        field_simp [hLr.ne', hν.ne']
      _ ≤ (L_r / ν) ^ 2 * (descentCosine gk sk ^ 2 * ‖gk‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmul (sq_nonneg _)

/-- Directional-decrease Zoutendijk summability along `gaussNewtonArmijoSeq`: under global
residual boundedness `‖r v‖ ≤ ω`, global `L_r`- and `L_J`-Lipschitz continuity (`0 < L_r`,
`0 ≤ ω`, `0 ≤ L_J`), and `ν`-coercivity (`0 < ν`) on a set `N` containing `nlsLevelSet r v₀`,
`∑' k, descentCosine g_k s_k * ‖g_k‖ * ‖s_k‖` converges. -/
theorem summable_descentCosine_mul_norm_gaussNewtonArmijoSeq {r : E → F} {J : E → E →L[ℝ] F}
    {N : Set E} {v₀ : E} {τ β α₀ ω L_r L_J ν : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hω : 0 ≤ ω) (hLr : 0 < L_r) (hLJ : 0 ≤ L_J) (hν : 0 < ν)
    (hr_bdd : ∀ v : E, ‖r v‖ ≤ ω)
    (hr_deriv : ∀ v : E, HasFDerivAt r (J v) v)
    (hr_lip : ∀ x y : E, ‖r x - r y‖ ≤ L_r * ‖x - y‖)
    (hJ_lip : ∀ x y : E, ‖J x - J y‖ ≤ L_J * ‖x - y‖)
    (hN_sub : nlsLevelSet r v₀ ⊆ N)
    (hJ_coerc : ∀ v ∈ N, ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖) :
    Summable (fun k : ℕ ↦
      descentCosine (nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
        (nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
          (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))) *
      ‖nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)‖ *
      ‖nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
        (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))‖) := by
  have hcoerc_sub : ∀ v ∈ nlsLevelSet r v₀, ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖ :=
    fun v hv ↦ hJ_coerc v (hN_sub hv)
  have hmem := gaussNewtonArmijoSeq_mem_nlsLevelSet hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hν
    (fun v _ ↦ hr_deriv v) hcoerc_sub
  have hLg : 0 < L_r ^ 2 + ω * L_J := by nlinarith [sq_pos_of_pos hLr]
  have hα_min_pos : 0 < min α₀ (2 * τ * (1 - β) * ν ^ 2 / (L_r ^ 2 + ω * L_J)) :=
    lt_min hα₀ (div_pos (mul_pos (mul_pos (mul_pos zero_lt_two hτ₀) (sub_pos.2 hβ₁))
      (sq_pos_of_pos hν)) hLg)
  exact summable_descentCosine_mul_norm_of_stepsize_lb hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hν hα_min_pos
    (fun k ↦ hr_deriv _) (fun k ↦ hcoerc_sub _ (hmem k)) fun k ↦
      min_le_nlsArmijoStepsize_of_lipschitz hτ₀ hβ₁ hα₀ hω hLr hLJ hν hr_bdd hr_deriv hr_lip
        hJ_lip (hcoerc_sub _ (hmem k))

/-- Classical Zoutendijk angle-squared summability along `gaussNewtonArmijoSeq`: under global
smoothness and sublevel `ν`-coercivity, `∑' k, descentCosine g_k s_k ^ 2 * ‖g_k‖ ^ 2` converges. -/
theorem summable_descentCosine_sq_mul_norm_sq_gaussNewtonArmijoSeq {r : E → F} {J : E → E →L[ℝ] F}
    {N : Set E} {v₀ : E} {τ β α₀ ω L_r L_J ν : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hω : 0 ≤ ω) (hLr : 0 < L_r) (hLJ : 0 ≤ L_J) (hν : 0 < ν)
    (hr_bdd : ∀ v : E, ‖r v‖ ≤ ω)
    (hr_deriv : ∀ v : E, HasFDerivAt r (J v) v)
    (hr_lip : ∀ x y : E, ‖r x - r y‖ ≤ L_r * ‖x - y‖)
    (hJ_lip : ∀ x y : E, ‖J x - J y‖ ≤ L_J * ‖x - y‖)
    (hN_sub : nlsLevelSet r v₀ ⊆ N)
    (hJ_coerc : ∀ v ∈ N, ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖) :
    Summable (fun k : ℕ ↦
      descentCosine (nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
        (nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
          (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))) ^ 2 *
      ‖nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)‖ ^ 2) := by
  have hcoerc_sub : ∀ v ∈ nlsLevelSet r v₀, ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖ :=
    fun v hv ↦ hJ_coerc v (hN_sub hv)
  have hmem := gaussNewtonArmijoSeq_mem_nlsLevelSet hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hν
    (fun v _ ↦ hr_deriv v) hcoerc_sub
  exact summable_descentCosine_sq_of_summable_mul_norm hν
    (fun k ↦ norm_fderiv_le_of_lipschitz hLr.le (hr_deriv _) hr_lip)
    (fun k ↦ hcoerc_sub _ (hmem k))
    (summable_descentCosine_mul_norm_gaussNewtonArmijoSeq hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hω hLr hLJ hν
      hr_bdd hr_deriv hr_lip hJ_lip hN_sub hJ_coerc)

/-- Squared gradient norm summability `∑' k, ‖nlsGrad r J v_k‖ ^ 2 < ∞` along
`gaussNewtonArmijoSeq` under global smoothness and sublevel `ν`-coercivity. -/
theorem summable_norm_nlsGrad_sq_gaussNewtonArmijoSeq {r : E → F} {J : E → E →L[ℝ] F}
    {N : Set E} {v₀ : E} {τ β α₀ ω L_r L_J ν : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hω : 0 ≤ ω) (hLr : 0 < L_r) (hLJ : 0 ≤ L_J) (hν : 0 < ν)
    (hr_bdd : ∀ v : E, ‖r v‖ ≤ ω)
    (hr_deriv : ∀ v : E, HasFDerivAt r (J v) v)
    (hr_lip : ∀ x y : E, ‖r x - r y‖ ≤ L_r * ‖x - y‖)
    (hJ_lip : ∀ x y : E, ‖J x - J y‖ ≤ L_J * ‖x - y‖)
    (hN_sub : nlsLevelSet r v₀ ⊆ N)
    (hJ_coerc : ∀ v ∈ N, ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖) :
    Summable (fun k : ℕ ↦ ‖nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)‖ ^ 2) := by
  have hcoerc_sub : ∀ v ∈ nlsLevelSet r v₀, ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖ :=
    fun v hv ↦ hJ_coerc v (hN_sub hv)
  have hmem := gaussNewtonArmijoSeq_mem_nlsLevelSet hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hν
    (fun v _ ↦ hr_deriv v) hcoerc_sub
  exact summable_norm_nlsGrad_sq_of_summable_cosine_sq hLr hν
    (fun k ↦ norm_fderiv_le_of_lipschitz hLr.le (hr_deriv _) hr_lip)
    (fun k ↦ hcoerc_sub _ (hmem k))
    (summable_descentCosine_sq_mul_norm_sq_gaussNewtonArmijoSeq hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hω hLr hLJ hν
      hr_bdd hr_deriv hr_lip hJ_lip hN_sub hJ_coerc)

/-- Global stationarity convergence of backtracking-Armijo Gauss–Newton: under global residual
boundedness `‖r v‖ ≤ ω`, global `L_r`- and `L_J`-Lipschitz continuity (`0 < L_r`, `0 ≤ ω`,
`0 ≤ L_J`), and `ν`-coercivity (`0 < ν`) on a set `N` containing `nlsLevelSet r v₀`,
`nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) → 0` as `k → ∞`. -/
theorem tendsto_nlsGrad_gaussNewtonArmijoSeq_zero {r : E → F} {J : E → E →L[ℝ] F}
    {N : Set E} {v₀ : E} {τ β α₀ ω L_r L_J ν : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hω : 0 ≤ ω) (hLr : 0 < L_r) (hLJ : 0 ≤ L_J) (hν : 0 < ν)
    (hr_bdd : ∀ v : E, ‖r v‖ ≤ ω)
    (hr_deriv : ∀ v : E, HasFDerivAt r (J v) v)
    (hr_lip : ∀ x y : E, ‖r x - r y‖ ≤ L_r * ‖x - y‖)
    (hJ_lip : ∀ x y : E, ‖J x - J y‖ ≤ L_J * ‖x - y‖)
    (hN_sub : nlsLevelSet r v₀ ⊆ N)
    (hJ_coerc : ∀ v ∈ N, ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖) :
    Tendsto (fun k : ℕ ↦ nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)) atTop (𝓝 0) :=
  tendsto_zero_of_summable_norm_sq
    (summable_norm_nlsGrad_sq_gaussNewtonArmijoSeq hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hω hLr hLJ hν
      hr_bdd hr_deriv hr_lip hJ_lip hN_sub hJ_coerc)

/-- Under global smoothness and sublevel `ν`-coercivity, the Gauss–Newton search steps
`nlsGaussNewtonStep (J v_k) (r v_k)` along `gaussNewtonArmijoSeq` converge to `0` as `k → ∞`. -/
theorem tendsto_nlsGaussNewtonStep_gaussNewtonArmijoSeq_zero {r : E → F} {J : E → E →L[ℝ] F}
    {N : Set E} {v₀ : E} {τ β α₀ ω L_r L_J ν : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hω : 0 ≤ ω) (hLr : 0 < L_r) (hLJ : 0 ≤ L_J) (hν : 0 < ν)
    (hr_bdd : ∀ v : E, ‖r v‖ ≤ ω)
    (hr_deriv : ∀ v : E, HasFDerivAt r (J v) v)
    (hr_lip : ∀ x y : E, ‖r x - r y‖ ≤ L_r * ‖x - y‖)
    (hJ_lip : ∀ x y : E, ‖J x - J y‖ ≤ L_J * ‖x - y‖)
    (hN_sub : nlsLevelSet r v₀ ⊆ N)
    (hJ_coerc : ∀ v ∈ N, ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖) :
    Tendsto (fun k : ℕ ↦
      nlsGaussNewtonStep (J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))
        (r (gaussNewtonArmijoSeq r J τ β α₀ v₀ k))) atTop (𝓝 0) := by
  have hcoerc_sub : ∀ v ∈ nlsLevelSet r v₀, ∀ z : E, ν * ‖z‖ ≤ ‖J v z‖ :=
    fun v hv ↦ hJ_coerc v (hN_sub hv)
  have hmem := gaussNewtonArmijoSeq_mem_nlsLevelSet hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hν
    (fun v _ ↦ hr_deriv v) hcoerc_sub
  have hg := tendsto_nlsGrad_gaussNewtonArmijoSeq_zero hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hω hLr hLJ hν
    hr_bdd hr_deriv hr_lip hJ_lip hN_sub hJ_coerc
  have hupper : Tendsto (fun k : ℕ ↦
      ‖nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)‖ / ν ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hg).div_const (ν ^ 2)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hupper
  rw [nlsGrad_def]
  exact norm_step_le_of_coercive hν (hcoerc_sub _ (hmem k))
    (isGaussNewtonStep_nlsGaussNewtonStep hν (hcoerc_sub _ (hmem k)))

/-- Local `δ`-thickened neighborhood convergence of backtracking-Armijo Gauss–Newton: if a set
`N : Set E` contains `Metric.ball u δ` (`0 < δ`) for every `u ∈ nlsLevelSet r v₀`, `r` is Fréchet
differentiable and `L_r`-Lipschitz on `N` (`0 < L_r`), `J` is `L_J`-Lipschitz on `N` (`0 ≤ L_J`),
and `J` is `ν`-coercive (`0 < ν`) on `nlsLevelSet r v₀`, then
`nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) → 0` as `k → ∞`. -/
theorem tendsto_nlsGrad_gaussNewtonArmijoSeq_zero_of_thickening
    {r : E → F} {J : E → E →L[ℝ] F} {N : Set E} {v₀ : E}
    {τ β α₀ δ L_r L_J ν : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hδ : 0 < δ) (hLr : 0 < L_r) (hLJ : 0 ≤ L_J) (hν : 0 < ν)
    (hN : ∀ u ∈ nlsLevelSet r v₀, Metric.ball u δ ⊆ N)
    (hr_deriv : ∀ v ∈ N, HasFDerivAt r (J v) v)
    (hr_lip : ∀ x ∈ N, ∀ y ∈ N, ‖r x - r y‖ ≤ L_r * ‖x - y‖)
    (hJ_lip : ∀ x ∈ N, ∀ y ∈ N, ‖J x - J y‖ ≤ L_J * ‖x - y‖)
    (hJ_coerc : ∀ u ∈ nlsLevelSet r v₀, ∀ z : E, ν * ‖z‖ ≤ ‖J u z‖) :
    Tendsto (fun k : ℕ ↦ nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)) atTop (𝓝 0) := by
  have hr_sub : ∀ u ∈ nlsLevelSet r v₀, HasFDerivAt r (J u) u :=
    fun u hu ↦ hr_deriv u (hN u hu (Metric.mem_ball_self hδ))
  have hmem := gaussNewtonArmijoSeq_mem_nlsLevelSet hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hν hr_sub hJ_coerc
  set L_g := L_r ^ 2 + (‖r v₀‖ + L_r * δ) * L_J
  set M_s := max (L_r * ‖r v₀‖ / ν ^ 2) 1
  have hLg_pos : 0 < L_g := by
    have hω : 0 ≤ ‖r v₀‖ + L_r * δ := by positivity
    nlinarith [sq_pos_of_pos hLr]
  have hMs_pos : 0 < M_s := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  set α_min := min α₀ (min (2 * τ * (1 - β) * ν ^ 2 / L_g) (τ * (δ / 2) / M_s))
  have hα_min_pos : 0 < α_min :=
    lt_min hα₀ (lt_min
      (div_pos (mul_pos (mul_pos (mul_pos zero_lt_two hτ₀) (sub_pos.2 hβ₁))
        (sq_pos_of_pos hν)) hLg_pos)
      (div_pos (mul_pos hτ₀ (half_pos hδ)) hMs_pos))
  have hJ_up : ∀ k : ℕ, ‖J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)‖ ≤ L_r := fun k ↦
    norm_J_le_on_ball_half hδ hLr.le (hN _ (hmem k)) (Metric.mem_ball_self (half_pos hδ))
      hr_deriv hr_lip
  have hsum1 := summable_descentCosine_mul_norm_of_stepsize_lb hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hν hα_min_pos
    (fun k ↦ hr_sub _ (hmem k)) (fun k ↦ hJ_coerc _ (hmem k)) fun k ↦
      min_le_nlsArmijoStepsize_of_thickening hτ₀ hβ₁ hα₀ hδ hLr hLJ hν (hmem k)
        (hN _ (hmem k)) hr_deriv hr_lip hJ_lip (hJ_coerc _ (hmem k))
  have hsum2 := summable_descentCosine_sq_of_summable_mul_norm hν hJ_up
    (fun k ↦ hJ_coerc _ (hmem k)) hsum1
  have hsum3 := summable_norm_nlsGrad_sq_of_summable_cosine_sq hLr hν hJ_up
    (fun k ↦ hJ_coerc _ (hmem k)) hsum2
  exact tendsto_zero_of_summable_norm_sq hsum3

/-- Compact sublevel-set convergence specialization: if `nlsLevelSet r v₀` is compact inside an
open neighborhood `U` on which `r` is Fréchet differentiable and `L_r`-Lipschitz (`0 < L_r`), `J`
is `L_J`-Lipschitz (`0 ≤ L_J`), and `J` is `ν`-coercive (`0 < ν`) on `nlsLevelSet r v₀`, then
`nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k) → 0` as `k → ∞`. -/
theorem tendsto_nlsGrad_gaussNewtonArmijoSeq_zero_of_isCompact
    {r : E → F} {J : E → E →L[ℝ] F} {U : Set E} {v₀ : E}
    {τ β α₀ L_r L_J ν : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hα₀ : 0 < α₀)
    (hLr : 0 < L_r) (hLJ : 0 ≤ L_J) (hν : 0 < ν)
    (hK : IsCompact (nlsLevelSet r v₀)) (hU_open : IsOpen U) (hKU : nlsLevelSet r v₀ ⊆ U)
    (hr_deriv : ∀ v ∈ U, HasFDerivAt r (J v) v)
    (hr_lip : ∀ x ∈ U, ∀ y ∈ U, ‖r x - r y‖ ≤ L_r * ‖x - y‖)
    (hJ_lip : ∀ x ∈ U, ∀ y ∈ U, ‖J x - J y‖ ≤ L_J * ‖x - y‖)
    (hJ_coerc : ∀ u ∈ nlsLevelSet r v₀, ∀ z : E, ν * ‖z‖ ≤ ‖J u z‖) :
    Tendsto (fun k : ℕ ↦ nlsGrad r J (gaussNewtonArmijoSeq r J τ β α₀ v₀ k)) atTop (𝓝 0) := by
  classical
  have hex_rad : ∀ u : nlsLevelSet r v₀, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (u : E) ε ⊆ U :=
    fun ⟨u, hu⟩ ↦ Metric.isOpen_iff.1 hU_open u (hKU hu)
  let rad : nlsLevelSet r v₀ → ℝ := fun u ↦ (hex_rad u).choose
  have hrad_pos : ∀ u : nlsLevelSet r v₀, 0 < rad u := fun u ↦ (hex_rad u).choose_spec.1
  have hrad_sub : ∀ u : nlsLevelSet r v₀, Metric.ball (u : E) (rad u) ⊆ U :=
    fun u ↦ (hex_rad u).choose_spec.2
  obtain ⟨t, ht_cover⟩ := hK.elim_finite_subcover
    (fun u : nlsLevelSet r v₀ ↦ Metric.ball (u : E) (rad u / 2))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
      mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hrad_pos ⟨x, hx⟩))⟩
  have ht_ne : t.Nonempty := by
    obtain ⟨u, hu_mem, _⟩ := mem_iUnion₂.1 (ht_cover (self_mem_nlsLevelSet r v₀))
    exact ⟨u, hu_mem⟩
  let δ : ℝ := t.inf' ht_ne fun u ↦ rad u / 2
  have hδ : 0 < δ := (Finset.lt_inf'_iff ht_ne).2 fun u _ ↦ half_pos (hrad_pos u)
  refine tendsto_nlsGrad_gaussNewtonArmijoSeq_zero_of_thickening hτ₀ hτ₁ hβ₀ hβ₁ hα₀ hδ hLr hLJ hν
    (fun u hu z hz ↦ ?_) hr_deriv hr_lip hJ_lip hJ_coerc
  obtain ⟨c, hc_mem, hu_ball⟩ := mem_iUnion₂.1 (ht_cover hu)
  refine hrad_sub c (Metric.mem_ball.2 ?_)
  have hδ_le : δ ≤ rad c / 2 := Finset.inf'_le (fun u ↦ rad u / 2) hc_mem
  calc
    dist z (c : E) ≤ dist z u + dist u (c : E) := dist_triangle z u c
    _ < δ + rad c / 2 := add_lt_add (Metric.mem_ball.1 hz) (Metric.mem_ball.1 hu_ball)
    _ ≤ rad c / 2 + rad c / 2 := by linarith
    _ = rad c := add_halves (rad c)

end ZoutendijkConvergence

/-! ### Oscillation resolution and stepsize lower-bound sharpness witnesses -/

section Witnesses

/-- Oscillation resolution witness: on the smooth globally Lipschitz, uniformly `1`-coercive
benchmark `r : ℝ → EuclideanSpace ℝ (Fin 2)` where undamped `gaussNewtonSeq r J (π / 2)` oscillates
permanently and fails to drive `nlsGrad r J` to `0`, the damped iteration
`gaussNewtonArmijoSeq r J (1 / 2) (1 / 10) 1 (π / 2)` converges to stationarity (`nlsGrad → 0`). -/
theorem exists_gaussNewtonArmijoSeq_converges_on_oscillating :
    ∃ (r : ℝ → EuclideanSpace ℝ (Fin 2)) (J : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ v : ℝ, ‖r v‖ ≤ Real.pi + 1) ∧
      (∀ v : ℝ, HasFDerivAt r (J v) v) ∧
      (∀ x y : ℝ, ‖r x - r y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x y : ℝ, ‖J x - J y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ v z : ℝ, 1 * ‖z‖ ≤ ‖J v z‖) ∧
      ¬ Tendsto (fun k : ℕ ↦ nlsGrad r J (gaussNewtonSeq r J (Real.pi / 2) k)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦
        nlsGrad r J (gaussNewtonArmijoSeq r J (1 / 2) (1 / 10) 1 (Real.pi / 2) k)) atTop (𝓝 0) := by
  obtain ⟨r, J, hr_bdd, hr_deriv, hr_lip, hJ_lip, hJ_coerc, _, _, hosc⟩ :=
    exists_gaussNewtonSeq_oscillates
  refine ⟨r, J, hr_bdd, hr_deriv, hr_lip, hJ_lip, hJ_coerc, hosc, ?_⟩
  exact tendsto_nlsGrad_gaussNewtonArmijoSeq_zero (N := univ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one
    (by positivity) zero_lt_one zero_le_one zero_lt_one
    hr_bdd hr_deriv hr_lip hJ_lip (subset_univ _) fun v _ z ↦ hJ_coerc v z

private lemma real_inner_eq_mul' (x y : ℝ) : ⟪x, y⟫ = x * y := by
  calc
    ⟪x, y⟫ = ⟪x • (1 : ℝ), y • (1 : ℝ)⟫ := by simp
    _ = x * (y * ⟪(1 : ℝ), (1 : ℝ)⟫) := by rw [real_inner_smul_left, real_inner_smul_right]
    _ = x * y := by simp

private lemma nlsGrad_id_eq (x : ℝ) :
    nlsGrad (id : ℝ → ℝ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) x = x := by
  have h1 : ⟪nlsGrad (id : ℝ → ℝ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) x, (1 : ℝ)⟫ = x := by
    rw [inner_nlsGrad_eq, ContinuousLinearMap.id_apply, id_eq, real_inner_eq_mul', mul_one]
  simpa [real_inner_eq_mul'] using h1

private lemma nlsGaussNewtonStep_id_eq (x : ℝ) :
    nlsGaussNewtonStep (ContinuousLinearMap.id ℝ ℝ) x = -x := by
  symm
  refine eq_nlsGaussNewtonStep_of_isGaussNewtonStep zero_lt_one (fun z ↦ by simp) ?_
  rw [isGaussNewtonStep_iff]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_nlsGaussNewtonOp, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  simp

private noncomputable def summableArmijoSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let vk := summableArmijoSeq k
    vk + ((1 / 2 : ℝ) ^ (k + 2)) • nlsGaussNewtonStep (ContinuousLinearMap.id ℝ ℝ) vk

private lemma summableArmijoSeq_lower_bound (k : ℕ) :
    (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1) ≤ summableArmijoSeq k := by
  induction k with
  | zero =>
    change (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 1 ≤ 1
    norm_num
  | succ k ih =>
    change (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 2) ≤
      summableArmijoSeq k +
        ((1 / 2 : ℝ) ^ (k + 2)) •
          nlsGaussNewtonStep (ContinuousLinearMap.id ℝ ℝ) (summableArmijoSeq k)
    rw [nlsGaussNewtonStep_id_eq, smul_eq_mul]
    set p : ℝ := (1 / 2 : ℝ) ^ k
    have hp0 : 0 ≤ p := pow_nonneg (by norm_num) k
    have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow1 : (1 / 2 : ℝ) ^ (k + 1) = p / 2 := by dsimp only [p]; rw [pow_succ]; ring
    have hpow2 : (1 / 2 : ℝ) ^ (k + 2) = p / 4 := by
      dsimp only [p]; rw [pow_succ, pow_succ]; ring
    rw [hpow1] at ih
    rw [hpow2]
    have hmul : (1 - p / 4) * (1 / 2 + p / 2) ≤ (1 - p / 4) * summableArmijoSeq k :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    nlinarith

/-- Sharpness of geometric backtracking in Armijo line search: for `r = id : ℝ → ℝ` and
`J _ = ContinuousLinearMap.id ℝ ℝ` starting at `v₀ = 1`, the prescribed positive stepsizes
`α k = (1 / 2) ^ (k + 2)` satisfy `NlsArmijoCond r J (1 / 2) (v k) s_k (α k)` at every iteration
`k`, yet `1 / 2 ≤ v k` for all `k` and `nlsGrad r J (v k)` fails to converge to `0`. -/
theorem exists_armijo_without_backtracking_not_tendsto_zero :
    ∃ (r : ℝ → ℝ) (J : ℝ → ℝ →L[ℝ] ℝ) (v : ℕ → ℝ) (α : ℕ → ℝ),
      (∀ x : ℝ, HasFDerivAt r (J x) x) ∧
      (∀ x z : ℝ, 1 * ‖z‖ ≤ ‖J x z‖) ∧
      v 0 = 1 ∧
      (∀ k : ℕ, 0 < α k) ∧
      (∀ k : ℕ, v (k + 1) = v k + α k • nlsGaussNewtonStep (J (v k)) (r (v k))) ∧
      (∀ k : ℕ, NlsArmijoCond r J (1 / 2) (v k) (nlsGaussNewtonStep (J (v k)) (r (v k))) (α k)) ∧
      (∀ k : ℕ, (1 / 2 : ℝ) ≤ v k) ∧
      ¬ Tendsto (fun k : ℕ ↦ nlsGrad r J (v k)) atTop (𝓝 0) := by
  refine ⟨id, fun _ ↦ ContinuousLinearMap.id ℝ ℝ, summableArmijoSeq,
    fun k ↦ (1 / 2 : ℝ) ^ (k + 2), fun x ↦ hasFDerivAt_id x, fun _ z ↦ by simp, rfl,
    fun k ↦ by positivity, fun k ↦ rfl, ?_, ?_, ?_⟩
  · intro k
    rw [nlsArmijoCond_iff, nlsObjective_def, nlsObjective_def, id_eq, id_eq,
      nlsGrad_id_eq, nlsGaussNewtonStep_id_eq, real_inner_eq_mul', smul_eq_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    set αk : ℝ := (1 / 2 : ℝ) ^ (k + 2)
    have hα0 : 0 ≤ αk := by positivity
    have hα1 : αk ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsq : (1 - αk) ^ 2 * summableArmijoSeq k ^ 2 ≤ (1 - αk) * summableArmijoSeq k ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith
  · intro k
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith [summableArmijoSeq_lower_bound k]
  · intro htend
    have hlim : (1 / 2 : ℝ) ≤ 0 := by
      refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
      rw [nlsGrad_id_eq]
      have hpow : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith [summableArmijoSeq_lower_bound k]
    norm_num at hlim

private noncomputable def bddSharpResidual (v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos v - 1, Real.sin v]

private noncomputable def bddSharpDerivVec (v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin v, Real.cos v]

private noncomputable def bddSharpJacobian (v : ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (bddSharpDerivVec v)

private lemma norm_bddSharpDerivVec (v : ℝ) : ‖bddSharpDerivVec v‖ = 1 := by
  have hsq : ‖bddSharpDerivVec v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [bddSharpDerivVec, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (bddSharpDerivVec v)]

private lemma norm_bddSharpResidual_le (v : ℝ) : ‖bddSharpResidual v‖ ≤ 2 := by
  have hsq : ‖bddSharpResidual v‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [bddSharpResidual, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hcs := Real.cos_sq_add_sin_sq v
    have hcos := Real.neg_one_le_cos v
    nlinarith
  nlinarith [norm_nonneg (bddSharpResidual v)]

private lemma hasDerivAt_toLp_two' {f g : ℝ → ℝ} {f' g' v : ℝ}
    (hf : HasDerivAt f f' v) (hg : HasDerivAt g g' v) :
    HasDerivAt (fun x : ℝ ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f', g']) v := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h := (hf.smul_const e₀).add (hg.smul_const e₁)
  have hfun : ((fun x : ℝ ↦ f x • e₀) + fun x : ℝ ↦ g x • e₁) =
      fun x : ℝ ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2)) := by
    ext x i
    fin_cases i <;> simp [e₀, e₁]
  have hval : f' • e₀ + g' • e₁ = (WithLp.toLp 2 ![f', g'] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  rwa [hfun, hval] at h

private lemma hasFDerivAt_bddSharpResidual (v : ℝ) :
    HasFDerivAt bddSharpResidual (bddSharpJacobian v) v := by
  have hd : HasDerivAt bddSharpResidual (bddSharpDerivVec v) v :=
    hasDerivAt_toLp_two' ((Real.hasDerivAt_cos v).sub_const 1) (Real.hasDerivAt_sin v)
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext t
  simp [bddSharpJacobian]

private lemma norm_bddSharpJacobian_apply (v z : ℝ) : ‖bddSharpJacobian v z‖ = ‖z‖ := by
  simp [bddSharpJacobian, norm_smul, norm_bddSharpDerivVec]

private lemma norm_bddSharpResidual_sub_le (x y : ℝ) :
    ‖bddSharpResidual x - bddSharpResidual y‖ ≤ ‖x - y‖ := by
  have hbd : ∀ t : ℝ, ‖bddSharpJacobian t‖ ≤ 1 := fun t ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [norm_bddSharpJacobian_apply, one_mul]
  simpa using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t _ ↦ (hasFDerivAt_bddSharpResidual t).hasFDerivWithinAt)
    (fun t _ ↦ hbd t) convex_univ (mem_univ y) (mem_univ x)

private lemma norm_bddSharpJacobian_sub_le (x y : ℝ) :
    ‖bddSharpJacobian x - bddSharpJacobian y‖ ≤ ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  have hsub : (bddSharpJacobian x - bddSharpJacobian y) z =
      z • (bddSharpDerivVec x - bddSharpDerivVec y) := by
    simp [bddSharpJacobian, smul_sub]
  rw [hsub, norm_smul]
  have hd : ∀ t : ℝ, HasFDerivAt bddSharpDerivVec
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (WithLp.toLp 2 ![-Real.cos t, -Real.sin t])) t := fun t ↦ by
    have h1 : HasDerivAt bddSharpDerivVec (WithLp.toLp 2 ![-Real.cos t, -Real.sin t]) t :=
      hasDerivAt_toLp_two' (Real.hasDerivAt_sin t).neg (Real.hasDerivAt_cos t)
    refine h1.hasFDerivAt.congr_fderiv ?_
    ext u
    simp
  have hbd : ∀ t : ℝ, ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (WithLp.toLp 2 ![-Real.cos t, -Real.sin t])‖ ≤ 1 := fun t ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    have hvec : ‖(WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![-Real.cos t, -Real.sin t] :
          EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : EuclideanSpace ℝ (Fin 2))]
    simp [norm_smul, hvec]
  have hdiff : ‖bddSharpDerivVec x - bddSharpDerivVec y‖ ≤ ‖x - y‖ := by
    simpa using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun t _ ↦ (hd t).hasFDerivWithinAt) (fun t _ ↦ hbd t) convex_univ (mem_univ y) (mem_univ x)
  calc
    ‖z‖ * ‖bddSharpDerivVec x - bddSharpDerivVec y‖ ≤ ‖z‖ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left hdiff (norm_nonneg z)
    _ = ‖x - y‖ * ‖z‖ := mul_comm _ _

private lemma bddSharpGrad_eq (v : ℝ) :
    nlsGrad bddSharpResidual bddSharpJacobian v = Real.sin v := by
  have h1 : ⟪nlsGrad bddSharpResidual bddSharpJacobian v, (1 : ℝ)⟫ = Real.sin v := by
    rw [inner_nlsGrad_eq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [bddSharpResidual, bddSharpJacobian, bddSharpDerivVec]
    ring
  simpa [real_inner_eq_mul'] using h1

private lemma bddSharpStep_eq (v : ℝ) :
    nlsGaussNewtonStep (bddSharpJacobian v) (bddSharpResidual v) = -Real.sin v := by
  symm
  refine eq_nlsGaussNewtonStep_of_isGaussNewtonStep zero_lt_one
    (fun z ↦ by rw [one_mul, norm_bddSharpJacobian_apply]) ?_
  rw [isGaussNewtonStep_iff]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_nlsGaussNewtonOp, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [bddSharpJacobian, bddSharpDerivVec, bddSharpResidual,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, real_inner_eq_mul']
  calc
    -Real.sin v * -Real.sin v * (w * -Real.sin v) +
        -Real.sin v * Real.cos v * (w * Real.cos v)
      = -Real.sin v * w * (Real.sin v ^ 2 + Real.cos v ^ 2) := by ring
    _ = -Real.sin v * w * 1 := by rw [Real.sin_sq_add_cos_sq]
    _ = -((Real.cos v - 1) * (w * -Real.sin v) + Real.sin v * (w * Real.cos v)) := by ring

private noncomputable def bddSharpSeq : ℕ → ℝ
  | 0 => Real.pi / 2
  | k + 1 =>
    let vk := bddSharpSeq k
    vk + ((1 / 2 : ℝ) ^ (k + 2)) • nlsGaussNewtonStep (bddSharpJacobian vk) (bddSharpResidual vk)

private lemma bddSharpSeq_bounds (k : ℕ) :
    Real.pi / 2 - 1 / 2 + (1 / 2 : ℝ) ^ (k + 1) ≤ bddSharpSeq k ∧
      bddSharpSeq k ≤ Real.pi / 2 := by
  induction k with
  | zero =>
    change Real.pi / 2 - 1 / 2 + (1 / 2 : ℝ) ^ 1 ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi / 2
    constructor <;> linarith
  | succ k ih =>
    change Real.pi / 2 - 1 / 2 + (1 / 2 : ℝ) ^ (k + 2) ≤
        bddSharpSeq k + ((1 / 2 : ℝ) ^ (k + 2)) •
          nlsGaussNewtonStep (bddSharpJacobian (bddSharpSeq k)) (bddSharpResidual (bddSharpSeq k)) ∧
      bddSharpSeq k + ((1 / 2 : ℝ) ^ (k + 2)) •
        nlsGaussNewtonStep (bddSharpJacobian (bddSharpSeq k)) (bddSharpResidual (bddSharpSeq k)) ≤
        Real.pi / 2
    rw [bddSharpStep_eq, smul_eq_mul]
    have hvk_pos : 0 < bddSharpSeq k := by
      have hpow : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith [ih.1, Real.one_le_pi_div_two]
    have hvk_lt_pi : bddSharpSeq k < Real.pi := by linarith [ih.2, Real.pi_pos]
    have hsin_pos : 0 < Real.sin (bddSharpSeq k) := Real.sin_pos_of_pos_of_lt_pi hvk_pos hvk_lt_pi
    have hsin_le : Real.sin (bddSharpSeq k) ≤ 1 := Real.sin_le_one (bddSharpSeq k)
    have hα_pos : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    have hpow_split : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 2) := by
      rw [pow_succ]; ring
    refine ⟨?_, ?_⟩
    · have h1 : (1 / 2 : ℝ) ^ (k + 2) * Real.sin (bddSharpSeq k) ≤ (1 / 2 : ℝ) ^ (k + 2) * 1 :=
        mul_le_mul_of_nonneg_left hsin_le hα_pos.le
      linarith [ih.1, hpow_split]
    · have h2 : 0 < (1 / 2 : ℝ) ^ (k + 2) * Real.sin (bddSharpSeq k) := mul_pos hα_pos hsin_pos
      linarith [ih.2]

/-- Globally bounded hypothesis-sharpness witness (`r(v) = (cos v - 1, sin v)`): there exist
`r : ℝ → EuclideanSpace ℝ (Fin 2)` and `J : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)` satisfying all
global boundedness, `1`-Lipschitz, and `1`-coercivity hypotheses of
`tendsto_nlsGrad_gaussNewtonArmijoSeq_zero`, together with prescribed Armijo-accepted stepsizes
`α k = (1 / 2) ^ (k + 2)` (`β = 7 / 8`), whose iterates stay in `[1 / 2, π / 2]` with gradients
bounded strictly away from `0`. -/
theorem exists_bounded_armijo_without_backtracking_not_tendsto_zero :
    ∃ (r : ℝ → EuclideanSpace ℝ (Fin 2)) (J : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (v : ℕ → ℝ) (α : ℕ → ℝ),
      (∀ x : ℝ, ‖r x‖ ≤ 2) ∧
      (∀ x : ℝ, HasFDerivAt r (J x) x) ∧
      (∀ x y : ℝ, ‖r x - r y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x y : ℝ, ‖J x - J y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x z : ℝ, 1 * ‖z‖ ≤ ‖J x z‖) ∧
      v 0 = Real.pi / 2 ∧
      (∀ k : ℕ, 0 < α k) ∧
      (∀ k : ℕ, v (k + 1) = v k + α k • nlsGaussNewtonStep (J (v k)) (r (v k))) ∧
      (∀ k : ℕ, NlsArmijoCond r J (7 / 8) (v k) (nlsGaussNewtonStep (J (v k)) (r (v k))) (α k)) ∧
      ¬ Tendsto (fun k : ℕ ↦ nlsGrad r J (v k)) atTop (𝓝 0) := by
  refine ⟨bddSharpResidual, bddSharpJacobian, bddSharpSeq, fun k ↦ (1 / 2 : ℝ) ^ (k + 2),
    norm_bddSharpResidual_le, hasFDerivAt_bddSharpResidual,
    fun x y ↦ by simpa using norm_bddSharpResidual_sub_le x y,
    fun x y ↦ by simpa using norm_bddSharpJacobian_sub_le x y,
    fun x z ↦ by rw [one_mul, norm_bddSharpJacobian_apply],
    rfl, fun k ↦ by positivity, fun k ↦ rfl, ?_, ?_⟩
  · intro k
    have hsmooth : TauCeti.HasLipschitzGrad 1 (nlsObjective bddSharpResidual)
        (nlsGrad bddSharpResidual bddSharpJacobian) := by
      refine ⟨zero_le_one, fun x ↦ hasFDerivAt_nlsObjective (hasFDerivAt_bddSharpResidual x),
        fun x y ↦ ?_⟩
      rw [bddSharpGrad_eq, bddSharpGrad_eq]
      exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun t _ ↦ (Real.hasDerivAt_sin t).hasFDerivAt.hasFDerivWithinAt)
        (fun t _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
          rw [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (abs_nonneg u))
        convex_univ (mem_univ y) (mem_univ x)
    rw [nlsArmijoCond_iff]
    dsimp only
    set vk := bddSharpSeq k
    set sk := nlsGaussNewtonStep (bddSharpJacobian vk) (bddSharpResidual vk)
    set αk : ℝ := (1 / 2 : ℝ) ^ (k + 2)
    have hα0 : 0 ≤ αk := by positivity
    have hα_le : αk ≤ 1 / 4 := by
      have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have heq : αk = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
        dsimp only [αk]; rw [pow_succ, pow_succ]; ring
      nlinarith
    have hup := hsmooth.apply_le_add_inner_add_div_norm_sq vk (vk + αk • sk)
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα0,
      mul_pow] at hup
    have hinner : ⟪nlsGrad bddSharpResidual bddSharpJacobian vk, sk⟫ = -‖sk‖ ^ 2 := by
      dsimp only [sk]
      rw [bddSharpGrad_eq, bddSharpStep_eq, real_inner_eq_mul', Real.norm_eq_abs, abs_neg, sq_abs]
      ring
    rw [hinner] at hup ⊢
    have hmul : αk ^ 2 * ‖sk‖ ^ 2 ≤ (1 / 4) * (αk * ‖sk‖ ^ 2) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hα_le (mul_nonneg hα0 (sq_nonneg ‖sk‖))
    linarith
  · intro htend
    have hhalf_pos : (0 : ℝ) < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    have hge : ∀ k : ℕ,
        Real.sin (1 / 2) ≤ nlsGrad bddSharpResidual bddSharpJacobian (bddSharpSeq k) := by
      intro k
      rw [bddSharpGrad_eq]
      have hb := bddSharpSeq_bounds k
      have hpow : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ hb.2 ?_
      · linarith [Real.pi_pos]
      · linarith [hb.1, Real.one_le_pi_div_two]
    have hlim : Real.sin (1 / 2) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hge)
    linarith

end Witnesses

end PaperLib.Optimization
