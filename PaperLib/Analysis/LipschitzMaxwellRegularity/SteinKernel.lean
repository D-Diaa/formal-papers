module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Restrict
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Open-Set Multi-Index Calculus, Regularized Profiles, and Stein Moment Kernels

This module supplies the local calculus, smoothed boundary profile, and moment-vanishing kernel
ingredients for Stein's universal extension operator on three-dimensional Lipschitz epigraphs:

1. **Open-set multi-index partial derivatives**: local congruence, `C^∞` preservation, linearity,
   product rule, and Schwarz commutation `∂^(α + β) f = ∂^α (∂^β f)` on open sets `U ⊆ ℝ³`.
2. **Epigraph, hypograph, and upper half-space**: `epigraph3`, `hypograph3`, and `upperHalf3`
   with openness lemmas for continuous boundary profiles.
3. **Regularized Lipschitz profile `steinRegProfile φ`**: smoothing `φ : ℝ² → ℝ` against a radial
   `C_c^∞` mollifier at scale `x₂ > 0` on `upperHalf3`, yielding `C^∞` regularity, approximation
   `|Φ(x', t) - φ(x')| ≤ M t`, and scale-invariant derivative bounds
   `|∂^α Φ(x', t)| ≤ C_α M t^(1 - |α|)` for all `|α| ≥ 1`.
4. **Compactly supported moment-vanishing kernel `steinMomentKernel N`**: a `C_c^∞(ℝ)` kernel
   supported in `(1, 2)` satisfying `∫ ψ_N = 1` and `∫ t^k ψ_N(t) dt = 0` for `1 ≤ k ≤ N`.

## Main declarations

* `MeasureTheory.partialDerivReal_congr_of_eventuallyEq`,
  `MeasureTheory.contDiffOn_partialDerivReal`, `MeasureTheory.contDiffOn_multiIndexPartialDeriv`,
  `MeasureTheory.multiIndexPartialDeriv_eqOn_of_eqOn`,
  `MeasureTheory.multiIndexPartialDeriv_add_on`, `MeasureTheory.partialDerivReal_add_on`,
  `MeasureTheory.partialDerivReal_const_mul_on`, `MeasureTheory.partialDerivReal_mul_on`,
  `MeasureTheory.multiIndexPartialDeriv_add_fun_on`,
  `MeasureTheory.multiIndexPartialDeriv_const_mul_on`,
  `MeasureTheory.multiIndexPartialDeriv_const_eq_zero`.
* `MeasureTheory.epigraph3`, `MeasureTheory.hypograph3`, `MeasureTheory.upperHalf3`,
  `MeasureTheory.isOpen_epigraph3`, `MeasureTheory.isOpen_hypograph3`,
  `MeasureTheory.isOpen_upperHalf3`.
* `MeasureTheory.steinRegProfile`, `MeasureTheory.steinRegProfileDerivConst`,
  `MeasureTheory.contDiffOn_steinRegProfile`, `MeasureTheory.abs_steinRegProfile_sub_le`,
  `MeasureTheory.abs_multiIndexPartialDeriv_steinRegProfile_le`.
* `MeasureTheory.steinMomentKernel`, `MeasureTheory.contDiff_steinMomentKernel`,
  `MeasureTheory.hasCompactSupport_steinMomentKernel`,
  `MeasureTheory.tsupport_steinMomentKernel_subset`, `MeasureTheory.integral_steinMomentKernel`,
  `MeasureTheory.integral_pow_mul_steinMomentKernel`,
  `MeasureTheory.integral_pow_mul_sub_one_pow_mul_steinMomentKernel`.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology Polynomial

namespace MeasureTheory

/-! ### Open-set multi-index partial derivatives -/

section OpenSetMultiIndex

/-- Pointwise equality of `partialDerivReal` under local equality in a neighborhood. -/
theorem partialDerivReal_congr_of_eventuallyEq {f g : Euclid3 → ℝ} {x : Euclid3}
    (h : f =ᶠ[𝓝 x] g) (j : Fin 3) : partialDerivReal j f x = partialDerivReal j g x := by
  simp only [partialDerivReal_apply, h.fderiv_eq]

/-- `partialDerivReal` preserves `ContDiffOn ℝ ∞` on an open set. -/
theorem contDiffOn_partialDerivReal {U : Set Euclid3} (hU : IsOpen U) {f : Euclid3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (j : Fin 3) : ContDiffOn ℝ ∞ (partialDerivReal j f) U := by
  intro x hx
  have hat : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hat.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)
  have hcomp : ContDiffAt ℝ ∞ (partialDerivReal j f) x := by
    rw [funext (partialDerivReal_apply j f)]
    exact hfd.clm_apply contDiffAt_const
  exact hcomp.contDiffWithinAt

private theorem contDiffOn_iterate_partialDerivReal {U : Set Euclid3} (hU : IsOpen U) (j : Fin 3) :
    ∀ (k : ℕ) {f : Euclid3 → ℝ}, ContDiffOn ℝ ∞ f U →
      ContDiffOn ℝ ∞ ((partialDerivReal j)^[k] f) U
  | 0, _, hf => hf
  | k + 1, _, hf => by
      rw [Function.iterate_succ_apply']
      exact contDiffOn_partialDerivReal hU (contDiffOn_iterate_partialDerivReal hU j k hf) j

/-- `multiIndexPartialDeriv` preserves `ContDiffOn ℝ ∞` on an open set. -/
theorem contDiffOn_multiIndexPartialDeriv {U : Set Euclid3} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f : Euclid3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (multiIndexPartialDeriv α f) U :=
  contDiffOn_iterate_partialDerivReal hU 0 (α 0)
    (contDiffOn_iterate_partialDerivReal hU 1 (α 1)
      (contDiffOn_iterate_partialDerivReal hU 2 (α 2) hf))

private theorem iterate_partialDerivReal_eqOn_of_eqOn {U : Set Euclid3} (hU : IsOpen U)
    (j : Fin 3) :
    ∀ (k : ℕ) {f g : Euclid3 → ℝ}, EqOn f g U →
      EqOn ((partialDerivReal j)^[k] f) ((partialDerivReal j)^[k] g) U
  | 0, _, _, h => h
  | k + 1, _, _, h => by
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact partialDerivReal_congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, iterate_partialDerivReal_eqOn_of_eqOn hU j k h⟩) j

/-- `multiIndexPartialDeriv` depends only on the restriction of `f` to an open set `U`. -/
theorem multiIndexPartialDeriv_eqOn_of_eqOn {U : Set Euclid3} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : Euclid3 → ℝ} (h : EqOn f g U) :
    EqOn (multiIndexPartialDeriv α f) (multiIndexPartialDeriv α g) U :=
  iterate_partialDerivReal_eqOn_of_eqOn hU 0 (α 0)
    (iterate_partialDerivReal_eqOn_of_eqOn hU 1 (α 1)
      (iterate_partialDerivReal_eqOn_of_eqOn hU 2 (α 2) h))

private theorem partialDerivReal_comm_on {U : Set Euclid3} (hU : IsOpen U) {f : Euclid3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i j : Fin 3) :
    EqOn (partialDerivReal i (partialDerivReal j f))
      (partialDerivReal j (partialDerivReal i f)) U := by
  intro x hx
  have hat : ContDiffAt ℝ 2 f x := (hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hat.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [partialDerivReal_apply, partialDerivReal_apply,
    funext (partialDerivReal_apply j f), funext (partialDerivReal_apply i f)]
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hat.isSymmSndFDerivAt (by norm_num)).eq _ _

private theorem partialDerivReal_comm_iterate_on {U : Set Euclid3} (hU : IsOpen U) (i j : Fin 3) :
    ∀ (k : ℕ) {f : Euclid3 → ℝ}, ContDiffOn ℝ ∞ f U →
      EqOn (partialDerivReal i ((partialDerivReal j)^[k] f))
        ((partialDerivReal j)^[k] (partialDerivReal i f)) U
  | 0, _, _ => fun _ _ ↦ rfl
  | k + 1, _, hf => by
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hcomm := partialDerivReal_comm_on hU
        (contDiffOn_iterate_partialDerivReal hU j k hf) i j hx
      have hstep := partialDerivReal_congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, partialDerivReal_comm_iterate_on hU i j k hf⟩) j
      exact hcomm.trans hstep

private theorem iterate_partialDerivReal_comm_on {U : Set Euclid3} (hU : IsOpen U) (i j : Fin 3) :
    ∀ (a b : ℕ) {f : Euclid3 → ℝ}, ContDiffOn ℝ ∞ f U →
      EqOn ((partialDerivReal i)^[a] ((partialDerivReal j)^[b] f))
        ((partialDerivReal j)^[b] ((partialDerivReal i)^[a] f)) U
  | 0, _, _, _ => fun _ _ ↦ rfl
  | a + 1, b, _, hf => by
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := partialDerivReal_congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, iterate_partialDerivReal_comm_on hU i j a b hf⟩) i
      have h2 := partialDerivReal_comm_iterate_on hU i j b
        (contDiffOn_iterate_partialDerivReal hU i a hf) hx
      exact h1.trans h2

/-- Semigroup law `∂^(α + β) f = ∂^α (∂^β f)` on an open set `U` for `f ∈ C^∞(U)`. -/
theorem multiIndexPartialDeriv_add_on {U : Set Euclid3} (hU : IsOpen U) (α β : Fin 3 → ℕ)
    {f : Euclid3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x : Euclid3} (hx : x ∈ U) :
    multiIndexPartialDeriv (α + β) f x =
      multiIndexPartialDeriv α (multiIndexPartialDeriv β f) x := by
  simp only [multiIndexPartialDeriv_def, Pi.add_apply, Function.iterate_add_apply]
  have h2 := contDiffOn_iterate_partialDerivReal hU 2 (β 2) hf
  have h12 := contDiffOn_iterate_partialDerivReal hU 1 (β 1) h2
  have h2a := contDiffOn_iterate_partialDerivReal hU 2 (α 2) h2
  have h1b2a := contDiffOn_iterate_partialDerivReal hU 1 (β 1) h2a
  have hstep1 : EqOn
      ((partialDerivReal 2)^[α 2] ((partialDerivReal 0)^[β 0]
        ((partialDerivReal 1)^[β 1] ((partialDerivReal 2)^[β 2] f))))
      ((partialDerivReal 0)^[β 0] ((partialDerivReal 1)^[β 1]
        ((partialDerivReal 2)^[α 2] ((partialDerivReal 2)^[β 2] f)))) U := by
    intro y hy
    have ha := iterate_partialDerivReal_comm_on hU 2 0 (α 2) (β 0) h12 hy
    have hb := iterate_partialDerivReal_eqOn_of_eqOn hU 0 (β 0)
      (iterate_partialDerivReal_comm_on hU 2 1 (α 2) (β 1) h2) hy
    exact ha.trans hb
  have hstep2 : EqOn
      ((partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2]
        ((partialDerivReal 0)^[β 0] ((partialDerivReal 1)^[β 1]
          ((partialDerivReal 2)^[β 2] f)))))
      ((partialDerivReal 0)^[β 0] ((partialDerivReal 1)^[α 1]
        ((partialDerivReal 1)^[β 1] ((partialDerivReal 2)^[α 2]
          ((partialDerivReal 2)^[β 2] f))))) U := by
    intro y hy
    have ha := iterate_partialDerivReal_eqOn_of_eqOn hU 1 (α 1) hstep1 hy
    have hb := iterate_partialDerivReal_comm_on hU 1 0 (α 1) (β 0) h1b2a hy
    exact ha.trans hb
  exact (iterate_partialDerivReal_eqOn_of_eqOn hU 0 (α 0) hstep2 hx).symm

/-- Additivity of `partialDerivReal` on an open set for smooth functions. -/
theorem partialDerivReal_add_on {U : Set Euclid3} (hU : IsOpen U) {f g : Euclid3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (j : Fin 3) {x : Euclid3} (hx : x ∈ U) :
    partialDerivReal j (fun y ↦ f y + g y) x = partialDerivReal j f x + partialDerivReal j g x := by
  have hdf := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdg := (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
    (hdf.hasFDerivAt.fun_add hdg.hasFDerivAt).fderiv, _root_.add_apply]

/-- Scalar linearity of `partialDerivReal` on an open set for smooth functions. -/
theorem partialDerivReal_const_mul_on {U : Set Euclid3} (hU : IsOpen U) {f : Euclid3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) (j : Fin 3) {x : Euclid3} (hx : x ∈ U) :
    partialDerivReal j (fun y ↦ c * f y) x = c * partialDerivReal j f x := by
  have hdf := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [partialDerivReal_apply, partialDerivReal_apply, (hdf.hasFDerivAt.const_mul c).fderiv,
    _root_.smul_apply, smul_eq_mul]

/-- Product rule for `partialDerivReal` on an open set for smooth functions. -/
theorem partialDerivReal_mul_on {U : Set Euclid3} (hU : IsOpen U) {f g : Euclid3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (j : Fin 3) {x : Euclid3} (hx : x ∈ U) :
    partialDerivReal j (fun y ↦ f y * g y) x =
      partialDerivReal j f x * g x + f x * partialDerivReal j g x := by
  have hdf := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdg := (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
    (hdf.hasFDerivAt.fun_mul hdg.hasFDerivAt).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem iterate_partialDerivReal_add_on {U : Set Euclid3} (hU : IsOpen U) (j : Fin 3) :
    ∀ (k : ℕ) {f g : Euclid3 → ℝ}, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      EqOn ((partialDerivReal j)^[k] (fun y ↦ f y + g y))
        (fun y ↦ (partialDerivReal j)^[k] f y + (partialDerivReal j)^[k] g y) U
  | 0, _, _, _, _ => fun _ _ ↦ rfl
  | k + 1, _, _, hf, hg => by
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := partialDerivReal_congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, iterate_partialDerivReal_add_on hU j k hf hg⟩) j
      have h2 := partialDerivReal_add_on hU (contDiffOn_iterate_partialDerivReal hU j k hf)
        (contDiffOn_iterate_partialDerivReal hU j k hg) j hx
      exact h1.trans h2

/-- Additivity of `multiIndexPartialDeriv` on an open set for smooth functions. -/
theorem multiIndexPartialDeriv_add_fun_on {U : Set Euclid3} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : Euclid3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : Euclid3}
    (hx : x ∈ U) :
    multiIndexPartialDeriv α (fun y ↦ f y + g y) x =
      multiIndexPartialDeriv α f x + multiIndexPartialDeriv α g x := by
  simp only [multiIndexPartialDeriv_def]
  have h2f := contDiffOn_iterate_partialDerivReal hU 2 (α 2) hf
  have h2g := contDiffOn_iterate_partialDerivReal hU 2 (α 2) hg
  have h1f := contDiffOn_iterate_partialDerivReal hU 1 (α 1) h2f
  have h1g := contDiffOn_iterate_partialDerivReal hU 1 (α 1) h2g
  have heq2 := iterate_partialDerivReal_add_on hU 2 (α 2) hf hg
  have heq1 : EqOn
      ((partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] (fun y ↦ f y + g y)))
      (fun y ↦ (partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] f) y +
        (partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] g) y) U := by
    intro y hy
    exact (iterate_partialDerivReal_eqOn_of_eqOn hU 1 (α 1) heq2 hy).trans
      (iterate_partialDerivReal_add_on hU 1 (α 1) h2f h2g hy)
  exact (iterate_partialDerivReal_eqOn_of_eqOn hU 0 (α 0) heq1 hx).trans
    (iterate_partialDerivReal_add_on hU 0 (α 0) h1f h1g hx)

private theorem iterate_partialDerivReal_const_mul_on {U : Set Euclid3} (hU : IsOpen U)
    (j : Fin 3) :
    ∀ (k : ℕ) (c : ℝ) {f : Euclid3 → ℝ}, ContDiffOn ℝ ∞ f U →
      EqOn ((partialDerivReal j)^[k] (fun y ↦ c * f y))
        (fun y ↦ c * (partialDerivReal j)^[k] f y) U
  | 0, _, _, _ => fun _ _ ↦ rfl
  | k + 1, c, _, hf => by
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := partialDerivReal_congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, iterate_partialDerivReal_const_mul_on hU j k c hf⟩) j
      have h2 := partialDerivReal_const_mul_on hU (contDiffOn_iterate_partialDerivReal hU j k hf)
        c j hx
      exact h1.trans h2

/-- Scalar linearity of `multiIndexPartialDeriv` on an open set for smooth functions. -/
theorem multiIndexPartialDeriv_const_mul_on {U : Set Euclid3} (hU : IsOpen U) (α : Fin 3 → ℕ)
    (c : ℝ) {f : Euclid3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x : Euclid3} (hx : x ∈ U) :
    multiIndexPartialDeriv α (fun y ↦ c * f y) x = c * multiIndexPartialDeriv α f x := by
  simp only [multiIndexPartialDeriv_def]
  have h2f := contDiffOn_iterate_partialDerivReal hU 2 (α 2) hf
  have h1f := contDiffOn_iterate_partialDerivReal hU 1 (α 1) h2f
  have heq2 := iterate_partialDerivReal_const_mul_on hU 2 (α 2) c hf
  have heq1 : EqOn
      ((partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] (fun y ↦ c * f y)))
      (fun y ↦ c * (partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] f) y) U := by
    intro y hy
    exact (iterate_partialDerivReal_eqOn_of_eqOn hU 1 (α 1) heq2 hy).trans
      (iterate_partialDerivReal_const_mul_on hU 1 (α 1) c h2f hy)
  exact (iterate_partialDerivReal_eqOn_of_eqOn hU 0 (α 0) heq1 hx).trans
    (iterate_partialDerivReal_const_mul_on hU 0 (α 0) c h1f hx)

/-- Multi-index derivative of a constant function vanishes for `1 ≤ |α|`. -/
theorem multiIndexPartialDeriv_const_eq_zero {α : Fin 3 → ℕ} (hα : 1 ≤ multiIndexAbs α) (c : ℝ)
    (x : Euclid3) : multiIndexPartialDeriv α (fun _ ↦ c) x = 0 := by
  have hex : ∃ j : Fin 3, 1 ≤ α j := by
    by_contra hall
    push Not at hall
    have hz : multiIndexAbs α = 0 := by
      rw [multiIndexAbs_apply]
      exact Finset.sum_eq_zero fun j _ ↦ Nat.lt_one_iff.mp (hall j)
    omega
  obtain ⟨j, hj⟩ := hex
  let β : Fin 3 → ℕ := fun i ↦ if i = j then α j - 1 else α i
  have hαeq : α = β + unitMultiIndex j := by
    ext i
    by_cases hi : i = j
    · subst hi; simp only [β, Pi.add_apply, ↓reduceIte, unitMultiIndex_self]; omega
    · simp only [β, Pi.add_apply, hi, ↓reduceIte, unitMultiIndex_of_ne hi, add_zero]
  rw [hαeq, multiIndexPartialDeriv_add β (unitMultiIndex j) contDiff_const,
    multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_const]
  have hzero : multiIndexPartialDeriv β (fun _ ↦ (0 : ℝ)) x = 0 := by
    have h0 := multiIndexPartialDeriv_const_mul_on isOpen_univ β 0 (f := fun _ ↦ (1 : ℝ))
      contDiffOn_const (mem_univ x)
    simpa using h0
  exact hzero

end OpenSetMultiIndex

/-! ### Epigraph, hypograph, and upper half-space -/

section EpigraphHypograph

/-- Open three-dimensional epigraph `{(x', x₂) ∈ ℝ³ | φ(x') < x₂}` of `φ : ℝ² → ℝ`. -/
def epigraph3 (φ : EuclideanSpace ℝ (Fin 2) → ℝ) : Set Euclid3 :=
  {x : Euclid3 | φ (tangentialCoord x) < x 2}

/-- Definitional unfolding of `epigraph3`. -/
theorem epigraph3_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    epigraph3 φ = {x : Euclid3 | φ (tangentialCoord x) < x 2} := by rfl

/-- Membership characterization for `epigraph3`. -/
@[simp, grind =] theorem mem_epigraph3 {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Euclid3} :
    x ∈ epigraph3 φ ↔ φ (tangentialCoord x) < x 2 := by exact Iff.rfl

/-- Open three-dimensional hypograph `{(x', x₂) ∈ ℝ³ | x₂ < φ(x')}` of `φ : ℝ² → ℝ`. -/
def hypograph3 (φ : EuclideanSpace ℝ (Fin 2) → ℝ) : Set Euclid3 :=
  {x : Euclid3 | x 2 < φ (tangentialCoord x)}

/-- Definitional unfolding of `hypograph3`. -/
theorem hypograph3_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    hypograph3 φ = {x : Euclid3 | x 2 < φ (tangentialCoord x)} := by rfl

/-- Membership characterization for `hypograph3`. -/
@[simp, grind =] theorem mem_hypograph3 {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Euclid3} :
    x ∈ hypograph3 φ ↔ x 2 < φ (tangentialCoord x) := by exact Iff.rfl

/-- Open three-dimensional upper half-space `{x ∈ ℝ³ | 0 < x₂}`. -/
def upperHalf3 : Set Euclid3 := {x : Euclid3 | 0 < x 2}

/-- Definitional unfolding of `upperHalf3`. -/
theorem upperHalf3_def : upperHalf3 = {x : Euclid3 | 0 < x 2} := by rfl

/-- Membership characterization for `upperHalf3`. -/
@[simp, grind =] theorem mem_upperHalf3 {x : Euclid3} :
    x ∈ upperHalf3 ↔ 0 < x 2 := by exact Iff.rfl

private def tangentialCLM3 : Euclid3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := tangentialCoord
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }

private theorem tangentialCLM3_apply (x : Euclid3) :
    tangentialCLM3 x = tangentialCoord x := rfl

/-- Continuity of `tangentialCoord` on `ℝ³`. -/
theorem cont_steinTangCoord3 :
    Continuous (tangentialCoord : Euclid3 → EuclideanSpace ℝ (Fin 2)) :=
  tangentialCLM3.continuous

/-- Smoothness of `tangentialCoord` on `ℝ³`. -/
theorem contDiff_tangentialCoord3 :
    ContDiff ℝ ∞ (tangentialCoord : Euclid3 → EuclideanSpace ℝ (Fin 2)) :=
  tangentialCLM3.contDiff

/-- Continuity of a Lipschitz profile `φ : ℝ² → ℝ`. -/
theorem continuous_of_lipschitz_profile {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) : Continuous φ := by
  have hlip : LipschitzWith ⟨M, hM⟩ φ := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hφ a b
  exact hlip.continuous

/-- The epigraph of a continuous profile `φ : ℝ² → ℝ` is open in `ℝ³`. -/
theorem isOpen_epigraph3 {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : Continuous φ) :
    IsOpen (epigraph3 φ) :=
  isOpen_lt (hφ.comp cont_steinTangCoord3)
    (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous

/-- The hypograph of a continuous profile `φ : ℝ² → ℝ` is open in `ℝ³`. -/
theorem isOpen_hypograph3 {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : Continuous φ) :
    IsOpen (hypograph3 φ) :=
  isOpen_lt (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous
    (hφ.comp cont_steinTangCoord3)

/-- The open upper half-space `upperHalf3` is open in `ℝ³`. -/
theorem isOpen_upperHalf3 : IsOpen upperHalf3 :=
  isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous

end EpigraphHypograph

/-! ### Regularized Lipschitz profile on `upperHalf3` -/

section RegularizedProfile

private abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

private def bump2D : ContDiffBump (0 : Euclid2) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def mollifier2D : Euclid2 → ℝ := bump2D.normed volume

private theorem contDiff_mollifier2D : ContDiff ℝ ∞ mollifier2D := bump2D.contDiff_normed

private theorem nonneg_mollifier2D (z : Euclid2) : 0 ≤ mollifier2D z := bump2D.nonneg_normed z

private theorem integral_mollifier2D : ∫ z : Euclid2, mollifier2D z = 1 :=
  bump2D.integral_normed

private theorem tsupport_mollifier2D_subset :
    tsupport mollifier2D ⊆ closedBall (0 : Euclid2) (1 / 2) := by
  rw [mollifier2D, bump2D.tsupport_normed_eq]; rfl

private def scaleKernel (Ψ : Euclid2 → ℝ) (k : ℕ) (x : Euclid3) (w : Euclid2) : ℝ :=
  (x 2) ^ (-(k : ℤ)) * Ψ ((x 2)⁻¹ • (tangentialCoord x - w))

private def scaleKernelInt (φ Ψ : Euclid2 → ℝ) (k : ℕ) (x : Euclid3) : ℝ :=
  ∫ w : Euclid2, φ w * scaleKernel Ψ k x w

/-- Smoothly regularized boundary profile `Φ(x', t) = ∫ φ(x' - t z) η(z) dz` on `upperHalf3`. -/
def steinRegProfile (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) : ℝ :=
  scaleKernelInt φ mollifier2D 2 x

private theorem scaleKernelInt_eq_z_integral (φ Ψ : Euclid2 → ℝ) (k : ℕ) {x : Euclid3}
    (hx : 0 < x 2) :
    scaleKernelInt φ Ψ k x =
      (x 2) ^ (2 - (k : ℤ)) * ∫ z : Euclid2, φ (tangentialCoord x - x 2 • z) * Ψ z := by
  unfold scaleKernelInt scaleKernel
  have hpull :
      (∫ w : Euclid2, φ w * ((x 2) ^ (-(k : ℤ)) * Ψ ((x 2)⁻¹ • (tangentialCoord x - w)))) =
        (x 2) ^ (-(k : ℤ)) * ∫ w : Euclid2, φ w * Ψ ((x 2)⁻¹ • (tangentialCoord x - w)) := by
    rw [← integral_const_mul]
    congr 1; ext w; ring
  rw [hpull]
  have hsub : (∫ w : Euclid2, φ w * Ψ ((x 2)⁻¹ • (tangentialCoord x - w))) =
      ∫ u : Euclid2, φ (tangentialCoord x - u) * Ψ ((x 2)⁻¹ • u) := by
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun w ↦ φ w * Ψ ((x 2)⁻¹ • (tangentialCoord x - w)))
        volume (tangentialCoord x)).symm
  rw [hsub]
  have hsmul : (∫ u : Euclid2, φ (tangentialCoord x - u) * Ψ ((x 2)⁻¹ • u)) =
      (x 2) ^ 2 * ∫ z : Euclid2, φ (tangentialCoord x - x 2 • z) * Ψ z := by
    let F : Euclid2 → ℝ := fun z ↦ φ (tangentialCoord x - x 2 • z) * Ψ z
    have hf : (fun u : Euclid2 ↦ φ (tangentialCoord x - u) * Ψ ((x 2)⁻¹ • u)) =
        fun u ↦ F ((x 2)⁻¹ • u) := by
      ext u; simp [F, smul_smul, mul_inv_cancel₀ hx.ne']
    rw [hf, Measure.integral_comp_inv_smul_of_nonneg (μ := volume) F hx.le]
    simp [F]
  rw [hsmul, ← mul_assoc]
  congr 1
  rw [show (2 - (k : ℤ)) = -(k : ℤ) + (2 : ℤ) by ring, zpow_add₀ hx.ne']
  norm_cast

private theorem steinRegProfile_eq_z_integral (φ : Euclid2 → ℝ) {x : Euclid3} (hx : 0 < x 2) :
    steinRegProfile φ x = ∫ z : Euclid2, φ (tangentialCoord x - x 2 • z) * mollifier2D z := by
  simpa [steinRegProfile] using scaleKernelInt_eq_z_integral φ mollifier2D 2 hx

private theorem steinRegProfile_const_one {x : Euclid3} (hx : 0 < x 2) :
    steinRegProfile (fun _ ↦ (1 : ℝ)) x = 1 := by
  rw [steinRegProfile_eq_z_integral _ hx]
  simp [integral_mollifier2D]

/-- Approximation bound `|Φ(x', t) - φ(x')| ≤ M t` for `x ∈ upperHalf3`. -/
theorem abs_steinRegProfile_sub_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {x : Euclid3} (hx : 0 < x 2) :
    |steinRegProfile φ x - φ (tangentialCoord x)| ≤ M * x 2 := by
  rw [steinRegProfile_eq_z_integral φ hx]
  have hφc := continuous_of_lipschitz_profile hM hφ
  have hcs : HasCompactSupport mollifier2D := bump2D.hasCompactSupport_normed
  have hcont1 : Continuous (fun z : Euclid2 ↦ φ (tangentialCoord x - x 2 • z) * mollifier2D z) :=
    (hφc.comp (by fun_prop)).mul contDiff_mollifier2D.continuous
  have hint1 : Integrable (fun z : Euclid2 ↦ φ (tangentialCoord x - x 2 • z) * mollifier2D z) :=
    hcont1.integrable_of_hasCompactSupport hcs.mul_left
  have hint2 : Integrable (fun z : Euclid2 ↦ φ (tangentialCoord x) * mollifier2D z) :=
    bump2D.integrable_normed.const_mul _
  have hdiff :
      (∫ z : Euclid2, φ (tangentialCoord x - x 2 • z) * mollifier2D z) - φ (tangentialCoord x) =
        ∫ z : Euclid2, (φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)) *
          mollifier2D z := by
    have hconst : ∫ z : Euclid2, φ (tangentialCoord x) * mollifier2D z = φ (tangentialCoord x) := by
      rw [integral_const_mul, integral_mollifier2D, mul_one]
    conv_lhs => rw [← hconst]
    rw [← integral_sub hint1 hint2]
    congr 1; ext z; ring
  have hint_sub : Integrable
      (fun z : Euclid2 ↦ (φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)) *
        mollifier2D z) :=
    (hint1.sub hint2).congr (by filter_upwards with z; simp only [Pi.sub_apply]; ring)
  rw [hdiff]
  calc |∫ z : Euclid2, (φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)) * mollifier2D z|
      ≤ ∫ z : Euclid2, |(φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)) *
          mollifier2D z| := abs_integral_le_integral_abs
    _ ≤ ∫ z : Euclid2, (M * x 2) * mollifier2D z := by
        refine integral_mono hint_sub.abs (bump2D.integrable_normed.const_mul _) fun z ↦ ?_
        by_cases hz : z ∈ closedBall (0 : Euclid2) (1 / 2)
        · rw [abs_mul, abs_of_nonneg (nonneg_mollifier2D z)]
          have hlip := hφ (tangentialCoord x - x 2 • z) (tangentialCoord x)
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hx.le] at hlip
          have hzle : ‖z‖ ≤ 1 := by
            have h12 : ‖z‖ ≤ 1 / 2 := by simpa [mem_closedBall_zero_iff] using hz
            linarith
          have hbound : |φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)| ≤ M * x 2 := by
            calc |φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)|
                ≤ M * (x 2 * ‖z‖) := hlip
              _ ≤ M * (x 2 * 1) := by gcongr
              _ = M * x 2 := by ring
          exact mul_le_mul_of_nonneg_right hbound (nonneg_mollifier2D z)
        · have hm0 : mollifier2D z = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_mollifier2D_subset hm)
          simp [hm0]
    _ = M * x 2 := by rw [integral_const_mul, integral_mollifier2D, mul_one]

private def stepKernel (j : Fin 3) (k : ℕ) (Ψ : Euclid2 → ℝ) (z : Euclid2) : ℝ :=
  match j with
  | ⟨0, _⟩ => fderiv ℝ Ψ z (EuclideanSpace.single 0 1)
  | ⟨1, _⟩ => fderiv ℝ Ψ z (EuclideanSpace.single 1 1)
  | ⟨2, _⟩ => -(k : ℝ) * Ψ z - fderiv ℝ Ψ z z

private theorem contDiff_stepKernel (j : Fin 3) (k : ℕ) {Ψ : Euclid2 → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) :
    ContDiff ℝ ∞ (stepKernel j k Ψ) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ Ψ) := hΨ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)
  fin_cases j
  · exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).contDiff).comp hfd
  · exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).contDiff).comp hfd
  · exact (contDiff_const.mul hΨ).sub (hfd.clm_apply contDiff_id)

private theorem tsupport_stepKernel_subset (j : Fin 3) (k : ℕ) {Ψ : Euclid2 → ℝ}
    (hΨ : tsupport Ψ ⊆ closedBall (0 : Euclid2) (1 / 2)) :
    tsupport (stepKernel j k Ψ) ⊆ closedBall (0 : Euclid2) (1 / 2) := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hz
  by_contra hnot
  have hnot' : z ∉ tsupport Ψ := fun hm ↦ hnot (hΨ hm)
  have h0 : Ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot'
  have hd0 : fderiv ℝ Ψ z = 0 := fderiv_of_notMem_tsupport ℝ hnot'
  fin_cases j <;> simp [stepKernel, h0, hd0] at hz

private theorem contDiffOn_scaleKernel (Ψ : Euclid2 → ℝ) (hΨ : ContDiff ℝ ∞ Ψ) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : Euclid3 × Euclid2 ↦ scaleKernel Ψ k p.1 p.2)
      (upperHalf3 ×ˢ (univ : Set Euclid2)) := by
  have hcoord : ContDiffOn ℝ ∞ (fun p : Euclid3 × Euclid2 ↦ p.1 2) (upperHalf3 ×ˢ univ) :=
    ((EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffOn
  have hne : ∀ p ∈ upperHalf3 ×ˢ (univ : Set Euclid2), p.1 2 ≠ 0 := fun p hp ↦ ne_of_gt hp.1
  have hinv : ContDiffOn ℝ ∞ (fun p : Euclid3 × Euclid2 ↦ (p.1 2)⁻¹) (upperHalf3 ×ˢ univ) :=
    hcoord.inv hne
  have hpow : ContDiffOn ℝ ∞ (fun p : Euclid3 × Euclid2 ↦ (p.1 2) ^ (-(k : ℤ)))
      (upperHalf3 ×ˢ univ) := by
    refine (hinv.pow k).congr fun p _ ↦ ?_
    dsimp only
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hdiff : ContDiffOn ℝ ∞ (fun p : Euclid3 × Euclid2 ↦ tangentialCoord p.1 - p.2)
      (upperHalf3 ×ˢ univ) :=
    ((contDiff_tangentialCoord3.comp contDiff_fst).sub contDiff_snd).contDiffOn
  have harg : ContDiffOn ℝ ∞
      (fun p : Euclid3 × Euclid2 ↦ (p.1 2)⁻¹ • (tangentialCoord p.1 - p.2))
      (upperHalf3 ×ˢ univ) := hinv.smul hdiff
  exact hpow.mul (hΨ.comp_contDiffOn harg)

private theorem partialDerivReal_scaleKernel (Ψ : Euclid2 → ℝ) (hΨ : ContDiff ℝ ∞ Ψ) (k : ℕ)
    (j : Fin 3) {x : Euclid3} (hx : 0 < x 2) (w : Euclid2) :
    partialDerivReal j (fun y ↦ scaleKernel Ψ k y w) x =
      scaleKernel (stepKernel j k Ψ) (k + 1) x w := by
  let e_j : Euclid3 := EuclideanSpace.single j 1
  have hxne : x 2 ≠ 0 := hx.ne'
  have hcoord : HasFDerivAt (fun y : Euclid3 ↦ y 2)
      (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hinv : HasFDerivAt (fun y : Euclid3 ↦ (y 2)⁻¹)
      ((-((x 2) ^ 2)⁻¹) • (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) x :=
    (hasDerivAt_inv hxne).comp_hasFDerivAt x hcoord
  have hpow_z : HasFDerivAt (fun y : Euclid3 ↦ (y 2) ^ (-(k : ℤ)))
      ((-(k : ℝ) * (x 2) ^ (-(k : ℤ) - 1)) •
        (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) x := by
    have h1 := (hasDerivAt_zpow (𝕜 := ℝ) (-(k : ℤ)) (x 2) (Or.inl hxne)).comp_hasFDerivAt x hcoord
    simpa only [Function.comp_def, Int.cast_neg, Int.cast_natCast] using h1
  have hsub : HasFDerivAt (fun y : Euclid3 ↦ tangentialCoord y - w) tangentialCLM3 x := by
    have h1 := tangentialCLM3.hasFDerivAt.fun_sub (hasFDerivAt_const w x)
    have htang : (fun y : Euclid3 ↦ tangentialCLM3 y - w) = fun y ↦ tangentialCoord y - w :=
      funext fun y ↦ by simp [tangentialCLM3_apply]
    simpa [htang] using h1
  have harg : HasFDerivAt (fun y : Euclid3 ↦ (y 2)⁻¹ • (tangentialCoord y - w))
      (((-((x 2) ^ 2)⁻¹) • (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)).smulRight
        (tangentialCoord x - w) + (x 2)⁻¹ • tangentialCLM3) x := by
    rw [add_comm]
    exact hinv.fun_smul hsub
  set u : Euclid2 := (x 2)⁻¹ • (tangentialCoord x - w)
  have hΨu : HasFDerivAt Ψ (fderiv ℝ Ψ u) u := (hΨ.differentiable (by simp) u).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : Euclid3 ↦ Ψ ((y 2)⁻¹ • (tangentialCoord y - w)))
      ((fderiv ℝ Ψ u).comp
        (((-((x 2) ^ 2)⁻¹) • (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)).smulRight
          (tangentialCoord x - w) + (x 2)⁻¹ • tangentialCLM3)) x := hΨu.comp x harg
  have hprod := hpow_z.fun_mul hcomp
  have hproj (v : Euclid3) : (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ) v = v 2 := rfl
  rw [partialDerivReal_apply, show (fun y ↦ scaleKernel Ψ k y w) =
    fun y ↦ (y 2) ^ (-(k : ℤ)) * Ψ ((y 2)⁻¹ • (tangentialCoord y - w)) from rfl, hprod.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, hproj, tangentialCLM3_apply]
  fin_cases j
  · have he2 : e_j 2 = 0 := by simp [e_j]
    have het : tangentialCoord e_j = EuclideanSpace.single 0 1 := by
      ext i; fin_cases i <;> simp [e_j]
    change (x 2) ^ (-(k : ℤ)) *
        fderiv ℝ Ψ u (((-((x 2) ^ 2)⁻¹) * e_j 2) • (tangentialCoord x - w) +
          (x 2)⁻¹ • tangentialCoord e_j) +
      Ψ u * (-(k : ℝ) * (x 2) ^ (-(k : ℤ) - 1) * e_j 2) =
      scaleKernel (stepKernel 0 k Ψ) (k + 1) x w
    rw [he2, het]
    simp only [mul_zero, zero_smul, zero_add, map_smul, smul_eq_mul, add_zero,
      scaleKernel, stepKernel]
    rw [show -(↑(k + 1) : ℤ) = -(k : ℤ) + (-1 : ℤ) by push_cast; ring, zpow_add₀ hxne, zpow_neg_one]
    ring
  · have he2 : e_j 2 = 0 := by simp [e_j]
    have het : tangentialCoord e_j = EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp [e_j]
    change (x 2) ^ (-(k : ℤ)) *
        fderiv ℝ Ψ u (((-((x 2) ^ 2)⁻¹) * e_j 2) • (tangentialCoord x - w) +
          (x 2)⁻¹ • tangentialCoord e_j) +
      Ψ u * (-(k : ℝ) * (x 2) ^ (-(k : ℤ) - 1) * e_j 2) =
      scaleKernel (stepKernel 1 k Ψ) (k + 1) x w
    rw [he2, het]
    simp only [mul_zero, zero_smul, zero_add, map_smul, smul_eq_mul, add_zero,
      scaleKernel, stepKernel]
    rw [show -(↑(k + 1) : ℤ) = -(k : ℤ) + (-1 : ℤ) by push_cast; ring, zpow_add₀ hxne, zpow_neg_one]
    ring
  · have he2 : e_j 2 = 1 := by simp [e_j]
    have het : tangentialCoord e_j = 0 := by
      ext i; fin_cases i <;> simp [e_j]
    change (x 2) ^ (-(k : ℤ)) *
        fderiv ℝ Ψ u (((-((x 2) ^ 2)⁻¹) * e_j 2) • (tangentialCoord x - w) +
          (x 2)⁻¹ • tangentialCoord e_j) +
      Ψ u * (-(k : ℝ) * (x 2) ^ (-(k : ℤ) - 1) * e_j 2) =
      scaleKernel (stepKernel 2 k Ψ) (k + 1) x w
    rw [he2, het]
    simp only [smul_zero, add_zero, mul_one, scaleKernel, stepKernel]
    have hsm : (-((x 2) ^ 2)⁻¹) • (tangentialCoord x - w) = (-(x 2)⁻¹) • u := by
      simp only [u, smul_smul]; congr 1; field_simp
    rw [hsm, map_smul, smul_eq_mul]
    have hexp1 : -(k : ℤ) - 1 = -(↑(k + 1) : ℤ) := by push_cast; ring
    have hpow_next : (x 2) ^ (-(k : ℤ)) * -(x 2)⁻¹ = -(x 2) ^ (-(↑(k + 1) : ℤ)) := by
      rw [show -(↑(k + 1) : ℤ) = -(k : ℤ) + (-1 : ℤ) by push_cast; ring, zpow_add₀ hxne,
        zpow_neg_one]
      ring
    rw [hexp1]
    push_cast
    calc (x 2) ^ (-(k : ℤ)) * (-(x 2)⁻¹ * fderiv ℝ Ψ u u) +
            Ψ u * (-(k : ℝ) * (x 2) ^ (-(↑(k + 1) : ℤ)))
        = ((x 2) ^ (-(k : ℤ)) * -(x 2)⁻¹) * fderiv ℝ Ψ u u +
            -(k : ℝ) * (x 2) ^ (-(↑(k + 1) : ℤ)) * Ψ u := by ring
      _ = (-(x 2) ^ (-(↑(k + 1) : ℤ))) * fderiv ℝ Ψ u u +
            -(k : ℝ) * (x 2) ^ (-(↑(k + 1) : ℤ)) * Ψ u := by rw [hpow_next]
      _ = (x 2) ^ (-(↑(k + 1) : ℤ)) * (-(k : ℝ) * Ψ u - fderiv ℝ Ψ u u) := by ring

private theorem scaleKernelInt_contDiffOn_and_partialDerivReal {φ Ψ : Euclid2 → ℝ}
    (hφ : Continuous φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨsupp : tsupport Ψ ⊆ closedBall (0 : Euclid2) (1 / 2)) (k : ℕ) :
    ContDiffOn ℝ ∞ (scaleKernelInt φ Ψ k) upperHalf3 ∧
      ∀ j : Fin 3, ∀ x ∈ upperHalf3,
        partialDerivReal j (scaleKernelInt φ Ψ k) x =
          scaleKernelInt φ (stepKernel j k Ψ) (k + 1) x := by
  have hloc : ∀ x₀ ∈ upperHalf3,
      ContDiffAt ℝ ∞ (scaleKernelInt φ Ψ k) x₀ ∧
        ∀ j : Fin 3, partialDerivReal j (scaleKernelInt φ Ψ k) x₀ =
          scaleKernelInt φ (stepKernel j k Ψ) (k + 1) x₀ := by
    intro x₀ hx₀
    have hx₀pos : 0 < x₀ 2 := hx₀
    let U : Set Euclid3 :=
      {x : Euclid3 | ‖tangentialCoord x - tangentialCoord x₀‖ < 1 ∧
        x₀ 2 / 2 < x 2 ∧ x 2 < 2 * x₀ 2}
    have hUopen : IsOpen U :=
      (isOpen_lt (cont_steinTangCoord3.sub continuous_const).norm continuous_const).inter
        ((isOpen_lt continuous_const
          (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous
            continuous_const))
    have hx₀U : x₀ ∈ U := ⟨by simp, by linarith, by linarith⟩
    have hUsub : U ⊆ upperHalf3 := fun x hx ↦ by
      rw [mem_upperHalf3]; linarith [hx.2.1]
    let K : Set Euclid2 := closedBall (tangentialCoord x₀) (1 + x₀ 2)
    have hKcomp : IsCompact K := isCompact_closedBall _ _
    have hKmeas : MeasurableSet K := measurableSet_closedBall
    have hvanish : ∀ (Ψ' : Euclid2 → ℝ), tsupport Ψ' ⊆ closedBall (0 : Euclid2) (1 / 2) →
        ∀ (m : ℕ) (x : Euclid3), x ∈ U → ∀ w ∉ K, φ w * scaleKernel Ψ' m x w = 0 := by
      intro Ψ' hsupp' m x hx w hw
      have hnot : (x 2)⁻¹ • (tangentialCoord x - w) ∉ closedBall (0 : Euclid2) (1 / 2) := by
        intro hmem
        apply hw
        have hpos : 0 < x 2 := hUsub hx
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
          at hmem
        have hwx : ‖w - tangentialCoord x‖ ≤ x 2 / 2 := by
          rw [norm_sub_rev]
          have hmul := mul_le_mul_of_nonneg_left hmem hpos.le
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
          linarith
        have htri : ‖w - tangentialCoord x₀‖ ≤
            ‖w - tangentialCoord x‖ + ‖tangentialCoord x - tangentialCoord x₀‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (w - tangentialCoord x) (tangentialCoord x - tangentialCoord x₀)
        rw [mem_closedBall, dist_eq_norm]
        linarith [hx.1, hx.2.2]
      have h0 : Ψ' ((x 2)⁻¹ • (tangentialCoord x - w)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hsupp' hm)
      simp [scaleKernel, h0]
    have hEqU : ∀ (Ψ' : Euclid2 → ℝ), tsupport Ψ' ⊆ closedBall (0 : Euclid2) (1 / 2) →
        ∀ (m : ℕ) (x : Euclid3), x ∈ U →
          scaleKernelInt φ Ψ' m x =
            ∫ y : K, φ y.1 • scaleKernel Ψ' m x y.1 ∂(volume.comap ((↑) : K → Euclid2)) := by
      intro Ψ' hsupp' m x hx
      rw [scaleKernelInt,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
          (fun w hw ↦ hvanish Ψ' hsupp' m x hx w hw),
        ← integral_subtype_comap hKmeas]
      simp [smul_eq_mul]
    have : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
    have : IsFiniteMeasure (volume.comap ((↑) : K → Euclid2)) :=
      ⟨by rw [(MeasurableEmbedding.subtype_coe hKmeas).comap_apply, image_univ, Subtype.range_coe]
          exact measure_closedBall_lt_top⟩
    have hφint : Integrable (fun y : K ↦ φ y.1) (volume.comap ((↑) : K → Euclid2)) :=
      integrableOn_univ.1
        ((hφ.comp continuous_subtype_val).continuousOn.integrableOn_compact isCompact_univ)
    have hFcd : ContDiffOn ℝ ∞ (fun p : Euclid3 × Euclid2 ↦ scaleKernel Ψ k p.1 p.2)
        (upperHalf3 ×ˢ univ) := contDiffOn_scaleKernel Ψ hΨ k
    have hWopen : IsOpen (upperHalf3 ×ˢ (univ : Set Euclid2)) := isOpen_upperHalf3.prod isOpen_univ
    have hcdU : ContDiffOn ℝ ∞
        (fun x ↦ ∫ y : K, φ y.1 • scaleKernel Ψ k x y.1 ∂(volume.comap ((↑) : K → Euclid2))) U :=
      TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := volume.comap ((↑) : K → Euclid2))
        (ι := ((↑) : K → Euclid2)) (W := upperHalf3 ×ˢ univ) hφint continuous_subtype_val hWopen
        hFcd fun x hx _ ↦ ⟨hUsub hx, mem_univ _⟩
    have hcdAt : ContDiffAt ℝ ∞ (scaleKernelInt φ Ψ k) x₀ := by
      refine (hcdU.contDiffAt (hUopen.mem_nhds hx₀U)).congr_of_eventuallyEq ?_
      exact Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨U, hUopen.mem_nhds hx₀U, fun x hx ↦ hEqU Ψ hΨsupp k x hx⟩
    refine ⟨hcdAt, fun j ↦ ?_⟩
    have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
      (μ := volume.comap ((↑) : K → Euclid2)) (ι := ((↑) : K → Euclid2)) (W := upperHalf3 ×ˢ univ)
      hφint continuous_subtype_val hWopen (hFcd.of_le (by simp))
      (x₀ := x₀) fun _ ↦ ⟨hx₀, mem_univ _⟩
    have hfd_eq : fderiv ℝ (scaleKernelInt φ Ψ k) x₀ =
        ∫ y : K, φ y.1 • fderiv ℝ (fun x ↦ scaleKernel Ψ k x y.1) x₀
          ∂(volume.comap ((↑) : K → Euclid2)) := by
      have heq : (scaleKernelInt φ Ψ k) =ᶠ[𝓝 x₀]
          fun x ↦ ∫ y : K, φ y.1 • scaleKernel Ψ k x y.1 ∂(volume.comap ((↑) : K → Euclid2)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hUopen.mem_nhds hx₀U, fun x hx ↦ hEqU Ψ hΨsupp k x hx⟩
      rw [heq.fderiv_eq, hfd.fderiv]
    have hDcont : ContinuousOn (fun p : Euclid3 × Euclid2 ↦
        fderiv ℝ (fun x ↦ scaleKernel Ψ k x p.2) p.1) (upperHalf3 ×ˢ univ) :=
      ((hFcd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).fderiv_partial_of_isOpen (m := 0)
        hWopen).continuousOn
    have hintD : Integrable (fun y : K ↦ φ y.1 • fderiv ℝ (fun x ↦ scaleKernel Ψ k x y.1) x₀)
        (volume.comap ((↑) : K → Euclid2)) :=
      TauCeti.integrable_smul_of_continuousOn hφint continuous_subtype_val hDcont
        fun _ ↦ ⟨hx₀, mem_univ _⟩
    rw [partialDerivReal_apply, hfd_eq,
      ContinuousLinearMap.integral_apply hintD (EuclideanSpace.single j 1),
      hEqU (stepKernel j k Ψ) (tsupport_stepKernel_subset j k hΨsupp) (k + 1) x₀ hx₀U]
    congr 1; ext y
    simp only [_root_.smul_apply, smul_eq_mul]
    rw [← partialDerivReal_apply, partialDerivReal_scaleKernel Ψ hΨ k j hx₀pos y.1]
  exact ⟨fun x hx ↦ (hloc x hx).1.contDiffWithinAt, fun j x hx ↦ (hloc x hx).2 j⟩

private def iterStepKernel (j : Fin 3) : ℕ → ℕ → (Euclid2 → ℝ) → (Euclid2 → ℝ)
  | 0, _, Ψ => Ψ
  | n + 1, k, Ψ => stepKernel j (k + n) (iterStepKernel j n k Ψ)

private theorem contDiff_iterStepKernel (j : Fin 3) :
    ∀ (n k : ℕ) {Ψ : Euclid2 → ℝ}, ContDiff ℝ ∞ Ψ →
      ContDiff ℝ ∞ (iterStepKernel j n k Ψ)
  | 0, _, _, hΨ => hΨ
  | n + 1, k, _, hΨ => contDiff_stepKernel j (k + n) (contDiff_iterStepKernel j n k hΨ)

private theorem tsupport_iterStepKernel_subset (j : Fin 3) :
    ∀ (n k : ℕ) {Ψ : Euclid2 → ℝ}, tsupport Ψ ⊆ closedBall (0 : Euclid2) (1 / 2) →
      tsupport (iterStepKernel j n k Ψ) ⊆ closedBall (0 : Euclid2) (1 / 2)
  | 0, _, _, hΨ => hΨ
  | n + 1, k, _, hΨ =>
      tsupport_stepKernel_subset j (k + n) (tsupport_iterStepKernel_subset j n k hΨ)

private theorem iterate_partialDerivReal_scaleKernelInt (j : Fin 3) :
    ∀ (n k : ℕ) {φ Ψ : Euclid2 → ℝ}, Continuous φ → ContDiff ℝ ∞ Ψ →
      tsupport Ψ ⊆ closedBall (0 : Euclid2) (1 / 2) →
      EqOn ((partialDerivReal j)^[n] (scaleKernelInt φ Ψ k))
        (scaleKernelInt φ (iterStepKernel j n k Ψ) (k + n)) upperHalf3
  | 0, _, _, _, _, _, _ => fun _ _ ↦ rfl
  | n + 1, k, φ, Ψ, hφ, hΨ, hsupp => by
      intro x hx
      rw [Function.iterate_succ_apply']
      have ih := iterate_partialDerivReal_scaleKernelInt j n k hφ hΨ hsupp
      have h1 := partialDerivReal_congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨upperHalf3, isOpen_upperHalf3.mem_nhds hx, ih⟩) j
      have h2 := (scaleKernelInt_contDiffOn_and_partialDerivReal hφ
        (contDiff_iterStepKernel j n k hΨ)
        (tsupport_iterStepKernel_subset j n k hsupp) (k + n)).2 j x hx
      simpa [iterStepKernel, Nat.add_assoc] using h1.trans h2

private def multiStepKernel (α : Fin 3 → ℕ) : Euclid2 → ℝ :=
  iterStepKernel 0 (α 0) (2 + α 2 + α 1)
    (iterStepKernel 1 (α 1) (2 + α 2)
      (iterStepKernel 2 (α 2) 2 mollifier2D))

private theorem contDiff_multiStepKernel (α : Fin 3 → ℕ) : ContDiff ℝ ∞ (multiStepKernel α) :=
  contDiff_iterStepKernel 0 _ _
    (contDiff_iterStepKernel 1 _ _
      (contDiff_iterStepKernel 2 _ _ contDiff_mollifier2D))

private theorem tsupport_multiStepKernel_subset (α : Fin 3 → ℕ) :
    tsupport (multiStepKernel α) ⊆ closedBall (0 : Euclid2) (1 / 2) :=
  tsupport_iterStepKernel_subset 0 _ _
    (tsupport_iterStepKernel_subset 1 _ _
      (tsupport_iterStepKernel_subset 2 _ _ tsupport_mollifier2D_subset))

private theorem hasCompactSupport_multiStepKernel (α : Fin 3 → ℕ) :
    HasCompactSupport (multiStepKernel α) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2))
    ((subset_tsupport _).trans (tsupport_multiStepKernel_subset α))

/-- Smoothness `ContDiffOn ℝ ∞ (steinRegProfile φ) upperHalf3` for continuous `φ`. -/
theorem contDiffOn_steinRegProfile {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : Continuous φ) :
    ContDiffOn ℝ ∞ (steinRegProfile φ) upperHalf3 :=
  (scaleKernelInt_contDiffOn_and_partialDerivReal hφ contDiff_mollifier2D
    tsupport_mollifier2D_subset 2).1

private theorem multiIndexPartialDeriv_steinRegProfile {φ : Euclid2 → ℝ} (hφ : Continuous φ)
    (α : Fin 3 → ℕ) {x : Euclid3} (hx : x ∈ upperHalf3) :
    multiIndexPartialDeriv α (steinRegProfile φ) x =
      scaleKernelInt φ (multiStepKernel α) (2 + multiIndexAbs α) x := by
  rw [multiIndexPartialDeriv_def]
  change (partialDerivReal 0)^[α 0]
      ((partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] (scaleKernelInt φ mollifier2D 2))) x =
    scaleKernelInt φ (multiStepKernel α) (2 + multiIndexAbs α) x
  have h2 := iterate_partialDerivReal_scaleKernelInt 2 (α 2) 2 hφ contDiff_mollifier2D
    tsupport_mollifier2D_subset
  have h1 := iterate_partialDerivReal_scaleKernelInt 1 (α 1) (2 + α 2) hφ
    (contDiff_iterStepKernel 2 (α 2) 2 contDiff_mollifier2D)
    (tsupport_iterStepKernel_subset 2 (α 2) 2 tsupport_mollifier2D_subset)
  have h0 := iterate_partialDerivReal_scaleKernelInt 0 (α 0) (2 + α 2 + α 1) hφ
    (contDiff_iterStepKernel 1 (α 1) (2 + α 2)
      (contDiff_iterStepKernel 2 (α 2) 2 contDiff_mollifier2D))
    (tsupport_iterStepKernel_subset 1 (α 1) (2 + α 2)
      (tsupport_iterStepKernel_subset 2 (α 2) 2 tsupport_mollifier2D_subset))
  have hstep1 : EqOn
      ((partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] (scaleKernelInt φ mollifier2D 2)))
      (scaleKernelInt φ (iterStepKernel 1 (α 1) (2 + α 2)
        (iterStepKernel 2 (α 2) 2 mollifier2D)) (2 + α 2 + α 1)) upperHalf3 := fun y hy ↦
    (iterate_partialDerivReal_eqOn_of_eqOn isOpen_upperHalf3 1 (α 1) h2 hy).trans (h1 hy)
  have hstep0 := (iterate_partialDerivReal_eqOn_of_eqOn isOpen_upperHalf3 0 (α 0) hstep1 hx).trans
    (h0 hx)
  have hsum : 2 + α 2 + α 1 + α 0 = 2 + multiIndexAbs α := by
    rw [multiIndexAbs_apply, Fin.sum_univ_three]; omega
  simpa [multiStepKernel, hsum] using hstep0

private theorem integral_multiStepKernel_eq_zero {α : Fin 3 → ℕ} (hα : 1 ≤ multiIndexAbs α) :
    ∫ z : Euclid2, multiStepKernel α z = 0 := by
  let e2 : Euclid3 := EuclideanSpace.single 2 1
  have he2 : e2 ∈ upperHalf3 := by rw [mem_upperHalf3]; simp [e2]
  have h1 : multiIndexPartialDeriv α (steinRegProfile (fun _ ↦ (1 : ℝ))) e2 = 0 := by
    have heq : EqOn (steinRegProfile (fun _ ↦ (1 : ℝ))) (fun _ ↦ (1 : ℝ)) upperHalf3 :=
      fun y hy ↦ steinRegProfile_const_one hy
    rw [multiIndexPartialDeriv_eqOn_of_eqOn isOpen_upperHalf3 α heq he2,
      multiIndexPartialDeriv_const_eq_zero hα 1 e2]
  have h2 := multiIndexPartialDeriv_steinRegProfile (φ := fun _ ↦ (1 : ℝ)) continuous_const α he2
  rw [h1, scaleKernelInt_eq_z_integral _ _ _ he2] at h2
  have he2val : e2 2 = 1 := by simp [e2]
  simpa [he2val] using h2.symm

/-- Universal constant `C_α = ∫ ‖z‖ · |Ψ_α(z)| dz ≥ 0` bounding `∂^α (steinRegProfile φ)`. -/
def steinRegProfileDerivConst (α : Fin 3 → ℕ) : ℝ :=
  ∫ z : Euclid2, ‖z‖ * |multiStepKernel α z|

/-- Nonnegativity of `steinRegProfileDerivConst α`. -/
theorem steinRegProfileDerivConst_nonneg (α : Fin 3 → ℕ) : 0 ≤ steinRegProfileDerivConst α :=
  integral_nonneg fun z ↦ mul_nonneg (norm_nonneg z) (abs_nonneg _)

/-- Scale-invariant derivative bound `|∂^α Φ(x)| ≤ C_α · M · x₂^(1 - |α|)` for `|α| ≥ 1`. -/
theorem abs_multiIndexPartialDeriv_steinRegProfile_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {α : Fin 3 → ℕ}
    (hα : 1 ≤ multiIndexAbs α) {x : Euclid3} (hx : x ∈ upperHalf3) :
    |multiIndexPartialDeriv α (steinRegProfile φ) x| ≤
      steinRegProfileDerivConst α * M * (x 2) ^ (1 - (multiIndexAbs α : ℤ)) := by
  have hφc := continuous_of_lipschitz_profile hM hφ
  have hxpos : 0 < x 2 := hx
  rw [multiIndexPartialDeriv_steinRegProfile hφc α hx, scaleKernelInt_eq_z_integral _ _ _ hxpos]
  have hcs := hasCompactSupport_multiStepKernel α
  have hcont1 : Continuous
      (fun z : Euclid2 ↦ φ (tangentialCoord x - x 2 • z) * multiStepKernel α z) :=
    (hφc.comp (by fun_prop)).mul (contDiff_multiStepKernel α).continuous
  have hint1 : Integrable (fun z : Euclid2 ↦
      φ (tangentialCoord x - x 2 • z) * multiStepKernel α z) :=
    hcont1.integrable_of_hasCompactSupport hcs.mul_left
  have hint2 : Integrable (fun z : Euclid2 ↦ φ (tangentialCoord x) * multiStepKernel α z) :=
    ((contDiff_multiStepKernel α).continuous.integrable_of_hasCompactSupport hcs).const_mul _
  have hsub : (∫ z : Euclid2, φ (tangentialCoord x - x 2 • z) * multiStepKernel α z) =
      ∫ z : Euclid2, (φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)) *
        multiStepKernel α z := by
    have hz : ∫ z : Euclid2, φ (tangentialCoord x) * multiStepKernel α z = 0 := by
      rw [integral_const_mul, integral_multiStepKernel_eq_zero hα, mul_zero]
    rw [← sub_zero (∫ z, _), ← hz, ← integral_sub hint1 hint2]
    congr 1; ext z; ring
  have hint_sub : Integrable
      (fun z : Euclid2 ↦ (φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)) *
        multiStepKernel α z) :=
    (hint1.sub hint2).congr (by filter_upwards with z; simp only [Pi.sub_apply]; ring)
  rw [hsub, abs_mul, abs_of_pos (zpow_pos hxpos _)]
  have hint_rhs : Integrable (fun z : Euclid2 ↦ ‖z‖ * |multiStepKernel α z|) :=
    (continuous_norm.mul
      (contDiff_multiStepKernel α).continuous.abs).integrable_of_hasCompactSupport
      hcs.abs.mul_left
  have habs_le :
      |∫ z : Euclid2, (φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)) *
          multiStepKernel α z| ≤
        M * x 2 * steinRegProfileDerivConst α := by
    calc |∫ z : Euclid2, (φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)) *
            multiStepKernel α z|
        ≤ ∫ z : Euclid2, |(φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)) *
            multiStepKernel α z| := abs_integral_le_integral_abs
      _ ≤ ∫ z : Euclid2, (M * x 2) * (‖z‖ * |multiStepKernel α z|) := by
          refine integral_mono hint_sub.abs (hint_rhs.const_mul _) fun z ↦ ?_
          rw [abs_mul]
          have hlip := hφ (tangentialCoord x - x 2 • z) (tangentialCoord x)
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hxpos.le] at hlip
          calc |φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)| * |multiStepKernel α z|
              ≤ (M * (x 2 * ‖z‖)) * |multiStepKernel α z| :=
                mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
            _ = (M * x 2) * (‖z‖ * |multiStepKernel α z|) := by ring
      _ = M * x 2 * steinRegProfileDerivConst α := by
          rw [integral_const_mul, steinRegProfileDerivConst]
  have hexp : (x 2) ^ (2 - ((2 + multiIndexAbs α : ℕ) : ℤ)) * x 2 =
      (x 2) ^ (1 - (multiIndexAbs α : ℤ)) := by
    rw [show (1 - (multiIndexAbs α : ℤ)) =
      (2 - ((2 + multiIndexAbs α : ℕ) : ℤ)) + 1 by push_cast; ring,
      zpow_add_one₀ hxpos.ne']
  calc (x 2) ^ (2 - ((2 + multiIndexAbs α : ℕ) : ℤ)) *
          |∫ z : Euclid2, (φ (tangentialCoord x - x 2 • z) - φ (tangentialCoord x)) *
            multiStepKernel α z|
      ≤ (x 2) ^ (2 - ((2 + multiIndexAbs α : ℕ) : ℤ)) *
          (M * x 2 * steinRegProfileDerivConst α) :=
        mul_le_mul_of_nonneg_left habs_le (zpow_nonneg hxpos.le _)
    _ = steinRegProfileDerivConst α * M *
          ((x 2) ^ (2 - ((2 + multiIndexAbs α : ℕ) : ℤ)) * x 2) := by ring
    _ = steinRegProfileDerivConst α * M * (x 2) ^ (1 - (multiIndexAbs α : ℤ)) := by rw [hexp]

end RegularizedProfile

/-! ### Compactly supported moment-vanishing kernel `steinMomentKernel` -/

section MomentKernel

private def bump1D : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def gramMap (N : ℕ) : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun c j := ∫ t : ℝ, bump1D t * (∑ i : Fin (N + 1), c i * t ^ i.1) * t ^ j.1
  map_add' c₁ c₂ := by
    ext j
    have hint : ∀ c : Fin (N + 1) → ℝ,
        Integrable (fun t : ℝ ↦ bump1D t * (∑ i : Fin (N + 1), c i * t ^ i.1) * t ^ j.1)
          volume := by
      intro c
      have hcont : Continuous
          (fun t : ℝ ↦ bump1D t * (∑ i : Fin (N + 1), c i * t ^ i.1) * t ^ j.1) :=
        (bump1D.continuous.mul
          (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_pow i.1))).mul
          (continuous_pow j.1)
      exact hcont.integrable_of_hasCompactSupport bump1D.hasCompactSupport.mul_right.mul_right
    have heq :
        (fun t : ℝ ↦ bump1D t * (∑ i : Fin (N + 1), (c₁ + c₂) i * t ^ i.1) * t ^ j.1) =
        fun t ↦ bump1D t * (∑ i : Fin (N + 1), c₁ i * t ^ i.1) * t ^ j.1 +
          bump1D t * (∑ i : Fin (N + 1), c₂ i * t ^ i.1) * t ^ j.1 := by
      ext t
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    rw [heq, integral_add (hint c₁) (hint c₂)]
    rfl
  map_smul' a c := by
    ext j
    have heq :
        (fun t : ℝ ↦ bump1D t * (∑ i : Fin (N + 1), (a • c) i * t ^ i.1) * t ^ j.1) =
        fun t ↦ a * (bump1D t * (∑ i : Fin (N + 1), c i * t ^ i.1) * t ^ j.1) := by
      ext t
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring
    rw [heq, integral_const_mul]
    rfl

private theorem gramMap_injective (N : ℕ) : Function.Injective (gramMap N) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  let P : ℝ → ℝ := fun t ↦ ∑ i : Fin (N + 1), c i * t ^ i.1
  have hPcont : Continuous P :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_pow i.1)
  have hint_term : ∀ j : Fin (N + 1),
      Integrable (fun t : ℝ ↦ c j * (bump1D t * P t * t ^ j.1)) volume := fun j ↦
    (continuous_const.mul ((bump1D.continuous.mul hPcont).mul (continuous_pow j.1))
      ).integrable_of_hasCompactSupport bump1D.hasCompactSupport.mul_right.mul_right.mul_left
  have hint_sq : ∫ t : ℝ, bump1D t * (P t) ^ 2 = 0 := by
    have hsum_eq : (fun t : ℝ ↦ bump1D t * (P t) ^ 2) =
        fun t ↦ ∑ j : Fin (N + 1), c j * (bump1D t * P t * t ^ j.1) := by
      ext t
      calc bump1D t * (P t) ^ 2 = bump1D t * P t * ∑ j : Fin (N + 1), c j * t ^ j.1 := by
            dsimp [P]; ring
        _ = ∑ j : Fin (N + 1), c j * (bump1D t * P t * t ^ j.1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq, integral_finsetSum _ fun j _ ↦ hint_term j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul]
    have hcj : gramMap N c j = 0 := congrFun hc j
    simp only [gramMap, LinearMap.coe_mk, AddHom.coe_mk] at hcj
    change c j * (∫ t : ℝ, bump1D t * (∑ i : Fin (N + 1), c i * t ^ i.1) * t ^ j.1) = 0
    rw [hcj, mul_zero]
  have hnonneg : (0 : ℝ → ℝ) ≤ fun t ↦ bump1D t * (P t) ^ 2 := fun t ↦
    mul_nonneg bump1D.nonneg (sq_nonneg _)
  have hint_bP2 : Integrable (fun t : ℝ ↦ bump1D t * (P t) ^ 2) volume :=
    (bump1D.continuous.mul (hPcont.pow 2)).integrable_of_hasCompactSupport
      bump1D.hasCompactSupport.mul_right
  have hae : (fun t : ℝ ↦ bump1D t * (P t) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint_bP2).mp hint_sq
  have hzero_all : (fun t : ℝ ↦ bump1D t * (P t) ^ 2) = 0 :=
    Measure.eq_of_ae_eq hae (bump1D.continuous.mul (hPcont.pow 2)) continuous_const
  let poly : ℝ[X] := ∑ i : Fin (N + 1), Polynomial.C (c i) * Polynomial.X ^ i.1
  have hpoly_eval : ∀ t : ℝ, poly.eval t = P t := fun t ↦ by
    change Polynomial.evalRingHom t poly = P t
    simp [poly, P, map_sum]
  have hroots : Set.Ioo (5 / 4 : ℝ) (7 / 4) ⊆ {t : ℝ | poly.IsRoot t} := by
    intro t ht
    have hball : t ∈ ball (3 / 2 : ℝ) (1 / 4) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have hbne : bump1D t ≠ 0 := by
      have : t ∈ Function.support bump1D := by rw [bump1D.support_eq]; exact hball
      exact this
    have h0 := congrFun hzero_all t
    simp only [Pi.zero_apply, mul_eq_zero, sq_eq_zero_iff] at h0
    rw [mem_ofPred_eq, Polynomial.IsRoot, hpoly_eval]
    exact h0.resolve_left hbne
  have hinf : Set.Infinite {t : ℝ | poly.IsRoot t} :=
    (Set.Ioo_infinite (by norm_num : (5 / 4 : ℝ) < 7 / 4)).mono hroots
  have hpoly0 : poly = 0 := Polynomial.eq_zero_of_infinite_isRoot poly hinf
  ext i
  have hcoeff : (Polynomial.lcoeff ℝ i.1) poly = 0 := by rw [hpoly0, map_zero]
  rw [map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro j _ hji
    have : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
    simp [this]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem gramMap_surjective (N : ℕ) : Function.Surjective (gramMap N) :=
  LinearMap.injective_iff_surjective.mp (gramMap_injective N)

private def momentCoeffs (N : ℕ) : Fin (N + 1) → ℝ :=
  Classical.choose (gramMap_surjective N (Pi.single 0 1))

private theorem gramMap_momentCoeffs (N : ℕ) :
    gramMap N (momentCoeffs N) = Pi.single 0 1 :=
  Classical.choose_spec (gramMap_surjective N (Pi.single 0 1))

/-- Compactly supported smooth kernel `ψ_N ∈ C_c^∞(1, 2)` satisfying `∫ ψ_N = 1` and
`∫ t^k ψ_N(t) dt = 0` for `1 ≤ k ≤ N`. -/
def steinMomentKernel (N : ℕ) (t : ℝ) : ℝ :=
  bump1D t * ∑ i : Fin (N + 1), momentCoeffs N i * t ^ i.1

/-- Smoothness `ContDiff ℝ ∞ (steinMomentKernel N)`. -/
theorem contDiff_steinMomentKernel (N : ℕ) : ContDiff ℝ ∞ (steinMomentKernel N) :=
  bump1D.contDiff.mul
    (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i.1))

/-- Compact support of `steinMomentKernel N`. -/
theorem hasCompactSupport_steinMomentKernel (N : ℕ) :
    HasCompactSupport (steinMomentKernel N) :=
  bump1D.hasCompactSupport.mul_right

/-- Support localization `tsupport (steinMomentKernel N) ⊆ (1, 2)`. -/
theorem tsupport_steinMomentKernel_subset (N : ℕ) :
    tsupport (steinMomentKernel N) ⊆ Ioo 1 2 := by
  refine (tsupport_mul_subset_left (f := (bump1D : ℝ → ℝ))).trans ?_
  rw [bump1D.tsupport_eq]
  intro t ht
  rw [Metric.mem_closedBall, Real.dist_eq] at ht
  change |t - 3 / 2| ≤ 1 / 4 at ht
  rw [abs_le] at ht
  exact ⟨by linarith, by linarith⟩

/-- Unit integral `∫ t, steinMomentKernel N t = 1`. -/
theorem integral_steinMomentKernel (N : ℕ) : ∫ t : ℝ, steinMomentKernel N t = 1 := by
  have h := congrFun (gramMap_momentCoeffs N) 0
  simpa [gramMap, steinMomentKernel] using h

/-- Vanishing moments `∫ t, t ^ k * steinMomentKernel N t = 0` for `1 ≤ k ≤ N`. -/
theorem integral_pow_mul_steinMomentKernel (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∫ t : ℝ, t ^ k * steinMomentKernel N t = 0 := by
  let idx : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hkN⟩
  have hne : idx ≠ 0 := by
    intro heq; have hval : k = 0 := by simpa [idx] using congrArg Fin.val heq
    omega
  have h := congrFun (gramMap_momentCoeffs N) idx
  rw [Pi.single_eq_of_ne hne] at h
  have heq : (fun t : ℝ ↦ t ^ k * steinMomentKernel N t) =
      fun t ↦ bump1D t * (∑ i : Fin (N + 1), momentCoeffs N i * t ^ i.1) * t ^ idx.1 := by
    ext t; simp [steinMomentKernel, idx]; ring
  rw [heq]
  exact h

/-- Shifted vanishing moments `∫ t, t ^ r * (t - 1) ^ j * steinMomentKernel N t = 0` whenever
`1 ≤ r` and `r + j ≤ N`. -/
theorem integral_pow_mul_sub_one_pow_mul_steinMomentKernel (N r j : ℕ) (hr : 1 ≤ r)
    (hrj : r + j ≤ N) :
    ∫ t : ℝ, t ^ r * (t - 1) ^ j * steinMomentKernel N t = 0 := by
  have hexpand : ∀ t : ℝ, t ^ r * (t - 1) ^ j * steinMomentKernel N t =
      ∑ l ∈ Finset.range (j + 1),
        ((-1 : ℝ) ^ (j - l) * (Nat.choose j l : ℝ)) * (t ^ (r + l) * steinMomentKernel N t) := by
    intro t
    have hb := add_pow t (-1 : ℝ) j
    rw [show t + (-1 : ℝ) = t - 1 by ring] at hb
    rw [hb, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pow_add]; ring
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    rw [integral_const_mul, integral_pow_mul_steinMomentKernel N (r + l) (by omega) (by omega),
      mul_zero]
  · intro l _
    exact (continuous_const.mul ((continuous_pow (r + l)).mul
      (contDiff_steinMomentKernel N).continuous)).integrable_of_hasCompactSupport
      (hasCompactSupport_steinMomentKernel N).mul_left.mul_left

end MomentKernel

end MeasureTheory
