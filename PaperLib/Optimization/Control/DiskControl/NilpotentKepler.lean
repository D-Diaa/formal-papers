/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.DiskControlStratification

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Nilpotent Planar Minimum-Time Kepler Benchmark

This module specializes the disk-control singularity and switching-stratification framework of
`PaperLib.Optimization.Control.DiskControlSingularity` and
`PaperLib.Optimization.Control.DiskControlStratification` to the 4-dimensional nilpotent planar
minimum-time Kepler system

`ẋ₀ = 1 + x₂,  ẋ₁ = x₃,  ẋ₂ = u₁,  ẋ₃ = u₂,   u₁² + u₂² ≤ 1`

on `EuclideanSpace ℝ (Fin 4)`:

- `PaperLib.Optimization.Control.nilpotentKeplerF₀`,
  `PaperLib.Optimization.Control.nilpotentKeplerF₁`,
  `PaperLib.Optimization.Control.nilpotentKeplerF₂`: drift and control vector fields and their
  coordinate/smoothness/Lie-bracket identities;
- `PaperLib.Optimization.Control.diskControlNondeg_nilpotentKepler`: global four-dimensional
  Lie-bracket nondegeneracy on `EuclideanSpace ℝ (Fin 4)`;
- `PaperLib.Optimization.Control.mem_diskHyperbolicLocus_nilpotentKepler_iff`: exact
  characterization of the hyperbolic singular stratum `Σ₋`;
- `PaperLib.Optimization.Control.nilpotentKeplerSwitchFlow`,
  `PaperLib.Optimization.Control.nilpotentKeplerSwitchFlow_spec`: explicit closed-form switching
  extremal solving the maximized Hamiltonian ODE away from `t = tBar`;
- `PaperLib.Optimization.Control.exists_nilpotentKepler_hyperbolic_stratification`: concrete
  non-vacuity instantiation of `PaperLib.Optimization.Control.exists_diskSwitchingStratification` at
  the origin with covector `e₀*`.

## References

- G. Stefani, U. Boscain, J.-P. Gauthier, A. Sarychev, and M. Sigalotti (eds.),
  *Geometric Control Theory and Sub-Riemannian Geometry*, Springer INdAM Series **5** (2014).
- J.-B. Caillau and B. Bonnard, *Riemannian metric of the averaged energy minimization problem in
  orbital transfer with low thrust*, Ann. Inst. H. Poincaré C Anal. Non Linéaire (2006).
- A. A. Agrachev, *Feedback-Invariant Optimal Control Theory and Differential Geometry, II.
  Jacobi Curves for Singular Extremals*, J. Dynamical and Control Systems (1998).
-/

public section

open Filter Set TauCeti Dynamics
open scoped ContDiff Topology

noncomputable section

namespace PaperLib.Optimization.Control

section NilpotentKepler

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev Z4 := E4 × StrongDual ℝ E4

/-- Drift vector field of the nilpotent planar minimum-time Kepler system:
`F₀(x) = (1 + x₂, x₃, 0, 0)`. -/
@[expose] def nilpotentKeplerF₀ (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1 + x 2, x 3, 0, 0]

/-- First control vector field of the nilpotent planar Kepler system:
`F₁(x) = (0, 0, 1, 0)`. -/
@[expose] def nilpotentKeplerF₁ (_ : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, 0, 1, 0]

/-- Second control vector field of the nilpotent planar Kepler system:
`F₂(x) = (0, 0, 0, 1)`. -/
@[expose] def nilpotentKeplerF₂ (_ : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, 0, 0, 1]

@[simp]
theorem nilpotentKeplerF₀_apply (x : EuclideanSpace ℝ (Fin 4)) :
    nilpotentKeplerF₀ x 0 = 1 + x 2 ∧ nilpotentKeplerF₀ x 1 = x 3 ∧
      nilpotentKeplerF₀ x 2 = 0 ∧ nilpotentKeplerF₀ x 3 = 0 := by
  simp [nilpotentKeplerF₀]

@[simp]
theorem nilpotentKeplerF₁_apply (x : EuclideanSpace ℝ (Fin 4)) :
    nilpotentKeplerF₁ x 0 = 0 ∧ nilpotentKeplerF₁ x 1 = 0 ∧
      nilpotentKeplerF₁ x 2 = 1 ∧ nilpotentKeplerF₁ x 3 = 0 := by
  simp [nilpotentKeplerF₁]

@[simp]
theorem nilpotentKeplerF₂_apply (x : EuclideanSpace ℝ (Fin 4)) :
    nilpotentKeplerF₂ x 0 = 0 ∧ nilpotentKeplerF₂ x 1 = 0 ∧
      nilpotentKeplerF₂ x 2 = 0 ∧ nilpotentKeplerF₂ x 3 = 1 := by
  simp [nilpotentKeplerF₂]

/-- Linear part of `nilpotentKeplerF₀`: `L₀(v) = (v₂, v₃, 0, 0)`. -/
private def nilpotentKeplerF₀Lin : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 2, v 3, 0, 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private lemma hasFDerivAt_nilpotentKeplerF₀ (x : E4) :
    HasFDerivAt nilpotentKeplerF₀ nilpotentKeplerF₀Lin x := by
  rw [show nilpotentKeplerF₀ = fun v ↦ nilpotentKeplerF₀Lin v + WithLp.toLp 2 ![1, 0, 0, 0] by
    ext v i; fin_cases i <;> simp [nilpotentKeplerF₀, nilpotentKeplerF₀Lin, add_comm]]
  exact (nilpotentKeplerF₀Lin.hasFDerivAt.add
    (hasFDerivAt_const (WithLp.toLp 2 ![1, 0, 0, 0] : E4) x)).congr_fderiv (by simp)

private lemma hasFDerivAt_nilpotentKeplerF₁ (x : E4) :
    HasFDerivAt nilpotentKeplerF₁ (0 : E4 →L[ℝ] E4) x :=
  hasFDerivAt_const (WithLp.toLp 2 ![0, 0, 1, 0] : E4) x

private lemma hasFDerivAt_nilpotentKeplerF₂ (x : E4) :
    HasFDerivAt nilpotentKeplerF₂ (0 : E4 →L[ℝ] E4) x :=
  hasFDerivAt_const (WithLp.toLp 2 ![0, 0, 0, 1] : E4) x

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`) of the nilpotent Kepler drift
`nilpotentKeplerF₀`. -/
theorem contDiff_nilpotentKeplerF₀ {n : WithTop ℕ∞} : ContDiff ℝ n nilpotentKeplerF₀ := by
  rw [show nilpotentKeplerF₀ = fun v ↦ nilpotentKeplerF₀Lin v + WithLp.toLp 2 ![1, 0, 0, 0] by
    ext v i; fin_cases i <;> simp [nilpotentKeplerF₀, nilpotentKeplerF₀Lin, add_comm]]
  exact nilpotentKeplerF₀Lin.contDiff.add contDiff_const

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`) of `nilpotentKeplerF₁`. -/
theorem contDiff_nilpotentKeplerF₁ {n : WithTop ℕ∞} : ContDiff ℝ n nilpotentKeplerF₁ :=
  contDiff_const

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`) of `nilpotentKeplerF₂`. -/
theorem contDiff_nilpotentKeplerF₂ {n : WithTop ℕ∞} : ContDiff ℝ n nilpotentKeplerF₂ :=
  contDiff_const

/-- Lie bracket `[F₀, F₁](x) = (-1, 0, 0, 0)` for the nilpotent planar Kepler system. -/
theorem lieBracket_nilpotentKeplerF₀_F₁ (x : EuclideanSpace ℝ (Fin 4)) :
    VectorField.lieBracket ℝ nilpotentKeplerF₀ nilpotentKeplerF₁ x =
      WithLp.toLp 2 ![-1, 0, 0, 0] := by
  rw [VectorField.lieBracket_eq]; dsimp only
  rw [(hasFDerivAt_nilpotentKeplerF₁ x).fderiv, (hasFDerivAt_nilpotentKeplerF₀ x).fderiv]
  ext i; fin_cases i <;> simp [nilpotentKeplerF₀Lin, nilpotentKeplerF₁]

/-- Lie bracket `[F₀, F₂](x) = (0, -1, 0, 0)` for the nilpotent planar Kepler system. -/
theorem lieBracket_nilpotentKeplerF₀_F₂ (x : EuclideanSpace ℝ (Fin 4)) :
    VectorField.lieBracket ℝ nilpotentKeplerF₀ nilpotentKeplerF₂ x =
      WithLp.toLp 2 ![0, -1, 0, 0] := by
  rw [VectorField.lieBracket_eq]; dsimp only
  rw [(hasFDerivAt_nilpotentKeplerF₂ x).fderiv, (hasFDerivAt_nilpotentKeplerF₀ x).fderiv]
  ext i; fin_cases i <;> simp [nilpotentKeplerF₀Lin, nilpotentKeplerF₂]

/-- Commutativity `[F₁, F₂](x) = 0` of the two control fields in the nilpotent planar Kepler
system. -/
theorem lieBracket_nilpotentKeplerF₁_F₂ (x : EuclideanSpace ℝ (Fin 4)) :
    VectorField.lieBracket ℝ nilpotentKeplerF₁ nilpotentKeplerF₂ x = 0 := by
  rw [VectorField.lieBracket_eq]; dsimp only
  rw [(hasFDerivAt_nilpotentKeplerF₂ x).fderiv, (hasFDerivAt_nilpotentKeplerF₁ x).fderiv]; simp

/-- The nilpotent planar Kepler system satisfies `DiskControlNondeg` globally on `ℝ⁴`. -/
theorem diskControlNondeg_nilpotentKepler (x : EuclideanSpace ℝ (Fin 4)) :
    DiskControlNondeg nilpotentKeplerF₀ nilpotentKeplerF₁ nilpotentKeplerF₂ x := by
  rw [diskControlNondeg_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro c hc i
  have hcoord (j : Fin 4) := congrArg (fun v : E4 ↦ v j) hc
  simp only [Fin.sum_univ_four, lieBracket_nilpotentKeplerF₀_F₁, lieBracket_nilpotentKeplerF₀_F₂,
    nilpotentKeplerF₁, nilpotentKeplerF₂, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul] at hcoord
  fin_cases i
  · simpa using hcoord 2
  · simpa using hcoord 3
  · simpa using hcoord 0
  · simpa using hcoord 1

/-- Exact characterization of the hyperbolic singular stratum `Σ₋` for the nilpotent planar Kepler
system: `z = (x, p) ∈ Σ₋` if and only if `p(e₂) = 0`, `p(e₃) = 0`, and `(p(e₀), p(e₁)) ≠ (0, 0)`. -/
theorem mem_diskHyperbolicLocus_nilpotentKepler_iff
    (z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) :
    z ∈ diskHyperbolicLocus nilpotentKeplerF₀ nilpotentKeplerF₁ nilpotentKeplerF₂ ↔
      z.2 (WithLp.toLp 2 ![0, 0, 1, 0]) = 0 ∧ z.2 (WithLp.toLp 2 ![0, 0, 0, 1]) = 0 ∧
        (z.2 (WithLp.toLp 2 ![1, 0, 0, 0]) ≠ 0 ∨ z.2 (WithLp.toLp 2 ![0, 1, 0, 0]) ≠ 0) := by
  have hp01 : strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian nilpotentKeplerF₀) (linearHamiltonian nilpotentKeplerF₁) z =
      z.2 (WithLp.toLp 2 ![1, 0, 0, 0]) := by
    rw [poissonBracket_linearHamiltonian (hasFDerivAt_nilpotentKeplerF₀ z.1).differentiableAt
      (hasFDerivAt_nilpotentKeplerF₁ z.1).differentiableAt, linearHamiltonian_def,
      lieBracket_nilpotentKeplerF₀_F₁,
      show WithLp.toLp 2 ![-1, 0, 0, 0] = -(WithLp.toLp 2 ![1, 0, 0, 0] : E4) by
        ext i; fin_cases i <;> simp, map_neg, neg_neg]
  have hp02 : strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian nilpotentKeplerF₀) (linearHamiltonian nilpotentKeplerF₂) z =
      z.2 (WithLp.toLp 2 ![0, 1, 0, 0]) := by
    rw [poissonBracket_linearHamiltonian (hasFDerivAt_nilpotentKeplerF₀ z.1).differentiableAt
      (hasFDerivAt_nilpotentKeplerF₂ z.1).differentiableAt, linearHamiltonian_def,
      lieBracket_nilpotentKeplerF₀_F₂,
      show WithLp.toLp 2 ![0, -1, 0, 0] = -(WithLp.toLp 2 ![0, 1, 0, 0] : E4) by
        ext i; fin_cases i <;> simp, map_neg, neg_neg]
  have hp12 : strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian nilpotentKeplerF₁) (linearHamiltonian nilpotentKeplerF₂) z = 0 := by
    rw [poissonBracket_linearHamiltonian (hasFDerivAt_nilpotentKeplerF₁ z.1).differentiableAt
      (hasFDerivAt_nilpotentKeplerF₂ z.1).differentiableAt,
      linearHamiltonian_def, lieBracket_nilpotentKeplerF₁_F₂, map_zero, neg_zero]
  rw [mem_diskHyperbolicLocus_iff, mem_diskSingularLocus_iff, linearHamiltonian_def,
    linearHamiltonian_def, nilpotentKeplerF₁, nilpotentKeplerF₂, hp01, hp02, hp12,
    zero_pow two_ne_zero]
  constructor
  · rintro ⟨⟨h2, h3⟩, hpos⟩
    refine ⟨h2, h3, ?_⟩
    by_contra h; push Not at h; rw [h.1, h.2] at hpos; norm_num at hpos
  · rintro ⟨h2, h3, hne⟩; refine ⟨⟨h2, h3⟩, ?_⟩; rcases hne with h0 | h1 <;> positivity

/-- Explicit closed-form extremal flow of the nilpotent planar Kepler system initialized at any
point `z₀ = (x₀, p₀)` with `(p₀(e₀), p₀(e₁)) ≠ (0, 0)` and collinear switching vector
`p₀(e₂) = c · p₀(e₀)`, `p₀(e₃) = c · p₀(e₁)` (the exact stable/unstable switching manifold
`S^s ∪ S^u ∪ Σ₋`), switching at `t̄ = c` from `u_- = (p₀(e₀), p₀(e₁)) / r` to `u_+ = -u_-`. -/
@[expose] def nilpotentKeplerSwitchFlow
    (z₀ : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)))
    (tBar : ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) :=
  let a := z₀.2 (WithLp.toLp 2 ![1, 0, 0, 0])
  let b := z₀.2 (WithLp.toLp 2 ![0, 1, 0, 0])
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  let u₁ := a / r
  let u₂ := b / r
  let x := z₀.1
  let s1 := if t ≤ tBar then t else 2 * tBar - t
  let s2 := if t ≤ tBar then t ^ 2 / 2 else tBar ^ 2 / 2 - (t - tBar) ^ 2 / 2 + tBar * (t - tBar)
  let xt : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![x 0 + t * (1 + x 2) + s2 * u₁, x 1 + t * x 3 + s2 * u₂,
      x 2 + s1 * u₁, x 3 + s1 * u₂]
  let pt : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ z₀.2 v - t * (a * v 2 + b * v 3)
        map_add' := fun v w ↦ by simp only [map_add, PiLp.add_apply]; ring
        map_smul' := fun c v ↦ by
          simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  (xt, pt)

/-- **Closed-form verification on the nilpotent planar Kepler switching manifold:**
along every switching extremal `t ↦ nilpotentKeplerSwitchFlow z₀ tBar t` initialized on the
codimension-1 switching cone `p₀(e₂) = tBar · p₀(e₀)`, `p₀(e₃) = tBar · p₀(e₁)` with
`(p₀(e₀), p₀(e₁)) ≠ (0, 0)`:
1. at `t = 0` it starts at `z₀` (when `0 ≤ tBar`);
2. at `t = tBar` it hits `Σ₋`;
3. for every `t ≠ tBar`, it lies outside `Σ` and solves the maximized Hamiltonian ODE
   `d/dt z(t) = X_{H^{max}}(z(t))`, with piecewise-constant opposite unit controls `u_- = (a, b)/r`
   for `t < tBar` and `u_+ = -u_-` for `t > tBar`. -/
theorem nilpotentKeplerSwitchFlow_spec
    {z₀ : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    {tBar p0 : ℝ} (htBar : 0 ≤ tBar)
    (hne : z₀.2 (WithLp.toLp 2 ![1, 0, 0, 0]) ≠ 0 ∨ z₀.2 (WithLp.toLp 2 ![0, 1, 0, 0]) ≠ 0)
    (hcone2 : z₀.2 (WithLp.toLp 2 ![0, 0, 1, 0]) = tBar * z₀.2 (WithLp.toLp 2 ![1, 0, 0, 0]))
    (hcone3 : z₀.2 (WithLp.toLp 2 ![0, 0, 0, 1]) = tBar * z₀.2 (WithLp.toLp 2 ![0, 1, 0, 0])) :
    nilpotentKeplerSwitchFlow z₀ tBar 0 = z₀ ∧
    nilpotentKeplerSwitchFlow z₀ tBar tBar ∈
      diskHyperbolicLocus nilpotentKeplerF₀ nilpotentKeplerF₁ nilpotentKeplerF₂ ∧
    (∀ t ≠ tBar,
      nilpotentKeplerSwitchFlow z₀ tBar t ∉
        diskSingularLocus nilpotentKeplerF₁ nilpotentKeplerF₂ ∧
      HasDerivAt (nilpotentKeplerSwitchFlow z₀ tBar)
        (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian nilpotentKeplerF₀ nilpotentKeplerF₁ nilpotentKeplerF₂ p0)
          (nilpotentKeplerSwitchFlow z₀ tBar t)) t) := by
  set a := z₀.2 (WithLp.toLp 2 ![1, 0, 0, 0]); set b := z₀.2 (WithLp.toLp 2 ![0, 1, 0, 0])
  have hr2 : 0 < a ^ 2 + b ^ 2 := by rcases hne with ha | hb <;> positivity
  set r := Real.sqrt (a ^ 2 + b ^ 2); have hrpos : 0 < r := Real.sqrt_pos.mpr hr2
  have hpt_eval (t : ℝ) (v : E4) :
      (nilpotentKeplerSwitchFlow z₀ tBar t).2 v = z₀.2 v - t * (a * v 2 + b * v 3) := rfl
  have hH1 (t : ℝ) :
      linearHamiltonian nilpotentKeplerF₁ (nilpotentKeplerSwitchFlow z₀ tBar t) =
        (tBar - t) * a := by
    rw [linearHamiltonian_def]
    change z₀.2 (WithLp.toLp 2 ![0, 0, 1, 0]) - t * (a * 1 + b * 0) = (tBar - t) * a
    rw [hcone2]; ring
  have hH2 (t : ℝ) :
      linearHamiltonian nilpotentKeplerF₂ (nilpotentKeplerSwitchFlow z₀ tBar t) =
        (tBar - t) * b := by
    rw [linearHamiltonian_def]
    change z₀.2 (WithLp.toLp 2 ![0, 0, 0, 1]) - t * (a * 0 + b * 1) = (tBar - t) * b
    rw [hcone3]; ring
  refine ⟨?_, ?_, ?_⟩
  · ext i
    · fin_cases i <;> simp [nilpotentKeplerSwitchFlow, ite_eq_left htBar]
    · simp [nilpotentKeplerSwitchFlow]
  · rw [mem_diskHyperbolicLocus_nilpotentKepler_iff]
    exact ⟨by simpa [linearHamiltonian_def, nilpotentKeplerF₁] using hH1 tBar,
      by simpa [linearHamiltonian_def, nilpotentKeplerF₂] using hH2 tBar,
      by simpa [hpt_eval] using hne⟩
  · intro t hne_t
    have hnotSig : nilpotentKeplerSwitchFlow z₀ tBar t ∉
        diskSingularLocus nilpotentKeplerF₁ nilpotentKeplerF₂ := by
      intro hSig; have h1 := hSig.1; rw [hH1] at h1; have h2 := hSig.2; rw [hH2] at h2
      have hdt : tBar - t ≠ 0 := sub_ne_zero.mpr hne_t.symm
      rcases hne with ha | hb
      · exact ha ((mul_eq_zero.mp h1).resolve_left hdt)
      · exact hb ((mul_eq_zero.mp h2).resolve_left hdt)
    refine ⟨hnotSig, ?_⟩
    rw [hamiltonianVectorField_diskMaxHamiltonian_of_notMem hnotSig
      (hasFDerivAt_nilpotentKeplerF₀ _).differentiableAt
      (hasFDerivAt_nilpotentKeplerF₁ _).differentiableAt
      (hasFDerivAt_nilpotentKeplerF₂ _).differentiableAt]
    let L : StrongDual ℝ E4 := LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ a * v 2 + b * v 3
        map_add' := fun v w ↦ by simp only [PiLp.add_apply]; ring
        map_smul' := fun c v ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hdp_neg : (nilpotentKeplerSwitchFlow z₀ tBar t).2.comp nilpotentKeplerF₀Lin = L := by
      ext v
      have hvec : nilpotentKeplerF₀Lin v =
          v 2 • WithLp.toLp 2 ![1, 0, 0, 0] + v 3 • WithLp.toLp 2 ![0, 1, 0, 0] := by
        ext i; fin_cases i <;> simp [nilpotentKeplerF₀Lin]
      change (nilpotentKeplerSwitchFlow z₀ tBar t).2 (nilpotentKeplerF₀Lin v) = a * v 2 + b * v 3
      rw [hvec, map_add, map_smul, map_smul, hpt_eval, hpt_eval]; simp [a, b]; ring
    have hfield (u : ℝ × ℝ) :
        diskExtremalField nilpotentKeplerF₀ nilpotentKeplerF₁ nilpotentKeplerF₂
          (nilpotentKeplerSwitchFlow z₀ tBar t) u =
        (WithLp.toLp 2 ![1 + (nilpotentKeplerSwitchFlow z₀ tBar t).1 2,
            (nilpotentKeplerSwitchFlow z₀ tBar t).1 3, u.1, u.2], -L) := by
      rw [diskExtremalField_def,
        hamiltonianVectorField_linearHamiltonian (hasFDerivAt_nilpotentKeplerF₀ _).differentiableAt,
        hamiltonianVectorField_linearHamiltonian (hasFDerivAt_nilpotentKeplerF₁ _).differentiableAt,
        hamiltonianVectorField_linearHamiltonian (hasFDerivAt_nilpotentKeplerF₂ _).differentiableAt,
        (hasFDerivAt_nilpotentKeplerF₀ _).fderiv, (hasFDerivAt_nilpotentKeplerF₁ _).fderiv,
        (hasFDerivAt_nilpotentKeplerF₂ _).fderiv]
      ext i
      · fin_cases i <;> simp [nilpotentKeplerF₀, nilpotentKeplerF₁, nilpotentKeplerF₂]
      · simp [hdp_neg]
    have hpt_deriv : HasDerivAt (fun τ ↦ (nilpotentKeplerSwitchFlow z₀ tBar τ).2) (-L) t := by
      rw [show (fun τ ↦ (nilpotentKeplerSwitchFlow z₀ tBar τ).2) = fun τ ↦ z₀.2 - τ • L by
        funext τ; ext v; simp [nilpotentKeplerSwitchFlow, L, a, b]]
      exact (((hasDerivAt_const t z₀.2).sub ((hasDerivAt_id t).smul_const L)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp)
    have hmax_eq (sgn : ℝ) (hsgn : sgn * (tBar - t) = |tBar - t|) (hsgn2 : sgn ^ 2 = 1) :
        diskMaximizer (linearHamiltonian nilpotentKeplerF₁ (nilpotentKeplerSwitchFlow z₀ tBar t))
          (linearHamiltonian nilpotentKeplerF₂ (nilpotentKeplerSwitchFlow z₀ tBar t)) =
        (sgn * (a / r), sgn * (b / r)) := by
      rw [hH1, hH2, diskMaximizer_def]
      have hsr : Real.sqrt (((tBar - t) * a) ^ 2 + ((tBar - t) * b) ^ 2) = |tBar - t| * r := by
        rw [show ((tBar - t) * a) ^ 2 + ((tBar - t) * b) ^ 2 =
            (tBar - t) ^ 2 * (a ^ 2 + b ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      have hdt_abs : 0 < |tBar - t| := abs_pos.mpr (sub_ne_zero.mpr hne_t.symm)
      have hsgn_ne : sgn ≠ 0 := fun h0 ↦ by rw [h0] at hsgn2; norm_num at hsgn2
      rw [hsr, ← hsgn]
      ext <;> (field_simp [hrpos.ne', hdt_abs.ne', hsgn_ne]; rw [hsgn2, mul_one])
    have hcoord_deriv {f : ℝ → E4} {v : E4} (h0 : HasDerivAt (fun τ ↦ f τ 0) (v 0) t)
        (h1 : HasDerivAt (fun τ ↦ f τ 1) (v 1) t) (h2 : HasDerivAt (fun τ ↦ f τ 2) (v 2) t)
        (h3 : HasDerivAt (fun τ ↦ f τ 3) (v 3) t) : HasDerivAt f v t :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption)
    have hprod_deriv {f : ℝ → Z4} {v₁ : E4} {v₂ : StrongDual ℝ E4}
        (h1 : HasDerivAt (fun τ ↦ (f τ).1) v₁ t) (h2 : HasDerivAt (fun τ ↦ (f τ).2) v₂ t) :
        HasDerivAt f (v₁, v₂) t := by
      simpa using (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt
    rcases lt_or_gt_of_ne hne_t with hlt | hgt
    · rw [hmax_eq 1 (by rw [one_mul, abs_of_pos (sub_pos.mpr hlt)]) (by norm_num),
        one_mul, one_mul, hfield]
      have hev : (fun τ ↦ (nilpotentKeplerSwitchFlow z₀ tBar τ).1) =ᶠ[𝓝 t] fun τ ↦
          WithLp.toLp 2 ![z₀.1 0 + τ * (1 + z₀.1 2) + (τ ^ 2 / 2) * (a / r),
            z₀.1 1 + τ * z₀.1 3 + (τ ^ 2 / 2) * (b / r),
            z₀.1 2 + τ * (a / r), z₀.1 3 + τ * (b / r)] :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun τ hτ ↦ by
          simp [nilpotentKeplerSwitchFlow, ite_eq_left hτ.le, a, b, r]
      refine hprod_deriv ((hcoord_deriv ?_ ?_ ?_ ?_).congr_of_eventuallyEq hev) hpt_deriv
      · exact ((((hasDerivAt_const t (z₀.1 0)).add ((hasDerivAt_id t).mul_const (1 + z₀.1 2))).add
          (((hasDerivAt_pow 2 t).div_const 2).mul_const (a / r))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
          (by simp [nilpotentKeplerSwitchFlow, ite_eq_left hlt.le, a, b, r]; ring)
      · exact ((((hasDerivAt_const t (z₀.1 1)).add ((hasDerivAt_id t).mul_const (z₀.1 3))).add
          (((hasDerivAt_pow 2 t).div_const 2).mul_const (b / r))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
          (by simp [nilpotentKeplerSwitchFlow, ite_eq_left hlt.le, a, b, r])
      · exact (((hasDerivAt_const t (z₀.1 2)).add
          ((hasDerivAt_id t).mul_const (a / r))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp)
      · exact (((hasDerivAt_const t (z₀.1 3)).add
          ((hasDerivAt_id t).mul_const (b / r))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp)
    · rw [hmax_eq (-1) (by rw [abs_of_neg (sub_neg.mpr hgt)]; ring) (by norm_num), hfield]
      have hs2_d : HasDerivAt (fun τ ↦ tBar ^ 2 / 2 - (τ - tBar) ^ 2 / 2 + tBar * (τ - tBar))
          (2 * tBar - t) t := by
        have hsub : HasDerivAt (fun τ ↦ τ - tBar) 1 t := (hasDerivAt_id t).sub_const tBar
        exact ((((hasDerivAt_const t (tBar ^ 2 / 2)).sub ((hsub.pow 2).div_const 2)).add
          (hsub.const_mul tBar)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by ring)
      have hev : (fun τ ↦ (nilpotentKeplerSwitchFlow z₀ tBar τ).1) =ᶠ[𝓝 t] fun τ ↦
          WithLp.toLp 2 ![z₀.1 0 + τ * (1 + z₀.1 2) +
              (tBar ^ 2 / 2 - (τ - tBar) ^ 2 / 2 + tBar * (τ - tBar)) * (a / r),
            z₀.1 1 + τ * z₀.1 3 +
              (tBar ^ 2 / 2 - (τ - tBar) ^ 2 / 2 + tBar * (τ - tBar)) * (b / r),
            z₀.1 2 + (2 * tBar - τ) * (a / r), z₀.1 3 + (2 * tBar - τ) * (b / r)] :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun τ hτ ↦ by
          simp [nilpotentKeplerSwitchFlow, ite_eq_right (not_le.mpr hτ), a, b, r]
      refine hprod_deriv ((hcoord_deriv ?_ ?_ ?_ ?_).congr_of_eventuallyEq hev) hpt_deriv
      · exact ((((hasDerivAt_const t (z₀.1 0)).add ((hasDerivAt_id t).mul_const (1 + z₀.1 2))).add
          (hs2_d.mul_const (a / r))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
          (by simp [nilpotentKeplerSwitchFlow, ite_eq_right (not_le.mpr hgt), a, b, r]; ring)
      · exact ((((hasDerivAt_const t (z₀.1 1)).add ((hasDerivAt_id t).mul_const (z₀.1 3))).add
          (hs2_d.mul_const (b / r))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
          (by simp [nilpotentKeplerSwitchFlow, ite_eq_right (not_le.mpr hgt), a, b, r])
      · exact (((hasDerivAt_const t (z₀.1 2)).add (((hasDerivAt_const t (2 * tBar)).sub
          (hasDerivAt_id t)).mul_const (a / r))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp)
      · exact (((hasDerivAt_const t (z₀.1 3)).add (((hasDerivAt_const t (2 * tBar)).sub
          (hasDerivAt_id t)).mul_const (b / r))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp)

/-- Concrete non-vacuity instantiation: the origin `(0, e₀*)` satisfies the hyperbolic locus
condition, Lie-bracket nondegeneracy, and the hypotheses of
`PaperLib.Optimization.Control.exists_diskSwitchingStratification` for the nilpotent planar
Kepler system, yielding `7`-dimensional incoming/outgoing slice charts (`2 * 4 - 1 = 7`). -/
theorem exists_nilpotentKepler_hyperbolic_stratification :
    let Z := EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))
    let zBar : Z :=
      (0, LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
    zBar ∈ diskHyperbolicLocus nilpotentKeplerF₀ nilpotentKeplerF₁ nilpotentKeplerF₂ ∧
    DiskControlNondeg nilpotentKeplerF₀ nilpotentKeplerF₁ nilpotentKeplerF₂ zBar.1 ∧
    ∃ (chart_s chart_u : OpenPartialHomeomorph Z Z) (L_s L_u : Submodule ℝ Z)
      (S_s S_u : Set Z) (T : ℝ),
      0 < T ∧ Module.finrank ℝ L_s = 7 ∧ Module.finrank ℝ L_u = 7 ∧
      IsSliceChart chart_s (L_s : Set Z) S_s ∧ IsSliceChart chart_u (L_u : Set Z) S_u ∧
      S_s.Nonempty ∧ S_u.Nonempty ∧ zBar ∈ closure S_s ∧ zBar ∈ closure S_u := by
  let pBar : StrongDual ℝ E4 := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let zBar : Z4 := (0, pBar)
  have hzBar :
      zBar ∈ diskHyperbolicLocus nilpotentKeplerF₀ nilpotentKeplerF₁ nilpotentKeplerF₂ := by
    rw [mem_diskHyperbolicLocus_nilpotentKepler_iff]
    exact ⟨by change (WithLp.toLp 2 ![0, 0, 1, 0] : E4) 0 = 0; simp,
      by change (WithLp.toLp 2 ![0, 0, 0, 1] : E4) 0 = 0; simp,
      Or.inl (by change (WithLp.toLp 2 ![1, 0, 0, 0] : E4) 0 ≠ 0; simp)⟩
  have hA1 : DiskControlNondeg nilpotentKeplerF₀ nilpotentKeplerF₁ nilpotentKeplerF₂ zBar.1 :=
    diskControlNondeg_nilpotentKepler 0
  have hli := linearIndependent_pair_of_diskControlNondeg hA1
  obtain ⟨chart_s, chart_u, L_s, L_u, S_s, S_u, T, _, _, _,
    hT_pos, hLs_dim, hLu_dim, _, _, _, _, hSlice_s, hSlice_u, _, _, hSs_ne, hSu_ne,
    hzBar_cl_s, hzBar_cl_u, _⟩ :=
    exists_diskSwitchingStratification (n := ⊤) (p0 := 0) hzBar hli isOpen_univ (mem_univ _)
      contDiff_nilpotentKeplerF₀.contDiffOn contDiff_nilpotentKeplerF₁.contDiffOn
      contDiff_nilpotentKeplerF₂.contDiffOn
  rw [finrank_euclideanSpace_fin] at hLs_dim hLu_dim
  exact ⟨hzBar, hA1, chart_s, chart_u, L_s, L_u, S_s, S_u, T,
    hT_pos, hLs_dim, hLu_dim, hSlice_s, hSlice_u, hSs_ne, hSu_ne, hzBar_cl_s, hzBar_cl_u⟩

end NilpotentKepler

end PaperLib.Optimization.Control

end
