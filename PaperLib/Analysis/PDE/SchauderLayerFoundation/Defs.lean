/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.Fourier.ClassicalKernels.PoissonHeat
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
public import PaperLib.Analysis.PDE.ParabolicHolder
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Weakly Singular Surface Kernels and Parabolic Heat-Potential Foundations

Paper-independent foundational predicates, reflection operators, surface-kernel integral
operators, and parabolic Neumann heat potentials in `EuclideanSpace ℝ (Fin n)` reusing canonical
`Mathlib`, `TauCeti`, and `PaperLib` domain, surface-measure, Hölder, and fundamental-solution
carriers.

## Main definitions

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.IsWeaklySingularKernel`: off-diagonal continuity
  and weak-singularity bound `|k x y| ≤ C * ‖x - y‖ ^ (-((n : ℝ) - 1 - γ))` (`γ > 0`) on a
  surface `S ⊆ ℝⁿ`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.IsHolderWeaklySingularKernel`: weakly singular
  surface kernel satisfying the Calderón–Zygmund / Miranda off-diagonal Hölder difference estimate
  for `2 * ‖x₁ - x₂‖ ≤ ‖x₁ - y‖`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.surfaceKernelIntegral`: surface integral
  operator `∫_{∂Ω} k(x, y) μ(y) dσ_y` with respect to `TauCeti.PDE.euclideanSurfaceMeasure Ω`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.reflectLast`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.neumannHalfSpaceHeatKernel`: hyperplane
  reflection across `{x_{n-1} = 0}` and the even-reflected half-space Neumann heat kernel.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.volumeHeatDuhamel`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.boundaryNeumannHeatPotential`: Euclidean volume
  Duhamel heat potential and half-space Neumann boundary heat potential.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.IsClassicalParabolicNeumannSol`: classical
  solution predicate for the inhomogeneous parabolic Neumann boundary-value problem.

## Main results

* Algebraic closure (`zero`, `neg`, `const_smul`, `add`, `mono_const`) and projection API for
  `IsWeaklySingularKernel` and `IsHolderWeaklySingularKernel`.
* Identifications of `surfaceKernelIntegral` with `HolderPotential.singleLayerBoundaryOp`,
  `HolderPotential.doubleLayerBoundaryOp`, and `HolderPotential.doubleLayerAdjointBoundaryOp`.
* Symmetry, positivity, isometry, and boundary-doubling identities for `reflectLast` and
  `neumannHalfSpaceHeatKernel`, plus linearity of `volumeHeatDuhamel` and
  `boundaryNeumannHeatPotential`.

## References

* [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*][gt]
  (1983), Springer-Verlag, Berlin, Chapters 2, 4, and 6.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapter 3.
* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Translations of Mathematical Monographs, vol. 23, AMS, Providence, RI, 1968.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics, vol. 12, AMS, Providence, RI, 1996.

## Tags

layer potential, weakly singular kernel, parabolic Schauder, Neumann heat kernel
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Weakly Singular Surface Kernels and Integral Operators -/

section WeaklySingularKernels

variable {n : ℕ}

/-- A kernel `k : ℝⁿ → ℝⁿ → ℝ` is *weakly singular of order `(n - 1) - γ`* (`γ > 0`) with
constant `C ≥ 0` on a set `S ⊆ ℝⁿ` if it is jointly continuous off the diagonal on `S ×ˢ S` and
satisfies `|k x y| ≤ C * ‖x - y‖ ^ (-((n : ℝ) - 1 - γ))` for all `x, y ∈ S` with `x ≠ y`. -/
def IsWeaklySingularKernel (n : ℕ) (γ C : ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < γ ∧ 0 ≤ C ∧
    ContinuousOn (Function.uncurry k)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2} ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |k x y| ≤ C * ‖x - y‖ ^ (-((n : ℝ) - 1 - γ))

/-- Logical equivalence unfolding `IsWeaklySingularKernel`. -/
theorem isWeaklySingularKernel_iff (n : ℕ) (γ C : ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsWeaklySingularKernel n γ C S k ↔
      0 < γ ∧ 0 ≤ C ∧
        ContinuousOn (Function.uncurry k)
          {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
            p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2} ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |k x y| ≤ C * ‖x - y‖ ^ (-((n : ℝ) - 1 - γ)) :=
  Iff.rfl

/-- Positive singular-gain parameter `0 < γ`. -/
theorem IsWeaklySingularKernel.pos_order {γ C : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C S k) : 0 < γ :=
  hk.1

/-- Nonnegativity of the kernel bound constant `0 ≤ C`. -/
theorem IsWeaklySingularKernel.nonneg_bound {γ C : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C S k) : 0 ≤ C :=
  hk.2.1

/-- Joint off-diagonal continuity on `S ×ˢ S \ Δ`. -/
theorem IsWeaklySingularKernel.continuousOn_offDiag {γ C : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C S k) :
    ContinuousOn (Function.uncurry k)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2} :=
  hk.2.2.1

/-- Pointwise weak-singularity growth bound off the diagonal. -/
theorem IsWeaklySingularKernel.abs_le {γ C : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C S k) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    |k x y| ≤ C * ‖x - y‖ ^ (-((n : ℝ) - 1 - γ)) :=
  hk.2.2.2 x hx y hy hxy

/-- Monotonicity of `IsWeaklySingularKernel` in the bounding constant `C`. -/
theorem IsWeaklySingularKernel.mono_const {γ C C' : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C S k) (hCC' : C ≤ C') :
    IsWeaklySingularKernel n γ C' S k :=
  ⟨hk.1, hk.2.1.trans hCC', hk.2.2.1, fun x hx y hy hxy ↦
    (hk.2.2.2 x hx y hy hxy).trans
      (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- Monotonicity of `IsWeaklySingularKernel` under restriction to a subset `S' ⊆ S`. -/
theorem IsWeaklySingularKernel.mono_set {γ C : ℝ} {S S' : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C S k) (hSS' : S' ⊆ S) :
    IsWeaklySingularKernel n γ C S' k :=
  ⟨hk.1, hk.2.1, hk.2.2.1.mono fun _ hp ↦ ⟨hSS' hp.1, hSS' hp.2.1, hp.2.2⟩,
    fun x hx y hy hxy ↦ hk.2.2.2 x (hSS' hx) y (hSS' hy) hxy⟩

/-- The zero kernel is weakly singular of every order `γ > 0`. -/
theorem isWeaklySingularKernel_zero {γ : ℝ} (hγ : 0 < γ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsWeaklySingularKernel n γ 0 S (fun _ _ ↦ 0) :=
  ⟨hγ, le_rfl, continuousOn_const, fun _ _ _ _ _ ↦ by simp⟩

/-- Negation preserves `IsWeaklySingularKernel`. -/
theorem IsWeaklySingularKernel.neg {γ C : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C S k) :
    IsWeaklySingularKernel n γ C S (fun x y ↦ -k x y) :=
  ⟨hk.1, hk.2.1, hk.2.2.1.neg, fun x hx y hy hxy ↦ by
    simpa only [abs_neg] using hk.abs_le hx hy hxy⟩

/-- Scalar multiplication scales the bounding constant of `IsWeaklySingularKernel`. -/
theorem IsWeaklySingularKernel.const_smul {γ C : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C S k) (a : ℝ) :
    IsWeaklySingularKernel n γ (|a| * C) S (fun x y ↦ a * k x y) :=
  ⟨hk.1, mul_nonneg (abs_nonneg a) hk.2.1, continuousOn_const.mul hk.2.2.1,
    fun x hx y hy hxy ↦ by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hk.abs_le hx hy hxy) (abs_nonneg a)⟩

/-- Addition of weakly singular kernels adds their bounding constants. -/
theorem IsWeaklySingularKernel.add {γ C₁ C₂ : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {k₁ k₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk₁ : IsWeaklySingularKernel n γ C₁ S k₁) (hk₂ : IsWeaklySingularKernel n γ C₂ S k₂) :
    IsWeaklySingularKernel n γ (C₁ + C₂) S (fun x y ↦ k₁ x y + k₂ x y) :=
  ⟨hk₁.1, add_nonneg hk₁.2.1 hk₂.2.1, hk₁.2.2.1.add hk₂.2.2.1, fun x hx y hy hxy ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add (hk₁.abs_le hx hy hxy) (hk₂.abs_le hx hy hxy)⟩

/-- Swapping arguments preserves `IsWeaklySingularKernel`. -/
theorem IsWeaklySingularKernel.swap {γ C : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C S k) :
    IsWeaklySingularKernel n γ C S (fun x y ↦ k y x) := by
  refine ⟨hk.1, hk.2.1, ?_, fun x hx y hy hxy ↦ ?_⟩
  · have hswap : (Function.uncurry fun x y ↦ k y x) =
        (Function.uncurry k) ∘ Prod.swap := rfl
    rw [hswap]
    exact hk.2.2.1.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · simpa only [norm_sub_rev] using hk.abs_le hy hx hxy.symm

/-- A weakly singular surface kernel `k` of order `(n - 1) - γ` satisfies the *Hölder difference
condition* of exponent `η ∈ (0, 1]` with constant `C ≥ 0` on `S ⊆ ℝⁿ` if whenever
`x₁, x₂, y ∈ S` satisfy `x₁ ≠ y`, `x₂ ≠ y`, and `2 * ‖x₁ - x₂‖ ≤ ‖x₁ - y‖`,
`|k x₁ y - k x₂ y| ≤ C * ‖x₁ - x₂‖ ^ η * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + η - γ))`. -/
def IsHolderWeaklySingularKernel (n : ℕ) (γ η C : ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsWeaklySingularKernel n γ C S k ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ y ∈ S, x₁ ≠ y → x₂ ≠ y → 2 * ‖x₁ - x₂‖ ≤ ‖x₁ - y‖ →
      |k x₁ y - k x₂ y| ≤ C * ‖x₁ - x₂‖ ^ η * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + η - γ))

/-- Logical equivalence unfolding `IsHolderWeaklySingularKernel`. -/
theorem isHolderWeaklySingularKernel_iff (n : ℕ) (γ η C : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHolderWeaklySingularKernel n γ η C S k ↔
      IsWeaklySingularKernel n γ C S k ∧ 0 < η ∧ η ≤ 1 ∧
        ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ y ∈ S, x₁ ≠ y → x₂ ≠ y → 2 * ‖x₁ - x₂‖ ≤ ‖x₁ - y‖ →
          |k x₁ y - k x₂ y| ≤ C * ‖x₁ - x₂‖ ^ η * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + η - γ)) := by
  rw [IsHolderWeaklySingularKernel]

/-- Underlying `IsWeaklySingularKernel` bound. -/
theorem IsHolderWeaklySingularKernel.toIsWeaklySingularKernel {γ η C : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsHolderWeaklySingularKernel n γ η C S k) :
    IsWeaklySingularKernel n γ C S k :=
  hk.1

/-- Positive Hölder difference exponent `0 < η`. -/
theorem IsHolderWeaklySingularKernel.pos_holderExp {γ η C : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsHolderWeaklySingularKernel n γ η C S k) : 0 < η :=
  hk.2.1

/-- Upper bound `η ≤ 1` on the Hölder difference exponent. -/
theorem IsHolderWeaklySingularKernel.holderExp_le_one {γ η C : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsHolderWeaklySingularKernel n γ η C S k) : η ≤ 1 :=
  hk.2.2.1

/-- Off-diagonal Hölder difference estimate for `2 * ‖x₁ - x₂‖ ≤ ‖x₁ - y‖`. -/
theorem IsHolderWeaklySingularKernel.diff_le {γ η C : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsHolderWeaklySingularKernel n γ η C S k)
    {x₁ x₂ y : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hy : y ∈ S)
    (h1y : x₁ ≠ y) (h2y : x₂ ≠ y) (hsep : 2 * ‖x₁ - x₂‖ ≤ ‖x₁ - y‖) :
    |k x₁ y - k x₂ y| ≤ C * ‖x₁ - x₂‖ ^ η * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + η - γ)) :=
  hk.2.2.2 x₁ hx₁ x₂ hx₂ y hy h1y h2y hsep

/-- Monotonicity of `IsHolderWeaklySingularKernel` in the bounding constant `C`. -/
theorem IsHolderWeaklySingularKernel.mono_const {γ η C C' : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsHolderWeaklySingularKernel n γ η C S k) (hCC' : C ≤ C') :
    IsHolderWeaklySingularKernel n γ η C' S k :=
  ⟨hk.1.mono_const hCC', hk.2.1, hk.2.2.1, fun x₁ hx₁ x₂ hx₂ y hy h1y h2y hsep ↦
    (hk.diff_le hx₁ hx₂ hy h1y h2y hsep).trans <| by
      gcongr⟩

/-- Subset restriction preserves `IsHolderWeaklySingularKernel`. -/
theorem IsHolderWeaklySingularKernel.mono_set {γ η C : ℝ}
    {S S' : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsHolderWeaklySingularKernel n γ η C S k) (hSS' : S' ⊆ S) :
    IsHolderWeaklySingularKernel n γ η C S' k :=
  ⟨hk.1.mono_set hSS', hk.2.1, hk.2.2.1, fun _ hx₁ _ hx₂ _ hy h1y h2y hsep ↦
    hk.diff_le (hSS' hx₁) (hSS' hx₂) (hSS' hy) h1y h2y hsep⟩

/-- Zero kernel satisfies `IsHolderWeaklySingularKernel`. -/
theorem isHolderWeaklySingularKernel_zero {γ η : ℝ} (hγ : 0 < γ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsHolderWeaklySingularKernel n γ η 0 S (fun _ _ ↦ 0) :=
  ⟨isWeaklySingularKernel_zero hγ S, hη0, hη1, fun _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Negation preserves `IsHolderWeaklySingularKernel`. -/
theorem IsHolderWeaklySingularKernel.neg {γ η C : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsHolderWeaklySingularKernel n γ η C S k) :
    IsHolderWeaklySingularKernel n γ η C S (fun x y ↦ -k x y) :=
  ⟨hk.1.neg, hk.2.1, hk.2.2.1, fun x₁ hx₁ x₂ hx₂ y hy h1y h2y hsep ↦ by
    rw [show -k x₁ y - -k x₂ y = -(k x₁ y - k x₂ y) by ring, abs_neg]
    exact hk.diff_le hx₁ hx₂ hy h1y h2y hsep⟩

/-- Scalar multiplication scales the bounding constant of `IsHolderWeaklySingularKernel`. -/
theorem IsHolderWeaklySingularKernel.const_smul {γ η C : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsHolderWeaklySingularKernel n γ η C S k) (a : ℝ) :
    IsHolderWeaklySingularKernel n γ η (|a| * C) S (fun x y ↦ a * k x y) :=
  ⟨hk.1.const_smul a, hk.2.1, hk.2.2.1, fun x₁ hx₁ x₂ hx₂ y hy h1y h2y hsep ↦ by
    rw [← mul_sub, abs_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    simpa only [mul_assoc] using hk.diff_le hx₁ hx₂ hy h1y h2y hsep⟩

/-- Addition adds the bounding constants of `IsHolderWeaklySingularKernel`. -/
theorem IsHolderWeaklySingularKernel.add {γ η C₁ C₂ : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {k₁ k₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk₁ : IsHolderWeaklySingularKernel n γ η C₁ S k₁)
    (hk₂ : IsHolderWeaklySingularKernel n γ η C₂ S k₂) :
    IsHolderWeaklySingularKernel n γ η (C₁ + C₂) S (fun x y ↦ k₁ x y + k₂ x y) :=
  ⟨hk₁.1.add hk₂.1, hk₁.2.1, hk₁.2.2.1, fun x₁ hx₁ x₂ hx₂ y hy h1y h2y hsep ↦ by
    rw [show k₁ x₁ y + k₂ x₁ y - (k₁ x₂ y + k₂ x₂ y) =
      (k₁ x₁ y - k₁ x₂ y) + (k₂ x₁ y - k₂ x₂ y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [add_mul, add_mul]
    exact add_le_add (hk₁.diff_le hx₁ hx₂ hy h1y h2y hsep)
      (hk₂.diff_le hx₁ hx₂ hy h1y h2y hsep)⟩

/-- Surface integral operator `T_k μ (x) = ∫_{∂Ω} k(x, y) μ(y) dσ_y` with respect to
`TauCeti.PDE.euclideanSurfaceMeasure Ω`. -/
def surfaceKernelIntegral (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : frontier Ω → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, k x y * HolderPotential.extFrontierFun Ω μ y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)

/-- Definitional unfolding of `surfaceKernelIntegral`. -/
theorem surfaceKernelIntegral_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : frontier Ω → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    surfaceKernelIntegral Ω k μ x =
      ∫ y, k x y * HolderPotential.extFrontierFun Ω μ y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  rw [surfaceKernelIntegral]

@[simp, grind =]
theorem surfaceKernelIntegral_zero (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    surfaceKernelIntegral Ω k 0 x = 0 := by
  have h0 : HolderPotential.extFrontierFun Ω (0 : frontier Ω → ℝ) = 0 := by
    ext y
    by_cases hy : y ∈ frontier Ω
    · simp [hy]
    · simp [HolderPotential.extFrontierFun_of_notMem _ hy]
  simp [surfaceKernelIntegral, h0]

/-- Homogeneity of `surfaceKernelIntegral` under scalar multiplication of the density. -/
theorem surfaceKernelIntegral_smul (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℝ) (μ : frontier Ω → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    surfaceKernelIntegral Ω k (c • μ) x = c * surfaceKernelIntegral Ω k μ x := by
  simp only [surfaceKernelIntegral_def, HolderPotential.extFrontierFun_smul, Pi.smul_apply,
    smul_eq_mul]
  have heq : (fun y ↦ k x y * (c * HolderPotential.extFrontierFun Ω μ y)) =
      fun y ↦ c * (k x y * HolderPotential.extFrontierFun Ω μ y) := by
    ext y; ring
  rw [heq, integral_const_mul]

/-- Identification of the single-layer boundary kernel integral with
`HolderPotential.singleLayerBoundaryOp`. -/
theorem surfaceKernelIntegral_singleLayer (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (μ : frontier Ω → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    surfaceKernelIntegral Ω (fun a b ↦ HolderPotential.laplaceFundamentalSolution n (a - b)) μ x =
      HolderPotential.singleLayerBoundaryOp Ω (HolderPotential.extFrontierFun Ω μ) x := by
  rw [surfaceKernelIntegral_def, HolderPotential.singleLayerBoundaryOp_def,
    HolderPotential.singleLayerPotential_def]

/-- Identification of the double-layer boundary kernel integral with
`HolderPotential.doubleLayerBoundaryOp`. -/
theorem surfaceKernelIntegral_doubleLayer (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (μ : frontier Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    surfaceKernelIntegral Ω
        (fun a b ↦ -fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (a - b)
          (TauCeti.PDE.c1OutwardNormal hn Ω b)) μ x =
      HolderPotential.doubleLayerBoundaryOp hn Ω (HolderPotential.extFrontierFun Ω μ) x := by
  simp only [surfaceKernelIntegral_def, HolderPotential.doubleLayerBoundaryOp_def,
    HolderPotential.doubleLayerPotential_def, ← integral_neg, neg_mul]

/-- Identification of the adjoint double-layer boundary kernel integral with
`HolderPotential.doubleLayerAdjointBoundaryOp`. -/
theorem surfaceKernelIntegral_adjointDoubleLayer (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (μ : frontier Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    surfaceKernelIntegral Ω
        (fun a b ↦ fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (a - b)
          (TauCeti.PDE.c1OutwardNormal hn Ω a)) μ x =
      HolderPotential.doubleLayerAdjointBoundaryOp hn Ω
        (HolderPotential.extFrontierFun Ω μ) x := by
  rw [surfaceKernelIntegral_def, HolderPotential.doubleLayerAdjointBoundaryOp_def]

end WeaklySingularKernels

/-! ### 2. Reflection, Neumann Heat Kernel, and Parabolic Potentials -/

section ParabolicPotentials

variable {n : ℕ}

/-- Orthogonal reflection across `{x : EuclideanSpace ℝ (Fin n) | verticalCoord x = 0}`,
negating the last coordinate `n - 1` when `0 < n`. -/
def reflectLast (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if i.1 + 1 = n then -x i else x i

/-- Coordinate evaluation of `reflectLast`. -/
@[simp, grind =]
theorem reflectLast_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reflectLast x i = if i.1 + 1 = n then -x i else x i := by
  rw [reflectLast]

/-- `reflectLast` is an involution. -/
@[simp, grind =]
theorem reflectLast_reflectLast (x : EuclideanSpace ℝ (Fin n)) :
    reflectLast (reflectLast x) = x := by
  ext i
  by_cases hi : i.1 + 1 = n <;> simp [hi]

/-- `reflectLast` is linear: addition law. -/
@[simp, grind =]
theorem reflectLast_add (x y : EuclideanSpace ℝ (Fin n)) :
    reflectLast (x + y) = reflectLast x + reflectLast y := by
  ext i
  by_cases hi : i.1 + 1 = n
  · simp [hi]; ring
  · simp [hi]

/-- `reflectLast` is linear: negation law. -/
@[simp, grind =]
theorem reflectLast_neg (x : EuclideanSpace ℝ (Fin n)) :
    reflectLast (-x) = -reflectLast x := by
  ext i
  by_cases hi : i.1 + 1 = n <;> simp [hi]

/-- `reflectLast` is linear: subtraction law. -/
@[simp, grind =]
theorem reflectLast_sub (x y : EuclideanSpace ℝ (Fin n)) :
    reflectLast (x - y) = reflectLast x - reflectLast y := by
  ext i
  by_cases hi : i.1 + 1 = n
  · simp [hi]; ring
  · simp [hi]

/-- `reflectLast` is linear: scalar multiplication law. -/
@[simp, grind =]
theorem reflectLast_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    reflectLast (c • x) = c • reflectLast x := by
  ext i
  by_cases hi : i.1 + 1 = n <;> simp [hi]

/-- `reflectLast` preserves Euclidean norm. -/
@[simp]
theorem norm_reflectLast (x : EuclideanSpace ℝ (Fin n)) : ‖reflectLast x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.1 + 1 = n <;> simp [hi]

/-- `reflectLast` preserves Euclidean distance (is an isometry). -/
theorem isometry_reflectLast (n : ℕ) :
    Isometry (reflectLast : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← reflectLast_sub, norm_reflectLast]

/-- `reflectLast` as an orthogonal linear isometry equivalence `ℝⁿ ≃ₗᵢ[ℝ] ℝⁿ`. -/
def reflectLastLIE (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := reflectLast
  invFun := reflectLast
  left_inv := reflectLast_reflectLast
  right_inv := reflectLast_reflectLast
  map_add' := reflectLast_add
  map_smul' := reflectLast_smul
  norm_map' := norm_reflectLast

@[simp, grind =]
theorem reflectLastLIE_apply (x : EuclideanSpace ℝ (Fin n)) :
    reflectLastLIE n x = reflectLast x := by
  rw [reflectLastLIE]; rfl

@[simp, grind =]
theorem reflectLastLIE_symm_apply (x : EuclideanSpace ℝ (Fin n)) :
    (reflectLastLIE n).symm x = reflectLast x := by
  rw [reflectLastLIE]; rfl

/-- `reflectLast` negates `MeasureTheory.verticalCoord`. -/
@[simp, grind =]
theorem verticalCoord_reflectLast (x : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.verticalCoord (reflectLast x) = -MeasureTheory.verticalCoord x := by
  by_cases hn : 0 < n
  · have hlast : (n - 1) + 1 = n := by omega
    simp [MeasureTheory.verticalCoord_apply_of_pos hn, hlast]
  · simp [MeasureTheory.verticalCoord_def, hn]

/-- `reflectLast` preserves `MeasureTheory.tangentialCoord`. -/
@[simp, grind =]
theorem tangentialCoord_reflectLast (x : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.tangentialCoord (reflectLast x) = MeasureTheory.tangentialCoord x := by
  ext i
  have hi : i.1 + 1 ≠ n := by have := i.isLt; omega
  simp [hi]

/-- Points on `{verticalCoord y = 0}` are fixed by `reflectLast`. -/
@[simp]
theorem reflectLast_euclideanSplitJoin_zero (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    reflectLast (@MeasureTheory.euclideanSplitJoin n y' 0) =
      @MeasureTheory.euclideanSplitJoin n y' 0 := by
  ext i
  by_cases hi : i.1 + 1 = n
  · have hlt : ¬ i.1 < n - 1 := by omega
    simp [hi, hlt]
  · simp [hi]

/-- Even-reflected half-space Neumann heat kernel on `ℝⁿ`:
`G_N(t, x, y) = G_t(x - y) + G_t(x - reflectLast y)`. -/
def neumannHalfSpaceHeatKernel (n : ℕ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  FourierKernels.euclidHeatKernel n t (x - y) +
    FourierKernels.euclidHeatKernel n t (x - reflectLast y)

/-- Definitional unfolding of `neumannHalfSpaceHeatKernel`. -/
theorem neumannHalfSpaceHeatKernel_def (n : ℕ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    neumannHalfSpaceHeatKernel n t x y =
      FourierKernels.euclidHeatKernel n t (x - y) +
        FourierKernels.euclidHeatKernel n t (x - reflectLast y) := by
  rw [neumannHalfSpaceHeatKernel]

/-- Strict positivity of `neumannHalfSpaceHeatKernel` for `t > 0`. -/
theorem neumannHalfSpaceHeatKernel_pos {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 < neumannHalfSpaceHeatKernel n t x y :=
  add_pos (FourierKernels.euclidHeatKernel_pos ht _)
    (FourierKernels.euclidHeatKernel_pos ht _)

/-- Spatial symmetry `G_N(t, x, y) = G_N(t, y, x)`. -/
theorem neumannHalfSpaceHeatKernel_symm (n : ℕ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    neumannHalfSpaceHeatKernel n t x y = neumannHalfSpaceHeatKernel n t y x := by
  rw [neumannHalfSpaceHeatKernel_def, neumannHalfSpaceHeatKernel_def]
  have h1 : FourierKernels.euclidHeatKernel n t (x - y) =
      FourierKernels.euclidHeatKernel n t (y - x) := by
    rw [← neg_sub y x, FourierKernels.euclidHeatKernel_neg]
  have h2 : FourierKernels.euclidHeatKernel n t (x - reflectLast y) =
      FourierKernels.euclidHeatKernel n t (y - reflectLast x) := by
    have hnorm : ‖x - reflectLast y‖ = ‖y - reflectLast x‖ := by
      calc ‖x - reflectLast y‖
          = ‖reflectLast (x - reflectLast y)‖ := (norm_reflectLast _).symm
        _ = ‖reflectLast x - y‖ := by rw [reflectLast_sub, reflectLast_reflectLast]
        _ = ‖-(y - reflectLast x)‖ := by rw [neg_sub]
        _ = ‖y - reflectLast x‖ := norm_neg _
    simp only [FourierKernels.euclidHeatKernel_def, hnorm]
  rw [h1, h2]

/-- Boundary evaluation on `{y_n = 0}` doubles the Euclidean heat kernel. -/
@[simp]
theorem neumannHalfSpaceHeatKernel_boundary (n : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    neumannHalfSpaceHeatKernel n t x (@MeasureTheory.euclideanSplitJoin n y' 0) =
      2 * FourierKernels.euclidHeatKernel n t
        (x - @MeasureTheory.euclideanSplitJoin n y' 0) := by
  rw [neumannHalfSpaceHeatKernel_def, reflectLast_euclideanSplitJoin_zero, two_mul]

/-- Euclidean volume Duhamel heat potential
`∫_0^t ∫_{ℝⁿ} G_{t - s}(x - y) f(y, s) dy ds`. -/
def volumeHeatDuhamel (n : ℕ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    ∫ y : EuclideanSpace ℝ (Fin n), FourierKernels.euclidHeatKernel n (t - s) (x - y) * f (y, s)

/-- Definitional unfolding of `volumeHeatDuhamel`. -/
theorem volumeHeatDuhamel_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    volumeHeatDuhamel n f x t =
      ∫ s in (0 : ℝ)..t,
        ∫ y : EuclideanSpace ℝ (Fin n),
          FourierKernels.euclidHeatKernel n (t - s) (x - y) * f (y, s) := by
  rw [volumeHeatDuhamel]

@[simp]
theorem volumeHeatDuhamel_zero_time (n : ℕ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    volumeHeatDuhamel n f x 0 = 0 := by
  simp [volumeHeatDuhamel]

@[simp]
theorem volumeHeatDuhamel_zero_fun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    volumeHeatDuhamel n 0 x t = 0 := by
  simp [volumeHeatDuhamel]

/-- Homogeneity of `volumeHeatDuhamel` under scalar multiplication of the forcing term. -/
theorem volumeHeatDuhamel_smul (n : ℕ) (c : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    volumeHeatDuhamel n (c • f) x t = c * volumeHeatDuhamel n f x t := by
  simp only [volumeHeatDuhamel_def, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ s, (∫ y : EuclideanSpace ℝ (Fin n),
      FourierKernels.euclidHeatKernel n (t - s) (x - y) * (c * f (y, s))) =
      c * ∫ y : EuclideanSpace ℝ (Fin n),
        FourierKernels.euclidHeatKernel n (t - s) (x - y) * f (y, s) := fun s ↦ by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  simp_rw [h1, intervalIntegral.integral_const_mul]

/-- Half-space Neumann boundary heat potential
`-2 ∫_0^t ∫_{ℝ^{n-1}} G_{t - s}(x - (y', 0)) g(y', s) dy' ds`. -/
def boundaryNeumannHeatPotential (n : ℕ)
    (g : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  -(2 : ℝ) * ∫ s in (0 : ℝ)..t,
    ∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
      FourierKernels.euclidHeatKernel n (t - s)
        (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s)

/-- Definitional unfolding of `boundaryNeumannHeatPotential`. -/
theorem boundaryNeumannHeatPotential_def (n : ℕ)
    (g : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    boundaryNeumannHeatPotential n g x t =
      -(2 : ℝ) * ∫ s in (0 : ℝ)..t,
        ∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
          FourierKernels.euclidHeatKernel n (t - s)
            (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s) := by
  rw [boundaryNeumannHeatPotential]

@[simp]
theorem boundaryNeumannHeatPotential_zero_time (n : ℕ)
    (g : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryNeumannHeatPotential n g x 0 = 0 := by
  simp [boundaryNeumannHeatPotential]

@[simp]
theorem boundaryNeumannHeatPotential_zero_fun (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    boundaryNeumannHeatPotential n 0 x t = 0 := by
  simp [boundaryNeumannHeatPotential]

/-- Classical solution predicate for the parabolic Neumann initial-boundary-value problem
`(∂_t - Δ_x) u = f` in `Ω × (0, T]`, `∂_ν u = g` on `∂Ω × (0, T]`, `u(·, 0) = u₀` on
`closure Ω`, where the outward normal derivative is formulated along the inward normal ray
`r ↦ u(z - r • ν(z), t)` (`r ≥ 0`) with directional derivative `-g(z, t)`. -/
def IsClassicalParabolicNeumannSol (n : ℕ) (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  0 < T ∧ ContinuousOn u (closure Ω ×ˢ Set.Icc 0 T) ∧
    (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      ContDiffAt ℝ 2 (fun y ↦ u (y, t)) x ∧
      DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
      deriv (fun s ↦ u (x, s)) t - Laplacian.laplacian (fun y ↦ u (y, t)) x = f (x, t)) ∧
    (∀ z ∈ frontier Ω, ∀ t ∈ Set.Ioc 0 T,
      HasDerivWithinAt
        (fun r : ℝ ↦ u (z - r • TauCeti.PDE.c1OutwardNormal hn Ω z, t))
        (-g (z, t)) (Set.Ici 0) 0) ∧
    ∀ x ∈ closure Ω, u (x, 0) = u₀ x

/-- Logical equivalence unfolding `IsClassicalParabolicNeumannSol`. -/
theorem isClassicalParabolicNeumannSol_iff (n : ℕ) (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    IsClassicalParabolicNeumannSol n hn Ω T f g u₀ u ↔
      0 < T ∧ ContinuousOn u (closure Ω ×ˢ Set.Icc 0 T) ∧
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
          ContDiffAt ℝ 2 (fun y ↦ u (y, t)) x ∧
          DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
          deriv (fun s ↦ u (x, s)) t - Laplacian.laplacian (fun y ↦ u (y, t)) x = f (x, t)) ∧
        (∀ z ∈ frontier Ω, ∀ t ∈ Set.Ioc 0 T,
          HasDerivWithinAt
            (fun r : ℝ ↦ u (z - r • TauCeti.PDE.c1OutwardNormal hn Ω z, t))
            (-g (z, t)) (Set.Ici 0) 0) ∧
        ∀ x ∈ closure Ω, u (x, 0) = u₀ x := by
  rw [IsClassicalParabolicNeumannSol]

/-- Constant-function non-vacuity witness for `IsClassicalParabolicNeumannSol`: any constant
`c : ℝ` solves the homogeneous Neumann heat equation on `ball 0 1` with initial datum `c`. -/
theorem isClassicalParabolicNeumannSol_const_ball {n : ℕ} (hn : 0 < n)
    {T : ℝ} (hT : 0 < T) (c : ℝ) :
    IsClassicalParabolicNeumannSol n hn (Metric.ball 0 1) T 0 0 (fun _ ↦ c) (fun _ ↦ c) := by
  refine ⟨hT, continuousOn_const, fun x _ t _ ↦ ?_, fun z _ t _ ↦ ?_, fun _ _ ↦ rfl⟩
  · refine ⟨contDiffAt_const, differentiableAt_const c, ?_⟩
    simp [InnerProductSpace.laplacian_const]
  · simpa only [Pi.zero_apply, neg_zero] using hasDerivWithinAt_const 0 (Set.Ici 0) c

end ParabolicPotentials

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
