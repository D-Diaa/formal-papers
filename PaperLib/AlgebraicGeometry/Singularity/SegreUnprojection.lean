/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Threefold.Basic
public import Mathlib.AlgebraicGeometry.Birational.Birational

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Determinantal Nodal Cubic Small Resolutions and Segre Unprojection

This module develops the algebraic and scheme-theoretic foundations of determinantal nodal cubic
small resolutions and Segre's unprojection of a cubic threefold containing a plane, proved
unconditionally under standard Lean axioms:

1. **Determinantal small-resolution incidences, projective fiber uniqueness, and Segre syzygy**:
   Over any `CommRing R`, we define `PaperLib.AlgebraicGeometry.Singularity.localNodalCubic`,
   `PaperLib.AlgebraicGeometry.Singularity.localNodalMatrix`,
   `PaperLib.AlgebraicGeometry.Singularity.IsFirstLocalSmallRes`,
   `PaperLib.AlgebraicGeometry.Singularity.IsSecondLocalSmallRes`,
   `PaperLib.AlgebraicGeometry.Singularity.IsRightKernelIncidence`,
   `PaperLib.AlgebraicGeometry.Singularity.IsLeftKernelIncidence`,
   `PaperLib.AlgebraicGeometry.Singularity.segrePlaneCubic`, and
   `PaperLib.AlgebraicGeometry.Singularity.IsSegreUnprojection`, establishing determinantal
   vanishing, projective proportionality, `(A 0 1, A 0 2) ⊓ (A 1 0, A 2 0)` ideal containment at
   `A 0 0 = 0`, the Segre syzygy, chart equivalence, and `ℤ` separation theorems for all five
   incidences.
2. **Affine plane-cubic and Segre unprojection schemes, integrality, and birationality**:
   Over any `CommRing R`, we construct
   `PaperLib.AlgebraicGeometry.Singularity.segrePlaneImmersion R`,
   `PaperLib.AlgebraicGeometry.Singularity.segreUnprojHom R`,
   `PaperLib.AlgebraicGeometry.Singularity.segreUnprojAlgEquiv R`, the `R`-linear left inverse
   `PaperLib.AlgebraicGeometry.Singularity.segrePsi R` to
   `PaperLib.AlgebraicGeometry.Singularity.segreTheta R`, and
   `PaperLib.AlgebraicGeometry.Singularity.segreLocalizationAlgEquiv R`. Over a field `K`,
   `segreUnprojScheme K ≅ affineThreeSpace K` is a smooth threefold over `K` birational over
   `Spec K` to the integral scheme `segreCubicScheme K` via `segrePartialIso K`, while
   `¬ IsIso (segreUnprojHom K)`.

## Main definitions

- `PaperLib.AlgebraicGeometry.Singularity.localNodalMatrix`,
  `PaperLib.AlgebraicGeometry.Singularity.localNodalCubic`,
  `PaperLib.AlgebraicGeometry.Singularity.IsFirstLocalSmallRes`,
  `PaperLib.AlgebraicGeometry.Singularity.IsSecondLocalSmallRes`,
  `PaperLib.AlgebraicGeometry.Singularity.IsRightKernelIncidence`,
  `PaperLib.AlgebraicGeometry.Singularity.IsLeftKernelIncidence`,
  `PaperLib.AlgebraicGeometry.Singularity.segrePlaneCubic`,
  `PaperLib.AlgebraicGeometry.Singularity.IsSegreUnprojection`: local `2 × 2` nodal cubic matrix,
  global `3 × 3` kernel incidences, and Segre unprojection equations.
- `PaperLib.AlgebraicGeometry.Singularity.segreCubicIdeal`,
  `PaperLib.AlgebraicGeometry.Singularity.segrePlaneIdeal`,
  `PaperLib.AlgebraicGeometry.Singularity.segreCubicAlgebra`,
  `PaperLib.AlgebraicGeometry.Singularity.segreCubicScheme`,
  `PaperLib.AlgebraicGeometry.Singularity.segrePlaneScheme`,
  `PaperLib.AlgebraicGeometry.Singularity.segrePlaneImmersion`,
  `PaperLib.AlgebraicGeometry.Singularity.segreUnprojIdeal`,
  `PaperLib.AlgebraicGeometry.Singularity.segreUnprojAlgebra`,
  `PaperLib.AlgebraicGeometry.Singularity.segreUnprojScheme`,
  `PaperLib.AlgebraicGeometry.Singularity.segrePullbackAlgHom`,
  `PaperLib.AlgebraicGeometry.Singularity.segreUnprojHom`: affine plane-cubic and Segre
  unprojection schemes, coordinate algebras, and canonical morphisms.
- `PaperLib.AlgebraicGeometry.Singularity.segreUnprojAlgEquiv`,
  `PaperLib.AlgebraicGeometry.Singularity.segreTheta`,
  `PaperLib.AlgebraicGeometry.Singularity.segrePsiMonomial`,
  `PaperLib.AlgebraicGeometry.Singularity.segrePsi`,
  `PaperLib.AlgebraicGeometry.Singularity.segreLocalizationAlgEquiv`,
  `PaperLib.AlgebraicGeometry.Singularity.segreUnprojIsoAffineThreeSpace`,
  `PaperLib.AlgebraicGeometry.Singularity.segrePartialIso`: elimination isomorphism, `R`-linear
  retraction, principal localization equivalence, and partial isomorphism.

## Main results

- `PaperLib.AlgebraicGeometry.Singularity.det_localNodalMatrix`,
  `PaperLib.AlgebraicGeometry.Singularity.det_mem_inf_span_of_apply_zero_zero_eq_zero`,
  `PaperLib.AlgebraicGeometry.Singularity.segre_syzygy`,
  `PaperLib.AlgebraicGeometry.Singularity.segrePlaneCubic_eq_zero_of_isSegreUnprojection`,
  `PaperLib.AlgebraicGeometry.Singularity.isSecondLocalSmallRes_chart_iff`,
  `PaperLib.AlgebraicGeometry.Singularity.localNodalCubic_eq_zero_of_isFirstLocalSmallRes`,
  `PaperLib.AlgebraicGeometry.Singularity.localNodalCubic_eq_zero_of_isSecondLocalSmallRes`,
  `PaperLib.AlgebraicGeometry.Singularity.proportional_of_isFirstLocalSmallRes`,
  `PaperLib.AlgebraicGeometry.Singularity.proportional_of_isSecondLocalSmallRes`,
  `PaperLib.AlgebraicGeometry.Singularity.det_eq_zero_of_isRightKernelIncidence`,
  `PaperLib.AlgebraicGeometry.Singularity.det_eq_zero_of_isLeftKernelIncidence`: determinantal
  vanishing, ideal containment, projective fiber uniqueness, and the Segre syzygy.
- `PaperLib.AlgebraicGeometry.Singularity.segrePsi_comp_segreTheta`,
  `PaperLib.AlgebraicGeometry.Singularity.segreTheta_injective`,
  `PaperLib.AlgebraicGeometry.Singularity.instIsDomainSegreCubicQuotient`,
  `PaperLib.AlgebraicGeometry.Singularity.instIsIntegralSegreCubicScheme`: explicit section,
  injectivity, and integrality of `segreCubicScheme R` over integral domains.
- `PaperLib.AlgebraicGeometry.Singularity.instIsSmoothThreefoldOverSegreUnprojScheme`,
  `PaperLib.AlgebraicGeometry.Singularity.instIsClosedImmersionSegrePlaneImmersion`,
  `PaperLib.AlgebraicGeometry.Singularity.segrePartialIso_isOver`,
  `PaperLib.AlgebraicGeometry.Singularity.birationalOver_segreUnprojScheme`,
  `PaperLib.AlgebraicGeometry.Singularity.not_injective_segreUnprojHom`,
  `PaperLib.AlgebraicGeometry.Singularity.not_isIso_segreUnprojHom`: smoothness, birationality
  over `Spec K`, and failure of injectivity over the origin.

## References

* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York-Heidelberg, Ch. I–II, ISBN 0-387-90244-9, MR463157.
* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*][Eisenbud1995] (1995),
  Graduate Texts in Mathematics 150, Springer-Verlag, New York, Ch. 6 & Ch. 16,
  doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* M. Reid, *Graded rings and birational geometry*, in *Proc. of algebraic geometry symposium
  (Kinosaki, Oct 2000)*, K. Ohno (ed.), 1–72 (2000).
* A. R. Kustin and M. Miller, *Constructing big Gorenstein ideals from small ones*, J. Algebra
  **85** (1983), 303–322.

## Tags

algebraic geometry, determinantal variety, nodal cubic, small resolution, Segre unprojection,
birational morphism
-/

public section

universe u

namespace PaperLib.AlgebraicGeometry.Singularity

open _root_.AlgebraicGeometry CategoryTheory Matrix MvPolynomial Opposite

section DeterminantalSmallResolutions

section MatrixCarrier

/-- Local $2 \times 2$ nodal matrix
$M_{\mathrm{nod}}(q_1, q_2, x, y) = \begin{pmatrix} q_1 & q_2 \\ x & y \end{pmatrix}$. -/
@[expose] def localNodalMatrix {R : Type u} (q₁ q₂ x y : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![q₁, q₂], ![x, y]]

/-- Definitional unfolding of `localNodalMatrix`. -/
theorem localNodalMatrix_def {R : Type u} (q₁ q₂ x y : R) :
    localNodalMatrix q₁ q₂ x y = Matrix.of ![![q₁, q₂], ![x, y]] := rfl

/-- The `(0, 0)` entry of `localNodalMatrix q₁ q₂ x y` is `q₁`. -/
@[simp, grind =] theorem localNodalMatrix_zero_zero {R : Type u} (q₁ q₂ x y : R) :
    localNodalMatrix q₁ q₂ x y 0 0 = q₁ := rfl

/-- The `(0, 1)` entry of `localNodalMatrix q₁ q₂ x y` is `q₂`. -/
@[simp, grind =] theorem localNodalMatrix_zero_one {R : Type u} (q₁ q₂ x y : R) :
    localNodalMatrix q₁ q₂ x y 0 1 = q₂ := rfl

/-- The `(1, 0)` entry of `localNodalMatrix q₁ q₂ x y` is `x`. -/
@[simp, grind =] theorem localNodalMatrix_one_zero {R : Type u} (q₁ q₂ x y : R) :
    localNodalMatrix q₁ q₂ x y 1 0 = x := rfl

/-- The `(1, 1)` entry of `localNodalMatrix q₁ q₂ x y` is `y`. -/
@[simp, grind =] theorem localNodalMatrix_one_one {R : Type u} (q₁ q₂ x y : R) :
    localNodalMatrix q₁ q₂ x y 1 1 = y := rfl

end MatrixCarrier

section CommRingDefs

variable {R : Type u} [CommRing R]

/-- Local $2 \times 2$ nodal plane cubic $f_{\mathrm{nod}}(q_1, q_2, x, y) := y q_1 - x q_2$. -/
def localNodalCubic (q₁ q₂ x y : R) : R := y * q₁ - x * q₂

/-- Evaluation formula for `localNodalCubic`. -/
@[grind =] theorem localNodalCubic_apply (q₁ q₂ x y : R) :
    localNodalCubic q₁ q₂ x y = y * q₁ - x * q₂ := by rfl

/-- Determinant identity $\det M_{\mathrm{nod}}(q_1, q_2, x, y) = y q_1 - x q_2$. -/
@[simp, grind =] theorem det_localNodalMatrix (q₁ q₂ x y : R) :
    (localNodalMatrix q₁ q₂ x y).det = y * q₁ - x * q₂ := by
  rw [localNodalMatrix_def, Matrix.det_fin_two_of]
  ring

/-- First local small-resolution incidence $q_1 \xi + q_2 \eta = 0 \wedge x \xi + y \eta = 0$. -/
def IsFirstLocalSmallRes (q₁ q₂ x y ξ η : R) : Prop :=
  q₁ * ξ + q₂ * η = 0 ∧ x * ξ + y * η = 0

/-- Characterization of `IsFirstLocalSmallRes`. -/
@[grind =] theorem isFirstLocalSmallRes_iff (q₁ q₂ x y ξ η : R) :
    IsFirstLocalSmallRes q₁ q₂ x y ξ η ↔ q₁ * ξ + q₂ * η = 0 ∧ x * ξ + y * η = 0 := Iff.rfl

/-- Second local small-resolution incidence $\xi q_1 + \eta x = 0 \wedge \xi q_2 + \eta y = 0$. -/
def IsSecondLocalSmallRes (q₁ q₂ x y ξ η : R) : Prop :=
  ξ * q₁ + η * x = 0 ∧ ξ * q₂ + η * y = 0

/-- Characterization of `IsSecondLocalSmallRes`. -/
@[grind =] theorem isSecondLocalSmallRes_iff (q₁ q₂ x y ξ η : R) :
    IsSecondLocalSmallRes q₁ q₂ x y ξ η ↔ ξ * q₁ + η * x = 0 ∧ ξ * q₂ + η * y = 0 := Iff.rfl

private lemma isSecondLocalSmallRes_iff_first (q₁ q₂ x y ξ η : R) :
    IsSecondLocalSmallRes q₁ q₂ x y ξ η ↔ IsFirstLocalSmallRes q₁ x q₂ y ξ η := by
  rw [isSecondLocalSmallRes_iff, isFirstLocalSmallRes_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Global $3 \times 3$ right-kernel determinantal incidence $A v = 0$. -/
def IsRightKernelIncidence (A : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) : Prop := A.mulVec v = 0

/-- Characterization of `IsRightKernelIncidence` as `A.mulVec v = 0`. -/
@[grind =] theorem isRightKernelIncidence_iff (A : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) :
    IsRightKernelIncidence A v ↔ A.mulVec v = 0 := Iff.rfl

/-- Global $3 \times 3$ left-kernel determinantal incidence $v^T A = 0$. -/
def IsLeftKernelIncidence (A : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) : Prop := A.vecMul v = 0

/-- Characterization of `IsLeftKernelIncidence` as `A.vecMul v = 0`. -/
@[grind =] theorem isLeftKernelIncidence_iff (A : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) :
    IsLeftKernelIncidence A v ↔ A.vecMul v = 0 := Iff.rfl

/-- Segre plane-cubic polynomial $f_{\mathrm{Seg}}(l, m, A_0, B_0) := l A_0 - m B_0$. -/
def segrePlaneCubic (l m A₀ B₀ : R) : R := l * A₀ - m * B₀

/-- Evaluation formula for `segrePlaneCubic`. -/
@[grind =] theorem segrePlaneCubic_apply (l m A₀ B₀ : R) :
    segrePlaneCubic l m A₀ B₀ = l * A₀ - m * B₀ := by rfl

/-- Segre unprojection incidence $x_5 l - B_0 = 0 \wedge x_5 m - A_0 = 0$. -/
def IsSegreUnprojection (l m A₀ B₀ x₅ : R) : Prop := x₅ * l - B₀ = 0 ∧ x₅ * m - A₀ = 0

/-- Characterization of `IsSegreUnprojection`. -/
@[grind =] theorem isSegreUnprojection_iff (l m A₀ B₀ x₅ : R) :
    IsSegreUnprojection l m A₀ B₀ x₅ ↔ x₅ * l - B₀ = 0 ∧ x₅ * m - A₀ = 0 := Iff.rfl

/-- Over any commutative ring $R$, if $A_{0, 0} = 0$, then
$\det A \in (A_{0, 1}, A_{0, 2}) \cap (A_{1, 0}, A_{2, 0})$. -/
theorem det_mem_inf_span_of_apply_zero_zero_eq_zero {A : Matrix (Fin 3) (Fin 3) R}
    (h00 : A 0 0 = 0) :
    A.det ∈ Ideal.span {A 0 1, A 0 2} ⊓ Ideal.span {A 1 0, A 2 0} := by
  rw [Submodule.mem_inf, Ideal.mem_span_pair, Ideal.mem_span_pair]
  refine ⟨⟨-(A 1 0 * A 2 2 - A 1 2 * A 2 0), A 1 0 * A 2 1 - A 1 1 * A 2 0, ?_⟩,
    ⟨-A 0 1 * A 2 2 + A 0 2 * A 2 1, A 0 1 * A 1 2 - A 0 2 * A 1 1, ?_⟩⟩ <;>
    (rw [Matrix.det_fin_three, h00]; ring)

/-- **Segre syzygy.** Over any commutative ring $R$,
$l (x_5 m - A_0) - m (x_5 l - B_0) = -(l A_0 - m B_0)$. -/
theorem segre_syzygy (l m A₀ B₀ x₅ : R) :
    l * (x₅ * m - A₀) - m * (x₅ * l - B₀) = -(l * A₀ - m * B₀) := by ring

/-- Any solution of Segre's unprojection equations annihilates $l A_0 - m B_0$. -/
theorem segrePlaneCubic_eq_zero_of_isSegreUnprojection {l m A₀ B₀ x₅ : R}
    (h : IsSegreUnprojection l m A₀ B₀ x₅) : segrePlaneCubic l m A₀ B₀ = 0 := by
  rw [segrePlaneCubic_apply]
  have hsyz := segre_syzygy l m A₀ B₀ x₅
  rw [h.1, h.2, mul_zero, mul_zero, sub_zero, eq_comm, neg_eq_zero] at hsyz
  exact hsyz

/-- In the chart $(\xi, \eta) = (1, -x_5)$, the second local small-resolution incidence for
$(A_0, B_0, m, l, 1, -x_5)$ is equivalent to Segre's unprojection equations. -/
@[grind =] theorem isSecondLocalSmallRes_chart_iff (l m A₀ B₀ x₅ : R) :
    IsSecondLocalSmallRes A₀ B₀ m l 1 (-x₅) ↔ IsSegreUnprojection l m A₀ B₀ x₅ := by
  rw [isSecondLocalSmallRes_iff, isSegreUnprojection_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination -h2, by linear_combination -h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linear_combination -h2, by linear_combination -h1⟩⟩

end CommRingDefs

section IsDomainProps

variable {R : Type u} [CommRing R] [IsDomain R]

/-- Over an integral domain $R$, any solution of the first local small-resolution incidence with
$(\xi, \eta) \neq (0, 0)$ satisfies $y q_1 - x q_2 = 0$. -/
theorem localNodalCubic_eq_zero_of_isFirstLocalSmallRes {q₁ q₂ x y ξ η : R}
    (h : IsFirstLocalSmallRes q₁ q₂ x y ξ η) (hne : ξ ≠ 0 ∨ η ≠ 0) :
    y * q₁ - x * q₂ = 0 := by
  rcases hne with hξ | hη
  · have h1 : (y * q₁ - x * q₂) * ξ = 0 := by linear_combination y * h.1 - q₂ * h.2
    exact (mul_eq_zero.mp h1).resolve_right hξ
  · have h2 : (y * q₁ - x * q₂) * η = 0 := by linear_combination q₁ * h.2 - x * h.1
    exact (mul_eq_zero.mp h2).resolve_right hη

/-- Over an integral domain $R$, any solution of the second local small-resolution incidence with
$(\xi, \eta) \neq (0, 0)$ satisfies $y q_1 - x q_2 = 0$. -/
theorem localNodalCubic_eq_zero_of_isSecondLocalSmallRes {q₁ q₂ x y ξ η : R}
    (h : IsSecondLocalSmallRes q₁ q₂ x y ξ η) (hne : ξ ≠ 0 ∨ η ≠ 0) :
    y * q₁ - x * q₂ = 0 := by
  have h' := localNodalCubic_eq_zero_of_isFirstLocalSmallRes
    ((isSecondLocalSmallRes_iff_first q₁ q₂ x y ξ η).mp h) hne
  linear_combination h'

/-- Over an integral domain $R$, when $(q_1, q_2, x, y) \neq (0, 0, 0, 0)$, any two solutions of the
first local small-resolution incidence satisfy $\xi_1 \eta_2 - \eta_1 \xi_2 = 0$. -/
theorem proportional_of_isFirstLocalSmallRes {q₁ q₂ x y ξ₁ η₁ ξ₂ η₂ : R}
    (hnot0 : ¬ (q₁ = 0 ∧ q₂ = 0 ∧ x = 0 ∧ y = 0))
    (h₁ : IsFirstLocalSmallRes q₁ q₂ x y ξ₁ η₁) (h₂ : IsFirstLocalSmallRes q₁ q₂ x y ξ₂ η₂) :
    ξ₁ * η₂ - η₁ * ξ₂ = 0 := by
  by_cases hq₁ : q₁ ≠ 0
  · have hmul : q₁ * (ξ₁ * η₂ - η₁ * ξ₂) = 0 := by linear_combination η₂ * h₁.1 - η₁ * h₂.1
    exact (mul_eq_zero.mp hmul).resolve_left hq₁
  · push Not at hq₁
    by_cases hq₂ : q₂ ≠ 0
    · have hmul : q₂ * (ξ₁ * η₂ - η₁ * ξ₂) = 0 := by linear_combination ξ₁ * h₂.1 - ξ₂ * h₁.1
      exact (mul_eq_zero.mp hmul).resolve_left hq₂
    · push Not at hq₂
      by_cases hx : x ≠ 0
      · have hmul : x * (ξ₁ * η₂ - η₁ * ξ₂) = 0 := by linear_combination η₂ * h₁.2 - η₁ * h₂.2
        exact (mul_eq_zero.mp hmul).resolve_left hx
      · push Not at hx
        have hy : y ≠ 0 := fun hy ↦ hnot0 ⟨hq₁, hq₂, hx, hy⟩
        have hmul : y * (ξ₁ * η₂ - η₁ * ξ₂) = 0 := by linear_combination ξ₁ * h₂.2 - ξ₂ * h₁.2
        exact (mul_eq_zero.mp hmul).resolve_left hy

/-- Over an integral domain $R$, when $(q_1, q_2, x, y) \neq (0, 0, 0, 0)$, any two solutions of the
second local small-resolution incidence satisfy $\xi_1 \eta_2 - \eta_1 \xi_2 = 0$. -/
theorem proportional_of_isSecondLocalSmallRes {q₁ q₂ x y ξ₁ η₁ ξ₂ η₂ : R}
    (hnot0 : ¬ (q₁ = 0 ∧ q₂ = 0 ∧ x = 0 ∧ y = 0))
    (h₁ : IsSecondLocalSmallRes q₁ q₂ x y ξ₁ η₁) (h₂ : IsSecondLocalSmallRes q₁ q₂ x y ξ₂ η₂) :
    ξ₁ * η₂ - η₁ * ξ₂ = 0 :=
  proportional_of_isFirstLocalSmallRes
    (fun ⟨hq₁, hx, hq₂, hy⟩ ↦ hnot0 ⟨hq₁, hq₂, hx, hy⟩)
    ((isSecondLocalSmallRes_iff_first q₁ q₂ x y ξ₁ η₁).mp h₁)
    ((isSecondLocalSmallRes_iff_first q₁ q₂ x y ξ₂ η₂).mp h₂)

/-- Over an integral domain $R$, if $A v = 0$ with $v_i \neq 0$ for some $i$, then $\det A = 0$. -/
theorem det_eq_zero_of_isRightKernelIncidence {A : Matrix (Fin 3) (Fin 3) R} {v : Fin 3 → R}
    (hAv : IsRightKernelIncidence A v) (hv : ∃ i, v i ≠ 0) : A.det = 0 := by
  obtain ⟨i, hvi⟩ := hv
  have hadj : (A.det • (1 : Matrix (Fin 3) (Fin 3) R)).mulVec v = 0 := by
    rw [← adjugate_mul, ← mulVec_mulVec, hAv, mulVec_zero]
  have hi : A.det * v i = 0 := by
    simpa only [smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hadj i
  exact (mul_eq_zero.mp hi).resolve_right hvi

/-- Over an integral domain $R$, if $v^T A = 0$ with $v_i \neq 0$ for some $i$, then
$\det A = 0$. -/
theorem det_eq_zero_of_isLeftKernelIncidence {A : Matrix (Fin 3) (Fin 3) R} {v : Fin 3 → R}
    (hvA : IsLeftKernelIncidence A v) (hv : ∃ i, v i ≠ 0) : A.det = 0 := by
  rw [← det_transpose]
  refine det_eq_zero_of_isRightKernelIncidence ?_ hv
  rwa [isRightKernelIncidence_iff, mulVec_transpose]

end IsDomainProps

section IntWitnesses

/-- Integer witness matrix
$A_1 = \begin{pmatrix} 1 & -1 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix}$ for $3 \times 3$ kernel
incidences. -/
@[expose] def kernelWitnessMatrixInt : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, -1, 0], ![0, 0, 1], ![0, 0, 0]]

/-- Positive witness $(1, -1, 1, -1, 1, 1)$ over $\mathbb{Z}$ for `IsFirstLocalSmallRes`. -/
theorem isFirstLocalSmallRes_int_pos : IsFirstLocalSmallRes (1 : ℤ) (-1) 1 (-1) 1 1 := by
  rw [isFirstLocalSmallRes_iff]
  decide

/-- Negative witness $(1, 0, 1, 0, 1, 0)$ over $\mathbb{Z}$ for `IsFirstLocalSmallRes`. -/
theorem not_isFirstLocalSmallRes_int_neg : ¬ IsFirstLocalSmallRes (1 : ℤ) 0 1 0 1 0 := by
  rw [isFirstLocalSmallRes_iff]
  decide

/-- Positive witness $(1, 1, -1, -1, 1, 1)$ over $\mathbb{Z}$ for `IsSecondLocalSmallRes`. -/
theorem isSecondLocalSmallRes_int_pos : IsSecondLocalSmallRes (1 : ℤ) 1 (-1) (-1) 1 1 := by
  rw [isSecondLocalSmallRes_iff]
  decide

/-- Negative witness $(1, 0, 0, 1, 1, 0)$ over $\mathbb{Z}$ for `IsSecondLocalSmallRes`. -/
theorem not_isSecondLocalSmallRes_int_neg : ¬ IsSecondLocalSmallRes (1 : ℤ) 0 0 1 1 0 := by
  rw [isSecondLocalSmallRes_iff]
  decide

/-- Positive witness $(A_1, (1, 1, 0))$ over $\mathbb{Z}$ for `IsRightKernelIncidence`. -/
theorem isRightKernelIncidence_int_pos :
    IsRightKernelIncidence kernelWitnessMatrixInt ![1, 1, 0] := by
  rw [isRightKernelIncidence_iff]
  ext i
  fin_cases i <;> simp [kernelWitnessMatrixInt, mulVec, dotProduct, Fin.sum_univ_three]

/-- Negative witness $(I_3, (1, 0, 0))$ over $\mathbb{Z}$ for `IsRightKernelIncidence`. -/
theorem not_isRightKernelIncidence_int_neg :
    ¬ IsRightKernelIncidence (1 : Matrix (Fin 3) (Fin 3) ℤ) ![1, 0, 0] := by
  rw [isRightKernelIncidence_iff, one_mulVec]
  exact fun h ↦ absurd (congrFun h 0) (by decide)

/-- Positive witness $(A_1^T, (1, 1, 0))$ over $\mathbb{Z}$ for `IsLeftKernelIncidence`. -/
theorem isLeftKernelIncidence_int_pos :
    IsLeftKernelIncidence kernelWitnessMatrixIntᵀ ![1, 1, 0] := by
  rw [isLeftKernelIncidence_iff, vecMul_transpose]
  exact isRightKernelIncidence_int_pos

/-- Negative witness $(I_3, (1, 0, 0))$ over $\mathbb{Z}$ for `IsLeftKernelIncidence`. -/
theorem not_isLeftKernelIncidence_int_neg :
    ¬ IsLeftKernelIncidence (1 : Matrix (Fin 3) (Fin 3) ℤ) ![1, 0, 0] := by
  rw [isLeftKernelIncidence_iff, vecMul_one]
  exact fun h ↦ absurd (congrFun h 0) (by decide)

/-- Positive witness $(1, 1, 2, 2, 2)$ over $\mathbb{Z}$ for `IsSegreUnprojection`. -/
theorem isSegreUnprojection_int_pos : IsSegreUnprojection (1 : ℤ) 1 2 2 2 := by
  rw [isSegreUnprojection_iff]
  decide

/-- Negative witness $(1, 0, 0, 0, 1)$ over $\mathbb{Z}$ for `IsSegreUnprojection`. -/
theorem not_isSegreUnprojection_int_neg : ¬ IsSegreUnprojection (1 : ℤ) 0 0 0 1 := by
  rw [isSegreUnprojection_iff]
  decide

end IntWitnesses

end DeterminantalSmallResolutions

section SegreUnprojectionSchemes

section OverCommRing

variable (R : Type u) [CommRing R]

/-- The plane-cubic ideal $I_{\mathrm{cub}} := (X_0 X_2 - X_1 X_3) \trianglelefteq
R[X_0, X_1, X_2, X_3]$. -/
@[expose] noncomputable def segreCubicIdeal : Ideal (MvPolynomial (Fin 4) R) :=
  Ideal.span {X 0 * X 2 - X 1 * X 3}

/-- Definitional unfolding of `segreCubicIdeal R`. -/
theorem segreCubicIdeal_def : segreCubicIdeal R = Ideal.span {X 0 * X 2 - X 1 * X 3} := rfl

/-- The plane ideal $I_{\mathrm{pl}} := (X_0, X_1) \trianglelefteq R[X_0, X_1, X_2, X_3]$. -/
@[expose] noncomputable def segrePlaneIdeal : Ideal (MvPolynomial (Fin 4) R) :=
  Ideal.span {X 0, X 1}

/-- Definitional unfolding of `segrePlaneIdeal R`. -/
theorem segrePlaneIdeal_def : segrePlaneIdeal R = Ideal.span {X 0, X 1} := rfl

/-- Inclusion $I_{\mathrm{cub}} \le I_{\mathrm{pl}}$ witnessing that the cubic contains the plane
$X_0 = X_1 = 0$. -/
theorem segreCubicIdeal_le_segrePlaneIdeal : segreCubicIdeal R ≤ segrePlaneIdeal R := by
  rw [segreCubicIdeal_def, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
    segrePlaneIdeal_def, Ideal.mem_span_pair]
  exact ⟨X 2, -X 3, by ring⟩

/-- Coordinate $R$-algebra $R[X_0, X_1, X_2, X_3] / I_{\mathrm{cub}}$ of the plane-cubic scheme. -/
noncomputable abbrev segreCubicAlgebra : Type u := MvPolynomial (Fin 4) R ⧸ segreCubicIdeal R

/-- Affine plane-cubic scheme $Y_{\mathrm{Seg}, R} := \mathrm{Spec}(R[X_0, \dots, X_3] /
I_{\mathrm{cub}})$. -/
@[expose] noncomputable def segreCubicScheme : Scheme.{u} := Spec (.of (segreCubicAlgebra R))

/-- Definitional unfolding of `segreCubicScheme R`. -/
theorem segreCubicScheme_def : segreCubicScheme R = Spec (.of (segreCubicAlgebra R)) := rfl

/-- The affine plane-cubic scheme `segreCubicScheme R` is affine. -/
instance instIsAffineSegreCubicScheme : IsAffine (segreCubicScheme R) :=
  inferInstanceAs (IsAffine (Spec (.of (segreCubicAlgebra R))))

/-- Canonical $\mathrm{Spec}(R)$-scheme structure on `segreCubicScheme R`. -/
noncomputable instance instOverSegreCubicScheme :
    (segreCubicScheme R).Over (Spec (.of R)) where
  hom := Spec.map (CommRingCat.ofHom (algebraMap R (segreCubicAlgebra R)))

/-- Closed plane subscheme $E_R := \mathrm{Spec}(R[X_0, \dots, X_3] / I_{\mathrm{pl}})$. -/
@[expose] noncomputable def segrePlaneScheme : Scheme.{u} :=
  Spec (.of (MvPolynomial (Fin 4) R ⧸ segrePlaneIdeal R))

/-- Definitional unfolding of `segrePlaneScheme R`. -/
theorem segrePlaneScheme_def :
    segrePlaneScheme R = Spec (.of (MvPolynomial (Fin 4) R ⧸ segrePlaneIdeal R)) := rfl

/-- The closed plane subscheme `segrePlaneScheme R` is affine. -/
instance instIsAffineSegrePlaneScheme : IsAffine (segrePlaneScheme R) :=
  inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin 4) R ⧸ segrePlaneIdeal R))))

/-- Canonical closed immersion morphism $E_R \hookrightarrow Y_{\mathrm{Seg}, R}$. -/
noncomputable def segrePlaneImmersion : segrePlaneScheme R ⟶ segreCubicScheme R :=
  Spec.map (CommRingCat.ofHom
    (Ideal.quotientMap (segrePlaneIdeal R) (RingHom.id _) (segreCubicIdeal_le_segrePlaneIdeal R)))

/-- Definitional unfolding of `segrePlaneImmersion R`. -/
theorem segrePlaneImmersion_def :
    segrePlaneImmersion R =
      Spec.map (CommRingCat.ofHom
        (Ideal.quotientMap (segrePlaneIdeal R) (RingHom.id _)
          (segreCubicIdeal_le_segrePlaneIdeal R))) := by rfl

/-- Unconditionally over every commutative ring $R$, $E_R \hookrightarrow Y_{\mathrm{Seg}, R}$ is a
closed immersion. -/
instance instIsClosedImmersionSegrePlaneImmersion :
    IsClosedImmersion (segrePlaneImmersion R) :=
  IsClosedImmersion.spec_of_surjective _ fun y ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ p,
      Ideal.quotientMap_mk (I := segrePlaneIdeal R) (J := segreCubicIdeal R)
        (f := RingHom.id _) (H := segreCubicIdeal_le_segrePlaneIdeal R)⟩

/-- The Segre unprojection ideal $I_{\mathrm{unp}} := (X_4 X_0 - X_3,\, X_4 X_1 - X_2)$ in
$R[X_0, \dots, X_4]$. -/
@[expose] noncomputable def segreUnprojIdeal : Ideal (MvPolynomial (Fin 5) R) :=
  Ideal.span {X 4 * X 0 - X 3, X 4 * X 1 - X 2}

/-- Definitional unfolding of `segreUnprojIdeal R`. -/
theorem segreUnprojIdeal_def :
    segreUnprojIdeal R = Ideal.span {X 4 * X 0 - X 3, X 4 * X 1 - X 2} := rfl

/-- Coordinate $R$-algebra $R[X_0, \dots, X_4] / I_{\mathrm{unp}}$ of the Segre unprojection. -/
noncomputable abbrev segreUnprojAlgebra : Type u := MvPolynomial (Fin 5) R ⧸ segreUnprojIdeal R

/-- Segre unprojection scheme $X_{\mathrm{Seg}, R} := \mathrm{Spec}(R[X_0, \dots, X_4] /
I_{\mathrm{unp}})$. -/
@[expose] noncomputable def segreUnprojScheme : Scheme.{u} := Spec (.of (segreUnprojAlgebra R))

/-- Definitional unfolding of `segreUnprojScheme R`. -/
theorem segreUnprojScheme_def : segreUnprojScheme R = Spec (.of (segreUnprojAlgebra R)) := rfl

/-- The Segre unprojection scheme `segreUnprojScheme R` is affine. -/
instance instIsAffineSegreUnprojScheme : IsAffine (segreUnprojScheme R) :=
  inferInstanceAs (IsAffine (Spec (.of (segreUnprojAlgebra R))))

/-- Canonical $\mathrm{Spec}(R)$-scheme structure on `segreUnprojScheme R`. -/
noncomputable instance instOverSegreUnprojScheme :
    (segreUnprojScheme R).Over (Spec (.of R)) where
  hom := Spec.map (CommRingCat.ofHom (algebraMap R (segreUnprojAlgebra R)))

/-- Induced pullback $R$-algebra homomorphism $R[X_0, \dots, X_3] / I_{\mathrm{cub}} \to
R[X_0, \dots, X_4] / I_{\mathrm{unp}}$. -/
noncomputable def segrePullbackAlgHom :
    segreCubicAlgebra R →ₐ[R] segreUnprojAlgebra R :=
  Ideal.Quotient.liftₐ (segreCubicIdeal R)
    ((Ideal.Quotient.mkₐ R (segreUnprojIdeal R)).comp
      (MvPolynomial.rename (Fin.castLE (by decide : 4 ≤ 5))))
    (fun p hp ↦ by
      rw [segreCubicIdeal_def, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp only [AlgHom.comp_apply, map_mul, map_sub, rename_X]
      have hmem : (X 0 : MvPolynomial (Fin 5) R) * X 2 - X 1 * X 3 ∈ segreUnprojIdeal R := by
        rw [segreUnprojIdeal_def, Ideal.mem_span_pair]
        exact ⟨X 1, -X 0, by ring⟩
      have hcast : (X (Fin.castLE (by decide : 4 ≤ 5) 0) : MvPolynomial (Fin 5) R) *
            X (Fin.castLE (by decide : 4 ≤ 5) 2) -
          X (Fin.castLE (by decide : 4 ≤ 5) 1) * X (Fin.castLE (by decide : 4 ≤ 5) 3) =
          X 0 * X 2 - X 1 * X 3 := rfl
      rw [← map_mul (Ideal.Quotient.mkₐ R (segreUnprojIdeal R)),
        ← map_mul (Ideal.Quotient.mkₐ R (segreUnprojIdeal R)),
        ← map_sub (Ideal.Quotient.mkₐ R (segreUnprojIdeal R)), hcast,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul])

/-- Action of `segrePullbackAlgHom R` on the coordinate generators $[X_i]$ ($0 \le i < 4$). -/
@[simp, grind =] theorem segrePullbackAlgHom_mk_X (i : Fin 4) :
    segrePullbackAlgHom R (Ideal.Quotient.mk (segreCubicIdeal R) (X i)) =
      Ideal.Quotient.mk (segreUnprojIdeal R) (X (Fin.castLE (by decide : 4 ≤ 5) i)) := by
  have h : segrePullbackAlgHom R (Ideal.Quotient.mk (segreCubicIdeal R) (X i)) =
      ((Ideal.Quotient.mkₐ R (segreUnprojIdeal R)).comp
        (MvPolynomial.rename (Fin.castLE (by decide : 4 ≤ 5)))) (X i) := rfl
  rw [h, AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk]

/-- Segre unprojection morphism $\pi_{\mathrm{Seg}, R} : X_{\mathrm{Seg}, R} \to
Y_{\mathrm{Seg}, R}$ over $\mathrm{Spec}(R)$. -/
noncomputable def segreUnprojHom : segreUnprojScheme R ⟶ segreCubicScheme R :=
  Spec.map (CommRingCat.ofHom (segrePullbackAlgHom R).toRingHom)

/-- Definitional unfolding of `segreUnprojHom R`. -/
theorem segreUnprojHom_def :
    segreUnprojHom R = Spec.map (CommRingCat.ofHom (segrePullbackAlgHom R).toRingHom) := by rfl

/-- `segreUnprojHom R` is a morphism over $\mathrm{Spec}(R)$. -/
instance instIsOverSegreUnprojHom : (segreUnprojHom R).IsOver (Spec (.of R)) where
  comp_over := by
    change Spec.map (CommRingCat.ofHom (segrePullbackAlgHom R).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (segreCubicAlgebra R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (segreUnprojAlgebra R)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    ext r
    exact (segrePullbackAlgHom R).commutes r

private noncomputable def segreAlphaCoords : Fin 5 → MvPolynomial (Fin 3) R
  | 0 => X 0 | 1 => X 1 | 2 => X 2 * X 1 | 3 => X 2 * X 0 | 4 => X 2

private noncomputable def segreBetaCoords : Fin 3 → segreUnprojAlgebra R
  | 0 => Ideal.Quotient.mk (segreUnprojIdeal R) (X 0)
  | 1 => Ideal.Quotient.mk (segreUnprojIdeal R) (X 1)
  | 2 => Ideal.Quotient.mk (segreUnprojIdeal R) (X 4)

private noncomputable def segreAlphaHom : segreUnprojAlgebra R →ₐ[R] MvPolynomial (Fin 3) R :=
  Ideal.Quotient.liftₐ (segreUnprojIdeal R) (MvPolynomial.aeval (segreAlphaCoords R)) fun p hp ↦ by
    rw [segreUnprojIdeal_def, Ideal.mem_span_pair] at hp
    obtain ⟨a, b, rfl⟩ := hp
    simp only [map_add, map_mul, map_sub, aeval_X, segreAlphaCoords]
    ring

private noncomputable def segreBetaHom : MvPolynomial (Fin 3) R →ₐ[R] segreUnprojAlgebra R :=
  MvPolynomial.aeval (segreBetaCoords R)

/-- Canonical elimination $R$-algebra isomorphism $\alpha_R : R[X_0, \dots, X_4] / I_{\mathrm{unp}}
\simeqₐ[R] R[Y_0, Y_1, Y_2]$ sending $([X_0], [X_1], [X_2], [X_3], [X_4]) \mapsto
(Y_0, Y_1, Y_2 Y_1, Y_2 Y_0, Y_2)$. -/
noncomputable def segreUnprojAlgEquiv :
    segreUnprojAlgebra R ≃ₐ[R] MvPolynomial (Fin 3) R :=
  have hfwd_mk (p : MvPolynomial (Fin 5) R) :
      segreAlphaHom R (Ideal.Quotient.mk (segreUnprojIdeal R) p) =
        MvPolynomial.aeval (segreAlphaCoords R) p := rfl
  AlgEquiv.ofAlgHom (segreAlphaHom R) (segreBetaHom R)
    (MvPolynomial.algHom_ext fun i ↦ by
      change segreAlphaHom R (segreBetaHom R (X i)) = X i
      rw [segreBetaHom, aeval_X]
      fin_cases i <;> exact (hfwd_mk _).trans (by simp [segreAlphaCoords]))
    (Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun i ↦ by
      change segreBetaHom R (segreAlphaHom R (Ideal.Quotient.mk (segreUnprojIdeal R) (X i))) =
        Ideal.Quotient.mk (segreUnprojIdeal R) (X i)
      rw [hfwd_mk, aeval_X]
      fin_cases i
      · simp [segreBetaHom, segreAlphaCoords, segreBetaCoords]
      · simp [segreBetaHom, segreAlphaCoords, segreBetaCoords]
      · change segreBetaHom R (X 2 * X 1) = Ideal.Quotient.mk (segreUnprojIdeal R) (X 2)
        rw [segreBetaHom, map_mul, aeval_X, aeval_X]
        dsimp only [segreBetaCoords]
        rw [← map_mul, Ideal.Quotient.eq, segreUnprojIdeal_def, Ideal.mem_span_pair]
        exact ⟨0, 1, by ring⟩
      · change segreBetaHom R (X 2 * X 0) = Ideal.Quotient.mk (segreUnprojIdeal R) (X 3)
        rw [segreBetaHom, map_mul, aeval_X, aeval_X]
        dsimp only [segreBetaCoords]
        rw [← map_mul, Ideal.Quotient.eq, segreUnprojIdeal_def, Ideal.mem_span_pair]
        exact ⟨1, 0, by ring⟩
      · simp [segreBetaHom, segreAlphaCoords, segreBetaCoords])

/-- Image of $[X_0]$ under `segreUnprojAlgEquiv R`. -/
@[simp, grind =] theorem segreUnprojAlgEquiv_mk_X_zero :
    segreUnprojAlgEquiv R (Ideal.Quotient.mk (segreUnprojIdeal R) (X 0)) = X 0 := by
  change aeval (segreAlphaCoords R) (X 0) = X 0
  simp [segreAlphaCoords]

/-- Image of $[X_1]$ under `segreUnprojAlgEquiv R`. -/
@[simp, grind =] theorem segreUnprojAlgEquiv_mk_X_one :
    segreUnprojAlgEquiv R (Ideal.Quotient.mk (segreUnprojIdeal R) (X 1)) = X 1 := by
  change aeval (segreAlphaCoords R) (X 1) = X 1
  simp [segreAlphaCoords]

/-- Image of $[X_2]$ under `segreUnprojAlgEquiv R`. -/
@[simp, grind =] theorem segreUnprojAlgEquiv_mk_X_two :
    segreUnprojAlgEquiv R (Ideal.Quotient.mk (segreUnprojIdeal R) (X 2)) = X 2 * X 1 := by
  change aeval (segreAlphaCoords R) (X 2) = X 2 * X 1
  simp [segreAlphaCoords]

/-- Image of $[X_3]$ under `segreUnprojAlgEquiv R`. -/
@[simp, grind =] theorem segreUnprojAlgEquiv_mk_X_three :
    segreUnprojAlgEquiv R (Ideal.Quotient.mk (segreUnprojIdeal R) (X 3)) = X 2 * X 0 := by
  change aeval (segreAlphaCoords R) (X 3) = X 2 * X 0
  simp [segreAlphaCoords]

/-- Image of $[X_4]$ under `segreUnprojAlgEquiv R`. -/
@[simp, grind =] theorem segreUnprojAlgEquiv_mk_X_four :
    segreUnprojAlgEquiv R (Ideal.Quotient.mk (segreUnprojIdeal R) (X 4)) = X 2 := by
  change aeval (segreAlphaCoords R) (X 4) = X 2
  simp [segreAlphaCoords]

/-- Inverse image of $Y_0$ under `segreUnprojAlgEquiv R`. -/
@[simp, grind =] theorem segreUnprojAlgEquiv_symm_X_zero :
    (segreUnprojAlgEquiv R).symm (X 0) = Ideal.Quotient.mk (segreUnprojIdeal R) (X 0) := by
  change aeval (segreBetaCoords R) (X 0) = _
  simp [segreBetaCoords]

/-- Inverse image of $Y_1$ under `segreUnprojAlgEquiv R`. -/
@[simp, grind =] theorem segreUnprojAlgEquiv_symm_X_one :
    (segreUnprojAlgEquiv R).symm (X 1) = Ideal.Quotient.mk (segreUnprojIdeal R) (X 1) := by
  change aeval (segreBetaCoords R) (X 1) = _
  simp [segreBetaCoords]

/-- Inverse image of $Y_2$ under `segreUnprojAlgEquiv R`. -/
@[simp, grind =] theorem segreUnprojAlgEquiv_symm_X_two :
    (segreUnprojAlgEquiv R).symm (X 2) = Ideal.Quotient.mk (segreUnprojIdeal R) (X 4) := by
  change aeval (segreBetaCoords R) (X 2) = _
  simp [segreBetaCoords]

/-- Composite $R$-algebra homomorphism $\theta_R := \alpha_R \circ \pi_{\mathrm{Seg}, R}^* :
R[X_0, \dots, X_3] / I_{\mathrm{cub}} \to R[Y_0, Y_1, Y_2]$. -/
noncomputable def segreTheta : segreCubicAlgebra R →ₐ[R] MvPolynomial (Fin 3) R :=
  (segreUnprojAlgEquiv R).toAlgHom.comp (segrePullbackAlgHom R)

/-- Definitional unfolding of `segreTheta R`. -/
theorem segreTheta_def :
    segreTheta R = (segreUnprojAlgEquiv R).toAlgHom.comp (segrePullbackAlgHom R) := by rfl

/-- Image of $[X_0]$ under `segreTheta R`. -/
@[simp, grind =] theorem segreTheta_mk_X_zero :
    segreTheta R (Ideal.Quotient.mk (segreCubicIdeal R) (X 0)) = X 0 := by
  simp [segreTheta_def]

/-- Image of $[X_1]$ under `segreTheta R`. -/
@[simp, grind =] theorem segreTheta_mk_X_one :
    segreTheta R (Ideal.Quotient.mk (segreCubicIdeal R) (X 1)) = X 1 := by
  simp [segreTheta_def]

/-- Image of $[X_2]$ under `segreTheta R`. -/
@[simp, grind =] theorem segreTheta_mk_X_two :
    segreTheta R (Ideal.Quotient.mk (segreCubicIdeal R) (X 2)) = X 2 * X 1 := by
  simp [segreTheta_def]

/-- Image of $[X_3]$ under `segreTheta R`. -/
@[simp, grind =] theorem segreTheta_mk_X_three :
    segreTheta R (Ideal.Quotient.mk (segreCubicIdeal R) (X 3)) = X 2 * X 0 := by
  simp [segreTheta_def]

/-- Explicit monomial values for the $R$-linear left inverse $\psi_R$ of $\theta_R$. -/
@[expose] noncomputable def segrePsiMonomial (e : Fin 3 →₀ ℕ) : segreCubicAlgebra R :=
  if e 0 + e 1 < e 2 then 0
  else if e 1 ≤ e 2 then
    Ideal.Quotient.mk (segreCubicIdeal R)
      (X 0 ^ (e 0 + e 1 - e 2) * X 2 ^ e 1 * X 3 ^ (e 2 - e 1))
  else
    Ideal.Quotient.mk (segreCubicIdeal R)
      (X 0 ^ e 0 * X 1 ^ (e 1 - e 2) * X 2 ^ e 2)

/-- Explicit $R$-linear map $\psi_R : R[Y_0, Y_1, Y_2] \to R[X_0, \dots, X_3] / I_{\mathrm{cub}}$
defined on the monomial basis by `segrePsiMonomial`. -/
noncomputable def segrePsi : MvPolynomial (Fin 3) R →ₗ[R] segreCubicAlgebra R :=
  (MvPolynomial.basisMonomials (Fin 3) R).constr R (segrePsiMonomial R)

/-- Evaluation of `segrePsi R` on a unit-coefficient monomial `monomial e 1`. -/
@[simp] theorem segrePsi_monomial_one (e : Fin 3 →₀ ℕ) :
    segrePsi R (monomial e 1) = segrePsiMonomial R e := by
  have hb : MvPolynomial.basisMonomials (Fin 3) R e = monomial e 1 := by
    rw [MvPolynomial.coe_basisMonomials]
  rw [← hb, segrePsi, Module.Basis.constr_basis]

private lemma segrePsi_segreTheta_monomial_one (d : Fin 4 →₀ ℕ) :
    segrePsi R (segreTheta R (Ideal.Quotient.mk (segreCubicIdeal R) (monomial d 1))) =
      Ideal.Quotient.mk (segreCubicIdeal R) (monomial d 1) := by
  -- Step 1: Rewrite `[monomial d 1]` as `[X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 * X 3 ^ d 3]`
  -- and compute its image under `segreTheta R`.
  have hmon : monomial d (1 : R) = X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 * X 3 ^ d 3 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)
      _ (fun _ _ ↦ pow_zero _), Fin.prod_univ_four]
  rw [hmon]
  let exp : Fin 3 →₀ ℕ :=
    Finsupp.single 0 (d 0 + d 3) + Finsupp.single 1 (d 1 + d 2) + Finsupp.single 2 (d 2 + d 3)
  have hexp0 : exp 0 = d 0 + d 3 := by simp [exp]
  have hexp1 : exp 1 = d 1 + d 2 := by simp [exp]
  have hexp2 : exp 2 = d 2 + d 3 := by simp [exp]
  have htheta : segreTheta R (Ideal.Quotient.mk (segreCubicIdeal R)
      (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 * X 3 ^ d 3)) = monomial exp 1 := by
    simp only [map_mul, map_pow, segreTheta_mk_X_zero, segreTheta_mk_X_one, segreTheta_mk_X_two,
      segreTheta_mk_X_three]
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)
      _ (fun _ _ ↦ pow_zero _), Fin.prod_univ_three, hexp0, hexp1, hexp2]
    ring
  rw [htheta, segrePsi_monomial_one]
  dsimp only [segrePsiMonomial]
  rw [hexp0, hexp1, hexp2]
  have hnotlt : ¬ (d 0 + d 3 + (d 1 + d 2) < d 2 + d 3) := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotlt]
  have hrel : Ideal.Quotient.mk (segreCubicIdeal R) (X 1 * X 3) =
      Ideal.Quotient.mk (segreCubicIdeal R) (X 0 * X 2) := by
    symm
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  -- Step 2: Match `[M]` via the cubic syzygy `[X 1 * X 3] = [X 0 * X 2]` in both exponent regimes.
  by_cases hle : d 1 + d 2 ≤ d 2 + d 3
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    have hsub1 : d 0 + d 3 + (d 1 + d 2) - (d 2 + d 3) = d 0 + d 1 := by omega
    have hsub2 : d 2 + d 3 - (d 1 + d 2) = d 3 - d 1 := by omega
    have hd13 : d 3 = d 1 + (d 3 - d 1) := by omega
    rw [hsub1, hsub2]
    calc Ideal.Quotient.mk (segreCubicIdeal R)
          (X 0 ^ (d 0 + d 1) * X 2 ^ (d 1 + d 2) * X 3 ^ (d 3 - d 1))
      _ = Ideal.Quotient.mk (segreCubicIdeal R) (X 0 ^ d 0 * X 2 ^ d 2 * X 3 ^ (d 3 - d 1)) *
          (Ideal.Quotient.mk (segreCubicIdeal R) (X 0 * X 2)) ^ d 1 := by
        simp only [← map_pow, ← map_mul]
        congr 1
        ring
      _ = Ideal.Quotient.mk (segreCubicIdeal R) (X 0 ^ d 0 * X 2 ^ d 2 * X 3 ^ (d 3 - d 1)) *
          (Ideal.Quotient.mk (segreCubicIdeal R) (X 1 * X 3)) ^ d 1 := by rw [hrel]
      _ = Ideal.Quotient.mk (segreCubicIdeal R)
          (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 * X 3 ^ d 3) := by
        simp only [← map_pow, ← map_mul]
        congr 1
        have hpow : (X 3 : MvPolynomial (Fin 4) R) ^ d 3 =
            X 3 ^ d 1 * X 3 ^ (d 3 - d 1) := by rw [← pow_add, ← hd13]
        rw [hpow]
        ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    have hsub : d 1 + d 2 - (d 2 + d 3) = d 1 - d 3 := by omega
    have hd31 : d 1 = (d 1 - d 3) + d 3 := by omega
    rw [hsub]
    calc Ideal.Quotient.mk (segreCubicIdeal R)
          (X 0 ^ (d 0 + d 3) * X 1 ^ (d 1 - d 3) * X 2 ^ (d 2 + d 3))
      _ = Ideal.Quotient.mk (segreCubicIdeal R) (X 0 ^ d 0 * X 1 ^ (d 1 - d 3) * X 2 ^ d 2) *
          (Ideal.Quotient.mk (segreCubicIdeal R) (X 0 * X 2)) ^ d 3 := by
        simp only [← map_pow, ← map_mul]
        congr 1
        ring
      _ = Ideal.Quotient.mk (segreCubicIdeal R) (X 0 ^ d 0 * X 1 ^ (d 1 - d 3) * X 2 ^ d 2) *
          (Ideal.Quotient.mk (segreCubicIdeal R) (X 1 * X 3)) ^ d 3 := by rw [hrel]
      _ = Ideal.Quotient.mk (segreCubicIdeal R)
          (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 * X 3 ^ d 3) := by
        simp only [← map_pow, ← map_mul]
        congr 1
        have hpow : (X 1 : MvPolynomial (Fin 4) R) ^ d 1 =
            X 1 ^ (d 1 - d 3) * X 1 ^ d 3 := by rw [← pow_add, ← hd31]
        rw [hpow]
        ring

/-- $\psi_R$ is an explicit $R$-linear left inverse to $\theta_R$:
$\psi_R \circ \theta_R = \mathrm{id}$. -/
theorem segrePsi_comp_segreTheta :
    (segrePsi R).comp (segreTheta R).toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    have hmk : Ideal.Quotient.mk (segreCubicIdeal R) (monomial d c) =
        c • Ideal.Quotient.mk (segreCubicIdeal R) (monomial d 1) := by
      have hc : monomial d c = c • monomial d (1 : R) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hc, ← Ideal.Quotient.mkₐ_eq_mk R, map_smul]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply]
    rw [hmk, map_smul, map_smul, segrePsi_segreTheta_monomial_one]
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]

/-- Unconditionally over every commutative ring $R$, $\theta_R$ is injective. -/
theorem segreTheta_injective : Function.Injective (segreTheta R) := fun x y hxy ↦ by
  have h := congrArg (segrePsi R) hxy
  have hx := LinearMap.congr_fun (segrePsi_comp_segreTheta R) x
  have hy := LinearMap.congr_fun (segrePsi_comp_segreTheta R) y
  exact hx.symm.trans (h.trans hy)

/-- Over any integral domain $R$, $R[X_0, \dots, X_3] / I_{\mathrm{cub}}$ is an integral domain. -/
instance instIsDomainSegreCubicQuotient [IsDomain R] : IsDomain (segreCubicAlgebra R) :=
  Function.Injective.isDomain (segreTheta R).toRingHom (segreTheta_injective R)

/-- Over any integral domain $R$, the plane-cubic scheme $Y_{\mathrm{Seg}, R}$ is integral. -/
instance instIsIntegralSegreCubicScheme [IsDomain R] : IsIntegral (segreCubicScheme R) :=
  inferInstanceAs (IsIntegral (Spec (.of (segreCubicAlgebra R))))

private noncomputable def awayAlgEquivOfSection {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (θ : A →ₐ[R] B) (a : A) (b : B) (hab : θ a = b)
    (ψ₀ : B →ₐ[R] Localization.Away a) (hψb : ψ₀ b = algebraMap A (Localization.Away a) a)
    (hcomp1 : ∀ y : B,
      IsLocalization.Away.lift a (g := (algebraMap B (Localization.Away b)).comp θ.toRingHom)
          (by
            change IsUnit (algebraMap B (Localization.Away b) (θ a))
            rw [hab]
            exact IsLocalization.Away.algebraMap_isUnit b)
          (ψ₀ y) =
        algebraMap B (Localization.Away b) y)
    (hcomp2 : ∀ x : A, ψ₀ (θ x) = algebraMap A (Localization.Away a) x) :
    Localization.Away a ≃ₐ[R] Localization.Away b :=
  let hua : IsUnit ((algebraMap B (Localization.Away b)).comp θ.toRingHom a) := by
    change IsUnit (algebraMap B (Localization.Away b) (θ a))
    rw [hab]
    exact IsLocalization.Away.algebraMap_isUnit b
  let hub : IsUnit (ψ₀.toRingHom b) := by
    change IsUnit (ψ₀ b)
    rw [hψb]
    exact IsLocalization.Away.algebraMap_isUnit a
  let fwd : Localization.Away a →ₐ[R] Localization.Away b :=
    { toRingHom := IsLocalization.Away.lift a (g := (algebraMap B _).comp θ.toRingHom) hua
      commutes' := fun r ↦ by
        change IsLocalization.Away.lift a hua (algebraMap A _ (algebraMap R A r)) =
          algebraMap B _ (algebraMap R B r)
        rw [IsLocalization.Away.lift_eq]
        exact congrArg (algebraMap B (Localization.Away b)) (θ.commutes r) }
  let bwd : Localization.Away b →ₐ[R] Localization.Away a :=
    { toRingHom := IsLocalization.Away.lift b (g := ψ₀.toRingHom) hub
      commutes' := fun r ↦ by
        change IsLocalization.Away.lift b hub (algebraMap B _ (algebraMap R B r)) =
          algebraMap A _ (algebraMap R A r)
        rw [IsLocalization.Away.lift_eq]
        exact ψ₀.commutes r }
  AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers b) <| by
      ext y
      change fwd (bwd (algebraMap B (Localization.Away b) y)) = algebraMap B (Localization.Away b) y
      have hbwd : bwd (algebraMap B (Localization.Away b) y) = ψ₀ y :=
        IsLocalization.Away.lift_eq b hub y
      rw [hbwd]
      exact hcomp1 y)
    (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers a) <| by
      ext x
      change bwd (fwd (algebraMap A (Localization.Away a) x)) = algebraMap A (Localization.Away a) x
      have hfwd : fwd (algebraMap A (Localization.Away a) x) =
          algebraMap B (Localization.Away b) (θ x) := IsLocalization.Away.lift_eq a hua x
      have hbwd : bwd (algebraMap B (Localization.Away b) (θ x)) = ψ₀ (θ x) :=
        IsLocalization.Away.lift_eq b hub (θ x)
      rw [hfwd, hbwd, hcomp2])

private noncomputable def segreLocInvCoords :
    Fin 3 → Localization.Away (Ideal.Quotient.mk (segreCubicIdeal R) (X 1))
  | 0 => algebraMap _ _ (Ideal.Quotient.mk (segreCubicIdeal R) (X 0))
  | 1 => algebraMap _ _ (Ideal.Quotient.mk (segreCubicIdeal R) (X 1))
  | 2 => algebraMap _ _ (Ideal.Quotient.mk (segreCubicIdeal R) (X 2)) *
      IsLocalization.Away.invSelf (Ideal.Quotient.mk (segreCubicIdeal R) (X 1))

private lemma segreLocalization_rightInv (y : MvPolynomial (Fin 3) R) :
    IsLocalization.Away.lift (Ideal.Quotient.mk (segreCubicIdeal R) (X 1))
        (g := (algebraMap (MvPolynomial (Fin 3) R)
          (Localization.Away (X 1 : MvPolynomial (Fin 3) R))).comp (segreTheta R).toRingHom)
        (by
          change IsUnit (algebraMap _ _ (segreTheta R _))
          rw [segreTheta_mk_X_one]
          exact IsLocalization.Away.algebraMap_isUnit (X 1 : MvPolynomial (Fin 3) R))
        (MvPolynomial.aeval (segreLocInvCoords R) y) =
      algebraMap (MvPolynomial (Fin 3) R)
        (Localization.Away (X 1 : MvPolynomial (Fin 3) R)) y := by
  let m := Ideal.Quotient.mk (segreCubicIdeal R) (X 1)
  let L := Localization.Away m
  let S := Localization.Away (X 1 : MvPolynomial (Fin 3) R)
  let hm : segreTheta R m = X 1 := segreTheta_mk_X_one R
  let ψ₀ : MvPolynomial (Fin 3) R →ₐ[R] L := MvPolynomial.aeval (segreLocInvCoords R)
  have hua : IsUnit ((algebraMap (MvPolynomial (Fin 3) R) S).comp (segreTheta R).toRingHom m) := by
    change IsUnit (algebraMap _ S (segreTheta R m))
    rw [hm]
    exact IsLocalization.Away.algebraMap_isUnit (X 1 : MvPolynomial (Fin 3) R)
  let φ : MvPolynomial (Fin 3) R →ₐ[R] S :=
    { toRingHom := (IsLocalization.Away.lift (S := L) m
          (g := (algebraMap (MvPolynomial (Fin 3) R) S).comp (segreTheta R).toRingHom)
          hua).comp ψ₀.toRingHom
      commutes' := fun r ↦ by
        change IsLocalization.Away.lift (S := L) m hua (ψ₀ (algebraMap R _ r)) = _
        rw [ψ₀.commutes, IsScalarTower.algebraMap_apply R (segreCubicAlgebra R) L,
          IsLocalization.Away.lift_eq]
        exact (congrArg (algebraMap _ S) ((segreTheta R).commutes r)).trans
          (IsScalarTower.algebraMap_apply R (MvPolynomial (Fin 3) R) S r).symm }
  have hφ : φ = IsScalarTower.toAlgHom R (MvPolynomial (Fin 3) R) S := by
    ext i
    change IsLocalization.Away.lift (S := L) m hua (ψ₀ (X i)) = algebraMap _ S (X i)
    rw [show ψ₀ (X i) = segreLocInvCoords R i from aeval_X _ i]
    fin_cases i
    · dsimp only [Fin.zero_eta, segreLocInvCoords]
      rw [IsLocalization.Away.lift_eq]
      exact congrArg (algebraMap _ S) (segreTheta_mk_X_zero R)
    · dsimp only [Fin.mk_one, segreLocInvCoords]
      rw [IsLocalization.Away.lift_eq]
      exact congrArg (algebraMap _ S) hm
    · dsimp only [Fin.reduceFinMk, segreLocInvCoords]
      rw [map_mul, IsLocalization.Away.lift_eq]
      have hunit : IsLocalization.Away.lift (S := L) m hua (IsLocalization.Away.invSelf m) *
          algebraMap _ S (X 1 : MvPolynomial (Fin 3) R) = 1 := by
        have h1 : algebraMap (MvPolynomial (Fin 3) R) S (X 1) =
            IsLocalization.Away.lift (S := L) m hua (algebraMap _ L m) := by
          rw [IsLocalization.Away.lift_eq]
          exact congrArg (algebraMap _ S) hm.symm
        rw [h1, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
      change algebraMap _ S (segreTheta R (Ideal.Quotient.mk (segreCubicIdeal R) (X 2))) *
          IsLocalization.Away.lift (S := L) m hua (IsLocalization.Away.invSelf m) = _
      rw [segreTheta_mk_X_two, map_mul, mul_assoc, mul_comm (algebraMap _ S (X 1)), hunit, mul_one]
  exact AlgHom.congr_fun hφ y

private lemma segreLocalization_leftInv (x : segreCubicAlgebra R) :
    MvPolynomial.aeval (segreLocInvCoords R) (segreTheta R x) = algebraMap _ _ x := by
  let m := Ideal.Quotient.mk (segreCubicIdeal R) (X 1)
  let L := Localization.Away m
  let ψ₀ : MvPolynomial (Fin 3) R →ₐ[R] L := MvPolynomial.aeval (segreLocInvCoords R)
  have hcomp : ψ₀.comp (segreTheta R) = IsScalarTower.toAlgHom R (segreCubicAlgebra R) L := by
    refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i ↦ ?_)
    have hi : ∀ j : Fin 4, ψ₀ (segreTheta R (Ideal.Quotient.mk (segreCubicIdeal R) (X j))) =
        algebraMap (segreCubicAlgebra R) L (Ideal.Quotient.mk (segreCubicIdeal R) (X j)) := by
      intro j
      fin_cases j
      · dsimp only [Fin.zero_eta]
        rw [segreTheta_mk_X_zero]
        exact aeval_X (segreLocInvCoords R) 0
      · dsimp only [Fin.mk_one]
        rw [segreTheta_mk_X_one]
        exact aeval_X (segreLocInvCoords R) 1
      · dsimp only [Fin.reduceFinMk]
        rw [segreTheta_mk_X_two, map_mul,
          show ψ₀ (X 2) = segreLocInvCoords R 2 from aeval_X _ 2,
          show ψ₀ (X 1) = segreLocInvCoords R 1 from aeval_X _ 1]
        dsimp only [segreLocInvCoords]
        rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf m),
          IsLocalization.Away.mul_invSelf, mul_one]
      · dsimp only [Fin.reduceFinMk]
        rw [segreTheta_mk_X_three, map_mul,
          show ψ₀ (X 2) = segreLocInvCoords R 2 from aeval_X _ 2,
          show ψ₀ (X 0) = segreLocInvCoords R 0 from aeval_X _ 0]
        dsimp only [segreLocInvCoords]
        have hrel : Ideal.Quotient.mk (segreCubicIdeal R) (X 0) *
            Ideal.Quotient.mk (segreCubicIdeal R) (X 2) =
            m * Ideal.Quotient.mk (segreCubicIdeal R) (X 3) := by
          rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
          exact Ideal.subset_span (Set.mem_singleton _)
        calc algebraMap _ L (Ideal.Quotient.mk (segreCubicIdeal R) (X 2)) *
              IsLocalization.Away.invSelf m *
              algebraMap _ L (Ideal.Quotient.mk (segreCubicIdeal R) (X 0))
          _ = algebraMap _ L (Ideal.Quotient.mk (segreCubicIdeal R) (X 0) *
                Ideal.Quotient.mk (segreCubicIdeal R) (X 2)) *
              IsLocalization.Away.invSelf m := by rw [map_mul]; ring
          _ = algebraMap _ L (Ideal.Quotient.mk (segreCubicIdeal R) (X 3)) *
              (algebraMap _ L m * IsLocalization.Away.invSelf m) := by rw [hrel, map_mul]; ring
          _ = algebraMap _ L (Ideal.Quotient.mk (segreCubicIdeal R) (X 3)) := by
            rw [IsLocalization.Away.mul_invSelf, mul_one]
    exact hi i
  exact AlgHom.congr_fun hcomp x

/-- Principal-localization $R$-algebra isomorphism inverting $m := [X_1]$ on
$R[X_0, \dots, X_3] / I_{\mathrm{cub}}$ and $Y_1$ on $R[Y_0, Y_1, Y_2]$. -/
noncomputable def segreLocalizationAlgEquiv :
    Localization.Away (Ideal.Quotient.mk (segreCubicIdeal R) (X 1)) ≃ₐ[R]
      Localization.Away (X 1 : MvPolynomial (Fin 3) R) :=
  awayAlgEquivOfSection R (segreTheta R) (Ideal.Quotient.mk (segreCubicIdeal R) (X 1)) (X 1)
    (segreTheta_mk_X_one R) (MvPolynomial.aeval (segreLocInvCoords R))
    (aeval_X (segreLocInvCoords R) 1)
    (segreLocalization_rightInv R) (segreLocalization_leftInv R)

/-- `segreLocalizationAlgEquiv R` commutes with `segreTheta R` along the canonical `algebraMap`s. -/
@[simp, grind =] theorem segreLocalizationAlgEquiv_algebraMap (x : segreCubicAlgebra R) :
    segreLocalizationAlgEquiv R (algebraMap _ _ x) = algebraMap _ _ (segreTheta R x) := by
  have h : segreLocalizationAlgEquiv R (algebraMap _ _ x) =
      IsLocalization.Away.lift
        (S := Localization.Away (Ideal.Quotient.mk (segreCubicIdeal R) (X 1)))
        (Ideal.Quotient.mk (segreCubicIdeal R) (X 1))
        (g := (algebraMap (MvPolynomial (Fin 3) R)
          (Localization.Away (X 1 : MvPolynomial (Fin 3) R))).comp (segreTheta R).toRingHom)
        (by
          change IsUnit (algebraMap _ _ (segreTheta R _))
          rw [segreTheta_mk_X_one]
          exact IsLocalization.Away.algebraMap_isUnit _)
        (algebraMap _ _ x) := rfl
  rw [h, IsLocalization.Away.lift_eq]
  rfl

/-- Inverse action of `segreLocalizationAlgEquiv R` on images of `segreTheta R`. -/
@[simp, grind =] theorem segreLocalizationAlgEquiv_symm_algebraMap (x : segreCubicAlgebra R) :
    (segreLocalizationAlgEquiv R).symm (algebraMap _ _ (segreTheta R x)) = algebraMap _ _ x := by
  rw [← segreLocalizationAlgEquiv_algebraMap, AlgEquiv.symm_apply_apply]

end OverCommRing

section OverField

variable (K : Type u) [Field K]

/-- Explicit $K$-scheme isomorphism $X_{\mathrm{Seg}, K} \cong \mathbb{A}^3_K$ over
$\mathrm{Spec}(K)$. -/
noncomputable def segreUnprojIsoAffineThreeSpace :
    segreUnprojScheme K ≅ affineThreeSpace K :=
  (Scheme.Spec.mapIso
      ((segreUnprojAlgEquiv K).trans
        (MvPolynomial.renameEquiv K Equiv.ulift.symm)).toCommRingCatIso.op).symm ≪≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 3)) (.of K)).symm

/-- Definitional unfolding of `segreUnprojIsoAffineThreeSpace K`. -/
theorem segreUnprojIsoAffineThreeSpace_def :
    segreUnprojIsoAffineThreeSpace K =
      (Scheme.Spec.mapIso
          ((segreUnprojAlgEquiv K).trans
            (MvPolynomial.renameEquiv K Equiv.ulift.symm)).toCommRingCatIso.op).symm ≪≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 3)) (.of K)).symm := by rfl

/-- `segreUnprojIsoAffineThreeSpace K` is a morphism over $\mathrm{Spec}(K)$. -/
instance instIsOverSegreUnprojIsoHom :
    (segreUnprojIsoAffineThreeSpace K).hom.IsOver (Spec (.of K)) where
  comp_over := by
    change (Spec.map (CommRingCat.ofHom
          ((segreUnprojAlgEquiv K).trans
            (MvPolynomial.renameEquiv K Equiv.ulift.symm)).symm.toRingHom) ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 3)) (.of K)).inv) ≫
      (𝔸(ULift.{u} (Fin 3); Spec (.of K)) ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (segreUnprojAlgebra K)))
    rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    ext c
    exact ((segreUnprojAlgEquiv K).trans
      (MvPolynomial.renameEquiv K Equiv.ulift.symm)).symm.commutes c

/-- Over any field $K$, the Segre unprojection $X_{\mathrm{Seg}, K}$ is a smooth algebraic threefold
over $K$. -/
instance instIsSmoothThreefoldOverSegreUnprojScheme :
    (segreUnprojScheme K).IsSmoothThreefoldOver K :=
  (Scheme.isSmoothThreefoldOver_iff_of_iso K
    (segreUnprojIsoAffineThreeSpace K)).mpr inferInstance

private instance instIsDomainSegreUnprojAlgebra : IsDomain (segreUnprojAlgebra K) :=
  (segreUnprojAlgEquiv K).toMulEquiv.isDomain (MvPolynomial (Fin 3) K)

private lemma mk_X_one_segreCubic_ne_zero :
    Ideal.Quotient.mk (segreCubicIdeal K) (X 1) ≠ 0 := fun h ↦ by
  have hθ := congrArg (segreTheta K) h
  rw [map_zero, segreTheta_mk_X_one] at hθ
  exact MvPolynomial.X_ne_zero (R := K) (1 : Fin 3) hθ

private lemma mk_X_one_segreUnproj_ne_zero :
    segrePullbackAlgHom K (Ideal.Quotient.mk (segreCubicIdeal K) (X 1)) ≠ 0 := fun h ↦ by
  have hα := congrArg (segreUnprojAlgEquiv K) h
  rw [map_zero, segrePullbackAlgHom_mk_X] at hα
  change segreUnprojAlgEquiv K (Ideal.Quotient.mk (segreUnprojIdeal K) (X 1)) = 0 at hα
  rw [segreUnprojAlgEquiv_mk_X_one] at hα
  exact MvPolynomial.X_ne_zero (R := K) (1 : Fin 3) hα

private lemma bijective_awayMap_segrePullback :
    Function.Bijective
      (Localization.awayMap (segrePullbackAlgHom K).toRingHom
        (Ideal.Quotient.mk (segreCubicIdeal K) (X 1))) := by
  let m := Ideal.Quotient.mk (segreCubicIdeal K) (X 1)
  let m' := (segrePullbackAlgHom K).toRingHom m
  have hm' : segreUnprojAlgEquiv K m' = (X 1 : MvPolynomial (Fin 3) K) := segreTheta_mk_X_one K
  have hpow : Submonoid.map (segreUnprojAlgEquiv K).toRingEquiv.toMonoidHom
      (Submonoid.powers m') = Submonoid.powers (X 1 : MvPolynomial (Fin 3) K) := by
    rw [← hm']
    exact Submonoid.map_powers (segreUnprojAlgEquiv K).toRingEquiv m'
  let eα : Localization.Away m' ≃+* Localization.Away (X 1 : MvPolynomial (Fin 3) K) :=
    IsLocalization.ringEquivOfRingEquiv (Localization.Away m')
      (Localization.Away (X 1 : MvPolynomial (Fin 3) K)) (segreUnprojAlgEquiv K).toRingEquiv hpow
  have hcomp : eα.toRingHom.comp (Localization.awayMap (segrePullbackAlgHom K).toRingHom m) =
      (segreLocalizationAlgEquiv K).toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers m) ?_
    refine RingHom.ext fun x ↦ ?_
    change eα (Localization.awayMap (segrePullbackAlgHom K).toRingHom m
        (algebraMap (segreCubicAlgebra K) (Localization.Away m) x)) =
      segreLocalizationAlgEquiv K (algebraMap (segreCubicAlgebra K) (Localization.Away m) x)
    rw [segreLocalizationAlgEquiv_algebraMap]
    have h1 : Localization.awayMap (segrePullbackAlgHom K).toRingHom m
        (algebraMap (segreCubicAlgebra K) (Localization.Away m) x) =
        algebraMap _ _ (segrePullbackAlgHom K x) := IsLocalization.map_eq _ x
    have h2 : eα (algebraMap _ _ (segrePullbackAlgHom K x)) =
        algebraMap _ _ (segreUnprojAlgEquiv K (segrePullbackAlgHom K x)) :=
      IsLocalization.ringEquivOfRingEquiv_eq _ _
    rw [h1, h2]
    rfl
  have hbij_comp : Function.Bijective
      (⇑eα ∘ ⇑(Localization.awayMap (segrePullbackAlgHom K).toRingHom m)) := by
    change Function.Bijective
      (eα.toRingHom.comp (Localization.awayMap (segrePullbackAlgHom K).toRingHom m))
    rw [hcomp]
    exact (segreLocalizationAlgEquiv K).bijective
  exact (Function.Bijective.of_comp_iff' eα.bijective _).mp hbij_comp

private lemma isIso_specMap_restrict_basicOpen {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (r : A) (hbi : Function.Bijective (Localization.awayMap f r)) :
    IsIso (Spec.map (CommRingCat.ofHom f) ∣_ PrimeSpectrum.basicOpen r) := by
  let hIsoArrow := SpecMapRestrictBasicOpenIso (CommRingCat.ofHom f) r
  have hIsoHom : IsIso (CommRingCat.ofHom (Localization.awayMap f r)) :=
    (ConcreteCategory.isIso_iff_bijective
      (CommRingCat.ofHom (Localization.awayMap f r))).mpr hbi
  have hIsoSpec : IsIso (Spec.map (CommRingCat.ofHom (Localization.awayMap f r))) :=
    inferInstance
  exact (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff hIsoArrow |>.mpr hIsoSpec

private instance instIsIsoSegreUnprojHomRestrict :
    IsIso (segreUnprojHom K ∣_
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (segreCubicIdeal K) (X 1)) :
        (segreCubicScheme K).Opens)) :=
  isIso_specMap_restrict_basicOpen (segrePullbackAlgHom K).toRingHom
    (Ideal.Quotient.mk (segreCubicIdeal K) (X 1)) (bijective_awayMap_segrePullback K)

/-- Explicit partial isomorphism between the dense distinguished basic opens $D([X_1]) \subset
X_{\mathrm{Seg}, K}$ and $D(m) \subset Y_{\mathrm{Seg}, K}$ where $\pi_{\mathrm{Seg}, K}$ restricts
to an isomorphism. -/
noncomputable def segrePartialIso :
    (segreUnprojScheme K).PartialIso (segreCubicScheme K) where
  source := segreUnprojHom K ⁻¹ᵁ
    (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (segreCubicIdeal K) (X 1)) :
      (segreCubicScheme K).Opens)
  dense_source := by
    let U : (segreCubicScheme K).Opens :=
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk (segreCubicIdeal K) (X 1))
    have hpre : segreUnprojHom K ⁻¹ᵁ U =
        (PrimeSpectrum.basicOpen
          (segrePullbackAlgHom K (Ideal.Quotient.mk (segreCubicIdeal K) (X 1))) :
          (segreUnprojScheme K).Opens) :=
      PrimeSpectrum.comap_basicOpen (segrePullbackAlgHom K).toRingHom _
    rw [hpre]
    exact PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (mk_X_one_segreUnproj_ne_zero K))
  target := (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (segreCubicIdeal K) (X 1)) :
    (segreCubicScheme K).Opens)
  dense_target :=
    PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (mk_X_one_segreCubic_ne_zero K))
  iso := asIso (segreUnprojHom K ∣_
    (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (segreCubicIdeal K) (X 1)) :
      (segreCubicScheme K).Opens))

/-- Source distinguished basic open of `segrePartialIso K`. -/
@[simp] theorem segrePartialIso_source :
    (segrePartialIso K).source = segreUnprojHom K ⁻¹ᵁ
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (segreCubicIdeal K) (X 1)) :
        (segreCubicScheme K).Opens) := by rfl

/-- Target distinguished basic open of `segrePartialIso K`. -/
@[simp] theorem segrePartialIso_target :
    (segrePartialIso K).target =
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (segreCubicIdeal K) (X 1)) :
        (segreCubicScheme K).Opens) := by rfl

/-- `segrePartialIso K` is a partial isomorphism over $\mathrm{Spec}(K)$. -/
theorem segrePartialIso_isOver :
    (segrePartialIso K).IsOver
      (segreUnprojScheme K ↘ Spec (.of K)) (segreCubicScheme K ↘ Spec (.of K)) := by
  let U : (segreCubicScheme K).Opens :=
    PrimeSpectrum.basicOpen (Ideal.Quotient.mk (segreCubicIdeal K) (X 1))
  change (segreUnprojHom K ∣_ U) ≫ U.ι ≫ (segreCubicScheme K ↘ Spec (.of K)) =
    (segreUnprojHom K ⁻¹ᵁ U).ι ≫ (segreUnprojScheme K ↘ Spec (.of K))
  rw [morphismRestrict_ι_assoc, comp_over (segreUnprojHom K) (Spec (.of K))]

/-- **Birationality of Segre's unprojection.** Over any field $K$, $X_{\mathrm{Seg}, K}$ and
$Y_{\mathrm{Seg}, K}$ are birational over $\mathrm{Spec}(K)$. -/
theorem birationalOver_segreUnprojScheme :
    Scheme.BirationalOver
      (segreUnprojScheme K ↘ Spec (.of K)) (segreCubicScheme K ↘ Spec (.of K)) :=
  ⟨segrePartialIso K, segrePartialIso_isOver K⟩

private noncomputable def segreFiberEvalCoords (t : K) : Fin 5 → K
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => t

private noncomputable def segreFiberEvalHom (t : K) : segreUnprojAlgebra K →ₐ[K] K :=
  Ideal.Quotient.liftₐ (segreUnprojIdeal K) (MvPolynomial.aeval (segreFiberEvalCoords K t))
    fun p hp ↦ by
      rw [segreUnprojIdeal_def, Ideal.mem_span_pair] at hp
      obtain ⟨a, b, rfl⟩ := hp
      simp only [map_add, map_mul, map_sub, aeval_X, segreFiberEvalCoords]
      ring

/-- Over any field $K$, the Segre unprojection morphism $\pi_{\mathrm{Seg}, K}$ fails to be
injective on scheme points over $(0, 0, 0, 0) \in Y_{\mathrm{Seg}, K}$. -/
theorem not_injective_segreUnprojHom : ¬ Function.Injective (segreUnprojHom K) := by
  intro hinj
  -- Step 1: Exhibit distinct points `p0, p1` on the fiber over `(0, 0, 0, 0)` with `X 4 = 0, 1`.
  let p0 : segreUnprojScheme K :=
    PrimeSpectrum.comap (segreFiberEvalHom K 0).toRingHom ⟨⊥, Ideal.isPrime_bot⟩
  let p1 : segreUnprojScheme K :=
    PrimeSpectrum.comap (segreFiberEvalHom K 1).toRingHom ⟨⊥, Ideal.isPrime_bot⟩
  -- Step 2: Verify `p0` and `p1` map to the same point of `segreCubicScheme K`.
  have hcomp : (segreFiberEvalHom K 0).comp (segrePullbackAlgHom K) =
      (segreFiberEvalHom K 1).comp (segrePullbackAlgHom K) := by
    refine Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext fun i ↦ ?_)
    change segreFiberEvalHom K 0 (segrePullbackAlgHom K (Ideal.Quotient.mk _ (X i))) =
      segreFiberEvalHom K 1 (segrePullbackAlgHom K (Ideal.Quotient.mk _ (X i)))
    rw [segrePullbackAlgHom_mk_X]
    have hev (t : K) (j : Fin 5) :
        segreFiberEvalHom K t (Ideal.Quotient.mk (segreUnprojIdeal K) (X j)) =
          segreFiberEvalCoords K t j := aeval_X _ j
    rw [hev, hev]
    fin_cases i <;> rfl
  have heq : segreUnprojHom K p0 = segreUnprojHom K p1 := by
    change PrimeSpectrum.comap (segrePullbackAlgHom K).toRingHom p0 =
      PrimeSpectrum.comap (segrePullbackAlgHom K).toRingHom p1
    ext x
    change segreFiberEvalHom K 0 (segrePullbackAlgHom K x) = 0 ↔
      segreFiberEvalHom K 1 (segrePullbackAlgHom K x) = 0
    have hx := AlgHom.congr_fun hcomp x
    dsimp only [AlgHom.comp_apply] at hx
    rw [hx]
  -- Step 3: Injectivity forces `p0 = p1`, contradicting `[X 4] ∈ p0` vs `[X 4] ↦ 1` at `p1`.
  have hp01 : p0 = p1 := hinj heq
  have hmem0 : Ideal.Quotient.mk (segreUnprojIdeal K) (X 4) ∈ p0.asIdeal := by
    change segreFiberEvalHom K 0 (Ideal.Quotient.mk (segreUnprojIdeal K) (X 4)) = 0
    exact aeval_X (segreFiberEvalCoords K 0) 4
  rw [hp01] at hmem0
  have hmem1 : segreFiberEvalHom K 1 (Ideal.Quotient.mk (segreUnprojIdeal K) (X 4)) = 0 := hmem0
  have h10 : (1 : K) = 0 := (aeval_X (segreFiberEvalCoords K 1) 4).symm.trans hmem1
  exact one_ne_zero h10

/-- Over any field $K$, $\pi_{\mathrm{Seg}, K}$ is not an isomorphism of schemes. -/
theorem not_isIso_segreUnprojHom : ¬ IsIso (segreUnprojHom K) := fun _ ↦
  not_injective_segreUnprojHom K (segreUnprojHom K).homeomorph.injective

end OverField

end SegreUnprojectionSchemes

end PaperLib.AlgebraicGeometry.Singularity
