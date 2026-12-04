/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Finsler.VolumeDensity

/-!
# Planar Crofton Measures, Projective Finsler Metrics, and Holmes--Thompson Area

This module develops planar Crofton measures on the space of oriented lines `ℝ × ℝ`, the
associated projective Crofton pseudometric `d_μ`, smooth curve lengths for Euclidean Finsler
metrics, and planar Holmes--Thompson area on subsets of `ℝ²`. All definitions and theorems in this
module are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.FinslerGeometry.orientedLineNormal`, `PaperLib.FinslerGeometry.orientedLineMeetsSeg`,
  `PaperLib.FinslerGeometry.croftonPseudoDist`: unit normal `(cos θ, sin θ)` in `ℝ²`,
  oriented-line/segment incidence, and planar Crofton pseudometric `d_μ`.
- `PaperLib.FinslerGeometry.finslerCurveLength`,
  `PaperLib.FinslerGeometry.holmesThompsonAreaOn`: Finsler curve length on `[0, 1]` and planar
  Holmes--Thompson area on subsets of `ℝ²`.

## Main results

- `PaperLib.FinslerGeometry.norm_orientedLineNormal`,
  `PaperLib.FinslerGeometry.orientedLineMeetsSeg_symm`,
  `PaperLib.FinslerGeometry.orientedLineMeetsSeg_self_iff`: unit-normality, endpoint symmetry, and
  degenerate-segment incidence characterization.
- `PaperLib.FinslerGeometry.croftonPseudoDist_nonneg`,
  `PaperLib.FinslerGeometry.croftonPseudoDist_symm`,
  `PaperLib.FinslerGeometry.croftonPseudoDist_self`,
  `PaperLib.FinslerGeometry.croftonPseudoDist_zero`: nonnegativity, symmetry, null-diagonal
  vanishing, and zero-measure evaluation of `d_μ`.
- `PaperLib.FinslerGeometry.finslerCurveLength_nonneg`,
  `PaperLib.FinslerGeometry.holmesThompsonAreaOn_nonneg`: nonnegativity of curve length and
  Holmes--Thompson area.

## References

- A. V. Pogorelov, *Hilbert's Fourth Problem*, V. H. Winston & Sons, 1979.
- Z. I. Szabó, *Hilbert's fourth problem, I*, Adv. Math. **59** (1986), no. 3, 185--301,
  `doi:10.1016/0001-8708(86)90056-3`.
- R. D. Holmes and A. C. Thompson, *$n$-dimensional area and content in Minkowski spaces*,
  Pacific J. Math. **85** (1979), no. 1, 77--110, `doi:10.2140/pjm.1979.85.77`.
- D. Bao, S.-S. Chern, and Z. Shen, *An Introduction to Riemann-Finsler Geometry*,
  Graduate Texts in Mathematics **200**, Springer, 2000, `doi:10.1007/978-1-4612-1268-3`.
- R. Schneider, *Convex Bodies: The Brunn--Minkowski Theory*, 2nd ed., Cambridge University Press,
  2014, `doi:10.1017/cbo9781139003858`.

## Tags

Crofton measure, projective Finsler metric, Hilbert's fourth problem, Holmes--Thompson area
-/

public section

open Filter MeasureTheory Set FinslerGeometry
open scoped RealInnerProductSpace

namespace PaperLib.FinslerGeometry

/-! ### 1. Oriented Lines and Planar Crofton Pseudometrics -/

/-- Unit normal vector `(cos θ, sin θ)` in `ℝ²` associated with angle parameter `θ : ℝ`. -/
@[expose]
noncomputable def orientedLineNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

/-- Definitional formula for `orientedLineNormal`. -/
theorem orientedLineNormal_def (θ : ℝ) :
    orientedLineNormal θ = !₂[Real.cos θ, Real.sin θ] := rfl

/-- First coordinate of `orientedLineNormal θ`. -/
@[simp, grind =]
theorem orientedLineNormal_zero (θ : ℝ) : orientedLineNormal θ 0 = Real.cos θ := rfl

/-- Second coordinate of `orientedLineNormal θ`. -/
@[simp, grind =]
theorem orientedLineNormal_one (θ : ℝ) : orientedLineNormal θ 1 = Real.sin θ := rfl

/-- Every `orientedLineNormal θ` has unit Euclidean norm. -/
@[simp]
theorem norm_orientedLineNormal (θ : ℝ) : ‖orientedLineNormal θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, orientedLineNormal_zero, orientedLineNormal_one]
  simpa [sq] using Real.cos_sq_add_sin_sq θ

/-- Incidence predicate stating that the oriented line `{z ∈ ℝ² | ⟪z, orientedLineNormal θ⟫ = t}`
intersects the closed Euclidean line segment `[x, y]`. -/
@[expose]
def orientedLineMeetsSeg (t θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ z ∈ segment ℝ x y, ⟪z, orientedLineNormal θ⟫ = t

/-- Definitional formula for `orientedLineMeetsSeg`. -/
theorem orientedLineMeetsSeg_def (t θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    orientedLineMeetsSeg t θ x y ↔ ∃ z ∈ segment ℝ x y, ⟪z, orientedLineNormal θ⟫ = t := Iff.rfl

/-- `orientedLineMeetsSeg` is symmetric in the segment endpoints `x` and `y`. -/
theorem orientedLineMeetsSeg_symm (t θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    orientedLineMeetsSeg t θ x y ↔ orientedLineMeetsSeg t θ y x := by
  simp only [orientedLineMeetsSeg_def, segment_symm]

/-- On a degenerate segment `[x, x]`, `orientedLineMeetsSeg t θ x x` holds iff
`t = ⟪x, orientedLineNormal θ⟫`. -/
@[simp]
theorem orientedLineMeetsSeg_self_iff (t θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    orientedLineMeetsSeg t θ x x ↔ t = ⟪x, orientedLineNormal θ⟫ := by
  simp only [orientedLineMeetsSeg_def, segment_same, mem_singleton_iff, exists_eq_left]
  exact eq_comm

/-- The planar **Crofton pseudometric**
`d_μ(x, y) = (1 / 4) * μ.real {(t, θ) | L_{t,θ} ∩ [x, y] ≠ ∅}`
associated with a Borel measure `μ` on the space of oriented lines `ℝ × ℝ`. By Lean's
`Measure.real` convention, sets of infinite `μ`-measure contribute `0`. -/
@[expose]
noncomputable def croftonPseudoDist (μ : Measure (ℝ × ℝ))
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * μ.real {p : ℝ × ℝ | orientedLineMeetsSeg p.1 p.2 x y}

/-- Definitional formula for `croftonPseudoDist`. -/
theorem croftonPseudoDist_def (μ : Measure (ℝ × ℝ)) (x y : EuclideanSpace ℝ (Fin 2)) :
    croftonPseudoDist μ x y =
      (1 / 4 : ℝ) * μ.real {p : ℝ × ℝ | orientedLineMeetsSeg p.1 p.2 x y} := rfl

/-- Nonnegativity of `croftonPseudoDist`. -/
theorem croftonPseudoDist_nonneg (μ : Measure (ℝ × ℝ)) (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ croftonPseudoDist μ x y :=
  mul_nonneg (by norm_num) ENNReal.toReal_nonneg

/-- Symmetry of `croftonPseudoDist`. -/
theorem croftonPseudoDist_symm (μ : Measure (ℝ × ℝ)) (x y : EuclideanSpace ℝ (Fin 2)) :
    croftonPseudoDist μ x y = croftonPseudoDist μ y x := by
  simp only [croftonPseudoDist_def, orientedLineMeetsSeg_symm]

/-- `croftonPseudoDist` vanishes on `(x, x)` whenever the set of oriented lines passing through
`x` has zero `μ`-measure. -/
theorem croftonPseudoDist_self {μ : Measure (ℝ × ℝ)} {x : EuclideanSpace ℝ (Fin 2)}
    (hset : μ {p : ℝ × ℝ | p.1 = ⟪x, orientedLineNormal p.2⟫} = 0) :
    croftonPseudoDist μ x x = 0 := by
  have heq : {p : ℝ × ℝ | orientedLineMeetsSeg p.1 p.2 x x} =
      {p : ℝ × ℝ | p.1 = ⟪x, orientedLineNormal p.2⟫} := by
    ext p
    exact orientedLineMeetsSeg_self_iff p.1 p.2 x
  rw [croftonPseudoDist_def, heq, Measure.real, hset]
  simp

/-- The zero measure induces the identically zero Crofton pseudometric. -/
@[simp]
theorem croftonPseudoDist_zero (x y : EuclideanSpace ℝ (Fin 2)) :
    croftonPseudoDist (0 : Measure (ℝ × ℝ)) x y = 0 := by
  simp [croftonPseudoDist_def, Measure.real]

/-! ### 2. Finsler Curve Length and Holmes--Thompson Area on Domains -/

/-- The Finsler length `∫₀¹ F(γ(t), γ'(t)) dt` of a curve `γ : ℝ → ℝⁿ` on `[0, 1]`. By Mathlib's
totalization conventions, `deriv γ t = 0` where `γ` is not differentiable and `intervalIntegral`
returns `0` when the integrand is not interval-integrable on `[0, 1]`. -/
@[expose]
noncomputable def finslerCurveLength {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in (0 : ℝ)..1, F (γ t) (deriv γ t)

/-- Definitional formula for `finslerCurveLength`. -/
theorem finslerCurveLength_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    finslerCurveLength F γ = ∫ t in (0 : ℝ)..1, F (γ t) (deriv γ t) := rfl

/-- Nonnegativity of `finslerCurveLength` when `F` is nonnegative along `γ`. -/
theorem finslerCurveLength_nonneg {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ F (γ t) (deriv γ t)) :
    0 ≤ finslerCurveLength F γ :=
  intervalIntegral.integral_nonneg zero_le_one hF

/-- The **Holmes--Thompson area** `Area_HT(F, A) = ∫_{x ∈ A} σ_HT(F_x) dx` of a planar Finsler
metric `F` on a set `A ⊆ ℝ²`. By Bochner set-integral convention, this returns `0` when
`x ↦ holmesThompsonSigma (F x)` is not integrable on `A`. -/
@[expose]
noncomputable def holmesThompsonAreaOn
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ x in A, holmesThompsonSigma (F x)

/-- Definitional formula for `holmesThompsonAreaOn`. -/
theorem holmesThompsonAreaOn_def
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin 2))) :
    holmesThompsonAreaOn F A = ∫ x in A, holmesThompsonSigma (F x) := rfl

/-- Nonnegativity of `holmesThompsonAreaOn`. -/
theorem holmesThompsonAreaOn_nonneg
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ holmesThompsonAreaOn F A :=
  setIntegral_nonneg_of_ae (Eventually.of_forall fun x ↦ holmesThompsonSigma_nonneg (F x))

end PaperLib.FinslerGeometry
