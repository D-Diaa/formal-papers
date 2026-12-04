module

public import PaperLib.Geometry.Hyperbolic.HyperbolicPrism.Triangulation
public import Mathlib.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Beltrami–Klein Homothety Shrinking Family for Hyperbolic Quadrilateral Prisms

This module constructs the canonical smooth one-parameter Beltrami–Klein homothety family
shrinking any compact three-dimensional hyperbolic quadrilateral prism
`P(θ₁, θ₂, θ₃, θ₅, θ₆, ℓ)` to the origin `0 ∈ ℝ³` while preserving the altitude dihedral angle
`μ = prismMu θ₁ θ₂ θ₃ θ₅ θ₆ ℓ` identically for all `r ∈ (0, 1]`.

Geometrically, for `r ∈ (0, 1]`, scaling the Beltrami–Klein polyhedron `P` by `r` sends the
projective hyperplane normal `(t, v)` to the unit spacelike rescaling of `(r * t, v)`. Both
truncating planes `u₀, u₁` and the horizontal base plane `n₂` pass through the origin (`t = 0`),
so they remain fixed under homothety and `μ(r) = μ` is constant. At `r = 1` the family recovers
the original prism; as `r → 0⁺` the height `ℓ(r) = artanh (r * tanh ℓ)` tends to `0`, the dihedral
angles converge to Euclidean right-prism angles `(θ₁₀, θ₂₀, θ₃₀, π - θ₃₀, π - θ₂₀)` with
`θ₂₀, θ₃₀ ∈ (0, π)`, and the hyperbolic volume `prismVolume` tends to `0`.

## Main declarations

* `prismShrinkℓ`, `prismShrinkθ₁`, `prismShrinkθ₂`, `prismShrinkθ₃`, `prismShrinkθ₅`,
  `prismShrinkθ₆`: closed-form dihedral angles and height along the Beltrami–Klein homothety
  family, with definitional equations `prismShrinkℓ_def`, `prismShrinkθ₁_def`,
  `prismShrinkθ₂_def`, `prismShrinkθ₃_def`, `prismShrinkθ₅_def`, `prismShrinkθ₆_def` and `@[simp]`
  lemmas `prismShrinkℓ_zero`, `prismShrinkℓ_one`, `prismShrinkθ₁_neg`..`prismShrinkθ₆_neg`.
* `prismShrink_at_one`: at `r = 1`, the family recovers `(θ₁, θ₂, θ₃, θ₅, θ₆, ℓ)`.
* `prismShrink_isCompact`: every `r ∈ Set.Ioc 0 1` yields a compact hyperbolic quadrilateral prism.
* `prismShrink_prismMu`: `prismMu` is constant along `r ∈ Set.Ioc 0 1`.
* `prismShrink_differentiableAt`, `prismShrink_continuousOn`: smoothness on `[0, 1]`.
* `prismShrink_tendsto_zero`: convergence to a Euclidean right prism `(θ₁₀, θ₂₀, θ₃₀, π - θ₃₀,
  π - θ₂₀, 0)` with `θ₂₀, θ₃₀ ∈ (0, π)` as `r → 0⁺`.
* `prismShrink_kleinRegion`: exact Beltrami–Klein homothety law
  `y ∈ prismKleinRegion (shrink r) ↔ r⁻¹ • y ∈ prismKleinRegion`.
* `tendsto_prismVolume_shrink_zero`: `prismVolume` tends to `0` as `r → 0⁺`.
-/

public section
open PaperLib.Geometry.Hyperbolic

open Filter MeasureTheory Set Matrix
open scoped BigOperators InnerProductSpace Topology

namespace TauCeti.Hyperboloid

/-! ### 1. Definitions of the Beltrami–Klein Homothety Family -/

section ShrinkDefs

/-- Altitude length `ℓ(r) = artanh (r * tanh ℓ)` along the Beltrami–Klein homothety shrinking
family. -/
noncomputable def prismShrinkℓ (ℓ r : ℝ) : ℝ :=
  Real.artanh (r * Real.tanh ℓ)

/-- Dihedral angle `θ₂(r)` along the Beltrami–Klein homothety shrinking family. -/
noncomputable def prismShrinkθ₂ (θ₂ θ₆ ℓ r : ℝ) : ℝ :=
  let τ₀ := (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / Real.sinh ℓ
  Real.arccos (Real.cos θ₂ / Real.sqrt (1 + (1 - r ^ 2) * τ₀ ^ 2))

/-- Dihedral angle `θ₃(r)` along the Beltrami–Klein homothety shrinking family. -/
noncomputable def prismShrinkθ₃ (θ₃ θ₅ ℓ r : ℝ) : ℝ :=
  let τ₁ := (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / Real.sinh ℓ
  Real.arccos (Real.cos θ₃ / Real.sqrt (1 + (1 - r ^ 2) * τ₁ ^ 2))

/-- Dihedral angle `θ₅(r)` along the Beltrami–Klein homothety shrinking family. -/
noncomputable def prismShrinkθ₅ (θ₃ θ₅ ℓ r : ℝ) : ℝ :=
  let τ₁ := (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / Real.sinh ℓ
  Real.arccos ((r ^ 2 * Real.cos θ₅ - (1 - r ^ 2) * Real.cos θ₃ * Real.cosh ℓ) /
    (Real.sqrt (1 + (1 - r ^ 2) * τ₁ ^ 2) * Real.sqrt (1 + (1 - r ^ 2) * Real.sinh ℓ ^ 2)))

/-- Dihedral angle `θ₆(r)` along the Beltrami–Klein homothety shrinking family. -/
noncomputable def prismShrinkθ₆ (θ₂ θ₆ ℓ r : ℝ) : ℝ :=
  let τ₀ := (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / Real.sinh ℓ
  Real.arccos ((r ^ 2 * Real.cos θ₆ - (1 - r ^ 2) * Real.cos θ₂ * Real.cosh ℓ) /
    (Real.sqrt (1 + (1 - r ^ 2) * τ₀ ^ 2) * Real.sqrt (1 + (1 - r ^ 2) * Real.sinh ℓ ^ 2)))

/-- Dihedral angle `θ₁(r)` along the Beltrami–Klein homothety shrinking family. -/
noncomputable def prismShrinkθ₁ (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ) : ℝ :=
  let τ₀ := (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / Real.sinh ℓ
  let τ₁ := (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / Real.sinh ℓ
  Real.arccos ((Real.cos θ₁ - (1 - r ^ 2) * τ₀ * τ₁) /
    (Real.sqrt (1 + (1 - r ^ 2) * τ₀ ^ 2) * Real.sqrt (1 + (1 - r ^ 2) * τ₁ ^ 2)))

lemma prismShrinkℓ_def (ℓ r : ℝ) :
    prismShrinkℓ ℓ r = Real.artanh (r * Real.tanh ℓ) := by rfl

lemma prismShrinkθ₂_def (θ₂ θ₆ ℓ r : ℝ) :
    prismShrinkθ₂ θ₂ θ₆ ℓ r =
      Real.arccos (Real.cos θ₂ /
        Real.sqrt (1 + (1 - r ^ 2) *
          ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / Real.sinh ℓ) ^ 2)) := by rfl

lemma prismShrinkθ₃_def (θ₃ θ₅ ℓ r : ℝ) :
    prismShrinkθ₃ θ₃ θ₅ ℓ r =
      Real.arccos (Real.cos θ₃ /
        Real.sqrt (1 + (1 - r ^ 2) *
          ((Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / Real.sinh ℓ) ^ 2)) := by rfl

lemma prismShrinkθ₅_def (θ₃ θ₅ ℓ r : ℝ) :
    prismShrinkθ₅ θ₃ θ₅ ℓ r =
      Real.arccos ((r ^ 2 * Real.cos θ₅ - (1 - r ^ 2) * Real.cos θ₃ * Real.cosh ℓ) /
        (Real.sqrt (1 + (1 - r ^ 2) *
          ((Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / Real.sinh ℓ) ^ 2) *
          Real.sqrt (1 + (1 - r ^ 2) * Real.sinh ℓ ^ 2))) := by rfl

lemma prismShrinkθ₆_def (θ₂ θ₆ ℓ r : ℝ) :
    prismShrinkθ₆ θ₂ θ₆ ℓ r =
      Real.arccos ((r ^ 2 * Real.cos θ₆ - (1 - r ^ 2) * Real.cos θ₂ * Real.cosh ℓ) /
        (Real.sqrt (1 + (1 - r ^ 2) *
          ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / Real.sinh ℓ) ^ 2) *
          Real.sqrt (1 + (1 - r ^ 2) * Real.sinh ℓ ^ 2))) := by rfl

lemma prismShrinkθ₁_def (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ) :
    prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r =
      Real.arccos ((Real.cos θ₁ - (1 - r ^ 2) *
          ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / Real.sinh ℓ) *
          ((Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / Real.sinh ℓ)) /
        (Real.sqrt (1 + (1 - r ^ 2) *
          ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / Real.sinh ℓ) ^ 2) *
          Real.sqrt (1 + (1 - r ^ 2) *
            ((Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / Real.sinh ℓ) ^ 2))) := by rfl

@[simp] lemma prismShrinkℓ_zero (ℓ : ℝ) : prismShrinkℓ ℓ 0 = 0 := by
  simp [prismShrinkℓ_def]

@[simp] lemma prismShrinkℓ_one (ℓ : ℝ) : prismShrinkℓ ℓ 1 = ℓ := by
  rw [prismShrinkℓ_def, one_mul, Real.artanh_tanh]

@[simp] lemma prismShrinkθ₁_neg (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ) :
    prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (-r) = prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r := by
  simp [prismShrinkθ₁_def]

@[simp] lemma prismShrinkθ₂_neg (θ₂ θ₆ ℓ r : ℝ) :
    prismShrinkθ₂ θ₂ θ₆ ℓ (-r) = prismShrinkθ₂ θ₂ θ₆ ℓ r := by
  simp [prismShrinkθ₂_def]

@[simp] lemma prismShrinkθ₃_neg (θ₃ θ₅ ℓ r : ℝ) :
    prismShrinkθ₃ θ₃ θ₅ ℓ (-r) = prismShrinkθ₃ θ₃ θ₅ ℓ r := by
  simp [prismShrinkθ₃_def]

@[simp] lemma prismShrinkθ₅_neg (θ₃ θ₅ ℓ r : ℝ) :
    prismShrinkθ₅ θ₃ θ₅ ℓ (-r) = prismShrinkθ₅ θ₃ θ₅ ℓ r := by
  simp [prismShrinkθ₅_def]

@[simp] lemma prismShrinkθ₆_neg (θ₂ θ₆ ℓ r : ℝ) :
    prismShrinkθ₆ θ₂ θ₆ ℓ (-r) = prismShrinkθ₆ θ₂ θ₆ ℓ r := by
  simp [prismShrinkθ₆_def]

end ShrinkDefs

/-! ### 2. Scaled Face Normals and Lorentzian Gram Algebra -/

section ShrinkAlgebra

private noncomputable def shrinkScale (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ) (i : Fin 4) : ℝ :=
  Real.sqrt (1 + (1 - r ^ 2) * (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i).1 ^ 2)

private noncomputable def shrinkNormal (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ) (i : Fin 4) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  (shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i)⁻¹ •
    (r * (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i).1, (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i).2)

private lemma shrinkScale_sq {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : Fin 4) :
    shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i ^ 2 =
      1 + (1 - r ^ 2) * (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i).1 ^ 2 := by
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  exact Real.sq_sqrt (by positivity)

private lemma one_le_shrinkScale {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 4) : 1 ≤ shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i := by
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [shrinkScale, Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [mul_nonneg h1r (sq_nonneg (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i).1)]

private lemma shrinkScale_pos {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : Fin 4) :
    0 < shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i := lt_of_lt_of_le zero_lt_one (one_le_shrinkScale hr i)

private lemma shrinkScale_two (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ) :
    shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 2 = 1 := by
  simp [shrinkScale, prismNormal_two]

private lemma shrinkScale_three_sq {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 3 ^ 2 = Real.cosh ℓ ^ 2 - r ^ 2 * Real.sinh ℓ ^ 2 := by
  rw [shrinkScale_sq hr 3, prismNormal_three]
  linear_combination -Real.cosh_sq_sub_sinh_sq ℓ

private lemma lorentzForm_shrinkNormal {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ} (i j : Fin 4) :
    lorentzForm (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i) (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r j) =
      (lorentzForm (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ j) +
        (1 - r ^ 2) * (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i).1 * (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ j).1) /
      (shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i * shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r j) := by
  simp only [shrinkNormal, lorentzForm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  ring

private lemma isSpacelikeUnit_shrinkNormal {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : Fin 4) :
    IsSpacelikeUnit (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i) := by
  rw [isSpacelikeUnit_iff, lorentzForm_shrinkNormal,
    isSpacelikeUnit_iff.mp (isSpacelikeUnit_prismNormal h i)]
  have hsq : shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i ^ 2 =
      1 + (1 - r ^ 2) * (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i).1 ^ 2 := shrinkScale_sq hr i
  have hpos : 0 < shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i := shrinkScale_pos hr i
  have hden : 1 + (1 - r ^ 2) * (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i).1 ^ 2 ≠ 0 := by
    rw [← hsq]; exact (sq_pos_of_pos hpos).ne'
  rw [← sq, hsq]; field_simp [hden]

private lemma abs_r_mul_tanh_lt_one {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |r * Real.tanh ℓ| < 1 := by
  have hth_pos : 0 < Real.tanh ℓ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hℓ) (Real.cosh_pos ℓ)
  have hth_lt : Real.tanh ℓ < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos ℓ)]
    nlinarith [Real.cosh_sq_sub_sinh_sq ℓ, Real.cosh_pos ℓ, Real.sinh_pos_iff.mpr hℓ]
  rw [abs_of_nonneg (mul_nonneg hr.1 hth_pos.le)]
  nlinarith [hr.1, hr.2]

private lemma sinh_prismShrinkℓ {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ} (hℓ : 0 < ℓ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Real.sinh (prismShrinkℓ ℓ r) =
      r * Real.sinh ℓ / shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 3 := by
  have hch := Real.cosh_pos ℓ
  have hσ : 0 < shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 3 := shrinkScale_pos hr 3
  have hsq : shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 3 ^ 2 =
      Real.cosh ℓ ^ 2 - r ^ 2 * Real.sinh ℓ ^ 2 := shrinkScale_three_sq hr
  have h1 : 1 - (r * Real.tanh ℓ) ^ 2 =
      (shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 3 / Real.cosh ℓ) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch.ne']; linarith
  rw [prismShrinkℓ_def, Real.sinh_artanh (abs_lt.mp (abs_r_mul_tanh_lt_one hℓ hr)), h1,
    Real.sqrt_sq (div_pos hσ hch).le, Real.tanh_eq_sinh_div_cosh]
  field_simp [hch.ne', hσ.ne']

private lemma cosh_prismShrinkℓ {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ} (hℓ : 0 < ℓ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Real.cosh (prismShrinkℓ ℓ r) = Real.cosh ℓ / shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 3 := by
  have hch := Real.cosh_pos ℓ
  have hσ : 0 < shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 3 := shrinkScale_pos hr 3
  have hsq : shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 3 ^ 2 =
      Real.cosh ℓ ^ 2 - r ^ 2 * Real.sinh ℓ ^ 2 := shrinkScale_three_sq hr
  have h1 : 1 - (r * Real.tanh ℓ) ^ 2 =
      (shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 3 / Real.cosh ℓ) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch.ne']; linarith
  rw [prismShrinkℓ_def, Real.cosh_artanh (abs_lt.mp (abs_r_mul_tanh_lt_one hℓ hr)), h1,
    Real.sqrt_sq (div_pos hσ hch).le]
  field_simp [hch.ne', hσ.ne']

private lemma lorentzForm_shrinkNormal_entries {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let ñ := shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r;
    let σ := shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r;
    let τ₀ := (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / Real.sinh ℓ;
    let τ₁ := (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / Real.sinh ℓ;
    -lorentzForm (ñ 0) (ñ 1) = (Real.cos θ₁ - (1 - r ^ 2) * τ₀ * τ₁) / (σ 0 * σ 1) ∧
    -lorentzForm (ñ 0) (ñ 2) = Real.cos θ₂ / σ 0 ∧
    -lorentzForm (ñ 1) (ñ 2) = Real.cos θ₃ / σ 1 ∧
    -lorentzForm (ñ 1) (ñ 3) =
      (r ^ 2 * Real.cos θ₅ - (1 - r ^ 2) * Real.cos θ₃ * Real.cosh ℓ) / (σ 1 * σ 3) ∧
    -lorentzForm (ñ 0) (ñ 3) =
      (r ^ 2 * Real.cos θ₆ - (1 - r ^ 2) * Real.cos θ₂ * Real.cosh ℓ) / (σ 0 * σ 3) ∧
    -lorentzForm (ñ 2) (ñ 3) = Real.cosh (prismShrinkℓ ℓ r) := by
  have hG := normalGramMatrix_prismNormal h
  have hGn : ∀ i j : Fin 4,
      lorentzForm (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ j) =
        prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i j := fun i j ↦ by
    rw [← normalGramMatrix_apply, hG]
  have hsl := h.sinh_pos.ne'
  have h01 : prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0 1 = -Real.cos θ₁ := by
    rw [prismGramMatrix_def]; rfl
  have h02 : prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0 2 = -Real.cos θ₂ := by
    rw [prismGramMatrix_def]; rfl
  have h12 : prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1 2 = -Real.cos θ₃ := by
    rw [prismGramMatrix_def]; rfl
  have h13 : prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1 3 = -Real.cos θ₅ := by
    rw [prismGramMatrix_def]; rfl
  have h03 : prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0 3 = -Real.cos θ₆ := by
    rw [prismGramMatrix_def]; rfl
  have h23 : prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 2 3 = -Real.cosh ℓ := by
    rw [prismGramMatrix_def]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lorentzForm_shrinkNormal, hGn 0 1, h01, prismNormal_zero, prismNormal_one]; ring
  · rw [lorentzForm_shrinkNormal, hGn 0 2, h02, shrinkScale_two, prismNormal_two]; ring
  · rw [lorentzForm_shrinkNormal, hGn 1 2, h12, shrinkScale_two, prismNormal_two]; ring
  · rw [lorentzForm_shrinkNormal, hGn 1 3, h13, prismNormal_one, prismNormal_three]
    field_simp [hsl]; ring
  · rw [lorentzForm_shrinkNormal, hGn 0 3, h03, prismNormal_zero, prismNormal_three]
    field_simp [hsl]; ring
  · rw [lorentzForm_shrinkNormal, hGn 2 3, h23, shrinkScale_two,
      cosh_prismShrinkℓ h.2.2.2.2.2.1 hr, prismNormal_two]
    ring

/-- Strict Cauchy–Schwarz inequality `|⟨u, v⟩| < 1` for two unit spacelike vectors orthogonal to a
common point `(1, x)` with `‖x‖ < 1`, when one spatial coordinate vanishes in `u` and not in `v`. -/
private lemma abs_lorentzForm_lt_one_of_klein_orth
    {u v : ℝ × EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)} {a : Fin 3}
    (hu : IsSpacelikeUnit u) (hv : IsSpacelikeUnit v) (hx : ‖x‖ < 1)
    (hux : lorentzForm (1, x) u = 0) (hvx : lorentzForm (1, x) v = 0)
    (hua : u.2 a = 0) (hva : v.2 a ≠ 0) : |lorentzForm u v| < 1 := by
  let p : hyperboloid (EuclideanSpace ℝ (Fin 3)) :=
    (hyperboloidToKlein (E := EuclideanSpace ℝ (Fin 3))).symm
      ⟨x, by rw [Metric.mem_ball, dist_zero_right]; exact hx⟩
  have hkx : kleinCoord p = x := by
    rw [kleinCoord_eq_hyperboloidToKlein]
    exact congrArg Subtype.val
      ((hyperboloidToKlein (E := EuclideanSpace ℝ (Fin 3))).apply_symm_apply
        ⟨x, by rw [Metric.mem_ball, dist_zero_right]; exact hx⟩)
  have hp2 : (p : ℝ × EuclideanSpace ℝ (Fin 3)).2 = (p : ℝ × EuclideanSpace ℝ (Fin 3)).1 • x := by
    rw [← hkx, kleinCoord_def, smul_inv_smul₀ (time_pos p).ne']
  set c := lorentzForm u v
  let w : ℝ × EuclideanSpace ℝ (Fin 3) := u - c • v
  have hwp : w ∈ tangent p := by
    rw [mem_tangent]
    have hpx : ∀ z : ℝ × EuclideanSpace ℝ (Fin 3), lorentzForm (1, x) z = 0 →
        lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin 3)) z = 0 := fun z hz ↦ by
      rw [lorentzForm_apply, hp2, inner_smul_left, starRingEnd_apply, star_trivial]
      rw [lorentzForm_apply] at hz; dsimp only at hz
      linear_combination (p : ℝ × EuclideanSpace ℝ (Fin 3)).1 * hz
    have h0 : lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin 3)) w = 0 := by
      dsimp only [w]; rw [map_sub, map_smul, smul_eq_mul, hpx u hux, hpx v hvx]; ring
    rw [lorentzForm_apply] at h0; linarith
  have hw_ne : (⟨w, hwp⟩ : tangent p) ≠ 0 := by
    intro h0
    have hw0 : w = 0 := congrArg Subtype.val h0
    have hwa : u.2 a - c * v.2 a = 0 := by
      have := congrArg (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ z.2 a) hw0
      simpa [w] using this
    rw [hua, zero_sub, neg_eq_zero] at hwa
    have hc0 : c = 0 := (mul_eq_zero.mp hwa).resolve_right hva
    have hu0 : u = 0 := by dsimp only [w] at hw0; rw [hc0, zero_smul, sub_zero] at hw0; exact hw0
    have h1 := isSpacelikeUnit_iff.mp hu; rw [hu0, map_zero] at h1; norm_num at h1
  have hpos := lorentzForm_self_pos p ⟨w, hwp⟩ hw_ne
  have hww : lorentzForm w w = 1 - c ^ 2 := by
    dsimp only [w]
    rw [map_sub, map_smul, lorentzForm_comm _ u, lorentzForm_comm _ v, map_sub, map_smul,
      map_sub, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      isSpacelikeUnit_iff.mp hu, isSpacelikeUnit_iff.mp hv, lorentzForm_comm v u]
    ring
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_lorentzForm_shrinkNormal_lt_one {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let ñ := shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r
    |lorentzForm (ñ 0) (ñ 1)| < 1 ∧ |lorentzForm (ñ 0) (ñ 2)| < 1 ∧
    |lorentzForm (ñ 1) (ñ 2)| < 1 ∧ |lorentzForm (ñ 1) (ñ 3)| < 1 ∧
    |lorentzForm (ñ 0) (ñ 3)| < 1 := by
  have hi := prismKleinVertex_incidence h
  have hent := lorentzForm_shrinkNormal_entries h hr
  have hunit := isSpacelikeUnit_shrinkNormal h hr
  have horth : ∀ (m : Fin 8) (i : Fin 4),
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i) = 0 →
      lorentzForm (1, r • prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m)
        (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i) = 0 := fun m i h0 ↦ by
    rw [shrinkNormal, map_smul, smul_eq_mul, lorentzForm_apply, inner_smul_left,
      starRingEnd_apply, star_trivial]
    rw [lorentzForm_apply] at h0
    have : r * inner ℝ (prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m)
        (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i).2 - 1 * (r * (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i).1) =
        r * (inner ℝ (prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i).2 -
          1 * (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i).1) := by ring
    rw [this, h0, mul_zero, mul_zero]
  have hnorm : ∀ m : Fin 8, ‖r • prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m‖ < 1 := fun m ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    have hlt := norm_prismKleinVertex_lt_one h m
    nlinarith [hr.1, hr.2, norm_nonneg (prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m)]
  have hcos_lt : ∀ {θ : ℝ}, θ ∈ Set.Ioo 0 Real.pi → |Real.cos θ| < 1 := fun {θ} hθ ↦
    abs_lt.mpr ⟨by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2, Real.cos_pi],
      by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1, Real.cos_zero]⟩
  have hn0_x : (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 0).2 0 ≠ 0 := by
    simp only [shrinkNormal, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, prismNormal_zero,
      vec3_apply_zero]
    exact mul_ne_zero (inv_ne_zero (shrinkScale_pos hr 0).ne')
      (div_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr h.c11_neg)).ne' h.sinh_pos.ne')
  have hn1_y : (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 1).2 1 ≠ 0 := by
    simp only [shrinkNormal, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, prismNormal_one,
      vec3_apply_one]
    exact mul_ne_zero (inv_ne_zero (shrinkScale_pos hr 1).ne')
      (div_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr h.det_neg)).ne'
        (Real.sqrt_pos.mpr (neg_pos.mpr h.c11_neg)).ne')
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact abs_lorentzForm_lt_one_of_klein_orth (hunit 0) (hunit 1) (hnorm 6)
      (horth 6 0 hi.1.2.2.2.2.2.2.1) (horth 6 1 hi.2.1.2.2.2.2.2.2.1)
      (by simp [shrinkNormal, prismNormal_zero, vec3_apply_one]) hn1_y
  · rw [← abs_neg, hent.2.1, abs_div, abs_of_pos (shrinkScale_pos hr 0),
      div_lt_one (shrinkScale_pos hr 0)]
    exact lt_of_lt_of_le (hcos_lt h.2.1) (one_le_shrinkScale hr 0)
  · rw [← abs_neg, hent.2.2.1, abs_div, abs_of_pos (shrinkScale_pos hr 1),
      div_lt_one (shrinkScale_pos hr 1)]
    exact lt_of_lt_of_le (hcos_lt h.2.2.1) (one_le_shrinkScale hr 1)
  · rw [lorentzForm_comm]
    exact abs_lorentzForm_lt_one_of_klein_orth (hunit 3) (hunit 1) (hnorm 5)
      (horth 5 3 hi.2.2.2.1.2.2.2.2.2.1) (horth 5 1 hi.2.1.2.2.2.2.2.1)
      (by simp [shrinkNormal, prismNormal_three, vec3_apply_one]) hn1_y
  · rw [lorentzForm_comm]
    exact abs_lorentzForm_lt_one_of_klein_orth (hunit 3) (hunit 0) (hnorm 3)
      (horth 3 3 hi.2.2.2.1.2.2.2.1) (horth 3 0 hi.1.2.2.2.1)
      (by simp [shrinkNormal, prismNormal_three, vec3_apply_zero]) hn0_x

private lemma prismShrink_angles_mem_Ioo {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r ∈ Set.Ioo 0 Real.pi ∧
    prismShrinkθ₂ θ₂ θ₆ ℓ r ∈ Set.Ioo 0 Real.pi ∧
    prismShrinkθ₃ θ₃ θ₅ ℓ r ∈ Set.Ioo 0 Real.pi ∧
    prismShrinkθ₅ θ₃ θ₅ ℓ r ∈ Set.Ioo 0 Real.pi ∧
    prismShrinkθ₆ θ₂ θ₆ ℓ r ∈ Set.Ioo 0 Real.pi := by
  have habs := abs_lorentzForm_shrinkNormal_lt_one h hr
  have hent := lorentzForm_shrinkNormal_entries h hr
  simp only [shrinkScale, prismNormal_zero, prismNormal_one, prismNormal_three] at hent
  have hmem : ∀ {x : ℝ}, |x| < 1 → Real.arccos (-x) ∈ Set.Ioo 0 Real.pi := fun hx ↦
    ⟨Real.arccos_pos.mpr (by linarith [(abs_lt.mp hx).1]),
     Real.arccos_lt_pi.mpr (by linarith [(abs_lt.mp hx).2])⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [prismShrinkθ₁_def, ← hent.1]; exact hmem habs.1
  · rw [prismShrinkθ₂_def, ← hent.2.1]; exact hmem habs.2.1
  · rw [prismShrinkθ₃_def, ← hent.2.2.1]; exact hmem habs.2.2.1
  · rw [prismShrinkθ₅_def, ← hent.2.2.2.1]; exact hmem habs.2.2.2.1
  · rw [prismShrinkθ₆_def, ← hent.2.2.2.2.1]; exact hmem habs.2.2.2.2

private lemma cos_prismShrink_eq {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let ñ := shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r
    Real.cos (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) = -lorentzForm (ñ 0) (ñ 1) ∧
    Real.cos (prismShrinkθ₂ θ₂ θ₆ ℓ r) = -lorentzForm (ñ 0) (ñ 2) ∧
    Real.cos (prismShrinkθ₃ θ₃ θ₅ ℓ r) = -lorentzForm (ñ 1) (ñ 2) ∧
    Real.cos (prismShrinkθ₅ θ₃ θ₅ ℓ r) = -lorentzForm (ñ 1) (ñ 3) ∧
    Real.cos (prismShrinkθ₆ θ₂ θ₆ ℓ r) = -lorentzForm (ñ 0) (ñ 3) := by
  have habs := abs_lorentzForm_shrinkNormal_lt_one h hr
  have hent := lorentzForm_shrinkNormal_entries h hr
  simp only [shrinkScale, prismNormal_zero, prismNormal_one, prismNormal_three] at hent
  have hcos : ∀ {x : ℝ}, |x| < 1 → Real.cos (Real.arccos (-x)) = -x := fun hx ↦
    Real.cos_arccos (by linarith [(abs_lt.mp hx).2]) (by linarith [(abs_lt.mp hx).1])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [prismShrinkθ₁_def, ← hent.1]; exact hcos habs.1
  · rw [prismShrinkθ₂_def, ← hent.2.1]; exact hcos habs.2.1
  · rw [prismShrinkθ₃_def, ← hent.2.2.1]; exact hcos habs.2.2.1
  · rw [prismShrinkθ₅_def, ← hent.2.2.2.1]; exact hcos habs.2.2.2.1
  · rw [prismShrinkθ₆_def, ← hent.2.2.2.2.1]; exact hcos habs.2.2.2.2

private lemma normalGramMatrix_shrinkNormal {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    normalGramMatrix (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) =
      prismGramMatrix (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
        (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r) (prismShrinkθ₆ θ₂ θ₆ ℓ r)
        (prismShrinkℓ ℓ r) := by
  have hcos := cos_prismShrink_eq h hr
  have hent := lorentzForm_shrinkNormal_entries h hr
  have hunit := isSpacelikeUnit_shrinkNormal h hr
  ext i j
  rw [normalGramMatrix_apply, prismGramMatrix_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.unitDiagSymm4_zero_zero, Matrix.unitDiagSymm4_zero_one,
      Matrix.unitDiagSymm4_zero_two, Matrix.unitDiagSymm4_zero_three,
      Matrix.unitDiagSymm4_one_zero, Matrix.unitDiagSymm4_one_one,
      Matrix.unitDiagSymm4_one_two, Matrix.unitDiagSymm4_one_three,
      Matrix.unitDiagSymm4_two_zero, Matrix.unitDiagSymm4_two_one,
      Matrix.unitDiagSymm4_two_two, Matrix.unitDiagSymm4_two_three,
      Matrix.unitDiagSymm4_three_zero, Matrix.unitDiagSymm4_three_one,
      Matrix.unitDiagSymm4_three_two, Matrix.unitDiagSymm4_three_three]
  · exact isSpacelikeUnit_iff.mp (hunit 0)
  · rw [hcos.1, neg_neg]
  · rw [hcos.2.1, neg_neg]
  · rw [hcos.2.2.2.2, neg_neg]
  · rw [hcos.1, neg_neg, lorentzForm_comm]
  · exact isSpacelikeUnit_iff.mp (hunit 1)
  · rw [hcos.2.2.1, neg_neg]
  · rw [hcos.2.2.2.1, neg_neg]
  · rw [hcos.2.1, neg_neg, lorentzForm_comm]
  · rw [hcos.2.2.1, neg_neg, lorentzForm_comm]
  · exact isSpacelikeUnit_iff.mp (hunit 2)
  · rw [← hent.2.2.2.2.2, neg_neg]
  · rw [hcos.2.2.2.2, neg_neg, lorentzForm_comm]
  · rw [hcos.2.2.2.1, neg_neg, lorentzForm_comm]
  · rw [← hent.2.2.2.2.2, neg_neg, lorentzForm_comm]
  · exact isSpacelikeUnit_iff.mp (hunit 3)

private lemma normalCoordMatrix_shrinkNormal {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ} :
    normalCoordMatrix (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) =
      Matrix.diagonal (fun i ↦ (shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i)⁻¹) *
        normalCoordMatrix (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) *
        Matrix.diagonal ![r, 1, 1, 1] := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, normalCoordMatrix_apply, normalCoordMatrix_apply]
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [ambientCoord_zero, ambientCoord_zero]
    simp only [shrinkNormal, Prod.smul_fst, smul_eq_mul, Matrix.cons_val_zero]; ring
  · rw [ambientCoord_succ, ambientCoord_succ]
    have hk1 : (![r, 1, 1, 1] : Fin 4 → ℝ) k.succ = 1 := by fin_cases k <;> rfl
    simp only [shrinkNormal, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, hk1, mul_one]

/-- Automatic positivity of the opposite cofactor `c₃₄ = G.cofactor 2 3` from `c₂₂ > 0` and
`c₃₃ > 0` for any hyperbolic prism Gram matrix. -/
theorem prismGram_cofactor_two_three_pos {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (hc22 : 0 < (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2)
    (hc33 : 0 < (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3) :
    0 < (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 3 := by
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_two_three]
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_two_two] at hc22
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_three_three] at hc33
  have hid : 2 * (- -Real.cosh ℓ + -Real.cos θ₂ * -Real.cos θ₆ + -Real.cos θ₃ * -Real.cos θ₅ -
        -Real.cos θ₁ * -Real.cos θ₂ * -Real.cos θ₅ - -Real.cos θ₁ * -Real.cos θ₆ * -Real.cos θ₃ +
        -Real.cosh ℓ * (-Real.cos θ₁) ^ 2) =
      2 * (Real.cosh ℓ - 1) * Real.sin θ₁ ^ 2 +
      (1 - (-Real.cos θ₁) ^ 2 - (-Real.cos θ₆) ^ 2 - (-Real.cos θ₅) ^ 2 +
        2 * -Real.cos θ₁ * -Real.cos θ₆ * -Real.cos θ₅) +
      (1 - (-Real.cos θ₁) ^ 2 - (-Real.cos θ₂) ^ 2 - (-Real.cos θ₃) ^ 2 +
        2 * -Real.cos θ₁ * -Real.cos θ₂ * -Real.cos θ₃) +
      (Real.cos θ₂ + Real.cos θ₁ * Real.cos θ₃ + Real.cos θ₆ + Real.cos θ₁ * Real.cos θ₅) ^ 2 +
      (Real.sin θ₁ * (Real.cos θ₃ + Real.cos θ₅)) ^ 2 := by
    linear_combination (2 - 2 * Real.cosh ℓ - (Real.cos θ₃ + Real.cos θ₅) ^ 2) *
      Real.sin_sq_add_cos_sq θ₁
  linarith [sq_nonneg (Real.cos θ₂ + Real.cos θ₁ * Real.cos θ₃ + Real.cos θ₆ +
      Real.cos θ₁ * Real.cos θ₅), sq_nonneg (Real.sin θ₁ * (Real.cos θ₃ + Real.cos θ₅)),
    mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh ℓ)) (sq_nonneg (Real.sin θ₁))]

private lemma shrink_gram_invariants {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let Gr := prismGramMatrix (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
      (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r) (prismShrinkθ₆ θ₂ θ₆ ℓ r)
      (prismShrinkℓ ℓ r)
    let σ := shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r
    Gr.det = (r / (σ 0 * σ 1 * σ 3)) ^ 2 * G.det ∧
    (∀ i j : Fin 4, i = 0 ∨ i = 1 ∨ j = 0 ∨ j = 1 →
      Gr.cofactor i j = (r ^ 2 * σ i * σ j / (σ 0 * σ 1 * σ 3) ^ 2) * G.cofactor i j) ∧
    0 < Gr.cofactor 2 2 ∧ 0 < Gr.cofactor 3 3 := by
  have hr_cc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  let n := prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  let ñ := shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r
  let σ := shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := shrinkScale_pos hr_cc
  have hG_eq : normalGramMatrix n = prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ :=
    normalGramMatrix_prismNormal h
  have hGr_eq : normalGramMatrix ñ =
      prismGramMatrix (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
        (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r) (prismShrinkθ₆ θ₂ θ₆ ℓ r)
        (prismShrinkℓ ℓ r) := normalGramMatrix_shrinkNormal h hr_cc
  have hdet_n_ne : (normalCoordMatrix n).det ≠ 0 := by
    intro h0
    have := det_normalGramMatrix n; rw [hG_eq, h0, zero_pow two_ne_zero, neg_zero] at this
    exact h.det_neg.ne this
  have hli_n : LinearIndependent ℝ n :=
    linearIndependent_iff_det_normalCoordMatrix_ne_zero.mpr hdet_n_ne
  have hdet_coord : (normalCoordMatrix ñ).det =
      (r / (σ 0 * σ 1 * σ 3)) * (normalCoordMatrix n).det := by
    rw [normalCoordMatrix_shrinkNormal, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_four, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, shrinkScale_two]
    ring
  have hdet_eq : (normalGramMatrix ñ).det =
      (r / (σ 0 * σ 1 * σ 3)) ^ 2 * (normalGramMatrix n).det := by
    rw [det_normalGramMatrix, det_normalGramMatrix, hdet_coord]; ring
  have hdet_ñ_ne : (normalCoordMatrix ñ).det ≠ 0 := by
    rw [hdet_coord]
    exact mul_ne_zero (div_ne_zero hr.1.ne'
      (mul_ne_zero (mul_ne_zero (hσ_pos 0).ne' (hσ_pos 1).ne') (hσ_pos 3).ne')) hdet_n_ne
  have hli_ñ : LinearIndependent ℝ ñ :=
    linearIndependent_iff_det_normalCoordMatrix_ne_zero.mpr hdet_ñ_ne
  have hdual_ñ : ∀ i : Fin 4, dualFaceVec ñ i =
      σ i • (r⁻¹ * (dualFaceVec n i).1, (dualFaceVec n i).2) := fun i ↦ by
    refine (dualFaceVec_eq_of_lorentzForm hli_ñ fun j ↦ ?_).symm
    have h1 := lorentzForm_dualFaceVec_normal hli_n i j
    rw [lorentzForm_apply] at h1
    rw [lorentzForm_apply]
    simp only [ñ, shrinkNormal, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial]
    have hfact : (σ j)⁻¹ * (σ i * inner ℝ (dualFaceVec n i).2 (n j).2) -
        σ i * (r⁻¹ * (dualFaceVec n i).1) * ((σ j)⁻¹ * (r * (n j).1)) =
        σ i * (σ j)⁻¹ * (inner ℝ (dualFaceVec n i).2 (n j).2 - (dualFaceVec n i).1 * (n j).1) := by
      field_simp [hr.1.ne']
    dsimp only [σ, n] at hfact ⊢
    rw [hfact, h1]
    split_ifs with hij
    · subst hij; rw [mul_inv_cancel₀ (hσ_pos i).ne', one_mul]
    · ring
  have hdual_fst_zero : (dualFaceVec n 0).1 = 0 ∧ (dualFaceVec n 1).1 = 0 := by
    have htr := lorentzForm_prismTruncNormal_prismNormal h
    have hfst : ∀ (idx : Fin 2) (k : Fin 4),
        (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ idx).1 = 0 →
        lorentzForm (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ idx) (n k) ≠ 0 →
        (∀ j : Fin 4, j ≠ k → lorentzForm (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ idx) (n j) = 0) →
        (dualFaceVec n k).1 = 0 := fun idx k hu0 hne horth ↦ by
      have hdu := dualFaceVec_eq_of_lorentzForm hli_n (i := k)
        (u := (-(lorentzForm (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ idx) (n k)))⁻¹ •
          prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ idx) (fun j ↦ by
          rw [lorentzForm_comm, map_smul, smul_eq_mul, lorentzForm_comm (n j)]
          by_cases hj : k = j
          · subst hj; simp only [↓reduceIte, inv_neg, neg_mul]
            rw [inv_mul_cancel₀ hne]
          · rw [horth j (Ne.symm hj), mul_zero]; simp only [hj, ↓reduceIte])
      rw [← hdu, Prod.smul_fst, hu0, smul_zero]
    have hne0 : lorentzForm (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0) (n 0) ≠ 0 := by
      rw [lorentzForm_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
      simp only [n, prismTruncNormal_zero, prismNormal_zero, star_trivial, vec3_apply_zero,
        vec3_apply_one, vec3_apply_two, mul_zero, zero_mul, add_zero, sub_zero]
      exact mul_ne_zero
        (div_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr h.c11_neg)).ne' h.sinh_pos.ne')
        (neg_ne_zero.mpr (div_ne_zero
          (mul_ne_zero h.sinh_pos.ne' (Real.sqrt_pos.mpr (neg_pos.mpr h.det_neg)).ne')
          (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg h.c00_neg h.c11_neg)).ne'))
    have hne1 : lorentzForm (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1) (n 1) ≠ 0 := by
      rw [lorentzForm_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
      simp only [n, prismTruncNormal_one, prismNormal_one, star_trivial, vec3_apply_zero,
        vec3_apply_one, vec3_apply_two, mul_zero, zero_mul, zero_add, add_zero, sub_zero,
        mul_neg, mul_one]
      exact neg_ne_zero.mpr (div_ne_zero
        (Real.sqrt_pos.mpr (neg_pos.mpr h.det_neg)).ne'
        (Real.sqrt_pos.mpr (neg_pos.mpr h.c11_neg)).ne')
    refine ⟨hfst 0 0 (by rw [prismTruncNormal_zero]) hne0 (fun j hj ↦ by
        fin_cases j
        · exact absurd rfl hj
        · exact htr.1
        · exact htr.2.1
        · exact htr.2.2.1),
      hfst 1 1 (by rw [prismTruncNormal_one]) hne1 (fun j hj ↦ by
        fin_cases j
        · exact htr.2.2.2.1
        · exact absurd rfl hj
        · exact htr.2.2.2.2.1
        · exact htr.2.2.2.2.2)⟩
  have hcof_eq : ∀ {m : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hm : LinearIndependent ℝ m)
      (i j : Fin 4), (normalGramMatrix m).cofactor i j =
        (normalGramMatrix m).det * lorentzForm (dualFaceVec m i) (dualFaceVec m j) := by
    intro m hm i j
    have hdet_ne : (normalGramMatrix m).det ≠ 0 := (det_normalGramMatrix_neg hm).ne
    rw [lorentzForm_dualFaceVec_dualFaceVec hm i j]
    field_simp [hdet_ne]
  refine ⟨by rw [← hGr_eq, ← hG_eq]; exact hdet_eq, ?_, ?_, ?_⟩
  · intro i j hij
    rw [← hGr_eq, ← hG_eq, hcof_eq hli_ñ, hcof_eq hli_n, hdet_eq, hdual_ñ i, hdual_ñ j]
    have hfst0 : (dualFaceVec n i).1 * (dualFaceVec n j).1 = 0 := by
      rcases hij with rfl | rfl | rfl | rfl <;>
        simp [hdual_fst_zero.1, hdual_fst_zero.2]
    have hlf : lorentzForm (σ i • (r⁻¹ * (dualFaceVec n i).1, (dualFaceVec n i).2))
        (σ j • (r⁻¹ * (dualFaceVec n j).1, (dualFaceVec n j).2)) =
        σ i * σ j * lorentzForm (dualFaceVec n i) (dualFaceVec n j) := by
      simp only [lorentzForm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      have : σ i * (r⁻¹ * (dualFaceVec n i).1) * (σ j * (r⁻¹ * (dualFaceVec n j).1)) =
          σ i * σ j * r⁻¹ ^ 2 * ((dualFaceVec n i).1 * (dualFaceVec n j).1) := by ring
      rw [this, hfst0, mul_zero, sub_zero]
      have : (dualFaceVec n i).1 * (dualFaceVec n j).1 = 0 := hfst0
      linarith
    rw [hlf]; ring
  · rw [← hGr_eq, hcof_eq hli_ñ]
    have hdet_neg : (normalGramMatrix ñ).det < 0 := det_normalGramMatrix_neg hli_ñ
    have hneg_orig : lorentzForm (dualFaceVec n 2) (dualFaceVec n 2) < 0 := by
      have hc := hcof_eq hli_n 2 2; rw [hG_eq] at hc
      nlinarith [h.c22_pos, h.det_neg]
    have hle : lorentzForm (dualFaceVec ñ 2) (dualFaceVec ñ 2) ≤
        σ 2 ^ 2 * lorentzForm (dualFaceVec n 2) (dualFaceVec n 2) := by
      rw [hdual_ñ 2, lorentzForm_apply, lorentzForm_apply]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial]
      have hr2 : 1 ≤ (r⁻¹) ^ 2 := by
        rw [inv_pow, one_le_inv₀ (sq_pos_of_pos hr.1)]; nlinarith [hr.1, hr.2]
      nlinarith [sq_nonneg (σ 2 * (dualFaceVec n 2).1), sq_nonneg (σ 2),
        sq_nonneg (dualFaceVec n 2).1]
    exact mul_pos_of_neg_of_neg hdet_neg (lt_of_le_of_lt hle
      (mul_neg_of_pos_of_neg (sq_pos_of_pos (hσ_pos 2)) hneg_orig))
  · rw [← hGr_eq, hcof_eq hli_ñ]
    have hdet_neg : (normalGramMatrix ñ).det < 0 := det_normalGramMatrix_neg hli_ñ
    have hneg_orig : lorentzForm (dualFaceVec n 3) (dualFaceVec n 3) < 0 := by
      have hc := hcof_eq hli_n 3 3; rw [hG_eq] at hc
      nlinarith [h.c33_pos, h.det_neg]
    have hle : lorentzForm (dualFaceVec ñ 3) (dualFaceVec ñ 3) ≤
        σ 3 ^ 2 * lorentzForm (dualFaceVec n 3) (dualFaceVec n 3) := by
      rw [hdual_ñ 3, lorentzForm_apply, lorentzForm_apply]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial]
      have hr2 : 1 ≤ (r⁻¹) ^ 2 := by
        rw [inv_pow, one_le_inv₀ (sq_pos_of_pos hr.1)]; nlinarith [hr.1, hr.2]
      nlinarith [sq_nonneg (σ 3 * (dualFaceVec n 3).1), sq_nonneg (σ 3),
        sq_nonneg (dualFaceVec n 3).1]
    exact mul_pos_of_neg_of_neg hdet_neg (lt_of_le_of_lt hle
      (mul_neg_of_pos_of_neg (sq_pos_of_pos (hσ_pos 3)) hneg_orig))

end ShrinkAlgebra

/-! ### 3. Main Properties of the Beltrami–Klein Shrinking Family -/

section ShrinkTheorems

/-- At `r = 1`, the Beltrami–Klein homothety family recovers the original prism parameters
`(θ₁, θ₂, θ₃, θ₅, θ₆, ℓ)`. -/
theorem prismShrink_at_one {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1 = θ₁ ∧
    prismShrinkθ₂ θ₂ θ₆ ℓ 1 = θ₂ ∧
    prismShrinkθ₃ θ₃ θ₅ ℓ 1 = θ₃ ∧
    prismShrinkθ₅ θ₃ θ₅ ℓ 1 = θ₅ ∧
    prismShrinkθ₆ θ₂ θ₆ ℓ 1 = θ₆ ∧
    prismShrinkℓ ℓ 1 = ℓ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [prismShrinkθ₁_def, one_pow, sub_self, zero_mul, sub_zero, add_zero, Real.sqrt_one,
      mul_one, div_one]
    exact Real.arccos_cos h.1.1.le h.1.2.le
  · simp only [prismShrinkθ₂_def, one_pow, sub_self, zero_mul, add_zero, Real.sqrt_one, div_one]
    exact Real.arccos_cos h.2.1.1.le h.2.1.2.le
  · simp only [prismShrinkθ₃_def, one_pow, sub_self, zero_mul, add_zero, Real.sqrt_one, div_one]
    exact Real.arccos_cos h.2.2.1.1.le h.2.2.1.2.le
  · simp only [prismShrinkθ₅_def, one_pow, one_mul, sub_self, zero_mul, sub_zero, add_zero,
      Real.sqrt_one, mul_one, div_one]
    exact Real.arccos_cos h.2.2.2.1.1.le h.2.2.2.1.2.le
  · simp only [prismShrinkθ₆_def, one_pow, one_mul, sub_self, zero_mul, sub_zero, add_zero,
      Real.sqrt_one, mul_one, div_one]
    exact Real.arccos_cos h.2.2.2.2.1.1.le h.2.2.2.2.1.2.le
  · rw [prismShrinkℓ_def, one_mul, Real.artanh_tanh]

/-- Every point `r ∈ Set.Ioc 0 1` along the Beltrami–Klein homothety family defines a compact
hyperbolic quadrilateral prism. -/
theorem prismShrink_isCompact {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    IsCompactHyperbolicPrism
      (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
      (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
      (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r) := by
  have hr_cc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have hθ := prismShrink_angles_mem_Ioo h hr_cc
  have hcos := cos_prismShrink_eq h hr_cc
  have hent := lorentzForm_shrinkNormal_entries h hr_cc
  obtain ⟨hdet, hcof, hc22, hc33⟩ := shrink_gram_invariants h hr
  let σ := shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := shrinkScale_pos hr_cc
  have hden_pos : 0 < (σ 0 * σ 1 * σ 3) ^ 2 :=
    sq_pos_of_pos (mul_pos (mul_pos (hσ_pos 0) (hσ_pos 1)) (hσ_pos 3))
  have hℓ_pos : 0 < prismShrinkℓ ℓ r := by
    rw [prismShrinkℓ_def]
    refine Real.artanh_pos ⟨mul_pos hr.1 ?_, by linarith [(abs_lt.mp
      (abs_r_mul_tanh_lt_one h.2.2.2.2.2.1 hr_cc)).2]⟩
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos h.sinh_pos (Real.cosh_pos ℓ)
  have hch_r := cosh_prismShrinkℓ (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅) (θ₆ := θ₆)
    h.2.2.2.2.2.1 hr_cc
  have hσ3_sq : shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 3 ^ 2 =
      Real.cosh ℓ ^ 2 - r ^ 2 * Real.sinh ℓ ^ 2 := shrinkScale_three_sq hr_cc
  have hpos_factor : ∀ i j : Fin 4, 0 < r ^ 2 * σ i * σ j / (σ 0 * σ 1 * σ 3) ^ 2 := fun i j ↦
    div_pos (mul_pos (mul_pos (sq_pos_of_pos hr.1) (hσ_pos i)) (hσ_pos j)) hden_pos
  rw [isCompactHyperbolicPrism_def]
  refine ⟨hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1, hθ.2.2.2.2, hℓ_pos, ?_, ?_, ?_, hc22, hc33,
    ?_, ?_, ?_, ?_, prismGram_cofactor_two_three_pos hc22 hc33, ?_, ?_, ?_, ?_⟩
  · rw [hdet]
    exact mul_neg_of_pos_of_neg
      (sq_pos_of_pos (div_pos hr.1 (mul_pos (mul_pos (hσ_pos 0) (hσ_pos 1)) (hσ_pos 3)))) h.det_neg
  · rw [hcof 0 0 (Or.inl rfl)]; exact mul_neg_of_pos_of_neg (hpos_factor 0 0) h.c00_neg
  · rw [hcof 1 1 (Or.inr (Or.inl rfl))]; exact mul_neg_of_pos_of_neg (hpos_factor 1 1) h.c11_neg
  · rw [hcof 0 2 (Or.inl rfl)]; exact mul_pos (hpos_factor 0 2) h.c02_pos
  · rw [hcof 0 3 (Or.inl rfl)]; exact mul_pos (hpos_factor 0 3) h.c03_pos
  · rw [hcof 1 2 (Or.inr (Or.inl rfl))]; exact mul_pos (hpos_factor 1 2) h.c12_pos
  · rw [hcof 1 3 (Or.inr (Or.inl rfl))]; exact mul_pos (hpos_factor 1 3) h.c13_pos
  · rw [hcos.2.1, hcos.2.2.2.2, hent.2.1, hent.2.2.2.2.1, hch_r]
    have h0 : Real.cos θ₂ / σ 0 * (Real.cosh ℓ / σ 3) +
        (r ^ 2 * Real.cos θ₆ - (1 - r ^ 2) * Real.cos θ₂ * Real.cosh ℓ) / (σ 0 * σ 3) =
        r ^ 2 * (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / (σ 0 * σ 3) := by
      field_simp [(hσ_pos 0).ne', (hσ_pos 3).ne']; ring
    rw [h0]; exact div_pos (mul_pos (sq_pos_of_pos hr.1) h.t0_pos) (mul_pos (hσ_pos 0) (hσ_pos 3))
  · rw [hcos.2.2.1, hcos.2.2.2.1, hent.2.2.1, hent.2.2.2.1, hch_r]
    have h1 : Real.cos θ₃ / σ 1 * (Real.cosh ℓ / σ 3) +
        (r ^ 2 * Real.cos θ₅ - (1 - r ^ 2) * Real.cos θ₃ * Real.cosh ℓ) / (σ 1 * σ 3) =
        r ^ 2 * (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / (σ 1 * σ 3) := by
      field_simp [(hσ_pos 1).ne', (hσ_pos 3).ne']; ring
    rw [h1]; exact div_pos (mul_pos (sq_pos_of_pos hr.1) h.t1_pos) (mul_pos (hσ_pos 1) (hσ_pos 3))
  · rw [hcos.2.1, hcos.2.2.2.2, hent.2.1, hent.2.2.2.2.1, hch_r]
    have h0 : Real.cos θ₂ / σ 0 +
        (r ^ 2 * Real.cos θ₆ - (1 - r ^ 2) * Real.cos θ₂ * Real.cosh ℓ) / (σ 0 * σ 3) *
          (Real.cosh ℓ / σ 3) =
        r ^ 2 * (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) / (σ 0 * σ 3 ^ 2) := by
      field_simp [(hσ_pos 0).ne', (hσ_pos 3).ne']
      linear_combination Real.cos θ₂ * hσ3_sq + r ^ 2 * Real.cos θ₂ * Real.cosh_sq_sub_sinh_sq ℓ
    rw [h0]
    exact div_pos (mul_pos (sq_pos_of_pos hr.1) h.b0_pos)
      (mul_pos (hσ_pos 0) (sq_pos_of_pos (hσ_pos 3)))
  · rw [hcos.2.2.1, hcos.2.2.2.1, hent.2.2.1, hent.2.2.2.1, hch_r]
    have h1 : Real.cos θ₃ / σ 1 +
        (r ^ 2 * Real.cos θ₅ - (1 - r ^ 2) * Real.cos θ₃ * Real.cosh ℓ) / (σ 1 * σ 3) *
          (Real.cosh ℓ / σ 3) =
        r ^ 2 * (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) / (σ 1 * σ 3 ^ 2) := by
      field_simp [(hσ_pos 1).ne', (hσ_pos 3).ne']
      linear_combination Real.cos θ₃ * hσ3_sq + r ^ 2 * Real.cos θ₃ * Real.cosh_sq_sub_sinh_sq ℓ
    rw [h1]
    exact div_pos (mul_pos (sq_pos_of_pos hr.1) h.b1_pos)
      (mul_pos (hσ_pos 1) (sq_pos_of_pos (hσ_pos 3)))

/-- The altitude dihedral angle `prismMu` is identically constant along the Beltrami–Klein
homothety shrinking family `r ∈ Set.Ioc 0 1`. -/
theorem prismShrink_prismMu {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    prismMu (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
      (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
      (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r) =
      prismMu θ₁ θ₂ θ₃ θ₅ θ₆ ℓ := by
  obtain ⟨_, hcof, _, _⟩ := shrink_gram_invariants h hr
  have hr_cc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  let σ := shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r
  have hσ0 : 0 < σ 0 := shrinkScale_pos hr_cc 0
  have hσ1 : 0 < σ 1 := shrinkScale_pos hr_cc 1
  have hσ3 : 0 < σ 3 := shrinkScale_pos hr_cc 3
  have hfac_pos : 0 < r ^ 2 * σ 0 * σ 1 / (σ 0 * σ 1 * σ 3) ^ 2 :=
    div_pos (mul_pos (mul_pos (sq_pos_of_pos hr.1) hσ0) hσ1)
      (sq_pos_of_pos (mul_pos (mul_pos hσ0 hσ1) hσ3))
  simp only [prismMu_def]
  congr 1
  rw [hcof 0 1 (Or.inl rfl), hcof 0 0 (Or.inl rfl), hcof 1 1 (Or.inr (Or.inl rfl))]
  have hprod : (r ^ 2 * σ 0 * σ 0 / (σ 0 * σ 1 * σ 3) ^ 2 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
      (r ^ 2 * σ 1 * σ 1 / (σ 0 * σ 1 * σ 3) ^ 2 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) =
      (r ^ 2 * σ 0 * σ 1 / (σ 0 * σ 1 * σ 3) ^ 2) ^ 2 *
        ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) := by ring
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_pos.le]
  exact mul_div_mul_left _ _ hfac_pos.ne'

/-- Smoothness (differentiability) of all six shrinking-family parameters at every `r ∈ [0, 1]`. -/
theorem prismShrink_differentiableAt {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) r ∧
    DifferentiableAt ℝ (prismShrinkθ₂ θ₂ θ₆ ℓ) r ∧
    DifferentiableAt ℝ (prismShrinkθ₃ θ₃ θ₅ ℓ) r ∧
    DifferentiableAt ℝ (prismShrinkθ₅ θ₃ θ₅ ℓ) r ∧
    DifferentiableAt ℝ (prismShrinkθ₆ θ₂ θ₆ ℓ) r ∧
    DifferentiableAt ℝ (prismShrinkℓ ℓ) r := by
  have habs := abs_lorentzForm_shrinkNormal_lt_one h hr
  have hent := lorentzForm_shrinkNormal_entries h hr
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hσ_diff : ∀ c : ℝ,
      DifferentiableAt ℝ (fun t : ℝ ↦ Real.sqrt (1 + (1 - t ^ 2) * c ^ 2)) r := fun c ↦ by
    have hpos : 0 < 1 + (1 - r ^ 2) * c ^ 2 := by positivity
    exact (((differentiableAt_const 1).add (((differentiableAt_const 1).sub
      (differentiableAt_id.pow 2)).mul (differentiableAt_const (c ^ 2)))).sqrt hpos.ne')
  have hσ_ne : ∀ c : ℝ, Real.sqrt (1 + (1 - r ^ 2) * c ^ 2) ≠ 0 := fun c ↦
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have harc : ∀ {f : ℝ → ℝ}, DifferentiableAt ℝ f r → |f r| < 1 →
      DifferentiableAt ℝ (fun t ↦ Real.arccos (f t)) r := fun hf hlt ↦ by
    have hI := abs_lt.mp hlt
    exact ((Real.hasDerivAt_arccos hI.1.ne' hI.2.ne).comp r hf.hasDerivAt).differentiableAt
  let τ₀ := (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / Real.sinh ℓ
  let τ₁ := (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / Real.sinh ℓ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnum : DifferentiableAt ℝ (fun t : ℝ ↦ Real.cos θ₁ - (1 - t ^ 2) * τ₀ * τ₁) r := by
      fun_prop
    have hq := hnum.div ((hσ_diff τ₀).mul (hσ_diff τ₁)) (mul_ne_zero (hσ_ne τ₀) (hσ_ne τ₁))
    refine harc hq ?_
    rw [show (Real.cos θ₁ - (1 - r ^ 2) * τ₀ * τ₁) /
        (Real.sqrt (1 + (1 - r ^ 2) * τ₀ ^ 2) * Real.sqrt (1 + (1 - r ^ 2) * τ₁ ^ 2)) =
        -lorentzForm (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 0) (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 1) from
      hent.1.symm, abs_neg]
    exact habs.1
  · have hq := (differentiableAt_const (Real.cos θ₂)).div (hσ_diff τ₀) (hσ_ne τ₀)
    refine harc hq ?_
    rw [show Real.cos θ₂ / Real.sqrt (1 + (1 - r ^ 2) * τ₀ ^ 2) =
        -lorentzForm (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 0) (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 2) from
      hent.2.1.symm, abs_neg]
    exact habs.2.1
  · have hq := (differentiableAt_const (Real.cos θ₃)).div (hσ_diff τ₁) (hσ_ne τ₁)
    refine harc hq ?_
    rw [show Real.cos θ₃ / Real.sqrt (1 + (1 - r ^ 2) * τ₁ ^ 2) =
        -lorentzForm (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 1) (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 2) from
      hent.2.2.1.symm, abs_neg]
    exact habs.2.2.1
  · have hnum : DifferentiableAt ℝ
        (fun t : ℝ ↦ t ^ 2 * Real.cos θ₅ - (1 - t ^ 2) * Real.cos θ₃ * Real.cosh ℓ) r := by
      fun_prop
    have hq := hnum.div ((hσ_diff τ₁).mul (hσ_diff (Real.sinh ℓ)))
      (mul_ne_zero (hσ_ne τ₁) (hσ_ne (Real.sinh ℓ)))
    refine harc hq ?_
    rw [show (r ^ 2 * Real.cos θ₅ - (1 - r ^ 2) * Real.cos θ₃ * Real.cosh ℓ) /
        (Real.sqrt (1 + (1 - r ^ 2) * τ₁ ^ 2) * Real.sqrt (1 + (1 - r ^ 2) * Real.sinh ℓ ^ 2)) =
        -lorentzForm (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 1) (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 3) from
      hent.2.2.2.1.symm, abs_neg]
    exact habs.2.2.2.1
  · have hnum : DifferentiableAt ℝ
        (fun t : ℝ ↦ t ^ 2 * Real.cos θ₆ - (1 - t ^ 2) * Real.cos θ₂ * Real.cosh ℓ) r := by
      fun_prop
    have hq := hnum.div ((hσ_diff τ₀).mul (hσ_diff (Real.sinh ℓ)))
      (mul_ne_zero (hσ_ne τ₀) (hσ_ne (Real.sinh ℓ)))
    refine harc hq ?_
    rw [show (r ^ 2 * Real.cos θ₆ - (1 - r ^ 2) * Real.cos θ₂ * Real.cosh ℓ) /
        (Real.sqrt (1 + (1 - r ^ 2) * τ₀ ^ 2) * Real.sqrt (1 + (1 - r ^ 2) * Real.sinh ℓ ^ 2)) =
        -lorentzForm (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 0) (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r 3) from
      hent.2.2.2.2.1.symm, abs_neg]
    exact habs.2.2.2.2
  · have hlt := abs_lt.mp (abs_r_mul_tanh_lt_one h.2.2.2.2.2.1 hr)
    have hcont : Continuous (fun t : ℝ ↦ t * Real.tanh ℓ) := continuous_id.mul continuous_const
    have hmem : ∀ᶠ t in 𝓝 r, t * Real.tanh ℓ ∈ Set.Ioo (-1 : ℝ) 1 :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hlt)
    have hev : prismShrinkℓ ℓ =ᶠ[𝓝 r]
        fun t ↦ (1 / 2 : ℝ) * Real.log ((1 + t * Real.tanh ℓ) / (1 - t * Real.tanh ℓ)) :=
      hmem.mono fun t ht ↦ by rw [prismShrinkℓ_def, Real.artanh_eq_half_log ⟨ht.1.le, ht.2.le⟩]
    rw [hev.differentiableAt_iff]
    have hpos1 : 0 < 1 + r * Real.tanh ℓ := by linarith
    have hpos2 : 0 < 1 - r * Real.tanh ℓ := by linarith
    have hq : DifferentiableAt ℝ (fun t : ℝ ↦ (1 + t * Real.tanh ℓ) / (1 - t * Real.tanh ℓ)) r :=
      ((differentiableAt_const 1).add (differentiableAt_id.mul (differentiableAt_const _))).div
        ((differentiableAt_const 1).sub (differentiableAt_id.mul (differentiableAt_const _)))
        hpos2.ne'
    exact (differentiableAt_const _).mul (hq.log (div_pos hpos1 hpos2).ne')

/-- Continuity of all six shrinking-family parameters on `[0, 1]`. -/
theorem prismShrink_continuousOn {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    ContinuousOn (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (Set.Icc 0 1) ∧
    ContinuousOn (prismShrinkθ₂ θ₂ θ₆ ℓ) (Set.Icc 0 1) ∧
    ContinuousOn (prismShrinkθ₃ θ₃ θ₅ ℓ) (Set.Icc 0 1) ∧
    ContinuousOn (prismShrinkθ₅ θ₃ θ₅ ℓ) (Set.Icc 0 1) ∧
    ContinuousOn (prismShrinkθ₆ θ₂ θ₆ ℓ) (Set.Icc 0 1) ∧
    ContinuousOn (prismShrinkℓ ℓ) (Set.Icc 0 1) :=
  ⟨fun _ hr ↦ (prismShrink_differentiableAt h hr).1.continuousAt.continuousWithinAt,
   fun _ hr ↦ (prismShrink_differentiableAt h hr).2.1.continuousAt.continuousWithinAt,
   fun _ hr ↦ (prismShrink_differentiableAt h hr).2.2.1.continuousAt.continuousWithinAt,
   fun _ hr ↦ (prismShrink_differentiableAt h hr).2.2.2.1.continuousAt.continuousWithinAt,
   fun _ hr ↦ (prismShrink_differentiableAt h hr).2.2.2.2.1.continuousAt.continuousWithinAt,
   fun _ hr ↦ (prismShrink_differentiableAt h hr).2.2.2.2.2.continuousAt.continuousWithinAt⟩

/-- Euclidean right-prism limit as `r → 0⁺`: `(θ₁ r, θ₂ r, θ₃ r, θ₅ r, θ₆ r, ℓ r)` converges to
`(θ₁₀, θ₂₀, θ₃₀, π - θ₃₀, π - θ₂₀, 0)` with `θ₂₀, θ₃₀ ∈ (0, π)`. -/
theorem prismShrink_tendsto_zero {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    ∃ θ₁₀ θ₂₀ θ₃₀ : ℝ,
      θ₂₀ ∈ Set.Ioo 0 Real.pi ∧ θ₃₀ ∈ Set.Ioo 0 Real.pi ∧
      Tendsto (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (𝓝[>] 0) (𝓝 θ₁₀) ∧
      Tendsto (prismShrinkθ₂ θ₂ θ₆ ℓ) (𝓝[>] 0) (𝓝 θ₂₀) ∧
      Tendsto (prismShrinkθ₃ θ₃ θ₅ ℓ) (𝓝[>] 0) (𝓝 θ₃₀) ∧
      Tendsto (prismShrinkθ₅ θ₃ θ₅ ℓ) (𝓝[>] 0) (𝓝 (Real.pi - θ₃₀)) ∧
      Tendsto (prismShrinkθ₆ θ₂ θ₆ ℓ) (𝓝[>] 0) (𝓝 (Real.pi - θ₂₀)) ∧
      Tendsto (prismShrinkℓ ℓ) (𝓝[>] 0) (𝓝 0) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdiff := prismShrink_differentiableAt h h0_mem
  have hθ0 := prismShrink_angles_mem_Ioo h h0_mem
  have hsqrt_ch : Real.sqrt (1 + (1 - (0 : ℝ) ^ 2) * Real.sinh ℓ ^ 2) = Real.cosh ℓ := by
    have h1 : 1 + (1 - (0 : ℝ) ^ 2) * Real.sinh ℓ ^ 2 = Real.cosh ℓ ^ 2 := by
      linear_combination -Real.cosh_sq_sub_sinh_sq ℓ
    rw [h1, Real.sqrt_sq (Real.cosh_pos ℓ).le]
  have hch_ne : Real.cosh ℓ ≠ 0 := (Real.cosh_pos ℓ).ne'
  have h5_eq : prismShrinkθ₅ θ₃ θ₅ ℓ 0 = Real.pi - prismShrinkθ₃ θ₃ θ₅ ℓ 0 := by
    rw [prismShrinkθ₅_def, prismShrinkθ₃_def, hsqrt_ch, ← Real.arccos_neg]
    congr 1; field_simp [hch_ne]; ring
  have h6_eq : prismShrinkθ₆ θ₂ θ₆ ℓ 0 = Real.pi - prismShrinkθ₂ θ₂ θ₆ ℓ 0 := by
    rw [prismShrinkθ₆_def, prismShrinkθ₂_def, hsqrt_ch, ← Real.arccos_neg]
    congr 1; field_simp [hch_ne]; ring
  have hℓ_eq : prismShrinkℓ ℓ 0 = 0 := prismShrinkℓ_zero ℓ
  refine ⟨prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0, prismShrinkθ₂ θ₂ θ₆ ℓ 0, prismShrinkθ₃ θ₃ θ₅ ℓ 0,
    hθ0.2.1, hθ0.2.2.1,
    hdiff.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hdiff.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hdiff.2.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_, ?_, ?_⟩
  · have hlim := hdiff.2.2.2.1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h5_eq] at hlim
  · have hlim := hdiff.2.2.2.2.1.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h6_eq] at hlim
  · have hlim := hdiff.2.2.2.2.2.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [hℓ_eq] at hlim

private lemma prismNormal_shrink_eq {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    prismNormal (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
      (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
      (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r) = shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r ∧
    prismTruncNormal (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
      (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
      (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r) = prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ := by
  have hr_cc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have hcos := cos_prismShrink_eq h hr_cc
  have hent := lorentzForm_shrinkNormal_entries h hr_cc
  obtain ⟨hdet, hcof, _, _⟩ := shrink_gram_invariants h hr
  let σ := shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r
  have hσ0 : 0 < σ 0 := shrinkScale_pos hr_cc 0
  have hσ1 : 0 < σ 1 := shrinkScale_pos hr_cc 1
  have hσ3 : 0 < σ 3 := shrinkScale_pos hr_cc 3
  have hsl_r := sinh_prismShrinkℓ (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅) (θ₆ := θ₆)
    h.2.2.2.2.2.1 hr_cc
  have hch_r := cosh_prismShrinkℓ (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅) (θ₆ := θ₆)
    h.2.2.2.2.2.1 hr_cc
  have hc11_r : Real.sqrt (-(prismGramMatrix (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r)
        (prismShrinkθ₂ θ₂ θ₆ ℓ r) (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
        (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r)).cofactor 1 1) =
      r / (σ 0 * σ 3) * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) := by
    rw [hcof 1 1 (Or.inr (Or.inl rfl))]
    have heq : -(r ^ 2 * σ 1 * σ 1 / (σ 0 * σ 1 * σ 3) ^ 2 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) =
        (r / (σ 0 * σ 3)) ^ 2 * -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := by
      rw [← mul_neg]; congr 1; field_simp [hσ0.ne', hσ1.ne', hσ3.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hr.1 (mul_pos hσ0 hσ3)).le]
  have hdet_r : Real.sqrt (-(prismGramMatrix (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r)
        (prismShrinkθ₂ θ₂ θ₆ ℓ r) (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
        (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r)).det) =
      r / (σ 0 * σ 1 * σ 3) * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) := by
    rw [hdet, ← mul_neg, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_pos hr.1 (mul_pos (mul_pos hσ0 hσ1) hσ3)).le]
  have hden_r : Real.sqrt ((prismGramMatrix (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r)
        (prismShrinkθ₂ θ₂ θ₆ ℓ r) (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
        (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r)).cofactor 0 0 *
      (prismGramMatrix (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
        (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r) (prismShrinkθ₆ θ₂ θ₆ ℓ r)
        (prismShrinkℓ ℓ r)).cofactor 1 1) =
      r ^ 2 / (σ 0 * σ 1 * σ 3 ^ 2) * Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) := by
    rw [hcof 0 0 (Or.inl rfl), hcof 1 1 (Or.inr (Or.inl rfl))]
    have heq : (r ^ 2 * σ 0 * σ 0 / (σ 0 * σ 1 * σ 3) ^ 2 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
        (r ^ 2 * σ 1 * σ 1 / (σ 0 * σ 1 * σ 3) ^ 2 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) =
        (r ^ 2 / (σ 0 * σ 1 * σ 3 ^ 2)) ^ 2 *
          ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
            (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) := by
      field_simp [hσ0.ne', hσ1.ne', hσ3.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
      (div_pos (sq_pos_of_pos hr.1) (mul_pos (mul_pos hσ0 hσ1) (sq_pos_of_pos hσ3))).le]
  have hs1_ne := (Real.sqrt_pos.mpr (neg_pos.mpr h.c11_neg)).ne'
  have hden_ne := (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg h.c00_neg h.c11_neg)).ne'
  have hsl_ne := h.sinh_pos.ne'
  dsimp only [σ] at hσ0 hσ1 hσ3 hc11_r hdet_r hden_r
  refine ⟨funext fun i ↦ ?_, funext fun k ↦ ?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · apply Prod.ext
      · rw [prismNormal_zero, shrinkNormal, Prod.smul_fst, smul_eq_mul, prismNormal_zero,
          hcos.2.1, hcos.2.2.2.2, hent.2.1, hent.2.2.2.2.1, hch_r, hsl_r]
        field_simp [hσ0.ne', hσ3.ne', hr.1.ne', hsl_ne]; ring
      · ext a; fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · simp only [prismNormal_zero, shrinkNormal, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
            vec3_apply_zero, hc11_r, hsl_r]
          field_simp [hσ0.ne', hσ3.ne', hr.1.ne', hsl_ne]
        · simp [prismNormal_zero, shrinkNormal, vec3_apply_one]
        · rw [prismNormal_zero, hcos.2.1, hent.2.1]
          simp only [shrinkNormal, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, prismNormal_zero,
            vec3_apply_two]
          ring
    · apply Prod.ext
      · rw [prismNormal_one, shrinkNormal, Prod.smul_fst, smul_eq_mul, prismNormal_one,
          hcos.2.2.1, hcos.2.2.2.1, hent.2.2.1, hent.2.2.2.1, hch_r, hsl_r]
        field_simp [hσ1.ne', hσ3.ne', hr.1.ne', hsl_ne]; ring
      · ext a; fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · simp only [prismNormal_one, shrinkNormal, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
            vec3_apply_zero, hcof 0 1 (Or.inl rfl), hsl_r, hc11_r]
          field_simp [hσ0.ne', hσ1.ne', hσ3.ne', hr.1.ne', hsl_ne, hs1_ne]
        · simp only [prismNormal_one, shrinkNormal, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
            vec3_apply_one, hdet_r, hc11_r]
          field_simp [hσ0.ne', hσ1.ne', hσ3.ne', hr.1.ne', hs1_ne]
        · rw [prismNormal_one, hcos.2.2.1, hent.2.2.1]
          simp only [shrinkNormal, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, prismNormal_one,
            vec3_apply_two]
          ring
    · simp [prismNormal_two, shrinkNormal, shrinkScale_two]
    · apply Prod.ext
      · simp only [prismNormal_three, shrinkNormal, Prod.smul_fst, smul_eq_mul, hsl_r]; ring
      · ext a; fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · simp [prismNormal_three, shrinkNormal, vec3_apply_zero]
        · simp [prismNormal_three, shrinkNormal, vec3_apply_one]
        · simp only [prismNormal_three, shrinkNormal, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
            vec3_apply_two, hch_r]; ring
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · apply Prod.ext
      · simp [prismTruncNormal_zero]
      · ext a; fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · simp only [prismTruncNormal_zero, vec3_apply_zero, hsl_r, hdet_r, hden_r]
          field_simp [hσ0.ne', hσ1.ne', hσ3.ne', hr.1.ne', hden_ne]
        · simp only [prismTruncNormal_zero, vec3_apply_one, hcof 0 1 (Or.inl rfl), hden_r]
          field_simp [hσ0.ne', hσ1.ne', hσ3.ne', hr.1.ne', hden_ne]
        · simp [prismTruncNormal_zero, vec3_apply_two]
    · simp [prismTruncNormal_one]

/-- Exact Beltrami–Klein homothety law: for every `r ∈ Set.Ioc 0 1`, `prismKleinRegion (shrink r)`
is the `r`-homothety of `prismKleinRegion`. -/
theorem prismShrink_kleinRegion {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ prismKleinRegion (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
        (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
        (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r) ↔
      r⁻¹ • y ∈ prismKleinRegion θ₁ θ₂ θ₃ θ₅ θ₆ ℓ := by
  have hr_cc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  obtain ⟨hn_eq, hu_eq⟩ := prismNormal_shrink_eq h hr
  simp only [mem_prismKleinRegion_iff, hn_eq, hu_eq]
  have hlf_n : ∀ i : Fin 4,
      lorentzForm (1, y) (shrinkNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i) =
        (shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i)⁻¹ * r *
          lorentzForm (1, r⁻¹ • y) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i) := fun i ↦ by
    simp only [shrinkNormal, lorentzForm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    field_simp [hr.1.ne']
  have hlf_u : ∀ k : Fin 2,
      lorentzForm (1, y) (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k) =
        r * lorentzForm (1, r⁻¹ • y) (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k) := fun k ↦ by
    have hk0 : (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k).1 = 0 := by
      fin_cases k <;> simp [prismTruncNormal_zero, prismTruncNormal_one]
    simp only [lorentzForm_apply, hk0, mul_zero, sub_zero, inner_smul_left, starRingEnd_apply,
      star_trivial]
    field_simp [hr.1.ne']
  constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
  · have hpos : 0 < (shrinkScale θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r i)⁻¹ * r :=
      mul_pos (inv_pos.mpr (shrinkScale_pos hr_cc i)) hr.1
    have hi := h1 i; rw [hlf_n i] at hi
    exact nonpos_of_mul_nonpos_right hi hpos
  · have hk := h2 k; rw [hlf_u k] at hk
    exact nonpos_of_mul_nonpos_right hk hr.1
  · rw [hlf_n i]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (inv_pos.mpr (shrinkScale_pos hr_cc i)) hr.1).le (h1 i)
  · rw [hlf_u k]
    exact mul_nonpos_of_nonneg_of_nonpos hr.1.le (h2 k)

/-- The hyperbolic volume along the Beltrami–Klein homothety shrinking family tends to `0` as
`r → 0⁺`. -/
theorem tendsto_prismVolume_shrink_zero {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    Tendsto (fun r ↦ prismVolume (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
      (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
      (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r)) (𝓝[>] 0) (𝓝 0) := by
  set R : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun m : Fin 8 ↦ ‖prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m‖)
  have hR_nn : 0 ≤ R :=
    le_trans (norm_nonneg _) (Finset.le_sup' (f := fun m : Fin 8 ↦
      ‖prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m‖) (Finset.mem_univ (0 : Fin 8)))
  have hR_lt : R < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun m _ ↦ norm_prismKleinVertex_lt_one h m
  have hsub_orig : prismKleinRegion θ₁ θ₂ θ₃ θ₅ θ₆ ℓ ⊆ Metric.closedBall 0 R := by
    rw [prismKleinRegion_eq_iUnion_kleinSimplexHull h]
    refine Set.iUnion_subset fun k ↦ ?_
    rw [kleinSimplexHull_def]
    refine convexHull_min ?_ (convex_closedBall 0 R)
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [prismSimplex_def, kleinCoord_prismVertex, Metric.mem_closedBall, dist_zero_right]
    exact Finset.le_sup' (f := fun m : Fin 8 ↦ ‖prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m‖)
      (Finset.mem_univ _)
  set C : ℝ := (1 - R ^ 2) ^ (-2 : ℝ) *
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal
  have h1R : 0 < 1 - R ^ 2 := by nlinarith
  have hle : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ prismVolume (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
        (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
        (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r) ∧
      prismVolume (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
        (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
        (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r) ≤ C * (r * R) ^ 3 := by
    intro r hr
    refine ⟨(prismVolume_pos (prismShrink_isCompact h hr)).le, ?_⟩
    have hsub_r : prismKleinRegion (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
        (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
        (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r) ⊆ Metric.closedBall 0 (r * R) := by
      intro y hy
      have hy' := hsub_orig ((prismShrink_kleinRegion h hr).mp hy)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hr.1] at hy'
      rw [Metric.mem_closedBall, dist_zero_right]
      have := mul_le_mul_of_nonneg_left hy' hr.1.le
      rwa [← mul_assoc, mul_inv_cancel₀ hr.1.ne', one_mul] at this
    have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (r * R) ⊆
        Metric.ball 0 1 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]; nlinarith [hr.1, hr.2]
    have hint : IntegrableOn (kleinVolumeDensity 3) (Metric.closedBall 0 (r * R)) volume :=
      ((continuousOn_kleinVolumeDensity 3).mono hball_sub).integrableOn_compact
        (isCompact_closedBall 0 (r * R))
    have h1 : prismVolume (prismShrinkθ₁ θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) (prismShrinkθ₂ θ₂ θ₆ ℓ r)
        (prismShrinkθ₃ θ₃ θ₅ ℓ r) (prismShrinkθ₅ θ₃ θ₅ ℓ r)
        (prismShrinkθ₆ θ₂ θ₆ ℓ r) (prismShrinkℓ ℓ r) ≤
        ∫ x in Metric.closedBall 0 (r * R), kleinVolumeDensity 3 x := by
      have hm : kleinVolumeMeasure 3 (Metric.closedBall 0 (r * R)) =
          ENNReal.ofReal (∫ x in Metric.closedBall 0 (r * R), kleinVolumeDensity 3 x) := by
        rw [kleinVolumeMeasure_apply measurableSet_closedBall,
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (kleinVolumeDensity_nonneg 3))]
      have hreal : (kleinVolumeMeasure 3).real (Metric.closedBall 0 (r * R)) =
          ∫ x in Metric.closedBall 0 (r * R), kleinVolumeDensity 3 x := by
        rw [Measure.real, hm,
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_closedBall fun x _ ↦
            kleinVolumeDensity_nonneg 3 x)]
      rw [prismVolume_def, ← hreal]
      exact measureReal_mono hsub_r (by rw [hm]; exact ENNReal.ofReal_ne_top)
    have h2 : ∫ x in Metric.closedBall 0 (r * R), kleinVolumeDensity 3 x ≤
        ∫ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (r * R),
          (1 - R ^ 2) ^ (-2 : ℝ) := by
      refine setIntegral_mono_on hint
        (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall ?_
      intro x hx
      have hx_le : ‖x‖ ≤ R := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx; nlinarith [hr.1, hr.2]
      have hx_lt : ‖x‖ < 1 := lt_of_le_of_lt hx_le hR_lt
      rw [kleinVolumeDensity_def, show -((3 : ℕ) + 1 : ℝ) / 2 = (-2 : ℝ) by norm_num]
      simp only [hx_lt, ↓reduceIte]
      exact Real.rpow_le_rpow_of_nonpos h1R (by nlinarith [norm_nonneg x]) (by norm_num)
    have h3 : ∫ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (r * R),
        (1 - R ^ 2) ^ (-2 : ℝ) = C * (r * R) ^ 3 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real,
        Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin 3)) (mul_nonneg hr.1.le hR_nn),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hr.1.le hR_nn) 3)]
      dsimp only [C]; ring
    linarith
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (hev.mono fun r hr ↦ (hle r hr).1) (hev.mono fun r hr ↦ (hle r hr).2)
  have hlim : Tendsto (fun r : ℝ ↦ C * (r * R) ^ 3) (𝓝 (0 : ℝ)) (𝓝 (C * (0 * R) ^ 3)) :=
    ((continuous_const.mul ((continuous_id.mul continuous_const).pow 3)).continuousAt).tendsto
  simpa using hlim.mono_left nhdsWithin_le_nhds

end ShrinkTheorems

end TauCeti.Hyperboloid
