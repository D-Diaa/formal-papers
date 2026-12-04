module

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Geometry.Euclidean.Circumcenter

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Planar Signed Menger Curvature

This module develops signed and unsigned Menger curvature for triples of points in the Euclidean
plane `EuclideanSpace ℝ (Fin 2)`:

1. **Definitions, coordinate expansion, and degeneracy**: `signedMengerCurvature`,
   `mengerCurvature`, determinant/shoelace coordinate expansion, square-root squared-distance
   denominator form, collinearity characterization, and orientation sign equivalence.
2. **Symmetry, rigid-motion invariance, and scaling**: alternating $S_3$ symmetry of signed Menger
   curvature, full $S_3$ symmetry of unsigned Menger curvature, translation and `planarRot`
   invariance, and degree-$(-1)$ positive scaling homogeneity.
3. **Exact circumradius and circle evaluation**: reciprocal-circumradius identity
   `mengerCurvature p q r = R⁻¹` on any circle of radius `R > 0`, bridge to Mathlib's
   `Affine.Triangle.circumradius`, and counterclockwise signed evaluation `R⁻¹` for ordered circle
   angles.
4. **Signed three-point limit**: convergence of `signedMengerCurvature (γ t₁) (γ t₂) (γ t₃)` to
   `planarSignedCurvature γ t₀` as ordered triples `t₁ < t₂ < t₃` approach `(t₀, t₀, t₀)` along any
   regular $C^2$ planar curve.
5. **Concrete witnesses**: positive, negative, and collinear curvature evaluations in
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `PaperLib.EuclideanGeometry.signedMengerCurvature`,
  `PaperLib.EuclideanGeometry.mengerCurvature`,
  `PaperLib.EuclideanGeometry.signedMengerCurvature_eq_coords`,
  `PaperLib.EuclideanGeometry.signedMengerCurvature_eq_sqrt_sq`.
* `PaperLib.EuclideanGeometry.signedMengerCurvature_eq_zero_iff`,
  `PaperLib.EuclideanGeometry.signedMengerCurvature_pos_iff`,
  `PaperLib.EuclideanGeometry.signedMengerCurvature_neg_iff`.
* `PaperLib.EuclideanGeometry.signedMengerCurvature_cycle`,
  `PaperLib.EuclideanGeometry.signedMengerCurvature_swap_left`,
  `PaperLib.EuclideanGeometry.signedMengerCurvature_swap_right`,
  `PaperLib.EuclideanGeometry.signedMengerCurvature_reverse`,
  `PaperLib.EuclideanGeometry.signedMengerCurvature_add_const`,
  `PaperLib.EuclideanGeometry.signedMengerCurvature_planarRot`,
  `PaperLib.EuclideanGeometry.signedMengerCurvature_smul`.
* `PaperLib.EuclideanGeometry.mengerCurvature_of_dist_eq`,
  `PaperLib.EuclideanGeometry.signedMengerCurvature_circle_ccw`,
  `PaperLib.EuclideanGeometry.mengerCurvature_eq_inv_circumradius`.
* `PaperLib.EuclideanGeometry.neBot_nhdsWithin_orderedTriple`,
  `PaperLib.EuclideanGeometry.tendsto_signedMengerCurvature_ordered`.
-/

public section

open Filter Topology EuclideanGeometry
open scoped Real InnerProductSpace EuclideanSpace

namespace PaperLib.EuclideanGeometry

/-! ### Section 1: Definitions, Coordinate Expansion, and Degeneracy -/

section Defs

/-- The signed Menger curvature of an ordered triple of points `(p, q, r)` in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`, defined as twice the signed area of triangle `(p, q, r)` divided by the
product of its three side lengths (`0` if two points coincide). -/
noncomputable def signedMengerCurvature (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * planarCross (q - p) (r - p) / (dist p q * dist q r * dist r p)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.signedMengerCurvature`. -/
theorem signedMengerCurvature_def (p q r : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature p q r =
      2 * planarCross (q - p) (r - p) / (dist p q * dist q r * dist r p) := by rfl

/-- The unsigned Menger curvature of three points `(p, q, r)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mengerCurvature (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |signedMengerCurvature p q r|

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.mengerCurvature`. -/
theorem mengerCurvature_def (p q r : EuclideanSpace ℝ (Fin 2)) :
    mengerCurvature p q r = |signedMengerCurvature p q r| := by rfl

theorem mengerCurvature_nonneg (p q r : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ mengerCurvature p q r :=
  abs_nonneg _

@[simp, grind =]
theorem abs_signedMengerCurvature (p q r : EuclideanSpace ℝ (Fin 2)) :
    |signedMengerCurvature p q r| = mengerCurvature p q r := by rfl

private lemma fin2_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply]
  ring

private lemma planarCross_sub_eq_coords (p q r : EuclideanSpace ℝ (Fin 2)) :
    planarCross (q - p) (r - p) =
      p 0 * q 1 + q 0 * r 1 + r 0 * p 1 - p 0 * r 1 - q 0 * p 1 - r 0 * q 1 := by
  rw [planarCross_def]
  simp only [PiLp.sub_apply]
  ring

private lemma planarCross_sub_eq_sub_right (p q r : EuclideanSpace ℝ (Fin 2)) :
    planarCross (q - p) (r - p) = planarCross (q - p) (r - q) := by
  have h : r - p = (q - p) + (r - q) := by abel
  rw [h, planarCross_add_right, planarCross_self, zero_add]

/-- Cartesian coordinate expansion (shoelace formula) of `signedMengerCurvature`. -/
theorem signedMengerCurvature_eq_coords (p q r : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature p q r =
      2 * (p 0 * q 1 + q 0 * r 1 + r 0 * p 1 - p 0 * r 1 - q 0 * p 1 - r 0 * q 1) /
        (dist p q * dist q r * dist r p) := by
  rw [signedMengerCurvature_def, planarCross_sub_eq_coords]

/-- Square-root squared-distance form of `signedMengerCurvature`, matching the circumcircle
curvature formula in Cartesian coordinates. -/
theorem signedMengerCurvature_eq_sqrt_sq (p q r : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature p q r =
      2 * (p 0 * q 1 + q 0 * r 1 + r 0 * p 1 - p 0 * r 1 - q 0 * p 1 - r 0 * q 1) /
        Real.sqrt (((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) *
          ((r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2) *
          ((p 0 - r 0) ^ 2 + (p 1 - r 1) ^ 2)) := by
  rw [signedMengerCurvature_eq_coords]
  congr 1
  rw [← fin2_dist_sq p q, ← fin2_dist_sq q r, ← fin2_dist_sq r p,
    Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq dist_nonneg,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg]

@[simp]
theorem signedMengerCurvature_self_left (p r : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature p p r = 0 := by
  simp [signedMengerCurvature_def]

@[simp]
theorem signedMengerCurvature_self_right (p q : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature p q q = 0 := by
  simp [signedMengerCurvature_def]

@[simp]
theorem signedMengerCurvature_self_outer (p q : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature p q p = 0 := by
  simp [signedMengerCurvature_def]

private lemma dist_prod_pos {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    0 < dist p q * dist q r * dist r p :=
  mul_pos (mul_pos (dist_pos.mpr hpq) (dist_pos.mpr hqr)) (dist_pos.mpr hrp)

/-- For pairwise distinct points `p, q, r`, `signedMengerCurvature p q r = 0` if and only if
`{p, q, r}` is collinear. -/
theorem signedMengerCurvature_eq_zero_iff {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    signedMengerCurvature p q r = 0 ↔ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hden : dist p q * dist q r * dist r p ≠ 0 := (dist_prod_pos hpq hqr hrp).ne'
  rw [signedMengerCurvature_def, div_eq_zero_iff, or_iff_left hden, mul_eq_zero,
    or_iff_right (by norm_num : (2 : ℝ) ≠ 0), ← not_iff_not]
  exact planarCross_ne_zero_iff_not_collinear p q r

/-- For pairwise distinct points `p, q, r`, `signedMengerCurvature p q r > 0` if and only if
`planarCross (q - p) (r - p) > 0` (counterclockwise orientation). -/
theorem signedMengerCurvature_pos_iff {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    0 < signedMengerCurvature p q r ↔ 0 < planarCross (q - p) (r - p) := by
  have hden := dist_prod_pos hpq hqr hrp
  rw [signedMengerCurvature_def, div_pos_iff_of_pos_right hden]
  constructor <;> intro h <;> linarith

/-- For pairwise distinct points `p, q, r`, `signedMengerCurvature p q r < 0` if and only if
`planarCross (q - p) (r - p) < 0` (clockwise orientation). -/
theorem signedMengerCurvature_neg_iff {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    signedMengerCurvature p q r < 0 ↔ planarCross (q - p) (r - p) < 0 := by
  have hden := dist_prod_pos hpq hqr hrp
  rw [signedMengerCurvature_def, div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inr ⟨by linarith, hden⟩

/-- If `{p, q, r}` is collinear, then `signedMengerCurvature p q r = 0`. -/
theorem signedMengerCurvature_eq_zero_of_collinear {p q r : EuclideanSpace ℝ (Fin 2)}
    (h : Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) :
    signedMengerCurvature p q r = 0 := by
  by_cases hpq : p = q
  · subst hpq; simp
  by_cases hqr : q = r
  · subst hqr; simp
  by_cases hrp : r = p
  · subst hrp; simp
  exact (signedMengerCurvature_eq_zero_iff hpq hqr hrp).mpr h

end Defs

/-! ### Section 2: Symmetry, Direct Isometry Invariance, and Scaling -/

section SymmetryInvariance

/-- Cyclic invariance of signed Menger curvature. -/
theorem signedMengerCurvature_cycle (p q r : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature q r p = signedMengerCurvature p q r := by
  rw [signedMengerCurvature_eq_coords, signedMengerCurvature_eq_coords]
  congr 1
  · ring
  · ring

/-- Transposing the first two points negates signed Menger curvature. -/
theorem signedMengerCurvature_swap_left (p q r : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature q p r = -signedMengerCurvature p q r := by
  rw [signedMengerCurvature_eq_coords, signedMengerCurvature_eq_coords, ← neg_div,
    dist_comm q p, dist_comm p r, dist_comm r q]
  congr 1
  · ring
  · ring

/-- Transposing the last two points negates signed Menger curvature. -/
theorem signedMengerCurvature_swap_right (p q r : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature p r q = -signedMengerCurvature p q r := by
  calc
    signedMengerCurvature p r q = signedMengerCurvature r q p :=
      (signedMengerCurvature_cycle p r q).symm
    _ = signedMengerCurvature q p r := (signedMengerCurvature_cycle r q p).symm
    _ = -signedMengerCurvature p q r := signedMengerCurvature_swap_left p q r

/-- Reversing the order of the three points negates signed Menger curvature. -/
theorem signedMengerCurvature_reverse (p q r : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature r q p = -signedMengerCurvature p q r := by
  rw [signedMengerCurvature_cycle p r q, signedMengerCurvature_swap_right]

/-- Cyclic invariance of unsigned Menger curvature. -/
theorem mengerCurvature_cycle (p q r : EuclideanSpace ℝ (Fin 2)) :
    mengerCurvature q r p = mengerCurvature p q r := by
  rw [mengerCurvature_def, signedMengerCurvature_cycle, mengerCurvature_def]

/-- Unsigned Menger curvature is invariant under swapping the first two points. -/
theorem mengerCurvature_swap_left (p q r : EuclideanSpace ℝ (Fin 2)) :
    mengerCurvature q p r = mengerCurvature p q r := by
  rw [mengerCurvature_def, signedMengerCurvature_swap_left, abs_neg, mengerCurvature_def]

/-- Unsigned Menger curvature is invariant under swapping the last two points. -/
theorem mengerCurvature_swap_right (p q r : EuclideanSpace ℝ (Fin 2)) :
    mengerCurvature p r q = mengerCurvature p q r := by
  rw [mengerCurvature_def, signedMengerCurvature_swap_right, abs_neg, mengerCurvature_def]

/-- Unsigned Menger curvature is invariant under reversing the order of the three points. -/
theorem mengerCurvature_reverse (p q r : EuclideanSpace ℝ (Fin 2)) :
    mengerCurvature r q p = mengerCurvature p q r := by
  rw [mengerCurvature_def, signedMengerCurvature_reverse, abs_neg, mengerCurvature_def]

/-- Right-translation invariance of signed Menger curvature. -/
theorem signedMengerCurvature_add_const (p q r v : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature (p + v) (q + v) (r + v) = signedMengerCurvature p q r := by
  simp only [signedMengerCurvature_def, add_sub_add_right_eq_sub, dist_add_right]

/-- Left-translation invariance of signed Menger curvature. -/
theorem signedMengerCurvature_const_add (v p q r : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature (v + p) (v + q) (v + r) = signedMengerCurvature p q r := by
  simp only [signedMengerCurvature_def, add_sub_add_left_eq_sub, dist_add_left]

/-- Direct rotation invariance (`planarRot θ`) of signed Menger curvature. -/
theorem signedMengerCurvature_planarRot (θ : ℝ) (p q r : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature (planarRot θ p) (planarRot θ q) (planarRot θ r) =
      signedMengerCurvature p q r := by
  rw [signedMengerCurvature_def, signedMengerCurvature_def,
    ← map_sub (planarRot θ), ← map_sub (planarRot θ), planarCross_planarRot]
  simp only [dist_eq_norm, ← map_sub (planarRot θ), LinearIsometryEquiv.norm_map]

/-- Positive scaling homogeneity of degree `-1` for signed Menger curvature. -/
theorem signedMengerCurvature_smul {c : ℝ} (hc : 0 < c) (p q r : EuclideanSpace ℝ (Fin 2)) :
    signedMengerCurvature (c • p) (c • q) (c • r) = c⁻¹ * signedMengerCurvature p q r := by
  rw [signedMengerCurvature_def, signedMengerCurvature_def, ← smul_sub, ← smul_sub,
    planarCross_smul_left, planarCross_smul_right, dist_smul₀, dist_smul₀, dist_smul₀,
    Real.norm_of_nonneg hc.le]
  field_simp [hc.ne']

end SymmetryInvariance

/-! ### Section 3: Exact Circumradius Identity and Circle Evaluation -/

section Circumradius

private lemma polar_point_dist {c : EuclideanSpace ℝ (Fin 2)} {R θ₁ θ₂ : ℝ} (hR : 0 < R) :
    dist (c + WithLp.toLp 2 ![R * Real.cos θ₁, R * Real.sin θ₁])
      (c + WithLp.toLp 2 ![R * Real.cos θ₂, R * Real.sin θ₂]) =
      2 * R * |Real.sin ((θ₂ - θ₁) / 2)| := by
  rw [dist_add_left]
  have hsq :
      dist (WithLp.toLp 2 ![R * Real.cos θ₁, R * Real.sin θ₁])
        (WithLp.toLp 2 ![R * Real.cos θ₂, R * Real.sin θ₂]) ^ 2 =
      (2 * R * |Real.sin ((θ₂ - θ₁) / 2)|) ^ 2 := by
    rw [fin2_dist_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, sq_abs]
    have hcos : Real.cos (θ₂ - θ₁) = 1 - 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' ((θ₂ - θ₁) / 2)
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
      linarith [Real.sin_sq_add_cos_sq ((θ₂ - θ₁) / 2)]
    have hsub := Real.cos_sub θ₂ θ₁
    have h1 := Real.sin_sq_add_cos_sq θ₁
    have h2 := Real.sin_sq_add_cos_sq θ₂
    nlinarith
  have hnn : 0 ≤ 2 * R * |Real.sin ((θ₂ - θ₁) / 2)| := by positivity
  nlinarith [dist_nonneg (x := WithLp.toLp 2 ![R * Real.cos θ₁, R * Real.sin θ₁])
    (y := WithLp.toLp 2 ![R * Real.cos θ₂, R * Real.sin θ₂]), hnn]

private lemma polar_planarCross {R θ₁ θ₂ θ₃ : ℝ} :
    planarCross
      (WithLp.toLp 2 ![R * Real.cos θ₂, R * Real.sin θ₂] -
        WithLp.toLp 2 ![R * Real.cos θ₁, R * Real.sin θ₁])
      (WithLp.toLp 2 ![R * Real.cos θ₃, R * Real.sin θ₃] -
        WithLp.toLp 2 ![R * Real.cos θ₁, R * Real.sin θ₁]) =
      4 * R ^ 2 * Real.sin ((θ₂ - θ₁) / 2) * Real.sin ((θ₃ - θ₂) / 2) *
        Real.sin ((θ₃ - θ₁) / 2) := by
  rw [planarCross_sub_eq_coords]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set α := (θ₂ - θ₁) / 2
  set β := (θ₃ - θ₂) / 2
  have h12 : θ₂ - θ₁ = 2 * α := by ring
  have h23 : θ₃ - θ₂ = 2 * β := by ring
  have h13 : θ₃ - θ₁ = 2 * (α + β) := by ring
  have hsum :
      Real.cos θ₁ * Real.sin θ₂ + Real.cos θ₂ * Real.sin θ₃ + Real.cos θ₃ * Real.sin θ₁ -
        Real.cos θ₁ * Real.sin θ₃ - Real.cos θ₂ * Real.sin θ₁ - Real.cos θ₃ * Real.sin θ₂ =
      Real.sin (θ₂ - θ₁) + Real.sin (θ₃ - θ₂) - Real.sin (θ₃ - θ₁) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  have htrig :
      Real.sin (2 * α) + Real.sin (2 * β) - Real.sin (2 * (α + β)) =
        4 * Real.sin α * Real.sin β * Real.sin (α + β) := by
    rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
    linear_combination
      -(2 * Real.sin α * Real.cos α) * Real.sin_sq_add_cos_sq β -
      (2 * Real.sin β * Real.cos β) * Real.sin_sq_add_cos_sq α
  have hαβ : (θ₃ - θ₁) / 2 = α + β := by ring
  rw [hαβ]
  calc
    R * Real.cos θ₁ * (R * Real.sin θ₂) + R * Real.cos θ₂ * (R * Real.sin θ₃) +
        R * Real.cos θ₃ * (R * Real.sin θ₁) - R * Real.cos θ₁ * (R * Real.sin θ₃) -
        R * Real.cos θ₂ * (R * Real.sin θ₁) - R * Real.cos θ₃ * (R * Real.sin θ₂)
      = R ^ 2 * (Real.cos θ₁ * Real.sin θ₂ + Real.cos θ₂ * Real.sin θ₃ +
          Real.cos θ₃ * Real.sin θ₁ - Real.cos θ₁ * Real.sin θ₃ -
          Real.cos θ₂ * Real.sin θ₁ - Real.cos θ₃ * Real.sin θ₂) := by ring
    _ = R ^ 2 * (Real.sin (θ₂ - θ₁) + Real.sin (θ₃ - θ₂) - Real.sin (θ₃ - θ₁)) := by rw [hsum]
    _ = R ^ 2 * (Real.sin (2 * α) + Real.sin (2 * β) - Real.sin (2 * (α + β))) := by
          rw [h12, h23, h13]
    _ = R ^ 2 * (4 * Real.sin α * Real.sin β * Real.sin (α + β)) := by rw [htrig]
    _ = 4 * R ^ 2 * Real.sin α * Real.sin β * Real.sin (α + β) := by ring

private lemma exists_polar_of_dist_eq {c p : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 0 < R) (hp : dist p c = R) :
    ∃ θ : ℝ, p = c + WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ] := by
  let z : ℂ := ⟨(p - c) 0, (p - c) 1⟩
  have hz : ‖z‖ = R := by
    have hsq : ‖z‖ ^ 2 = R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hpc : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = R ^ 2 := by
        rw [← hp, dist_comm, fin2_dist_sq c p]
      simpa [z, PiLp.sub_apply, sq] using hpc
    nlinarith [norm_nonneg z]
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · change p 0 = c 0 + R * Real.cos z.arg
    have hre := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz; linarith)
    rw [hz] at hre
    have hre' : R * Real.cos z.arg = z.re := by field_simp [hR.ne'] at hre ⊢; linarith
    have hzre : z.re = p 0 - c 0 := rfl
    linarith
  · change p 1 = c 1 + R * Real.sin z.arg
    have him := Complex.sin_arg z
    rw [hz] at him
    have him' : R * Real.sin z.arg = z.im := by field_simp [hR.ne'] at him ⊢; linarith
    have hzim : z.im = p 1 - c 1 := rfl
    linarith

/-- Exact signed Menger curvature of three ordered points on a counterclockwise circle of center
`c` and radius `R > 0`. -/
theorem signedMengerCurvature_circle_ccw (c : EuclideanSpace ℝ (Fin 2)) {R θ₁ θ₂ θ₃ : ℝ}
    (hR : 0 < R) (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃) (h13 : θ₃ - θ₁ < 2 * π) :
    signedMengerCurvature
      (c + WithLp.toLp 2 ![R * Real.cos θ₁, R * Real.sin θ₁])
      (c + WithLp.toLp 2 ![R * Real.cos θ₂, R * Real.sin θ₂])
      (c + WithLp.toLp 2 ![R * Real.cos θ₃, R * Real.sin θ₃]) = R⁻¹ := by
  rw [signedMengerCurvature_const_add, signedMengerCurvature_def]
  have hd12 := polar_point_dist (c := 0) (θ₁ := θ₁) (θ₂ := θ₂) hR
  have hd23 := polar_point_dist (c := 0) (θ₁ := θ₂) (θ₂ := θ₃) hR
  have hd31 := polar_point_dist (c := 0) (θ₁ := θ₃) (θ₂ := θ₁) hR
  simp only [zero_add] at hd12 hd23 hd31
  rw [hd12, hd23, hd31, polar_planarCross]
  have hs12 : 0 < Real.sin ((θ₂ - θ₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs23 : 0 < Real.sin ((θ₃ - θ₂) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs13 : 0 < Real.sin ((θ₃ - θ₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have habs31 : |Real.sin ((θ₁ - θ₃) / 2)| = Real.sin ((θ₃ - θ₁) / 2) := by
    rw [show (θ₁ - θ₃) / 2 = -((θ₃ - θ₁) / 2) by ring, Real.sin_neg, abs_neg, abs_of_pos hs13]
  rw [abs_of_pos hs12, abs_of_pos hs23, habs31]
  field_simp [hR.ne', hs12.ne', hs23.ne', hs13.ne']
  ring

/-- **Exact reciprocal-circumradius identity.** For any three pairwise distinct points `p, q, r`
lying on a circle of center `c` and radius `R > 0`, `mengerCurvature p q r = R⁻¹`. -/
theorem mengerCurvature_of_dist_eq {c p q r : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 0 < R) (hp : dist p c = R) (hq : dist q c = R) (hr : dist r c = R)
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    mengerCurvature p q r = R⁻¹ := by
  obtain ⟨θ₁, rfl⟩ := exists_polar_of_dist_eq hR hp
  obtain ⟨θ₂, rfl⟩ := exists_polar_of_dist_eq hR hq
  obtain ⟨θ₃, rfl⟩ := exists_polar_of_dist_eq hR hr
  rw [mengerCurvature_def, signedMengerCurvature_const_add, signedMengerCurvature_def]
  have hd12 := polar_point_dist (c := 0) (θ₁ := θ₁) (θ₂ := θ₂) hR
  have hd23 := polar_point_dist (c := 0) (θ₁ := θ₂) (θ₂ := θ₃) hR
  have hd31 := polar_point_dist (c := 0) (θ₁ := θ₃) (θ₂ := θ₁) hR
  simp only [zero_add] at hd12 hd23 hd31
  have hne12 : Real.sin ((θ₂ - θ₁) / 2) ≠ 0 := by
    intro h0
    have hd0 : dist (WithLp.toLp 2 ![R * Real.cos θ₁, R * Real.sin θ₁])
        (WithLp.toLp 2 ![R * Real.cos θ₂, R * Real.sin θ₂]) = 0 := by
      rw [hd12, h0, abs_zero, mul_zero]
    exact hpq (by rw [dist_eq_zero.mp hd0])
  have hne23 : Real.sin ((θ₃ - θ₂) / 2) ≠ 0 := by
    intro h0
    have hd0 : dist (WithLp.toLp 2 ![R * Real.cos θ₂, R * Real.sin θ₂])
        (WithLp.toLp 2 ![R * Real.cos θ₃, R * Real.sin θ₃]) = 0 := by
      rw [hd23, h0, abs_zero, mul_zero]
    exact hqr (by rw [dist_eq_zero.mp hd0])
  have hne13 : Real.sin ((θ₃ - θ₁) / 2) ≠ 0 := by
    intro h0
    have hd0 : dist (WithLp.toLp 2 ![R * Real.cos θ₃, R * Real.sin θ₃])
        (WithLp.toLp 2 ![R * Real.cos θ₁, R * Real.sin θ₁]) = 0 := by
      rw [hd31, show (θ₁ - θ₃) / 2 = -((θ₃ - θ₁) / 2) by ring, Real.sin_neg, h0, neg_zero,
        abs_zero, mul_zero]
    exact hrp (by rw [dist_eq_zero.mp hd0])
  rw [hd12, hd23, hd31, polar_planarCross, abs_div,
    show (θ₁ - θ₃) / 2 = -((θ₃ - θ₁) / 2) by ring, Real.sin_neg, abs_neg]
  simp only [abs_mul, abs_abs, abs_pow, abs_of_pos hR, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  field_simp [hR.ne', abs_ne_zero.mpr hne12, abs_ne_zero.mpr hne23, abs_ne_zero.mpr hne13]
  ring

/-- Bridge to Mathlib's `Affine.Triangle.circumradius`: for any non-degenerate planar triangle
`t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`, the unsigned Menger curvature of its vertices
equals the reciprocal of its circumradius. -/
theorem mengerCurvature_eq_inv_circumradius (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    mengerCurvature (t.points 0) (t.points 1) (t.points 2) = t.circumradius⁻¹ := by
  have h01 : t.points 0 ≠ t.points 1 := t.independent.injective.ne (by decide)
  have h12 : t.points 1 ≠ t.points 2 := t.independent.injective.ne (by decide)
  have h20 : t.points 2 ≠ t.points 0 := t.independent.injective.ne (by decide)
  have hRpos : 0 < t.circumradius := by
    by_contra hle
    push Not at hle
    have hR0 : t.circumradius = 0 := le_antisymm hle t.circumradius_nonneg
    have h0 : t.points 0 = t.circumcenter :=
      dist_eq_zero.mp ((t.dist_circumcenter_eq_circumradius 0).trans hR0)
    have h1 : t.points 1 = t.circumcenter :=
      dist_eq_zero.mp ((t.dist_circumcenter_eq_circumradius 1).trans hR0)
    exact h01 (h0.trans h1.symm)
  exact mengerCurvature_of_dist_eq hRpos
    (t.dist_circumcenter_eq_circumradius 0)
    (t.dist_circumcenter_eq_circumradius 1)
    (t.dist_circumcenter_eq_circumradius 2) h01 h12 h20

end Circumradius

/-! ### Section 4: Signed Three-Point Curvature Limit Along Smooth Planar Curves -/

section SignedThreePointLimit

private lemma exists_second_divided_diff_eq_half_deriv2 {f f' f'' : ℝ → ℝ} {t₀ δ t₁ t₂ t₃ : ℝ}
    (hf : ∀ u ∈ Metric.ball t₀ δ, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Metric.ball t₀ δ, HasDerivAt f' (f'' u) u)
    (ht₁ : t₁ ∈ Metric.ball t₀ δ) (ht₃ : t₃ ∈ Metric.ball t₀ δ)
    (h12 : t₁ < t₂) (h23 : t₂ < t₃) :
    ∃ ξ ∈ Metric.ball t₀ δ,
      ((f t₃ - f t₂) / (t₃ - t₂) - (f t₂ - f t₁) / (t₂ - t₁)) / (t₃ - t₁) =
        f'' ξ / 2 := by
  have h13 : t₁ < t₃ := h12.trans h23
  set q12 : ℝ := (f t₂ - f t₁) / (t₂ - t₁)
  set D : ℝ := ((f t₃ - f t₂) / (t₃ - t₂) - q12) / (t₃ - t₁)
  let Φ (x : ℝ) : ℝ := f x - f t₁ - q12 * (x - t₁) - D * (x - t₁) * (x - t₂)
  have hmem : ∀ x ∈ Set.Icc t₁ t₃, x ∈ Metric.ball t₀ δ := fun x hx ↦
    (convex_ball t₀ δ).ordConnected.out ht₁ ht₃ hx
  have hΦ_d : ∀ u ∈ Metric.ball t₀ δ,
      HasDerivAt Φ (f' u - q12 - D * (2 * u - t₁ - t₂)) u := fun u hu ↦ by
    have hsub1 : HasDerivAt (fun x : ℝ ↦ x - t₁) 1 u := (hasDerivAt_id u).sub_const t₁
    have hsub2 : HasDerivAt (fun x : ℝ ↦ x - t₂) 1 u := (hasDerivAt_id u).sub_const t₂
    have h1 := ((hf u hu).sub_const (f t₁)).sub (HasDerivAt.const_mul q12 hsub1)
    have h2 : HasDerivAt (fun x ↦ D * (x - t₁) * (x - t₂)) (D * (2 * u - t₁ - t₂)) u := by
      have hm := (HasDerivAt.const_mul D hsub1).mul hsub2
      convert hm using 1; ring
    convert h1.sub h2 using 1; ring
  have hΦ'_d : ∀ u ∈ Metric.ball t₀ δ,
      HasDerivAt (fun x ↦ f' x - q12 - D * (2 * x - t₁ - t₂))
        (f'' u - 2 * D) u := fun u hu ↦ by
    have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
      simpa using HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id u)
    have h2 : HasDerivAt (fun x ↦ D * (2 * x - t₁ - t₂)) (2 * D) u := by
      have hm := HasDerivAt.const_mul D ((h2x.sub_const t₁).sub_const t₂)
      convert hm using 1; ring
    exact ((hf' u hu).sub_const q12).sub h2
  have hΦ1 : Φ t₁ = 0 := by simp [Φ]
  have hΦ2 : Φ t₂ = 0 := by
    have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
    dsimp only [Φ, q12]; field_simp [hne]; ring
  have hΦ3 : Φ t₃ = 0 := by
    have h1 : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
    have h2 : t₃ - t₂ ≠ 0 := sub_ne_zero.mpr h23.ne'
    have h3 : t₃ - t₁ ≠ 0 := sub_ne_zero.mpr h13.ne'
    dsimp only [Φ, D, q12]; field_simp [h1, h2, h3]; ring
  obtain ⟨ξ₁, hξ₁, hΦ'₁⟩ := exists_hasDerivAt_eq_zero h12
    (fun u hu ↦ (hΦ_d u (hmem u ⟨hu.1, hu.2.trans h23.le⟩)).continuousAt.continuousWithinAt)
    (hΦ1.trans hΦ2.symm)
    fun u hu ↦ hΦ_d u (hmem u ⟨hu.1.le, hu.2.le.trans h23.le⟩)
  obtain ⟨ξ₂, hξ₂, hΦ'₂⟩ := exists_hasDerivAt_eq_zero h23
    (fun u hu ↦ (hΦ_d u (hmem u ⟨h12.le.trans hu.1, hu.2⟩)).continuousAt.continuousWithinAt)
    (hΦ2.trans hΦ3.symm)
    fun u hu ↦ hΦ_d u (hmem u ⟨h12.le.trans hu.1.le, hu.2.le⟩)
  obtain ⟨ξ, hξ, hΦ''⟩ := exists_hasDerivAt_eq_zero (hξ₁.2.trans hξ₂.1)
    (fun u hu ↦
      (hΦ'_d u (hmem u ⟨hξ₁.1.le.trans hu.1, hu.2.trans hξ₂.2.le⟩)).continuousAt.continuousWithinAt)
    (hΦ'₁.trans hΦ'₂.symm)
    fun u hu ↦ hΦ'_d u (hmem u ⟨hξ₁.1.le.trans hu.1.le, hu.2.le.trans hξ₂.2.le⟩)
  exact ⟨ξ, hmem ξ ⟨hξ₁.1.le.trans hξ.1.le, hξ.2.le.trans hξ₂.2.le⟩, by linarith⟩

private lemma tendsto_first_divDiff_ordered {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t₀) :
    Tendsto (fun p : ℝ × ℝ ↦ (p.2 - p.1)⁻¹ • (γ p.2 - γ p.1))
      (𝓝[{p : ℝ × ℝ | p.1 < p.2}] (t₀, t₀)) (𝓝 (deriv γ t₀)) := by
  have hstrict : HasStrictDerivAt γ (deriv γ t₀) t₀ :=
    ContDiffAt.hasStrictDerivAt_deriv hγ (by norm_num)
  have ho := hasStrictFDerivAt_iff_isLittleO.mp hstrict
  rw [Metric.tendsto_nhds]; intro ε hε
  have hbound : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, t₀),
      ‖γ p.2 - γ p.1 - (p.2 - p.1) • deriv γ t₀‖ ≤ (ε / 2) * ‖p.2 - p.1‖ := by
    have hsw : Tendsto (fun p : ℝ × ℝ ↦ (p.2, p.1)) (𝓝 (t₀, t₀)) (𝓝 (t₀, t₀)) :=
      (continuous_snd.prodMk continuous_fst).continuousAt
    exact hsw.eventually (by simpa using ho.bound (half_pos hε))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hbound] with p hp hlt
  have hsub : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [dist_eq_norm, show (p.2 - p.1)⁻¹ • (γ p.2 - γ p.1) - deriv γ t₀ =
      (p.2 - p.1)⁻¹ • (γ p.2 - γ p.1 - (p.2 - p.1) • deriv γ t₀) by
    symm; rw [smul_sub, smul_smul, inv_mul_cancel₀ hsub, one_smul], norm_smul, norm_inv]
  calc ‖p.2 - p.1‖⁻¹ * ‖γ p.2 - γ p.1 - (p.2 - p.1) • deriv γ t₀‖
      ≤ ‖p.2 - p.1‖⁻¹ * ((ε / 2) * ‖p.2 - p.1‖) := by gcongr
    _ = ε / 2 := by field_simp [norm_ne_zero_iff.mpr hsub]
    _ < ε := half_lt_self hε

private lemma tendsto_second_divDiff_ordered {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t₀) :
    Tendsto (fun p : ℝ × ℝ × ℝ ↦
        (p.2.2 - p.1)⁻¹ • ((p.2.2 - p.2.1)⁻¹ • (γ p.2.2 - γ p.2.1) -
          (p.2.1 - p.1)⁻¹ • (γ p.2.1 - γ p.1)))
      (𝓝[{p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 < p.2.2}] (t₀, t₀, t₀))
      (𝓝 ((1 / 2 : ℝ) • deriv (deriv γ) t₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hγ_ev : ∀ᶠ u in 𝓝 t₀, HasDerivAt γ (deriv γ u) u ∧
      HasDerivAt (deriv γ) (deriv (deriv γ) u) u ∧
      ‖deriv (deriv γ) u - deriv (deriv γ) t₀‖ < ε := by
    have hcont : ContinuousAt (deriv (deriv γ)) t₀ :=
      ((hγ.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
    filter_upwards [hγ.eventually (by norm_num),
      Metric.tendsto_nhds.mp hcont.tendsto ε hε] with u hu hdist
    exact ⟨(hu.differentiableAt (by norm_num)).hasDerivAt,
      ((hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt,
      by simpa [dist_eq_norm] using hdist⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hγ_ev
  rw [eventually_nhdsWithin_iff]
  have hmem_nhds : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t₀, t₀, t₀),
      p.1 ∈ Metric.ball t₀ δ ∧ p.2.1 ∈ Metric.ball t₀ δ ∧ p.2.2 ∈ Metric.ball t₀ δ :=
    Filter.Eventually.and
      (continuous_fst.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds t₀ hδ))
      (Filter.Eventually.and
        ((continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds t₀ hδ))
        ((continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds t₀ hδ)))
  filter_upwards [hmem_nhds] with p ⟨ht₁, ht₂, ht₃⟩ ⟨h12, h23⟩
  set D : EuclideanSpace ℝ (Fin 2) :=
    (p.2.2 - p.1)⁻¹ • ((p.2.2 - p.2.1)⁻¹ • (γ p.2.2 - γ p.2.1) -
      (p.2.1 - p.1)⁻¹ • (γ p.2.1 - γ p.1))
  have hcoord : ∀ i : Fin 2, |D i - ((1 / 2 : ℝ) • deriv (deriv γ) t₀) i| < ε / 2 := fun i ↦ by
    let proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
    obtain ⟨ξ, hξ, hD_eq⟩ := exists_second_divided_diff_eq_half_deriv2
      (f := fun u ↦ proj (γ u))
      (f' := fun u ↦ proj (deriv γ u))
      (f'' := fun u ↦ proj (deriv (deriv γ) u))
      (fun u hu ↦ proj.hasFDerivAt.comp_hasDerivAt u (hball u hu).1)
      (fun u hu ↦ proj.hasFDerivAt.comp_hasDerivAt u (hball u hu).2.1)
      ht₁ ht₃ h12 h23
    simp only [proj, PiLp.proj_apply] at hD_eq
    rw [show D i = ((γ p.2.2 i - γ p.2.1 i) / (p.2.2 - p.2.1) -
        (γ p.2.1 i - γ p.1 i) / (p.2.1 - p.1)) / (p.2.2 - p.1) by simp [D, div_eq_inv_mul],
      hD_eq, PiLp.smul_apply, smul_eq_mul,
      show deriv (deriv γ) ξ i / 2 - 1 / 2 * deriv (deriv γ) t₀ i =
        (deriv (deriv γ) ξ - deriv (deriv γ) t₀) i / 2 by simp only [PiLp.sub_apply]; ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle : |(deriv (deriv γ) ξ - deriv (deriv γ) t₀) i| ≤
        ‖deriv (deriv γ) ξ - deriv (deriv γ) t₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (deriv (deriv γ) ξ - deriv (deriv γ) t₀) i
    linarith [(hball ξ hξ).2.2]
  rw [dist_eq_norm]
  have hsq : ‖D - (1 / 2 : ℝ) • deriv (deriv γ) t₀‖ ^ 2 < ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply]
    have h0sq : (D 0 - ((1 / 2 : ℝ) • deriv (deriv γ) t₀) 0) ^ 2 < (ε / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith [hcoord 0, abs_nonneg (D 0 - ((1 / 2 : ℝ) • deriv (deriv γ) t₀) 0)]
    have h1sq : (D 1 - ((1 / 2 : ℝ) • deriv (deriv γ) t₀) 1) ^ 2 < (ε / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith [hcoord 1, abs_nonneg (D 1 - ((1 / 2 : ℝ) • deriv (deriv γ) t₀) 1)]
    nlinarith
  nlinarith [norm_nonneg (D - (1 / 2 : ℝ) • deriv (deriv γ) t₀)]

/-- The filter of strictly increasing triples approaching `(t₀, t₀, t₀)` is nontrivial, ensuring
non-vacuity of the signed three-point Menger curvature limit. -/
theorem neBot_nhdsWithin_orderedTriple (t₀ : ℝ) :
    (𝓝[{p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 < p.2.2}] (t₀, t₀, t₀)).NeBot := by
  rw [mem_closure_iff_nhdsWithin_neBot.symm, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(t₀, t₀ + ε / 4, t₀ + ε / 2), ⟨by linarith, by linarith⟩, ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [dist_self, Real.dist_eq, sub_add_cancel_left, abs_neg]
  rw [abs_of_pos (by linarith : 0 < ε / 4), abs_of_pos (by linarith : 0 < ε / 2)]
  exact max_lt hε (max_lt (by linarith) (by linarith))

/-- **Signed three-point Menger curvature limit.** For a regular $C^2$ planar curve `γ` at `t₀`,
as strictly increasing triples `(t₁, t₂, t₃)` (`t₁ < t₂ < t₃`) converge to `(t₀, t₀, t₀)`, the
signed Menger curvature `signedMengerCurvature (γ t₁) (γ t₂) (γ t₃)` converges to the differential
signed curvature `planarSignedCurvature γ t₀`. -/
theorem tendsto_signedMengerCurvature_ordered {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t₀) (hγ' : deriv γ t₀ ≠ 0) :
    Tendsto (fun p : ℝ × ℝ × ℝ ↦ signedMengerCurvature (γ p.1) (γ p.2.1) (γ p.2.2))
      (𝓝[{p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 < p.2.2}] (t₀, t₀, t₀))
      (𝓝 (planarSignedCurvature γ t₀)) := by
  set S : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 < p.2.2}
  set L := 𝓝[S] (t₀, t₀, t₀)
  let Q (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := (b - a)⁻¹ • (γ b - γ a)
  have hpair : ∀ (pr : ℝ × ℝ × ℝ → ℝ × ℝ), Continuous pr → pr (t₀, t₀, t₀) = (t₀, t₀) →
      (∀ p ∈ S, (pr p).1 < (pr p).2) →
      Tendsto (fun p : ℝ × ℝ × ℝ ↦ Q (pr p).1 (pr p).2) L (𝓝 (deriv γ t₀)) :=
    fun pr hpr hpr0 hlt ↦ (tendsto_first_divDiff_ordered hγ).comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within pr
        ((hpr0 ▸ hpr.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall hlt)
  have hQ12 := hpair (fun p ↦ (p.1, p.2.1))
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)) rfl (fun _ hp ↦ hp.1)
  have hQ23 := hpair (fun p ↦ (p.2.1, p.2.2))
    ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)) rfl
    (fun _ hp ↦ hp.2)
  have hQ13 := hpair (fun p ↦ (p.1, p.2.2))
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)) rfl
    (fun _ hp ↦ hp.1.trans hp.2)
  have hcross_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      planarCross q.1 q.2) := by
    rw [show (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ planarCross q.1 q.2) =
        fun q ↦ ⟪rot90CLM q.1, q.2⟫_ℝ from funext fun q ↦ by
      rw [planarCross_eq_inner_rot90, rot90CLM_apply]]
    exact (rot90CLM.continuous.comp continuous_fst).inner continuous_snd
  have hnum : Tendsto (fun p : ℝ × ℝ × ℝ ↦
      2 * planarCross (Q p.1 p.2.1) ((p.2.2 - p.1)⁻¹ • (Q p.2.1 p.2.2 - Q p.1 p.2.1)))
      L (𝓝 (planarCross (deriv γ t₀) (deriv (deriv γ) t₀))) := by
    have h1 := (hcross_cont.continuousAt.tendsto.comp
      (hQ12.prodMk_nhds (tendsto_second_divDiff_ordered hγ))).const_mul 2
    have hlim : 2 * planarCross (deriv γ t₀) ((1 / 2 : ℝ) • deriv (deriv γ) t₀) =
        planarCross (deriv γ t₀) (deriv (deriv γ) t₀) := by
      rw [planarCross_smul_right]; ring
    simpa only [Function.comp_def, hlim] using h1
  have hden : Tendsto (fun p : ℝ × ℝ × ℝ ↦ ‖Q p.1 p.2.1‖ * ‖Q p.2.1 p.2.2‖ * ‖Q p.1 p.2.2‖)
      L (𝓝 (‖deriv γ t₀‖ ^ 3)) := by
    simpa only [pow_three, mul_assoc] using (hQ12.norm.mul hQ23.norm).mul hQ13.norm
  have hratio := hnum.div hden (pow_ne_zero 3 (norm_ne_zero_iff.mpr hγ'))
  rw [← planarSignedCurvature_def] at hratio
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p ⟨h12, h23⟩
  have h13 : p.1 < p.2.2 := h12.trans h23
  have hd12 : 0 < p.2.1 - p.1 := sub_pos.mpr h12
  have hd23 : 0 < p.2.2 - p.2.1 := sub_pos.mpr h23
  have hd13 : 0 < p.2.2 - p.1 := sub_pos.mpr h13
  dsimp only [Pi.div_apply, Q]
  rw [signedMengerCurvature_def, planarCross_sub_eq_sub_right]
  have hcross_eq :
      planarCross ((p.2.1 - p.1)⁻¹ • (γ p.2.1 - γ p.1))
        ((p.2.2 - p.1)⁻¹ • ((p.2.2 - p.2.1)⁻¹ • (γ p.2.2 - γ p.2.1) -
          (p.2.1 - p.1)⁻¹ • (γ p.2.1 - γ p.1))) =
      ((p.2.1 - p.1) * (p.2.2 - p.2.1) * (p.2.2 - p.1))⁻¹ *
        planarCross (γ p.2.1 - γ p.1) (γ p.2.2 - γ p.2.1) := by
    rw [planarCross_smul_right, planarCross_sub_right, planarCross_self, sub_zero,
      planarCross_smul_left, planarCross_smul_right]
    simp only [mul_inv_rev]
    ring
  have hden_eq :
      ‖(p.2.1 - p.1)⁻¹ • (γ p.2.1 - γ p.1)‖ * ‖(p.2.2 - p.2.1)⁻¹ • (γ p.2.2 - γ p.2.1)‖ *
        ‖(p.2.2 - p.1)⁻¹ • (γ p.2.2 - γ p.1)‖ =
      ((p.2.1 - p.1) * (p.2.2 - p.2.1) * (p.2.2 - p.1))⁻¹ *
        (dist (γ p.1) (γ p.2.1) * dist (γ p.2.1) (γ p.2.2) * dist (γ p.2.2) (γ p.1)) := by
    simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd12, abs_of_pos hd23,
      abs_of_pos hd13, dist_comm (γ p.1) (γ p.2.1), dist_comm (γ p.2.1) (γ p.2.2),
      dist_eq_norm, mul_inv_rev]
    ring
  have hfac_ne : ((p.2.1 - p.1) * (p.2.2 - p.2.1) * (p.2.2 - p.1))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero hd12.ne' hd23.ne') hd13.ne')
  rw [hcross_eq, hden_eq, ← mul_assoc, mul_comm 2, mul_assoc, mul_div_mul_left _ _ hfac_ne]

end SignedThreePointLimit

/-! ### Section 5: Concrete Witnesses -/

section Witnesses

/-- Counterclockwise triple `(1, 0), (0, 1), (-1, 0)` on the unit circle has signed Menger
curvature `1`. -/
private theorem signedMengerCurvature_unitCircle_witness :
    signedMengerCurvature
      (WithLp.toLp 2 ![(1 : ℝ), 0])
      (WithLp.toLp 2 ![(0 : ℝ), 1])
      (WithLp.toLp 2 ![(-1 : ℝ), 0]) = 1 := by
  have h := signedMengerCurvature_circle_ccw (0 : EuclideanSpace ℝ (Fin 2)) (R := 1)
    (θ₁ := 0) (θ₂ := π / 2) (θ₃ := π) zero_lt_one (by positivity) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  simpa [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi, Real.sin_pi] using h

/-- Clockwise triple `(-1, 0), (0, 1), (1, 0)` on the unit circle has signed Menger curvature
`-1`. -/
private theorem signedMengerCurvature_unitCircle_neg_witness :
    signedMengerCurvature
      (WithLp.toLp 2 ![(-1 : ℝ), 0])
      (WithLp.toLp 2 ![(0 : ℝ), 1])
      (WithLp.toLp 2 ![(1 : ℝ), 0]) = -1 := by
  rw [signedMengerCurvature_reverse, signedMengerCurvature_unitCircle_witness]

/-- Collinear triple `(0, 0), (1, 0), (2, 0)` has signed Menger curvature `0`. -/
private theorem signedMengerCurvature_collinear_witness :
    signedMengerCurvature
      (WithLp.toLp 2 ![(0 : ℝ), 0])
      (WithLp.toLp 2 ![(1 : ℝ), 0])
      (WithLp.toLp 2 ![(2 : ℝ), 0]) = 0 := by
  rw [signedMengerCurvature_eq_coords]
  simp

end Witnesses

end PaperLib.EuclideanGeometry
