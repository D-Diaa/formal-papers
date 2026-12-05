/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Rectangular Pegs and Euclidean Rectangle Similarity

For $C \subseteq \mathbb{R}^2$, the **rectangular peg problem** asks whether $C$ inscribes a
nondegenerate Euclidean rectangle of every similarity class, classified up to
$\theta \leftrightarrow \pi - \theta$ by the diagonal angle $\theta \in (0, \pi)$ ($\theta = \pi/2$
for squares). Posed for squares by Toeplitz (1911), major milestones established inscription for
arbitrary Jordan curves for at least one rectangle (Vaughan), locally monotone Jordan curves for
squares (Stromquist), and smooth Jordan curves for every rectangle similarity class (Greene–Lobb,
2021).

This module develops the Euclidean geometry of planar rectangles, squares, similarities, and
$\theta$-inscriptions on `EuclideanSpace ℝ (Fin 2)`, proves the diagonal-angle classification of
rectangle similarity classes, establishes unconditional inscription for Euclidean circles and
axis-aligned ellipses, and proves geometric sharpness results for the angle range $(0, \pi)$ and
collinear subsets under standard Lean axioms.

## Main definitions

- `PaperLib.EuclideanGeometry.IsNondegenerateRectangle`: ordered quadruple `(v₀, v₁, v₂, v₃)` with
  nonzero orthogonal adjacent edges `v₁ - v₀`, `v₃ - v₀` and `v₂ - v₁ = v₃ - v₀`.
- `PaperLib.EuclideanGeometry.IsNondegenerateSquare`: nondegenerate rectangle with equal adjacent
  side lengths `‖v₁ - v₀‖ = ‖v₃ - v₀‖`.
- `PaperLib.EuclideanGeometry.AreSimilarRectangles`: equivalence of nondegenerate rectangles up to
  Euclidean similarity `x ↦ c + s • U x` (`s > 0`, `U ∈ O(2)`).
- `PaperLib.EuclideanGeometry.IsThetaRectangle`: nondegenerate rectangle with diagonal angle `θ`.
- `PaperLib.EuclideanGeometry.InscribesThetaRectangle`,
  `PaperLib.EuclideanGeometry.InscribesSquare`,
  `PaperLib.EuclideanGeometry.InscribesEveryRectangle`: planar inscription predicates.

## Main results

- `PaperLib.EuclideanGeometry.isNondegenerateRectangle_iff_diagonals`: diagonal midpoint and
  equal-length characterization of nondegenerate rectangles.
- `PaperLib.EuclideanGeometry.isNondegenerateSquare_iff_inner_diag_eq_zero`: orthogonal-diagonal
  characterization of nondegenerate squares.
- `PaperLib.EuclideanGeometry.areSimilarRectangles_iff_angle_eq_or_pi_sub`: diagonal-angle
  classification of rectangle similarity up to `θ ↔ π - θ`.
- `PaperLib.EuclideanGeometry.inscribesThetaRectangle_pi_sub_iff`,
  `PaperLib.EuclideanGeometry.inscribesThetaRectangle_pi_div_two_iff`,
  `PaperLib.EuclideanGeometry.inscribesEveryRectangle_iff_forall_theta`,
  `PaperLib.EuclideanGeometry.InscribesEveryRectangle.inscribesSquare`: supplementary symmetry,
  square specialization, and reduction of universal inscription to `θ ∈ (0, π)`.
- `PaperLib.EuclideanGeometry.inscribesEveryRectangle_sphere`,
  `PaperLib.EuclideanGeometry.inscribesSquare_sphere`,
  `PaperLib.EuclideanGeometry.inscribesEveryRectangle_axisEllipse`: unconditional inscription for
  Euclidean circles and nondegenerate axis-aligned ellipses.
- `PaperLib.EuclideanGeometry.not_inscribesThetaRectangle_of_notMem_Ioo`,
  `PaperLib.EuclideanGeometry.not_inscribesSquare_of_collinear`: angle-range and collinearity
  sharpness results.

## References

- J. E. Greene and A. Lobb, *The rectangular peg problem*, Annals of Mathematics (2) **194** (2021),
  no. 2, 509–517, DOI `10.4007/annals.2021.194.2.4`.
- J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics, vol. 212,
  Springer, New York, 2002, DOI `10.1007/978-1-4613-0039-7`.
- B. Matschke, *A survey on the square peg problem*, Notices of the American Mathematical Society
  **61** (2014), no. 4, 346–352, DOI `10.1090/noti1100`.
- T. Tao, *An integration approach to the Toeplitz square peg problem*, Forum of Mathematics,
  Sigma **5** (2017), e30, DOI `10.1017/fms.2017.23`.
-/

public section

open Metric Set
open scoped InnerProductSpace

namespace PaperLib.EuclideanGeometry

/-! ### 1. Euclidean Rectangles, Similarity, and Diagonal-Angle APIs -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def vec2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp] private theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl

@[simp] private theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

private theorem ext_fin2 {p q : E2} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

private theorem inner_fin2 (p q : E2) : ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private theorem norm_sq_fin2 (p : E2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private theorem norm_sq_add_of_orth {a b : E2} (hab : ⟪a, b⟫_ℝ = 0) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm a b, hab, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring

private theorem inner_diag_of_orth {a b : E2} (hab : ⟪a, b⟫_ℝ = 0) :
    ⟪a + b, b - a⟫_ℝ = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm a b, hab,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring

/-- An ordered quadruple `(v₀, v₁, v₂, v₃)` in `ℝ²` is a **nondegenerate rectangle** if its
adjacent edges `v₁ - v₀` and `v₃ - v₀` are nonzero and orthogonal, and `v₂ - v₁ = v₃ - v₀`. -/
def IsNondegenerateRectangle (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  v₁ - v₀ ≠ 0 ∧ v₃ - v₀ ≠ 0 ∧ ⟪v₁ - v₀, v₃ - v₀⟫_ℝ = 0 ∧ v₂ - v₁ = v₃ - v₀

/-- Definitional unfolding of `IsNondegenerateRectangle`. -/
theorem isNondegenerateRectangle_def (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    IsNondegenerateRectangle v₀ v₁ v₂ v₃ ↔
      v₁ - v₀ ≠ 0 ∧ v₃ - v₀ ≠ 0 ∧ ⟪v₁ - v₀, v₃ - v₀⟫_ℝ = 0 ∧ v₂ - v₁ = v₃ - v₀ := Iff.rfl

section RectangleAPI
variable {v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}

private theorem sub_eq_opposite (h : IsNondegenerateRectangle v₀ v₁ v₂ v₃) : v₃ - v₂ = v₀ - v₁ :=
  sub_eq_zero.1 (by rw [show v₃ - v₂ - (v₀ - v₁) = v₃ - v₀ - (v₂ - v₁) by abel, h.2.2.2, sub_self])

/-- Opposite edges `v₂ - v₁` and `v₃ - v₀` of a nondegenerate rectangle have equal length. -/
theorem IsNondegenerateRectangle.norm_sub_eq_left (h : IsNondegenerateRectangle v₀ v₁ v₂ v₃) :
    ‖v₂ - v₁‖ = ‖v₃ - v₀‖ := congrArg norm h.2.2.2

/-- Opposite edges `v₃ - v₂` and `v₁ - v₀` of a nondegenerate rectangle have equal length. -/
theorem IsNondegenerateRectangle.norm_sub_eq_right (h : IsNondegenerateRectangle v₀ v₁ v₂ v₃) :
    ‖v₃ - v₂‖ = ‖v₁ - v₀‖ := by rw [sub_eq_opposite h, norm_sub_rev]

/-- Cyclic shift `(v₀, v₁, v₂, v₃) ↦ (v₁, v₂, v₃, v₀)` preserves `IsNondegenerateRectangle`. -/
theorem IsNondegenerateRectangle.rotate (h : IsNondegenerateRectangle v₀ v₁ v₂ v₃) :
    IsNondegenerateRectangle v₁ v₂ v₃ v₀ := by
  have hopp := sub_eq_opposite h; rcases h with ⟨h10, h30, horth, hpar⟩
  refine ⟨hpar ▸ h30, by rwa [← neg_ne_zero, neg_sub], ?_, hopp⟩
  rw [hpar, show v₀ - v₁ = -(v₁ - v₀) by abel, inner_neg_right, real_inner_comm, horth, neg_zero]

/-- Reversal `(v₀, v₁, v₂, v₃) ↦ (v₃, v₂, v₁, v₀)` preserves `IsNondegenerateRectangle`. -/
theorem IsNondegenerateRectangle.reverse (h : IsNondegenerateRectangle v₀ v₁ v₂ v₃) :
    IsNondegenerateRectangle v₃ v₂ v₁ v₀ := by
  have h23 : v₂ - v₃ = v₁ - v₀ := by rw [← neg_sub v₃ v₂, sub_eq_opposite h, neg_sub]
  rcases h with ⟨h10, h30, horth, hpar⟩
  refine ⟨h23 ▸ h10, by rwa [← neg_ne_zero, neg_sub], ?_, by rw [← neg_sub v₂ v₁, hpar, neg_sub]⟩
  rw [h23, show v₀ - v₃ = -(v₃ - v₀) by abel, inner_neg_right, horth, neg_zero]

/-- **Diagonal characterization of nondegenerate rectangles.** Four points form a nondegenerate
rectangle iff `v₀ + v₂ = v₁ + v₃`, `‖v₂ - v₀‖ = ‖v₃ - v₁‖`, `v₁ ≠ v₀`, and `v₃ ≠ v₀`. -/
theorem isNondegenerateRectangle_iff_diagonals :
    IsNondegenerateRectangle v₀ v₁ v₂ v₃ ↔
      v₀ + v₂ = v₁ + v₃ ∧ ‖v₂ - v₀‖ = ‖v₃ - v₁‖ ∧ v₁ ≠ v₀ ∧ v₃ ≠ v₀ := by
  have hmid_iff : v₂ - v₁ = v₃ - v₀ ↔ v₀ + v₂ = v₁ + v₃ :=
    ⟨fun h ↦ eq_of_sub_eq_zero (by rw [show v₀ + v₂ - (v₁ + v₃) = v₂ - v₁ - (v₃ - v₀) by abel,
      h, sub_self]), fun h ↦ eq_of_sub_eq_zero (by
      rw [show v₂ - v₁ - (v₃ - v₀) = v₀ + v₂ - (v₁ + v₃) by abel, h, sub_self])⟩
  have hpol (a b : E2) : ‖a + b‖ ^ 2 - ‖b - a‖ ^ 2 = 4 * ⟪a, b⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a b]; ring
  refine ⟨fun ⟨h10, h30, horth, hpar⟩ ↦ ?_, fun ⟨hmid, hnorm, h10, h30⟩ ↦ ?_⟩
  · have hsq := hpol (v₁ - v₀) (v₃ - v₀)
    rw [show (v₁ - v₀) + (v₃ - v₀) = v₂ - v₀ by rw [← hpar]; abel,
      show (v₃ - v₀) - (v₁ - v₀) = v₃ - v₁ by abel, horth, mul_zero] at hsq
    exact ⟨hmid_iff.1 hpar, by nlinarith [norm_nonneg (v₂ - v₀), norm_nonneg (v₃ - v₁)],
      sub_ne_zero.1 h10, sub_ne_zero.1 h30⟩
  · have hpar := hmid_iff.2 hmid; have hsq := hpol (v₁ - v₀) (v₃ - v₀)
    rw [show (v₁ - v₀) + (v₃ - v₀) = v₂ - v₀ by rw [← hpar]; abel,
      show (v₃ - v₀) - (v₁ - v₀) = v₃ - v₁ by abel, hnorm, sub_self] at hsq
    exact ⟨sub_ne_zero.2 h10, sub_ne_zero.2 h30, by linarith, hpar⟩

private theorem diag_ne_zero (h : IsNondegenerateRectangle v₀ v₁ v₂ v₃) :
    v₂ - v₀ ≠ 0 ∧ v₃ - v₁ ≠ 0 := by
  have hdiag := isNondegenerateRectangle_iff_diagonals.1 h; rcases h with ⟨h10, _, horth, hpar⟩
  have hpos : 0 < ‖v₂ - v₀‖ ^ 2 := by
    rw [show v₂ - v₀ = (v₁ - v₀) + (v₃ - v₀) by rw [← hpar]; abel, norm_sq_add_of_orth horth]
    have : 0 < ‖v₁ - v₀‖ := norm_pos_iff.2 h10; positivity
  have h20 : v₂ - v₀ ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hpos; norm_num at hpos
  exact ⟨h20, fun hz ↦ h20 (norm_eq_zero.1 (hdiag.2.1.trans (by rw [hz, norm_zero])))⟩

/-- All four vertices of a nondegenerate rectangle are pairwise distinct. -/
theorem IsNondegenerateRectangle.injective_fin4 (h : IsNondegenerateRectangle v₀ v₁ v₂ v₃) :
    Function.Injective ![v₀, v₁, v₂, v₃] := by
  have h10 := sub_ne_zero.1 h.1; have h30 := sub_ne_zero.1 h.2.1
  have h20 := sub_ne_zero.1 (diag_ne_zero h).1; have h31 := sub_ne_zero.1 (diag_ne_zero h).2
  have h21 := sub_ne_zero.1 h.rotate.1; have h32 := sub_ne_zero.1 h.rotate.rotate.1
  intro i j hij; by_contra hne; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

end RectangleAPI

/-- An ordered quadruple `(v₀, v₁, v₂, v₃)` in `ℝ²` is a **nondegenerate square** if it is a
nondegenerate rectangle with equal adjacent side lengths. -/
def IsNondegenerateSquare (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsNondegenerateRectangle v₀ v₁ v₂ v₃ ∧ ‖v₁ - v₀‖ = ‖v₃ - v₀‖

/-- Definitional unfolding of `IsNondegenerateSquare`. -/
theorem isNondegenerateSquare_def (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    IsNondegenerateSquare v₀ v₁ v₂ v₃ ↔
      IsNondegenerateRectangle v₀ v₁ v₂ v₃ ∧ ‖v₁ - v₀‖ = ‖v₃ - v₀‖ := Iff.rfl

/-- **Orthogonal-diagonal characterization of squares.** Four points form a nondegenerate square iff
they form a nondegenerate rectangle with orthogonal diagonals `⟪v₂ - v₀, v₃ - v₁⟫_ℝ = 0`. -/
theorem isNondegenerateSquare_iff_inner_diag_eq_zero {v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)} :
    IsNondegenerateSquare v₀ v₁ v₂ v₃ ↔
      IsNondegenerateRectangle v₀ v₁ v₂ v₃ ∧ ⟪v₂ - v₀, v₃ - v₁⟫_ℝ = 0 := by
  refine and_congr_right fun hrect ↦ ?_
  rw [show v₂ - v₀ = (v₁ - v₀) + (v₃ - v₀) by rw [← hrect.2.2.2]; abel,
    show v₃ - v₁ = (v₃ - v₀) - (v₁ - v₀) by abel, inner_diag_of_orth hrect.2.2.1]
  exact ⟨fun heq ↦ by rw [heq]; ring,
    fun h0 ↦ by nlinarith [norm_nonneg (v₁ - v₀), norm_nonneg (v₃ - v₀)]⟩

/-- Two ordered quadruples `(v₀, v₁, v₂, v₃)` and `(w₀, w₁, w₂, w₃)` in `ℝ²` are **similar
rectangles** if both are nondegenerate rectangles and a Euclidean similarity `x ↦ c + s • U x`
(`s > 0`, `U ∈ O(2)`) maps `{v₀, v₁, v₂, v₃}` onto `{w₀, w₁, w₂, w₃}`. -/
def AreSimilarRectangles (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsNondegenerateRectangle v₀ v₁ v₂ v₃ ∧ IsNondegenerateRectangle w₀ w₁ w₂ w₃ ∧
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
      (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
      0 < s ∧ ({w₀, w₁, w₂, w₃} : Set (EuclideanSpace ℝ (Fin 2))) =
        (fun x ↦ c + s • U x) '' {v₀, v₁, v₂, v₃}

/-- Definitional unfolding of `AreSimilarRectangles`. -/
theorem areSimilarRectangles_def (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : EuclideanSpace ℝ (Fin 2)) :
    AreSimilarRectangles v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ ↔
      IsNondegenerateRectangle v₀ v₁ v₂ v₃ ∧ IsNondegenerateRectangle w₀ w₁ w₂ w₃ ∧
        ∃ (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
          (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
          0 < s ∧ ({w₀, w₁, w₂, w₃} : Set (EuclideanSpace ℝ (Fin 2))) =
            (fun x ↦ c + s • U x) '' {v₀, v₁, v₂, v₃} := Iff.rfl

section SimilarityAPI
variable {u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : EuclideanSpace ℝ (Fin 2)}

private theorem sim_sub (c : E2) (s : ℝ) (U : E2 ≃ₗᵢ[ℝ] E2) (x y : E2) :
    (c + s • U x) - (c + s • U y) = s • U (x - y) := by
  rw [add_sub_add_left_eq_sub, ← smul_sub, map_sub]

/-- Every Euclidean similarity `x ↦ c + s • U x` (`s > 0`) preserves `IsNondegenerateRectangle`. -/
theorem IsNondegenerateRectangle.map_similarity (h : IsNondegenerateRectangle v₀ v₁ v₂ v₃)
    (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s)
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsNondegenerateRectangle (c + s • U v₀) (c + s • U v₁) (c + s • U v₂) (c + s • U v₃) := by
  rcases h with ⟨h10, h30, horth, hpar⟩
  refine ⟨by rw [sim_sub]; exact smul_ne_zero hs.ne' (U.map_ne_zero_iff.2 h10),
    by rw [sim_sub]; exact smul_ne_zero hs.ne' (U.map_ne_zero_iff.2 h30), ?_,
    by rw [sim_sub, sim_sub, hpar]⟩
  rw [sim_sub, sim_sub, real_inner_smul_left, real_inner_smul_right, U.inner_map_map, horth,
    mul_zero, mul_zero]

/-- Every Euclidean similarity `x ↦ c + s • U x` (`s > 0`) preserves `IsNondegenerateSquare`. -/
theorem IsNondegenerateSquare.map_similarity (h : IsNondegenerateSquare v₀ v₁ v₂ v₃)
    (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s)
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsNondegenerateSquare (c + s • U v₀) (c + s • U v₁) (c + s • U v₂) (c + s • U v₃) :=
  ⟨h.1.map_similarity c hs U, by rw [sim_sub, sim_sub, norm_smul, norm_smul, U.norm_map,
    U.norm_map, h.2]⟩

/-- Reflexivity of `AreSimilarRectangles` on nondegenerate rectangles. -/
theorem AreSimilarRectangles.refl (h : IsNondegenerateRectangle v₀ v₁ v₂ v₃) :
    AreSimilarRectangles v₀ v₁ v₂ v₃ v₀ v₁ v₂ v₃ :=
  ⟨h, h, 0, 1, LinearIsometryEquiv.refl ℝ _, one_pos, by simp⟩

/-- Symmetry of `AreSimilarRectangles`. -/
theorem AreSimilarRectangles.symm (h : AreSimilarRectangles v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃) :
    AreSimilarRectangles w₀ w₁ w₂ w₃ v₀ v₁ v₂ v₃ := by
  rcases h with ⟨hv, hw, c, s, U, hs, hset⟩
  refine ⟨hw, hv, -(s⁻¹ • U.symm c), s⁻¹, U.symm, inv_pos.2 hs, ?_⟩
  rw [hset, ← image_comp, show ((fun x ↦ -(s⁻¹ • U.symm c) + s⁻¹ • U.symm x) ∘
    fun x ↦ c + s • U x) = id from funext fun x ↦ by
      simp [map_add, map_smul, smul_add, smul_smul, inv_mul_cancel₀ hs.ne'], image_id]

/-- Transitivity of `AreSimilarRectangles`. -/
theorem AreSimilarRectangles.trans (h₁ : AreSimilarRectangles u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃)
    (h₂ : AreSimilarRectangles v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃) :
    AreSimilarRectangles u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ := by
  rcases h₁ with ⟨hu, _, c₁, s₁, U₁, hs₁, hset₁⟩; rcases h₂ with ⟨_, hw, c₂, s₂, U₂, hs₂, hset₂⟩
  refine ⟨hu, hw, c₂ + s₂ • U₂ c₁, s₂ * s₁, U₁.trans U₂, mul_pos hs₂ hs₁, ?_⟩
  rw [hset₂, hset₁, ← image_comp]; congr 1; funext x
  simp [map_add, map_smul, smul_add, smul_smul, add_assoc]

end SimilarityAPI

/-- An ordered quadruple `(v₀, v₁, v₂, v₃)` is a **$\theta$-rectangle** if it is a nondegenerate
rectangle whose diagonals `v₂ - v₀` and `v₃ - v₁` form unoriented angle `θ`. -/
def IsThetaRectangle (θ : ℝ) (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsNondegenerateRectangle v₀ v₁ v₂ v₃ ∧ InnerProductGeometry.angle (v₂ - v₀) (v₃ - v₁) = θ

/-- Definitional unfolding of `IsThetaRectangle`. -/
theorem isThetaRectangle_def (θ : ℝ) (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    IsThetaRectangle θ v₀ v₁ v₂ v₃ ↔
      IsNondegenerateRectangle v₀ v₁ v₂ v₃ ∧ InnerProductGeometry.angle (v₂ - v₀) (v₃ - v₁) = θ :=
  Iff.rfl

section ThetaAPI
variable {θ : ℝ} {v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : EuclideanSpace ℝ (Fin 2)}

private theorem not_diag_eq_smul {r : ℝ} (hrect : IsNondegenerateRectangle v₀ v₁ v₂ v₃)
    (heq : v₃ - v₁ = r • (v₂ - v₀)) : False := by
  let a := v₁ - v₀; let b := v₃ - v₀; have hab : ⟪a, b⟫_ℝ = 0 := hrect.2.2.1
  have hrel : (1 + r) • a = (1 - r) • b := by
    have hd1 : v₂ - v₀ = a + b := by dsimp [a, b]; rw [← hrect.2.2.2]; abel
    have hd2 : v₃ - v₁ = b - a := by dsimp [a, b]; abel
    rw [hd1, hd2] at heq
    calc (1 + r) • a = r • (a + b) - (b - a) + (1 - r) • b := by module
      _ = (1 - r) • b := by rw [heq, sub_self, zero_add]
  have ha := congrArg (⟪a, ·⟫_ℝ) hrel; have hb := congrArg (⟪b, ·⟫_ℝ) hrel
  simp only [real_inner_smul_right, real_inner_comm a b, hab, mul_zero] at ha hb
  have hr1 : 1 + r = 0 := (mul_eq_zero.1 ha).resolve_right (inner_self_ne_zero.2 hrect.1)
  have hr2 : 1 - r = 0 := (mul_eq_zero.1 hb.symm).resolve_right (inner_self_ne_zero.2 hrect.2.1)
  linarith

/-- Every $\theta$-rectangle has diagonal angle strictly between $0$ and $\pi$. -/
theorem IsThetaRectangle.mem_Ioo (h : IsThetaRectangle θ v₀ v₁ v₂ v₃) :
    θ ∈ Set.Ioo 0 Real.pi := by
  rcases h with ⟨hrect, rfl⟩
  refine ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ ?_,
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun hpi ↦ ?_⟩
  · obtain ⟨_, r, -, heq⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h0.symm
    exact not_diag_eq_smul hrect heq
  · obtain ⟨_, r, -, heq⟩ := InnerProductGeometry.angle_eq_pi_iff.1 hpi
    exact not_diag_eq_smul hrect heq

/-- Cyclic shift sends a $\theta$-rectangle to a $(\pi - \theta)$-rectangle. -/
theorem IsThetaRectangle.rotate (h : IsThetaRectangle θ v₀ v₁ v₂ v₃) :
    IsThetaRectangle (Real.pi - θ) v₁ v₂ v₃ v₀ :=
  ⟨h.1.rotate, by rw [show v₀ - v₂ = -(v₂ - v₀) by abel, InnerProductGeometry.angle_neg_right,
    InnerProductGeometry.angle_comm, h.2]⟩

private theorem map_similarity_theta (h : IsThetaRectangle θ v₀ v₁ v₂ v₃) (c : E2) {s : ℝ}
    (hs : 0 < s) (U : E2 ≃ₗᵢ[ℝ] E2) :
    IsThetaRectangle θ (c + s • U v₀) (c + s • U v₁) (c + s • U v₂) (c + s • U v₃) :=
  ⟨h.1.map_similarity c hs U, by
    rw [sim_sub, sim_sub, InnerProductGeometry.angle_smul_smul hs.ne']
    exact (U.toLinearIsometry.angle_map (v₂ - v₀) (v₃ - v₁)).trans h.2⟩

private theorem isThetaRectangle_pi_div_two_iff :
    IsThetaRectangle (Real.pi / 2) v₀ v₁ v₂ v₃ ↔ IsNondegenerateSquare v₀ v₁ v₂ v₃ := by
  rw [isThetaRectangle_def, isNondegenerateSquare_iff_inner_diag_eq_zero,
    InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]

private def perp2 (v : E2) : E2 := vec2 (-v 1) (v 0)

private def frameFun (e : E2) (σ : ℝ) (x : E2) : E2 := x 0 • e + (σ * x 1) • perp2 e

private def frameInv (e : E2) (σ : ℝ) (y : E2) : E2 :=
  vec2 (e 0 * y 0 + e 1 * y 1) (σ * (-e 1 * y 0 + e 0 * y 1))

private noncomputable def unitFrameEquiv {e : E2} {σ : ℝ}
    (he : e 0 ^ 2 + e 1 ^ 2 = 1) (hσ : σ ^ 2 = 1) : E2 ≃ₗᵢ[ℝ] E2 where
  toFun := frameFun e σ
  invFun := frameInv e σ
  map_add' x y := ext_fin2 (by simp [frameFun, perp2]; ring) (by simp [frameFun, perp2]; ring)
  map_smul' r x := ext_fin2 (by simp [frameFun, perp2]; ring) (by simp [frameFun, perp2]; ring)
  left_inv x := by
    refine ext_fin2 ?_ ?_ <;> simp only [frameInv, frameFun, perp2, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
    · linear_combination x 0 * he
    · linear_combination x 1 * (e 0 ^ 2 + e 1 ^ 2) * hσ + x 1 * he
  right_inv y := by
    refine ext_fin2 ?_ ?_ <;> simp only [frameFun, frameInv, perp2, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
    · linear_combination e 1 * (-e 1 * y 0 + e 0 * y 1) * (-hσ) + y 0 * he
    · linear_combination e 0 * (-e 1 * y 0 + e 0 * y 1) * hσ + y 1 * he
  norm_map' x := by
    have hsq : ‖frameFun e σ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_fin2, norm_sq_fin2]; simp only [frameFun, perp2, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, vec2_zero, vec2_one]
      linear_combination (x 0 ^ 2 + σ ^ 2 * x 1 ^ 2) * he + x 1 ^ 2 * hσ
    change ‖frameFun e σ x‖ = ‖x‖; nlinarith [norm_nonneg (frameFun e σ x), norm_nonneg x]

private theorem isThetaRectangle_axisRect (z₀ : E2) {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hcos : (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) = Real.cos θ) :
    IsThetaRectangle θ (z₀ + vec2 (-x) (-y)) (z₀ + vec2 x (-y))
      (z₀ + vec2 x y) (z₀ + vec2 (-x) y) := by
  have hrect : IsNondegenerateRectangle (z₀ + vec2 (-x) (-y)) (z₀ + vec2 x (-y))
      (z₀ + vec2 x y) (z₀ + vec2 (-x) y) := by
    refine ⟨?_, ?_, by simp [inner_fin2], ext_fin2 (by simp) (by simp)⟩
    · intro hz; have := congrArg (· 0) hz; simp at this; linarith
    · intro hz; have := congrArg (· 1) hz; simp at this; linarith
  refine ⟨hrect, ?_⟩; rw [InnerProductGeometry.angle]
  have hd_sq : ‖(z₀ + vec2 x y) - (z₀ + vec2 (-x) (-y))‖ *
      ‖(z₀ + vec2 (-x) y) - (z₀ + vec2 x (-y))‖ = 4 * (x ^ 2 + y ^ 2) := by
    rw [← (isNondegenerateRectangle_iff_diagonals.1 hrect).2.1, ← sq, norm_sq_fin2]
    simp only [PiLp.sub_apply, PiLp.add_apply, vec2_zero, vec2_one]; ring
  have hd_in : ⟪(z₀ + vec2 x y) - (z₀ + vec2 (-x) (-y)),
      (z₀ + vec2 (-x) y) - (z₀ + vec2 x (-y))⟫_ℝ = 4 * (y ^ 2 - x ^ 2) := by
    rw [inner_fin2]; simp only [PiLp.sub_apply, PiLp.add_apply, vec2_zero, vec2_one]; ring
  have hden : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  rw [hd_in, hd_sq, show 4 * (y ^ 2 - x ^ 2) / (4 * (x ^ 2 + y ^ 2)) =
    (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) by field_simp [hden], hcos]
  exact Real.arccos_cos hθ.1.le hθ.2.le

private theorem isThetaRectangle_unitCircleModel {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    IsThetaRectangle θ (vec2 (-Real.sin (θ / 2)) (-Real.cos (θ / 2)))
      (vec2 (Real.sin (θ / 2)) (-Real.cos (θ / 2))) (vec2 (Real.sin (θ / 2)) (Real.cos (θ / 2)))
      (vec2 (-Real.sin (θ / 2)) (Real.cos (θ / 2))) := by
  have hs : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hc2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  have hcos : (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) /
      (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) = Real.cos θ := by
    rw [Real.sin_sq_add_cos_sq, div_one, hc2]; linear_combination -Real.cos_sq_add_sin_sq (θ / 2)
  simpa only [zero_add] using isThetaRectangle_axisRect 0 hs hc hθ hcos

private theorem areSimilar_unitCircleModel (hv : IsThetaRectangle θ v₀ v₁ v₂ v₃) :
    AreSimilarRectangles (vec2 (-Real.sin (θ / 2)) (-Real.cos (θ / 2)))
      (vec2 (Real.sin (θ / 2)) (-Real.cos (θ / 2))) (vec2 (Real.sin (θ / 2)) (Real.cos (θ / 2)))
      (vec2 (-Real.sin (θ / 2)) (Real.cos (θ / 2))) v₀ v₁ v₂ v₃ := by
  have hθ := hv.mem_Ioo; have hmod := isThetaRectangle_unitCircleModel hθ
  have hs_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hc_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  set a := v₁ - v₀; set b := v₃ - v₀; set r := ‖v₂ - v₀‖ / 2
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 hv.1.1
  have hr_pos : 0 < r := half_pos (norm_pos_iff.2 (diag_ne_zero hv.1).1)
  have hd1 : v₂ - v₀ = a + b := by dsimp [a, b]; rw [← hv.1.2.2.2]; abel
  have hd2 : v₃ - v₁ = b - a := by dsimp [a, b]; abel
  have hsum_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 4 * r ^ 2 := by
    have : ‖v₂ - v₀‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by rw [hd1, norm_sq_add_of_orth hv.1.2.2.1]
    dsimp [r]; linarith
  have hcs1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hdiff_sq :
      ‖b‖ ^ 2 - ‖a‖ ^ 2 = 4 * r ^ 2 * (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) := by
    have hca := InnerProductGeometry.cos_angle_mul_norm_mul_norm (v₂ - v₀) (v₃ - v₁)
    have hin : ⟪v₂ - v₀, v₃ - v₁⟫_ℝ = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
      rw [hd1, hd2, inner_diag_of_orth hv.1.2.2.1]
    have hc2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; congr 1; ring
    rw [hv.2, hc2, ← (isNondegenerateRectangle_iff_diagonals.1 hv.1).2.1, hin] at hca
    dsimp [r]; linear_combination 4 * (‖v₂ - v₀‖ / 2) ^ 2 * hcs1 - hca
  have ha_norm : ‖a‖ = 2 * r * Real.sin (θ / 2) := by
    have : ‖a‖ ^ 2 = (2 * r * Real.sin (θ / 2)) ^ 2 := by
      linear_combination (hsum_sq - hdiff_sq) / 2 - 2 * r ^ 2 * hcs1
    nlinarith [norm_nonneg a, mul_pos hr_pos hs_pos]
  have hb_norm : ‖b‖ = 2 * r * Real.cos (θ / 2) := by
    have : ‖b‖ ^ 2 = (2 * r * Real.cos (θ / 2)) ^ 2 := by
      linear_combination (hsum_sq + hdiff_sq) / 2 - 2 * r ^ 2 * hcs1
    nlinarith [norm_nonneg b, mul_pos hr_pos hc_pos]
  let e : E2 := ‖a‖⁻¹ • a
  have hec : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    rw [← norm_sq_fin2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha_pos),
      inv_mul_cancel₀ ha_pos.ne', one_pow]
  have heb : e 0 * b 0 + e 1 * b 1 = 0 := by
    rw [← inner_fin2]; dsimp [e]; rw [real_inner_smul_left, hv.1.2.2.1, mul_zero]
  have hpb_sq : (-e 1 * b 0 + e 0 * b 1) ^ 2 = ‖b‖ ^ 2 := by
    rw [norm_sq_fin2]; linear_combination (b 0 ^ 2 + b 1 ^ 2) * hec - (e 0 * b 0 + e 1 * b 1) * heb
  obtain ⟨σ, hσ2, hσb⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ -e 1 * b 0 + e 0 * b 1 = σ * ‖b‖ :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 hpb_sq).elim (fun h ↦ ⟨1, by norm_num, by linarith⟩)
      fun h ↦ ⟨-1, by norm_num, by linarith⟩
  have hb_eq : b = (σ * (2 * r * Real.cos (θ / 2))) • perp2 e := by
    rw [← hb_norm, ← hσb]; refine ext_fin2 ?_ ?_ <;>
      simp only [perp2, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
    · linear_combination -b 0 * hec + e 0 * heb
    · linear_combination -b 1 * hec + e 1 * heb
  have ha_eq : a = (2 * r * Real.sin (θ / 2)) • e := by
    rw [← ha_norm]; exact (smul_inv_smul₀ ha_pos.ne' a).symm
  let U := unitFrameEquiv hec hσ2
  let c : E2 := v₀ + r • U (vec2 (Real.sin (θ / 2)) (Real.cos (θ / 2)))
  have hmap (sx sy : ℝ) : c + r • U (vec2 sx sy) =
      v₀ + ((sx + Real.sin (θ / 2)) * r) • e + ((sy + Real.cos (θ / 2)) * r * σ) • perp2 e := by
    change v₀ + r • frameFun e σ (vec2 (Real.sin (θ / 2)) (Real.cos (θ / 2))) +
      r • frameFun e σ (vec2 sx sy) = _
    simp only [frameFun, vec2_zero, vec2_one, smul_add, smul_smul]; module
  have hf0 : c + r • U (vec2 (-Real.sin (θ / 2)) (-Real.cos (θ / 2))) = v₀ := by simp [hmap]
  have hf1 : c + r • U (vec2 (Real.sin (θ / 2)) (-Real.cos (θ / 2))) = v₁ := by
    rw [hmap, neg_add_cancel, zero_mul, zero_mul, zero_smul, add_zero,
      show (Real.sin (θ / 2) + Real.sin (θ / 2)) * r = 2 * r * Real.sin (θ / 2) by ring, ← ha_eq]
    dsimp [a]; abel
  have hf3 : c + r • U (vec2 (-Real.sin (θ / 2)) (Real.cos (θ / 2))) = v₃ := by
    rw [hmap, neg_add_cancel, zero_mul, zero_smul, add_zero,
      show (Real.cos (θ / 2) + Real.cos (θ / 2)) * r * σ = σ * (2 * r * Real.cos (θ / 2)) by ring,
      ← hb_eq]; dsimp [b]; abel
  have hf2 : c + r • U (vec2 (Real.sin (θ / 2)) (Real.cos (θ / 2))) = v₂ := by
    rw [hmap, show (Real.sin (θ / 2) + Real.sin (θ / 2)) * r = 2 * r * Real.sin (θ / 2) by ring,
      show (Real.cos (θ / 2) + Real.cos (θ / 2)) * r * σ = σ * (2 * r * Real.cos (θ / 2)) by ring,
      ← ha_eq, ← hb_eq, add_assoc, ← hd1, add_sub_cancel]
  exact ⟨hmod.1, hv.1, c, r, U, hr_pos, by simp [hf0, hf1, hf2, hf3]⟩

private theorem sum_finset_rect [DecidableEq E2] {u₀ u₁ u₂ u₃ : E2}
    (hu : IsNondegenerateRectangle u₀ u₁ u₂ u₃) :
    ∑ x ∈ ({u₀, u₁, u₂, u₃} : Finset E2), x = (2 : ℝ) • (u₀ + u₂) := by
  have hne (i j : Fin 4) (hij : i ≠ j) : ![u₀, u₁, u₂, u₃] i ≠ ![u₀, u₁, u₂, u₃] j :=
    fun h ↦ hij (hu.injective_fin4 h)
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · calc u₀ + (u₁ + (u₂ + u₃)) = (u₀ + u₂) + (u₁ + u₃) := by abel
      _ = (u₀ + u₂) + (u₀ + u₂) := by rw [← (isNondegenerateRectangle_iff_diagonals.1 hu).1]
      _ = (2 : ℝ) • (u₀ + u₂) := (two_smul ℝ _).symm
  · simpa using hne 2 3 (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne 1 2 (by decide), hne 1 3 (by decide)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)⟩

private theorem angle_eq_or_pi_sub_of_eq_first {u₀ u₁ u₂ u₃ : E2}
    (hu : IsNondegenerateRectangle u₀ u₁ u₂ u₃) (hw : IsNondegenerateRectangle w₀ w₁ w₂ w₃)
    (hmid : u₀ + u₂ = w₀ + w₂) (hu0 : u₀ = w₀) (hu1 : u₁ ∈ ({w₀, w₁, w₂, w₃} : Set E2)) :
    InnerProductGeometry.angle (u₂ - u₀) (u₃ - u₁) =
        InnerProductGeometry.angle (w₂ - w₀) (w₃ - w₁) ∨
      InnerProductGeometry.angle (u₂ - u₀) (u₃ - u₁) =
        Real.pi - InnerProductGeometry.angle (w₂ - w₀) (w₃ - w₁) := by
  have hu2 : u₂ = w₂ := add_left_cancel (hu0 ▸ hmid)
  have hmu := (isNondegenerateRectangle_iff_diagonals.1 hu).1
  have hmw := (isNondegenerateRectangle_iff_diagonals.1 hw).1
  rcases hu1 with h1 | h1 | h1 | h1
  · exact absurd (hu.injective_fin4 (by simpa using hu0.trans h1.symm) : (0 : Fin 4) = 1)
      (by decide)
  · have hu3 : u₃ = w₃ := add_left_cancel ((h1 ▸ hmu).symm.trans (hmid.trans hmw))
    rw [hu0, h1, hu2, hu3]; exact Or.inl rfl
  · exact absurd (hu.injective_fin4 (by simpa using hu2.trans h1.symm) : (2 : Fin 4) = 1)
      (by decide)
  · have hu3 : u₃ = w₁ := add_left_cancel
      (calc w₃ + u₃ = u₁ + u₃ := by rw [h1]
        _ = w₃ + w₁ := by rw [← hmu, hmid, hmw, add_comm])
    rw [hu0, h1, hu2, hu3, show w₁ - w₃ = -(w₃ - w₁) by abel, InnerProductGeometry.angle_neg_right]
    exact Or.inr rfl

/-- **Diagonal-angle classification of rectangle similarity.** Two quadruples in `ℝ²` are similar
rectangles iff both are nondegenerate rectangles whose diagonal angles agree up to `θ ↔ π - θ`. -/
theorem areSimilarRectangles_iff_angle_eq_or_pi_sub :
    AreSimilarRectangles v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ ↔
      IsNondegenerateRectangle v₀ v₁ v₂ v₃ ∧ IsNondegenerateRectangle w₀ w₁ w₂ w₃ ∧
        (InnerProductGeometry.angle (v₂ - v₀) (v₃ - v₁) =
            InnerProductGeometry.angle (w₂ - w₀) (w₃ - w₁) ∨
          InnerProductGeometry.angle (v₂ - v₀) (v₃ - v₁) =
            Real.pi - InnerProductGeometry.angle (w₂ - w₀) (w₃ - w₁)) := by
  refine ⟨fun ⟨hv, hw, c, s, U, hs, hset⟩ ↦ ⟨hv, hw, ?_⟩, ?_⟩
  · set f := fun x : E2 ↦ c + s • U x
    have hu : IsNondegenerateRectangle (f v₀) (f v₁) (f v₂) (f v₃) := hv.map_similarity c hs U
    have hset_u : ({w₀, w₁, w₂, w₃} : Set _) = {f v₀, f v₁, f v₂, f v₃} := by simpa using hset
    have hmid : f v₀ + f v₂ = w₀ + w₂ := by
      classical
      have hfin : ({w₀, w₁, w₂, w₃} : Finset _) = {f v₀, f v₁, f v₂, f v₃} :=
        Finset.coe_inj.1 (by simpa using hset_u)
      have hsum := congrArg (fun S : Finset _ ↦ ∑ x ∈ S, x) hfin.symm
      rw [sum_finset_rect hu, sum_finset_rect hw] at hsum
      exact smul_right_injective _ two_ne_zero hsum
    have hmw := (isNondegenerateRectangle_iff_diagonals.1 hw).1
    have hu0_mem : f v₀ ∈ ({w₀, w₁, w₂, w₃} : Set _) := by rw [hset_u]; simp
    have hu1_mem : f v₁ ∈ ({w₀, w₁, w₂, w₃} : Set _) := by rw [hset_u]; simp
    rw [← (map_similarity_theta ⟨hv, rfl⟩ c hs U).2]
    have hθw : IsThetaRectangle (InnerProductGeometry.angle (w₂ - w₀) (w₃ - w₁)) w₀ w₁ w₂ w₃ :=
      ⟨hw, rfl⟩
    rcases hu0_mem with h0 | h0 | h0 | h0
    · exact angle_eq_or_pi_sub_of_eq_first hu hw hmid h0 hu1_mem
    · have hr := angle_eq_or_pi_sub_of_eq_first hu hw.rotate (hmid.trans hmw) h0
        (by rcases hu1_mem with rfl | rfl | rfl | rfl <;> simp)
      rw [hθw.rotate.2, sub_sub_cancel] at hr; exact hr.symm
    · have hr := angle_eq_or_pi_sub_of_eq_first hu hw.rotate.rotate
        (by rw [add_comm w₂ w₀]; exact hmid) h0
        (by rcases hu1_mem with rfl | rfl | rfl | rfl <;> simp)
      rw [hθw.rotate.rotate.2, sub_sub_cancel] at hr; exact hr
    · have hr := angle_eq_or_pi_sub_of_eq_first hu hw.rotate.rotate.rotate
        (by rw [add_comm w₃ w₁]; exact hmid.trans hmw) h0
        (by rcases hu1_mem with rfl | rfl | rfl | rfl <;> simp)
      rw [hθw.rotate.rotate.rotate.2, sub_sub_cancel, sub_sub_cancel] at hr; exact hr.symm
  · rintro ⟨hv, hw, hang | hang⟩
    · exact (areSimilar_unitCircleModel ⟨hv, hang⟩).symm.trans
        (areSimilar_unitCircleModel ⟨hw, rfl⟩)
    · have hv_rot : IsThetaRectangle (InnerProductGeometry.angle (w₂ - w₀) (w₃ - w₁))
          v₁ v₂ v₃ v₀ := by simpa only [sub_sub_cancel] using IsThetaRectangle.rotate ⟨hv, hang⟩
      rcases (areSimilar_unitCircleModel hv_rot).symm.trans
          (areSimilar_unitCircleModel ⟨hw, rfl⟩) with ⟨_, _, c, s, U, hs, hset⟩
      exact ⟨hv, hw, c, s, U, hs, hset.trans (congrArg _ (by ext x; simp [or_comm, or_left_comm]))⟩

end ThetaAPI

/-- A subset `C ⊆ ℝ²` **inscribes a $\theta$-rectangle** if four points of `C` form a
$\theta$-rectangle. -/
def InscribesThetaRectangle (C : Set (EuclideanSpace ℝ (Fin 2))) (θ : ℝ) : Prop :=
  ∃ v₀ ∈ C, ∃ v₁ ∈ C, ∃ v₂ ∈ C, ∃ v₃ ∈ C, IsThetaRectangle θ v₀ v₁ v₂ v₃

/-- Definitional unfolding of `InscribesThetaRectangle`. -/
theorem inscribesThetaRectangle_def (C : Set (EuclideanSpace ℝ (Fin 2))) (θ : ℝ) :
    InscribesThetaRectangle C θ ↔
      ∃ v₀ ∈ C, ∃ v₁ ∈ C, ∃ v₂ ∈ C, ∃ v₃ ∈ C, IsThetaRectangle θ v₀ v₁ v₂ v₃ := Iff.rfl

/-- A subset `C ⊆ ℝ²` **inscribes a square** if four points of `C` form a nondegenerate square. -/
def InscribesSquare (C : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ v₀ ∈ C, ∃ v₁ ∈ C, ∃ v₂ ∈ C, ∃ v₃ ∈ C, IsNondegenerateSquare v₀ v₁ v₂ v₃

/-- Definitional unfolding of `InscribesSquare`. -/
theorem inscribesSquare_def (C : Set (EuclideanSpace ℝ (Fin 2))) :
    InscribesSquare C ↔
      ∃ v₀ ∈ C, ∃ v₁ ∈ C, ∃ v₂ ∈ C, ∃ v₃ ∈ C, IsNondegenerateSquare v₀ v₁ v₂ v₃ := Iff.rfl

/-- A subset `C ⊆ ℝ²` **inscribes every rectangle** if for every nondegenerate model rectangle
`(w₀, w₁, w₂, w₃)` in `ℝ²`, `C` contains four vertices forming a rectangle similar to it. -/
def InscribesEveryRectangle (C : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ ⦃w₀ w₁ w₂ w₃ : EuclideanSpace ℝ (Fin 2)⦄, IsNondegenerateRectangle w₀ w₁ w₂ w₃ →
    ∃ v₀ ∈ C, ∃ v₁ ∈ C, ∃ v₂ ∈ C, ∃ v₃ ∈ C, AreSimilarRectangles v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃

/-- Definitional unfolding of `InscribesEveryRectangle`. -/
theorem inscribesEveryRectangle_def (C : Set (EuclideanSpace ℝ (Fin 2))) :
    InscribesEveryRectangle C ↔
      ∀ ⦃w₀ w₁ w₂ w₃ : EuclideanSpace ℝ (Fin 2)⦄, IsNondegenerateRectangle w₀ w₁ w₂ w₃ →
        ∃ v₀ ∈ C, ∃ v₁ ∈ C, ∃ v₂ ∈ C, ∃ v₃ ∈ C, AreSimilarRectangles v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ :=
  Iff.rfl

/-- Inscribing a $(\pi - \theta)$-rectangle is equivalent to inscribing a $\theta$-rectangle. -/
@[simp]
theorem inscribesThetaRectangle_pi_sub_iff {C : Set (EuclideanSpace ℝ (Fin 2))} {θ : ℝ} :
    InscribesThetaRectangle C (Real.pi - θ) ↔ InscribesThetaRectangle C θ := by
  have hrot {α : ℝ} : InscribesThetaRectangle C α → InscribesThetaRectangle C (Real.pi - α) := by
    rintro ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, v₃, hv₃, hθ⟩
    exact ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, v₀, hv₀, hθ.rotate⟩
  exact ⟨fun h ↦ by simpa only [sub_sub_cancel] using hrot h, hrot⟩

/-- Inscribing a $(\pi / 2)$-rectangle is equivalent to inscribing a square. -/
@[simp]
theorem inscribesThetaRectangle_pi_div_two_iff {C : Set (EuclideanSpace ℝ (Fin 2))} :
    InscribesThetaRectangle C (Real.pi / 2) ↔ InscribesSquare C := by
  simp only [inscribesThetaRectangle_def, inscribesSquare_def, isThetaRectangle_pi_div_two_iff]

/-- **Universal rectangular inscription equals $\theta$-inscription on $(0, \pi)$.** A set `C ⊆ ℝ²`
inscribes every rectangle iff `C` inscribes a $\theta$-rectangle for every `θ ∈ (0, π)`. -/
theorem inscribesEveryRectangle_iff_forall_theta {C : Set (EuclideanSpace ℝ (Fin 2))} :
    InscribesEveryRectangle C ↔ ∀ θ ∈ Set.Ioo 0 Real.pi, InscribesThetaRectangle C θ := by
  refine ⟨fun hC θ hθ ↦ ?_, fun hforall w₀ w₁ w₂ w₃ hw ↦ ?_⟩
  · have hmod := isThetaRectangle_unitCircleModel hθ
    obtain ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, v₃, hv₃, hsim⟩ := hC hmod.1
    rcases areSimilarRectangles_iff_angle_eq_or_pi_sub.1 hsim with ⟨hv, -, hang | hang⟩
    · exact ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, v₃, hv₃, hv, hang.trans hmod.2⟩
    · rw [hmod.2] at hang; have hrot := IsThetaRectangle.rotate ⟨hv, hang⟩
      rw [sub_sub_cancel] at hrot; exact ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, v₀, hv₀, hrot⟩
  · obtain ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, v₃, hv₃, hv, hang⟩ :=
      hforall _ (IsThetaRectangle.mem_Ioo ⟨hw, rfl⟩)
    exact ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, v₃, hv₃,
      areSimilarRectangles_iff_angle_eq_or_pi_sub.2 ⟨hv, hw, Or.inl hang⟩⟩

/-- Every set inscribing rectangles of every similarity class inscribes a nondegenerate square. -/
theorem InscribesEveryRectangle.inscribesSquare {C : Set (EuclideanSpace ℝ (Fin 2))}
    (h : InscribesEveryRectangle C) : InscribesSquare C :=
  inscribesThetaRectangle_pi_div_two_iff.1 <| inscribesEveryRectangle_iff_forall_theta.1 h
    (Real.pi / 2) ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩

/-! ### 2. Conic Base Cases and Geometric Sharpness Results -/

/-- **Base case 1 (Euclidean circles).** Every circle `Metric.sphere z₀ r` of positive radius
`r > 0` in `ℝ²` inscribes a rectangle of every similarity class. -/
theorem inscribesEveryRectangle_sphere (z₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    InscribesEveryRectangle (Metric.sphere z₀ r) := by
  refine inscribesEveryRectangle_iff_forall_theta.2 fun θ hθ ↦ ?_
  let U := LinearIsometryEquiv.refl ℝ E2
  have himg := map_similarity_theta (isThetaRectangle_unitCircleModel hθ) z₀ hr U
  have hmem (sx sy : ℝ) (hs : sx ^ 2 + sy ^ 2 = 1) : z₀ + r • U (vec2 sx sy) ∈ sphere z₀ r := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hn : ‖vec2 sx sy‖ = 1 := by
      have hsq : ‖vec2 sx sy‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simpa using hs
      nlinarith [norm_nonneg (vec2 sx sy)]
    change r * ‖vec2 sx sy‖ = r; rw [hn, mul_one]
  exact ⟨_, hmem _ _ (by simp), _, hmem _ _ (by simp), _, hmem _ _ (by simp),
    _, hmem _ _ (by simp), himg⟩

/-- Every circle `Metric.sphere z₀ r` of positive radius `r > 0` in `ℝ²` inscribes a nondegenerate
square. -/
theorem inscribesSquare_sphere (z₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    InscribesSquare (Metric.sphere z₀ r) :=
  (inscribesEveryRectangle_sphere z₀ hr).inscribesSquare

/-- **Base case 2 (axis-aligned ellipses).** Every nondegenerate axis-aligned ellipse
`{(p₀ - z₀₀)² / a² + (p₁ - z₀₁)² / b² = 1}` (`a > 0`, `b > 0`) in `ℝ²` inscribes a rectangle of
every similarity class. -/
theorem inscribesEveryRectangle_axisEllipse
    (z₀ : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    InscribesEveryRectangle
      {p : EuclideanSpace ℝ (Fin 2) | (p 0 - z₀ 0) ^ 2 / a ^ 2 + (p 1 - z₀ 1) ^ 2 / b ^ 2 = 1} := by
  refine inscribesEveryRectangle_iff_forall_theta.2 fun θ hθ ↦ ?_
  let h : ℝ → ℝ := fun φ ↦ (b ^ 2 * Real.sin φ ^ 2 - a ^ 2 * Real.cos φ ^ 2) /
    (a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2)
  have hden_pos (φ : ℝ) : 0 < a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2 := by
    rcases eq_or_ne (Real.cos φ) 0 with hc0 | hc0
    · have hs1 : Real.sin φ ^ 2 = 1 := by
        have := Real.cos_sq_add_sin_sq φ; rw [hc0] at this; linarith
      rw [hc0, hs1]; positivity
    · have := mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hc0); positivity
  have h_cont : ContinuousOn h (Icc 0 (Real.pi / 2)) :=
    (((continuous_const.mul (Real.continuous_sin.pow 2)).sub
      (continuous_const.mul (Real.continuous_cos.pow 2))).div
      ((continuous_const.mul (Real.continuous_cos.pow 2)).add
        (continuous_const.mul (Real.continuous_sin.pow 2))) fun φ ↦ (hden_pos φ).ne').continuousOn
  have hh0 : h 0 = -1 := by dsimp [h]; rw [Real.sin_zero, Real.cos_zero]; field_simp [ha.ne']; ring
  have hhpi : h (Real.pi / 2) = 1 := by
    dsimp [h]; rw [Real.sin_pi_div_two, Real.cos_pi_div_two]; field_simp [hb.ne']; ring
  have hcos_gt : -1 < Real.cos θ := by
    rw [← Real.cos_pi]; exact Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := intermediate_value_Icc (half_pos Real.pi_pos).le h_cont
    (by rw [hh0, hhpi]; exact ⟨hcos_gt.le, hcos_lt.le⟩)
  have hφ_pos : 0 < φ := lt_of_le_of_ne hφ_mem.1 fun h0 ↦ by rw [← h0, hh0] at hφ_eq; linarith
  have hφ_lt : φ < Real.pi / 2 :=
    lt_of_le_of_ne hφ_mem.2 fun hp ↦ by rw [hp, hhpi] at hφ_eq; linarith
  set x := a * Real.cos φ; set y := b * Real.sin φ
  have hx : 0 < x := mul_pos ha (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_lt⟩)
  have hy : 0 < y := mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos]))
  have hmem_ell (sx sy : ℝ) (hsx : sx ^ 2 = x ^ 2) (hsy : sy ^ 2 = y ^ 2) :
      z₀ + vec2 sx sy ∈ {p : E2 | (p 0 - z₀ 0) ^ 2 / a ^ 2 + (p 1 - z₀ 1) ^ 2 / b ^ 2 = 1} := by
    change ((z₀ + vec2 sx sy) 0 - z₀ 0) ^ 2 / a ^ 2 + ((z₀ + vec2 sx sy) 1 - z₀ 1) ^ 2 / b ^ 2 = 1
    simp only [PiLp.add_apply, vec2_zero, vec2_one, add_sub_cancel_left, hsx, hsy]; dsimp [x, y]
    rw [mul_pow, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.ne'),
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hb.ne')]
    exact Real.cos_sq_add_sin_sq φ
  exact ⟨_, hmem_ell (-x) (-y) (by ring) (by ring), _, hmem_ell x (-y) rfl (by ring),
    _, hmem_ell x y rfl rfl, _, hmem_ell (-x) y (by ring) rfl,
    isThetaRectangle_axisRect z₀ hx hy hθ (by rw [← hφ_eq]; dsimp [h, x, y]; ring)⟩

/-- **Sharpness 1 (angle range $(0, \pi)$).** When `θ ∉ (0, π)`, no subset of `ℝ²` inscribes a
$\theta$-rectangle. -/
theorem not_inscribesThetaRectangle_of_notMem_Ioo
    {C : Set (EuclideanSpace ℝ (Fin 2))} {θ : ℝ} (hθ : θ ∉ Set.Ioo 0 Real.pi) :
    ¬ InscribesThetaRectangle C θ := by rintro ⟨v₀, _, v₁, _, v₂, _, v₃, _, h⟩; exact hθ h.mem_Ioo

/-- **Sharpness 2 (collinear degeneracy).** No subset `C` of a 1D affine line
`{p₀ + t • dir | t : ℝ}` in `ℝ²` inscribes a nondegenerate square. -/
theorem not_inscribesSquare_of_collinear {C : Set (EuclideanSpace ℝ (Fin 2))}
    {p₀ dir : EuclideanSpace ℝ (Fin 2)} (hC : C ⊆ {p₀ + t • dir | t : ℝ}) :
    ¬ InscribesSquare C := by
  rintro ⟨v₀, hv₀, v₁, hv₁, v₂, _, v₃, hv₃, ⟨⟨h10, h30, horth, -⟩, -⟩⟩
  obtain ⟨t₀, rfl⟩ := hC hv₀; obtain ⟨t₁, rfl⟩ := hC hv₁; obtain ⟨t₃, rfl⟩ := hC hv₃
  rw [add_sub_add_left_eq_sub, ← sub_smul] at h10 h30
  rw [add_sub_add_left_eq_sub, ← sub_smul, add_sub_add_left_eq_sub, ← sub_smul,
    real_inner_smul_left, real_inner_smul_right] at horth
  exact mul_ne_zero (left_ne_zero_of_smul h10)
    (mul_ne_zero (left_ne_zero_of_smul h30) (inner_self_ne_zero.2 (right_ne_zero_of_smul h10)))
    horth

end PaperLib.EuclideanGeometry
