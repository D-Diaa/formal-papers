module

public import PaperLib.Geometry.Euclidean.RulerCompass.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Planar Squares, Circumcircles, Collinearity Bounds, and Area

This module formalizes planar squares on `EuclideanSpace ℝ (Fin 2)` via their four vertices in
cyclic order and target area `A > 0`:

* **Planar squares and vertex sets**: `EuclideanGeometry.IsPlanarSquare`,
  `EuclideanGeometry.IsSquareVertexSet`, projection and injectivity lemmas, cardinality `4`,
  orthogonal frame and diagonal midpoint identities, and constructors from orthogonal edge vectors,
  coordinate diamonds, and `EuclideanGeometry.squareCorner`.
* **Circumcircles and collinearity**: `EuclideanGeometry.IsPlanarSquare.mem_circumcircle`,
  `EuclideanGeometry.IsPlanarSquare.cospherical`,
  `EuclideanGeometry.IsPlanarSquare.circumcircle_unique` (uniqueness of the circumcircle via
  circle--circle intersection bounds), `EuclideanGeometry.IsPlanarSquare.not_three_collinear`,
  and the line--square intersection bound `≤ 2`.
* **Convex hull area**: `EuclideanGeometry.convexHull_squareCorner_eq_centeredSquare`,
  `EuclideanGeometry.IsPlanarSquare.volume_real_convexHull`, and
  `EuclideanGeometry.IsSquareVertexSet.volume_real_convexHull`.

## Main declarations

* `EuclideanGeometry.IsPlanarSquare`, `EuclideanGeometry.isPlanarSquare_def`,
  `EuclideanGeometry.isPlanarSquare_iff`, `EuclideanGeometry.IsPlanarSquare.pos`,
  `EuclideanGeometry.IsPlanarSquare.dist_adj_sq`,
  `EuclideanGeometry.IsPlanarSquare.dist_diag_zero_two_sq`,
  `EuclideanGeometry.IsPlanarSquare.dist_diag_one_three_sq`,
  `EuclideanGeometry.IsPlanarSquare.injective`,
  `EuclideanGeometry.IsPlanarSquare.ncard_range_eq_four`,
  `EuclideanGeometry.IsPlanarSquare.orthogonal_rotation`,
  `EuclideanGeometry.IsPlanarSquare.midpoint_diag_eq`.
* `EuclideanGeometry.IsSquareVertexSet`, `EuclideanGeometry.isSquareVertexSet_def`,
  `EuclideanGeometry.isSquareVertexSet_iff`, `EuclideanGeometry.IsSquareVertexSet.ncard_eq_four`.
* `EuclideanGeometry.isPlanarSquare_of_orthogonal`, `EuclideanGeometry.isPlanarSquare_diamond`,
  `EuclideanGeometry.isPlanarSquare_squareCorner`.
* `EuclideanGeometry.IsPlanarSquare.mem_circumcircle`,
  `EuclideanGeometry.IsPlanarSquare.cospherical`,
  `EuclideanGeometry.IsPlanarSquare.circumcircle_unique`,
  `EuclideanGeometry.IsPlanarSquare.not_three_collinear`,
  `EuclideanGeometry.IsPlanarSquare.ncard_inter_rulerLine_le_two`,
  `EuclideanGeometry.IsSquareVertexSet.ncard_inter_rulerLine_le_two`.
* `EuclideanGeometry.convexHull_squareCorner_eq_centeredSquare`,
  `EuclideanGeometry.IsPlanarSquare.volume_real_convexHull`,
  `EuclideanGeometry.IsSquareVertexSet.volume_real_convexHull`.

## Source correspondence

* Section `\label{sec:geometry-euclidean-ruler-compass}`, Subsection *Planar Squares,
  Circumcircles, and Area*:
  - Definition `\label{def:rc-square}`: `EuclideanGeometry.IsPlanarSquare`,
    `EuclideanGeometry.IsSquareVertexSet`, `EuclideanGeometry.IsPlanarSquare.injective`,
    `EuclideanGeometry.IsPlanarSquare.ncard_range_eq_four`,
    `EuclideanGeometry.IsSquareVertexSet.ncard_eq_four`,
    `EuclideanGeometry.IsPlanarSquare.orthogonal_rotation`,
    `EuclideanGeometry.IsPlanarSquare.midpoint_diag_eq`,
    `EuclideanGeometry.isPlanarSquare_of_orthogonal`, `EuclideanGeometry.isPlanarSquare_diamond`,
    `EuclideanGeometry.isPlanarSquare_squareCorner`.
  - Proposition `\label{prop:rc-square-circumcircle}`:
    `EuclideanGeometry.IsPlanarSquare.mem_circumcircle`,
    `EuclideanGeometry.IsPlanarSquare.cospherical`,
    `EuclideanGeometry.IsPlanarSquare.circumcircle_unique`,
    `EuclideanGeometry.IsPlanarSquare.not_three_collinear`,
    `EuclideanGeometry.IsPlanarSquare.ncard_inter_rulerLine_le_two`,
    `EuclideanGeometry.IsSquareVertexSet.ncard_inter_rulerLine_le_two`.
  - Proposition `\label{prop:rc-square-area}`:
    `EuclideanGeometry.convexHull_squareCorner_eq_centeredSquare`,
    `EuclideanGeometry.IsPlanarSquare.volume_real_convexHull`,
    `EuclideanGeometry.IsSquareVertexSet.volume_real_convexHull`.
-/

public section

namespace EuclideanGeometry

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

/-! ### Planar squares, vertex sets, and orthogonal frames -/

section PlanarSquares

/-- A cyclic quadruple `v : Fin 4 → EuclideanSpace ℝ (Fin 2)` forms a planar square of area
`A > 0` when all four edges have squared length `A` and both diagonals have squared length
`2 * A`. -/
def IsPlanarSquare (v : Fin 4 → EuclideanSpace ℝ (Fin 2)) (A : ℝ) : Prop :=
  0 < A ∧ (∀ i : Fin 4, dist (v i) (v (i + 1)) ^ 2 = A) ∧
    dist (v 0) (v 2) ^ 2 = 2 * A ∧ dist (v 1) (v 3) ^ 2 = 2 * A

/-- Definitional unfolding of `EuclideanGeometry.IsPlanarSquare`. -/
lemma isPlanarSquare_def (v : Fin 4 → EuclideanSpace ℝ (Fin 2)) (A : ℝ) :
    IsPlanarSquare v A ↔
      0 < A ∧ (∀ i : Fin 4, dist (v i) (v (i + 1)) ^ 2 = A) ∧
        dist (v 0) (v 2) ^ 2 = 2 * A ∧ dist (v 1) (v 3) ^ 2 = 2 * A :=
  Iff.rfl

/-- Characterization of `EuclideanGeometry.IsPlanarSquare`. -/
@[simp, grind =]
lemma isPlanarSquare_iff {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ} :
    IsPlanarSquare v A ↔
      0 < A ∧ (∀ i : Fin 4, dist (v i) (v (i + 1)) ^ 2 = A) ∧
        dist (v 0) (v 2) ^ 2 = 2 * A ∧ dist (v 1) (v 3) ^ 2 = 2 * A :=
  Iff.rfl

/-- A set `S ⊆ EuclideanSpace ℝ (Fin 2)` is the vertex set of a planar square of area `A` when
it is the range of some cyclic quadruple satisfying `IsPlanarSquare v A`. -/
def IsSquareVertexSet (S : Set (EuclideanSpace ℝ (Fin 2))) (A : ℝ) : Prop :=
  ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 2), IsPlanarSquare v A ∧ S = Set.range v

/-- Definitional unfolding of `EuclideanGeometry.IsSquareVertexSet`. -/
lemma isSquareVertexSet_def (S : Set (EuclideanSpace ℝ (Fin 2))) (A : ℝ) :
    IsSquareVertexSet S A ↔
      ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 2), IsPlanarSquare v A ∧ S = Set.range v :=
  Iff.rfl

/-- Characterization of `EuclideanGeometry.IsSquareVertexSet`. -/
@[simp, grind =]
lemma isSquareVertexSet_iff {S : Set (EuclideanSpace ℝ (Fin 2))} {A : ℝ} :
    IsSquareVertexSet S A ↔
      ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 2), IsPlanarSquare v A ∧ S = Set.range v :=
  Iff.rfl

/-- Positivity of the area parameter of a planar square. -/
lemma IsPlanarSquare.pos {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) : 0 < A :=
  h.1

/-- Squared length of each edge of a planar square. -/
lemma IsPlanarSquare.dist_adj_sq {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) (i : Fin 4) : dist (v i) (v (i + 1)) ^ 2 = A :=
  h.2.1 i

/-- Squared length of the first diagonal `v 0`--`v 2` of a planar square. -/
lemma IsPlanarSquare.dist_diag_zero_two_sq {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) : dist (v 0) (v 2) ^ 2 = 2 * A :=
  h.2.2.1

/-- Squared length of the second diagonal `v 1`--`v 3` of a planar square. -/
lemma IsPlanarSquare.dist_diag_one_three_sq {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) : dist (v 1) (v 3) ^ 2 = 2 * A :=
  h.2.2.2

/-- The four vertices of a planar square are pairwise distinct. -/
theorem IsPlanarSquare.injective {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) : Function.Injective v := by
  have hne_of_sq_pos : ∀ {i j : Fin 4}, 0 < dist (v i) (v j) ^ 2 → v i ≠ v j := by
    intro i j hpos heq
    rw [heq, dist_self] at hpos
    norm_num at hpos
  have h01 : v 0 ≠ v 1 :=
    hne_of_sq_pos (by rw [show (1 : Fin 4) = 0 + 1 from rfl, h.dist_adj_sq 0]; exact h.pos)
  have h12 : v 1 ≠ v 2 :=
    hne_of_sq_pos (by rw [show (2 : Fin 4) = 1 + 1 from rfl, h.dist_adj_sq 1]; exact h.pos)
  have h23 : v 2 ≠ v 3 :=
    hne_of_sq_pos (by rw [show (3 : Fin 4) = 2 + 1 from rfl, h.dist_adj_sq 2]; exact h.pos)
  have h30 : v 3 ≠ v 0 :=
    hne_of_sq_pos (by rw [show (0 : Fin 4) = 3 + 1 from rfl, h.dist_adj_sq 3]; exact h.pos)
  have h02 : v 0 ≠ v 2 := hne_of_sq_pos (by rw [h.dist_diag_zero_two_sq]; linarith [h.pos])
  have h13 : v 1 ≠ v 3 := hne_of_sq_pos (by rw [h.dist_diag_one_three_sq]; linarith [h.pos])
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (h01 hij)
    | exact False.elim (h01 hij.symm)
    | exact False.elim (h12 hij)
    | exact False.elim (h12 hij.symm)
    | exact False.elim (h23 hij)
    | exact False.elim (h23 hij.symm)
    | exact False.elim (h30 hij)
    | exact False.elim (h30 hij.symm)
    | exact False.elim (h02 hij)
    | exact False.elim (h02 hij.symm)
    | exact False.elim (h13 hij)
    | exact False.elim (h13 hij.symm)

/-- The vertex set `Set.range v` of a planar square has cardinality `4`. -/
theorem IsPlanarSquare.ncard_range_eq_four {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) : (Set.range v).ncard = 4 := by
  rw [Set.ncard_range_of_injective h.injective, Nat.card_fin]

/-- Any `IsSquareVertexSet S A` has cardinality `4`. -/
theorem IsSquareVertexSet.ncard_eq_four {S : Set (EuclideanSpace ℝ (Fin 2))} {A : ℝ}
    (h : IsSquareVertexSet S A) : S.ncard = 4 := by
  obtain ⟨v, hv, rfl⟩ := h
  exact hv.ncard_range_eq_four

/-- Orthogonal frame of a planar square: adjacent edge vectors `v 1 - v 0` and `v 3 - v 0` are
orthogonal, and the opposite vertex offset `v 2 - v 0` is their sum. -/
theorem IsPlanarSquare.orthogonal_rotation {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) :
    ⟪v 1 - v 0, v 3 - v 0⟫ = 0 ∧ v 2 - v 0 = (v 1 - v 0) + (v 3 - v 0) := by
  set u := v 1 - v 0
  set w := v 3 - v 0
  set d := v 2 - v 0
  have hu : ‖u‖ ^ 2 = A := by simpa [u, dist_eq_norm, norm_sub_rev] using h.dist_adj_sq 0
  have hw : ‖w‖ ^ 2 = A := by simpa [w, dist_eq_norm] using h.dist_adj_sq 3
  have hd : ‖d‖ ^ 2 = 2 * A := by
    simpa [d, dist_eq_norm, norm_sub_rev] using h.dist_diag_zero_two_sq
  have hdu : ‖d - u‖ ^ 2 = A := by
    have hsub : d - u = v 2 - v 1 := by simp [d, u]
    simpa [hsub, dist_eq_norm, norm_sub_rev] using h.dist_adj_sq 1
  have hdw : ‖d - w‖ ^ 2 = A := by
    have hsub : d - w = v 2 - v 3 := by simp [d, w]
    simpa [hsub, dist_eq_norm] using h.dist_adj_sq 2
  have huw_norm : ‖u - w‖ ^ 2 = 2 * A := by
    have hsub : u - w = v 1 - v 3 := by simp [u, w]
    simpa [hsub, dist_eq_norm] using h.dist_diag_one_three_sq
  have huw : ⟪u, w⟫ = 0 := by
    have h1 := norm_sub_sq_real u w
    linarith
  have hdu_inner : ⟪d, u⟫ = A := by
    have h1 := norm_sub_sq_real d u
    linarith
  have hdw_inner : ⟪d, w⟫ = A := by
    have h1 := norm_sub_sq_real d w
    linarith
  refine ⟨huw, ?_⟩
  have hzero : ‖d - (u + w)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_add_right, norm_add_sq_real]
    linarith
  have hdiff : d - (u + w) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  exact sub_eq_zero.mp hdiff

/-- The two diagonals of a planar square share the same midpoint. -/
theorem IsPlanarSquare.midpoint_diag_eq {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) : midpoint ℝ (v 0) (v 2) = midpoint ℝ (v 1) (v 3) := by
  have hsum : v 0 + v 2 = v 1 + v 3 := by
    have hrot := h.orthogonal_rotation.2
    have heq : v 2 - v 0 + v 0 + v 0 = (v 1 - v 0) + (v 3 - v 0) + v 0 + v 0 := by rw [hrot]
    abel_nf at heq ⊢
    exact heq
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add, hsum]

/-- Construct a planar square of area `A > 0` from an origin `o` and two orthogonal vectors `u, w`
of squared norm `A`. -/
theorem isPlanarSquare_of_orthogonal {A : ℝ} (hA : 0 < A)
    (o u w : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ ^ 2 = A) (hw : ‖w‖ ^ 2 = A)
    (huw : inner ℝ u w = 0) :
    IsPlanarSquare ![o, o + u, o + u + w, o + w] A := by
  refine ⟨hA, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> dsimp
    · simpa [dist_eq_norm, norm_sub_rev] using hu
    · have hsub : o + u - (o + u + w) = -w := by abel
      rw [dist_eq_norm, hsub, norm_neg, hw]
    · have hsub : o + u + w - (o + w) = u := by abel
      rw [dist_eq_norm, hsub, hu]
    · simpa [dist_eq_norm] using hw
  · have hsub : ![o, o + u, o + u + w, o + w] 0 - ![o, o + u, o + u + w, o + w] 2 = -(u + w) := by
      simp; abel
    rw [dist_eq_norm, hsub, norm_neg, norm_add_sq_real, hu, hw, huw]
    ring
  · have hsub : ![o, o + u, o + u + w, o + w] 1 - ![o, o + u, o + u + w, o + w] 3 = u - w := by
      simp
    rw [dist_eq_norm, hsub, norm_sub_sq_real, hu, hw, huw]
    ring

/-- The axis-rotated diamond `(c, 0), (0, c), (-c, 0), (0, -c)` with `c ^ 2 = A / 2` is a
planar square of area `A > 0`. -/
theorem isPlanarSquare_diamond {c A : ℝ} (hA : 0 < A) (hc : c ^ 2 = A / 2) :
    IsPlanarSquare
      ![planarPoint c 0, planarPoint 0 c, planarPoint (-c) 0, planarPoint 0 (-c)] A := by
  refine ⟨hA, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> simp [dist_sq_eq] <;> linarith
  · simp [dist_sq_eq]; linarith
  · simp [dist_sq_eq]; linarith

/-- The four corners `EuclideanGeometry.squareCorner L` (`L > 0`) form a planar square of area
`L ^ 2`. -/
theorem isPlanarSquare_squareCorner {L : ℝ} (hL : 0 < L) :
    IsPlanarSquare (squareCorner L) (L ^ 2) := by
  refine ⟨sq_pos_of_pos hL, fun i ↦ ?_, ?_, ?_⟩
  · rw [dist_squareCorner_adjacent hL.le i]
  · have hd := congrArg (· ^ 2) (dist_squareCorner_opposite hL.le 0)
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hd
    simpa using hd
  · have hd := congrArg (· ^ 2) (dist_squareCorner_opposite hL.le 1)
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hd
    simpa using hd

end PlanarSquares

/-! ### Circumcircles and collinearity bounds -/

section CircumcircleAndCollinearity

private lemma dist_vertex_midpoint_sq {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) (i : Fin 4) :
    dist (v i) (midpoint ℝ (v 0) (v 2)) ^ 2 = A / 2 := by
  have hm := h.midpoint_diag_eq
  have h2 : (‖(2 : ℝ)‖⁻¹) ^ 2 = 1 / 4 := by norm_num
  fin_cases i <;> dsimp
  · rw [dist_left_midpoint, mul_pow, h2, h.dist_diag_zero_two_sq]; ring
  · rw [hm, dist_left_midpoint, mul_pow, h2, h.dist_diag_one_three_sq]; ring
  · rw [dist_right_midpoint, mul_pow, h2, h.dist_diag_zero_two_sq]; ring
  · rw [hm, dist_right_midpoint, mul_pow, h2, h.dist_diag_one_three_sq]; ring

/-- Every vertex of a planar square lies on the compass circle centered at the diagonal midpoint
`midpoint ℝ (v 0) (v 2)` passing through `v 0`. -/
theorem IsPlanarSquare.mem_circumcircle {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) (i : Fin 4) :
    v i ∈ compassCircle (midpoint ℝ (v 0) (v 2)) (v 0) := by
  rw [mem_compassCircle_iff_dist_sq, dist_comm (midpoint ℝ (v 0) (v 2)) (v 0),
    dist_vertex_midpoint_sq h i, dist_vertex_midpoint_sq h 0]

/-- The four vertices of a planar square are cospherical. -/
theorem IsPlanarSquare.cospherical {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) : Cospherical (Set.range v) := by
  refine ⟨midpoint ℝ (v 0) (v 2), dist (midpoint ℝ (v 0) (v 2)) (v 0), ?_⟩
  rintro _ ⟨i, rfl⟩
  exact mem_compassCircle_iff.mp (h.mem_circumcircle i)

/-- The circumcircle of a planar square is unique: any compass circle containing all four
vertices equals `compassCircle (midpoint ℝ (v 0) (v 2)) (v 0)`. -/
theorem IsPlanarSquare.circumcircle_unique {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) {c p : EuclideanSpace ℝ (Fin 2)}
    (hsub : Set.range v ⊆ compassCircle c p) :
    compassCircle c p = compassCircle (midpoint ℝ (v 0) (v 2)) (v 0) := by
  by_contra hne
  have hm0 : midpoint ℝ (v 0) (v 2) ≠ v 0 := by
    intro heq
    have hsq := dist_vertex_midpoint_sq h 0
    rw [heq, dist_self] at hsq
    linarith [h.pos]
  have hcp : c ≠ p := by
    intro heq
    have hv0 : v 0 ∈ compassCircle c p := hsub ⟨0, rfl⟩
    have hv1 : v 1 ∈ compassCircle c p := hsub ⟨1, rfl⟩
    rw [heq, mem_compassCircle_iff, dist_self, dist_eq_zero] at hv0 hv1
    exact h.injective.ne (by decide : (0 : Fin 4) ≠ 1) (hv0.trans hv1.symm)
  have hinter : Set.range v ⊆ compassCircle c p ∩ compassCircle (midpoint ℝ (v 0) (v 2)) (v 0) :=
    Set.subset_inter hsub fun _ ⟨i, hi⟩ ↦ hi ▸ h.mem_circumcircle i
  have hfin := finite_compassCircle_inter_compassCircle hcp hm0 hne
  have hle : (Set.range v).ncard ≤ 2 :=
    (Set.ncard_le_ncard hinter hfin).trans
      (ncard_compassCircle_inter_compassCircle_le_two hcp hm0 hne)
  have h4 : (Set.range v).ncard = 4 := h.ncard_range_eq_four
  omega

/-- No three distinct vertices of a planar square are collinear. -/
theorem IsPlanarSquare.not_three_collinear {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({v i, v j, v k} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hsub : ({v i, v j, v k} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Set.range v := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hind : AffineIndependent ℝ ![v i, v j, v k] :=
    (h.cospherical.subset hsub).affineIndependent_of_ne
      (h.injective.ne hij) (h.injective.ne hik) (h.injective.ne hjk)
  rw [collinear_iff_not_affineIndependent_set, not_not]
  exact hind

/-- Any non-degenerate ruler line intersects the vertex set of a planar square in at most `2`
points. -/
theorem IsPlanarSquare.ncard_inter_rulerLine_le_two {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    (Set.range v ∩ rulerLine p q).ncard ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hfin : (Set.range v ∩ rulerLine p q).Finite :=
    (Set.finite_range v).inter_of_left (rulerLine p q)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard hfin).mp hgt
  obtain ⟨i, rfl⟩ := ha.1
  obtain ⟨j, rfl⟩ := hb.1
  obtain ⟨k, rfl⟩ := hc.1
  have hij : i ≠ j := fun heq ↦ hab (congrArg v heq)
  have hik : i ≠ k := fun heq ↦ hac (congrArg v heq)
  have hjk : j ≠ k := fun heq ↦ hbc (congrArg v heq)
  obtain ⟨t₁, ht₁⟩ := (mem_rulerLine_iff hpq).mp ha.2
  obtain ⟨t₂, ht₂⟩ := (mem_rulerLine_iff hpq).mp hb.2
  obtain ⟨t₃, ht₃⟩ := (mem_rulerLine_iff hpq).mp hc.2
  have hcol : Collinear ℝ ({v i, v j, v k} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p, q -ᵥ p, fun x hx ↦ ?_⟩
    rcases hx with rfl | rfl | rfl
    · exact ⟨t₁, by simpa [AffineMap.lineMap_apply] using ht₁⟩
    · exact ⟨t₂, by simpa [AffineMap.lineMap_apply] using ht₂⟩
    · exact ⟨t₃, by simpa [AffineMap.lineMap_apply] using ht₃⟩
  exact h.not_three_collinear hij hik hjk hcol

/-- Any non-degenerate ruler line intersects an `IsSquareVertexSet` in at most `2` points. -/
theorem IsSquareVertexSet.ncard_inter_rulerLine_le_two {S : Set (EuclideanSpace ℝ (Fin 2))}
    {A : ℝ} (h : IsSquareVertexSet S A) {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    (S ∩ rulerLine p q).ncard ≤ 2 := by
  obtain ⟨v, hv, rfl⟩ := h
  exact hv.ncard_inter_rulerLine_le_two hpq

end CircumcircleAndCollinearity

/-! ### Planar Lebesgue area of the convex hull -/

section ConvexHullArea

/-- For `L ≥ 0`, the convex hull of the four corners `EuclideanGeometry.squareCorner L` is
`EuclideanGeometry.centeredSquare L`. -/
theorem convexHull_squareCorner_eq_centeredSquare {L : ℝ} (hL : 0 ≤ L) :
    convexHull ℝ (Set.range (squareCorner L)) = centeredSquare L := by
  have hconv : Convex ℝ (centeredSquare L) := by
    intro x hx y hy a b ha hb hab
    rw [mem_centeredSquare_iff] at hx hy ⊢
    exact ⟨convex_Icc (-L / 2) (L / 2) hx.1 hy.1 ha hb hab,
      convex_Icc (-L / 2) (L / 2) hx.2 hy.2 ha hb hab⟩
  refine Subset.antisymm (convexHull_min (fun _ ⟨i, hi⟩ ↦ hi ▸ squareCorner_mem_centeredSquare hL i)
    hconv) fun p hp ↦ ?_
  rw [mem_centeredSquare_iff, mem_Icc, mem_Icc] at hp
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hp0 : p = squareCorner 0 0 := by
      ext i
      fin_cases i <;> dsimp <;>
        simp only [squareCorner_zero, planarPoint_apply_zero, planarPoint_apply_one]
      · linarith [hp.1.1, hp.1.2]
      · linarith [hp.2.1, hp.2.2]
    exact hp0 ▸ subset_convexHull ℝ _ ⟨0, rfl⟩
  · set s : ℝ := (p 0 + L / 2) / L
    set t : ℝ := (p 1 + L / 2) / L
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hp.1.1]) hL_pos.le
    have hs1 : s ≤ 1 := (div_le_one hL_pos).mpr (by linarith [hp.1.2])
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hp.2.1]) hL_pos.le
    have ht1 : t ≤ 1 := (div_le_one hL_pos).mpr (by linarith [hp.2.2])
    set m₀ : EuclideanSpace ℝ (Fin 2) := (1 - s) • squareCorner L 0 + s • squareCorner L 3
    set m₁ : EuclideanSpace ℝ (Fin 2) := (1 - s) • squareCorner L 1 + s • squareCorner L 2
    have h0 : squareCorner L 0 ∈ Set.range (squareCorner L) := ⟨0, rfl⟩
    have h1 : squareCorner L 1 ∈ Set.range (squareCorner L) := ⟨1, rfl⟩
    have h2 : squareCorner L 2 ∈ Set.range (squareCorner L) := ⟨2, rfl⟩
    have h3 : squareCorner L 3 ∈ Set.range (squareCorner L) := ⟨3, rfl⟩
    have hm₀_seg : m₀ ∈ segment ℝ (squareCorner L 0) (squareCorner L 3) :=
      ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, by ring, rfl⟩
    have hm₀ : m₀ ∈ convexHull ℝ (Set.range (squareCorner L)) :=
      segment_subset_convexHull h0 h3 hm₀_seg
    have hm₁_seg : m₁ ∈ segment ℝ (squareCorner L 1) (squareCorner L 2) :=
      ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, by ring, rfl⟩
    have hm₁ : m₁ ∈ convexHull ℝ (Set.range (squareCorner L)) :=
      segment_subset_convexHull h1 h2 hm₁_seg
    have hp_eq : (1 - t) • m₀ + t • m₁ = p := by
      ext i
      fin_cases i <;> dsimp <;>
        simp only [m₀, m₁, s, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          squareCorner_zero, squareCorner_one, squareCorner_two, squareCorner_three,
          planarPoint_apply_zero, planarPoint_apply_one] <;>
        field_simp [hL_pos.ne'] <;> ring
    exact (convex_convexHull ℝ (Set.range (squareCorner L))).segment_subset hm₀ hm₁
      ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, hp_eq⟩

private noncomputable def orthoLinearIsometry (u w : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ ^ 2 = 1) (hw : ‖w‖ ^ 2 = 1) (huw : ⟪u, w⟫ = 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := by
  have hu_coord : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [← hu, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hw_coord : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    rw [← hw, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have huw_coord : u 0 * w 0 + u 1 * w 1 = 0 := by
    rw [← huw, PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hw0_sq : w 0 ^ 2 = u 1 ^ 2 := by
    have hmul : (w 0 ^ 2 - u 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) =
        (u 0 * w 0 + u 1 * w 1) * (u 0 * w 0 - u 1 * w 1) +
          u 1 ^ 2 * ((w 0 ^ 2 + w 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2)) := by ring
    rw [hu_coord, hw_coord, huw_coord] at hmul
    linarith
  have hw1_sq : w 1 ^ 2 = u 0 ^ 2 := by linarith
  have hrow0 : u 0 ^ 2 + w 0 ^ 2 = 1 := by linarith
  have hrow1 : u 1 ^ 2 + w 1 ^ 2 = 1 := by linarith
  have hrow_cross : u 0 * u 1 + w 0 * w 1 = 0 := by
    have hsq : (u 0 * u 1 + w 0 * w 1) ^ 2 = 0 := by
      have hid : (u 0 * u 1 + w 0 * w 1) ^ 2 =
          u 0 ^ 2 * (u 1 ^ 2 - w 0 ^ 2) + w 1 ^ 2 * (w 0 ^ 2 - u 1 ^ 2) +
            (u 0 * w 0 + u 1 * w 1) ^ 2 := by ring
      rw [hw0_sq, huw_coord] at hid
      linarith
    exact sq_eq_zero_iff.mp hsq
  have hwu : ⟪w, u⟫ = 0 := (real_inner_comm u w).trans huw
  refine
    { toFun := fun p ↦ p 0 • u + p 1 • w
      invFun := fun q ↦ planarPoint ⟪q, u⟫ ⟪q, w⟫
      left_inv := fun p ↦ by
        ext i
        fin_cases i <;> dsimp
        · simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            hwu, hu, mul_one, mul_zero, add_zero, planarPoint_apply_zero]
        · simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            huw, hw, mul_one, mul_zero, zero_add, planarPoint_apply_one]
      right_inv := fun q ↦ by
        ext i
        fin_cases i <;> dsimp <;>
          simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
            planarPoint_apply_zero, planarPoint_apply_one]
        · linear_combination q 0 * hrow0 + q 1 * hrow_cross
        · linear_combination q 0 * hrow_cross + q 1 * hrow1
      map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun c p ↦ by simp [smul_smul, smul_add]
      norm_map' := fun p ↦ by
        change ‖p 0 • u + p 1 • w‖ = ‖p‖
        have hsq : ‖p 0 • u + p 1 • w‖ ^ 2 = ‖p‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs, hu, hw, real_inner_smul_left,
            real_inner_smul_right, huw, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs]
        nlinarith [norm_nonneg (p 0 • u + p 1 • w), norm_nonneg p] }

/-- The planar Lebesgue area of the convex hull of a planar square's vertices equals `A`. -/
theorem IsPlanarSquare.volume_real_convexHull {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {A : ℝ}
    (h : IsPlanarSquare v A) :
    volume.real (convexHull ℝ (Set.range v)) = A := by
  set L : ℝ := Real.sqrt A
  have hL : 0 < L := Real.sqrt_pos.mpr h.pos
  have hL_sq : L ^ 2 = A := Real.sq_sqrt h.pos.le
  set u := v 1 - v 0
  set w := v 3 - v 0
  obtain ⟨huw, hv2⟩ := h.orthogonal_rotation
  have hu : ‖u‖ ^ 2 = A := by simpa [u, dist_eq_norm, norm_sub_rev] using h.dist_adj_sq 0
  have hw : ‖w‖ ^ 2 = A := by simpa [w, dist_eq_norm] using h.dist_adj_sq 3
  set u' := L⁻¹ • u
  set w' := L⁻¹ • w
  have hu' : ‖u'‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow, hu, inv_pow, hL_sq,
      inv_mul_cancel₀ h.pos.ne']
  have hw' : ‖w'‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow, hw, inv_pow, hL_sq,
      inv_mul_cancel₀ h.pos.ne']
  have huw' : ⟪u', w'⟫ = 0 := by
    dsimp [u', w']
    rw [real_inner_smul_left, real_inner_smul_right, huw]
    ring
  let Φ := orthoLinearIsometry u' w' hu' hw' huw'
  have hΦ_apply : ∀ p : EuclideanSpace ℝ (Fin 2), Φ p = p 0 • u' + p 1 • w' := fun _ ↦ rfl
  set m : EuclideanSpace ℝ (Fin 2) := v 0 + (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w
  let T : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ Φ p + m
      linear := Φ.toLinearMap
      map_vadd' := fun p v' ↦ by simp [vadd_eq_add, map_add]; abel }
  have hL_u : L • u' = u := by
    simp [u', smul_smul, mul_inv_cancel₀ hL.ne']
  have hL_w : L • w' = w := by
    simp [w', smul_smul, mul_inv_cancel₀ hL.ne']
  have hT0 : T (squareCorner L 0) = v 0 := by
    simp only [T, AffineMap.coe_mk, hΦ_apply, squareCorner_zero, planarPoint_apply_zero,
      planarPoint_apply_one, m]
    have hs1 : (-L / 2) • u' = -(1 / 2 : ℝ) • u := by
      have : -L / 2 = -(1 / 2 : ℝ) * L := by ring
      rw [this, mul_smul, hL_u]
    have hs2 : (-L / 2) • w' = -(1 / 2 : ℝ) • w := by
      have : -L / 2 = -(1 / 2 : ℝ) * L := by ring
      rw [this, mul_smul, hL_w]
    rw [hs1, hs2]
    module
  have hT1 : T (squareCorner L 1) = v 3 := by
    simp only [T, AffineMap.coe_mk, hΦ_apply, squareCorner_one, planarPoint_apply_zero,
      planarPoint_apply_one, m]
    have hs1 : (-L / 2) • u' = -(1 / 2 : ℝ) • u := by
      have : -L / 2 = -(1 / 2 : ℝ) * L := by ring
      rw [this, mul_smul, hL_u]
    have hs2 : (L / 2) • w' = (1 / 2 : ℝ) • w := by
      have : L / 2 = (1 / 2 : ℝ) * L := by ring
      rw [this, mul_smul, hL_w]
    rw [hs1, hs2]
    dsimp [w]
    module
  have hT2 : T (squareCorner L 2) = v 2 := by
    simp only [T, AffineMap.coe_mk, hΦ_apply, squareCorner_two, planarPoint_apply_zero,
      planarPoint_apply_one, m]
    have hs1 : (L / 2) • u' = (1 / 2 : ℝ) • u := by
      have : L / 2 = (1 / 2 : ℝ) * L := by ring
      rw [this, mul_smul, hL_u]
    have hs2 : (L / 2) • w' = (1 / 2 : ℝ) • w := by
      have : L / 2 = (1 / 2 : ℝ) * L := by ring
      rw [this, mul_smul, hL_w]
    rw [hs1, hs2]
    have hv2' : v 2 = v 0 + u + w := by
      have hsub := eq_add_of_sub_eq hv2
      rw [hsub]
      dsimp [u, w]
      module
    rw [hv2']
    module
  have hT3 : T (squareCorner L 3) = v 1 := by
    simp only [T, AffineMap.coe_mk, hΦ_apply, squareCorner_three, planarPoint_apply_zero,
      planarPoint_apply_one, m]
    have hs1 : (L / 2) • u' = (1 / 2 : ℝ) • u := by
      have : L / 2 = (1 / 2 : ℝ) * L := by ring
      rw [this, mul_smul, hL_u]
    have hs2 : (-L / 2) • w' = -(1 / 2 : ℝ) • w := by
      have : -L / 2 = -(1 / 2 : ℝ) * L := by ring
      rw [this, mul_smul, hL_w]
    rw [hs1, hs2]
    dsimp [u]
    module
  have himg : T '' Set.range (squareCorner L) = Set.range v := by
    ext x
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      fin_cases i <;> dsimp
      · exact ⟨0, hT0.symm⟩
      · exact ⟨3, hT1.symm⟩
      · exact ⟨2, hT2.symm⟩
      · exact ⟨1, hT3.symm⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> dsimp
      · exact ⟨squareCorner L 0, ⟨0, rfl⟩, hT0⟩
      · exact ⟨squareCorner L 3, ⟨3, rfl⟩, hT3⟩
      · exact ⟨squareCorner L 2, ⟨2, rfl⟩, hT2⟩
      · exact ⟨squareCorner L 1, ⟨1, rfl⟩, hT1⟩
  have hconv_eq : convexHull ℝ (Set.range v) = T '' centeredSquare L := by
    rw [← himg, ← T.image_convexHull, convexHull_squareCorner_eq_centeredSquare hL.le]
  have hpre : T '' centeredSquare L = (fun q ↦ q - m) ⁻¹' (Φ.symm ⁻¹' centeredSquare L) := by
    ext q
    simp only [mem_image, T, AffineMap.coe_mk, mem_preimage]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
    · intro hq
      refine ⟨Φ.symm (q - m), hq, ?_⟩
      simp
  have hmeas : MeasurableSet (Φ.symm ⁻¹' centeredSquare L) :=
    (measurableSet_centeredSquare L).preimage Φ.symm.continuous.measurable
  rw [hconv_eq, hpre, measureReal_def,
    (measurePreserving_sub_right volume m).measure_preimage hmeas.nullMeasurableSet,
    Φ.symm.measurePreserving.measure_preimage (measurableSet_centeredSquare L).nullMeasurableSet,
    volume_centeredSquare hL.le, ENNReal.toReal_ofReal (sq_nonneg L), hL_sq]

/-- The planar Lebesgue area of the convex hull of an `IsSquareVertexSet S A` equals `A`. -/
theorem IsSquareVertexSet.volume_real_convexHull {S : Set (EuclideanSpace ℝ (Fin 2))} {A : ℝ}
    (h : IsSquareVertexSet S A) : volume.real (convexHull ℝ S) = A := by
  obtain ⟨v, hv, rfl⟩ := h
  exact hv.volume_real_convexHull

end ConvexHullArea

end EuclideanGeometry
