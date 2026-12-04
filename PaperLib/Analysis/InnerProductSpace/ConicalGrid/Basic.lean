/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane

/-!
# Conical Grids, Half-Grids, and Multiplicity Line and Hyperplane Coverings

This module develops geometric point-set carriers, planar affine line constructors, multiplicity
line and hyperplane covering predicates and covering numbers, and genericity predicates for
conical grids and finite-dimensional half-grids in Euclidean space, proved unconditionally under
standard Lean axioms:

1. **Planar and $3\mathrm{D}$ Euclidean point constructors and affine lines in $\mathbb{R}^2$**:
   coordinate constructors `PaperLib.InnerProductSpace.pt2` and `PaperLib.InnerProductSpace.pt3`,
   the affine line predicate `PaperLib.InnerProductSpace.IsAffineLine` and its hyperplane
   equivalence `PaperLib.InnerProductSpace.isAffineLine_iff_isHyperplane`, vertical, horizontal,
   and diagonal lines (`PaperLib.InnerProductSpace.vertLine`,
   `PaperLib.InnerProductSpace.horizLine`, `PaperLib.InnerProductSpace.diagLine`), two-point lines
   `PaperLib.InnerProductSpace.lineThrough`, and axis-parallel lines
   `PaperLib.InnerProductSpace.IsAxisParallelLine`.
2. **Multiplicity line and hyperplane coverings in $\mathbb{R}^d$**:
   incidence multiplicity `PaperLib.InnerProductSpace.coverMult` of a point in a multiset of affine
   subspaces, $k$-fold affine line coverings (`PaperLib.InnerProductSpace.IsLineCover`,
   `PaperLib.InnerProductSpace.lineCoverNum`), and punctured $k$-fold affine hyperplane and line
   coverings missing a point (`PaperLib.InnerProductSpace.IsPuncturedHyperplaneCover`,
   `PaperLib.InnerProductSpace.puncturedHyperplaneCoverNum`,
   `PaperLib.InnerProductSpace.IsPuncturedLineCover`,
   `PaperLib.InnerProductSpace.puncturedLineCoverNum`).
3. **Conical grids and half-grids in dimension $2$**:
   `PaperLib.InnerProductSpace.ConicalGrid`, `PaperLib.InnerProductSpace.HalfGrid`, its point set
   `PaperLib.InnerProductSpace.HalfGrid.points`, vertex
   `PaperLib.InnerProductSpace.HalfGrid.vertex`, genericity predicate
   `PaperLib.InnerProductSpace.HalfGrid.IsGeneric`, conversion
   `PaperLib.InnerProductSpace.HalfGrid.toConicalGrid` from $n \times n$ half-grids to conical
   grids, and the standard integer half-rectangular grid
   `PaperLib.InnerProductSpace.halfRectangularGrid`.
4. **Half-grids in dimension $3$ and dimension $d$**:
   `PaperLib.InnerProductSpace.HalfGrid3D` and `PaperLib.InnerProductSpace.HalfGridND` with their
   point sets, coordinate positivity lemmas, and genericity predicates.

## Main definitions

* `PaperLib.InnerProductSpace.pt2`, `PaperLib.InnerProductSpace.pt3`: coordinate point
  constructors in $\mathbb{R}^2$ and $\mathbb{R}^3$.
* `PaperLib.InnerProductSpace.IsAffineLine`, `PaperLib.InnerProductSpace.vertLine`,
  `PaperLib.InnerProductSpace.horizLine`, `PaperLib.InnerProductSpace.diagLine`,
  `PaperLib.InnerProductSpace.lineThrough`, `PaperLib.InnerProductSpace.IsAxisParallelLine`:
  planar affine lines, explicit line families, and axis-parallelism.
* `PaperLib.InnerProductSpace.coverMult`, `PaperLib.InnerProductSpace.IsLineCover`,
  `PaperLib.InnerProductSpace.lineCoverNum`,
  `PaperLib.InnerProductSpace.IsPuncturedHyperplaneCover`,
  `PaperLib.InnerProductSpace.puncturedHyperplaneCoverNum`,
  `PaperLib.InnerProductSpace.IsPuncturedLineCover`,
  `PaperLib.InnerProductSpace.puncturedLineCoverNum`: multiplicity covering predicates and minimal
  covering numbers.
* `PaperLib.InnerProductSpace.ConicalGrid`, `PaperLib.InnerProductSpace.HalfGrid`,
  `PaperLib.InnerProductSpace.HalfGrid.points`, `PaperLib.InnerProductSpace.HalfGrid.vertex`,
  `PaperLib.InnerProductSpace.HalfGrid.IsGeneric`,
  `PaperLib.InnerProductSpace.HalfGrid.toConicalGrid`,
  `PaperLib.InnerProductSpace.halfRectangularGrid`: $2\mathrm{D}$ conical grids and half-grids.
* `PaperLib.InnerProductSpace.HalfGrid3D`, `PaperLib.InnerProductSpace.HalfGrid3D.points`,
  `PaperLib.InnerProductSpace.HalfGrid3D.IsGeneric`, `PaperLib.InnerProductSpace.HalfGridND`,
  `PaperLib.InnerProductSpace.HalfGridND.points`,
  `PaperLib.InnerProductSpace.HalfGridND.IsGeneric`: $3$- and $d$-dimensional half-grids.

## Main results

* `PaperLib.InnerProductSpace.isAffineLine_iff_isHyperplane`: in $\mathbb{R}^2$, affine lines
  coincide with affine hyperplanes.
* `PaperLib.InnerProductSpace.exists_isLineCover`,
  `PaperLib.InnerProductSpace.exists_isLineCover_card_eq_lineCoverNum`: every finite subset of
  $\mathbb{R}^2$ admits a $k$-fold line cover and attains `lineCoverNum`.
* `PaperLib.InnerProductSpace.exists_isPuncturedHyperplaneCover`,
  `PaperLib.InnerProductSpace.exists_isPuncturedHyperplaneCover_card_eq`: every finite subset of
  $\mathbb{R}^d$ admits a punctured $k$-fold hyperplane cover missing $P$ and attains
  `puncturedHyperplaneCoverNum`.
* `PaperLib.InnerProductSpace.HalfGrid.card_points_of_m_eq_n`,
  `PaperLib.InnerProductSpace.HalfGrid.row_card_of_m_eq_n`,
  `PaperLib.InnerProductSpace.HalfGrid.toConicalGrid`,
  `PaperLib.InnerProductSpace.exists_conicalGrid`,
  `PaperLib.InnerProductSpace.exists_halfGrid3D`,
  `PaperLib.InnerProductSpace.exists_halfGridND`: embedding of square half-grids into conical grids
  and non-vacuity existence across dimensions $2$, $3$, and $d$.

## References

* [M. Berger, *Geometry I*][berger1987] (1987), Universitext, Springer, Berlin, Ch. 2,
  ISSN 0172-5939, ISBN 978-3-540-11658-5.
* [J. Matoušek, *Lectures on Discrete Geometry*][matousek2002] (2002), Graduate Texts in
  Mathematics 212, Springer, New York, Ch. 1 & Ch. 4, doi:10.1007/978-1-4613-0039-7,
  ISBN 978-0-387-95373-1.

## Tags

conical grid, half-grid, Euclidean space, affine line, hyperplane cover, line cover,
covering multiplicity
-/

public section

namespace PaperLib.InnerProductSpace

open scoped BigOperators RealInnerProductSpace
open PaperLib.AffineSubspace (innerEqHyperplane isHyperplane_innerEqHyperplane
  isHyperplane_iff_finrank_direction_add_one_eq isHyperplane_iff_exists_innerEqHyperplane
  mem_innerEqHyperplane_iff)

/-! ### 1. Points and Affine Lines in $\mathbb{R}^2$ and Hyperplanes in $\mathbb{R}^d$ -/

/-- Construct a point $(x, y)$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `PaperLib.InnerProductSpace.pt2`. -/
lemma pt2_def (x y : ℝ) : pt2 x y = WithLp.toLp 2 ![x, y] := rfl

/-- First coordinate of `PaperLib.InnerProductSpace.pt2 x y`. -/
@[simp] lemma pt2_apply_zero (x y : ℝ) : pt2 x y 0 = x := rfl

/-- Second coordinate of `PaperLib.InnerProductSpace.pt2 x y`. -/
@[simp] lemma pt2_apply_one (x y : ℝ) : pt2 x y 1 = y := rfl

/-- Coordinatewise extensionality for points in `EuclideanSpace ℝ (Fin 2)`. -/
lemma pt2_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  apply PiLp.ext
  intro i
  fin_cases i <;> assumption

/-- Every point `p` in `EuclideanSpace ℝ (Fin 2)` equals `pt2 (p 0) (p 1)`. -/
lemma eq_pt2 (p : EuclideanSpace ℝ (Fin 2)) : p = pt2 (p 0) (p 1) := by
  apply pt2_ext <;> simp

/-- Injectivity characterization for `PaperLib.InnerProductSpace.pt2`. -/
lemma pt2_inj {x₁ y₁ x₂ y₂ : ℝ} : pt2 x₁ y₁ = pt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun v ↦ v 0) h, by simpa using congrArg (fun v ↦ v 1) h⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

/-- Construct a point $(x, y, z)$ in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def pt3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Definitional unfolding of `PaperLib.InnerProductSpace.pt3`. -/
lemma pt3_def (x y z : ℝ) : pt3 x y z = WithLp.toLp 2 ![x, y, z] := rfl

/-- First coordinate of `PaperLib.InnerProductSpace.pt3 x y z`. -/
@[simp] lemma pt3_apply_zero (x y z : ℝ) : pt3 x y z 0 = x := rfl

/-- Second coordinate of `PaperLib.InnerProductSpace.pt3 x y z`. -/
@[simp] lemma pt3_apply_one (x y z : ℝ) : pt3 x y z 1 = y := rfl

/-- Third coordinate of `PaperLib.InnerProductSpace.pt3 x y z`. -/
@[simp] lemma pt3_apply_two (x y z : ℝ) : pt3 x y z 2 = z := rfl

/-- Coordinatewise extensionality for points in `EuclideanSpace ℝ (Fin 3)`. -/
lemma pt3_ext {p q : EuclideanSpace ℝ (Fin 3)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i <;> assumption

/-- Every point `p` in `EuclideanSpace ℝ (Fin 3)` equals `pt3 (p 0) (p 1) (p 2)`. -/
lemma eq_pt3 (p : EuclideanSpace ℝ (Fin 3)) : p = pt3 (p 0) (p 1) (p 2) := by
  apply pt3_ext <;> simp

/-- Injectivity characterization for `PaperLib.InnerProductSpace.pt3`. -/
lemma pt3_inj {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    pt3 x₁ y₁ z₁ = pt3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun v ↦ v 0) h, by simpa using congrArg (fun v ↦ v 1) h,
      by simpa using congrArg (fun v ↦ v 2) h⟩,
    fun ⟨hx, hy, hz⟩ ↦ by rw [hx, hy, hz]⟩

/-- An affine subspace $L$ of $\mathbb{R}^2$ is an **affine line** if it is nonempty and its
direction submodule has dimension $1$. In $\mathbb{R}^2$ this coincides with
`PaperLib.AffineSubspace.IsHyperplane L`. -/
def IsAffineLine (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧ Module.finrank ℝ L.direction = 1

/-- Definitional unfolding of `PaperLib.InnerProductSpace.IsAffineLine`. -/
lemma isAffineLine_def (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsAffineLine L =
      ((L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧ Module.finrank ℝ L.direction = 1) := by
  rfl

/-- Logical characterization of `PaperLib.InnerProductSpace.IsAffineLine`. -/
lemma isAffineLine_iff (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsAffineLine L ↔
      (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧ Module.finrank ℝ L.direction = 1 := by
  rfl

/-- Every affine line in $\mathbb{R}^2$ is nonempty. -/
lemma IsAffineLine.nonempty {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : IsAffineLine L) : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  hL.1

/-- The direction submodule of an affine line in $\mathbb{R}^2$ has dimension $1$. -/
lemma IsAffineLine.finrank_direction_eq_one {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : IsAffineLine L) : Module.finrank ℝ L.direction = 1 :=
  hL.2

/-- In `EuclideanSpace ℝ (Fin 2)`, an affine subspace is an affine line iff it is an affine
hyperplane. -/
theorem isAffineLine_iff_isHyperplane (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsAffineLine L ↔ PaperLib.AffineSubspace.IsHyperplane L := by
  rw [isAffineLine_iff, AffineSubspace.isHyperplane_iff_finrank_direction_add_one_eq,
    finrank_euclideanSpace_fin]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- Every nonzero normal vector `a : EuclideanSpace ℝ (Fin 2)` defines an affine line
`AffineSubspace.innerEqHyperplane a c`. -/
lemma isAffineLine_innerEqHyperplane {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) (c : ℝ) :
    IsAffineLine (AffineSubspace.innerEqHyperplane a c) :=
  (isAffineLine_iff_isHyperplane _).mpr (AffineSubspace.isHyperplane_innerEqHyperplane ha c)

/-- The vertical line $x = x_0$ in $\mathbb{R}^2$. -/
noncomputable def vertLine (x₀ : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.innerEqHyperplane (pt2 1 0) x₀

/-- Definitional unfolding of `PaperLib.InnerProductSpace.vertLine`. -/
lemma vertLine_def (x₀ : ℝ) :
    vertLine x₀ = AffineSubspace.innerEqHyperplane (pt2 1 0) x₀ := by rfl

/-- Point membership characterization for `PaperLib.InnerProductSpace.vertLine`. -/
@[simp] lemma mem_vertLine_iff {x₀ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ vertLine x₀ ↔ p 0 = x₀ := by
  rw [vertLine_def, AffineSubspace.mem_innerEqHyperplane_iff, PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- Every vertical line `PaperLib.InnerProductSpace.vertLine x₀` is an affine line. -/
lemma isAffineLine_vertLine (x₀ : ℝ) : IsAffineLine (vertLine x₀) := by
  rw [vertLine_def]
  refine isAffineLine_innerEqHyperplane (fun h ↦ ?_) x₀
  have h0 : pt2 1 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h
  simp at h0

/-- The horizontal line $y = y_0$ in $\mathbb{R}^2$. -/
noncomputable def horizLine (y₀ : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.innerEqHyperplane (pt2 0 1) y₀

/-- Definitional unfolding of `PaperLib.InnerProductSpace.horizLine`. -/
lemma horizLine_def (y₀ : ℝ) :
    horizLine y₀ = AffineSubspace.innerEqHyperplane (pt2 0 1) y₀ := by rfl

/-- Point membership characterization for `PaperLib.InnerProductSpace.horizLine`. -/
@[simp] lemma mem_horizLine_iff {y₀ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ horizLine y₀ ↔ p 1 = y₀ := by
  rw [horizLine_def, AffineSubspace.mem_innerEqHyperplane_iff, PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- Every horizontal line `PaperLib.InnerProductSpace.horizLine y₀` is an affine line. -/
lemma isAffineLine_horizLine (y₀ : ℝ) : IsAffineLine (horizLine y₀) := by
  rw [horizLine_def]
  refine isAffineLine_innerEqHyperplane (fun h ↦ ?_) y₀
  have h1 : pt2 0 1 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun v ↦ v 1) h
  simp at h1

/-- The diagonal line $x + y = c$ in $\mathbb{R}^2$. -/
noncomputable def diagLine (c : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.innerEqHyperplane (pt2 1 1) c

/-- Definitional unfolding of `PaperLib.InnerProductSpace.diagLine`. -/
lemma diagLine_def (c : ℝ) :
    diagLine c = AffineSubspace.innerEqHyperplane (pt2 1 1) c := by rfl

/-- Point membership characterization for `PaperLib.InnerProductSpace.diagLine`. -/
@[simp] lemma mem_diagLine_iff {c : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ diagLine c ↔ p 0 + p 1 = c := by
  rw [diagLine_def, AffineSubspace.mem_innerEqHyperplane_iff, PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- Every diagonal line `PaperLib.InnerProductSpace.diagLine c` is an affine line. -/
lemma isAffineLine_diagLine (c : ℝ) : IsAffineLine (diagLine c) := by
  rw [diagLine_def]
  refine isAffineLine_innerEqHyperplane (fun h ↦ ?_) c
  have h0 : pt2 1 1 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h
  simp at h0

/-- The affine line passing through two points $p, q \in \mathbb{R}^2$, defined via normal vector
$(-(q_1 - p_1), q_0 - p_0)$. When $p \ne q$, this is a genuine affine line through $p$ and $q$. -/
noncomputable def lineThrough (p q : EuclideanSpace ℝ (Fin 2)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.innerEqHyperplane (pt2 (-(q 1 - p 1)) (q 0 - p 0))
    (-(q 1 - p 1) * p 0 + (q 0 - p 0) * p 1)

/-- Definitional unfolding of `PaperLib.InnerProductSpace.lineThrough`. -/
lemma lineThrough_def (p q : EuclideanSpace ℝ (Fin 2)) :
    lineThrough p q =
      AffineSubspace.innerEqHyperplane (pt2 (-(q 1 - p 1)) (q 0 - p 0))
        (-(q 1 - p 1) * p 0 + (q 0 - p 0) * p 1) := by rfl

/-- Point membership characterization for `PaperLib.InnerProductSpace.lineThrough`. -/
lemma mem_lineThrough_iff {p q r : EuclideanSpace ℝ (Fin 2)} :
    r ∈ lineThrough p q ↔
      -(q 1 - p 1) * r 0 + (q 0 - p 0) * r 1 = -(q 1 - p 1) * p 0 + (q 0 - p 0) * p 1 := by
  rw [lineThrough_def, AffineSubspace.mem_innerEqHyperplane_iff, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [pt2_apply_zero, pt2_apply_one, RCLike.inner_apply, conj_trivial]
  constructor <;> intro h <;> linarith

/-- The first endpoint `p` lies on `lineThrough p q`. -/
lemma left_mem_lineThrough (p q : EuclideanSpace ℝ (Fin 2)) : p ∈ lineThrough p q := by
  rw [mem_lineThrough_iff]

/-- The second endpoint `q` lies on `lineThrough p q`. -/
lemma right_mem_lineThrough (p q : EuclideanSpace ℝ (Fin 2)) : q ∈ lineThrough p q := by
  rw [mem_lineThrough_iff]
  ring

/-- Whenever `p ≠ q`, `lineThrough p q` is a genuine affine line. -/
lemma isAffineLine_lineThrough {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    IsAffineLine (lineThrough p q) := by
  rw [lineThrough_def]
  refine isAffineLine_innerEqHyperplane (fun h ↦ ?_) _
  have h0 : -(q 1 - p 1) = 0 := by simpa using congrArg (fun v ↦ v 0) h
  have h1 : q 0 - p 0 = 0 := by simpa using congrArg (fun v ↦ v 1) h
  exact hpq (pt2_ext (by linarith) (by linarith))

/-- A line $L$ in $\mathbb{R}^2$ is **parallel to a coordinate axis** if
$L = \mathrm{vertLine}(x_0)$ for some $x_0 \in \mathbb{R}$ or $L = \mathrm{horizLine}(y_0)$ for
some $y_0 \in \mathbb{R}$. -/
def IsAxisParallelLine (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ x₀ : ℝ, L = vertLine x₀) ∨ (∃ y₀ : ℝ, L = horizLine y₀)

/-- Definitional unfolding of `PaperLib.InnerProductSpace.IsAxisParallelLine`. -/
lemma isAxisParallelLine_def (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsAxisParallelLine L = ((∃ x₀ : ℝ, L = vertLine x₀) ∨ (∃ y₀ : ℝ, L = horizLine y₀)) := by
  rfl

/-- Logical characterization of `PaperLib.InnerProductSpace.IsAxisParallelLine`. -/
lemma isAxisParallelLine_iff (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsAxisParallelLine L ↔ (∃ x₀ : ℝ, L = vertLine x₀) ∨ (∃ y₀ : ℝ, L = horizLine y₀) := by
  rfl

/-- Every vertical line `vertLine x₀` is axis-parallel. -/
lemma isAxisParallelLine_vertLine (x₀ : ℝ) : IsAxisParallelLine (vertLine x₀) :=
  Or.inl ⟨x₀, rfl⟩

/-- Every horizontal line `horizLine y₀` is axis-parallel. -/
lemma isAxisParallelLine_horizLine (y₀ : ℝ) : IsAxisParallelLine (horizLine y₀) :=
  Or.inr ⟨y₀, rfl⟩

/-! ### 2. Multiplicity Line and Hyperplane Coverings -/

/-- The multiplicity with which a point $p \in \mathbb{R}^d$ is covered by a multiset $\mathcal{H}$
of affine subspaces, equal to `(ℋ.filter (fun H ↦ p ∈ H)).card`. -/
noncomputable def coverMult {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) : ℕ := by
  classical exact ℋ.countP (fun H ↦ p ∈ H)

/-- Definitional unfolding of `PaperLib.InnerProductSpace.coverMult`. -/
lemma coverMult_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) :
    coverMult p ℋ = by classical exact ℋ.countP (fun H ↦ p ∈ H) := by
  rfl

/-- The empty multiset covers every point with multiplicity `0`. -/
@[simp] lemma coverMult_zero {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    coverMult p (0 : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) = 0 := by
  classical simp [coverMult_def]

/-- Inserting an affine subspace `H` into a multiset increments `coverMult` iff `p ∈ H`. -/
@[simp] lemma coverMult_cons {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) [Decidable (p ∈ H)] :
    coverMult p (H ::ₘ ℋ) = (if p ∈ H then 1 else 0) + coverMult p ℋ := by
  classical
  rw [coverMult_def, coverMult_def, Multiset.countP_cons]
  split_ifs <;> omega

/-- Covering multiplicity of a singleton multiset `{H}`. -/
lemma coverMult_singleton {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Decidable (p ∈ H)] :
    coverMult p ({H} : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) =
      if p ∈ H then 1 else 0 := by
  change coverMult p (H ::ₘ 0) = if p ∈ H then 1 else 0
  rw [coverMult_cons, coverMult_zero, add_zero]

/-- Covering multiplicity is additive under multiset sum. -/
@[simp] lemma coverMult_add {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (ℋ₁ ℋ₂ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) :
    coverMult p (ℋ₁ + ℋ₂) = coverMult p ℋ₁ + coverMult p ℋ₂ := by
  classical simp [coverMult_def]

/-- Covering multiplicity scales under multiset scalar multiplication `k • ℋ`. -/
@[simp] lemma coverMult_nsmul {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) :
    coverMult p (k • ℋ) = k * coverMult p ℋ := by
  classical simp [coverMult_def]

/-- Covering multiplicity of a replicated affine subspace `Multiset.replicate k H`. -/
@[simp] lemma coverMult_replicate {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Decidable (p ∈ H)] :
    coverMult p (Multiset.replicate k H) = if p ∈ H then k else 0 := by
  classical
  induction k with
  | zero => simp [coverMult_def]
  | succ k ih =>
    rw [Multiset.replicate_succ, coverMult_cons, ih]
    split_ifs <;> omega

/-- Covering multiplicity is monotone with respect to multiset inclusion. -/
@[gcongr] lemma coverMult_mono {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {ℋ₁ ℋ₂ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))} (h : ℋ₁ ≤ ℋ₂) :
    coverMult p ℋ₁ ≤ coverMult p ℋ₂ := by
  obtain ⟨ℋ', rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [coverMult_add]
  exact Nat.le_add_right _ _

/-- A multiset $\mathcal{L}$ of affine lines in $\mathbb{R}^2$ is a **$k$-cover** of a finite
point set $S$ if every $L \in \mathcal{L}$ is an affine line and every $p \in S$ lies on at
least $k$ lines of $\mathcal{L}$ (counted with multiplicity). -/
def IsLineCover (S : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (ℒ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  (∀ L ∈ ℒ, IsAffineLine L) ∧ ∀ p ∈ S, k ≤ coverMult p ℒ

/-- Definitional unfolding of `PaperLib.InnerProductSpace.IsLineCover`. -/
lemma isLineCover_def (S : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (ℒ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) :
    IsLineCover S k ℒ =
      ((∀ L ∈ ℒ, IsAffineLine L) ∧ ∀ p ∈ S, k ≤ coverMult p ℒ) := by
  rfl

/-- Logical characterization of `PaperLib.InnerProductSpace.IsLineCover`. -/
lemma isLineCover_iff {S : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {ℒ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))} :
    IsLineCover S k ℒ ↔
      (∀ L ∈ ℒ, IsAffineLine L) ∧ ∀ p ∈ S, k ≤ coverMult p ℒ := by
  rfl

/-- Every member of a $k$-line cover is an affine line. -/
lemma IsLineCover.isAffineLine {S : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {ℒ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (h : IsLineCover S k ℒ) {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : L ∈ ℒ) :
    IsAffineLine L :=
  h.1 L hL

/-- Every point `p ∈ S` has covering multiplicity at least `k` in a $k$-line cover of `S`. -/
lemma IsLineCover.le_coverMult {S : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {ℒ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (h : IsLineCover S k ℒ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) :
    k ≤ coverMult p ℒ :=
  h.2 p hp

/-- A $k$-line cover of `S` restricts to a $k$-line cover of any subset `S' ⊆ S`. -/
lemma IsLineCover.mono_left {S S' : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {ℒ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (h : IsLineCover S k ℒ) (hsub : S' ⊆ S) : IsLineCover S' k ℒ :=
  ⟨h.1, fun _ hp ↦ h.le_coverMult (hsub hp)⟩

/-- A $k$-line cover of `S` is also a $k'$-line cover whenever `k' ≤ k`. -/
lemma IsLineCover.of_le {S : Finset (EuclideanSpace ℝ (Fin 2))} {k k' : ℕ}
    {ℒ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (h : IsLineCover S k ℒ) (hk : k' ≤ k) : IsLineCover S k' ℒ :=
  ⟨h.1, fun _ hp ↦ hk.trans (h.le_coverMult hp)⟩

/-- Every finite set $S \subset \mathbb{R}^2$ admits a $k$-cover by affine lines. -/
theorem exists_isLineCover (S : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    ∃ ℒ, IsLineCover S k ℒ := by
  classical
  refine ⟨k • S.val.map (fun p ↦ horizLine (p 1)), ?_⟩
  rw [isLineCover_iff]
  refine ⟨?_, ?_⟩
  · intro L hL
    have hmem : L ∈ S.val.map (fun p ↦ horizLine (p 1)) := (Multiset.mem_nsmul.mp hL).2
    rcases Multiset.mem_map.mp hmem with ⟨p, _, rfl⟩
    exact isAffineLine_horizLine (p 1)
  · intro p hp
    rw [coverMult_nsmul, coverMult_def]
    have hmem : horizLine (p 1) ∈ S.val.map (fun q ↦ horizLine (q 1)) :=
      Multiset.mem_map.mpr ⟨p, Finset.mem_val.mpr hp, rfl⟩
    have h1 : p ∈ horizLine (p 1) := mem_horizLine_iff.mpr rfl
    have hpos : 1 ≤ (S.val.map (fun q ↦ horizLine (q 1))).countP (fun L ↦ p ∈ L) :=
      Multiset.countP_pos.mpr ⟨horizLine (p 1), hmem, h1⟩
    nlinarith

/-- The minimum number of affine lines required to cover every point of $S$ at least $k$ times. -/
noncomputable def lineCoverNum (S : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ ℒ, IsLineCover S k ℒ ∧ ℒ.card = m}

/-- Definitional unfolding of `PaperLib.InnerProductSpace.lineCoverNum`. -/
lemma lineCoverNum_def (S : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    lineCoverNum S k = sInf {m : ℕ | ∃ ℒ, IsLineCover S k ℒ ∧ ℒ.card = m} := by
  rfl

/-- Any $k$-line cover `ℒ` of `S` upper-bounds `lineCoverNum S k` by `ℒ.card`. -/
lemma lineCoverNum_le_of_isLineCover {S : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {ℒ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))} (h : IsLineCover S k ℒ) :
    lineCoverNum S k ≤ ℒ.card := by
  rw [lineCoverNum_def]
  exact Nat.sInf_le ⟨ℒ, h, rfl⟩

/-- The minimum in `lineCoverNum S k` is attained by some $k$-line cover of `S`. -/
lemma exists_isLineCover_card_eq_lineCoverNum (S : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    ∃ ℒ, IsLineCover S k ℒ ∧ ℒ.card = lineCoverNum S k := by
  rw [lineCoverNum_def]
  obtain ⟨ℒ₀, hℒ₀⟩ := exists_isLineCover S k
  exact Nat.sInf_mem (s := {m : ℕ | ∃ ℒ, IsLineCover S k ℒ ∧ ℒ.card = m}) ⟨ℒ₀.card, ℒ₀, hℒ₀, rfl⟩

/-- Lower-bound characterization of `lineCoverNum S k`: any universal lower bound `m` on the
cardinality of all $k$-line covers of `S` bounds `lineCoverNum S k` from below. -/
lemma le_lineCoverNum_of_forall {S : Finset (EuclideanSpace ℝ (Fin 2))} {k m : ℕ}
    (h : ∀ ℒ, IsLineCover S k ℒ → m ≤ ℒ.card) : m ≤ lineCoverNum S k := by
  obtain ⟨ℒ, hℒ, hcard⟩ := exists_isLineCover_card_eq_lineCoverNum S k
  exact hcard ▸ h ℒ hℒ

/-- A multiset $\mathcal{H}$ of affine hyperplanes in $\mathbb{R}^d$ is a **punctured $k$-cover**
of $S$ missing $P$ if every $H \in \mathcal{H}$ is an affine hyperplane not passing through $P$,
and every point of $S \setminus \{P\}$ lies on at least $k$ hyperplanes of $\mathcal{H}$. -/
def IsPuncturedHyperplaneCover {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (∀ H ∈ ℋ, PaperLib.AffineSubspace.IsHyperplane H) ∧
  (∀ H ∈ ℋ, P ∉ H) ∧
  (∀ q ∈ S, q ≠ P → k ≤ coverMult q ℋ)

/-- Definitional unfolding of `PaperLib.InnerProductSpace.IsPuncturedHyperplaneCover`. -/
lemma isPuncturedHyperplaneCover_def {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) :
    IsPuncturedHyperplaneCover S P k ℋ =
      ((∀ H ∈ ℋ, PaperLib.AffineSubspace.IsHyperplane H) ∧
       (∀ H ∈ ℋ, P ∉ H) ∧
       (∀ q ∈ S, q ≠ P → k ≤ coverMult q ℋ)) := by
  rfl

/-- Logical characterization of `PaperLib.InnerProductSpace.IsPuncturedHyperplaneCover`. -/
lemma isPuncturedHyperplaneCover_iff {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {P : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))} :
    IsPuncturedHyperplaneCover S P k ℋ ↔
      (∀ H ∈ ℋ, PaperLib.AffineSubspace.IsHyperplane H) ∧
      (∀ H ∈ ℋ, P ∉ H) ∧
      (∀ q ∈ S, q ≠ P → k ≤ coverMult q ℋ) := by
  rfl

/-- Every member of a punctured $k$-hyperplane cover is an affine hyperplane. -/
lemma IsPuncturedHyperplaneCover.isHyperplane {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {P : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))}
    (h : IsPuncturedHyperplaneCover S P k ℋ) {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hH : H ∈ ℋ) : PaperLib.AffineSubspace.IsHyperplane H :=
  h.1 H hH

/-- Every hyperplane in a punctured $k$-hyperplane cover missing `P` avoids `P`. -/
lemma IsPuncturedHyperplaneCover.notMem {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {P : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))}
    (h : IsPuncturedHyperplaneCover S P k ℋ) {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hH : H ∈ ℋ) : P ∉ H :=
  h.2.1 H hH

/-- Every point `q ∈ S` distinct from `P` has covering multiplicity at least `k` in a punctured
$k$-hyperplane cover of `S` missing `P`. -/
lemma IsPuncturedHyperplaneCover.le_coverMult {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {P : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))}
    (h : IsPuncturedHyperplaneCover S P k ℋ) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ S) (hqP : q ≠ P) : k ≤ coverMult q ℋ :=
  h.2.2 q hq hqP

/-- A punctured $k$-hyperplane cover of `S` restricts to any subset `S' ⊆ S`. -/
lemma IsPuncturedHyperplaneCover.mono_left {d : ℕ}
    {S S' : Finset (EuclideanSpace ℝ (Fin d))} {P : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))}
    (h : IsPuncturedHyperplaneCover S P k ℋ) (hsub : S' ⊆ S) :
    IsPuncturedHyperplaneCover S' P k ℋ :=
  ⟨h.1, h.2.1, fun _ hq hqP ↦ h.le_coverMult (hsub hq) hqP⟩

/-- A punctured $k$-hyperplane cover is also a punctured $k'$-hyperplane cover for `k' ≤ k`. -/
lemma IsPuncturedHyperplaneCover.of_le {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {P : EuclideanSpace ℝ (Fin d)} {k k' : ℕ}
    {ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))}
    (h : IsPuncturedHyperplaneCover S P k ℋ) (hk : k' ≤ k) :
    IsPuncturedHyperplaneCover S P k' ℋ :=
  ⟨h.1, h.2.1, fun _ hq hqP ↦ hk.trans (h.le_coverMult hq hqP)⟩

/-- Every finite set $S \subset \mathbb{R}^d$ admits a punctured $k$-cover missing $P$. -/
theorem exists_isPuncturedHyperplaneCover {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∃ ℋ, IsPuncturedHyperplaneCover S P k ℋ := by
  classical
  -- Step 1: For each `q ∈ S \ {P}`, form the hyperplane through `q` with normal `q - P`.
  let sepH (q : EuclideanSpace ℝ (Fin d)) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    AffineSubspace.innerEqHyperplane (q - P) ⟪q - P, q⟫
  let S' := S.erase P
  refine ⟨k • S'.val.map sepH, ?_⟩
  rw [isPuncturedHyperplaneCover_iff]
  refine ⟨?_, ?_, ?_⟩
  -- Step 2: Verify each `sepH q` is an affine hyperplane missing `P`, covering `q` `k` times.
  · intro H hH
    have hmem : H ∈ S'.val.map sepH := (Multiset.mem_nsmul.mp hH).2
    rcases Multiset.mem_map.mp hmem with ⟨q, hq, rfl⟩
    have hne : q - P ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hq)
    exact AffineSubspace.isHyperplane_innerEqHyperplane hne _
  · intro H hH hPH
    have hmem : H ∈ S'.val.map sepH := (Multiset.mem_nsmul.mp hH).2
    rcases Multiset.mem_map.mp hmem with ⟨q, hq, rfl⟩
    have hne : q - P ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hq)
    rw [AffineSubspace.mem_innerEqHyperplane_iff] at hPH
    have hzero : ⟪q - P, q - P⟫ = 0 := by
      rw [inner_sub_right, hPH, sub_self]
    rw [real_inner_self_eq_norm_sq] at hzero
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne) hzero
  · intro q hq hqP
    have hq' : q ∈ S' := Finset.mem_erase.mpr ⟨hqP, hq⟩
    have hmem : sepH q ∈ S'.val.map sepH :=
      Multiset.mem_map.mpr ⟨q, Finset.mem_val.mpr hq', rfl⟩
    have hq_in : q ∈ sepH q := AffineSubspace.mem_innerEqHyperplane_iff.mpr rfl
    rw [coverMult_nsmul, coverMult_def]
    have hpos : 1 ≤ (S'.val.map sepH).countP (fun H ↦ q ∈ H) :=
      Multiset.countP_pos.mpr ⟨sepH q, hmem, hq_in⟩
    nlinarith

/-- The minimum number of affine hyperplanes in $\mathbb{R}^d$ required to cover every point of
$S \setminus \{P\}$ at least $k$ times while missing $P$. -/
noncomputable def puncturedHyperplaneCoverNum {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ ℋ, IsPuncturedHyperplaneCover S P k ℋ ∧ ℋ.card = m}

/-- Definitional unfolding of `PaperLib.InnerProductSpace.puncturedHyperplaneCoverNum`. -/
lemma puncturedHyperplaneCoverNum_def {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    puncturedHyperplaneCoverNum S P k =
      sInf {m : ℕ | ∃ ℋ, IsPuncturedHyperplaneCover S P k ℋ ∧ ℋ.card = m} := by
  rfl

/-- Any punctured $k$-hyperplane cover `ℋ` upper-bounds `puncturedHyperplaneCoverNum S P k` by
`ℋ.card`. -/
lemma puncturedHyperplaneCoverNum_le_of_isPuncturedHyperplaneCover {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {P : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))}
    (h : IsPuncturedHyperplaneCover S P k ℋ) :
    puncturedHyperplaneCoverNum S P k ≤ ℋ.card := by
  rw [puncturedHyperplaneCoverNum_def]
  exact Nat.sInf_le ⟨ℋ, h, rfl⟩

/-- The minimum in `puncturedHyperplaneCoverNum S P k` is attained by some punctured
$k$-hyperplane cover of `S` missing `P`. -/
lemma exists_isPuncturedHyperplaneCover_card_eq {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) (P : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∃ ℋ, IsPuncturedHyperplaneCover S P k ℋ ∧
      ℋ.card = puncturedHyperplaneCoverNum S P k := by
  rw [puncturedHyperplaneCoverNum_def]
  obtain ⟨ℋ₀, hℋ₀⟩ := exists_isPuncturedHyperplaneCover S P k
  exact Nat.sInf_mem (s := {m : ℕ | ∃ ℋ, IsPuncturedHyperplaneCover S P k ℋ ∧ ℋ.card = m})
    ⟨ℋ₀.card, ℋ₀, hℋ₀, rfl⟩

/-- Lower-bound characterization of `puncturedHyperplaneCoverNum S P k`. -/
lemma le_puncturedHyperplaneCoverNum_of_forall {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {P : EuclideanSpace ℝ (Fin d)} {k m : ℕ}
    (h : ∀ ℋ, IsPuncturedHyperplaneCover S P k ℋ → m ≤ ℋ.card) :
    m ≤ puncturedHyperplaneCoverNum S P k := by
  obtain ⟨ℋ, hℋ, hcard⟩ := exists_isPuncturedHyperplaneCover_card_eq S P k
  exact hcard ▸ h ℋ hℋ

/-- In $\mathbb{R}^2$, punctured line cover coincides with punctured hyperplane cover. -/
abbrev IsPuncturedLineCover (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (ℒ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  IsPuncturedHyperplaneCover S P k ℒ

/-- Every subspace in a punctured $k$-line cover in $\mathbb{R}^2$ is an affine line. -/
lemma IsPuncturedLineCover.isAffineLine {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    {ℒ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (h : IsPuncturedLineCover S P k ℒ) {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ ℒ) : IsAffineLine L :=
  (isAffineLine_iff_isHyperplane L).mpr (h.isHyperplane hL)

/-- The minimum number of lines in $\mathbb{R}^2$ required to cover $S \setminus \{P\}$ at least
$k$ times while missing $P$ (denoted $\mathrm{cov}_k(S, P)$). -/
noncomputable abbrev puncturedLineCoverNum (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : ℕ :=
  puncturedHyperplaneCoverNum S P k

/-! ### 3. Conical Grids and Half-Grids in Dimension $2$ -/

/-- A **conical grid** of order $n \ge 1$ on $a_0 < a_1 < \cdots < a_{n-1}$ is a subset
$\Gamma \subset \mathbb{R}^2$ of size $\frac{n(n+1)}{2}$ such that the horizontal line $y = a_i$
contains exactly $n - i$ points of $\Gamma$. -/
@[ext] structure ConicalGrid where
  /-- Order of the conical grid. -/
  n : ℕ
  /-- Positivity of the order $n \ge 1$. -/
  hn : 1 ≤ n
  /-- Strictly increasing sequence of $y$-coordinates $a_0 < a_1 < \cdots < a_{n-1}$. -/
  a : Fin n → ℝ
  /-- Strict monotonicity of $a$. -/
  ha : StrictMono a
  /-- The finite point set $\Gamma \subset \mathbb{R}^2$. -/
  points : Finset (EuclideanSpace ℝ (Fin 2))
  /-- Total cardinality $|\Gamma| = \frac{n(n+1)}{2}$. -/
  card_eq : points.card = n * (n + 1) / 2
  /-- Each horizontal line $y = a_i$ contains $n - i$ points of $\Gamma$. -/
  row_card : ∀ i : Fin n, (points.filter (fun p ↦ p 1 = a i)).card = n - i.val

/-- An $m \times n$ **half-grid** ($1 \le m \le n$) defined by strictly increasing sequences
$a_0 < \cdots < a_{n-1}$ and $b_0 < \cdots < b_{m-1}$. -/
@[ext] structure HalfGrid where
  /-- Number of $y$-coordinates ($m \ge 1$). -/
  m : ℕ
  /-- Number of $x$-coordinates ($n \ge m$). -/
  n : ℕ
  /-- Positivity $1 \le m$. -/
  hm : 1 ≤ m
  /-- Ordering $m \le n$. -/
  hmn : m ≤ n
  /-- Strictly increasing $x$-coordinates $a_0 < \cdots < a_{n-1}$. -/
  a : Fin n → ℝ
  /-- Strict monotonicity of $a$. -/
  ha : StrictMono a
  /-- Strictly increasing $y$-coordinates $b_0 < \cdots < b_{m-1}$. -/
  b : Fin m → ℝ
  /-- Strict monotonicity of $b$. -/
  hb : StrictMono b

namespace HalfGrid

/-- The $x$-coordinate count `H.n` is strictly positive. -/
lemma hn_pos (H : HalfGrid) : 0 < H.n := Nat.lt_of_lt_of_le H.hm H.hmn

/-- The $y$-coordinate count `H.m` is strictly positive. -/
lemma hm_pos (H : HalfGrid) : 0 < H.m := H.hm

/-- The set of points $(a_i, b_j)$ of an $m \times n$ half-grid satisfying
$(m - 1)i + (n - 1)j \le (m - 1)(n - 1)$. -/
noncomputable def points (H : HalfGrid) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin H.n × Fin H.m ↦
    (H.m - 1) * ij.1.val + (H.n - 1) * ij.2.val ≤ (H.m - 1) * (H.n - 1)).image
    (fun ij ↦ pt2 (H.a ij.1) (H.b ij.2))

/-- Point membership characterization for `PaperLib.InnerProductSpace.HalfGrid.points`. -/
lemma mem_points_iff {H : HalfGrid} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ H.points ↔ ∃ (i : Fin H.n) (j : Fin H.m),
      (H.m - 1) * i.val + (H.n - 1) * j.val ≤ (H.m - 1) * (H.n - 1) ∧
      p = pt2 (H.a i) (H.b j) := by
  classical
  simp only [points, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists]
  tauto

/-- Coordinate membership criterion for `(H.a i, H.b j)` in `H.points`. -/
@[simp] lemma pt2_mem_points_iff {H : HalfGrid} (i : Fin H.n) (j : Fin H.m) :
    pt2 (H.a i) (H.b j) ∈ H.points ↔
      (H.m - 1) * i.val + (H.n - 1) * j.val ≤ (H.m - 1) * (H.n - 1) := by
  rw [mem_points_iff]
  refine ⟨?_, fun h ↦ ⟨i, j, h, rfl⟩⟩
  rintro ⟨i', j', h', heq⟩
  have ha_eq : H.a i = H.a i' := by simpa using congrArg (fun v ↦ v 0) heq
  have hb_eq : H.b j = H.b j' := by simpa using congrArg (fun v ↦ v 1) heq
  rw [H.ha.injective ha_eq, H.hb.injective hb_eq]
  exact h'

/-- The **vertex** $(a_0, b_0)$ of a half-grid. -/
noncomputable def vertex (H : HalfGrid) : EuclideanSpace ℝ (Fin 2) :=
  pt2 (H.a ⟨0, H.hn_pos⟩) (H.b ⟨0, H.hm_pos⟩)

/-- Definitional unfolding of `PaperLib.InnerProductSpace.HalfGrid.vertex`. -/
lemma vertex_def (H : HalfGrid) :
    H.vertex = pt2 (H.a ⟨0, H.hn_pos⟩) (H.b ⟨0, H.hm_pos⟩) := by rfl

/-- The vertex `(a 0, b 0)` always belongs to `H.points`. -/
lemma vertex_mem_points (H : HalfGrid) : H.vertex ∈ H.points := by
  rw [vertex_def, pt2_mem_points_iff]
  simp

/-- A $2\mathrm{D}$ half-grid $\mathcal{H}$ is **generic** if every line not parallel to the
$x$-axis or $y$-axis passes through at most $2$ points of $\mathcal{H}$. -/
def IsGeneric (H : HalfGrid) : Prop :=
  ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
    IsAffineLine L → ¬ IsAxisParallelLine L →
    ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S ⊆ H.points → (∀ p ∈ S, p ∈ L) → S.card ≤ 2

/-- Definitional unfolding of `PaperLib.InnerProductSpace.HalfGrid.IsGeneric`. -/
lemma isGeneric_def (H : HalfGrid) :
    H.IsGeneric =
      (∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        IsAffineLine L → ¬ IsAxisParallelLine L →
        ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S ⊆ H.points → (∀ p ∈ S, p ∈ L) → S.card ≤ 2) := by
  rfl

/-- Characterization of `HalfGrid.IsGeneric` in terms of the filtered intersection cardinality
with every non-axis-parallel affine line. -/
lemma isGeneric_iff_card_filter (H : HalfGrid) :
    H.IsGeneric ↔ ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      IsAffineLine L → ¬ IsAxisParallelLine L →
      (by classical exact (H.points.filter (fun p ↦ p ∈ L)).card) ≤ 2 := by
  classical
  rw [isGeneric_def]
  constructor
  · intro h L hL hax
    exact h L hL hax (H.points.filter (fun p ↦ p ∈ L))
      (Finset.filter_subset _ _) (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  · intro h L hL hax S hSH hSL
    have hsub : S ⊆ H.points.filter (fun p ↦ p ∈ L) := fun p hp ↦
      Finset.mem_filter.mpr ⟨hSH hp, hSL p hp⟩
    exact (Finset.card_le_card hsub).trans (h L hL hax)

/-- A generic half-grid has at most `2` points in any subset `S ⊆ H.points` lying on a
non-axis-parallel affine line `L`. -/
lemma IsGeneric.card_le {H : HalfGrid} (hH : H.IsGeneric)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : IsAffineLine L)
    (hax : ¬ IsAxisParallelLine L) {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hSH : S ⊆ H.points) (hSL : ∀ p ∈ S, p ∈ L) : S.card ≤ 2 :=
  hH L hL hax S hSH hSL

/-- A generic half-grid meets any non-axis-parallel affine line `L` in at most `2` points. -/
lemma IsGeneric.card_filter_le {H : HalfGrid} (hH : H.IsGeneric)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : IsAffineLine L)
    (hax : ¬ IsAxisParallelLine L) [DecidablePred (· ∈ L)] :
    (H.points.filter (fun p ↦ p ∈ L)).card ≤ 2 := by
  classical
  have hcard := (H.isGeneric_iff_card_filter).mp hH L hL hax
  convert hcard

private lemma sum_range_sub_eq (N : ℕ) (hN : 1 ≤ N) :
    ∑ x ∈ Finset.range N, (N - x) = N * (N + 1) / 2 := by
  have h2 : 2 * ∑ x ∈ Finset.range N, (N - x) = N * (N + 1) := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      have hshift : ∑ x ∈ Finset.range k, (k + 1 - (x + 1)) = ∑ x ∈ Finset.range k, (k - x) := by
        refine Finset.sum_congr rfl fun x _ ↦ by omega
      rw [hshift, Nat.mul_add]
      linarith
  omega

private lemma card_fin_filter_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).card = m := by
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).card = (Finset.range m).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro k hk
      refine ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩, ?_, rfl⟩
      simp [Finset.mem_range.mp hk]
  rw [hbij, Finset.card_range]

private lemma square_index_ineq_iff {m n i j : ℕ} (heq : m = n) (hn : 1 < n) (hj : j < n) :
    (m - 1) * i + (n - 1) * j ≤ (m - 1) * (n - 1) ↔ i < n - j := by
  have hm1 : m - 1 = n - 1 := congrArg (· - 1) heq
  have hpos : 0 < n - 1 := by omega
  rw [hm1, ← Nat.mul_add]
  constructor
  · intro h
    have hij := Nat.le_of_mul_le_mul_left h hpos
    omega
  · intro h
    exact Nat.mul_le_mul_left _ (by omega)

/-- An $n \times n$ half-grid (`H.m = H.n`) has total cardinality $n(n + 1)/2$. -/
lemma card_points_of_m_eq_n (H : HalfGrid) (heq : H.m = H.n) :
    H.points.card = H.n * (H.n + 1) / 2 := by
  classical
  -- Step 1: Count `H.points` via injectivity of `(i, j) ↦ pt2 (H.a i) (H.b j)`.
  have hinj : Set.InjOn (fun ij : Fin H.n × Fin H.m ↦ pt2 (H.a ij.1) (H.b ij.2))
      (Set.univ : Set (Fin H.n × Fin H.m)) := by
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    have h0 : H.a i₁ = H.a i₂ := by simpa using congrArg (fun v ↦ v 0) h
    have h1 : H.b j₁ = H.b j₂ := by simpa using congrArg (fun v ↦ v 1) h
    exact Prod.ext (H.ha.injective h0) (H.hb.injective h1)
  rw [points, Finset.card_image_of_injOn (fun _ _ _ _ h ↦ hinj trivial trivial h)]
  -- Step 2: Fiber the grid index set by row `j : Fin H.m`.
  have hfilter : ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin H.n × Fin H.m ↦
      (H.m - 1) * ij.1.val + (H.n - 1) * ij.2.val ≤ (H.m - 1) * (H.n - 1)).card =
      ∑ j : Fin H.m, (Finset.univ.filter fun i : Fin H.n ↦
        (H.m - 1) * i.val + (H.n - 1) * j.val ≤ (H.m - 1) * (H.n - 1)).card := by
    have hbi : ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin H.n × Fin H.m ↦
        (H.m - 1) * ij.1.val + (H.n - 1) * ij.2.val ≤ (H.m - 1) * (H.n - 1)) =
        Finset.univ.biUnion (fun j : Fin H.m ↦
          (Finset.univ.filter fun i : Fin H.n ↦
            (H.m - 1) * i.val + (H.n - 1) * j.val ≤ (H.m - 1) * (H.n - 1)).image
            (fun i ↦ (i, j))) := by
      ext ⟨i, j⟩
      simp
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.card_image_of_injective _ ?_
      intro i₁ i₂ h
      exact (Prod.mk.inj h).1
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_image, Finset.mem_filter] at h1 h2
      obtain ⟨_, _, h1'⟩ := h1
      obtain ⟨_, _, h2'⟩ := h2
      exact hne ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
  rw [hfilter]
  -- Step 3: Evaluate each row size `H.n - j.val` and sum over `j`.
  have hm1 : H.m - 1 = H.n - 1 := congrArg (· - 1) heq
  have hrow : ∀ j : Fin H.m, (Finset.univ.filter fun i : Fin H.n ↦
      (H.m - 1) * i.val + (H.n - 1) * j.val ≤ (H.m - 1) * (H.n - 1)).card = H.n - j.val := by
    intro j
    by_cases hn_eq : H.n = 1
    · have hj0 : j.val = 0 := by omega
      have hsub : (Finset.univ.filter fun i : Fin H.n ↦
          (H.m - 1) * i.val + (H.n - 1) * j.val ≤ (H.m - 1) * (H.n - 1)) = Finset.univ := by
        ext i
        simp [hm1, hn_eq]
      rw [hsub, Finset.card_univ, Fintype.card_fin, hj0]
      omega
    · have hnpos := H.hn_pos
      have hn_gt : 1 < H.n := by omega
      have hj_lt : j.val < H.n := heq ▸ j.isLt
      have hsub : (Finset.univ.filter fun i : Fin H.n ↦
          (H.m - 1) * i.val + (H.n - 1) * j.val ≤ (H.m - 1) * (H.n - 1)) =
          Finset.univ.filter (fun i : Fin H.n ↦ i.val < H.n - j.val) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact square_index_ineq_iff heq hn_gt hj_lt
      rw [hsub]
      exact card_fin_filter_lt H.n (H.n - j.val) (Nat.sub_le _ _)
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range, heq]
  exact sum_range_sub_eq H.n H.hn_pos

/-- Each horizontal line $y = b_r$ of an $n \times n$ half-grid contains $n - r$ points. -/
lemma row_card_of_m_eq_n (H : HalfGrid) (heq : H.m = H.n) (r : Fin H.n) :
    (H.points.filter (fun p ↦ p 1 = H.b (r.cast heq.symm))).card = H.n - r.val := by
  classical
  let r' : Fin H.m := r.cast heq.symm
  have hr_val : r'.val = r.val := rfl
  have hset : H.points.filter (fun p ↦ p 1 = H.b r') =
      (Finset.univ.filter (fun i : Fin H.n ↦ i.val < H.n - r.val)).image
        (fun i ↦ pt2 (H.a i) (H.b r')) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_points_iff]
    constructor
    · rintro ⟨⟨i, j, hij, rfl⟩, hy⟩
      simp only [pt2_apply_one] at hy
      have hjr : j = r' := H.hb.injective hy
      subst hjr
      refine ⟨i, ?_, rfl⟩
      by_cases hn_eq : H.n = 1
      · have : i.val < 1 := hn_eq ▸ i.isLt
        have : r.val < 1 := hn_eq ▸ r.isLt
        omega
      · have hnpos := H.hn_pos
        have hn_gt : 1 < H.n := by omega
        rw [hr_val] at hij
        exact (square_index_ineq_iff heq hn_gt r.isLt).mp hij
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, r', ?_, rfl⟩, by simp⟩
      by_cases hn_eq : H.n = 1
      · have hm1 : H.m - 1 = 0 := by omega
        simp [hm1, hn_eq]
      · have hnpos := H.hn_pos
        have hn_gt : 1 < H.n := by omega
        rw [hr_val]
        exact (square_index_ineq_iff heq hn_gt r.isLt).mpr hi
  rw [hset, Finset.card_image_of_injective]
  · exact card_fin_filter_lt H.n (H.n - r.val) (Nat.sub_le _ _)
  · intro i₁ i₂ h
    have h0 : H.a i₁ = H.a i₂ := by simpa using congrArg (fun v ↦ v 0) h
    exact H.ha.injective h0

/-- An $n \times n$ half-grid is a conical grid of order $n$. -/
@[expose] noncomputable def toConicalGrid (H : HalfGrid) (heq : H.m = H.n) : ConicalGrid where
  n := H.n
  hn := H.hn_pos
  a := fun i ↦ H.b (i.cast heq.symm)
  ha := fun _ _ hij ↦ H.hb hij
  points := H.points
  card_eq := H.card_points_of_m_eq_n heq
  row_card := H.row_card_of_m_eq_n heq

/-- The order of `H.toConicalGrid heq` equals `H.n`. -/
@[simp] lemma toConicalGrid_n (H : HalfGrid) (heq : H.m = H.n) :
    (H.toConicalGrid heq).n = H.n := rfl

/-- The point set of `H.toConicalGrid heq` equals `H.points`. -/
@[simp] lemma toConicalGrid_points (H : HalfGrid) (heq : H.m = H.n) :
    (H.toConicalGrid heq).points = H.points := rfl

end HalfGrid

/-- The $m \times n$ **half-rectangular grid** ($1 \le m \le n$) on $\{0, \dots, n-1\}$ and
$\{0, \dots, m-1\}$. -/
@[expose] noncomputable def halfRectangularGrid (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    HalfGrid where
  m := m
  n := n
  hm := hm
  hmn := hmn
  a := fun i : Fin n ↦ (i.val : ℝ)
  ha := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  b := fun j : Fin m ↦ (j.val : ℝ)
  hb := fun _ _ hij ↦ Nat.cast_lt.mpr hij

/-- Row count `m` of `halfRectangularGrid m n hm hmn`. -/
@[simp] lemma halfRectangularGrid_m (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (halfRectangularGrid m n hm hmn).m = m := rfl

/-- Column count `n` of `halfRectangularGrid m n hm hmn`. -/
@[simp] lemma halfRectangularGrid_n (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (halfRectangularGrid m n hm hmn).n = n := rfl

/-- The $i$-th $x$-coordinate of `halfRectangularGrid m n hm hmn` is `(i : ℝ)`. -/
@[simp] lemma halfRectangularGrid_a (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (i : Fin n) :
    (halfRectangularGrid m n hm hmn).a i = (i.val : ℝ) := rfl

/-- The $j$-th $y$-coordinate of `halfRectangularGrid m n hm hmn` is `(j : ℝ)`. -/
@[simp] lemma halfRectangularGrid_b (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (j : Fin m) :
    (halfRectangularGrid m n hm hmn).b j = (j.val : ℝ) := rfl

/-- Non-vacuity witness: there exists a conical grid of every positive order $n \ge 1$. -/
theorem exists_conicalGrid (n : ℕ) (hn : 1 ≤ n) : ∃ Γ : ConicalGrid, Γ.n = n :=
  ⟨(halfRectangularGrid n n hn le_rfl).toConicalGrid rfl, rfl⟩

/-- `PaperLib.InnerProductSpace.HalfGrid` is nonempty. -/
instance : Nonempty HalfGrid :=
  ⟨halfRectangularGrid 1 1 le_rfl le_rfl⟩

/-- `PaperLib.InnerProductSpace.ConicalGrid` is nonempty. -/
instance : Nonempty ConicalGrid :=
  ⟨(halfRectangularGrid 1 1 le_rfl le_rfl).toConicalGrid rfl⟩

-- Non-degeneracy check: the 2 × 2 half-rectangular grid is generic.
example : (halfRectangularGrid 2 2 (by omega) le_rfl).IsGeneric := by
  rw [HalfGrid.isGeneric_def]
  intro L hL _ S hSH hSL
  by_contra hgt
  have hcard : (halfRectangularGrid 2 2 (by omega) le_rfl).points.card = 3 := by
    simpa using (halfRectangularGrid 2 2 (by omega) le_rfl).card_points_of_m_eq_n rfl
  have hsub : (halfRectangularGrid 2 2 (by omega) le_rfl).points ⊆ S :=
    (Finset.eq_of_subset_of_card_le hSH (by omega)).symm.subset
  have hmem : ∀ i j : Fin 2, i.val + j.val ≤ 1 → pt2 (i.val : ℝ) (j.val : ℝ) ∈ L :=
    fun i j hij ↦ hSL _ (hsub (HalfGrid.mem_points_iff.mpr ⟨i, j, by simp; omega, rfl⟩))
  have h00 : pt2 0 0 ∈ L := by simpa using hmem 0 0 (by omega)
  have h10 : pt2 1 0 ∈ L := by simpa using hmem 1 0 (by omega)
  have h01 : pt2 0 1 ∈ L := by simpa using hmem 0 1 (by omega)
  obtain ⟨a, b, ha0, rfl⟩ :=
    (AffineSubspace.isHyperplane_iff_exists_innerEqHyperplane L).mp
      ((isAffineLine_iff_isHyperplane L).mp hL)
  rw [AffineSubspace.mem_innerEqHyperplane_iff, PiLp.inner_apply, Fin.sum_univ_two] at h00 h10 h01
  simp only [pt2_apply_zero, pt2_apply_one, RCLike.inner_apply, conj_trivial] at h00 h10 h01
  exact ha0 (pt2_ext (by simpa using by linarith : a 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0)
    (by simpa using by linarith : a 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1))

/-! ### 4. Half-Grids in Dimension $3$ and Dimension $d$ -/

/-- A $3$-dimensional half-grid $\Gamma \subset \mathbb{R}^3$ of order $n$ defined by three
strictly increasing sequences $0 = a_0 < a_1 < \cdots < a_n$, $0 = b_0 < b_1 < \cdots < b_n$,
and $0 = c_0 < c_1 < \cdots < c_n$. -/
@[ext] structure HalfGrid3D where
  /-- Order of the $3$-dimensional half-grid. -/
  n : ℕ
  /-- Strictly increasing $x$-coordinates $0 = a_0 < \cdots < a_n$. -/
  a : Fin (n + 1) → ℝ
  /-- Strict monotonicity of $a$. -/
  ha : StrictMono a
  /-- Origin alignment $a_0 = 0$. -/
  ha0 : a 0 = 0
  /-- Strictly increasing $y$-coordinates $0 = b_0 < \cdots < b_n$. -/
  b : Fin (n + 1) → ℝ
  /-- Strict monotonicity of $b$. -/
  hb : StrictMono b
  /-- Origin alignment $b_0 = 0$. -/
  hb0 : b 0 = 0
  /-- Strictly increasing $z$-coordinates $0 = c_0 < \cdots < c_n$. -/
  c : Fin (n + 1) → ℝ
  /-- Strict monotonicity of $c$. -/
  hc : StrictMono c
  /-- Origin alignment $c_0 = 0$. -/
  hc0 : c 0 = 0

namespace HalfGrid3D

/-- The point set $\Gamma = \{(a_i, b_j, c_k) \mid i + j + k \le n\}$. -/
noncomputable def points (Γ : HalfGrid3D) : Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact (((Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ).filter fun ijk :
      (Fin (Γ.n + 1) × Fin (Γ.n + 1)) × Fin (Γ.n + 1) ↦
      ijk.1.1.val + ijk.1.2.val + ijk.2.val ≤ Γ.n).image
    (fun ijk ↦ pt3 (Γ.a ijk.1.1) (Γ.b ijk.1.2) (Γ.c ijk.2))

/-- Point membership characterization for `PaperLib.InnerProductSpace.HalfGrid3D.points`. -/
lemma mem_points_iff {Γ : HalfGrid3D} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ Γ.points ↔ ∃ (i j k : Fin (Γ.n + 1)),
      i.val + j.val + k.val ≤ Γ.n ∧ p = pt3 (Γ.a i) (Γ.b j) (Γ.c k) := by
  classical
  simp only [points, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists]
  tauto

/-- Coordinate membership criterion for `(Γ.a i, Γ.b j, Γ.c k)` in `Γ.points`. -/
@[simp] lemma pt3_mem_points_iff {Γ : HalfGrid3D} (i j k : Fin (Γ.n + 1)) :
    pt3 (Γ.a i) (Γ.b j) (Γ.c k) ∈ Γ.points ↔ i.val + j.val + k.val ≤ Γ.n := by
  rw [mem_points_iff]
  refine ⟨?_, fun h ↦ ⟨i, j, k, h, rfl⟩⟩
  rintro ⟨i', j', k', h', heq⟩
  have h0 : Γ.a i = Γ.a i' := by simpa using congrArg (fun v ↦ v 0) heq
  have h1 : Γ.b j = Γ.b j' := by simpa using congrArg (fun v ↦ v 1) heq
  have h2 : Γ.c k = Γ.c k' := by simpa using congrArg (fun v ↦ v 2) heq
  rw [Γ.ha.injective h0, Γ.hb.injective h1, Γ.hc.injective h2]
  exact h'

/-- Strict positivity of `Γ.a i` for positive index `0 < i.val`. -/
lemma a_pos {Γ : HalfGrid3D} {i : Fin (Γ.n + 1)} (hi : 0 < i.val) : 0 < Γ.a i := by
  rw [← Γ.ha0]
  exact Γ.ha hi

/-- Strict positivity of `Γ.b j` for positive index `0 < j.val`. -/
lemma b_pos {Γ : HalfGrid3D} {j : Fin (Γ.n + 1)} (hj : 0 < j.val) : 0 < Γ.b j := by
  rw [← Γ.hb0]
  exact Γ.hb hj

/-- Strict positivity of `Γ.c k` for positive index `0 < k.val`. -/
lemma c_pos {Γ : HalfGrid3D} {k : Fin (Γ.n + 1)} (hk : 0 < k.val) : 0 < Γ.c k := by
  rw [← Γ.hc0]
  exact Γ.hc hk

/-- A $3$-dimensional half-grid $\Gamma$ is **generic** if for every affine plane
$\vec{u}^T \cdot \vec{x} = 1$ with support $I = \mathrm{supp}(\vec{u}) \subseteq \{0, 1, 2\}$ and
every choice of scalars $\lambda_j$ ($j \notin I$), the slice
$\{x \in \Gamma \mid \sum_i u_i x_i = 1 \wedge \forall j \notin I,\, x_j = \lambda_j\}$
contains at most $|I|$ points. -/
def IsGeneric (Γ : HalfGrid3D) : Prop :=
  ∀ (u lam : Fin 3 → ℝ),
    let I := Finset.univ.filter (fun idx : Fin 3 ↦ u idx ≠ 0)
    (Γ.points.filter (fun p ↦
      (∑ idx : Fin 3, u idx * p idx) = 1 ∧ ∀ j ∉ I, p j = lam j)).card ≤ I.card

/-- Definitional unfolding of `PaperLib.InnerProductSpace.HalfGrid3D.IsGeneric`. -/
lemma isGeneric_def (Γ : HalfGrid3D) :
    Γ.IsGeneric =
      (∀ (u lam : Fin 3 → ℝ),
        let I := Finset.univ.filter (fun idx : Fin 3 ↦ u idx ≠ 0)
        (Γ.points.filter (fun p ↦
          (∑ idx : Fin 3, u idx * p idx) = 1 ∧ ∀ j ∉ I, p j = lam j)).card ≤ I.card) := by
  rfl

end HalfGrid3D

/-- Non-vacuity witness: there exists a $3$-dimensional half-grid of every order
$n \in \mathbb{N}$. -/
theorem exists_halfGrid3D (n : ℕ) : ∃ Γ : HalfGrid3D, Γ.n = n :=
  ⟨{ n := n
     a := fun i ↦ (i.val : ℝ)
     ha := fun _ _ hij ↦ Nat.cast_lt.mpr hij
     ha0 := by simp
     b := fun j ↦ (j.val : ℝ)
     hb := fun _ _ hij ↦ Nat.cast_lt.mpr hij
     hb0 := by simp
     c := fun k ↦ (k.val : ℝ)
     hc := fun _ _ hij ↦ Nat.cast_lt.mpr hij
     hc0 := by simp }, rfl⟩

/-- `PaperLib.InnerProductSpace.HalfGrid3D` is nonempty. -/
instance : Nonempty HalfGrid3D :=
  ⟨(exists_halfGrid3D 0).choose⟩

/-- A $d$-dimensional half-grid $\Gamma \subset \mathbb{R}^d$ of order $n$ defined by $d$
strictly increasing sequences $0 = a_{i,0} < a_{i,1} < \cdots < a_{i,n}$. -/
@[ext] structure HalfGridND (d : ℕ) where
  /-- Order of the $d$-dimensional half-grid. -/
  n : ℕ
  /-- Coordinate grids $0 = a_{i,0} < a_{i,1} < \cdots < a_{i,n}$ for $i \in \mathrm{Fin}\, d$. -/
  a : Fin d → Fin (n + 1) → ℝ
  /-- Strict monotonicity in each coordinate. -/
  ha : ∀ i : Fin d, StrictMono (a i)
  /-- Origin alignment $a_{i,0} = 0$. -/
  ha0 : ∀ i : Fin d, a i 0 = 0

namespace HalfGridND

/-- The point set
$\Gamma = \{(a_{1,i_1}, \dots, a_{d,i_d}) \mid i_1 + \cdots + i_d \le n\}$. -/
noncomputable def points {d : ℕ} (Γ : HalfGridND d) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (Finset.univ.filter fun idx : Fin d → Fin (Γ.n + 1) ↦
    (∑ i : Fin d, (idx i).val) ≤ Γ.n).image
    (fun idx ↦ WithLp.toLp 2 (fun i ↦ Γ.a i (idx i)))

/-- Point membership characterization for `PaperLib.InnerProductSpace.HalfGridND.points`. -/
lemma mem_points_iff {d : ℕ} {Γ : HalfGridND d} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ Γ.points ↔ ∃ idx : Fin d → Fin (Γ.n + 1),
      (∑ i : Fin d, (idx i).val) ≤ Γ.n ∧ p = WithLp.toLp 2 (fun i ↦ Γ.a i (idx i)) := by
  classical
  simp only [points, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- Coordinate membership criterion for `WithLp.toLp 2 (fun i ↦ Γ.a i (idx i))` in `Γ.points`. -/
@[simp] lemma toLp_mem_points_iff {d : ℕ} {Γ : HalfGridND d}
    (idx : Fin d → Fin (Γ.n + 1)) :
    WithLp.toLp 2 (fun i ↦ Γ.a i (idx i)) ∈ Γ.points ↔
      (∑ i : Fin d, (idx i).val) ≤ Γ.n := by
  rw [mem_points_iff]
  refine ⟨?_, fun h ↦ ⟨idx, h, rfl⟩⟩
  rintro ⟨idx', h', heq⟩
  have hidx : idx = idx' := funext fun i ↦ by
    have hi : Γ.a i (idx i) = Γ.a i (idx' i) := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) heq
    exact (Γ.ha i).injective hi
  rw [hidx]
  exact h'

/-- Strict positivity of `Γ.a i k` for positive coordinate index `0 < k.val`. -/
lemma a_pos {d : ℕ} {Γ : HalfGridND d} (i : Fin d) {k : Fin (Γ.n + 1)} (hk : 0 < k.val) :
    0 < Γ.a i k := by
  rw [← Γ.ha0 i]
  exact Γ.ha i hk

/-- A $d$-dimensional half-grid $\Gamma$ is **generic** if every hyperplane slice with support
$I = \mathrm{supp}(\vec{u})$ contains at most $|I|$ points of $\Gamma$. -/
def IsGeneric {d : ℕ} (Γ : HalfGridND d) : Prop :=
  ∀ (u lam : Fin d → ℝ),
    let I := Finset.univ.filter (fun idx : Fin d ↦ u idx ≠ 0)
    (Γ.points.filter (fun p ↦
      (∑ idx : Fin d, u idx * p idx) = 1 ∧ ∀ j ∉ I, p j = lam j)).card ≤ I.card

/-- Definitional unfolding of `PaperLib.InnerProductSpace.HalfGridND.IsGeneric`. -/
lemma isGeneric_def {d : ℕ} (Γ : HalfGridND d) :
    Γ.IsGeneric =
      (∀ (u lam : Fin d → ℝ),
        let I := Finset.univ.filter (fun idx : Fin d ↦ u idx ≠ 0)
        (Γ.points.filter (fun p ↦
          (∑ idx : Fin d, u idx * p idx) = 1 ∧ ∀ j ∉ I, p j = lam j)).card ≤ I.card) := by
  rfl

end HalfGridND

/-- Non-vacuity witness: there exists a $d$-dimensional half-grid of every dimension $d$ and
order $n$. -/
theorem exists_halfGridND (d n : ℕ) : ∃ Γ : HalfGridND d, Γ.n = n :=
  ⟨{ n := n
     a := fun _ i ↦ (i.val : ℝ)
     ha := fun _ _ _ hij ↦ Nat.cast_lt.mpr hij
     ha0 := fun _ ↦ by simp }, rfl⟩

/-- `PaperLib.InnerProductSpace.HalfGridND d` is nonempty for every dimension `d`. -/
instance (d : ℕ) : Nonempty (HalfGridND d) :=
  ⟨(exists_halfGridND d 0).choose⟩

end PaperLib.InnerProductSpace
