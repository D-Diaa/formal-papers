module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Planar Axis-Parallel Rectangles and Transparent Rectangle Visibility Graphs

Foundational planar geometry and graph representation theory of *transparent rectangle visibility
graphs* (TRVGs) and *intersecting transparent rectangle visibility graphs* (ITRVGs) over
non-degenerate axis-parallel rectangles `[x₁, x₂] × [y₁, y₂] ⊆ ℝ × ℝ`:

1. **Planar axis-parallel rectangles (`PaperLib.EuclideanGeometry.AxisAlignedRect`)**: coordinate
   intervals (`xIcc`, `xIoo`, `yIcc`, `yIoo`), closed and open planar sets (`closedSet`,
   `openSet`), topological interior (`interior_closedSet`), injectivity (`closedSet_injective`,
   `openSet_injective`), and axis-preserving transformations (`swapAxes`, `reflectX`, `reflectY`,
   `translate`, `shrink`).
2. **Visibility and covering**: vertical, horizontal, and orthogonal open-band visibility
   (`SeesVert`, `SeesHoriz`, `Sees`), interval covering (`CoversVert`, `CoversHoriz`), coordinate
   and line-of-sight characterizations via `interior R.closedSet`, disjointness criteria, and
   covering-visibility transfer.
3. **TRVG and ITRVG representations (`SimpleGraph`)**: closed-disjoint (`TRVGRep`, `IsTRVG`),
   interior-disjoint (`InteriorDisjointTRVGRep`) with finite uniform-shrinking equivalence
   (`isTRVG_iff_nonempty_interiorDisjointTRVGRep`), unrestricted (`ITRVGRep`, `IsITRVG`) with
   finite injective perturbation (`isITRVG_iff_exists_injective`), dihedral symmetries,
   induced-subgraph heredity, countable `⊥`/`⊤` realizations, and finite universal-vertex
   bounding-box extensions (`isTRVG_of_universal_vert`, `isTRVG_of_two_universal_verts`).

## Main declarations

* `PaperLib.EuclideanGeometry.AxisAlignedRect`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.closedSet`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.openSet`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.interior_closedSet`
* `PaperLib.EuclideanGeometry.AxisAlignedRect.swapAxes`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.reflectX`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.reflectY`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.translate`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.shrink`
* `PaperLib.EuclideanGeometry.AxisAlignedRect.SeesVert`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.SeesHoriz`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.Sees`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.CoversVert`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.CoversHoriz`
* `PaperLib.SimpleGraph.TRVGRep`, `PaperLib.SimpleGraph.IsTRVG`,
  `PaperLib.SimpleGraph.InteriorDisjointTRVGRep`,
  `PaperLib.SimpleGraph.isTRVG_iff_nonempty_interiorDisjointTRVGRep`,
  `PaperLib.SimpleGraph.ITRVGRep`, `PaperLib.SimpleGraph.IsITRVG`,
  `PaperLib.SimpleGraph.isITRVG_iff_exists_injective`
* `PaperLib.SimpleGraph.isTRVG_bot`, `PaperLib.SimpleGraph.isTRVG_top`,
  `PaperLib.SimpleGraph.isTRVG_of_universal_vert`,
  `PaperLib.SimpleGraph.isTRVG_of_two_universal_verts`

## References

* A. M. Dean and J. P. Hutchinson, *Rectangle-visibility representations of bipartite graphs*,
  Discrete Appl. Math. **75** (1997), 9–25, `doi:10.1016/s0166-218x(96)00029-7`.
* J. P. Hutchinson, T. Shermer, and A. Vince, *On representations of some thickness-two graphs*,
  Comput. Geom. **13** (1999), 161–171, `doi:10.1016/s0925-7721(99)00018-8`.
* R. Tamassia and I. G. Tollis, *A unified approach to visibility representations of planar
  graphs*, Discrete Comput. Geom. **1** (1986), 321–341, `doi:10.1007/bf02187705`.
* J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002,
  `doi:10.1007/978-1-4613-0039-7`.
* R. Diestel, *Graph Theory*, Springer, 2025, `doi:10.1007/978-3-662-70107-2`.
-/

public section

namespace PaperLib.EuclideanGeometry

/-- A non-degenerate planar axis-parallel rectangle `[x₁, x₂] × [y₁, y₂] ⊆ ℝ × ℝ` with nonempty
open interior `(x₁, x₂) × (y₁, y₂)` (`x₁ < x₂` and `y₁ < y₂`). -/
@[ext]
structure AxisAlignedRect where
  /-- Left `x`-coordinate of the rectangle. -/
  x₁ : ℝ
  /-- Right `x`-coordinate of the rectangle. -/
  x₂ : ℝ
  /-- Bottom `y`-coordinate of the rectangle. -/
  y₁ : ℝ
  /-- Top `y`-coordinate of the rectangle. -/
  y₂ : ℝ
  /-- Strict horizontal width positivity (`x₁ < x₂`). -/
  x₁_lt_x₂ : x₁ < x₂
  /-- Strict vertical height positivity (`y₁ < y₂`). -/
  y₁_lt_y₂ : y₁ < y₂

namespace AxisAlignedRect

/-- The unit square `[0, 1] × [0, 1]` as the canonical inhabitant of `AxisAlignedRect`. -/
instance instInhabited : Inhabited AxisAlignedRect :=
  ⟨⟨0, 1, 0, 1, zero_lt_one, zero_lt_one⟩⟩

/-- Weak horizontal coordinate inequality `R.x₁ ≤ R.x₂`. -/
theorem x₁_le_x₂ (R : AxisAlignedRect) : R.x₁ ≤ R.x₂ := R.x₁_lt_x₂.le

/-- Weak vertical coordinate inequality `R.y₁ ≤ R.y₂`. -/
theorem y₁_le_y₂ (R : AxisAlignedRect) : R.y₁ ≤ R.y₂ := R.y₁_lt_y₂.le

/-! ### Interval and planar set projections -/

/-- Closed horizontal projection interval `[R.x₁, R.x₂] ⊆ ℝ`. -/
@[expose] def xIcc (R : AxisAlignedRect) : Set ℝ := Set.Icc R.x₁ R.x₂

theorem xIcc_def (R : AxisAlignedRect) : R.xIcc = Set.Icc R.x₁ R.x₂ := rfl

/-- Open horizontal projection interval `(R.x₁, R.x₂) ⊆ ℝ`. -/
@[expose] def xIoo (R : AxisAlignedRect) : Set ℝ := Set.Ioo R.x₁ R.x₂

theorem xIoo_def (R : AxisAlignedRect) : R.xIoo = Set.Ioo R.x₁ R.x₂ := rfl

/-- Closed vertical projection interval `[R.y₁, R.y₂] ⊆ ℝ`. -/
@[expose] def yIcc (R : AxisAlignedRect) : Set ℝ := Set.Icc R.y₁ R.y₂

theorem yIcc_def (R : AxisAlignedRect) : R.yIcc = Set.Icc R.y₁ R.y₂ := rfl

/-- Open vertical projection interval `(R.y₁, R.y₂) ⊆ ℝ`. -/
@[expose] def yIoo (R : AxisAlignedRect) : Set ℝ := Set.Ioo R.y₁ R.y₂

theorem yIoo_def (R : AxisAlignedRect) : R.yIoo = Set.Ioo R.y₁ R.y₂ := rfl

/-- Closed planar point set `[R.x₁, R.x₂] × [R.y₁, R.y₂] ⊆ ℝ × ℝ`. -/
@[expose] def closedSet (R : AxisAlignedRect) : Set (ℝ × ℝ) := R.xIcc ×ˢ R.yIcc

theorem closedSet_def (R : AxisAlignedRect) : R.closedSet = R.xIcc ×ˢ R.yIcc := rfl

/-- Open planar interior `(R.x₁, R.x₂) × (R.y₁, R.y₂) ⊆ ℝ × ℝ`. -/
@[expose] def openSet (R : AxisAlignedRect) : Set (ℝ × ℝ) := R.xIoo ×ˢ R.yIoo

theorem openSet_def (R : AxisAlignedRect) : R.openSet = R.xIoo ×ˢ R.yIoo := rfl

@[simp, grind =] theorem mem_xIcc {R : AxisAlignedRect} {x : ℝ} :
    x ∈ R.xIcc ↔ R.x₁ ≤ x ∧ x ≤ R.x₂ := Iff.rfl

@[simp, grind =] theorem mem_xIoo {R : AxisAlignedRect} {x : ℝ} :
    x ∈ R.xIoo ↔ R.x₁ < x ∧ x < R.x₂ := Iff.rfl

@[simp, grind =] theorem mem_yIcc {R : AxisAlignedRect} {y : ℝ} :
    y ∈ R.yIcc ↔ R.y₁ ≤ y ∧ y ≤ R.y₂ := Iff.rfl

@[simp, grind =] theorem mem_yIoo {R : AxisAlignedRect} {y : ℝ} :
    y ∈ R.yIoo ↔ R.y₁ < y ∧ y < R.y₂ := Iff.rfl

@[simp, grind =] theorem mem_closedSet {R : AxisAlignedRect} {p : ℝ × ℝ} :
    p ∈ R.closedSet ↔ (R.x₁ ≤ p.1 ∧ p.1 ≤ R.x₂) ∧ (R.y₁ ≤ p.2 ∧ p.2 ≤ R.y₂) := Iff.rfl

@[simp, grind =] theorem mem_openSet {R : AxisAlignedRect} {p : ℝ × ℝ} :
    p ∈ R.openSet ↔ (R.x₁ < p.1 ∧ p.1 < R.x₂) ∧ (R.y₁ < p.2 ∧ p.2 < R.y₂) := Iff.rfl

/-- The open horizontal projection `(R.x₁, R.x₂)` of an axis-parallel rectangle is nonempty. -/
theorem nonempty_xIoo (R : AxisAlignedRect) : R.xIoo.Nonempty := Set.nonempty_Ioo.mpr R.x₁_lt_x₂

/-- The open vertical projection `(R.y₁, R.y₂)` of an axis-parallel rectangle is nonempty. -/
theorem nonempty_yIoo (R : AxisAlignedRect) : R.yIoo.Nonempty := Set.nonempty_Ioo.mpr R.y₁_lt_y₂

/-- The open planar set `(R.x₁, R.x₂) × (R.y₁, R.y₂)` of an axis-parallel rectangle is nonempty. -/
theorem nonempty_openSet (R : AxisAlignedRect) : R.openSet.Nonempty :=
  R.nonempty_xIoo.prod R.nonempty_yIoo

/-- The open planar set of an axis-parallel rectangle is contained in its closed planar set. -/
theorem openSet_subset_closedSet (R : AxisAlignedRect) : R.openSet ⊆ R.closedSet :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

/-- The closed planar set `[R.x₁, R.x₂] × [R.y₁, R.y₂]` is nonempty. -/
theorem nonempty_closedSet (R : AxisAlignedRect) : R.closedSet.Nonempty :=
  R.nonempty_openSet.mono R.openSet_subset_closedSet

/-- The topological interior of the closed rectangle `[R.x₁, R.x₂] × [R.y₁, R.y₂]` in `ℝ × ℝ`
equals the open product `(R.x₁, R.x₂) × (R.y₁, R.y₂)`. -/
@[simp] theorem interior_closedSet (R : AxisAlignedRect) : interior R.closedSet = R.openSet := by
  rw [closedSet_def, openSet_def, xIcc_def, yIcc_def, xIoo_def, yIoo_def,
    interior_prod_eq, interior_Icc, interior_Icc]

private lemma eq_of_Ioo_subset_Ioo {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁)
    (hsub : Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂) : a₂ ≤ a₁ ∧ b₁ ≤ b₂ := by
  refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
  · have hmin : a₁ < min b₁ a₂ := lt_min h₁ (not_le.mp h)
    have hx : (a₁ + min b₁ a₂) / 2 ∈ Set.Ioo a₁ b₁ := ⟨by linarith, by linarith [min_le_left b₁ a₂]⟩
    linarith [(Set.mem_Ioo.mp (hsub hx)).1, min_le_right b₁ a₂]
  · have hmax : max a₁ b₂ < b₁ := max_lt h₁ (not_le.mp h)
    have hx : (max a₁ b₂ + b₁) / 2 ∈ Set.Ioo a₁ b₁ := ⟨by linarith [le_max_left a₁ b₂], by linarith⟩
    linarith [(Set.mem_Ioo.mp (hsub hx)).2, le_max_right a₁ b₂]

/-- An axis-parallel rectangle is uniquely determined by its open planar set `openSet`. -/
theorem openSet_injective : Function.Injective AxisAlignedRect.openSet := by
  intro R₁ R₂ h
  obtain ⟨⟨x₀, y₀⟩, hp₁⟩ := R₁.nonempty_openSet
  have hp₂ : (x₀, y₀) ∈ R₂.openSet := h ▸ hp₁
  have hmem : ∀ x y : ℝ, (x, y) ∈ R₁.openSet ↔ (x, y) ∈ R₂.openSet := fun x y ↦ by rw [h]
  simp only [mem_openSet] at hp₁ hp₂ hmem
  have hx12 : R₁.xIoo ⊆ R₂.xIoo := fun x hx ↦
    mem_xIoo.mpr ((hmem x y₀).mp ⟨mem_xIoo.mp hx, hp₁.2⟩).1
  have hx21 : R₂.xIoo ⊆ R₁.xIoo := fun x hx ↦
    mem_xIoo.mpr ((hmem x y₀).mpr ⟨mem_xIoo.mp hx, hp₂.2⟩).1
  have hy12 : R₁.yIoo ⊆ R₂.yIoo := fun y hy ↦
    mem_yIoo.mpr ((hmem x₀ y).mp ⟨hp₁.1, mem_yIoo.mp hy⟩).2
  have hy21 : R₂.yIoo ⊆ R₁.yIoo := fun y hy ↦
    mem_yIoo.mpr ((hmem x₀ y).mpr ⟨hp₂.1, mem_yIoo.mp hy⟩).2
  obtain ⟨hxa, hxb⟩ := eq_of_Ioo_subset_Ioo R₁.x₁_lt_x₂ hx12
  obtain ⟨hxc, hxd⟩ := eq_of_Ioo_subset_Ioo R₂.x₁_lt_x₂ hx21
  obtain ⟨hya, hyb⟩ := eq_of_Ioo_subset_Ioo R₁.y₁_lt_y₂ hy12
  obtain ⟨hyc, hyd⟩ := eq_of_Ioo_subset_Ioo R₂.y₁_lt_y₂ hy21
  ext <;> linarith

/-- An axis-parallel rectangle is uniquely determined by its closed planar set `closedSet`. -/
theorem closedSet_injective : Function.Injective AxisAlignedRect.closedSet :=
  fun _ _ h ↦ openSet_injective (by rw [← interior_closedSet, h, interior_closedSet])

/-! ### Axis-preserving planar transformations -/

/-- Coordinate-swapped rectangle `[R.y₁, R.y₂] × [R.x₁, R.x₂]` across the diagonal `y = x`. -/
@[expose] def swapAxes (R : AxisAlignedRect) : AxisAlignedRect :=
  ⟨R.y₁, R.y₂, R.x₁, R.x₂, R.y₁_lt_y₂, R.x₁_lt_x₂⟩

theorem swapAxes_def (R : AxisAlignedRect) :
    R.swapAxes = ⟨R.y₁, R.y₂, R.x₁, R.x₂, R.y₁_lt_y₂, R.x₁_lt_x₂⟩ := rfl

@[simp, grind =] theorem swapAxes_x₁ (R : AxisAlignedRect) : R.swapAxes.x₁ = R.y₁ := rfl

@[simp, grind =] theorem swapAxes_x₂ (R : AxisAlignedRect) : R.swapAxes.x₂ = R.y₂ := rfl

@[simp, grind =] theorem swapAxes_y₁ (R : AxisAlignedRect) : R.swapAxes.y₁ = R.x₁ := rfl

@[simp, grind =] theorem swapAxes_y₂ (R : AxisAlignedRect) : R.swapAxes.y₂ = R.x₂ := rfl

@[simp] theorem swapAxes_swapAxes (R : AxisAlignedRect) : R.swapAxes.swapAxes = R := rfl

/-- Horizontal reflection `[-R.x₂, -R.x₁] × [R.y₁, R.y₂]` across the `y`-axis. -/
@[expose] def reflectX (R : AxisAlignedRect) : AxisAlignedRect :=
  ⟨-R.x₂, -R.x₁, R.y₁, R.y₂, neg_lt_neg R.x₁_lt_x₂, R.y₁_lt_y₂⟩

theorem reflectX_def (R : AxisAlignedRect) :
    R.reflectX = ⟨-R.x₂, -R.x₁, R.y₁, R.y₂, neg_lt_neg R.x₁_lt_x₂, R.y₁_lt_y₂⟩ := rfl

@[simp, grind =] theorem reflectX_x₁ (R : AxisAlignedRect) : R.reflectX.x₁ = -R.x₂ := rfl

@[simp, grind =] theorem reflectX_x₂ (R : AxisAlignedRect) : R.reflectX.x₂ = -R.x₁ := rfl

@[simp, grind =] theorem reflectX_y₁ (R : AxisAlignedRect) : R.reflectX.y₁ = R.y₁ := rfl

@[simp, grind =] theorem reflectX_y₂ (R : AxisAlignedRect) : R.reflectX.y₂ = R.y₂ := rfl

@[simp] theorem reflectX_reflectX (R : AxisAlignedRect) : R.reflectX.reflectX = R := by ext <;> simp

/-- Vertical reflection `[R.x₁, R.x₂] × [-R.y₂, -R.y₁]` across the `x`-axis. -/
@[expose] def reflectY (R : AxisAlignedRect) : AxisAlignedRect :=
  ⟨R.x₁, R.x₂, -R.y₂, -R.y₁, R.x₁_lt_x₂, neg_lt_neg R.y₁_lt_y₂⟩

theorem reflectY_def (R : AxisAlignedRect) :
    R.reflectY = ⟨R.x₁, R.x₂, -R.y₂, -R.y₁, R.x₁_lt_x₂, neg_lt_neg R.y₁_lt_y₂⟩ := rfl

@[simp, grind =] theorem reflectY_x₁ (R : AxisAlignedRect) : R.reflectY.x₁ = R.x₁ := rfl

@[simp, grind =] theorem reflectY_x₂ (R : AxisAlignedRect) : R.reflectY.x₂ = R.x₂ := rfl

@[simp, grind =] theorem reflectY_y₁ (R : AxisAlignedRect) : R.reflectY.y₁ = -R.y₂ := rfl

@[simp, grind =] theorem reflectY_y₂ (R : AxisAlignedRect) : R.reflectY.y₂ = -R.y₁ := rfl

@[simp] theorem reflectY_reflectY (R : AxisAlignedRect) : R.reflectY.reflectY = R := by ext <;> simp

/-- Planar translation `[R.x₁ + dx, R.x₂ + dx] × [R.y₁ + dy, R.y₂ + dy]` by `(dx, dy)`. -/
@[expose] def translate (dx dy : ℝ) (R : AxisAlignedRect) : AxisAlignedRect :=
  ⟨R.x₁ + dx, R.x₂ + dx, R.y₁ + dy, R.y₂ + dy, by linarith [R.x₁_lt_x₂], by linarith [R.y₁_lt_y₂]⟩

theorem translate_def (dx dy : ℝ) (R : AxisAlignedRect) :
    R.translate dx dy = ⟨R.x₁ + dx, R.x₂ + dx, R.y₁ + dy, R.y₂ + dy,
      by linarith [R.x₁_lt_x₂], by linarith [R.y₁_lt_y₂]⟩ := rfl

@[simp, grind =] theorem translate_x₁ (dx dy : ℝ) (R : AxisAlignedRect) :
    (R.translate dx dy).x₁ = R.x₁ + dx := rfl

@[simp, grind =] theorem translate_x₂ (dx dy : ℝ) (R : AxisAlignedRect) :
    (R.translate dx dy).x₂ = R.x₂ + dx := rfl

@[simp, grind =] theorem translate_y₁ (dx dy : ℝ) (R : AxisAlignedRect) :
    (R.translate dx dy).y₁ = R.y₁ + dy := rfl

@[simp, grind =] theorem translate_y₂ (dx dy : ℝ) (R : AxisAlignedRect) :
    (R.translate dx dy).y₂ = R.y₂ + dy := rfl

/-- Uniform inward boundary contraction `[R.x₁ + ε, R.x₂ - ε] × [R.y₁ + ε, R.y₂ - ε]`. -/
@[expose] def shrink (R : AxisAlignedRect) (ε : ℝ)
    (hx : 2 * ε < R.x₂ - R.x₁) (hy : 2 * ε < R.y₂ - R.y₁) : AxisAlignedRect :=
  ⟨R.x₁ + ε, R.x₂ - ε, R.y₁ + ε, R.y₂ - ε, by linarith, by linarith⟩

theorem shrink_def (R : AxisAlignedRect) (ε : ℝ)
    (hx : 2 * ε < R.x₂ - R.x₁) (hy : 2 * ε < R.y₂ - R.y₁) :
    R.shrink ε hx hy = ⟨R.x₁ + ε, R.x₂ - ε, R.y₁ + ε, R.y₂ - ε, by linarith, by linarith⟩ := rfl

@[simp, grind =] theorem shrink_x₁ (R : AxisAlignedRect) (ε : ℝ)
    (hx : 2 * ε < R.x₂ - R.x₁) (hy : 2 * ε < R.y₂ - R.y₁) : (R.shrink ε hx hy).x₁ = R.x₁ + ε := rfl

@[simp, grind =] theorem shrink_x₂ (R : AxisAlignedRect) (ε : ℝ)
    (hx : 2 * ε < R.x₂ - R.x₁) (hy : 2 * ε < R.y₂ - R.y₁) : (R.shrink ε hx hy).x₂ = R.x₂ - ε := rfl

@[simp, grind =] theorem shrink_y₁ (R : AxisAlignedRect) (ε : ℝ)
    (hx : 2 * ε < R.x₂ - R.x₁) (hy : 2 * ε < R.y₂ - R.y₁) : (R.shrink ε hx hy).y₁ = R.y₁ + ε := rfl

@[simp, grind =] theorem shrink_y₂ (R : AxisAlignedRect) (ε : ℝ)
    (hx : 2 * ε < R.x₂ - R.x₁) (hy : 2 * ε < R.y₂ - R.y₁) : (R.shrink ε hx hy).y₂ = R.y₂ - ε := rfl

/-! ### Visibility and covering predicates -/

/-- Vertical open-band visibility between `R₁` and `R₂`: their open horizontal projections
`(R₁.x₁, R₁.x₂)` and `(R₂.x₁, R₂.x₂)` overlap. -/
@[expose] def SeesVert (R₁ R₂ : AxisAlignedRect) : Prop := (R₁.xIoo ∩ R₂.xIoo).Nonempty

theorem seesVert_def (R₁ R₂ : AxisAlignedRect) :
    R₁.SeesVert R₂ ↔ (R₁.xIoo ∩ R₂.xIoo).Nonempty := Iff.rfl

/-- Horizontal open-band visibility between `R₁` and `R₂`: their open vertical projections
`(R₁.y₁, R₁.y₂)` and `(R₂.y₁, R₂.y₂)` overlap. -/
@[expose] def SeesHoriz (R₁ R₂ : AxisAlignedRect) : Prop := (R₁.yIoo ∩ R₂.yIoo).Nonempty

theorem seesHoriz_def (R₁ R₂ : AxisAlignedRect) :
    R₁.SeesHoriz R₂ ↔ (R₁.yIoo ∩ R₂.yIoo).Nonempty := Iff.rfl

/-- Transparent orthogonal visibility between `R₁` and `R₂`: vertical or horizontal open-band
visibility holds. -/
@[expose] def Sees (R₁ R₂ : AxisAlignedRect) : Prop := R₁.SeesVert R₂ ∨ R₁.SeesHoriz R₂

theorem sees_def (R₁ R₂ : AxisAlignedRect) :
    R₁.Sees R₂ ↔ R₁.SeesVert R₂ ∨ R₁.SeesHoriz R₂ := Iff.rfl

/-- `R₁` is entirely vertically covered by `R₂` (`(R₁.x₁, R₁.x₂) ⊆ (R₂.x₁, R₂.x₂)`). -/
@[expose] def CoversVert (R₁ R₂ : AxisAlignedRect) : Prop := R₁.xIoo ⊆ R₂.xIoo

theorem coversVert_def (R₁ R₂ : AxisAlignedRect) : R₁.CoversVert R₂ ↔ R₁.xIoo ⊆ R₂.xIoo := Iff.rfl

/-- `R₁` is entirely horizontally covered by `R₂` (`(R₁.y₁, R₁.y₂) ⊆ (R₂.y₁, R₂.y₂)`). -/
@[expose] def CoversHoriz (R₁ R₂ : AxisAlignedRect) : Prop := R₁.yIoo ⊆ R₂.yIoo

theorem coversHoriz_def (R₁ R₂ : AxisAlignedRect) : R₁.CoversHoriz R₂ ↔ R₁.yIoo ⊆ R₂.yIoo := Iff.rfl

/-- Coordinate characterization of vertical visibility via `max R₁.x₁ R₂.x₁ < min R₁.x₂ R₂.x₂`. -/
@[simp, grind =] theorem seesVert_iff_max_lt_min {R₁ R₂ : AxisAlignedRect} :
    R₁.SeesVert R₂ ↔ max R₁.x₁ R₂.x₁ < min R₁.x₂ R₂.x₂ := by
  rw [seesVert_def, xIoo_def, xIoo_def, Set.Ioo_inter_Ioo, Set.nonempty_Ioo]

/-- Coordinate characterization of horizontal visibility via `max R₁.y₁ R₂.y₁ < min R₁.y₂ R₂.y₂`. -/
@[simp, grind =] theorem seesHoriz_iff_max_lt_min {R₁ R₂ : AxisAlignedRect} :
    R₁.SeesHoriz R₂ ↔ max R₁.y₁ R₂.y₁ < min R₁.y₂ R₂.y₂ := by
  rw [seesHoriz_def, yIoo_def, yIoo_def, Set.Ioo_inter_Ioo, Set.nonempty_Ioo]

/-- Vertical visibility holds iff some vertical line `x = x₀` pierces the topological interiors
of both `R₁.closedSet` and `R₂.closedSet`. -/
theorem seesVert_iff_exists_line {R₁ R₂ : AxisAlignedRect} :
    R₁.SeesVert R₂ ↔ ∃ x₀ : ℝ, (∃ y₁, (x₀, y₁) ∈ interior R₁.closedSet) ∧
      (∃ y₂, (x₀, y₂) ∈ interior R₂.closedSet) := by
  simp only [seesVert_def, interior_closedSet, mem_openSet]
  refine ⟨fun ⟨x₀, hx₁, hx₂⟩ ↦ ?_, fun ⟨x₀, ⟨_, hx₁, _⟩, ⟨_, hx₂, _⟩⟩ ↦ ⟨x₀, hx₁, hx₂⟩⟩
  obtain ⟨y₁, hy₁⟩ := R₁.nonempty_yIoo; obtain ⟨y₂, hy₂⟩ := R₂.nonempty_yIoo
  exact ⟨x₀, ⟨y₁, hx₁, hy₁⟩, ⟨y₂, hx₂, hy₂⟩⟩

/-- Horizontal visibility holds iff some horizontal line `y = y₀` pierces the topological
interiors of both `R₁.closedSet` and `R₂.closedSet`. -/
theorem seesHoriz_iff_exists_line {R₁ R₂ : AxisAlignedRect} :
    R₁.SeesHoriz R₂ ↔ ∃ y₀ : ℝ, (∃ x₁, (x₁, y₀) ∈ interior R₁.closedSet) ∧
      (∃ x₂, (x₂, y₀) ∈ interior R₂.closedSet) := by
  simp only [seesHoriz_def, interior_closedSet, mem_openSet]
  refine ⟨fun ⟨y₀, hy₁, hy₂⟩ ↦ ?_, fun ⟨y₀, ⟨_, _, hy₁⟩, ⟨_, _, hy₂⟩⟩ ↦ ⟨y₀, hy₁, hy₂⟩⟩
  obtain ⟨x₁, hx₁⟩ := R₁.nonempty_xIoo; obtain ⟨x₂, hx₂⟩ := R₂.nonempty_xIoo
  exact ⟨y₀, ⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩

/-- Coordinate characterization of vertical covering: `R₂.x₁ ≤ R₁.x₁ ∧ R₁.x₂ ≤ R₂.x₂`. -/
theorem coversVert_iff_coords {R₁ R₂ : AxisAlignedRect} :
    R₁.CoversVert R₂ ↔ R₂.x₁ ≤ R₁.x₁ ∧ R₁.x₂ ≤ R₂.x₂ :=
  ⟨eq_of_Ioo_subset_Ioo R₁.x₁_lt_x₂, fun ⟨h₁, h₂⟩ ↦ Set.Ioo_subset_Ioo h₁ h₂⟩

/-- Coordinate characterization of horizontal covering: `R₂.y₁ ≤ R₁.y₁ ∧ R₁.y₂ ≤ R₂.y₂`. -/
theorem coversHoriz_iff_coords {R₁ R₂ : AxisAlignedRect} :
    R₁.CoversHoriz R₂ ↔ R₂.y₁ ≤ R₁.y₁ ∧ R₁.y₂ ≤ R₂.y₂ :=
  ⟨eq_of_Ioo_subset_Ioo R₁.y₁_lt_y₂, fun ⟨h₁, h₂⟩ ↦ Set.Ioo_subset_Ioo h₁ h₂⟩

/-- Line-of-sight characterization of vertical covering: every vertical line `x = x₀` piercing
`interior R₁.closedSet` also pierces `interior R₂.closedSet`. -/
theorem coversVert_iff_forall_line {R₁ R₂ : AxisAlignedRect} :
    R₁.CoversVert R₂ ↔ ∀ x₀ : ℝ, (∃ y₁, (x₀, y₁) ∈ interior R₁.closedSet) →
      ∃ y₂, (x₀, y₂) ∈ interior R₂.closedSet := by
  simp only [coversVert_def, interior_closedSet, mem_openSet]
  refine ⟨fun h x₀ ⟨_, hx₁, _⟩ ↦ ?_, fun h x₀ hx₀ ↦ ?_⟩
  · obtain ⟨y₂, hy₂⟩ := R₂.nonempty_yIoo; exact ⟨y₂, h hx₁, hy₂⟩
  · obtain ⟨y₁, hy₁⟩ := R₁.nonempty_yIoo; exact (h x₀ ⟨y₁, hx₀, hy₁⟩).choose_spec.1

/-- Line-of-sight characterization of horizontal covering: every horizontal line `y = y₀`
piercing `interior R₁.closedSet` also pierces `interior R₂.closedSet`. -/
theorem coversHoriz_iff_forall_line {R₁ R₂ : AxisAlignedRect} :
    R₁.CoversHoriz R₂ ↔ ∀ y₀ : ℝ, (∃ x₁, (x₁, y₀) ∈ interior R₁.closedSet) →
      ∃ x₂, (x₂, y₀) ∈ interior R₂.closedSet := by
  simp only [coversHoriz_def, interior_closedSet, mem_openSet]
  refine ⟨fun h y₀ ⟨_, _, hy₁⟩ ↦ ?_, fun h y₀ hy₀ ↦ ?_⟩
  · obtain ⟨x₂, hx₂⟩ := R₂.nonempty_xIoo; exact ⟨x₂, hx₂, h hy₁⟩
  · obtain ⟨x₁, hx₁⟩ := R₁.nonempty_xIoo; exact (h y₀ ⟨x₁, hx₁, hy₀⟩).choose_spec.2

/-! ### Symmetry, reflexivity, disjointness, and covering-visibility transfer -/

/-- Vertical visibility is symmetric. -/
theorem SeesVert.symm {R₁ R₂ : AxisAlignedRect} (h : R₁.SeesVert R₂) : R₂.SeesVert R₁ := by
  rwa [seesVert_def, Set.inter_comm]

/-- Commutativity of vertical visibility. -/
theorem seesVert_comm {R₁ R₂ : AxisAlignedRect} : R₁.SeesVert R₂ ↔ R₂.SeesVert R₁ :=
  ⟨SeesVert.symm, SeesVert.symm⟩

/-- Every axis-parallel rectangle sees itself vertically. -/
theorem seesVert_self (R : AxisAlignedRect) : R.SeesVert R := by simp [R.x₁_lt_x₂]

/-- Horizontal visibility is symmetric. -/
theorem SeesHoriz.symm {R₁ R₂ : AxisAlignedRect} (h : R₁.SeesHoriz R₂) : R₂.SeesHoriz R₁ := by
  rwa [seesHoriz_def, Set.inter_comm]

/-- Commutativity of horizontal visibility. -/
theorem seesHoriz_comm {R₁ R₂ : AxisAlignedRect} : R₁.SeesHoriz R₂ ↔ R₂.SeesHoriz R₁ :=
  ⟨SeesHoriz.symm, SeesHoriz.symm⟩

/-- Every axis-parallel rectangle sees itself horizontally. -/
theorem seesHoriz_self (R : AxisAlignedRect) : R.SeesHoriz R := by simp [R.y₁_lt_y₂]

/-- Orthogonal visibility is symmetric. -/
theorem Sees.symm {R₁ R₂ : AxisAlignedRect} (h : R₁.Sees R₂) : R₂.Sees R₁ :=
  h.elim (fun hv ↦ Or.inl hv.symm) (fun hh ↦ Or.inr hh.symm)

/-- Commutativity of orthogonal visibility. -/
theorem sees_comm {R₁ R₂ : AxisAlignedRect} : R₁.Sees R₂ ↔ R₂.Sees R₁ := ⟨Sees.symm, Sees.symm⟩

/-- Every axis-parallel rectangle sees itself. -/
@[simp] theorem sees_self (R : AxisAlignedRect) : R.Sees R := Or.inl R.seesVert_self

/-- Negation of vertical visibility in coordinates: one rectangle lies weakly to the left of the
other (`R₁.x₂ ≤ R₂.x₁ ∨ R₂.x₂ ≤ R₁.x₁`). -/
theorem not_seesVert_iff {R₁ R₂ : AxisAlignedRect} :
    ¬ R₁.SeesVert R₂ ↔ R₁.x₂ ≤ R₂.x₁ ∨ R₂.x₂ ≤ R₁.x₁ := by
  rw [seesVert_iff_max_lt_min, not_lt, min_le_iff, le_max_iff, le_max_iff]
  have h₁ := R₁.x₁_lt_x₂; have h₂ := R₂.x₁_lt_x₂
  refine ⟨?_, fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr h)) (fun h ↦ Or.inr (Or.inl h))⟩
  rintro ((h | h) | (h | h)) <;> [linarith; exact Or.inl h; exact Or.inr h; linarith]

/-- Negation of horizontal visibility in coordinates: one rectangle lies weakly below the other
(`R₁.y₂ ≤ R₂.y₁ ∨ R₂.y₂ ≤ R₁.y₁`). -/
theorem not_seesHoriz_iff {R₁ R₂ : AxisAlignedRect} :
    ¬ R₁.SeesHoriz R₂ ↔ R₁.y₂ ≤ R₂.y₁ ∨ R₂.y₂ ≤ R₁.y₁ := by
  rw [seesHoriz_iff_max_lt_min, not_lt, min_le_iff, le_max_iff, le_max_iff]
  have h₁ := R₁.y₁_lt_y₂; have h₂ := R₂.y₁_lt_y₂
  refine ⟨?_, fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr h)) (fun h ↦ Or.inr (Or.inl h))⟩
  rintro ((h | h) | (h | h)) <;> [linarith; exact Or.inl h; exact Or.inr h; linarith]

/-- Two open rectangles are disjoint iff they fail to see each other either vertically or
horizontally. -/
theorem disjoint_openSet_iff {R₁ R₂ : AxisAlignedRect} :
    Disjoint R₁.openSet R₂.openSet ↔ ¬ R₁.SeesVert R₂ ∨ ¬ R₁.SeesHoriz R₂ := by
  rw [Set.disjoint_iff, openSet_def, openSet_def, seesVert_def, seesHoriz_def]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hboth; obtain ⟨⟨x, hx₁, hx₂⟩, ⟨y, hy₁, hy₂⟩⟩ := hboth
    exact @h (x, y) ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩
  · rintro (hv | hh) ⟨x, y⟩ ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩
    · exact hv ⟨x, hx₁, hx₂⟩
    · exact hh ⟨y, hy₁, hy₂⟩

/-- Interior-disjoint rectangles cannot see each other both vertically and horizontally. -/
theorem not_seesVert_and_seesHoriz_of_disjoint_openSet {R₁ R₂ : AxisAlignedRect}
    (h : Disjoint R₁.openSet R₂.openSet) : ¬ (R₁.SeesVert R₂ ∧ R₁.SeesHoriz R₂) :=
  not_and_or.mpr (disjoint_openSet_iff.mp h)

/-- Closed-disjoint rectangles cannot see each other both vertically and horizontally. -/
theorem not_seesVert_and_seesHoriz_of_disjoint_closedSet {R₁ R₂ : AxisAlignedRect}
    (h : Disjoint R₁.closedSet R₂.closedSet) : ¬ (R₁.SeesVert R₂ ∧ R₁.SeesHoriz R₂) :=
  not_seesVert_and_seesHoriz_of_disjoint_openSet
    (h.mono R₁.openSet_subset_closedSet R₂.openSet_subset_closedSet)

/-- Two closed rectangles are disjoint iff they are strictly separated in `x` or strictly
separated in `y`. -/
theorem disjoint_closedSet_iff {R₁ R₂ : AxisAlignedRect} :
    Disjoint R₁.closedSet R₂.closedSet ↔
      R₁.x₂ < R₂.x₁ ∨ R₂.x₂ < R₁.x₁ ∨ R₁.y₂ < R₂.y₁ ∨ R₂.y₂ < R₁.y₁ := by
  rw [Set.disjoint_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hsep; obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := hsep
    refine h (a := (max R₁.x₁ R₂.x₁, max R₁.y₁ R₂.y₁)) ?_
    simp only [Set.mem_inter_iff, mem_closedSet, max_le_iff]
    exact ⟨⟨⟨le_max_left _ _, R₁.x₁_le_x₂, hx₁⟩, ⟨le_max_left _ _, R₁.y₁_le_y₂, hy₁⟩⟩,
      ⟨⟨le_max_right _ _, hx₂, R₂.x₁_le_x₂⟩, ⟨le_max_right _ _, hy₂, R₂.y₁_le_y₂⟩⟩⟩
  · rintro (hx | hx | hy | hy) ⟨x, y⟩ ⟨h₁, h₂⟩ <;>
      simp only [mem_closedSet] at h₁ h₂ <;> linarith

/-- If `R₁` is vertically covered by `R₂`, then `R₁` sees `R₂` vertically. -/
theorem CoversVert.seesVert {R₁ R₂ : AxisAlignedRect} (h : R₁.CoversVert R₂) : R₁.SeesVert R₂ :=
  R₁.nonempty_xIoo.mono (Set.subset_inter Set.Subset.rfl h)

/-- If `R₁` is vertically covered by `R₂`, any rectangle `R₃` seeing `R₁` vertically also sees
`R₂` vertically. -/
theorem CoversVert.seesVert_of_left {R₁ R₂ R₃ : AxisAlignedRect}
    (hcov : R₁.CoversVert R₂) (hsee : R₃.SeesVert R₁) : R₃.SeesVert R₂ :=
  hsee.mono (Set.inter_subset_inter_right _ hcov)

/-- If `R₁` is horizontally covered by `R₂`, then `R₁` sees `R₂` horizontally. -/
theorem CoversHoriz.seesHoriz {R₁ R₂ : AxisAlignedRect} (h : R₁.CoversHoriz R₂) :
    R₁.SeesHoriz R₂ := R₁.nonempty_yIoo.mono (Set.subset_inter Set.Subset.rfl h)

/-- If `R₁` is horizontally covered by `R₂`, any rectangle `R₃` seeing `R₁` horizontally also
sees `R₂` horizontally. -/
theorem CoversHoriz.seesHoriz_of_left {R₁ R₂ R₃ : AxisAlignedRect}
    (hcov : R₁.CoversHoriz R₂) (hsee : R₃.SeesHoriz R₁) : R₃.SeesHoriz R₂ :=
  hsee.mono (Set.inter_subset_inter_right _ hcov)

/-! ### Transformation invariance of visibility, covering, and disjointness -/

theorem seesVert_swapAxes {R₁ R₂ : AxisAlignedRect} :
    R₁.swapAxes.SeesVert R₂.swapAxes ↔ R₁.SeesHoriz R₂ := by simp

theorem seesHoriz_swapAxes {R₁ R₂ : AxisAlignedRect} :
    R₁.swapAxes.SeesHoriz R₂.swapAxes ↔ R₁.SeesVert R₂ := by simp

@[simp] theorem sees_swapAxes {R₁ R₂ : AxisAlignedRect} :
    R₁.swapAxes.Sees R₂.swapAxes ↔ R₁.Sees R₂ := by
  rw [sees_def, sees_def, seesVert_swapAxes, seesHoriz_swapAxes, or_comm]

@[simp] theorem coversVert_swapAxes {R₁ R₂ : AxisAlignedRect} :
    R₁.swapAxes.CoversVert R₂.swapAxes ↔ R₁.CoversHoriz R₂ := Iff.rfl

@[simp] theorem coversHoriz_swapAxes {R₁ R₂ : AxisAlignedRect} :
    R₁.swapAxes.CoversHoriz R₂.swapAxes ↔ R₁.CoversVert R₂ := Iff.rfl

@[simp] theorem disjoint_closedSet_swapAxes {R₁ R₂ : AxisAlignedRect} :
    Disjoint R₁.swapAxes.closedSet R₂.swapAxes.closedSet ↔ Disjoint R₁.closedSet R₂.closedSet := by
  simp only [disjoint_closedSet_iff, swapAxes_x₁, swapAxes_x₂, swapAxes_y₁, swapAxes_y₂]; tauto

@[simp] theorem disjoint_openSet_swapAxes {R₁ R₂ : AxisAlignedRect} :
    Disjoint R₁.swapAxes.openSet R₂.swapAxes.openSet ↔ Disjoint R₁.openSet R₂.openSet := by
  rw [disjoint_openSet_iff, disjoint_openSet_iff, seesVert_swapAxes, seesHoriz_swapAxes, or_comm]

theorem seesVert_reflectX {R₁ R₂ : AxisAlignedRect} :
    R₁.reflectX.SeesVert R₂.reflectX ↔ R₁.SeesVert R₂ := by
  rw [← not_iff_not, not_seesVert_iff, not_seesVert_iff]
  simp only [reflectX_x₁, reflectX_x₂, neg_le_neg_iff]; exact or_comm

theorem seesHoriz_reflectX {R₁ R₂ : AxisAlignedRect} :
    R₁.reflectX.SeesHoriz R₂.reflectX ↔ R₁.SeesHoriz R₂ := Iff.rfl

@[simp] theorem sees_reflectX {R₁ R₂ : AxisAlignedRect} :
    R₁.reflectX.Sees R₂.reflectX ↔ R₁.Sees R₂ := by
  rw [sees_def, sees_def, seesVert_reflectX, seesHoriz_reflectX]

@[simp] theorem coversVert_reflectX {R₁ R₂ : AxisAlignedRect} :
    R₁.reflectX.CoversVert R₂.reflectX ↔ R₁.CoversVert R₂ := by
  simp only [coversVert_iff_coords, reflectX_x₁, reflectX_x₂, neg_le_neg_iff]; exact and_comm

@[simp] theorem coversHoriz_reflectX {R₁ R₂ : AxisAlignedRect} :
    R₁.reflectX.CoversHoriz R₂.reflectX ↔ R₁.CoversHoriz R₂ := Iff.rfl

@[simp] theorem disjoint_closedSet_reflectX {R₁ R₂ : AxisAlignedRect} :
    Disjoint R₁.reflectX.closedSet R₂.reflectX.closedSet ↔ Disjoint R₁.closedSet R₂.closedSet := by
  simp only [disjoint_closedSet_iff, reflectX_x₁, reflectX_x₂, reflectX_y₁, reflectX_y₂,
    neg_lt_neg_iff]; tauto

@[simp] theorem disjoint_openSet_reflectX {R₁ R₂ : AxisAlignedRect} :
    Disjoint R₁.reflectX.openSet R₂.reflectX.openSet ↔ Disjoint R₁.openSet R₂.openSet := by
  rw [disjoint_openSet_iff, disjoint_openSet_iff, seesVert_reflectX, seesHoriz_reflectX]

theorem seesVert_reflectY {R₁ R₂ : AxisAlignedRect} :
    R₁.reflectY.SeesVert R₂.reflectY ↔ R₁.SeesVert R₂ := Iff.rfl

theorem seesHoriz_reflectY {R₁ R₂ : AxisAlignedRect} :
    R₁.reflectY.SeesHoriz R₂.reflectY ↔ R₁.SeesHoriz R₂ := by
  rw [← not_iff_not, not_seesHoriz_iff, not_seesHoriz_iff]
  simp only [reflectY_y₁, reflectY_y₂, neg_le_neg_iff]; exact or_comm

@[simp] theorem sees_reflectY {R₁ R₂ : AxisAlignedRect} :
    R₁.reflectY.Sees R₂.reflectY ↔ R₁.Sees R₂ := by
  rw [sees_def, sees_def, seesVert_reflectY, seesHoriz_reflectY]

@[simp] theorem coversVert_reflectY {R₁ R₂ : AxisAlignedRect} :
    R₁.reflectY.CoversVert R₂.reflectY ↔ R₁.CoversVert R₂ := Iff.rfl

@[simp] theorem coversHoriz_reflectY {R₁ R₂ : AxisAlignedRect} :
    R₁.reflectY.CoversHoriz R₂.reflectY ↔ R₁.CoversHoriz R₂ := by
  simp only [coversHoriz_iff_coords, reflectY_y₁, reflectY_y₂, neg_le_neg_iff]; exact and_comm

@[simp] theorem disjoint_closedSet_reflectY {R₁ R₂ : AxisAlignedRect} :
    Disjoint R₁.reflectY.closedSet R₂.reflectY.closedSet ↔ Disjoint R₁.closedSet R₂.closedSet := by
  simp only [disjoint_closedSet_iff, reflectY_x₁, reflectY_x₂, reflectY_y₁, reflectY_y₂,
    neg_lt_neg_iff]; tauto

@[simp] theorem disjoint_openSet_reflectY {R₁ R₂ : AxisAlignedRect} :
    Disjoint R₁.reflectY.openSet R₂.reflectY.openSet ↔ Disjoint R₁.openSet R₂.openSet := by
  rw [disjoint_openSet_iff, disjoint_openSet_iff, seesVert_reflectY, seesHoriz_reflectY]

theorem seesVert_translate {dx dy : ℝ} {R₁ R₂ : AxisAlignedRect} :
    (R₁.translate dx dy).SeesVert (R₂.translate dx dy) ↔ R₁.SeesVert R₂ := by
  rw [← not_iff_not, not_seesVert_iff, not_seesVert_iff]; simp

theorem seesHoriz_translate {dx dy : ℝ} {R₁ R₂ : AxisAlignedRect} :
    (R₁.translate dx dy).SeesHoriz (R₂.translate dx dy) ↔ R₁.SeesHoriz R₂ := by
  rw [← not_iff_not, not_seesHoriz_iff, not_seesHoriz_iff]; simp

@[simp] theorem sees_translate {dx dy : ℝ} {R₁ R₂ : AxisAlignedRect} :
    (R₁.translate dx dy).Sees (R₂.translate dx dy) ↔ R₁.Sees R₂ := by
  rw [sees_def, sees_def, seesVert_translate, seesHoriz_translate]

@[simp] theorem coversVert_translate {dx dy : ℝ} {R₁ R₂ : AxisAlignedRect} :
    (R₁.translate dx dy).CoversVert (R₂.translate dx dy) ↔ R₁.CoversVert R₂ := by
  simp [coversVert_iff_coords]

@[simp] theorem coversHoriz_translate {dx dy : ℝ} {R₁ R₂ : AxisAlignedRect} :
    (R₁.translate dx dy).CoversHoriz (R₂.translate dx dy) ↔ R₁.CoversHoriz R₂ := by
  simp [coversHoriz_iff_coords]

@[simp] theorem disjoint_closedSet_translate {dx dy : ℝ} {R₁ R₂ : AxisAlignedRect} :
    Disjoint (R₁.translate dx dy).closedSet (R₂.translate dx dy).closedSet ↔
      Disjoint R₁.closedSet R₂.closedSet := by simp [disjoint_closedSet_iff]

@[simp] theorem disjoint_openSet_translate {dx dy : ℝ} {R₁ R₂ : AxisAlignedRect} :
    Disjoint (R₁.translate dx dy).openSet (R₂.translate dx dy).openSet ↔
      Disjoint R₁.openSet R₂.openSet := by
  rw [disjoint_openSet_iff, disjoint_openSet_iff, seesVert_translate, seesHoriz_translate]

end AxisAlignedRect

end PaperLib.EuclideanGeometry

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.EuclideanGeometry

/-! ### TRVG and ITRVG representations -/

/-- A closed-disjoint transparent rectangle visibility graph (TRVG) representation of `G`: assigns
each vertex `v : V` an axis-parallel rectangle `rect v` with pairwise disjoint closed sets such
that distinct vertices are adjacent iff their rectangles see each other. -/
@[ext]
structure TRVGRep {V : Type*} (G : SimpleGraph V) where
  /-- Assignment of an axis-parallel rectangle to each vertex of `G`. -/
  rect : V → AxisAlignedRect
  /-- Pairwise disjointness of the closed rectangles `[x₁, x₂] × [y₁, y₂]`. -/
  pairwise_disjoint : Pairwise fun u v ↦ Disjoint (rect u).closedSet (rect v).closedSet
  /-- Adjacency between distinct vertices coincides with orthogonal open-band visibility. -/
  adj_iff : ∀ {u v : V}, u ≠ v → (G.Adj u v ↔ (rect u).Sees (rect v))

/-- `G` is a transparent rectangle visibility graph (TRVG) if it admits a `TRVGRep`. -/
@[expose] def IsTRVG {V : Type*} (G : SimpleGraph V) : Prop := Nonempty (TRVGRep G)

theorem isTRVG_def {V : Type*} (G : SimpleGraph V) : IsTRVG G ↔ Nonempty (TRVGRep G) := Iff.rfl

/-- An open-interior-disjoint TRVG representation of `G`: assigns each vertex `v : V` an
axis-parallel rectangle `rect v` with pairwise disjoint open interiors `(x₁, x₂) × (y₁, y₂)`
such that distinct vertices are adjacent iff their rectangles see each other. -/
@[ext]
structure InteriorDisjointTRVGRep {V : Type*} (G : SimpleGraph V) where
  /-- Assignment of an axis-parallel rectangle to each vertex of `G`. -/
  rect : V → AxisAlignedRect
  /-- Pairwise disjointness of the open rectangle interiors `(x₁, x₂) × (y₁, y₂)`. -/
  pairwise_disjoint_openSet : Pairwise fun u v ↦ Disjoint (rect u).openSet (rect v).openSet
  /-- Adjacency between distinct vertices coincides with orthogonal open-band visibility. -/
  adj_iff : ∀ {u v : V}, u ≠ v → (G.Adj u v ↔ (rect u).Sees (rect v))

/-- Every closed-disjoint `TRVGRep` is in particular an open-interior-disjoint representation. -/
@[expose] def TRVGRep.toInteriorDisjointTRVGRep {V : Type*} {G : SimpleGraph V}
    (R : TRVGRep G) : InteriorDisjointTRVGRep G where
  rect := R.rect
  pairwise_disjoint_openSet _ _ huv := (R.pairwise_disjoint huv).mono
    (R.rect _).openSet_subset_closedSet (R.rect _).openSet_subset_closedSet
  adj_iff := R.adj_iff

@[simp, grind =] theorem TRVGRep.toInteriorDisjointTRVGRep_rect {V : Type*} {G : SimpleGraph V}
    (R : TRVGRep G) : R.toInteriorDisjointTRVGRep.rect = R.rect := rfl

private lemma exists_pos_lt_of_fin :
    ∀ (n : ℕ) (f : Fin n → ℝ), ∃ δ > 0, ∀ i : Fin n, 0 < f i → δ < f i
  | 0, _ => ⟨1, zero_lt_one, fun i ↦ i.elim0⟩
  | n + 1, f => by
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lt_of_fin n (fun j ↦ f j.succ)
    rcases lt_or_ge 0 (f 0) with hf0 | hf0
    · refine ⟨min δ (f 0 / 2), lt_min hδ_pos (half_pos hf0), Fin.cases ?_ (fun j hj ↦ ?_)⟩
      · intro _; linarith [min_le_right δ (f 0 / 2)]
      · exact (min_le_left δ (f 0 / 2)).trans_lt (hδ j hj)
    · exact ⟨δ, hδ_pos, Fin.cases (fun h ↦ absurd h (not_lt.mpr hf0)) hδ⟩

private lemma exists_pos_lt_of_fin₂ :
    ∀ (m k : ℕ) (F : Fin m → Fin k → ℝ), ∃ δ > 0, ∀ i j, 0 < F i j → δ < F i j
  | 0, _, _ => ⟨1, zero_lt_one, fun i ↦ i.elim0⟩
  | m + 1, k, F => by
    obtain ⟨δ₀, h₀_pos, h₀⟩ := exists_pos_lt_of_fin k (F 0)
    obtain ⟨δ₁, h₁_pos, h₁⟩ := exists_pos_lt_of_fin₂ m k (fun i ↦ F i.succ)
    exact ⟨min δ₀ δ₁, lt_min h₀_pos h₁_pos, Fin.cases
      (fun j hj ↦ (min_le_left _ _).trans_lt (h₀ j hj))
      (fun i j hj ↦ (min_le_right _ _).trans_lt (h₁ i j hj))⟩

private lemma exists_pos_lt_of_finite₂ {V : Type*} [Finite V] (f g : V → V → ℝ) :
    ∃ δ > 0, (∀ u v, 0 < f u v → δ < f u v) ∧ (∀ u v, 0 < g u v → δ < g u v) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨δ₁, h₁_pos, h₁⟩ := exists_pos_lt_of_fin₂ n n (fun i j ↦ f (e.symm i) (e.symm j))
  obtain ⟨δ₂, h₂_pos, h₂⟩ := exists_pos_lt_of_fin₂ n n (fun i j ↦ g (e.symm i) (e.symm j))
  refine ⟨min δ₁ δ₂, lt_min h₁_pos h₂_pos, fun u v h ↦ ?_, fun u v h ↦ ?_⟩
  · exact (min_le_left _ _).trans_lt (by simpa using h₁ (e u) (e v) (by simpa using h))
  · exact (min_le_right _ _).trans_lt (by simpa using h₂ (e u) (e v) (by simpa using h))

private lemma shrink_max_lt_min_iff {a₁ b₁ a₂ b₂ ε : ℝ} (hε : 0 < ε)
    (hδ : 0 < min b₁ b₂ - max a₁ a₂ → 2 * ε < min b₁ b₂ - max a₁ a₂) :
    max (a₁ + ε) (a₂ + ε) < min (b₁ - ε) (b₂ - ε) ↔ max a₁ a₂ < min b₁ b₂ := by
  simp only [max_lt_iff, lt_min_iff]
  refine ⟨fun ⟨⟨_h1, _h2⟩, ⟨_h3, _h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun h ↦ ?_⟩
  have hlt := hδ (sub_pos.mpr (max_lt_iff.mpr ⟨lt_min h.1.1 h.2.1, lt_min h.1.2 h.2.2⟩))
  have hm1 := min_le_left b₁ b₂; have hm2 := min_le_right b₁ b₂
  have hx1 := le_max_left a₁ a₂; have hx2 := le_max_right a₁ a₂
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Finite shrinking equivalence**: a finite simple graph is a closed-disjoint TRVG iff it
admits an open-interior-disjoint rectangle visibility representation. -/
theorem isTRVG_iff_nonempty_interiorDisjointTRVGRep {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsTRVG G ↔ Nonempty (InteriorDisjointTRVGRep G) := by
  refine ⟨fun ⟨R⟩ ↦ ⟨R.toInteriorDisjointTRVGRep⟩, fun ⟨R⟩ ↦ ?_⟩
  let gx : V → V → ℝ := fun u v ↦ min (R.rect u).x₂ (R.rect v).x₂ - max (R.rect u).x₁ (R.rect v).x₁
  let gy : V → V → ℝ := fun u v ↦ min (R.rect u).y₂ (R.rect v).y₂ - max (R.rect u).y₁ (R.rect v).y₁
  obtain ⟨δ, hδ_pos, hδx, hδy⟩ := exists_pos_lt_of_finite₂ gx gy
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have h2ε : 2 * ε = δ := mul_div_cancel₀ δ two_ne_zero
  have hx_w : ∀ u : V, 2 * ε < (R.rect u).x₂ - (R.rect u).x₁ := fun u ↦ by
    have hlt := hδx u u (by simp [gx, (R.rect u).x₁_lt_x₂])
    simp only [gx, min_self, max_self] at hlt; linarith
  have hy_w : ∀ u : V, 2 * ε < (R.rect u).y₂ - (R.rect u).y₁ := fun u ↦ by
    have hlt := hδy u u (by simp [gy, (R.rect u).y₁_lt_y₂])
    simp only [gy, min_self, max_self] at hlt; linarith
  let rect' : V → AxisAlignedRect := fun u ↦ (R.rect u).shrink ε (hx_w u) (hy_w u)
  refine ⟨⟨rect', fun u v huv ↦ ?_, fun {u v} huv ↦ ?_⟩⟩
  · dsimp only; rw [AxisAlignedRect.disjoint_closedSet_iff]
    simp only [rect', AxisAlignedRect.shrink_x₁, AxisAlignedRect.shrink_x₂,
      AxisAlignedRect.shrink_y₁, AxisAlignedRect.shrink_y₂]
    rcases AxisAlignedRect.disjoint_openSet_iff.mp (R.pairwise_disjoint_openSet huv) with hv | hh
    · exact (AxisAlignedRect.not_seesVert_iff.mp hv).elim
        (fun _ ↦ Or.inl (by linarith)) (fun _ ↦ Or.inr (Or.inl (by linarith)))
    · exact (AxisAlignedRect.not_seesHoriz_iff.mp hh).elim
        (fun _ ↦ Or.inr (Or.inr (Or.inl (by linarith))))
        (fun _ ↦ Or.inr (Or.inr (Or.inr (by linarith))))
  · rw [R.adj_iff huv, AxisAlignedRect.sees_def, AxisAlignedRect.sees_def]
    refine (or_congr ?_ ?_).symm
    · simp only [rect', AxisAlignedRect.seesVert_iff_max_lt_min, AxisAlignedRect.shrink_x₁,
        AxisAlignedRect.shrink_x₂]
      refine shrink_max_lt_min_iff hε_pos fun h ↦ ?_
      have h' := hδx u v h; simp only [gx] at h'; linarith
    · simp only [rect', AxisAlignedRect.seesHoriz_iff_max_lt_min, AxisAlignedRect.shrink_y₁,
        AxisAlignedRect.shrink_y₂]
      refine shrink_max_lt_min_iff hε_pos fun h ↦ ?_
      have h' := hδy u v h; simp only [gy] at h'; linarith

/-- An intersecting transparent rectangle visibility graph (ITRVG) representation of `G`: assigns
each vertex `v : V` an axis-parallel rectangle `rect v` (allowing overlap or coincidence) such that
distinct vertices are adjacent iff their rectangles see each other. -/
@[ext]
structure ITRVGRep {V : Type*} (G : SimpleGraph V) where
  /-- Assignment of an axis-parallel rectangle to each vertex of `G`. -/
  rect : V → AxisAlignedRect
  /-- Adjacency between distinct vertices coincides with orthogonal open-band visibility. -/
  adj_iff : ∀ {u v : V}, u ≠ v → (G.Adj u v ↔ (rect u).Sees (rect v))

/-- `G` is an intersecting transparent rectangle visibility graph (ITRVG) if it admits an
`ITRVGRep`. -/
@[expose] def IsITRVG {V : Type*} (G : SimpleGraph V) : Prop := Nonempty (ITRVGRep G)

theorem isITRVG_def {V : Type*} (G : SimpleGraph V) : IsITRVG G ↔ Nonempty (ITRVGRep G) := Iff.rfl

/-- Forgetful map from a closed-disjoint `TRVGRep` to an unrestricted `ITRVGRep`. -/
@[expose] def TRVGRep.toITRVGRep {V : Type*} {G : SimpleGraph V} (R : TRVGRep G) : ITRVGRep G :=
  ⟨R.rect, R.adj_iff⟩

@[simp, grind =] theorem TRVGRep.toITRVGRep_rect {V : Type*} {G : SimpleGraph V} (R : TRVGRep G) :
    R.toITRVGRep.rect = R.rect := rfl

/-- Every transparent rectangle visibility graph is an ITRVG. -/
theorem IsTRVG.isITRVG {V : Type*} {G : SimpleGraph V} (h : IsTRVG G) : IsITRVG G :=
  let ⟨R⟩ := h; ⟨R.toITRVGRep⟩

/-- On a finite vertex type, `G` is an ITRVG iff it admits an `ITRVGRep` assigning pairwise
distinct rectangles (`Function.Injective R.rect`). -/
theorem isITRVG_iff_exists_injective {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsITRVG G ↔ ∃ R : ITRVGRep G, Function.Injective R.rect := by
  refine ⟨fun ⟨R⟩ ↦ ?_, fun ⟨R, _⟩ ↦ ⟨R⟩⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let gx : V → V → ℝ := fun u v ↦ min (R.rect u).x₂ (R.rect v).x₂ - max (R.rect u).x₁ (R.rect v).x₁
  let gd : V → V → ℝ := fun u v ↦ (R.rect v).x₂ - (R.rect u).x₂
  obtain ⟨δ, hδ_pos, hδx, hδd⟩ := exists_pos_lt_of_finite₂ gx gd
  let denom : ℝ := (n : ℝ) + 2
  have hdenom_pos : 0 < denom := by positivity
  let ε : V → ℝ := fun u ↦ δ * (((e u : ℕ) : ℝ) + 1) / denom
  have hε_pos : ∀ u : V, 0 < ε u := fun u ↦ by positivity
  have hε_lt : ∀ u : V, ε u < δ := fun u ↦ by
    have hlt : ((e u : ℕ) : ℝ) + 1 < denom := by
      simp only [denom]
      exact_mod_cast Nat.lt_trans (Nat.succ_lt_succ (e u).isLt) (Nat.lt_succ_self (n + 1))
    exact (div_lt_iff₀ hdenom_pos).mpr (by nlinarith)
  have hε_inj : Function.Injective ε := fun u v huv ↦ by
    have h1 : δ * (((e u : ℕ) : ℝ) + 1) = δ * (((e v : ℕ) : ℝ) + 1) := by
      simpa only [ε, div_mul_cancel₀ _ hdenom_pos.ne'] using congrArg (· * denom) huv
    have h2 : ((e u : ℕ) : ℝ) + 1 = ((e v : ℕ) : ℝ) + 1 := mul_left_cancel₀ hδ_pos.ne' h1
    exact e.injective (Fin.ext (by exact_mod_cast add_right_cancel h2))
  have hx_lt : ∀ u : V, (R.rect u).x₁ < (R.rect u).x₂ - ε u := fun u ↦ by
    have hlt := hδx u u (by simp [gx, (R.rect u).x₁_lt_x₂])
    simp only [gx, min_self, max_self] at hlt; linarith [hε_lt u]
  let rect' : V → AxisAlignedRect := fun u ↦
    ⟨(R.rect u).x₁, (R.rect u).x₂ - ε u, (R.rect u).y₁, (R.rect u).y₂,
      hx_lt u, (R.rect u).y₁_lt_y₂⟩
  have hinj : Function.Injective rect' := fun u v huv ↦ by
    have hx₂ : (R.rect u).x₂ - ε u = (R.rect v).x₂ - ε v := congrArg AxisAlignedRect.x₂ huv
    rcases lt_trichotomy (R.rect u).x₂ (R.rect v).x₂ with hlt | heq | hgt
    · linarith [hδd u v (sub_pos.mpr hlt), hε_pos u, hε_lt v]
    · exact hε_inj (by linarith)
    · linarith [hδd v u (sub_pos.mpr hgt), hε_pos v, hε_lt u]
  refine ⟨⟨rect', fun {u v} huv ↦ ?_⟩, hinj⟩
  rw [R.adj_iff huv, AxisAlignedRect.sees_def, AxisAlignedRect.sees_def]
  refine (or_congr ?_ Iff.rfl).symm
  simp only [rect', AxisAlignedRect.seesVert_iff_max_lt_min, max_lt_iff, lt_min_iff]
  refine ⟨fun ⟨⟨_h1, _h2⟩, ⟨_h3, _h4⟩⟩ ↦ ⟨⟨by linarith [hε_pos u], by linarith [hε_pos u]⟩,
    ⟨by linarith [hε_pos v], by linarith [hε_pos v]⟩⟩, fun h ↦ ?_⟩
  have hlt := hδx u v (sub_pos.mpr (max_lt_iff.mpr ⟨lt_min h.1.1 h.2.1, lt_min h.1.2 h.2.2⟩))
  simp only [gx] at hlt
  have hm1 := min_le_left (R.rect u).x₂ (R.rect v).x₂
  have hm2 := min_le_right (R.rect u).x₂ (R.rect v).x₂
  have hx1 := le_max_left (R.rect u).x₁ (R.rect v).x₁
  have hx2 := le_max_right (R.rect u).x₁ (R.rect v).x₁
  exact ⟨⟨by linarith [hε_lt u], by linarith [hε_lt u]⟩,
    ⟨by linarith [hε_lt v], by linarith [hε_lt v]⟩⟩

/-! ### Dihedral symmetries, injectivity, and functoriality -/

/-- Coordinate-swapped TRVG representation exchanging horizontal and vertical visibility. -/
@[expose] def TRVGRep.swapAxes {V : Type*} {G : SimpleGraph V} (R : TRVGRep G) : TRVGRep G where
  rect u := (R.rect u).swapAxes
  pairwise_disjoint _ _ huv := by simp [R.pairwise_disjoint huv]
  adj_iff huv := by simp [R.adj_iff huv]

@[simp, grind =] theorem TRVGRep.swapAxes_rect {V : Type*} {G : SimpleGraph V}
    (R : TRVGRep G) (v : V) : R.swapAxes.rect v = (R.rect v).swapAxes := rfl

/-- Horizontally reflected TRVG representation across the `y`-axis. -/
@[expose] def TRVGRep.reflectX {V : Type*} {G : SimpleGraph V} (R : TRVGRep G) : TRVGRep G where
  rect u := (R.rect u).reflectX
  pairwise_disjoint _ _ huv := by simp [R.pairwise_disjoint huv]
  adj_iff huv := by simp [R.adj_iff huv]

@[simp, grind =] theorem TRVGRep.reflectX_rect {V : Type*} {G : SimpleGraph V}
    (R : TRVGRep G) (v : V) : R.reflectX.rect v = (R.rect v).reflectX := rfl

/-- Vertically reflected TRVG representation across the `x`-axis. -/
@[expose] def TRVGRep.reflectY {V : Type*} {G : SimpleGraph V} (R : TRVGRep G) : TRVGRep G where
  rect u := (R.rect u).reflectY
  pairwise_disjoint _ _ huv := by simp [R.pairwise_disjoint huv]
  adj_iff huv := by simp [R.adj_iff huv]

@[simp, grind =] theorem TRVGRep.reflectY_rect {V : Type*} {G : SimpleGraph V}
    (R : TRVGRep G) (v : V) : R.reflectY.rect v = (R.rect v).reflectY := rfl

/-- Every closed-disjoint TRVG representation assigns pairwise distinct rectangles to vertices. -/
theorem TRVGRep.injective {V : Type*} {G : SimpleGraph V} (R : TRVGRep G) :
    Function.Injective R.rect := by
  intro u v huv; by_contra hne
  have hdisj : Disjoint (R.rect u).closedSet (R.rect v).closedSet := R.pairwise_disjoint hne
  rw [huv, disjoint_self, Set.bot_eq_empty] at hdisj
  exact (R.rect v).nonempty_closedSet.ne_empty hdisj

/-- Pullback of a `TRVGRep` along a simple graph embedding `f : H ↪g G`. -/
@[expose] def TRVGRep.embed {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (R : TRVGRep G) (f : H ↪g G) : TRVGRep H where
  rect w := R.rect (f w)
  pairwise_disjoint _ _ hne := R.pairwise_disjoint (f.injective.ne hne)
  adj_iff hne := f.map_adj_iff.symm.trans (R.adj_iff (f.injective.ne hne))

@[simp, grind =] theorem TRVGRep.embed_rect {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (R : TRVGRep G) (f : H ↪g G) (w : W) : (R.embed f).rect w = R.rect (f w) := rfl

/-- The TRVG property is hereditary under simple graph embeddings. -/
theorem IsTRVG.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsTRVG G) (f : H ↪g G) : IsTRVG H := let ⟨R⟩ := h; ⟨R.embed f⟩

/-- Every induced subgraph of a TRVG is a TRVG. -/
theorem IsTRVG.induce {V : Type*} {G : SimpleGraph V} (h : IsTRVG G) (s : Set V) :
    IsTRVG (G.induce s) := h.of_embedding (Embedding.induce s)

/-- Transport of a `TRVGRep` along a simple graph isomorphism `e : G ≃g H`. -/
@[expose] def TRVGRep.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (R : TRVGRep G) (e : G ≃g H) : TRVGRep H := R.embed e.symm.toEmbedding

@[simp, grind =] theorem TRVGRep.congr_rect {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (R : TRVGRep G) (e : G ≃g H) (w : W) : (R.congr e).rect w = R.rect (e.symm w) := rfl

/-- Invariance of `IsTRVG` under simple graph isomorphism. -/
theorem IsTRVG.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsTRVG G ↔ IsTRVG H := ⟨fun ⟨R⟩ ↦ ⟨R.congr e⟩, fun ⟨R⟩ ↦ ⟨R.congr e.symm⟩⟩

/-- Pullback of an `ITRVGRep` along a simple graph embedding `f : H ↪g G`. -/
@[expose] def ITRVGRep.embed {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (R : ITRVGRep G) (f : H ↪g G) : ITRVGRep H where
  rect w := R.rect (f w)
  adj_iff hne := f.map_adj_iff.symm.trans (R.adj_iff (f.injective.ne hne))

@[simp, grind =] theorem ITRVGRep.embed_rect {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (R : ITRVGRep G) (f : H ↪g G) (w : W) : (R.embed f).rect w = R.rect (f w) := rfl

/-- The ITRVG property is hereditary under simple graph embeddings. -/
theorem IsITRVG.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsITRVG G) (f : H ↪g G) : IsITRVG H := let ⟨R⟩ := h; ⟨R.embed f⟩

/-- Every induced subgraph of an ITRVG is an ITRVG. -/
theorem IsITRVG.induce {V : Type*} {G : SimpleGraph V} (h : IsITRVG G) (s : Set V) :
    IsITRVG (G.induce s) := h.of_embedding (Embedding.induce s)

/-- Transport of an `ITRVGRep` along a simple graph isomorphism `e : G ≃g H`. -/
@[expose] def ITRVGRep.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (R : ITRVGRep G) (e : G ≃g H) : ITRVGRep H := R.embed e.symm.toEmbedding

@[simp, grind =] theorem ITRVGRep.congr_rect {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (R : ITRVGRep G) (e : G ≃g H) (w : W) : (R.congr e).rect w = R.rect (e.symm w) := rfl

/-- Invariance of `IsITRVG` under simple graph isomorphism. -/
theorem IsITRVG.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsITRVG G ↔ IsITRVG H := ⟨fun ⟨R⟩ ↦ ⟨R.congr e⟩, fun ⟨R⟩ ↦ ⟨R.congr e.symm⟩⟩

/-! ### Countable base realizations and universal-vertex bounding-box extensions -/

/-- The empty graph `⊥` on any countable vertex type is a TRVG (realized along the diagonal). -/
theorem isTRVG_bot (V : Type*) [Countable V] : IsTRVG (⊥ : SimpleGraph V) := by
  obtain ⟨f, hf⟩ := exists_injective_nat V
  let rect : V → AxisAlignedRect := fun u ↦
    ⟨2 * (f u : ℝ), 2 * (f u : ℝ) + 1, 2 * (f u : ℝ), 2 * (f u : ℝ) + 1,
      by linarith, by linarith⟩
  refine ⟨⟨rect, fun u v huv ↦ ?_, fun {u v} huv ↦ ?_⟩⟩
  · dsimp only; rw [AxisAlignedRect.disjoint_closedSet_iff]
    rcases lt_or_gt_of_ne (hf.ne huv) with hlt | hgt
    · have hle : (f u : ℝ) + 1 ≤ (f v : ℝ) := by exact_mod_cast hlt
      exact Or.inl (by simp only [rect]; linarith)
    · have hle : (f v : ℝ) + 1 ≤ (f u : ℝ) := by exact_mod_cast hgt
      exact Or.inr (Or.inl (by simp only [rect]; linarith))
  · simp only [bot_adj, false_iff, AxisAlignedRect.sees_def, not_or,
      AxisAlignedRect.not_seesVert_iff, AxisAlignedRect.not_seesHoriz_iff, rect]
    rcases lt_or_gt_of_ne (hf.ne huv) with hlt | hgt
    · have hle : (f u : ℝ) + 1 ≤ (f v : ℝ) := by exact_mod_cast hlt
      exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · have hle : (f v : ℝ) + 1 ≤ (f u : ℝ) := by exact_mod_cast hgt
      exact ⟨Or.inr (by linarith), Or.inr (by linarith)⟩

/-- The complete graph `⊤` on any countable vertex type is a TRVG (realized by stacked horizontal
slabs). -/
theorem isTRVG_top (V : Type*) [Countable V] : IsTRVG (⊤ : SimpleGraph V) := by
  obtain ⟨f, hf⟩ := exists_injective_nat V
  let rect : V → AxisAlignedRect := fun u ↦
    ⟨0, 1, 2 * (f u : ℝ), 2 * (f u : ℝ) + 1, zero_lt_one, by linarith⟩
  refine ⟨⟨rect, fun u v huv ↦ ?_, fun {u v} huv ↦ ?_⟩⟩
  · dsimp only; rw [AxisAlignedRect.disjoint_closedSet_iff]
    rcases lt_or_gt_of_ne (hf.ne huv) with hlt | hgt
    · have hle : (f u : ℝ) + 1 ≤ (f v : ℝ) := by exact_mod_cast hlt
      exact Or.inr (Or.inr (Or.inl (by simp only [rect]; linarith)))
    · have hle : (f v : ℝ) + 1 ≤ (f u : ℝ) := by exact_mod_cast hgt
      exact Or.inr (Or.inr (Or.inr (by simp only [rect]; linarith)))
  · simp [top_adj, huv, AxisAlignedRect.sees_def, rect]

private lemma exists_forall_lt_gt_of_fin :
    ∀ (n : ℕ) (f g : Fin n → ℝ), ∃ A B : ℝ, A < B ∧ ∀ i : Fin n, A < f i ∧ g i < B
  | 0, _, _ => ⟨0, 1, zero_lt_one, fun i ↦ i.elim0⟩
  | n + 1, f, g => by
    obtain ⟨A, B, hAB, hfg⟩ :=
      exists_forall_lt_gt_of_fin n (fun j ↦ f j.succ) (fun j ↦ g j.succ)
    refine ⟨min A (f 0 - 1), max B (g 0 + 1),
      (min_le_left _ _).trans_lt (hAB.trans_le (le_max_left _ _)),
      Fin.cases ⟨by linarith [min_le_right A (f 0 - 1)], by linarith [le_max_right B (g 0 + 1)]⟩
        (fun j ↦ ⟨(min_le_left _ _).trans_lt (hfg j).1, (hfg j).2.trans_le (le_max_left _ _)⟩)⟩

private lemma exists_strict_bounding_box {U : Type*} [Finite U] (r : U → AxisAlignedRect) :
    ∃ X₁ X₂ Y₁ Y₂ : ℝ, X₁ < X₂ ∧ Y₁ < Y₂ ∧
      ∀ u : U, X₁ < (r u).x₁ ∧ (r u).x₂ < X₂ ∧ Y₁ < (r u).y₁ ∧ (r u).y₂ < Y₂ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin U
  obtain ⟨X₁, X₂, hX, hXr⟩ :=
    exists_forall_lt_gt_of_fin n (fun i ↦ (r (e.symm i)).x₁) (fun i ↦ (r (e.symm i)).x₂)
  obtain ⟨Y₁, Y₂, hY, hYr⟩ :=
    exists_forall_lt_gt_of_fin n (fun i ↦ (r (e.symm i)).y₁) (fun i ↦ (r (e.symm i)).y₂)
  refine ⟨X₁, X₂, Y₁, Y₂, hX, hY, fun u ↦ ?_⟩
  have hxu := hXr (e u); have hyu := hYr (e u)
  simp only [Equiv.symm_apply_apply] at hxu hyu
  exact ⟨hxu.1, hxu.2, hyu.1, hyu.2⟩

private lemma symm_rel_of_one {W : Type*} {P : W → W → Prop} (v₀ : W)
    (hsym : ∀ {u w}, P u w → P w u) (h₀ : ∀ {w}, w ≠ v₀ → P v₀ w)
    (ho : ∀ {u w}, u ≠ v₀ → w ≠ v₀ → u ≠ w → P u w) {u w : W} (huw : u ≠ w) : P u w := by
  rcases eq_or_ne u v₀ with rfl | hu
  · exact h₀ huw.symm
  · rcases eq_or_ne w v₀ with rfl | hw
    · exact hsym (h₀ hu)
    · exact ho hu hw huw

private lemma symm_rel_of_two {W : Type*} {P : W → W → Prop} (v₁ v₂ : W)
    (hsym : ∀ {u w}, P u w → P w u) (h12 : P v₁ v₂)
    (h₁ : ∀ {w}, w ≠ v₁ → w ≠ v₂ → P v₁ w) (h₂ : ∀ {w}, w ≠ v₁ → w ≠ v₂ → P v₂ w)
    (ho : ∀ {u w}, u ≠ v₁ → u ≠ v₂ → w ≠ v₁ → w ≠ v₂ → u ≠ w → P u w)
    {u w : W} (huw : u ≠ w) : P u w := by
  rcases eq_or_ne u v₁ with rfl | hu₁
  · rcases eq_or_ne w v₂ with rfl | hw₂
    · exact h12
    · exact h₁ huw.symm hw₂
  · rcases eq_or_ne u v₂ with rfl | hu₂
    · rcases eq_or_ne w v₁ with rfl | hw₁
      · exact hsym h12
      · exact h₂ hw₁ huw.symm
    · rcases eq_or_ne w v₁ with rfl | hw₁
      · exact hsym (h₁ hu₁ hu₂)
      · rcases eq_or_ne w v₂ with rfl | hw₂
        · exact hsym (h₂ hu₁ hu₂)
        · exact ho hu₁ hu₂ hw₁ hw₂ huw

/-- Adding a single universal vertex `v₀` to a finite TRVG preserves `IsTRVG`, realized by placing
a wide horizontal rectangle spanning the bounding box of `G.induce {w | w ≠ v₀}` strictly above
all existing rectangles. -/
theorem isTRVG_of_universal_vert {W : Type*} [Finite W] {G : SimpleGraph W}
    (v₀ : W) (huniv : ∀ w, w ≠ v₀ → G.Adj v₀ w)
    (hind : IsTRVG (G.induce {w : W | w ≠ v₀})) : IsTRVG G := by
  classical
  obtain ⟨R₀⟩ := hind
  obtain ⟨X₁, X₂, _, Y₂, hX, _, hbox⟩ := exists_strict_bounding_box R₀.rect
  let topRect : AxisAlignedRect := ⟨X₁, X₂, Y₂ + 1, Y₂ + 2, hX, by linarith⟩
  let rect : W → AxisAlignedRect := fun w ↦ if hw : w ≠ v₀ then R₀.rect ⟨w, hw⟩ else topRect
  have hr₀ : rect v₀ = topRect := by simp [rect]
  have hro : ∀ {w : W} (hw : w ≠ v₀), rect w = R₀.rect ⟨w, hw⟩ := fun hw ↦ by simp [rect, hw]
  refine ⟨⟨rect, fun u w huw ↦ ?_, fun {u w} huw ↦ ?_⟩⟩
  · exact symm_rel_of_one (P := fun a b ↦ Disjoint (rect a).closedSet (rect b).closedSet) v₀
      (fun h ↦ h.symm)
      (fun {x} hx ↦ by
        rw [hr₀, hro hx, AxisAlignedRect.disjoint_closedSet_iff]
        exact Or.inr (Or.inr (Or.inr (by simp only [topRect]; linarith [(hbox ⟨x, hx⟩).2.2.2]))))
      (fun hu hw hne ↦ by
        rw [hro hu, hro hw]; exact R₀.pairwise_disjoint (mt (congrArg Subtype.val) hne)) huw
  · exact symm_rel_of_one (P := fun a b ↦ G.Adj a b ↔ (rect a).Sees (rect b)) v₀
      (fun h ↦ ⟨fun ha ↦ (h.mp ha.symm).symm, fun hs ↦ (h.mpr hs.symm).symm⟩)
      (fun {x} hx ↦ by
        rw [hr₀, hro hx]
        have hs : topRect.Sees (R₀.rect ⟨x, hx⟩) := Or.inl
          ((AxisAlignedRect.coversVert_iff_coords.mpr
            ⟨(hbox ⟨x, hx⟩).1.le, (hbox ⟨x, hx⟩).2.1.le⟩).seesVert.symm)
        exact ⟨fun _ ↦ hs, fun _ ↦ huniv x hx⟩)
      (fun hu hw hne ↦ by
        rw [hro hu, hro hw]; exact @R₀.adj_iff ⟨_, hu⟩ ⟨_, hw⟩ (mt (congrArg Subtype.val) hne)) huw

/-- Adding two non-adjacent universal vertices `v₁ ≠ v₂` (a join with `⊥` on two vertices) to a
finite TRVG preserves `IsTRVG`, realized by placing one rectangle strictly above and spanning the
horizontal bounding box and the second strictly to the right and spanning the vertical bounding
box of `G.induce {w | w ≠ v₁ ∧ w ≠ v₂}`. -/
theorem isTRVG_of_two_universal_verts {W : Type*} [Finite W] {G : SimpleGraph W}
    (v₁ v₂ : W) (hne : v₁ ≠ v₂) (hnadj : ¬ G.Adj v₁ v₂)
    (huniv₁ : ∀ w, w ≠ v₁ → w ≠ v₂ → G.Adj v₁ w)
    (huniv₂ : ∀ w, w ≠ v₁ → w ≠ v₂ → G.Adj v₂ w)
    (hind : IsTRVG (G.induce {w : W | w ≠ v₁ ∧ w ≠ v₂})) : IsTRVG G := by
  classical
  obtain ⟨R₀⟩ := hind
  obtain ⟨X₁, X₂, Y₁, Y₂, hX, hY, hbox⟩ := exists_strict_bounding_box R₀.rect
  let topRect : AxisAlignedRect := ⟨X₁, X₂, Y₂ + 1, Y₂ + 2, hX, by linarith⟩
  let rightRect : AxisAlignedRect := ⟨X₂ + 1, X₂ + 2, Y₁, Y₂, by linarith, hY⟩
  let rect : W → AxisAlignedRect := fun w ↦
    if hw₁ : w = v₁ then topRect else if hw₂ : w = v₂ then rightRect else R₀.rect ⟨w, hw₁, hw₂⟩
  have hr₁ : rect v₁ = topRect := by simp [rect]
  have hr₂ : rect v₂ = rightRect := by simp [rect, hne.symm]
  have hro : ∀ {w : W} (h₁ : w ≠ v₁) (h₂ : w ≠ v₂), rect w = R₀.rect ⟨w, h₁, h₂⟩ :=
    fun h₁ h₂ ↦ by simp [rect, h₁, h₂]
  refine ⟨⟨rect, fun u w huw ↦ ?_, fun {u w} huw ↦ ?_⟩⟩
  · refine symm_rel_of_two (P := fun a b ↦ Disjoint (rect a).closedSet (rect b).closedSet) v₁ v₂
      (fun h ↦ h.symm) ?_ ?_ ?_ ?_ huw
    · rw [hr₁, hr₂]
      exact AxisAlignedRect.disjoint_closedSet_iff.mpr (Or.inl (by simp [topRect, rightRect]))
    · intro x h₁ h₂; rw [hr₁, hro h₁ h₂]
      exact AxisAlignedRect.disjoint_closedSet_iff.mpr (Or.inr (Or.inr (Or.inr
        (by simp only [topRect]; linarith [(hbox ⟨x, h₁, h₂⟩).2.2.2]))))
    · intro x h₁ h₂; rw [hr₂, hro h₁ h₂]
      exact AxisAlignedRect.disjoint_closedSet_iff.mpr (Or.inr (Or.inl
        (by simp only [rightRect]; linarith [(hbox ⟨x, h₁, h₂⟩).2.1])))
    · intro a b ha₁ ha₂ hb₁ hb₂ hab; rw [hro ha₁ ha₂, hro hb₁ hb₂]
      exact R₀.pairwise_disjoint (mt (congrArg Subtype.val) hab)
  · refine symm_rel_of_two (P := fun a b ↦ G.Adj a b ↔ (rect a).Sees (rect b)) v₁ v₂
      (fun h ↦ ⟨fun ha ↦ (h.mp ha.symm).symm, fun hs ↦ (h.mpr hs.symm).symm⟩) ?_ ?_ ?_ ?_ huw
    · rw [hr₁, hr₂]
      have hnsee : ¬ topRect.Sees rightRect := by
        rw [AxisAlignedRect.sees_def, not_or, AxisAlignedRect.not_seesVert_iff,
          AxisAlignedRect.not_seesHoriz_iff]
        exact ⟨Or.inl (by simp [topRect, rightRect]), Or.inr (by simp [topRect, rightRect])⟩
      exact ⟨fun h ↦ absurd h hnadj, fun h ↦ absurd h hnsee⟩
    · intro x h₁ h₂; rw [hr₁, hro h₁ h₂]
      have hs : topRect.Sees (R₀.rect ⟨x, h₁, h₂⟩) := Or.inl
        ((AxisAlignedRect.coversVert_iff_coords.mpr
          ⟨(hbox ⟨x, h₁, h₂⟩).1.le, (hbox ⟨x, h₁, h₂⟩).2.1.le⟩).seesVert.symm)
      exact ⟨fun _ ↦ hs, fun _ ↦ huniv₁ x h₁ h₂⟩
    · intro x h₁ h₂; rw [hr₂, hro h₁ h₂]
      have hs : rightRect.Sees (R₀.rect ⟨x, h₁, h₂⟩) := Or.inr
        ((AxisAlignedRect.coversHoriz_iff_coords.mpr
          ⟨(hbox ⟨x, h₁, h₂⟩).2.2.1.le, (hbox ⟨x, h₁, h₂⟩).2.2.2.le⟩).seesHoriz.symm)
      exact ⟨fun _ ↦ hs, fun _ ↦ huniv₂ x h₁ h₂⟩
    · intro a b ha₁ ha₂ hb₁ hb₂ hab; rw [hro ha₁ ha₂, hro hb₁ hb₂]
      exact @R₀.adj_iff ⟨a, ha₁, ha₂⟩ ⟨b, hb₁, hb₂⟩ (mt (congrArg Subtype.val) hab)

end PaperLib.SimpleGraph
