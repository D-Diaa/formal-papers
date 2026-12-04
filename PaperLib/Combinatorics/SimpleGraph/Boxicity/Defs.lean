module

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Closed Boxes, Box Representations, Boxicity, and Strong Boxicity

This module defines axis-aligned closed boxes in $\mathbb{R}^d$, ordinary and strong box
representations of simple graphs, and the graph invariants `PaperLib.SimpleGraph.boxicity` and
`PaperLib.SimpleGraph.strongBoxicity`, together with their foundational finite-existence and
interval-graph theorems:

1. **Axis-aligned closed boxes (`PaperLib.EuclideanGeometry.ClosedBox`)**: closed boxes
   `B : ClosedBox d`, their geometric realizations `B.toSet`, open interiors `B.interiorSet`,
   boundaries `B.boundarySet` (identified with `interior B.toSet` and `frontier B.toSet`), closed
   $L^\infty$-balls `ClosedBox.squareBox`, intersection criteria, coordinate extension
   `ClosedBox.snoc`, and zero-padding `ClosedBox.pad`.
2. **Box and strong box representations (`PaperLib.SimpleGraph.IsBoxRepr`,
   `PaperLib.SimpleGraph.IsStrongBoxRepr`)**: ordinary intersection representations in
   $\mathbb{R}^d$ ($d \ge 1$) and strong representations in which each box admits a boundary point
   surrounded by a positive-width box disjoint from all other boxes, with induced-embedding
   pullbacks and dimension padding.
3. **Boxicity and strong boxicity (`PaperLib.SimpleGraph.boxicity`,
   `PaperLib.SimpleGraph.strongBoxicity`)**: infima of representable dimensions, Roberts' finite
   existence bound `max 1 (Nat.card V)`, the upper bound `strongBoxicity G ≤ boxicity G + 2` via
   two added coordinates, equivalence of `boxicity G ≤ 1` (and `= 1`) with
   `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph`, and monotonicity/invariance under
   embeddings and isomorphisms.

## Main definitions

- `PaperLib.EuclideanGeometry.ClosedBox`, `PaperLib.EuclideanGeometry.ClosedBox.toSet`,
  `PaperLib.EuclideanGeometry.ClosedBox.interiorSet`,
  `PaperLib.EuclideanGeometry.ClosedBox.boundarySet`,
  `PaperLib.EuclideanGeometry.ClosedBox.squareBox`,
  `PaperLib.EuclideanGeometry.ClosedBox.snoc`, `PaperLib.EuclideanGeometry.ClosedBox.pad`.
- `PaperLib.SimpleGraph.IsBoxRepr`, `PaperLib.SimpleGraph.IsStrongBoxRepr`,
  `PaperLib.SimpleGraph.boxicity`, `PaperLib.SimpleGraph.strongBoxicity`.

## Main results

- `PaperLib.EuclideanGeometry.ClosedBox.interior_toSet`,
  `PaperLib.EuclideanGeometry.ClosedBox.isClosed_toSet`,
  `PaperLib.EuclideanGeometry.ClosedBox.boundarySet_eq_frontier`,
  `PaperLib.EuclideanGeometry.ClosedBox.toSet_nonempty`,
  `PaperLib.EuclideanGeometry.ClosedBox.boundarySet_nonempty`,
  `PaperLib.EuclideanGeometry.ClosedBox.toSet_inter_nonempty_iff`,
  `PaperLib.EuclideanGeometry.ClosedBox.toSet_inter_nonempty_iff_le`,
  `PaperLib.EuclideanGeometry.ClosedBox.squareBox_mono`,
  `PaperLib.EuclideanGeometry.ClosedBox.toSet_snoc_inter_nonempty_iff`,
  `PaperLib.EuclideanGeometry.ClosedBox.mem_boundarySet_snoc_of_mem_boundarySet`,
  `PaperLib.EuclideanGeometry.ClosedBox.mem_boundarySet_snoc_of_eq_left`,
  `PaperLib.EuclideanGeometry.ClosedBox.mem_boundarySet_snoc_of_eq_right`,
  `PaperLib.EuclideanGeometry.ClosedBox.disjoint_squareBox_snoc_of_disjoint`,
  `PaperLib.EuclideanGeometry.ClosedBox.disjoint_squareBox_snoc_of_disjoint_Icc`.
- `PaperLib.SimpleGraph.Embedding.isBoxRepr`, `PaperLib.SimpleGraph.Embedding.isStrongBoxRepr`,
  `PaperLib.SimpleGraph.IsBoxRepr.induce`, `PaperLib.SimpleGraph.IsStrongBoxRepr.induce`,
  `PaperLib.SimpleGraph.IsBoxRepr.pad`, `PaperLib.SimpleGraph.IsStrongBoxRepr.pad`.
- `PaperLib.SimpleGraph.exists_isBoxRepr_card_of_finite`,
  `PaperLib.SimpleGraph.IsBoxRepr.toIsStrongBoxRepr_add_two`,
  `PaperLib.SimpleGraph.exists_isBoxRepr_boxicity`,
  `PaperLib.SimpleGraph.exists_isStrongBoxRepr_strongBoxicity`,
  `PaperLib.SimpleGraph.one_le_boxicity`, `PaperLib.SimpleGraph.one_le_strongBoxicity`,
  `PaperLib.SimpleGraph.boxicity_le_iff`, `PaperLib.SimpleGraph.strongBoxicity_le_iff`,
  `PaperLib.SimpleGraph.boxicity_le_strongBoxicity`,
  `PaperLib.SimpleGraph.strongBoxicity_le_boxicity_add_two`,
  `PaperLib.SimpleGraph.boxicity_le_one_iff_isIntervalGraph`,
  `PaperLib.SimpleGraph.boxicity_eq_one_iff_isIntervalGraph`,
  `PaperLib.SimpleGraph.Embedding.boxicity_le`,
  `PaperLib.SimpleGraph.Embedding.strongBoxicity_le`,
  `PaperLib.SimpleGraph.Iso.boxicity_eq`, `PaperLib.SimpleGraph.Iso.strongBoxicity_eq`.

## References

- R. Diestel, *Graph Theory*, Springer, 2025. DOI: 10.1007/978-3-662-70107-2.
- M. B. Cozzens and F. S. Roberts, *Computing the boxicity of a graph by covering its complement
  by cointerval graphs*, Discrete Applied Mathematics, 1983. DOI: 10.1016/0166-218x(83)90077-x.
- L. S. Chandran and N. Sivadasan, *Boxicity and treewidth*, Journal of Combinatorial Theory,
  Series B, 2007. DOI: 10.1016/j.jctb.2006.12.004.
- D. Fulkerson and O. Gross, *Incidence matrices and interval graphs*, Pacific Journal of
  Mathematics, 1965. DOI: 10.2140/pjm.1965.15.835.
-/

public section

namespace PaperLib.EuclideanGeometry

/-! ### Axis-aligned closed boxes in Euclidean space -/

/-- A closed axis-aligned box $\prod_{i=0}^{d-1} [\mathrm{lower}_i, \mathrm{upper}_i]$ in
$\mathbb{R}^d$, allowing degenerate zero-width intervals `lower i = upper i`. -/
@[ext]
structure ClosedBox (d : ℕ) where
  /-- Lower coordinate endpoints. -/
  lower : Fin d → ℝ
  /-- Upper coordinate endpoints. -/
  upper : Fin d → ℝ
  /-- Feasibility: each coordinate interval is nonempty. -/
  lower_le_upper : ∀ i, lower i ≤ upper i

/-- Canonical degenerate box at the origin in `ClosedBox d`. -/
instance instInhabitedClosedBox (d : ℕ) : Inhabited (ClosedBox d) :=
  ⟨⟨0, 0, fun _ ↦ le_rfl⟩⟩

namespace ClosedBox

/-- Geometric realization of `B : ClosedBox d` as a subset of `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def toSet {d : ℕ} (B : ClosedBox d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (B.lower i) (B.upper i)}

/-- Definitional unfolding of `ClosedBox.toSet`. -/
lemma toSet_def {d : ℕ} (B : ClosedBox d) :
    B.toSet = {x | ∀ i, x i ∈ Set.Icc (B.lower i) (B.upper i)} := rfl

/-- Coordinatewise membership characterization of `ClosedBox.toSet`. -/
@[grind =]
theorem mem_toSet_iff {d : ℕ} {B : ClosedBox d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ B.toSet ↔ ∀ i, B.lower i ≤ x i ∧ x i ≤ B.upper i := by
  simp [toSet]

/-- Coordinatewise open interior $\prod_{i=0}^{d-1} (\mathrm{lower}_i, \mathrm{upper}_i)$ of a
`ClosedBox d`. -/
@[expose]
def interiorSet {d : ℕ} (B : ClosedBox d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ioo (B.lower i) (B.upper i)}

/-- Definitional unfolding of `ClosedBox.interiorSet`. -/
lemma interiorSet_def {d : ℕ} (B : ClosedBox d) :
    B.interiorSet = {x | ∀ i, x i ∈ Set.Ioo (B.lower i) (B.upper i)} := rfl

/-- Coordinatewise membership characterization of `ClosedBox.interiorSet`. -/
@[grind =]
theorem mem_interiorSet_iff {d : ℕ} {B : ClosedBox d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ B.interiorSet ↔ ∀ i, B.lower i < x i ∧ x i < B.upper i := by
  simp [interiorSet]

/-- The open box interior `B.interiorSet` is contained in `B.toSet`. -/
theorem interiorSet_subset_toSet {d : ℕ} (B : ClosedBox d) : B.interiorSet ⊆ B.toSet :=
  fun _ hx ↦ mem_toSet_iff.mpr fun i ↦
    ⟨(mem_interiorSet_iff.mp hx i).1.le, (mem_interiorSet_iff.mp hx i).2.le⟩

/-- The boundary `B.toSet \ B.interiorSet` of a `ClosedBox d`. -/
@[expose]
def boundarySet {d : ℕ} (B : ClosedBox d) : Set (EuclideanSpace ℝ (Fin d)) :=
  B.toSet \ B.interiorSet

/-- Definitional unfolding of `ClosedBox.boundarySet`. -/
lemma boundarySet_def {d : ℕ} (B : ClosedBox d) :
    B.boundarySet = B.toSet \ B.interiorSet := rfl

/-- Membership characterization of `ClosedBox.boundarySet`. -/
@[simp, grind =]
theorem mem_boundarySet_iff {d : ℕ} {B : ClosedBox d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ B.boundarySet ↔ x ∈ B.toSet ∧ x ∉ B.interiorSet := Iff.rfl

/-- Endpoint characterization of `ClosedBox.boundarySet`: a point of `B.toSet` lies in
`B.boundarySet` iff at least one coordinate attains a lower or upper endpoint of `B`. -/
theorem mem_boundarySet_iff_exists_eq {d : ℕ} {B : ClosedBox d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ B.boundarySet ↔ x ∈ B.toSet ∧ ∃ i, x i = B.lower i ∨ x i = B.upper i := by
  rw [mem_boundarySet_iff, mem_interiorSet_iff]
  push Not
  constructor
  · rintro ⟨hx, i, hi⟩
    refine ⟨hx, i, ?_⟩
    have hxi := mem_toSet_iff.mp hx i
    by_cases hlt : B.lower i < x i
    · right; exact le_antisymm hxi.2 (hi hlt)
    · left; exact le_antisymm (not_lt.mp hlt) hxi.1
  · rintro ⟨hx, i, hxi | hxi⟩
    · exact ⟨hx, i, fun h ↦ by linarith⟩
    · exact ⟨hx, i, fun _ ↦ hxi.ge⟩

/-- The closed axis-aligned hypercube of side length `y` centered at `x` in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def squareBox {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ i, z i ∈ Set.Icc (x i - y / 2) (x i + y / 2)}

/-- Definitional unfolding of `ClosedBox.squareBox`. -/
lemma squareBox_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    squareBox x y = {z | ∀ i, z i ∈ Set.Icc (x i - y / 2) (x i + y / 2)} := rfl

/-- Coordinatewise membership characterization of `ClosedBox.squareBox`. -/
@[grind =]
theorem mem_squareBox_iff {d : ℕ} {x z : EuclideanSpace ℝ (Fin d)} {y : ℝ} :
    z ∈ squareBox x y ↔ ∀ i, x i - y / 2 ≤ z i ∧ z i ≤ x i + y / 2 := by
  simp [squareBox]

/-- The center `x` belongs to `squareBox x y` whenever `0 ≤ y`. -/
theorem mem_squareBox_self {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {y : ℝ} (hy : 0 ≤ y) :
    x ∈ squareBox x y :=
  mem_squareBox_iff.mpr fun _ ↦ ⟨by linarith, by linarith⟩

/-- Monotonicity of `ClosedBox.squareBox` in the side length `y`. -/
theorem squareBox_mono {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hab : a ≤ b) :
    squareBox x a ⊆ squareBox x b := fun _ hz ↦
  mem_squareBox_iff.mpr fun i ↦
    ⟨by linarith [(mem_squareBox_iff.mp hz i).1], by linarith [(mem_squareBox_iff.mp hz i).2]⟩

private lemma toSet_eq_preimage_pi {d : ℕ} (B : ClosedBox d) :
    B.toSet =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
        Set.univ.pi (fun i ↦ Set.Icc (B.lower i) (B.upper i)) := by
  ext x
  simp only [mem_toSet_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Icc]
  rfl

/-- The topological interior of `B.toSet` in `EuclideanSpace ℝ (Fin d)` equals `B.interiorSet`. -/
theorem interior_toSet {d : ℕ} (B : ClosedBox d) : interior B.toSet = B.interiorSet := by
  rw [toSet_eq_preimage_pi, ← (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).preimage_interior,
    interior_pi_set Set.finite_univ]
  ext x
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, interior_Icc,
    Set.mem_Ioo, mem_interiorSet_iff]
  rfl

/-- Every `ClosedBox.toSet` is a closed subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_toSet {d : ℕ} (B : ClosedBox d) : IsClosed B.toSet := by
  rw [toSet_eq_preimage_pi]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).continuous

/-- The combinatorial boundary `B.boundarySet` coincides with the topological frontier
`frontier B.toSet`. -/
theorem boundarySet_eq_frontier {d : ℕ} (B : ClosedBox d) : B.boundarySet = frontier B.toSet := by
  rw [← closure_sdiff_interior, B.isClosed_toSet.closure_eq, B.interior_toSet, boundarySet_def]

/-- Every `ClosedBox` has nonempty geometric realization. -/
theorem toSet_nonempty {d : ℕ} (B : ClosedBox d) : B.toSet.Nonempty :=
  ⟨WithLp.toLp 2 B.lower, mem_toSet_iff.mpr fun i ↦ ⟨le_rfl, B.lower_le_upper i⟩⟩

/-- In positive dimension `1 ≤ d`, every `ClosedBox` has a nonempty boundary set. -/
theorem boundarySet_nonempty {d : ℕ} (hd : 1 ≤ d) (B : ClosedBox d) : B.boundarySet.Nonempty := by
  refine ⟨WithLp.toLp 2 B.lower, mem_boundarySet_iff_exists_eq.mpr ⟨?_, ⟨⟨0, hd⟩, Or.inl rfl⟩⟩⟩
  exact mem_toSet_iff.mpr fun i ↦ ⟨le_rfl, B.lower_le_upper i⟩

/-- Two closed boxes intersect iff `max (A.lower i) (B.lower i) ≤ min (A.upper i) (B.upper i)`
for every coordinate `i`. -/
theorem toSet_inter_nonempty_iff {d : ℕ} (A B : ClosedBox d) :
    (A.toSet ∩ B.toSet).Nonempty ↔
      ∀ i : Fin d, max (A.lower i) (B.lower i) ≤ min (A.upper i) (B.upper i) := by
  constructor
  · rintro ⟨x, hxA, hxB⟩ i
    have hA := mem_toSet_iff.mp hxA i
    have hB := mem_toSet_iff.mp hxB i
    exact max_le (le_min (hA.1.trans hA.2) (hA.1.trans hB.2))
      (le_min (hB.1.trans hA.2) (hB.1.trans hB.2))
  · intro h
    refine ⟨WithLp.toLp 2 (fun i ↦ max (A.lower i) (B.lower i)), ?_, ?_⟩
    · exact mem_toSet_iff.mpr fun i ↦ ⟨le_max_left _ _, (h i).trans (min_le_left _ _)⟩
    · exact mem_toSet_iff.mpr fun i ↦ ⟨le_max_right _ _, (h i).trans (min_le_right _ _)⟩

/-- Two closed boxes intersect iff `A.lower i ≤ B.upper i` and `B.lower i ≤ A.upper i` for every
coordinate `i`. -/
theorem toSet_inter_nonempty_iff_le {d : ℕ} (A B : ClosedBox d) :
    (A.toSet ∩ B.toSet).Nonempty ↔
      ∀ i : Fin d, A.lower i ≤ B.upper i ∧ B.lower i ≤ A.upper i := by
  rw [toSet_inter_nonempty_iff]
  refine ⟨fun h i ↦ ⟨(le_max_left _ _).trans ((h i).trans (min_le_right _ _)),
      (le_max_right _ _).trans ((h i).trans (min_le_left _ _))⟩,
    fun h i ↦ max_le (le_min (A.lower_le_upper i) (h i).1)
      (le_min (h i).2 (B.lower_le_upper i))⟩

/-- Appends a closed interval `[l, u]` as the last coordinate of a `ClosedBox d`. -/
@[expose]
def snoc {d : ℕ} (B : ClosedBox d) (l u : ℝ) (hle : l ≤ u) : ClosedBox (d + 1) where
  lower := Fin.snoc B.lower l
  upper := Fin.snoc B.upper u
  lower_le_upper := Fin.lastCases (by simpa using hle) (fun j ↦ by simpa using B.lower_le_upper j)

/-- Definitional unfolding of `ClosedBox.snoc`. -/
lemma snoc_def {d : ℕ} (B : ClosedBox d) (l u : ℝ) (hle : l ≤ u) :
    B.snoc l u hle =
      { lower := Fin.snoc B.lower l
        upper := Fin.snoc B.upper u
        lower_le_upper :=
          Fin.lastCases (by simpa using hle) (fun j ↦ by simpa using B.lower_le_upper j) } := rfl

@[simp]
theorem snoc_lower {d : ℕ} (B : ClosedBox d) (l u : ℝ) (hle : l ≤ u) :
    (B.snoc l u hle).lower = Fin.snoc B.lower l := rfl

@[simp]
theorem snoc_upper {d : ℕ} (B : ClosedBox d) (l u : ℝ) (hle : l ≤ u) :
    (B.snoc l u hle).upper = Fin.snoc B.upper u := rfl

/-- Intersection characterization for boxes extended by `ClosedBox.snoc`. -/
theorem toSet_snoc_inter_nonempty_iff {d : ℕ} {A B : ClosedBox d} {l₁ u₁ l₂ u₂ : ℝ}
    (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) :
    ((A.snoc l₁ u₁ h₁).toSet ∩ (B.snoc l₂ u₂ h₂).toSet).Nonempty ↔
      (A.toSet ∩ B.toSet).Nonempty ∧ (Set.Icc l₁ u₁ ∩ Set.Icc l₂ u₂).Nonempty := by
  rw [toSet_inter_nonempty_iff, toSet_inter_nonempty_iff, Set.Icc_inter_Icc, Set.nonempty_Icc]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa using h i.castSucc, by simpa using h (Fin.last d)⟩,
    fun ⟨hAB, hl⟩ i ↦ Fin.lastCases (by simpa using hl) (fun j ↦ by simpa using hAB j) i⟩

/-- Extending a boundary point of `B` by any coordinate `z ∈ [l, u]` produces a boundary point of
`B.snoc l u hle`. -/
theorem mem_boundarySet_snoc_of_mem_boundarySet {d : ℕ} {B : ClosedBox d} {l u : ℝ}
    (hle : l ≤ u) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B.boundarySet) {z : ℝ}
    (hz : z ∈ Set.Icc l u) :
    WithLp.toLp 2 (Fin.snoc x.ofLp z) ∈ (B.snoc l u hle).boundarySet := by
  obtain ⟨hx_mem, i, hi⟩ := mem_boundarySet_iff_exists_eq.mp hx
  refine mem_boundarySet_iff_exists_eq.mpr ⟨?_, i.castSucc, ?_⟩
  · refine mem_toSet_iff.mpr (Fin.lastCases ?_ fun k ↦ ?_)
    · simpa using hz
    · simpa using mem_toSet_iff.mp hx_mem k
  · simpa using hi

/-- Extending any point `x ∈ B.toSet` by the lower endpoint `l` yields a boundary point of
`B.snoc l u hle`. -/
theorem mem_boundarySet_snoc_of_eq_left {d : ℕ} {B : ClosedBox d} {l u : ℝ} (hle : l ≤ u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B.toSet) :
    WithLp.toLp 2 (Fin.snoc x.ofLp l) ∈ (B.snoc l u hle).boundarySet := by
  refine mem_boundarySet_iff_exists_eq.mpr ⟨?_, Fin.last d, Or.inl (by simp)⟩
  refine mem_toSet_iff.mpr (Fin.lastCases ?_ fun k ↦ ?_)
  · simp [hle]
  · simpa using mem_toSet_iff.mp hx k

/-- Extending any point `x ∈ B.toSet` by the upper endpoint `u` yields a boundary point of
`B.snoc l u hle`. -/
theorem mem_boundarySet_snoc_of_eq_right {d : ℕ} {B : ClosedBox d} {l u : ℝ} (hle : l ≤ u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B.toSet) :
    WithLp.toLp 2 (Fin.snoc x.ofLp u) ∈ (B.snoc l u hle).boundarySet := by
  refine mem_boundarySet_iff_exists_eq.mpr ⟨?_, Fin.last d, Or.inr (by simp)⟩
  refine mem_toSet_iff.mpr (Fin.lastCases ?_ fun k ↦ ?_)
  · simp [hle]
  · simpa using mem_toSet_iff.mp hx k

/-- Disjointness of `squareBox x a` from `A.toSet` lifts under `ClosedBox.snoc` for any
appended coordinate `z` and interval `[l, u]`. -/
theorem disjoint_squareBox_snoc_of_disjoint {d : ℕ} {A : ClosedBox d} {l u : ℝ} (hle : l ≤ u)
    {x : EuclideanSpace ℝ (Fin d)} {a : ℝ} (z : ℝ) (hdisj : Disjoint (squareBox x a) A.toSet) :
    Disjoint (squareBox (WithLp.toLp 2 (Fin.snoc x.ofLp z)) a) (A.snoc l u hle).toSet := by
  rw [Set.disjoint_left] at hdisj ⊢
  intro w hw_sq hw_box
  refine hdisj (a := WithLp.toLp 2 (fun i : Fin d ↦ w i.castSucc)) ?_ ?_
  · refine mem_squareBox_iff.mpr fun i ↦ ?_
    simpa using mem_squareBox_iff.mp hw_sq i.castSucc
  · refine mem_toSet_iff.mpr fun i ↦ ?_
    simpa using mem_toSet_iff.mp hw_box i.castSucc

/-- Disjointness of `[z - a / 2, z + a / 2]` from `[l, u]` implies disjointness of the extended
`squareBox` from `(A.snoc l u hle).toSet`. -/
theorem disjoint_squareBox_snoc_of_disjoint_Icc {d : ℕ} {A : ClosedBox d} {l u : ℝ} (hle : l ≤ u)
    (x : EuclideanSpace ℝ (Fin d)) {z a : ℝ}
    (hdisj : Disjoint (Set.Icc (z - a / 2) (z + a / 2)) (Set.Icc l u)) :
    Disjoint (squareBox (WithLp.toLp 2 (Fin.snoc x.ofLp z)) a) (A.snoc l u hle).toSet := by
  rw [Set.disjoint_left] at hdisj ⊢
  intro w hw_sq hw_box
  have h1 := mem_squareBox_iff.mp hw_sq (Fin.last d)
  have h2 := mem_toSet_iff.mp hw_box (Fin.last d)
  simp only [Fin.snoc_last, snoc_lower, snoc_upper] at h1 h2
  exact hdisj h1 h2

/-- Pads a `ClosedBox d₁` to dimension `d₂` by placing `[0, 0]` in coordinates `≥ d₁`. -/
@[expose]
def pad {d₁ : ℕ} (B : ClosedBox d₁) (d₂ : ℕ) : ClosedBox d₂ where
  lower i := if hi : i.val < d₁ then B.lower ⟨i.val, hi⟩ else 0
  upper i := if hi : i.val < d₁ then B.upper ⟨i.val, hi⟩ else 0
  lower_le_upper i := by
    split_ifs with hi
    · exact B.lower_le_upper ⟨i.val, hi⟩
    · exact le_rfl

/-- Definitional unfolding of `ClosedBox.pad`. -/
lemma pad_def {d₁ : ℕ} (B : ClosedBox d₁) (d₂ : ℕ) :
    B.pad d₂ =
      { lower := fun i ↦ if hi : i.val < d₁ then B.lower ⟨i.val, hi⟩ else 0
        upper := fun i ↦ if hi : i.val < d₁ then B.upper ⟨i.val, hi⟩ else 0
        lower_le_upper := fun i ↦ by
          split_ifs with hi
          · exact B.lower_le_upper ⟨i.val, hi⟩
          · exact le_rfl } := rfl

@[simp]
theorem pad_lower_of_lt {d₁ d₂ : ℕ} (B : ClosedBox d₁) {i : Fin d₂} (hi : i.val < d₁) :
    (B.pad d₂).lower i = B.lower ⟨i.val, hi⟩ := by
  simp [pad, hi]

@[simp]
theorem pad_lower_of_le {d₁ d₂ : ℕ} (B : ClosedBox d₁) {i : Fin d₂} (hi : d₁ ≤ i.val) :
    (B.pad d₂).lower i = 0 := by
  simp [pad, not_lt.mpr hi]

@[simp]
theorem pad_upper_of_lt {d₁ d₂ : ℕ} (B : ClosedBox d₁) {i : Fin d₂} (hi : i.val < d₁) :
    (B.pad d₂).upper i = B.upper ⟨i.val, hi⟩ := by
  simp [pad, hi]

@[simp]
theorem pad_upper_of_le {d₁ d₂ : ℕ} (B : ClosedBox d₁) {i : Fin d₂} (hi : d₁ ≤ i.val) :
    (B.pad d₂).upper i = 0 := by
  simp [pad, not_lt.mpr hi]

end ClosedBox

end PaperLib.EuclideanGeometry

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.EuclideanGeometry

section Representations

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Box and strong box representations of simple graphs -/

/-- A `d`-dimensional box representation of `G` (`1 ≤ d`) assigns a `ClosedBox d` to each vertex
so that distinct vertices are adjacent iff their boxes intersect. -/
@[expose]
def IsBoxRepr (G : SimpleGraph V) (d : ℕ) (R : V → ClosedBox d) : Prop :=
  1 ≤ d ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ((R u).toSet ∩ (R v).toSet).Nonempty)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsBoxRepr`. -/
lemma isBoxRepr_def (G : SimpleGraph V) (d : ℕ) (R : V → ClosedBox d) :
    IsBoxRepr G d R =
      (1 ≤ d ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ((R u).toSet ∩ (R v).toSet).Nonempty)) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsBoxRepr`. -/
@[grind =]
theorem isBoxRepr_iff {d : ℕ} {R : V → ClosedBox d} :
    IsBoxRepr G d R ↔
      1 ≤ d ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ((R u).toSet ∩ (R v).toSet).Nonempty) := Iff.rfl

/-- Every box representation takes place in positive dimension `1 ≤ d`. -/
theorem IsBoxRepr.one_le_dim {d : ℕ} {R : V → ClosedBox d} (hR : IsBoxRepr G d R) : 1 ≤ d :=
  hR.1

/-- Distinct vertices are adjacent iff their representing boxes intersect. -/
theorem IsBoxRepr.adj_iff {d : ℕ} {R : V → ClosedBox d} (hR : IsBoxRepr G d R) {u v : V}
    (hne : u ≠ v) : G.Adj u v ↔ ((R u).toSet ∩ (R v).toSet).Nonempty :=
  hR.2 hne

/-- Adjacent vertices have intersecting boxes in any box representation. -/
theorem IsBoxRepr.inter_nonempty_of_adj {d : ℕ} {R : V → ClosedBox d} (hR : IsBoxRepr G d R)
    {u v : V} (hadj : G.Adj u v) : ((R u).toSet ∩ (R v).toSet).Nonempty :=
  (hR.adj_iff hadj.ne).mp hadj

/-- Distinct non-adjacent vertices have disjoint boxes in any box representation. -/
theorem IsBoxRepr.disjoint_of_not_adj {d : ℕ} {R : V → ClosedBox d} (hR : IsBoxRepr G d R)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : Disjoint (R u).toSet (R v).toSet := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  exact mt (hR.adj_iff hne).mpr hnadj

/-- A strong `d`-dimensional box representation of `G` is a box representation `R` in which every
vertex box `R v` has a boundary point `x ∈ (R v).boundarySet` and side length `a > 0` such that
`ClosedBox.squareBox x a` is disjoint from every other box `(R u).toSet` (`u ≠ v`). -/
@[expose]
def IsStrongBoxRepr (G : SimpleGraph V) (d : ℕ) (R : V → ClosedBox d) : Prop :=
  IsBoxRepr G d R ∧
    ∀ v : V, ∃ x ∈ (R v).boundarySet, ∃ a > 0, ∀ ⦃u : V⦄, u ≠ v →
      Disjoint (ClosedBox.squareBox x a) (R u).toSet

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsStrongBoxRepr`. -/
lemma isStrongBoxRepr_def (G : SimpleGraph V) (d : ℕ) (R : V → ClosedBox d) :
    IsStrongBoxRepr G d R =
      (IsBoxRepr G d R ∧
        ∀ v : V, ∃ x ∈ (R v).boundarySet, ∃ a > 0, ∀ ⦃u : V⦄, u ≠ v →
          Disjoint (ClosedBox.squareBox x a) (R u).toSet) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsStrongBoxRepr`. -/
@[grind =]
theorem isStrongBoxRepr_iff {d : ℕ} {R : V → ClosedBox d} :
    IsStrongBoxRepr G d R ↔
      IsBoxRepr G d R ∧
        ∀ v : V, ∃ x ∈ (R v).boundarySet, ∃ a > 0, ∀ ⦃u : V⦄, u ≠ v →
          Disjoint (ClosedBox.squareBox x a) (R u).toSet := Iff.rfl

/-- Underlying box representation of a strong box representation. -/
theorem IsStrongBoxRepr.isBoxRepr {d : ℕ} {R : V → ClosedBox d} (hR : IsStrongBoxRepr G d R) :
    IsBoxRepr G d R := hR.1

/-- Extracting an isolated boundary hypercube witness for vertex `v` in a strong box
representation. -/
theorem IsStrongBoxRepr.exists_boundary_squareBox {d : ℕ} {R : V → ClosedBox d}
    (hR : IsStrongBoxRepr G d R) (v : V) :
    ∃ x ∈ (R v).boundarySet, ∃ a > 0, ∀ ⦃u : V⦄, u ≠ v →
      Disjoint (ClosedBox.squareBox x a) (R u).toSet := hR.2 v

/-- Pulling back a box representation along an induced graph embedding `f : G ↪g H`. -/
theorem Embedding.isBoxRepr (f : G ↪g H) {d : ℕ} {R : W → ClosedBox d} (hR : IsBoxRepr H d R) :
    IsBoxRepr G d (R ∘ f) :=
  ⟨hR.one_le_dim, fun _ _ hne ↦ f.map_adj_iff.symm.trans (hR.adj_iff (f.injective.ne hne))⟩

/-- Pulling back a strong box representation along an induced graph embedding `f : G ↪g H`. -/
theorem Embedding.isStrongBoxRepr (f : G ↪g H) {d : ℕ} {R : W → ClosedBox d}
    (hR : IsStrongBoxRepr H d R) : IsStrongBoxRepr G d (R ∘ f) := by
  refine ⟨Embedding.isBoxRepr f hR.isBoxRepr, fun v ↦ ?_⟩
  obtain ⟨x, hx, a, ha, hdisj⟩ := hR.exists_boundary_squareBox (f v)
  exact ⟨x, hx, a, ha, fun _ hu ↦ hdisj (f.injective.ne hu)⟩

/-- Restricting a box representation to an induced subgraph `G.induce S`. -/
theorem IsBoxRepr.induce {d : ℕ} {R : V → ClosedBox d} (hR : IsBoxRepr G d R) (S : Set V) :
    IsBoxRepr (G.induce S) d (fun v : S ↦ R v.1) :=
  Embedding.isBoxRepr (_root_.SimpleGraph.Embedding.induce S) hR

/-- Restricting a strong box representation to an induced subgraph `G.induce S`. -/
theorem IsStrongBoxRepr.induce {d : ℕ} {R : V → ClosedBox d} (hR : IsStrongBoxRepr G d R)
    (S : Set V) : IsStrongBoxRepr (G.induce S) d (fun v : S ↦ R v.1) :=
  Embedding.isStrongBoxRepr (_root_.SimpleGraph.Embedding.induce S) hR

/-- Padding a box representation from dimension `d₁` to any `d₂ ≥ d₁`. -/
theorem IsBoxRepr.pad {d₁ d₂ : ℕ} {R : V → ClosedBox d₁} (hR : IsBoxRepr G d₁ R)
    (hd : d₁ ≤ d₂) : IsBoxRepr G d₂ (fun v ↦ (R v).pad d₂) := by
  refine ⟨hR.one_le_dim.trans hd, fun u v huv ↦ (hR.adj_iff huv).trans ?_⟩
  rw [ClosedBox.toSet_inter_nonempty_iff, ClosedBox.toSet_inter_nonempty_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · by_cases hi : i.val < d₁
    · simpa [hi] using h ⟨i.val, hi⟩
    · simp [not_lt.mp hi]
  · simpa [i.isLt] using h ⟨i.val, lt_of_lt_of_le i.isLt hd⟩

/-- Padding a strong box representation from dimension `d₁` to any `d₂ ≥ d₁`. -/
theorem IsStrongBoxRepr.pad {d₁ d₂ : ℕ} {R : V → ClosedBox d₁} (hR : IsStrongBoxRepr G d₁ R)
    (hd : d₁ ≤ d₂) : IsStrongBoxRepr G d₂ (fun v ↦ (R v).pad d₂) := by
  refine ⟨hR.isBoxRepr.pad hd, fun v ↦ ?_⟩
  obtain ⟨x, hx, a, ha, hdisj⟩ := hR.exists_boundary_squareBox v
  let x' : EuclideanSpace ℝ (Fin d₂) :=
    WithLp.toLp 2 fun i : Fin d₂ ↦ if hi : i.val < d₁ then x ⟨i.val, hi⟩ else 0
  refine ⟨x', ?_, a, ha, fun u huv ↦ ?_⟩
  · obtain ⟨hx_mem, i₀, hi₀⟩ := ClosedBox.mem_boundarySet_iff_exists_eq.mp hx
    refine ClosedBox.mem_boundarySet_iff_exists_eq.mpr ⟨?_, ⟨i₀.val, lt_of_lt_of_le i₀.isLt hd⟩, ?_⟩
    · refine ClosedBox.mem_toSet_iff.mpr fun i ↦ ?_
      by_cases hi : i.val < d₁
      · have hx_i := ClosedBox.mem_toSet_iff.mp hx_mem ⟨i.val, hi⟩
        simpa [x', hi] using hx_i
      · have hle : d₁ ≤ i.val := not_lt.mp hi
        dsimp only [x']
        simp [hi, hle]
    · simpa [x', i₀.isLt] using hi₀
  · rw [Set.disjoint_left]
    intro w hw_sq hw_box
    let w' : EuclideanSpace ℝ (Fin d₁) :=
      WithLp.toLp 2 fun i : Fin d₁ ↦ w ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
    have hw'_sq : w' ∈ ClosedBox.squareBox x a := ClosedBox.mem_squareBox_iff.mpr fun i ↦ by
      have hwi := ClosedBox.mem_squareBox_iff.mp hw_sq ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
      simpa [w', x', i.isLt] using hwi
    have hw'_box : w' ∈ (R u).toSet := ClosedBox.mem_toSet_iff.mpr fun i ↦ by
      have hwi := ClosedBox.mem_toSet_iff.mp hw_box ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
      simpa [w', i.isLt] using hwi
    exact Set.disjoint_left.mp (hdisj huv) hw'_sq hw'_box

end Representations

section BoxicityInvariants

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Boxicity and strong boxicity invariants -/

/-- The boxicity of `G`, defined as the least positive dimension `d` in which `G` admits a
`ClosedBox d` intersection representation (taking the value `0` when no finite representation
exists). -/
@[expose]
noncomputable def boxicity (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | ∃ R, IsBoxRepr G d R}

/-- Definitional unfolding of `PaperLib.SimpleGraph.boxicity`. -/
lemma boxicity_def (G : SimpleGraph V) :
    boxicity G = sInf {d : ℕ | ∃ R, IsBoxRepr G d R} := rfl

/-- The strong boxicity of `G`, defined as the least positive dimension `d` in which `G` admits a
strong `ClosedBox d` representation (taking the value `0` when no finite strong representation
exists). -/
@[expose]
noncomputable def strongBoxicity (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | ∃ R, IsStrongBoxRepr G d R}

/-- Definitional unfolding of `PaperLib.SimpleGraph.strongBoxicity`. -/
lemma strongBoxicity_def (G : SimpleGraph V) :
    strongBoxicity G = sInf {d : ℕ | ∃ R, IsStrongBoxRepr G d R} := rfl

/-- Any `d`-dimensional box representation of `G` witnesses `boxicity G ≤ d`. -/
theorem IsBoxRepr.boxicity_le {d : ℕ} {R : V → ClosedBox d} (hR : IsBoxRepr G d R) :
    boxicity G ≤ d :=
  Nat.sInf_le ⟨R, hR⟩

/-- Any strong `d`-dimensional box representation of `G` witnesses `strongBoxicity G ≤ d`. -/
theorem IsStrongBoxRepr.strongBoxicity_le {d : ℕ} {R : V → ClosedBox d}
    (hR : IsStrongBoxRepr G d R) : strongBoxicity G ≤ d :=
  Nat.sInf_le ⟨R, hR⟩

/-- Roberts' finite existence construction: every finite simple graph admits a box representation in
`max 1 (Nat.card V)` dimensions (`[0, 0]` at `v`, `[0, 1]` at neighbors, `[1, 1]` at
non-neighbors). -/
theorem exists_isBoxRepr_card_of_finite [Finite V] (G : SimpleGraph V) :
    ∃ R : V → ClosedBox (max 1 (Nat.card V)), IsBoxRepr G (max 1 (Nat.card V)) R := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let n : ℕ := Nat.card V
  let d : ℕ := max 1 n
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  let R : V → ClosedBox d := fun v ↦
    { lower := fun i ↦
        if hi : i.val < n then
          let w := e.symm ⟨i.val, hi⟩
          if v = w ∨ G.Adj v w then 0 else 1
        else 0
      upper := fun i ↦
        if hi : i.val < n then
          let w := e.symm ⟨i.val, hi⟩
          if v = w then 0 else 1
        else 0
      lower_le_upper := fun i ↦ by
        dsimp only
        split_ifs <;> simp_all }
  refine ⟨R, le_max_left 1 n, fun u v huv ↦ ?_⟩
  rw [ClosedBox.toSet_inter_nonempty_iff_le]
  constructor
  · intro hadj i
    by_cases hi : i.val < n
    · let w := e.symm ⟨i.val, hi⟩
      by_cases hwu : u = w
      · simp only [R, hi, ↓reduceDIte]
        change (if u = w ∨ G.Adj u w then (0 : ℝ) else 1) ≤ (if v = w then 0 else 1) ∧
          (if v = w ∨ G.Adj v w then (0 : ℝ) else 1) ≤ (if u = w then 0 else 1)
        rw [← hwu]
        simp [huv.symm, hadj.symm]
      · by_cases hwv : v = w
        · simp only [R, hi, ↓reduceDIte]
          change (if u = w ∨ G.Adj u w then (0 : ℝ) else 1) ≤ (if v = w then 0 else 1) ∧
            (if v = w ∨ G.Adj v w then (0 : ℝ) else 1) ≤ (if u = w then 0 else 1)
          rw [← hwv]
          simp [huv, hadj]
        · simp only [R, hi, ↓reduceDIte]
          change (if u = w ∨ G.Adj u w then (0 : ℝ) else 1) ≤ (if v = w then 0 else 1) ∧
            (if v = w ∨ G.Adj v w then (0 : ℝ) else 1) ≤ (if u = w then 0 else 1)
          simp only [hwu, false_or, hwv, ↓reduceIte]
          split_ifs <;> norm_num
    · simp [R, hi]
  · intro h
    let i : Fin d := ⟨(e u).val, lt_of_lt_of_le (e u).isLt (le_max_right 1 n)⟩
    have hi : i.val < n := (e u).isLt
    have hwu : e.symm ⟨i.val, hi⟩ = u := by simp [i]
    by_contra hnadj
    have hi_le := h i
    simp only [R, hi, ↓reduceDIte, hwu] at hi_le
    simp only [true_or, ↓reduceIte, huv.symm, mt Adj.symm hnadj, or_self] at hi_le
    linarith

/-- Extending a `d`-dimensional box representation of a finite graph by intervals `[0, i]` and
`[i, n]` in `d + 2` dimensions produces a strong box representation. -/
theorem IsBoxRepr.toIsStrongBoxRepr_add_two [Finite V] {d : ℕ} {R : V → ClosedBox d}
    (hR : IsBoxRepr G d R) :
    ∃ R' : V → ClosedBox (d + 2), IsStrongBoxRepr G (d + 2) R' := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let n : ℕ := Nat.card V
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  let R' : V → ClosedBox (d + 2) := fun v ↦
    ((R v).snoc 0 ((e v).val : ℝ) (Nat.cast_nonneg _)).snoc
      ((e v).val : ℝ) (n : ℝ) (Nat.cast_le.mpr (e v).isLt.le)
  have hR'_box : IsBoxRepr G (d + 2) R' := by
    refine ⟨by omega, fun u v huv ↦ (hR.adj_iff huv).trans ?_⟩
    dsimp only [R']
    rw [ClosedBox.toSet_snoc_inter_nonempty_iff, ClosedBox.toSet_snoc_inter_nonempty_iff]
    have h0 : (Set.Icc (0 : ℝ) ((e u).val : ℝ) ∩ Set.Icc (0 : ℝ) ((e v).val : ℝ)).Nonempty :=
      ⟨0, ⟨le_rfl, Nat.cast_nonneg _⟩, ⟨le_rfl, Nat.cast_nonneg _⟩⟩
    have hn : (Set.Icc ((e u).val : ℝ) (n : ℝ) ∩ Set.Icc ((e v).val : ℝ) (n : ℝ)).Nonempty :=
      ⟨(n : ℝ), ⟨Nat.cast_le.mpr (e u).isLt.le, le_rfl⟩,
        ⟨Nat.cast_le.mpr (e v).isLt.le, le_rfl⟩⟩
    tauto
  refine ⟨R', hR'_box, fun v ↦ ?_⟩
  obtain ⟨x, hx⟩ := ClosedBox.boundarySet_nonempty hR.one_le_dim (R v)
  have hx_mem : x ∈ (R v).toSet := (ClosedBox.mem_boundarySet_iff.mp hx).1
  let kv : ℝ := ((e v).val : ℝ)
  let y₁ : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.snoc x.ofLp kv)
  let y₂ : EuclideanSpace ℝ (Fin (d + 2)) := WithLp.toLp 2 (Fin.snoc y₁.ofLp kv)
  have hy₁_mem : y₁ ∈ ((R v).snoc 0 kv (Nat.cast_nonneg _)).toSet :=
    (ClosedBox.mem_boundarySet_iff.mp (ClosedBox.mem_boundarySet_snoc_of_eq_right
      (Nat.cast_nonneg _) hx_mem)).1
  have hy₂_mem : y₂ ∈ (R' v).boundarySet :=
    ClosedBox.mem_boundarySet_snoc_of_eq_left (Nat.cast_le.mpr (e v).isLt.le) hy₁_mem
  refine ⟨y₂, hy₂_mem, 1, zero_lt_one, fun u huv ↦ ?_⟩
  have hene : (e u).val ≠ (e v).val := Fin.val_ne_of_ne (e.injective.ne huv)
  rcases Nat.lt_or_gt_of_ne hene with hlt | hgt
  · have hle : ((e u).val : ℝ) + 1 ≤ kv := by
      dsimp only [kv]
      have hnat : (e u).val + 1 ≤ (e v).val := hlt
      exact_mod_cast hnat
    have hdisj₁ : Disjoint (ClosedBox.squareBox y₁ 1)
        ((R u).snoc 0 ((e u).val : ℝ) (Nat.cast_nonneg _)).toSet := by
      refine ClosedBox.disjoint_squareBox_snoc_of_disjoint_Icc (Nat.cast_nonneg _) x ?_
      rw [Set.disjoint_left]
      intro z hz1 hz2
      simp only [Set.mem_Icc] at hz1 hz2
      linarith
    exact ClosedBox.disjoint_squareBox_snoc_of_disjoint (Nat.cast_le.mpr (e u).isLt.le) kv hdisj₁
  · have hle : kv + 1 ≤ ((e u).val : ℝ) := by
      dsimp only [kv]
      have hnat : (e v).val + 1 ≤ (e u).val := hgt
      exact_mod_cast hnat
    refine ClosedBox.disjoint_squareBox_snoc_of_disjoint_Icc
      (Nat.cast_le.mpr (e u).isLt.le) y₁ ?_
    rw [Set.disjoint_left]
    intro z hz1 hz2
    simp only [Set.mem_Icc] at hz1 hz2
    linarith

/-- Every finite simple graph admits a box representation in `boxicity G` dimensions. -/
theorem exists_isBoxRepr_boxicity [Finite V] (G : SimpleGraph V) :
    ∃ R : V → ClosedBox (boxicity G), IsBoxRepr G (boxicity G) R := by
  have hne : {d : ℕ | ∃ R, IsBoxRepr G d R}.Nonempty :=
    let ⟨R, hR⟩ := exists_isBoxRepr_card_of_finite G; ⟨_, R, hR⟩
  exact Nat.sInf_mem hne

/-- Every finite simple graph admits a strong box representation in `strongBoxicity G`
dimensions. -/
theorem exists_isStrongBoxRepr_strongBoxicity [Finite V] (G : SimpleGraph V) :
    ∃ R : V → ClosedBox (strongBoxicity G), IsStrongBoxRepr G (strongBoxicity G) R := by
  obtain ⟨R, hR⟩ := exists_isBoxRepr_boxicity G
  obtain ⟨R', hR'⟩ := hR.toIsStrongBoxRepr_add_two
  have hne : {d : ℕ | ∃ R, IsStrongBoxRepr G d R}.Nonempty := ⟨_, R', hR'⟩
  exact Nat.sInf_mem hne

/-- Every finite simple graph has boxicity at least `1`. -/
theorem one_le_boxicity [Finite V] (G : SimpleGraph V) : 1 ≤ boxicity G :=
  (exists_isBoxRepr_boxicity G).choose_spec.one_le_dim

/-- Every finite simple graph has strong boxicity at least `1`. -/
theorem one_le_strongBoxicity [Finite V] (G : SimpleGraph V) : 1 ≤ strongBoxicity G :=
  (exists_isStrongBoxRepr_strongBoxicity G).choose_spec.isBoxRepr.one_le_dim

/-- On a finite vertex type, `boxicity G ≤ d` iff `G` admits a `d`-dimensional box
representation. -/
theorem boxicity_le_iff [Finite V] {d : ℕ} :
    boxicity G ≤ d ↔ ∃ R : V → ClosedBox d, IsBoxRepr G d R := by
  refine ⟨fun h ↦ ?_, fun ⟨R, hR⟩ ↦ hR.boxicity_le⟩
  obtain ⟨R, hR⟩ := exists_isBoxRepr_boxicity G
  exact ⟨fun v ↦ (R v).pad d, hR.pad h⟩

/-- On a finite vertex type, `strongBoxicity G ≤ d` iff `G` admits a strong `d`-dimensional box
representation. -/
theorem strongBoxicity_le_iff [Finite V] {d : ℕ} :
    strongBoxicity G ≤ d ↔ ∃ R : V → ClosedBox d, IsStrongBoxRepr G d R := by
  refine ⟨fun h ↦ ?_, fun ⟨R, hR⟩ ↦ hR.strongBoxicity_le⟩
  obtain ⟨R, hR⟩ := exists_isStrongBoxRepr_strongBoxicity G
  exact ⟨fun v ↦ (R v).pad d, hR.pad h⟩

/-- On a finite vertex type, `boxicity G ≤ strongBoxicity G`. -/
theorem boxicity_le_strongBoxicity [Finite V] (G : SimpleGraph V) :
    boxicity G ≤ strongBoxicity G :=
  (exists_isStrongBoxRepr_strongBoxicity G).choose_spec.isBoxRepr.boxicity_le

/-- On a finite vertex type, `strongBoxicity G ≤ boxicity G + 2`. -/
theorem strongBoxicity_le_boxicity_add_two [Finite V] (G : SimpleGraph V) :
    strongBoxicity G ≤ boxicity G + 2 := by
  obtain ⟨R, hR⟩ := exists_isBoxRepr_boxicity G
  obtain ⟨R', hR'⟩ := hR.toIsStrongBoxRepr_add_two
  exact hR'.strongBoxicity_le

/-- On a finite vertex type, `boxicity G ≤ 1` iff `G` is an interval graph. -/
theorem boxicity_le_one_iff_isIntervalGraph [Finite V] :
    boxicity G ≤ 1 ↔ PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph G := by
  rw [boxicity_le_iff,
    PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_iff_exists_isClosedIntervalRepr]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨fun v ↦ (R v).lower 0, fun v ↦ (R v).upper 0,
      fun v ↦ (R v).lower_le_upper 0, fun u v huv ↦ (hR.adj_iff huv).trans ?_⟩
    rw [ClosedBox.toSet_inter_nonempty_iff, Set.Icc_inter_Icc, Set.nonempty_Icc]
    exact ⟨fun h ↦ h 0, fun h i ↦ Fin.fin_one_eq_zero i ▸ h⟩
  · rintro ⟨l, r, hlr⟩
    refine ⟨fun v ↦ ⟨fun _ ↦ l v, fun _ ↦ r v, fun _ ↦ hlr.le v⟩,
      le_rfl, fun u v huv ↦ (hlr.adj_iff huv).trans ?_⟩
    rw [ClosedBox.toSet_inter_nonempty_iff, Set.Icc_inter_Icc, Set.nonempty_Icc]
    exact ⟨fun h _ ↦ h, fun h ↦ h 0⟩

/-- On a finite vertex type, `boxicity G = 1` iff `G` is an interval graph. -/
theorem boxicity_eq_one_iff_isIntervalGraph [Finite V] :
    boxicity G = 1 ↔ PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph G := by
  rw [← boxicity_le_one_iff_isIntervalGraph]
  exact ⟨le_of_eq, fun h ↦ le_antisymm h (one_le_boxicity G)⟩

/-- Boxicity is monotone under induced graph embeddings `f : G ↪g H` on a finite host. -/
theorem Embedding.boxicity_le [Finite W] (f : G ↪g H) : boxicity G ≤ boxicity H :=
  (Embedding.isBoxRepr f (exists_isBoxRepr_boxicity H).choose_spec).boxicity_le

/-- Strong boxicity is monotone under induced graph embeddings `f : G ↪g H` on a finite host. -/
theorem Embedding.strongBoxicity_le [Finite W] (f : G ↪g H) :
    strongBoxicity G ≤ strongBoxicity H :=
  (Embedding.isStrongBoxRepr f
    (exists_isStrongBoxRepr_strongBoxicity H).choose_spec).strongBoxicity_le

/-- Graph isomorphisms preserve boxicity unconditionally. -/
theorem Iso.boxicity_eq (e : G ≃g H) : boxicity G = boxicity H := by
  have hset : {d : ℕ | ∃ R, IsBoxRepr G d R} = {d : ℕ | ∃ R, IsBoxRepr H d R} := by
    ext d
    exact ⟨fun ⟨R, hR⟩ ↦ ⟨R ∘ e.symm, Embedding.isBoxRepr e.symm.toEmbedding hR⟩,
      fun ⟨R, hR⟩ ↦ ⟨R ∘ e, Embedding.isBoxRepr e.toEmbedding hR⟩⟩
  rw [boxicity_def, boxicity_def, hset]

/-- Graph isomorphisms preserve strong boxicity unconditionally. -/
theorem Iso.strongBoxicity_eq (e : G ≃g H) : strongBoxicity G = strongBoxicity H := by
  have hset : {d : ℕ | ∃ R, IsStrongBoxRepr G d R} = {d : ℕ | ∃ R, IsStrongBoxRepr H d R} := by
    ext d
    exact ⟨fun ⟨R, hR⟩ ↦ ⟨R ∘ e.symm, Embedding.isStrongBoxRepr e.symm.toEmbedding hR⟩,
      fun ⟨R, hR⟩ ↦ ⟨R ∘ e, Embedding.isStrongBoxRepr e.toEmbedding hR⟩⟩
  rw [strongBoxicity_def, strongBoxicity_def, hset]

end BoxicityInvariants

end PaperLib.SimpleGraph
