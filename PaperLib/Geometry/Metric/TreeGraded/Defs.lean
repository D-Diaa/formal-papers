module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import TauCeti.Topology.MetricSpace.Length

/-!
# Simple Geodesic Triangles and Tree-Graded Metric Spaces

This module defines simple closed geodesic triangles (`Metric.IsSimpleGeodesicTriangle`) and
Druţu–Sapir tree-graded metric spaces (`Metric.IsTreeGradedSpace`) on general metric spaces,
together with their core API, isometric invariance, the obstruction barring simple geodesic
triangles in metric trees (`Metric.IsRealTree.not_isSimpleGeodesicTriangle`), the singleton
tree-grading of every metric tree (`Metric.IsRealTree.isTreeGradedSpace_singletons`), and
nontrivial positive and negative witnesses on $\mathbb{R}$ and the $\ell^\infty$ plane
$\mathbb{R} \times \mathbb{R}$.

## Main declarations

- `Metric.IsSimpleGeodesicTriangle`, `Metric.isSimpleGeodesicTriangle_def`,
  `Metric.isSimpleGeodesicTriangle_iff`, `Metric.IsSimpleGeodesicTriangle.comp_isometry`,
  `IsometryEquiv.isSimpleGeodesicTriangle_iff`: simple geodesic triangles and isometric transport.
- `Metric.IsTreeGradedSpace`, `Metric.isTreeGradedSpace_def`, `Metric.isTreeGradedSpace_iff`,
  `Metric.IsTreeGradedSpace.of_isometryEquiv`, `IsometryEquiv.isTreeGradedSpace_iff`:
  Druţu–Sapir tree-graded metric spaces and isometric invariance.
- `Metric.IsRealTree.not_isSimpleGeodesicTriangle`,
  `Metric.IsRealTree.isTreeGradedSpace_singletons`: metric trees have no simple geodesic triangles
  and are tree-graded with respect to their singleton pieces.
- `Metric.isTreeGradedSpace_real_singletons`, `Metric.isSimpleGeodesicTriangle_prod_real`,
  `Metric.not_isTreeGradedSpace_prod_real_singletons`: nontrivial positive and negative witnesses
  on $\mathbb{R}$ and $\mathbb{R} \times \mathbb{R}$.
-/

@[expose] public section

open Set

namespace Metric

/-! ### Simple Geodesic Triangles -/

section SimpleGeodesicTriangle

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A *simple geodesic triangle* in a metric space `X` consists of three distinct vertices
`x, y, z : X` and three geodesic segments `γ₁` from `x` to `y`, `γ₂` from `y` to `z`, and
`γ₃` from `z` to `x` whose open interiors `γᵢ '' Set.Ioo 0 1` are pairwise disjoint and avoid
the vertex set `{x, y, z}`. -/
def IsSimpleGeodesicTriangle (γ₁ γ₂ γ₃ : ℝ → X) (x y z : X) : Prop :=
  TauCeti.IsGeodesicSegment γ₁ x y ∧
  TauCeti.IsGeodesicSegment γ₂ y z ∧
  TauCeti.IsGeodesicSegment γ₃ z x ∧
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
  Disjoint (γ₁ '' Ioo (0 : ℝ) 1) (γ₂ '' Ioo (0 : ℝ) 1) ∧
  Disjoint (γ₂ '' Ioo (0 : ℝ) 1) (γ₃ '' Ioo (0 : ℝ) 1) ∧
  Disjoint (γ₃ '' Ioo (0 : ℝ) 1) (γ₁ '' Ioo (0 : ℝ) 1) ∧
  Disjoint (γ₁ '' Ioo (0 : ℝ) 1) ({x, y, z} : Set X) ∧
  Disjoint (γ₂ '' Ioo (0 : ℝ) 1) ({x, y, z} : Set X) ∧
  Disjoint (γ₃ '' Ioo (0 : ℝ) 1) ({x, y, z} : Set X)

/-- Definitional unfolding of `Metric.IsSimpleGeodesicTriangle`. -/
theorem isSimpleGeodesicTriangle_def (γ₁ γ₂ γ₃ : ℝ → X) (x y z : X) :
    IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z =
      (TauCeti.IsGeodesicSegment γ₁ x y ∧
      TauCeti.IsGeodesicSegment γ₂ y z ∧
      TauCeti.IsGeodesicSegment γ₃ z x ∧
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      Disjoint (γ₁ '' Ioo (0 : ℝ) 1) (γ₂ '' Ioo (0 : ℝ) 1) ∧
      Disjoint (γ₂ '' Ioo (0 : ℝ) 1) (γ₃ '' Ioo (0 : ℝ) 1) ∧
      Disjoint (γ₃ '' Ioo (0 : ℝ) 1) (γ₁ '' Ioo (0 : ℝ) 1) ∧
      Disjoint (γ₁ '' Ioo (0 : ℝ) 1) ({x, y, z} : Set X) ∧
      Disjoint (γ₂ '' Ioo (0 : ℝ) 1) ({x, y, z} : Set X) ∧
      Disjoint (γ₃ '' Ioo (0 : ℝ) 1) ({x, y, z} : Set X)) := rfl

/-- Characterization of `Metric.IsSimpleGeodesicTriangle`. -/
@[simp, grind =]
theorem isSimpleGeodesicTriangle_iff {γ₁ γ₂ γ₃ : ℝ → X} {x y z : X} :
    IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z ↔
      TauCeti.IsGeodesicSegment γ₁ x y ∧
      TauCeti.IsGeodesicSegment γ₂ y z ∧
      TauCeti.IsGeodesicSegment γ₃ z x ∧
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      Disjoint (γ₁ '' Ioo (0 : ℝ) 1) (γ₂ '' Ioo (0 : ℝ) 1) ∧
      Disjoint (γ₂ '' Ioo (0 : ℝ) 1) (γ₃ '' Ioo (0 : ℝ) 1) ∧
      Disjoint (γ₃ '' Ioo (0 : ℝ) 1) (γ₁ '' Ioo (0 : ℝ) 1) ∧
      Disjoint (γ₁ '' Ioo (0 : ℝ) 1) ({x, y, z} : Set X) ∧
      Disjoint (γ₂ '' Ioo (0 : ℝ) 1) ({x, y, z} : Set X) ∧
      Disjoint (γ₃ '' Ioo (0 : ℝ) 1) ({x, y, z} : Set X) := Iff.rfl

namespace IsSimpleGeodesicTriangle

variable {γ₁ γ₂ γ₃ : ℝ → X} {x y z : X}

theorem isGeodesicSegment₁ (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) :
    TauCeti.IsGeodesicSegment γ₁ x y := h.1

theorem isGeodesicSegment₂ (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) :
    TauCeti.IsGeodesicSegment γ₂ y z := h.2.1

theorem isGeodesicSegment₃ (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) :
    TauCeti.IsGeodesicSegment γ₃ z x := h.2.2.1

theorem ne_xy (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) : x ≠ y := h.2.2.2.1

theorem ne_yz (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) : y ≠ z := h.2.2.2.2.1

theorem ne_zx (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) : z ≠ x := h.2.2.2.2.2.1

theorem disjoint₁₂ (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) :
    Disjoint (γ₁ '' Ioo (0 : ℝ) 1) (γ₂ '' Ioo (0 : ℝ) 1) := h.2.2.2.2.2.2.1

theorem disjoint₂₃ (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) :
    Disjoint (γ₂ '' Ioo (0 : ℝ) 1) (γ₃ '' Ioo (0 : ℝ) 1) := h.2.2.2.2.2.2.2.1

theorem disjoint₃₁ (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) :
    Disjoint (γ₃ '' Ioo (0 : ℝ) 1) (γ₁ '' Ioo (0 : ℝ) 1) := h.2.2.2.2.2.2.2.2.1

theorem disjoint_vertices₁ (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) :
    Disjoint (γ₁ '' Ioo (0 : ℝ) 1) ({x, y, z} : Set X) := h.2.2.2.2.2.2.2.2.2.1

theorem disjoint_vertices₂ (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) :
    Disjoint (γ₂ '' Ioo (0 : ℝ) 1) ({x, y, z} : Set X) := h.2.2.2.2.2.2.2.2.2.2.1

theorem disjoint_vertices₃ (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) :
    Disjoint (γ₃ '' Ioo (0 : ℝ) 1) ({x, y, z} : Set X) := h.2.2.2.2.2.2.2.2.2.2.2

/-- Transport of a simple geodesic triangle along an isometry `f : X → Y`. -/
theorem comp_isometry (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) {f : X → Y}
    (hf : Isometry f) :
    IsSimpleGeodesicTriangle (f ∘ γ₁) (f ∘ γ₂) (f ∘ γ₃) (f x) (f y) (f z) := by
  have himg : ({f x, f y, f z} : Set Y) = f '' ({x, y, z} : Set X) := by
    simp [image_insert_eq, image_singleton]
  refine ⟨h.isGeodesicSegment₁.comp_isometry hf, h.isGeodesicSegment₂.comp_isometry hf,
    h.isGeodesicSegment₃.comp_isometry hf, hf.injective.ne h.ne_xy, hf.injective.ne h.ne_yz,
    hf.injective.ne h.ne_zx, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [image_comp, himg]
  · exact Set.disjoint_image_of_injective hf.injective h.disjoint₁₂
  · exact Set.disjoint_image_of_injective hf.injective h.disjoint₂₃
  · exact Set.disjoint_image_of_injective hf.injective h.disjoint₃₁
  · exact Set.disjoint_image_of_injective hf.injective h.disjoint_vertices₁
  · exact Set.disjoint_image_of_injective hf.injective h.disjoint_vertices₂
  · exact Set.disjoint_image_of_injective hf.injective h.disjoint_vertices₃

/-- Cyclic rotation of a simple geodesic triangle `(γ₁, γ₂, γ₃; x, y, z)` to
`(γ₂, γ₃, γ₁; y, z, x)`. -/
theorem rotate (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) :
    IsSimpleGeodesicTriangle γ₂ γ₃ γ₁ y z x := by
  have hset : ({y, z, x} : Set X) = ({x, y, z} : Set X) := by ext w; simp [or_comm, or_left_comm]
  exact ⟨h.isGeodesicSegment₂, h.isGeodesicSegment₃, h.isGeodesicSegment₁,
    h.ne_yz, h.ne_zx, h.ne_xy, h.disjoint₂₃, h.disjoint₃₁, h.disjoint₁₂,
    hset.symm ▸ h.disjoint_vertices₂, hset.symm ▸ h.disjoint_vertices₃,
    hset.symm ▸ h.disjoint_vertices₁⟩

/-- Orientation reversal of a simple geodesic triangle `(γ₁, γ₂, γ₃; x, y, z)` to
`(γ₁.reverse, γ₃.reverse, γ₂.reverse; y, x, z)`. -/
theorem reverse (h : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) :
    IsSimpleGeodesicTriangle (fun t ↦ γ₁ (1 - t)) (fun t ↦ γ₃ (1 - t)) (fun t ↦ γ₂ (1 - t))
      y x z := by
  have hrev : ∀ γ : ℝ → X, (fun t ↦ γ (1 - t)) '' Ioo (0 : ℝ) 1 = γ '' Ioo (0 : ℝ) 1 := fun γ ↦ by
    ext w; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
  have hset : ({y, x, z} : Set X) = ({x, y, z} : Set X) := by ext w; simp [or_left_comm]
  refine ⟨h.isGeodesicSegment₁.reverse, h.isGeodesicSegment₃.reverse, h.isGeodesicSegment₂.reverse,
    h.ne_xy.symm, h.ne_zx.symm, h.ne_yz.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrev, hrev]; exact h.disjoint₃₁.symm
  · rw [hrev, hrev]; exact h.disjoint₂₃.symm
  · rw [hrev, hrev]; exact h.disjoint₁₂.symm
  · rw [hrev, hset]; exact h.disjoint_vertices₁
  · rw [hrev, hset]; exact h.disjoint_vertices₃
  · rw [hrev, hset]; exact h.disjoint_vertices₂

end IsSimpleGeodesicTriangle

/-- Isometric equivalences preserve simple geodesic triangles. -/
theorem _root_.IsometryEquiv.isSimpleGeodesicTriangle_iff (e : X ≃ᵢ Y)
    {γ₁ γ₂ γ₃ : ℝ → X} {x y z : X} :
    IsSimpleGeodesicTriangle (e ∘ γ₁) (e ∘ γ₂) (e ∘ γ₃) (e x) (e y) (e z) ↔
      IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_isometry e.isometry⟩
  have h' := h.comp_isometry e.symm.isometry
  have hc : ∀ γ : ℝ → X, e.symm ∘ (e ∘ γ) = γ := fun γ ↦ funext fun t ↦ e.symm_apply_apply (γ t)
  simpa only [hc, e.symm_apply_apply] using h'

end SimpleGeodesicTriangle

/-! ### Tree-Graded Metric Spaces -/

section TreeGradedSpace

/-- A metric space `X` is *tree-graded* with respect to a family of subsets `pieces : I → Set X`
(in the sense of Druţu–Sapir) if:
- (T0) `X` is geodesic, and every piece `pieces i` is closed, nonempty, and geodesically convex;
- (T1) distinct pieces intersect in at most one point;
- (T2) every simple geodesic triangle in `X` is contained in a single piece `pieces i`. -/
def IsTreeGradedSpace (X : Type*) [MetricSpace X] {I : Type*} (pieces : I → Set X) : Prop :=
  (TauCeti.IsGeodesicSpace X ∧
    ∀ i, IsClosed (pieces i) ∧ (pieces i).Nonempty ∧
      ∀ x ∈ pieces i, ∀ y ∈ pieces i,
        ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ pieces i) ∧
  (∀ i j, i ≠ j → (pieces i ∩ pieces j).Subsingleton) ∧
  (∀ γ₁ γ₂ γ₃ x y z, IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z →
    ∃ i, (γ₁ '' Icc (0 : ℝ) 1 ∪ γ₂ '' Icc (0 : ℝ) 1 ∪ γ₃ '' Icc (0 : ℝ) 1) ⊆ pieces i)

/-- Definitional unfolding of `Metric.IsTreeGradedSpace`. -/
theorem isTreeGradedSpace_def (X : Type*) [MetricSpace X] {I : Type*} (pieces : I → Set X) :
    IsTreeGradedSpace X pieces =
      ((TauCeti.IsGeodesicSpace X ∧
        ∀ i, IsClosed (pieces i) ∧ (pieces i).Nonempty ∧
          ∀ x ∈ pieces i, ∀ y ∈ pieces i,
            ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ pieces i) ∧
      (∀ i j, i ≠ j → (pieces i ∩ pieces j).Subsingleton) ∧
      (∀ γ₁ γ₂ γ₃ x y z, IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z →
        ∃ i, (γ₁ '' Icc (0 : ℝ) 1 ∪ γ₂ '' Icc (0 : ℝ) 1 ∪ γ₃ '' Icc (0 : ℝ) 1) ⊆ pieces i)) :=
  rfl

/-- Characterization of `Metric.IsTreeGradedSpace`. -/
@[simp, grind =]
theorem isTreeGradedSpace_iff {X : Type*} [MetricSpace X] {I : Type*} {pieces : I → Set X} :
    IsTreeGradedSpace X pieces ↔
      (TauCeti.IsGeodesicSpace X ∧
        ∀ i, IsClosed (pieces i) ∧ (pieces i).Nonempty ∧
          ∀ x ∈ pieces i, ∀ y ∈ pieces i,
            ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ pieces i) ∧
      (∀ i j, i ≠ j → (pieces i ∩ pieces j).Subsingleton) ∧
      (∀ γ₁ γ₂ γ₃ x y z, IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z →
        ∃ i, (γ₁ '' Icc (0 : ℝ) 1 ∪ γ₂ '' Icc (0 : ℝ) 1 ∪ γ₃ '' Icc (0 : ℝ) 1) ⊆ pieces i) :=
  Iff.rfl

namespace IsTreeGradedSpace

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {I : Type*} {pieces : I → Set X}

theorem isGeodesicSpace (h : IsTreeGradedSpace X pieces) : TauCeti.IsGeodesicSpace X := h.1.1

theorem isClosed_piece (h : IsTreeGradedSpace X pieces) (i : I) : IsClosed (pieces i) :=
  (h.1.2 i).1

theorem nonempty_piece (h : IsTreeGradedSpace X pieces) (i : I) : (pieces i).Nonempty :=
  (h.1.2 i).2.1

theorem exists_geodesicSegment_mem_piece (h : IsTreeGradedSpace X pieces) (i : I)
    {x y : X} (hx : x ∈ pieces i) (hy : y ∈ pieces i) :
    ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ pieces i :=
  (h.1.2 i).2.2 x hx y hy

theorem subsingleton_inter (h : IsTreeGradedSpace X pieces) {i j : I} (hij : i ≠ j) :
    (pieces i ∩ pieces j).Subsingleton :=
  h.2.1 i j hij

theorem exists_piece_of_isSimpleGeodesicTriangle (h : IsTreeGradedSpace X pieces)
    {γ₁ γ₂ γ₃ : ℝ → X} {x y z : X} (htri : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z) :
    ∃ i, (γ₁ '' Icc (0 : ℝ) 1 ∪ γ₂ '' Icc (0 : ℝ) 1 ∪ γ₃ '' Icc (0 : ℝ) 1) ⊆ pieces i :=
  h.2.2 γ₁ γ₂ γ₃ x y z htri

/-- Transport of a tree-graded structure along an isometric equivalence `e : X ≃ᵢ Y`. -/
theorem of_isometryEquiv (h : IsTreeGradedSpace X pieces) (e : X ≃ᵢ Y) :
    IsTreeGradedSpace Y (fun i ↦ e '' pieces i) := by
  have _ : TauCeti.IsGeodesicSpace X := h.isGeodesicSpace
  refine ⟨⟨TauCeti.IsGeodesicSpace.of_isometryEquiv e, fun i ↦ ?_⟩, fun i j hij ↦ ?_,
    fun γ₁ γ₂ γ₃ x y z htri ↦ ?_⟩
  · refine ⟨(e.toHomeomorph.isClosed_image).mpr (h.isClosed_piece i),
      (h.nonempty_piece i).image e, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨γ, hγ, hmem⟩ := h.exists_geodesicSegment_mem_piece i hx hy
    exact ⟨e ∘ γ, hγ.comp_isometry e.isometry, fun t ht ↦ ⟨γ t, hmem t ht, rfl⟩⟩
  · rw [← image_inter e.injective]
    exact (h.subsingleton_inter hij).image e
  · have htri' := htri.comp_isometry e.symm.isometry
    obtain ⟨i, hi⟩ := h.exists_piece_of_isSimpleGeodesicTriangle htri'
    refine ⟨i, fun p hp ↦ ?_⟩
    have hpre : e.symm p ∈ (e.symm ∘ γ₁) '' Icc (0 : ℝ) 1 ∪ (e.symm ∘ γ₂) '' Icc (0 : ℝ) 1 ∪
        (e.symm ∘ γ₃) '' Icc (0 : ℝ) 1 := by
      rcases hp with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
      · exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
      · exact Or.inr ⟨t, ht, rfl⟩
    exact ⟨e.symm p, hi hpre, e.apply_symm_apply p⟩

end IsTreeGradedSpace

/-- Isometric equivalences preserve tree-graded structures. -/
theorem _root_.IsometryEquiv.isTreeGradedSpace_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {I : Type*} {pieces : I → Set X} (e : X ≃ᵢ Y) :
    IsTreeGradedSpace X pieces ↔ IsTreeGradedSpace Y (fun i ↦ e '' pieces i) := by
  refine ⟨fun h ↦ h.of_isometryEquiv e, fun h ↦ ?_⟩
  have h' := h.of_isometryEquiv e.symm
  have heq : (fun i ↦ e.symm '' (e '' pieces i)) = pieces := funext fun i ↦ by
    rw [← image_comp]
    simp
  rwa [heq] at h'

end TreeGradedSpace

/-! ### Metric Trees Are Tree-Graded by Singletons -/

section RealTree

private lemma IsRealTree.eq_apply_of_dist_add_dist_eq {T : Type*} [MetricSpace T] [IsRealTree T]
    {γ : ℝ → T} {a b c : T} (hγ : TauCeti.IsGeodesicSegment γ a b)
    (hab : a ≠ b) (hsum : dist a c + dist c b = dist a b) :
    γ (dist a c / dist a b) = c := by
  have hdab : 0 < dist a b := dist_pos.mpr hab
  have ht : dist a c / dist a b ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg dist_nonneg hdab.le,
      (div_le_one hdab).mpr (by linarith [dist_nonneg (x := c) (y := b)])⟩
  have h1 : dist a (γ (dist a c / dist a b)) = dist a c := by
    rw [hγ.dist_source_apply ht, div_mul_cancel₀ _ hdab.ne']
  have h2 : dist (γ (dist a c / dist a b)) b = dist c b := by
    rw [hγ.dist_apply_target ht]
    field_simp [hdab.ne']
    linarith
  have hgp1 : gromovProduct a (γ (dist a c / dist a b)) b = dist a c := by
    rw [gromovProduct_eq, h1, h2]; linarith
  have hgp2 : gromovProduct a b c = dist a c := by
    rw [gromovProduct_eq, dist_comm b c]; linarith
  have hmin := IsRealTree.min_le_gromovProduct a (γ (dist a c / dist a b)) b c
  rw [hgp1, hgp2, min_self, gromovProduct_eq, h1] at hmin
  exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)

/-- A metric tree ($\mathbb{R}$-tree) contains no simple geodesic triangles. -/
theorem IsRealTree.not_isSimpleGeodesicTriangle {T : Type*} [MetricSpace T] [IsRealTree T]
    (γ₁ γ₂ γ₃ : ℝ → T) (x y z : T) :
    ¬ IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z := by
  intro h
  have hxy : 0 < dist x y := dist_pos.mpr h.ne_xy
  have hyz : 0 < dist y z := dist_pos.mpr h.ne_yz
  have hzx : 0 < dist z x := dist_pos.mpr h.ne_zx
  have hxz : 0 < dist x z := by rwa [dist_comm]
  set g : ℝ := gromovProduct x y z
  have hg0 : 0 ≤ g := gromovProduct_nonneg x y z
  have hgxy : g ≤ dist x y := by
    dsimp only [g]; rw [gromovProduct_eq]; linarith [dist_triangle x y z]
  have hgzx : g ≤ dist z x := by
    dsimp only [g]; rw [gromovProduct_eq, dist_comm x z, dist_comm y z]
    linarith [dist_triangle x z y, dist_comm x z, dist_comm z y]
  rcases eq_or_lt_of_le hg0 with hg_eq0 | hg_pos
  · have hsum : dist y x + dist x z = dist y z := by
      rw [dist_comm y x]; linarith [gromovProduct_eq x y z]
    have ht : dist y x / dist y z ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by rwa [dist_comm]) hyz, (div_lt_one hyz).mpr (by linarith)⟩
    have hxmem : x ∈ γ₂ '' Ioo (0 : ℝ) 1 :=
      ⟨_, ht, IsRealTree.eq_apply_of_dist_add_dist_eq h.isGeodesicSegment₂ h.ne_yz hsum⟩
    exact Set.disjoint_left.mp h.disjoint_vertices₂ hxmem (by simp)
  rcases eq_or_lt_of_le hgxy with hg_eqxy | hg_ltxy
  · have hsum : dist z y + dist y x = dist z x := by
      rw [dist_comm z y, dist_comm y x, dist_comm z x]; linarith [gromovProduct_eq x y z]
    have ht : dist z y / dist z x ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by rwa [dist_comm]) hzx,
        (div_lt_one hzx).mpr (by rw [dist_comm y x] at hsum; linarith)⟩
    have hymem : y ∈ γ₃ '' Ioo (0 : ℝ) 1 :=
      ⟨_, ht, IsRealTree.eq_apply_of_dist_add_dist_eq h.isGeodesicSegment₃ h.ne_zx hsum⟩
    exact Set.disjoint_left.mp h.disjoint_vertices₃ hymem (by simp)
  rcases eq_or_lt_of_le hgzx with hg_eqzx | hg_ltzx
  · have hsum : dist x z + dist z y = dist x y := by
      rw [dist_comm z y]; rw [dist_comm z x] at hg_eqzx; linarith [gromovProduct_eq x y z]
    have ht : dist x z / dist x y ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hxz hxy, (div_lt_one hxy).mpr (by rw [dist_comm z y] at hsum; linarith)⟩
    have hzmem : z ∈ γ₁ '' Ioo (0 : ℝ) 1 :=
      ⟨_, ht, IsRealTree.eq_apply_of_dist_add_dist_eq h.isGeodesicSegment₁ h.ne_xy hsum⟩
    exact Set.disjoint_left.mp h.disjoint_vertices₁ hzmem (by simp)
  let t₁ : ℝ := g / dist x y
  let t₃ : ℝ := 1 - g / dist z x
  have ht₁ : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hg_pos hxy, (div_lt_one hxy).mpr hg_ltxy⟩
  have ht₃ : t₃ ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hzx).mpr hg_ltzx), sub_lt_self 1 (div_pos hg_pos hzx)⟩
  have ht₁c : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.le, ht₁.2.le⟩
  have ht₃c : t₃ ∈ Icc (0 : ℝ) 1 := ⟨ht₃.1.le, ht₃.2.le⟩
  have hxp : dist x (γ₁ t₁) = g := by
    rw [h.isGeodesicSegment₁.dist_source_apply ht₁c, div_mul_cancel₀ _ hxy.ne']
  have hpy : dist (γ₁ t₁) y = dist x y - g := by
    rw [h.isGeodesicSegment₁.dist_apply_target ht₁c]
    dsimp only [t₁]; field_simp [hxy.ne']
  have hxq : dist x (γ₃ t₃) = g := by
    rw [dist_comm, h.isGeodesicSegment₃.dist_apply_target ht₃c]
    dsimp only [t₃]; rw [sub_sub_cancel, div_mul_cancel₀ _ hzx.ne']
  have hqz : dist (γ₃ t₃) z = dist z x - g := by
    rw [dist_comm, h.isGeodesicSegment₃.dist_source_apply ht₃c]
    dsimp only [t₃]; field_simp [hzx.ne']
  have hgp_py : gromovProduct x (γ₁ t₁) y = g := by rw [gromovProduct_eq, hxp, hpy]; ring
  have hgp_zq : gromovProduct x z (γ₃ t₃) = g := by
    rw [gromovProduct_eq, hxq, dist_comm z (γ₃ t₃), hqz, dist_comm x z]; ring
  have hstep1 : g ≤ gromovProduct x (γ₁ t₁) z := by
    have hmin := IsRealTree.min_le_gromovProduct x (γ₁ t₁) y z
    rwa [hgp_py, min_self] at hmin
  have hstep2 : g ≤ gromovProduct x (γ₁ t₁) (γ₃ t₃) := by
    have hmin := IsRealTree.min_le_gromovProduct x (γ₁ t₁) z (γ₃ t₃)
    rw [hgp_zq] at hmin
    exact (le_min hstep1 le_rfl).trans hmin
  rw [gromovProduct_eq, hxp, hxq] at hstep2
  have hpq : γ₁ t₁ = γ₃ t₃ := dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
  exact Set.disjoint_left.mp h.disjoint₃₁ ⟨t₃, ht₃, hpq.symm⟩ ⟨t₁, ht₁, rfl⟩

/-- Every metric tree is tree-graded with respect to its singleton pieces `{p}`. -/
theorem IsRealTree.isTreeGradedSpace_singletons (T : Type*) [MetricSpace T] [IsRealTree T] :
    IsTreeGradedSpace T (fun p : T ↦ ({p} : Set T)) := by
  refine ⟨⟨inferInstance, fun p ↦ ⟨isClosed_singleton, singleton_nonempty p, ?_⟩⟩,
    fun p q hpq ↦ ?_, fun γ₁ γ₂ γ₃ x y z htri ↦
      False.elim (IsRealTree.not_isSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z htri)⟩
  · rintro a ha b hb
    rw [mem_singleton_iff] at ha hb
    rw [ha, hb]
    exact ⟨fun _ ↦ p, TauCeti.isGeodesicSegment_const p, fun _ _ ↦ rfl⟩
  · rintro a ⟨rfl, haq⟩
    exact False.elim (hpq haq)

end RealTree

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- The real line $\mathbb{R}$ is tree-graded with respect to its singleton pieces. -/
theorem isTreeGradedSpace_real_singletons :
    IsTreeGradedSpace ℝ (fun x : ℝ ↦ ({x} : Set ℝ)) :=
  IsRealTree.isTreeGradedSpace_singletons ℝ

/-- Explicit simple geodesic triangle $(0, 0) \to (1, 0) \to (1, 1) \to (0, 0)$ in the
$\ell^\infty$ plane $\mathbb{R} \times \mathbb{R}$. -/
theorem isSimpleGeodesicTriangle_prod_real :
    IsSimpleGeodesicTriangle
      (fun t : ℝ ↦ (t, (0 : ℝ)))
      (fun t : ℝ ↦ ((1 : ℝ), t))
      (fun t : ℝ ↦ (1 - t, 1 - t))
      ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) := by
  have hd1 : dist ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) = 1 := by simp [Prod.dist_eq]
  have hd2 : dist ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) = 1 := by simp [Prod.dist_eq]
  have hd3 : dist ((1 : ℝ), (1 : ℝ)) ((0 : ℝ), (0 : ℝ)) = 1 := by simp [Prod.dist_eq]
  refine ⟨⟨by simp, by simp, fun s _ t _ ↦ ?_⟩, ⟨by simp, by simp, fun s _ t _ ↦ ?_⟩,
    ⟨by simp, by simp, fun s _ t _ ↦ ?_⟩, by simp, by simp, by simp,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Prod.dist_eq, Real.dist_eq, hd1]
  · simp [Prod.dist_eq, Real.dist_eq, hd2]
  · simp only [Prod.dist_eq, Real.dist_eq, hd3, mul_one, max_self, sub_sub_sub_cancel_left,
      abs_sub_comm]
  · refine Set.disjoint_left.mpr ?_
    rintro p ⟨t, ht, rfl⟩ ⟨s, hs, h⟩
    have : (0 : ℝ) = s := congrArg Prod.snd h.symm
    linarith [hs.1]
  · refine Set.disjoint_left.mpr ?_
    rintro p ⟨t, ht, rfl⟩ ⟨s, hs, h⟩
    have : (1 : ℝ) = 1 - s := congrArg Prod.fst h.symm
    linarith [hs.1]
  · refine Set.disjoint_left.mpr ?_
    rintro p ⟨t, ht, rfl⟩ ⟨s, hs, h⟩
    have : 1 - t = (0 : ℝ) := congrArg Prod.snd h.symm
    linarith [ht.2]
  · refine Set.disjoint_left.mpr ?_
    rintro p ⟨t, ht, rfl⟩ hp
    rcases hp with h | h | h <;> have h1 := congrArg Prod.fst h <;> dsimp only at h1 <;>
      linarith [ht.1, ht.2]
  · refine Set.disjoint_left.mpr ?_
    rintro p ⟨t, ht, rfl⟩ hp
    rcases hp with h | h | h <;> have h2 := congrArg Prod.snd h <;> dsimp only at h2 <;>
      linarith [ht.1, ht.2]
  · refine Set.disjoint_left.mpr ?_
    rintro p ⟨t, ht, rfl⟩ hp
    rcases hp with h | h | h <;> have h1 := congrArg Prod.fst h <;> dsimp only at h1 <;>
      linarith [ht.1, ht.2]

/-- The $\ell^\infty$ plane $\mathbb{R} \times \mathbb{R}$ is not tree-graded with respect to
singleton pieces, since it contains a simple geodesic triangle. -/
theorem not_isTreeGradedSpace_prod_real_singletons :
    ¬ IsTreeGradedSpace (ℝ × ℝ) (fun p : ℝ × ℝ ↦ ({p} : Set (ℝ × ℝ))) := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_piece_of_isSimpleGeodesicTriangle isSimpleGeodesicTriangle_prod_real
  have h0 : ((0 : ℝ), (0 : ℝ)) = p :=
    hp (Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩))
  have h1 : ((1 : ℝ), (0 : ℝ)) = p :=
    hp (Or.inl (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩))
  have h01 : (0 : ℝ) = 1 := congrArg Prod.fst (h0.trans h1.symm)
  norm_num at h01

end Witnesses

end Metric
