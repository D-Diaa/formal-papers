module

public import PaperLib.Topology.Homotopy.SphereConeBall
public import Mathlib.Topology.CWComplex.Classical.Finite
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType

/-!
# Sequential Cell Attachments and Finite CW Complex Realization

This module develops finite sequential cell structures on Hausdorff spaces, identifies each
intermediate skeleton $X^{(i)}$ with both the closed-ball adjunction space
$D^{d_i} \cup_{\varphi_i} X^{(<i)}$ and the mapping cone $\mathrm{C}_{\varphi_i}$ of its
attaching map $\varphi_i \colon S^{d_i - 1} \to X^{(<i)}$, bridges dimension-graded sequential
cell structures to Mathlib's `Topology.CWComplex` and `TauCeti.FiniteCWType`, and exhibits a
concrete two-vertex, one-edge sequential cell structure on the closed unit interval $[0, 1]$.

## Main declarations

- `Topology.CWComplex.SequentialCellStructure`: finite ordered sequence of continuous
  characteristic maps $D^{d_i} \to X$ ($0 \le i \le N$) whose open cells partition $X$, restrict
  to topological embeddings on open balls, and attach each cell boundary into strictly earlier
  open cells.
- `Topology.CWComplex.SequentialCellStructure.openCell`, `closedCell`, `cellFrontier`,
  `skeleton`, `prevSkeleton`: open cells, closed cells, cell frontiers, skeletons $X^{(k)}$, and
  previous skeletons $X^{(<i)}$, with compact/closed skeleton theorems and closed-cell unions.
- `Topology.CWComplex.SequentialCellStructure.attachingMap` and `attachLiftMap`: attaching map
  $\varphi_i \colon S^{d_i - 1} \to X^{(<i)}$ and canonical continuous bijection
  $D^{d_i} \cup_{\varphi_i} X^{(<i)} \to X^{(i)}$.
- `Topology.CWComplex.SequentialCellStructure.skeletonHomeomorphClosedBallAdjunction`: canonical
  homeomorphism $X^{(i)} \simeqₜ D^{d_i} \cup_{\varphi_i} X^{(<i)}$ with explicit forward and
  inverse evaluation lemmas.
- `Topology.CWComplex.SequentialCellStructure.skeletonHomeomorphMappingCone`: canonical
  homeomorphism $X^{(i)} \simeqₜ \mathrm{C}_{\varphi_i}$ with explicit evaluation lemmas on the
  cone apex, cylinder, and base.
- `Topology.CWComplex.SequentialCellStructure.HasLowerDimFrontier`, `toCWComplex`,
  `finite_toCWComplex`, `finiteCWType`: realization of dimension-graded sequential cell structures
  as finite CW complexes and finite CW types.
- `Topology.CWComplex.unitIntervalSequentialCellStructure`: nontrivial sequential cell structure on
  `unitInterval` with two $0$-cells and one $1$-cell.
-/

public section

noncomputable section

open ContinuousMap Metric Set Topology

namespace Topology.CWComplex

/-- A finite sequential cell structure on a Hausdorff topological space `X` consists of
`numCells + 1` cells indexed by `i : Fin (numCells + 1)` of dimensions `dim i`, with continuous
characteristic maps `charMap i : closedBall 0 1 → X` whose open-ball images partition `X`,
restrict to topological embeddings on `ball 0 1`, and map `sphere 0 1` into the union of strictly
earlier open cells. -/
structure SequentialCellStructure (X : Type*) [TopologicalSpace X] [T2Space X] where
  /-- One less than the total number of cells in the sequential decomposition. -/
  numCells : ℕ
  /-- Dimension of each cell `i`. -/
  dim : Fin (numCells + 1) → ℕ
  /-- Continuous characteristic map from the closed unit Euclidean ball to `X`. -/
  charMap : ∀ i, C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (dim i))) 1, X)
  /-- Open cells are pairwise disjoint. -/
  pairwiseDisjoint : Set.PairwiseDisjoint Set.univ
    (fun i ↦ charMap i ''
      (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin (dim i))))))
  /-- Open cells cover `X`. -/
  iUnion_openCell :
    (⋃ i, charMap i ''
      (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin (dim i)))))) = Set.univ
  /-- Each characteristic map restricts to a topological embedding on the open unit ball. -/
  isEmbedding_ball : ∀ i, Topology.IsEmbedding
    (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin (dim i))) 1 ↦
      charMap i ⟨x.1, Metric.ball_subset_closedBall x.2⟩)
  /-- The boundary sphere of cell `i` maps into the union of open cells of index `< i`. -/
  frontier_subset_prev : ∀ i : Fin (numCells + 1),
    charMap i '' (Subtype.val ⁻¹' (Metric.sphere 0 1 : Set (EuclideanSpace ℝ (Fin (dim i))))) ⊆
      ⋃ j : {j : Fin (numCells + 1) // j < i},
        charMap j.1 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin (dim j.1)))))

namespace SequentialCellStructure

section Basic

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The open cell of index `i` in `S`, defined as the image of the open unit ball under
`S.charMap i`. -/
@[expose]
def openCell (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) : Set X :=
  S.charMap i '' (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin (S.dim i)))))

/-- Definitional expansion of `SequentialCellStructure.openCell`. -/
theorem openCell_def (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    S.openCell i =
      S.charMap i ''
        (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin (S.dim i))))) := rfl

/-- Membership characterization for `SequentialCellStructure.openCell`. -/
theorem mem_openCell_iff (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) (z : X) :
    z ∈ S.openCell i ↔
      ∃ x : Metric.ball (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1,
        S.charMap i ⟨x.1, Metric.ball_subset_closedBall x.2⟩ = z :=
  ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨⟨x.1, hx⟩, hxz⟩,
    fun ⟨x, hxz⟩ ↦ ⟨⟨x.1, Metric.ball_subset_closedBall x.2⟩, x.2, hxz⟩⟩

/-- The closed cell of index `i` in `S`, defined as the image of the closed unit ball under
`S.charMap i`. -/
@[expose]
def closedCell (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) : Set X :=
  Set.range (S.charMap i)

/-- Definitional expansion of `SequentialCellStructure.closedCell`. -/
theorem closedCell_def (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    S.closedCell i = Set.range (S.charMap i) := rfl

/-- The frontier of cell `i` in `S`, defined as the image of the unit sphere under
`S.charMap i`. -/
@[expose]
def cellFrontier (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) : Set X :=
  S.charMap i '' (Subtype.val ⁻¹' (Metric.sphere 0 1 : Set (EuclideanSpace ℝ (Fin (S.dim i)))))

/-- Definitional expansion of `SequentialCellStructure.cellFrontier`. -/
theorem cellFrontier_def (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    S.cellFrontier i =
      S.charMap i ''
        (Subtype.val ⁻¹' (Metric.sphere 0 1 : Set (EuclideanSpace ℝ (Fin (S.dim i))))) := rfl

/-- The `k`-th sequential skeleton of `S`, consisting of the union of open cells of index `≤ k`. -/
@[expose]
def skeleton (S : SequentialCellStructure X) (k : Fin (S.numCells + 1)) : Set X :=
  ⋃ j : {j : Fin (S.numCells + 1) // j ≤ k}, S.openCell j.1

/-- Definitional expansion of `SequentialCellStructure.skeleton`. -/
theorem skeleton_def (S : SequentialCellStructure X) (k : Fin (S.numCells + 1)) :
    S.skeleton k = ⋃ j : {j : Fin (S.numCells + 1) // j ≤ k}, S.openCell j.1 := rfl

/-- Membership characterization for `SequentialCellStructure.skeleton`. -/
theorem mem_skeleton_iff (S : SequentialCellStructure X) (k : Fin (S.numCells + 1)) (x : X) :
    x ∈ S.skeleton k ↔ ∃ j ≤ k, x ∈ S.openCell j := by
  simp [skeleton]

/-- The strict prefix skeleton of `S` before cell `i`, consisting of the union of open cells of
index `< i`. -/
@[expose]
def prevSkeleton (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) : Set X :=
  ⋃ j : {j : Fin (S.numCells + 1) // j < i}, S.openCell j.1

/-- Definitional expansion of `SequentialCellStructure.prevSkeleton`. -/
theorem prevSkeleton_def (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    S.prevSkeleton i = ⋃ j : {j : Fin (S.numCells + 1) // j < i}, S.openCell j.1 := rfl

/-- Membership characterization for `SequentialCellStructure.prevSkeleton`. -/
theorem mem_prevSkeleton_iff (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) (x : X) :
    x ∈ S.prevSkeleton i ↔ ∃ j < i, x ∈ S.openCell j := by
  simp [prevSkeleton]

/-- Every open cell is contained in its closed cell. -/
theorem openCell_subset_closedCell (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    S.openCell i ⊆ S.closedCell i :=
  Set.image_subset_range _ _

/-- Every cell frontier is contained in its closed cell. -/
theorem cellFrontier_subset_closedCell (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    S.cellFrontier i ⊆ S.closedCell i :=
  Set.image_subset_range _ _

/-- Every closed cell decomposes as the union of its open cell and its cell frontier. -/
theorem closedCell_eq_openCell_union_frontier (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    S.closedCell i = S.openCell i ∪ S.cellFrontier i := by
  rw [closedCell, openCell, cellFrontier, ← Set.image_union, ← Set.image_univ]
  congr 1
  ext x
  simpa only [Set.mem_univ, Set.mem_union, Set.mem_preimage, ← Metric.ball_union_sphere,
    true_iff] using x.2

/-- Every open cell of index `j ≤ k` is contained in `S.skeleton k`. -/
theorem openCell_subset_skeleton (S : SequentialCellStructure X)
    {j k : Fin (S.numCells + 1)} (hjk : j ≤ k) :
    S.openCell j ⊆ S.skeleton k := fun _ hx ↦
  (S.mem_skeleton_iff k _).mpr ⟨j, hjk, hx⟩

/-- Every open cell of index `j < i` is contained in `S.prevSkeleton i`. -/
theorem openCell_subset_prevSkeleton (S : SequentialCellStructure X)
    {j i : Fin (S.numCells + 1)} (hji : j < i) :
    S.openCell j ⊆ S.prevSkeleton i := fun _ hx ↦
  (S.mem_prevSkeleton_iff i _).mpr ⟨j, hji, hx⟩

/-- The strict prefix skeleton `S.prevSkeleton i` is contained in `S.skeleton i`. -/
theorem prevSkeleton_subset_skeleton (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    S.prevSkeleton i ⊆ S.skeleton i := fun _ hx ↦ by
  obtain ⟨j, hji, hxj⟩ := (S.mem_prevSkeleton_iff i _).mp hx
  exact S.openCell_subset_skeleton hji.le hxj

/-- Skeletons are monotone with respect to cell index. -/
theorem skeleton_mono (S : SequentialCellStructure X) {j k : Fin (S.numCells + 1)} (hjk : j ≤ k) :
    S.skeleton j ⊆ S.skeleton k := fun _ hx ↦ by
  obtain ⟨m, hmj, hxm⟩ := (S.mem_skeleton_iff j _).mp hx
  exact S.openCell_subset_skeleton (hmj.trans hjk) hxm

/-- The `i`-th skeleton decomposes as `S.prevSkeleton i ∪ S.openCell i`. -/
theorem skeleton_eq_prevSkeleton_union_openCell (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    S.skeleton i = S.prevSkeleton i ∪ S.openCell i := by
  ext x
  simp only [mem_skeleton_iff, mem_union, mem_prevSkeleton_iff]
  refine ⟨fun ⟨j, hji, hxj⟩ ↦ (lt_or_eq_of_le hji).elim (fun h ↦ Or.inl ⟨j, h, hxj⟩)
    (fun h ↦ Or.inr (h ▸ hxj)), ?_⟩
  rintro (⟨j, hji, hxj⟩ | hxi)
  · exact ⟨j, hji.le, hxj⟩
  · exact ⟨i, le_rfl, hxi⟩

/-- The strict prefix skeleton `S.prevSkeleton i` is disjoint from the `i`-th open cell. -/
theorem disjoint_prevSkeleton_openCell (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    Disjoint (S.prevSkeleton i) (S.openCell i) := by
  rw [Set.disjoint_left]
  intro x hxprev hxi
  obtain ⟨j, hji, hxj⟩ := (S.mem_prevSkeleton_iff i x).mp hxprev
  exact (S.pairwiseDisjoint (Set.mem_univ j) (Set.mem_univ i) hji.ne).notMem_of_mem_left hxj hxi

/-- The frontier of cell `i` is contained in `S.prevSkeleton i`. -/
theorem cellFrontier_subset_prevSkeleton (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    S.cellFrontier i ⊆ S.prevSkeleton i :=
  S.frontier_subset_prev i

/-- Every closed cell of index `j < i` is contained in `S.prevSkeleton i`. -/
theorem closedCell_subset_prevSkeleton (S : SequentialCellStructure X)
    {j i : Fin (S.numCells + 1)} (hji : j < i) :
    S.closedCell j ⊆ S.prevSkeleton i := by
  rw [S.closedCell_eq_openCell_union_frontier]
  refine Set.union_subset (S.openCell_subset_prevSkeleton hji) fun x hx ↦ ?_
  obtain ⟨m, hmj, hxm⟩ := (S.mem_prevSkeleton_iff j x).mp (S.cellFrontier_subset_prevSkeleton j hx)
  exact S.openCell_subset_prevSkeleton (hmj.trans hji) hxm

/-- Every closed cell of index `j ≤ k` is contained in `S.skeleton k`. -/
theorem closedCell_subset_skeleton (S : SequentialCellStructure X)
    {j k : Fin (S.numCells + 1)} (hjk : j ≤ k) :
    S.closedCell j ⊆ S.skeleton k := by
  rw [S.closedCell_eq_openCell_union_frontier]
  refine Set.union_subset (S.openCell_subset_skeleton hjk) fun x hx ↦ ?_
  obtain ⟨m, hmj, hxm⟩ := (S.mem_prevSkeleton_iff j x).mp (S.cellFrontier_subset_prevSkeleton j hx)
  exact S.openCell_subset_skeleton (hmj.le.trans hjk) hxm

/-- The `k`-th skeleton equals the union of all closed cells of index `≤ k`. -/
theorem skeleton_eq_iUnion_closedCell (S : SequentialCellStructure X)
    (k : Fin (S.numCells + 1)) :
    S.skeleton k = ⋃ (j : Fin (S.numCells + 1)) (_ : j ≤ k), S.closedCell j := by
  refine subset_antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun j hjk ↦
    S.closedCell_subset_skeleton hjk)
  obtain ⟨j, hjk, hxj⟩ := (S.mem_skeleton_iff k x).mp hx
  exact Set.mem_iUnion₂.mpr ⟨j, hjk, S.openCell_subset_closedCell j hxj⟩

/-- The strict prefix skeleton `S.prevSkeleton i` equals the union of all closed cells of
index `< i`. -/
theorem prevSkeleton_eq_iUnion_closedCell (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    S.prevSkeleton i = ⋃ (j : Fin (S.numCells + 1)) (_ : j < i), S.closedCell j := by
  refine subset_antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun j hji ↦
    S.closedCell_subset_prevSkeleton hji)
  obtain ⟨j, hji, hxj⟩ := (S.mem_prevSkeleton_iff i x).mp hx
  exact Set.mem_iUnion₂.mpr ⟨j, hji, S.openCell_subset_closedCell j hxj⟩

/-- Every closed cell of `S` is compact. -/
theorem isCompact_closedCell (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    IsCompact (S.closedCell i) := by
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  exact isCompact_range (S.charMap i).continuous

/-- Every closed cell of `S` is closed in `X`. -/
theorem isClosed_closedCell (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    IsClosed (S.closedCell i) :=
  (S.isCompact_closedCell i).isClosed

/-- Every skeleton `S.skeleton k` is compact. -/
theorem isCompact_skeleton (S : SequentialCellStructure X) (k : Fin (S.numCells + 1)) :
    IsCompact (S.skeleton k) := by
  rw [S.skeleton_eq_iUnion_closedCell]
  have hfin : ({j : Fin (S.numCells + 1) | j ≤ k} : Set (Fin (S.numCells + 1))).Finite :=
    Set.toFinite _
  exact hfin.isCompact_biUnion fun j _ ↦ S.isCompact_closedCell j

/-- Every skeleton `S.skeleton k` is a compact topological space. -/
instance instCompactSpaceSkeleton (S : SequentialCellStructure X) (k : Fin (S.numCells + 1)) :
    CompactSpace (S.skeleton k) :=
  isCompact_iff_compactSpace.mp (S.isCompact_skeleton k)

/-- Every skeleton `S.skeleton k` is closed in `X`. -/
theorem isClosed_skeleton (S : SequentialCellStructure X) (k : Fin (S.numCells + 1)) :
    IsClosed (S.skeleton k) :=
  (S.isCompact_skeleton k).isClosed

/-- Every strict prefix skeleton `S.prevSkeleton i` is compact. -/
theorem isCompact_prevSkeleton (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    IsCompact (S.prevSkeleton i) := by
  rw [S.prevSkeleton_eq_iUnion_closedCell]
  have hfin : ({j : Fin (S.numCells + 1) | j < i} : Set (Fin (S.numCells + 1))).Finite :=
    Set.toFinite _
  exact hfin.isCompact_biUnion fun j _ ↦ S.isCompact_closedCell j

/-- Every strict prefix skeleton `S.prevSkeleton i` is a compact topological space. -/
instance instCompactSpacePrevSkeleton (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    CompactSpace (S.prevSkeleton i) :=
  isCompact_iff_compactSpace.mp (S.isCompact_prevSkeleton i)

/-- Every strict prefix skeleton `S.prevSkeleton i` is closed in `X`. -/
theorem isClosed_prevSkeleton (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    IsClosed (S.prevSkeleton i) :=
  (S.isCompact_prevSkeleton i).isClosed

/-- The `0`-th skeleton equals the `0`-th open cell. -/
theorem skeleton_zero_eq_openCell_zero (S : SequentialCellStructure X) :
    S.skeleton 0 = S.openCell 0 := by
  ext x
  simp [mem_skeleton_iff]

/-- The strict prefix skeleton before index `0` is empty. -/
theorem prevSkeleton_zero_eq_empty (S : SequentialCellStructure X) :
    S.prevSkeleton 0 = ∅ := by
  ext x
  simp [mem_prevSkeleton_iff]

/-- The final skeleton `S.skeleton (Fin.last S.numCells)` equals `Set.univ`. -/
theorem skeleton_last_eq_univ (S : SequentialCellStructure X) :
    S.skeleton (Fin.last S.numCells) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hx : x ∈ ⋃ i, S.charMap i ''
      (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin (S.dim i))))) := by
    rw [S.iUnion_openCell]
    trivial
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  exact S.openCell_subset_skeleton (Fin.le_last i) hxi

/-- Canonical homeomorphism from the open Euclidean unit ball onto `S.openCell i`. -/
@[expose]
def openCellHomeomorph (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1 ≃ₜ S.openCell i :=
  (S.isEmbedding_ball i).toHomeomorph.trans
    (Homeomorph.setCongr (by ext z; exact (S.mem_openCell_iff i z).symm))

/-- Evaluating `S.openCellHomeomorph i` in `X` yields `S.charMap i`. -/
@[simp, grind =]
theorem coe_openCellHomeomorph_apply (S : SequentialCellStructure X) (i : Fin (S.numCells + 1))
    (x : Metric.ball (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1) :
    (S.openCellHomeomorph i x : X) = S.charMap i ⟨x.1, Metric.ball_subset_closedBall x.2⟩ := rfl

/-- Applying `S.charMap i` to the inverse of `S.openCellHomeomorph i` recovers the point. -/
@[simp, grind =]
theorem charMap_openCellHomeomorph_symm (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) (z : S.openCell i) :
    S.charMap i ⟨((S.openCellHomeomorph i).symm z : EuclideanSpace ℝ (Fin (S.dim i))),
      Metric.ball_subset_closedBall ((S.openCellHomeomorph i).symm z).2⟩ = z.1 :=
  congrArg Subtype.val ((S.openCellHomeomorph i).apply_symm_apply z)

end Basic

section AttachmentHomeomorph

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The attaching map of cell `i`, obtained by restricting `S.charMap i` to the unit sphere and
corestricting to `S.prevSkeleton i`. -/
@[expose]
def attachingMap (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1, S.prevSkeleton i) where
  toFun u := ⟨S.charMap i ⟨u.1, Metric.sphere_subset_closedBall u.2⟩,
    S.frontier_subset_prev i ⟨⟨u.1, Metric.sphere_subset_closedBall u.2⟩, u.2, rfl⟩⟩
  continuous_toFun :=
    ((S.charMap i).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- Definitional expansion of `SequentialCellStructure.attachingMap`. -/
theorem attachingMap_def (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    S.attachingMap i =
      ⟨fun u ↦ ⟨S.charMap i ⟨u.1, Metric.sphere_subset_closedBall u.2⟩,
          S.frontier_subset_prev i ⟨⟨u.1, Metric.sphere_subset_closedBall u.2⟩, u.2, rfl⟩⟩,
        ((S.charMap i).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩ :=
  rfl

/-- Evaluating `S.attachingMap i` in `X` yields `S.charMap i`. -/
@[simp, grind =]
theorem coe_attachingMap_apply (S : SequentialCellStructure X) (i : Fin (S.numCells + 1))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1) :
    (S.attachingMap i u : X) = S.charMap i ⟨u.1, Metric.sphere_subset_closedBall u.2⟩ := by
  dsimp [attachingMap]

/-- The canonical continuous map from the closed-ball adjunction space
`ClosedBallAdjunctionSpace (EuclideanSpace ℝ (Fin (S.dim i))) (S.attachingMap i)` to
`S.skeleton i`, induced by `S.charMap i` on the closed ball and inclusion on `S.prevSkeleton i`. -/
@[expose]
def attachLiftMap (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    C(TopologicalSpace.ClosedBallAdjunctionSpace
        (EuclideanSpace ℝ (Fin (S.dim i))) (S.attachingMap i),
      S.skeleton i) :=
  TopologicalSpace.ClosedBallAdjunctionSpace.descContinuousMap (S.attachingMap i)
    ⟨fun x ↦ ⟨S.charMap i x, S.closedCell_subset_skeleton le_rfl ⟨x, rfl⟩⟩,
      (S.charMap i).continuous.subtype_mk _⟩
    ⟨fun y ↦ ⟨y.1, S.prevSkeleton_subset_skeleton i y.2⟩,
      continuous_subtype_val.subtype_mk _⟩
    (fun _ _ ↦ Subtype.ext (congrArg (S.charMap i) (Subtype.ext rfl)))

/-- Definitional expansion of `SequentialCellStructure.attachLiftMap`. -/
theorem attachLiftMap_def (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    S.attachLiftMap i =
      TopologicalSpace.ClosedBallAdjunctionSpace.descContinuousMap (S.attachingMap i)
        ⟨fun x ↦ ⟨S.charMap i x, S.closedCell_subset_skeleton le_rfl ⟨x, rfl⟩⟩,
          (S.charMap i).continuous.subtype_mk _⟩
        ⟨fun y ↦ ⟨y.1, S.prevSkeleton_subset_skeleton i y.2⟩,
          continuous_subtype_val.subtype_mk _⟩
        (fun _ _ ↦ Subtype.ext (congrArg (S.charMap i) (Subtype.ext rfl))) := rfl

/-- Evaluating `S.attachLiftMap i` on `ClosedBallAdjunctionSpace.inl`. -/
@[simp, grind =]
theorem attachLiftMap_inl (S : SequentialCellStructure X) (i : Fin (S.numCells + 1))
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1) :
    S.attachLiftMap i
        (TopologicalSpace.ClosedBallAdjunctionSpace.inl (S.attachingMap i) x) =
      ⟨S.charMap i x, S.closedCell_subset_skeleton le_rfl ⟨x, rfl⟩⟩ :=
  TopologicalSpace.ClosedBallAdjunctionSpace.descContinuousMap_inl _ _ _ _ x

/-- Evaluating `S.attachLiftMap i` on `ClosedBallAdjunctionSpace.inr`. -/
@[simp, grind =]
theorem attachLiftMap_inr (S : SequentialCellStructure X) (i : Fin (S.numCells + 1))
    (y : S.prevSkeleton i) :
    S.attachLiftMap i
        (TopologicalSpace.ClosedBallAdjunctionSpace.inr (S.attachingMap i) y) =
      ⟨y.1, S.prevSkeleton_subset_skeleton i y.2⟩ :=
  TopologicalSpace.ClosedBallAdjunctionSpace.descContinuousMap_inr _ _ _ _ y

/-- Evaluating `S.attachLiftMap i` on `ClosedBallAdjunctionSpace.inl` in `X`. -/
theorem coe_attachLiftMap_inl (S : SequentialCellStructure X) (i : Fin (S.numCells + 1))
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1) :
    (S.attachLiftMap i
        (TopologicalSpace.ClosedBallAdjunctionSpace.inl (S.attachingMap i) x) : X) =
      S.charMap i x :=
  congrArg Subtype.val (S.attachLiftMap_inl i x)

/-- Evaluating `S.attachLiftMap i` on `ClosedBallAdjunctionSpace.inr` in `X`. -/
theorem coe_attachLiftMap_inr (S : SequentialCellStructure X) (i : Fin (S.numCells + 1))
    (y : S.prevSkeleton i) :
    (S.attachLiftMap i
        (TopologicalSpace.ClosedBallAdjunctionSpace.inr (S.attachingMap i) y) : X) =
      y.1 :=
  congrArg Subtype.val (S.attachLiftMap_inr i y)

private lemma eq_inl_ball_or_inr (S : SequentialCellStructure X) (i : Fin (S.numCells + 1))
    (w : TopologicalSpace.ClosedBallAdjunctionSpace
      (EuclideanSpace ℝ (Fin (S.dim i))) (S.attachingMap i)) :
    (∃ x : Metric.ball (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1,
        w = TopologicalSpace.ClosedBallAdjunctionSpace.inl (S.attachingMap i)
          ⟨x.1, Metric.ball_subset_closedBall x.2⟩) ∨
      (∃ y : S.prevSkeleton i,
        w = TopologicalSpace.ClosedBallAdjunctionSpace.inr (S.attachingMap i) y) := by
  induction w using TopologicalSpace.ClosedBallAdjunctionSpace.ind with
  | hinl x =>
    have hx : (x : EuclideanSpace ℝ (Fin (S.dim i))) ∈
        (ball 0 1 : Set (EuclideanSpace ℝ (Fin (S.dim i)))) ∪
        (sphere 0 1 : Set (EuclideanSpace ℝ (Fin (S.dim i)))) := by
      rw [Metric.ball_union_sphere]
      exact x.2
    rcases hx with hball | hsphere
    · exact Or.inl ⟨⟨x.1, hball⟩, rfl⟩
    · exact Or.inr ⟨S.attachingMap i ⟨x.1, hsphere⟩,
        TopologicalSpace.ClosedBallAdjunctionSpace.inl_apply_of_mem_sphere
          (S.attachingMap i) hsphere⟩
  | hinr y => exact Or.inr ⟨y, rfl⟩

/-- The canonical lift map `S.attachLiftMap i` is a bijection onto `S.skeleton i`. -/
theorem bijective_attachLiftMap (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    Function.Bijective (S.attachLiftMap i) := by
  refine ⟨?_, ?_⟩
  · intro w₁ w₂ h
    have hval : (S.attachLiftMap i w₁ : X) = (S.attachLiftMap i w₂ : X) :=
      congrArg Subtype.val h
    rcases S.eq_inl_ball_or_inr i w₁ with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩ <;>
      rcases S.eq_inl_ball_or_inr i w₂ with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
    · rw [S.coe_attachLiftMap_inl, S.coe_attachLiftMap_inl] at hval
      have hx : x₁ = x₂ := (S.isEmbedding_ball i).injective hval
      subst hx
      rfl
    · rw [S.coe_attachLiftMap_inl, S.coe_attachLiftMap_inr] at hval
      have hmem₁ : (S.charMap i ⟨x₁.1, Metric.ball_subset_closedBall x₁.2⟩) ∈ S.openCell i :=
        (S.mem_openCell_iff i _).mpr ⟨x₁, rfl⟩
      rw [hval] at hmem₁
      exact ((S.disjoint_prevSkeleton_openCell i).notMem_of_mem_left y₂.2 hmem₁).elim
    · rw [S.coe_attachLiftMap_inr, S.coe_attachLiftMap_inl] at hval
      have hmem₂ : (S.charMap i ⟨x₂.1, Metric.ball_subset_closedBall x₂.2⟩) ∈ S.openCell i :=
        (S.mem_openCell_iff i _).mpr ⟨x₂, rfl⟩
      rw [← hval] at hmem₂
      exact ((S.disjoint_prevSkeleton_openCell i).notMem_of_mem_left y₁.2 hmem₂).elim
    · rw [S.coe_attachLiftMap_inr, S.coe_attachLiftMap_inr] at hval
      exact congrArg (TopologicalSpace.ClosedBallAdjunctionSpace.inr (S.attachingMap i))
        (Subtype.ext hval)
  · intro z
    have hz : (z : X) ∈ S.prevSkeleton i ∪ S.openCell i := by
      rw [← S.skeleton_eq_prevSkeleton_union_openCell]
      exact z.2
    rcases hz with hprev | hopen
    · exact ⟨TopologicalSpace.ClosedBallAdjunctionSpace.inr (S.attachingMap i) ⟨z.1, hprev⟩,
        Subtype.ext (S.coe_attachLiftMap_inr i ⟨z.1, hprev⟩)⟩
    · obtain ⟨x, hzx⟩ := (S.mem_openCell_iff i z.1).mp hopen
      refine ⟨TopologicalSpace.ClosedBallAdjunctionSpace.inl (S.attachingMap i)
        ⟨x.1, Metric.ball_subset_closedBall x.2⟩, Subtype.ext ?_⟩
      exact (S.coe_attachLiftMap_inl i ⟨x.1, Metric.ball_subset_closedBall x.2⟩).trans hzx

/-- Canonical homeomorphism between the `i`-th skeleton `S.skeleton i` and the closed-ball
adjunction space `ClosedBallAdjunctionSpace (EuclideanSpace ℝ (Fin (S.dim i))) (S.attachingMap i)`.
-/
@[expose]
def skeletonHomeomorphClosedBallAdjunction (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    S.skeleton i ≃ₜ TopologicalSpace.ClosedBallAdjunctionSpace
      (EuclideanSpace ℝ (Fin (S.dim i))) (S.attachingMap i) :=
  ((S.attachLiftMap i).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (S.attachLiftMap i) (S.bijective_attachLiftMap i))).symm

/-- Applying `(S.skeletonHomeomorphClosedBallAdjunction i).symm` equals `S.attachLiftMap i`. -/
@[simp, grind =]
theorem skeletonHomeomorphClosedBallAdjunction_symm_apply (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1))
    (w : TopologicalSpace.ClosedBallAdjunctionSpace
      (EuclideanSpace ℝ (Fin (S.dim i))) (S.attachingMap i)) :
    (S.skeletonHomeomorphClosedBallAdjunction i).symm w = S.attachLiftMap i w := rfl

/-- Evaluating `(S.skeletonHomeomorphClosedBallAdjunction i).symm` on `inl`. -/
theorem skeletonHomeomorphClosedBallAdjunction_symm_inl (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1))
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1) :
    (S.skeletonHomeomorphClosedBallAdjunction i).symm
        (TopologicalSpace.ClosedBallAdjunctionSpace.inl (S.attachingMap i) x) =
      ⟨S.charMap i x, S.closedCell_subset_skeleton le_rfl ⟨x, rfl⟩⟩ :=
  S.attachLiftMap_inl i x

/-- Evaluating `(S.skeletonHomeomorphClosedBallAdjunction i).symm` on `inl` in `X`. -/
theorem coe_skeletonHomeomorphClosedBallAdjunction_symm_inl (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1))
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1) :
    ((S.skeletonHomeomorphClosedBallAdjunction i).symm
        (TopologicalSpace.ClosedBallAdjunctionSpace.inl (S.attachingMap i) x) : X) =
      S.charMap i x :=
  S.coe_attachLiftMap_inl i x

/-- Evaluating `(S.skeletonHomeomorphClosedBallAdjunction i).symm` on `inr`. -/
theorem skeletonHomeomorphClosedBallAdjunction_symm_inr (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) (y : S.prevSkeleton i) :
    (S.skeletonHomeomorphClosedBallAdjunction i).symm
        (TopologicalSpace.ClosedBallAdjunctionSpace.inr (S.attachingMap i) y) =
      ⟨y.1, S.prevSkeleton_subset_skeleton i y.2⟩ :=
  S.attachLiftMap_inr i y

/-- Evaluating `(S.skeletonHomeomorphClosedBallAdjunction i).symm` on `inr` in `X`. -/
theorem coe_skeletonHomeomorphClosedBallAdjunction_symm_inr (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) (y : S.prevSkeleton i) :
    ((S.skeletonHomeomorphClosedBallAdjunction i).symm
        (TopologicalSpace.ClosedBallAdjunctionSpace.inr (S.attachingMap i) y) : X) =
      y.1 :=
  S.coe_attachLiftMap_inr i y

/-- Evaluating `S.skeletonHomeomorphClosedBallAdjunction i` at `S.charMap i x` yields `inl`. -/
@[simp, grind =]
theorem skeletonHomeomorphClosedBallAdjunction_charMap (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1))
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1) :
    S.skeletonHomeomorphClosedBallAdjunction i
        ⟨S.charMap i x, S.closedCell_subset_skeleton le_rfl ⟨x, rfl⟩⟩ =
      TopologicalSpace.ClosedBallAdjunctionSpace.inl (S.attachingMap i) x :=
  (S.skeletonHomeomorphClosedBallAdjunction i).eq_symm_apply.mp
    (S.skeletonHomeomorphClosedBallAdjunction_symm_inl i x).symm

/-- Evaluating `S.skeletonHomeomorphClosedBallAdjunction i` on a point of `S.prevSkeleton i`
yields `inr`. -/
@[simp, grind =]
theorem skeletonHomeomorphClosedBallAdjunction_mk_prevSkeleton (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) (y : S.prevSkeleton i) :
    S.skeletonHomeomorphClosedBallAdjunction i ⟨y.1, S.prevSkeleton_subset_skeleton i y.2⟩ =
      TopologicalSpace.ClosedBallAdjunctionSpace.inr (S.attachingMap i) y :=
  (S.skeletonHomeomorphClosedBallAdjunction i).eq_symm_apply.mp
    (S.skeletonHomeomorphClosedBallAdjunction_symm_inr i y).symm

/-- Evaluating `S.skeletonHomeomorphClosedBallAdjunction i` on any element of `S.skeleton i`
lying in `S.prevSkeleton i` yields `inr`. -/
theorem skeletonHomeomorphClosedBallAdjunction_of_mem_prevSkeleton (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) {z : S.skeleton i} (hz : (z : X) ∈ S.prevSkeleton i) :
    S.skeletonHomeomorphClosedBallAdjunction i z =
      TopologicalSpace.ClosedBallAdjunctionSpace.inr (S.attachingMap i) ⟨z.1, hz⟩ :=
  S.skeletonHomeomorphClosedBallAdjunction_mk_prevSkeleton i ⟨z.1, hz⟩

/-- Evaluating `S.skeletonHomeomorphClosedBallAdjunction i` on any element of `S.skeleton i`
lying in `S.openCell i` yields `inl` at the inverse of `S.openCellHomeomorph i`. -/
theorem skeletonHomeomorphClosedBallAdjunction_of_mem_openCell (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) {z : S.skeleton i} (hz : (z : X) ∈ S.openCell i) :
    S.skeletonHomeomorphClosedBallAdjunction i z =
      TopologicalSpace.ClosedBallAdjunctionSpace.inl (S.attachingMap i)
        ⟨((S.openCellHomeomorph i).symm ⟨z.1, hz⟩ : EuclideanSpace ℝ (Fin (S.dim i))),
          Metric.ball_subset_closedBall ((S.openCellHomeomorph i).symm ⟨z.1, hz⟩).2⟩ := by
  let x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1 :=
    ⟨((S.openCellHomeomorph i).symm ⟨z.1, hz⟩ : EuclideanSpace ℝ (Fin (S.dim i))),
      Metric.ball_subset_closedBall ((S.openCellHomeomorph i).symm ⟨z.1, hz⟩).2⟩
  have heq : z = ⟨S.charMap i x, S.closedCell_subset_skeleton le_rfl ⟨x, rfl⟩⟩ :=
    Subtype.ext (S.charMap_openCellHomeomorph_symm i ⟨z.1, hz⟩).symm
  conv_lhs => rw [heq]
  exact S.skeletonHomeomorphClosedBallAdjunction_charMap i x

/-- Canonical homeomorphism between the `i`-th skeleton `S.skeleton i` and the mapping cone
`TauCeti.MappingCone (S.attachingMap i)`. -/
@[expose]
def skeletonHomeomorphMappingCone (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    S.skeleton i ≃ₜ TauCeti.MappingCone (S.attachingMap i) :=
  (S.skeletonHomeomorphClosedBallAdjunction i).trans
    (TauCeti.MappingCone.homeomorphClosedBallAdjunction (S.attachingMap i)).symm

/-- Evaluating `S.skeletonHomeomorphMappingCone i` at the center `S.charMap i 0` yields the
mapping cone apex. -/
@[simp, grind =]
theorem skeletonHomeomorphMappingCone_charMap_zero (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    S.skeletonHomeomorphMappingCone i
        ⟨S.charMap i ⟨(0 : EuclideanSpace ℝ (Fin (S.dim i))),
            Metric.mem_closedBall_self zero_le_one⟩,
          S.closedCell_subset_skeleton le_rfl ⟨_, rfl⟩⟩ =
      TauCeti.MappingCone.apex (S.attachingMap i) := by
  rw [skeletonHomeomorphMappingCone, Homeomorph.trans_apply,
    S.skeletonHomeomorphClosedBallAdjunction_charMap,
    TauCeti.MappingCone.homeomorphClosedBallAdjunction_symm_inl_zero]

/-- Evaluating `S.skeletonHomeomorphMappingCone i` at `S.charMap i (t • u)` yields the mapping
cone cylinder point `mkCyl`. -/
@[simp, grind =]
theorem skeletonHomeomorphMappingCone_charMap_smul (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) (t : unitInterval)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1) :
    S.skeletonHomeomorphMappingCone i
        ⟨S.charMap i ⟨(t : ℝ) • (u : EuclideanSpace ℝ (Fin (S.dim i))), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1,
              mem_sphere_zero_iff_norm.mp u.2, mul_one]
            exact t.2.2⟩,
          S.closedCell_subset_skeleton le_rfl ⟨_, rfl⟩⟩ =
      TauCeti.MappingCone.mkCyl (S.attachingMap i) (t, u) := by
  rw [skeletonHomeomorphMappingCone, Homeomorph.trans_apply,
    S.skeletonHomeomorphClosedBallAdjunction_charMap,
    TauCeti.MappingCone.homeomorphClosedBallAdjunction_symm_inl_smul]

/-- Evaluating `S.skeletonHomeomorphMappingCone i` on a point of `S.prevSkeleton i` yields
`mkBase`. -/
@[simp, grind =]
theorem skeletonHomeomorphMappingCone_mk_prevSkeleton (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) (y : S.prevSkeleton i) :
    S.skeletonHomeomorphMappingCone i ⟨y.1, S.prevSkeleton_subset_skeleton i y.2⟩ =
      TauCeti.MappingCone.mkBase (S.attachingMap i) y := by
  rw [skeletonHomeomorphMappingCone, Homeomorph.trans_apply,
    S.skeletonHomeomorphClosedBallAdjunction_mk_prevSkeleton,
    TauCeti.MappingCone.homeomorphClosedBallAdjunction_symm_inr]

/-- Evaluating `S.skeletonHomeomorphMappingCone i` on any element of `S.skeleton i` lying in
`S.prevSkeleton i` yields `mkBase`. -/
theorem skeletonHomeomorphMappingCone_of_mem_prevSkeleton (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) {z : S.skeleton i} (hz : (z : X) ∈ S.prevSkeleton i) :
    S.skeletonHomeomorphMappingCone i z =
      TauCeti.MappingCone.mkBase (S.attachingMap i) ⟨z.1, hz⟩ :=
  S.skeletonHomeomorphMappingCone_mk_prevSkeleton i ⟨z.1, hz⟩

/-- Evaluating `(S.skeletonHomeomorphMappingCone i).symm` at `apex` yields `S.charMap i 0`. -/
@[simp, grind =]
theorem skeletonHomeomorphMappingCone_symm_apex (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    (S.skeletonHomeomorphMappingCone i).symm (TauCeti.MappingCone.apex (S.attachingMap i)) =
      ⟨S.charMap i ⟨(0 : EuclideanSpace ℝ (Fin (S.dim i))),
          Metric.mem_closedBall_self zero_le_one⟩,
        S.closedCell_subset_skeleton le_rfl ⟨_, rfl⟩⟩ :=
  (S.skeletonHomeomorphMappingCone i).symm_apply_eq.mpr
    (S.skeletonHomeomorphMappingCone_charMap_zero i).symm

/-- Evaluating `(S.skeletonHomeomorphMappingCone i).symm` at `mkCyl` yields
`S.charMap i (t • u)`. -/
@[simp, grind =]
theorem skeletonHomeomorphMappingCone_symm_mkCyl (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1))
    (p : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1) :
    (S.skeletonHomeomorphMappingCone i).symm
        (TauCeti.MappingCone.mkCyl (S.attachingMap i) p) =
      ⟨S.charMap i ⟨(p.1 : ℝ) • (p.2 : EuclideanSpace ℝ (Fin (S.dim i))), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1,
            mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
          exact p.1.2.2⟩,
        S.closedCell_subset_skeleton le_rfl ⟨_, rfl⟩⟩ :=
  (S.skeletonHomeomorphMappingCone i).symm_apply_eq.mpr
    (S.skeletonHomeomorphMappingCone_charMap_smul i p.1 p.2).symm

/-- Evaluating `(S.skeletonHomeomorphMappingCone i).symm` at `mkBase` yields the point in
`S.prevSkeleton i`. -/
@[simp, grind =]
theorem skeletonHomeomorphMappingCone_symm_mkBase (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) (y : S.prevSkeleton i) :
    (S.skeletonHomeomorphMappingCone i).symm
        (TauCeti.MappingCone.mkBase (S.attachingMap i) y) =
      ⟨y.1, S.prevSkeleton_subset_skeleton i y.2⟩ :=
  (S.skeletonHomeomorphMappingCone i).symm_apply_eq.mpr
    (S.skeletonHomeomorphMappingCone_mk_prevSkeleton i y).symm

end AttachmentHomeomorph

section CWBridge

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A sequential cell structure has lower-dimensional frontiers if the boundary sphere of every
cell `i` maps into the union of open cells of strictly smaller dimension. -/
@[expose]
def HasLowerDimFrontier (S : SequentialCellStructure X) : Prop :=
  ∀ i : Fin (S.numCells + 1),
    S.charMap i '' (Subtype.val ⁻¹' (Metric.sphere 0 1 : Set (EuclideanSpace ℝ (Fin (S.dim i))))) ⊆
      ⋃ (j : Fin (S.numCells + 1)) (_ : S.dim j < S.dim i), S.openCell j

/-- Definitional characterization of `SequentialCellStructure.HasLowerDimFrontier`. -/
theorem hasLowerDimFrontier_def (S : SequentialCellStructure X) :
    S.HasLowerDimFrontier ↔
      ∀ i : Fin (S.numCells + 1),
        S.charMap i ''
            (Subtype.val ⁻¹' (Metric.sphere 0 1 : Set (EuclideanSpace ℝ (Fin (S.dim i))))) ⊆
          ⋃ (j : Fin (S.numCells + 1)) (_ : S.dim j < S.dim i), S.openCell j :=
  Iff.rfl

private noncomputable def cellToFun (S : SequentialCellStructure X) (i : Fin (S.numCells + 1))
    (y : Fin (S.dim i) → ℝ) : X := by
  classical
  exact if hy : y ∈ (Metric.closedBall 0 1 : Set (Fin (S.dim i) → ℝ)) then
    S.charMap i ⟨(EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph.symm y, by
      rw [mem_closedBall_zero_iff]
      exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).norm_unitBallHomeomorph_symm_le_one_iff.mpr
        (mem_closedBall_zero_iff.mp hy)⟩
  else
    S.charMap i ⟨(0 : EuclideanSpace ℝ (Fin (S.dim i))),
      Metric.mem_closedBall_self zero_le_one⟩

private lemma cellToFun_of_mem (S : SequentialCellStructure X) (i : Fin (S.numCells + 1))
    {y : Fin (S.dim i) → ℝ} (hy : y ∈ (Metric.closedBall 0 1 : Set (Fin (S.dim i) → ℝ))) :
    S.cellToFun i y =
      S.charMap i ⟨(EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph.symm y, by
        rw [mem_closedBall_zero_iff]
        exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).norm_unitBallHomeomorph_symm_le_one_iff.mpr
          (mem_closedBall_zero_iff.mp hy)⟩ := by
  classical
  dsimp [cellToFun]
  split_ifs
  rfl

private noncomputable def cellInvFun (S : SequentialCellStructure X) (i : Fin (S.numCells + 1))
    (z : X) : Fin (S.dim i) → ℝ := by
  classical
  exact if hz : z ∈ S.openCell i then
    (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph
      ((S.openCellHomeomorph i).symm ⟨z, hz⟩ : EuclideanSpace ℝ (Fin (S.dim i)))
  else
    0

private lemma cellInvFun_of_mem (S : SequentialCellStructure X) (i : Fin (S.numCells + 1))
    {z : X} (hz : z ∈ S.openCell i) :
    S.cellInvFun i z =
      (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph
        ((S.openCellHomeomorph i).symm ⟨z, hz⟩ : EuclideanSpace ℝ (Fin (S.dim i))) := by
  classical
  dsimp [cellInvFun]
  split_ifs
  rfl

private def cellPartialEquiv (S : SequentialCellStructure X) (i : Fin (S.numCells + 1)) :
    PartialEquiv (Fin (S.dim i) → ℝ) X where
  toFun := S.cellToFun i
  invFun := S.cellInvFun i
  source := Metric.ball 0 1
  target := S.openCell i
  map_source' y hy := by
    rw [S.cellToFun_of_mem i (Metric.ball_subset_closedBall hy)]
    refine (S.mem_openCell_iff i _).mpr ⟨⟨_, ?_⟩, rfl⟩
    rw [mem_ball_zero_iff]
    exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).norm_unitBallHomeomorph_symm_lt_one_iff.mpr
      (mem_ball_zero_iff.mp hy)
  map_target' z hz := by
    rw [S.cellInvFun_of_mem i hz, mem_ball_zero_iff]
    exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).norm_unitBallHomeomorph_lt_one_iff.mpr
      (mem_ball_zero_iff.mp ((S.openCellHomeomorph i).symm ⟨z, hz⟩).2)
  left_inv' y hy := by
    rw [S.cellToFun_of_mem i (Metric.ball_subset_closedBall hy)]
    set x := (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph.symm y
    have hxball : x ∈ (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin (S.dim i)))) := by
      rw [mem_ball_zero_iff]
      exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).norm_unitBallHomeomorph_symm_lt_one_iff.mpr
        (mem_ball_zero_iff.mp hy)
    have hz : S.charMap i ⟨x, Metric.ball_subset_closedBall hxball⟩ ∈ S.openCell i :=
      (S.mem_openCell_iff i _).mpr ⟨⟨x, hxball⟩, rfl⟩
    rw [S.cellInvFun_of_mem i hz]
    have hopen : (⟨S.charMap i ⟨x, Metric.ball_subset_closedBall hxball⟩, hz⟩ : S.openCell i) =
        S.openCellHomeomorph i ⟨x, hxball⟩ := Subtype.ext rfl
    rw [hopen, Homeomorph.symm_apply_apply]
    exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph.apply_symm_apply y
  right_inv' z hz := by
    rw [S.cellInvFun_of_mem i hz]
    set u := (S.openCellHomeomorph i).symm ⟨z, hz⟩
    set y := (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph u.1
    have hyc : y ∈ (Metric.closedBall 0 1 : Set (Fin (S.dim i) → ℝ)) :=
      Metric.ball_subset_closedBall (by
        rw [mem_ball_zero_iff]
        exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).norm_unitBallHomeomorph_lt_one_iff.mpr
          (mem_ball_zero_iff.mp u.2))
    rw [S.cellToFun_of_mem i hyc]
    have hsymm : (⟨(EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph.symm y, by
        rw [mem_closedBall_zero_iff]
        exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).norm_unitBallHomeomorph_symm_le_one_iff.mpr
          (mem_closedBall_zero_iff.mp hyc)⟩ :
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (S.dim i))) 1) =
        ⟨u.1, Metric.ball_subset_closedBall u.2⟩ :=
      Subtype.ext
        ((EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph.symm_apply_apply u.1)
    rw [hsymm]
    exact S.charMap_openCellHomeomorph_symm i ⟨z, hz⟩

private lemma continuousOn_cellPartialEquiv (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    ContinuousOn (S.cellPartialEquiv i) (Metric.closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun : (Metric.closedBall (0 : Fin (S.dim i) → ℝ) 1).domRestrict (S.cellPartialEquiv i) =
      fun y : Metric.closedBall (0 : Fin (S.dim i) → ℝ) 1 ↦
        S.charMap i ⟨(EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph.symm y.1, by
          rw [mem_closedBall_zero_iff]
          exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).norm_unitBallHomeomorph_symm_le_one_iff.mpr
            (mem_closedBall_zero_iff.mp y.2)⟩ := by
    ext y
    exact S.cellToFun_of_mem i y.2
  rw [hfun]
  exact (S.charMap i).continuous.comp
    (((EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph.symm.continuous.comp
      continuous_subtype_val).subtype_mk _)

private lemma continuousOn_symm_cellPartialEquiv (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    ContinuousOn (S.cellPartialEquiv i).symm (S.cellPartialEquiv i).target := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun : (S.cellPartialEquiv i).target.domRestrict (S.cellPartialEquiv i).symm =
      fun z : S.openCell i ↦
        (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph
          ((S.openCellHomeomorph i).symm z : EuclideanSpace ℝ (Fin (S.dim i))) := by
    ext z k
    exact congrFun (S.cellInvFun_of_mem i z.2) k
  rw [hfun]
  exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph.continuous.comp
    (continuous_subtype_val.comp (S.openCellHomeomorph i).symm.continuous)

private lemma cellPartialEquiv_image_closedBall (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    S.cellPartialEquiv i '' (Metric.closedBall 0 1 : Set (Fin (S.dim i) → ℝ)) = S.closedCell i := by
  ext z
  simp only [Set.mem_image, closedCell, Set.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    dsimp only [cellPartialEquiv]
    rw [S.cellToFun_of_mem i hy]
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    let y := (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph x.1
    have hy : y ∈ (Metric.closedBall 0 1 : Set (Fin (S.dim i) → ℝ)) := by
      rw [mem_closedBall_zero_iff]
      exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).norm_unitBallHomeomorph_le_one_iff.mpr
        (mem_closedBall_zero_iff.mp x.2)
    refine ⟨y, hy, ?_⟩
    dsimp only [cellPartialEquiv]
    rw [S.cellToFun_of_mem i hy]
    congr 1
    exact Subtype.ext
      ((EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph.symm_apply_apply x.1)

private lemma cellPartialEquiv_image_sphere (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) :
    S.cellPartialEquiv i '' (Metric.sphere 0 1 : Set (Fin (S.dim i) → ℝ)) = S.cellFrontier i := by
  ext z
  simp only [Set.mem_image, cellFrontier, Set.mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyc : y ∈ (Metric.closedBall 0 1 : Set (Fin (S.dim i) → ℝ)) :=
      Metric.sphere_subset_closedBall hy
    dsimp only [cellPartialEquiv]
    rw [S.cellToFun_of_mem i hyc]
    refine ⟨_, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).norm_unitBallHomeomorph_symm_eq_one_iff.mpr
      (mem_sphere_zero_iff_norm.mp hy)
  · rintro ⟨x, hx, rfl⟩
    let y := (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph x.1
    have hys : y ∈ (Metric.sphere 0 1 : Set (Fin (S.dim i) → ℝ)) := by
      rw [mem_sphere_zero_iff_norm]
      exact (EuclideanSpace.equiv (Fin (S.dim i)) ℝ).norm_unitBallHomeomorph_eq_one_iff.mpr
        (mem_sphere_zero_iff_norm.mp hx)
    have hyc : y ∈ (Metric.closedBall 0 1 : Set (Fin (S.dim i) → ℝ)) :=
      Metric.sphere_subset_closedBall hys
    refine ⟨y, hys, ?_⟩
    dsimp only [cellPartialEquiv]
    rw [S.cellToFun_of_mem i hyc]
    congr 1
    exact Subtype.ext
      ((EuclideanSpace.equiv (Fin (S.dim i)) ℝ).unitBallHomeomorph.symm_apply_apply x.1)

private def cellPartialEquivOfDimEq (S : SequentialCellStructure X) (i : Fin (S.numCells + 1))
    {n : ℕ} (hdim : S.dim i = n) : PartialEquiv (Fin n → ℝ) X := by
  cases hdim
  exact S.cellPartialEquiv i

private lemma cellPartialEquivOfDimEq_source (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) {n : ℕ} (hdim : S.dim i = n) :
    (S.cellPartialEquivOfDimEq i hdim).source = Metric.ball 0 1 := by
  cases hdim
  rfl

private lemma cellPartialEquivOfDimEq_target (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) {n : ℕ} (hdim : S.dim i = n) :
    (S.cellPartialEquivOfDimEq i hdim).target = S.openCell i := by
  cases hdim
  rfl

private lemma continuousOn_cellPartialEquivOfDimEq (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) {n : ℕ} (hdim : S.dim i = n) :
    ContinuousOn (S.cellPartialEquivOfDimEq i hdim) (Metric.closedBall 0 1) := by
  cases hdim
  exact S.continuousOn_cellPartialEquiv i

private lemma continuousOn_symm_cellPartialEquivOfDimEq (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) {n : ℕ} (hdim : S.dim i = n) :
    ContinuousOn (S.cellPartialEquivOfDimEq i hdim).symm
      (S.cellPartialEquivOfDimEq i hdim).target := by
  cases hdim
  exact S.continuousOn_symm_cellPartialEquiv i

private lemma cellPartialEquivOfDimEq_image_closedBall (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) {n : ℕ} (hdim : S.dim i = n) :
    S.cellPartialEquivOfDimEq i hdim '' Metric.closedBall 0 1 = S.closedCell i := by
  cases hdim
  exact S.cellPartialEquiv_image_closedBall i

private lemma cellPartialEquivOfDimEq_image_sphere (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) {n : ℕ} (hdim : S.dim i = n) :
    S.cellPartialEquivOfDimEq i hdim '' Metric.sphere 0 1 = S.cellFrontier i := by
  cases hdim
  exact S.cellPartialEquiv_image_sphere i

private lemma cellPartialEquivOfDimEq_image_ball (S : SequentialCellStructure X)
    (i : Fin (S.numCells + 1)) {n : ℕ} (hdim : S.dim i = n) :
    S.cellPartialEquivOfDimEq i hdim '' Metric.ball 0 1 = S.openCell i := by
  rw [← S.cellPartialEquivOfDimEq_source i hdim, PartialEquiv.image_source_eq_target,
    S.cellPartialEquivOfDimEq_target i hdim]

private lemma eventually_isEmpty_cellOfDim (S : SequentialCellStructure X) :
    ∀ᶠ n in Filter.atTop, IsEmpty (ULift {i : Fin (S.numCells + 1) // S.dim i = n}) := by
  refine Filter.eventually_atTop.mpr ⟨(Finset.univ.image S.dim).sup id + 1, fun n hn ↦ ?_⟩
  refine ⟨fun c ↦ ?_⟩
  have hle : S.dim c.down.1 ≤ (Finset.univ.image S.dim).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem S.dim (Finset.mem_univ c.down.1))
  have hdim : S.dim c.down.1 = n := c.down.2
  omega

private lemma cw_pairwiseDisjoint (S : SequentialCellStructure X) :
    (Set.univ : Set (Σ n, ULift {i : Fin (S.numCells + 1) // S.dim i = n})).PairwiseDisjoint
      (fun ni ↦ S.cellPartialEquivOfDimEq ni.2.down.1 ni.2.down.2 '' Metric.ball 0 1) := by
  rintro ⟨n, c₁⟩ - ⟨m, c₂⟩ - hne
  dsimp only [Function.onFun]
  rw [S.cellPartialEquivOfDimEq_image_ball c₁.down.1 c₁.down.2,
    S.cellPartialEquivOfDimEq_image_ball c₂.down.1 c₂.down.2]
  refine S.pairwiseDisjoint (Set.mem_univ c₁.down.1) (Set.mem_univ c₂.down.1) fun hij ↦ hne ?_
  have hnm : n = m := c₁.down.2.symm.trans (hij ▸ c₂.down.2)
  subst hnm
  exact congrArg (Sigma.mk _) (ULift.ext (Subtype.ext hij))

private lemma cw_mapsTo (S : SequentialCellStructure X) (hdim : S.HasLowerDimFrontier) (n : ℕ)
    (c : ULift {i : Fin (S.numCells + 1) // S.dim i = n}) :
    Set.MapsTo (S.cellPartialEquivOfDimEq c.down.1 c.down.2) (Metric.sphere 0 1)
      (⋃ (m < n) (d : ULift {i : Fin (S.numCells + 1) // S.dim i = m}),
        S.cellPartialEquivOfDimEq d.down.1 d.down.2 '' Metric.closedBall 0 1) := by
  intro y hy
  have hymem : S.cellPartialEquivOfDimEq c.down.1 c.down.2 y ∈ S.cellFrontier c.down.1 := by
    rw [← S.cellPartialEquivOfDimEq_image_sphere c.down.1 c.down.2]
    exact ⟨y, hy, rfl⟩
  obtain ⟨j, hjdim, hjopen⟩ := Set.mem_iUnion₂.mp (hdim c.down.1 hymem)
  rw [c.down.2] at hjdim
  refine Set.mem_iUnion₂.mpr ⟨S.dim j, hjdim, Set.mem_iUnion.mpr ⟨ULift.up ⟨j, rfl⟩, ?_⟩⟩
  rw [S.cellPartialEquivOfDimEq_image_closedBall j rfl]
  exact S.openCell_subset_closedCell j hjopen

private lemma cw_union (S : SequentialCellStructure X) :
    (⋃ (n : ℕ) (c : ULift {i : Fin (S.numCells + 1) // S.dim i = n}),
      S.cellPartialEquivOfDimEq c.down.1 c.down.2 '' Metric.closedBall 0 1) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hx : x ∈ ⋃ i, S.charMap i ''
      (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin (S.dim i))))) := by
    rw [S.iUnion_openCell]
    trivial
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨S.dim i, Set.mem_iUnion.mpr ⟨ULift.up ⟨i, rfl⟩, ?_⟩⟩
  rw [S.cellPartialEquivOfDimEq_image_closedBall i rfl]
  exact S.openCell_subset_closedCell i hxi

private structure FiniteCWBundle (Y : Type*) [TopologicalSpace Y] where
  cw : Topology.CWComplex (Set.univ : Set Y)
  fin : @Topology.RelCWComplex.Finite Y _ (Set.univ : Set Y) ∅ (by let _ := cw; infer_instance)

private def mkFiniteCWBundle (S : SequentialCellStructure X) (hdim : S.HasLowerDimFrontier) :
    FiniteCWBundle X :=
  ⟨Topology.CWComplex.mkFinite (Set.univ : Set X)
      (fun n ↦ ULift {i : Fin (S.numCells + 1) // S.dim i = n})
      (fun _ c ↦ S.cellPartialEquivOfDimEq c.down.1 c.down.2)
      S.eventually_isEmpty_cellOfDim
      (fun _ ↦ inferInstance)
      (fun _ c ↦ S.cellPartialEquivOfDimEq_source c.down.1 c.down.2)
      (fun _ c ↦ S.continuousOn_cellPartialEquivOfDimEq c.down.1 c.down.2)
      (fun _ c ↦ S.continuousOn_symm_cellPartialEquivOfDimEq c.down.1 c.down.2)
      S.cw_pairwiseDisjoint
      (S.cw_mapsTo hdim)
      S.cw_union,
    Topology.CWComplex.finite_mkFinite (Set.univ : Set X)
      (fun n ↦ ULift {i : Fin (S.numCells + 1) // S.dim i = n})
      (fun _ c ↦ S.cellPartialEquivOfDimEq c.down.1 c.down.2)
      S.eventually_isEmpty_cellOfDim
      (fun _ ↦ inferInstance)
      (fun _ c ↦ S.cellPartialEquivOfDimEq_source c.down.1 c.down.2)
      (fun _ c ↦ S.continuousOn_cellPartialEquivOfDimEq c.down.1 c.down.2)
      (fun _ c ↦ S.continuousOn_symm_cellPartialEquivOfDimEq c.down.1 c.down.2)
      S.cw_pairwiseDisjoint
      (S.cw_mapsTo hdim)
      S.cw_union⟩

/-- Every sequential cell structure whose cell frontiers map into open cells of strictly smaller
dimension induces a canonical finite CW complex structure on `Set.univ`. -/
@[instance_reducible]
def toCWComplex (S : SequentialCellStructure X) (hdim : S.HasLowerDimFrontier) :
    Topology.CWComplex (Set.univ : Set X) :=
  (S.mkFiniteCWBundle hdim).cw

/-- The CW complex `S.toCWComplex hdim` is finite. -/
theorem finite_toCWComplex (S : SequentialCellStructure X) (hdim : S.HasLowerDimFrontier) :
    let _ := S.toCWComplex hdim
    Topology.RelCWComplex.Finite (Set.univ : Set X) :=
  (S.mkFiniteCWBundle hdim).fin

/-- Every Hausdorff space admitting a sequential cell structure with lower-dimensional frontiers
has finite CW type. -/
theorem finiteCWType (S : SequentialCellStructure X) (hdim : S.HasLowerDimFrontier) :
    TauCeti.FiniteCWType X := by
  let _ : Topology.CWComplex (Set.univ : Set X) := S.toCWComplex hdim
  let _ : Topology.RelCWComplex.Finite (Set.univ : Set X) := S.finite_toCWComplex hdim
  let _ : TauCeti.FiniteCWType (Set.univ : Set X) :=
    @TauCeti.FiniteCWType.of_cwComplex X _ _ (Set.univ : Set X)
      (S.toCWComplex hdim) (S.finite_toCWComplex hdim)
  exact (Homeomorph.Set.univ X).symm.finiteCWType

end CWBridge

end SequentialCellStructure

section Witness

private lemma norm_euclideanFin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]

/-- Coordinate midpoint map sends `closedBall 0 1` in `ℝ¹` into `unitInterval`. -/
lemma unitIntervalEdge_mem_Icc (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (x.1 0 + 1) / 2 ∈ unitInterval := by
  have habs : |x.1 0| ≤ 1 := by
    rw [← norm_euclideanFin1]
    exact mem_closedBall_zero_iff.mp x.2
  rcases abs_le.mp habs with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

/-- Continuity of the coordinate midpoint map into `unitInterval`. -/
lemma continuous_unitIntervalEdge :
    Continuous (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
      (⟨(x.1 0 + 1) / 2, unitIntervalEdge_mem_Icc x⟩ : unitInterval)) :=
  (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val).add
    continuous_const).div_const 2 |>.subtype_mk unitIntervalEdge_mem_Icc

/-- Characteristic map for the `1`-cell of `unitIntervalSequentialCellStructure`. -/
@[expose]
def unitIntervalEdgeMap :
    C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, unitInterval) :=
  ⟨fun x ↦ ⟨(x.1 0 + 1) / 2, unitIntervalEdge_mem_Icc x⟩, continuous_unitIntervalEdge⟩

/-- Evaluation formula for `unitIntervalEdgeMap`. -/
@[simp, grind =]
theorem unitIntervalEdgeMap_apply (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (unitIntervalEdgeMap x : ℝ) = (x.1 0 + 1) / 2 := rfl

/-- Cell dimensions for `unitIntervalSequentialCellStructure`: `0, 0, 1`. -/
abbrev unitIntervalDimAux : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | _ => 1

/-- Characteristic map family for `unitIntervalSequentialCellStructure`. -/
@[expose]
def unitIntervalCharMapAux :
    (n : ℕ) →
      C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (unitIntervalDimAux n))) 1, unitInterval)
  | 0 => ContinuousMap.const _ 0
  | 1 => ContinuousMap.const _ 1
  | _ + 2 => unitIntervalEdgeMap

/-- Evaluation of `unitIntervalCharMapAux 0`. -/
@[simp, grind =]
theorem unitIntervalCharMapAux_zero
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :
    unitIntervalCharMapAux 0 x = 0 := rfl

/-- Evaluation of `unitIntervalCharMapAux 1`. -/
@[simp, grind =]
theorem unitIntervalCharMapAux_one
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :
    unitIntervalCharMapAux 1 x = 1 := rfl

/-- Evaluation of `unitIntervalCharMapAux 2`. -/
@[simp, grind =]
theorem unitIntervalCharMapAux_two
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (unitIntervalCharMapAux 2 x : ℝ) = (x.1 0 + 1) / 2 := rfl

private lemma unitIntervalCharMapAux_openCell0 :
    unitIntervalCharMapAux 0 ''
      (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0)))) =
      {(0 : unitInterval)} := by
  ext t
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, unitIntervalCharMapAux_zero]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm,
    fun h ↦ ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.mem_ball_self zero_lt_one, h.symm⟩⟩

private lemma unitIntervalCharMapAux_openCell1 :
    unitIntervalCharMapAux 1 ''
      (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0)))) =
      {(1 : unitInterval)} := by
  ext t
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, unitIntervalCharMapAux_one]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm,
    fun h ↦ ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.mem_ball_self zero_lt_one, h.symm⟩⟩

private lemma unitIntervalCharMapAux_openCell2 :
    unitIntervalCharMapAux 2 ''
      (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) =
      {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
  ext t
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, _⟩, hx, rfl⟩
    have habs : |x 0| < 1 := by
      rw [← norm_euclideanFin1]
      exact mem_ball_zero_iff.mp hx
    rcases abs_lt.mp habs with ⟨h1, h2⟩
    rw [unitIntervalCharMapAux_two]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ht0, ht1⟩
    let x : EuclideanSpace ℝ (Fin 1) := (2 * (t : ℝ) - 1) • EuclideanSpace.single 0 (1 : ℝ)
    have hx0 : x 0 = 2 * (t : ℝ) - 1 := by simp [x]
    have hxball : x ∈ (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
      rw [mem_ball_zero_iff, norm_euclideanFin1, hx0, abs_lt]
      exact ⟨by linarith, by linarith⟩
    refine ⟨⟨x, Metric.ball_subset_closedBall hxball⟩, hxball, Subtype.ext ?_⟩
    rw [unitIntervalCharMapAux_two, hx0]
    ring

/-- Nontrivial sequential cell structure on `unitInterval` with two `0`-cells (`0` and `1`)
and one `1`-cell (`(0, 1)`). -/
@[expose]
def unitIntervalSequentialCellStructure : SequentialCellStructure unitInterval where
  numCells := 2
  dim i := unitIntervalDimAux i.1
  charMap i := unitIntervalCharMapAux i.1
  pairwiseDisjoint := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> dsimp only [Function.onFun]
    · change Disjoint
        (unitIntervalCharMapAux 0 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0)))))
        (unitIntervalCharMapAux 1 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0)))))
      rw [unitIntervalCharMapAux_openCell0, unitIntervalCharMapAux_openCell1]
      simp
    · change Disjoint
        (unitIntervalCharMapAux 0 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0)))))
        (unitIntervalCharMapAux 2 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 1)))))
      rw [unitIntervalCharMapAux_openCell0, unitIntervalCharMapAux_openCell2]
      exact Set.disjoint_singleton_left.mpr fun h ↦ lt_irrefl (0 : ℝ) h.1
    · change Disjoint
        (unitIntervalCharMapAux 1 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0)))))
        (unitIntervalCharMapAux 0 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0)))))
      rw [unitIntervalCharMapAux_openCell1, unitIntervalCharMapAux_openCell0]
      simp
    · change Disjoint
        (unitIntervalCharMapAux 1 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0)))))
        (unitIntervalCharMapAux 2 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 1)))))
      rw [unitIntervalCharMapAux_openCell1, unitIntervalCharMapAux_openCell2]
      exact Set.disjoint_singleton_left.mpr fun h ↦ lt_irrefl (1 : ℝ) h.2
    · change Disjoint
        (unitIntervalCharMapAux 2 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 1)))))
        (unitIntervalCharMapAux 0 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0)))))
      rw [unitIntervalCharMapAux_openCell2, unitIntervalCharMapAux_openCell0]
      exact Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl (0 : ℝ) h.1
    · change Disjoint
        (unitIntervalCharMapAux 2 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 1)))))
        (unitIntervalCharMapAux 1 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0)))))
      rw [unitIntervalCharMapAux_openCell2, unitIntervalCharMapAux_openCell1]
      exact Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl (1 : ℝ) h.2
  iUnion_openCell := by
    refine Set.eq_univ_of_forall fun t ↦ ?_
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change t ∈ unitIntervalCharMapAux 0 ''
        (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0))))
      rw [unitIntervalCharMapAux_openCell0]
      exact Set.mem_singleton_iff.mpr (Subtype.ext ht0.symm)
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
        change t ∈ unitIntervalCharMapAux 1 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0))))
        rw [unitIntervalCharMapAux_openCell1]
        exact Set.mem_singleton_iff.mpr (Subtype.ext ht1)
      · refine Set.mem_iUnion.mpr ⟨2, ?_⟩
        change t ∈ unitIntervalCharMapAux 2 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 1))))
        rw [unitIntervalCharMapAux_openCell2]
        exact ⟨ht0, ht1⟩
  isEmbedding_ball := by
    intro i
    fin_cases i
    · have : Subsingleton (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
        ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
      exact ⟨IsInducing.of_subsingleton _, Function.injective_of_subsingleton _⟩
    · have : Subsingleton (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
        ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
      exact ⟨IsInducing.of_subsingleton _, Function.injective_of_subsingleton _⟩
    · change Topology.IsEmbedding
        (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
          unitIntervalCharMapAux 2 ⟨x.1, Metric.ball_subset_closedBall x.2⟩)
      let f : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 → unitInterval :=
        fun x ↦ unitIntervalCharMapAux 2 ⟨x.1, Metric.ball_subset_closedBall x.2⟩
      let g : unitInterval → EuclideanSpace ℝ (Fin 1) :=
        fun t ↦ (2 * (t : ℝ) - 1) • EuclideanSpace.single 0 (1 : ℝ)
      have hf : Continuous f :=
        (unitIntervalCharMapAux 2).continuous.comp
          (continuous_subtype_val.subtype_mk fun x ↦ Metric.ball_subset_closedBall x.2)
      have hg : Continuous g :=
        ((continuous_const.mul continuous_subtype_val).sub continuous_const).smul continuous_const
      have hcomp : g ∘ f = Subtype.val := by
        ext x k
        fin_cases k
        simp [f, g, unitIntervalCharMapAux_two]
        ring
      exact Topology.IsEmbedding.of_comp hf hg (by rw [hcomp]; exact IsEmbedding.subtypeVal)
  frontier_subset_prev := by
    intro i
    fin_cases i
    · rintro t ⟨⟨x, _⟩, hx, _⟩
      have hx0 : x = 0 := by ext k; exact Fin.elim0 k
      have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      rw [hx0, norm_zero] at hnorm
      exact absurd hnorm zero_ne_one
    · rintro t ⟨⟨x, _⟩, hx, _⟩
      have hx0 : x = 0 := by ext k; exact Fin.elim0 k
      have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      rw [hx0, norm_zero] at hnorm
      exact absurd hnorm zero_ne_one
    · dsimp only
      rintro t ⟨⟨x, _⟩, hx, rfl⟩
      have habs : |x 0| = 1 := by
        rw [← norm_euclideanFin1]
        exact mem_sphere_zero_iff_norm.mp hx
      rcases abs_eq zero_le_one |>.mp habs with hx1 | hxm1
      · refine Set.mem_iUnion.mpr ⟨⟨1, by decide⟩, ?_⟩
        change unitIntervalCharMapAux 2 ⟨x, Metric.sphere_subset_closedBall hx⟩ ∈
          unitIntervalCharMapAux 1 ''
            (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0))))
        rw [unitIntervalCharMapAux_openCell1]
        refine Set.mem_singleton_iff.mpr (Subtype.ext ?_)
        rw [unitIntervalCharMapAux_two]
        change (x 0 + 1) / 2 = (1 : ℝ)
        linarith
      · refine Set.mem_iUnion.mpr ⟨⟨0, by decide⟩, ?_⟩
        change unitIntervalCharMapAux 2 ⟨x, Metric.sphere_subset_closedBall hx⟩ ∈
          unitIntervalCharMapAux 0 ''
            (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0))))
        rw [unitIntervalCharMapAux_openCell0]
        refine Set.mem_singleton_iff.mpr (Subtype.ext ?_)
        rw [unitIntervalCharMapAux_two]
        change (x 0 + 1) / 2 = (0 : ℝ)
        linarith

/-- `unitIntervalSequentialCellStructure` has `numCells = 2`. -/
@[simp, grind =]
theorem unitIntervalSequentialCellStructure_numCells :
    unitIntervalSequentialCellStructure.numCells = 2 := rfl

/-- `unitIntervalSequentialCellStructure` assigns dimension `0` to cells `0` and `1` and dimension
`1` to cell `2`. -/
@[simp, grind =]
theorem unitIntervalSequentialCellStructure_dim (i : Fin 3) :
    unitIntervalSequentialCellStructure.dim i = unitIntervalDimAux i.1 := rfl

/-- `unitIntervalSequentialCellStructure` satisfies `HasLowerDimFrontier`. -/
theorem unitIntervalSequentialCellStructure_hasLowerDimFrontier :
    unitIntervalSequentialCellStructure.HasLowerDimFrontier := by
  dsimp only [SequentialCellStructure.HasLowerDimFrontier, unitIntervalSequentialCellStructure]
  intro i
  fin_cases i
  · rintro t ⟨⟨x, _⟩, hx, _⟩
    have hx0 : x = 0 := by ext k; exact Fin.elim0 k
    have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    rw [hx0, norm_zero] at hnorm
    exact absurd hnorm zero_ne_one
  · rintro t ⟨⟨x, _⟩, hx, _⟩
    have hx0 : x = 0 := by ext k; exact Fin.elim0 k
    have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    rw [hx0, norm_zero] at hnorm
    exact absurd hnorm zero_ne_one
  · dsimp only
    rintro t ⟨⟨x, _⟩, hx, rfl⟩
    have habs : |x 0| = 1 := by
      rw [← norm_euclideanFin1]
      exact mem_sphere_zero_iff_norm.mp hx
    rcases abs_eq zero_le_one |>.mp habs with hx1 | hxm1
    · refine Set.mem_iUnion₂.mpr ⟨1, by decide, ?_⟩
      change unitIntervalCharMapAux 2 ⟨x, Metric.sphere_subset_closedBall hx⟩ ∈
        unitIntervalCharMapAux 1 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0))))
      rw [unitIntervalCharMapAux_openCell1]
      refine Set.mem_singleton_iff.mpr (Subtype.ext ?_)
      rw [unitIntervalCharMapAux_two]
      change (x 0 + 1) / 2 = (1 : ℝ)
      linarith
    · refine Set.mem_iUnion₂.mpr ⟨0, by decide, ?_⟩
      change unitIntervalCharMapAux 2 ⟨x, Metric.sphere_subset_closedBall hx⟩ ∈
        unitIntervalCharMapAux 0 ''
          (Subtype.val ⁻¹' (Metric.ball 0 1 : Set (EuclideanSpace ℝ (Fin 0))))
      rw [unitIntervalCharMapAux_openCell0]
      refine Set.mem_singleton_iff.mpr (Subtype.ext ?_)
      rw [unitIntervalCharMapAux_two]
      change (x 0 + 1) / 2 = (0 : ℝ)
      linarith

/-- Non-vacuity witness: there exists a nontrivial compact Hausdorff space admitting a sequential
cell structure with lower-dimensional frontiers. -/
theorem nonempty_sequentialCellStructure_hasLowerDimFrontier :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (S : SequentialCellStructure X),
      Nontrivial X ∧ S.HasLowerDimFrontier :=
  ⟨unitInterval, inferInstance, inferInstance, unitIntervalSequentialCellStructure,
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩,
    unitIntervalSequentialCellStructure_hasLowerDimFrontier⟩

end Witness

end Topology.CWComplex
