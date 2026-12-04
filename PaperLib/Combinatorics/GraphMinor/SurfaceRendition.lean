module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.PathConnected
public import PaperLib.Combinatorics.GraphMinor.BlockTreeDecomposition
public import PaperLib.Combinatorics.GraphMinor.OddCyclePacking
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TauCeti.Geometry.Manifold.Basic

/-!
# Surface Renditions and Paintings of Graphs

This module develops the topological foundations of paintings and $\Sigma$-renditions of graphs
in surfaces, following topological graph minor structure theory (Robertson–Seymour;
Kawarabayashi–Thomas–Wollan).

## Main definitions

* `SimpleGraph.Surface.unitClosedDisk`, `SimpleGraph.Surface.unitCircleBoundary`: the closed unit
  $2$-disk and its boundary circle in $\mathbb{R}^2$.
* `SimpleGraph.Surface.IsClosedDiskIn`: subsets of a topological space homeomorphic to the closed
  unit $2$-disk.
* `SimpleGraph.Surface.IsContractibleCurve`, `SimpleGraph.Surface.IsNonContractibleCurve`:
  simple closed curves that bound (resp. do not bound) a closed disk.
* `SimpleGraph.Surface.MobiusBand`, `SimpleGraph.Surface.IsOneSidedCurve`: the canonical closed
  Möbius band quotient and one-sided non-contractible simple closed curves.
* `SimpleGraph.Surface.Painting`: a painting $\Gamma = (U, N)$ in a topological space $S$,
  together with its cells, boundary nodes, vortices, breadth, and vortex-freeness.
* `SimpleGraph.SigmaRendition`: a $\Sigma$-rendition $\rho = (\Gamma, \sigma, \pi)$ of a simple
  graph $G$, together with vortex-interior deletion, grounded walks, parity-preserving cells,
  $2$-connected cells, aligned disks, grounded and flat subgraphs, cycle traces, and
  (non-orientable) even-faced renditions.

## Main results

* Topological closure and homeomorphism invariance of closed disks, contractible curves,
  non-contractible curves, and one-sided curves, including closedness of disks in compact
  connected surfaces (`TauCeti.IsCompactConnectedSurface`).
* Boundary separation induced by each cell of a $\Sigma$-rendition via
  `SimpleGraph.IsXYSeparation`.
* Connection to odd cycle packing (`SimpleGraph.HasOddCyclePacking`,
  `SimpleGraph.oddCyclePackingNum`): grounded odd cycles witness an odd cycle packing of size $1$,
  and every $\Sigma$-rendition of a finite graph with odd cycle packing number $0$ is
  non-orientably even-faced around every subgraph.
* Concrete positive and negative witnesses on `unitClosedDisk` for $K_2$, $K_3$, and $K_4$
  demonstrating vortex-freeness, breadth, parity preservation, and even-facedness.

All results are proved under standard Lean axioms.
-/

public section

open scoped Topology

namespace SimpleGraph.Surface

/-! ### Unit closed 2-disk, closed disks, and curves in surfaces -/

/-- The closed unit $2$-disk in $\mathbb{R}^2$. -/
@[expose] noncomputable def unitClosedDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1

/-- Unfolding lemma for `unitClosedDisk`. -/
theorem unitClosedDisk_def :
    unitClosedDisk = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  rfl

/-- Membership characterization for `unitClosedDisk`. -/
@[simp] theorem mem_unitClosedDisk_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitClosedDisk ↔ ‖x‖ ≤ 1 := by
  simp [unitClosedDisk]

/-- The unit circle boundary of `unitClosedDisk` in $\mathbb{R}^2$. -/
@[expose] noncomputable def unitCircleBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 1

/-- Unfolding lemma for `unitCircleBoundary`. -/
theorem unitCircleBoundary_def :
    unitCircleBoundary = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  rfl

/-- Membership characterization for `unitCircleBoundary`. -/
@[simp] theorem mem_unitCircleBoundary_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitCircleBoundary ↔ ‖x‖ = 1 := by
  simp [unitCircleBoundary]

/-- The unit circle boundary is contained in the closed unit disk. -/
theorem unitCircleBoundary_subset_unitClosedDisk :
    unitCircleBoundary ⊆ unitClosedDisk := by
  intro x hx
  rw [mem_unitCircleBoundary_iff] at hx
  rw [mem_unitClosedDisk_iff, hx]

/-- The closed unit $2$-disk is compact. -/
theorem isCompact_unitClosedDisk : IsCompact unitClosedDisk :=
  isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The closed unit $2$-disk is closed. -/
theorem isClosed_unitClosedDisk : IsClosed unitClosedDisk :=
  Metric.isClosed_closedBall

/-- The closed unit $2$-disk is path-connected. -/
theorem isPathConnected_unitClosedDisk : IsPathConnected unitClosedDisk :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected ⟨0, by simp⟩

/-- The frontier of the closed unit $2$-disk is the unit circle boundary. -/
theorem frontier_unitClosedDisk : frontier unitClosedDisk = unitCircleBoundary := by
  simpa [unitClosedDisk, unitCircleBoundary] using
    frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero

/-- A subset `D` of a topological space `S` is a closed disk if it is homeomorphic to
`unitClosedDisk`. -/
@[expose] def IsClosedDiskIn (S : Type*) [TopologicalSpace S] (D : Set S) : Prop :=
  Nonempty (unitClosedDisk ≃ₜ D)

/-- Equivalence characterization for `IsClosedDiskIn`. -/
theorem isClosedDiskIn_iff {S : Type*} [TopologicalSpace S] {D : Set S} :
    IsClosedDiskIn S D ↔ Nonempty (unitClosedDisk ≃ₜ D) :=
  Iff.rfl

/-- `unitClosedDisk` is a closed disk in $\mathbb{R}^2$. -/
theorem isClosedDiskIn_unitClosedDisk :
    IsClosedDiskIn (EuclideanSpace ℝ (Fin 2)) unitClosedDisk :=
  ⟨Homeomorph.refl _⟩

/-- The whole space `unitClosedDisk` is a closed disk in itself. -/
theorem isClosedDiskIn_univ_unitClosedDisk :
    IsClosedDiskIn unitClosedDisk Set.univ :=
  ⟨(Homeomorph.Set.univ unitClosedDisk).symm⟩

/-- Every closed disk in a topological space is compact. -/
theorem IsClosedDiskIn.isCompact {S : Type*} [TopologicalSpace S] {D : Set S}
    (hD : IsClosedDiskIn S D) : IsCompact D := by
  rcases hD with ⟨e⟩
  have : CompactSpace unitClosedDisk := isCompact_iff_compactSpace.mp isCompact_unitClosedDisk
  have : CompactSpace D := e.compactSpace
  exact isCompact_iff_compactSpace.mpr this

/-- Every closed disk in a topological space is path-connected. -/
theorem IsClosedDiskIn.isPathConnected {S : Type*} [TopologicalSpace S] {D : Set S}
    (hD : IsClosedDiskIn S D) : IsPathConnected D := by
  rcases hD with ⟨e⟩
  have : PathConnectedSpace unitClosedDisk :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_unitClosedDisk
  have hpc : IsPathConnected (e '' Set.univ) :=
    (isPathConnected_univ (X := unitClosedDisk)).image e.continuous
  rw [Set.image_univ, e.surjective.range_eq] at hpc
  exact isPathConnected_iff_pathConnectedSpace.mpr
    ((pathConnectedSpace_iff_univ (X := D)).mpr hpc)

/-- Every closed disk in a topological space is connected. -/
theorem IsClosedDiskIn.isConnected {S : Type*} [TopologicalSpace S] {D : Set S}
    (hD : IsClosedDiskIn S D) : IsConnected D :=
  hD.isPathConnected.isConnected

/-- Every closed disk in a Hausdorff space is closed. -/
theorem IsClosedDiskIn.isClosed {S : Type*} [TopologicalSpace S] [T2Space S] {D : Set S}
    (hD : IsClosedDiskIn S D) : IsClosed D :=
  hD.isCompact.isClosed

/-- Every closed disk in a compact connected surface is closed. -/
theorem IsClosedDiskIn.isClosed_of_isCompactConnectedSurface
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (hS : TauCeti.IsCompactConnectedSurface S) {D : Set S}
    (hD : IsClosedDiskIn S D) : IsClosed D := by
  have : T2Space S := (TauCeti.isCompactConnectedSurface_iff.mp hS).1
  exact hD.isClosed

/-- Closed disks are preserved under homeomorphisms. -/
theorem IsClosedDiskIn.image {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (e : S ≃ₜ S') {D : Set S} (hD : IsClosedDiskIn S D) :
    IsClosedDiskIn S' (e '' D) := by
  rcases hD with ⟨h⟩
  exact ⟨h.trans (e.image D)⟩

/-- Homeomorphism invariance of `IsClosedDiskIn`. -/
theorem isClosedDiskIn_image_iff {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (e : S ≃ₜ S') {D : Set S} :
    IsClosedDiskIn S' (e '' D) ↔ IsClosedDiskIn S D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image e⟩
  have h' := h.image e.symm
  rw [← Set.image_comp] at h'
  simpa using h'

/-- A simple closed curve `C` in `S` is contractible if it is the frontier of a closed disk in
`S`. -/
@[expose] def IsContractibleCurve (S : Type*) [TopologicalSpace S] (C : Set S) : Prop :=
  TopologicalSpace.IsSimpleClosedCurve C ∧
    ∃ D : Set S, IsClosedDiskIn S D ∧ frontier D = C

/-- Equivalence characterization for `IsContractibleCurve`. -/
theorem isContractibleCurve_iff {S : Type*} [TopologicalSpace S] {C : Set S} :
    IsContractibleCurve S C ↔
      TopologicalSpace.IsSimpleClosedCurve C ∧
        ∃ D : Set S, IsClosedDiskIn S D ∧ frontier D = C :=
  Iff.rfl

/-- Contractible curves are preserved under homeomorphisms. -/
theorem IsContractibleCurve.image {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (e : S ≃ₜ S') {C : Set S} (hC : IsContractibleCurve S C) :
    IsContractibleCurve S' (e '' C) := by
  rcases hC with ⟨hscc, D, hD, hfr⟩
  exact ⟨hscc.image e, e '' D, hD.image e, by rw [← hfr, e.image_frontier]⟩

/-- A simple closed curve `C` in `S` is non-contractible if it is not contractible. -/
@[expose] def IsNonContractibleCurve (S : Type*) [TopologicalSpace S] (C : Set S) : Prop :=
  TopologicalSpace.IsSimpleClosedCurve C ∧ ¬ IsContractibleCurve S C

/-- Equivalence characterization for `IsNonContractibleCurve`. -/
theorem isNonContractibleCurve_iff {S : Type*} [TopologicalSpace S] {C : Set S} :
    IsNonContractibleCurve S C ↔
      TopologicalSpace.IsSimpleClosedCurve C ∧ ¬ IsContractibleCurve S C :=
  Iff.rfl

/-- A contractible curve is not non-contractible. -/
theorem IsContractibleCurve.not_isNonContractibleCurve {S : Type*} [TopologicalSpace S]
    {C : Set S} (hC : IsContractibleCurve S C) : ¬ IsNonContractibleCurve S C :=
  fun h ↦ h.2 hC

/-- Non-contractible curves are preserved under homeomorphisms. -/
theorem IsNonContractibleCurve.image {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (e : S ≃ₜ S') {C : Set S} (hC : IsNonContractibleCurve S C) :
    IsNonContractibleCurve S' (e '' C) := by
  refine ⟨hC.1.image e, fun h ↦ hC.2 ?_⟩
  have h' := h.image e.symm
  rw [← Set.image_comp] at h'
  simpa using h'

/-! ### Möbius band and one-sided curves -/

/-- The equivalence relation on $[0, 1] \times [-1, 1]$ identifying $(0, t)$ with $(1, -t)$ to
form the closed Möbius band. -/
@[expose] def mobiusRel (p q : Set.Icc (0 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) : Prop :=
  p = q ∨
    (p.1.1 = 0 ∧ q.1.1 = 1 ∧ p.2.1 = -q.2.1) ∨
    (p.1.1 = 1 ∧ q.1.1 = 0 ∧ p.2.1 = -q.2.1)

/-- Equivalence characterization for `mobiusRel`. -/
theorem mobiusRel_iff {p q : Set.Icc (0 : ℝ) 1 × Set.Icc (-1 : ℝ) 1} :
    mobiusRel p q ↔
      p = q ∨
        (p.1.1 = 0 ∧ q.1.1 = 1 ∧ p.2.1 = -q.2.1) ∨
        (p.1.1 = 1 ∧ q.1.1 = 0 ∧ p.2.1 = -q.2.1) :=
  Iff.rfl

/-- The setoid defining the closed Möbius band. -/
@[expose] def mobiusSetoid : Setoid (Set.Icc (0 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) where
  r := mobiusRel
  iseqv := by
    refine ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩
    · intro p q h
      rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨h2, h1, by linarith⟩)
      · exact Or.inr (Or.inl ⟨h2, h1, by linarith⟩)
    · intro p q r hpq hqr
      rcases hpq with rfl | ⟨hp1, hq1, hp2⟩ | ⟨hp1, hq1, hp2⟩
      · exact hqr
      · rcases hqr with rfl | ⟨hq1', _, _⟩ | ⟨_, hr1, hq2⟩
        · exact Or.inr (Or.inl ⟨hp1, hq1, hp2⟩)
        · linarith
        · exact Or.inl (Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith)))
      · rcases hqr with rfl | ⟨_, hr1, hq2⟩ | ⟨hq1', _, _⟩
        · exact Or.inr (Or.inr ⟨hp1, hq1, hp2⟩)
        · exact Or.inl (Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith)))
        · linarith

/-- The canonical closed Möbius band $[0, 1] \times [-1, 1] / ((0, t) \sim (1, -t))$ equipped with
the quotient topology. -/
@[expose] def MobiusBand : Type :=
  Quotient mobiusSetoid

/-- Unfolding lemma for `MobiusBand`. -/
theorem mobiusBand_def : MobiusBand = Quotient mobiusSetoid :=
  rfl

/-- The quotient topology on `MobiusBand`. -/
instance instTopologicalSpaceMobiusBand : TopologicalSpace MobiusBand :=
  instTopologicalSpaceQuotient

/-- The core circle $[0, 1] \times \{0\}$ inside `MobiusBand`. -/
@[expose] def mobiusCore : Set MobiusBand :=
  Quotient.mk mobiusSetoid '' {p : Set.Icc (0 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 | p.2.1 = 0}

/-- Unfolding lemma for `mobiusCore`. -/
theorem mobiusCore_def :
    mobiusCore =
      Quotient.mk mobiusSetoid '' {p : Set.Icc (0 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 | p.2.1 = 0} :=
  rfl

/-- A non-contractible simple closed curve `C` in `S` is one-sided if it admits a closed Möbius
band neighborhood whose core maps onto `C`. -/
@[expose] def IsOneSidedCurve (S : Type*) [TopologicalSpace S] (C : Set S) : Prop :=
  IsNonContractibleCurve S C ∧
    ∃ (U : Set S) (e : MobiusBand ≃ₜ U),
      U ∈ nhdsSet C ∧ (fun x : U ↦ (x : S)) '' (e '' mobiusCore) = C

/-- Equivalence characterization for `IsOneSidedCurve`. -/
theorem isOneSidedCurve_iff {S : Type*} [TopologicalSpace S] {C : Set S} :
    IsOneSidedCurve S C ↔
      IsNonContractibleCurve S C ∧
        ∃ (U : Set S) (e : MobiusBand ≃ₜ U),
          U ∈ nhdsSet C ∧ (fun x : U ↦ (x : S)) '' (e '' mobiusCore) = C :=
  Iff.rfl

/-- Every one-sided curve is non-contractible. -/
theorem IsOneSidedCurve.isNonContractibleCurve {S : Type*} [TopologicalSpace S] {C : Set S}
    (hC : IsOneSidedCurve S C) : IsNonContractibleCurve S C :=
  hC.1

/-- Every one-sided curve is a simple closed curve. -/
theorem IsOneSidedCurve.isSimpleClosedCurve {S : Type*} [TopologicalSpace S] {C : Set S}
    (hC : IsOneSidedCurve S C) : TopologicalSpace.IsSimpleClosedCurve C :=
  hC.1.1

/-- One-sided curves are preserved under homeomorphisms. -/
theorem IsOneSidedCurve.image {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (φ : S ≃ₜ S') {C : Set S} (hC : IsOneSidedCurve S C) :
    IsOneSidedCurve S' (φ '' C) := by
  rcases hC with ⟨hnc, U, e, hU, hcore⟩
  refine ⟨hnc.image φ, φ '' U, e.trans (φ.image U), ?_, ?_⟩
  · rw [mem_nhdsSet_iff_exists] at hU ⊢
    rcases hU with ⟨V, hVopen, hCV, hVU⟩
    exact ⟨φ '' V, φ.isOpenMap V hVopen, Set.image_mono hCV, Set.image_mono hVU⟩
  · ext y
    simp only [Set.mem_image, Homeomorph.trans_apply]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨(e m : S), hcore ▸ ⟨e m, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hcore] at hx
      rcases hx with ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨(φ.image U) (e m), ⟨m, hm, rfl⟩, rfl⟩

/-! ### Paintings in surfaces -/

/-- A painting $\Gamma = (U, N)$ in a topological space $S$: a finite node set $N \subseteq U$
such that $U \setminus N$ has finitely many path components (cells), each having closed-disk
closure whose intersection with $N$ lies in its boundary. -/
structure Painting (S : Type*) [TopologicalSpace S] where
  /-- The underlying subset $U \subseteq S$ of the painting. -/
  U : Set S
  /-- The finite set of nodes $N \subseteq U$. -/
  N : Set S
  /-- Nodes lie inside $U$. -/
  nodes_subset : N ⊆ U
  /-- The set of nodes is finite. -/
  nodes_finite : N.Finite
  /-- The set of path components (cells) of $U \setminus N$ is finite. -/
  cells_finite : ((fun x ↦ pathComponentIn (U \ N) x) '' (U \ N)).Finite
  /-- The closure of every cell is a closed disk in $S$. -/
  cell_closure_isClosedDisk :
    ∀ c ∈ (fun x ↦ pathComponentIn (U \ N) x) '' (U \ N), IsClosedDiskIn S (closure c)
  /-- The nodes on the closure of every cell lie on its frontier. -/
  cell_nodes_subset_frontier :
    ∀ c ∈ (fun x ↦ pathComponentIn (U \ N) x) '' (U \ N), closure c ∩ N ⊆ frontier (closure c)

namespace Painting

variable {S : Type*} [TopologicalSpace S]

/-- The set of cells of a painting, i.e., the path components of `U \ N`. -/
@[expose] def cells (Γ : Painting S) : Set (Set S) :=
  (fun x ↦ pathComponentIn (Γ.U \ Γ.N) x) '' (Γ.U \ Γ.N)

/-- Unfolding lemma for `Painting.cells`. -/
theorem cells_def (Γ : Painting S) :
    Γ.cells = (fun x ↦ pathComponentIn (Γ.U \ Γ.N) x) '' (Γ.U \ Γ.N) :=
  rfl

/-- Membership characterization for `Painting.cells`. -/
theorem mem_cells_iff {Γ : Painting S} {c : Set S} :
    c ∈ Γ.cells ↔ ∃ x ∈ Γ.U \ Γ.N, pathComponentIn (Γ.U \ Γ.N) x = c :=
  Iff.rfl

/-- Every cell is contained in `U \ N`. -/
theorem subset_diff_of_mem_cells {Γ : Painting S} {c : Set S} (hc : c ∈ Γ.cells) :
    c ⊆ Γ.U \ Γ.N := by
  rcases hc with ⟨x, _, rfl⟩
  exact pathComponentIn_subset

/-- Every cell is nonempty. -/
theorem nonempty_of_mem_cells {Γ : Painting S} {c : Set S} (hc : c ∈ Γ.cells) :
    c.Nonempty := by
  rcases hc with ⟨x, hx, rfl⟩
  exact ⟨x, mem_pathComponentIn_self hx⟩

/-- Distinct cells of a painting are disjoint. -/
theorem disjoint_cells {Γ : Painting S} {c₁ c₂ : Set S}
    (h₁ : c₁ ∈ Γ.cells) (h₂ : c₂ ∈ Γ.cells) (hne : c₁ ≠ c₂) :
    Disjoint c₁ c₂ := by
  rcases h₁ with ⟨x₁, _, rfl⟩
  rcases h₂ with ⟨x₂, _, rfl⟩
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  apply hne
  exact (pathComponentIn_congr hy₁).symm.trans (pathComponentIn_congr hy₂)

/-- The boundary nodes $N_\Gamma(c) = \overline{c} \cap N$ of a cell `c`. -/
@[expose] def cellNodes (Γ : Painting S) (c : Set S) : Set S :=
  closure c ∩ Γ.N

/-- Membership characterization for `Painting.cellNodes`. -/
@[simp] theorem mem_cellNodes_iff {Γ : Painting S} {c : Set S} {x : S} :
    x ∈ Γ.cellNodes c ↔ x ∈ closure c ∧ x ∈ Γ.N :=
  Iff.rfl

/-- The set of boundary nodes of any cell is finite. -/
theorem cellNodes_finite (Γ : Painting S) (c : Set S) : (Γ.cellNodes c).Finite :=
  Γ.nodes_finite.subset Set.inter_subset_right

/-- A cell `c` of `Γ` is a vortex if it has at least $4$ boundary nodes. -/
@[expose] def IsVortex (Γ : Painting S) (c : Set S) : Prop :=
  c ∈ Γ.cells ∧ 4 ≤ (Γ.cellNodes c).ncard

/-- Equivalence characterization for `Painting.IsVortex`. -/
theorem isVortex_iff {Γ : Painting S} {c : Set S} :
    Γ.IsVortex c ↔ c ∈ Γ.cells ∧ 4 ≤ (Γ.cellNodes c).ncard :=
  Iff.rfl

/-- The set of vortex cells of a painting. -/
@[expose] def vortices (Γ : Painting S) : Set (Set S) :=
  {c : Set S | Γ.IsVortex c}

/-- Membership characterization for `Painting.vortices`. -/
theorem mem_vortices_iff {Γ : Painting S} {c : Set S} :
    c ∈ Γ.vortices ↔ Γ.IsVortex c :=
  Iff.rfl

/-- The set of vortices of a painting is finite. -/
theorem vortices_finite (Γ : Painting S) : Γ.vortices.Finite :=
  Γ.cells_finite.subset fun _ hc ↦ hc.1

/-- The breadth of a painting is its number of vortex cells. -/
@[expose] noncomputable def breadth (Γ : Painting S) : ℕ :=
  Γ.vortices.ncard

/-- Unfolding lemma for `Painting.breadth`. -/
theorem breadth_def (Γ : Painting S) : Γ.breadth = Γ.vortices.ncard :=
  rfl

/-- A painting is vortex-free if it has no vortex cells. -/
@[expose] def IsVortexFree (Γ : Painting S) : Prop :=
  Γ.vortices = ∅

/-- Equivalence characterization for `Painting.IsVortexFree`. -/
@[simp] theorem isVortexFree_iff {Γ : Painting S} :
    Γ.IsVortexFree ↔ Γ.vortices = ∅ :=
  Iff.rfl

/-- A painting is vortex-free if and only if its breadth is zero. -/
theorem isVortexFree_iff_breadth_eq_zero (Γ : Painting S) :
    Γ.IsVortexFree ↔ Γ.breadth = 0 := by
  rw [isVortexFree_iff, breadth_def, Set.ncard_eq_zero Γ.vortices_finite]

/-- A painting is vortex-free if and only if no cell is a vortex. -/
theorem isVortexFree_iff_forall (Γ : Painting S) :
    Γ.IsVortexFree ↔ ∀ c ∈ Γ.cells, ¬ Γ.IsVortex c := by
  rw [isVortexFree_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h c _ ↦ h c, fun h c hc ↦ h c hc.1 hc⟩

end Painting

/-! ### Empty and single-disk paintings -/

/-- The empty painting in any topological space. -/
@[expose] def emptyPainting (S : Type*) [TopologicalSpace S] : Painting S where
  U := ∅
  N := ∅
  nodes_subset := Set.Subset.rfl
  nodes_finite := Set.finite_empty
  cells_finite := by simp
  cell_closure_isClosedDisk := by simp
  cell_nodes_subset_frontier := by simp

/-- The empty painting has no cells. -/
@[simp] theorem emptyPainting_cells (S : Type*) [TopologicalSpace S] :
    (emptyPainting S).cells = ∅ := by
  simp [emptyPainting, Painting.cells]

/-- The empty painting is vortex-free. -/
theorem emptyPainting_isVortexFree (S : Type*) [TopologicalSpace S] :
    (emptyPainting S).IsVortexFree := by
  rw [Painting.isVortexFree_iff_forall]
  simp

private theorem zero_mem_unitClosedDisk_diff
    {N : Set (EuclideanSpace ℝ (Fin 2))} (hN : N ⊆ unitCircleBoundary) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitClosedDisk \ N := by
  refine ⟨by rw [mem_unitClosedDisk_iff, norm_zero]; norm_num, fun h0 ↦ ?_⟩
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_unitCircleBoundary_iff.mp (hN h0)
  rw [norm_zero] at hnorm
  norm_num at hnorm

private theorem pathComponentIn_unitClosedDisk_diff
    {N : Set (EuclideanSpace ℝ (Fin 2))} (hN : N ⊆ unitCircleBoundary)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitClosedDisk \ N) :
    pathComponentIn (unitClosedDisk \ N) x = unitClosedDisk \ N := by
  have hjoin0 : ∀ y ∈ unitClosedDisk \ N, JoinedIn (unitClosedDisk \ N) y 0 := by
    intro y hy
    refine ⟨{
      toFun := fun t ↦ (1 - (t : ℝ)) • y
      continuous_toFun :=
        (continuous_const.sub continuous_subtype_val).smul continuous_const
      source' := by simp
      target' := by simp }, fun t ↦ ?_⟩
    rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
    · have ht0' : (t : ℝ) = 0 := ht0.symm
      change (1 - (t : ℝ)) • y ∈ unitClosedDisk \ N
      rw [ht0', sub_zero, one_smul]
      exact hy
    · have hy_le : ‖y‖ ≤ 1 := mem_unitClosedDisk_iff.mp hy.1
      have hnorm_lt : ‖(1 - (t : ℝ)) • y‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
        nlinarith [t.2.2, norm_nonneg y]
      refine ⟨mem_unitClosedDisk_iff.mpr hnorm_lt.le, fun hmem ↦ ?_⟩
      have hnorm_eq : ‖(1 - (t : ℝ)) • y‖ = 1 := mem_unitCircleBoundary_iff.mp (hN hmem)
      linarith
  ext y
  refine ⟨fun hy ↦ pathComponentIn_subset hy, fun hy ↦ ?_⟩
  exact (hjoin0 x hx).trans (hjoin0 y hy).symm

private theorem closure_unitClosedDisk_diff
    {N : Set (EuclideanSpace ℝ (Fin 2))} (hN : N ⊆ unitCircleBoundary) :
    closure (unitClosedDisk \ N) = unitClosedDisk := by
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ unitClosedDisk \ N := by
    intro x hx
    refine ⟨Metric.ball_subset_closedBall hx, fun hmem ↦ ?_⟩
    have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have heq : ‖x‖ = 1 := mem_unitCircleBoundary_iff.mp (hN hmem)
    linarith
  apply Set.Subset.antisymm
  · exact isClosed_unitClosedDisk.closure_subset_iff.mpr Set.sdiff_subset
  · calc
      unitClosedDisk = closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        simpa [unitClosedDisk] using (closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).symm
      _ ⊆ closure (unitClosedDisk \ N) := closure_mono hball

/-- The single-disk painting in $\mathbb{R}^2$ with underlying set `unitClosedDisk` and any finite
node set `N ⊆ unitCircleBoundary`. -/
@[expose] noncomputable def singleDiskPainting (N : Set (EuclideanSpace ℝ (Fin 2)))
    (hN_sub : N ⊆ unitCircleBoundary) (hN_fin : N.Finite) :
    Painting (EuclideanSpace ℝ (Fin 2)) where
  U := unitClosedDisk
  N := N
  nodes_subset := hN_sub.trans unitCircleBoundary_subset_unitClosedDisk
  nodes_finite := hN_fin
  cells_finite := by
    have hsub :
        (fun x ↦ pathComponentIn (unitClosedDisk \ N) x) '' (unitClosedDisk \ N) ⊆
          ({unitClosedDisk \ N} : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
      rintro _ ⟨x, hx, rfl⟩
      exact Set.mem_singleton_iff.mpr (pathComponentIn_unitClosedDisk_diff hN_sub hx)
    exact (Set.finite_singleton (unitClosedDisk \ N)).subset hsub
  cell_closure_isClosedDisk := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [pathComponentIn_unitClosedDisk_diff hN_sub hx, closure_unitClosedDisk_diff hN_sub]
    exact isClosedDiskIn_unitClosedDisk
  cell_nodes_subset_frontier := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [pathComponentIn_unitClosedDisk_diff hN_sub hx, closure_unitClosedDisk_diff hN_sub,
      frontier_unitClosedDisk]
    exact Set.inter_subset_right.trans hN_sub

/-- The underlying set of `singleDiskPainting` is `unitClosedDisk`. -/
@[simp] theorem singleDiskPainting_U (N : Set (EuclideanSpace ℝ (Fin 2)))
    (hN_sub : N ⊆ unitCircleBoundary) (hN_fin : N.Finite) :
    (singleDiskPainting N hN_sub hN_fin).U = unitClosedDisk :=
  rfl

/-- The node set of `singleDiskPainting` is `N`. -/
@[simp] theorem singleDiskPainting_N (N : Set (EuclideanSpace ℝ (Fin 2)))
    (hN_sub : N ⊆ unitCircleBoundary) (hN_fin : N.Finite) :
    (singleDiskPainting N hN_sub hN_fin).N = N :=
  rfl

/-- The unique cell of `singleDiskPainting` is `unitClosedDisk \ N`. -/
theorem singleDiskPainting_cells (N : Set (EuclideanSpace ℝ (Fin 2)))
    (hN_sub : N ⊆ unitCircleBoundary) (hN_fin : N.Finite) :
    (singleDiskPainting N hN_sub hN_fin).cells = {unitClosedDisk \ N} := by
  have hzero := zero_mem_unitClosedDisk_diff hN_sub
  ext c
  rw [Painting.mem_cells_iff, singleDiskPainting_U, singleDiskPainting_N, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact pathComponentIn_unitClosedDisk_diff hN_sub hx
  · rintro rfl
    exact ⟨0, hzero, pathComponentIn_unitClosedDisk_diff hN_sub hzero⟩

/-- The boundary nodes of the unique cell of `singleDiskPainting` are `N`. -/
theorem singleDiskPainting_cellNodes (N : Set (EuclideanSpace ℝ (Fin 2)))
    (hN_sub : N ⊆ unitCircleBoundary) (hN_fin : N.Finite) :
    (singleDiskPainting N hN_sub hN_fin).cellNodes (unitClosedDisk \ N) = N := by
  rw [Painting.cellNodes, singleDiskPainting_N, closure_unitClosedDisk_diff hN_sub]
  exact Set.inter_eq_right.mpr (hN_sub.trans unitCircleBoundary_subset_unitClosedDisk)

/-- `singleDiskPainting N` is vortex-free whenever `N.ncard ≤ 3`. -/
theorem singleDiskPainting_isVortexFree_of_ncard_le_three
    (N : Set (EuclideanSpace ℝ (Fin 2))) (hN_sub : N ⊆ unitCircleBoundary) (hN_fin : N.Finite)
    (hcard : N.ncard ≤ 3) :
    (singleDiskPainting N hN_sub hN_fin).IsVortexFree := by
  rw [Painting.isVortexFree_iff_forall]
  intro c hc hv
  rw [singleDiskPainting_cells] at hc
  rcases Set.mem_singleton_iff.mp hc with rfl
  have h4 := hv.2
  rw [singleDiskPainting_cellNodes] at h4
  omega

/-- `singleDiskPainting N` has breadth $1$ whenever `4 ≤ N.ncard`. -/
theorem singleDiskPainting_breadth_eq_one_of_four_le_ncard
    (N : Set (EuclideanSpace ℝ (Fin 2))) (hN_sub : N ⊆ unitCircleBoundary) (hN_fin : N.Finite)
    (hcard : 4 ≤ N.ncard) :
    (singleDiskPainting N hN_sub hN_fin).breadth = 1 := by
  have hv :
      (singleDiskPainting N hN_sub hN_fin).vortices =
        ({unitClosedDisk \ N} : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
    ext c
    simp only [Painting.mem_vortices_iff, Painting.isVortex_iff, singleDiskPainting_cells,
      Set.mem_singleton_iff]
    constructor
    · exact fun h ↦ h.1
    · rintro rfl
      refine ⟨rfl, ?_⟩
      rw [singleDiskPainting_cellNodes]
      exact hcard
  rw [Painting.breadth_def, hv, Set.ncard_singleton]

end SimpleGraph.Surface

namespace SimpleGraph

/-! ### $\Sigma$-renditions of graphs -/

/-- A $\Sigma$-rendition $\rho = (\Gamma, \sigma, \pi)$ of a simple graph $G$ in a topological
space $S$, satisfying axioms (R1)–(R4). -/
structure SigmaRendition {V : Type*} (G : SimpleGraph V) (S : Type*) [TopologicalSpace S] where
  /-- The underlying painting $\Gamma$ in $S$. -/
  painting : Surface.Painting S
  /-- The subgraph $\sigma(c) \subseteq G$ assigned to each cell $c$. -/
  cellGraph : Set S → G.Subgraph
  /-- The injective map $\pi \colon N(\Gamma) \to V(G)$ sending nodes to vertices. -/
  nodeMap : painting.N → V
  /-- `nodeMap` is injective. -/
  nodeMap_injective : Function.Injective nodeMap
  /-- (R1) $G$ is the union of $\sigma(c)$ over all cells $c \in C(\Gamma)$. -/
  cover : ⨆ c ∈ painting.cells, cellGraph c = ⊤
  /-- (R2) Distinct cells have edge-disjoint subgraphs. -/
  edge_disjoint :
    ∀ ⦃c₁ c₂ : Set S⦄, c₁ ∈ painting.cells → c₂ ∈ painting.cells → c₁ ≠ c₂ →
      ∀ u v : V, ¬ ((cellGraph c₁).Adj u v ∧ (cellGraph c₂).Adj u v)
  /-- (R3) Boundary nodes of each cell map into the vertex set of its subgraph. -/
  nodes_subset_verts :
    ∀ ⦃c : Set S⦄, c ∈ painting.cells →
      nodeMap '' {x : painting.N | x.1 ∈ painting.cellNodes c} ⊆ (cellGraph c).verts
  /-- (R4) Vertices shared by distinct cells lie in the boundary-node image of each cell. -/
  inter_verts_subset :
    ∀ ⦃c₁ c₂ : Set S⦄, c₁ ∈ painting.cells → c₂ ∈ painting.cells → c₁ ≠ c₂ →
      (cellGraph c₁).verts ∩ (cellGraph c₂).verts ⊆
        nodeMap '' {x : painting.N | x.1 ∈ painting.cellNodes c₁}

namespace SigmaRendition

variable {V : Type*} {G : SimpleGraph V} {S : Type*} [TopologicalSpace S]

/-- The cells of a $\Sigma$-rendition. -/
@[expose] def cells (ρ : G.SigmaRendition S) : Set (Set S) :=
  ρ.painting.cells

/-- Unfolding lemma for `SigmaRendition.cells`. -/
@[simp] theorem cells_def (ρ : G.SigmaRendition S) : ρ.cells = ρ.painting.cells :=
  rfl

/-- The vortex cells of a $\Sigma$-rendition. -/
@[expose] def vortices (ρ : G.SigmaRendition S) : Set (Set S) :=
  ρ.painting.vortices

/-- Unfolding lemma for `SigmaRendition.vortices`. -/
@[simp] theorem vortices_def (ρ : G.SigmaRendition S) : ρ.vortices = ρ.painting.vortices :=
  rfl

/-- The breadth of a $\Sigma$-rendition, i.e., its number of vortex cells. -/
@[expose] noncomputable def breadth (ρ : G.SigmaRendition S) : ℕ :=
  ρ.painting.breadth

/-- Unfolding lemma for `SigmaRendition.breadth`. -/
@[simp] theorem breadth_def (ρ : G.SigmaRendition S) : ρ.breadth = ρ.painting.breadth :=
  rfl

/-- A $\Sigma$-rendition is vortex-free if its underlying painting is vortex-free. -/
@[expose] def IsVortexFree (ρ : G.SigmaRendition S) : Prop :=
  ρ.painting.IsVortexFree

/-- Equivalence characterization for `SigmaRendition.IsVortexFree`. -/
theorem isVortexFree_iff {ρ : G.SigmaRendition S} :
    ρ.IsVortexFree ↔ ρ.painting.IsVortexFree :=
  Iff.rfl

/-- A $\Sigma$-rendition is vortex-free if and only if its breadth is zero. -/
theorem isVortexFree_iff_breadth_eq_zero (ρ : G.SigmaRendition S) :
    ρ.IsVortexFree ↔ ρ.breadth = 0 :=
  ρ.painting.isVortexFree_iff_breadth_eq_zero

/-- The set of vertices of $G$ that correspond to painting nodes. -/
@[expose] def nodeVerts (ρ : G.SigmaRendition S) : Set V :=
  Set.range ρ.nodeMap

/-- Membership characterization for `SigmaRendition.nodeVerts`. -/
@[simp] theorem mem_nodeVerts_iff {ρ : G.SigmaRendition S} {v : V} :
    v ∈ ρ.nodeVerts ↔ ∃ x : ρ.painting.N, ρ.nodeMap x = v :=
  Iff.rfl

/-- The set of vertices of $G$ corresponding to boundary nodes of a cell `c`. -/
@[expose] def cellNodeVerts (ρ : G.SigmaRendition S) (c : Set S) : Set V :=
  ρ.nodeMap '' {x : ρ.painting.N | x.1 ∈ ρ.painting.cellNodes c}

/-- Membership characterization for `SigmaRendition.cellNodeVerts`. -/
theorem mem_cellNodeVerts_iff {ρ : G.SigmaRendition S} {c : Set S} {v : V} :
    v ∈ ρ.cellNodeVerts c ↔ ∃ x : ρ.painting.N, x.1 ∈ ρ.painting.cellNodes c ∧ ρ.nodeMap x = v :=
  Iff.rfl

/-- Every boundary-node vertex of a cell lies in `nodeVerts`. -/
theorem cellNodeVerts_subset_nodeVerts (ρ : G.SigmaRendition S) (c : Set S) :
    ρ.cellNodeVerts c ⊆ ρ.nodeVerts := by
  rintro v ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

/-- The interior vertices of a cell `c`, i.e., vertices in `(cellGraph c).verts` that are not
boundary-node vertices of `c`. -/
@[expose] def cellInteriorVerts (ρ : G.SigmaRendition S) (c : Set S) : Set V :=
  (ρ.cellGraph c).verts \ ρ.cellNodeVerts c

/-- Membership characterization for `SigmaRendition.cellInteriorVerts`. -/
@[simp] theorem mem_cellInteriorVerts_iff {ρ : G.SigmaRendition S} {c : Set S} {v : V} :
    v ∈ ρ.cellInteriorVerts c ↔ v ∈ (ρ.cellGraph c).verts ∧ v ∉ ρ.cellNodeVerts c :=
  Iff.rfl

/-- Every vertex of $G$ lies in the subgraph of some cell (from R1). -/
theorem exists_cell_mem_verts (ρ : G.SigmaRendition S) (v : V) :
    ∃ c ∈ ρ.cells, v ∈ (ρ.cellGraph c).verts := by
  have hv : v ∈ (⨆ c ∈ ρ.painting.cells, ρ.cellGraph c).verts := by
    rw [ρ.cover]
    trivial
  simpa [Subgraph.verts_iSup] using hv

/-- Every edge of $G$ belongs to a unique cell subgraph (from R1 and R2). -/
theorem existsUnique_cell_adj (ρ : G.SigmaRendition S) {u v : V} (h : G.Adj u v) :
    ∃! c : Set S, c ∈ ρ.cells ∧ (ρ.cellGraph c).Adj u v := by
  have hadj : (⨆ c ∈ ρ.painting.cells, ρ.cellGraph c).Adj u v := by
    rw [ρ.cover]
    exact h
  have hex : ∃ c ∈ ρ.cells, (ρ.cellGraph c).Adj u v := by
    simpa [Subgraph.iSup_adj] using hadj
  rcases hex with ⟨c, hc, hcu⟩
  refine ⟨c, ⟨hc, hcu⟩, fun c' ⟨hc', hc'u⟩ ↦ ?_⟩
  by_contra hne
  exact ρ.edge_disjoint hc' hc hne u v ⟨hc'u, hcu⟩

/-- The graph $G - [\sigma(c)]$ obtained by deleting all interior vertices and all edges of the
cell `c`, leaving its boundary vertices intact. -/
@[expose] def deleteVortexInterior (ρ : G.SigmaRendition S) (c : Set S) : G.Subgraph where
  verts := (ρ.cellInteriorVerts c)ᶜ
  Adj u v :=
    G.Adj u v ∧ u ∉ ρ.cellInteriorVerts c ∧ v ∉ ρ.cellInteriorVerts c ∧ ¬ (ρ.cellGraph c).Adj u v
  adj_sub h := h.1
  edge_vert h := h.2.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, fun h' ↦ h.2.2.2 h'.symm⟩⟩

/-- Vertex set of `deleteVortexInterior`. -/
@[simp] theorem deleteVortexInterior_verts (ρ : G.SigmaRendition S) (c : Set S) :
    (ρ.deleteVortexInterior c).verts = (ρ.cellInteriorVerts c)ᶜ :=
  rfl

/-- Adjacency characterization for `deleteVortexInterior`. -/
theorem deleteVortexInterior_adj (ρ : G.SigmaRendition S) (c : Set S) {u v : V} :
    (ρ.deleteVortexInterior c).Adj u v ↔
      G.Adj u v ∧ u ∉ ρ.cellInteriorVerts c ∧ v ∉ ρ.cellInteriorVerts c ∧
        ¬ (ρ.cellGraph c).Adj u v :=
  Iff.rfl

/-- Boundary-node vertices of `c` remain in `deleteVortexInterior c`. -/
theorem cellNodeVerts_subset_deleteVortexInterior_verts (ρ : G.SigmaRendition S) (c : Set S) :
    ρ.cellNodeVerts c ⊆ (ρ.deleteVortexInterior c).verts := by
  intro v hv
  simp [hv]

/-- Every cell `c` induces an $X$-$Y$-separation separating its interior from the vertices outside
`cellGraph c`, with separator contained in `cellNodeVerts c`. -/
theorem isXYSeparation_cell (ρ : G.SigmaRendition S) {c : Set S} (hc : c ∈ ρ.cells) :
    G.IsXYSeparation (ρ.cellInteriorVerts c) (ρ.cellGraph c).vertsᶜ
      (ρ.cellGraph c).verts (⋃ c' ∈ ρ.cells \ {c}, (ρ.cellGraph c').verts) := by
  rw [isXYSeparation_iff]
  refine ⟨?_, Set.sdiff_subset, ?_⟩
  · rw [isSeparation_iff]
    refine ⟨?_, ?_⟩
    · ext v
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_univ, iff_true]
      rcases ρ.exists_cell_mem_verts v with ⟨c', hc', hv⟩
      by_cases hcc' : c' = c
      · exact Or.inl (hcc' ▸ hv)
      · exact Or.inr ⟨c', ⟨hc', hcc'⟩, hv⟩
    · intro u hu v hv hadj
      rcases (ρ.existsUnique_cell_adj hadj).exists with ⟨c', hc', hc'adj⟩
      by_cases hcc' : c' = c
      · subst hcc'
        exact hv.2 hc'adj.snd_mem
      · exact hu.2 (Set.mem_biUnion ⟨hc', hcc'⟩ hc'adj.fst_mem)
  · intro v hv
    rcases ρ.exists_cell_mem_verts v with ⟨c', hc', hvc'⟩
    have hne : c' ≠ c := fun h ↦ hv (h ▸ hvc')
    exact Set.mem_biUnion ⟨hc', hne⟩ hvc'

/-- Every walk from the interior of a cell `c` to a vertex outside `cellGraph c` visits a boundary
node vertex of `c`. -/
theorem exists_mem_cellNodeVerts_of_walk (ρ : G.SigmaRendition S) {c : Set S} (hc : c ∈ ρ.cells)
    {u v : V} (hu : u ∈ ρ.cellInteriorVerts c) (hv : v ∉ (ρ.cellGraph c).verts)
    (p : G.Walk u v) :
    ∃ z ∈ p.support, z ∈ ρ.cellNodeVerts c := by
  have hsep := ρ.isXYSeparation_cell hc
  rcases hsep.exists_mem_inter_of_walk hu hv p with ⟨z, hz_sup, hzA, hzB⟩
  rw [Set.mem_iUnion₂] at hzB
  rcases hzB with ⟨c', ⟨hc', hne⟩, hzc'⟩
  exact ⟨z, hz_sup, ρ.inter_verts_subset hc hc' (Ne.symm hne) ⟨hzA, hzc'⟩⟩

/-! ### Grounded walks, parity preservation, 2-connected cells, and traces -/

/-- A walk `p` in $G$ is grounded in $\rho$ if it uses no edge of any vortex cell, and either uses
edges from two distinct cells or is a path with both endpoints in `nodeVerts`. -/
@[expose] def IsGroundedWalk (ρ : G.SigmaRendition S) {u v : V} (p : G.Walk u v) : Prop :=
  (∀ c ∈ ρ.vortices, ∀ e ∈ p.edges, e ∉ (ρ.cellGraph c).edgeSet) ∧
  ((∃ c₁ ∈ ρ.cells, ∃ c₂ ∈ ρ.cells, c₁ ≠ c₂ ∧
      (∃ e₁ ∈ p.edges, e₁ ∈ (ρ.cellGraph c₁).edgeSet) ∧
      (∃ e₂ ∈ p.edges, e₂ ∈ (ρ.cellGraph c₂).edgeSet)) ∨
    (p.IsPath ∧ u ∈ ρ.nodeVerts ∧ v ∈ ρ.nodeVerts))

/-- Equivalence characterization for `IsGroundedWalk`. -/
theorem isGroundedWalk_iff {ρ : G.SigmaRendition S} {u v : V} {p : G.Walk u v} :
    ρ.IsGroundedWalk p ↔
      (∀ c ∈ ρ.vortices, ∀ e ∈ p.edges, e ∉ (ρ.cellGraph c).edgeSet) ∧
        ((∃ c₁ ∈ ρ.cells, ∃ c₂ ∈ ρ.cells, c₁ ≠ c₂ ∧
            (∃ e₁ ∈ p.edges, e₁ ∈ (ρ.cellGraph c₁).edgeSet) ∧
            (∃ e₂ ∈ p.edges, e₂ ∈ (ρ.cellGraph c₂).edgeSet)) ∨
          (p.IsPath ∧ u ∈ ρ.nodeVerts ∧ v ∈ ρ.nodeVerts)) :=
  Iff.rfl

/-- A cell `c` is parity-preserving between distinct boundary-node vertices `u, v ∈ cellNodeVerts c`
if all $u$-$v$-paths inside `cellGraph c` have the same length parity. -/
@[expose] def IsCellParityPreserving (ρ : G.SigmaRendition S)
    (c : Set S) (u v : V) : Prop :=
  c ∈ ρ.cells ∧ u ∈ ρ.cellNodeVerts c ∧ v ∈ ρ.cellNodeVerts c ∧ u ≠ v ∧
    ∀ (p q : G.Walk u v),
      p.IsPath → (∀ e ∈ p.edges, e ∈ (ρ.cellGraph c).edgeSet) →
      q.IsPath → (∀ e ∈ q.edges, e ∈ (ρ.cellGraph c).edgeSet) →
      p.length % 2 = q.length % 2

/-- Equivalence characterization for `IsCellParityPreserving`. -/
theorem isCellParityPreserving_iff {ρ : G.SigmaRendition S} {c : Set S} {u v : V} :
    ρ.IsCellParityPreserving c u v ↔
      c ∈ ρ.cells ∧ u ∈ ρ.cellNodeVerts c ∧ v ∈ ρ.cellNodeVerts c ∧ u ≠ v ∧
        ∀ (p q : G.Walk u v),
          p.IsPath → (∀ e ∈ p.edges, e ∈ (ρ.cellGraph c).edgeSet) →
          q.IsPath → (∀ e ∈ q.edges, e ∈ (ρ.cellGraph c).edgeSet) →
          p.length % 2 = q.length % 2 :=
  Iff.rfl

/-- `IsCellParityPreserving` is symmetric in `u` and `v`. -/
theorem IsCellParityPreserving.symm {ρ : G.SigmaRendition S} {c : Set S} {u v : V}
    (h : ρ.IsCellParityPreserving c u v) : ρ.IsCellParityPreserving c v u := by
  rcases h with ⟨hc, hu, hv, hne, hpar⟩
  refine ⟨hc, hv, hu, hne.symm, fun p q hp hpe hq hqe ↦ ?_⟩
  have h1 := hpar p.reverse q.reverse hp.reverse
    (fun e he ↦ hpe e (by simpa [Walk.edges_reverse] using he))
    hq.reverse
    (fun e he ↦ hqe e (by simpa [Walk.edges_reverse] using he))
  simpa [Walk.length_reverse] using h1

/-- A cell `c` is $2$-connected to a subgraph `H` via distinct boundary-node vertices `u, v` if
there exists a path in $G$ with endpoints in `H.verts` containing a $u$-$v$-path in `cellGraph c`
as a subpath. -/
@[expose] def IsCellTwoConnectedTo (ρ : G.SigmaRendition S)
    (H : G.Subgraph) (c : Set S) (u v : V) : Prop :=
  c ∈ ρ.cells ∧ u ∈ ρ.cellNodeVerts c ∧ v ∈ ρ.cellNodeVerts c ∧ u ≠ v ∧
    ∃ (a b : V) (P₁ : G.Walk a u) (Q : G.Walk u v) (P₂ : G.Walk v b),
      a ∈ H.verts ∧ b ∈ H.verts ∧ ((P₁.append Q).append P₂).IsPath ∧
      ∀ e ∈ Q.edges, e ∈ (ρ.cellGraph c).edgeSet

/-- Equivalence characterization for `IsCellTwoConnectedTo`. -/
theorem isCellTwoConnectedTo_iff {ρ : G.SigmaRendition S}
    {H : G.Subgraph} {c : Set S} {u v : V} :
    ρ.IsCellTwoConnectedTo H c u v ↔
      c ∈ ρ.cells ∧ u ∈ ρ.cellNodeVerts c ∧ v ∈ ρ.cellNodeVerts c ∧ u ≠ v ∧
        ∃ (a b : V) (P₁ : G.Walk a u) (Q : G.Walk u v) (P₂ : G.Walk v b),
          a ∈ H.verts ∧ b ∈ H.verts ∧ ((P₁.append Q).append P₂).IsPath ∧
          ∀ e ∈ Q.edges, e ∈ (ρ.cellGraph c).edgeSet :=
  Iff.rfl

/-- `IsCellTwoConnectedTo` is symmetric in `u` and `v`. -/
theorem IsCellTwoConnectedTo.symm {ρ : G.SigmaRendition S}
    {H : G.Subgraph} {c : Set S} {u v : V}
    (h : ρ.IsCellTwoConnectedTo H c u v) : ρ.IsCellTwoConnectedTo H c v u := by
  rcases h with ⟨hc, hu, hv, hne, a, b, P₁, Q, P₂, ha, hb, hpath, hQ⟩
  refine ⟨hc, hv, hu, hne.symm, b, a, P₂.reverse, Q.reverse, P₁.reverse, hb, ha, ?_, ?_⟩
  · have hrev : (((P₁.append Q).append P₂).reverse).IsPath := hpath.reverse
    simpa [Walk.reverse_append, Walk.append_assoc] using hrev
  · intro e he
    exact hQ e (by simpa [Walk.edges_reverse] using he)

/-- A cell `c` is $2$-connected to `H` if it is $2$-connected to `H` via some pair of boundary
nodes. -/
@[expose] def IsCellTwoConnectedToAny (ρ : G.SigmaRendition S)
    (H : G.Subgraph) (c : Set S) : Prop :=
  ∃ u v : V, ρ.IsCellTwoConnectedTo H c u v

/-- Equivalence characterization for `IsCellTwoConnectedToAny`. -/
theorem isCellTwoConnectedToAny_iff {ρ : G.SigmaRendition S}
    {H : G.Subgraph} {c : Set S} :
    ρ.IsCellTwoConnectedToAny H c ↔ ∃ u v : V, ρ.IsCellTwoConnectedTo H c u v :=
  Iff.rfl

/-- A closed disk `D` in `S` is $\rho$-aligned if its frontier meets the painting only at nodes. -/
@[expose] def IsAlignedDisk (ρ : G.SigmaRendition S) (D : Set S) : Prop :=
  Surface.IsClosedDiskIn S D ∧ frontier D ∩ ρ.painting.U ⊆ ρ.painting.N

/-- Equivalence characterization for `IsAlignedDisk`. -/
theorem isAlignedDisk_iff {ρ : G.SigmaRendition S} {D : Set S} :
    ρ.IsAlignedDisk D ↔ Surface.IsClosedDiskIn S D ∧ frontier D ∩ ρ.painting.U ⊆ ρ.painting.N :=
  Iff.rfl

/-- A $2$-connected subgraph `H` of $G$ is grounded in $\rho$ if every cycle in `H` is grounded
in $\rho$ and no vertex of `H` lies in the interior of a vortex cell. -/
@[expose] def IsGroundedSubgraph (ρ : G.SigmaRendition S) (H : G.Subgraph) : Prop :=
  H.coe.IsVertexConnected 2 ∧
    (∀ ⦃u : V⦄ (Q : G.Walk u u), Q.IsCycle → (∀ e ∈ Q.edges, e ∈ H.edgeSet) →
      ρ.IsGroundedWalk Q) ∧
    (∀ c ∈ ρ.vortices, Disjoint H.verts (ρ.cellInteriorVerts c))

/-- Equivalence characterization for `IsGroundedSubgraph`. -/
theorem isGroundedSubgraph_iff {ρ : G.SigmaRendition S} {H : G.Subgraph} :
    ρ.IsGroundedSubgraph H ↔
      H.coe.IsVertexConnected 2 ∧
        (∀ ⦃u : V⦄ (Q : G.Walk u u), Q.IsCycle → (∀ e ∈ Q.edges, e ∈ H.edgeSet) →
          ρ.IsGroundedWalk Q) ∧
        (∀ c ∈ ρ.vortices, Disjoint H.verts (ρ.cellInteriorVerts c)) :=
  Iff.rfl

/-- A planar grounded subgraph `H` of $G$ is flat in $\rho$ if there exists a $\rho$-aligned disk
containing every cell that shares an edge with `H` and disjoint from every vortex cell. -/
@[expose] def IsFlatSubgraph (ρ : G.SigmaRendition S) (H : G.Subgraph) : Prop :=
  ρ.IsGroundedSubgraph H ∧ H.coe.IsTopologicallyPlanar ∧
    ∃ D : Set S, ρ.IsAlignedDisk D ∧
      (∀ c ∈ ρ.cells, (∃ e, e ∈ (ρ.cellGraph c).edgeSet ∧ e ∈ H.edgeSet) → c ⊆ D) ∧
      (∀ c ∈ ρ.vortices, Disjoint c D)

/-- Equivalence characterization for `IsFlatSubgraph`. -/
theorem isFlatSubgraph_iff {ρ : G.SigmaRendition S} {H : G.Subgraph} :
    ρ.IsFlatSubgraph H ↔
      ρ.IsGroundedSubgraph H ∧ H.coe.IsTopologicallyPlanar ∧
        ∃ D : Set S, ρ.IsAlignedDisk D ∧
          (∀ c ∈ ρ.cells, (∃ e, e ∈ (ρ.cellGraph c).edgeSet ∧ e ∈ H.edgeSet) → c ⊆ D) ∧
          (∀ c ∈ ρ.vortices, Disjoint c D) :=
  Iff.rfl

/-- A simple closed curve `T ⊆ S` is a trace of a grounded cycle `Q` in $\rho$ if `Q` decomposes
cyclically into $k \ge 2$ maximal non-vortex cell-subpaths between distinct painting nodes, and
`T` is the union of simple arcs inside the corresponding cell closures connecting those nodes while
avoiding all other painting nodes. -/
@[expose] def IsTraceOfCycle (ρ : G.SigmaRendition S) {u : V}
    (Q : G.Walk u u) (T : Set S) : Prop :=
  Q.IsCycle ∧ ρ.IsGroundedWalk Q ∧ TopologicalSpace.IsSimpleClosedCurve T ∧
    ∃ (k : ℕ) (hk : 2 ≤ k) (x : Fin k → ρ.painting.N) (cell : Fin k → Set S)
      (P : ∀ i : Fin k,
        G.Walk (ρ.nodeMap (x i)) (ρ.nodeMap (x ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)))
      (γ : ∀ i : Fin k,
        _root_.Path (x i).1 (x ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1),
      Function.Injective x ∧
      (∀ i : Fin k, cell i ∈ ρ.cells ∧ ¬ ρ.painting.IsVortex (cell i)) ∧
      (∀ i : Fin k, cell i ≠ cell ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ i : Fin k, (x i).1 ∈ ρ.painting.cellNodes (cell i) ∧
        (x ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ ρ.painting.cellNodes (cell i)) ∧
      (∀ i : Fin k, (P i).IsPath ∧ (P i).edges ≠ [] ∧
        ∀ e ∈ (P i).edges, e ∈ (ρ.cellGraph (cell i)).edgeSet) ∧
      Q.edges.Perm (List.ofFn (fun i ↦ (P i).edges)).flatten ∧
      (∀ i : Fin k, Function.Injective (γ i) ∧ Set.range (γ i) ⊆ closure (cell i) ∧
        Set.range (γ i) ∩ ρ.painting.N =
          {(x i).1, (x ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1}) ∧
      T = ⋃ i : Fin k, Set.range (γ i)

/-- Equivalence characterization for `IsTraceOfCycle`. -/
theorem isTraceOfCycle_iff {ρ : G.SigmaRendition S} {u : V}
    {Q : G.Walk u u} {T : Set S} :
    ρ.IsTraceOfCycle Q T ↔
      Q.IsCycle ∧ ρ.IsGroundedWalk Q ∧ TopologicalSpace.IsSimpleClosedCurve T ∧
        ∃ (k : ℕ) (hk : 2 ≤ k) (x : Fin k → ρ.painting.N) (cell : Fin k → Set S)
          (P : ∀ i : Fin k,
            G.Walk (ρ.nodeMap (x i)) (ρ.nodeMap (x ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)))
          (γ : ∀ i : Fin k,
            _root_.Path (x i).1 (x ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1),
          Function.Injective x ∧
          (∀ i : Fin k, cell i ∈ ρ.cells ∧ ¬ ρ.painting.IsVortex (cell i)) ∧
          (∀ i : Fin k, cell i ≠ cell ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) ∧
          (∀ i : Fin k, (x i).1 ∈ ρ.painting.cellNodes (cell i) ∧
            (x ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ ρ.painting.cellNodes (cell i)) ∧
          (∀ i : Fin k, (P i).IsPath ∧ (P i).edges ≠ [] ∧
            ∀ e ∈ (P i).edges, e ∈ (ρ.cellGraph (cell i)).edgeSet) ∧
          Q.edges.Perm (List.ofFn (fun i ↦ (P i).edges)).flatten ∧
          (∀ i : Fin k, Function.Injective (γ i) ∧ Set.range (γ i) ⊆ closure (cell i) ∧
            Set.range (γ i) ∩ ρ.painting.N =
              {(x i).1, (x ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1}) ∧
          T = ⋃ i : Fin k, Set.range (γ i) :=
  Iff.rfl

/-- Every trace of a grounded cycle is a simple closed curve. -/
theorem IsTraceOfCycle.isSimpleClosedCurve {ρ : G.SigmaRendition S} {u : V}
    {Q : G.Walk u u} {T : Set S} (h : ρ.IsTraceOfCycle Q T) :
    TopologicalSpace.IsSimpleClosedCurve T :=
  h.2.2.1

/-- If `Q` is an odd cycle with a trace in $\rho$, then $G$ has an odd cycle packing of size $1$. -/
theorem IsTraceOfCycle.hasOddCyclePacking_one {ρ : G.SigmaRendition S} {u : V}
    {Q : G.Walk u u} {T : Set S} (h : ρ.IsTraceOfCycle Q T) (hodd : Odd Q.length) :
    G.HasOddCyclePacking 1 := by
  rw [hasOddCyclePacking_iff]
  refine ⟨fun _ ↦ ⟨u, Q⟩, fun _ ↦ ⟨h.1, hodd⟩, ?_⟩
  intro i j hij
  exact absurd (Subsingleton.elim i j) hij

/-- A $\Sigma$-rendition $\rho$ of $G$ is even-faced around `H` if every non-vortex cell
$2$-connected to `H` via `u` and `v` is parity-preserving between `u` and `v`, and every trace of
a grounded odd cycle meeting a cell $2$-connected to `H` is non-contractible in `S`. -/
@[expose] def IsEvenFacedAround (ρ : G.SigmaRendition S) (H : G.Subgraph) : Prop :=
  (∀ (c : Set S) (u v : V), c ∈ ρ.cells → ¬ ρ.painting.IsVortex c →
      ρ.IsCellTwoConnectedTo H c u v → ρ.IsCellParityPreserving c u v) ∧
  (∀ ⦃u : V⦄ (Q : G.Walk u u) (T : Set S),
      Q.IsCycle → Odd Q.length → ρ.IsGroundedWalk Q →
      (∃ c ∈ ρ.cells, ρ.IsCellTwoConnectedToAny H c ∧
        ∃ e ∈ Q.edges, e ∈ (ρ.cellGraph c).edgeSet) →
      ρ.IsTraceOfCycle Q T → Surface.IsNonContractibleCurve S T)

/-- Equivalence characterization for `IsEvenFacedAround`. -/
theorem isEvenFacedAround_iff {ρ : G.SigmaRendition S} {H : G.Subgraph} :
    ρ.IsEvenFacedAround H ↔
      (∀ (c : Set S) (u v : V), c ∈ ρ.cells → ¬ ρ.painting.IsVortex c →
          ρ.IsCellTwoConnectedTo H c u v → ρ.IsCellParityPreserving c u v) ∧
      (∀ ⦃u : V⦄ (Q : G.Walk u u) (T : Set S),
          Q.IsCycle → Odd Q.length → ρ.IsGroundedWalk Q →
          (∃ c ∈ ρ.cells, ρ.IsCellTwoConnectedToAny H c ∧
            ∃ e ∈ Q.edges, e ∈ (ρ.cellGraph c).edgeSet) →
          ρ.IsTraceOfCycle Q T → Surface.IsNonContractibleCurve S T) :=
  Iff.rfl

/-- An even-faced $\Sigma$-rendition around `H` is non-orientable if every trace of a grounded
odd cycle meeting a cell $2$-connected to `H` is one-sided in `S`. -/
@[expose] def IsNonOrientableEvenFacedAround (ρ : G.SigmaRendition S) (H : G.Subgraph) : Prop :=
  ρ.IsEvenFacedAround H ∧
  (∀ ⦃u : V⦄ (Q : G.Walk u u) (T : Set S),
      Q.IsCycle → Odd Q.length → ρ.IsGroundedWalk Q →
      (∃ c ∈ ρ.cells, ρ.IsCellTwoConnectedToAny H c ∧
        ∃ e ∈ Q.edges, e ∈ (ρ.cellGraph c).edgeSet) →
      ρ.IsTraceOfCycle Q T → Surface.IsOneSidedCurve S T)

/-- Equivalence characterization for `IsNonOrientableEvenFacedAround`. -/
theorem isNonOrientableEvenFacedAround_iff {ρ : G.SigmaRendition S} {H : G.Subgraph} :
    ρ.IsNonOrientableEvenFacedAround H ↔
      ρ.IsEvenFacedAround H ∧
      (∀ ⦃u : V⦄ (Q : G.Walk u u) (T : Set S),
          Q.IsCycle → Odd Q.length → ρ.IsGroundedWalk Q →
          (∃ c ∈ ρ.cells, ρ.IsCellTwoConnectedToAny H c ∧
            ∃ e ∈ Q.edges, e ∈ (ρ.cellGraph c).edgeSet) →
          ρ.IsTraceOfCycle Q T → Surface.IsOneSidedCurve S T) :=
  Iff.rfl

private theorem coloring_fin2_walk_parity {f : G.Coloring (Fin 2)} :
    ∀ {u v : V} (p : G.Walk u v), (f u = f v ↔ p.length % 2 = 0) := by
  intro u v p
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hne : f a ≠ f b := f.valid hab
    have h2 : f a = f c ↔ f b ≠ f c := by
      have ha := (f a).isLt
      have hb := (f b).isLt
      have hc := (f c).isLt
      omega
    have hne_iff : f b ≠ f c ↔ p.length % 2 ≠ 0 := not_congr ih
    rw [h2, hne_iff, Walk.length_cons]
    omega

/-- In a bipartite graph, every cell of a $\Sigma$-rendition is parity-preserving between any two
distinct boundary-node vertices. -/
theorem isCellParityPreserving_of_isBipartite (ρ : G.SigmaRendition S) (hbip : G.IsBipartite)
    {c : Set S} (hc : c ∈ ρ.cells) {u v : V}
    (hu : u ∈ ρ.cellNodeVerts c) (hv : v ∈ ρ.cellNodeVerts c) (hne : u ≠ v) :
    ρ.IsCellParityPreserving c u v := by
  rcases hbip with ⟨f⟩
  refine ⟨hc, hu, hv, hne, fun p q _ _ _ _ ↦ ?_⟩
  have hp := coloring_fin2_walk_parity (f := f) p
  have hq := coloring_fin2_walk_parity (f := f) q
  omega

/-- Every $\Sigma$-rendition of a finite graph with odd cycle packing number $0$ is non-orientably
even-faced (and hence even-faced) around every subgraph. -/
theorem isNonOrientableEvenFacedAround_of_oddCyclePackingNum_eq_zero [Finite V]
    (ρ : G.SigmaRendition S) (hpack : G.oddCyclePackingNum = 0) (H : G.Subgraph) :
    ρ.IsNonOrientableEvenFacedAround H := by
  have hbip : G.IsBipartite := (G.oddCyclePackingNum_eq_zero_iff_isBipartite).mp hpack
  have hno_odd : ∀ ⦃u : V⦄ (Q : G.Walk u u), Q.IsCycle → ¬ Odd Q.length := by
    intro u Q hQ hodd
    have h1 : G.HasOddCyclePacking 1 := by
      rw [hasOddCyclePacking_iff]
      refine ⟨fun _ ↦ ⟨u, Q⟩, fun _ ↦ ⟨hQ, hodd⟩, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
    have hle : 1 ≤ G.oddCyclePackingNum := G.le_oddCyclePackingNum h1
    omega
  refine ⟨⟨fun c u v hc _ h2c ↦
      ρ.isCellParityPreserving_of_isBipartite hbip hc h2c.2.1 h2c.2.2.1 h2c.2.2.2.1,
    fun _ Q _ hQ hodd _ _ _ ↦ False.elim (hno_odd Q hQ hodd)⟩,
    fun _ Q _ hQ hodd _ _ _ ↦ False.elim (hno_odd Q hQ hodd)⟩

/-! ### Concrete positive and negative witnesses on the closed unit disk -/

private noncomputable def cardinalPoint : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[-1, 0]
  | 2 => !₂[0, 1]
  | 3 => !₂[0, -1]

private theorem cardinalPoint_mem_unitCircleBoundary (i : Fin 4) :
    cardinalPoint i ∈ Surface.unitCircleBoundary := by
  rw [Surface.mem_unitCircleBoundary_iff, EuclideanSpace.norm_eq]
  fin_cases i <;> simp [cardinalPoint, Fin.sum_univ_two]

private theorem cardinalPoint_injective : Function.Injective cardinalPoint := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [cardinalPoint, WithLp.ext_iff] at hij ⊢ <;>
    norm_num at hij

private noncomputable def cardinalPts {n : ℕ} (hn : n ≤ 4) : Fin n → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ cardinalPoint ⟨i.1, by omega⟩

private theorem cardinalPts_injective {n : ℕ} (hn : n ≤ 4) :
    Function.Injective (cardinalPts hn) := by
  intro i j hij
  exact Fin.ext (by simpa using congrArg Fin.val (cardinalPoint_injective hij))

private theorem range_cardinalPts_subset {n : ℕ} (hn : n ≤ 4) :
    Set.range (cardinalPts hn) ⊆ Surface.unitCircleBoundary := by
  rintro _ ⟨i, rfl⟩
  exact cardinalPoint_mem_unitCircleBoundary _

private theorem range_cardinalPts_finite {n : ℕ} (hn : n ≤ 4) :
    (Set.range (cardinalPts hn)).Finite :=
  Set.finite_range (cardinalPts hn)

private theorem range_cardinalPts_ncard {n : ℕ} (hn : n ≤ 4) :
    (Set.range (cardinalPts hn)).ncard = n := by
  rw [Set.ncard_range_of_injective (cardinalPts_injective hn), Nat.card_fin]

private noncomputable def singleDiskCompleteRendition {n : ℕ} (hn : n ≤ 4) :
    (completeGraph (Fin n)).SigmaRendition (EuclideanSpace ℝ (Fin 2)) where
  painting :=
    Surface.singleDiskPainting (Set.range (cardinalPts hn))
      (range_cardinalPts_subset hn) (range_cardinalPts_finite hn)
  cellGraph := fun _ ↦ ⊤
  nodeMap := fun x ↦ Classical.choose (show x.1 ∈ Set.range (cardinalPts hn) from x.2)
  nodeMap_injective := fun x y hxy ↦ by
    apply Subtype.ext
    have hx := Classical.choose_spec (show x.1 ∈ Set.range (cardinalPts hn) from x.2)
    have hy := Classical.choose_spec (show y.1 ∈ Set.range (cardinalPts hn) from y.2)
    dsimp only at hxy
    rw [← hx, ← hy, hxy]
  cover := by
    rw [Surface.singleDiskPainting_cells]
    simp
  edge_disjoint := by
    intro c₁ c₂ hc₁ hc₂ hne
    rw [Surface.singleDiskPainting_cells] at hc₁ hc₂
    exact absurd (hc₁.trans hc₂.symm) hne
  nodes_subset_verts := fun _ _ _ _ ↦ trivial
  inter_verts_subset := by
    intro c₁ c₂ hc₁ hc₂ hne
    rw [Surface.singleDiskPainting_cells] at hc₁ hc₂
    exact absurd (hc₁.trans hc₂.symm) hne

private theorem singleDiskCompleteRendition_cellNodeVerts {n : ℕ} (hn : n ≤ 4) :
    (singleDiskCompleteRendition hn).cellNodeVerts
      (Surface.unitClosedDisk \ Set.range (cardinalPts hn)) = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true, mem_cellNodeVerts_iff]
  refine ⟨⟨cardinalPts hn v, ⟨v, rfl⟩⟩, ?_, ?_⟩
  · change cardinalPts hn v ∈
      (Surface.singleDiskPainting (Set.range (cardinalPts hn))
        (range_cardinalPts_subset hn) (range_cardinalPts_finite hn)).cellNodes
        (Surface.unitClosedDisk \ Set.range (cardinalPts hn))
    rw [Surface.singleDiskPainting_cellNodes]
    exact ⟨v, rfl⟩
  · exact cardinalPts_injective hn
      (Classical.choose_spec (⟨v, rfl⟩ : cardinalPts hn v ∈ Set.range (cardinalPts hn)))

/-- Concrete vortex-free rendition of $K_2$ on the closed unit disk, with breadth $0$,
parity-preserving cell, and non-orientable even-facedness around $\top$. -/
theorem exists_vortexFree_parityPreserving_rendition_completeGraph_two :
    ∃ ρ : (completeGraph (Fin 2)).SigmaRendition (EuclideanSpace ℝ (Fin 2)),
      ρ.IsVortexFree ∧ ρ.breadth = 0 ∧
        (∃ c ∈ ρ.cells, ρ.IsCellParityPreserving c 0 1) ∧
        ρ.IsNonOrientableEvenFacedAround ⊤ := by
  let hn : (2 : ℕ) ≤ 4 := by decide
  let ρ := singleDiskCompleteRendition hn
  have hvf : ρ.IsVortexFree :=
    Surface.singleDiskPainting_isVortexFree_of_ncard_le_three
      (Set.range (cardinalPts hn)) (range_cardinalPts_subset hn) (range_cardinalPts_finite hn)
      (by rw [range_cardinalPts_ncard hn]; decide)
  have hbip : (completeGraph (Fin 2)).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk id (fun h ↦ h)⟩
  have hpack : (completeGraph (Fin 2)).oddCyclePackingNum = 0 :=
    ((completeGraph (Fin 2)).oddCyclePackingNum_eq_zero_iff_isBipartite).mpr hbip
  let c := Surface.unitClosedDisk \ Set.range (cardinalPts hn)
  have hc : c ∈ ρ.cells := by
    change c ∈ (Surface.singleDiskPainting (Set.range (cardinalPts hn))
      (range_cardinalPts_subset hn) (range_cardinalPts_finite hn)).cells
    rw [Surface.singleDiskPainting_cells]
    rfl
  have hnodes : ρ.cellNodeVerts c = Set.univ := singleDiskCompleteRendition_cellNodeVerts hn
  refine ⟨ρ, hvf, (ρ.isVortexFree_iff_breadth_eq_zero).mp hvf,
    ⟨c, hc, ρ.isCellParityPreserving_of_isBipartite hbip hc
      (by rw [hnodes]; trivial) (by rw [hnodes]; trivial) (by decide)⟩,
    ρ.isNonOrientableEvenFacedAround_of_oddCyclePackingNum_eq_zero hpack ⊤⟩

/-- Concrete vortex-free rendition of $K_3$ on the closed unit disk ($3$ boundary nodes, breadth
$0$) whose unique cell is $2$-connected to $\top$ yet not parity-preserving, so the rendition is
not even-faced around $\top$. -/
theorem exists_vortexFree_not_parityPreserving_rendition_completeGraph_three :
    ∃ ρ : (completeGraph (Fin 3)).SigmaRendition (EuclideanSpace ℝ (Fin 2)),
      ρ.IsVortexFree ∧ ρ.breadth = 0 ∧
        (∃ c ∈ ρ.cells, ¬ ρ.IsCellParityPreserving c 0 1) ∧
        ¬ ρ.IsEvenFacedAround ⊤ := by
  let hn : (3 : ℕ) ≤ 4 := by decide
  let ρ := singleDiskCompleteRendition hn
  have hvf : ρ.IsVortexFree :=
    Surface.singleDiskPainting_isVortexFree_of_ncard_le_three
      (Set.range (cardinalPts hn)) (range_cardinalPts_subset hn) (range_cardinalPts_finite hn)
      (by rw [range_cardinalPts_ncard hn])
  let c := Surface.unitClosedDisk \ Set.range (cardinalPts hn)
  have hc : c ∈ ρ.cells := by
    change c ∈ (Surface.singleDiskPainting (Set.range (cardinalPts hn))
      (range_cardinalPts_subset hn) (range_cardinalPts_finite hn)).cells
    rw [Surface.singleDiskPainting_cells]
    rfl
  have hnodes : ρ.cellNodeVerts c = Set.univ := singleDiskCompleteRendition_cellNodeVerts hn
  have hcg : ρ.cellGraph c = ⊤ := rfl
  have hnot_pp : ¬ ρ.IsCellParityPreserving c 0 1 := by
    intro hpp
    let p : (completeGraph (Fin 3)).Walk (0 : Fin 3) 1 := Walk.cons (by decide) Walk.nil
    let q : (completeGraph (Fin 3)).Walk (0 : Fin 3) 1 :=
      Walk.cons (v := (2 : Fin 3)) (by decide) (Walk.cons (by decide) Walk.nil)
    have hpar := hpp.2.2.2.2 p q
      (by rw [Walk.isPath_def]; decide)
      (fun e he ↦ by rw [hcg, Subgraph.edgeSet_top]; exact p.edges_subset_edgeSet he)
      (by rw [Walk.isPath_def]; decide)
      (fun e he ↦ by rw [hcg, Subgraph.edgeSet_top]; exact q.edges_subset_edgeSet he)
    simp [p, q] at hpar
  have hnot_ef : ¬ ρ.IsEvenFacedAround ⊤ := by
    intro hef
    have hnv : ¬ ρ.painting.IsVortex c := (ρ.painting.isVortexFree_iff_forall.mp hvf) c hc
    let e01 : (completeGraph (Fin 3)).Walk (0 : Fin 3) 1 := Walk.cons (by decide) Walk.nil
    have h2c : ρ.IsCellTwoConnectedTo ⊤ c 0 1 :=
      ⟨hc, by rw [hnodes]; trivial, by rw [hnodes]; trivial, by decide,
        0, 1, Walk.nil, e01, Walk.nil, trivial, trivial,
        by rw [Walk.isPath_def]; decide,
        fun e he ↦ by rw [hcg, Subgraph.edgeSet_top]; exact e01.edges_subset_edgeSet he⟩
    exact hnot_pp (hef.1 c 0 1 hc hnv h2c)
  exact ⟨ρ, hvf, (ρ.isVortexFree_iff_breadth_eq_zero).mp hvf, ⟨c, hc, hnot_pp⟩, hnot_ef⟩

/-- Concrete rendition of $K_4$ on the closed unit disk with $4$ boundary nodes, yielding a vortex
cell of breadth $1$ (not vortex-free). -/
theorem exists_vortex_rendition_completeGraph_four :
    ∃ ρ : (completeGraph (Fin 4)).SigmaRendition (EuclideanSpace ℝ (Fin 2)),
      ρ.breadth = 1 ∧ ¬ ρ.IsVortexFree := by
  let hn : (4 : ℕ) ≤ 4 := le_rfl
  let ρ := singleDiskCompleteRendition hn
  have hb : ρ.breadth = 1 :=
    Surface.singleDiskPainting_breadth_eq_one_of_four_le_ncard
      (Set.range (cardinalPts hn)) (range_cardinalPts_subset hn) (range_cardinalPts_finite hn)
      (by rw [range_cardinalPts_ncard hn])
  refine ⟨ρ, hb, fun hvf ↦ ?_⟩
  have h0 : ρ.breadth = 0 := (ρ.isVortexFree_iff_breadth_eq_zero).mp hvf
  omega

end SigmaRendition

end SimpleGraph
