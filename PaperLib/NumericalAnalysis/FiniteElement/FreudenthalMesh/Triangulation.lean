module

public import PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Grid
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Freudenthal–Kuhn Simplicial Triangulations of the Euclidean Unit Hypercube

Constructs the canonical uniform Freudenthal–Kuhn triangulation of the $d$-dimensional Euclidean
unit hypercube $[0, 1]^d \subset \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) at resolution
$N \ge 1$ into $d! \, N^d$ congruent $d$-simplices, proves its exact fractional-coordinate cell and
interior characterizations, covering, disjoint interiors, and face conformity, and packages it as a
`Geometry.SimplicialComplex` (`freudenthalSimplicialComplex`) with exact vertex/facet counts, cell
diameter $\sqrt{d} / N$, and subcube affine isometries.

## Main declarations

- **Unit hypercube geometry**: `unitCubeOpen`, `unitCubeClosed`, `unitCubeBoundary`,
  `isOpen_unitCubeOpen`, `isClosed_unitCubeClosed`, `isCompact_unitCubeClosed`,
  `isBounded_unitCubeOpen`, `isBounded_unitCubeClosed`, `convex_unitCubeOpen`,
  `convex_unitCubeClosed`, `nonempty_unitCubeOpen`, `closure_unitCubeOpen`,
  `interior_unitCubeClosed`, `frontier_unitCubeOpen`, `volume_unitCubeOpen`,
  `volume_unitCubeClosed`.
- **Grid indices and Euclidean Kuhn simplices**: `IsCubeBaseIndex`, `cubeBaseFinset`,
  `card_cubeBaseFinset`, `IsCubeGridIndex`, `cubeGridFinset`, `card_cubeGridFinset`,
  `freudenthalGridPoint`, `freudenthalGridPoint_injective`, `freudenthalVertex`,
  `freudenthalVertex_succ_sub_castSucc`, `freudenthalVertex_injective`,
  `freudenthalVertex_range_eq_iff`, `affineIndependent_freudenthalVertex`, `freudenthalSimplex`.
- **Fractional coordinates, covering, and conformity**: `mem_closedInterior_freudenthalSimplex_iff`,
  `mem_closedInterior_freudenthalSimplex_succ_iff`,
  `mem_interior_closedInterior_freudenthalSimplex_iff`,
  `mem_interior_closedInterior_freudenthalSimplex_succ_iff`,
  `iUnion_closedInterior_freudenthalSimplex`, `disjoint_interior_closedInterior_freudenthalSimplex`,
  `closedInterior_freudenthalSimplex_inter_eq`.
- **Simplicial complex, counts, diameter, and congruence**: `freudenthalSimplicialComplex`,
  `mem_faces_freudenthalSimplicialComplex_iff`, `finite_faces_freudenthalSimplicialComplex`,
  `space_freudenthalSimplicialComplex`, `vertices_freudenthalSimplicialComplex`,
  `ncard_vertices_freudenthalSimplicialComplex`, `mem_facets_freudenthalSimplicialComplex_iff`,
  `facets_freudenthalSimplicialComplex`, `ncard_facets_freudenthalSimplicialComplex`,
  `diam_closedInterior_freudenthalSimplex`, `tendsto_diam_freudenthalSimplex_zero`,
  `piLpCongrLeft_freudenthalVertex_zero`, `freudenthalSubcubeIsometry`,
  `map_freudenthalSubcubeIsometry_freudenthalSimplex`,
  `image_freudenthalSubcubeIsometry_closedInterior`,
  `exists_dyadic_parent_freudenthalSimplex`.
-/

@[expose] public section

namespace FiniteElement

open MeasureTheory Set Filter
open scoped Topology

/-! ### 1. Unit Hypercube Geometry in `EuclideanSpace ℝ (Fin d)` -/

section UnitCubeGeometry

/-- The open unit hypercube $(0, 1)^d \subset \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def unitCubeOpen (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ r, 0 < x r ∧ x r < 1}

/-- Definitional expansion of `unitCubeOpen`. -/
theorem unitCubeOpen_def (d : ℕ) :
    unitCubeOpen d = {x : EuclideanSpace ℝ (Fin d) | ∀ r, 0 < x r ∧ x r < 1} := rfl

/-- Coordinate membership characterization for `unitCubeOpen d`. -/
@[simp, grind =] theorem mem_unitCubeOpen_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCubeOpen d ↔ ∀ r, 0 < x r ∧ x r < 1 := Iff.rfl

/-- The closed unit hypercube $[0, 1]^d \subset \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def unitCubeClosed (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ r, 0 ≤ x r ∧ x r ≤ 1}

/-- Definitional expansion of `unitCubeClosed`. -/
theorem unitCubeClosed_def (d : ℕ) :
    unitCubeClosed d = {x : EuclideanSpace ℝ (Fin d) | ∀ r, 0 ≤ x r ∧ x r ≤ 1} := rfl

/-- Coordinate membership characterization for `unitCubeClosed d`. -/
@[simp, grind =] theorem mem_unitCubeClosed_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCubeClosed d ↔ ∀ r, 0 ≤ x r ∧ x r ≤ 1 := Iff.rfl

/-- The boundary $\partial [0, 1]^d = [0, 1]^d \setminus (0, 1)^d$ of the unit hypercube. -/
def unitCubeBoundary (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := unitCubeClosed d \ unitCubeOpen d

/-- Definitional expansion of `unitCubeBoundary`. -/
theorem unitCubeBoundary_def (d : ℕ) : unitCubeBoundary d = unitCubeClosed d \ unitCubeOpen d := rfl

/-- Membership characterization for `unitCubeBoundary d`. -/
@[simp, grind =] theorem mem_unitCubeBoundary_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCubeBoundary d ↔ x ∈ unitCubeClosed d ∧ x ∉ unitCubeOpen d := Iff.rfl

private lemma unitCubeOpen_eq_preimage (d : ℕ) : unitCubeOpen d =
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1) := by
  ext x; simp only [mem_unitCubeOpen_iff, mem_preimage, Set.mem_pi, mem_univ, forall_true_left,
    mem_Ioo]; rfl

private lemma unitCubeClosed_eq_preimage (d : ℕ) : unitCubeClosed d =
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
  ext x; simp only [mem_unitCubeClosed_iff, mem_preimage, Set.mem_pi, mem_univ, forall_true_left,
    mem_Icc]; rfl

/-- The open unit hypercube $(0, 1)^d$ is contained in $[0, 1]^d$. -/
theorem unitCubeOpen_subset_unitCubeClosed (d : ℕ) : unitCubeOpen d ⊆ unitCubeClosed d :=
  fun _ hx r ↦ ⟨(hx r).1.le, (hx r).2.le⟩

/-- The open unit hypercube $(0, 1)^d$ is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_unitCubeOpen (d : ℕ) : IsOpen (unitCubeOpen d) := by
  rw [unitCubeOpen_eq_preimage]
  exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage (PiLp.homeomorph 2 _).continuous

/-- The closed unit hypercube $[0, 1]^d$ is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCubeClosed (d : ℕ) : IsCompact (unitCubeClosed d) := by
  rw [unitCubeClosed_eq_preimage, ← Homeomorph.symm_symm (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)),
    ← Homeomorph.image_eq_preimage_symm]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.homeomorph 2 _).symm.continuous

/-- The closed unit hypercube $[0, 1]^d$ is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitCubeClosed (d : ℕ) : IsClosed (unitCubeClosed d) :=
  (isCompact_unitCubeClosed d).isClosed

/-- The closed unit hypercube $[0, 1]^d$ is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_unitCubeClosed (d : ℕ) : Bornology.IsBounded (unitCubeClosed d) :=
  (isCompact_unitCubeClosed d).isBounded

/-- The open unit hypercube $(0, 1)^d$ is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_unitCubeOpen (d : ℕ) : Bornology.IsBounded (unitCubeOpen d) :=
  (isBounded_unitCubeClosed d).subset (unitCubeOpen_subset_unitCubeClosed d)

/-- The open unit hypercube $(0, 1)^d$ is convex. -/
theorem convex_unitCubeOpen (d : ℕ) : Convex ℝ (unitCubeOpen d) := by
  intro x hx y hy a b ha hb hab r; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy r
  · exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha' (hx r).1) (mul_nonneg hb (hy r).1.le),
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx r).2 ha')
        (mul_le_mul_of_nonneg_left (hy r).2.le hb)).trans_eq (by linarith)⟩

/-- The closed unit hypercube $[0, 1]^d$ is convex. -/
theorem convex_unitCubeClosed (d : ℕ) : Convex ℝ (unitCubeClosed d) := by
  intro x hx y hy a b ha hb hab r; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg ha (hx r).1) (mul_nonneg hb (hy r).1),
    (add_le_add (mul_le_mul_of_nonneg_left (hx r).2 ha)
      (mul_le_mul_of_nonneg_left (hy r).2 hb)).trans_eq (by linarith)⟩

/-- The open unit hypercube $(0, 1)^d$ is nonempty (witnessed by $(1/2, \dots, 1/2)$). -/
theorem nonempty_unitCubeOpen (d : ℕ) : (unitCubeOpen d).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ) / 2), fun _ ↦ by
    change (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1; norm_num⟩

/-- The closed unit hypercube $[0, 1]^d$ is nonempty. -/
theorem nonempty_unitCubeClosed (d : ℕ) : (unitCubeClosed d).Nonempty :=
  (nonempty_unitCubeOpen d).mono (unitCubeOpen_subset_unitCubeClosed d)

/-- The closure of $(0, 1)^d$ in `EuclideanSpace ℝ (Fin d)` is $[0, 1]^d$. -/
@[simp] theorem closure_unitCubeOpen (d : ℕ) : closure (unitCubeOpen d) = unitCubeClosed d := by
  rw [unitCubeOpen_eq_preimage, unitCubeClosed_eq_preimage,
    ← (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).preimage_closure, closure_pi_set]
  simp [closure_Ioo (zero_ne_one' ℝ)]

/-- The topological interior of $[0, 1]^d$ in `EuclideanSpace ℝ (Fin d)` is $(0, 1)^d$. -/
@[simp] theorem interior_unitCubeClosed (d : ℕ) : interior (unitCubeClosed d) = unitCubeOpen d := by
  rw [unitCubeClosed_eq_preimage, unitCubeOpen_eq_preimage,
    ← (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).preimage_interior, interior_pi_set finite_univ]
  simp [interior_Icc]

/-- The topological frontier of $(0, 1)^d$ coincides with `unitCubeBoundary d`. -/
@[simp] theorem frontier_unitCubeOpen (d : ℕ) : frontier (unitCubeOpen d) = unitCubeBoundary d := by
  rw [frontier, closure_unitCubeOpen, (isOpen_unitCubeOpen d).interior_eq, unitCubeBoundary_def]

/-- The open unit hypercube $(0, 1)^d$ has Lebesgue volume $1$. -/
@[simp] theorem volume_unitCubeOpen (d : ℕ) : MeasureTheory.volume (unitCubeOpen d) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (isOpen_unitCubeOpen d).measurableSet.nullMeasurableSet,
    show (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' unitCubeOpen d =
      Set.univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1 by
      ext x; simp only [mem_preimage, mem_unitCubeOpen_iff, Set.mem_pi, mem_univ,
        forall_true_left, mem_Ioo],
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ioo]

/-- The closed unit hypercube $[0, 1]^d$ has Lebesgue volume $1$. -/
@[simp] theorem volume_unitCubeClosed (d : ℕ) : MeasureTheory.volume (unitCubeClosed d) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (isClosed_unitCubeClosed d).measurableSet.nullMeasurableSet,
    show (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' unitCubeClosed d =
      Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1 by
      ext x; simp only [mem_preimage, mem_unitCubeClosed_iff, Set.mem_pi, mem_univ,
        forall_true_left, mem_Icc],
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

end UnitCubeGeometry

/-! ### 2. Grid and Base-Cube Indices and Scaled Euclidean Kuhn Simplices -/

section GridAndSimplices

/-- Subcube base index predicate $0 \le b(r) < N$ for all $r \in \mathrm{Fin}(d)$. -/
def IsCubeBaseIndex (d N : ℕ) (b : Fin d → ℤ) : Prop := ∀ r : Fin d, 0 ≤ b r ∧ b r < (N : ℤ)

/-- Definitional expansion of `IsCubeBaseIndex`. -/
theorem isCubeBaseIndex_def (d N : ℕ) (b : Fin d → ℤ) :
    IsCubeBaseIndex d N b ↔ ∀ r : Fin d, 0 ≤ b r ∧ b r < (N : ℤ) := Iff.rfl

/-- Coordinate characterization of `IsCubeBaseIndex`. -/
@[simp, grind =] theorem isCubeBaseIndex_iff {d N : ℕ} {b : Fin d → ℤ} :
    IsCubeBaseIndex d N b ↔ ∀ r : Fin d, 0 ≤ b r ∧ b r < (N : ℤ) := Iff.rfl

/-- Decidability of `IsCubeBaseIndex d N`. -/
instance instDecidablePredIsCubeBaseIndex (d N : ℕ) : DecidablePred (IsCubeBaseIndex d N) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _ : Fin d, _))

/-- Finite set $\{0, \dots, N - 1\}^d$ of subcube base indices at resolution $N$. -/
def cubeBaseFinset (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (N : ℤ)

/-- Definitional expansion of `cubeBaseFinset`. -/
theorem cubeBaseFinset_def (d N : ℕ) :
    cubeBaseFinset d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (N : ℤ) := rfl

/-- Membership characterization for `cubeBaseFinset d N`. -/
@[simp, grind =] theorem mem_cubeBaseFinset_iff {d N : ℕ} {b : Fin d → ℤ} :
    b ∈ cubeBaseFinset d N ↔ IsCubeBaseIndex d N b := by simp [cubeBaseFinset, Fintype.mem_piFinset]

/-- There are $N^d$ subcube base indices in `cubeBaseFinset d N`. -/
@[simp] theorem card_cubeBaseFinset (d N : ℕ) : (cubeBaseFinset d N).card = N ^ d := by
  simp [cubeBaseFinset]

/-- For $1 \le N$, the zero tuple is a valid subcube base index. -/
theorem isCubeBaseIndex_zero {d N : ℕ} (hN : 1 ≤ N) : IsCubeBaseIndex d N 0 :=
  fun _ ↦ ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast hN⟩

/-- Positive non-vacuity witness for `IsCubeBaseIndex` in positive dimension and resolution. -/
theorem exists_isCubeBaseIndex (d N : ℕ) :
    ∃ b : Fin (d + 1) → ℤ, IsCubeBaseIndex (d + 1) (N + 1) b :=
  ⟨0, isCubeBaseIndex_zero (Nat.le_add_left 1 N)⟩

/-- Negative non-tautology witness for `IsCubeBaseIndex` in positive dimension. -/
theorem exists_not_isCubeBaseIndex (d N : ℕ) :
    ∃ b : Fin (d + 1) → ℤ, ¬ IsCubeBaseIndex (d + 1) N b :=
  ⟨fun _ ↦ -1, fun h ↦ by have h0 := (h 0).1; dsimp only at h0; omega⟩

/-- Nontriviality of the subtype of subcube base indices for dimension $d + 1$ and resolution
$N + 2$. -/
instance instNontrivialSubtypeIsCubeBaseIndex (d N : ℕ) :
    Nontrivial {b : Fin (d + 1) → ℤ // IsCubeBaseIndex (d + 1) (N + 2) b} :=
  ⟨⟨0, isCubeBaseIndex_zero (by omega)⟩,
   ⟨fun _ ↦ 1, fun _ ↦ ⟨by dsimp only; omega, by dsimp only; push_cast; omega⟩⟩,
   fun h ↦ by have h0 := congrFun (congrArg Subtype.val h) 0; simp at h0⟩

/-- Cube grid index predicate $0 \le z(r) \le N$ for all $r \in \mathrm{Fin}(d)$. -/
def IsCubeGridIndex (d N : ℕ) (z : Fin d → ℤ) : Prop := ∀ r : Fin d, 0 ≤ z r ∧ z r ≤ (N : ℤ)

/-- Definitional expansion of `IsCubeGridIndex`. -/
theorem isCubeGridIndex_def (d N : ℕ) (z : Fin d → ℤ) :
    IsCubeGridIndex d N z ↔ ∀ r : Fin d, 0 ≤ z r ∧ z r ≤ (N : ℤ) := Iff.rfl

/-- Coordinate characterization of `IsCubeGridIndex`. -/
@[simp, grind =] theorem isCubeGridIndex_iff {d N : ℕ} {z : Fin d → ℤ} :
    IsCubeGridIndex d N z ↔ ∀ r : Fin d, 0 ≤ z r ∧ z r ≤ (N : ℤ) := Iff.rfl

/-- Decidability of `IsCubeGridIndex d N`. -/
instance instDecidablePredIsCubeGridIndex (d N : ℕ) : DecidablePred (IsCubeGridIndex d N) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _ : Fin d, _))

/-- Finite set $\{0, \dots, N\}^d$ of cube grid indices at resolution $N$. -/
def cubeGridFinset (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) (N : ℤ)

/-- Definitional expansion of `cubeGridFinset`. -/
theorem cubeGridFinset_def (d N : ℕ) :
    cubeGridFinset d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) (N : ℤ) := rfl

/-- Membership characterization for `cubeGridFinset d N`. -/
@[simp, grind =] theorem mem_cubeGridFinset_iff {d N : ℕ} {z : Fin d → ℤ} :
    z ∈ cubeGridFinset d N ↔ IsCubeGridIndex d N z := by
  simp [cubeGridFinset, Fintype.mem_piFinset]

/-- There are $(N + 1)^d$ cube grid indices in `cubeGridFinset d N`. -/
@[simp] theorem card_cubeGridFinset (d N : ℕ) : (cubeGridFinset d N).card = (N + 1) ^ d := by
  simp [cubeGridFinset]

/-- The zero tuple is a cube grid index for every dimension $d$ and resolution $N$. -/
theorem isCubeGridIndex_zero (d N : ℕ) : IsCubeGridIndex d N 0 :=
  fun _ ↦ ⟨le_rfl, Nat.cast_nonneg N⟩

/-- Positive non-vacuity witness for `IsCubeGridIndex` in positive dimension. -/
theorem exists_isCubeGridIndex (d N : ℕ) :
    ∃ z : Fin (d + 1) → ℤ, IsCubeGridIndex (d + 1) N z := ⟨0, isCubeGridIndex_zero (d + 1) N⟩

/-- Negative non-tautology witness for `IsCubeGridIndex` in positive dimension. -/
theorem exists_not_isCubeGridIndex (d N : ℕ) :
    ∃ z : Fin (d + 1) → ℤ, ¬ IsCubeGridIndex (d + 1) N z :=
  ⟨fun _ ↦ -1, fun h ↦ by have h0 := (h 0).1; dsimp only at h0; omega⟩

/-- Nontriviality of the subtype of cube grid indices for dimension $d + 1$ and resolution
$N + 1$. -/
instance instNontrivialSubtypeIsCubeGridIndex (d N : ℕ) :
    Nontrivial {z : Fin (d + 1) → ℤ // IsCubeGridIndex (d + 1) (N + 1) z} :=
  ⟨⟨0, isCubeGridIndex_zero (d + 1) (N + 1)⟩,
   ⟨fun _ ↦ ((N + 1 : ℕ) : ℤ), fun _ ↦ ⟨Nat.cast_nonneg _, le_rfl⟩⟩, fun h ↦ by
     have h0 := congrFun (congrArg Subtype.val h) 0
     simp only [Pi.zero_apply, Nat.cast_add, Nat.cast_one] at h0; omega⟩

/-- All $d + 1$ integer vertices `kuhnVertex b π k` lie in $\{0, \dots, N\}^d$ iff
`IsCubeBaseIndex d N b`. -/
theorem forall_isCubeGridIndex_kuhnVertex_iff {d N : ℕ} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)} :
    (∀ k : Fin (d + 1), IsCubeGridIndex d N (kuhnVertex b π k)) ↔ IsCubeBaseIndex d N b := by
  refine ⟨fun h r ↦ ?_, fun hb k r ↦ ?_⟩
  · have h0 := h 0 r; have hd := h (Fin.last d) r
    rw [kuhnVertex_zero] at h0; rw [kuhnVertex_last] at hd; dsimp only at hd; omega
  · obtain ⟨hlo, hhi⟩ := hb r; rw [kuhnVertex_apply]; split_ifs <;> omega

/-- Scaled Euclidean lattice point $z / N \in \mathbb{R}^d$ at resolution $N$. -/
noncomputable def freudenthalGridPoint (d N : ℕ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r ↦ (z r : ℝ) / (N : ℝ))

/-- Definitional expansion of `freudenthalGridPoint`. -/
theorem freudenthalGridPoint_def (d N : ℕ) (z : Fin d → ℤ) :
    freudenthalGridPoint d N z = WithLp.toLp 2 (fun r ↦ (z r : ℝ) / (N : ℝ)) := rfl

/-- Coordinate evaluation of `freudenthalGridPoint`. -/
@[simp, grind =] theorem freudenthalGridPoint_apply (d N : ℕ) (z : Fin d → ℤ) (r : Fin d) :
    freudenthalGridPoint d N z r = (z r : ℝ) / (N : ℝ) := rfl

/-- `freudenthalGridPoint` maps the zero integer tuple to the origin. -/
@[simp] theorem freudenthalGridPoint_zero (d N : ℕ) : freudenthalGridPoint d N 0 = 0 := by
  ext r; simp

/-- For $1 \le N$, `freudenthalGridPoint d N` is injective on `Fin d → ℤ`. -/
theorem freudenthalGridPoint_injective {d N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (freudenthalGridPoint d N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro z₁ z₂ h; ext r
  have hr := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x r) h
  simp only [freudenthalGridPoint_apply, div_left_inj₀ hN0] at hr
  exact Int.cast_injective hr

/-- For $1 \le N$, `freudenthalGridPoint d N z` lies in $[0, 1]^d$ iff `IsCubeGridIndex d N z`. -/
theorem freudenthalGridPoint_mem_unitCubeClosed_iff {d N : ℕ} (hN : 1 ≤ N) {z : Fin d → ℤ} :
    freudenthalGridPoint d N z ∈ unitCubeClosed d ↔ IsCubeGridIndex d N z := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mem_unitCubeClosed_iff, isCubeGridIndex_iff]; refine forall_congr' fun r ↦ ?_
  rw [freudenthalGridPoint_apply, div_le_one hNpos]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨div_nonneg (by exact_mod_cast h1) hNpos.le,
    by exact_mod_cast h2⟩⟩
  have hz0 : (0 : ℝ) ≤ (z r : ℝ) := by simpa using (le_div_iff₀ hNpos).mp h1
  exact ⟨by exact_mod_cast hz0, by exact_mod_cast h2⟩

/-- For $1 \le N$, `freudenthalGridPoint d N z` lies in $(0, 1)^d$ iff $0 < z(r) < N$ for all
$r$. -/
theorem freudenthalGridPoint_mem_unitCubeOpen_iff {d N : ℕ} (hN : 1 ≤ N) {z : Fin d → ℤ} :
    freudenthalGridPoint d N z ∈ unitCubeOpen d ↔ ∀ r : Fin d, 0 < z r ∧ z r < (N : ℤ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mem_unitCubeOpen_iff]; refine forall_congr' fun r ↦ ?_
  rw [freudenthalGridPoint_apply, div_pos_iff_of_pos_right hNpos, div_lt_one hNpos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Int.cast_pos.mp h1, by exact_mod_cast h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Int.cast_pos.mpr h1, by exact_mod_cast h2⟩⟩

/-- The $k$-th Euclidean vertex $v_k(b, \pi) = \frac{1}{N}\bigl(b + \sum_{j < k} e_{\pi(j)}\bigr)$
of the Freudenthal–Kuhn $d$-simplex $(b, \pi)$ at resolution $N$. -/
noncomputable def freudenthalVertex (d N : ℕ) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) := freudenthalGridPoint d N (kuhnVertex b π k)

/-- Definitional expansion of `freudenthalVertex`. -/
theorem freudenthalVertex_def (d N : ℕ) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) : freudenthalVertex d N b π k = freudenthalGridPoint d N (kuhnVertex b π k) :=
  rfl

/-- Coordinate formula for `freudenthalVertex d N b π k`. -/
@[simp, grind =] theorem freudenthalVertex_apply (d N : ℕ) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) (r : Fin d) : freudenthalVertex d N b π k r =
      ((b r : ℝ) + if (π.symm r : ℕ) < (k : ℕ) then 1 else 0) / (N : ℝ) := by
  simp [freudenthalVertex_def]

/-- Initial vertex identity $v_0(b, \pi) = b / N$. -/
@[simp, grind =] theorem freudenthalVertex_zero (d N : ℕ) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) : freudenthalVertex d N b π 0 = freudenthalGridPoint d N b := by
  rw [freudenthalVertex_def, kuhnVertex_zero]

/-- Final vertex identity $v_d(b, \pi) = (b + \mathbf{1}) / N$. -/
@[simp, grind =] theorem freudenthalVertex_last (d N : ℕ) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) :
    freudenthalVertex d N b π (Fin.last d) = freudenthalGridPoint d N (fun r ↦ b r + 1) := by
  rw [freudenthalVertex_def, kuhnVertex_last]

/-- Consecutive Euclidean edge step $v_{k + 1}(b, \pi) - v_k(b, \pi) = \frac{1}{N} e_{\pi(k)}$. -/
theorem freudenthalVertex_succ_sub_castSucc (d N : ℕ) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (k : Fin d) : freudenthalVertex d N b π k.succ - freudenthalVertex d N b π k.castSucc =
      (1 / (N : ℝ)) • EuclideanSpace.single (π k) 1 := by
  ext r; have hv := congrFun (kuhnVertex_succ_sub_castSucc b π k) r
  simp only [Pi.sub_apply] at hv
  rw [PiLp.sub_apply, freudenthalVertex_def, freudenthalVertex_def, freudenthalGridPoint_apply,
    freudenthalGridPoint_apply, ← sub_div, ← Int.cast_sub, hv, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  by_cases hr : r = π k; exacts [by subst hr; simp, by simp [hr]]

/-- For $1 \le N$, the $d + 1$ vertices of `freudenthalVertex d N b π` are pairwise distinct. -/
theorem freudenthalVertex_injective {d N : ℕ} (hN : 1 ≤ N) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) : Function.Injective (freudenthalVertex d N b π) :=
  (freudenthalGridPoint_injective hN).comp (kuhnVertex_injective b π)

/-- For $1 \le N$, `Set.range (freudenthalVertex d N b π)` uniquely determines $b$ and $\pi$. -/
theorem freudenthalVertex_range_eq_iff {d N : ℕ} (hN : 1 ≤ N)
    {b₁ b₂ : Fin d → ℤ} {π₁ π₂ : Equiv.Perm (Fin d)} :
    Set.range (freudenthalVertex d N b₁ π₁) = Set.range (freudenthalVertex d N b₂ π₂) ↔
      b₁ = b₂ ∧ π₁ = π₂ := by
  have himg : ∀ (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)),
      Set.range (freudenthalVertex d N b π) =
        freudenthalGridPoint d N '' Set.range (kuhnVertex b π) :=
    fun b π ↦ Set.range_comp (freudenthalGridPoint d N) (kuhnVertex b π)
  rw [himg, himg, (Set.image_injective.mpr (freudenthalGridPoint_injective hN)).eq_iff,
    kuhnVertex_range_eq_iff]

/-- For $1 \le N$, the vertices `freudenthalVertex d N b π` are affinely independent over
$\mathbb{R}$. -/
theorem affineIndependent_freudenthalVertex {d N : ℕ} (hN : 1 ≤ N) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) : AffineIndependent ℝ (freudenthalVertex d N b π) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [affineIndependent_iff_of_fintype]; intro w hw_sum hw_vsub
  rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum] at hw_vsub
  have htail_gt : ∀ j : Fin d,
      ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (j : ℕ) < (k : ℕ)), w k = 0 := fun j ↦ by
    have hr := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x (π j)) hw_vsub
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      freudenthalVertex_apply, Equiv.symm_apply_apply, PiLp.zero_apply, mul_div_assoc',
      ← Finset.sum_div, div_eq_zero_iff, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hw_sum, zero_mul, zero_add] at hr
    simpa [mul_ite, Finset.sum_ite] using hr.resolve_right hN0
  have htail_ge : ∀ m : Fin (d + 1),
      ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (m : ℕ) ≤ (k : ℕ)), w k = 0 :=
    Fin.cases (by simpa using hw_sum) fun j ↦ by
      rw [show (Finset.univ.filter fun k : Fin (d + 1) ↦ (j.succ : ℕ) ≤ (k : ℕ)) =
          Finset.univ.filter (fun k : Fin (d + 1) ↦ (j : ℕ) < (k : ℕ)) by
        ext k; simp [Fin.val_succ]]
      exact htail_gt j
  refine Fin.lastCases ?_ (fun j ↦ ?_)
  · have h1 := htail_ge (Fin.last d)
    rwa [show (Finset.univ.filter fun k : Fin (d + 1) ↦ (Fin.last d : ℕ) ≤ (k : ℕ)) = {Fin.last d}
      by ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_last]; have := k.isLt; omega, Finset.sum_singleton] at h1
  · have h1 := htail_ge j.castSucc
    have hfilt : (Finset.univ.filter fun k : Fin (d + 1) ↦ (j.castSucc : ℕ) ≤ (k : ℕ)) =
        insert j.castSucc (Finset.univ.filter fun k : Fin (d + 1) ↦ (j : ℕ) < (k : ℕ)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.val_castSucc]; omega
    rwa [hfilt, Finset.sum_insert (by simp), htail_gt j, add_zero] at h1

/-- The bundled affine $d$-simplex in `EuclideanSpace ℝ (Fin d)` associated to $(b, \pi)$ at
resolution $1 \le N$. -/
noncomputable def freudenthalSimplex (d N : ℕ) (hN : 1 ≤ N) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  ⟨freudenthalVertex d N b π, affineIndependent_freudenthalVertex hN b π⟩

/-- Definitional expansion of `freudenthalSimplex`. -/
theorem freudenthalSimplex_def (d N : ℕ) (hN : 1 ≤ N) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    freudenthalSimplex d N hN b π =
      ⟨freudenthalVertex d N b π, affineIndependent_freudenthalVertex hN b π⟩ := rfl

/-- Vertex family of `freudenthalSimplex d N hN b π`. -/
@[simp, grind =] theorem freudenthalSimplex_points (d N : ℕ) (hN : 1 ≤ N) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) :
    (freudenthalSimplex d N hN b π).points = freudenthalVertex d N b π := rfl

end GridAndSimplices

/-! ### 3. Fractional-Coordinate Characterization, Covering, Disjoint Interiors & Conformity -/

section BarycentricAndConformity

private lemma mem_closedInterior_freudenthalSimplex_bary_iff {d N : ℕ} (hN : 1 ≤ N)
    {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (freudenthalSimplex d N hN b π).closedInterior ↔
      ∃ w : Fin (d + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
        ∑ k, w k • freudenthalVertex d N b π k = x := by
  rw [← (freudenthalSimplex d N hN b π).convexHull_eq_closedInterior, freudenthalSimplex_points,
    convexHull_range_eq_exists_affineCombination]
  refine ⟨?_, fun ⟨w, hw0, hw1, hsum⟩ ↦ ⟨Finset.univ, w, fun k _ ↦ hw0 k, hw1,
    (Finset.affineCombination_eq_linear_combination _ _ _ hw1).trans hsum⟩⟩
  rintro ⟨s, w, hw0, hw1, hcomb⟩
  refine ⟨fun k ↦ if k ∈ s then w k else 0, fun k ↦ by by_cases hk : k ∈ s <;> simp [hk, hw0 k],
    by simpa [Finset.sum_ite_mem, Finset.univ_inter] using hw1, ?_⟩
  rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw1]; simp

private lemma scaled_coord_of_barycentric {d N : ℕ} (hN : 1 ≤ N) {b : Fin d → ℤ}
    {π : Equiv.Perm (Fin d)} {w : Fin (d + 1) → ℝ} (hw1 : ∑ k, w k = 1) (r : Fin d) :
    (N : ℝ) * (∑ k, w k • freudenthalVertex d N b π k) r = (b r : ℝ) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (π.symm r : ℕ) < (k : ℕ)), w k := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    freudenthalVertex_apply, mul_div_assoc', ← Finset.sum_div, mul_div_cancel₀ _ hN0,
    mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  congr 1; simp [mul_ite, Finset.sum_ite]

private lemma fin_tele_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (f k.castSucc - f k.succ) = f 0 - f (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl fun k _ ↦ by rw [← Fin.castSucc_succ],
      ih (fun k ↦ f k.castSucc), Fin.castSucc_zero, Fin.succ_last]; ring

/-- Exact local fractional-coordinate characterization of
`(freudenthalSimplex d N hN b π).closedInterior`: for $y(r) = N x(r) - b(r)$, $x$ lies in the closed
simplex iff $0 \le y(r) \le 1$ for all $r$ and $j \mapsto y(\pi(j))$ is antitone on `Fin d`. -/
theorem mem_closedInterior_freudenthalSimplex_iff {d N : ℕ} (hN : 1 ≤ N)
    (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (freudenthalSimplex d N hN b π).closedInterior ↔
      (∀ r : Fin d, 0 ≤ (N : ℝ) * x r - (b r : ℝ) ∧ (N : ℝ) * x r - (b r : ℝ) ≤ 1) ∧
        Antitone (fun j : Fin d ↦ (N : ℝ) * x (π j) - (b (π j) : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mem_closedInterior_freudenthalSimplex_bary_iff hN]
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    have hy : ∀ r : Fin d, (N : ℝ) * (∑ k, w k • freudenthalVertex d N b π k) r - (b r : ℝ) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (π.symm r : ℕ) < (k : ℕ)), w k :=
      fun r ↦ by rw [scaled_coord_of_barycentric hN hw1 r]; ring
    refine ⟨fun r ↦ by rw [hy r]; exact ⟨Finset.sum_nonneg fun k _ ↦ hw0 k,
        (Finset.sum_le_univ_sum_of_nonneg hw0).trans_eq hw1⟩, fun i j hij ↦ ?_⟩
    dsimp only; rw [hy (π j), hy (π i)]; simp only [Equiv.symm_apply_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, lt_of_le_of_lt hij (Finset.mem_filter.mp hk).2⟩) (fun k _ _ ↦ hw0 k)
  · rintro ⟨hy01, hanti⟩
    let y : Fin d → ℝ := fun r ↦ (N : ℝ) * x r - (b r : ℝ)
    let s : Fin (d + 2) → ℝ := fun idx ↦
      if (idx : ℕ) = 0 then 1
      else if hd : (idx : ℕ) - 1 < d then y (π ⟨(idx : ℕ) - 1, hd⟩) else 0
    have hs0 : s 0 = 1 := by simp [s]
    have hslast : s (Fin.last (d + 1)) = 0 := by simp [s]
    have hs_mid : ∀ j : Fin d, s ⟨(j : ℕ) + 1, by omega⟩ = y (π j) := fun j ↦ by simp [s, j.isLt]
    have hs_step : ∀ k : Fin (d + 1), s k.succ ≤ s k.castSucc := fun k ↦ by
      by_cases hk0 : (k : ℕ) = 0
      · obtain rfl : k = 0 := Fin.ext hk0; rw [Fin.castSucc_zero, hs0]
        simp only [s, Fin.val_succ, Fin.val_zero, zero_add, Nat.one_ne_zero, ↓reduceIte,
          Nat.sub_self]
        split_ifs with hd; exacts [(hy01 _).2, by norm_num]
      · have hk_pred : (k : ℕ) - 1 < d := by have := k.isLt; omega
        rw [show s k.castSucc = y (π ⟨(k : ℕ) - 1, hk_pred⟩) by
          simp only [s, Fin.val_castSucc, hk0, ↓reduceIte, hk_pred, ↓reduceDIte]]
        by_cases hkd : (k : ℕ) < d
        · rw [show s k.succ = y (π ⟨(k : ℕ), hkd⟩) by
            simp only [s, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
              hkd, ↓reduceDIte]]
          exact hanti (Fin.mk_le_mk.mpr (Nat.sub_le (k : ℕ) 1))
        · have hk_eq : (k : ℕ) = d := by have := k.isLt; omega
          rw [show s k.succ = 0 by simp only [s, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, hk_eq, lt_irrefl, ↓reduceDIte]]
          exact (hy01 _).1
    let w : Fin (d + 1) → ℝ := fun k ↦ s k.castSucc - s k.succ
    have hw1 : ∑ k, w k = 1 := by simp only [w, fin_tele_sub s, hs0, hslast, sub_zero]
    refine ⟨w, fun k ↦ sub_nonneg.mpr (hs_step k), hw1, ?_⟩
    have hlt_sum : ∀ n : ℕ, (hn : n ≤ d + 1) →
        ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (k : ℕ) < n), w k =
          1 - s ⟨n, Nat.lt_succ_of_le hn⟩ := by
      intro n; induction n with
      | zero => intro _; simp [hs0]
      | succ n ih =>
        intro hn; have hn' : n ≤ d + 1 := Nat.le_of_succ_le hn
        let k_top : Fin (d + 1) := ⟨n, hn⟩
        have hfilt : (Finset.univ.filter fun k : Fin (d + 1) ↦ (k : ℕ) < n + 1) =
            insert k_top (Finset.univ.filter fun k : Fin (d + 1) ↦ (k : ℕ) < n) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, k_top]; omega
        rw [hfilt, Finset.sum_insert (by simp [k_top]), ih hn']
        simp only [w, show k_top.castSucc = ⟨n, Nat.lt_succ_of_le hn'⟩ from rfl,
          show k_top.succ = ⟨n + 1, Nat.lt_succ_of_le hn⟩ from rfl]; ring
    ext r; refine mul_left_cancel₀ hN0 ?_; rw [scaled_coord_of_barycentric hN hw1 r]
    let a_idx : ℕ := (π.symm r : ℕ) + 1
    have ha_le : a_idx ≤ d + 1 := by have := (π.symm r).isLt; omega
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (d + 1)))
      (fun k : Fin (d + 1) ↦ (k : ℕ) < a_idx) w
    have hge_eq : (Finset.univ.filter fun k : Fin (d + 1) ↦ ¬(k : ℕ) < a_idx) =
        Finset.univ.filter (fun k : Fin (d + 1) ↦ (π.symm r : ℕ) < (k : ℕ)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a_idx]; omega
    rw [hge_eq, hlt_sum a_idx ha_le, hw1] at hsplit
    have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (π.symm r : ℕ) < (k : ℕ)), w k =
        y r := by
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (π.symm r : ℕ) < (k : ℕ)), w k
          = s ⟨a_idx, Nat.lt_succ_of_le ha_le⟩ := by linarith
        _ = y r := by rw [hs_mid (π.symm r), Equiv.apply_symm_apply]
    rw [htail]; simp only [y]; ring

/-- Consecutive-coordinate version of `mem_closedInterior_freudenthalSimplex_iff` in dimension
$d + 1$: $0 \le y(r) \le 1$ and $y(\pi(k + 1)) \le y(\pi(k))$ for all $k \in \mathrm{Fin}(d)$. -/
theorem mem_closedInterior_freudenthalSimplex_succ_iff {d N : ℕ} (hN : 1 ≤ N)
    (b : Fin (d + 1) → ℤ) (π : Equiv.Perm (Fin (d + 1))) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    x ∈ (freudenthalSimplex (d + 1) N hN b π).closedInterior ↔
      (∀ r : Fin (d + 1), 0 ≤ (N : ℝ) * x r - (b r : ℝ) ∧ (N : ℝ) * x r - (b r : ℝ) ≤ 1) ∧
        ∀ k : Fin d, (N : ℝ) * x (π k.succ) - (b (π k.succ) : ℝ) ≤
          (N : ℝ) * x (π k.castSucc) - (b (π k.castSucc) : ℝ) := by
  rw [mem_closedInterior_freudenthalSimplex_iff hN b π x, Fin.antitone_iff_succ_le]

/-- Exact strict-inequality characterization of the topological interior
`interior (freudenthalSimplex d N hN b π).closedInterior`: for $y(r) = N x(r) - b(r)$, $x$ lies in
the open interior iff $0 < y(r) < 1$ for all $r$ and $j \mapsto y(\pi(j))$ is strictly decreasing
on `Fin d`. -/
theorem mem_interior_closedInterior_freudenthalSimplex_iff {d N : ℕ} (hN : 1 ≤ N)
    (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ interior (freudenthalSimplex d N hN b π).closedInterior ↔
      (∀ r : Fin d, 0 < (N : ℝ) * x r - (b r : ℝ) ∧ (N : ℝ) * x r - (b r : ℝ) < 1) ∧
        StrictAnti (fun j : Fin d ↦ (N : ℝ) * x (π j) - (b (π j) : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let y : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun u r ↦ (N : ℝ) * u r - (b r : ℝ)
  constructor
  · intro hx; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hpert : ∀ (r : Fin d) (δ : ℝ), |δ| < ε → x + δ • EuclideanSpace.single r (1 : ℝ) ∈
        (freudenthalSimplex d N hN b π).closedInterior := fun r δ hδ ↦
      interior_subset (hball (by rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]))
    have hhalf : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
    refine ⟨fun r ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · have hm := ((mem_closedInterior_freudenthalSimplex_iff hN b π _).mp
        (hpert r (-(ε / 2)) (by rwa [abs_neg]))).1 r
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
        mul_one] at hm; nlinarith [hm.1]
    · have hp := ((mem_closedInterior_freudenthalSimplex_iff hN b π _).mp
        (hpert r (ε / 2) hhalf)).1 r
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
        mul_one] at hp; nlinarith [hp.2]
    · have hne : π i ≠ π j := π.injective.ne hij.ne
      have hp := ((mem_closedInterior_freudenthalSimplex_iff hN b π _).mp
        (hpert (π j) (ε / 2) hhalf)).2 hij.le
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, hne,
        mul_one, mul_zero, add_zero] at hp; dsimp only; nlinarith
  · intro hx
    let U : Set (EuclideanSpace ℝ (Fin d)) := (⋂ r : Fin d, {u | 0 < y u r ∧ y u r < 1}) ∩
      ⋂ p : {p : Fin d × Fin d // p.1 < p.2}, {u | y u (π p.1.2) < y u (π p.1.1)}
    have hcont : ∀ r : Fin d, Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ y u r) :=
      fun r ↦ (continuous_const.mul (PiLp.continuous_apply 2 _ r)).sub continuous_const
    have hUopen : IsOpen U := (isOpen_iInter_of_finite fun r ↦
      (isOpen_lt continuous_const (hcont r)).inter (isOpen_lt (hcont r) continuous_const)).inter
      (isOpen_iInter_of_finite fun p ↦ isOpen_lt (hcont (π p.1.2)) (hcont (π p.1.1)))
    refine mem_interior.mpr ⟨U, fun u hu ↦ (mem_closedInterior_freudenthalSimplex_iff hN b π u).mpr
      ⟨fun r ↦ ⟨(mem_iInter.mp hu.1 r).1.le, (mem_iInter.mp hu.1 r).2.le⟩, fun i j hij ↦ ?_⟩,
      hUopen, mem_iInter.mpr hx.1, mem_iInter.mpr fun p ↦ hx.2 p.2⟩
    rcases hij.eq_or_lt with rfl | hlt; exacts [le_rfl, (mem_iInter.mp hu.2 ⟨(i, j), hlt⟩).le]

/-- Consecutive-coordinate version of `mem_interior_closedInterior_freudenthalSimplex_iff` in
dimension $d + 1$: $0 < y(r) < 1$ and $y(\pi(k + 1)) < y(\pi(k))$ for all $k$. -/
theorem mem_interior_closedInterior_freudenthalSimplex_succ_iff {d N : ℕ} (hN : 1 ≤ N)
    (b : Fin (d + 1) → ℤ) (π : Equiv.Perm (Fin (d + 1))) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    x ∈ interior (freudenthalSimplex (d + 1) N hN b π).closedInterior ↔
      (∀ r : Fin (d + 1), 0 < (N : ℝ) * x r - (b r : ℝ) ∧ (N : ℝ) * x r - (b r : ℝ) < 1) ∧
        ∀ k : Fin d, (N : ℝ) * x (π k.succ) - (b (π k.succ) : ℝ) <
          (N : ℝ) * x (π k.castSucc) - (b (π k.castSucc) : ℝ) := by
  rw [mem_interior_closedInterior_freudenthalSimplex_iff hN b π x, Fin.strictAnti_iff_succ_lt]

/-- For `IsCubeBaseIndex d N b` and $1 \le N$, `(freudenthalSimplex d N hN b π).closedInterior` is
contained in $[0, 1]^d$. -/
theorem closedInterior_freudenthalSimplex_subset_unitCubeClosed {d N : ℕ} (hN : 1 ≤ N)
    {b : Fin d → ℤ} (hb : IsCubeBaseIndex d N b) (π : Equiv.Perm (Fin d)) :
    (freudenthalSimplex d N hN b π).closedInterior ⊆ unitCubeClosed d := by
  rw [← (freudenthalSimplex d N hN b π).convexHull_eq_closedInterior, freudenthalSimplex_points]
  refine convexHull_min ?_ (convex_unitCubeClosed d); rintro _ ⟨k, rfl⟩
  exact (freudenthalGridPoint_mem_unitCubeClosed_iff hN).mpr
    (forall_isCubeGridIndex_kuhnVertex_iff.mpr hb k)

/-- **Covering theorem**: for $1 \le N$, the $d! \, N^d$ closed Freudenthal–Kuhn simplices cover
the closed unit hypercube $[0, 1]^d$. -/
theorem iUnion_closedInterior_freudenthalSimplex (d N : ℕ) (hN : 1 ≤ N) :
    (⋃ b ∈ cubeBaseFinset d N, ⋃ π : Equiv.Perm (Fin d),
      (freudenthalSimplex d N hN b π).closedInterior) = unitCubeClosed d := by
  refine Subset.antisymm (iUnion₂_subset fun b hb ↦ iUnion_subset fun π ↦
    closedInterior_freudenthalSimplex_subset_unitCubeClosed hN (mem_cubeBaseFinset_iff.mp hb) π)
    fun x hx ↦ ?_
  let b : Fin d → ℤ := fun r ↦ min ⌊(N : ℝ) * x r⌋ ((N : ℤ) - 1)
  have hb : b ∈ cubeBaseFinset d N := mem_cubeBaseFinset_iff.mpr fun r ↦
    ⟨le_min (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (hx r).1)) (by omega),
     lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
  let y : Fin d → ℝ := fun r ↦ (N : ℝ) * x r - (b r : ℝ)
  have hy01 : ∀ r : Fin d, 0 ≤ y r ∧ y r ≤ 1 := fun r ↦ by
    simp only [y, b]
    by_cases htop : ⌊(N : ℝ) * x r⌋ ≤ (N : ℤ) - 1
    · rw [min_eq_left htop]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one ((N : ℝ) * x r)]⟩
    · rw [min_eq_right (le_of_not_ge htop)]
      have hleN : (N : ℝ) * x r ≤ (N : ℝ) := by nlinarith [(hx r).2, Nat.cast_nonneg (α := ℝ) N]
      have hgeN : (N : ℝ) ≤ (N : ℝ) * x r :=
        le_trans (by exact_mod_cast (by omega : (N : ℤ) ≤ ⌊(N : ℝ) * x r⌋)) (Int.floor_le _)
      rw [le_antisymm hleN hgeN]; push_cast; constructor <;> linarith
  let π : Equiv.Perm (Fin d) := Tuple.sort y * Fin.revPerm
  have hanti : Antitone (fun j : Fin d ↦ y (π j)) :=
    fun _ _ hij ↦ (Tuple.monotone_sort y) (Fin.rev_anti hij)
  exact mem_iUnion₂.mpr ⟨b, hb, mem_iUnion.mpr
    ⟨π, (mem_closedInterior_freudenthalSimplex_iff hN b π x).mpr ⟨hy01, hanti⟩⟩⟩

/-- **Disjoint open interiors**: distinct pairs $(b_1, \pi_1) \ne (b_2, \pi_2)$ have disjoint open
simplex interiors. -/
theorem disjoint_interior_closedInterior_freudenthalSimplex {d N : ℕ} (hN : 1 ≤ N)
    {b₁ b₂ : Fin d → ℤ} {π₁ π₂ : Equiv.Perm (Fin d)} (hne : (b₁, π₁) ≠ (b₂, π₂)) :
    Disjoint (interior (freudenthalSimplex d N hN b₁ π₁).closedInterior)
      (interior (freudenthalSimplex d N hN b₂ π₂).closedInterior) := by
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  obtain ⟨h01₁, hanti₁⟩ := (mem_interior_closedInterior_freudenthalSimplex_iff hN b₁ π₁ x).mp hx₁
  obtain ⟨h01₂, hanti₂⟩ := (mem_interior_closedInterior_freudenthalSimplex_iff hN b₂ π₂ x).mp hx₂
  obtain rfl : b₁ = b₂ := by
    ext r; have h1 := h01₁ r; have h2 := h01₂ r
    have hi1 : (-1 : ℤ) < b₁ r - b₂ r := by
      exact_mod_cast (by push_cast; linarith : (-1 : ℝ) < ((b₁ r - b₂ r : ℤ) : ℝ))
    have hi2 : b₁ r - b₂ r < (1 : ℤ) := by
      exact_mod_cast (by push_cast; linarith : ((b₁ r - b₂ r : ℤ) : ℝ) < 1)
    omega
  have hfid : (fun i ↦ π₂.symm (π₁ i)) = id := StrictMono.eq_id fun i j hij ↦ by
    by_contra hnot; have h2 := hanti₂.antitone (not_lt.mp hnot)
    simp only [Equiv.apply_symm_apply] at h2; linarith [hanti₁ hij]
  rw [show π₁ = π₂ from Equiv.ext fun i ↦ (Equiv.symm_apply_eq π₂).mp (congrFun hfid i)]

private lemma ceil_scaled_sub_eq_kuhnVertex {d N : ℕ} (hN : 1 ≤ N)
    {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)} {w : Fin (d + 1) → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∑ k, w k • freudenthalVertex d N b π k = x) {k : Fin (d + 1)} {t : ℝ}
    (ht_lo : (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (k : ℕ) < (j : ℕ)), w j) < t)
    (ht_hi : t < ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (k : ℕ) ≤ (j : ℕ)), w j) :
    (fun r : Fin d ↦ ⌈(N : ℝ) * x r - t⌉) = kuhnVertex b π k := by
  ext r; rw [← hx, scaled_coord_of_barycentric hN hw1 r, kuhnVertex_apply]
  set s := ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (π.symm r : ℕ) < (j : ℕ)), w j
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ hw0 j
  have hs1 : s ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg hw0).trans_eq hw1
  have ht0 : 0 < t := lt_of_le_of_lt (Finset.sum_nonneg fun j _ ↦ hw0 j) ht_lo
  have ht1 : t < 1 := ht_hi.trans_le ((Finset.sum_le_univ_sum_of_nonneg hw0).trans_eq hw1)
  split_ifs with hr
  · have hlt_t : t < s := ht_hi.trans_le <| Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, Nat.lt_of_lt_of_le hr (Finset.mem_filter.mp hj).2⟩) (fun j _ _ ↦ hw0 j)
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  · have hs_lt_t : s < t := (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, Nat.lt_of_le_of_lt (not_lt.mp hr) (Finset.mem_filter.mp hj).2⟩)
      (fun j _ _ ↦ hw0 j)).trans_lt ht_lo
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith

private lemma exists_overlap_index {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw0 : ∀ ℓ, 0 ≤ w ℓ) (hw1 : ∑ ℓ, w ℓ = 1) {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1) :
    ∃ ℓ : Fin (d + 1),
      max a (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (ℓ : ℕ) < (j : ℕ)), w j) <
        min c (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (ℓ : ℕ) ≤ (j : ℕ)), w j) := by
  let u : Fin (d + 2) → ℝ := fun m ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (m : ℕ) ≤ (j : ℕ)), w j
  have hu0 : u 0 = 1 := by simpa [u] using hw1
  have hulast : u (Fin.last (d + 1)) = 0 := by
    simp only [u, Fin.val_last]
    rw [Finset.filter_false_of_mem (fun j _ ↦ not_le_of_gt j.isLt), Finset.sum_empty]
  have hu_succ : ∀ ℓ : Fin (d + 1),
      u ℓ.succ = ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (ℓ : ℕ) < (j : ℕ)), w j :=
    fun ℓ ↦ Finset.sum_congr (by ext j; simp [Fin.val_succ]) (fun _ _ ↦ rfl)
  have hu_le : ∀ ℓ : Fin (d + 1), u ℓ.succ ≤ u ℓ.castSucc := fun ℓ ↦ by
    rw [hu_succ]; exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, Nat.le_of_lt (Finset.mem_filter.mp hj).2⟩) (fun j _ _ ↦ hw0 j)
  let g : Fin (d + 2) → ℝ := fun m ↦ min c (max a (u m))
  have hg0 : g 0 = c := by dsimp only [g]; rw [hu0, max_eq_right (hac.le.trans hc), min_eq_left hc]
  have hglast : g (Fin.last (d + 1)) = a := by
    dsimp only [g]; rw [hulast, max_eq_left ha, min_eq_right hac.le]
  have hex : ∃ ℓ : Fin (d + 1), g ℓ.succ < g ℓ.castSucc := by
    by_contra! hle
    have hsum := Finset.sum_nonpos (s := Finset.univ) fun ℓ _ ↦ sub_nonpos.mpr (hle ℓ)
    rw [fin_tele_sub g, hg0, hglast] at hsum; linarith
  obtain ⟨ℓ, hℓ⟩ := hex; refine ⟨ℓ, ?_⟩; rw [← hu_succ ℓ]
  have h1 : a < u ℓ.castSucc := by
    by_contra hnot; have hle_a := not_lt.mp hnot; dsimp only [g] at hℓ
    rw [max_eq_left hle_a, max_eq_left ((hu_le ℓ).trans hle_a)] at hℓ; exact lt_irrefl _ hℓ
  have h2 : u ℓ.succ < c := by
    by_contra hnot; have hge_c := not_lt.mp hnot; dsimp only [g] at hℓ
    rw [max_eq_right (hac.le.trans hge_c), max_eq_right (hac.le.trans (hge_c.trans (hu_le ℓ))),
      min_eq_left hge_c, min_eq_left (hge_c.trans (hu_le ℓ))] at hℓ; exact lt_irrefl _ hℓ
  have h3 : u ℓ.succ < u ℓ.castSucc :=
    lt_of_le_of_ne (hu_le ℓ) fun heq ↦ by dsimp only [g] at hℓ; rw [heq] at hℓ; exact lt_irrefl _ hℓ
  exact max_lt (lt_min hac h1) (lt_min h2 h3)

private lemma convexHull_sub_range_freudenthalVertex_inter_subset {d N : ℕ} (hN : 1 ≤ N)
    {b₁ b₂ : Fin d → ℤ} {π₁ π₂ : Equiv.Perm (Fin d)} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : S₁ ⊆ Set.range (freudenthalVertex d N b₁ π₁))
    (hS₂ : S₂ ⊆ Set.range (freudenthalVertex d N b₂ π₂)) :
    convexHull ℝ S₁ ∩ convexHull ℝ S₂ ⊆ convexHull ℝ (S₁ ∩ S₂) := by
  classical
  have hexpand : ∀ {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)}
      {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ Set.range (freudenthalVertex d N b π))
      {x : EuclideanSpace ℝ (Fin d)}, x ∈ convexHull ℝ S →
      ∃ w : Fin (d + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
        (∀ k, 0 < w k → freudenthalVertex d N b π k ∈ S) ∧
        ∑ k, w k • freudenthalVertex d N b π k = x := by
    intro b π S hS x hx; rw [convexHull_eq] at hx; obtain ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩ := hx
    let idx : ι → Fin (d + 1) := fun i ↦ if hi : i ∈ t then (hS (hzS i hi)).choose else 0
    have hidx : ∀ i (hi : i ∈ t), freudenthalVertex d N b π (idx i) = z i :=
      fun i hi ↦ by simp only [idx, hi, ↓reduceDIte]; exact (hS (hzS i hi)).choose_spec
    let w' : Fin (d + 1) → ℝ := fun k ↦ ∑ i ∈ t.filter (fun i ↦ idx i = k), w i
    refine ⟨w', fun k ↦ Finset.sum_nonneg fun i hi ↦ hw0 i (Finset.mem_filter.mp hi).1,
      hw1 ▸ Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) w, fun k hk ↦ ?_, ?_⟩
    · obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk.ne'
      obtain ⟨hit, rfl⟩ := Finset.mem_filter.mp hi; rw [hidx i hit]; exact hzS i hit
    · rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]; simp only [w', Finset.sum_smul]
      have hterm : (∑ k : Fin (d + 1), ∑ i ∈ t.filter (fun i ↦ idx i = k),
          w i • freudenthalVertex d N b π k) =
          ∑ k : Fin (d + 1), ∑ i ∈ t.filter (fun i ↦ idx i = k), w i • z i :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ by
          obtain ⟨hit, rfl⟩ := Finset.mem_filter.mp hi; rw [hidx i hit]
      rw [hterm, ← Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have hi1 : idx i = k₁ := (Finset.mem_filter.mp h1).2
        have hi2 : idx i = k₂ := (Finset.mem_filter.mp h2).2
        exact hne (hi1.symm.trans hi2)]
      rw [show Finset.univ.biUnion (fun k ↦ t.filter (fun i ↦ idx i = k)) = t by ext i; simp]
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨w₁, hw₁0, hw₁1, hw₁S, hx₁_eq⟩ := hexpand hS₁ hx₁
  obtain ⟨w₂, hw₂0, hw₂1, hw₂S, hx₂_eq⟩ := hexpand hS₂ hx₂
  have hfilt_le : ∀ ℓ : Fin (d + 1), (Finset.univ.filter fun j : Fin (d + 1) ↦ (ℓ : ℕ) ≤ (j : ℕ)) =
      insert ℓ (Finset.univ.filter fun j : Fin (d + 1) ↦ (ℓ : ℕ) < (j : ℕ)) := fun ℓ ↦ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  have hmem_inter : ∀ k : Fin (d + 1), 0 < w₁ k →
      freudenthalVertex d N b₁ π₁ k ∈ S₁ ∩ S₂ := fun k hk ↦ by
    refine ⟨hw₁S k hk, ?_⟩
    let a := ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (k : ℕ) < (j : ℕ)), w₁ j
    let c := ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (k : ℕ) ≤ (j : ℕ)), w₁ j
    have hc_eq : c = w₁ k + a := by dsimp only [c, a]; rw [hfilt_le k, Finset.sum_insert (by simp)]
    obtain ⟨ℓ, hℓ⟩ := exists_overlap_index hw₂0 hw₂1 (a := a) (c := c)
      (Finset.sum_nonneg fun j _ ↦ hw₁0 j) (by linarith)
      ((Finset.sum_le_univ_sum_of_nonneg hw₁0).trans_eq hw₁1)
    set L := max a (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (ℓ : ℕ) < (j : ℕ)), w₂ j)
    set R := min c (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (ℓ : ℕ) ≤ (j : ℕ)), w₂ j)
    have hLR : L < R := hℓ
    let t := (L + R) / 2
    have htL : L < t := by dsimp only [t]; linarith
    have htR : t < R := by dsimp only [t]; linarith
    have hv₁ := ceil_scaled_sub_eq_kuhnVertex hN hw₁0 hw₁1 hx₁_eq (k := k) (t := t)
      (lt_of_le_of_lt (le_max_left _ _) htL) (lt_of_lt_of_le htR (min_le_left _ _))
    have hv₂ := ceil_scaled_sub_eq_kuhnVertex hN hw₂0 hw₂1 hx₂_eq (k := ℓ) (t := t)
      (lt_of_le_of_lt (le_max_right _ _) htL) (lt_of_lt_of_le htR (min_le_right _ _))
    have hlt_u := lt_of_le_of_lt (le_max_right _ _) (hLR.trans_le (min_le_right _ _))
    rw [hfilt_le ℓ, Finset.sum_insert (by simp)] at hlt_u
    rw [show freudenthalVertex d N b₁ π₁ k = freudenthalVertex d N b₂ π₂ ℓ by
      rw [freudenthalVertex_def, freudenthalVertex_def, ← hv₁, hv₂]]
    exact hw₂S ℓ (by linarith)
  let F : Finset (Fin (d + 1)) := Finset.univ.filter (fun k ↦ 0 < w₁ k)
  have hF0 : ∀ k, k ∉ F → w₁ k = 0 := fun k hk ↦
    le_antisymm (not_lt.mp (by simpa [F] using hk)) (hw₁0 k)
  have hF_sum : ∑ k ∈ F, w₁ k = 1 :=
    (Finset.sum_subset (Finset.subset_univ F) fun k _ hk ↦ hF0 k hk).trans hw₁1
  have hF_x : ∑ k ∈ F, w₁ k • freudenthalVertex d N b₁ π₁ k = x :=
    (Finset.sum_subset (Finset.subset_univ F) fun k _ hk ↦ by rw [hF0 k hk, zero_smul]).trans hx₁_eq
  rw [convexHull_eq]
  exact ⟨Fin (d + 1), F, w₁, freudenthalVertex d N b₁ π₁,
    fun k hk ↦ (Finset.mem_filter.mp hk).2.le, hF_sum,
    fun k hk ↦ hmem_inter k (Finset.mem_filter.mp hk).2,
    (Finset.centerMass_eq_of_sum_1 _ _ hF_sum).trans hF_x⟩

/-- **Exact face conformity**: the intersection of the closed interiors of any two Freudenthal–Kuhn
simplices equals the convex hull of their shared vertices. -/
theorem closedInterior_freudenthalSimplex_inter_eq {d N : ℕ} (hN : 1 ≤ N)
    (b₁ b₂ : Fin d → ℤ) (π₁ π₂ : Equiv.Perm (Fin d)) :
    (freudenthalSimplex d N hN b₁ π₁).closedInterior ∩
      (freudenthalSimplex d N hN b₂ π₂).closedInterior =
      convexHull ℝ
        (Set.range (freudenthalVertex d N b₁ π₁) ∩ Set.range (freudenthalVertex d N b₂ π₂)) := by
  rw [← (freudenthalSimplex d N hN b₁ π₁).convexHull_eq_closedInterior,
    ← (freudenthalSimplex d N hN b₂ π₂).convexHull_eq_closedInterior,
    freudenthalSimplex_points, freudenthalSimplex_points]
  exact Subset.antisymm
    (convexHull_sub_range_freudenthalVertex_inter_subset hN Subset.rfl Subset.rfl)
    (subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))

end BarycentricAndConformity

/-! ### 4. Canonical `Geometry.SimplicialComplex` and Mesh Invariants -/

section SimplicialComplexAndInvariants

/-- The canonical `Geometry.SimplicialComplex` in `EuclideanSpace ℝ (Fin d)` of the uniform
Freudenthal–Kuhn triangulation of $[0, 1]^d$ at resolution $1 \le N$. -/
noncomputable def freudenthalSimplicialComplex (d N : ℕ) (hN : 1 ≤ N) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)) where
  faces := {s : Finset (EuclideanSpace ℝ (Fin d)) |
    s.Nonempty ∧ ∃ b ∈ cubeBaseFinset d N, ∃ π : Equiv.Perm (Fin d),
      (s : Set (EuclideanSpace ℝ (Fin d))) ⊆ Set.range (freudenthalVertex d N b π)}
  isRelLowerSet_faces := by
    rintro s ⟨hne, b, hb, π, hsub⟩
    exact ⟨hne, fun t hts htne ↦ ⟨htne, b, hb, π, (Finset.coe_subset.mpr hts).trans hsub⟩⟩
  indep := by
    rintro s ⟨_, b, _, π, hsub⟩
    let g : s → Fin (d + 1) := fun x ↦ (hsub x.2).choose
    have hg : ∀ x : s, freudenthalVertex d N b π (g x) = x.1 := fun x ↦ (hsub x.2).choose_spec
    have hginj : Function.Injective g := fun x y hxy ↦ Subtype.ext (by rw [← hg x, ← hg y, hxy])
    simpa [Function.comp_def, hg] using
      (affineIndependent_freudenthalVertex hN b π).comp_embedding ⟨g, hginj⟩
  inter_subset_convexHull := by
    rintro s t ⟨_, b₁, _, π₁, hs⟩ ⟨_, b₂, _, π₂, ht⟩
    simpa [Finset.coe_inter] using convexHull_sub_range_freudenthalVertex_inter_subset hN hs ht

/-- Membership characterization for faces of `freudenthalSimplicialComplex d N hN`. -/
@[simp, grind =] theorem mem_faces_freudenthalSimplicialComplex_iff {d N : ℕ} (hN : 1 ≤ N)
    {s : Finset (EuclideanSpace ℝ (Fin d))} :
    s ∈ (freudenthalSimplicialComplex d N hN).faces ↔
      s.Nonempty ∧ ∃ b ∈ cubeBaseFinset d N, ∃ π : Equiv.Perm (Fin d),
        (s : Set (EuclideanSpace ℝ (Fin d))) ⊆ Set.range (freudenthalVertex d N b π) := Iff.rfl

private noncomputable def freudenthalFacetFinset (d N : ℕ) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical exact Finset.univ.image (freudenthalVertex d N b π)

private lemma coe_freudenthalFacetFinset (d N : ℕ) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    (freudenthalFacetFinset d N b π : Set (EuclideanSpace ℝ (Fin d))) =
      Set.range (freudenthalVertex d N b π) := by classical simp [freudenthalFacetFinset]

private lemma card_freudenthalFacetFinset {d N : ℕ} (hN : 1 ≤ N) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) : (freudenthalFacetFinset d N b π).card = d + 1 := by
  classical
  rw [freudenthalFacetFinset, Finset.card_image_of_injective _ (freudenthalVertex_injective hN b π),
    Finset.card_fin]

private lemma freudenthalFacetFinset_mem_faces {d N : ℕ} (hN : 1 ≤ N) {b : Fin d → ℤ}
    (hb : b ∈ cubeBaseFinset d N) (π : Equiv.Perm (Fin d)) :
    freudenthalFacetFinset d N b π ∈ (freudenthalSimplicialComplex d N hN).faces := by
  rw [mem_faces_freudenthalSimplicialComplex_iff]
  exact ⟨Finset.card_pos.mp (by rw [card_freudenthalFacetFinset hN]; omega), b, hb, π,
    (coe_freudenthalFacetFinset d N b π).le⟩

/-- `freudenthalSimplicialComplex d N hN` has finitely many faces. -/
theorem finite_faces_freudenthalSimplicialComplex (d N : ℕ) (hN : 1 ≤ N) :
    (freudenthalSimplicialComplex d N hN).faces.Finite := by
  classical
  refine ((cubeGridFinset d N).image (freudenthalGridPoint d N)).powerset.finite_toSet.subset
    fun s hs ↦ Finset.mem_powerset.mpr fun x hx ↦ ?_
  obtain ⟨_, b, hb, π, hsub⟩ := (mem_faces_freudenthalSimplicialComplex_iff hN).mp hs
  obtain ⟨k, rfl⟩ := hsub hx
  exact Finset.mem_image.mpr ⟨kuhnVertex b π k, mem_cubeGridFinset_iff.mpr
    (forall_isCubeGridIndex_kuhnVertex_iff.mpr (mem_cubeBaseFinset_iff.mp hb) k), rfl⟩

/-- The underlying polyhedron `(freudenthalSimplicialComplex d N hN).space` equals $[0, 1]^d$. -/
@[simp] theorem space_freudenthalSimplicialComplex (d N : ℕ) (hN : 1 ≤ N) :
    (freudenthalSimplicialComplex d N hN).space = unitCubeClosed d := by
  apply Subset.antisymm
  · rw [Geometry.SimplicialComplex.space]; refine iUnion₂_subset fun s hs ↦ ?_
    obtain ⟨_, b, hb, π, hsub⟩ := (mem_faces_freudenthalSimplicialComplex_iff hN).mp hs
    exact (convexHull_mono hsub).trans <| by
      rw [← freudenthalSimplex_points d N hN b π,
        (freudenthalSimplex d N hN b π).convexHull_eq_closedInterior]
      exact closedInterior_freudenthalSimplex_subset_unitCubeClosed hN
        (mem_cubeBaseFinset_iff.mp hb) π
  · rw [← iUnion_closedInterior_freudenthalSimplex d N hN]
    refine iUnion₂_subset fun b hb ↦ iUnion_subset fun π ↦ ?_
    rw [← (freudenthalSimplex d N hN b π).convexHull_eq_closedInterior, freudenthalSimplex_points,
      ← coe_freudenthalFacetFinset]
    exact Geometry.SimplicialComplex.convexHull_subset_space
      (freudenthalFacetFinset_mem_faces hN hb π)

/-- The vertex set of `freudenthalSimplicialComplex d N hN` is the uniform lattice
$\{z / N : z \in \{0, \dots, N\}^d\}$. -/
theorem vertices_freudenthalSimplicialComplex (d N : ℕ) (hN : 1 ≤ N) :
    (freudenthalSimplicialComplex d N hN).vertices =
      freudenthalGridPoint d N '' (cubeGridFinset d N : Set (Fin d → ℤ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x; rw [Geometry.SimplicialComplex.mem_vertices, mem_faces_freudenthalSimplicialComplex_iff]
  constructor
  · rintro ⟨_, b, hb, π, hsub⟩
    obtain ⟨k, hk⟩ := hsub (by simp : x ∈ ({x} : Finset (EuclideanSpace ℝ (Fin d))))
    exact ⟨kuhnVertex b π k, mem_cubeGridFinset_iff.mpr
      (forall_isCubeGridIndex_kuhnVertex_iff.mpr (mem_cubeBaseFinset_iff.mp hb) k), hk⟩
  · rintro ⟨z, hz, rfl⟩
    have hmem : freudenthalGridPoint d N z ∈ unitCubeClosed d :=
      (freudenthalGridPoint_mem_unitCubeClosed_iff hN).mpr (mem_cubeGridFinset_iff.mp hz)
    rw [← iUnion_closedInterior_freudenthalSimplex d N hN] at hmem
    obtain ⟨b, hb, hmem⟩ := mem_iUnion₂.mp hmem
    obtain ⟨π, hx_cl⟩ := mem_iUnion.mp hmem
    obtain ⟨w, hw0, hw1, hx_eq⟩ := (mem_closedInterior_freudenthalSimplex_bary_iff hN).mp hx_cl
    obtain ⟨k, _, hwk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
    have hk : 0 < w k := lt_of_le_of_ne (hw0 k) hwk_ne.symm
    let a := ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (k : ℕ) < (j : ℕ)), w j
    let c := ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (k : ℕ) ≤ (j : ℕ)), w j
    have hc_eq : c = w k + a := by
      have hfilt : (Finset.univ.filter fun j : Fin (d + 1) ↦ (k : ℕ) ≤ (j : ℕ)) =
          insert k (Finset.univ.filter fun j : Fin (d + 1) ↦ (k : ℕ) < (j : ℕ)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      dsimp only [c, a]; rw [hfilt, Finset.sum_insert (by simp)]
    let t := (a + c) / 2
    have ha0 : 0 ≤ a := Finset.sum_nonneg fun j _ ↦ hw0 j
    have hc1 : c ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg hw0).trans_eq hw1
    have hkv := ceil_scaled_sub_eq_kuhnVertex hN hw0 hw1 hx_eq (k := k) (t := t)
      (by dsimp only [t]; linarith) (by dsimp only [t]; linarith)
    have hkz : kuhnVertex b π k = z := by
      rw [← hkv]; ext r; rw [freudenthalGridPoint_apply, mul_div_cancel₀ _ hN0, Int.ceil_eq_iff]
      dsimp only [t]; constructor <;> linarith
    refine ⟨Finset.singleton_nonempty _, b, hb, π, ?_⟩
    rw [Finset.coe_singleton, singleton_subset_iff]
    exact ⟨k, by rw [freudenthalVertex_def, hkz]⟩

/-- The number of vertices of `freudenthalSimplicialComplex d N hN` is $(N + 1)^d$. -/
@[simp] theorem ncard_vertices_freudenthalSimplicialComplex (d N : ℕ) (hN : 1 ≤ N) :
    (freudenthalSimplicialComplex d N hN).vertices.ncard = (N + 1) ^ d := by
  rw [vertices_freudenthalSimplicialComplex,
    Set.ncard_image_of_injective _ (freudenthalGridPoint_injective hN),
    Set.ncard_coe_finset, card_cubeGridFinset]

/-- Membership characterization of the facets (maximal faces) of
`freudenthalSimplicialComplex d N hN`. -/
@[simp, grind =] theorem mem_facets_freudenthalSimplicialComplex_iff {d N : ℕ} (hN : 1 ≤ N)
    {s : Finset (EuclideanSpace ℝ (Fin d))} :
    s ∈ (freudenthalSimplicialComplex d N hN).facets ↔
      ∃ b ∈ cubeBaseFinset d N, ∃ π : Equiv.Perm (Fin d),
        (s : Set (EuclideanSpace ℝ (Fin d))) = Set.range (freudenthalVertex d N b π) := by
  rw [Geometry.SimplicialComplex.mem_facets, mem_faces_freudenthalSimplicialComplex_iff]
  constructor
  · rintro ⟨⟨_, b, hb, π, hsub⟩, hmax⟩
    have heq := hmax _ (freudenthalFacetFinset_mem_faces hN hb π)
      (Finset.coe_subset.mp (by rwa [coe_freudenthalFacetFinset]))
    exact ⟨b, hb, π, by rw [heq, coe_freudenthalFacetFinset]⟩
  · rintro ⟨b, hb, π, hs_eq⟩
    obtain rfl : s = freudenthalFacetFinset d N b π :=
      Finset.coe_injective (hs_eq.trans (coe_freudenthalFacetFinset d N b π).symm)
    refine ⟨(mem_faces_freudenthalSimplicialComplex_iff hN).mp
      (freudenthalFacetFinset_mem_faces hN hb π), fun t ht hst ↦ ?_⟩
    obtain ⟨_, b', _, π', hsub'⟩ := (mem_faces_freudenthalSimplicialComplex_iff hN).mp ht
    have hsub_fin : t ⊆ freudenthalFacetFinset d N b' π' :=
      Finset.coe_subset.mp (by rwa [coe_freudenthalFacetFinset])
    exact Finset.eq_of_subset_of_card_le hst ((Finset.card_le_card hsub_fin).trans_eq
      ((card_freudenthalFacetFinset hN b' π').trans (card_freudenthalFacetFinset hN b π).symm))

/-- Explicit set description of `(freudenthalSimplicialComplex d N hN).facets` as the
$(d + 1)$-point vertex sets `Set.range (freudenthalVertex d N b π)`. -/
theorem facets_freudenthalSimplicialComplex (d N : ℕ) (hN : 1 ≤ N) :
    (freudenthalSimplicialComplex d N hN).facets = {s : Finset (EuclideanSpace ℝ (Fin d)) |
      ∃ b ∈ cubeBaseFinset d N, ∃ π : Equiv.Perm (Fin d),
        (s : Set (EuclideanSpace ℝ (Fin d))) = Set.range (freudenthalVertex d N b π)} := by
  ext s; exact mem_facets_freudenthalSimplicialComplex_iff hN

/-- The number of facets ($d$-simplices) of `freudenthalSimplicialComplex d N hN` is $d! \, N^d$. -/
@[simp] theorem ncard_facets_freudenthalSimplicialComplex (d N : ℕ) (hN : 1 ≤ N) :
    (freudenthalSimplicialComplex d N hN).facets.ncard = d.factorial * N ^ d := by
  let F : (Fin d → ℤ) × Equiv.Perm (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ freudenthalFacetFinset d N p.1 p.2
  have hFinj : Function.Injective F := by
    rintro ⟨b₁, π₁⟩ ⟨b₂, π₂⟩ h
    have hcoe := congrArg
      (fun s : Finset (EuclideanSpace ℝ (Fin d)) ↦ (s : Set (EuclideanSpace ℝ (Fin d)))) h
    simp only [F, coe_freudenthalFacetFinset, freudenthalVertex_range_eq_iff hN] at hcoe
    exact Prod.ext hcoe.1 hcoe.2
  let idxFinset : Finset ((Fin d → ℤ) × Equiv.Perm (Fin d)) := cubeBaseFinset d N ×ˢ Finset.univ
  have hfacets : (freudenthalSimplicialComplex d N hN).facets =
      F '' (idxFinset : Set ((Fin d → ℤ) × Equiv.Perm (Fin d))) := by
    ext s; rw [mem_facets_freudenthalSimplicialComplex_iff hN]
    simp only [mem_image, Finset.mem_coe, idxFinset, Finset.mem_product, Finset.mem_univ, and_true,
      Prod.exists, F]
    exact ⟨fun ⟨b, hb, π, hs⟩ ↦ ⟨b, π, hb,
        Finset.coe_injective ((coe_freudenthalFacetFinset d N b π).trans hs.symm)⟩,
      fun ⟨b, π, hb, hs_eq⟩ ↦ ⟨b, hb, π, hs_eq ▸ coe_freudenthalFacetFinset d N b π⟩⟩
  rw [hfacets, Set.ncard_image_of_injective _ hFinj, Set.ncard_coe_finset, Finset.card_product,
    card_cubeBaseFinset, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, mul_comm]

/-- In dimension $d = 2$, the Freudenthal–Kuhn triangulation has $2 N^2$ triangular facets. -/
theorem ncard_facets_freudenthalSimplicialComplex_two (N : ℕ) (hN : 1 ≤ N) :
    (freudenthalSimplicialComplex 2 N hN).facets.ncard = 2 * N ^ 2 := by
  rw [ncard_facets_freudenthalSimplicialComplex]; rfl

/-- In dimension $d = 3$, the Freudenthal–Kuhn triangulation has $6 N^3$ tetrahedral facets. -/
theorem ncard_facets_freudenthalSimplicialComplex_three (N : ℕ) (hN : 1 ≤ N) :
    (freudenthalSimplicialComplex 3 N hN).facets.ncard = 6 * N ^ 3 := by
  rw [ncard_facets_freudenthalSimplicialComplex]; rfl

/-- Euclidean distance between $v_0(b, \pi)$ and $v_d(b, \pi)$ equals $\sqrt{d} / N$ for
$1 \le N$. -/
theorem dist_freudenthalVertex_zero_last {d N : ℕ} (hN : 1 ≤ N) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) :
    dist (freudenthalVertex d N b π 0) (freudenthalVertex d N b π (Fin.last d)) =
      Real.sqrt (d : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hterm : ∀ r : Fin d,
      ‖(freudenthalVertex d N b π 0 - freudenthalVertex d N b π (Fin.last d)) r‖ ^ 2 =
        1 / (N : ℝ) ^ 2 := fun r ↦ by
    rw [PiLp.sub_apply, freudenthalVertex_zero, freudenthalVertex_last, freudenthalGridPoint_apply,
      freudenthalGridPoint_apply, Real.norm_eq_abs, sq_abs]
    push_cast; field_simp [hNpos.ne']; ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq hNpos.le]

/-- Every Freudenthal–Kuhn $d$-simplex at resolution $1 \le N$ has exact Euclidean diameter
$\sqrt{d} / N$, achieved along the main subcube diagonal $[v_0(b, \pi), v_d(b, \pi)]$. -/
@[simp] theorem diam_closedInterior_freudenthalSimplex {d N : ℕ} (hN : 1 ≤ N)
    (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    Metric.diam (freudenthalSimplex d N hN b π).closedInterior = Real.sqrt (d : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (div_nonneg (Real.sqrt_nonneg _) hNpos.le)
    fun x hx y hy ↦ ?_) ?_
  · have hx01 := ((mem_closedInterior_freudenthalSimplex_iff hN b π x).mp hx).1
    have hy01 := ((mem_closedInterior_freudenthalSimplex_iff hN b π y).mp hy).1
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ r : Fin d, ‖(x - y) r‖ ^ 2 ≤ (d : ℝ) / (N : ℝ) ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 / (N : ℝ)) ^ 2) fun r _ ↦ ?_).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      have hxr := hx01 r; have hyr := hy01 r
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by rw [neg_div', div_le_iff₀ hNpos]; linarith, (le_div_iff₀ hNpos).mpr (by linarith)⟩) 2
    exact (Real.sqrt_le_sqrt hsum).trans_eq
      (by rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq hNpos.le])
  · rw [← dist_freudenthalVertex_zero_last hN b π]
    exact Metric.dist_le_diam_of_mem
      (freudenthalSimplex d N hN b π).isCompact_closedInterior.isBounded
      ((freudenthalSimplex d N hN b π).point_mem_closedInterior 0)
      ((freudenthalSimplex d N hN b π).point_mem_closedInterior (Fin.last d))

/-- The Euclidean cell diameter $\sqrt{d} / (n + 1)$ of Freudenthal–Kuhn simplices converges to $0$
as the mesh resolution $n + 1 \to \infty$. -/
theorem tendsto_diam_freudenthalSimplex_zero (d : ℕ)
    (b : ℕ → Fin d → ℤ) (π : ℕ → Equiv.Perm (Fin d)) :
    Tendsto (fun n : ℕ ↦ Metric.diam
      (freudenthalSimplex d (n + 1) (Nat.le_add_left 1 n) (b n) (π n)).closedInterior)
      atTop (nhds 0) := by
  have hfun : (fun n : ℕ ↦ Metric.diam
      (freudenthalSimplex d (n + 1) (Nat.le_add_left 1 n) (b n) (π n)).closedInterior) =
      fun n : ℕ ↦ Real.sqrt (d : ℝ) * (1 / ((n : ℝ) + 1)) := funext fun n ↦ by
    rw [diam_closedInterior_freudenthalSimplex, Nat.cast_add, Nat.cast_one]; ring
  rw [hfun, show (0 : ℝ) = Real.sqrt (d : ℝ) * 0 by ring]
  exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat

/-- Coordinate-permutation linear isometry `LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π` sends the
$k$-th vertex of the reference Kuhn simplex $(0, 1)$ to the $k$-th vertex of $(0, \pi)$. -/
@[simp] theorem piLpCongrLeft_freudenthalVertex_zero (d N : ℕ) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π (freudenthalVertex d N 0 1 k) =
      freudenthalVertex d N 0 π k := by
  ext r; simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    freudenthalVertex_apply, Pi.zero_apply, Int.cast_zero, zero_add]; rfl

/-- Euclidean affine isometry $x \mapsto b / N + \pi_* x$ mapping the reference simplex $(0, 1)$
isometrically onto the subcube simplex $(b, \pi)$ in $[b, b + \mathbf{1}]^d / N$. -/
noncomputable def freudenthalSubcubeIsometry (d N : ℕ) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (freudenthalGridPoint d N b))

/-- Definitional expansion of `freudenthalSubcubeIsometry`. -/
theorem freudenthalSubcubeIsometry_def (d N : ℕ) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    freudenthalSubcubeIsometry d N b π =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d))
          (freudenthalGridPoint d N b)) := rfl

/-- Coordinate evaluation of `freudenthalSubcubeIsometry`. -/
@[simp, grind =] theorem freudenthalSubcubeIsometry_apply (d N : ℕ) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    freudenthalSubcubeIsometry d N b π x r = freudenthalGridPoint d N b r + x (π.symm r) := by
  simp [freudenthalSubcubeIsometry_def, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply]

/-- Inverse coordinate evaluation of `freudenthalSubcubeIsometry`. -/
@[simp, grind =] theorem freudenthalSubcubeIsometry_symm_apply (d N : ℕ) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) (y : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    (freudenthalSubcubeIsometry d N b π).symm y r =
      y (π r) - freudenthalGridPoint d N b (π r) := by
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u (π r))
    ((freudenthalSubcubeIsometry d N b π).apply_symm_apply y)
  simp only [freudenthalSubcubeIsometry_apply, Equiv.symm_apply_apply] at h; linarith

/-- Identity specialization `freudenthalSubcubeIsometry d N 0 1 = refl`. -/
@[simp] theorem freudenthalSubcubeIsometry_zero_one (d N : ℕ) :
    freudenthalSubcubeIsometry d N 0 1 = AffineIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext x r; simp; rfl

/-- Composition of origin coordinate-permutation isometry with `freudenthalSubcubeIsometry`. -/
theorem freudenthalSubcubeIsometry_zero_trans (d N : ℕ) (b : Fin d → ℤ)
    (π₁ π₂ : Equiv.Perm (Fin d)) :
    (freudenthalSubcubeIsometry d N 0 π₁).trans (freudenthalSubcubeIsometry d N b π₂) =
      freudenthalSubcubeIsometry d N b (π₂ * π₁) := by
  ext x r; simp [Equiv.Perm.mul_def]

/-- `freudenthalSubcubeIsometry d N b π` sends each vertex of $(0, 1)$ to $(b, \pi)$. -/
@[simp] theorem freudenthalSubcubeIsometry_freudenthalVertex (d N : ℕ) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    freudenthalSubcubeIsometry d N b π (freudenthalVertex d N 0 1 k) =
      freudenthalVertex d N b π k := by
  ext r; simp only [freudenthalSubcubeIsometry_apply, freudenthalGridPoint_apply,
    freudenthalVertex_apply, Pi.zero_apply, Int.cast_zero, zero_add, add_div]; rfl

/-- Every Freudenthal–Kuhn simplex `(freudenthalSimplex d N hN b π)` is the pushforward of the
reference simplex `(0, 1)` under `freudenthalSubcubeIsometry d N b π`. -/
@[simp] theorem map_freudenthalSubcubeIsometry_freudenthalSimplex {d N : ℕ} (hN : 1 ≤ N)
    (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    (freudenthalSimplex d N hN 0 1).map
      (freudenthalSubcubeIsometry d N b π).toAffineEquiv.toAffineMap
      (freudenthalSubcubeIsometry d N b π).injective = freudenthalSimplex d N hN b π :=
  Affine.Simplex.ext fun k ↦ freudenthalSubcubeIsometry_freudenthalVertex d N b π k

/-- Every closed Freudenthal–Kuhn cell `(freudenthalSimplex d N hN b π).closedInterior` is the
isometric image of `(freudenthalSimplex d N hN 0 1).closedInterior` under
`freudenthalSubcubeIsometry d N b π`. -/
@[simp] theorem image_freudenthalSubcubeIsometry_closedInterior {d N : ℕ} (hN : 1 ≤ N)
    (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    (freudenthalSubcubeIsometry d N b π) '' (freudenthalSimplex d N hN 0 1).closedInterior =
      (freudenthalSimplex d N hN b π).closedInterior := by
  have h := (freudenthalSimplex d N hN 0 1).closedInterior_map
    (f := (freudenthalSubcubeIsometry d N b π).toAffineEquiv.toAffineMap)
    (freudenthalSubcubeIsometry d N b π).injective
  rw [map_freudenthalSubcubeIsometry_freudenthalSimplex] at h; exact h.symm

/-- **Dyadic mesh refinement nesting ($N \mapsto 2 N$)**: every closed Freudenthal–Kuhn simplex at
resolution $2 N$ ($b \in \mathcal{B}_{d, 2 N}$, $\pi \in \mathfrak{S}_d$) is contained in a coarse
Freudenthal–Kuhn simplex at resolution $N$ with base index $b'_r = b_r / 2 \in \mathcal{B}_{d, N}$.
-/
theorem exists_dyadic_parent_freudenthalSimplex {d N : ℕ} (hN : 1 ≤ N)
    {b : Fin d → ℤ} (hb : b ∈ cubeBaseFinset d (2 * N)) (π : Equiv.Perm (Fin d)) :
    let h2N : 1 ≤ 2 * N := by omega
    ∃ b' ∈ cubeBaseFinset d N, ∃ π' : Equiv.Perm (Fin d),
      (freudenthalSimplex d (2 * N) h2N b π).closedInterior ⊆
        (freudenthalSimplex d N hN b' π').closedInterior := by
  intro h2N
  let b' : Fin d → ℤ := fun r ↦ b r / 2
  let η : Fin d → ℤ := fun r ↦ b r % 2
  have hdivmod : ∀ r : Fin d, b r = 2 * b' r + η r ∧ (0 ≤ η r ∧ η r ≤ 1) := fun r ↦ by
    dsimp only [b', η]; omega
  have hb' : b' ∈ cubeBaseFinset d N := by
    rw [mem_cubeBaseFinset_iff] at hb ⊢; intro r
    obtain ⟨hlo, hhi⟩ := hb r; obtain ⟨hbr, hη0, hη1⟩ := hdivmod r
    push_cast at hhi; constructor <;> omega
  let key : Fin d → ℤ := fun r ↦ -(((d : ℤ) + 1) * η r + ((d : ℤ) - (π.symm r : ℕ)))
  let π' : Equiv.Perm (Fin d) := Tuple.sort key
  refine ⟨b', hb', π', fun x hx ↦ ?_⟩
  rw [mem_closedInterior_freudenthalSimplex_iff] at hx ⊢
  obtain ⟨hx01, hx_anti⟩ := hx
  have hy_rel : ∀ r : Fin d, (N : ℝ) * x r - (b' r : ℝ) =
      ((2 * N : ℕ) * x r - (b r : ℝ) + (η r : ℝ)) / 2 := fun r ↦ by
    have hbr : (b r : ℝ) = 2 * (b' r : ℝ) + (η r : ℝ) := by exact_mod_cast (hdivmod r).1
    push_cast; rw [hbr]; ring
  refine ⟨fun r ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := hx01 r; obtain ⟨_, hη0, hη1⟩ := hdivmod r
    have hη0' : (0 : ℝ) ≤ (η r : ℝ) := by exact_mod_cast hη0
    have hη1' : (η r : ℝ) ≤ 1 := by exact_mod_cast hη1
    rw [hy_rel r]; constructor <;> linarith
  · have hmono : key (π' i) ≤ key (π' j) := Tuple.monotone_sort key hij
    dsimp only [key] at hmono ⊢
    have hlt_i := (π.symm (π' i)).isLt
    have hlt_j := (π.symm (π' j)).isLt
    obtain ⟨_, hηi0, hηi1⟩ := hdivmod (π' i)
    obtain ⟨_, hηj0, hηj1⟩ := hdivmod (π' j)
    rw [hy_rel (π' j), hy_rel (π' i)]
    by_cases hη_eq : η (π' i) = η (π' j)
    · rw [hη_eq] at hmono ⊢
      have hidx : π.symm (π' i) ≤ π.symm (π' j) := by
        change (π.symm (π' i) : ℕ) ≤ (π.symm (π' j) : ℕ); omega
      have hy_le := hx_anti hidx
      dsimp only at hy_le
      simp only [Equiv.apply_symm_apply] at hy_le
      linarith
    · have hη_gt : η (π' j) < η (π' i) := by
        by_contra hle
        have hi0 : η (π' i) = 0 := by omega
        have hj1 : η (π' j) = 1 := by omega
        rw [hi0, hj1] at hmono; omega
      have hηj_zero : (η (π' j) : ℝ) = 0 := by exact_mod_cast (show η (π' j) = 0 by omega)
      have hηi_one : (η (π' i) : ℝ) = 1 := by exact_mod_cast (show η (π' i) = 1 by omega)
      have h1 := (hx01 (π' j)).2; have h0 := (hx01 (π' i)).1
      rw [hηj_zero, hηi_one]; linarith

end SimplicialComplexAndInvariants

end FiniteElement
