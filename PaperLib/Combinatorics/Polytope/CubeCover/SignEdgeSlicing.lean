module

public import PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane
public import PaperLib.Combinatorics.SignCube

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Slicing of the Sign Hypercube

Intrinsic Euclidean and affine-geometric theory of edge slicing for the sign hypercube
$\{\pm 1\}^\iota \subseteq \mathbb{R}^\iota$:

1. **Euclidean sign-cube vertices, coordinate flips, and edges (`PaperLib.SignCube`)**:
   `PaperLib.SignCube.euclidVertex` embeds `ι → Bool` into `EuclideanSpace ℝ ι` via `true ↦ 1`,
   `false ↦ -1`, with vertex set `PaperLib.SignCube.hypercubeVertices`, coordinate reflections
   `PaperLib.SignCube.flipCoord`, and hypercube edge relation `PaperLib.SignCube.IsHypercubeEdge`.
2. **Edge slicing on $\{\pm 1\}^\iota$ and affine equivalence with $\{0, 1\}^\iota$**:
   `PaperLib.SignCube.SlicesEdge` and `PaperLib.SignCube.SlicesAllEdges`, together with the
   explicit affine equivalence `PaperLib.SignCube.toBooleanCubeEquiv` sending
   $y \mapsto \frac{1}{2}(y + \bar{1})$ and $x \mapsto 2x - \bar{1}$, transporting edge slicing
   between $\{\pm 1\}^\iota$ and $\{0, 1\}^\iota$
   (`PaperLib.SignCube.slicesAllEdges_iff_booleanCube`), yielding the coordinate-hyperplane
   construction `PaperLib.SignCube.exists_slicesAllEdges_card_eq` of size $|\iota|$, the
   nonemptiness lower bound `PaperLib.SignCube.one_le_card_of_slicesAllEdges`, and the $2$-face
   parity obstruction `PaperLib.SignCube.two_le_card_of_slicesAllEdges` for $|\iota| \ge 2$.
3. **Edge-slicing number $H(n)$ and unit-normal representation**:
   `PaperLib.SignCube.edgeSlicingNumber` ($H(n)$), upper bound
   `PaperLib.SignCube.edgeSlicingNumber_le` ($H(n) \le n$), attainment
   `PaperLib.SignCube.exists_slicesAllEdges_card_eq_edgeSlicingNumber`, exact small values
   `PaperLib.SignCube.edgeSlicingNumber_zero`, `PaperLib.SignCube.edgeSlicingNumber_one`,
   `PaperLib.SignCube.edgeSlicingNumber_two_eq_two`, general lower bound
   `PaperLib.SignCube.two_le_edgeSlicingNumber` for $n \ge 2$, and the unit-normal representation
   `PaperLib.SignCube.exists_unitNormal_slicesAllEdges_of_slicesAllEdges` (alongside its converse
   `PaperLib.SignCube.slicesAllEdges_of_unitNormal` and concrete `Fin 2` witnesses).

## Main declarations

- `PaperLib.SignCube.euclidVertex`, `PaperLib.SignCube.hypercubeVertices`,
  `PaperLib.SignCube.flipCoord`, `PaperLib.SignCube.IsHypercubeEdge`: Euclidean $\{\pm 1\}^\iota$
  vertices, coordinate reflections, and edges.
- `PaperLib.SignCube.SlicesEdge`, `PaperLib.SignCube.SlicesAllEdges`,
  `PaperLib.SignCube.slicesEdge_innerEqHyperplane_iff`: edge slicing by affine hyperplanes and
  strict sign-change criterion.
- `PaperLib.SignCube.toBooleanCubeEquiv`, `PaperLib.SignCube.toBooleanCubeSubspaceEquiv`,
  `PaperLib.SignCube.slicesAllEdges_iff_booleanCube`,
  `PaperLib.SignCube.exists_slicesAllEdges_card_eq`,
  `PaperLib.SignCube.one_le_card_of_slicesAllEdges`,
  `PaperLib.SignCube.two_le_card_of_slicesAllEdges`: affine equivalence between $\{\pm 1\}^\iota$
  and $\{0, 1\}^\iota$ edge-slicing families and cardinality bounds.
- `PaperLib.SignCube.edgeSlicingNumber`, `PaperLib.SignCube.edgeSlicingNumber_le`,
  `PaperLib.SignCube.le_card_of_slicesAllEdges`,
  `PaperLib.SignCube.exists_slicesAllEdges_card_eq_edgeSlicingNumber`,
  `PaperLib.SignCube.edgeSlicingNumber_zero`, `PaperLib.SignCube.edgeSlicingNumber_one`,
  `PaperLib.SignCube.two_le_edgeSlicingNumber`, `PaperLib.SignCube.edgeSlicingNumber_two_eq_two`:
  edge-slicing number $H(n)$ and exact small-dimension values.
- `PaperLib.SignCube.exists_unitNormal_slicesAllEdges_of_slicesAllEdges`,
  `PaperLib.SignCube.slicesAllEdges_of_unitNormal`,
  `PaperLib.SignCube.exists_slicesAllEdges_fin_two`,
  `PaperLib.SignCube.exists_not_slicesAllEdges_fin_two`: unit-normal representation of
  edge-slicing families and concrete `Fin 2` witnesses.
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.SignCube

open PaperLib.AffineSubspace
open _root_.SignCube

/-! ### 1. Euclidean Vertices, Coordinate Flips, and Edges of $\{\pm 1\}^\iota$ -/

section EuclideanVertices

variable {ι : Type*}

/-- Canonical embedding of sign configurations `x : ι → Bool` into `EuclideanSpace ℝ ι`,
sending `true` to `1` and `false` to `-1`. -/
@[expose] def euclidVertex (x : ι → Bool) : EuclideanSpace ℝ ι := WithLp.toLp 2 (vertex x)

/-- Definitional unfolding of `PaperLib.SignCube.euclidVertex`. -/
lemma euclidVertex_def (x : ι → Bool) :
    euclidVertex x = WithLp.toLp 2 (vertex x) := rfl

/-- Coordinatewise evaluation of `PaperLib.SignCube.euclidVertex`. -/
@[simp, grind =]
lemma euclidVertex_apply (x : ι → Bool) (i : ι) :
    euclidVertex x i = if x i then 1 else -1 := rfl

/-- The all-`true` configuration maps to `WithLp.toLp 2 1` in `EuclideanSpace ℝ ι`. -/
lemma euclidVertex_true : euclidVertex (fun _ : ι ↦ true) = WithLp.toLp 2 1 := by
  ext i; simp

/-- The all-`false` configuration maps to `-WithLp.toLp 2 1` in `EuclideanSpace ℝ ι`. -/
lemma euclidVertex_false : euclidVertex (fun _ : ι ↦ false) = -WithLp.toLp 2 1 := by
  ext i; simp

/-- Affine relation between `PaperLib.SignCube.euclidVertex` and
`PaperLib.BooleanCube.euclidVertex`:
`euclidVertex x = (2 : ℝ) • BooleanCube.euclidVertex x - WithLp.toLp 2 1`. -/
lemma euclidVertex_eq_two_mul_booleanCube_sub_one (x : ι → Bool) :
    euclidVertex x = (2 : ℝ) • BooleanCube.euclidVertex x - WithLp.toLp 2 1 := by
  ext i
  rw [euclidVertex_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    BooleanCube.euclidVertex_apply]
  change (if x i then (1 : ℝ) else -1) = 2 * (if x i then (1 : ℝ) else 0) - 1
  cases x i <;> norm_num

/-- `PaperLib.SignCube.euclidVertex` is injective. -/
lemma euclidVertex_injective : Function.Injective (euclidVertex (ι := ι)) := fun _ _ hxy ↦
  vertex_injective (funext fun i ↦ congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i) hxy)

/-- Inner product of `a : EuclideanSpace ℝ ι` with `PaperLib.SignCube.euclidVertex x` equals
`a.ofLp ⬝ᵥ SignCube.vertex x`. -/
lemma inner_euclidVertex [Fintype ι] (a : EuclideanSpace ℝ ι) (x : ι → Bool) :
    ⟪a, euclidVertex x⟫ = a.ofLp ⬝ᵥ vertex x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; exact dotProduct_comm _ _

/-- The vertex set `{-1, 1}^ι` of the sign hypercube inside `EuclideanSpace ℝ ι`. -/
@[expose] def hypercubeVertices (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {v | ∀ i, v i = 1 ∨ v i = -1}

/-- Definitional unfolding of `PaperLib.SignCube.hypercubeVertices`. -/
lemma hypercubeVertices_def (ι : Type*) :
    hypercubeVertices ι = {v | ∀ i, v i = 1 ∨ v i = -1} := rfl

/-- Coordinatewise membership characterization for `PaperLib.SignCube.hypercubeVertices`. -/
@[grind =]
lemma mem_hypercubeVertices_iff {v : EuclideanSpace ℝ ι} :
    v ∈ hypercubeVertices ι ↔ ∀ i, v i = 1 ∨ v i = -1 := Iff.rfl

/-- The all-ones vector `WithLp.toLp 2 1` belongs to `PaperLib.SignCube.hypercubeVertices ι`. -/
lemma one_mem_hypercubeVertices : (WithLp.toLp 2 1 : EuclideanSpace ℝ ι) ∈ hypercubeVertices ι :=
  fun _ ↦ Or.inl rfl

/-- The all-minus-ones vector `-WithLp.toLp 2 1` belongs to
`PaperLib.SignCube.hypercubeVertices ι`. -/
lemma neg_one_mem_hypercubeVertices :
    (-WithLp.toLp 2 1 : EuclideanSpace ℝ ι) ∈ hypercubeVertices ι :=
  fun _ ↦ Or.inr rfl

/-- Every `PaperLib.SignCube.euclidVertex x` belongs to `PaperLib.SignCube.hypercubeVertices ι`. -/
lemma euclidVertex_mem_hypercubeVertices (x : ι → Bool) :
    euclidVertex x ∈ hypercubeVertices ι :=
  fun i ↦ vertex_eq_one_or_neg_one x i

/-- A vector in `EuclideanSpace ℝ ι` belongs to `PaperLib.SignCube.hypercubeVertices ι` if and only
if it equals `PaperLib.SignCube.euclidVertex x` for some `x : ι → Bool`. -/
lemma mem_hypercubeVertices_iff_exists_euclidVertex {v : EuclideanSpace ℝ ι} :
    v ∈ hypercubeVertices ι ↔ ∃ x : ι → Bool, euclidVertex x = v := by
  rw [mem_hypercubeVertices_iff, ← isSignVec_iff, isSignVec_iff_exists_vertex]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by ext i; exact congr_fun hx i⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, funext fun i ↦ congr_arg (fun w : EuclideanSpace ℝ ι ↦ w i) hx⟩⟩

/-- Membership in `PaperLib.SignCube.hypercubeVertices ι` is equivalent to
`SignCube.IsSignVec v.ofLp`. -/
lemma mem_hypercubeVertices_iff_isSignVec {v : EuclideanSpace ℝ ι} :
    v ∈ hypercubeVertices ι ↔ IsSignVec v.ofLp := Iff.rfl

/-- Coordinate reflection of `v : EuclideanSpace ℝ ι` at index `i`, negating `v i` to `-v i`. -/
@[expose] noncomputable def flipCoord (v : EuclideanSpace ℝ ι) (i : ι) : EuclideanSpace ℝ ι := by
  classical exact WithLp.toLp 2 (Function.update v.ofLp i (-v i))

/-- Definitional unfolding of `PaperLib.SignCube.flipCoord`. -/
lemma flipCoord_def (v : EuclideanSpace ℝ ι) (i : ι) :
    flipCoord v i = by classical exact WithLp.toLp 2 (Function.update v.ofLp i (-v i)) := rfl

/-- Evaluating `PaperLib.SignCube.flipCoord v i` at the flipped coordinate `i` gives `-v i`. -/
@[simp]
lemma flipCoord_apply_self (v : EuclideanSpace ℝ ι) (i : ι) :
    flipCoord v i i = -v i := by
  classical change Function.update v.ofLp i (-v i) i = -v i; simp

/-- Away from `i`, `PaperLib.SignCube.flipCoord v i` agrees with `v`. -/
@[simp]
lemma flipCoord_apply_of_ne (v : EuclideanSpace ℝ ι) {i j : ι} (h : j ≠ i) :
    flipCoord v i j = v j := by
  classical exact Function.update_of_ne h (-v i) v.ofLp

/-- Applying `PaperLib.SignCube.flipCoord` twice at the same coordinate recovers `v`. -/
@[simp]
lemma flipCoord_flipCoord (v : EuclideanSpace ℝ ι) (i : ι) :
    flipCoord (flipCoord v i) i = v := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · rw [flipCoord_apply_of_ne _ hj, flipCoord_apply_of_ne _ hj]

/-- Flipping coordinate `i` of a vertex in `PaperLib.SignCube.hypercubeVertices ι` yields a
distinct vector. -/
lemma flipCoord_ne_self {v : EuclideanSpace ℝ ι} (hv : v ∈ hypercubeVertices ι) (i : ι) :
    flipCoord v i ≠ v := by
  intro heq
  have hi : flipCoord v i i = v i := congr_arg (fun w : EuclideanSpace ℝ ι ↦ w i) heq
  rw [flipCoord_apply_self] at hi
  rcases hv i with h1 | hneg <;> linarith

/-- Flipping any coordinate preserves membership in `PaperLib.SignCube.hypercubeVertices ι`. -/
lemma flipCoord_mem_hypercubeVertices {v : EuclideanSpace ℝ ι} (hv : v ∈ hypercubeVertices ι)
    (i : ι) : flipCoord v i ∈ hypercubeVertices ι := by
  intro j; by_cases hj : j = i
  · subst hj; rw [flipCoord_apply_self]
    rcases hv j with h1 | hneg
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rw [flipCoord_apply_of_ne _ hj]; exact hv j

/-- Updating coordinate `i` of `x : ι → Bool` to `!x i` corresponds under
`PaperLib.SignCube.euclidVertex` to `PaperLib.SignCube.flipCoord`. -/
lemma euclidVertex_update_not [DecidableEq ι] (x : ι → Bool) (i : ι) :
    euclidVertex (Function.update x i (!x i)) = flipCoord (euclidVertex x) i := by
  ext j; by_cases hj : j = i
  · subst hj
    rw [euclidVertex_apply, Function.update_self, flipCoord_apply_self, euclidVertex_apply]
    cases x j <;> simp
  · rw [euclidVertex_apply, Function.update_of_ne hj, flipCoord_apply_of_ne _ hj,
      euclidVertex_apply]

/-- Two vectors `v, v' : EuclideanSpace ℝ ι` form a **sign hypercube edge** if both lie in
`PaperLib.SignCube.hypercubeVertices ι` and they differ in a unique coordinate `i : ι`. -/
@[expose] def IsHypercubeEdge (v v' : EuclideanSpace ℝ ι) : Prop :=
  v ∈ hypercubeVertices ι ∧ v' ∈ hypercubeVertices ι ∧ ∃! i : ι, v i ≠ v' i

/-- Definitional unfolding of `PaperLib.SignCube.IsHypercubeEdge`. -/
lemma isHypercubeEdge_def (v v' : EuclideanSpace ℝ ι) :
    IsHypercubeEdge v v' =
      (v ∈ hypercubeVertices ι ∧ v' ∈ hypercubeVertices ι ∧ ∃! i : ι, v i ≠ v' i) := rfl

/-- Characterization of `PaperLib.SignCube.IsHypercubeEdge`. -/
@[grind =]
lemma isHypercubeEdge_iff {v v' : EuclideanSpace ℝ ι} :
    IsHypercubeEdge v v' ↔
      v ∈ hypercubeVertices ι ∧ v' ∈ hypercubeVertices ι ∧ ∃! i : ι, v i ≠ v' i := Iff.rfl

/-- Endpoints of a sign hypercube edge are distinct. -/
lemma IsHypercubeEdge.ne {v v' : EuclideanSpace ℝ ι} (h : IsHypercubeEdge v v') : v ≠ v' := by
  obtain ⟨_, _, i, hi, _⟩ := h; rintro rfl; exact hi rfl

/-- Symmetry of `PaperLib.SignCube.IsHypercubeEdge`. -/
lemma IsHypercubeEdge.symm {v v' : EuclideanSpace ℝ ι} (h : IsHypercubeEdge v v') :
    IsHypercubeEdge v' v := by
  rcases h with ⟨hv, hv', i, hi, huniq⟩
  exact ⟨hv', hv, i, hi.symm, fun j hj ↦ huniq j hj.symm⟩

/-- Every vertex `v ∈ PaperLib.SignCube.hypercubeVertices ι` and its reflection
`PaperLib.SignCube.flipCoord v i` form a sign hypercube edge. -/
lemma isHypercubeEdge_flipCoord {v : EuclideanSpace ℝ ι} (hv : v ∈ hypercubeVertices ι) (i : ι) :
    IsHypercubeEdge v (flipCoord v i) := by
  refine ⟨hv, flipCoord_mem_hypercubeVertices hv i, i, ?_, fun j hj ↦ ?_⟩
  · dsimp only; rw [flipCoord_apply_self]; rcases hv i with h1 | hneg <;> linarith
  · by_contra hji; exact hj (flipCoord_apply_of_ne v hji).symm

/-- `(v, v')` is a sign hypercube edge if and only if `v ∈ PaperLib.SignCube.hypercubeVertices ι`
and `v' = PaperLib.SignCube.flipCoord v i` for some coordinate `i : ι`. -/
lemma isHypercubeEdge_iff_exists_flipCoord {v v' : EuclideanSpace ℝ ι} :
    IsHypercubeEdge v v' ↔ v ∈ hypercubeVertices ι ∧ ∃ i : ι, v' = flipCoord v i := by
  refine ⟨fun ⟨hv, hv', i, hi, huniq⟩ ↦ ⟨hv, i, ?_⟩,
    fun ⟨hv, i, hEq⟩ ↦ hEq ▸ isHypercubeEdge_flipCoord hv i⟩
  ext j; by_cases hji : j = i
  · subst hji; rw [flipCoord_apply_self]
    rcases hv j with h1 | hneg <;> rcases hv' j with h1' | hneg'
    · exact absurd (h1.trans h1'.symm) hi
    · linarith
    · linarith
    · exact absurd (hneg.trans hneg'.symm) hi
  · rw [flipCoord_apply_of_ne v hji]; by_contra hne; exact hji (huniq j (Ne.symm hne))

/-- Adjacent configurations `x` and `Function.update x i (!x i)` map to a sign hypercube edge
under `PaperLib.SignCube.euclidVertex`. -/
lemma isHypercubeEdge_euclidVertex_update_not [DecidableEq ι] (x : ι → Bool) (i : ι) :
    IsHypercubeEdge (euclidVertex x) (euclidVertex (Function.update x i (!x i))) := by
  rw [euclidVertex_update_not]
  exact isHypercubeEdge_flipCoord (euclidVertex_mem_hypercubeVertices x) i

end EuclideanVertices

/-! ### 2. Edge Slicing and Affine Equivalence with the Boolean Hypercube -/

section EdgeSlicing

variable {ι : Type*}

/-- An affine subspace `H` **slices** `(v, v')` if `H` intersects the open segment
`openSegment ℝ v v'` in a unique point. -/
@[expose] def SlicesEdge (H : AffineSubspace ℝ (EuclideanSpace ℝ ι))
    (v v' : EuclideanSpace ℝ ι) : Prop :=
  ∃! x : EuclideanSpace ℝ ι, x ∈ openSegment ℝ v v' ∧ x ∈ H

/-- Definitional unfolding of `PaperLib.SignCube.SlicesEdge`. -/
lemma slicesEdge_def (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) (v v' : EuclideanSpace ℝ ι) :
    SlicesEdge H v v' = ∃! x : EuclideanSpace ℝ ι, x ∈ openSegment ℝ v v' ∧ x ∈ H := rfl

/-- Characterization of `PaperLib.SignCube.SlicesEdge`. -/
@[grind =]
lemma slicesEdge_iff {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} {v v' : EuclideanSpace ℝ ι} :
    SlicesEdge H v v' ↔ ∃! x : EuclideanSpace ℝ ι, x ∈ openSegment ℝ v v' ∧ x ∈ H := Iff.rfl

/-- Symmetry of `PaperLib.SignCube.SlicesEdge`. -/
lemma SlicesEdge.symm {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} {v v' : EuclideanSpace ℝ ι}
    (h : SlicesEdge H v v') : SlicesEdge H v' v := by
  rwa [SlicesEdge, openSegment_symm]

/-- `PaperLib.SignCube.SlicesEdge` coincides with `PaperLib.BooleanCube.SlicesEdge` on
`EuclideanSpace ℝ ι`. -/
lemma slicesEdge_iff_booleanCube [Fintype ι] {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)}
    {v v' : EuclideanSpace ℝ ι} :
    SlicesEdge H v v' ↔ BooleanCube.SlicesEdge H v v' := by
  rw [slicesEdge_iff, BooleanCube.slicesEdge_iff]

/-- For distinct points `v ≠ v'`, `PaperLib.AffineSubspace.innerEqHyperplane a b` slices `(v, v')`
if and only if `v` and `v'` lie on strictly opposite open sides of
`PaperLib.AffineSubspace.innerEqHyperplane a b`. -/
theorem slicesEdge_innerEqHyperplane_iff [Fintype ι] {a : EuclideanSpace ℝ ι} {b : ℝ}
    {v v' : EuclideanSpace ℝ ι} (hv : v ≠ v') :
    SlicesEdge (innerEqHyperplane a b) v v' ↔
      (⟪a, v⟫ - b) * (⟪a, v'⟫ - b) < 0 :=
  slicesEdge_iff_booleanCube.trans (BooleanCube.slicesEdge_innerEqHyperplane_iff hv)

/-- A finite family `ℋ` of affine subspaces **slices all edges** of `{-1, 1}^ι` if every
`H ∈ ℋ` is an affine hyperplane and every sign hypercube edge is sliced by some `H ∈ ℋ`. -/
@[expose] def SlicesAllEdges (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) : Prop :=
  (∀ H ∈ ℋ, IsHyperplane H) ∧
    ∀ v v' : EuclideanSpace ℝ ι, IsHypercubeEdge v v' → ∃ H ∈ ℋ, SlicesEdge H v v'

/-- Definitional unfolding of `PaperLib.SignCube.SlicesAllEdges`. -/
lemma slicesAllEdges_def (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) :
    SlicesAllEdges ℋ = ((∀ H ∈ ℋ, IsHyperplane H) ∧
      ∀ v v' : EuclideanSpace ℝ ι, IsHypercubeEdge v v' → ∃ H ∈ ℋ, SlicesEdge H v v') := rfl

/-- Characterization of `PaperLib.SignCube.SlicesAllEdges`. -/
@[grind =]
lemma slicesAllEdges_iff {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} :
    SlicesAllEdges ℋ ↔ (∀ H ∈ ℋ, IsHyperplane H) ∧
      ∀ v v' : EuclideanSpace ℝ ι, IsHypercubeEdge v v' → ∃ H ∈ ℋ, SlicesEdge H v v' := Iff.rfl

/-- Explicit affine equivalence `EuclideanSpace ℝ ι ≃ᵃ[ℝ] EuclideanSpace ℝ ι` mapping the sign
hypercube `{-1, 1}^ι` to the Boolean hypercube `{0, 1}^ι` via
`y ↦ (1 / 2 : ℝ) • (y + WithLp.toLp 2 1)` with inverse `x ↦ (2 : ℝ) • x - WithLp.toLp 2 1`. -/
@[expose] noncomputable def toBooleanCubeEquiv (ι : Type*) :
    EuclideanSpace ℝ ι ≃ᵃ[ℝ] EuclideanSpace ℝ ι where
  toFun y := (1 / 2 : ℝ) • (y + WithLp.toLp 2 (1 : ι → ℝ))
  invFun x := (2 : ℝ) • x - WithLp.toLp 2 (1 : ι → ℝ)
  left_inv y := by
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    change 2 * ((1 / 2 : ℝ) * (y i + 1)) - 1 = y i
    ring
  right_inv x := by
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    change (1 / 2 : ℝ) * ((2 * x i - 1) + 1) = x i
    ring
  linear :=
    { toFun := fun v ↦ (1 / 2 : ℝ) • v
      invFun := fun v ↦ (2 : ℝ) • v
      left_inv := fun v ↦ by ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      right_inv := fun v ↦ by ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      map_add' := fun u v ↦ smul_add (1 / 2 : ℝ) u v
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' p v := by
    ext i
    simp only [vadd_eq_add, PiLp.smul_apply, PiLp.add_apply, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    change (1 / 2 : ℝ) * ((v i + p i) + 1) = (1 / 2 : ℝ) * v i + (1 / 2 : ℝ) * (p i + 1)
    ring

/-- Forward evaluation formula for `PaperLib.SignCube.toBooleanCubeEquiv`. -/
lemma toBooleanCubeEquiv_apply (ι : Type*) (y : EuclideanSpace ℝ ι) :
    toBooleanCubeEquiv ι y = (1 / 2 : ℝ) • (y + WithLp.toLp 2 (1 : ι → ℝ)) := rfl

/-- Inverse evaluation formula for `PaperLib.SignCube.toBooleanCubeEquiv`. -/
lemma toBooleanCubeEquiv_symm_apply (ι : Type*) (x : EuclideanSpace ℝ ι) :
    (toBooleanCubeEquiv ι).symm x = (2 : ℝ) • x - WithLp.toLp 2 (1 : ι → ℝ) := rfl

/-- `PaperLib.SignCube.toBooleanCubeEquiv` maps `PaperLib.SignCube.euclidVertex x` to
`PaperLib.BooleanCube.euclidVertex x`. -/
@[simp]
lemma toBooleanCubeEquiv_euclidVertex (x : ι → Bool) :
    toBooleanCubeEquiv ι (euclidVertex x) = BooleanCube.euclidVertex x := by
  ext i
  rw [toBooleanCubeEquiv_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    euclidVertex_apply, BooleanCube.euclidVertex_apply]
  change (1 / 2 : ℝ) * ((if x i then (1 : ℝ) else -1) + 1) = if x i then 1 else 0
  cases x i <;> norm_num

/-- `(PaperLib.SignCube.toBooleanCubeEquiv ι).symm` maps `PaperLib.BooleanCube.euclidVertex x` to
`PaperLib.SignCube.euclidVertex x`. -/
@[simp]
lemma toBooleanCubeEquiv_symm_euclidVertex (x : ι → Bool) :
    (toBooleanCubeEquiv ι).symm (BooleanCube.euclidVertex x) = euclidVertex x := by
  ext i
  rw [toBooleanCubeEquiv_symm_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    BooleanCube.euclidVertex_apply, euclidVertex_apply]
  change 2 * (if x i then (1 : ℝ) else 0) - 1 = if x i then 1 else -1
  cases x i <;> norm_num

/-- `PaperLib.SignCube.toBooleanCubeEquiv` maps `PaperLib.SignCube.hypercubeVertices ι` onto
`PaperLib.BooleanCube.hypercubeVertices ι`. -/
lemma toBooleanCubeEquiv_mem_hypercubeVertices_iff {y : EuclideanSpace ℝ ι} :
    toBooleanCubeEquiv ι y ∈ BooleanCube.hypercubeVertices ι ↔ y ∈ hypercubeVertices ι := by
  rw [BooleanCube.mem_hypercubeVertices_iff_exists_euclidVertex,
    mem_hypercubeVertices_iff_exists_euclidVertex]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, hx ▸ (toBooleanCubeEquiv_euclidVertex x).symm⟩⟩
  calc euclidVertex x = (toBooleanCubeEquiv ι).symm (BooleanCube.euclidVertex x) :=
        (toBooleanCubeEquiv_symm_euclidVertex x).symm
    _ = (toBooleanCubeEquiv ι).symm (toBooleanCubeEquiv ι y) := by rw [← hx]
    _ = y := (toBooleanCubeEquiv ι).symm_apply_apply y

/-- `PaperLib.SignCube.toBooleanCubeEquiv` preserves hypercube edges between `{-1, 1}^ι` and
`{0, 1}^ι`. -/
lemma isHypercubeEdge_toBooleanCubeEquiv_iff {v v' : EuclideanSpace ℝ ι} :
    BooleanCube.IsHypercubeEdge (toBooleanCubeEquiv ι v) (toBooleanCubeEquiv ι v') ↔
      IsHypercubeEdge v v' := by
  rw [BooleanCube.isHypercubeEdge_iff, isHypercubeEdge_iff,
    toBooleanCubeEquiv_mem_hypercubeVertices_iff, toBooleanCubeEquiv_mem_hypercubeVertices_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ existsUnique_congr fun i ↦ ?_
  rw [toBooleanCubeEquiv_apply, toBooleanCubeEquiv_apply, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.add_apply, PiLp.add_apply, smul_eq_mul, smul_eq_mul]
  change (1 / 2 : ℝ) * (v i + 1) ≠ (1 / 2 : ℝ) * (v' i + 1) ↔ v i ≠ v' i
  exact not_congr ⟨fun h ↦ by linarith, fun h ↦ by rw [h]⟩

private lemma isCoatom_map_linearEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (e : V₁ ≃ₗ[ℝ] V₂) (W : Submodule ℝ V₁) :
    IsCoatom (W.map e.toLinearMap) ↔ IsCoatom W := by
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨fun htop ↦ hne ?_, fun U hWU ↦ ?_⟩,
    fun ⟨hne, hmax⟩ ↦ ⟨fun htop ↦ hne ?_, fun U hWU ↦ ?_⟩⟩
  · rw [htop]; exact (Submodule.map_top e.toLinearMap).trans (LinearEquiv.range e)
  · have hlt : W.map e.toLinearMap < U.map e.toLinearMap :=
      lt_of_le_not_ge (Submodule.map_mono hWU.le) fun hle ↦
        hWU.not_ge fun x hx ↦ by
          obtain ⟨y, hyU, hyx⟩ := hle (Submodule.mem_map_of_mem hx)
          exact e.injective hyx ▸ hyU
    have heq : U.map e.toLinearMap = ⊤ := hmax _ hlt
    rw [eq_top_iff]; intro x _
    have hx_mem : e x ∈ U.map e.toLinearMap := heq ▸ Submodule.mem_top
    obtain ⟨y, hyU, hyx⟩ := hx_mem
    exact e.injective hyx ▸ hyU
  · have heq : W = (W.map e.toLinearMap).map e.symm.toLinearMap := by
      rw [← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]
    rw [heq, htop]; exact (Submodule.map_top e.symm.toLinearMap).trans (LinearEquiv.range e.symm)
  · have hlt : W < U.map e.symm.toLinearMap := by
      refine lt_of_le_not_ge (fun x hx ↦ ?_) fun hle ↦ hWU.not_ge fun y hy ↦ ?_
      · exact ⟨e x, hWU.le (Submodule.mem_map_of_mem hx), e.symm_apply_apply x⟩
      · have hyW : e (e.symm y) ∈ W.map e.toLinearMap :=
          Submodule.mem_map_of_mem (hle (Submodule.mem_map_of_mem hy))
        simpa using hyW
    have heq : U.map e.symm.toLinearMap = ⊤ := hmax _ hlt
    rw [eq_top_iff]; intro y _
    have hy_mem : e.symm y ∈ U.map e.symm.toLinearMap := heq ▸ Submodule.mem_top
    obtain ⟨x, hxU, hxy⟩ := hy_mem
    exact e.symm.injective hxy ▸ hxU

private lemma isHyperplane_map_equiv {P₁ P₂ : Type*} [NormedAddCommGroup P₁]
    [InnerProductSpace ℝ P₁] [NormedAddCommGroup P₂] [InnerProductSpace ℝ P₂]
    (e : P₁ ≃ᵃ[ℝ] P₂) (H : AffineSubspace ℝ P₁) :
    IsHyperplane (H.map e.toAffineMap) ↔ IsHyperplane H := by
  rw [isHyperplane_iff, isHyperplane_iff, _root_.AffineSubspace.coe_map,
    Set.image_nonempty, _root_.AffineSubspace.map_direction]
  exact and_congr Iff.rfl (isCoatom_map_linearEquiv e.linear H.direction)

private lemma affineEquiv_combo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃ᵃ[ℝ] E) (θ : ℝ) (v v' : E) :
    e ((1 - θ) • v + θ • v') = (1 - θ) • e v + θ • e v' := by
  have h1 : (1 - θ) • v + θ • v' = θ • (v' -ᵥ v) +ᵥ v := by
    rw [vsub_eq_sub, vadd_eq_add, sub_smul, one_smul, smul_sub]; abel
  have h2 : (1 - θ) • e v + θ • e v' = θ • (e v' -ᵥ e v) +ᵥ e v := by
    rw [vsub_eq_sub, vadd_eq_add, sub_smul, one_smul, smul_sub]; abel
  rw [h1, h2, e.map_vadd, map_smul]
  congr 2
  have hv : (v' - v) +ᵥ v = v' := sub_add_cancel v' v
  rw [vsub_eq_sub, vsub_eq_sub]
  conv_rhs => rw [← hv, e.map_vadd]
  simp [vadd_eq_add]

private lemma apply_mem_openSegment_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : E ≃ᵃ[ℝ] E) {v v' x : E} :
    e x ∈ openSegment ℝ (e v) (e v') ↔ x ∈ openSegment ℝ v v' := by
  rw [openSegment_eq_image, openSegment_eq_image]
  refine ⟨fun ⟨θ, hθ, hEq⟩ ↦ ⟨θ, hθ, e.injective ?_⟩,
    fun ⟨θ, hθ, hEq⟩ ↦ ⟨θ, hθ, ?_⟩⟩
  · exact (affineEquiv_combo e θ v v').trans hEq
  · dsimp only at hEq ⊢
    rw [← affineEquiv_combo e θ v v', hEq]

private lemma slicesEdge_map_toBooleanCubeEquiv_iff [Fintype ι]
    (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) (v v' : EuclideanSpace ℝ ι) :
    BooleanCube.SlicesEdge (H.map (toBooleanCubeEquiv ι).toAffineMap)
        (toBooleanCubeEquiv ι v) (toBooleanCubeEquiv ι v') ↔
      SlicesEdge H v v' := by
  rw [BooleanCube.slicesEdge_iff, slicesEdge_iff]
  refine ⟨fun ⟨y, ⟨hy_seg, hyH⟩, hy_uniq⟩ ↦ ?_, fun ⟨x, ⟨hx_seg, hxH⟩, hx_uniq⟩ ↦ ?_⟩
  · refine ⟨(toBooleanCubeEquiv ι).symm y, ⟨?_, ?_⟩, fun x' ⟨hx'_seg, hx'_H⟩ ↦ ?_⟩
    · rw [← apply_mem_openSegment_iff (toBooleanCubeEquiv ι),
        (toBooleanCubeEquiv ι).apply_symm_apply]
      exact hy_seg
    · obtain ⟨x, hxH, hxy⟩ := _root_.AffineSubspace.mem_map.mp hyH
      change toBooleanCubeEquiv ι x = y at hxy
      have hxx : x = (toBooleanCubeEquiv ι).symm y := by
        rw [← hxy, (toBooleanCubeEquiv ι).symm_apply_apply]
      exact hxx ▸ hxH
    · have hy_eq : toBooleanCubeEquiv ι x' = y := hy_uniq (toBooleanCubeEquiv ι x')
        ⟨(apply_mem_openSegment_iff (toBooleanCubeEquiv ι)).mpr hx'_seg,
          _root_.AffineSubspace.mem_map.mpr ⟨x', hx'_H, rfl⟩⟩
      rw [← hy_eq, (toBooleanCubeEquiv ι).symm_apply_apply]
  · refine ⟨toBooleanCubeEquiv ι x,
        ⟨(apply_mem_openSegment_iff (toBooleanCubeEquiv ι)).mpr hx_seg,
          _root_.AffineSubspace.mem_map.mpr ⟨x, hxH, rfl⟩⟩,
        fun y ⟨hy_seg, hyH⟩ ↦ ?_⟩
    obtain ⟨x', hx'H, hxy⟩ := _root_.AffineSubspace.mem_map.mp hyH
    change toBooleanCubeEquiv ι x' = y at hxy
    have hx'x : x' = x := hx_uniq x'
      ⟨(apply_mem_openSegment_iff (toBooleanCubeEquiv ι)).mp (hxy ▸ hy_seg), hx'H⟩
    rw [← hxy, hx'x]

/-- Induced equivalence on affine subspaces of `EuclideanSpace ℝ ι` under
`PaperLib.SignCube.toBooleanCubeEquiv`. -/
@[expose] noncomputable def toBooleanCubeSubspaceEquiv (ι : Type*) :
    AffineSubspace ℝ (EuclideanSpace ℝ ι) ≃ AffineSubspace ℝ (EuclideanSpace ℝ ι) where
  toFun := _root_.AffineSubspace.map (toBooleanCubeEquiv ι).toAffineMap
  invFun := _root_.AffineSubspace.map (toBooleanCubeEquiv ι).symm.toAffineMap
  left_inv H := by
    rw [_root_.AffineSubspace.map_map]
    have hid : (toBooleanCubeEquiv ι).symm.toAffineMap.comp
        (toBooleanCubeEquiv ι).toAffineMap = AffineMap.id ℝ (EuclideanSpace ℝ ι) := by
      ext p; simp
    rw [hid, _root_.AffineSubspace.map_id]
  right_inv H := by
    rw [_root_.AffineSubspace.map_map]
    have hid : (toBooleanCubeEquiv ι).toAffineMap.comp
        (toBooleanCubeEquiv ι).symm.toAffineMap = AffineMap.id ℝ (EuclideanSpace ℝ ι) := by
      ext p; simp
    rw [hid, _root_.AffineSubspace.map_id]

/-- Forward evaluation of `PaperLib.SignCube.toBooleanCubeSubspaceEquiv`. -/
lemma toBooleanCubeSubspaceEquiv_apply (ι : Type*)
    (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) :
    toBooleanCubeSubspaceEquiv ι H =
      _root_.AffineSubspace.map (toBooleanCubeEquiv ι).toAffineMap H := rfl

/-- Inverse evaluation of `PaperLib.SignCube.toBooleanCubeSubspaceEquiv`. -/
lemma toBooleanCubeSubspaceEquiv_symm_apply (ι : Type*)
    (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) :
    (toBooleanCubeSubspaceEquiv ι).symm H =
      _root_.AffineSubspace.map (toBooleanCubeEquiv ι).symm.toAffineMap H := rfl

/-- Exact affine equivalence between edge-slicing families of `{-1, 1}^ι` and edge-slicing
families of `{0, 1}^ι` under `PaperLib.SignCube.toBooleanCubeSubspaceEquiv`. -/
theorem slicesAllEdges_iff_booleanCube [Fintype ι]
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) :
    SlicesAllEdges ℋ ↔
      BooleanCube.SlicesAllEdges (ℋ.map (toBooleanCubeSubspaceEquiv ι).toEmbedding) := by
  let e := toBooleanCubeEquiv ι
  let φ := (toBooleanCubeSubspaceEquiv ι).toEmbedding
  rw [slicesAllEdges_iff, BooleanCube.slicesAllEdges_iff]
  refine and_congr ?_ ?_
  · refine ⟨fun h H' hH' ↦ ?_, fun h H hH ↦ ?_⟩
    · obtain ⟨H, hH, rfl⟩ := Finset.mem_map.mp hH'
      exact (isHyperplane_map_equiv e H).mpr (h H hH)
    · exact (isHyperplane_map_equiv e H).mp (h (φ H) (Finset.mem_map_of_mem φ hH))
  · refine ⟨fun h w w' hw ↦ ?_, fun h v v' hv ↦ ?_⟩
    · have hvw : BooleanCube.IsHypercubeEdge (e (e.symm w)) (e (e.symm w')) := by
        simpa [e] using hw
      have hv : IsHypercubeEdge (e.symm w) (e.symm w') :=
        (isHypercubeEdge_toBooleanCubeEquiv_iff).mp hvw
      obtain ⟨H, hH, hs⟩ := h (e.symm w) (e.symm w') hv
      refine ⟨φ H, Finset.mem_map_of_mem φ hH, ?_⟩
      have hs' := (slicesEdge_map_toBooleanCubeEquiv_iff H (e.symm w) (e.symm w')).mpr hs
      simpa [e, φ, toBooleanCubeSubspaceEquiv_apply] using hs'
    · obtain ⟨H', hH', hs⟩ := h (e v) (e v') (isHypercubeEdge_toBooleanCubeEquiv_iff.mpr hv)
      obtain ⟨H, hH, rfl⟩ := Finset.mem_map.mp hH'
      exact ⟨H, hH, (slicesEdge_map_toBooleanCubeEquiv_iff H v v').mp hs⟩

/-- The `|ι|` coordinate hyperplanes `{x_i = 0}` slice all edges of `{-1, 1}^ι` and have exact
cardinality `Fintype.card ι`. -/
theorem exists_slicesAllEdges_card_eq [Fintype ι] :
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      SlicesAllEdges ℋ ∧ ℋ.card = Fintype.card ι := by
  obtain ⟨ℋ₀, hℋ₀, hcard⟩ := BooleanCube.exists_slicesAllEdges_card_eq (ι := ι)
  let ψ := (toBooleanCubeSubspaceEquiv ι).symm.toEmbedding
  refine ⟨ℋ₀.map ψ, ?_, (Finset.card_map ψ).trans hcard⟩
  rw [slicesAllEdges_iff_booleanCube]
  have hmap : (ℋ₀.map ψ).map (toBooleanCubeSubspaceEquiv ι).toEmbedding = ℋ₀ := by
    ext H
    simp only [ψ, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  rwa [hmap]

/-- Whenever `2 ≤ Fintype.card ι`, every family `ℋ` slicing all edges of `{-1, 1}^ι` has
cardinality at least `2`. -/
theorem two_le_card_of_slicesAllEdges [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} (h : SlicesAllEdges ℋ) :
    2 ≤ ℋ.card := by
  have hbool := (slicesAllEdges_iff_booleanCube ℋ).mp h
  exact (BooleanCube.two_le_card_of_slicesAllEdges hι hbool).trans_eq (Finset.card_map _)

/-- Whenever `ι` is nonempty, every family `ℋ` slicing all edges of `{-1, 1}^ι` has cardinality
at least `1`. -/
theorem one_le_card_of_slicesAllEdges [Nonempty ι]
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} (h : SlicesAllEdges ℋ) :
    1 ≤ ℋ.card := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let v₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 1
  obtain ⟨H, hH_mem, _⟩ :=
    h.2 v₀ (flipCoord v₀ i₀) (isHypercubeEdge_flipCoord one_mem_hypercubeVertices i₀)
  exact Finset.card_pos.mpr ⟨H, hH_mem⟩

end EdgeSlicing

/-! ### 3. Edge-Slicing Number $H(n)$ and Unit-Normal Representation -/

section EdgeSlicingNumber

/-- Minimum cardinality $H(n)$ of a finite family of affine hyperplanes slicing all edges of the
sign hypercube `{-1, 1}^n`. -/
@[expose] noncomputable def edgeSlicingNumber (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
    SlicesAllEdges ℋ ∧ ℋ.card = m}

/-- Definitional unfolding of `PaperLib.SignCube.edgeSlicingNumber`. -/
lemma edgeSlicingNumber_def (n : ℕ) :
    edgeSlicingNumber n =
      sInf {m : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
        SlicesAllEdges ℋ ∧ ℋ.card = m} := rfl

/-- For every `n : ℕ`, `PaperLib.SignCube.edgeSlicingNumber n ≤ n` (witnessed by the `n` coordinate
hyperplanes `{x_i = 0}`). -/
theorem edgeSlicingNumber_le (n : ℕ) : edgeSlicingNumber n ≤ n := by
  obtain ⟨ℋ, hℋ, hcard⟩ := exists_slicesAllEdges_card_eq (ι := Fin n)
  rw [Fintype.card_fin] at hcard
  exact Nat.sInf_le ⟨ℋ, hℋ, hcard⟩

/-- Any family `ℋ` slicing all edges of `{-1, 1}^n` satisfies
`PaperLib.SignCube.edgeSlicingNumber n ≤ ℋ.card`. -/
theorem le_card_of_slicesAllEdges {n : ℕ}
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))} (h : SlicesAllEdges ℋ) :
    edgeSlicingNumber n ≤ ℋ.card :=
  Nat.sInf_le ⟨ℋ, h, rfl⟩

/-- For every `n : ℕ`, there exists a family `ℋ` slicing all edges of `{-1, 1}^n` with exact
cardinality `PaperLib.SignCube.edgeSlicingNumber n`. -/
theorem exists_slicesAllEdges_card_eq_edgeSlicingNumber (n : ℕ) :
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
      SlicesAllEdges ℋ ∧ ℋ.card = edgeSlicingNumber n := by
  obtain ⟨ℋ₀, hℋ₀, _⟩ := exists_slicesAllEdges_card_eq (ι := Fin n)
  let S : Set ℕ := {m : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
    SlicesAllEdges ℋ ∧ ℋ.card = m}
  exact Nat.sInf_mem (s := S) ⟨ℋ₀.card, ℋ₀, hℋ₀, rfl⟩

/-- In dimension `0`, `{-1, 1}^0` has no edges, so `PaperLib.SignCube.edgeSlicingNumber 0 = 0`. -/
@[simp]
theorem edgeSlicingNumber_zero : edgeSlicingNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero (edgeSlicingNumber_le 0)

/-- In dimension `1`, `{-1, 1}^1` has a single edge, so
`PaperLib.SignCube.edgeSlicingNumber 1 = 1`. -/
@[simp]
theorem edgeSlicingNumber_one : edgeSlicingNumber 1 = 1 := by
  obtain ⟨ℋ, hℋ, hcard⟩ := exists_slicesAllEdges_card_eq_edgeSlicingNumber 1
  have h1 : 1 ≤ edgeSlicingNumber 1 := hcard ▸ one_le_card_of_slicesAllEdges (ι := Fin 1) hℋ
  have h2 : edgeSlicingNumber 1 ≤ 1 := edgeSlicingNumber_le 1
  omega

/-- For every `n ≥ 2`, `2 ≤ PaperLib.SignCube.edgeSlicingNumber n`. -/
theorem two_le_edgeSlicingNumber {n : ℕ} (hn : 2 ≤ n) : 2 ≤ edgeSlicingNumber n := by
  obtain ⟨ℋ, hℋ, hcard⟩ := exists_slicesAllEdges_card_eq_edgeSlicingNumber n
  have h2 : 2 ≤ ℋ.card := two_le_card_of_slicesAllEdges (by simpa using hn) hℋ
  omega

/-- **Unit-Normal Representation of Edge-Slicing Families**: for `n ≥ 1`, any family `ℋ` slicing
all edges of `{-1, 1}^n` satisfies `1 ≤ ℋ.card` and admits unit normal vectors
`v : Fin ℋ.card → Fin n → ℝ` (`∑ k, v ℓ k ^ 2 = 1`) and thresholds `t : Fin ℋ.card → ℝ` such
that every edge `(x, Function.update x k (!x k))` of `{-1, 1}^n` has strictly opposite signs under
`∑ j, v ℓ j * vertex · j - t ℓ` for some `ℓ : Fin ℋ.card`. -/
theorem exists_unitNormal_slicesAllEdges_of_slicesAllEdges {n : ℕ} (hn : 1 ≤ n)
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))} (hℋ : SlicesAllEdges ℋ) :
    1 ≤ ℋ.card ∧ ∃ (v : Fin ℋ.card → Fin n → ℝ) (t : Fin ℋ.card → ℝ),
      (∀ ℓ, ∑ k, v ℓ k ^ 2 = 1) ∧
      ∀ (x : Fin n → Bool) (k : Fin n), ∃ ℓ : Fin ℋ.card,
        (∑ j, v ℓ j * vertex x j - t ℓ) *
          (∑ j, v ℓ j * vertex (Function.update x k (!x k)) j - t ℓ) < 0 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨one_le_card_of_slicesAllEdges hℋ, ?_⟩
  let e : Fin ℋ.card ≃ ℋ := (Fintype.equivFinOfCardEq (Fintype.card_coe ℋ)).symm
  have hex : ∀ ℓ : Fin ℋ.card, ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ),
      a ≠ 0 ∧ (e ℓ).1 = innerEqHyperplane a b := fun ℓ ↦
    (isHyperplane_iff_exists_innerEqHyperplane (e ℓ).1).mp (hℋ.1 (e ℓ).1 (e ℓ).2)
  choose a b ha0 hEq using hex
  let v : Fin ℋ.card → Fin n → ℝ := fun ℓ j ↦ ‖a ℓ‖⁻¹ * a ℓ j
  let t : Fin ℋ.card → ℝ := fun ℓ ↦ ‖a ℓ‖⁻¹ * b ℓ
  refine ⟨v, t, fun ℓ ↦ ?_, fun x k ↦ ?_⟩
  · have hnorm_ne : ‖a ℓ‖ ≠ 0 := norm_ne_zero_iff.mpr (ha0 ℓ)
    calc ∑ k : Fin n, v ℓ k ^ 2
        = ∑ k : Fin n, (‖a ℓ‖⁻¹) ^ 2 * (a ℓ k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [v]
            ring
      _ = (‖a ℓ‖⁻¹) ^ 2 * ∑ k : Fin n, (a ℓ k) ^ 2 := by rw [← Finset.mul_sum]
      _ = (‖a ℓ‖⁻¹) ^ 2 * ‖a ℓ‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs, sq_abs]
      _ = 1 := by field_simp [hnorm_ne]
  · let x' : Fin n → Bool := Function.update x k (!x k)
    have hedge : IsHypercubeEdge (euclidVertex x) (euclidVertex x') :=
      isHypercubeEdge_euclidVertex_update_not x k
    obtain ⟨H, hH_mem, hs⟩ := hℋ.2 _ _ hedge
    let ℓ : Fin ℋ.card := e.symm ⟨H, hH_mem⟩
    have hHeq : H = (e ℓ).1 := by
      have hsub : e ℓ = ⟨H, hH_mem⟩ := e.apply_symm_apply ⟨H, hH_mem⟩
      exact (congr_arg Subtype.val hsub).symm
    rw [hHeq, hEq ℓ, slicesEdge_innerEqHyperplane_iff hedge.ne] at hs
    have hlin : ∀ y : Fin n → Bool,
        ∑ j : Fin n, v ℓ j * vertex y j - t ℓ =
          ‖a ℓ‖⁻¹ * (⟪a ℓ, euclidVertex y⟫ - b ℓ) := fun y ↦ by
      rw [inner_euclidVertex, dotProduct]
      dsimp only [v, t]
      calc ∑ j : Fin n, (‖a ℓ‖⁻¹ * a ℓ j) * vertex y j - ‖a ℓ‖⁻¹ * b ℓ
          = ∑ j : Fin n, ‖a ℓ‖⁻¹ * (a ℓ j * vertex y j) - ‖a ℓ‖⁻¹ * b ℓ := by
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = ‖a ℓ‖⁻¹ * (∑ j : Fin n, (a ℓ).ofLp j * vertex y j) - ‖a ℓ‖⁻¹ * b ℓ := by
              rw [← Finset.mul_sum]
        _ = ‖a ℓ‖⁻¹ * (∑ j : Fin n, (a ℓ).ofLp j * vertex y j - b ℓ) := by ring
    have hprod :
        (∑ j : Fin n, v ℓ j * vertex x j - t ℓ) *
          (∑ j : Fin n, v ℓ j * vertex x' j - t ℓ) =
          (‖a ℓ‖⁻¹) ^ 2 * ((⟪a ℓ, euclidVertex x⟫ - b ℓ) * (⟪a ℓ, euclidVertex x'⟫ - b ℓ)) := by
      rw [hlin x, hlin x']
      ring
    have hinv_pos : 0 < (‖a ℓ‖⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr (ha0 ℓ)))
    exact ⟨ℓ, hprod ▸ mul_neg_of_pos_of_neg hinv_pos hs⟩

/-- Converse unit-normal construction: any family of `m` unit vectors `v : Fin m → Fin n → ℝ`
and thresholds `t : Fin m → ℝ` slicing every coordinate-flip edge of `{-1, 1}^n` induces an
edge-slicing family of hyperplanes of cardinality at most `m`, hence `edgeSlicingNumber n ≤ m`. -/
theorem slicesAllEdges_of_unitNormal {m n : ℕ}
    (v : Fin m → Fin n → ℝ) (t : Fin m → ℝ)
    (hv : ∀ ℓ, ∑ k, v ℓ k ^ 2 = 1)
    (hslice : ∀ (x : Fin n → Bool) (k : Fin n), ∃ ℓ : Fin m,
      (∑ j, v ℓ j * vertex x j - t ℓ) *
        (∑ j, v ℓ j * vertex (Function.update x k (!x k)) j - t ℓ) < 0) :
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
      SlicesAllEdges ℋ ∧ ℋ.card ≤ m ∧ edgeSlicingNumber n ≤ m := by
  classical
  let a : Fin m → EuclideanSpace ℝ (Fin n) := fun ℓ ↦ WithLp.toLp 2 (v ℓ)
  let H : Fin m → AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun ℓ ↦ innerEqHyperplane (a ℓ) (t ℓ)
  have ha0 : ∀ ℓ : Fin m, a ℓ ≠ 0 := fun ℓ h0 ↦ by
    have hzero : ∑ k : Fin n, v ℓ k ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : a ℓ k = 0 := by simp [h0]
      change v ℓ k = 0 at hk
      simp [hk]
    linarith [hv ℓ]
  have hℋ : SlicesAllEdges (Finset.univ.image H) := by
    refine ⟨fun H' hH' ↦ ?_, fun u u' hu ↦ ?_⟩
    · obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hH'
      exact isHyperplane_innerEqHyperplane (ha0 ℓ) (t ℓ)
    · obtain ⟨hu_mem, k, rfl⟩ := isHypercubeEdge_iff_exists_flipCoord.mp hu
      obtain ⟨x, rfl⟩ := mem_hypercubeVertices_iff_exists_euclidVertex.mp hu_mem
      obtain ⟨ℓ, hℓ⟩ := hslice x k
      refine ⟨H ℓ, Finset.mem_image_of_mem H (Finset.mem_univ ℓ), ?_⟩
      rw [← euclidVertex_update_not]
      have hedge := isHypercubeEdge_euclidVertex_update_not x k
      rw [slicesEdge_innerEqHyperplane_iff hedge.ne, inner_euclidVertex, inner_euclidVertex]
      exact hℓ
  refine ⟨Finset.univ.image H, hℋ,
    Finset.card_image_le.trans (by simp),
    (le_card_of_slicesAllEdges hℋ).trans (Finset.card_image_le.trans (by simp))⟩

end EdgeSlicingNumber

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Positive witness on `{-1, 1}^2`: the two coordinate hyperplanes `{x_0 = 0}` and `{x_1 = 0}`
slice all four edges of `{-1, 1}^2` and have exact cardinality `2`. -/
theorem exists_slicesAllEdges_fin_two :
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      SlicesAllEdges ℋ ∧ ℋ.card = 2 := by
  simpa using exists_slicesAllEdges_card_eq (ι := Fin 2)

/-- Exact edge-slicing number in dimension `2`:
`PaperLib.SignCube.edgeSlicingNumber 2 = 2`. -/
@[simp]
theorem edgeSlicingNumber_two_eq_two : edgeSlicingNumber 2 = 2 := by
  have hle : edgeSlicingNumber 2 ≤ 2 := edgeSlicingNumber_le 2
  have hge : 2 ≤ edgeSlicingNumber 2 := two_le_edgeSlicingNumber (le_refl 2)
  omega

/-- Negative witness on `{-1, 1}^2`: no single affine hyperplane in `ℝ^2` can slice all edges
of `{-1, 1}^2`, illustrating `PaperLib.SignCube.two_le_card_of_slicesAllEdges`. -/
theorem exists_not_slicesAllEdges_fin_two :
    ∃ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      IsHyperplane H ∧ ¬ SlicesAllEdges {H} := by
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    innerEqHyperplane (EuclideanSpace.single 0 (1 : ℝ)) 0
  have he0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
    have h1 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by simp [h0]
    simp at h1
  refine ⟨H, isHyperplane_innerEqHyperplane he0 0, fun hslice ↦ ?_⟩
  have h2 := two_le_card_of_slicesAllEdges (ι := Fin 2) (by simp) hslice
  simp at h2

end Witnesses

end PaperLib.SignCube
