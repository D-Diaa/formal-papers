/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Grid.TriangularLattice
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Analysis.Convex.Combination

/-!
# Triangular Lattice Cells, Dual Honeycomb Graph, and Planar Lozenge Tilings

Euclidean geometry and combinatorial tiling infrastructure built on
`SimpleGraph.triangularLatticeGraph`:

- **Isometric embedding**: `triBasisVec1 = (1, 0)`, `triBasisVec2 = (-1/2, √3/2)` in
  `EuclideanSpace ℝ (Fin 2)`, `triLatticeEmbed` (`triLatticeEmbed_injective`,
  `dist_triLatticeEmbed_eq_one_iff`), and `triBasisEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ`.
- **Unit triangles**: `TriOrientation`, `TriCell`, `TriCell.verts`, `TriCell.edges`,
  `TriCell.openInterior` (nonempty, pairwise disjoint), and `TriCell.closedTriangle`.
- **Dual honeycomb graph**: `triDualGraph : SimpleGraph TriCell`, $3$-element `TriCell.neighbors`,
  $3$-regularity, bipartiteness by `TriOrientation`, and unique `TriCell.sharedEdge`.
- **Lozenges & tilings**: `LozengeOrientation`, `lozengeOrientation`, `IsLozenge`,
  `Lozenge.openInterior`, `PaperLib.Finpartition.IsLozengeTiling`,
  `PaperLib.Finpartition.lozengeTilings`, parity/balance obstructions, and positive/negative
  witnesses.

## Main declarations

- `PaperLib.Combinatorics.Grid.triBasisVec1`, `PaperLib.Combinatorics.Grid.triBasisVec2`,
  `PaperLib.Combinatorics.Grid.triLatticeEmbed`,
  `PaperLib.Combinatorics.Grid.triLatticeEmbed_injective`,
  `PaperLib.Combinatorics.Grid.dist_triLatticeEmbed_eq_one_iff`,
  `PaperLib.Combinatorics.Grid.triBasisEquiv`,
  `PaperLib.Combinatorics.Grid.triBasisEquiv_apply_basis`.
- `PaperLib.Combinatorics.Grid.TriOrientation`, `PaperLib.Combinatorics.Grid.TriCell`,
  `PaperLib.Combinatorics.Grid.TriCell.verts`, `PaperLib.Combinatorics.Grid.TriCell.edges`,
  `PaperLib.Combinatorics.Grid.TriCell.openInterior`,
  `PaperLib.Combinatorics.Grid.TriCell.closedTriangle`,
  `PaperLib.Combinatorics.Grid.TriCell.openInterior_disjoint_of_ne`,
  `PaperLib.Combinatorics.Grid.TriCell.openInterior_nonempty`,
  `PaperLib.Combinatorics.Grid.TriCell.openInterior_subset_closedTriangle`.
- `PaperLib.Combinatorics.Grid.triDualGraph`, `PaperLib.Combinatorics.Grid.TriCell.neighbors`,
  `PaperLib.Combinatorics.Grid.mem_triCell_neighbors`,
  `PaperLib.Combinatorics.Grid.card_triCell_neighbors`,
  `PaperLib.Combinatorics.Grid.isRegularOfDegree_triDualGraph`,
  `PaperLib.Combinatorics.Grid.triDualGraph_isBipartite`,
  `PaperLib.Combinatorics.Grid.TriCell.sharedEdge`.
- `PaperLib.Combinatorics.Grid.LozengeOrientation`,
  `PaperLib.Combinatorics.Grid.lozengeOrientation`, `PaperLib.Combinatorics.Grid.IsLozenge`,
  `PaperLib.Combinatorics.Grid.isLozenge_def`, `PaperLib.Combinatorics.Grid.isLozenge_iff`,
  `PaperLib.Combinatorics.Grid.IsLozenge.card_eq_two`,
  `PaperLib.Combinatorics.Grid.isLozenge_pair_iff`,
  `PaperLib.Combinatorics.Grid.IsLozenge.card_up_eq_one`,
  `PaperLib.Combinatorics.Grid.IsLozenge.card_down_eq_one`,
  `PaperLib.Combinatorics.Grid.Lozenge.openInterior`,
  `PaperLib.Combinatorics.Grid.Lozenge.openInterior_disjoint_of_disjoint`.
- `PaperLib.Finpartition.IsLozengeTiling`, `PaperLib.Finpartition.lozengeTilings`,
  `PaperLib.Finpartition.IsLozengeTiling.even_card_region`,
  `PaperLib.Finpartition.IsLozengeTiling.card_up_eq_card_down`.
-/

public section

open scoped Finset
open Combinatorics.Grid

namespace PaperLib.Combinatorics.Grid

/-! ### Euclidean Isometric Embedding of the Triangular Lattice -/

section TriangularLatticeEmbedding

/-- First unit basis vector `(1, 0)` of the planar triangular lattice. -/
def triBasisVec1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- Second unit basis vector `(-1 / 2, Real.sqrt 3 / 2)` of the planar triangular lattice. -/
noncomputable def triBasisVec2 : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, Real.sqrt 3 / 2]

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.triBasisVec1`. -/
lemma triBasisVec1_def : triBasisVec1 = !₂[(1 : ℝ), 0] := by rfl

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.triBasisVec2`. -/
lemma triBasisVec2_def : triBasisVec2 = !₂[-1 / 2, Real.sqrt 3 / 2] := by rfl

@[simp, grind =] lemma triBasisVec1_apply_zero : triBasisVec1 0 = 1 := by rfl

@[simp, grind =] lemma triBasisVec1_apply_one : triBasisVec1 1 = 0 := by rfl

@[simp, grind =] lemma triBasisVec2_apply_zero : triBasisVec2 0 = -1 / 2 := by rfl

@[simp, grind =] lemma triBasisVec2_apply_one : triBasisVec2 1 = Real.sqrt 3 / 2 := by rfl

/-- The first lattice basis vector `triBasisVec1` has Euclidean norm $1$. -/
theorem norm_triBasisVec1 : ‖triBasisVec1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [triBasisVec1_apply_zero, triBasisVec1_apply_one]

/-- The second lattice basis vector `triBasisVec2` has Euclidean norm $1$. -/
theorem norm_triBasisVec2 : ‖triBasisVec2‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [triBasisVec2_apply_zero, triBasisVec2_apply_one]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- The inner product of `triBasisVec1` and `triBasisVec2` is `-1 / 2`. -/
theorem inner_triBasisVec1_triBasisVec2 : inner ℝ triBasisVec1 triBasisVec2 = -1 / 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [triBasisVec1_apply_zero, triBasisVec1_apply_one,
    triBasisVec2_apply_zero, triBasisVec2_apply_one]

/-- Euclidean embedding `ℤ × ℤ → EuclideanSpace ℝ (Fin 2)` sending `(x, y)` to
`(x : ℝ) • triBasisVec1 + (y : ℝ) • triBasisVec2`. -/
noncomputable def triLatticeEmbed (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (p.1 : ℝ) • triBasisVec1 + (p.2 : ℝ) • triBasisVec2

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.triLatticeEmbed`. -/
lemma triLatticeEmbed_def (p : ℤ × ℤ) :
    triLatticeEmbed p = (p.1 : ℝ) • triBasisVec1 + (p.2 : ℝ) • triBasisVec2 := by rfl

@[simp, grind =] lemma triLatticeEmbed_zero : triLatticeEmbed 0 = 0 := by
  simp [triLatticeEmbed_def]

/-- `triLatticeEmbed` is additive on `ℤ × ℤ`. -/
lemma triLatticeEmbed_add (p q : ℤ × ℤ) :
    triLatticeEmbed (p + q) = triLatticeEmbed p + triLatticeEmbed q := by
  simp only [triLatticeEmbed_def, Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul]; abel

/-- `triLatticeEmbed` preserves differences on `ℤ × ℤ`. -/
lemma triLatticeEmbed_sub (p q : ℤ × ℤ) :
    triLatticeEmbed (p - q) = triLatticeEmbed p - triLatticeEmbed q := by
  simp only [triLatticeEmbed_def, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, sub_smul]; abel

/-- Linear equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ` extracting coordinates in the
triangular lattice basis `(triBasisVec1, triBasisVec2)`. -/
noncomputable def triBasisEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ where
  toFun p := (p 0 + p 1 / Real.sqrt 3, 2 * p 1 / Real.sqrt 3)
  invFun q := q.1 • triBasisVec1 + q.2 • triBasisVec2
  left_inv p := by
    have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    ext i
    have hi : i = 0 ∨ i = 1 := by
      rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h | h <;> [left; right] <;> exact Fin.ext h
    rcases hi with rfl | rfl <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      triBasisVec1_apply_zero, triBasisVec1_apply_one, triBasisVec2_apply_zero,
      triBasisVec2_apply_one] <;> field_simp [hsqrt] <;> ring
  right_inv q := by
    have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, triBasisVec1_apply_zero,
      triBasisVec2_apply_zero, triBasisVec1_apply_one, triBasisVec2_apply_one] <;>
      field_simp [hsqrt] <;> ring
  map_add' p q := by ext <;> simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r p := by
    ext <;> simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst,
      Prod.smul_snd] <;> ring

/-- Coordinate expansion of `PaperLib.Combinatorics.Grid.triBasisEquiv`. -/
lemma triBasisEquiv_apply (p : EuclideanSpace ℝ (Fin 2)) :
    triBasisEquiv p = (p 0 + p 1 / Real.sqrt 3, 2 * p 1 / Real.sqrt 3) := by rfl

@[simp, grind =] lemma triBasisEquiv_symm_apply (q : ℝ × ℝ) :
    triBasisEquiv.symm q = q.1 • triBasisVec1 + q.2 • triBasisVec2 := by rfl

@[simp, grind =] lemma triBasisEquiv_triBasisVec1 : triBasisEquiv triBasisVec1 = (1, 0) := by
  ext <;> simp [triBasisEquiv_apply]

@[simp, grind =] lemma triBasisEquiv_triBasisVec2 : triBasisEquiv triBasisVec2 = (0, 1) := by
  have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext <;> simp only [triBasisEquiv_apply, triBasisVec2_apply_zero, triBasisVec2_apply_one] <;>
    field_simp [hsqrt]; ring

/-- Evaluation of `triBasisEquiv` on `x • triBasisVec1 + y • triBasisVec2`. -/
lemma triBasisEquiv_apply_basis (x y : ℝ) :
    triBasisEquiv (x • triBasisVec1 + y • triBasisVec2) = (x, y) := by simp

@[simp, grind =] lemma triBasisEquiv_triLatticeEmbed (p : ℤ × ℤ) :
    triBasisEquiv (triLatticeEmbed p) = ((p.1 : ℝ), (p.2 : ℝ)) := by
  rw [triLatticeEmbed_def, triBasisEquiv_apply_basis]

/-- The planar lattice embedding `PaperLib.Combinatorics.Grid.triLatticeEmbed` is injective. -/
theorem triLatticeEmbed_injective : Function.Injective triLatticeEmbed := by
  intro p q hpq; have h := congrArg triBasisEquiv hpq
  simp only [triBasisEquiv_triLatticeEmbed, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

/-- Exact squared Euclidean distance formula between two embedded lattice points. -/
theorem dist_triLatticeEmbed_sq (p q : ℤ × ℤ) :
    dist (triLatticeEmbed p) (triLatticeEmbed q) ^ 2 =
      ((p.1 - q.1 : ℤ) : ℝ) ^ 2 - ((p.1 - q.1 : ℤ) : ℝ) * ((p.2 - q.2 : ℤ) : ℝ) +
        ((p.2 - q.2 : ℤ) : ℝ) ^ 2 := by
  rw [dist_eq_norm, ← triLatticeEmbed_sub, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [triLatticeEmbed_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    triBasisVec1_apply_zero, triBasisVec1_apply_one, triBasisVec2_apply_zero,
    triBasisVec2_apply_one, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Unit Euclidean distance in `triLatticeEmbed` characterizes adjacency in
`SimpleGraph.triangularLatticeGraph`. -/
theorem dist_triLatticeEmbed_eq_one_iff {p q : ℤ × ℤ} :
    dist (triLatticeEmbed p) (triLatticeEmbed q) = 1 ↔
      SimpleGraph.triangularLatticeGraph.Adj p q := by
  rw [← sq_eq_sq₀ dist_nonneg zero_le_one, one_pow, dist_triLatticeEmbed_sq]
  have hcast :
      ((p.1 - q.1 : ℤ) : ℝ) ^ 2 - ((p.1 - q.1 : ℤ) : ℝ) * ((p.2 - q.2 : ℤ) : ℝ) +
          ((p.2 - q.2 : ℤ) : ℝ) ^ 2 =
        (((p.1 - q.1) ^ 2 - (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 : ℤ) : ℝ) := by
    push_cast; ring
  rw [hcast, ← Int.cast_one (R := ℝ), Int.cast_inj, SimpleGraph.triangularLatticeGraph_adj,
    triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
  set dx : ℤ := p.1 - q.1; set dy : ℤ := p.2 - q.2
  constructor
  · intro h
    have hsum : dx.natAbs ^ 2 + dy.natAbs ^ 2 + (dx - dy).natAbs ^ 2 = 2 := by
      zify; rw [sq_abs, sq_abs, sq_abs]; linarith
    have hdx : dx.natAbs ≤ 1 := by nlinarith
    have hdy : dy.natAbs ≤ 1 := by nlinarith
    have hxy : (dx - dy).natAbs ≤ 1 := by nlinarith
    have hne0 : dx ≠ 0 ∨ dy ≠ 0 := by by_contra h0; push Not at h0; simp [h0.1, h0.2] at hsum
    omega
  · intro h
    have hcases : (dx = 1 ∧ dy = 0) ∨ (dx = -1 ∧ dy = 0) ∨ (dx = 0 ∧ dy = 1) ∨
        (dx = 0 ∧ dy = -1) ∨ (dx = 1 ∧ dy = 1) ∨ (dx = -1 ∧ dy = -1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> norm_num

/-- Non-vacuity witness: embedded adjacent points `(0, 0)` and `(1, 1)` have distance `1`. -/
lemma dist_triLatticeEmbed_zero_one_one :
    dist (triLatticeEmbed (0, 0)) (triLatticeEmbed (1, 1)) = 1 :=
  dist_triLatticeEmbed_eq_one_iff.mpr SimpleGraph.triangularLatticeGraph_adj_zero_one_one

/-- Negative witness: embedded anti-diagonal points `(0, 0)` and `(1, -1)` have distance ≠ `1`. -/
lemma dist_triLatticeEmbed_zero_one_neg_one_ne :
    dist (triLatticeEmbed (0, 0)) (triLatticeEmbed (1, -1)) ≠ 1 := by
  rw [ne_eq, dist_triLatticeEmbed_eq_one_iff]
  exact SimpleGraph.not_triangularLatticeGraph_adj_zero_one_neg_one

end TriangularLatticeEmbedding

/-! ### Unit Equilateral Triangle Cells -/

section TriCells

/-- Orientation of a unit equilateral triangle cell (`up` or `down`). -/
inductive TriOrientation
  /-- Upward-pointing unit equilateral triangle cell. -/
  | up
  /-- Downward-pointing unit equilateral triangle cell. -/
  | down
  deriving DecidableEq, Repr

/-- Finite enumeration instance for `TriOrientation`. -/
instance instFintypeTriOrientation : Fintype TriOrientation :=
  ⟨{.up, .down}, fun x ↦ by cases x <;> simp⟩

/-- There are exactly $2$ triangle orientations (`up` and `down`). -/
@[simp] lemma card_triOrientation : Fintype.card TriOrientation = 2 := by rfl

/-- A unit equilateral triangle cell in the planar triangular lattice, determined by its
`orientation` (`up` or `down`) and lattice `anchor` $(a, b) \in \mathbb{Z} \times \mathbb{Z}$. -/
@[ext]
structure TriCell where
  /-- Orientation (`up` or `down`) of the triangle cell. -/
  orientation : TriOrientation
  /-- Anchor lattice coordinate $(a, b) \in \mathbb{Z} \times \mathbb{Z}$. -/
  anchor : ℤ × ℤ
  deriving DecidableEq, Repr

/-- Default unit triangle cell `⟨.up, (0, 0)⟩`. -/
instance instInhabitedTriCell : Inhabited TriCell := ⟨⟨.up, (0, 0)⟩⟩

/-- Unit triangle cells form a nontrivial type (`up` and `down` at `(0, 0)` are distinct). -/
instance instNontrivialTriCell : Nontrivial TriCell :=
  ⟨⟨⟨.up, (0, 0)⟩, ⟨.down, (0, 0)⟩, by decide⟩⟩

/-- The $3$-element `Finset` of triangular lattice vertices of a unit triangle cell `t`. -/
def TriCell.verts (t : TriCell) : Finset (ℤ × ℤ) := match t.orientation with
  | .up => {t.anchor, (t.anchor.1 + 1, t.anchor.2), (t.anchor.1 + 1, t.anchor.2 + 1)}
  | .down => {t.anchor, (t.anchor.1, t.anchor.2 + 1), (t.anchor.1 + 1, t.anchor.2 + 1)}

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.TriCell.verts`. -/
lemma TriCell.verts_def (t : TriCell) : t.verts = match t.orientation with
    | .up => {t.anchor, (t.anchor.1 + 1, t.anchor.2), (t.anchor.1 + 1, t.anchor.2 + 1)}
    | .down => {t.anchor, (t.anchor.1, t.anchor.2 + 1), (t.anchor.1 + 1, t.anchor.2 + 1)} := by rfl

@[simp, grind =] lemma TriCell.verts_up (p : ℤ × ℤ) :
    (⟨.up, p⟩ : TriCell).verts = {p, (p.1 + 1, p.2), (p.1 + 1, p.2 + 1)} := by rfl

@[simp, grind =] lemma TriCell.verts_down (p : ℤ × ℤ) :
    (⟨.down, p⟩ : TriCell).verts = {p, (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)} := by rfl

/-- Every unit triangle cell has exactly $3$ vertices. -/
@[simp] theorem TriCell.card_verts (t : TriCell) : #t.verts = 3 := by
  rcases t with ⟨o, ⟨a, b⟩⟩; cases o <;>
  · simp only [verts_up, verts_down]
    repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
    rfl

/-- Two unit triangle cells are equal if and only if they have the same vertex finset. -/
theorem TriCell.verts_inj {t₁ t₂ : TriCell} : t₁.verts = t₂.verts ↔ t₁ = t₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg TriCell.verts h⟩
  rcases t₁ with ⟨o₁, ⟨a₁, b₁⟩⟩; rcases t₂ with ⟨o₂, ⟨a₂, b₂⟩⟩
  cases o₁ <;> cases o₂ <;> simp only [verts_up, verts_down, Finset.ext_iff,
    Finset.mem_insert, Finset.mem_singleton] at h
  · have h1 := (h (a₁, b₁)).mp (Or.inl rfl); have h2 := (h (a₁ + 1, b₁)).mp (Or.inr (Or.inl rfl))
    have h3 := (h (a₂, b₂)).mpr (Or.inl rfl); simp only [Prod.mk.injEq] at h1 h2 h3
    congr 1; ext <;> omega
  · have h1 := (h (a₁, b₁)).mp (Or.inl rfl); have h2 := (h (a₁ + 1, b₁)).mp (Or.inr (Or.inl rfl))
    have h3 := (h (a₂, b₂)).mpr (Or.inl rfl); simp only [Prod.mk.injEq] at h1 h2 h3; omega
  · have h1 := (h (a₁, b₁)).mp (Or.inl rfl); have h2 := (h (a₁, b₁ + 1)).mp (Or.inr (Or.inl rfl))
    have h3 := (h (a₂, b₂)).mpr (Or.inl rfl); simp only [Prod.mk.injEq] at h1 h2 h3; omega
  · have h1 := (h (a₁, b₁)).mp (Or.inl rfl); have h2 := (h (a₁, b₁ + 1)).mp (Or.inr (Or.inl rfl))
    have h3 := (h (a₂, b₂)).mpr (Or.inl rfl); simp only [Prod.mk.injEq] at h1 h2 h3
    congr 1; ext <;> omega

/-- Any two distinct vertices of `t` are adjacent in `SimpleGraph.triangularLatticeGraph`. -/
theorem TriCell.adj_of_mem_verts {t : TriCell} {u v : ℤ × ℤ}
    (hu : u ∈ t.verts) (hv : v ∈ t.verts) (huv : u ≠ v) :
    SimpleGraph.triangularLatticeGraph.Adj u v := by
  rcases t with ⟨o, ⟨a, b⟩⟩; rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  rw [SimpleGraph.triangularLatticeGraph_adj, triangularDist_def, Prod.mk_sub_mk,
    triangularNorm_mk]
  cases o <;> simp only [verts_up, verts_down, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, ne_eq] at hu hv huv <;> omega

/-- The $3$-element `Finset` of lattice edges (unordered vertex pairs) of a unit triangle cell
`t`. -/
def TriCell.edges (t : TriCell) : Finset (Sym2 (ℤ × ℤ)) := match t.orientation with
  | .up => {s(t.anchor, (t.anchor.1 + 1, t.anchor.2)),
      s((t.anchor.1 + 1, t.anchor.2), (t.anchor.1 + 1, t.anchor.2 + 1)),
      s(t.anchor, (t.anchor.1 + 1, t.anchor.2 + 1))}
  | .down => {s(t.anchor, (t.anchor.1, t.anchor.2 + 1)),
      s((t.anchor.1, t.anchor.2 + 1), (t.anchor.1 + 1, t.anchor.2 + 1)),
      s(t.anchor, (t.anchor.1 + 1, t.anchor.2 + 1))}

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.TriCell.edges`. -/
lemma TriCell.edges_def (t : TriCell) : t.edges = match t.orientation with
    | .up => {s(t.anchor, (t.anchor.1 + 1, t.anchor.2)),
        s((t.anchor.1 + 1, t.anchor.2), (t.anchor.1 + 1, t.anchor.2 + 1)),
        s(t.anchor, (t.anchor.1 + 1, t.anchor.2 + 1))}
    | .down => {s(t.anchor, (t.anchor.1, t.anchor.2 + 1)),
        s((t.anchor.1, t.anchor.2 + 1), (t.anchor.1 + 1, t.anchor.2 + 1)),
        s(t.anchor, (t.anchor.1 + 1, t.anchor.2 + 1))} := by rfl

@[simp, grind =] lemma TriCell.edges_up (p : ℤ × ℤ) : (⟨.up, p⟩ : TriCell).edges =
    {s(p, (p.1 + 1, p.2)), s((p.1 + 1, p.2), (p.1 + 1, p.2 + 1)),
      s(p, (p.1 + 1, p.2 + 1))} := by rfl

@[simp, grind =] lemma TriCell.edges_down (p : ℤ × ℤ) : (⟨.down, p⟩ : TriCell).edges =
    {s(p, (p.1, p.2 + 1)), s((p.1, p.2 + 1), (p.1 + 1, p.2 + 1)),
      s(p, (p.1 + 1, p.2 + 1))} := by rfl

/-- Every unit triangle cell has exactly $3$ edges. -/
@[simp] theorem TriCell.card_edges (t : TriCell) : #t.edges = 3 := by
  rcases t with ⟨o, ⟨a, b⟩⟩; cases o <;>
  · simp only [edges_up, edges_down]
    repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk]; omega)]
    rfl

/-- An unordered vertex pair `s(u, v)` is an edge of `t` iff `u` and `v` are distinct vertices
of `t`. -/
theorem TriCell.pair_mem_edges_iff {t : TriCell} {u v : ℤ × ℤ} :
    s(u, v) ∈ t.edges ↔ u ∈ t.verts ∧ v ∈ t.verts ∧ u ≠ v := by
  rcases t with ⟨o, ⟨a, b⟩⟩; rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  cases o <;>
  · simp only [edges_up, edges_down, verts_up, verts_down, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, ne_eq]
    omega

/-- Every edge of a unit triangle cell `t` is an edge of `SimpleGraph.triangularLatticeGraph`. -/
theorem TriCell.mem_edgeSet_of_mem_edges {t : TriCell} {e : Sym2 (ℤ × ℤ)} (he : e ∈ t.edges) :
    e ∈ SimpleGraph.triangularLatticeGraph.edgeSet := by
  induction e using Sym2.ind with | _ u v =>
    rcases TriCell.pair_mem_edges_iff.mp he with ⟨hu, hv, huv⟩
    exact SimpleGraph.triangularLatticeGraph.mem_edgeSet.mpr (TriCell.adj_of_mem_verts hu hv huv)

/-- Every edge of a unit triangle cell `t` is non-diagonal. -/
theorem TriCell.not_isDiag_of_mem_edges {t : TriCell} {e : Sym2 (ℤ × ℤ)} (he : e ∈ t.edges) :
    ¬ e.IsDiag :=
  SimpleGraph.triangularLatticeGraph.not_isDiag_of_mem_edgeSet
    (TriCell.mem_edgeSet_of_mem_edges he)

/-- Open Euclidean interior of `t` in `EuclideanSpace ℝ (Fin 2)` via `triBasisEquiv`. -/
noncomputable def TriCell.openInterior (t : TriCell) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | let (x, y) := triBasisEquiv p; let (a, b) := t.anchor
    (a : ℝ) < x ∧ x < a + 1 ∧ (b : ℝ) < y ∧ y < b + 1 ∧
      match t.orientation with | .up => y - b < x - a | .down => x - a < y - b}

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.TriCell.openInterior`. -/
lemma TriCell.openInterior_def (t : TriCell) :
    t.openInterior = {p | let (x, y) := triBasisEquiv p; let (a, b) := t.anchor
      (a : ℝ) < x ∧ x < a + 1 ∧ (b : ℝ) < y ∧ y < b + 1 ∧
        match t.orientation with | .up => y - b < x - a | .down => x - a < y - b} := by rfl

/-- Upward unit cell open-interior coordinate characterization. -/
lemma TriCell.mem_openInterior_up {a b : ℤ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (⟨.up, (a, b)⟩ : TriCell).openInterior ↔ (a : ℝ) < (triBasisEquiv p).1 ∧
      (triBasisEquiv p).1 < a + 1 ∧ (b : ℝ) < (triBasisEquiv p).2 ∧
      (triBasisEquiv p).2 < b + 1 ∧ (triBasisEquiv p).2 - b < (triBasisEquiv p).1 - a := Iff.rfl

/-- Downward unit cell open-interior coordinate characterization. -/
lemma TriCell.mem_openInterior_down {a b : ℤ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (⟨.down, (a, b)⟩ : TriCell).openInterior ↔ (a : ℝ) < (triBasisEquiv p).1 ∧
      (triBasisEquiv p).1 < a + 1 ∧ (b : ℝ) < (triBasisEquiv p).2 ∧
      (triBasisEquiv p).2 < b + 1 ∧ (triBasisEquiv p).1 - a < (triBasisEquiv p).2 - b := Iff.rfl

private lemma int_eq_of_mem_open_unit_interval {a₁ a₂ : ℤ} {x : ℝ}
    (h1 : (a₁ : ℝ) < x) (h2 : x < a₁ + 1) (h3 : (a₂ : ℝ) < x) (h4 : x < a₂ + 1) :
    a₁ = a₂ := by
  have h12R : (a₁ : ℝ) < ((a₂ + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h21R : (a₂ : ℝ) < ((a₁ + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h12 := Int.cast_lt.mp h12R; have h21 := Int.cast_lt.mp h21R; omega

private lemma not_int_cast_mem_open_unit_interval {a k : ℤ} {x : ℝ}
    (h1 : (a : ℝ) < x) (h2 : x < a + 1) (hx : x = (k : ℝ)) : False := by
  subst hx
  have hk2R : (k : ℝ) < ((a + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hk1 := Int.cast_lt.mp h1; have hk2 := Int.cast_lt.mp hk2R; omega

private lemma openInterior_anchor_bounds {o : TriOrientation} {a b : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ (⟨o, (a, b)⟩ : TriCell).openInterior) :
    (a : ℝ) < (triBasisEquiv p).1 ∧ (triBasisEquiv p).1 < a + 1 ∧
    (b : ℝ) < (triBasisEquiv p).2 ∧ (triBasisEquiv p).2 < b + 1 := by
  cases o
  · rw [TriCell.mem_openInterior_up] at hp; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  · rw [TriCell.mem_openInterior_down] at hp; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩

/-- Distinct unit triangle cells have disjoint open interiors. -/
theorem TriCell.openInterior_disjoint_of_ne {t₁ t₂ : TriCell} (hne : t₁ ≠ t₂) :
    Disjoint t₁.openInterior t₂.openInterior := by
  rw [Set.disjoint_left]; intro p hp₁ hp₂
  rcases t₁ with ⟨o₁, ⟨a₁, b₁⟩⟩; rcases t₂ with ⟨o₂, ⟨a₂, b₂⟩⟩
  have hx1 := openInterior_anchor_bounds hp₁; have hx2 := openInterior_anchor_bounds hp₂
  have ha := int_eq_of_mem_open_unit_interval hx1.1 hx1.2.1 hx2.1 hx2.2.1
  have hb := int_eq_of_mem_open_unit_interval hx1.2.2.1 hx1.2.2.2 hx2.2.2.1 hx2.2.2.2
  subst ha hb; cases o₁ <;> cases o₂
  · exact hne rfl
  · rw [TriCell.mem_openInterior_up] at hp₁; rw [TriCell.mem_openInterior_down] at hp₂
    linarith [hp₁.2.2.2.2, hp₂.2.2.2.2]
  · rw [TriCell.mem_openInterior_down] at hp₁; rw [TriCell.mem_openInterior_up] at hp₂
    linarith [hp₁.2.2.2.2, hp₂.2.2.2.2]
  · exact hne rfl

/-- Every unit triangle cell has nonempty open interior. -/
theorem TriCell.openInterior_nonempty (t : TriCell) : t.openInterior.Nonempty := by
  rcases t with ⟨o, ⟨a, b⟩⟩; cases o
  · refine ⟨triBasisEquiv.symm ((a : ℝ) + 2 / 3, (b : ℝ) + 1 / 3), ?_⟩
    rw [TriCell.mem_openInterior_up, LinearEquiv.apply_symm_apply]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨triBasisEquiv.symm ((a : ℝ) + 1 / 3, (b : ℝ) + 2 / 3), ?_⟩
    rw [TriCell.mem_openInterior_down, LinearEquiv.apply_symm_apply]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Closed Euclidean triangle of `t`, defined as the convex hull of its embedded vertices. -/
noncomputable def TriCell.closedTriangle (t : TriCell) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (triLatticeEmbed '' (t.verts : Set (ℤ × ℤ)))

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.TriCell.closedTriangle`. -/
lemma TriCell.closedTriangle_def (t : TriCell) :
    t.closedTriangle = convexHull ℝ (triLatticeEmbed '' (t.verts : Set (ℤ × ℤ))) := by rfl

/-- Every embedded vertex of `t` lies in `t.closedTriangle`. -/
lemma TriCell.triLatticeEmbed_mem_closedTriangle {t : TriCell} {v : ℤ × ℤ} (hv : v ∈ t.verts) :
    triLatticeEmbed v ∈ t.closedTriangle := subset_convexHull ℝ _ ⟨v, hv, rfl⟩

private lemma mem_closedTriangle_of_three {t : TriCell} {p : EuclideanSpace ℝ (Fin 2)}
    (w₀ w₁ w₂ : ℝ) (z₀ z₁ z₂ : ℤ × ℤ)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (hz₀ : z₀ ∈ t.verts) (hz₁ : z₁ ∈ t.verts) (hz₂ : z₂ ∈ t.verts)
    (hx : w₀ * z₀.1 + w₁ * z₁.1 + w₂ * z₂.1 = (triBasisEquiv p).1)
    (hy : w₀ * z₀.2 + w₁ * z₁.2 + w₂ * z₂.2 = (triBasisEquiv p).2) :
    p ∈ t.closedTriangle := by
  let w : Fin 3 → ℝ | 0 => w₀ | 1 => w₁ | 2 => w₂
  let z : Fin 3 → EuclideanSpace ℝ (Fin 2)
    | 0 => triLatticeEmbed z₀ | 1 => triLatticeEmbed z₁ | 2 => triLatticeEmbed z₂
  refine mem_convexHull_of_exists_fintype w z (fun i ↦ by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_three, w, hsum])
    (fun i ↦ by fin_cases i <;> exact ⟨_, by assumption, rfl⟩) ?_
  apply triBasisEquiv.injective
  simp only [Fin.sum_univ_three, map_add, map_smul, w, z, triBasisEquiv_triLatticeEmbed]
  ext <;> simp [smul_eq_mul, hx, hy]

/-- The open interior of every unit triangle cell `t` is contained in its closed triangle. -/
theorem TriCell.openInterior_subset_closedTriangle (t : TriCell) :
    t.openInterior ⊆ t.closedTriangle := by
  intro p hp; rcases t with ⟨o, ⟨a, b⟩⟩
  set x : ℝ := (triBasisEquiv p).1; set y : ℝ := (triBasisEquiv p).2; cases o
  · rw [TriCell.mem_openInterior_up] at hp
    refine mem_closedTriangle_of_three (a + 1 - x) ((x - a) - (y - b)) (y - b)
      (a, b) (a + 1, b) (a + 1, b + 1) (by linarith [hp.2.1]) (by linarith [hp.2.2.2.2])
      (by linarith [hp.2.2.1]) (by ring) (by simp) (by simp) (by simp)
      (by push_cast; ring) (by push_cast; ring)
  · rw [TriCell.mem_openInterior_down] at hp
    refine mem_closedTriangle_of_three (b + 1 - y) ((y - b) - (x - a)) (x - a)
      (a, b) (a, b + 1) (a + 1, b + 1) (by linarith [hp.2.2.2.1]) (by linarith [hp.2.2.2.2])
      (by linarith [hp.1]) (by ring) (by simp) (by simp) (by simp)
      (by push_cast; ring) (by push_cast; ring)

end TriCells

/-! ### The Dual Honeycomb Graph on Triangle Cells -/

section DualHoneycombGraph

/-- The dual honeycomb graph `triDualGraph` on `TriCell`: distinct cells sharing a lattice edge. -/
def triDualGraph : SimpleGraph TriCell where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ ∃ e, e ∈ t₁.edges ∧ e ∈ t₂.edges
  symm := ⟨fun _ _ ⟨hne, e, h1, h2⟩ ↦ ⟨hne.symm, e, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.triDualGraph`. -/
lemma triDualGraph_def :
    triDualGraph =
      { Adj := fun t₁ t₂ ↦ t₁ ≠ t₂ ∧ ∃ e, e ∈ t₁.edges ∧ e ∈ t₂.edges
        symm := ⟨fun _ _ ⟨hne, e, h1, h2⟩ ↦ ⟨hne.symm, e, h2, h1⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

@[simp, grind =] lemma triDualGraph_adj {t₁ t₂ : TriCell} :
    triDualGraph.Adj t₁ t₂ ↔ t₁ ≠ t₂ ∧ ∃ e, e ∈ t₁.edges ∧ e ∈ t₂.edges := Iff.rfl

/-- Decidable adjacency instance for the dual honeycomb graph `triDualGraph`. -/
instance instDecidableRelTriDualGraphAdj : DecidableRel triDualGraph.Adj :=
  fun t₁ t₂ ↦ inferInstanceAs (Decidable (t₁ ≠ t₂ ∧ ∃ e ∈ t₁.edges, e ∈ t₂.edges))

/-- Explicit $3$-element `Finset` of edge-adjacent neighbor cells of `t` in `triDualGraph`. -/
def TriCell.neighbors (t : TriCell) : Finset TriCell := match t.orientation with
  | .up => {⟨.down, t.anchor⟩, ⟨.down, (t.anchor.1 + 1, t.anchor.2)⟩,
      ⟨.down, (t.anchor.1, t.anchor.2 - 1)⟩}
  | .down => {⟨.up, t.anchor⟩, ⟨.up, (t.anchor.1 - 1, t.anchor.2)⟩,
      ⟨.up, (t.anchor.1, t.anchor.2 + 1)⟩}

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.TriCell.neighbors`. -/
lemma TriCell.neighbors_def (t : TriCell) : t.neighbors = match t.orientation with
    | .up => {⟨.down, t.anchor⟩, ⟨.down, (t.anchor.1 + 1, t.anchor.2)⟩,
        ⟨.down, (t.anchor.1, t.anchor.2 - 1)⟩}
    | .down => {⟨.up, t.anchor⟩, ⟨.up, (t.anchor.1 - 1, t.anchor.2)⟩,
        ⟨.up, (t.anchor.1, t.anchor.2 + 1)⟩} := by rfl

@[simp, grind =] lemma TriCell.neighbors_up (p : ℤ × ℤ) : (⟨.up, p⟩ : TriCell).neighbors =
    {⟨.down, p⟩, ⟨.down, (p.1 + 1, p.2)⟩, ⟨.down, (p.1, p.2 - 1)⟩} := by rfl

@[simp, grind =] lemma TriCell.neighbors_down (p : ℤ × ℤ) : (⟨.down, p⟩ : TriCell).neighbors =
    {⟨.up, p⟩, ⟨.up, (p.1 - 1, p.2)⟩, ⟨.up, (p.1, p.2 + 1)⟩} := by rfl

private lemma triCell_neighbors_symm {t₁ t₂ : TriCell} : t₂ ∈ t₁.neighbors ↔ t₁ ∈ t₂.neighbors := by
  rcases t₁ with ⟨o₁, ⟨a₁, b₁⟩⟩; rcases t₂ with ⟨o₂, ⟨a₂, b₂⟩⟩
  cases o₁ <;> cases o₂ <;> simp [TriCell.neighbors_up, TriCell.neighbors_down] <;> omega

private lemma no_same_orientation_shared_edge (o : TriOrientation) {a₁ b₁ a₂ b₂ : ℤ}
    (hne : (⟨o, (a₁, b₁)⟩ : TriCell) ≠ ⟨o, (a₂, b₂)⟩) {e : Sym2 (ℤ × ℤ)}
    (h1 : e ∈ (⟨o, (a₁, b₁)⟩ : TriCell).edges) (h2 : e ∈ (⟨o, (a₂, b₂)⟩ : TriCell).edges) :
    False := by
  cases o <;> simp only [TriCell.edges_up, TriCell.edges_down, Finset.mem_insert,
    Finset.mem_singleton] at h1 h2 <;> rcases h1 with rfl | rfl | rfl <;>
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h2 <;>
    exact hne (by congr 1; ext <;> omega)

private lemma mem_edges_up_down_iff {a₁ b₁ a₂ b₂ : ℤ} :
    (∃ e, e ∈ (⟨.up, (a₁, b₁)⟩ : TriCell).edges ∧ e ∈ (⟨.down, (a₂, b₂)⟩ : TriCell).edges) ↔
      (⟨.down, (a₂, b₂)⟩ : TriCell) ∈ (⟨.up, (a₁, b₁)⟩ : TriCell).neighbors := by
  refine ⟨fun ⟨e, he1, he2⟩ ↦ ?_, fun h ↦ ?_⟩
  · simp only [TriCell.edges_up, TriCell.edges_down, Finset.mem_insert,
      Finset.mem_singleton] at he1 he2
    simp only [TriCell.neighbors_up, Finset.mem_insert, Finset.mem_singleton, TriCell.mk.injEq,
      true_and]
    rcases he1 with rfl | rfl | rfl <;>
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at he2 <;>
      first | (left; ext <;> omega) | (right; left; ext <;> omega) |
        (right; right; ext <;> omega)
  · simp only [TriCell.neighbors_up, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> rw [h]
    · exact ⟨s((a₁, b₁), (a₁ + 1, b₁ + 1)), by simp, by simp⟩
    · exact ⟨s((a₁ + 1, b₁), (a₁ + 1, b₁ + 1)), by simp, by simp⟩
    · exact ⟨s((a₁, b₁), (a₁ + 1, b₁)), by simp, by simp [show b₁ - 1 + 1 = b₁ by omega]⟩

/-- Membership in `t₁.neighbors` characterizes adjacency in `triDualGraph`. -/
@[simp, grind =] theorem mem_triCell_neighbors {t₁ t₂ : TriCell} :
    t₂ ∈ t₁.neighbors ↔ triDualGraph.Adj t₁ t₂ := by
  rw [triDualGraph_adj]; rcases t₁ with ⟨o₁, ⟨a₁, b₁⟩⟩; rcases t₂ with ⟨o₂, ⟨a₂, b₂⟩⟩
  cases o₁ <;> cases o₂
  · simp only [TriCell.neighbors_up, Finset.mem_insert, Finset.mem_singleton, TriCell.mk.injEq,
      reduceCtorEq, false_and, or_self, false_iff, not_and, not_exists]
    exact fun hne e h1 h2 ↦ no_same_orientation_shared_edge .up hne h1 h2
  · exact Iff.trans mem_edges_up_down_iff.symm
      ⟨fun ⟨e, h1, h2⟩ ↦ ⟨by simp, e, h1, h2⟩, fun ⟨_, e, h1, h2⟩ ↦ ⟨e, h1, h2⟩⟩
  · rw [triCell_neighbors_symm, ne_comm]
    exact Iff.trans mem_edges_up_down_iff.symm
      ⟨fun ⟨e, h1, h2⟩ ↦ ⟨by simp, e, h2, h1⟩, fun ⟨_, e, h1, h2⟩ ↦ ⟨e, h2, h1⟩⟩
  · simp only [TriCell.neighbors_down, Finset.mem_insert, Finset.mem_singleton, TriCell.mk.injEq,
      reduceCtorEq, false_and, or_self, false_iff, not_and, not_exists]
    exact fun hne e h1 h2 ↦ no_same_orientation_shared_edge .down hne h1 h2

/-- Every unit triangle cell has exactly $3$ neighbors in `triDualGraph`. -/
@[simp, grind =] theorem card_triCell_neighbors (t : TriCell) : #t.neighbors = 3 := by
  rcases t with ⟨o, ⟨a, b⟩⟩; cases o <;>
  · simp only [TriCell.neighbors_up, TriCell.neighbors_down]
    repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, TriCell.mk.injEq, Prod.mk.injEq];
          omega)]
    rfl

/-- Finite enumeration of the neighbor set of a cell `t` in `triDualGraph`. -/
instance instFintypeTriDualGraphNeighborSet (t : TriCell) : Fintype (triDualGraph.neighborSet t) :=
  Fintype.ofFinset t.neighbors fun _ ↦ mem_triCell_neighbors

@[simp] lemma triDualGraph_neighborFinset (t : TriCell) :
    triDualGraph.neighborFinset t = t.neighbors := by
  ext s; simp only [SimpleGraph.mem_neighborFinset, mem_triCell_neighbors]

/-- Every cell in `triDualGraph` has degree $3$. -/
@[simp] theorem triDualGraph_degree (t : TriCell) : triDualGraph.degree t = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, triDualGraph_neighborFinset,
    card_triCell_neighbors]

/-- The dual honeycomb graph `triDualGraph` is regular of degree $3$. -/
theorem isRegularOfDegree_triDualGraph : triDualGraph.IsRegularOfDegree 3 := triDualGraph_degree

/-- Adjacent cells in `triDualGraph` have opposite orientations. -/
theorem triDualGraph_adj_orientation_ne {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂) :
    t₁.orientation ≠ t₂.orientation := by
  rw [← mem_triCell_neighbors] at h; rcases t₁ with ⟨o₁, ⟨a₁, b₁⟩⟩; cases o₁ <;>
  · simp only [TriCell.neighbors_up, TriCell.neighbors_down, Finset.mem_insert,
      Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp

/-- Explicit bipartition of `triDualGraph` into `up` cells and `down` cells. -/
theorem triDualGraph_isBipartiteWith : triDualGraph.IsBipartiteWith
    {t : TriCell | t.orientation = .up} {t : TriCell | t.orientation = .down} := by
  refine ⟨Set.disjoint_left.mpr fun t h0 h1 ↦ ?_, fun {t₁ t₂} hadj ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at h0 h1; rw [h0] at h1; exact TriOrientation.noConfusion h1
  · have hne := triDualGraph_adj_orientation_ne hadj; simp only [Set.mem_ofPred_eq]
    cases h1 : t₁.orientation <;> cases h2 : t₂.orientation
    exacts [(hne (h1.trans h2.symm)).elim, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
      (hne (h1.trans h2.symm)).elim]

/-- The dual honeycomb graph `triDualGraph` is bipartite. -/
theorem triDualGraph_isBipartite : triDualGraph.IsBipartite :=
  triDualGraph_isBipartiteWith.isBipartite

/-- Two distinct unit triangle cells sharing an edge determine the unique pair of cells containing
that edge. -/
theorem exists_two_triCells_mem_edges {t₁ t₂ t : TriCell} {e : Sym2 (ℤ × ℤ)}
    (hne : t₁ ≠ t₂) (h1 : e ∈ t₁.edges) (h2 : e ∈ t₂.edges) (ht : e ∈ t.edges) :
    t = t₁ ∨ t = t₂ := by
  have h12 := triDualGraph_adj_orientation_ne (triDualGraph_adj.mpr ⟨hne, e, h1, h2⟩)
  by_contra hnot; push Not at hnot
  have h1t := triDualGraph_adj_orientation_ne (triDualGraph_adj.mpr ⟨hnot.1.symm, e, h1, ht⟩)
  have h2t := triDualGraph_adj_orientation_ne (triDualGraph_adj.mpr ⟨hnot.2.symm, e, h2, ht⟩)
  cases ho1 : t₁.orientation <;> cases ho2 : t₂.orientation <;> cases hot : t.orientation <;>
    simp_all

private lemma existsUnique_mem_edges_up {a b : ℤ} {t₂ : TriCell}
    (h : triDualGraph.Adj ⟨.up, (a, b)⟩ t₂) :
    ∃! e, e ∈ (⟨.up, (a, b)⟩ : TriCell).edges ∧ e ∈ t₂.edges := by
  rw [← mem_triCell_neighbors, TriCell.neighbors_up] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;>
  [refine ⟨s((a, b), (a + 1, b + 1)), by simp, fun e ⟨h1, h2⟩ ↦ ?_⟩;
   refine ⟨s((a + 1, b), (a + 1, b + 1)), by simp, fun e ⟨h1, h2⟩ ↦ ?_⟩;
   refine ⟨s((a, b), (a + 1, b)), by simp, fun e ⟨h1, h2⟩ ↦ ?_⟩] <;>
  · simp only [TriCell.edges_up, TriCell.edges_down, Finset.mem_insert,
      Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;>
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h2 <;>
      first | rfl | omega

/-- Any two adjacent triangle cells in `triDualGraph` share a unique lattice edge. -/
theorem existsUnique_mem_edges_of_triDualGraph_adj {t₁ t₂ : TriCell}
    (h : triDualGraph.Adj t₁ t₂) : ∃! e, e ∈ t₁.edges ∧ e ∈ t₂.edges := by
  have hne := triDualGraph_adj_orientation_ne h
  rcases t₁ with ⟨o₁, ⟨a₁, b₁⟩⟩; rcases t₂ with ⟨o₂, ⟨a₂, b₂⟩⟩; cases o₁ <;> cases o₂
  exacts [(hne rfl).elim, existsUnique_mem_edges_up h,
    by simpa only [and_comm] using existsUnique_mem_edges_up h.symm, (hne rfl).elim]

/-- The unique lattice edge shared by two adjacent triangle cells `t₁` and `t₂`. -/
def TriCell.sharedEdge (t₁ t₂ : TriCell) (h : triDualGraph.Adj t₁ t₂) : Sym2 (ℤ × ℤ) :=
  match h1 : t₁.orientation, h2 : t₂.orientation with
  | .up, .down => let (a, b) := t₁.anchor; if t₂.anchor = (a, b) then s((a, b), (a + 1, b + 1))
    else if t₂.anchor = (a + 1, b) then s((a + 1, b), (a + 1, b + 1)) else s((a, b), (a + 1, b))
  | .down, .up => let (a, b) := t₂.anchor; if t₁.anchor = (a, b) then s((a, b), (a + 1, b + 1))
    else if t₁.anchor = (a + 1, b) then s((a + 1, b), (a + 1, b + 1)) else s((a, b), (a + 1, b))
  | .up, .up => False.elim (triDualGraph_adj_orientation_ne h (h1.trans h2.symm))
  | .down, .down => False.elim (triDualGraph_adj_orientation_ne h (h1.trans h2.symm))

private lemma TriCell.sharedEdge_mem_aux {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂)
    (ho1 : t₁.orientation = .up) :
    t₁.sharedEdge t₂ h ∈ t₁.edges ∧ t₁.sharedEdge t₂ h ∈ t₂.edges := by
  rw [← mem_triCell_neighbors] at h; rcases t₁ with ⟨o₁, ⟨a, b⟩⟩; dsimp only at ho1; subst ho1
  rw [TriCell.neighbors_up] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
  have h1 : (a + 1, b) ≠ (a, b) := by simp
  have h2 : (a, b - 1) ≠ (a, b) := by simp
  have h3 : (a, b - 1) ≠ (a + 1, b) := by simp
  rcases h with rfl | rfl | rfl <;>
    simp [TriCell.sharedEdge, h1, h2, h3, show b - 1 + 1 = b by omega]

/-- `TriCell.sharedEdge` is symmetric in its two cell arguments. -/
theorem TriCell.sharedEdge_symm {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂) :
    t₁.sharedEdge t₂ h = t₂.sharedEdge t₁ h.symm := by
  rcases t₁ with ⟨o₁, p₁⟩; rcases t₂ with ⟨o₂, p₂⟩; cases o₁ <;> cases o₂
  exacts [False.elim (triDualGraph_adj_orientation_ne h rfl), rfl, rfl,
    False.elim (triDualGraph_adj_orientation_ne h rfl)]

/-- The shared edge `t₁.sharedEdge t₂ h` belongs to `t₁.edges`. -/
theorem TriCell.sharedEdge_mem_left {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂) :
    t₁.sharedEdge t₂ h ∈ t₁.edges := by
  have hne := triDualGraph_adj_orientation_ne h
  cases h1 : t₁.orientation <;> cases h2 : t₂.orientation
  · exact (hne (h1.trans h2.symm)).elim
  · exact (TriCell.sharedEdge_mem_aux h h1).1
  · rw [TriCell.sharedEdge_symm]; exact (TriCell.sharedEdge_mem_aux h.symm h2).2
  · exact (hne (h1.trans h2.symm)).elim

/-- The shared edge `t₁.sharedEdge t₂ h` belongs to `t₂.edges`. -/
theorem TriCell.sharedEdge_mem_right {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂) :
    t₁.sharedEdge t₂ h ∈ t₂.edges := by
  rw [TriCell.sharedEdge_symm]; exact TriCell.sharedEdge_mem_left h.symm

/-- Any edge belonging to both `t₁.edges` and `t₂.edges` equals `t₁.sharedEdge t₂ h`. -/
theorem TriCell.sharedEdge_eq_of_mem {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂)
    {e : Sym2 (ℤ × ℤ)} (he1 : e ∈ t₁.edges) (he2 : e ∈ t₂.edges) : e = t₁.sharedEdge t₂ h :=
  (existsUnique_mem_edges_of_triDualGraph_adj h).unique ⟨he1, he2⟩
    ⟨TriCell.sharedEdge_mem_left h, TriCell.sharedEdge_mem_right h⟩

/-- The edge intersection of two adjacent triangle cells is `{t₁.sharedEdge t₂ h}`. -/
theorem TriCell.inter_edges_eq_singleton {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂) :
    t₁.edges ∩ t₂.edges = {t₁.sharedEdge t₂ h} := by
  ext e; simp only [Finset.mem_inter, Finset.mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ ↦ TriCell.sharedEdge_eq_of_mem h h1 h2, fun he ↦ ?_⟩
  subst he; exact ⟨TriCell.sharedEdge_mem_left h, TriCell.sharedEdge_mem_right h⟩

@[simp, grind =] lemma TriCell.sharedEdge_up_down_self (a b : ℤ) (h : triDualGraph.Adj
    ⟨.up, (a, b)⟩ ⟨.down, (a, b)⟩ := by rw [← mem_triCell_neighbors]; simp) :
    TriCell.sharedEdge ⟨.up, (a, b)⟩ ⟨.down, (a, b)⟩ h = s((a, b), (a + 1, b + 1)) := by
  simp [TriCell.sharedEdge]

@[simp, grind =] lemma TriCell.sharedEdge_up_down_right (a b : ℤ) (h : triDualGraph.Adj
    ⟨.up, (a, b)⟩ ⟨.down, (a + 1, b)⟩ := by rw [← mem_triCell_neighbors]; simp) :
    TriCell.sharedEdge ⟨.up, (a, b)⟩ ⟨.down, (a + 1, b)⟩ h =
      s((a + 1, b), (a + 1, b + 1)) := by
  have hne : (a + 1, b) ≠ (a, b) := by simp
  simp [TriCell.sharedEdge, hne]

@[simp, grind =] lemma TriCell.sharedEdge_up_down_below (a b : ℤ) (h : triDualGraph.Adj
    ⟨.up, (a, b)⟩ ⟨.down, (a, b - 1)⟩ := by rw [← mem_triCell_neighbors]; simp) :
    TriCell.sharedEdge ⟨.up, (a, b)⟩ ⟨.down, (a, b - 1)⟩ h = s((a, b), (a + 1, b)) := by
  have h1 : (a, b - 1) ≠ (a, b) := by simp
  have h2 : (a, b - 1) ≠ (a + 1, b) := by simp
  simp [TriCell.sharedEdge, h1, h2]

end DualHoneycombGraph

/-! ### Lozenges and Open Lozenge Interiors -/

section Lozenges

/-- The three orientations of a planar lozenge formed by two edge-adjacent unit triangles. -/
inductive LozengeOrientation
  /-- Lozenge sharing a diagonal edge `(a, b)-(a + 1, b + 1)`. -/
  | leftTilted
  /-- Lozenge sharing an edge `(a + 1, b)-(a + 1, b + 1)`. -/
  | rightTilted
  /-- Lozenge sharing a horizontal edge `(a, b + 1)-(a + 1, b + 1)`. -/
  | vertical
  deriving DecidableEq, Repr

/-- Finite enumeration instance for the three `LozengeOrientation` values. -/
instance instFintypeLozengeOrientation : Fintype LozengeOrientation :=
  ⟨{.leftTilted, .rightTilted, .vertical}, fun x ↦ by cases x <;> simp⟩

/-- Orientation of the lozenge formed by an adjacent pair `(t₁, t₂)` in `triDualGraph`. -/
def lozengeOrientation (t₁ t₂ : TriCell) (h : triDualGraph.Adj t₁ t₂) : LozengeOrientation :=
  match h1 : t₁.orientation, h2 : t₂.orientation with
  | .up, .down => if t₂.anchor = t₁.anchor then .leftTilted
    else if t₂.anchor = (t₁.anchor.1 + 1, t₁.anchor.2) then .rightTilted else .vertical
  | .down, .up => if t₁.anchor = t₂.anchor then .leftTilted
    else if t₁.anchor = (t₂.anchor.1 + 1, t₂.anchor.2) then .rightTilted else .vertical
  | .up, .up => False.elim (triDualGraph_adj_orientation_ne h (h1.trans h2.symm))
  | .down, .down => False.elim (triDualGraph_adj_orientation_ne h (h1.trans h2.symm))

/-- `lozengeOrientation` is symmetric in its two adjacent cells. -/
theorem lozengeOrientation_symm {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂) :
    lozengeOrientation t₁ t₂ h = lozengeOrientation t₂ t₁ h.symm := by
  rcases t₁ with ⟨o₁, p₁⟩; rcases t₂ with ⟨o₂, p₂⟩; cases o₁ <;> cases o₂
  exacts [False.elim (triDualGraph_adj_orientation_ne h rfl), rfl, rfl,
    False.elim (triDualGraph_adj_orientation_ne h rfl)]

@[simp, grind =] lemma lozengeOrientation_up_down_self (a b : ℤ) (h : triDualGraph.Adj
    ⟨.up, (a, b)⟩ ⟨.down, (a, b)⟩ := by rw [← mem_triCell_neighbors]; simp) :
    lozengeOrientation ⟨.up, (a, b)⟩ ⟨.down, (a, b)⟩ h = .leftTilted := by
  simp [lozengeOrientation]

@[simp, grind =] lemma lozengeOrientation_up_down_right (a b : ℤ) (h : triDualGraph.Adj
    ⟨.up, (a, b)⟩ ⟨.down, (a + 1, b)⟩ := by rw [← mem_triCell_neighbors]; simp) :
    lozengeOrientation ⟨.up, (a, b)⟩ ⟨.down, (a + 1, b)⟩ h = .rightTilted := by
  have hne : (a + 1, b) ≠ (a, b) := by simp
  simp [lozengeOrientation, hne]

@[simp, grind =] lemma lozengeOrientation_up_down_below (a b : ℤ) (h : triDualGraph.Adj
    ⟨.up, (a, b)⟩ ⟨.down, (a, b - 1)⟩ := by rw [← mem_triCell_neighbors]; simp) :
    lozengeOrientation ⟨.up, (a, b)⟩ ⟨.down, (a, b - 1)⟩ h = .vertical := by
  have h1 : (a, b - 1) ≠ (a, b) := by simp
  have h2 : (a, b - 1) ≠ (a + 1, b) := by simp
  simp [lozengeOrientation, h1, h2]

private lemma lozengeOrientation_sharedEdge_up {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂)
    (ho1 : t₁.orientation = .up) :
    (lozengeOrientation t₁ t₂ h = .leftTilted ∧
      ∃ a b : ℤ, t₁.sharedEdge t₂ h = s((a, b), (a + 1, b + 1))) ∨
    (lozengeOrientation t₁ t₂ h = .rightTilted ∧
      ∃ a b : ℤ, t₁.sharedEdge t₂ h = s((a + 1, b), (a + 1, b + 1))) ∨
    (lozengeOrientation t₁ t₂ h = .vertical ∧
      ∃ a b : ℤ, t₁.sharedEdge t₂ h = s((a, b + 1), (a + 1, b + 1))) := by
  rw [← mem_triCell_neighbors] at h; rcases t₁ with ⟨o₁, ⟨a, b⟩⟩; dsimp only at ho1; subst ho1
  rw [TriCell.neighbors_up] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · left; exact ⟨lozengeOrientation_up_down_self a b, a, b, TriCell.sharedEdge_up_down_self a b⟩
  · right; left
    exact ⟨lozengeOrientation_up_down_right a b, a, b, TriCell.sharedEdge_up_down_right a b⟩
  · right; right; refine ⟨lozengeOrientation_up_down_below a b, a, b - 1, ?_⟩
    rw [TriCell.sharedEdge_up_down_below, show b - 1 + 1 = b by omega]

private lemma lozengeOrientation_sharedEdge_cases {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂) :
    (lozengeOrientation t₁ t₂ h = .leftTilted ∧
      ∃ a b : ℤ, t₁.sharedEdge t₂ h = s((a, b), (a + 1, b + 1))) ∨
    (lozengeOrientation t₁ t₂ h = .rightTilted ∧
      ∃ a b : ℤ, t₁.sharedEdge t₂ h = s((a + 1, b), (a + 1, b + 1))) ∨
    (lozengeOrientation t₁ t₂ h = .vertical ∧
      ∃ a b : ℤ, t₁.sharedEdge t₂ h = s((a, b + 1), (a + 1, b + 1))) := by
  have hne := triDualGraph_adj_orientation_ne h
  cases h1 : t₁.orientation <;> cases h2 : t₂.orientation
  · exact (hne (h1.trans h2.symm)).elim
  · exact lozengeOrientation_sharedEdge_up h h1
  · rw [lozengeOrientation_symm h, TriCell.sharedEdge_symm h]
    exact lozengeOrientation_sharedEdge_up h.symm h2
  · exact (hne (h1.trans h2.symm)).elim

private lemma sharedEdge_dir_disjoint (a₁ b₁ a₂ b₂ : ℤ) :
    s((a₁, b₁), (a₁ + 1, b₁ + 1)) ≠ s((a₂ + 1, b₂), (a₂ + 1, b₂ + 1)) ∧
    s((a₁, b₁), (a₁ + 1, b₁ + 1)) ≠ s((a₂, b₂ + 1), (a₂ + 1, b₂ + 1)) ∧
    s((a₁ + 1, b₁), (a₁ + 1, b₁ + 1)) ≠ s((a₂, b₂ + 1), (a₂ + 1, b₂ + 1)) := by
  simp only [ne_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]; omega

/-- A lozenge has orientation `leftTilted` iff its shared edge is `s((a, b), (a + 1, b + 1))`. -/
theorem lozengeOrientation_eq_leftTilted_iff {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂) :
    lozengeOrientation t₁ t₂ h = .leftTilted ↔
      ∃ a b : ℤ, t₁.sharedEdge t₂ h = s((a, b), (a + 1, b + 1)) := by
  rcases lozengeOrientation_sharedEdge_cases h with ⟨ho, a, b, he⟩ |
    ⟨ho, a, b, he⟩ | ⟨ho, a, b, he⟩ <;>
  simp only [ho, he, reduceCtorEq, true_iff, false_iff, not_exists]
  exacts [⟨a, b, rfl⟩, fun a' b' heq ↦ (sharedEdge_dir_disjoint a' b' a b).1 heq.symm,
    fun a' b' heq ↦ (sharedEdge_dir_disjoint a' b' a b).2.1 heq.symm]

/-- A lozenge has orientation `rightTilted` iff its shared edge is
`s((a + 1, b), (a + 1, b + 1))`. -/
theorem lozengeOrientation_eq_rightTilted_iff {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂) :
    lozengeOrientation t₁ t₂ h = .rightTilted ↔
      ∃ a b : ℤ, t₁.sharedEdge t₂ h = s((a + 1, b), (a + 1, b + 1)) := by
  rcases lozengeOrientation_sharedEdge_cases h with ⟨ho, a, b, he⟩ |
    ⟨ho, a, b, he⟩ | ⟨ho, a, b, he⟩ <;>
  simp only [ho, he, reduceCtorEq, true_iff, false_iff, not_exists]
  exacts [fun a' b' heq ↦ (sharedEdge_dir_disjoint a b a' b').1 heq, ⟨a, b, rfl⟩,
    fun a' b' heq ↦ (sharedEdge_dir_disjoint a' b' a b).2.2 heq.symm]

/-- A lozenge has orientation `vertical` iff its shared edge is
`s((a, b + 1), (a + 1, b + 1))`. -/
theorem lozengeOrientation_eq_vertical_iff {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂) :
    lozengeOrientation t₁ t₂ h = .vertical ↔
      ∃ a b : ℤ, t₁.sharedEdge t₂ h = s((a, b + 1), (a + 1, b + 1)) := by
  rcases lozengeOrientation_sharedEdge_cases h with ⟨ho, a, b, he⟩ |
    ⟨ho, a, b, he⟩ | ⟨ho, a, b, he⟩ <;>
  simp only [ho, he, reduceCtorEq, true_iff, false_iff, not_exists]
  exacts [fun a' b' heq ↦ (sharedEdge_dir_disjoint a b a' b').2.1 heq,
    fun a' b' heq ↦ (sharedEdge_dir_disjoint a b a' b').2.2 heq, ⟨a, b, rfl⟩]

/-- A finite set `L : Finset TriCell` is a lozenge if `L = {t₁, t₂}` for two adjacent triangle
cells `t₁, t₂` in `triDualGraph`. -/
def IsLozenge (L : Finset TriCell) : Prop :=
  ∃ t₁ t₂ : TriCell, triDualGraph.Adj t₁ t₂ ∧ L = {t₁, t₂}

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.IsLozenge`. -/
lemma isLozenge_def (L : Finset TriCell) :
    IsLozenge L = ∃ t₁ t₂ : TriCell, triDualGraph.Adj t₁ t₂ ∧ L = {t₁, t₂} := by rfl

@[grind =] lemma isLozenge_iff {L : Finset TriCell} :
    IsLozenge L ↔ ∃ t₁ t₂ : TriCell, triDualGraph.Adj t₁ t₂ ∧ L = {t₁, t₂} := Iff.rfl

/-- Every lozenge is nonempty. -/
theorem IsLozenge.nonempty {L : Finset TriCell} (hL : IsLozenge L) : L.Nonempty := by
  rcases hL with ⟨t₁, _, _, rfl⟩; exact ⟨t₁, Finset.mem_insert_self t₁ _⟩

/-- Every lozenge has cardinality `2`. -/
theorem IsLozenge.card_eq_two {L : Finset TriCell} (hL : IsLozenge L) : #L = 2 := by
  rcases hL with ⟨t₁, t₂, hadj, rfl⟩; exact Finset.card_pair hadj.ne

/-- A pair `{t₁, t₂}` is a lozenge if and only if `t₁` and `t₂` are adjacent in `triDualGraph`. -/
theorem isLozenge_pair_iff {t₁ t₂ : TriCell} :
    IsLozenge ({t₁, t₂} : Finset TriCell) ↔ triDualGraph.Adj t₁ t₂ := by
  refine ⟨fun ⟨a, b, hadj, hEq⟩ ↦ ?_, fun hadj ↦ ⟨t₁, t₂, hadj, rfl⟩⟩
  have h1 : t₁ = a ∨ t₁ = b := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (hEq ▸ Finset.mem_insert_self t₁ {t₂} : t₁ ∈ ({a, b} : Finset TriCell))
  have h2 : t₂ = a ∨ t₂ = b := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂) :
        t₂ ∈ ({a, b} : Finset TriCell))
  have hne : t₁ ≠ t₂ := fun h ↦ by
    have hcard : #({t₁, t₂} : Finset TriCell) = 2 := hEq ▸ Finset.card_pair hadj.ne
    rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hcard; omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  exacts [(hne rfl).elim, hadj, hadj.symm, (hne rfl).elim]

private lemma filter_orientation_pair_of_adj {t₁ t₂ : TriCell} (hadj : triDualGraph.Adj t₁ t₂)
    (o : TriOrientation) : #(({t₁, t₂} : Finset TriCell).filter fun t ↦ t.orientation = o) = 1 := by
  have hne_or := triDualGraph_adj_orientation_ne hadj
  cases h1 : t₁.orientation <;> cases h2 : t₂.orientation <;> cases o <;>
    simp_all [Finset.filter_insert, Finset.filter_singleton]

/-- Every lozenge contains exactly one `up`-oriented triangle cell. -/
theorem IsLozenge.card_up_eq_one {L : Finset TriCell} (hL : IsLozenge L) :
    #(L.filter fun t ↦ t.orientation = .up) = 1 := by
  rcases hL with ⟨t₁, t₂, hadj, rfl⟩; exact filter_orientation_pair_of_adj hadj .up

/-- Every lozenge contains exactly one `down`-oriented triangle cell. -/
theorem IsLozenge.card_down_eq_one {L : Finset TriCell} (hL : IsLozenge L) :
    #(L.filter fun t ↦ t.orientation = .down) = 1 := by
  rcases hL with ⟨t₁, t₂, hadj, rfl⟩; exact filter_orientation_pair_of_adj hadj .down

/-- Open Euclidean segment of an unordered lattice vertex pair `e : Sym2 (ℤ × ℤ)`. -/
noncomputable def openEdgeSegment (e : Sym2 (ℤ × ℤ)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Sym2.lift ⟨fun u v ↦ openSegment ℝ (triLatticeEmbed u) (triLatticeEmbed v),
    fun _ _ ↦ openSegment_symm ℝ _ _⟩ e

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.openEdgeSegment`. -/
lemma openEdgeSegment_def (e : Sym2 (ℤ × ℤ)) :
    openEdgeSegment e = Sym2.lift ⟨fun u v ↦ openSegment ℝ (triLatticeEmbed u) (triLatticeEmbed v),
      fun _ _ ↦ openSegment_symm ℝ _ _⟩ e := by rfl

@[simp, grind =] lemma openEdgeSegment_mk (u v : ℤ × ℤ) :
    openEdgeSegment s(u, v) = openSegment ℝ (triLatticeEmbed u) (triLatticeEmbed v) := by rfl

private lemma mem_triangularLatticeGraph_edgeSet_cases {e : Sym2 (ℤ × ℤ)}
    (he : e ∈ SimpleGraph.triangularLatticeGraph.edgeSet) :
    (∃ a b : ℤ, e = s((a, b), (a + 1, b))) ∨ (∃ a b : ℤ, e = s((a, b), (a, b + 1))) ∨
    (∃ a b : ℤ, e = s((a, b), (a + 1, b + 1))) := by
  induction e using Sym2.ind with | _ u v =>
    rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.triangularLatticeGraph_adj, triangularDist_def,
      Prod.mk_sub_mk, triangularNorm_mk] at he
    have hcases : (x₁ - x₂ = 1 ∧ y₁ - y₂ = 0) ∨ (x₁ - x₂ = -1 ∧ y₁ - y₂ = 0) ∨
        (x₁ - x₂ = 0 ∧ y₁ - y₂ = 1) ∨ (x₁ - x₂ = 0 ∧ y₁ - y₂ = -1) ∨
        (x₁ - x₂ = 1 ∧ y₁ - y₂ = 1) ∨ (x₁ - x₂ = -1 ∧ y₁ - y₂ = -1) := by omega
    rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left; exact ⟨x₂, y₂, by rw [show (x₁, y₁) = (x₂ + 1, y₂) from Prod.ext (by omega)
        (by omega), Sym2.eq_swap]⟩
    · left; exact ⟨x₁, y₁, by rw [show (x₂, y₂) = (x₁ + 1, y₁) from Prod.ext (by omega)
        (by omega)]⟩
    · right; left; exact ⟨x₂, y₂, by rw [show (x₁, y₁) = (x₂, y₂ + 1) from Prod.ext (by omega)
        (by omega), Sym2.eq_swap]⟩
    · right; left; exact ⟨x₁, y₁, by rw [show (x₂, y₂) = (x₁, y₁ + 1) from Prod.ext (by omega)
        (by omega)]⟩
    · right; right; exact ⟨x₂, y₂, by rw [show (x₁, y₁) = (x₂ + 1, y₂ + 1) from
        Prod.ext (by omega) (by omega), Sym2.eq_swap]⟩
    · right; right; exact ⟨x₁, y₁, by rw [show (x₂, y₂) = (x₁ + 1, y₁ + 1) from
        Prod.ext (by omega) (by omega)]⟩

private lemma openEdgeSegment_mk_coords {u v : ℤ × ℤ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openEdgeSegment s(u, v)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (triBasisEquiv p).1 = (1 - θ) * u.1 + θ * v.1 ∧
      (triBasisEquiv p).2 = (1 - θ) * u.2 + θ * v.2 := by
  rw [openEdgeSegment_mk, openSegment_eq_image] at hp; rcases hp with ⟨θ, ⟨h0, h1⟩, rfl⟩
  refine ⟨θ, h0, h1, ?_, ?_⟩ <;> simp only [map_add, map_smul, triBasisEquiv_triLatticeEmbed,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

private lemma mem_openEdgeSegment_coords {e : Sym2 (ℤ × ℤ)}
    (he : e ∈ SimpleGraph.triangularLatticeGraph.edgeSet) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openEdgeSegment e) :
    (∃ a b : ℤ, e = s((a, b), (a + 1, b)) ∧ (a : ℝ) < (triBasisEquiv p).1 ∧
      (triBasisEquiv p).1 < a + 1 ∧ (triBasisEquiv p).2 = b) ∨
    (∃ a b : ℤ, e = s((a, b), (a, b + 1)) ∧ (triBasisEquiv p).1 = a ∧
      (b : ℝ) < (triBasisEquiv p).2 ∧ (triBasisEquiv p).2 < b + 1) ∨
    (∃ a b : ℤ, e = s((a, b), (a + 1, b + 1)) ∧ (a : ℝ) < (triBasisEquiv p).1 ∧
      (triBasisEquiv p).1 < a + 1 ∧ (b : ℝ) < (triBasisEquiv p).2 ∧
      (triBasisEquiv p).2 < b + 1 ∧ (triBasisEquiv p).2 - (triBasisEquiv p).1 = b - a) := by
  rcases mem_triangularLatticeGraph_edgeSet_cases he with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ |
    ⟨a, b, rfl⟩ <;> obtain ⟨θ, h0, h1, hx, hy⟩ := openEdgeSegment_mk_coords hp <;>
    simp only [Int.cast_add, Int.cast_one] at hx hy
  exacts [Or.inl ⟨a, b, rfl, by linarith, by linarith, by linarith⟩,
    Or.inr (Or.inl ⟨a, b, rfl, by linarith, by linarith, by linarith⟩),
    Or.inr (Or.inr ⟨a, b, rfl, by linarith, by linarith, by linarith, by linarith, by linarith⟩)]

/-- The open interior of any unit triangle cell is disjoint from the open segment of every edge
of `SimpleGraph.triangularLatticeGraph`. -/
theorem TriCell.disjoint_openInterior_openEdgeSegment (t : TriCell) {e : Sym2 (ℤ × ℤ)}
    (he : e ∈ SimpleGraph.triangularLatticeGraph.edgeSet) :
    Disjoint t.openInterior (openEdgeSegment e) := by
  rw [Set.disjoint_left]; intro p hpt hpe; rcases t with ⟨o, ⟨a, b⟩⟩
  have hxy := openInterior_anchor_bounds hpt
  have hdiff : (b : ℝ) - a - 1 < (triBasisEquiv p).2 - (triBasisEquiv p).1 ∧
      (triBasisEquiv p).2 - (triBasisEquiv p).1 < (b : ℝ) - a + 1 ∧
      (triBasisEquiv p).2 - (triBasisEquiv p).1 ≠ (b : ℝ) - a := by
    cases o
    · rw [TriCell.mem_openInterior_up] at hpt
      exact ⟨by linarith [hpt.2.2.2.2], by linarith [hpt.2.2.2.2], by linarith [hpt.2.2.2.2]⟩
    · rw [TriCell.mem_openInterior_down] at hpt
      exact ⟨by linarith [hpt.2.2.2.2], by linarith [hpt.2.2.2.2], by linarith [hpt.2.2.2.2]⟩
  rcases mem_openEdgeSegment_coords he hpe with
    ⟨_, b', _, _, _, hy⟩ | ⟨a', _, _, hx, _, _⟩ | ⟨a', b', _, _, _, _, _, hyx⟩
  · exact not_int_cast_mem_open_unit_interval hxy.2.2.1 hxy.2.2.2 hy
  · exact not_int_cast_mem_open_unit_interval hxy.1 hxy.2.1 hx
  · have hlt : b - a - 1 < b' - a' :=
      Int.cast_lt.mp (by push_cast; linarith [hdiff.1, hyx] :
        ((b - a - 1 : ℤ) : ℝ) < ((b' - a' : ℤ) : ℝ))
    have hgt : b' - a' < b - a + 1 :=
      Int.cast_lt.mp (by push_cast; linarith [hdiff.2.1, hyx] :
        ((b' - a' : ℤ) : ℝ) < ((b - a + 1 : ℤ) : ℝ))
    exact hdiff.2.2 (hyx.trans (by exact_mod_cast (show b' - a' = b - a by omega)))

/-- Two lattice edges in `SimpleGraph.triangularLatticeGraph` whose open segments intersect must be
equal. -/
theorem eq_of_not_disjoint_openEdgeSegment {e₁ e₂ : Sym2 (ℤ × ℤ)}
    (he1 : e₁ ∈ SimpleGraph.triangularLatticeGraph.edgeSet)
    (he2 : e₂ ∈ SimpleGraph.triangularLatticeGraph.edgeSet)
    (hnd : ¬ Disjoint (openEdgeSegment e₁) (openEdgeSegment e₂)) : e₁ = e₂ := by
  rw [Set.not_disjoint_iff] at hnd; rcases hnd with ⟨p, hp1, hp2⟩
  rcases mem_openEdgeSegment_coords he1 hp1 with ⟨a₁, b₁, rfl, h1x1, h1x2, h1y⟩ |
    ⟨a₁, b₁, rfl, h1x, h1y1, h1y2⟩ | ⟨a₁, b₁, rfl, h1x1, h1x2, h1y1, h1y2, _⟩ <;>
  rcases mem_openEdgeSegment_coords he2 hp2 with ⟨a₂, b₂, rfl, h2x1, h2x2, h2y⟩ |
    ⟨a₂, b₂, rfl, h2x, h2y1, h2y2⟩ | ⟨a₂, b₂, rfl, h2x1, h2x2, h2y1, h2y2, _⟩
  · rw [int_eq_of_mem_open_unit_interval h1x1 h1x2 h2x1 h2x2,
      Int.cast_injective (h1y.symm.trans h2y)]
  · exact (not_int_cast_mem_open_unit_interval h1x1 h1x2 h2x).elim
  · exact (not_int_cast_mem_open_unit_interval h2y1 h2y2 h1y).elim
  · exact (not_int_cast_mem_open_unit_interval h2x1 h2x2 h1x).elim
  · rw [Int.cast_injective (h1x.symm.trans h2x),
      int_eq_of_mem_open_unit_interval h1y1 h1y2 h2y1 h2y2]
  · exact (not_int_cast_mem_open_unit_interval h2x1 h2x2 h1x).elim
  · exact (not_int_cast_mem_open_unit_interval h1y1 h1y2 h2y).elim
  · exact (not_int_cast_mem_open_unit_interval h1x1 h1x2 h2x).elim
  · rw [int_eq_of_mem_open_unit_interval h1x1 h1x2 h2x1 h2x2,
      int_eq_of_mem_open_unit_interval h1y1 h1y2 h2y1 h2y2]

namespace Lozenge

/-- Open Euclidean interior of a lozenge (or finite cell set) `L : Finset TriCell`, defined as the
union of cell interiors in `L` and open segments of edges shared by distinct cells in `L`. -/
noncomputable def openInterior (L : Finset TriCell) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (⋃ t ∈ L, t.openInterior) ∪
    ⋃ t₁ ∈ L, ⋃ t₂ ∈ L, ⋃ (_ : t₁ ≠ t₂), ⋃ e ∈ t₁.edges ∩ t₂.edges, openEdgeSegment e

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.Lozenge.openInterior`. -/
lemma openInterior_def (L : Finset TriCell) :
    openInterior L = (⋃ t ∈ L, t.openInterior) ∪
      ⋃ t₁ ∈ L, ⋃ t₂ ∈ L, ⋃ (_ : t₁ ≠ t₂), ⋃ e ∈ t₁.edges ∩ t₂.edges, openEdgeSegment e := by rfl

/-- Membership characterization for `PaperLib.Combinatorics.Grid.Lozenge.openInterior`. -/
theorem mem_openInterior {L : Finset TriCell} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ openInterior L ↔ (∃ t ∈ L, p ∈ t.openInterior) ∨
      (∃ t₁ ∈ L, ∃ t₂ ∈ L, t₁ ≠ t₂ ∧ ∃ e ∈ t₁.edges, e ∈ t₂.edges ∧ p ∈ openEdgeSegment e) := by
  simp only [openInterior_def, Set.mem_union, Set.mem_iUnion, Finset.mem_inter, exists_prop,
    and_assoc]

/-- Explicit formula for `Lozenge.openInterior` on `{t₁, t₂}` sharing edge `s(u, v)`. -/
theorem openInterior_pair {t₁ t₂ : TriCell} (h : triDualGraph.Adj t₁ t₂) {u v : ℤ × ℤ}
    (he : t₁.sharedEdge t₂ h = s(u, v)) :
    openInterior {t₁, t₂} =
      t₁.openInterior ∪ t₂.openInterior ∪
        openSegment ℝ (triLatticeEmbed u) (triLatticeEmbed v) := by
  ext p; rw [mem_openInterior]; simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_union]
  constructor
  · rintro (⟨t, rfl | rfl, hpt⟩ | ⟨a, ha, b, hb, hab, e, he1, he2, hpe⟩)
    · exact Or.inl (Or.inl hpt)
    · exact Or.inl (Or.inr hpt)
    · right; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · rwa [TriCell.sharedEdge_eq_of_mem h he1 he2, he, openEdgeSegment_mk] at hpe
      · rwa [TriCell.sharedEdge_eq_of_mem h he2 he1, he, openEdgeSegment_mk] at hpe
      · exact (hab rfl).elim
  · rintro ((hpt | hpt) | hpe)
    · exact Or.inl ⟨t₁, Or.inl rfl, hpt⟩
    · exact Or.inl ⟨t₂, Or.inr rfl, hpt⟩
    · right; refine ⟨t₁, Or.inl rfl, t₂, Or.inr rfl, h.ne, s(u, v), ?_, ?_, ?_⟩
      · rw [← he]; exact TriCell.sharedEdge_mem_left h
      · rw [← he]; exact TriCell.sharedEdge_mem_right h
      · rwa [openEdgeSegment_mk]

/-- Every lozenge has nonempty open interior. -/
theorem openInterior_nonempty {L : Finset TriCell} (hL : IsLozenge L) :
    (openInterior L).Nonempty := by
  rcases hL with ⟨t₁, _, _, rfl⟩; rcases t₁.openInterior_nonempty with ⟨p, hp⟩
  exact ⟨p, mem_openInterior.mpr (Or.inl ⟨t₁, Finset.mem_insert_self t₁ _, hp⟩)⟩

/-- The open interior of any cell set `L` lies inside the union of the closed triangles of `L`. -/
theorem openInterior_subset_union_closedTriangle (L : Finset TriCell) :
    openInterior L ⊆ ⋃ t ∈ L, t.closedTriangle := by
  intro p hp; rw [mem_openInterior] at hp
  rcases hp with ⟨t, ht, hpt⟩ | ⟨t₁, ht₁, _, _, _, e, he1, _, hpe⟩
  · exact Set.mem_iUnion₂.mpr ⟨t, ht, TriCell.openInterior_subset_closedTriangle t hpt⟩
  · refine Set.mem_iUnion₂.mpr ⟨t₁, ht₁, ?_⟩; induction e using Sym2.ind with | _ u v =>
    obtain ⟨hu, hv, _⟩ := TriCell.pair_mem_edges_iff.mp he1; rw [openEdgeSegment_mk] at hpe
    exact (convex_convexHull ℝ _).openSegment_subset
      (TriCell.triLatticeEmbed_mem_closedTriangle hu)
      (TriCell.triLatticeEmbed_mem_closedTriangle hv) hpe

/-- Disjoint sets of triangle cells (in particular, any two disjoint lozenges) have disjoint open
interiors. -/
theorem openInterior_disjoint_of_disjoint {L₁ L₂ : Finset TriCell} (hdisj : Disjoint L₁ L₂) :
    Disjoint (openInterior L₁) (openInterior L₂) := by
  rw [Set.disjoint_left]; intro p hp1 hp2; rw [mem_openInterior] at hp1 hp2
  rcases hp1 with ⟨t₁, ht₁, hpt₁⟩ | ⟨a₁, ha₁, b₁, hb₁, hab₁, e₁, he1a, he1b, hpe1⟩
  · rcases hp2 with ⟨t₂, ht₂, hpt₂⟩ | ⟨a₂, _, _, _, _, e₂, he2a, _, hpe2⟩
    · have hne : t₁ ≠ t₂ := fun h ↦ Finset.disjoint_left.mp hdisj ht₁ (by rwa [h])
      exact Set.disjoint_left.mp (TriCell.openInterior_disjoint_of_ne hne) hpt₁ hpt₂
    · exact Set.disjoint_left.mp
        (t₁.disjoint_openInterior_openEdgeSegment (TriCell.mem_edgeSet_of_mem_edges he2a))
        hpt₁ hpe2
  · rcases hp2 with ⟨t₂, _, hpt₂⟩ | ⟨a₂, ha₂, b₂, hb₂, hab₂, e₂, he2a, he2b, hpe2⟩
    · exact Set.disjoint_left.mp
        (t₂.disjoint_openInterior_openEdgeSegment (TriCell.mem_edgeSet_of_mem_edges he1a))
        hpt₂ hpe1
    · have heq : e₁ = e₂ := eq_of_not_disjoint_openEdgeSegment
        (TriCell.mem_edgeSet_of_mem_edges he1a) (TriCell.mem_edgeSet_of_mem_edges he2a)
        (Set.not_disjoint_iff.mpr ⟨p, hpe1, hpe2⟩)
      subst heq
      rcases exists_two_triCells_mem_edges hab₁ he1a he1b he2a with rfl | rfl
      · exact Finset.disjoint_left.mp hdisj ha₁ ha₂
      · exact Finset.disjoint_left.mp hdisj hb₁ ha₂

end Lozenge

end Lozenges

end PaperLib.Combinatorics.Grid

/-! ### Lozenge Tilings over `Finpartition` -/

open _root_.Finpartition

namespace PaperLib.Finpartition

open PaperLib.Combinatorics.Grid

section LozengeTiling

/-- A finite partition `P` of a finite triangle-cell region `R : Finset TriCell` is a lozenge
tiling if every part `L ∈ P.parts` is a lozenge. -/
def IsLozengeTiling {R : Finset TriCell} (P : Finpartition R) : Prop := ∀ L ∈ P.parts, IsLozenge L

/-- Definitional unfolding of `PaperLib.Finpartition.IsLozengeTiling`. -/
lemma isLozengeTiling_def {R : Finset TriCell} (P : Finpartition R) :
    IsLozengeTiling P = ∀ L ∈ P.parts, IsLozenge L := by rfl

@[grind =] lemma isLozengeTiling_iff {R : Finset TriCell} {P : Finpartition R} :
    IsLozengeTiling P ↔ ∀ L ∈ P.parts, IsLozenge L := Iff.rfl

/-- Any finite region admitting a lozenge tiling has even cardinality. -/
theorem IsLozengeTiling.even_card_region {R : Finset TriCell} {P : Finpartition R}
    (hP : IsLozengeTiling P) : Even #R := by
  have hsum : ∑ L ∈ P.parts, #L = #R := P.sum_card_parts
  rw [Finset.sum_congr rfl fun L hL ↦ (hP L hL).card_eq_two, Finset.sum_const, smul_eq_mul] at hsum
  exact ⟨#P.parts, by omega⟩

private lemma card_filter_orientation_eq_parts {R : Finset TriCell} {P : Finpartition R}
    (hP : IsLozengeTiling P) (o : TriOrientation) :
    #(R.filter fun t ↦ t.orientation = o) = #P.parts := by
  have hdisj : (P.parts : Set (Finset TriCell)).PairwiseDisjoint
      fun L ↦ L.filter fun t ↦ t.orientation = o := fun A hA B hB hAB ↦
    (P.disjoint hA hB hAB).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hfilt : R.filter (fun t ↦ t.orientation = o) =
      P.parts.biUnion fun L ↦ L.filter fun t ↦ t.orientation = o := by
    rw [← Finset.filter_biUnion]
    exact congrArg (fun s : Finset TriCell ↦ s.filter fun t ↦ t.orientation = o)
      P.biUnion_parts.symm
  rw [hfilt, Finset.card_biUnion hdisj]
  have hpart : ∀ L ∈ P.parts, #(L.filter fun t ↦ t.orientation = o) = 1 := fun L hL ↦ by
    cases o <;> [exact (hP L hL).card_up_eq_one; exact (hP L hL).card_down_eq_one]
  rw [Finset.sum_congr rfl hpart, Finset.sum_const, smul_eq_mul, mul_one]

/-- Any finite region admitting a lozenge tiling has equally many `up` and `down` triangles. -/
theorem IsLozengeTiling.card_up_eq_card_down {R : Finset TriCell} {P : Finpartition R}
    (hP : IsLozengeTiling P) :
    #(R.filter fun t ↦ t.orientation = .up) = #(R.filter fun t ↦ t.orientation = .down) :=
  (card_filter_orientation_eq_parts hP .up).trans (card_filter_orientation_eq_parts hP .down).symm

/-- The distinct lozenges of any `Finpartition R` have pairwise disjoint open Euclidean
interiors. -/
theorem pairwiseDisjoint_lozengeOpenInterior {R : Finset TriCell} (P : Finpartition R) :
    (P.parts : Set (Finset TriCell)).PairwiseDisjoint Lozenge.openInterior :=
  fun _ hL₁ _ hL₂ hne ↦ Lozenge.openInterior_disjoint_of_disjoint (P.disjoint hL₁ hL₂ hne)

/-- The finite set of all lozenge tilings of a finite region `R : Finset TriCell`. -/
noncomputable def lozengeTilings (R : Finset TriCell) : Finset (Finpartition R) :=
  @Finset.filter _ IsLozengeTiling (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `PaperLib.Finpartition.lozengeTilings`. -/
lemma lozengeTilings_def (R : Finset TriCell) :
    lozengeTilings R = @Finset.filter _ IsLozengeTiling (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] lemma mem_lozengeTilings {R : Finset TriCell} {P : Finpartition R} :
    P ∈ lozengeTilings R ↔ IsLozengeTiling P := by
  simp only [lozengeTilings_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A finite triangle-cell region of odd cardinality admits no lozenge tilings. -/
theorem lozengeTilings_eq_empty_of_odd {R : Finset TriCell} (hR : Odd #R) : lozengeTilings R = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hP ↦ by
    rcases (mem_lozengeTilings.mp hP).even_card_region with ⟨m, hm⟩; rcases hR with ⟨k, hk⟩; omega

/-- A finite triangle-cell region with unequal numbers of `up` and `down` triangles admits no
lozenge tilings. -/
theorem lozengeTilings_eq_empty_of_card_up_ne_card_down {R : Finset TriCell}
    (hne : #(R.filter fun t ↦ t.orientation = .up) ≠ #(R.filter fun t ↦ t.orientation = .down)) :
    lozengeTilings R = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hP ↦
    hne (mem_lozengeTilings.mp hP).card_up_eq_card_down

end LozengeTiling

section Witnesses

/-- Positive witness: `{up (0, 0), down (0, 0)}` is a left-tilted lozenge and admits a lozenge
tiling. -/
theorem isLozengeTiling_indiscrete_zero :
    ∃ P : Finpartition ({⟨.up, (0, 0)⟩, ⟨.down, (0, 0)⟩} : Finset TriCell),
      IsLozengeTiling P := by
  have hne : ({⟨.up, (0, 0)⟩, ⟨.down, (0, 0)⟩} : Finset TriCell) ≠ ⊥ := by decide
  refine ⟨_root_.Finpartition.indiscrete hne, fun L hL ↦ ?_⟩
  rw [_root_.Finpartition.indiscrete_parts, Finset.mem_singleton] at hL
  rw [hL, isLozenge_pair_iff, ← mem_triCell_neighbors]; simp

/-- Positive witness: `lozengeTilings {up (0, 0), down (0, 0)}` is nonempty. -/
theorem lozengeTilings_pair_zero_nonempty :
    (lozengeTilings ({⟨.up, (0, 0)⟩, ⟨.down, (0, 0)⟩} : Finset TriCell)).Nonempty := by
  rcases isLozengeTiling_indiscrete_zero with ⟨P, hP⟩; exact ⟨P, mem_lozengeTilings.mpr hP⟩

/-- The $6$-cell unit hexagon surrounding lattice vertex `(0, 0)`. -/
def unitHexagonCells : Finset TriCell :=
  {⟨.up, (0, 0)⟩, ⟨.down, (0, 0)⟩, ⟨.up, (-1, 0)⟩,
   ⟨.down, (-1, -1)⟩, ⟨.up, (-1, -1)⟩, ⟨.down, (0, -1)⟩}

private def unitHexPartition (parts : Finset (Finset TriCell))
    (hdisj : ∀ A ∈ parts, ∀ B ∈ parts, A ≠ B → Disjoint A B)
    (hsup : parts.sup id = unitHexagonCells) (hbot : ⊥ ∉ parts) :
    Finpartition unitHexagonCells :=
  ⟨parts, Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦ hdisj A hA B hB hne,
    hsup, hbot⟩

/-- Non-vacuity witness: the unit hexagon `unitHexagonCells` admits at least two distinct lozenge
tilings. -/
instance instNontrivialLozengeTilingUnitHexagon :
    Nontrivial {P : Finpartition unitHexagonCells // IsLozengeTiling P} := by
  let parts₁ : Finset (Finset TriCell) :=
    {{⟨.up, (0, 0)⟩, ⟨.down, (0, 0)⟩}, {⟨.up, (-1, 0)⟩, ⟨.down, (-1, -1)⟩},
     {⟨.up, (-1, -1)⟩, ⟨.down, (0, -1)⟩}}
  let parts₂ : Finset (Finset TriCell) :=
    {{⟨.down, (0, 0)⟩, ⟨.up, (-1, 0)⟩}, {⟨.down, (-1, -1)⟩, ⟨.up, (-1, -1)⟩},
     {⟨.down, (0, -1)⟩, ⟨.up, (0, 0)⟩}}
  let P₁ := unitHexPartition parts₁ (fun A hA B hB hne ↦ by
    simp only [parts₁, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide) (by decide) (by decide)
  let P₂ := unitHexPartition parts₂ (fun A hA B hB hne ↦ by
    simp only [parts₂, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide) (by decide) (by decide)
  have hP₁ : IsLozengeTiling P₁ := fun L hL ↦ by
    simp only [P₁, unitHexPartition, parts₁, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl <;> rw [isLozenge_pair_iff, ← mem_triCell_neighbors] <;> simp
  have hP₂ : IsLozengeTiling P₂ := fun L hL ↦ by
    simp only [P₂, unitHexPartition, parts₂, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl <;> rw [isLozenge_pair_iff, ← mem_triCell_neighbors] <;> simp
  refine ⟨⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩, fun hEq ↦ ?_⟩
  have hparts : P₁.parts = P₂.parts := congrArg (fun X ↦ X.1.parts) hEq
  have hmem : ({⟨.up, (0, 0)⟩, ⟨.down, (0, 0)⟩} : Finset TriCell) ∈ P₁.parts := by
    simp [P₁, unitHexPartition, parts₁]
  rw [hparts] at hmem; revert hmem; decide

/-- Negative witness: the singleton triangle cell `{up (0, 0)}` admits no lozenge tilings. -/
theorem lozengeTilings_singleton_up_zero :
    lozengeTilings ({⟨.up, (0, 0)⟩} : Finset TriCell) = ∅ :=
  lozengeTilings_eq_empty_of_odd ⟨0, by simp⟩

/-- Negative witness: the unbalanced even-cardinality pair `{up (0, 0), up (1, 0)}` admits no
lozenge tilings. -/
theorem lozengeTilings_unbalanced_pair_up :
    lozengeTilings ({⟨.up, (0, 0)⟩, ⟨.up, (1, 0)⟩} : Finset TriCell) = ∅ :=
  lozengeTilings_eq_empty_of_card_up_ne_card_down (by decide)

/-- Negative witness: the balanced but non-adjacent pair `{up (0, 0), down (2, 0)}` is not a
lozenge. -/
theorem not_isLozenge_nonadj_balanced_pair :
    ¬ IsLozenge ({⟨.up, (0, 0)⟩, ⟨.down, (2, 0)⟩} : Finset TriCell) := by
  rw [isLozenge_pair_iff, ← mem_triCell_neighbors]; decide
end Witnesses
end PaperLib.Finpartition
