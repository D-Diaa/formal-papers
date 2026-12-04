module

public import PaperLib.Combinatorics.Grid.TriangularLattice
public import Mathlib.Algebra.Field.NegOnePow
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Planar Triangular Lattice Lozenges, Kasteleyn Gauge Weights, and Height Functions

This module builds reusable combinatorial infrastructure on top of
`SimpleGraph.triangularLatticeGraph` ($\mathbb{Z} \times \mathbb{Z}$) for planar lozenge tilings
and dimer coverings:

1. **Shifted real embedding and triangular real norm**: `toShiftedReal` embeds each lattice
   vertex $(x, s) \in \mathbb{Z} \times \mathbb{Z}$ as $(x - 1/2, s) \in \mathbb{R} \times
   \mathbb{R}$, and `triangularRealNorm` bridges `Combinatorics.Grid.triangularNorm` and
   `Combinatorics.Grid.triangularDist` to $\mathbb{R} \times \mathbb{R}$.
2. **Blue and white triangles, dual adjacency, and lozenge types**: encodes the bicolored
   triangular faces `blueTriangleVertices` and `whiteTriangleVertices`, the bipartite dual
   adjacency relation `DualAdj` (equivalent to sharing two vertices), explicit $3$-element
   `dualNeighbors`, the three tile orientations `LozengeType` (`typeI | typeII | typeIII`), and
   the $4$-vertex lozenge vertex sets `lozengeVertices`.
3. **Kasteleyn weights, exact gauge factorization, and 6-cycle sign condition**: defines the
   signed Kasteleyn weight `kasteleynWeight` ($+1$ for `typeIII`, $-1$ for `typeI`/`typeII`, $0$
   otherwise), proves the exact gauge factorization
   `kasteleynWeight w b = (w.2.negOnePow : ℤ) * (b.2.negOnePow : ℤ)` on dual edges, deduces unit
   product $+1$ on arbitrary closed bipartite dual cycles and on the $6$-cycle `vertexDualCycle v`
   around any vertex $v$ ($4$ edges of weight $-1$ and $2$ edges of weight $+1$), and proves the
   discrete Kasteleyn operator identity.
4. **Discrete height functions and matching compatibility**: defines `IsDiscreteHeightOn` and
   `IsLozengeHeightCompatible`, proves edge-increment `_iff` characterizations for all three
   lozenge types, and verifies positive and negative witnesses on the unit hexagon
   `Combinatorics.Grid.triangularBall (0, 0) 1`.

## Main declarations

- `Combinatorics.LozengeTiling.toShiftedReal`, `Combinatorics.LozengeTiling.triangularRealNorm`,
  `Combinatorics.LozengeTiling.triangularNorm_cast_eq_triangularRealNorm`,
  `Combinatorics.LozengeTiling.triangularLatticeGraph_adj_iff_toShiftedReal`: shifted real
  embedding and norm/distance bridge.
- `Combinatorics.LozengeTiling.blueTriangleVertices`,
  `Combinatorics.LozengeTiling.whiteTriangleVertices`,
  `Combinatorics.LozengeTiling.DualAdj`, `Combinatorics.LozengeTiling.dualNeighbors`,
  `Combinatorics.LozengeTiling.dualAdj_iff_card_inter_eq_two`: bicolored triangular faces and
  bipartite dual adjacency.
- `Combinatorics.LozengeTiling.LozengeType`,
  `Combinatorics.LozengeTiling.blueOfLozengeType`,
  `Combinatorics.LozengeTiling.lozengeTypeOf`,
  `Combinatorics.LozengeTiling.lozengeVertices`,
  `Combinatorics.LozengeTiling.card_lozengeVertices_eq_four_iff`: lozenge orientations and
  $4$-vertex rhombi.
- `Combinatorics.LozengeTiling.kasteleynWeight`,
  `Combinatorics.LozengeTiling.kasteleynWeight_eq_negOnePow_mul`,
  `Combinatorics.LozengeTiling.kasteleynWeight_cast_eq_neg_one_zpow`,
  `Combinatorics.LozengeTiling.vertexDualCycle`,
  `Combinatorics.LozengeTiling.vertexDualCycle_count_neg_one`,
  `Combinatorics.LozengeTiling.vertexDualCycle_prod_weights`,
  `Combinatorics.LozengeTiling.kasteleynWeight_closed_walk_prod_eq_one`,
  `Combinatorics.LozengeTiling.sum_dualNeighbors_kasteleynWeight_mul`: Kasteleyn weights, gauge
  factorization, and face/cycle sign identities.
- `Combinatorics.LozengeTiling.IsDiscreteHeightOn`,
  `Combinatorics.LozengeTiling.IsLozengeHeightCompatible`,
  `Combinatorics.LozengeTiling.isDiscreteHeightOn_lozengeVertices_of_compatible`: discrete height
  functions, lozenge edge-increment equivalences, and unit-hexagon witnesses.
-/

@[expose] public section

namespace Combinatorics.LozengeTiling

open Combinatorics.Grid SimpleGraph

/-! ### 1. Shifted real embedding and triangular real norm -/

/-- Shifted planar real embedding $(x, s) \mapsto (x - 1/2, s)$ sending integer labels in
$\mathbb{Z} \times \mathbb{Z}$ to half-integer-shifted lattice vertices in
$(\mathbb{Z} + 1/2) \times \mathbb{Z} \subset \mathbb{R} \times \mathbb{R}$. -/
noncomputable def toShiftedReal (v : ℤ × ℤ) : ℝ × ℝ :=
  ((v.1 : ℝ) - 1 / 2, (v.2 : ℝ))

/-- Definitional unfolding of `toShiftedReal`. -/
lemma toShiftedReal_def (v : ℤ × ℤ) :
    toShiftedReal v = ((v.1 : ℝ) - 1 / 2, (v.2 : ℝ)) := rfl

@[simp, grind =]
lemma toShiftedReal_fst (v : ℤ × ℤ) : (toShiftedReal v).1 = (v.1 : ℝ) - 1 / 2 := rfl

@[simp, grind =]
lemma toShiftedReal_snd (v : ℤ × ℤ) : (toShiftedReal v).2 = (v.2 : ℝ) := rfl

@[simp, grind =]
lemma toShiftedReal_mk (x s : ℤ) :
    toShiftedReal (x, s) = ((x : ℝ) - 1 / 2, (s : ℝ)) := rfl

/-- The shifted real embedding `toShiftedReal` is injective. -/
lemma toShiftedReal_injective : Function.Injective toShiftedReal := by
  intro p q hpq
  have h1 : (p.1 : ℝ) - 1 / 2 = (q.1 : ℝ) - 1 / 2 := congrArg Prod.fst hpq
  have h2 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Prod.snd hpq
  have hp1 : p.1 = q.1 := by exact_mod_cast (sub_left_inj.mp h1)
  have hp2 : p.2 = q.2 := by exact_mod_cast h2
  exact Prod.ext hp1 hp2

/-- Differences under `toShiftedReal` coincide with integer coordinate differences cast to
$\mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
lemma toShiftedReal_sub (p q : ℤ × ℤ) :
    toShiftedReal p - toShiftedReal q = (((p.1 - q.1 : ℤ) : ℝ), ((p.2 - q.2 : ℤ) : ℝ)) := by
  ext <;> simp [toShiftedReal_def]

/-- Real hexagonal norm $\max(\max(|u_1|, |u_2|), |u_1 - u_2|)$ on $\mathbb{R} \times \mathbb{R}$.
-/
noncomputable def triangularRealNorm (u : ℝ × ℝ) : ℝ :=
  max (max |u.1| |u.2|) |u.1 - u.2|

/-- Definitional unfolding of `triangularRealNorm`. -/
lemma triangularRealNorm_def (u : ℝ × ℝ) :
    triangularRealNorm u = max (max |u.1| |u.2|) |u.1 - u.2| := rfl

@[simp, grind =]
lemma triangularRealNorm_mk (x y : ℝ) :
    triangularRealNorm (x, y) = max (max |x| |y|) |x - y| := rfl

@[simp, grind =]
lemma triangularRealNorm_zero : triangularRealNorm (0 : ℝ × ℝ) = 0 := by
  simp [triangularRealNorm_def]

/-- `triangularRealNorm` is everywhere nonnegative. -/
lemma triangularRealNorm_nonneg (u : ℝ × ℝ) : 0 ≤ triangularRealNorm u := by
  rw [triangularRealNorm_def]
  exact le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))

@[simp, grind =]
lemma triangularRealNorm_neg (u : ℝ × ℝ) : triangularRealNorm (-u) = triangularRealNorm u := by
  rcases u with ⟨x, y⟩
  simp only [Prod.neg_mk, triangularRealNorm_mk, abs_neg]
  rw [show |-x - -y| = |x - y| by rw [← abs_neg]; ring_nf]

@[simp, grind =]
lemma triangularRealNorm_eq_zero_iff {u : ℝ × ℝ} :
    triangularRealNorm u = 0 ↔ u = 0 := by
  rcases u with ⟨x, y⟩
  rw [triangularRealNorm_mk, Prod.mk_eq_zero]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : |x| ≤ 0 := (le_max_left _ _).trans ((le_max_left _ _).trans h.le)
    have h2 : |y| ≤ 0 := (le_max_right _ _).trans ((le_max_left _ _).trans h.le)
    exact ⟨abs_nonpos_iff.mp h1, abs_nonpos_iff.mp h2⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Triangle inequality for `triangularRealNorm`. -/
lemma triangularRealNorm_add_le (u v : ℝ × ℝ) :
    triangularRealNorm (u + v) ≤ triangularRealNorm u + triangularRealNorm v := by
  rw [triangularRealNorm_def]
  have hu1 : |u.1| ≤ triangularRealNorm u :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hu2 : |u.2| ≤ triangularRealNorm u :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hu3 : |u.1 - u.2| ≤ triangularRealNorm u := le_max_right _ _
  have hv1 : |v.1| ≤ triangularRealNorm v :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hv2 : |v.2| ≤ triangularRealNorm v :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hv3 : |v.1 - v.2| ≤ triangularRealNorm v := le_max_right _ _
  refine max_le (max_le ?_ ?_) ?_
  · calc |(u + v).1| = |u.1 + v.1| := rfl
      _ ≤ |u.1| + |v.1| := abs_add_le _ _
      _ ≤ triangularRealNorm u + triangularRealNorm v := add_le_add hu1 hv1
  · calc |(u + v).2| = |u.2 + v.2| := rfl
      _ ≤ |u.2| + |v.2| := abs_add_le _ _
      _ ≤ triangularRealNorm u + triangularRealNorm v := add_le_add hu2 hv2
  · have hsub : (u + v).1 - (u + v).2 = (u.1 - u.2) + (v.1 - v.2) := by
      change u.1 + v.1 - (u.2 + v.2) = u.1 - u.2 + (v.1 - v.2)
      ring
    rw [hsub]
    calc |(u.1 - u.2) + (v.1 - v.2)| ≤ |u.1 - u.2| + |v.1 - v.2| := abs_add_le _ _
      _ ≤ triangularRealNorm u + triangularRealNorm v := add_le_add hu3 hv3

/-- Exact bridge casting `Combinatorics.Grid.triangularNorm` to `triangularRealNorm`. -/
theorem triangularNorm_cast_eq_triangularRealNorm (p : ℤ × ℤ) :
    (triangularNorm p : ℝ) = triangularRealNorm ((p.1 : ℝ), (p.2 : ℝ)) := by
  rcases p with ⟨x, y⟩
  rw [triangularNorm_mk, triangularRealNorm_mk, Nat.cast_max, Nat.cast_max,
    ← Int.cast_natCast, Int.natCast_natAbs, ← Int.cast_natCast, Int.natCast_natAbs,
    ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_abs, Int.cast_abs]
  push_cast
  rfl

/-- Exact bridge casting `Combinatorics.Grid.triangularDist` to `triangularRealNorm` of the
difference under `toShiftedReal`. -/
theorem triangularDist_cast_eq_triangularRealNorm (p q : ℤ × ℤ) :
    (triangularDist p q : ℝ) = triangularRealNorm (toShiftedReal p - toShiftedReal q) := by
  rw [triangularDist_def, triangularNorm_cast_eq_triangularRealNorm, toShiftedReal_sub,
    Prod.fst_sub, Prod.snd_sub]

/-- Adjacency in `SimpleGraph.triangularLatticeGraph` is equivalent to unit `triangularRealNorm`
separation in shifted real coordinates. -/
theorem triangularLatticeGraph_adj_iff_toShiftedReal (p q : ℤ × ℤ) :
    triangularLatticeGraph.Adj p q ↔
      triangularRealNorm (toShiftedReal p - toShiftedReal q) = 1 := by
  rw [triangularLatticeGraph_adj, ← triangularDist_cast_eq_triangularRealNorm]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

/-! ### 2. Blue and white triangles, dual adjacency, and lozenges -/

/-- The three vertices of the blue triangle indexed by `b = (x, s) ∈ ℤ × ℤ`:
`{(x, s), (x + 1, s), (x + 1, s + 1)}` (corresponding in shifted coordinates to
`{(x - 1/2, s), (x + 1/2, s), (x + 1/2, s + 1)}`). -/
def blueTriangleVertices (b : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {b, (b.1 + 1, b.2), (b.1 + 1, b.2 + 1)}

/-- Definitional unfolding of `blueTriangleVertices`. -/
lemma blueTriangleVertices_def (b : ℤ × ℤ) :
    blueTriangleVertices b = {b, (b.1 + 1, b.2), (b.1 + 1, b.2 + 1)} := rfl

@[simp, grind =]
lemma mem_blueTriangleVertices {b v : ℤ × ℤ} :
    v ∈ blueTriangleVertices b ↔
      v = b ∨ v = (b.1 + 1, b.2) ∨ v = (b.1 + 1, b.2 + 1) := by
  simp [blueTriangleVertices_def]

@[simp, grind =]
lemma card_blueTriangleVertices (b : ℤ × ℤ) :
    (blueTriangleVertices b).card = 3 := by
  rw [blueTriangleVertices_def]
  repeat rw [Finset.card_insert_of_notMem
    (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega)]
  rfl

/-- The index `b` of a blue triangle is uniquely determined by its vertex set. -/
lemma blueTriangleVertices_injective : Function.Injective blueTriangleVertices := by
  intro b₁ b₂ h
  have hmem : b₁ ∈ blueTriangleVertices b₂ := h ▸ mem_blueTriangleVertices.mpr (Or.inl rfl)
  have hmem2 : b₂ ∈ blueTriangleVertices b₁ := h.symm ▸ mem_blueTriangleVertices.mpr (Or.inl rfl)
  rcases mem_blueTriangleVertices.mp hmem with h1 | h1 | h1 <;>
    rcases mem_blueTriangleVertices.mp hmem2 with h2 | h2 | h2 <;>
    rcases b₁ with ⟨x₁, y₁⟩ <;> rcases b₂ with ⟨x₂, y₂⟩ <;>
    simp only [Prod.mk.injEq] at h1 h2 ⊢ <;> omega

/-- Every pair of distinct vertices in a blue triangle is adjacent in
`SimpleGraph.triangularLatticeGraph`. -/
lemma blueTriangleVertices_pairwise_adj {b u v : ℤ × ℤ}
    (hu : u ∈ blueTriangleVertices b) (hv : v ∈ blueTriangleVertices b) (huv : u ≠ v) :
    triangularLatticeGraph.Adj u v := by
  rw [mem_blueTriangleVertices] at hu hv
  rw [triangularLatticeGraph_adj, triangularDist_def, triangularNorm_def]
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp_all [Prod.ext_iff]

/-- In shifted real coordinates, the midpoint of the bottom edge of blue triangle `b` is
`(b.1, b.2)`. -/
lemma blueTriangle_bottom_midpoint (b : ℤ × ℤ) :
    (toShiftedReal b + toShiftedReal (b.1 + 1, b.2)) / 2 = ((b.1 : ℝ), (b.2 : ℝ)) := by
  ext <;> simp [toShiftedReal_def]; ring

/-- The three vertices of the white triangle indexed by `w = (x, s) ∈ ℤ × ℤ`:
`{(x, s - 1), (x, s), (x + 1, s)}` (corresponding in shifted coordinates to
`{(x - 1/2, s - 1), (x - 1/2, s), (x + 1/2, s)}`). -/
def whiteTriangleVertices (w : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(w.1, w.2 - 1), w, (w.1 + 1, w.2)}

/-- Definitional unfolding of `whiteTriangleVertices`. -/
lemma whiteTriangleVertices_def (w : ℤ × ℤ) :
    whiteTriangleVertices w = {(w.1, w.2 - 1), w, (w.1 + 1, w.2)} := rfl

@[simp, grind =]
lemma mem_whiteTriangleVertices {w v : ℤ × ℤ} :
    v ∈ whiteTriangleVertices w ↔
      v = (w.1, w.2 - 1) ∨ v = w ∨ v = (w.1 + 1, w.2) := by
  simp [whiteTriangleVertices_def]

@[simp, grind =]
lemma card_whiteTriangleVertices (w : ℤ × ℤ) :
    (whiteTriangleVertices w).card = 3 := by
  rw [whiteTriangleVertices_def]
  repeat rw [Finset.card_insert_of_notMem
    (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega)]
  rfl

/-- The index `w` of a white triangle is uniquely determined by its vertex set. -/
lemma whiteTriangleVertices_injective : Function.Injective whiteTriangleVertices := by
  intro w₁ w₂ h
  have hmem : w₁ ∈ whiteTriangleVertices w₂ :=
    h ▸ mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl))
  have hmem2 : w₂ ∈ whiteTriangleVertices w₁ :=
    h.symm ▸ mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl))
  rcases mem_whiteTriangleVertices.mp hmem with h1 | h1 | h1 <;>
    rcases mem_whiteTriangleVertices.mp hmem2 with h2 | h2 | h2 <;>
    rcases w₁ with ⟨x₁, y₁⟩ <;> rcases w₂ with ⟨x₂, y₂⟩ <;>
    simp only [Prod.mk.injEq] at h1 h2 ⊢ <;> omega

/-- Every pair of distinct vertices in a white triangle is adjacent in
`SimpleGraph.triangularLatticeGraph`. -/
lemma whiteTriangleVertices_pairwise_adj {w u v : ℤ × ℤ}
    (hu : u ∈ whiteTriangleVertices w) (hv : v ∈ whiteTriangleVertices w) (huv : u ≠ v) :
    triangularLatticeGraph.Adj u v := by
  rw [mem_whiteTriangleVertices] at hu hv
  rw [triangularLatticeGraph_adj, triangularDist_def, triangularNorm_def]
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp_all [Prod.ext_iff]

/-- In shifted real coordinates, the midpoint of the top edge of white triangle `w` is
`(w.1, w.2)`. -/
lemma whiteTriangle_top_midpoint (w : ℤ × ℤ) :
    (toShiftedReal w + toShiftedReal (w.1 + 1, w.2)) / 2 = ((w.1 : ℝ), (w.2 : ℝ)) := by
  ext <;> simp [toShiftedReal_def]; ring

/-- Dual bipartite adjacency between white triangle `w` and blue triangle `b`:
`b = w` (type III), `b = (w.1, w.2 - 1)` (type I), or `b = (w.1 - 1, w.2 - 1)` (type II). -/
def DualAdj (w b : ℤ × ℤ) : Prop :=
  b = w ∨ b = (w.1, w.2 - 1) ∨ b = (w.1 - 1, w.2 - 1)

/-- Definitional unfolding of `DualAdj`. -/
lemma dualAdj_def (w b : ℤ × ℤ) :
    DualAdj w b ↔ b = w ∨ b = (w.1, w.2 - 1) ∨ b = (w.1 - 1, w.2 - 1) := Iff.rfl

/-- Decidable dual adjacency instance. -/
instance instDecidableRelDualAdj : DecidableRel DualAdj :=
  fun w b ↦ inferInstanceAs (Decidable (b = w ∨ b = (w.1, w.2 - 1) ∨ b = (w.1 - 1, w.2 - 1)))

/-- Explicit $3$-element `Finset` of blue triangles adjacent to white triangle `w`. -/
def dualNeighbors (w : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {w, (w.1, w.2 - 1), (w.1 - 1, w.2 - 1)}

/-- Definitional unfolding of `dualNeighbors`. -/
lemma dualNeighbors_def (w : ℤ × ℤ) :
    dualNeighbors w = {w, (w.1, w.2 - 1), (w.1 - 1, w.2 - 1)} := rfl

@[simp, grind =]
lemma mem_dualNeighbors {w b : ℤ × ℤ} :
    b ∈ dualNeighbors w ↔ DualAdj w b := by
  simp [dualNeighbors_def, dualAdj_def]

@[simp, grind =]
lemma card_dualNeighbors (w : ℤ × ℤ) : (dualNeighbors w).card = 3 := by
  rw [dualNeighbors_def]
  repeat rw [Finset.card_insert_of_notMem
    (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega)]
  rfl

/-- Geometric characterization of dual adjacency: white triangle `w` and blue triangle `b` are
dual-adjacent if and only if they share exactly two lattice vertices (an edge of
`SimpleGraph.triangularLatticeGraph`). -/
theorem dualAdj_iff_card_inter_eq_two {w b : ℤ × ℤ} :
    DualAdj w b ↔ (whiteTriangleVertices w ∩ blueTriangleVertices b).card = 2 := by
  constructor
  · intro h
    rcases (dualAdj_def w b).mp h with h0 | h1 | h2
    · rw [h0]
      have hsub : whiteTriangleVertices w ∩ blueTriangleVertices w = {w, (w.1 + 1, w.2)} := by
        ext v
        simp only [Finset.mem_inter, mem_whiteTriangleVertices, mem_blueTriangleVertices,
          Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega
      rw [hsub, Finset.card_pair (by simp only [ne_eq, Prod.ext_iff]; omega)]
    · rw [h1]
      have hsub : whiteTriangleVertices w ∩ blueTriangleVertices (w.1, w.2 - 1) =
          {(w.1, w.2 - 1), (w.1 + 1, w.2)} := by
        ext v
        simp only [Finset.mem_inter, mem_whiteTriangleVertices, mem_blueTriangleVertices,
          Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega
      rw [hsub, Finset.card_pair (by simp only [ne_eq, Prod.ext_iff]; omega)]
    · rw [h2]
      have hsub : whiteTriangleVertices w ∩ blueTriangleVertices (w.1 - 1, w.2 - 1) =
          {(w.1, w.2 - 1), w} := by
        ext v
        simp only [Finset.mem_inter, mem_whiteTriangleVertices, mem_blueTriangleVertices,
          Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega
      rw [hsub, Finset.card_pair (by simp only [ne_eq, Prod.ext_iff]; omega)]
  · intro hcard
    by_contra hnot
    have hnot' : b ≠ w ∧ b ≠ (w.1, w.2 - 1) ∧ b ≠ (w.1 - 1, w.2 - 1) := by
      simpa only [dualAdj_def, not_or] using hnot
    have hpair : ∀ u ∈ whiteTriangleVertices w ∩ blueTriangleVertices b,
        ∀ v ∈ whiteTriangleVertices w ∩ blueTriangleVertices b, u = v := by
      intro u hu v hv
      simp only [Finset.mem_inter, mem_whiteTriangleVertices, mem_blueTriangleVertices] at hu hv
      rcases hu.1 with rfl | rfl | rfl <;> rcases hv.1 with rfl | rfl | rfl <;>
        rcases hu.2 with hu2 | hu2 | hu2 <;> rcases hv.2 with hv2 | hv2 | hv2 <;>
        simp only [Prod.ext_iff] at hu2 hv2 <;>
        first | rfl | exact absurd (Prod.ext (by omega) (by omega)) hnot'.1 |
          exact absurd (Prod.ext (by omega) (by omega)) hnot'.2.1 |
          exact absurd (Prod.ext (by omega) (by omega)) hnot'.2.2
    have hle := Finset.card_le_one.mpr hpair
    omega

/-- The three lozenge (dimer) orientations on the triangular lattice:
- `typeI`: white `w` paired with `b = (w.1, w.2 - 1)` (vertices `{(x,s),(x,s+1),(x+1,s+1),(x+1,s)}`)
- `typeII`: white `w` paired with `b = (w.1 - 1, w.2 - 1)` (vertices
  `{(x,s),(x+1,s),(x+2,s+1),(x+1,s+1)}`)
- `typeIII`: white `w` paired with `b = w` (vertices `{(x,s),(x,s+1),(x+1,s+2),(x+1,s+1)}`). -/
inductive LozengeType : Type
  | typeI
  | typeII
  | typeIII
  deriving DecidableEq, Repr

/-- Finite enumeration instance for `LozengeType`. -/
instance instFintypeLozengeType : Fintype LozengeType where
  elems := {.typeI, .typeII, .typeIII}
  complete := fun x ↦ by cases x <;> simp

/-- The blue triangle matched to white triangle `w` by a lozenge of orientation `t`. -/
def blueOfLozengeType (w : ℤ × ℤ) : LozengeType → ℤ × ℤ
  | .typeI => (w.1, w.2 - 1)
  | .typeII => (w.1 - 1, w.2 - 1)
  | .typeIII => w

/-- Definitional unfolding of `blueOfLozengeType`. -/
lemma blueOfLozengeType_def (w : ℤ × ℤ) (t : LozengeType) :
    blueOfLozengeType w t = match t with
      | .typeI => (w.1, w.2 - 1)
      | .typeII => (w.1 - 1, w.2 - 1)
      | .typeIII => w := by
  cases t <;> rfl

@[simp, grind =]
lemma blueOfLozengeType_typeI (w : ℤ × ℤ) :
    blueOfLozengeType w .typeI = (w.1, w.2 - 1) := rfl

@[simp, grind =]
lemma blueOfLozengeType_typeII (w : ℤ × ℤ) :
    blueOfLozengeType w .typeII = (w.1 - 1, w.2 - 1) := rfl

@[simp, grind =]
lemma blueOfLozengeType_typeIII (w : ℤ × ℤ) :
    blueOfLozengeType w .typeIII = w := rfl

/-- Injectivity of `blueOfLozengeType w`. -/
lemma blueOfLozengeType_injective (w : ℤ × ℤ) :
    Function.Injective (blueOfLozengeType w) := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> simp only [blueOfLozengeType_typeI, blueOfLozengeType_typeII,
    blueOfLozengeType_typeIII, Prod.ext_iff] at h <;> first | rfl | omega

/-- Every `blueOfLozengeType w t` is dual-adjacent to `w`. -/
@[simp]
lemma dualAdj_blueOfLozengeType (w : ℤ × ℤ) (t : LozengeType) :
    DualAdj w (blueOfLozengeType w t) := by
  cases t <;> simp [dualAdj_def]

/-- Classification of the pair `(w, b)` into `Option LozengeType`, returning `some t` iff
`b = blueOfLozengeType w t`. -/
def lozengeTypeOf (w b : ℤ × ℤ) : Option LozengeType :=
  if b = w then some .typeIII
  else if b = (w.1, w.2 - 1) then some .typeI
  else if b = (w.1 - 1, w.2 - 1) then some .typeII
  else none

/-- Definitional unfolding of `lozengeTypeOf`. -/
lemma lozengeTypeOf_def (w b : ℤ × ℤ) :
    lozengeTypeOf w b =
      if b = w then some .typeIII
      else if b = (w.1, w.2 - 1) then some .typeI
      else if b = (w.1 - 1, w.2 - 1) then some .typeII
      else none := rfl

@[simp, grind =]
lemma lozengeTypeOf_blueOfLozengeType (w : ℤ × ℤ) (t : LozengeType) :
    lozengeTypeOf w (blueOfLozengeType w t) = some t := by
  cases t
  · rw [blueOfLozengeType_typeI, lozengeTypeOf_def]
    split_ifs with h1 h2
    · exfalso; have := congrArg Prod.snd h1; omega
    · rfl
    · exfalso; exact h2 rfl
    · exfalso; exact h2 rfl
  · rw [blueOfLozengeType_typeII, lozengeTypeOf_def]
    split_ifs with h1 h2 h3
    · exfalso; have := congrArg Prod.fst h1; omega
    · exfalso; have := congrArg Prod.fst h2; omega
    · rfl
    · exfalso; exact h3 rfl
  · simp [lozengeTypeOf_def]

/-- Equivalence characterizing `lozengeTypeOf w b = some t` via `b = blueOfLozengeType w t`. -/
@[simp, grind =]
lemma lozengeTypeOf_eq_some_iff {w b : ℤ × ℤ} {t : LozengeType} :
    lozengeTypeOf w b = some t ↔ b = blueOfLozengeType w t := by
  constructor
  · intro h
    rw [lozengeTypeOf_def] at h
    split_ifs at h with h1 h2 h3
    · cases h; simp [h1]
    · cases h; simp [h2]
    · cases h; simp [h3]
  · rintro rfl
    exact lozengeTypeOf_blueOfLozengeType w t

/-- Characterization of `DualAdj w b` via `LozengeType`. -/
lemma dualAdj_iff_exists_lozengeType {w b : ℤ × ℤ} :
    DualAdj w b ↔ ∃ t : LozengeType, b = blueOfLozengeType w t := by
  rw [dualAdj_def]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨.typeIII, rfl⟩
    · exact ⟨.typeI, rfl⟩
    · exact ⟨.typeII, rfl⟩
  · rintro ⟨t, rfl⟩
    cases t <;> simp

@[simp, grind =]
lemma lozengeTypeOf_eq_none_iff {w b : ℤ × ℤ} :
    lozengeTypeOf w b = none ↔ ¬ DualAdj w b := by
  rw [lozengeTypeOf_def, dualAdj_def]
  split_ifs with h1 h2 h3 <;> simp_all

/-- The union of vertex sets of white triangle `w` and blue triangle `b`. When `DualAdj w b`,
this is the $4$-element vertex set of the corresponding lozenge. -/
def lozengeVertices (w b : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  whiteTriangleVertices w ∪ blueTriangleVertices b

/-- Definitional unfolding of `lozengeVertices`. -/
lemma lozengeVertices_def (w b : ℤ × ℤ) :
    lozengeVertices w b = whiteTriangleVertices w ∪ blueTriangleVertices b := rfl

@[simp, grind =]
lemma lozengeVertices_typeI (w : ℤ × ℤ) :
    lozengeVertices w (w.1, w.2 - 1) =
      {(w.1, w.2 - 1), w, (w.1 + 1, w.2), (w.1 + 1, w.2 - 1)} := by
  ext v
  simp only [lozengeVertices_def, Finset.mem_union, mem_whiteTriangleVertices,
    mem_blueTriangleVertices, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  omega

@[simp, grind =]
lemma lozengeVertices_typeII (w : ℤ × ℤ) :
    lozengeVertices w (w.1 - 1, w.2 - 1) =
      {(w.1 - 1, w.2 - 1), (w.1, w.2 - 1), (w.1 + 1, w.2), w} := by
  ext v
  simp only [lozengeVertices_def, Finset.mem_union, mem_whiteTriangleVertices,
    mem_blueTriangleVertices, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  omega

@[simp, grind =]
lemma lozengeVertices_typeIII (w : ℤ × ℤ) :
    lozengeVertices w w =
      {(w.1, w.2 - 1), w, (w.1 + 1, w.2 + 1), (w.1 + 1, w.2)} := by
  ext v
  simp only [lozengeVertices_def, Finset.mem_union, mem_whiteTriangleVertices,
    mem_blueTriangleVertices, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  omega

/-- A pair `(w, b)` forms a $4$-vertex lozenge if and only if `DualAdj w b`. -/
theorem card_lozengeVertices_eq_four_iff {w b : ℤ × ℤ} :
    (lozengeVertices w b).card = 4 ↔ DualAdj w b := by
  rw [lozengeVertices_def, dualAdj_iff_card_inter_eq_two]
  have hcard := Finset.card_union_add_card_inter (whiteTriangleVertices w) (blueTriangleVertices b)
  rw [card_whiteTriangleVertices, card_blueTriangleVertices] at hcard
  omega

/-! ### 3. Kasteleyn weight, exact gauge factorization, and 6-cycle sign condition -/

/-- Kasteleyn weight on pairs `(w, b)` of white and blue triangles:
`+1` for `b = w` (`typeIII`), `-1` for `b = (w.1, w.2 - 1)` (`typeI`) or
`b = (w.1 - 1, w.2 - 1)` (`typeII`), and `0` when not dual-adjacent. -/
def kasteleynWeight (w b : ℤ × ℤ) : ℤ :=
  if b = w then 1
  else if b = (w.1, w.2 - 1) ∨ b = (w.1 - 1, w.2 - 1) then -1
  else 0

/-- Definitional unfolding of `kasteleynWeight`. -/
lemma kasteleynWeight_def (w b : ℤ × ℤ) :
    kasteleynWeight w b =
      if b = w then 1
      else if b = (w.1, w.2 - 1) ∨ b = (w.1 - 1, w.2 - 1) then -1
      else 0 := rfl

@[simp, grind =]
lemma kasteleynWeight_self (w : ℤ × ℤ) : kasteleynWeight w w = 1 := by
  simp [kasteleynWeight_def]

@[simp, grind =]
lemma kasteleynWeight_typeI (w : ℤ × ℤ) :
    kasteleynWeight w (w.1, w.2 - 1) = -1 := by
  rw [kasteleynWeight_def]
  split_ifs with h1 h2
  · exfalso; have := congrArg Prod.snd h1; omega
  · rfl
  · exfalso; exact h2 (Or.inl rfl)

@[simp, grind =]
lemma kasteleynWeight_typeII (w : ℤ × ℤ) :
    kasteleynWeight w (w.1 - 1, w.2 - 1) = -1 := by
  rw [kasteleynWeight_def]
  split_ifs with h1 h2
  · exfalso; have := congrArg Prod.fst h1; omega
  · rfl
  · exfalso; exact h2 (Or.inr rfl)

@[simp, grind =]
lemma kasteleynWeight_of_not_dualAdj {w b : ℤ × ℤ} (h : ¬ DualAdj w b) :
    kasteleynWeight w b = 0 := by
  rw [dualAdj_def, not_or] at h
  simp [kasteleynWeight_def, h.1, h.2]

/-- `kasteleynWeight w b` is nonzero if and only if `DualAdj w b`. -/
@[simp, grind =]
lemma kasteleynWeight_ne_zero_iff {w b : ℤ × ℤ} :
    kasteleynWeight w b ≠ 0 ↔ DualAdj w b := by
  constructor
  · intro h
    by_contra hnot
    exact h (kasteleynWeight_of_not_dualAdj hnot)
  · intro h
    rcases dualAdj_def w b |>.mp h with rfl | rfl | rfl <;> simp

/-- **Exact Kasteleyn gauge factorization**: on every dual edge `DualAdj w b`, the Kasteleyn
weight factors as `(-1)^{w.2} * (-1)^{b.2}` via `Int.negOnePow`. -/
theorem kasteleynWeight_eq_negOnePow_mul {w b : ℤ × ℤ} (h : DualAdj w b) :
    kasteleynWeight w b = (w.2.negOnePow : ℤ) * (b.2.negOnePow : ℤ) := by
  have hmul_self : ∀ k : ℤ, (k.negOnePow : ℤ) * (k.negOnePow : ℤ) = 1 := fun k ↦ by
    rw [← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, Units.val_one]
  have hmul_pred : ∀ k : ℤ, (k.negOnePow : ℤ) * ((k - 1).negOnePow : ℤ) = -1 := fun k ↦ by
    have hsub : k = (k - 1) + 1 := by ring
    nth_rw 1 [hsub]
    rw [Int.negOnePow_succ, Units.val_neg, neg_mul, hmul_self (k - 1)]
  rcases (dualAdj_def w b).mp h with h0 | h1 | h2
  · rw [h0, kasteleynWeight_self, hmul_self]
  · rw [h1, kasteleynWeight_typeI, hmul_pred]
  · rw [h2, kasteleynWeight_typeII, hmul_pred]

/-- Division-ring cast of the Kasteleyn gauge factorization: for any `DivisionRing K` and dual
edge `DualAdj w b`, `(kasteleynWeight w b : K) = (-1 : K) ^ w.2 * (-1 : K) ^ b.2`. -/
theorem kasteleynWeight_cast_eq_neg_one_zpow (K : Type*) [DivisionRing K]
    {w b : ℤ × ℤ} (h : DualAdj w b) :
    (kasteleynWeight w b : K) = (-1 : K) ^ w.2 * (-1 : K) ^ b.2 := by
  have hcast := congrArg (Int.cast (R := K)) (kasteleynWeight_eq_negOnePow_mul h)
  rw [Int.cast_mul, Int.cast_negOnePow, Int.cast_negOnePow] at hcast
  exact hcast

/-- Discrete Kasteleyn operator action around white triangle `w` over `dualNeighbors w`. -/
theorem sum_dualNeighbors_kasteleynWeight_mul {R : Type*} [Ring R]
    (w : ℤ × ℤ) (f : ℤ × ℤ → R) :
    ∑ b ∈ dualNeighbors w, (kasteleynWeight w b : R) * f b =
      f w - f (w.1, w.2 - 1) - f (w.1 - 1, w.2 - 1) := by
  rw [dualNeighbors_def]
  have hne1 : w ∉ ({(w.1, w.2 - 1), (w.1 - 1, w.2 - 1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega
  have hne2 : (w.1, w.2 - 1) ∉ ({(w.1 - 1, w.2 - 1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_singleton, Prod.ext_iff]; omega
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
    kasteleynWeight_self, kasteleynWeight_typeI, kasteleynWeight_typeII]
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, sub_eq_add_neg, add_assoc]

/-- The $6$-cycle of dual edges `(w, b)` surrounding the lattice vertex `v : ℤ × ℤ` in
counterclockwise cyclic order. -/
def vertexDualCycle (v : ℤ × ℤ) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  [ (v, v),
    ((v.1, v.2 + 1), v),
    ((v.1, v.2 + 1), (v.1 - 1, v.2)),
    ((v.1 - 1, v.2), (v.1 - 1, v.2)),
    ((v.1 - 1, v.2), (v.1 - 1, v.2 - 1)),
    (v, (v.1 - 1, v.2 - 1)) ]

/-- Definitional unfolding of `vertexDualCycle`. -/
lemma vertexDualCycle_def (v : ℤ × ℤ) :
    vertexDualCycle v =
      [ (v, v),
        ((v.1, v.2 + 1), v),
        ((v.1, v.2 + 1), (v.1 - 1, v.2)),
        ((v.1 - 1, v.2), (v.1 - 1, v.2)),
        ((v.1 - 1, v.2), (v.1 - 1, v.2 - 1)),
        (v, (v.1 - 1, v.2 - 1)) ] := rfl

@[simp, grind =]
lemma vertexDualCycle_length (v : ℤ × ℤ) : (vertexDualCycle v).length = 6 := rfl

/-- The six edges of `vertexDualCycle v` are pairwise distinct. -/
lemma vertexDualCycle_nodup (v : ℤ × ℤ) : (vertexDualCycle v).Nodup := by
  rcases v with ⟨x, y⟩
  let shift : (ℤ × ℤ) × (ℤ × ℤ) → (ℤ × ℤ) × (ℤ × ℤ) :=
    fun e ↦ ((x + e.1.1, y + e.1.2), (x + e.2.1, y + e.2.2))
  have hshift : Function.Injective shift := by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ h
    simp only [shift, Prod.mk.injEq] at h
    rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact Prod.ext (Prod.ext (add_left_cancel h1) (add_left_cancel h2))
      (Prod.ext (add_left_cancel h3) (add_left_cancel h4))
  let base : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
    [ ((0, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 1), (-1, 0)),
      ((-1, 0), (-1, 0)), ((-1, 0), (-1, -1)), ((0, 0), (-1, -1)) ]
  have hbase : base.Nodup := by decide
  have heq : vertexDualCycle (x, y) = base.map shift := by
    simp [vertexDualCycle_def, base, shift, sub_eq_add_neg]
  rw [heq]
  exact hbase.map hshift

/-- Membership in `vertexDualCycle v` characterizes the exact $6$ dual edges `(w, b)` whose white
and blue triangles both contain the lattice vertex `v`. -/
theorem mem_vertexDualCycle_iff {v w b : ℤ × ℤ} :
    (w, b) ∈ vertexDualCycle v ↔
      DualAdj w b ∧ v ∈ whiteTriangleVertices w ∧ v ∈ blueTriangleVertices b := by
  rcases v with ⟨vx, vy⟩
  rcases w with ⟨wx, wy⟩
  rcases b with ⟨bx, by_⟩
  simp only [vertexDualCycle_def, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    dualAdj_def, mem_whiteTriangleVertices, mem_blueTriangleVertices]
  constructor
  · rintro (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;>
      refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨hd, hw, hb⟩
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hw with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩ <;>
      rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
      omega

/-- Exact list of Kasteleyn weights along the $6$-cycle `vertexDualCycle v`:
`[1, -1, -1, 1, -1, -1]`. -/
@[simp, grind =]
lemma vertexDualCycle_weights (v : ℤ × ℤ) :
    (vertexDualCycle v).map (fun e ↦ kasteleynWeight e.1 e.2) = [1, -1, -1, 1, -1, -1] := by
  rcases v with ⟨x, y⟩
  simp only [vertexDualCycle_def, List.map_cons, List.map_nil, kasteleynWeight_self]
  have hw1 : kasteleynWeight (x, y + 1) (x, y) = -1 := by
    simpa using kasteleynWeight_typeI (x, y + 1)
  have hw2 : kasteleynWeight (x, y + 1) (x - 1, y) = -1 := by
    simpa using kasteleynWeight_typeII (x, y + 1)
  have hw3 : kasteleynWeight (x - 1, y) (x - 1, y - 1) = -1 := by
    simpa using kasteleynWeight_typeI (x - 1, y)
  have hw4 : kasteleynWeight (x, y) (x - 1, y - 1) = -1 := by
    simpa using kasteleynWeight_typeII (x, y)
  rw [hw1, hw2, hw3, hw4]

/-- Kasteleyn sign condition on every hexagonal dual face: around any vertex `v`, exactly $4$ edges
have weight `-1` and $2$ edges have weight `+1` (in particular, an even number of `-1`s). -/
theorem vertexDualCycle_count_neg_one (v : ℤ × ℤ) :
    (vertexDualCycle v).countP (fun e ↦ decide (kasteleynWeight e.1 e.2 = -1)) = 4 ∧
      (vertexDualCycle v).countP (fun e ↦ decide (kasteleynWeight e.1 e.2 = 1)) = 2 := by
  have h1 : (vertexDualCycle v).countP (fun e ↦ decide (kasteleynWeight e.1 e.2 = -1)) =
      ((vertexDualCycle v).map (fun e ↦ kasteleynWeight e.1 e.2)).countP
        (fun w ↦ decide (w = -1)) := by
    rw [List.countP_map]; rfl
  have h2 : (vertexDualCycle v).countP (fun e ↦ decide (kasteleynWeight e.1 e.2 = 1)) =
      ((vertexDualCycle v).map (fun e ↦ kasteleynWeight e.1 e.2)).countP
        (fun w ↦ decide (w = 1)) := by
    rw [List.countP_map]; rfl
  rw [h1, h2, vertexDualCycle_weights]
  decide

/-- The product of the $6$ Kasteleyn weights around any vertex `v` is `+1`. -/
theorem vertexDualCycle_prod_weights (v : ℤ × ℤ) :
    ((vertexDualCycle v).map (fun e ↦ kasteleynWeight e.1 e.2)).prod = 1 := by
  rw [vertexDualCycle_weights]
  decide

/-- General Kasteleyn cycle parity: along any closed alternating sequence of dual edges
`(w_0, b_0), (w_1, b_0), (w_1, b_1), \ldots, (w_0, b_{n-1})` in the dual bipartite graph, the
product of all $2n$ Kasteleyn weights equals $+1$. -/
theorem kasteleynWeight_closed_walk_prod_eq_one {n : ℕ}
    (w b : Fin n → ℤ × ℤ)
    (h1 : ∀ i : Fin n, DualAdj (w i) (b i))
    (h2 : ∀ i : Fin n, DualAdj (w ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩) (b i)) :
    (∏ i : Fin n, kasteleynWeight (w i) (b i) *
      kasteleynWeight (w ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩) (b i)) = 1 := by
  have hmul_self : ∀ k : ℤ, (k.negOnePow : ℤ) * (k.negOnePow : ℤ) = 1 := fun k ↦ by
    rw [← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, Units.val_one]
  have hterm : ∀ i : Fin n,
      kasteleynWeight (w i) (b i) *
        kasteleynWeight (w ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩) (b i) =
      ((w i).2.negOnePow : ℤ) *
        ((w ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩).2.negOnePow : ℤ) := fun i ↦ by
    rw [kasteleynWeight_eq_negOnePow_mul (h1 i), kasteleynWeight_eq_negOnePow_mul (h2 i)]
    calc ((w i).2.negOnePow : ℤ) * ((b i).2.negOnePow : ℤ) *
          (((w ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩).2.negOnePow : ℤ) *
            ((b i).2.negOnePow : ℤ))
        = ((w i).2.negOnePow : ℤ) *
            ((w ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩).2.negOnePow : ℤ) *
            (((b i).2.negOnePow : ℤ) * ((b i).2.negOnePow : ℤ)) := by ring
      _ = ((w i).2.negOnePow : ℤ) *
            ((w ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩).2.negOnePow : ℤ) := by
          rw [hmul_self, mul_one]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Finset.prod_mul_distrib]
    let σ : Fin n ≃ Fin n :=
      { toFun := fun i ↦ ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
        invFun := fun i ↦ ⟨(i.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
        left_inv := fun i ↦ by
          ext; dsimp
          have hi : i.1 < n := i.2
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
            show 1 + (n - 1) = n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        right_inv := fun i ↦ by
          ext; dsimp
          have hi : i.1 < n := i.2
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
            show (n - 1) + 1 = n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
    have hperm : (∏ i : Fin n,
        ((w ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩).2.negOnePow : ℤ)) =
        ∏ i : Fin n, ((w i).2.negOnePow : ℤ) :=
      Fintype.prod_equiv σ _ (fun i ↦ ((w i).2.negOnePow : ℤ)) (fun _ ↦ rfl)
    rw [hperm, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ hmul_self _

/-! ### 4. Discrete height functions, lozenge edge compatibility, and hexagon witnesses -/

/-- Discrete height function predicate on a vertex set `V ⊆ ℤ × ℤ`: along the three positive
lattice directions `(1, 0)`, `(0, -1)`, and `(1, 1)`, every increment lies in `{0, 1}`. -/
def IsDiscreteHeightOn (V : Set (ℤ × ℤ)) (H : (ℤ × ℤ) → ℤ) : Prop :=
  ∀ v ∈ V, ∀ d ∈ ({(1, 0), (0, -1), (1, 1)} : Set (ℤ × ℤ)),
    v + d ∈ V → H (v + d) - H v ∈ ({0, 1} : Set ℤ)

/-- Definitional unfolding of `IsDiscreteHeightOn`. -/
lemma isDiscreteHeightOn_def (V : Set (ℤ × ℤ)) (H : (ℤ × ℤ) → ℤ) :
    IsDiscreteHeightOn V H ↔
      ∀ v ∈ V, ∀ d ∈ ({(1, 0), (0, -1), (1, 1)} : Set (ℤ × ℤ)),
        v + d ∈ V → H (v + d) - H v ∈ ({0, 1} : Set ℤ) := Iff.rfl

/-- Equivalent coordinatewise characterization of `IsDiscreteHeightOn`. -/
@[simp, grind =]
lemma isDiscreteHeightOn_iff {V : Set (ℤ × ℤ)} {H : (ℤ × ℤ) → ℤ} :
    IsDiscreteHeightOn V H ↔
      ∀ v ∈ V,
        (v + (1, 0) ∈ V → H (v + (1, 0)) - H v = 0 ∨ H (v + (1, 0)) - H v = 1) ∧
        (v + (0, -1) ∈ V → H (v + (0, -1)) - H v = 0 ∨ H (v + (0, -1)) - H v = 1) ∧
        (v + (1, 1) ∈ V → H (v + (1, 1)) - H v = 0 ∨ H (v + (1, 1)) - H v = 1) := by
  simp only [isDiscreteHeightOn_def, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]

/-- Monotonicity of `IsDiscreteHeightOn` under restriction to subsets. -/
lemma IsDiscreteHeightOn.mono {V W : Set (ℤ × ℤ)} {H : (ℤ × ℤ) → ℤ}
    (hH : IsDiscreteHeightOn W H) (hVW : V ⊆ W) : IsDiscreteHeightOn V H :=
  fun v hv d hd hvd ↦ hH v (hVW hv) d hd (hVW hvd)

/-- Constant shift invariance of `IsDiscreteHeightOn`. -/
lemma IsDiscreteHeightOn.add_const {V : Set (ℤ × ℤ)} {H : (ℤ × ℤ) → ℤ}
    (hH : IsDiscreteHeightOn V H) (c : ℤ) :
    IsDiscreteHeightOn V (fun v ↦ H v + c) := by
  intro v hv d hd hvd
  simpa using hH v hv d hd hvd

/-- Height compatibility between a discrete height function `H` and a lozenge `(w, b)`:
- `b = w` (`typeIII`): `H` is constant across all four vertices of `lozengeVertices w b`.
- `b = (w.1, w.2 - 1)` (`typeI`): `H (w.1, w.2 - 1) = H w` and
  `H (w.1 + 1, w.2 - 1) = H (w.1 + 1, w.2) = H w + 1`.
- `b = (w.1 - 1, w.2 - 1)` (`typeII`): `H (w.1 - 1, w.2 - 1) = H w` and
  `H (w.1, w.2 - 1) = H (w.1 + 1, w.2) = H w + 1`. -/
def IsLozengeHeightCompatible (w b : ℤ × ℤ) (H : (ℤ × ℤ) → ℤ) : Prop :=
  (b = w ∧ H (w.1, w.2 - 1) = H w ∧ H (w.1 + 1, w.2) = H w ∧ H (w.1 + 1, w.2 + 1) = H w) ∨
  (b = (w.1, w.2 - 1) ∧ H (w.1, w.2 - 1) = H w ∧
    H (w.1 + 1, w.2 - 1) = H w + 1 ∧ H (w.1 + 1, w.2) = H w + 1) ∨
  (b = (w.1 - 1, w.2 - 1) ∧ H (w.1 - 1, w.2 - 1) = H w ∧
    H (w.1, w.2 - 1) = H w + 1 ∧ H (w.1 + 1, w.2) = H w + 1)

/-- Definitional unfolding of `IsLozengeHeightCompatible`. -/
lemma isLozengeHeightCompatible_def (w b : ℤ × ℤ) (H : (ℤ × ℤ) → ℤ) :
    IsLozengeHeightCompatible w b H ↔
      (b = w ∧ H (w.1, w.2 - 1) = H w ∧ H (w.1 + 1, w.2) = H w ∧ H (w.1 + 1, w.2 + 1) = H w) ∨
      (b = (w.1, w.2 - 1) ∧ H (w.1, w.2 - 1) = H w ∧
        H (w.1 + 1, w.2 - 1) = H w + 1 ∧ H (w.1 + 1, w.2) = H w + 1) ∨
      (b = (w.1 - 1, w.2 - 1) ∧ H (w.1 - 1, w.2 - 1) = H w ∧
        H (w.1, w.2 - 1) = H w + 1 ∧ H (w.1 + 1, w.2) = H w + 1) := Iff.rfl

/-- Height compatibility implies dual adjacency `DualAdj w b`. -/
lemma IsLozengeHeightCompatible.dualAdj {w b : ℤ × ℤ} {H : (ℤ × ℤ) → ℤ}
    (h : IsLozengeHeightCompatible w b H) : DualAdj w b := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [dualAdj_def]

/-- Any height function compatible with a lozenge `(w, b)` satisfies `IsDiscreteHeightOn` on the
$4$-vertex set `lozengeVertices w b`. -/
theorem isDiscreteHeightOn_lozengeVertices_of_compatible {w b : ℤ × ℤ} {H : (ℤ × ℤ) → ℤ}
    (h : IsLozengeHeightCompatible w b H) :
    IsDiscreteHeightOn (lozengeVertices w b : Set (ℤ × ℤ)) H := by
  rw [isDiscreteHeightOn_iff]
  rcases w with ⟨wx, wy⟩
  rcases h with ⟨hb, h1, h2, h3⟩ | ⟨hb, h1, h2, h3⟩ | ⟨hb, h1, h2, h3⟩ <;>
    · dsimp only at hb h1 h2 h3
      rw [hb]
      try rw [lozengeVertices_typeIII]
      try rw [lozengeVertices_typeI]
      try rw [lozengeVertices_typeII]
      intro v hv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩ <;>
        simp only [Finset.mem_coe, Prod.mk_add_mk, add_zero, Int.add_neg_eq_sub,
          sub_add_cancel, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hm ⊢ <;>
        first | omega | (rw [add_sub_cancel_right] at hm ⊢; omega)

/-- Edge-increment characterization for `typeIII` lozenges: `H` is constant along the `(1, 0)`
edge `w — (w.1 + 1, w.2)` if and only if `b = w`. -/
theorem isLozengeHeightCompatible_typeIII_iff {w b : ℤ × ℤ} {H : (ℤ × ℤ) → ℤ}
    (h : IsLozengeHeightCompatible w b H) :
    b = w ↔ H (w.1 + 1, w.2) = H w := by
  rcases h with ⟨hb, _, h2, _⟩ | ⟨hb, _, _, h3⟩ | ⟨hb, _, _, h3⟩ <;>
    · rw [hb, Prod.ext_iff]
      constructor <;> intro <;> omega

/-- Edge-increment characterization for `typeI` lozenges: `H` increases by `+1` along the
`(1, 1)` edge `(w.1, w.2 - 1) — (w.1 + 1, w.2)` if and only if `b = (w.1, w.2 - 1)`. -/
theorem isLozengeHeightCompatible_typeI_iff {w b : ℤ × ℤ} {H : (ℤ × ℤ) → ℤ}
    (h : IsLozengeHeightCompatible w b H) :
    b = (w.1, w.2 - 1) ↔ H (w.1 + 1, w.2) - H (w.1, w.2 - 1) = 1 := by
  rcases h with ⟨hb, h1, h2, _⟩ | ⟨hb, h1, _, h3⟩ | ⟨hb, _, h2, h3⟩ <;>
    · rw [hb, Prod.ext_iff]
      constructor <;> intro <;> omega

/-- Edge-increment characterization for `typeII` lozenges: `H` changes by `-1` along the `(0, 1)`
edge `(w.1, w.2 - 1) — w` (equivalently `H (w.1, w.2 - 1) - H w = 1`) if and only if
`b = (w.1 - 1, w.2 - 1)`. -/
theorem isLozengeHeightCompatible_typeII_iff {w b : ℤ × ℤ} {H : (ℤ × ℤ) → ℤ}
    (h : IsLozengeHeightCompatible w b H) :
    b = (w.1 - 1, w.2 - 1) ↔ H w - H (w.1, w.2 - 1) = -1 := by
  rcases h with ⟨hb, h1, _, _⟩ | ⟨hb, h1, _, _⟩ | ⟨hb, _, h2, _⟩ <;>
    · rw [hb, Prod.ext_iff]
      constructor <;> intro <;> omega

/-- Finite unit hexagon `B^{\mathrm{tri}}_1(0, 0)` in $\mathbb{Z} \times \mathbb{Z}$, consisting of
the origin and its $6$ triangular lattice neighbors. -/
def unitHexagon : Finset (ℤ × ℤ) :=
  triangularBall (0, 0) 1

/-- Definitional unfolding of `unitHexagon`. -/
lemma unitHexagon_def : unitHexagon = triangularBall (0, 0) 1 := rfl

/-- Explicit $7$-vertex enumeration of `unitHexagon`. -/
lemma unitHexagon_eq :
    unitHexagon = {(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)} := by
  ext ⟨x, y⟩
  simp only [unitHexagon_def, mem_triangularBall, triangularDist_def, triangularNorm_mk,
    Prod.mk_sub_mk, zero_sub, Int.natAbs_neg, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff]
  omega

private lemma isDiscreteHeightOn_unitHexagon_of_finset {H : (ℤ × ℤ) → ℤ}
    (h0 : ∀ v ∈ ({(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)} :
        Finset (ℤ × ℤ)),
      (v + (1, 0) ∈ ({(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)} :
        Finset (ℤ × ℤ)) → H (v + (1, 0)) - H v = 0 ∨ H (v + (1, 0)) - H v = 1) ∧
      (v + (0, -1) ∈ ({(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)} :
        Finset (ℤ × ℤ)) → H (v + (0, -1)) - H v = 0 ∨ H (v + (0, -1)) - H v = 1) ∧
      (v + (1, 1) ∈ ({(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)} :
        Finset (ℤ × ℤ)) → H (v + (1, 1)) - H v = 0 ∨ H (v + (1, 1)) - H v = 1)) :
    IsDiscreteHeightOn (unitHexagon : Set (ℤ × ℤ)) H := by
  rw [isDiscreteHeightOn_iff]
  intro v hv
  rw [Finset.mem_coe, unitHexagon_eq] at hv ⊢
  exact h0 v hv

/-- Positive unit-hexagon witness: the two dual matchings of `unitHexagon` both realize valid
discrete height functions satisfying `IsDiscreteHeightOn` and `IsLozengeHeightCompatible` on all
three tiles. -/
theorem exists_compatible_discreteHeight_unitHexagon :
    ∃ H₁ H₂ : (ℤ × ℤ) → ℤ, H₁ (0, 0) = 1 ∧ H₂ (0, 0) = 0 ∧
      IsDiscreteHeightOn (unitHexagon : Set (ℤ × ℤ)) H₁ ∧
      IsDiscreteHeightOn (unitHexagon : Set (ℤ × ℤ)) H₂ ∧
      (IsLozengeHeightCompatible (-1, 0) (-1, -1) H₁ ∧
        IsLozengeHeightCompatible (0, 1) (-1, 0) H₁ ∧
        IsLozengeHeightCompatible (0, 0) (0, 0) H₁) ∧
      (IsLozengeHeightCompatible (-1, 0) (-1, 0) H₂ ∧
        IsLozengeHeightCompatible (0, 1) (0, 0) H₂ ∧
        IsLozengeHeightCompatible (0, 0) (-1, -1) H₂) := by
  let H₁ : (ℤ × ℤ) → ℤ := fun p ↦ if p.1 = 1 ∨ p = (0, 0) ∨ p = (0, -1) then 1 else 0
  let H₂ : (ℤ × ℤ) → ℤ := fun p ↦ if p.1 = 1 ∨ p = (0, -1) then 1 else 0
  refine ⟨H₁, H₂, rfl, rfl, isDiscreteHeightOn_unitHexagon_of_finset (by decide),
    isDiscreteHeightOn_unitHexagon_of_finset (by decide), ?_, ?_⟩
  · refine ⟨Or.inr (Or.inl ⟨rfl, ?_⟩), Or.inr (Or.inr ⟨rfl, ?_⟩), Or.inl ⟨rfl, ?_⟩⟩ <;>
      simp [H₁]
  · refine ⟨Or.inl ⟨rfl, ?_⟩, Or.inr (Or.inl ⟨rfl, ?_⟩), Or.inr (Or.inr ⟨rfl, ?_⟩)⟩ <;>
      simp [H₂]

/-- Negative unit-hexagon witness: a function jumping by `2` along `(1, 0)` fails
`IsDiscreteHeightOn`, and a valid discrete height `p ↦ p.1` fails `IsLozengeHeightCompatible`
with a `typeIII` tile `(0, 0), (0, 0)`. -/
theorem not_isDiscreteHeightOn_and_not_compatible_unitHexagon :
    ¬ IsDiscreteHeightOn (unitHexagon : Set (ℤ × ℤ)) (fun p ↦ 2 * p.1) ∧
      (IsDiscreteHeightOn (unitHexagon : Set (ℤ × ℤ)) (fun p ↦ p.1) ∧
        ¬ IsLozengeHeightCompatible (0, 0) (0, 0) (fun p ↦ p.1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : (0, 0) ∈ (unitHexagon : Set (ℤ × ℤ)) := by simp [unitHexagon_eq]
    have h1 : (0, 0) + (1, 0) ∈ (unitHexagon : Set (ℤ × ℤ)) := by simp [unitHexagon_eq]
    have hd := h (0, 0) h0 (1, 0) (Set.mem_insert _ _) h1
    simp at hd
  · rw [isDiscreteHeightOn_iff]
    intro v _
    refine ⟨fun _ ↦ Or.inr (by simp), fun _ ↦ Or.inl (by simp), fun _ ↦ Or.inr (by simp)⟩
  · intro h
    have htype := (isLozengeHeightCompatible_typeIII_iff h).mp rfl
    simp at htype

end Combinatorics.LozengeTiling
