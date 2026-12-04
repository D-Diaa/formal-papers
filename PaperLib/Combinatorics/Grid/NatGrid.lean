/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.RectGrid

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# The Natural-Number Quarter-Plane Grid and Coordinate Contiguity

This module develops combinatorial infrastructure for the infinite quarter-plane grid graph
`Combinatorics.Grid.natGridGraph` on $\mathbb{N} \times \mathbb{N}$: unit $\ell_1$-distance
adjacency, explicit neighbor enumeration, transpose automorphism, canonical embeddings from finite
rectangular grids and into `Combinatorics.Grid.gridGraphZ2`, checkerboard $2$-coloring,
connectedness, walk coordinate bridges, and row/column contiguity of connected subgraphs. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Combinatorics.Grid.natGridGraph`: unit $\ell_1$-distance simple graph on
  $\mathbb{N} \times \mathbb{N}$.
* `Combinatorics.Grid.natGridNeighbors`: explicit `Finset` of unit-step neighbors in
  `natGridGraph`.
* `Combinatorics.Grid.natGridSwapIso`: transpose automorphism $(x, y) \mapsto (y, x)$ of
  `natGridGraph`.
* `Combinatorics.Grid.natGridToZ2Embedding`, `Combinatorics.Grid.rectGridToNatGridEmbedding`:
  canonical induced graph embeddings `natGridGraph ↪g gridGraphZ2` and
  `rectGridGraph m n ↪g natGridGraph`.
* `Combinatorics.Grid.natGridParity`, `Combinatorics.Grid.natGridColoring`: checkerboard parity
  and proper $2$-coloring of `natGridGraph`.
* `Combinatorics.Grid.natGridVertWalkUp`, `Combinatorics.Grid.natGridVertWalk`,
  `Combinatorics.Grid.natGridHorizWalk`: canonical vertical and horizontal grid walks.
* `Combinatorics.Grid.IsRowContiguous`, `Combinatorics.Grid.IsColContiguous`: interval-closure
  (contiguity) predicates for the first- and second-coordinate projections of $S \subseteq
  \mathbb{N} \times \mathbb{N}$.

## Main results

* `Combinatorics.Grid.natGridGraph_adj_iff`, `Combinatorics.Grid.mem_natGridNeighbors`,
  `Combinatorics.Grid.natGridGraph_neighborFinset`: coordinate adjacency characterization and
  finite neighbor-set enumeration.
* `Combinatorics.Grid.natGridColorable_two`, `Combinatorics.Grid.connected_natGridGraph`:
  $2$-colorability and connectedness of `natGridGraph`.
* `Combinatorics.Grid.exists_mem_edgeSet_snd_step_of_lt`,
  `Combinatorics.Grid.exists_mem_edgeSet_fst_step_of_lt`: intermediate vertical and horizontal step
  bridges along arbitrary walks in `natGridGraph`.
* `Combinatorics.Grid.isRowContiguous_iff_ordConnected`,
  `Combinatorics.Grid.isColContiguous_iff_ordConnected`,
  `Combinatorics.Grid.isColContiguous_iff_isRowContiguous_swap`,
  `Combinatorics.Grid.isRowContiguous_iff_isColContiguous_swap`,
  `Combinatorics.Grid.IsRowContiguous.eq_Icc`, `Combinatorics.Grid.IsColContiguous.eq_Icc`:
  order-connectedness, transpose duality, and closed-interval characterizations of coordinate
  contiguity.
* `Combinatorics.Grid.isColContiguous_verts_of_connected`,
  `Combinatorics.Grid.isRowContiguous_verts_of_connected`: the vertex set of any connected
  subgraph of `natGridGraph` is both column and row contiguous.

## References

* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer, Berlin,
  2017, `doi:10.1007/978-3-662-53622-3`.
* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., Discrete
  Mathematics and Its Applications, CRC Press, Boca Raton, FL, 2011, `doi:10.1201/b10959`.
* C. Thomassen, *Planarity and duality of finite and infinite graphs*, J. Combin. Theory Ser. B
  **29** (1980), no. 2, 244–271, `doi:10.1016/0095-8956(80)90083-0`.
* Á. Timár, *Boundary-connectivity via graph theory*, Proc. Amer. Math. Soc. **141** (2013),
  475–480, `doi:10.1090/s0002-9939-2012-11333-4`.

## Tags

quarter-plane grid, lattice graph, bipartiteness, connectedness, walk bridge, coordinate contiguity
-/

public section

namespace Combinatorics.Grid

section NatGridGraph

/-- The planar unit-step quarter-plane grid graph on $\mathbb{N} \times \mathbb{N}$, where two
lattice vertices $(x_1, y_1)$ and $(x_2, y_2)$ are adjacent if and only if
$|x_1 - x_2| + |y_1 - y_2| = 1$. -/
@[expose] def natGridGraph : SimpleGraph (ℕ × ℕ) where
  Adj u v := ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Definitional unfolding of `Combinatorics.Grid.natGridGraph`. -/
lemma natGridGraph_def : natGridGraph =
    { Adj := fun u v ↦ ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1
      symm := ⟨fun _ _ h ↦ by omega⟩, loopless := ⟨fun _ h ↦ by simp at h⟩ } := rfl

/-- Adjacency in `Combinatorics.Grid.natGridGraph` is unit $\ell_1$ distance. -/
@[simp, grind =] lemma natGridGraph_adj {u v : ℕ × ℕ} :
    natGridGraph.Adj u v ↔ ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 := Iff.rfl

/-- Coordinate characterization of adjacency in `Combinatorics.Grid.natGridGraph`: two lattice
points are adjacent if and only if they share a coordinate and differ by $1$ in the other. -/
lemma natGridGraph_adj_iff {u v : ℕ × ℕ} :
    natGridGraph.Adj u v ↔
      (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2)) ∨
        (u.2 = v.2 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) := by
  rw [natGridGraph_adj]; omega

/-- Adjacency in `Combinatorics.Grid.natGridGraph` is decidable. -/
instance instDecidableRelNatGridGraphAdj : DecidableRel natGridGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1))

/-- The explicit `Finset` of unit-step neighbors of $(x, y) \in \mathbb{N} \times \mathbb{N}$ in
`Combinatorics.Grid.natGridGraph`. -/
@[expose] def natGridNeighbors (v : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {(v.1 + 1, v.2), (v.1, v.2 + 1)} ∪
    (if 0 < v.1 then {(v.1 - 1, v.2)} else ∅) ∪
    (if 0 < v.2 then {(v.1, v.2 - 1)} else ∅)

/-- Definitional unfolding of `Combinatorics.Grid.natGridNeighbors`. -/
lemma natGridNeighbors_def (v : ℕ × ℕ) : natGridNeighbors v =
    {(v.1 + 1, v.2), (v.1, v.2 + 1)} ∪
      (if 0 < v.1 then {(v.1 - 1, v.2)} else ∅) ∪
      (if 0 < v.2 then {(v.1, v.2 - 1)} else ∅) := rfl

/-- A point $w \in \mathbb{N} \times \mathbb{N}$ belongs to `natGridNeighbors v` if and only if
`v` and `w` are adjacent in `Combinatorics.Grid.natGridGraph`. -/
@[simp, grind =] lemma mem_natGridNeighbors {v w : ℕ × ℕ} :
    w ∈ natGridNeighbors v ↔ natGridGraph.Adj v w := by
  rcases v with ⟨vx, vy⟩; rcases w with ⟨wx, wy⟩
  rw [natGridNeighbors_def, natGridGraph_adj_iff]
  by_cases hx : 0 < vx <;> by_cases hy : 0 < vy <;> simp [hx, hy, Prod.ext_iff] <;> omega

/-- Every vertex in `Combinatorics.Grid.natGridGraph` has a finite neighbor set, canonically
enumerated by `Combinatorics.Grid.natGridNeighbors`. -/
instance instFintypeNatGridGraphNeighborSet (v : ℕ × ℕ) :
    Fintype (natGridGraph.neighborSet v) :=
  Fintype.ofFinset (natGridNeighbors v) fun _ ↦ mem_natGridNeighbors

/-- The `neighborFinset` of $v$ in `Combinatorics.Grid.natGridGraph` equals
`Combinatorics.Grid.natGridNeighbors` $v$. -/
@[simp, grind =] lemma natGridGraph_neighborFinset (v : ℕ × ℕ) :
    natGridGraph.neighborFinset v = natGridNeighbors v := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, mem_natGridNeighbors]

/-- Transpose automorphism $(x, y) \mapsto (y, x)$ of `Combinatorics.Grid.natGridGraph`. -/
@[expose] def natGridSwapIso : natGridGraph ≃g natGridGraph where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' {u v} := by simp [Equiv.prodComm_apply, Nat.add_comm]

/-- Forward action of `Combinatorics.Grid.natGridSwapIso`: coordinate swap. -/
@[simp, grind =] lemma natGridSwapIso_apply (v : ℕ × ℕ) :
    natGridSwapIso v = v.swap := rfl

/-- `Combinatorics.Grid.natGridSwapIso` is an involution. -/
@[simp, grind =] lemma natGridSwapIso_symm :
    natGridSwapIso.symm = natGridSwapIso := rfl

end NatGridGraph

section EmbeddingsAndStructure

/-- Canonical induced graph embedding $(x, y) \mapsto ((x : \mathbb{Z}), (y : \mathbb{Z}))$ of
`Combinatorics.Grid.natGridGraph` into `Combinatorics.Grid.gridGraphZ2`. -/
@[expose] def natGridToZ2Embedding : natGridGraph ↪g gridGraphZ2 where
  toEmbedding :=
    { toFun := fun v ↦ ((v.1 : ℤ), (v.2 : ℤ))
      inj' := fun _ _ h ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (Int.ofNat.inj h1) (Int.ofNat.inj h2) }
  map_rel_iff' := by intro u v; simp only [gridGraphZ2_adj, natGridGraph_adj]; rfl

/-- Definitional unfolding of `Combinatorics.Grid.natGridToZ2Embedding`. -/
lemma natGridToZ2Embedding_def :
    (natGridToZ2Embedding : ℕ × ℕ → ℤ × ℤ) = fun v ↦ ((v.1 : ℤ), (v.2 : ℤ)) := rfl

/-- Evaluation of `Combinatorics.Grid.natGridToZ2Embedding`. -/
@[simp, grind =] lemma natGridToZ2Embedding_apply (v : ℕ × ℕ) :
    natGridToZ2Embedding v = ((v.1 : ℤ), (v.2 : ℤ)) := rfl

/-- Canonical induced graph embedding $(i, j) \mapsto (i, j) \in \mathbb{N} \times \mathbb{N}$ of
the finite $m \times n$ rectangular grid `rectGridGraph m n` into `natGridGraph`. -/
@[expose] def rectGridToNatGridEmbedding (m n : ℕ) : rectGridGraph m n ↪g natGridGraph where
  toEmbedding :=
    { toFun := fun u ↦ (u.1.1, u.2.1)
      inj' := by
        intro _ _ h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (Fin.ext h1) (Fin.ext h2) }
  map_rel_iff' {u v} := by
    rw [Function.Embedding.coeFn_mk, natGridGraph_adj, rectGridGraph_adj, rectGridDist_def]

/-- Definitional unfolding of `Combinatorics.Grid.rectGridToNatGridEmbedding`. -/
lemma rectGridToNatGridEmbedding_def (m n : ℕ) :
    (rectGridToNatGridEmbedding m n : Fin m × Fin n → ℕ × ℕ) = fun u ↦ (u.1.1, u.2.1) := rfl

/-- Evaluation of `Combinatorics.Grid.rectGridToNatGridEmbedding`. -/
@[simp, grind =] lemma rectGridToNatGridEmbedding_apply {m n : ℕ} (u : Fin m × Fin n) :
    rectGridToNatGridEmbedding m n u = (u.1.1, u.2.1) := rfl

/-- Checkerboard parity $(u_1 + u_2) \bmod 2 \in \mathrm{Fin}\,2$ on
$\mathbb{N} \times \mathbb{N}$. -/
@[expose] def natGridParity (u : ℕ × ℕ) : Fin 2 :=
  ⟨(u.1 + u.2) % 2, Nat.mod_lt _ (by decide)⟩

/-- Definitional unfolding of `Combinatorics.Grid.natGridParity`. -/
lemma natGridParity_def (u : ℕ × ℕ) :
    natGridParity u = ⟨(u.1 + u.2) % 2, Nat.mod_lt _ (by decide)⟩ := rfl

/-- Underlying natural-number value of `Combinatorics.Grid.natGridParity`. -/
@[simp, grind =] lemma val_natGridParity (u : ℕ × ℕ) :
    (natGridParity u : ℕ) = (u.1 + u.2) % 2 := rfl

/-- Adjacent vertices in `Combinatorics.Grid.natGridGraph` have opposite checkerboard parity. -/
lemma natGridParity_ne_of_adj {u v : ℕ × ℕ} (h : natGridGraph.Adj u v) :
    natGridParity u ≠ natGridParity v := by
  rw [natGridGraph_adj_iff] at h
  intro heq
  have hv : (u.1 + u.2) % 2 = (v.1 + v.2) % 2 := congrArg Fin.val heq
  omega

/-- Canonical proper $2$-coloring of `Combinatorics.Grid.natGridGraph`. -/
@[expose] def natGridColoring : natGridGraph.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk natGridParity fun h ↦ natGridParity_ne_of_adj h

/-- Definitional unfolding of `Combinatorics.Grid.natGridColoring`. -/
lemma natGridColoring_def :
    natGridColoring =
      SimpleGraph.Coloring.mk natGridParity (fun h ↦ natGridParity_ne_of_adj h) := rfl

/-- Evaluation of `Combinatorics.Grid.natGridColoring`. -/
@[simp, grind =] lemma natGridColoring_apply (u : ℕ × ℕ) :
    natGridColoring u = natGridParity u := rfl

/-- `Combinatorics.Grid.natGridGraph` is properly $2$-colorable. -/
theorem natGridColorable_two : natGridGraph.Colorable 2 :=
  ⟨natGridColoring⟩

/-- Canonical upward vertical walk in `Combinatorics.Grid.natGridGraph` from `(x, y)` to
`(x, y + d)`. -/
@[expose] def natGridVertWalkUp (x y : ℕ) : ∀ d : ℕ, natGridGraph.Walk (x, y) (x, y + d)
  | 0 => .nil
  | d + 1 =>
    ((natGridVertWalkUp x y d).concat
      ((by rw [natGridGraph_adj]; omega) :
        natGridGraph.Adj (x, y + d) (x, y + d + 1))).copy rfl (by rw [Nat.add_assoc])

/-- Canonical vertical walk in `Combinatorics.Grid.natGridGraph` from `(x, y₁)` to `(x, y₂)`. -/
@[expose] def natGridVertWalk (x y₁ y₂ : ℕ) : natGridGraph.Walk (x, y₁) (x, y₂) :=
  if h : y₁ ≤ y₂ then
    (natGridVertWalkUp x y₁ (y₂ - y₁)).copy rfl (by rw [Nat.add_sub_of_le h])
  else
    (natGridVertWalkUp x y₂ (y₁ - y₂)).reverse.copy
      (by rw [Nat.add_sub_of_le (by omega)]) rfl

/-- Canonical horizontal walk in `Combinatorics.Grid.natGridGraph` from `(x₁, y)` to `(x₂, y)`. -/
@[expose] def natGridHorizWalk (x₁ x₂ y : ℕ) : natGridGraph.Walk (x₁, y) (x₂, y) :=
  (natGridVertWalk y x₁ x₂).map natGridSwapIso.toHom

/-- The quarter-plane grid graph `Combinatorics.Grid.natGridGraph` is connected. -/
theorem connected_natGridGraph : natGridGraph.Connected :=
  (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦
    ⟨(natGridHorizWalk u.1 v.1 u.2).append (natGridVertWalk v.1 u.2 v.2)⟩, ⟨(0, 0)⟩⟩

end EmbeddingsAndStructure

section WalkBridgesAndContiguity

/-- Along any walk in `natGridGraph` from `u` to `v` with `u.2 < b ≤ v.2`, there is a vertical edge
`s((a, b - 1), (a, b))` traversed by the walk. -/
theorem exists_mem_edgeSet_snd_step_of_lt {u v : ℕ × ℕ} (p : natGridGraph.Walk u v) {b : ℕ}
    (hlo : u.2 < b) (hhi : b ≤ v.2) :
    ∃ a : ℕ, s((a, b - 1), (a, b)) ∈ p.edgeSet := by
  induction p with
  | nil => omega
  | @cons x y z hadj q ih =>
    have hxy := natGridGraph_adj_iff.mp hadj
    by_cases hyb : y.2 < b
    · obtain ⟨a, ha⟩ := ih hyb hhi
      exact ⟨a, SimpleGraph.Walk.edgeSet_cons _ _ ▸ Set.mem_insert_of_mem _ ha⟩
    · have hstep : x.1 = y.1 ∧ x.2 + 1 = y.2 := by omega
      have hby : b = y.2 := by omega
      subst hby
      have hx : (x.1, y.2 - 1) = x := Prod.ext rfl (by omega)
      have hy : (x.1, y.2) = y := Prod.ext hstep.1 rfl
      refine ⟨x.1, ?_⟩
      rw [hx, hy, SimpleGraph.Walk.edgeSet_cons]
      exact Set.mem_insert _ _

/-- Along any walk in `natGridGraph` from `u` to `v` with `u.1 < a ≤ v.1`, there is a horizontal
edge `s((a - 1, b), (a, b))` traversed by the walk. -/
theorem exists_mem_edgeSet_fst_step_of_lt {u v : ℕ × ℕ} (p : natGridGraph.Walk u v) {a : ℕ}
    (hlo : u.1 < a) (hhi : a ≤ v.1) :
    ∃ b : ℕ, s((a - 1, b), (a, b)) ∈ p.edgeSet := by
  obtain ⟨b, hb⟩ := exists_mem_edgeSet_snd_step_of_lt (p.map natGridSwapIso.toHom) hlo hhi
  refine ⟨b, ?_⟩
  rw [SimpleGraph.Walk.edgeSet_map, Set.mem_image] at hb
  obtain ⟨e, he, hmap⟩ := hb
  induction e using Sym2.ind with
  | _ x y =>
    change s(natGridSwapIso x, natGridSwapIso y) = s((b, a - 1), (b, a)) at hmap
    rw [Sym2.eq_iff] at hmap
    rcases hmap with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hx' : x = (a - 1, b) := Prod.ext (congrArg Prod.snd hx) (congrArg Prod.fst hx)
      have hy' : y = (a, b) := Prod.ext (congrArg Prod.snd hy) (congrArg Prod.fst hy)
      rwa [hx', hy'] at he
    · have hx' : x = (a, b) := Prod.ext (congrArg Prod.snd hx) (congrArg Prod.fst hx)
      have hy' : y = (a - 1, b) := Prod.ext (congrArg Prod.snd hy) (congrArg Prod.fst hy)
      rwa [hx', hy', Sym2.eq_swap] at he

/-- A subset `S ⊆ ℕ × ℕ` is **row contiguous** if its first-coordinate projection is
interval-closed: whenever `x < a < x'` with `x, x' ∈ Prod.fst '' S`, we also have
`a ∈ Prod.fst '' S`. -/
@[expose] def IsRowContiguous (S : Set (ℕ × ℕ)) : Prop :=
  ∀ ⦃x a x' : ℕ⦄, x < a → a < x' → x ∈ Prod.fst '' S → x' ∈ Prod.fst '' S → a ∈ Prod.fst '' S

/-- Definitional unfolding of `Combinatorics.Grid.IsRowContiguous`. -/
lemma isRowContiguous_def (S : Set (ℕ × ℕ)) :
    IsRowContiguous S =
      (∀ ⦃x a x' : ℕ⦄, x < a → a < x' → x ∈ Prod.fst '' S → x' ∈ Prod.fst '' S →
        a ∈ Prod.fst '' S) := rfl

/-- Logical characterization of `Combinatorics.Grid.IsRowContiguous`. -/
lemma isRowContiguous_iff (S : Set (ℕ × ℕ)) :
    IsRowContiguous S ↔
      ∀ ⦃x a x' : ℕ⦄, x < a → a < x' → x ∈ Prod.fst '' S → x' ∈ Prod.fst '' S →
        a ∈ Prod.fst '' S := Iff.rfl

/-- A subset `S ⊆ ℕ × ℕ` is **column contiguous** if its second-coordinate projection is
interval-closed: whenever `y < b < y'` with `y, y' ∈ Prod.snd '' S`, we also have
`b ∈ Prod.snd '' S`. -/
@[expose] def IsColContiguous (S : Set (ℕ × ℕ)) : Prop :=
  ∀ ⦃y b y' : ℕ⦄, y < b → b < y' → y ∈ Prod.snd '' S → y' ∈ Prod.snd '' S → b ∈ Prod.snd '' S

/-- Definitional unfolding of `Combinatorics.Grid.IsColContiguous`. -/
lemma isColContiguous_def (S : Set (ℕ × ℕ)) :
    IsColContiguous S =
      (∀ ⦃y b y' : ℕ⦄, y < b → b < y' → y ∈ Prod.snd '' S → y' ∈ Prod.snd '' S →
        b ∈ Prod.snd '' S) := rfl

/-- Logical characterization of `Combinatorics.Grid.IsColContiguous`. -/
lemma isColContiguous_iff (S : Set (ℕ × ℕ)) :
    IsColContiguous S ↔
      ∀ ⦃y b y' : ℕ⦄, y < b → b < y' → y ∈ Prod.snd '' S → y' ∈ Prod.snd '' S →
        b ∈ Prod.snd '' S := Iff.rfl

private lemma ordConnected_iff_strict_interval (T : Set ℕ) :
    T.OrdConnected ↔ ∀ ⦃x a x' : ℕ⦄, x < a → a < x' → x ∈ T → x' ∈ T → a ∈ T := by
  rw [Set.ordConnected_iff]
  refine ⟨fun h x a x' hxa hax' hx hx' ↦ h x hx x' hx' (hxa.trans hax').le ⟨hxa.le, hax'.le⟩,
    fun h x hx x' hx' _ a ha ↦ ?_⟩
  rcases eq_or_lt_of_le ha.1 with rfl | hxa
  · exact hx
  · rcases eq_or_lt_of_le ha.2 with rfl | hax'
    · exact hx'
    · exact h hxa hax' hx hx'

/-- `IsRowContiguous S` is equivalent to `Set.OrdConnected (Prod.fst '' S)`. -/
theorem isRowContiguous_iff_ordConnected (S : Set (ℕ × ℕ)) :
    IsRowContiguous S ↔ (Prod.fst '' S).OrdConnected :=
  (ordConnected_iff_strict_interval (Prod.fst '' S)).symm

/-- `IsColContiguous S` is equivalent to `Set.OrdConnected (Prod.snd '' S)`. -/
theorem isColContiguous_iff_ordConnected (S : Set (ℕ × ℕ)) :
    IsColContiguous S ↔ (Prod.snd '' S).OrdConnected :=
  (ordConnected_iff_strict_interval (Prod.snd '' S)).symm

/-- Column contiguity of `S` equals row contiguity of `Prod.swap '' S`. -/
theorem isColContiguous_iff_isRowContiguous_swap (S : Set (ℕ × ℕ)) :
    IsColContiguous S ↔ IsRowContiguous (Prod.swap '' S) := by
  have himg : Prod.fst '' (Prod.swap '' S) = Prod.snd '' S := by
    rw [Set.image_image]; rfl
  simp only [isColContiguous_iff, isRowContiguous_iff, himg]

/-- Row contiguity of `S` equals column contiguity of `Prod.swap '' S`. -/
theorem isRowContiguous_iff_isColContiguous_swap (S : Set (ℕ × ℕ)) :
    IsRowContiguous S ↔ IsColContiguous (Prod.swap '' S) := by
  have himg : Prod.snd '' (Prod.swap '' S) = Prod.fst '' S := by
    rw [Set.image_image]; rfl
  simp only [isRowContiguous_iff, isColContiguous_iff, himg]

/-- For a nonempty bounded-above row-contiguous set `S`, its first-coordinate projection equals the
closed interval `[sInf (Prod.fst '' S), sSup (Prod.fst '' S)]`. -/
theorem IsRowContiguous.eq_Icc {S : Set (ℕ × ℕ)} (hrow : IsRowContiguous S) (hne : S.Nonempty)
    (hbdd : BddAbove (Prod.fst '' S)) :
    Prod.fst '' S = Set.Icc (sInf (Prod.fst '' S)) (sSup (Prod.fst '' S)) := by
  have hne' : (Prod.fst '' S).Nonempty := hne.image Prod.fst
  refine Set.Subset.antisymm (fun _ hx ↦ ⟨Nat.sInf_le hx, le_csSup hbdd hx⟩) ?_
  intro a ⟨hlo, hhi⟩
  exact ((isRowContiguous_iff_ordConnected S).mp hrow).out
    (Nat.sInf_mem hne') (Nat.sSup_mem hne' hbdd) ⟨hlo, hhi⟩

/-- For a nonempty bounded-above column-contiguous set `S`, its second-coordinate projection equals
the closed interval `[sInf (Prod.snd '' S), sSup (Prod.snd '' S)]`. -/
theorem IsColContiguous.eq_Icc {S : Set (ℕ × ℕ)} (hcol : IsColContiguous S) (hne : S.Nonempty)
    (hbdd : BddAbove (Prod.snd '' S)) :
    Prod.snd '' S = Set.Icc (sInf (Prod.snd '' S)) (sSup (Prod.snd '' S)) := by
  have hswap := ((isColContiguous_iff_isRowContiguous_swap S).mp hcol).eq_Icc
    (hne.image Prod.swap) (by simpa [Set.image_image] using hbdd)
  simpa [Set.image_image] using hswap

private lemma walk_edgeSet_subset_of_connected {H : natGridGraph.Subgraph} (hH : H.Connected)
    {u v : ℕ × ℕ} (hu : u ∈ H.verts) (hv : v ∈ H.verts) :
    ∃ p : natGridGraph.Walk u v, p.edgeSet ⊆ H.edgeSet := by
  obtain ⟨p, hp⟩ :=
    ((SimpleGraph.Subgraph.connected_iff_forall_exists_walk_subgraph H).mp hH).2 hu hv
  exact ⟨p, p.edgeSet_toSubgraph.symm ▸ SimpleGraph.Subgraph.edgeSet_mono hp⟩

/-- The vertex set of any connected subgraph of `Combinatorics.Grid.natGridGraph` is column
contiguous. -/
theorem isColContiguous_verts_of_connected {H : natGridGraph.Subgraph} (hH : H.Connected) :
    IsColContiguous H.verts := by
  intro y b y' hyb hby' ⟨⟨x₁, y₁⟩, hv₁, hy₁⟩ ⟨⟨x₂, y₂⟩, hv₂, hy₂⟩
  dsimp only at hy₁ hy₂
  subst hy₁ hy₂
  obtain ⟨p, hp⟩ := walk_edgeSet_subset_of_connected hH hv₁ hv₂
  obtain ⟨a, ha⟩ := exists_mem_edgeSet_snd_step_of_lt p hyb hby'.le
  exact ⟨(a, b), H.edge_vert (SimpleGraph.Subgraph.mem_edgeSet.mp (hp ha)).symm, rfl⟩

/-- The vertex set of any connected subgraph of `Combinatorics.Grid.natGridGraph` is row
contiguous. -/
theorem isRowContiguous_verts_of_connected {H : natGridGraph.Subgraph} (hH : H.Connected) :
    IsRowContiguous H.verts := by
  intro x a x' hxa hax' ⟨⟨x₁, y₁⟩, hv₁, hx₁⟩ ⟨⟨x₂, y₂⟩, hv₂, hx₂⟩
  dsimp only at hx₁ hx₂
  subst hx₁ hx₂
  obtain ⟨p, hp⟩ := walk_edgeSet_subset_of_connected hH hv₁ hv₂
  obtain ⟨b, hb⟩ := exists_mem_edgeSet_fst_step_of_lt p hxa hax'.le
  exact ⟨(a, b), H.edge_vert (SimpleGraph.Subgraph.mem_edgeSet.mp (hp hb)).symm, rfl⟩

end WalkBridgesAndContiguity

end Combinatorics.Grid
