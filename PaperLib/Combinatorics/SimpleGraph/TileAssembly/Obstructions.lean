/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TileAssembly.Isomorphism
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.PNat.Prime
import Mathlib.Tactic.FinCases

/-!
# Structural Obstructions and Color-Balance Equations

This module develops structural obstructions and linear-algebraic constraints for tile-based DNA
graph self-assembly:

1. **Loop and parallel-edge tile intersections**: pointwise tile negation
   `PaperLib.TileAssembly.Tile.neg`, multiset intersection bounds `2 ≤ (t.neg ∩ t).card` for
   loops and `2 ≤ (t₁.neg ∩ t₂).card` for parallel edges, and the simplicity criterion
   `PaperLib.TileAssembly.Pot.simple_of_realizes_of_card_inter_le_one`.
2. **Scenario `3` incident same-color orientation coherence**: on any finite connected loopless
   multigraph, any `3`-realization orients all incident edges of a fixed color either all outgoing
   from or all incoming to a vertex, making every tile sign-consistent (`Disjoint t.neg t`).
3. **Color-balance linear system**: tile multiplicities
   `PaperLib.TileAssembly.Orientation.tileCount`, vertex/degree counting identities, color-class
   edge-count identities, the color-balance matrix `PaperLib.TileAssembly.Pot.colorBalanceMatrix`,
   and the primitive `1`-D `ℚ`-kernel order lower bound and equality criterion.

## Main definitions

* `PaperLib.TileAssembly.Tile.neg`: pointwise sign negation of a tile.
* `PaperLib.TileAssembly.Orientation.tileCount`: number of vertices of a finite multigraph
  receiving a given tile.
* `PaperLib.TileAssembly.Pot.colorBalanceMatrix`: integer color-balance matrix `A_P` of a pot.
* `PaperLib.TileAssembly.Pot.colorBalanceKernelNat`: set `K_ℕ^+(P)` of nonzero nonnegative
  integer vectors in the kernel of `A_P`.

## Main results

* `PaperLib.TileAssembly.Orientation.two_le_card_inter_neg_of_isLoopAt`,
  `PaperLib.TileAssembly.Orientation.two_le_card_inter_neg_of_parallel`,
  `PaperLib.TileAssembly.Pot.loopless_of_realizes_of_card_inter_le_one`,
  `PaperLib.TileAssembly.Pot.simple_of_realizes_of_card_inter_le_one`: loop and parallel-edge
  obstructions and the simplicity criterion.
* `PaperLib.TileAssembly.Orientation.not_tail_and_head_of_realizesIn_three`,
  `PaperLib.TileAssembly.Orientation.tail_eq_tail_or_head_eq_head_of_realizesIn_three`,
  `PaperLib.TileAssembly.Orientation.disjoint_neg_inducedTile_of_realizesIn_three`,
  `PaperLib.TileAssembly.Orientation.neg_inter_inducedTile_eq_zero_of_realizesIn_three`:
  Scenario `3` same-color incident-edge orientation coherence and sign consistency.
* `PaperLib.TileAssembly.Orientation.sum_tileCount_eq_ncard`,
  `PaperLib.TileAssembly.Orientation.sum_card_mul_tileCount_eq_two_mul_ncard`,
  `PaperLib.TileAssembly.Orientation.sum_count_coe_mul_tileCount`,
  `PaperLib.TileAssembly.Orientation.sum_count_neg_coe_mul_tileCount`: vertex, degree, and
  color-class counting identities.
* `PaperLib.TileAssembly.Orientation.colorBalanceMatrix_mulVec_tileCount`,
  `PaperLib.TileAssembly.Orientation.colorBalanceMatrix_rat_mulVec_tileCount`,
  `PaperLib.TileAssembly.Pot.exists_mem_colorBalanceKernelNat_sum_eq_ncard`,
  `PaperLib.TileAssembly.Pot.tileCount_eq_nsmul_of_span_ker_eq`: color-balance linear system and
  primitive `1`-D `ℚ`-kernel order bound and equality criterion.

## References

* S. Bonvicini and M. M. Ferrari, *On the minimum number of bond-edge types and tile types: An
  approach by edge-colorings of graphs*, Discrete Applied Mathematics **277** (2019), 1–13,
  DOI: `10.1016/j.dam.2019.09.004`.
* S. M. Summers, *Reducing Tile Complexity for the Self-assembly of Scaled Shapes Through
  Temperature Programming*, Algorithmica **63** (2011), no. 1–2, 117–136,
  DOI: `10.1007/s00453-011-9522-5`.
* J. Ellis-Monaghan and G. Pangborn, *Using DNA Self-assembly Design Strategies to Motivate Graph
  Theory Concepts*, Mathematical Modelling of Natural Phenomena **6** (2011), no. 6, 96–107,
  DOI: `10.1051/mmnp/20116606`.
* B. Bollobás, *Modern Graph Theory*, Springer, 1998, DOI: `10.1007/978-1-4612-0619-4`.
* S. Jukna, *Extremal Combinatorics*, Springer, 2011, DOI: `10.1007/978-3-642-17364-6`.
* M. Aigner, *Combinatorial Theory*, Springer, 1997, DOI: `10.1007/978-3-642-59101-3`.
-/

public section

open Set
open scoped Graph Matrix

universe u v

namespace PaperLib.TileAssembly

open _root_.Graph

private theorem pnat_coe_pos (c : ℕ+) : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.mpr c.2

/-! ### Tile Negation and Loop / Parallel-Edge Obstructions -/

section TileNegAndLoopMultiedge

/-- Pointwise sign negation `-t` of a tile `t`. -/
@[expose] def Tile.neg (t : Tile) : Tile := t.map (-·)

/-- Definitional unfolding of `PaperLib.TileAssembly.Tile.neg`. -/
theorem Tile.neg_def (t : Tile) : Tile.neg t = t.map (-·) := rfl

@[simp, grind =] theorem Tile.neg_zero : Tile.neg 0 = 0 := rfl

@[simp, grind =] theorem Tile.neg_cons (z : ℤ) (t : Tile) :
    Tile.neg (z ::ₘ t) = (-z) ::ₘ Tile.neg t := Multiset.map_cons _ z t

@[simp, grind =] theorem Tile.neg_singleton (z : ℤ) :
    Tile.neg ({z} : Tile) = ({-z} : Tile) := rfl

@[simp, grind =] theorem Tile.neg_add (s t : Tile) :
    Tile.neg (s + t) = Tile.neg s + Tile.neg t := Multiset.map_add _ s t

@[simp, grind =] theorem Tile.card_neg (t : Tile) : (Tile.neg t).card = t.card :=
  Multiset.card_map _ t

@[simp, grind =] theorem Tile.mem_neg {t : Tile} {z : ℤ} : z ∈ Tile.neg t ↔ -z ∈ t := by
  simp only [Tile.neg_def, Multiset.mem_map]
  exact ⟨fun ⟨w, hw, h⟩ ↦ by simpa [← h] using hw, fun h ↦ ⟨-z, h, neg_neg z⟩⟩

@[simp, grind =] theorem Tile.count_neg (t : Tile) (z : ℤ) :
    (Tile.neg t).count z = t.count (-z) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Tile.neg_cons, Multiset.count_cons, Multiset.count_cons, ih]
    by_cases h : z = -a
    · subst h; simp
    · have h' : -z ≠ a := fun h0 ↦ h (by omega)
      simp [h, h']

@[simp, grind =] theorem Tile.neg_neg (t : Tile) : Tile.neg (Tile.neg t) = t := by
  ext z; simp

@[simp, grind =] theorem Tile.absTile_neg_eq (t : Tile) : absTile (Tile.neg t) = absTile t :=
  absTile_neg t

/-- Reversing an orientation negates every induced vertex tile. -/
theorem Orientation.inducedTile_reverse_eq_neg {α : Type u} {β : Type v}
    {G : Graph α β} [Finite E(G)] (o : G.Orientation) (lam : E(G) → ℕ+) (x : V(G)) :
    Orientation.inducedTile o.reverse lam x = (Orientation.inducedTile o lam x).neg :=
  Orientation.inducedTile_reverse o lam x

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem singleton_le_inducedTile_out [Finite E(G)] (o : G.Orientation) (lam : E(G) → ℕ+)
    {e : E(G)} {x : V(G)} (htail : o.tail e = x) :
    ({(lam e : ℤ)} : Tile) ≤ Orientation.inducedTile o lam x := by
  rw [Orientation.inducedTile_def]
  have he : e ∈ Orientation.outEdges o x := (Orientation.mem_outEdges o x e).mpr htail
  exact le_trans (Multiset.singleton_le.mpr (Multiset.mem_map.mpr
    ⟨e, he, rfl⟩)) (Multiset.le_add_right _ _)

private theorem singleton_le_inducedTile_in [Finite E(G)] (o : G.Orientation) (lam : E(G) → ℕ+)
    {e : E(G)} {x : V(G)} (hhead : o.head e = x) :
    ({-(lam e : ℤ)} : Tile) ≤ Orientation.inducedTile o lam x := by
  rw [Orientation.inducedTile_def]
  have he : e ∈ Orientation.inEdges o x := (Orientation.mem_inEdges o x e).mpr hhead
  exact le_trans (Multiset.singleton_le.mpr (Multiset.mem_map.mpr
    ⟨e, he, rfl⟩)) (Multiset.le_add_left _ _)

/-- If `G` has a loop `e` at `x`, then `{(lam e : ℤ), -(lam e : ℤ)} ≤ t.neg ∩ t` for
`t = Orientation.inducedTile o lam x`, so `2 ≤ (t.neg ∩ t).card`. -/
theorem Orientation.two_le_card_inter_neg_of_isLoopAt [Finite E(G)] (o : G.Orientation)
    (lam : E(G) → ℕ+) {e : E(G)} {x : V(G)} (hloop : G.IsLoopAt e.1 x.1) :
    ({(lam e : ℤ), -(lam e : ℤ)} : Tile) ≤
        (Orientation.inducedTile o lam x).neg ∩ Orientation.inducedTile o lam x ∧
      2 ≤ ((Orientation.inducedTile o lam x).neg ∩ Orientation.inducedTile o lam x).card := by
  have htail : o.tail e = x :=
    Subtype.ext ((o.tail_inc e).eq_or_eq_of_isLink hloop |>.elim id id)
  have hhead : o.head e = x :=
    Subtype.ext ((o.head_inc e).eq_or_eq_of_isLink hloop |>.elim id id)
  have hne : (lam e : ℤ) ≠ -(lam e : ℤ) := by
    have := pnat_coe_pos (lam e); omega
  have hle_t : ({(lam e : ℤ), -(lam e : ℤ)} : Tile) ≤ Orientation.inducedTile o lam x := by
    rw [Orientation.inducedTile_def]
    have h1 : ({(lam e : ℤ)} : Tile) ≤
        (Orientation.outEdges o x).val.map (fun e ↦ (lam e : ℤ)) :=
      Multiset.singleton_le.mpr (Multiset.mem_map.mpr
        ⟨e, (Orientation.mem_outEdges o x e).mpr htail, rfl⟩)
    have h2 : ({-(lam e : ℤ)} : Tile) ≤
        (Orientation.inEdges o x).val.map (fun e ↦ -(lam e : ℤ)) :=
      Multiset.singleton_le.mpr (Multiset.mem_map.mpr
        ⟨e, (Orientation.mem_inEdges o x e).mpr hhead, rfl⟩)
    simpa [Multiset.insert_eq_cons] using add_le_add h1 h2
  have hle_neg :
      ({(lam e : ℤ), -(lam e : ℤ)} : Tile) ≤ (Orientation.inducedTile o lam x).neg := by
    rw [Multiset.le_iff_count]
    intro w
    rw [Tile.count_neg]
    have hc1 := Multiset.le_iff_count.mp hle_t (-w)
    by_cases hw1 : w = (lam e : ℤ) <;> by_cases hw2 : w = -(lam e : ℤ)
    · exact absurd (hw1.symm.trans hw2) hne
    · subst hw1
      have : ({(lam e : ℤ), -(lam e : ℤ)} : Tile).count (-(lam e : ℤ)) = 1 := by
        simp [Multiset.insert_eq_cons, hne.symm]
      have : ({(lam e : ℤ), -(lam e : ℤ)} : Tile).count (lam e : ℤ) = 1 := by
        simp [Multiset.insert_eq_cons, hne]
      omega
    · subst hw2
      have : ({(lam e : ℤ), -(lam e : ℤ)} : Tile).count (lam e : ℤ) = 1 := by
        simp [Multiset.insert_eq_cons, hne]
      have : ({(lam e : ℤ), -(lam e : ℤ)} : Tile).count (-(lam e : ℤ)) = 1 := by
        simp [Multiset.insert_eq_cons, hne.symm]
      simpa using hc1
    · simp [Multiset.insert_eq_cons, hw1, hw2]
  have hinter := Multiset.le_inter hle_neg hle_t
  refine ⟨hinter, ?_⟩
  have hcard := Multiset.card_le_card hinter
  simpa using hcard

private theorem pair_le_finset_val {ι : Type*} {a b : ι} (hab : a ≠ b)
    {s : Finset ι} (ha : a ∈ s) (hb : b ∈ s) : (a ::ₘ {b} : Multiset ι) ≤ s.val := by
  classical
  rw [Multiset.le_iff_count]
  intro e
  by_cases hea : e = a <;> by_cases heb : e = b
  · exact absurd (hea.symm.trans heb) hab
  · subst hea
    have hc : (e ::ₘ {b} : Multiset ι).count e = 1 := by simp [heb]
    rw [hc]
    exact Multiset.count_pos.mpr ha
  · subst heb
    have hc : (a ::ₘ {e} : Multiset ι).count e = 1 := by simp [hea]
    rw [hc]
    exact Multiset.count_pos.mpr hb
  · simp [hea, heb]

private theorem pair_le_of_distinct_edges [Finite E(G)] (o : G.Orientation) (lam : E(G) → ℕ+)
    {e₁ e₂ : E(G)} (hne : e₁ ≠ e₂) {x y : V(G)}
    (hl₁ : G.IsLink e₁.1 x.1 y.1) (hl₂ : G.IsLink e₂.1 x.1 y.1) :
    ∃ z₁ z₂ : ℤ, ({z₁, z₂} : Tile) ≤ Orientation.inducedTile o lam x ∧
      ({-z₁, -z₂} : Tile) ≤ Orientation.inducedTile o lam y := by
  classical
  by_cases hxy : x = y
  · subst hxy
    have hloop : G.IsLoopAt e₁.1 x.1 := hl₁
    have h1 := Orientation.two_le_card_inter_neg_of_isLoopAt o lam hloop
    refine ⟨(lam e₁ : ℤ), -(lam e₁ : ℤ), le_trans h1.1 Multiset.inter_le_right, ?_⟩
    have hneg : ({-(lam e₁ : ℤ), -(-(lam e₁ : ℤ))} : Tile) =
        ({(lam e₁ : ℤ), -(lam e₁ : ℤ)} : Tile) := by
      rw [neg_neg, Multiset.pair_comm]
    rw [hneg]
    exact le_trans h1.1 Multiset.inter_le_right
  · have hend : ∀ {e : E(G)}, G.IsLink e.1 x.1 y.1 →
        (o.tail e = x ∧ o.head e = y) ∨ (o.tail e = y ∧ o.head e = x) := fun {e} hl ↦ by
      rcases (o.isLink e).eq_and_eq_or_eq_and_eq hl with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact Or.inl ⟨Subtype.ext ht, Subtype.ext hh⟩
      · exact Or.inr ⟨Subtype.ext ht, Subtype.ext hh⟩
    have hpair_out : ∀ {v : V(G)} {a b : E(G)}, a ≠ b →
        a ∈ Orientation.outEdges o v → b ∈ Orientation.outEdges o v →
        ({(lam a : ℤ), (lam b : ℤ)} : Tile) ≤ Orientation.inducedTile o lam v :=
      fun {v a b} hab ha hb ↦ by
      rw [Orientation.inducedTile_def]
      refine le_trans ?_ (Multiset.le_add_right _ _)
      simpa [Multiset.insert_eq_cons] using
        Multiset.map_le_map (f := fun e : E(G) ↦ (lam e : ℤ)) (pair_le_finset_val hab ha hb)
    have hpair_in : ∀ {v : V(G)} {a b : E(G)}, a ≠ b →
        a ∈ Orientation.inEdges o v → b ∈ Orientation.inEdges o v →
        ({-(lam a : ℤ), -(lam b : ℤ)} : Tile) ≤ Orientation.inducedTile o lam v :=
      fun {v a b} hab ha hb ↦ by
      rw [Orientation.inducedTile_def]
      refine le_trans ?_ (Multiset.le_add_left _ _)
      simpa [Multiset.insert_eq_cons] using
        Multiset.map_le_map (f := fun e : E(G) ↦ -(lam e : ℤ)) (pair_le_finset_val hab ha hb)
    rcases hend hl₁ with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;>
      rcases hend hl₂ with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
    · exact ⟨(lam e₁ : ℤ), (lam e₂ : ℤ),
        hpair_out hne ((Orientation.mem_outEdges o x e₁).mpr ht1)
          ((Orientation.mem_outEdges o x e₂).mpr ht2),
        hpair_in hne ((Orientation.mem_inEdges o y e₁).mpr hh1)
          ((Orientation.mem_inEdges o y e₂).mpr hh2)⟩
    · refine ⟨(lam e₁ : ℤ), -(lam e₂ : ℤ), ?_, ?_⟩
      · rw [Orientation.inducedTile_def]
        simpa [Multiset.insert_eq_cons] using add_le_add
          (Multiset.singleton_le.mpr (Multiset.mem_map.mpr
            ⟨e₁, (Orientation.mem_outEdges o x e₁).mpr ht1, rfl⟩))
          (Multiset.singleton_le.mpr (Multiset.mem_map.mpr
            ⟨e₂, (Orientation.mem_inEdges o x e₂).mpr hh2, rfl⟩))
      · rw [Orientation.inducedTile_def, neg_neg, add_comm]
        simpa [Multiset.insert_eq_cons] using add_le_add
          (Multiset.singleton_le.mpr (Multiset.mem_map.mpr
            ⟨e₁, (Orientation.mem_inEdges o y e₁).mpr hh1, rfl⟩))
          (Multiset.singleton_le.mpr (Multiset.mem_map.mpr
            ⟨e₂, (Orientation.mem_outEdges o y e₂).mpr ht2, rfl⟩))
    · refine ⟨-(lam e₁ : ℤ), (lam e₂ : ℤ), ?_, ?_⟩
      · rw [Orientation.inducedTile_def, add_comm]
        simpa [Multiset.insert_eq_cons] using add_le_add
          (Multiset.singleton_le.mpr (Multiset.mem_map.mpr
            ⟨e₁, (Orientation.mem_inEdges o x e₁).mpr hh1, rfl⟩))
          (Multiset.singleton_le.mpr (Multiset.mem_map.mpr
            ⟨e₂, (Orientation.mem_outEdges o x e₂).mpr ht2, rfl⟩))
      · rw [Orientation.inducedTile_def, neg_neg]
        simpa [Multiset.insert_eq_cons] using add_le_add
          (Multiset.singleton_le.mpr (Multiset.mem_map.mpr
            ⟨e₁, (Orientation.mem_outEdges o y e₁).mpr ht1, rfl⟩))
          (Multiset.singleton_le.mpr (Multiset.mem_map.mpr
            ⟨e₂, (Orientation.mem_inEdges o y e₂).mpr hh2, rfl⟩))
    · refine ⟨-(lam e₁ : ℤ), -(lam e₂ : ℤ),
        hpair_in hne ((Orientation.mem_inEdges o x e₁).mpr hh1)
          ((Orientation.mem_inEdges o x e₂).mpr hh2), ?_⟩
      simpa only [neg_neg] using
        hpair_out hne ((Orientation.mem_outEdges o y e₁).mpr ht1)
          ((Orientation.mem_outEdges o y e₂).mpr ht2)

/-- If `e₁ ≠ e₂` are parallel edges linking `x` and `y` in `G`, then
`2 ≤ ((Orientation.inducedTile o lam x).neg ∩ Orientation.inducedTile o lam y).card`. -/
theorem Orientation.two_le_card_inter_neg_of_parallel [Finite E(G)] (o : G.Orientation)
    (lam : E(G) → ℕ+) {e₁ e₂ : E(G)} (hne : e₁ ≠ e₂) {x y : V(G)}
    (hl₁ : G.IsLink e₁.1 x.1 y.1) (hl₂ : G.IsLink e₂.1 x.1 y.1) :
    2 ≤ ((Orientation.inducedTile o lam x).neg ∩ Orientation.inducedTile o lam y).card := by
  obtain ⟨z₁, z₂, hx, hy⟩ := pair_le_of_distinct_edges o lam hne hl₁ hl₂
  have hneg : ({-z₁, -z₂} : Tile) ≤ (Orientation.inducedTile o lam x).neg := by
    rw [Tile.neg_def]
    simpa [Multiset.insert_eq_cons] using Multiset.map_le_map (f := fun z : ℤ ↦ -z) hx
  have hinter := Multiset.le_inter hneg hy
  exact le_trans (by simp) (Multiset.card_le_card hinter)

/-- If `(t.neg ∩ t).card ≤ 1` for all `t ∈ P`, then every graph realized by `P` is loopless. -/
theorem Pot.loopless_of_realizes_of_card_inter_le_one {P : Pot}
    (hinter : ∀ t ∈ P, (t.neg ∩ t).card ≤ 1) {H : Graph α β} (hH : P.Realizes H) :
    H.Loopless := by
  obtain ⟨_, _, _, o, lam, hsub⟩ := hH
  rw [Graph.loopless_iff]
  intro e x hloop
  have hx : x ∈ V(H) := hloop.vertex_mem
  have he : e ∈ E(H) := hloop.edge_mem
  have hle :=
    (Orientation.two_le_card_inter_neg_of_isLoopAt o lam (e := ⟨e, he⟩) (x := ⟨x, hx⟩) hloop).2
  have hmem : Orientation.inducedTile o lam ⟨x, hx⟩ ∈ P :=
    hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨⟨x, hx⟩, rfl⟩)
  have h1 := hinter _ hmem
  omega

/-- If `(t₁.neg ∩ t₂).card ≤ 1` for all `t₁, t₂ ∈ P` (including `t₁ = t₂`), then every graph
realized by `P` is simple. -/
theorem Pot.simple_of_realizes_of_card_inter_le_one {P : Pot}
    (hinter : ∀ t₁ ∈ P, ∀ t₂ ∈ P, (t₁.neg ∩ t₂).card ≤ 1) {H : Graph α β} (hH : P.Realizes H) :
    H.Simple := by
  have hloop : H.Loopless :=
    Pot.loopless_of_realizes_of_card_inter_le_one (fun t ht ↦ hinter t ht t ht) hH
  obtain ⟨_, _, _, o, lam, hsub⟩ := hH
  refine Graph.Simple.mk fun {e₁ e₂ x y} hl₁ hl₂ ↦ ?_
  by_contra hne
  have he₁ : e₁ ∈ E(H) := hl₁.edge_mem
  have he₂ : e₂ ∈ E(H) := hl₂.edge_mem
  have hx : x ∈ V(H) := hl₁.left_mem
  have hy : y ∈ V(H) := hl₁.right_mem
  have hne' : (⟨e₁, he₁⟩ : E(H)) ≠ ⟨e₂, he₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
  have h2 := Orientation.two_le_card_inter_neg_of_parallel o lam hne'
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hl₁ hl₂
  have ht1 : Orientation.inducedTile o lam ⟨x, hx⟩ ∈ P :=
    hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨⟨x, hx⟩, rfl⟩)
  have ht2 : Orientation.inducedTile o lam ⟨y, hy⟩ ∈ P :=
    hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨⟨y, hy⟩, rfl⟩)
  have h1 := hinter _ ht1 _ ht2
  omega

end TileNegAndLoopMultiedge

/-! ### Scenario `3` Incident Same-Color Orientation Coherence -/

section SameColorOrientation

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem card_filter_sdiff_pair {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι) (hab : a ≠ b) (p : ι → Prop) [DecidablePred p] :
    (s.filter p).card = ((s.filter p) \ {a, b}).card +
      (if a ∈ s ∧ p a then 1 else 0) + (if b ∈ s ∧ p b then 1 else 0) := by
  have hdisj1 : Disjoint ((s.filter p) \ {a, b}) ({a, b} ∩ s.filter p) :=
    disjoint_sdiff_self_left.mono_right Finset.inter_subset_left
  have hunion : (s.filter p) \ {a, b} ∪ ({a, b} ∩ s.filter p) = s.filter p := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hpair : ({a, b} ∩ s.filter p).card =
      (if a ∈ s ∧ p a then 1 else 0) + (if b ∈ s ∧ p b then 1 else 0) := by
    by_cases ha : a ∈ s ∧ p a <;> by_cases hb : b ∈ s ∧ p b
    · have hsub : {a, b} ∩ s.filter p = {a, b} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
        exact ⟨fun h ↦ h.1, by rintro (rfl | rfl); exacts [⟨Or.inl rfl, ha⟩, ⟨Or.inr rfl, hb⟩]⟩
      rw [hsub, Finset.card_pair hab]; simp [ha, hb]
    · have hsub : {a, b} ∩ s.filter p = {a} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
        exact ⟨by rintro ⟨rfl | rfl, hx⟩; exacts [rfl, absurd hx hb],
          fun h ↦ ⟨Or.inl h, h ▸ ha⟩⟩
      rw [hsub]; simp [ha, hb]
    · have hsub : {a, b} ∩ s.filter p = {b} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
        exact ⟨by rintro ⟨rfl | rfl, hx⟩; exacts [absurd hx ha, rfl],
          fun h ↦ ⟨Or.inr h, h ▸ hb⟩⟩
      rw [hsub]; simp [ha, hb]
    · have hsub : {a, b} ∩ s.filter p = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) hx hpx
        · exact ha ⟨hx, hpx⟩
        · exact hb ⟨hx, hpx⟩
      rw [hsub]; simp [ha, hb]
  conv_lhs => rw [← hunion, Finset.card_union_of_disjoint hdisj1, hpair, ← add_assoc]

/-- On any finite connected loopless multigraph `G`, if `(o, lam)` is a `3`-realization of `G`,
then no two incident edges `e₁, e₂` of the same color can have `o.tail e₁ = x` and
`o.head e₂ = x`. -/
theorem Orientation.not_tail_and_head_of_realizesIn_three [G.Loopless] [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (lam : E(G) → ℕ+) (h3 : (Orientation.inducedPot o lam).RealizesIn 3 G)
    {x : V(G)} {e₁ e₂ : E(G)} (ht1 : o.tail e₁ = x) (hh2 : o.head e₂ = x)
    (hcol : lam e₁ = lam e₂) : False := by
  classical
  have hne : e₁ ≠ e₂ := by
    intro heq
    have hloop : G.IsLoopAt e₁.1 x.1 := by
      have hl := o.isLink e₁
      have hh1 : o.head e₁ = x := by rw [heq, hh2]
      rw [ht1, hh1] at hl
      exact hl
    exact G.not_isLoopAt e₁.1 x.1 hloop
  let y : V(G) := o.head e₁
  let z : V(G) := o.tail e₂
  let oH_tail : E(G) → V(G) := fun e ↦ if e = e₁ then x else if e = e₂ then z else o.tail e
  let oH_head : E(G) → V(G) := fun e ↦ if e = e₁ then x else if e = e₂ then y else o.head e
  let H : Graph α β :=
    { vertexSet := V(G)
      edgeSet := E(G)
      IsLink := fun e u v ↦ ∃ he : e ∈ E(G),
        (u = (oH_tail ⟨e, he⟩).1 ∧ v = (oH_head ⟨e, he⟩).1) ∨
          (u = (oH_head ⟨e, he⟩).1 ∧ v = (oH_tail ⟨e, he⟩).1)
      isLink_symm := fun _ _ ↦
        { symm := fun _ _ ⟨he, h⟩ ↦ ⟨he, h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩ }
      eq_or_eq_of_isLink_of_isLink := by
        rintro e u v p q ⟨he, h1⟩ ⟨_, h2⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rfl
        · right; rfl
        · right; rfl
        · left; rfl
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun he ↦ ⟨(oH_tail ⟨e, he⟩).1, (oH_head ⟨e, he⟩).1, he, Or.inl ⟨rfl, rfl⟩⟩,
          fun ⟨_, _, he, _⟩ ↦ he⟩
      left_mem_of_isLink := by
        rintro e u v ⟨he, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact (oH_tail ⟨e, he⟩).2
        · exact (oH_head ⟨e, he⟩).2 }
  have hVH : V(H) = V(G) := rfl
  have _ : Finite V(H) := ‹Finite V(G)›
  have _ : Finite E(H) := ‹Finite E(G)›
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let oH : H.Orientation :=
    { tail := fun e ↦ ⟨(oH_tail ⟨e.1, e.2⟩).1, (oH_tail ⟨e.1, e.2⟩).2⟩
      head := fun e ↦ ⟨(oH_head ⟨e.1, e.2⟩).1, (oH_head ⟨e.1, e.2⟩).2⟩
      isLink := fun e ↦ ⟨e.2, Or.inl ⟨rfl, rfl⟩⟩ }
  let lamH : E(H) → ℕ+ := fun e ↦ lam ⟨e.1, e.2⟩
  have htile_eq : ∀ v : V(G),
      Orientation.inducedTile oH lamH ⟨v.1, v.2⟩ = Orientation.inducedTile o lam v := by
    intro v
    ext w
    have hout_eq : ∀ c' : ℕ+, (Orientation.inducedTile oH lamH ⟨v.1, v.2⟩).count (c' : ℤ) =
        (Orientation.inducedTile o lam v).count (c' : ℤ) := fun c' ↦ by
      rw [Orientation.count_coe_inducedTile oH, Orientation.count_coe_inducedTile o]
      let e1H : E(H) := ⟨e₁.1, e₁.2⟩
      let e2H : E(H) := ⟨e₂.1, e₂.2⟩
      have hneH : e1H ≠ e2H := fun h ↦ hne (Subtype.ext (congrArg Subtype.val h))
      have hLHS : ((Orientation.outEdges oH ⟨v.1, v.2⟩).filter fun e ↦ lamH e = c') =
          (Finset.univ : Finset E(H)).filter fun e ↦ oH.tail e = ⟨v.1, v.2⟩ ∧ lamH e = c' := by
        ext e; simp
      have hRHS : ((Orientation.outEdges o v).filter fun e ↦ lam e = c') =
          (Finset.univ : Finset E(G)).filter fun e ↦ o.tail e = v ∧ lam e = c' := by
        ext e; simp
      rw [hLHS, hRHS,
        card_filter_sdiff_pair Finset.univ e1H e2H hneH
          (fun e ↦ oH.tail e = ⟨v.1, v.2⟩ ∧ lamH e = c'),
        card_filter_sdiff_pair Finset.univ e₁ e₂ hne
          (fun e ↦ o.tail e = v ∧ lam e = c')]
      have hrest : (((Finset.univ : Finset E(H)).filter
            fun e ↦ oH.tail e = ⟨v.1, v.2⟩ ∧ lamH e = c') \ {e1H, e2H}).card =
          (((Finset.univ : Finset E(G)).filter
            fun e ↦ o.tail e = v ∧ lam e = c') \ {e₁, e₂}).card := by
        refine Finset.card_bij (fun e _ ↦ ⟨e.1, e.2⟩) (fun e he ↦ ?_)
          (fun a _ b _ hab ↦ Subtype.ext (congrArg Subtype.val hab)) (fun e he ↦ ?_)
        · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, not_or] at he ⊢
          have he1' : (⟨e.1, e.2⟩ : E(G)) ≠ e₁ :=
            fun h ↦ he.2.1 (Subtype.ext (congrArg Subtype.val h))
          have he2' : (⟨e.1, e.2⟩ : E(G)) ≠ e₂ :=
            fun h ↦ he.2.2 (Subtype.ext (congrArg Subtype.val h))
          have htail : o.tail ⟨e.1, e.2⟩ = v := by
            have h' : (oH.tail e).1 = v.1 := congrArg Subtype.val he.1.1
            have h'' : (oH_tail ⟨e.1, e.2⟩).1 = v.1 := h'
            simp only [oH_tail, he1', he2', ↓reduceIte] at h''
            exact Subtype.ext h''
          exact ⟨⟨htail, he.1.2⟩, he1', he2'⟩
        · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, not_or] at he ⊢
          refine ⟨⟨e.1, e.2⟩, ⟨⟨?_, he.1.2⟩, ?_, ?_⟩, rfl⟩
          · change (⟨(oH_tail e).1, (oH_tail e).2⟩ : V(H)) = ⟨v.1, v.2⟩
            simp only [oH_tail, he.2.1, he.2.2, ↓reduceIte]
            exact congrArg (fun u : V(G) ↦ (⟨u.1, u.2⟩ : V(H))) he.1.1
          · exact fun h ↦ he.2.1 (Subtype.ext (congrArg Subtype.val h))
          · exact fun h ↦ he.2.2 (Subtype.ext (congrArg Subtype.val h))
      have ht1H : oH.tail e1H = ⟨v.1, v.2⟩ ↔ x = v := by
        simp [oH, oH_tail, e1H, Subtype.ext_iff]
      have ht2H : oH.tail e2H = ⟨v.1, v.2⟩ ↔ z = v := by
        have hne' : e₂ ≠ e₁ := hne.symm
        change (⟨(oH_tail e₂).1, (oH_tail e₂).2⟩ : V(H)) = ⟨v.1, v.2⟩ ↔ z = v
        simp only [oH_tail, hne', ↓reduceIte]
        exact ⟨fun h ↦ Subtype.ext (congrArg Subtype.val h), fun h ↦ h ▸ rfl⟩
      have hlam1H : lamH e1H = lam e₁ := rfl
      have hlam2H : lamH e2H = lam e₂ := rfl
      rw [hrest]
      simp only [Finset.mem_univ, true_and, ht1H, ht2H, hlam1H, hlam2H, ht1]
      rfl
    have hin_eq : ∀ c' : ℕ+, (Orientation.inducedTile oH lamH ⟨v.1, v.2⟩).count (-(c' : ℤ)) =
        (Orientation.inducedTile o lam v).count (-(c' : ℤ)) := fun c' ↦ by
      rw [Orientation.count_neg_coe_inducedTile oH, Orientation.count_neg_coe_inducedTile o]
      let e1H : E(H) := ⟨e₁.1, e₁.2⟩
      let e2H : E(H) := ⟨e₂.1, e₂.2⟩
      have hneH : e1H ≠ e2H := fun h ↦ hne (Subtype.ext (congrArg Subtype.val h))
      have hLHS : ((Orientation.inEdges oH ⟨v.1, v.2⟩).filter fun e ↦ lamH e = c') =
          (Finset.univ : Finset E(H)).filter fun e ↦ oH.head e = ⟨v.1, v.2⟩ ∧ lamH e = c' := by
        ext e; simp
      have hRHS : ((Orientation.inEdges o v).filter fun e ↦ lam e = c') =
          (Finset.univ : Finset E(G)).filter fun e ↦ o.head e = v ∧ lam e = c' := by
        ext e; simp
      rw [hLHS, hRHS,
        card_filter_sdiff_pair Finset.univ e1H e2H hneH
          (fun e ↦ oH.head e = ⟨v.1, v.2⟩ ∧ lamH e = c'),
        card_filter_sdiff_pair Finset.univ e₁ e₂ hne
          (fun e ↦ o.head e = v ∧ lam e = c')]
      have hrest : (((Finset.univ : Finset E(H)).filter
            fun e ↦ oH.head e = ⟨v.1, v.2⟩ ∧ lamH e = c') \ {e1H, e2H}).card =
          (((Finset.univ : Finset E(G)).filter
            fun e ↦ o.head e = v ∧ lam e = c') \ {e₁, e₂}).card := by
        refine Finset.card_bij (fun e _ ↦ ⟨e.1, e.2⟩) (fun e he ↦ ?_)
          (fun a _ b _ hab ↦ Subtype.ext (congrArg Subtype.val hab)) (fun e he ↦ ?_)
        · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, not_or] at he ⊢
          have he1' : (⟨e.1, e.2⟩ : E(G)) ≠ e₁ :=
            fun h ↦ he.2.1 (Subtype.ext (congrArg Subtype.val h))
          have he2' : (⟨e.1, e.2⟩ : E(G)) ≠ e₂ :=
            fun h ↦ he.2.2 (Subtype.ext (congrArg Subtype.val h))
          have hhead : o.head ⟨e.1, e.2⟩ = v := by
            have h' : (oH.head e).1 = v.1 := congrArg Subtype.val he.1.1
            have h'' : (oH_head ⟨e.1, e.2⟩).1 = v.1 := h'
            simp only [oH_head, he1', he2', ↓reduceIte] at h''
            exact Subtype.ext h''
          exact ⟨⟨hhead, he.1.2⟩, he1', he2'⟩
        · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, not_or] at he ⊢
          refine ⟨⟨e.1, e.2⟩, ⟨⟨?_, he.1.2⟩, ?_, ?_⟩, rfl⟩
          · change (⟨(oH_head e).1, (oH_head e).2⟩ : V(H)) = ⟨v.1, v.2⟩
            simp only [oH_head, he.2.1, he.2.2, ↓reduceIte]
            exact congrArg (fun u : V(G) ↦ (⟨u.1, u.2⟩ : V(H))) he.1.1
          · exact fun h ↦ he.2.1 (Subtype.ext (congrArg Subtype.val h))
          · exact fun h ↦ he.2.2 (Subtype.ext (congrArg Subtype.val h))
      have hh1H : oH.head e1H = ⟨v.1, v.2⟩ ↔ x = v := by
        simp [oH, oH_head, e1H, Subtype.ext_iff]
      have hh2H : oH.head e2H = ⟨v.1, v.2⟩ ↔ y = v := by
        have hne' : e₂ ≠ e₁ := hne.symm
        change (⟨(oH_head e₂).1, (oH_head e₂).2⟩ : V(H)) = ⟨v.1, v.2⟩ ↔ y = v
        simp only [oH_head, hne', ↓reduceIte]
        exact ⟨fun h ↦ Subtype.ext (congrArg Subtype.val h), fun h ↦ h ▸ rfl⟩
      have hlam1H : lamH e1H = lam e₁ := rfl
      have hlam2H : lamH e2H = lam e₂ := rfl
      rw [hrest]
      simp only [Finset.mem_univ, true_and, hh1H, hh2H, hlam1H, hlam2H, hh2]
      change _ + (if x = v ∧ lam e₁ = c' then 1 else 0) + (if y = v ∧ lam e₂ = c' then 1 else 0) =
        _ + (if y = v ∧ lam e₁ = c' then 1 else 0) + (if x = v ∧ lam e₂ = c' then 1 else 0)
      rw [hcol]; omega
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · let c' : ℕ+ := ⟨(-w).natAbs, Int.natAbs_pos.mpr (by omega)⟩
      have hc'w : w = -(c' : ℤ) := by
        have : ((c' : ℕ+) : ℤ) = -w := Int.ofNat_natAbs_of_nonneg (by omega)
        omega
      rw [hc'w]; exact hin_eq c'
    · rw [Orientation.count_zero_inducedTile oH, Orientation.count_zero_inducedTile o]
    · let c' : ℕ+ := ⟨w.natAbs, Int.natAbs_pos.mpr (by omega)⟩
      have hc'w : w = (c' : ℤ) := (Int.ofNat_natAbs_of_nonneg hw.le).symm
      rw [hc'w]; exact hout_eq c'
  have hsubH : Orientation.inducedPot oH lamH ⊆ Orientation.inducedPot o lam := fun t ht ↦ by
    obtain ⟨v, rfl⟩ := (Orientation.mem_inducedPot oH lamH t).mp ht
    rw [htile_eq ⟨v.1, v.2⟩]
    exact (Orientation.mem_inducedPot o lam _).mpr ⟨⟨v.1, v.2⟩, rfl⟩
  let C := H.connectedComponentOf x.1 x.2
  let K : Graph α β := C.1
  have hK_real : (Orientation.inducedPot o lam).Realizes K :=
    Pot.Realizes.of_isConnectedComponent C.2 hsubH
  have hK_card : V(K).encard ≤ V(G).encard :=
    Set.encard_le_encard (C.2.le.vertexSet_mono.trans (le_of_eq hVH))
  obtain ⟨Φ⟩ := h3.forall_realizes_le hK_real hK_card
  have hK_loopless : K.Loopless := by
    rw [Graph.loopless_iff]
    intro e u hloop
    have hGloop : G.IsLoopAt (Φ.edgeEquiv ⟨e, hloop.edge_mem⟩).1
        (Φ.vertexEquiv ⟨u, hloop.vertex_mem⟩).1 :=
      Φ.map_isLink hloop
    exact G.not_isLoopAt _ _ hGloop
  have hxK : x.1 ∈ V(K) := Graph.mem_vertexSet_connectedComponentOf_self (G := H) x.2
  have hHloop : H.IsLoopAt e₁.1 x.1 := ⟨e₁.2, Or.inl ⟨by simp [oH_tail], by simp [oH_head]⟩⟩
  have hKloop : K.IsLoopAt e₁.1 x.1 :=
    C.2.isClosedSubgraph.isInducedSubgraph.isLink_of_mem_mem hHloop hxK hxK
  exact hK_loopless.not_isLoopAt e₁.1 x.1 hKloop

/-- On any finite connected loopless multigraph `G`, any `3`-realization `(o, lam)` orients all
incident edges of the same color at a vertex `x` consistently: either `x` is the tail of both or
`x` is the head of both. -/
theorem Orientation.tail_eq_tail_or_head_eq_head_of_realizesIn_three [G.Loopless]
    [Finite V(G)] [Finite E(G)] (o : G.Orientation) (lam : E(G) → ℕ+)
    (h3 : (Orientation.inducedPot o lam).RealizesIn 3 G) {x : V(G)} {e₁ e₂ : E(G)}
    (h1 : G.Inc e₁.1 x.1) (h2 : G.Inc e₂.1 x.1) (hcol : lam e₁ = lam e₂) :
    (o.tail e₁ = x ∧ o.tail e₂ = x) ∨ (o.head e₁ = x ∧ o.head e₂ = x) := by
  have hc1 : o.tail e₁ = x ∨ o.head e₁ = x :=
    (h1.eq_or_eq_of_isLink (o.isLink e₁)).imp (fun h ↦ Subtype.ext h.symm)
      (fun h ↦ Subtype.ext h.symm)
  have hc2 : o.tail e₂ = x ∨ o.head e₂ = x :=
    (h2.eq_or_eq_of_isLink (o.isLink e₂)).imp (fun h ↦ Subtype.ext h.symm)
      (fun h ↦ Subtype.ext h.symm)
  rcases hc1 with ht1 | hh1 <;> rcases hc2 with ht2 | hh2
  · exact Or.inl ⟨ht1, ht2⟩
  · exact False.elim
      (Orientation.not_tail_and_head_of_realizesIn_three o lam h3 ht1 hh2 hcol)
  · exact False.elim
      (Orientation.not_tail_and_head_of_realizesIn_three o lam h3 ht2 hh1 hcol.symm)
  · exact Or.inr ⟨hh1, hh2⟩

/-- On any finite connected loopless multigraph `G`, every tile induced by a `3`-realization
`(o, lam)` is sign-consistent:
`Disjoint (Orientation.inducedTile o lam x).neg (Orientation.inducedTile o lam x)`. -/
theorem Orientation.disjoint_neg_inducedTile_of_realizesIn_three [G.Loopless]
    [Finite V(G)] [Finite E(G)] (o : G.Orientation) (lam : E(G) → ℕ+)
    (h3 : (Orientation.inducedPot o lam).RealizesIn 3 G) (x : V(G)) :
    Disjoint (Orientation.inducedTile o lam x).neg (Orientation.inducedTile o lam x) := by
  rw [Multiset.disjoint_left]
  intro z hzneg hz
  rw [Tile.mem_neg] at hzneg
  rcases (Orientation.mem_inducedTile o lam x z).mp hz with
      ⟨e₁, he₁, hlam1⟩ | ⟨e₁, he₁, hlam1⟩ <;>
    rcases (Orientation.mem_inducedTile o lam x (-z)).mp hzneg with
      ⟨e₂, he₂, hlam2⟩ | ⟨e₂, he₂, hlam2⟩
  · have := pnat_coe_pos (lam e₁); have := pnat_coe_pos (lam e₂); omega
  · have hcol : lam e₁ = lam e₂ := PNat.coe_inj.mp (by omega)
    exact Orientation.not_tail_and_head_of_realizesIn_three o lam h3
      ((Orientation.mem_outEdges o x e₁).mp he₁) ((Orientation.mem_inEdges o x e₂).mp he₂) hcol
  · have hcol : lam e₂ = lam e₁ := PNat.coe_inj.mp (by omega)
    exact Orientation.not_tail_and_head_of_realizesIn_three o lam h3
      ((Orientation.mem_outEdges o x e₂).mp he₂) ((Orientation.mem_inEdges o x e₁).mp he₁) hcol
  · have := pnat_coe_pos (lam e₁); have := pnat_coe_pos (lam e₂); omega

/-- Sign-consistency of induced vertex tiles in a `3`-realization expressed as vanishing multiset
intersection `(Orientation.inducedTile o lam x).neg ∩ Orientation.inducedTile o lam x = 0`. -/
theorem Orientation.neg_inter_inducedTile_eq_zero_of_realizesIn_three [G.Loopless]
    [Finite V(G)] [Finite E(G)] (o : G.Orientation) (lam : E(G) → ℕ+)
    (h3 : (Orientation.inducedPot o lam).RealizesIn 3 G) (x : V(G)) :
    (Orientation.inducedTile o lam x).neg ∩ Orientation.inducedTile o lam x = 0 :=
  Multiset.inter_eq_zero_iff_disjoint.mpr
    (Orientation.disjoint_neg_inducedTile_of_realizesIn_three o lam h3 x)

end SameColorOrientation

/-! ### Color-Balance Matrix and Linear System -/

section ColorBalance

variable {α : Type u} {β : Type v} {H : Graph α β}

/-- Number of vertices of `H` receiving tile `t` under `(o, lam)`. -/
noncomputable def Orientation.tileCount [Finite V(H)] [Finite E(H)]
    (o : H.Orientation) (lam : E(H) → ℕ+) (t : Tile) : ℕ :=
  ((Set.toFinite (Set.univ : Set V(H))).toFinset.filter fun x ↦
    Orientation.inducedTile o lam x = t).card

/-- Definitional unfolding of `PaperLib.TileAssembly.Orientation.tileCount`. -/
theorem Orientation.tileCount_def [Finite V(H)] [Finite E(H)]
    (o : H.Orientation) (lam : E(H) → ℕ+) (t : Tile) :
    Orientation.tileCount o lam t =
      ((Set.toFinite (Set.univ : Set V(H))).toFinset.filter fun x ↦
        Orientation.inducedTile o lam x = t).card :=
  by rfl

/-- `0 < Orientation.tileCount o lam t` if and only if `t ∈ Orientation.inducedPot o lam`. -/
theorem Orientation.tileCount_pos_iff [Finite V(H)] [Finite E(H)]
    (o : H.Orientation) (lam : E(H) → ℕ+) (t : Tile) :
    0 < Orientation.tileCount o lam t ↔ t ∈ Orientation.inducedPot o lam := by
  rw [Orientation.tileCount_def, Finset.card_pos, Orientation.mem_inducedPot]
  simp [Finset.Nonempty]

/-- If `t ∉ Orientation.inducedPot o lam`, then `Orientation.tileCount o lam t = 0`. -/
theorem Orientation.tileCount_eq_zero_of_notMem [Finite V(H)] [Finite E(H)]
    (o : H.Orientation) (lam : E(H) → ℕ+) {t : Tile} (ht : t ∉ Orientation.inducedPot o lam) :
    Orientation.tileCount o lam t = 0 :=
  Nat.eq_zero_of_not_pos fun h ↦ ht ((Orientation.tileCount_pos_iff o lam t).mp h)

/-- Sum of `Orientation.tileCount o lam t` over any pot `P` containing
`Orientation.inducedPot o lam` equals `V(H).ncard`. -/
theorem Orientation.sum_tileCount_eq_ncard [Finite V(H)] [Finite E(H)]
    (o : H.Orientation) (lam : E(H) → ℕ+) {P : Pot} (hsub : Orientation.inducedPot o lam ⊆ P) :
    ∑ t ∈ P, Orientation.tileCount o lam t = V(H).ncard := by
  classical
  let Vfin := (Set.toFinite (Set.univ : Set V(H))).toFinset
  have hmaps : ∀ x ∈ Vfin, Orientation.inducedTile o lam x ∈ P := fun x _ ↦
    hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨x, rfl⟩)
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (s := Vfin) (t := P)
    (g := Orientation.inducedTile o lam)
  have hVfin : Vfin.filter (fun x ↦ Orientation.inducedTile o lam x ∈ P) = Vfin :=
    Finset.filter_eq_self.mpr hmaps
  rw [hVfin] at hsum
  calc ∑ t ∈ P, Orientation.tileCount o lam t
      = ∑ t ∈ P, (Vfin.filter fun x ↦ Orientation.inducedTile o lam x = t).card := rfl
    _ = Vfin.card := hsum
    _ = V(H).ncard := by
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]; simp [Vfin]

/-- Sum of `t.card * Orientation.tileCount o lam t` over `P` equals `2 * E(H).ncard`. -/
theorem Orientation.sum_card_mul_tileCount_eq_two_mul_ncard [Finite V(H)] [Finite E(H)]
    (o : H.Orientation) (lam : E(H) → ℕ+) {P : Pot} (hsub : Orientation.inducedPot o lam ⊆ P) :
    ∑ t ∈ P, t.card * Orientation.tileCount o lam t = 2 * E(H).ncard := by
  classical
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  let Vfin := (Set.toFinite (Set.univ : Set V(H))).toFinset
  have hVfin_univ : Vfin = Finset.univ := by ext x; simp [Vfin]
  have hfiber : ∑ t ∈ P, t.card * Orientation.tileCount o lam t =
      ∑ x ∈ Vfin, (Orientation.inducedTile o lam x).card := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Vfin) (t := P)
      (g := Orientation.inducedTile o lam)
      (fun x _ ↦ hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨x, rfl⟩))
      (fun x ↦ (Orientation.inducedTile o lam x).card)
    rw [← h]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    calc t.card * Orientation.tileCount o lam t
        = (Vfin.filter fun x ↦ Orientation.inducedTile o lam x = t).card * t.card :=
          mul_comm _ _
      _ = ∑ _x ∈ Vfin.filter (fun x ↦ Orientation.inducedTile o lam x = t), t.card :=
        (Finset.sum_const t.card).symm
      _ = ∑ x ∈ Vfin.filter (fun x ↦ Orientation.inducedTile o lam x = t),
          (Orientation.inducedTile o lam x).card :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hfiber, hVfin_univ]
  simp_rw [Orientation.card_inducedTile o lam]
  have hhs := Graph.sum_degree_eq_two_mul_ncard_edgeSet (G := H)
  simpa using hhs

/-- Sum of `t.count (c : ℤ) * Orientation.tileCount o lam t` counts the edges of `H` colored
`c`. -/
theorem Orientation.sum_count_coe_mul_tileCount [Finite V(H)] [Finite E(H)]
    (o : H.Orientation) (lam : E(H) → ℕ+) {P : Pot} (hsub : Orientation.inducedPot o lam ⊆ P)
    (c : ℕ+) :
    ∑ t ∈ P, t.count (c : ℤ) * Orientation.tileCount o lam t =
      ((Set.toFinite (Set.univ : Set E(H))).toFinset.filter fun e ↦ lam e = c).card := by
  classical
  let Vfin := (Set.toFinite (Set.univ : Set V(H))).toFinset
  let Efin := (Set.toFinite (Set.univ : Set E(H))).toFinset
  have hfiber : ∑ t ∈ P, t.count (c : ℤ) * Orientation.tileCount o lam t =
      ∑ x ∈ Vfin, (Orientation.inducedTile o lam x).count (c : ℤ) := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Vfin) (t := P)
      (g := Orientation.inducedTile o lam)
      (fun x _ ↦ hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨x, rfl⟩))
      (fun x ↦ (Orientation.inducedTile o lam x).count (c : ℤ))
    rw [← h]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    calc t.count (c : ℤ) * Orientation.tileCount o lam t
        = (Vfin.filter fun x ↦ Orientation.inducedTile o lam x = t).card * t.count (c : ℤ) :=
          mul_comm _ _
      _ = ∑ _x ∈ Vfin.filter (fun x ↦ Orientation.inducedTile o lam x = t), t.count (c : ℤ) :=
        (Finset.sum_const _).symm
      _ = ∑ x ∈ Vfin.filter (fun x ↦ Orientation.inducedTile o lam x = t),
          (Orientation.inducedTile o lam x).count (c : ℤ) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hfiber]
  simp_rw [Orientation.count_coe_inducedTile o]
  have hfib_e := Finset.sum_card_fiberwise_eq_card_filter
    (s := Efin.filter fun e ↦ lam e = c) (t := Vfin) (g := o.tail)
  have hfilt : (Efin.filter fun e ↦ lam e = c).filter (fun e ↦ o.tail e ∈ Vfin) =
      Efin.filter fun e ↦ lam e = c := Finset.filter_eq_self.mpr fun e _ ↦ by simp [Vfin]
  rw [hfilt] at hfib_e
  rw [← hfib_e]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
  ext e
  simp [Efin, and_comm]

/-- Sum of `t.count (-(c : ℤ)) * Orientation.tileCount o lam t` counts the edges of `H` colored
`c`. -/
theorem Orientation.sum_count_neg_coe_mul_tileCount [Finite V(H)] [Finite E(H)]
    (o : H.Orientation) (lam : E(H) → ℕ+) {P : Pot} (hsub : Orientation.inducedPot o lam ⊆ P)
    (c : ℕ+) :
    ∑ t ∈ P, t.count (-(c : ℤ)) * Orientation.tileCount o lam t =
      ((Set.toFinite (Set.univ : Set E(H))).toFinset.filter fun e ↦ lam e = c).card := by
  classical
  let Vfin := (Set.toFinite (Set.univ : Set V(H))).toFinset
  let Efin := (Set.toFinite (Set.univ : Set E(H))).toFinset
  have hfiber : ∑ t ∈ P, t.count (-(c : ℤ)) * Orientation.tileCount o lam t =
      ∑ x ∈ Vfin, (Orientation.inducedTile o lam x).count (-(c : ℤ)) := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Vfin) (t := P)
      (g := Orientation.inducedTile o lam)
      (fun x _ ↦ hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨x, rfl⟩))
      (fun x ↦ (Orientation.inducedTile o lam x).count (-(c : ℤ)))
    rw [← h]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    calc t.count (-(c : ℤ)) * Orientation.tileCount o lam t
        = (Vfin.filter fun x ↦ Orientation.inducedTile o lam x = t).card *
            t.count (-(c : ℤ)) := mul_comm _ _
      _ = ∑ _x ∈ Vfin.filter (fun x ↦ Orientation.inducedTile o lam x = t), t.count (-(c : ℤ)) :=
        (Finset.sum_const _).symm
      _ = ∑ x ∈ Vfin.filter (fun x ↦ Orientation.inducedTile o lam x = t),
          (Orientation.inducedTile o lam x).count (-(c : ℤ)) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hfiber]
  simp_rw [Orientation.count_neg_coe_inducedTile o]
  have hfib_e := Finset.sum_card_fiberwise_eq_card_filter
    (s := Efin.filter fun e ↦ lam e = c) (t := Vfin) (g := o.head)
  have hfilt : (Efin.filter fun e ↦ lam e = c).filter (fun e ↦ o.head e ∈ Vfin) =
      Efin.filter fun e ↦ lam e = c := Finset.filter_eq_self.mpr fun e _ ↦ by simp [Vfin]
  rw [hfilt] at hfib_e
  rw [← hfib_e]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
  ext e
  simp [Efin, and_comm]

/-- The color-balance matrix `A_P : Matrix P.bondColors P ℤ` with `(c, t)`-entry
`m_t(+c) - m_t(-c)`. -/
@[expose] def Pot.colorBalanceMatrix (P : Pot) : Matrix P.bondColors P ℤ :=
  Matrix.of fun c t ↦ (t.1.count (c.1 : ℤ) : ℤ) - (t.1.count (-(c.1 : ℤ)) : ℤ)

/-- Definitional unfolding of `PaperLib.TileAssembly.Pot.colorBalanceMatrix`. -/
theorem Pot.colorBalanceMatrix_def (P : Pot) : P.colorBalanceMatrix =
    Matrix.of fun c t ↦ (t.1.count (c.1 : ℤ) : ℤ) - (t.1.count (-(c.1 : ℤ)) : ℤ) := rfl

/-- Entrywise evaluation of `PaperLib.TileAssembly.Pot.colorBalanceMatrix`. -/
@[simp, grind =] theorem Pot.colorBalanceMatrix_apply (P : Pot) (c : P.bondColors) (t : P) :
    P.colorBalanceMatrix c t = (t.1.count (c.1 : ℤ) : ℤ) - (t.1.count (-(c.1 : ℤ)) : ℤ) := rfl

/-- The tile-count vector `R_t` of any realization `(o, lam)` in `P` lies in the integer kernel of
`P.colorBalanceMatrix`. -/
theorem Orientation.colorBalanceMatrix_mulVec_tileCount [Finite V(H)] [Finite E(H)]
    (o : H.Orientation) (lam : E(H) → ℕ+) {P : Pot} (hsub : Orientation.inducedPot o lam ⊆ P) :
    P.colorBalanceMatrix *ᵥ (fun t : P ↦ (Orientation.tileCount o lam t.1 : ℤ)) = 0 := by
  ext c
  simp only [Matrix.mulVec, dotProduct, Pot.colorBalanceMatrix_apply, Pi.zero_apply]
  have hpos := Orientation.sum_count_coe_mul_tileCount o lam hsub c.1
  have hneg := Orientation.sum_count_neg_coe_mul_tileCount o lam hsub c.1
  have hposZ : ∑ t : P, (t.1.count (c.1 : ℤ) : ℤ) * (Orientation.tileCount o lam t.1 : ℤ) =
      ((∑ t ∈ P, t.count (c.1 : ℤ) * Orientation.tileCount o lam t : ℕ) : ℤ) := by
    rw [← Finset.sum_coe_sort P]; push_cast; rfl
  have hnegZ : ∑ t : P, (t.1.count (-(c.1 : ℤ)) : ℤ) * (Orientation.tileCount o lam t.1 : ℤ) =
      ((∑ t ∈ P, t.count (-(c.1 : ℤ)) * Orientation.tileCount o lam t : ℕ) : ℤ) := by
    rw [← Finset.sum_coe_sort P]; push_cast; rfl
  calc ∑ t : P, ((t.1.count (c.1 : ℤ) : ℤ) - (t.1.count (-(c.1 : ℤ)) : ℤ)) *
        (Orientation.tileCount o lam t.1 : ℤ)
      = ∑ t : P, ((t.1.count (c.1 : ℤ) : ℤ) * (Orientation.tileCount o lam t.1 : ℤ) -
          (t.1.count (-(c.1 : ℤ)) : ℤ) * (Orientation.tileCount o lam t.1 : ℤ)) := by
        refine Finset.sum_congr rfl fun t _ ↦ sub_mul _ _ _
    _ = ∑ t : P, (t.1.count (c.1 : ℤ) : ℤ) * (Orientation.tileCount o lam t.1 : ℤ) -
        ∑ t : P, (t.1.count (-(c.1 : ℤ)) : ℤ) * (Orientation.tileCount o lam t.1 : ℤ) :=
      Finset.sum_sub_distrib (s := Finset.univ)
        (fun t : P ↦ (t.1.count (c.1 : ℤ) : ℤ) * (Orientation.tileCount o lam t.1 : ℤ))
        (fun t : P ↦ (t.1.count (-(c.1 : ℤ)) : ℤ) * (Orientation.tileCount o lam t.1 : ℤ))
    _ = 0 := by rw [hposZ, hnegZ, hpos, hneg, sub_self]

/-- Rational form of `PaperLib.TileAssembly.Orientation.colorBalanceMatrix_mulVec_tileCount`. -/
theorem Orientation.colorBalanceMatrix_rat_mulVec_tileCount [Finite V(H)] [Finite E(H)]
    (o : H.Orientation) (lam : E(H) → ℕ+) {P : Pot} (hsub : Orientation.inducedPot o lam ⊆ P) :
    (P.colorBalanceMatrix.map Int.cast : Matrix P.bondColors P ℚ) *ᵥ
      (fun t : P ↦ (Orientation.tileCount o lam t.1 : ℚ)) = 0 := by
  have hz := Orientation.colorBalanceMatrix_mulVec_tileCount o lam hsub
  ext c
  have hcz := congrFun hz c
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hcz ⊢
  exact_mod_cast hcz

/-- The set `K_ℕ^+(P)` of nonzero nonnegative integer vectors in the kernel of
`P.colorBalanceMatrix`. -/
@[expose] def Pot.colorBalanceKernelNat (P : Pot) : Set (P → ℕ) :=
  {R : P → ℕ | R ≠ 0 ∧ P.colorBalanceMatrix *ᵥ (fun t : P ↦ (R t : ℤ)) = 0}

/-- Membership characterization for `PaperLib.TileAssembly.Pot.colorBalanceKernelNat`. -/
theorem Pot.mem_colorBalanceKernelNat {P : Pot} {R : P → ℕ} :
    R ∈ P.colorBalanceKernelNat ↔ R ≠ 0 ∧ P.colorBalanceMatrix *ᵥ (fun t : P ↦ (R t : ℤ)) = 0 :=
  Iff.rfl

/-- For any connected finite multigraph `H` realized by `(o, lam)` in `P`, the tile-count vector
belongs to `P.colorBalanceKernelNat`. -/
theorem Orientation.tileCount_mem_colorBalanceKernelNat (hconn : H.Connected)
    [Finite V(H)] [Finite E(H)] (o : H.Orientation) (lam : E(H) → ℕ+) {P : Pot}
    (hsub : Orientation.inducedPot o lam ⊆ P) :
    (fun t : P ↦ Orientation.tileCount o lam t.1) ∈ P.colorBalanceKernelNat := by
  refine ⟨?_, Orientation.colorBalanceMatrix_mulVec_tileCount o lam hsub⟩
  obtain ⟨x, hx⟩ := hconn.nonempty
  have hmem : Orientation.inducedTile o lam ⟨x, hx⟩ ∈ P :=
    hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨⟨x, hx⟩, rfl⟩)
  intro hzero
  have h0 : Orientation.tileCount o lam (Orientation.inducedTile o lam ⟨x, hx⟩) = 0 :=
    congrFun hzero ⟨Orientation.inducedTile o lam ⟨x, hx⟩, hmem⟩
  have hpos : 0 < Orientation.tileCount o lam (Orientation.inducedTile o lam ⟨x, hx⟩) :=
    (Orientation.tileCount_pos_iff o lam _).mpr
      ((Orientation.mem_inducedPot o lam _).mpr ⟨⟨x, hx⟩, rfl⟩)
  omega

/-- Every finite connected multigraph `H` realized by `P` satisfies `V(H).ncard = ∑ t, R t` for
some `R ∈ P.colorBalanceKernelNat`. -/
theorem Pot.exists_mem_colorBalanceKernelNat_sum_eq_ncard {P : Pot} {H : Graph α β}
    (hH : P.Realizes H) :
    ∃ R ∈ P.colorBalanceKernelNat, ∑ t : P, R t = V(H).ncard := by
  obtain ⟨hconn, hV, hE, o, lam, hsub⟩ := hH
  refine ⟨fun t : P ↦ Orientation.tileCount o lam t.1,
    Orientation.tileCount_mem_colorBalanceKernelNat hconn o lam hsub, ?_⟩
  rw [Finset.univ_eq_attach, Finset.sum_attach P (Orientation.tileCount o lam)]
  exact Orientation.sum_tileCount_eq_ncard o lam hsub

/-- **Primitive `1`-D `ℚ`-kernel criterion**: if `R₀ : P → ℕ` is nonzero, primitive
(`Finset.univ.gcd R₀ = 1`), and spans the rational kernel of `P.colorBalanceMatrix`, then for
every realization `(o, lam)` of a connected finite multigraph `H` in `P`,
`Orientation.tileCount o lam` is a positive integer multiple `r • R₀`, hence
`V(H).ncard = r * ∑ t, R₀ t` with `∑ t, R₀ t ≤ V(H).ncard`, and equality holds iff `r = 1`. -/
theorem Pot.tileCount_eq_nsmul_of_span_ker_eq {P : Pot} (R₀ : P → ℕ)
    (hR₀_ne : R₀ ≠ 0) (hprim : (Finset.univ : Finset P).gcd R₀ = 1)
    (hker : ∀ v : P → ℚ, (P.colorBalanceMatrix.map Int.cast : Matrix P.bondColors P ℚ) *ᵥ v = 0 →
      ∃ q : ℚ, v = fun t ↦ q * (R₀ t : ℚ))
    {H : Graph α β} (hconn : H.Connected) [Finite V(H)] [Finite E(H)]
    (o : H.Orientation) (lam : E(H) → ℕ+) (hsub : Orientation.inducedPot o lam ⊆ P) :
    ∃ r : ℕ, 0 < r ∧ (∀ t : P, Orientation.tileCount o lam t.1 = r * R₀ t) ∧
      V(H).ncard = r * ∑ t : P, R₀ t ∧ ∑ t : P, R₀ t ≤ V(H).ncard ∧
      (V(H).ncard = ∑ t : P, R₀ t ↔ r = 1) := by
  obtain ⟨q, hq⟩ := hker (fun t : P ↦ (Orientation.tileCount o lam t.1 : ℚ))
    (Orientation.colorBalanceMatrix_rat_mulVec_tileCount o lam hsub)
  have ht0_ex : ∃ t₀ : P, 0 < R₀ t₀ := by
    by_contra! hle
    exact hR₀_ne (funext fun t ↦ Nat.eq_zero_of_le_zero (hle t))
  obtain ⟨t₀, ht₀⟩ := ht0_ex
  have hqt₀ : (Orientation.tileCount o lam t₀.1 : ℚ) = q * (R₀ t₀ : ℚ) := congrFun hq t₀
  have hq_nonneg : 0 ≤ q := by
    have h1 : (0 : ℚ) ≤ (Orientation.tileCount o lam t₀.1 : ℚ) := Nat.cast_nonneg _
    have h2 : (0 : ℚ) < (R₀ t₀ : ℚ) := Nat.cast_pos.mpr ht₀
    rw [hqt₀] at h1
    exact nonneg_of_mul_nonneg_left h1 h2
  have hq_pos : 0 < q := by
    by_contra! hle
    have hq0 : q = 0 := le_antisymm hle hq_nonneg
    obtain ⟨x, hx⟩ := hconn.nonempty
    have hxmem : Orientation.inducedTile o lam ⟨x, hx⟩ ∈ P :=
      hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨⟨x, hx⟩, rfl⟩)
    have hcx := congrFun hq ⟨Orientation.inducedTile o lam ⟨x, hx⟩, hxmem⟩
    rw [hq0, zero_mul] at hcx
    have hpos : 0 < Orientation.tileCount o lam (Orientation.inducedTile o lam ⟨x, hx⟩) :=
      (Orientation.tileCount_pos_iff o lam _).mpr
        ((Orientation.mem_inducedPot o lam _).mpr ⟨⟨x, hx⟩, rfl⟩)
    exact hpos.ne' (Nat.cast_eq_zero.mp hcx)
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have ha_pos : 0 < a := Int.natAbs_pos.mpr hnum_pos.ne'
  have ha_cast : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have hmul_nat : ∀ t : P, b * Orientation.tileCount o lam t.1 = a * R₀ t := fun t ↦ by
    have htq := congrFun hq t
    have hmul_q : (q * (b : ℚ)) = (a : ℚ) := by
      have := Rat.mul_den_eq_num q
      rw [← ha_cast] at this
      exact_mod_cast this
    have ht_q : ((b * Orientation.tileCount o lam t.1 : ℕ) : ℚ) = ((a * R₀ t : ℕ) : ℚ) := by
      push_cast
      calc (b : ℚ) * (Orientation.tileCount o lam t.1 : ℚ)
          = (b : ℚ) * (q * (R₀ t : ℚ)) := by rw [htq]
        _ = (q * (b : ℚ)) * (R₀ t : ℚ) := by rw [← mul_assoc, mul_comm (b : ℚ) q]
        _ = (a : ℚ) * (R₀ t : ℚ) := by rw [hmul_q]
    exact Nat.cast_injective ht_q
  have hdvd_all : ∀ t : P, b ∣ R₀ t := fun t ↦ by
    have hcop : Nat.Coprime b a := by
      have hred := q.reduced
      have habs : q.num.natAbs = a := rfl
      simpa only [b, habs] using hred.symm
    exact hcop.dvd_of_dvd_mul_left ⟨Orientation.tileCount o lam t.1, (hmul_nat t).symm⟩
  have hb_dvd_gcd : b ∣ (Finset.univ : Finset P).gcd R₀ :=
    Finset.dvd_gcd fun t _ ↦ hdvd_all t
  rw [hprim] at hb_dvd_gcd
  have hb_one : b = 1 := Nat.dvd_one.mp hb_dvd_gcd
  have hmul : ∀ t : P, Orientation.tileCount o lam t.1 = a * R₀ t := fun t ↦ by
    have := hmul_nat t; rw [hb_one, one_mul] at this; exact this
  have hsum_V : V(H).ncard = a * ∑ t : P, R₀ t := by
    rw [← Orientation.sum_tileCount_eq_ncard o lam hsub, ← Finset.sum_coe_sort P,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ hmul t
  have hsum_pos : 0 < ∑ t : P, R₀ t :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨t₀, Finset.mem_univ t₀, ht₀⟩
  refine ⟨a, ha_pos, hmul, hsum_V, ?_, ?_⟩
  · rw [hsum_V]; exact Nat.le_mul_of_pos_left _ ha_pos
  · rw [hsum_V]
    refine ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hsum_pos ?_, fun h ↦ by rw [h, one_mul]⟩
    simpa only [one_mul] using h

end ColorBalance

/-! ### Benchmark Witnesses -/

section Witnesses

-- Scenario `2` vs Scenario `3` separation witness on `K₄`: the pot
-- `P_ex = {{1, 2, 2}, {-1, -2, 3}, {1, -2, -3}, {1, -1, -1}}` `2`-realizes `K₄` and also realizes
-- a non-isomorphic `4`-vertex looped multigraph `G₁`, so `¬ P_ex.RealizesIn 3 K₄` (illustrating
-- that Scenario `3` is necessary in `Orientation.disjoint_neg_inducedTile_of_realizesIn_three`,
-- since `{1, -1, -1}` fails sign-consistency).
example :
    let K₄ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    let P_ex : Pot :=
      {({(1 : ℤ), 2, 2} : Tile), {(-1 : ℤ), -2, 3}, {(1 : ℤ), -2, -3}, {(1 : ℤ), -1, -1}}
    P_ex.RealizesIn 2 K₄ ∧ ¬ P_ex.RealizesIn 3 K₄ := by
  intro K₄ P_ex
  have _ : Finite V(K₄) := Set.toFinite _; have _ : Finite E(K₄) := Set.toFinite _
  have hK₄_conn : K₄.Connected := by
    rw [connected_iff_forall_reachable]
    refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl trivial
    · exact IsLink.reachable (e := s(x, y)) (by simp [K₄, hxy])
  let t0 : Tile := {(1 : ℤ), 2, 2}
  let t1 : Tile := {(-1 : ℤ), -2, 3}
  let t2 : Tile := {(1 : ℤ), -2, -3}
  let t3 : Tile := {(1 : ℤ), -1, -1}
  have ht0 : t0 ∈ P_ex := by decide
  have ht1 : t1 ∈ P_ex := by decide
  have ht2 : t2 ∈ P_ex := by decide
  have ht3 : t3 ∈ P_ex := by decide
  have hbalance_sum : ∀ {α' : Type} {β' : Type} {H : Graph α' β'},
      P_ex.Realizes H → 4 ≤ V(H).ncard := by
    intro α' β' H ⟨hHc, hHV, hHE, oH, lamH, hsubH⟩
    have hR := Orientation.colorBalanceMatrix_mulVec_tileCount oH lamH hsubH
    have hc1 : (1 : ℕ+) ∈ P_ex.bondColors := by decide
    have hc2 : (2 : ℕ+) ∈ P_ex.bondColors := by decide
    have hc3 : (3 : ℕ+) ∈ P_ex.bondColors := by decide
    have he1 := congrFun hR ⟨1, hc1⟩
    have he2 := congrFun hR ⟨2, hc2⟩
    have he3 := congrFun hR ⟨3, hc3⟩
    simp only [Matrix.mulVec, dotProduct, Pot.colorBalanceMatrix_apply,
      Pi.zero_apply] at he1 he2 he3
    have hcard_pos : 0 < Orientation.tileCount oH lamH t0 ∨
        0 < Orientation.tileCount oH lamH t1 ∨ 0 < Orientation.tileCount oH lamH t2 ∨
        0 < Orientation.tileCount oH lamH t3 := by
      obtain ⟨x, hx⟩ := hHc.nonempty
      have hmem : Orientation.inducedTile oH lamH ⟨x, hx⟩ ∈ P_ex :=
        hsubH ((Orientation.mem_inducedPot oH lamH _).mpr ⟨⟨x, hx⟩, rfl⟩)
      have hpos : 0 < Orientation.tileCount oH lamH (Orientation.inducedTile oH lamH ⟨x, hx⟩) :=
        (Orientation.tileCount_pos_iff oH lamH _).mpr
          ((Orientation.mem_inducedPot oH lamH _).mpr ⟨⟨x, hx⟩, rfl⟩)
      simp only [P_ex, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · rw [h] at hpos; exact Or.inl hpos
      · rw [h] at hpos; exact Or.inr (Or.inl hpos)
      · rw [h] at hpos; exact Or.inr (Or.inr (Or.inl hpos))
      · rw [h] at hpos; exact Or.inr (Or.inr (Or.inr hpos))
    have hsum_R : ∑ t ∈ P_ex, Orientation.tileCount oH lamH t = V(H).ncard :=
      Orientation.sum_tileCount_eq_ncard oH lamH hsubH
    have ht01 : t0 ≠ t1 := by decide
    have ht02 : t0 ≠ t2 := by decide
    have ht03 : t0 ≠ t3 := by decide
    have ht12 : t1 ≠ t2 := by decide
    have ht13 : t1 ≠ t3 := by decide
    have ht23 : t2 ≠ t3 := by decide
    have hnot0 : t0 ∉ ({t1, t2, t3} : Finset Tile) := by simp [ht01, ht02, ht03]
    have hnot1 : t1 ∉ ({t2, t3} : Finset Tile) := by simp [ht12, ht13]
    have hnot2 : t2 ∉ ({t3} : Finset Tile) := by simp [ht23]
    have hsum_split : ∀ g : Tile → ℤ,
        ∑ t : P_ex, g t.1 = g t0 + g t1 + g t2 + g t3 := fun g ↦ by
      rw [Finset.sum_coe_sort P_ex]
      change ∑ t ∈ insert t0 (insert t1 (insert t2 ({t3} : Finset Tile))), g t = _
      rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
        Finset.sum_singleton]
      ring
    have hsum_nat : ∑ t ∈ P_ex, Orientation.tileCount oH lamH t =
        Orientation.tileCount oH lamH t0 + Orientation.tileCount oH lamH t1 +
          Orientation.tileCount oH lamH t2 + Orientation.tileCount oH lamH t3 := by
      change ∑ t ∈ insert t0 (insert t1 (insert t2 ({t3} : Finset Tile))),
        Orientation.tileCount oH lamH t = _
      rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
        Finset.sum_singleton]
      ring
    rw [show (∑ x : P_ex, ((x.1.count (((1 : ℕ+) : ℕ) : ℤ) : ℤ) -
        (x.1.count (-(((1 : ℕ+) : ℕ) : ℤ)) : ℤ)) *
        (Orientation.tileCount oH lamH x.1 : ℤ)) = _ from
      hsum_split (fun t ↦ ((t.count (1 : ℤ) : ℤ) - (t.count (-(1 : ℤ)) : ℤ)) *
        (Orientation.tileCount oH lamH t : ℤ))] at he1
    rw [show (∑ x : P_ex, ((x.1.count (((2 : ℕ+) : ℕ) : ℤ) : ℤ) -
        (x.1.count (-(((2 : ℕ+) : ℕ) : ℤ)) : ℤ)) *
        (Orientation.tileCount oH lamH x.1 : ℤ)) = _ from
      hsum_split (fun t ↦ ((t.count (2 : ℤ) : ℤ) - (t.count (-(2 : ℤ)) : ℤ)) *
        (Orientation.tileCount oH lamH t : ℤ))] at he2
    rw [show (∑ x : P_ex, ((x.1.count (((3 : ℕ+) : ℕ) : ℤ) : ℤ) -
        (x.1.count (-(((3 : ℕ+) : ℕ) : ℤ)) : ℤ)) *
        (Orientation.tileCount oH lamH x.1 : ℤ)) = _ from
      hsum_split (fun t ↦ ((t.count (3 : ℤ) : ℤ) - (t.count (-(3 : ℤ)) : ℤ)) *
        (Orientation.tileCount oH lamH t : ℤ))] at he3
    have hc3_0 : t0.count (3 : ℤ) = 0 ∧ t0.count (-(3 : ℤ)) = 0 := by decide
    have hc3_1 : t1.count (3 : ℤ) = 1 ∧ t1.count (-(3 : ℤ)) = 0 := by decide
    have hc3_2 : t2.count (3 : ℤ) = 0 ∧ t2.count (-(3 : ℤ)) = 1 := by decide
    have hc3_3 : t3.count (3 : ℤ) = 0 ∧ t3.count (-(3 : ℤ)) = 0 := by decide
    have hc2_0 : t0.count (2 : ℤ) = 2 ∧ t0.count (-(2 : ℤ)) = 0 := by decide
    have hc2_1 : t1.count (2 : ℤ) = 0 ∧ t1.count (-(2 : ℤ)) = 1 := by decide
    have hc2_2 : t2.count (2 : ℤ) = 0 ∧ t2.count (-(2 : ℤ)) = 1 := by decide
    have hc2_3 : t3.count (2 : ℤ) = 0 ∧ t3.count (-(2 : ℤ)) = 0 := by decide
    have hc1_0 : t0.count (1 : ℤ) = 1 ∧ t0.count (-(1 : ℤ)) = 0 := by decide
    have hc1_1 : t1.count (1 : ℤ) = 0 ∧ t1.count (-(1 : ℤ)) = 1 := by decide
    have hc1_2 : t2.count (1 : ℤ) = 1 ∧ t2.count (-(1 : ℤ)) = 0 := by decide
    have hc1_3 : t3.count (1 : ℤ) = 1 ∧ t3.count (-(1 : ℤ)) = 2 := by decide
    simp only [hc3_0, hc3_1, hc3_2, hc3_3, Nat.cast_zero, Nat.cast_one] at he3
    simp only [hc2_0, hc2_1, hc2_2, hc2_3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at he2
    simp only [hc1_0, hc1_1, hc1_2, hc1_3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at he1
    rw [hsum_nat] at hsum_R
    omega
  -- Realize K₄ using P_ex
  let tail4 : Sym2 (Fin 4) → Fin 4 := fun e ↦
    if e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(0, 3) then 0
    else if e = s(1, 2) then 1
    else if e = s(2, 3) then 2
    else 3
  let head4 : Sym2 (Fin 4) → Fin 4 := fun e ↦
    if e = s(0, 1) ∨ e = s(1, 3) then 1
    else if e = s(0, 2) ∨ e = s(1, 2) then 2
    else 3
  let col4 : Sym2 (Fin 4) → ℕ+ := fun e ↦
    if e = s(0, 1) ∨ e = s(0, 2) then 2
    else if e = s(1, 2) then 3
    else 1
  have hK4_link : ∀ e : E(K₄), K₄.IsLink e.1 (tail4 e.1) (head4 e.1) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := by simpa [K₄] using he
    fin_cases a <;> fin_cases b <;> simp_all [K₄, tail4, head4]
  let oK : K₄.Orientation :=
    { tail := fun e ↦ ⟨tail4 e.1, trivial⟩
      head := fun e ↦ ⟨head4 e.1, trivial⟩
      isLink := hK4_link }
  let lamK : E(K₄) → ℕ+ := fun e ↦ col4 e.1
  have hK4_real : P_ex.Realizes K₄ := by
    refine ⟨hK₄_conn, ‹_›, ‹_›, oK, lamK, fun t ht ↦ ?_⟩
    obtain ⟨⟨x, _⟩, rfl⟩ := (Orientation.mem_inducedPot oK lamK t).mp ht
    have hE_eq : ∀ e : E(K₄), e.1 = s(0, 1) ∨ e.1 = s(0, 2) ∨ e.1 = s(0, 3) ∨
        e.1 = s(1, 2) ∨ e.1 = s(1, 3) ∨ e.1 = s(2, 3) := by
      rintro ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := by simpa [K₄] using he
      fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    let e01 : E(K₄) := ⟨s(0, 1), by simp [K₄]⟩
    let e02 : E(K₄) := ⟨s(0, 2), by simp [K₄]⟩
    let e03 : E(K₄) := ⟨s(0, 3), by simp [K₄]⟩
    let e12 : E(K₄) := ⟨s(1, 2), by simp [K₄]⟩
    let e13 : E(K₄) := ⟨s(1, 3), by simp [K₄]⟩
    let e23 : E(K₄) := ⟨s(2, 3), by simp [K₄]⟩
    have hEdgeCases : ∀ e : E(K₄), e = e01 ∨ e = e02 ∨ e = e03 ∨ e = e12 ∨ e = e13 ∨ e = e23 := by
      intro e; rcases hE_eq e with h | h | h | h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h)))))
    classical
    have hv_triple : ∀ {a b c : E(K₄)}, a ≠ b → a ≠ c → b ≠ c →
        ({a, b, c} : Finset E(K₄)).val = a ::ₘ b ::ₘ c ::ₘ 0 := fun hab hac hbc ↦ by
      rw [Finset.insert_val_of_notMem (by simp [hab, hac]),
        Finset.insert_val_of_notMem (by simp [hbc]), Finset.singleton_val]
      rfl
    have hv_pair : ∀ {a b : E(K₄)}, a ≠ b →
        ({a, b} : Finset E(K₄)).val = a ::ₘ b ::ₘ 0 := fun hab ↦ by
      rw [Finset.insert_val_of_notMem (by simp [hab]), Finset.singleton_val]
      rfl
    have h012 : e01 ≠ e02 := by simp [e01, e02]
    have h013 : e01 ≠ e03 := by simp [e01, e03]
    have h023 : e02 ≠ e03 := by simp [e02, e03]
    have h01_13 : e01 ≠ e13 := by simp [e01, e13]
    have h02_12 : e02 ≠ e12 := by simp [e02, e12]
    have h03_23 : e03 ≠ e23 := by simp [e03, e23]
    fin_cases x
    · have hout : Orientation.outEdges oK ⟨0, trivial⟩ = {e01, e02, e03} := by
        ext e; rcases hEdgeCases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oK, tail4, e01, e02, e03, e12, e13, e23, Subtype.ext_iff, Fin.ext_iff]
      have hin : Orientation.inEdges oK ⟨0, trivial⟩ = ∅ := by
        ext e; rcases hEdgeCases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oK, head4, e01, e02, e03, e12, e13, e23, Subtype.ext_iff, Fin.ext_iff]
      have htile : Orientation.inducedTile oK lamK ⟨0, trivial⟩ = t0 := by
        rw [Orientation.inducedTile_def, hout, hin, Finset.empty_val, Multiset.map_zero, add_zero,
          hv_triple h012 h013 h023]
        simp only [Multiset.map_cons, Multiset.map_zero]
        have hl1 : lamK e01 = 2 := by simp [lamK, col4, e01]
        have hl2 : lamK e02 = 2 := by simp [lamK, col4, e02]
        have hl3 : lamK e03 = 1 := by simp [lamK, col4, e03]
        rw [hl1, hl2, hl3]
        decide
      exact htile ▸ ht0
    · have hout : Orientation.outEdges oK ⟨1, trivial⟩ = {e12} := by
        ext e; rcases hEdgeCases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oK, tail4, e01, e02, e03, e12, e13, e23, Subtype.ext_iff, Fin.ext_iff]
      have hin : Orientation.inEdges oK ⟨1, trivial⟩ = {e01, e13} := by
        ext e; rcases hEdgeCases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oK, head4, e01, e02, e03, e12, e13, e23, Subtype.ext_iff, Fin.ext_iff]
      have htile : Orientation.inducedTile oK lamK ⟨1, trivial⟩ = t1 := by
        rw [Orientation.inducedTile_def, hout, hin, Finset.singleton_val, hv_pair h01_13]
        simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero]
        have hl1 : lamK e12 = 3 := by simp [lamK, col4, e12]
        have hl2 : lamK e01 = 2 := by simp [lamK, col4, e01]
        have hl3 : lamK e13 = 1 := by simp [lamK, col4, e13]
        rw [hl1, hl2, hl3]
        decide
      exact htile ▸ ht1
    · have hout : Orientation.outEdges oK ⟨2, trivial⟩ = {e23} := by
        ext e; rcases hEdgeCases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oK, tail4, e01, e02, e03, e12, e13, e23, Subtype.ext_iff, Fin.ext_iff]
      have hin : Orientation.inEdges oK ⟨2, trivial⟩ = {e02, e12} := by
        ext e; rcases hEdgeCases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oK, head4, e01, e02, e03, e12, e13, e23, Subtype.ext_iff, Fin.ext_iff]
      have htile : Orientation.inducedTile oK lamK ⟨2, trivial⟩ = t2 := by
        rw [Orientation.inducedTile_def, hout, hin, Finset.singleton_val, hv_pair h02_12]
        simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero]
        have hl1 : lamK e23 = 1 := by simp [lamK, col4, e23]
        have hl2 : lamK e02 = 2 := by simp [lamK, col4, e02]
        have hl3 : lamK e12 = 3 := by simp [lamK, col4, e12]
        rw [hl1, hl2, hl3]
        decide
      exact htile ▸ ht2
    · have hout : Orientation.outEdges oK ⟨3, trivial⟩ = {e13} := by
        ext e; rcases hEdgeCases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oK, tail4, e01, e02, e03, e12, e13, e23, Subtype.ext_iff, Fin.ext_iff]
      have hin : Orientation.inEdges oK ⟨3, trivial⟩ = {e03, e23} := by
        ext e; rcases hEdgeCases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oK, head4, e01, e02, e03, e12, e13, e23, Subtype.ext_iff, Fin.ext_iff]
      have htile : Orientation.inducedTile oK lamK ⟨3, trivial⟩ = t3 := by
        rw [Orientation.inducedTile_def, hout, hin, Finset.singleton_val, hv_pair h03_23]
        simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero]
        have hl1 : lamK e13 = 1 := by simp [lamK, col4, e13]
        have hl2 : lamK e03 = 1 := by simp [lamK, col4, e03]
        have hl3 : lamK e23 = 1 := by simp [lamK, col4, e23]
        rw [hl1, hl2, hl3]
        decide
      exact htile ▸ ht3
  have h2 : P_ex.RealizesIn 2 K₄ := by
    refine ⟨hK4_real, fun H hH ↦ ?_⟩
    have h4 := hbalance_sum hH
    have _ := hH.finite_vertexSet
    have hVH : V(H).encard = (V(H).ncard : ℕ∞) :=
      (Set.Finite.cast_ncard_eq (Set.finite_coe_iff.mpr hH.finite_vertexSet)).symm
    have hVK : V(K₄).encard = (4 : ℕ∞) := by
      have : V(K₄) = Set.univ := rfl
      rw [this, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      rfl
    rw [hVK, hVH]
    exact Nat.cast_le.mpr h4
  -- Construct 4-vertex looped multigraph G₁ realized by P_ex
  let g1Tail : ℕ → ℕ := fun e ↦ if e ≤ 2 then 0 else if e = 3 then 1 else if e = 4 then 2 else 3
  let g1Head : ℕ → ℕ := fun e ↦ if e ≤ 1 then 1 else if e ≤ 3 then 2 else 3
  let g1Col : ℕ → ℕ+ := fun e ↦ if e = 1 ∨ e = 2 then 2 else if e = 3 then 3 else 1
  let G₁ : Graph ℕ ℕ :=
    { vertexSet := {0, 1, 2, 3}
      edgeSet := {0, 1, 2, 3, 4, 5}
      IsLink := fun e u v ↦ e ∈ ({0, 1, 2, 3, 4, 5} : Set ℕ) ∧
        ((u = g1Tail e ∧ v = g1Head e) ∨ (u = g1Head e ∧ v = g1Tail e))
      isLink_symm := fun _ _ ↦
        { symm := fun _ _ ⟨he, h⟩ ↦ ⟨he, h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩ }
      eq_or_eq_of_isLink_of_isLink := by
        rintro e u v p q ⟨_, h1⟩ ⟨_, h2⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rfl
        · right; rfl
        · right; rfl
        · left; rfl
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun he ↦ ⟨g1Tail e, g1Head e, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
      left_mem_of_isLink := by
        rintro e u v ⟨he, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢ <;>
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [g1Tail, g1Head] }
  have hG₁_conn : G₁.Connected := by
    rw [connected_iff_forall_reachable]
    have h01 : G₁.Reachable 0 1 := IsLink.reachable (e := 0) (by simp [G₁, g1Tail, g1Head])
    have h12 : G₁.Reachable 1 2 := IsLink.reachable (e := 3) (by simp [G₁, g1Tail, g1Head])
    have h23 : G₁.Reachable 2 3 := IsLink.reachable (e := 4) (by simp [G₁, g1Tail, g1Head])
    have h0 : ∀ x ∈ V(G₁), G₁.Reachable 0 x := fun x hx ↦ by
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Reachable.refl (by simp [G₁])
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
    exact ⟨⟨0, by simp [G₁]⟩, fun x y hx hy ↦ (h0 x hx).symm.trans (h0 y hy)⟩
  have hG₁_memV : ∀ e : E(G₁), g1Tail e.1 ∈ V(G₁) ∧ g1Head e.1 ∈ V(G₁) := fun ⟨e, he⟩ ↦ by
    simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [g1Tail, g1Head]
  let oG₁ : G₁.Orientation :=
    { tail := fun e ↦ ⟨g1Tail e.1, (hG₁_memV e).1⟩
      head := fun e ↦ ⟨g1Head e.1, (hG₁_memV e).2⟩
      isLink := fun e ↦ ⟨e.2, Or.inl ⟨rfl, rfl⟩⟩ }
  let lamG₁ : E(G₁) → ℕ+ := fun e ↦ g1Col e.1
  have hG₁_real : P_ex.Realizes G₁ := by
    have hVfin : Finite V(G₁) :=
      (((Set.finite_singleton 3).insert 2).insert 1).insert 0 |>.to_subtype
    have hEfin : Finite E(G₁) :=
      (((((Set.finite_singleton 5).insert 4).insert 3).insert 2).insert 1).insert 0 |>.to_subtype
    refine ⟨hG₁_conn, hVfin, hEfin, oG₁, lamG₁, fun t ht ↦ ?_⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := (Orientation.mem_inducedPot oG₁ lamG₁ t).mp ht
    let f0 : E(G₁) := ⟨0, by simp [G₁]⟩; let f1 : E(G₁) := ⟨1, by simp [G₁]⟩
    let f2 : E(G₁) := ⟨2, by simp [G₁]⟩; let f3 : E(G₁) := ⟨3, by simp [G₁]⟩
    let f4 : E(G₁) := ⟨4, by simp [G₁]⟩; let f5 : E(G₁) := ⟨5, by simp [G₁]⟩
    have hE1 : ∀ e : E(G₁), e = f0 ∨ e = f1 ∨ e = f2 ∨ e = f3 ∨ e = f4 ∨ e = f5 := by
      rintro ⟨e, he⟩; simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [f0, f1, f2, f3, f4, f5]
    have hv_triple : ∀ {a b c : E(G₁)}, a ≠ b → a ≠ c → b ≠ c →
        ({a, b, c} : Finset E(G₁)).val = a ::ₘ b ::ₘ c ::ₘ 0 := fun hab hac hbc ↦ by
      rw [Finset.insert_val_of_notMem (by simp [hab, hac]),
        Finset.insert_val_of_notMem (by simp [hbc]), Finset.singleton_val]
      rfl
    have hv_pair : ∀ {a b : E(G₁)}, a ≠ b →
        ({a, b} : Finset E(G₁)).val = a ::ₘ b ::ₘ 0 := fun hab ↦ by
      rw [Finset.insert_val_of_notMem (by simp [hab]), Finset.singleton_val]
      rfl
    have hf01 : f0 ≠ f1 := by simp [f0, f1]
    have hf02 : f0 ≠ f2 := by simp [f0, f2]
    have hf12 : f1 ≠ f2 := by simp [f1, f2]
    have hf23 : f2 ≠ f3 := by simp [f2, f3]
    have hf45 : f4 ≠ f5 := by simp [f4, f5]
    simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have ho : Orientation.outEdges oG₁ ⟨0, hx⟩ = {f0, f1, f2} := by
        ext e; rcases hE1 e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oG₁, g1Tail, f0, f1, f2, f3, f4, f5]
      have hi : Orientation.inEdges oG₁ ⟨0, hx⟩ = ∅ := by
        ext e; rcases hE1 e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oG₁, g1Head, f0, f1, f2, f3, f4, f5]
      rw [Orientation.inducedTile_def, ho, hi, Finset.empty_val, Multiset.map_zero, add_zero,
        hv_triple hf01 hf02 hf12]
      simp only [Multiset.map_cons, Multiset.map_zero]
      have hl0 : lamG₁ f0 = 1 := by simp [lamG₁, g1Col, f0]
      have hl1 : lamG₁ f1 = 2 := by simp [lamG₁, g1Col, f1]
      have hl2 : lamG₁ f2 = 2 := by simp [lamG₁, g1Col, f2]
      rw [hl0, hl1, hl2]; exact ht0
    · have ho : Orientation.outEdges oG₁ ⟨1, hx⟩ = {f3} := by
        ext e; rcases hE1 e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oG₁, g1Tail, f0, f1, f2, f3, f4, f5]
      have hi : Orientation.inEdges oG₁ ⟨1, hx⟩ = {f0, f1} := by
        ext e; rcases hE1 e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oG₁, g1Head, f0, f1, f2, f3, f4, f5]
      rw [Orientation.inducedTile_def, ho, hi, Finset.singleton_val, hv_pair hf01]
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero]
      have hl3 : lamG₁ f3 = 3 := by simp [lamG₁, g1Col, f3]
      have hl0 : lamG₁ f0 = 1 := by simp [lamG₁, g1Col, f0]
      have hl1 : lamG₁ f1 = 2 := by simp [lamG₁, g1Col, f1]
      rw [hl3, hl0, hl1]
      decide
    · have ho : Orientation.outEdges oG₁ ⟨2, hx⟩ = {f4} := by
        ext e; rcases hE1 e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oG₁, g1Tail, f0, f1, f2, f3, f4, f5]
      have hi : Orientation.inEdges oG₁ ⟨2, hx⟩ = {f2, f3} := by
        ext e; rcases hE1 e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oG₁, g1Head, f0, f1, f2, f3, f4, f5]
      rw [Orientation.inducedTile_def, ho, hi, Finset.singleton_val, hv_pair hf23]
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero]
      have hl4 : lamG₁ f4 = 1 := by simp [lamG₁, g1Col, f4]
      have hl2 : lamG₁ f2 = 2 := by simp [lamG₁, g1Col, f2]
      have hl3 : lamG₁ f3 = 3 := by simp [lamG₁, g1Col, f3]
      rw [hl4, hl2, hl3]
      decide
    · have ho : Orientation.outEdges oG₁ ⟨3, hx⟩ = {f5} := by
        ext e; rcases hE1 e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oG₁, g1Tail, f0, f1, f2, f3, f4, f5]
      have hi : Orientation.inEdges oG₁ ⟨3, hx⟩ = {f4, f5} := by
        ext e; rcases hE1 e with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [oG₁, g1Head, f0, f1, f2, f3, f4, f5]
      rw [Orientation.inducedTile_def, ho, hi, Finset.singleton_val, hv_pair hf45]
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero]
      have hl5 : lamG₁ f5 = 1 := by simp [lamG₁, g1Col, f5]
      have hl4 : lamG₁ f4 = 1 := by simp [lamG₁, g1Col, f4]
      rw [hl5, hl4]
      decide
  refine ⟨h2, fun h3 ↦ ?_⟩
  have hVG₁ : V(G₁).encard ≤ V(K₄).encard := by
    have h1 : V(G₁).encard = 4 := by
      have hset : V(G₁) = (({0, 1, 2, 3} : Finset ℕ) : Set ℕ) := by
        ext x; simp only [G₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
      rw [hset, Set.encard_coe_eq_coe_finsetCard]; decide
    have h2 : V(K₄).encard = 4 := by
      have : V(K₄) = Set.univ := rfl
      rw [this, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      rfl
    exact h1.le.trans h2.ge
  obtain ⟨Φ⟩ := h3.forall_realizes_le hG₁_real hVG₁
  have hloop : G₁.IsLoopAt 5 3 := by
    refine ⟨by simp, Or.inl ⟨?_, ?_⟩⟩ <;> simp [g1Tail, g1Head]
  have he5 : (5 : ℕ) ∈ E(G₁) := by simp [G₁]
  have hv3 : (3 : ℕ) ∈ V(G₁) := by simp [G₁]
  have hKloop : K₄.IsLoopAt (Φ.edgeEquiv ⟨5, he5⟩).1
      (Φ.vertexEquiv ⟨3, hv3⟩).1 :=
    Φ.map_isLink hloop
  exact (inferInstance : K₄.Loopless).not_isLoopAt _ _ hKloop

end Witnesses

end PaperLib.TileAssembly
