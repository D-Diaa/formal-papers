/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The Mycielski Construction and Triangle-Free Graphs of Arbitrary Chromatic Number

This module implements the general **Mycielski construction** `SimpleGraph.mycielskian` on
arbitrary simple graphs `G : SimpleGraph V`, realized on the vertex type `V ⊕ V ⊕ Unit`
(`Sum.inl v` for original vertices, `Sum.inr (.inl v)` for shadow vertices, and
`Sum.inr (.inr ())` for the apex vertex).

We establish the complete adjacency, degree, edge-count, connectivity, triangle-freeness, and
chromatic-number API for `G.mycielskian`, deduce the existence of finite triangle-free graphs of
every prescribed chromatic number `k : ℕ`, and verify the concrete parameters of the Grötzsch
graph `(cycleGraph 5).mycielskian`.

## Main declarations

* `SimpleGraph.mycielskian`, `SimpleGraph.mycielskian_def`,
  `SimpleGraph.instDecidableRelMycielskianAdj`: the Mycielskian graph on `V ⊕ V ⊕ Unit`, its
  definitional unfolding, and its decidable adjacency instance.
* `SimpleGraph.mycielskian_adj_inl_inl`, `SimpleGraph.mycielskian_adj_inl_inr_inl`,
  `SimpleGraph.mycielskian_adj_inl_inr_inr`, `SimpleGraph.mycielskian_adj_inr_inl_inl`,
  `SimpleGraph.mycielskian_adj_inr_inl_inr_inl`, `SimpleGraph.mycielskian_adj_inr_inl_inr_inr`,
  `SimpleGraph.mycielskian_adj_inr_inr_inl`, `SimpleGraph.mycielskian_adj_inr_inr_inr_inl`,
  `SimpleGraph.mycielskian_adj_inr_inr_inr_inr`: adjacency characterizations covering all nine
  `Sum` cases.
* `SimpleGraph.mycielskianInlEmbedding`, `SimpleGraph.mycielskianInlEmbedding_apply`: the
  canonical induced embedding `G ↪g G.mycielskian`.
* `SimpleGraph.degree_mycielskian_inl`, `SimpleGraph.degree_mycielskian_inr_inl`,
  `SimpleGraph.degree_mycielskian_inr_inr`, `SimpleGraph.card_edgeFinset_mycielskian`: vertex
  degrees and edge count `3 * |E| + |V|`.
* `SimpleGraph.mycielskian_connected_of_forall_exists_adj`, `SimpleGraph.Connected.mycielskian`:
  connectivity of the Mycielskian when no vertex is isolated (or when `G` is connected on a
  nontrivial vertex type).
* `SimpleGraph.CliqueFree.mycielskian`, `SimpleGraph.cliqueFree_three_mycielskian_iff`:
  preservation and reflection of triangle-freeness (`CliqueFree 3`).
* `SimpleGraph.Colorable.mycielskian_succ`, `SimpleGraph.Colorable.of_mycielskian_succ`,
  `SimpleGraph.not_colorable_mycielskian_zero`, `SimpleGraph.chromaticNumber_mycielskian`:
  colorability shifts and the exact chromatic number identity
  `G.mycielskian.chromaticNumber = G.chromaticNumber + 1`.
* `SimpleGraph.exists_finite_cliqueFree_three_chromaticNumber_eq`: for every `k : ℕ`, there exists
  a finite triangle-free graph on `Fin n` with chromatic number `k`.
* `SimpleGraph.card_edgeFinset_mycielskian_cycleGraph_five`,
  `SimpleGraph.connected_mycielskian_cycleGraph_five`,
  `SimpleGraph.cliqueFree_three_mycielskian_cycleGraph_five`,
  `SimpleGraph.chromaticNumber_mycielskian_cycleGraph_five`,
  `SimpleGraph.not_cliqueFree_three_mycielskian_top_fin_three`: concrete Grötzsch graph witness
  `(cycleGraph 5).mycielskian` (order `11`, size `20`, connected, triangle-free, chromatic
  number `4`) and a triangle-containing negative witness.
-/

public section

namespace SimpleGraph

/-! ### 1. Definition and Adjacency API -/

section Defs

variable {V : Type*}

/-- The **Mycielskian** of a simple graph `G : SimpleGraph V`, defined on `V ⊕ V ⊕ Unit`:
- `Sum.inl u` and `Sum.inl v` are adjacent iff `G.Adj u v`;
- `Sum.inl u` and `Sum.inr (.inl v)` are adjacent iff `G.Adj u v` (and symmetrically);
- `Sum.inr (.inl u)` and `Sum.inr (.inr ())` are always adjacent (and symmetrically);
- all other pairs are non-adjacent. -/
def mycielskian (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (.inl v) => G.Adj u v
    | .inl _, .inr (.inr _) => False
    | .inr (.inl u), .inl v => G.Adj u v
    | .inr (.inl _), .inr (.inl _) => False
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inl _ => False
    | .inr (.inr _), .inr (.inl _) => True
    | .inr (.inr _), .inr (.inr _) => False
  symm := ⟨by rintro (u | u | u) (v | v | v) h <;> simp_all [G.adj_comm]⟩
  loopless := ⟨by rintro (u | u | u) h <;> simp_all⟩

/-- Definitional unfolding of `SimpleGraph.mycielskian` adjacency. -/
theorem mycielskian_def (G : SimpleGraph V) :
    G.mycielskian.Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr (.inl v) => G.Adj u v
      | .inl _, .inr (.inr _) => False
      | .inr (.inl u), .inl v => G.Adj u v
      | .inr (.inl _), .inr (.inl _) => False
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inl _ => False
      | .inr (.inr _), .inr (.inl _) => True
      | .inr (.inr _), .inr (.inr _) => False := by
  rfl

section AdjSimp

variable {G : SimpleGraph V} {u v : V} {a b : Unit}

/-- Adjacency in `G.mycielskian` between two original vertices `Sum.inl u` and `Sum.inl v`. -/
@[simp, grind =]
theorem mycielskian_adj_inl_inl :
    G.mycielskian.Adj (.inl u) (.inl v) ↔ G.Adj u v := by
  rfl

/-- Adjacency in `G.mycielskian` between an original vertex and a shadow vertex. -/
@[simp, grind =]
theorem mycielskian_adj_inl_inr_inl :
    G.mycielskian.Adj (.inl u) (.inr (.inl v)) ↔ G.Adj u v := by
  rfl

/-- Original vertices are never adjacent to the apex vertex in `G.mycielskian`. -/
@[simp, grind =]
theorem mycielskian_adj_inl_inr_inr :
    G.mycielskian.Adj (.inl u) (.inr (.inr a)) ↔ False := by
  rfl

/-- Adjacency in `G.mycielskian` between a shadow vertex and an original vertex. -/
@[simp, grind =]
theorem mycielskian_adj_inr_inl_inl :
    G.mycielskian.Adj (.inr (.inl u)) (.inl v) ↔ G.Adj u v := by
  rfl

/-- Shadow vertices are never mutually adjacent in `G.mycielskian`. -/
@[simp, grind =]
theorem mycielskian_adj_inr_inl_inr_inl :
    G.mycielskian.Adj (.inr (.inl u)) (.inr (.inl v)) ↔ False := by
  rfl

/-- Every shadow vertex is adjacent to the apex vertex in `G.mycielskian`. -/
@[simp, grind =]
theorem mycielskian_adj_inr_inl_inr_inr :
    G.mycielskian.Adj (.inr (.inl u)) (.inr (.inr a)) ↔ True := by
  rfl

/-- The apex vertex is never adjacent to original vertices in `G.mycielskian`. -/
@[simp, grind =]
theorem mycielskian_adj_inr_inr_inl :
    G.mycielskian.Adj (.inr (.inr a)) (.inl v) ↔ False := by
  rfl

/-- The apex vertex is adjacent to every shadow vertex in `G.mycielskian`. -/
@[simp, grind =]
theorem mycielskian_adj_inr_inr_inr_inl :
    G.mycielskian.Adj (.inr (.inr a)) (.inr (.inl v)) ↔ True := by
  rfl

/-- The apex vertex is non-adjacent to itself in `G.mycielskian`. -/
@[grind =]
theorem mycielskian_adj_inr_inr_inr_inr :
    G.mycielskian.Adj (.inr (.inr a)) (.inr (.inr b)) ↔ False := by
  rfl

end AdjSimp

/-- Decidable adjacency instance for `SimpleGraph.mycielskian`. -/
instance instDecidableRelMycielskianAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel G.mycielskian.Adj
  | .inl u, .inl v => decidable_of_iff (G.Adj u v) mycielskian_adj_inl_inl.symm
  | .inl u, .inr (.inl v) => decidable_of_iff (G.Adj u v) mycielskian_adj_inl_inr_inl.symm
  | .inl _, .inr (.inr _) => decidable_of_iff False mycielskian_adj_inl_inr_inr.symm
  | .inr (.inl u), .inl v => decidable_of_iff (G.Adj u v) mycielskian_adj_inr_inl_inl.symm
  | .inr (.inl _), .inr (.inl _) => decidable_of_iff False mycielskian_adj_inr_inl_inr_inl.symm
  | .inr (.inl _), .inr (.inr _) => decidable_of_iff True mycielskian_adj_inr_inl_inr_inr.symm
  | .inr (.inr _), .inl _ => decidable_of_iff False mycielskian_adj_inr_inr_inl.symm
  | .inr (.inr _), .inr (.inl _) => decidable_of_iff True mycielskian_adj_inr_inr_inr_inl.symm
  | .inr (.inr _), .inr (.inr _) => decidable_of_iff False mycielskian_adj_inr_inr_inr_inr.symm

/-! ### 2. Canonical Embedding -/

/-- Canonical induced graph embedding `G ↪g G.mycielskian` onto the original vertex copy
`Sum.inl`. -/
def mycielskianInlEmbedding (G : SimpleGraph V) : G ↪g G.mycielskian where
  toEmbedding := ⟨Sum.inl, Sum.inl_injective⟩
  map_rel_iff' := Iff.rfl

/-- Evaluation of `SimpleGraph.mycielskianInlEmbedding`. -/
@[simp]
theorem mycielskianInlEmbedding_apply (G : SimpleGraph V) (v : V) :
    G.mycielskianInlEmbedding v = Sum.inl v := by
  rfl

end Defs

/-! ### 3. Degrees and Edge Count -/

section OrderAndSize

variable {V : Type*} [Fintype V]

private lemma card_mycielskian_verts :
    Fintype.card (V ⊕ V ⊕ Unit) = 2 * Fintype.card V + 1 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
  omega

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In `G.mycielskian`, an original vertex `Sum.inl u` has degree `2 * G.degree u`. -/
theorem degree_mycielskian_inl (u : V) :
    G.mycielskian.degree (.inl u) = 2 * G.degree u := by
  let e : G.mycielskian.neighborSet (.inl u) ≃ G.neighborSet u ⊕ G.neighborSet u :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => .inl ⟨v, hx⟩
        | .inr (.inl v) => .inr ⟨v, hx⟩
        | .inr (.inr _) => False.elim hx
      invFun := fun
        | .inl ⟨v, hv⟩ => ⟨.inl v, hv⟩
        | .inr ⟨v, hv⟩ => ⟨.inr (.inl v), hv⟩
      left_inv := by rintro ⟨x | x | x, hx⟩ <;> first | rfl | exact False.elim hx
      right_inv := by rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e, Fintype.card_sum,
    card_neighborSet_eq_degree, two_mul]

/-- In `G.mycielskian`, a shadow vertex `Sum.inr (.inl u)` has degree `G.degree u + 1`. -/
theorem degree_mycielskian_inr_inl (u : V) :
    G.mycielskian.degree (.inr (.inl u)) = G.degree u + 1 := by
  let e : G.mycielskian.neighborSet (.inr (.inl u)) ≃ G.neighborSet u ⊕ Unit :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => .inl ⟨v, hx⟩
        | .inr (.inl _) => False.elim hx
        | .inr (.inr a) => .inr a
      invFun := fun
        | .inl ⟨v, hv⟩ => ⟨.inl v, hv⟩
        | .inr a => ⟨.inr (.inr a), trivial⟩
      left_inv := by rintro ⟨x | x | x, hx⟩ <;> first | rfl | exact False.elim hx
      right_inv := by rintro (⟨v, hv⟩ | a) <;> rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e, Fintype.card_sum,
    card_neighborSet_eq_degree, Fintype.card_unit]

/-- In `G.mycielskian`, the apex vertex `Sum.inr (.inr a)` has degree `Fintype.card V`. -/
theorem degree_mycielskian_inr_inr (a : Unit) :
    G.mycielskian.degree (.inr (.inr a)) = Fintype.card V := by
  let e : G.mycielskian.neighborSet (.inr (.inr a)) ≃ V :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl _ => False.elim hx
        | .inr (.inl v) => v
        | .inr (.inr _) => False.elim hx
      invFun := fun v ↦ ⟨.inr (.inl v), trivial⟩
      left_inv := by rintro ⟨x | x | x, hx⟩ <;> first | rfl | exact False.elim hx
      right_inv := fun _ ↦ rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e]

/-- The Mycielskian of a finite graph with `|V|` vertices and `|E|` edges has `3 * |E| + |V|`
edges. -/
theorem card_edgeFinset_mycielskian :
    G.mycielskian.edgeFinset.card = 3 * G.edgeFinset.card + Fintype.card V := by
  have h1 : ∑ u : V, G.mycielskian.degree (.inl u) = 2 * ∑ u : V, G.degree u := by
    simp_rw [degree_mycielskian_inl, ← Finset.mul_sum]
  have h2 : ∑ u : V, G.mycielskian.degree (.inr (.inl u)) =
      (∑ u : V, G.degree u) + Fintype.card V := by
    simp [degree_mycielskian_inr_inl, Finset.sum_add_distrib]
  have h3 : ∑ a : Unit, G.mycielskian.degree (.inr (.inr a)) = Fintype.card V := by
    simp [degree_mycielskian_inr_inr]
  have hsum : ∑ x : V ⊕ V ⊕ Unit, G.mycielskian.degree x =
      2 * (3 * G.edgeFinset.card + Fintype.card V) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3,
      G.sum_degrees_eq_twice_card_edges]
    omega
  have hhand := G.mycielskian.sum_degrees_eq_twice_card_edges
  omega

end OrderAndSize

/-! ### 4. Connectivity -/

section Connectivity

variable {V : Type*} {G : SimpleGraph V}

/-- If every vertex of `G` has at least one neighbor (in particular, vacuously if `V` is empty),
then `G.mycielskian` is connected. -/
theorem mycielskian_connected_of_forall_exists_adj
    (h : ∀ v : V, ∃ w : V, G.Adj v w) : G.mycielskian.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inr (.inr ()), fun x ↦ ?_⟩
  rcases x with u | u | a
  · obtain ⟨v, huv⟩ := h u
    exact Reachable.trans
      (Adj.reachable (by simp : G.mycielskian.Adj (.inr (.inr ())) (.inr (.inl v))))
      (Adj.reachable (by simp [huv.symm] : G.mycielskian.Adj (.inr (.inl v)) (.inl u)))
  · exact Adj.reachable (by simp : G.mycielskian.Adj (.inr (.inr ())) (.inr (.inl u)))
  · cases a
    exact Reachable.rfl

/-- If `G` is connected on a nontrivial vertex type `V`, then `G.mycielskian` is connected. -/
theorem Connected.mycielskian [Nontrivial V] (hG : G.Connected) : G.mycielskian.Connected := by
  refine mycielskian_connected_of_forall_exists_adj fun v ↦ ?_
  obtain ⟨w, hne⟩ := exists_ne v
  exact (hG v w).nonempty_neighborSet_left hne.symm

end Connectivity

/-! ### 5. Preservation and Reflection of Triangle-Freeness -/

section TriangleFree

variable {V : Type*} {G : SimpleGraph V}

/-- The Mycielskian construction preserves triangle-freeness (`CliqueFree 3`). -/
theorem CliqueFree.mycielskian (hG : G.CliqueFree 3) : G.mycielskian.CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp ht
  rcases x with u | u | u <;> rcases y with v | v | v <;> rcases z with w | w | w <;>
    simp only [mycielskian_adj_inl_inl, mycielskian_adj_inl_inr_inl,
      mycielskian_adj_inl_inr_inr, mycielskian_adj_inr_inl_inl,
      mycielskian_adj_inr_inl_inr_inl, mycielskian_adj_inr_inl_inr_inr,
      mycielskian_adj_inr_inr_inl, mycielskian_adj_inr_inr_inr_inl,
      mycielskian_adj_inr_inr_inr_inr] at hxy hxz hyz <;>
    exact hG {u, v, w} (is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

/-- `G.mycielskian` is triangle-free if and only if `G` is triangle-free. -/
theorem cliqueFree_three_mycielskian_iff : G.mycielskian.CliqueFree 3 ↔ G.CliqueFree 3 :=
  ⟨fun h ↦ h.comap G.mycielskianInlEmbedding.isContained, CliqueFree.mycielskian⟩

end TriangleFree

/-! ### 6. Coloring and Chromatic Number -/

section Coloring

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Any `k`-coloring of `G` extends to a `(k + 1)`-coloring of `G.mycielskian`. -/
theorem Colorable.mycielskian_succ (hc : G.Colorable k) : G.mycielskian.Colorable (k + 1) := by
  obtain ⟨C⟩ := hc
  refine ⟨Coloring.mk (fun
    | .inl v => (C v).castSucc
    | .inr (.inl v) => (C v).castSucc
    | .inr (.inr _) => Fin.last k) ?_⟩
  rintro (u | u | a) (v | v | b) huv
  · exact (Fin.castSucc_injective k).ne (C.valid huv)
  · exact (Fin.castSucc_injective k).ne (C.valid huv)
  · exact False.elim huv
  · exact (Fin.castSucc_injective k).ne (C.valid huv)
  · exact False.elim huv
  · exact (Fin.castSucc_lt_last _).ne
  · exact False.elim huv
  · exact (Fin.castSucc_lt_last _).ne'
  · exact False.elim huv

/-- Any `(k + 1)`-coloring of `G.mycielskian` yields a `k`-coloring of `G` by recoloring
original vertices that share the apex color with their shadow vertices. -/
theorem Colorable.of_mycielskian_succ (hc : G.mycielskian.Colorable (k + 1)) :
    G.Colorable k := by
  classical
  obtain ⟨C⟩ := hc
  let c₀ : Fin (k + 1) := C (.inr (.inr ()))
  let colorFn : V → Finset.univ.erase c₀ := fun v ↦
    if hv : C (.inl v) = c₀ then
      ⟨C (.inr (.inl v)), Finset.mem_erase.mpr
        ⟨C.valid (by simp : G.mycielskian.Adj (.inr (.inl v)) (.inr (.inr ()))),
          Finset.mem_univ _⟩⟩
    else
      ⟨C (.inl v), Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩⟩
  let D : G.Coloring (Finset.univ.erase c₀) := Coloring.mk colorFn fun {u v} huv ↦ by
    dsimp [colorFn]
    split_ifs with hu hv hv
    · exact absurd (hu.trans hv.symm) (C.valid (by simpa : G.mycielskian.Adj (.inl u) (.inl v)))
    · exact fun h ↦ C.valid (by simpa : G.mycielskian.Adj (.inr (.inl u)) (.inl v))
        (congrArg Subtype.val h)
    · exact fun h ↦ C.valid (by simpa : G.mycielskian.Adj (.inl u) (.inr (.inl v)))
        (congrArg Subtype.val h)
    · exact fun h ↦ C.valid (by simpa : G.mycielskian.Adj (.inl u) (.inl v))
        (congrArg Subtype.val h)
  have hcard : Fintype.card (Finset.univ.erase c₀) = k := by simp
  exact hcard ▸ D.colorable

/-- `G.mycielskian` is never `0`-colorable, since its vertex type is always nonempty. -/
theorem not_colorable_mycielskian_zero (G : SimpleGraph V) : ¬ G.mycielskian.Colorable 0 :=
  fun ⟨C⟩ ↦ Fin.elim0 (C (.inr (.inr ())))

/-- For any simple graph `G` (finite or infinite, possibly with infinite chromatic number), the
chromatic number of `G.mycielskian` equals `G.chromaticNumber + 1`. -/
theorem chromaticNumber_mycielskian (G : SimpleGraph V) :
    G.mycielskian.chromaticNumber = G.chromaticNumber + 1 := by
  by_cases htop : G.chromaticNumber = ⊤
  · rw [htop, top_add]
    by_contra hne
    obtain ⟨m, hm⟩ := chromaticNumber_ne_top_iff_exists.mp hne
    cases m with
    | zero => exact G.not_colorable_mycielskian_zero hm
    | succ k =>
      have hk : G.Colorable k := hm.of_mycielskian_succ
      exact absurd htop
        (lt_top_iff_ne_top.mp (hk.chromaticNumber_le.trans_lt (ENat.natCast_lt_top k)))
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    have hc : G.Colorable n := by simpa [← hn] using colorable_of_chromaticNumber_ne_top htop
    rw [← hn, chromaticNumber_eq_iff_colorable_not_colorable]
    refine ⟨hc.mycielskian_succ, ?_⟩
    cases n with
    | zero => exact G.not_colorable_mycielskian_zero
    | succ m =>
      intro hm
      have hle : G.chromaticNumber ≤ m := hm.of_mycielskian_succ.chromaticNumber_le
      rw [← hn] at hle
      exact absurd (ENat.natCast_le_natCast.mp hle) (Nat.not_succ_le_self m)

end Coloring

/-! ### 7. Triangle-Free Graphs of Arbitrary Chromatic Number -/

section ArbitraryChromatic

/-- For every `k : ℕ`, there exists a finite triangle-free graph `G : SimpleGraph (Fin n)` with
chromatic number `k`. -/
theorem exists_finite_cliqueFree_three_chromaticNumber_eq :
    ∀ k : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 ∧ G.chromaticNumber = k
  | 0 => ⟨0, ⊥, cliqueFree_bot (by decide), chromaticNumber_eq_zero_of_isEmpty⟩
  | k + 1 => by
    obtain ⟨n, G, hfree, hchi⟩ := exists_finite_cliqueFree_three_chromaticNumber_eq k
    have hcard : Fintype.card (Fin n ⊕ Fin n ⊕ Unit) = 2 * n + 1 := by
      rw [card_mycielskian_verts, Fintype.card_fin]
    let e := G.mycielskian.overFinIso hcard
    refine ⟨2 * n + 1, G.mycielskian.overFin hcard, ?_, ?_⟩
    · exact hfree.mycielskian.comap e.symm.toEmbedding.isContained
    · rw [← chromaticNumber_congr e, chromaticNumber_mycielskian, hchi, Nat.cast_add, Nat.cast_one]

end ArbitraryChromatic

/-! ### 8. Concrete Grötzsch Graph Witness and Counterexample -/

section Grotzsch

/-- The Grötzsch graph `(cycleGraph 5).mycielskian` has `20` edges. -/
theorem card_edgeFinset_mycielskian_cycleGraph_five :
    (cycleGraph 5).mycielskian.edgeFinset.card = 20 := by
  have hc5 : (cycleGraph 5).edgeFinset.card = 5 := by
    have hdeg : ∀ v : Fin 5, (cycleGraph 5).degree v = 2 :=
      fun v ↦ cycleGraph_degree_three_le (n := 2) (v := v)
    have hsum := (cycleGraph 5).sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  rw [card_edgeFinset_mycielskian, hc5, Fintype.card_fin]

/-- The Grötzsch graph `(cycleGraph 5).mycielskian` is connected. -/
theorem connected_mycielskian_cycleGraph_five : (cycleGraph 5).mycielskian.Connected :=
  (connected_cycleGraph_add_one (n := 4)).mycielskian

/-- The Grötzsch graph `(cycleGraph 5).mycielskian` is triangle-free. -/
theorem cliqueFree_three_mycielskian_cycleGraph_five : (cycleGraph 5).mycielskian.CliqueFree 3 := by
  refine CliqueFree.mycielskian fun s hs ↦ ?_
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  have hno : ∀ x y z : Fin 5,
      ¬ ((cycleGraph 5).Adj x y ∧ (cycleGraph 5).Adj x z ∧ (cycleGraph 5).Adj y z) := by
    decide
  exact hno a b c ⟨hab, hac, hbc⟩

/-- The Grötzsch graph `(cycleGraph 5).mycielskian` has chromatic number `4`. -/
theorem chromaticNumber_mycielskian_cycleGraph_five :
    (cycleGraph 5).mycielskian.chromaticNumber = 4 := by
  rw [chromaticNumber_mycielskian, chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)]
  decide

/-- Sharpness negative witness: the Mycielskian of `K₃` is not triangle-free. -/
theorem not_cliqueFree_three_mycielskian_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).mycielskian.CliqueFree 3 := by
  rw [cliqueFree_three_mycielskian_iff]
  have hc : (⊤ : SimpleGraph (Fin 3)).IsNClique 3 Finset.univ :=
    ⟨IsClique.top _, by decide⟩
  exact hc.not_cliqueFree

end Grotzsch

end SimpleGraph
