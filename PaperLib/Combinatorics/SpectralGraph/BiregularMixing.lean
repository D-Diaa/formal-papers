/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BipartiteMixing
public import PaperLib.Combinatorics.TopologicalIndex.Randic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Biregular Graphs, Spectral Radii, and Biregular Expander Mixing

This module develops the theory of `(a, b)`-biregular vertex bipartitions
`SimpleGraph.IsBiregularWith` for finite simple graphs, proves the exact Perron–Frobenius spectral
radius formula `ρ(G) = √(ab)` and leading eigenvalue `λ₀(G) = √(ab)`, establishes nonnegativity of
`λ₁(G)` for finite bipartite graphs on at least `3` vertices, and proves the biregular expander
mixing lemma (both squared and absolute-value forms) together with `[Nontrivial]` equality and
sharpness witnesses on `K₂,₃` and `K₂ ⊔ K₂`.

## Main declarations

- **`(a, b)`-Biregular bipartitions & double counting (`SimpleGraph`)**:
  `SimpleGraph.IsBiregularWith`, `SimpleGraph.isBiregularWith_def`,
  `SimpleGraph.isBiregularWith_iff`, `SimpleGraph.IsBiregularWith.symm`,
  `SimpleGraph.IsBiregularWith.isBipartiteWith`, `SimpleGraph.IsBiregularWith.isBipartite`,
  `SimpleGraph.IsBiregularWith.isBiregularOfDegrees`,
  `SimpleGraph.IsRegularOfDegree.isBiregularWith`,
  `SimpleGraph.IsBiregularWith.bipartiteEdgeCount_subset_right`,
  `SimpleGraph.IsBiregularWith.bipartiteEdgeCount_left_subset`,
  `SimpleGraph.IsBiregularWith.mul_card_eq_mul_card`,
  `SimpleGraph.IsBiregularWith.nonempty_parts`,
  `SimpleGraph.IsBiregularWith.card_le_left`,
  `SimpleGraph.IsBiregularWith.card_le_right`,
  `SimpleGraph.IsBiregularWith.card_edgeFinset_eq_left`,
  `SimpleGraph.IsBiregularWith.card_edgeFinset_eq_right`.
- **Spectral radius & second eigenvalue (`SimpleGraph`)**:
  `SimpleGraph.IsBiregularWith.adjSpectralRadius_eq_sqrt_mul`,
  `SimpleGraph.IsBiregularWith.adjEigenvalues_zero_eq_sqrt_mul`,
  `SimpleGraph.IsBipartite.adjEigenvalues_one_nonneg`.
- **Biregular expander mixing lemma (`SimpleGraph`)**:
  `SimpleGraph.IsBiregularWith.bipartite_expander_mixing_sq`,
  `SimpleGraph.IsBiregularWith.bipartite_expander_mixing`.
- **Concrete `[Nontrivial]` witnesses (`SimpleGraph`)**:
  `SimpleGraph.isBiregularWith_completeBipartiteGraph`,
  `SimpleGraph.adjEigenvalues_zero_completeBipartiteGraph`,
  `SimpleGraph.bipartite_expander_mixing_completeBipartiteGraph_eq`,
  `SimpleGraph.bipartite_expander_mixing_bipartiteMatchingGraph_biregular`.
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. `(a, b)`-Biregular Bipartitions (`IsBiregularWith`) -/

section BiregularWithDefs

variable {V : Type*}

/-- A finite simple graph `G` is **`(a, b)`-biregular with bipartition `(X, Y)`** if `X` and `Y`
are disjoint independent sets covering `V`, every vertex in `X` has degree `a`, and every vertex
in `Y` has degree `b`. -/
structure IsBiregularWith (G : SimpleGraph V) [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (X Y : Finset V) (a b : ℕ) : Prop where
  disjoint : Disjoint X Y
  union_eq_univ : X ∪ Y = Finset.univ
  indep_left : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v
  indep_right : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v
  degree_left : ∀ u ∈ X, G.degree u = a
  degree_right : ∀ v ∈ Y, G.degree v = b

/-- Definitional unfolding of `SimpleGraph.IsBiregularWith`. -/
theorem isBiregularWith_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (X Y : Finset V) (a b : ℕ) :
    G.IsBiregularWith X Y a b ↔
      Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
        (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) ∧
        (∀ u ∈ X, G.degree u = a) ∧ (∀ v ∈ Y, G.degree v = b) :=
  ⟨fun h ↦ ⟨h.disjoint, h.union_eq_univ, h.indep_left, h.indep_right,
    h.degree_left, h.degree_right⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Characterization of `SimpleGraph.IsBiregularWith`. -/
@[simp]
theorem isBiregularWith_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (X Y : Finset V) (a b : ℕ) :
    G.IsBiregularWith X Y a b ↔
      Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
        (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) ∧
        (∀ u ∈ X, G.degree u = a) ∧ (∀ v ∈ Y, G.degree v = b) :=
  isBiregularWith_def G X Y a b

/-- Symmetry of `SimpleGraph.IsBiregularWith` under swapping the two parts `(X, Y)` and degree
parameters `(a, b)`. -/
theorem IsBiregularWith.symm {G : SimpleGraph V} [Fintype V] [DecidableEq V] [G.LocallyFinite]
    {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) :
    G.IsBiregularWith Y X b a where
  disjoint := h.disjoint.symm
  union_eq_univ := by rw [Finset.union_comm, h.union_eq_univ]
  indep_left := h.indep_right
  indep_right := h.indep_left
  degree_left := h.degree_right
  degree_right := h.degree_left

/-- An `(a, b)`-biregular bipartition `(X, Y)` induces a `SimpleGraph.IsBipartiteWith` witness on
the underlying sets `(X : Set V)` and `(Y : Set V)`. -/
theorem IsBiregularWith.isBipartiteWith {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [G.LocallyFinite] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) :
    G.IsBipartiteWith (X : Set V) (Y : Set V) :=
  ⟨Finset.disjoint_coe.mpr h.disjoint, fun u v huv ↦ by
    have hu : u ∈ X ∪ Y := h.union_eq_univ ▸ Finset.mem_univ u
    have hv : v ∈ X ∪ Y := h.union_eq_univ ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hu with huX | huY <;>
      rcases Finset.mem_union.mp hv with hvX | hvY
    · exact absurd huv (h.indep_left u huX v hvX)
    · exact Or.inl ⟨huX, hvY⟩
    · exact Or.inr ⟨huY, hvX⟩
    · exact absurd huv (h.indep_right u huY v hvY)⟩

/-- Any graph admitting an `(a, b)`-biregular bipartition is bipartite. -/
theorem IsBiregularWith.isBipartite {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [G.LocallyFinite] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) :
    G.IsBipartite :=
  h.isBipartiteWith.isBipartite

/-- Any graph admitting an `(a, b)`-biregular bipartition is `(a, b)`-biregular in the degree
sense (`SimpleGraph.IsBiregularOfDegrees`). -/
theorem IsBiregularWith.isBiregularOfDegrees {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [G.LocallyFinite] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) :
    G.IsBiregularOfDegrees a b := by
  refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
  · rcases Finset.mem_union.mp (h.union_eq_univ ▸ Finset.mem_univ u) with huX | huY
    · exact Or.inl (h.degree_left u huX)
    · exact Or.inr (h.degree_right u huY)
  · rcases h.isBipartiteWith.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · exact Or.inl ⟨h.degree_left u huX, h.degree_right v hvY⟩
    · exact Or.inr ⟨h.degree_right u huY, h.degree_left v hvX⟩

/-- A `d`-regular graph equipped with a bipartition `(X, Y)` is `(d, d)`-biregular with
`(X, Y)`. -/
theorem IsRegularOfDegree.isBiregularWith {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [G.LocallyFinite] {X Y : Finset V} {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = Finset.univ)
    (hX : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) (hY : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) :
    G.IsBiregularWith X Y d d where
  disjoint := hdisj
  union_eq_univ := hunion
  indep_left := hX
  indep_right := hY
  degree_left u _ := hreg u
  degree_right v _ := hreg v

private lemma filter_adj_eq_neighborFinset_left {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b)
    {u : V} (hu : u ∈ X) :
    Y.filter (fun v ↦ G.Adj u v) = G.neighborFinset u := by
  ext v
  simp only [Finset.mem_filter, mem_neighborFinset]
  exact ⟨fun hv ↦ hv.2, fun hadj ↦ ⟨h.isBipartiteWith.mem_of_mem_adj hu hadj, hadj⟩⟩

private lemma filter_adj_eq_neighborFinset_right {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b)
    {v : V} (hv : v ∈ Y) :
    X.filter (fun u ↦ G.Adj v u) = G.neighborFinset v :=
  filter_adj_eq_neighborFinset_left h.symm hv

/-- In an `(a, b)`-biregular graph with bipartition `(X, Y)`, every subset `S ⊆ X` sends exactly
`a * S.card` edges to `Y`. -/
theorem IsBiregularWith.bipartiteEdgeCount_subset_right {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {X Y S : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hS : S ⊆ X) :
    G.bipartiteEdgeCount S Y = a * S.card := by
  rw [bipartiteEdgeCount_eq_sum_left]
  calc
    ∑ u ∈ S, (Y.filter fun v ↦ G.Adj u v).card
        = ∑ _u ∈ S, a := Finset.sum_congr rfl fun u hu ↦ by
            rw [filter_adj_eq_neighborFinset_left h (hS hu), G.card_neighborFinset_eq_degree,
              h.degree_left u (hS hu)]
    _ = a * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- In an `(a, b)`-biregular graph with bipartition `(X, Y)`, every subset `T ⊆ Y` receives
exactly `b * T.card` edges from `X`. -/
theorem IsBiregularWith.bipartiteEdgeCount_left_subset {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {X Y T : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hT : T ⊆ Y) :
    G.bipartiteEdgeCount X T = b * T.card := by
  rw [bipartiteEdgeCount_comm]
  exact h.symm.bipartiteEdgeCount_subset_right hT

/-- Double-counting degree-sum identity for `(a, b)`-biregular graphs: `a * X.card = b * Y.card`.
-/
theorem IsBiregularWith.mul_card_eq_mul_card {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [G.LocallyFinite] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) :
    a * X.card = b * Y.card := by
  have hsum := isBipartiteWith_sum_degrees_eq h.isBipartiteWith
  have hL : ∑ u ∈ X, G.degree u = a * X.card := by
    calc
      ∑ u ∈ X, G.degree u = ∑ _u ∈ X, a := Finset.sum_congr rfl fun u hu ↦ h.degree_left u hu
      _ = a * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hR : ∑ v ∈ Y, G.degree v = b * Y.card := by
    calc
      ∑ v ∈ Y, G.degree v = ∑ _v ∈ Y, b := Finset.sum_congr rfl fun v hv ↦ h.degree_right v hv
      _ = b * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact hL ▸ hR ▸ hsum

/-- On a nonempty finite vertex set, if `0 < a` and `0 < b`, then both parts `X` and `Y` of an
`(a, b)`-biregular bipartition are nonempty. -/
theorem IsBiregularWith.nonempty_parts {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [G.LocallyFinite] [Nonempty V] {X Y : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (ha : 0 < a) (hb : 0 < b) :
    X.Nonempty ∧ Y.Nonempty := by
  have hcard : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint h.disjoint, h.union_eq_univ, Finset.card_univ]
  have hpos : 0 < X.card + Y.card := hcard ▸ Fintype.card_pos
  have hmul := h.mul_card_eq_mul_card
  constructor
  · by_contra hX
    rw [Finset.not_nonempty_iff_eq_empty] at hX
    simp only [hX, Finset.card_empty, mul_zero] at hmul hpos
    have hY0 : Y.card = 0 := (mul_eq_zero.mp hmul.symm).resolve_left hb.ne'
    omega
  · by_contra hY
    rw [Finset.not_nonempty_iff_eq_empty] at hY
    simp only [hY, Finset.card_empty, mul_zero] at hmul hpos
    have hX0 : X.card = 0 := (mul_eq_zero.mp hmul).resolve_left ha.ne'
    omega

/-- In an `(a, b)`-biregular graph, if `X` is nonempty then `a ≤ Y.card`. -/
theorem IsBiregularWith.card_le_right {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [G.LocallyFinite] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b)
    (hX : X.Nonempty) : a ≤ Y.card := by
  obtain ⟨u, hu⟩ := hX
  exact h.degree_left u hu ▸ isBipartiteWith_degree_le h.isBipartiteWith hu

/-- In an `(a, b)`-biregular graph, if `Y` is nonempty then `b ≤ X.card`. -/
theorem IsBiregularWith.card_le_left {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [G.LocallyFinite] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b)
    (hY : Y.Nonempty) : b ≤ X.card :=
  h.symm.card_le_right hY

/-- Edge-count formula from the left part of an `(a, b)`-biregular graph:
`G.edgeFinset.card = a * X.card`. -/
theorem IsBiregularWith.card_edgeFinset_eq_left {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) :
    G.edgeFinset.card = a * X.card := by
  rw [← isBipartiteWith_sum_degrees_eq_card_edges h.isBipartiteWith]
  calc
    ∑ u ∈ X, G.degree u = ∑ _u ∈ X, a := Finset.sum_congr rfl fun u hu ↦ h.degree_left u hu
    _ = a * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Edge-count formula from the right part of an `(a, b)`-biregular graph:
`G.edgeFinset.card = b * Y.card`. -/
theorem IsBiregularWith.card_edgeFinset_eq_right {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) :
    G.edgeFinset.card = b * Y.card :=
  h.symm.card_edgeFinset_eq_left

end BiregularWithDefs

/-! ### 2. Spectral Radius and Bipartite Second Eigenvalue -/

section BiregularSpectralRadius

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eq_bot_of_left_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) (ha : a = 0) :
    G = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  rcases h.isBipartiteWith.mem_of_adj huv with ⟨huX, _⟩ | ⟨_, hvX⟩
  · have hcard0 : (G.neighborFinset u).card = 0 :=
      (G.card_neighborFinset_eq_degree u).trans ((h.degree_left u huX).trans ha)
    exact Finset.notMem_empty v (Finset.card_eq_zero.mp hcard0 ▸ (G.mem_neighborFinset u v).mpr huv)
  · have hcard0 : (G.neighborFinset v).card = 0 :=
      (G.card_neighborFinset_eq_degree v).trans ((h.degree_left v hvX).trans ha)
    exact Finset.notMem_empty u
      (Finset.card_eq_zero.mp hcard0 ▸ (G.mem_neighborFinset v u).mpr huv.symm)

private lemma eq_bot_of_right_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) (hb : b = 0) :
    G = ⊥ :=
  eq_bot_of_left_eq_zero h.symm hb

private lemma adjMatrix_mulVec_biregular_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) :
    let u0 : V → ℝ := (Real.sqrt (a : ℝ)) • (fun v ↦ if v ∈ X then 1 else 0) +
      (Real.sqrt (b : ℝ)) • (fun v ↦ if v ∈ Y then 1 else 0)
    G.adjMatrix ℝ *ᵥ u0 = Real.sqrt ((a : ℝ) * (b : ℝ)) • u0 := by
  intro u0
  ext v
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, adjMatrix_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (G.Adj v)]
  have h0 : ∑ w ∈ Finset.univ.filter (fun w ↦ ¬ G.Adj v w),
      (if G.Adj v w then (1 : ℝ) else 0) * u0 w = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2]
  have hfilt : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by ext w; simp
  rw [h0, add_zero, hfilt]
  rcases Finset.mem_union.mp (h.union_eq_univ ▸ Finset.mem_univ v) with hvX | hvY
  · have hvY : v ∉ Y := Finset.disjoint_left.mp h.disjoint hvX
    have hsum : ∑ w ∈ G.neighborFinset v, (if G.Adj v w then (1 : ℝ) else 0) * u0 w =
        (a : ℝ) * Real.sqrt (b : ℝ) := by
      calc
        ∑ w ∈ G.neighborFinset v, (if G.Adj v w then (1 : ℝ) else 0) * u0 w
            = ∑ _w ∈ G.neighborFinset v, Real.sqrt (b : ℝ) := by
                refine Finset.sum_congr rfl fun w hw ↦ ?_
                have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
                have hwY : w ∈ Y := h.isBipartiteWith.mem_of_mem_adj hvX hadj
                have hwX : w ∉ X := Finset.disjoint_right.mp h.disjoint hwY
                simp [u0, hadj, hwX, hwY]
        _ = (a : ℝ) * Real.sqrt (b : ℝ) := by
                rw [Finset.sum_const, G.card_neighborFinset_eq_degree, h.degree_left v hvX,
                  nsmul_eq_mul]
    rw [hsum]
    simp only [u0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvX, ↓reduceIte, hvY, mul_one,
      mul_zero, add_zero]
    rw [Real.sqrt_mul (Nat.cast_nonneg a)]
    have hsq : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg a)
    calc
      (a : ℝ) * Real.sqrt (b : ℝ) = (Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ)) * Real.sqrt (b : ℝ) :=
        by rw [hsq]
      _ = Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) * Real.sqrt (a : ℝ) := by ring
  · have hvX : v ∉ X := Finset.disjoint_right.mp h.disjoint hvY
    have hsum : ∑ w ∈ G.neighborFinset v, (if G.Adj v w then (1 : ℝ) else 0) * u0 w =
        (b : ℝ) * Real.sqrt (a : ℝ) := by
      calc
        ∑ w ∈ G.neighborFinset v, (if G.Adj v w then (1 : ℝ) else 0) * u0 w
            = ∑ _w ∈ G.neighborFinset v, Real.sqrt (a : ℝ) := by
                refine Finset.sum_congr rfl fun w hw ↦ ?_
                have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
                have hwX : w ∈ X := h.isBipartiteWith.mem_of_mem_adj' hvY hadj.symm
                have hwY : w ∉ Y := Finset.disjoint_left.mp h.disjoint hwX
                simp [u0, hadj, hwX, hwY]
        _ = (b : ℝ) * Real.sqrt (a : ℝ) := by
                rw [Finset.sum_const, G.card_neighborFinset_eq_degree, h.degree_right v hvY,
                  nsmul_eq_mul]
    rw [hsum]
    simp only [u0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvX, ↓reduceIte, hvY, mul_zero,
      mul_one, zero_add]
    rw [Real.sqrt_mul (Nat.cast_nonneg a)]
    have hsq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg b)
    calc
      (b : ℝ) * Real.sqrt (a : ℝ) = Real.sqrt (a : ℝ) * (Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) :=
        by rw [hsq]; ring
      _ = Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) := by ring

private lemma adjMatrix_mulVec_biregular_neg {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) :
    let u1 : V → ℝ := (Real.sqrt (a : ℝ)) • (fun v ↦ if v ∈ X then 1 else 0) -
      (Real.sqrt (b : ℝ)) • (fun v ↦ if v ∈ Y then 1 else 0)
    G.adjMatrix ℝ *ᵥ u1 = (-Real.sqrt ((a : ℝ) * (b : ℝ))) • u1 := by
  intro u1
  ext v
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, adjMatrix_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (G.Adj v)]
  have h0 : ∑ w ∈ Finset.univ.filter (fun w ↦ ¬ G.Adj v w),
      (if G.Adj v w then (1 : ℝ) else 0) * u1 w = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2]
  have hfilt : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by ext w; simp
  rw [h0, add_zero, hfilt]
  rcases Finset.mem_union.mp (h.union_eq_univ ▸ Finset.mem_univ v) with hvX | hvY
  · have hvY : v ∉ Y := Finset.disjoint_left.mp h.disjoint hvX
    have hsum : ∑ w ∈ G.neighborFinset v, (if G.Adj v w then (1 : ℝ) else 0) * u1 w =
        -((a : ℝ) * Real.sqrt (b : ℝ)) := by
      calc
        ∑ w ∈ G.neighborFinset v, (if G.Adj v w then (1 : ℝ) else 0) * u1 w
            = ∑ _w ∈ G.neighborFinset v, (-Real.sqrt (b : ℝ)) := by
                refine Finset.sum_congr rfl fun w hw ↦ ?_
                have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
                have hwY : w ∈ Y := h.isBipartiteWith.mem_of_mem_adj hvX hadj
                have hwX : w ∉ X := Finset.disjoint_right.mp h.disjoint hwY
                simp [u1, hadj, hwX, hwY]
        _ = -((a : ℝ) * Real.sqrt (b : ℝ)) := by
                rw [Finset.sum_const, G.card_neighborFinset_eq_degree, h.degree_left v hvX,
                  nsmul_eq_mul]
                ring
    rw [hsum]
    simp only [u1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvX, ↓reduceIte, hvY, mul_one,
      mul_zero, sub_zero]
    rw [Real.sqrt_mul (Nat.cast_nonneg a)]
    have hsq : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg a)
    calc
      -((a : ℝ) * Real.sqrt (b : ℝ))
          = -((Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ)) * Real.sqrt (b : ℝ)) := by rw [hsq]
      _ = -(Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) * Real.sqrt (a : ℝ) := by ring
  · have hvX : v ∉ X := Finset.disjoint_right.mp h.disjoint hvY
    have hsum : ∑ w ∈ G.neighborFinset v, (if G.Adj v w then (1 : ℝ) else 0) * u1 w =
        (b : ℝ) * Real.sqrt (a : ℝ) := by
      calc
        ∑ w ∈ G.neighborFinset v, (if G.Adj v w then (1 : ℝ) else 0) * u1 w
            = ∑ _w ∈ G.neighborFinset v, Real.sqrt (a : ℝ) := by
                refine Finset.sum_congr rfl fun w hw ↦ ?_
                have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
                have hwX : w ∈ X := h.isBipartiteWith.mem_of_mem_adj' hvY hadj.symm
                have hwY : w ∉ Y := Finset.disjoint_left.mp h.disjoint hwX
                simp [u1, hadj, hwX, hwY]
        _ = (b : ℝ) * Real.sqrt (a : ℝ) := by
                rw [Finset.sum_const, G.card_neighborFinset_eq_degree, h.degree_right v hvY,
                  nsmul_eq_mul]
    rw [hsum]
    simp only [u1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvX, ↓reduceIte, hvY, mul_zero,
      mul_one, zero_sub]
    rw [Real.sqrt_mul (Nat.cast_nonneg a)]
    have hsq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg b)
    calc
      (b : ℝ) * Real.sqrt (a : ℝ)
          = Real.sqrt (a : ℝ) * (Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) := by rw [hsq]; ring
      _ = -(Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) * -Real.sqrt (b : ℝ) := by ring

/-- Exact spectral radius of an `(a, b)`-biregular finite simple graph on a nonempty vertex set:
`G.adjSpectralRadius = Real.sqrt ((a : ℝ) * (b : ℝ))`. -/
theorem IsBiregularWith.adjSpectralRadius_eq_sqrt_mul [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) :
    G.adjSpectralRadius = Real.sqrt ((a : ℝ) * (b : ℝ)) := by
  by_cases ha : a = 0
  · subst ha
    have hbot : G = ⊥ := eq_bot_of_left_eq_zero h rfl
    have hmat : G.adjMatrix ℝ = 0 := by ext i j; simp [adjMatrix_apply, hbot]
    rw [adjSpectralRadius_def, hmat, Matrix.realSpectralRadius_zero]
    simp
  · by_cases hb : b = 0
    · subst hb
      have hbot : G = ⊥ := eq_bot_of_right_eq_zero h rfl
      have hmat : G.adjMatrix ℝ = 0 := by ext i j; simp [adjMatrix_apply, hbot]
      rw [adjSpectralRadius_def, hmat, Matrix.realSpectralRadius_zero]
      simp
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
      have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
      let u0 : V → ℝ := (Real.sqrt (a : ℝ)) • (fun v ↦ if v ∈ X then 1 else 0) +
        (Real.sqrt (b : ℝ)) • (fun v ↦ if v ∈ Y then 1 else 0)
      have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
        simp only [adjMatrix_apply]
        split_ifs <;> norm_num
      have hu0_pos : ∀ v : V, 0 < u0 v := fun v ↦ by
        rcases Finset.mem_union.mp (h.union_eq_univ ▸ Finset.mem_univ v) with hvX | hvY
        · have hvY : v ∉ Y := Finset.disjoint_left.mp h.disjoint hvX
          simp only [u0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvX, ↓reduceIte, hvY, mul_one,
            mul_zero, add_zero]
          exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha_pos)
        · have hvX : v ∉ X := Finset.disjoint_right.mp h.disjoint hvY
          simp only [u0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvX, ↓reduceIte, hvY, mul_zero,
            mul_one, zero_add]
          exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb_pos)
      exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn hu0_pos
        (adjMatrix_mulVec_biregular_pos h)

/-- Exact leading adjacency eigenvalue of an `(a, b)`-biregular finite simple graph on a nonempty
vertex set: `G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = Real.sqrt ((a : ℝ) * (b : ℝ))`. -/
theorem IsBiregularWith.adjEigenvalues_zero_eq_sqrt_mul [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = Real.sqrt ((a : ℝ) * (b : ℝ)) := by
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, h.adjSpectralRadius_eq_sqrt_mul]

/-- For any finite bipartite simple graph `G` on at least `3` vertices, the second largest
adjacency eigenvalue is nonnegative: `0 ≤ G.adjEigenvalues ⟨1, by omega⟩`. -/
theorem IsBipartite.adjEigenvalues_one_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) (hcard : 2 < Fintype.card V) :
    0 ≤ G.adjEigenvalues ⟨1, by omega⟩ := by
  have hrev_le : G.adjEigenvalues (Fin.rev ⟨1, by omega⟩) ≤ G.adjEigenvalues ⟨1, by omega⟩ :=
    G.adjEigenvalues_antitone (show (1 : ℕ) ≤ Fintype.card V - (1 + 1) by omega)
  rw [hG.adjEigenvalues_rev ⟨1, by omega⟩] at hrev_le
  linarith

end BiregularSpectralRadius

/-! ### 3. Biregular Expander Mixing Lemma -/

section BiregularExpanderMixing

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma inner_eigenvectorBasis_eq_zero_of_unique_eigenvalue {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (i₀ : Fin (Fintype.card V)) {μ : ℝ} {u x : V → ℝ}
    (hu_ne : u ≠ 0) (hu_eig : A *ᵥ u = μ • u) (hux : u ⬝ᵥ x = 0)
    (huniq : ∀ j : Fin (Fintype.card V), j ≠ i₀ → hA.eigenvalues₀ j ≠ μ) :
    (⇑(hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) i₀)) : V → ℝ) ⬝ᵥ x = 0 := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hA.eigenvectorBasis.reindex e.symm
  have hb_apply : ∀ j : Fin (Fintype.card V), b j = hA.eigenvectorBasis (e j) := fun j ↦ by
    simp [b, OrthonormalBasis.reindex_apply]
  have hA_symm : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hdot_zero : ∀ j : Fin (Fintype.card V), j ≠ i₀ → (⇑(b j) : V → ℝ) ⬝ᵥ u = 0 := by
    intro j hj
    have hmul_j : A *ᵥ (⇑(b j) : V → ℝ) = hA.eigenvalues₀ j • (⇑(b j) : V → ℝ) := by
      rw [hb_apply, hA.mulVec_eigenvectorBasis (e j), hA.eigenvalues_apply_equivOfCardEq]
    have h1 : (⇑(b j) : V → ℝ) ⬝ᵥ (A *ᵥ u) = μ * ((⇑(b j) : V → ℝ) ⬝ᵥ u) := by
      rw [hu_eig, dotProduct_smul, smul_eq_mul]
    have h2 : (⇑(b j) : V → ℝ) ⬝ᵥ (A *ᵥ u) = hA.eigenvalues₀ j * ((⇑(b j) : V → ℝ) ⬝ᵥ u) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_symm, hmul_j,
        smul_dotProduct, smul_eq_mul]
    have hdiff : (hA.eigenvalues₀ j - μ) * ((⇑(b j) : V → ℝ) ⬝ᵥ u) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (huniq j hj))
  let uE : EuclideanSpace ℝ V := WithLp.toLp 2 u
  have hinner_eq : ∀ j : Fin (Fintype.card V),
      @inner ℝ _ _ (b j) uE = (⇑(b j) : V → ℝ) ⬝ᵥ u := fun j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hu_repr : uE = ((⇑(b i₀) : V → ℝ) ⬝ᵥ u) • b i₀ := by
    have hsum := (b.sum_repr' uE).symm
    rw [Finset.sum_eq_single i₀] at hsum
    · simpa [hinner_eq i₀] using hsum
    · intro j _ hj
      rw [hinner_eq j, hdot_zero j hj, zero_smul]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hu_vec : u = ((⇑(b i₀) : V → ℝ) ⬝ᵥ u) • (⇑(b i₀) : V → ℝ) := by
    ext v
    exact congrFun (congrArg WithLp.ofLp hu_repr) v
  have hs_ne : (⇑(b i₀) : V → ℝ) ⬝ᵥ u ≠ 0 := by
    intro hs0
    apply hu_ne
    rw [hu_vec, hs0, zero_smul]
  have hprod : ((⇑(b i₀) : V → ℝ) ⬝ᵥ u) * ((⇑(b i₀) : V → ℝ) ⬝ᵥ x) = 0 := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← hu_vec]
    exact hux
  have hres := (mul_eq_zero.mp hprod).resolve_left hs_ne
  simpa [hb_apply] using hres

private lemma dotProduct_indicator_indicator (S T : Finset V) :
    (fun u : V ↦ if u ∈ S then (1 : ℝ) else 0) ⬝ᵥ
      (fun u : V ↦ if u ∈ T then (1 : ℝ) else 0) = ((S ∩ T).card : ℝ) := by
  simp only [dotProduct]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S ∩ T)]
  have h0 : ∑ u ∈ Finset.univ.filter (· ∉ S ∩ T),
      (if u ∈ S then (1 : ℝ) else 0) * (if u ∈ T then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      have hnot : u ∉ S ∩ T := (Finset.mem_filter.mp hu).2
      by_cases hS : u ∈ S
      · have hT : u ∉ T := fun hT ↦ hnot (Finset.mem_inter.mpr ⟨hS, hT⟩)
        simp [hS, hT]
      · simp [hS]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  obtain ⟨hS, hT⟩ := Finset.mem_inter.mp hu
  simp [hS, hT]

private lemma spectral_bilinear_expansion {A : Matrix V V ℝ} (hA : A.IsHermitian) (x y : V → ℝ) :
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    let c : Fin (Fintype.card V) → ℝ := fun i ↦ (⇑(hA.eigenvectorBasis (e i)) : V → ℝ) ⬝ᵥ x
    let d : Fin (Fintype.card V) → ℝ := fun i ↦ (⇑(hA.eigenvectorBasis (e i)) : V → ℝ) ⬝ᵥ y
    x ⬝ᵥ (A *ᵥ y) = ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i * c i * d i ∧
      x ⬝ᵥ x = ∑ i : Fin (Fintype.card V), c i ^ 2 ∧
      y ⬝ᵥ y = ∑ i : Fin (Fintype.card V), d i ^ 2 := by
  intro e c d
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hA.eigenvectorBasis.reindex e.symm
  have hb_apply : ∀ i : Fin (Fintype.card V), b i = hA.eigenvectorBasis (e i) := fun i ↦ by
    simp [b, OrthonormalBasis.reindex_apply]
  let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let yE : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hinner_x : ∀ i : Fin (Fintype.card V), @inner ℝ _ _ (b i) xE = c i := fun i ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hb_apply]
  have hinner_y : ∀ i : Fin (Fintype.card V), @inner ℝ _ _ (b i) yE = d i := fun i ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hb_apply]
  have hy_vec : y = ∑ i : Fin (Fintype.card V), d i • (⇑(b i) : V → ℝ) := by
    have hsum := (b.sum_repr' yE).symm
    ext v
    have hv := congrFun (congrArg WithLp.ofLp hsum) v
    simpa [yE, hinner_y, Finset.sum_apply] using hv
  have hAy : A *ᵥ y = ∑ i : Fin (Fintype.card V),
      (hA.eigenvalues₀ i * d i) • (⇑(b i) : V → ℝ) := by
    rw [hy_vec, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hb_apply, hA.mulVec_eigenvectorBasis (e i),
      hA.eigenvalues_apply_equivOfCardEq, smul_smul, mul_comm]
  have hbilin : x ⬝ᵥ (A *ᵥ y) = ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i * c i * d i := by
    rw [hAy, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, hb_apply]
    change hA.eigenvalues₀ i * d i * c i = hA.eigenvalues₀ i * c i * d i
    ring
  have hxx : x ⬝ᵥ x = ∑ i : Fin (Fintype.card V), c i ^ 2 := by
    have hparseval := b.sum_inner_mul_inner xE xE
    have hinner_self : @inner ℝ _ _ xE xE = x ⬝ᵥ x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hinner_self] at hparseval
    rw [← hparseval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← real_inner_comm xE (b i), hinner_x i, sq]
  have hyy : y ⬝ᵥ y = ∑ i : Fin (Fintype.card V), d i ^ 2 := by
    have hparseval := b.sum_inner_mul_inner yE yE
    have hinner_self : @inner ℝ _ _ yE yE = y ⬝ᵥ y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hinner_self] at hparseval
    rw [← hparseval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← real_inner_comm yE (b i), hinner_y i, sq]
  exact ⟨hbilin, hxx, hyy⟩

private lemma biregular_dotProduct_mulVec_sq_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b)
    (ha : 0 < a) (hb : 0 < b) (hcard4 : 4 ≤ Fintype.card V)
    {x y : V → ℝ}
    (hXx : (fun v ↦ if v ∈ X then (1 : ℝ) else 0) ⬝ᵥ x = 0)
    (hYx : (fun v ↦ if v ∈ Y then (1 : ℝ) else 0) ⬝ᵥ x = 0) :
    (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) ^ 2 ≤
      (G.adjEigenvalues ⟨1, by omega⟩) ^ 2 * (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hXne, _⟩ := h.nonempty_parts ha hb
  have hcard : 1 < Fintype.card V := by omega
  have hG_bip : G.IsBipartite := h.isBipartite
  let lam2 : ℝ := G.adjEigenvalues ⟨1, hcard⟩
  have hlam2_nonneg : 0 ≤ lam2 := hG_bip.adjEigenvalues_one_nonneg (by omega)
  have hrad : G.adjSpectralRadius = Real.sqrt ((a : ℝ) * (b : ℝ)) :=
    h.adjSpectralRadius_eq_sqrt_mul
  have hlam2_le : lam2 ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    rw [← hrad, G.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact G.adjEigenvalues_antitone (Nat.zero_le 1)
  let hH := G.isHermitian_adjMatrix_real
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let c : Fin (Fintype.card V) → ℝ := fun i ↦ (⇑(hH.eigenvectorBasis (e i)) : V → ℝ) ⬝ᵥ x
  let d : Fin (Fintype.card V) → ℝ := fun i ↦ (⇑(hH.eigenvectorBasis (e i)) : V → ℝ) ⬝ᵥ y
  obtain ⟨hbilin_spec, hxx_spec, hyy_spec⟩ := spectral_bilinear_expansion hH x y
  have hterm_le : ∀ i : Fin (Fintype.card V),
      |G.adjEigenvalues i * c i * d i| ≤ lam2 * (|c i| * |d i|) := by
    rcases eq_or_lt_of_le hlam2_le with hlam2_eq | hlam2_lt
    · intro i
      have habs : |G.adjEigenvalues i| ≤ lam2 := by
        rw [hlam2_eq, ← hrad]
        exact G.abs_adjEigenvalues_le_adjSpectralRadius i
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right habs (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · let indX : V → ℝ := fun v ↦ if v ∈ X then 1 else 0
      let indY : V → ℝ := fun v ↦ if v ∈ Y then 1 else 0
      let u0 : V → ℝ := (Real.sqrt (a : ℝ)) • indX + (Real.sqrt (b : ℝ)) • indY
      let u1 : V → ℝ := (Real.sqrt (a : ℝ)) • indX - (Real.sqrt (b : ℝ)) • indY
      have hu0_ne : u0 ≠ 0 := fun h0 ↦ by
        have hvX : hXne.choose ∈ X := hXne.choose_spec
        have hvY : hXne.choose ∉ Y := Finset.disjoint_left.mp h.disjoint hvX
        have h1 := congrFun h0 hXne.choose
        simp only [u0, indX, indY, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hvX, ↓reduceIte, hvY, mul_one, mul_zero, add_zero] at h1
        have hpos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha)
        linarith
      have hu1_ne : u1 ≠ 0 := fun h0 ↦ by
        have hvX : hXne.choose ∈ X := hXne.choose_spec
        have hvY : hXne.choose ∉ Y := Finset.disjoint_left.mp h.disjoint hvX
        have h1 := congrFun h0 hXne.choose
        simp only [u1, indX, indY, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hvX, ↓reduceIte, hvY, mul_one, mul_zero, sub_zero] at h1
        have hpos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha)
        linarith
      have hu0x : u0 ⬝ᵥ x = 0 := by
        dsimp only [u0]
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hXx, hYx]
        ring
      have hu1x : u1 ⬝ᵥ x = 0 := by
        dsimp only [u1]
        rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hXx, hYx]
        ring
      have hc0 : c ⟨0, Fintype.card_pos⟩ = 0 :=
        inner_eigenvectorBasis_eq_zero_of_unique_eigenvalue hH ⟨0, Fintype.card_pos⟩
          hu0_ne (adjMatrix_mulVec_biregular_pos h) hu0x fun j hj ↦ by
            have hj1 : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ j :=
              Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
            have hle : hH.eigenvalues₀ j ≤ lam2 := by
              rw [← adjEigenvalues_def]
              exact G.adjEigenvalues_antitone hj1
            exact ne_of_lt (hle.trans_lt hlam2_lt)
      have hclast : c (Fin.rev ⟨0, Fintype.card_pos⟩) = 0 :=
        inner_eigenvectorBasis_eq_zero_of_unique_eigenvalue hH (Fin.rev ⟨0, Fintype.card_pos⟩)
          hu1_ne (adjMatrix_mulVec_biregular_neg h) hu1x fun j hj ↦ by
            have hrev_ne : Fin.rev j ≠ ⟨0, Fintype.card_pos⟩ := fun hrev ↦
              hj (by simpa using congrArg Fin.rev hrev)
            have hle : G.adjEigenvalues (Fin.rev j) ≤ lam2 :=
              G.adjEigenvalues_antitone (show (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ Fin.rev j from
                Nat.pos_of_ne_zero (Fin.val_ne_of_ne hrev_ne))
            have hsym := hG_bip.adjEigenvalues_rev j
            rw [← adjEigenvalues_def]
            linarith
      intro i
      by_cases hi0 : i = ⟨0, Fintype.card_pos⟩
      · subst hi0; rw [hc0]; simp
      · by_cases hilast : i = Fin.rev ⟨0, Fintype.card_pos⟩
        · subst hilast; rw [hclast]; simp
        · have hi_ge1 : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ i :=
            Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
          have hrev_ne : Fin.rev i ≠ ⟨0, Fintype.card_pos⟩ := fun hrev ↦
            hilast (by simpa using congrArg Fin.rev hrev)
          have hrev_ge1 : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ Fin.rev i :=
            Nat.pos_of_ne_zero (Fin.val_ne_of_ne hrev_ne)
          have hupper : G.adjEigenvalues i ≤ lam2 := G.adjEigenvalues_antitone hi_ge1
          have hlower : -lam2 ≤ G.adjEigenvalues i := by
            have hle : G.adjEigenvalues (Fin.rev i) ≤ lam2 := G.adjEigenvalues_antitone hrev_ge1
            rw [hG_bip.adjEigenvalues_rev i] at hle
            linarith
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hlower, hupper⟩)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have habs_le : |x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)| ≤
      lam2 * ∑ i : Fin (Fintype.card V), |c i| * |d i| := by
    rw [hbilin_spec, Finset.mul_sum]
    calc
      |∑ i : Fin (Fintype.card V), hH.eigenvalues₀ i * c i * d i|
          ≤ ∑ i : Fin (Fintype.card V), |hH.eigenvalues₀ i * c i * d i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (Fintype.card V), lam2 * (|c i| * |d i|) :=
            Finset.sum_le_sum fun i _ ↦ by simpa only [← adjEigenvalues_def] using hterm_le i
  have hcs : (∑ i : Fin (Fintype.card V), |c i| * |d i|) ^ 2 ≤
      (∑ i : Fin (Fintype.card V), c i ^ 2) * (∑ i : Fin (Fintype.card V), d i ^ 2) := by
    simpa only [sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (Fintype.card V)))
        (fun i ↦ |c i|) (fun i ↦ |d i|)
  calc
    (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) ^ 2
        = |x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)| ^ 2 := (sq_abs _).symm
    _ ≤ (lam2 * ∑ i : Fin (Fintype.card V), |c i| * |d i|) ^ 2 := by gcongr
    _ = lam2 ^ 2 * (∑ i : Fin (Fintype.card V), |c i| * |d i|) ^ 2 := by ring
    _ ≤ lam2 ^ 2 * ((∑ i : Fin (Fintype.card V), c i ^ 2) *
          (∑ i : Fin (Fintype.card V), d i ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg lam2)
    _ = lam2 ^ 2 * (x ⬝ᵥ x) * (y ⬝ᵥ y) := by rw [hxx_spec, hyy_spec]; ring

omit [Fintype V] [DecidableEq V] in
private lemma one_sub_div_nonneg_of_subset {S X : Finset V} (hS : S ⊆ X) :
    0 ≤ 1 - (S.card : ℝ) / (X.card : ℝ) := by
  rcases Nat.eq_zero_or_pos X.card with hX0 | hXpos
  · obtain rfl : X = ∅ := Finset.card_eq_zero.mp hX0
    obtain rfl : S = ∅ := Finset.subset_empty.mp hS
    simp
  · have hXpos' : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXpos
    rw [sub_nonneg, div_le_one hXpos']
    exact Nat.cast_le.mpr (Finset.card_le_card hS)

/-- **Biregular Expander Mixing Lemma (squared form)**: for an `(a, b)`-biregular finite simple
graph `G` with bipartition `(X, Y)` on at least `2` vertices and second largest adjacency
eigenvalue `λ₂ = G.adjEigenvalues ⟨1, hcard⟩`, every pair of subsets `S ⊆ X` and `T ⊆ Y` satisfies
`(e(S, T) - √(ab) / √(|X||Y|) * |S| * |T|) ^ 2 ≤`
`λ₂ ^ 2 * |S| * |T| * (1 - |S|/|X|) * (1 - |T|/|Y|)`. -/
theorem IsBiregularWith.bipartite_expander_mixing_sq {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y S T : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b)
    (hcard : 1 < Fintype.card V) (hS : S ⊆ X) (hT : T ⊆ Y) :
    ((G.bipartiteEdgeCount S T : ℝ) -
        Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
          (S.card : ℝ) * (T.card : ℝ)) ^ 2 ≤
      (G.adjEigenvalues ⟨1, hcard⟩) ^ 2 * (S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / (X.card : ℝ)) * (1 - (T.card : ℝ) / (Y.card : ℝ)) := by
  have h1S : 0 ≤ 1 - (S.card : ℝ) / (X.card : ℝ) := one_sub_div_nonneg_of_subset hS
  have h1T : 0 ≤ 1 - (T.card : ℝ) / (Y.card : ℝ) := one_sub_div_nonneg_of_subset hT
  have hRHS_nn : 0 ≤ (G.adjEigenvalues ⟨1, hcard⟩) ^ 2 * (S.card : ℝ) * (T.card : ℝ) *
      (1 - (S.card : ℝ) / (X.card : ℝ)) * (1 - (T.card : ℝ) / (Y.card : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) h1S) h1T
  by_cases ha0 : a = 0
  · have hbot : G = ⊥ := eq_bot_of_left_eq_zero h ha0
    have hedge0 : G.bipartiteEdgeCount S T = 0 := by
      rw [bipartiteEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _; simp [hbot]
    rw [hedge0, ha0]
    simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, zero_div, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact hRHS_nn
  · by_cases hb0 : b = 0
    · have hbot : G = ⊥ := eq_bot_of_right_eq_zero h hb0
      have hedge0 : G.bipartiteEdgeCount S T = 0 := by
        rw [bipartiteEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _; simp [hbot]
      rw [hedge0, hb0]
      simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_div, zero_mul, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact hRHS_nn
    · have ha : 0 < a := Nat.pos_of_ne_zero ha0
      have hb : 0 < b := Nat.pos_of_ne_zero hb0
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨hXne, hYne⟩ := h.nonempty_parts ha hb
      have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
      have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hYne.card_pos
      have hXne0 : (X.card : ℝ) ≠ 0 := hXpos.ne'
      have hYne0 : (Y.card : ℝ) ≠ 0 := hYpos.ne'
      have hmul : (a : ℝ) * (X.card : ℝ) = (b : ℝ) * (Y.card : ℝ) := by
        exact_mod_cast h.mul_card_eq_mul_card
      have hsqrt_eq :
          Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) =
            (a : ℝ) / (Y.card : ℝ) := by
        have hsq : ((a : ℝ) * (b : ℝ)) / ((X.card : ℝ) * (Y.card : ℝ)) =
            ((a : ℝ) / (Y.card : ℝ)) ^ 2 := by
          field_simp
          nlinarith [hmul]
        rw [← Real.sqrt_div (by positivity), hsq, Real.sqrt_sq (by positivity)]
      let α : ℝ := (S.card : ℝ) / (X.card : ℝ)
      let β : ℝ := (T.card : ℝ) / (Y.card : ℝ)
      let indS : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
      let indX : V → ℝ := fun v ↦ if v ∈ X then 1 else 0
      let indT : V → ℝ := fun v ↦ if v ∈ T then 1 else 0
      let indY : V → ℝ := fun v ↦ if v ∈ Y then 1 else 0
      let x : V → ℝ := indS - α • indX
      let y : V → ℝ := indT - β • indY
      have hbilin_val : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) =
          (G.bipartiteEdgeCount S T : ℝ) -
            Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
              (S.card : ℝ) * (T.card : ℝ) := by
        have heSY : (G.bipartiteEdgeCount S Y : ℝ) = (a : ℝ) * (S.card : ℝ) := by
          exact_mod_cast h.bipartiteEdgeCount_subset_right hS
        have heXT : (G.bipartiteEdgeCount X T : ℝ) = (b : ℝ) * (T.card : ℝ) := by
          exact_mod_cast h.bipartiteEdgeCount_left_subset hT
        have heXY : (G.bipartiteEdgeCount X Y : ℝ) = (a : ℝ) * (X.card : ℝ) := by
          exact_mod_cast h.bipartiteEdgeCount_subset_right Finset.Subset.rfl
        dsimp only [x, y]
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        dsimp only [indS, indX, indT, indY]
        rw [← G.bipartiteEdgeCount_eq_sum_indicator S T,
          ← G.bipartiteEdgeCount_eq_sum_indicator S Y,
          ← G.bipartiteEdgeCount_eq_sum_indicator X T,
          ← G.bipartiteEdgeCount_eq_sum_indicator X Y,
          heSY, heXT, heXY, hsqrt_eq]
        dsimp only [α, β]
        field_simp
        linear_combination ((S.card : ℝ) * (T.card : ℝ)) * hmul
      have hxx_val : x ⬝ᵥ x = (S.card : ℝ) * (1 - (S.card : ℝ) / (X.card : ℝ)) := by
        dsimp only [x]
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        dsimp only [indS, indX]
        rw [dotProduct_indicator_indicator S S, dotProduct_indicator_indicator S X,
          dotProduct_indicator_indicator X S, dotProduct_indicator_indicator X X,
          Finset.inter_self, Finset.inter_self, Finset.inter_eq_left.mpr hS,
          Finset.inter_eq_right.mpr hS]
        dsimp only [α]
        field_simp
        ring
      have hyy_val : y ⬝ᵥ y = (T.card : ℝ) * (1 - (T.card : ℝ) / (Y.card : ℝ)) := by
        dsimp only [y]
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        dsimp only [indT, indY]
        rw [dotProduct_indicator_indicator T T, dotProduct_indicator_indicator T Y,
          dotProduct_indicator_indicator Y T, dotProduct_indicator_indicator Y Y,
          Finset.inter_self, Finset.inter_self, Finset.inter_eq_left.mpr hT,
          Finset.inter_eq_right.mpr hT]
        dsimp only [β]
        field_simp
        ring
      by_cases hX1 : X.card = 1
      · have hx0 : x = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hX1 ▸ Finset.card_le_card hS) with h0 | h1
          · obtain rfl : S = ∅ := Finset.card_eq_zero.mp h0
            ext v; simp [x, α, indS, indX]
          · obtain rfl : S = X := Finset.eq_of_subset_of_card_le hS (by omega)
            ext v; simp [x, α, indS, indX, hX1]
        have hLHS0 : (G.bipartiteEdgeCount S T : ℝ) -
            Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
              (S.card : ℝ) * (T.card : ℝ) = 0 := by
          rw [← hbilin_val, hx0, zero_dotProduct]
        rw [hLHS0, zero_pow two_ne_zero]
        exact hRHS_nn
      · by_cases hY1 : Y.card = 1
        · have hy0 : y = 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hY1 ▸ Finset.card_le_card hT) with
                h0 | h1
            · obtain rfl : T = ∅ := Finset.card_eq_zero.mp h0
              ext v; simp [y, β, indT, indY]
            · obtain rfl : T = Y := Finset.eq_of_subset_of_card_le hT (by omega)
              ext v; simp [y, β, indT, indY, hY1]
          have hLHS0 : (G.bipartiteEdgeCount S T : ℝ) -
              Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
                (S.card : ℝ) * (T.card : ℝ) = 0 := by
            rw [← hbilin_val, hy0, Matrix.mulVec_zero, dotProduct_zero]
          rw [hLHS0, zero_pow two_ne_zero]
          exact hRHS_nn
        · have hcardV : Fintype.card V = X.card + Y.card := by
            rw [← Finset.card_univ, ← h.union_eq_univ, Finset.card_union_of_disjoint h.disjoint]
          have hcard4 : 4 ≤ Fintype.card V := by
            have := hXne.card_pos
            have := hYne.card_pos
            omega
          have hXx : indX ⬝ᵥ x = 0 := by
            dsimp only [x]
            rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
            dsimp only [indS, indX]
            rw [dotProduct_indicator_indicator X S, dotProduct_indicator_indicator X X,
              Finset.inter_eq_right.mpr hS, Finset.inter_self]
            dsimp only [α]
            field_simp
            ring
          have hYx : indY ⬝ᵥ x = 0 := by
            dsimp only [x]
            rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
            dsimp only [indS, indX, indY]
            rw [dotProduct_indicator_indicator Y S, dotProduct_indicator_indicator Y X,
              Finset.disjoint_iff_inter_eq_empty.mp (h.disjoint.symm.mono_right hS),
              Finset.disjoint_iff_inter_eq_empty.mp h.disjoint.symm]
            simp
          have hsq_le := biregular_dotProduct_mulVec_sq_le h ha hb hcard4 hXx hYx (y := y)
          rw [hbilin_val, hxx_val, hyy_val] at hsq_le
          calc
            ((G.bipartiteEdgeCount S T : ℝ) -
                Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
                  (S.card : ℝ) * (T.card : ℝ)) ^ 2
                ≤ (G.adjEigenvalues ⟨1, by omega⟩) ^ 2 *
                    ((S.card : ℝ) * (1 - (S.card : ℝ) / (X.card : ℝ))) *
                    ((T.card : ℝ) * (1 - (T.card : ℝ) / (Y.card : ℝ))) := hsq_le
            _ = (G.adjEigenvalues ⟨1, hcard⟩) ^ 2 * (S.card : ℝ) * (T.card : ℝ) *
                  (1 - (S.card : ℝ) / (X.card : ℝ)) * (1 - (T.card : ℝ) / (Y.card : ℝ)) := by
                  ring

/-- **Biregular Expander Mixing Lemma (absolute-value form)**: for an `(a, b)`-biregular finite
simple graph `G` with bipartition `(X, Y)` on at least `3` vertices and second largest adjacency
eigenvalue `λ₂ = G.adjEigenvalues ⟨1, _⟩ ≥ 0`, every pair of subsets `S ⊆ X` and `T ⊆ Y` satisfies
`|e(S, T) - √(ab) / √(|X||Y|) * |S| * |T|| ≤ λ₂ * √(|S| * |T| * (1 - |S|/|X|) * (1 - |T|/|Y|))`.
-/
theorem IsBiregularWith.bipartite_expander_mixing {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y S T : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b)
    (hcard : 3 ≤ Fintype.card V) (hS : S ⊆ X) (hT : T ⊆ Y) :
    |(G.bipartiteEdgeCount S T : ℝ) -
        Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
          (S.card : ℝ) * (T.card : ℝ)| ≤
      G.adjEigenvalues ⟨1, by omega⟩ *
        Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
          (1 - (S.card : ℝ) / (X.card : ℝ)) * (1 - (T.card : ℝ) / (Y.card : ℝ))) := by
  have h1S : 0 ≤ 1 - (S.card : ℝ) / (X.card : ℝ) := one_sub_div_nonneg_of_subset hS
  have h1T : 0 ≤ 1 - (T.card : ℝ) / (Y.card : ℝ) := one_sub_div_nonneg_of_subset hT
  have hrad_nn : 0 ≤ (S.card : ℝ) * (T.card : ℝ) *
      (1 - (S.card : ℝ) / (X.card : ℝ)) * (1 - (T.card : ℝ) / (Y.card : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h1S) h1T
  have hlam2_nn : 0 ≤ G.adjEigenvalues ⟨1, by omega⟩ :=
    h.isBipartite.adjEigenvalues_one_nonneg (by omega)
  have hsq := h.bipartite_expander_mixing_sq (by omega : 1 < Fintype.card V) hS hT
  have hsq' : ((G.bipartiteEdgeCount S T : ℝ) -
      Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        (S.card : ℝ) * (T.card : ℝ)) ^ 2 ≤
      (G.adjEigenvalues ⟨1, by omega⟩ *
        Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
          (1 - (S.card : ℝ) / (X.card : ℝ)) * (1 - (T.card : ℝ) / (Y.card : ℝ)))) ^ 2 := by
    calc
      ((G.bipartiteEdgeCount S T : ℝ) -
          Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
            (S.card : ℝ) * (T.card : ℝ)) ^ 2
          ≤ (G.adjEigenvalues ⟨1, by omega⟩) ^ 2 * (S.card : ℝ) * (T.card : ℝ) *
              (1 - (S.card : ℝ) / (X.card : ℝ)) * (1 - (T.card : ℝ) / (Y.card : ℝ)) := hsq
      _ = (G.adjEigenvalues ⟨1, by omega⟩) ^ 2 *
            ((S.card : ℝ) * (T.card : ℝ) *
              (1 - (S.card : ℝ) / (X.card : ℝ)) * (1 - (T.card : ℝ) / (Y.card : ℝ))) := by ring
      _ = (G.adjEigenvalues ⟨1, by omega⟩) ^ 2 *
            (Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
              (1 - (S.card : ℝ) / (X.card : ℝ)) * (1 - (T.card : ℝ) / (Y.card : ℝ)))) ^ 2 := by
            rw [Real.sq_sqrt hrad_nn]
      _ = (G.adjEigenvalues ⟨1, by omega⟩ *
            Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
              (1 - (S.card : ℝ) / (X.card : ℝ)) * (1 - (T.card : ℝ) / (Y.card : ℝ)))) ^ 2 := by
            ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq' (mul_nonneg hlam2_nn (Real.sqrt_nonneg _)))

end BiregularExpanderMixing

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- The complete bipartite graph `completeBipartiteGraph (Fin a) (Fin b)` is `(b, a)`-biregular
with canonical bipartition `(Finset.univ.map inl, Finset.univ.map inr)`. -/
theorem isBiregularWith_completeBipartiteGraph (a b : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    (completeBipartiteGraph (Fin a) (Fin b)).IsBiregularWith
      (Finset.univ.map Function.Embedding.inl)
      (Finset.univ.map Function.Embedding.inr) b a where
  disjoint := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hxL hxR
    obtain ⟨_, rfl⟩ := hxL
    obtain ⟨_, hr⟩ := hxR
    exact Sum.inr_ne_inl hr
  union_eq_univ := by
    ext (i | j) <;> simp
  indep_left := by
    intro u hu v hv
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply] at hu hv
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    simp
  indep_right := by
    intro u hu v hv
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inr_apply] at hu hv
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    simp
  degree_left := by
    intro u hu
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply] at hu
    obtain ⟨i, rfl⟩ := hu
    exact degree_completeBipartiteGraph_inl a b i
  degree_right := by
    intro v hv
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inr_apply] at hv
    obtain ⟨j, rfl⟩ := hv
    exact degree_completeBipartiteGraph_inr a b j

/-- For `0 < a` and any `b : ℕ`, the leading real adjacency eigenvalue of `K_{a, b}` equals
`√(a * b)`. -/
theorem adjEigenvalues_zero_completeBipartiteGraph {a b : ℕ} (ha : 0 < a)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    (completeBipartiteGraph (Fin a) (Fin b)).adjEigenvalues ⟨0, by simp [ha]⟩ =
      Real.sqrt ((a : ℝ) * (b : ℝ)) := by
  have : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inl ⟨0, ha⟩⟩
  rw [(isBiregularWith_completeBipartiteGraph a b).adjEigenvalues_zero_eq_sqrt_mul, mul_comm]

/-- Non-regular `[Nontrivial]` biregular witness on `K_{2, 3}` (`(⊤ : SimpleGraph Bool).comap
Sum.isLeft` on `Fin 2 ⊕ Fin 3`): `G` is `(3, 2)`-biregular, has `λ₁(K_{2, 3}) = 0`, and
achieves equality `0 = 0` in the biregular expander mixing inequality for all subsets `S, T`. -/
theorem bipartite_expander_mixing_completeBipartiteGraph_eq
    (S : Finset (Fin 2)) (T : Finset (Fin 3)) :
    let G := (⊤ : SimpleGraph Bool).comap (Sum.isLeft : Fin 2 ⊕ Fin 3 → Bool)
    let X : Finset (Fin 2 ⊕ Fin 3) := Finset.univ.map Function.Embedding.inl
    let Y : Finset (Fin 2 ⊕ Fin 3) := Finset.univ.map Function.Embedding.inr
    let Sf : Finset (Fin 2 ⊕ Fin 3) := S.map Function.Embedding.inl
    let Tf : Finset (Fin 2 ⊕ Fin 3) := T.map Function.Embedding.inr
    G.IsBiregularWith X Y 3 2 ∧
      G.adjEigenvalues ⟨1, by decide⟩ = 0 ∧
      ((G.bipartiteEdgeCount Sf Tf : ℝ) -
          Real.sqrt ((3 : ℝ) * (2 : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
            (Sf.card : ℝ) * (Tf.card : ℝ)) ^ 2 =
        (G.adjEigenvalues ⟨1, by decide⟩) ^ 2 * (Sf.card : ℝ) * (Tf.card : ℝ) *
          (1 - (Sf.card : ℝ) / (X.card : ℝ)) * (1 - (Tf.card : ℝ) / (Y.card : ℝ)) := by
  intro G X Y Sf Tf
  have hG_bireg : G.IsBiregularWith X Y 3 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxL hxR
      simp only [X, Y, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hxL hxR
      obtain ⟨_, rfl⟩ := hxL
      obtain ⟨_, hr⟩ := hxR
      exact Sum.inr_ne_inl hr
    · ext (i | j) <;> simp [X, Y]
    · intro u hu v hv
      simp only [X, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.inl_apply] at hu hv
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      simp [G]
    · intro u hu v hv
      simp only [Y, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.inr_apply] at hu hv
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      simp [G]
    · intro u hu
      simp only [X, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply] at hu
      obtain ⟨i, rfl⟩ := hu
      fin_cases i <;> decide
    · intro v hv
      simp only [Y, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inr_apply] at hv
      obtain ⟨j, rfl⟩ := hv
      fin_cases j <;> decide
  have hlam1_nonneg : 0 ≤ G.adjEigenvalues ⟨1, by decide⟩ :=
    hG_bireg.isBipartite.adjEigenvalues_one_nonneg (by decide)
  have hrank : (G.adjMatrix ℝ).rank ≤ 2 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    let L : Matrix (Fin 2 ⊕ Fin 3) (Fin 2) ℝ := Matrix.of fun u k ↦
      match u with
      | Sum.inl _ => if k = 0 then 1 else 0
      | Sum.inr _ => if k = 1 then 1 else 0
    let R : Matrix (Fin 2) (Fin 2 ⊕ Fin 3) ℝ := Matrix.of fun k v ↦
      match v with
      | Sum.inl _ => if k = 1 then 1 else 0
      | Sum.inr _ => if k = 0 then 1 else 0
    refine ⟨L, R, ?_⟩
    ext (i | j) (i' | j') <;>
      simp [G, L, R, Matrix.mul_apply, adjMatrix_apply]
  have hlam0 : G.adjEigenvalues ⟨0, by decide⟩ = Real.sqrt 6 := by
    simpa [show (3 : ℝ) * 2 = 6 by norm_num] using hG_bireg.adjEigenvalues_zero_eq_sqrt_mul
  have hlam4 : G.adjEigenvalues ⟨4, by decide⟩ = -Real.sqrt 6 := by
    have hrev := hG_bireg.isBipartite.adjEigenvalues_rev ⟨0, by decide⟩
    have h4 : Fin.rev (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2 ⊕ Fin 3))) = ⟨4, by decide⟩ := by
      decide
    rw [h4] at hrev
    rw [hrev, hlam0]
  have hlam1 : G.adjEigenvalues ⟨1, by decide⟩ = 0 := by
    by_contra hne
    have hpos : 0 < G.adjEigenvalues ⟨1, by decide⟩ := lt_of_le_of_ne hlam1_nonneg (Ne.symm hne)
    have hlam3 : G.adjEigenvalues ⟨3, by decide⟩ = -G.adjEigenvalues ⟨1, by decide⟩ := by
      have hrev := hG_bireg.isBipartite.adjEigenvalues_rev ⟨1, by decide⟩
      have h3 : Fin.rev (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2 ⊕ Fin 3))) = ⟨3, by decide⟩ := by
        decide
      rw [h3] at hrev
      exact hrev
    let S4 : Finset (Fin (Fintype.card (Fin 2 ⊕ Fin 3))) :=
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
    have hS4_card : S4.card = 4 := by decide
    have hsub : S4 ⊆ Finset.univ.filter fun i : Fin (Fintype.card (Fin 2 ⊕ Fin 3)) ↦
        G.adjEigenvalues i ≠ 0 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · rw [hlam0]; positivity
      · exact hpos.ne'
      · rw [hlam3]; linarith
      · rw [hlam4]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)]
    have hcard_le : 4 ≤ Fintype.card {i : Fin (Fintype.card (Fin 2 ⊕ Fin 3)) //
        G.adjEigenvalues i ≠ 0} := by
      rw [Fintype.card_subtype, ← hS4_card]
      exact Finset.card_le_card hsub
    have hrank_eq := G.isHermitian_adjMatrix_real.rank_eq_card_non_zero_eigenvalues₀
    simp only [← adjEigenvalues_def] at hrank_eq
    omega
  have hcount : G.bipartiteEdgeCount Sf Tf = S.card * T.card := by
    rw [bipartiteEdgeCount_map_inl_inr]
    have hfilt : ((S ×ˢ T).filter fun p ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2)) = S ×ˢ T := by
      ext p
      simp [G]
    rw [hfilt, Finset.card_product]
  have hXcard : X.card = 2 := by simp [X]
  have hYcard : Y.card = 3 := by simp [Y]
  have hSfcard : Sf.card = S.card := Finset.card_map _
  have hTfcard : Tf.card = T.card := Finset.card_map _
  refine ⟨hG_bireg, hlam1, ?_⟩
  rw [hcount, hXcard, hYcard, hSfcard, hTfcard, hlam1]
  have hsqrt : Real.sqrt ((3 : ℝ) * (2 : ℝ)) / Real.sqrt ((2 : ℝ) * (3 : ℝ)) = 1 := by
    rw [mul_comm (2 : ℝ) (3 : ℝ)]
    exact div_self (Real.sqrt_ne_zero'.mpr (by norm_num))
  push_cast
  rw [hsqrt]
  simp

/-- Sharp positive equality witness in `IsBiregularWith.bipartite_expander_mixing_sq` on
`K₂ ⊔ K₂ = bipartiteMatchingGraph (Fin 2)` with `S = {Sum.inl 0}` and `T = {Sum.inr 0}`:
both sides equal `1 / 4`. -/
theorem bipartite_expander_mixing_bipartiteMatchingGraph_biregular :
    let G := bipartiteMatchingGraph (Fin 2)
    let X : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.map Function.Embedding.inl
    let Y : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.map Function.Embedding.inr
    let S : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0}
    let T : Finset (Fin 2 ⊕ Fin 2) := {Sum.inr 0}
    G.IsBiregularWith X Y 1 1 ∧ S ⊆ X ∧ T ⊆ Y ∧
      ((G.bipartiteEdgeCount S T : ℝ) -
          Real.sqrt ((1 : ℝ) * (1 : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
            (S.card : ℝ) * (T.card : ℝ)) ^ 2 = 1 / 4 ∧
      (G.adjEigenvalues ⟨1, by decide⟩) ^ 2 * (S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / (X.card : ℝ)) * (1 - (T.card : ℝ) / (Y.card : ℝ)) = 1 / 4 := by
  intro G X Y S T
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    simp only [X, Y, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hxL hxR
    obtain ⟨_, rfl⟩ := hxL
    obtain ⟨_, hr⟩ := hxR
    exact Sum.inr_ne_inl hr
  have hunion : X ∪ Y = Finset.univ := by
    ext (i | j) <;> simp [X, Y]
  have hX : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := by
    intro u hu v hv
    simp only [X, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply] at hu hv
    obtain ⟨_, rfl⟩ := hu
    obtain ⟨_, rfl⟩ := hv
    exact id
  have hY : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v := by
    intro u hu v hv
    simp only [Y, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inr_apply] at hu hv
    obtain ⟨_, rfl⟩ := hu
    obtain ⟨_, rfl⟩ := hv
    exact id
  have hG_bireg : G.IsBiregularWith X Y 1 1 :=
    isRegularOfDegree_bipartiteMatchingGraph_fin_two.isBiregularWith hdisj hunion hX hY
  have hS : S ⊆ X := by
    intro x hx
    simp only [S, Finset.mem_singleton] at hx
    subst hx
    simp [X]
  have hT : T ⊆ Y := by
    intro y hy
    simp only [T, Finset.mem_singleton] at hy
    subst hy
    simp [Y]
  have hcount : G.bipartiteEdgeCount S T = 1 := by decide
  have hXcard : X.card = 2 := by simp [X]
  have hYcard : Y.card = 2 := by simp [Y]
  have hScard : S.card = 1 := by simp [S]
  have hTcard : T.card = 1 := by simp [T]
  refine ⟨hG_bireg, hS, hT, ?_, ?_⟩
  · rw [hcount, hXcard, hYcard, hScard, hTcard]
    have hsqrt4 : Real.sqrt (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 2 := by
      rw [show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]
    norm_num
  · rw [adjEigenvalues_one_bipartiteMatchingGraph_fin_two, hXcard, hYcard, hScard, hTcard]
    norm_num

end Witnesses

end SimpleGraph
