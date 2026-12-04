/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Kochen–Specker Graphs, Orthogonal Embeddability, and Lower Bounds

Graph-theoretic and inner-product framework for Kochen–Specker systems over any real or complex
scalar field `𝕜` (`[RCLike 𝕜]`), following Kochen–Specker (1967), Arends–Ouaknine–Wampler (2011),
and Uijlen–Westerbaan (2016):

1. Orthogonality graphs (`PaperLib.SimpleGraph.orthogonalityGraphVec`) and unit vector systems
   (`PaperLib.SimpleGraph.IsUnitVectorSystem`).
2. Dimension-`d` Kochen–Specker colorings (`PaperLib.SimpleGraph.IsKSColoring`,
   `PaperLib.SimpleGraph.IsKSColorable`), `010`-colorings (`PaperLib.SimpleGraph.Is010Coloring`,
   `PaperLib.SimpleGraph.Is010Colorable`) as the `d = 3` specialization, functorial pullback,
   `PaperLib.SimpleGraph.IsVectorSystemKSColorable`,
   `PaperLib.SimpleGraph.IsVectorSystem010Colorable`, and `PaperLib.SimpleGraph.IsKSVectorSystem`.
3. Orthogonal embeddability (`PaperLib.SimpleGraph.IsOrthogonallyEmbeddable`), scaling equivalence
   `isOrthogonallyEmbeddable_iff_nonzero`, realization via `orthogonalityGraphVec`, and
   `PaperLib.SimpleGraph.IsKSGraph` cardinality equivalences.
4. Minimal KS graphs (`PaperLib.SimpleGraph.IsMinimalKSGraph`: `d`-cliques and `d ≤ degree`,
   specializing in `d = 3` to triangles and `3 ≤ degree`) and minimal orthogonally unembeddable
   graphs (`PaperLib.SimpleGraph.IsMinimalUnembeddable`).
5. Dimension-`3` $C_4$-freeness (`IsOrthogonallyEmbeddable.squarefree`), minimality of
   `cycleGraph 4`, `IsMinimalUnembeddable.two_le_degree`, and the unconditional `8`-vertex lower
   bound (`eight_le_card_of_isKSGraph`, `eight_le_card_of_isKSVectorSystem`).
-/

public section

open InnerProductSpace
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Orthogonality Graphs and Unit Vector Systems -/

section OrthogonalityGraphVec

/-- The orthogonality graph of a vector family `f : V → EuclideanSpace 𝕜 (Fin d)`: distinct
vertices `u ≠ v` are adjacent if and only if `⟪f u, f v⟫_𝕜 = 0`. -/
def orthogonalityGraphVec (𝕜 : Type*) [RCLike 𝕜] {V : Type*} {d : ℕ}
    (f : V → EuclideanSpace 𝕜 (Fin d)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ⟪f u, f v⟫_𝕜 = 0
  symm.symm _ _ h := ⟨h.1.symm, inner_eq_zero_symm.mp h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of the adjacency relation of
`PaperLib.SimpleGraph.orthogonalityGraphVec`. -/
theorem orthogonalityGraphVec_def (𝕜 : Type*) [RCLike 𝕜] {V : Type*} {d : ℕ}
    (f : V → EuclideanSpace 𝕜 (Fin d)) :
    (orthogonalityGraphVec 𝕜 f).Adj = fun u v ↦ u ≠ v ∧ ⟪f u, f v⟫_𝕜 = 0 := by rfl

/-- Logical characterization of adjacency in `PaperLib.SimpleGraph.orthogonalityGraphVec`. -/
@[simp, grind =]
theorem orthogonalityGraphVec_adj {𝕜 : Type*} [RCLike 𝕜] {V : Type*} {d : ℕ}
    (f : V → EuclideanSpace 𝕜 (Fin d)) {u v : V} :
    (orthogonalityGraphVec 𝕜 f).Adj u v ↔ u ≠ v ∧ ⟪f u, f v⟫_𝕜 = 0 := Iff.rfl

/-- A finite set `S` of vectors in `EuclideanSpace 𝕜 (Fin d)` is a **unit vector system** if
every vector in `S` has unit norm and any two distinct vectors in `S` are linearly independent over
`𝕜`. -/
def IsUnitVectorSystem (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}
    (S : Finset (EuclideanSpace 𝕜 (Fin d))) : Prop :=
  (∀ v ∈ S, ‖v‖ = 1) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → LinearIndependent 𝕜 ![u, v]

/-- Characterization of `PaperLib.SimpleGraph.IsUnitVectorSystem`. -/
theorem isUnitVectorSystem_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {S : Finset (EuclideanSpace 𝕜 (Fin d))} :
    IsUnitVectorSystem 𝕜 S ↔
      (∀ v ∈ S, ‖v‖ = 1) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → LinearIndependent 𝕜 ![u, v] := Iff.rfl

end OrthogonalityGraphVec

/-! ### 2. `d`-Dimensional KS Colorings, `010`-Colorings, and Vector Systems -/

section ColoringKS

/-- A Boolean vertex coloring `c : V → Bool` is a **dimension-`d` Kochen–Specker coloring**
(`d`-KS coloring) of `G` if no two adjacent vertices both receive `true` (`1`) and no `d`-clique
receives `false` (`0`) on all `d` vertices. -/
def IsKSColoring {V : Type*} (d : ℕ) (G : SimpleGraph V) (c : V → Bool) : Prop :=
  (∀ u v, G.Adj u v → ¬ (c u = true ∧ c v = true)) ∧
    ∀ s : Finset V, G.IsNClique d s → ¬ ∀ v ∈ s, c v = false

/-- Characterization of `PaperLib.SimpleGraph.IsKSColoring`. -/
theorem isKSColoring_iff {V : Type*} {d : ℕ} {G : SimpleGraph V} {c : V → Bool} :
    IsKSColoring d G c ↔
      (∀ u v, G.Adj u v → ¬ (c u = true ∧ c v = true)) ∧
        ∀ s : Finset V, G.IsNClique d s → ¬ ∀ v ∈ s, c v = false := Iff.rfl

private lemma isNClique_image_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq W] (f : G →g H) {d : ℕ} {s : Finset V} (hs : G.IsNClique d s) :
    H.IsNClique d (s.image f) := by
  rw [isNClique_iff] at hs ⊢
  refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    exact f.map_adj (hs.1 hu hv fun huv ↦ hxy (congrArg f huv))
  · rw [Finset.card_image_of_injOn fun u hu v hv huv ↦ by
      by_contra hne
      exact H.ne_of_adj (f.map_adj (hs.1 hu hv hne)) huv, hs.2]

/-- Pulling back a `d`-KS coloring along a graph homomorphism yields a `d`-KS coloring. -/
theorem IsKSColoring.comp_hom {V W : Type*} {d : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {c : W → Bool} (hc : IsKSColoring d H c) : IsKSColoring d G (c ∘ f) := by
  classical
  refine ⟨fun u v huv ↦ hc.1 (f u) (f v) (f.map_adj huv), fun s hs hfalse ↦ ?_⟩
  refine hc.2 (s.image f) (isNClique_image_hom f hs) fun w hw ↦ ?_
  rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
  exact hfalse v hv

/-- A simple graph `G` is **`d`-KS colorable** if it admits a `d`-KS coloring `c : V → Bool`. -/
def IsKSColorable {V : Type*} (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, IsKSColoring d G c

/-- Characterization of `PaperLib.SimpleGraph.IsKSColorable`. -/
theorem isKSColorable_iff {V : Type*} {d : ℕ} {G : SimpleGraph V} :
    IsKSColorable d G ↔ ∃ c : V → Bool, IsKSColoring d G c := Iff.rfl

/-- `d`-KS colorability is contravariant along graph homomorphisms. -/
theorem IsKSColorable.of_hom {V W : Type*} {d : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hH : IsKSColorable d H) : IsKSColorable d G :=
  let ⟨c, hc⟩ := hH; ⟨c ∘ f, hc.comp_hom f⟩

/-- Graph isomorphisms preserve `d`-KS colorability. -/
theorem Iso.isKSColorable_iff {V W : Type*} {d : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsKSColorable d G ↔ IsKSColorable d H :=
  ⟨fun h ↦ IsKSColorable.of_hom e.symm.toHom h, fun h ↦ IsKSColorable.of_hom e.toHom h⟩

/-- Every `K_d`-free graph is `d`-KS colorable via the constant `false` coloring. -/
theorem isKSColorable_of_cliqueFree {V : Type*} {d : ℕ} {G : SimpleGraph V}
    (hG : G.CliqueFree d) : IsKSColorable d G :=
  ⟨fun _ ↦ false, fun _ _ _ h ↦ Bool.false_ne_true h.1, fun _ hs _ ↦ hs.not_cliqueFree hG⟩

/-- For every `d ≥ 1`, the complete graph `K_d` is `d`-KS colorable by coloring a single vertex
`true` and all remaining vertices `false`. -/
theorem isKSColorable_top_fin {d : ℕ} (hd : 0 < d) :
    IsKSColorable d (⊤ : SimpleGraph (Fin d)) := by
  refine ⟨fun i ↦ decide (i.val = 0), fun u v huv h ↦ ?_, fun s hs hfalse ↦ ?_⟩
  · simp only [decide_eq_true_eq] at h
    exact huv (Fin.ext (h.1.trans h.2.symm))
  · have hsub : Finset.univ ⊆ s := by
      have hle : (Finset.univ : Finset (Fin d)).card ≤ s.card := by
        rw [Finset.card_fin, hs.card_eq]
      exact Finset.eq_univ_of_card s (by rw [hs.card_eq, Fintype.card_fin]) ▸ Finset.Subset.rfl
    have h0 := hfalse ⟨0, hd⟩ (hsub (Finset.mem_univ _))
    simp at h0

/-- A Boolean vertex coloring `c : V → Bool` is a **`010`-coloring** of `G` if it is a
`3`-dimensional KS coloring: no two adjacent vertices both receive `true` (`1`) and no triangle
receives `false` (`0`) on all three vertices. -/
def Is010Coloring {V : Type*} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  IsKSColoring 3 G c

/-- Characterization of `PaperLib.SimpleGraph.Is010Coloring` in terms of edges and triangles. -/
theorem is010Coloring_iff {V : Type*} {G : SimpleGraph V} {c : V → Bool} :
    Is010Coloring G c ↔
      (∀ u v, G.Adj u v → ¬ (c u = true ∧ c v = true)) ∧
        ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
          ¬ (c u = false ∧ c v = false ∧ c w = false) := by
  classical
  refine ⟨fun hc ↦ ⟨hc.1, fun u v w huv huw hvw ⟨hu, hv, hw⟩ ↦
    hc.2 {u, v, w} (is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩) fun x hx ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun s hs hfalse ↦ ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · obtain ⟨u, v, w, -, -, -, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
    obtain ⟨huv, huw, hvw⟩ := is3Clique_triple_iff.mp hs
    exact h2 u v w huv huw hvw
      ⟨hfalse u (by simp), hfalse v (by simp), hfalse w (by simp)⟩

/-- Pulling back a `010`-coloring along a graph homomorphism yields a `010`-coloring. -/
theorem Is010Coloring.comp_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {c : W → Bool} (hc : Is010Coloring H c) : Is010Coloring G (c ∘ f) :=
  IsKSColoring.comp_hom f hc

/-- A simple graph `G` is **`010`-colorable** if it admits a `010`-coloring `c : V → Bool`. -/
def Is010Colorable {V : Type*} (G : SimpleGraph V) : Prop :=
  IsKSColorable 3 G

/-- Characterization of `PaperLib.SimpleGraph.Is010Colorable`. -/
theorem is010Colorable_iff {V : Type*} {G : SimpleGraph V} :
    Is010Colorable G ↔ ∃ c : V → Bool, Is010Coloring G c := Iff.rfl

/-- `010`-colorability is contravariant along graph homomorphisms. -/
theorem Is010Colorable.of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hH : Is010Colorable H) : Is010Colorable G :=
  IsKSColorable.of_hom f hH

/-- Graph isomorphisms preserve `010`-colorability. -/
theorem Iso.is010Colorable_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Is010Colorable G ↔ Is010Colorable H :=
  Iso.isKSColorable_iff e

/-- Every triangle-free graph is `010`-colorable via the constant `false` coloring. -/
theorem is010Colorable_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) : Is010Colorable G :=
  isKSColorable_of_cliqueFree hG

/-- A finite set `S` of vectors in `EuclideanSpace 𝕜 (Fin d)` is **`d`-KS colorable** if its
orthogonality graph on `↥S` is `d`-KS colorable. -/
def IsVectorSystemKSColorable (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}
    (S : Finset (EuclideanSpace 𝕜 (Fin d))) : Prop :=
  IsKSColorable d (orthogonalityGraphVec 𝕜 (Subtype.val : ↥S → EuclideanSpace 𝕜 (Fin d)))

/-- Equivalence between `PaperLib.SimpleGraph.IsVectorSystemKSColorable` and `d`-KS colorability
of the orthogonality graph on `↥S`. -/
theorem isVectorSystemKSColorable_iff_orthogonalityGraphVec {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {S : Finset (EuclideanSpace 𝕜 (Fin d))} :
    IsVectorSystemKSColorable 𝕜 S ↔
      IsKSColorable d (orthogonalityGraphVec 𝕜 (Subtype.val : ↥S → EuclideanSpace 𝕜 (Fin d))) :=
  Iff.rfl

/-- Direct characterization of `PaperLib.SimpleGraph.IsVectorSystemKSColorable` via colorings on
`↥S`. -/
theorem isVectorSystemKSColorable_iff_subtype {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {S : Finset (EuclideanSpace 𝕜 (Fin d))} :
    IsVectorSystemKSColorable 𝕜 S ↔
      ∃ c : ↥S → Bool,
        (∀ u v : ↥S, u ≠ v → ⟪(u : EuclideanSpace 𝕜 (Fin d)), v⟫_𝕜 = 0 →
          ¬ (c u = true ∧ c v = true)) ∧
        (∀ t : Finset ↥S, t.card = d →
          (t : Set ↥S).Pairwise (fun u v ↦ ⟪(u : EuclideanSpace 𝕜 (Fin d)), v⟫_𝕜 = 0) →
          ¬ ∀ v ∈ t, c v = false) := by
  refine ⟨fun ⟨c, h1, h2⟩ ↦ ⟨c, fun u v huv h0 ↦ h1 u v ⟨huv, h0⟩, fun t htcard htorth ↦
      h2 t ⟨fun u hu v hv huv ↦ ⟨huv, htorth hu hv huv⟩, htcard⟩⟩,
    fun ⟨c, h1, h2⟩ ↦ ⟨c, fun u v huv ↦ h1 u v huv.1 huv.2, fun t ht ↦
      h2 t ht.card_eq (fun u hu v hv huv ↦ (ht.1 hu hv huv).2)⟩⟩

/-- Direct characterization of `PaperLib.SimpleGraph.IsVectorSystemKSColorable` via global
colorings `EuclideanSpace 𝕜 (Fin d) → Bool`. -/
theorem isVectorSystemKSColorable_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {S : Finset (EuclideanSpace 𝕜 (Fin d))} :
    IsVectorSystemKSColorable 𝕜 S ↔
      ∃ c : EuclideanSpace 𝕜 (Fin d) → Bool,
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪u, v⟫_𝕜 = 0 → ¬ (c u = true ∧ c v = true)) ∧
        (∀ t : Finset (EuclideanSpace 𝕜 (Fin d)), t ⊆ S → t.card = d →
          (t : Set (EuclideanSpace 𝕜 (Fin d))).Pairwise (fun u v ↦ ⟪u, v⟫_𝕜 = 0) →
          ¬ ∀ v ∈ t, c v = false) := by
  classical
  rw [isVectorSystemKSColorable_iff_subtype]
  refine ⟨fun ⟨c, hc1, hc2⟩ ↦ ⟨fun x ↦ if hx : x ∈ S then c ⟨x, hx⟩ else false,
      fun u hu v hv huv h0 ht ↦ by
        simp only [hu, hv, ↓reduceDIte] at ht
        exact hc1 ⟨u, hu⟩ ⟨v, hv⟩ (fun h ↦ huv congr(Subtype.val $h)) h0 ht,
      fun t htS htcard htorth hfalse ↦ ?_⟩,
    fun ⟨c, hc1, hc2⟩ ↦ ⟨fun u ↦ c u.1,
      fun u v huv ↦ hc1 u.1 u.2 v.1 v.2 (Subtype.coe_ne_coe.mpr huv),
      fun t htcard htorth hfalse ↦ ?_⟩⟩
  · let emb : {x // x ∈ t} ↪ ↥S :=
      ⟨fun x ↦ ⟨x.1, htS x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥S ↦ z.1) h)⟩
    let t' : Finset ↥S := t.attach.map emb
    refine hc2 t' (by simpa [t'] using htcard) (fun u hu v hv huv ↦ ?_) fun u hu ↦ ?_
    · rcases Finset.mem_map.mp hu with ⟨u', _, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v', _, rfl⟩
      exact htorth u'.2 v'.2 (fun h ↦ huv (congrArg emb (Subtype.ext h)))
    · rcases Finset.mem_map.mp hu with ⟨u', _, rfl⟩
      have h0 := hfalse u'.1 u'.2
      simp only [htS u'.2, ↓reduceDIte] at h0
      exact h0
  · let t' : Finset (EuclideanSpace 𝕜 (Fin d)) :=
      t.map ⟨Subtype.val, Subtype.coe_injective⟩
    refine hc2 t' (fun x hx ↦ ?_) (by simpa [t'] using htcard) (fun u hu v hv huv ↦ ?_)
      fun x hx ↦ ?_
    · rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
    · rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
      exact htorth hu' hv' (fun h ↦ huv (congrArg Subtype.val h))
    · rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hfalse u hu

/-- A finite set `S` of vectors in `EuclideanSpace 𝕜 (Fin 3)` is **`010`-colorable** if its
orthogonality graph on `↥S` is `010`-colorable. -/
def IsVectorSystem010Colorable (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) : Prop :=
  IsVectorSystemKSColorable 𝕜 S

/-- Equivalence between `PaperLib.SimpleGraph.IsVectorSystem010Colorable` and `010`-colorability
of the orthogonality graph on `↥S`. -/
theorem isVectorSystem010Colorable_iff_orthogonalityGraphVec {𝕜 : Type*} [RCLike 𝕜]
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} :
    IsVectorSystem010Colorable 𝕜 S ↔
      Is010Colorable (orthogonalityGraphVec 𝕜 (Subtype.val : ↥S → EuclideanSpace 𝕜 (Fin 3))) :=
  Iff.rfl

/-- Direct characterization of `PaperLib.SimpleGraph.IsVectorSystem010Colorable` via colorings on
`↥S`. -/
theorem isVectorSystem010Colorable_iff_subtype {𝕜 : Type*} [RCLike 𝕜]
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} :
    IsVectorSystem010Colorable 𝕜 S ↔
      ∃ c : ↥S → Bool,
        (∀ u v : ↥S, u ≠ v → ⟪(u : EuclideanSpace 𝕜 (Fin 3)), v⟫_𝕜 = 0 →
          ¬ (c u = true ∧ c v = true)) ∧
        (∀ u v w : ↥S, u ≠ v → u ≠ w → v ≠ w →
          ⟪(u : EuclideanSpace 𝕜 (Fin 3)), v⟫_𝕜 = 0 →
          ⟪(u : EuclideanSpace 𝕜 (Fin 3)), w⟫_𝕜 = 0 →
          ⟪(v : EuclideanSpace 𝕜 (Fin 3)), w⟫_𝕜 = 0 →
          ¬ (c u = false ∧ c v = false ∧ c w = false)) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, h1, h2⟩ ↦ ?_⟩
  · have hc' := is010Coloring_iff.mp hc
    exact ⟨c, fun u v huv h0 ↦ hc'.1 u v ⟨huv, h0⟩,
      fun u v w huv huw hvw h01 h02 h03 ↦
        hc'.2 u v w ⟨huv, h01⟩ ⟨huw, h02⟩ ⟨hvw, h03⟩⟩
  · exact ⟨c, is010Coloring_iff.mpr ⟨fun u v huv ↦ h1 u v huv.1 huv.2,
      fun u v w huv huw hvw ↦ h2 u v w huv.1 huw.1 hvw.1 huv.2 huw.2 hvw.2⟩⟩

/-- Direct characterization of `PaperLib.SimpleGraph.IsVectorSystem010Colorable` via global
colorings `EuclideanSpace 𝕜 (Fin 3) → Bool`. -/
theorem isVectorSystem010Colorable_iff {𝕜 : Type*} [RCLike 𝕜]
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} :
    IsVectorSystem010Colorable 𝕜 S ↔
      ∃ c : EuclideanSpace 𝕜 (Fin 3) → Bool,
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪u, v⟫_𝕜 = 0 → ¬ (c u = true ∧ c v = true)) ∧
        (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w →
          ⟪u, v⟫_𝕜 = 0 → ⟪u, w⟫_𝕜 = 0 → ⟪v, w⟫_𝕜 = 0 →
          ¬ (c u = false ∧ c v = false ∧ c w = false)) := by
  classical
  rw [isVectorSystem010Colorable_iff_subtype]
  refine ⟨fun ⟨c, hc1, hc2⟩ ↦ ⟨fun x ↦ if hx : x ∈ S then c ⟨x, hx⟩ else false,
      fun u hu v hv huv h0 ht ↦ by
        simp only [hu, hv, ↓reduceDIte] at ht
        exact hc1 ⟨u, hu⟩ ⟨v, hv⟩ (fun h ↦ huv congr(Subtype.val $h)) h0 ht,
      fun u hu v hv w hw huv huw hvw h01 h02 h03 hf ↦ by
        simp only [hu, hv, hw, ↓reduceDIte] at hf
        exact hc2 ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ (fun h ↦ huv congr(Subtype.val $h))
          (fun h ↦ huw congr(Subtype.val $h)) (fun h ↦ hvw congr(Subtype.val $h)) h01 h02 h03 hf⟩,
    fun ⟨c, hc1, hc2⟩ ↦ ⟨fun u ↦ c u.1,
      fun u v huv ↦ hc1 u.1 u.2 v.1 v.2 (Subtype.coe_ne_coe.mpr huv),
      fun u v w huv huw hvw ↦ hc2 u.1 u.2 v.1 v.2 w.1 w.2
        (Subtype.coe_ne_coe.mpr huv) (Subtype.coe_ne_coe.mpr huw) (Subtype.coe_ne_coe.mpr hvw)⟩⟩

/-- A finite set `S` of vectors in `EuclideanSpace 𝕜 (Fin d)` is a **Kochen–Specker vector
system** in dimension `d` if it is a unit vector system that is not `d`-KS colorable. -/
def IsKSVectorSystem (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}
    (S : Finset (EuclideanSpace 𝕜 (Fin d))) : Prop :=
  IsUnitVectorSystem 𝕜 S ∧ ¬ IsVectorSystemKSColorable 𝕜 S

/-- Characterization of `PaperLib.SimpleGraph.IsKSVectorSystem`. -/
theorem isKSVectorSystem_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {S : Finset (EuclideanSpace 𝕜 (Fin d))} :
    IsKSVectorSystem 𝕜 S ↔ IsUnitVectorSystem 𝕜 S ∧ ¬ IsVectorSystemKSColorable 𝕜 S :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsKSVectorSystem` in dimension `3` via
`010`-colorability. -/
theorem isKSVectorSystem_three_iff {𝕜 : Type*} [RCLike 𝕜]
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} :
    IsKSVectorSystem 𝕜 S ↔ IsUnitVectorSystem 𝕜 S ∧ ¬ IsVectorSystem010Colorable 𝕜 S :=
  Iff.rfl

end ColoringKS

/-! ### 3. Orthogonal Embeddings and Kochen–Specker Graphs -/

section OrthogonalEmbeddable

/-- A simple graph `G` is **orthogonally embeddable** in dimension `d` over `𝕜` if its vertices
can be mapped to pairwise linearly independent unit vectors in `EuclideanSpace 𝕜 (Fin d)` such
that adjacent vertices map to orthogonal vectors. -/
def IsOrthogonallyEmbeddable (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) {V : Type*}
    (G : SimpleGraph V) : Prop :=
  ∃ f : V → EuclideanSpace 𝕜 (Fin d), (∀ v, ‖f v‖ = 1) ∧
    (∀ u v, u ≠ v → LinearIndependent 𝕜 ![f u, f v]) ∧ (∀ u v, G.Adj u v → ⟪f u, f v⟫_𝕜 = 0)

/-- Characterization of `PaperLib.SimpleGraph.IsOrthogonallyEmbeddable`. -/
theorem isOrthogonallyEmbeddable_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {V : Type*}
    {G : SimpleGraph V} :
    IsOrthogonallyEmbeddable 𝕜 d G ↔
      ∃ f : V → EuclideanSpace 𝕜 (Fin d), (∀ v, ‖f v‖ = 1) ∧
        (∀ u v, u ≠ v → LinearIndependent 𝕜 ![f u, f v]) ∧
        (∀ u v, G.Adj u v → ⟪f u, f v⟫_𝕜 = 0) := Iff.rfl

private lemma linearIndependent_pair_smul {𝕜 : Type*} [Field 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] {u v : E} {c₁ c₂ : 𝕜} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h : LinearIndependent 𝕜 ![u, v]) : LinearIndependent 𝕜 ![c₁ • u, c₂ • v] := by
  rw [LinearIndependent.pair_iff] at h ⊢; intro s t hst
  rcases h (s * c₁) (t * c₂) (by simpa only [smul_smul] using hst) with ⟨hs, ht⟩
  exact ⟨(mul_eq_zero.mp hs).resolve_right hc₁, (mul_eq_zero.mp ht).resolve_right hc₂⟩

private lemma linearIndependent_pair_swap {𝕜 : Type*} [Ring 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] {u v : E} (h : LinearIndependent 𝕜 ![u, v]) :
    LinearIndependent 𝕜 ![v, u] := by
  have heq : ![u, v] ∘ ![1, 0] = ![v, u] := by ext a; fin_cases a <;> rfl
  rw [← heq]; exact h.comp ![1, 0] fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all

/-- Normalization equivalence: a graph is orthogonally embeddable in dimension `d` if and only if
it admits an embedding by nonzero pairwise linearly independent vectors sending adjacent vertices
to orthogonal vectors. -/
theorem isOrthogonallyEmbeddable_iff_nonzero {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {V : Type*}
    {G : SimpleGraph V} :
    IsOrthogonallyEmbeddable 𝕜 d G ↔
      ∃ f : V → EuclideanSpace 𝕜 (Fin d), (∀ v, f v ≠ 0) ∧
        (∀ u v, u ≠ v → LinearIndependent 𝕜 ![f u, f v]) ∧
        (∀ u v, G.Adj u v → ⟪f u, f v⟫_𝕜 = 0) := by
  refine ⟨fun ⟨f, hnorm, hli, horth⟩ ↦ ⟨f, fun v hv ↦ by
      have h0 := hnorm v; rw [hv, norm_zero] at h0; exact zero_ne_one h0, hli, horth⟩,
    fun ⟨f, hnz, hli, horth⟩ ↦
      ⟨fun v ↦ ((‖f v‖⁻¹ : ℝ) : 𝕜) • f v, fun v ↦ ?_, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩⟩
  · have hpos : 0 < ‖f v‖ := norm_pos_iff.mpr (hnz v)
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  · have hc : ∀ w : V, ((‖f w‖⁻¹ : ℝ) : 𝕜) ≠ 0 := fun w h ↦
      inv_ne_zero (norm_ne_zero_iff.mpr (hnz w)) (RCLike.ofReal_eq_zero.mp h)
    exact linearIndependent_pair_smul (hc u) (hc v) (hli u v huv)
  · rw [inner_smul_left, inner_smul_right, horth u v huv, mul_zero, mul_zero]

/-- Orthogonal embeddability pulls back along injective graph homomorphisms. -/
theorem IsOrthogonallyEmbeddable.of_injective_hom {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) (hφ : Function.Injective φ) (hH : IsOrthogonallyEmbeddable 𝕜 d H) :
    IsOrthogonallyEmbeddable 𝕜 d G := by
  rcases hH with ⟨f, hnorm, hli, horth⟩
  exact ⟨f ∘ φ, fun v ↦ hnorm (φ v), fun u v huv ↦ hli (φ u) (φ v) (hφ.ne huv),
    fun u v huv ↦ horth (φ u) (φ v) (φ.map_adj huv)⟩

/-- Orthogonal embeddability passes to arbitrary subgraphs. -/
theorem IsOrthogonallyEmbeddable.of_subgraph {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {V : Type*}
    {G : SimpleGraph V} (H : G.Subgraph) (hG : IsOrthogonallyEmbeddable 𝕜 d G) :
    IsOrthogonallyEmbeddable 𝕜 d H.coe := hG.of_injective_hom H.hom Subgraph.hom_injective

/-- Graph isomorphisms preserve orthogonal embeddability. -/
theorem Iso.isOrthogonallyEmbeddable_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsOrthogonallyEmbeddable 𝕜 d G ↔ IsOrthogonallyEmbeddable 𝕜 d H :=
  ⟨fun h ↦ h.of_injective_hom e.symm.toHom e.symm.injective,
   fun h ↦ h.of_injective_hom e.toHom e.injective⟩

/-- The orthogonality graph of any unit vector system is orthogonally embeddable in dimension `d`
via the subtype inclusion. -/
theorem orthogonallyEmbeddable_orthogonalityGraphVec {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {S : Finset (EuclideanSpace 𝕜 (Fin d))} (hS : IsUnitVectorSystem 𝕜 S) :
    IsOrthogonallyEmbeddable 𝕜 d
      (orthogonalityGraphVec 𝕜 (Subtype.val : ↥S → EuclideanSpace 𝕜 (Fin d))) :=
  ⟨Subtype.val, fun v ↦ hS.1 v.1 v.2,
    fun u v huv ↦ hS.2 u.1 u.2 v.1 v.2 (Subtype.coe_ne_coe.mpr huv), fun _ _ huv ↦ huv.2⟩

private lemma injective_of_pairwise_linearIndependent {𝕜 : Type*} [Field 𝕜] {V E : Type*}
    [AddCommGroup E] [Module 𝕜 E] {f : V → E}
    (hli : ∀ u v, u ≠ v → LinearIndependent 𝕜 ![f u, f v]) : Function.Injective f := by
  intro u v heq; by_contra hne
  have h := LinearIndependent.pair_iff.mp (hli u v hne) 1 (-1)
  rw [heq, one_smul, neg_one_smul, add_neg_cancel] at h; exact one_ne_zero (h rfl).1

private lemma exists_unitVectorSystem_hom_of_embeddable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsOrthogonallyEmbeddable 𝕜 d G) :
    ∃ S : Finset (EuclideanSpace 𝕜 (Fin d)), S.card = Fintype.card V ∧ IsUnitVectorSystem 𝕜 S ∧
      ∃ φ : G →g orthogonalityGraphVec 𝕜 (Subtype.val : ↥S → EuclideanSpace 𝕜 (Fin d)),
        Function.Injective φ := by
  classical
  rcases hG with ⟨f, hnorm, hli, horth⟩
  have hinj : Function.Injective f := injective_of_pairwise_linearIndependent hli
  let S : Finset (EuclideanSpace 𝕜 (Fin d)) := Finset.univ.image f
  let φ : G →g orthogonalityGraphVec 𝕜 (Subtype.val : ↥S → EuclideanSpace 𝕜 (Fin d)) :=
    { toFun := fun v ↦ ⟨f v, Finset.mem_image_of_mem f (Finset.mem_univ v)⟩
      map_rel' := fun {u v} huv ↦ ⟨fun heq ↦ G.ne_of_adj huv (hinj congr(Subtype.val $heq)),
        horth u v huv⟩ }
  refine ⟨S, Finset.card_image_of_injective Finset.univ hinj, ⟨?_, ?_⟩, φ,
    fun u v h ↦ hinj congr(Subtype.val $h)⟩
  · rintro x hx; rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩; exact hnorm v
  · rintro x hx y hy hxy; rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩; exact hli u v (fun huv ↦ hxy (congrArg f huv))

/-- For finite graphs, orthogonal embeddability in dimension `d` is equivalent to admitting an
injective graph homomorphism into the orthogonality graph of some unit vector system. -/
theorem isOrthogonallyEmbeddable_iff_exists_subgraph_orthogonalityGraph {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ} {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsOrthogonallyEmbeddable 𝕜 d G ↔
      ∃ (S : Finset (EuclideanSpace 𝕜 (Fin d)))
        (φ : G →g orthogonalityGraphVec 𝕜 (Subtype.val : ↥S → EuclideanSpace 𝕜 (Fin d))),
        IsUnitVectorSystem 𝕜 S ∧ Function.Injective φ := by
  cases nonempty_fintype V
  refine ⟨fun hG ↦ ?_, fun ⟨S, φ, hS, hφ⟩ ↦
      (orthogonallyEmbeddable_orthogonalityGraphVec hS).of_injective_hom φ hφ⟩
  obtain ⟨S, _, hS, φ, hφ⟩ := exists_unitVectorSystem_hom_of_embeddable hG; exact ⟨S, φ, hS, hφ⟩

/-- The complete graph `K_d` is orthogonally embeddable in dimension `d` via the standard
orthonormal basis vectors of `EuclideanSpace 𝕜 (Fin d)`. -/
theorem isOrthogonallyEmbeddable_completeGraph_fin (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsOrthogonallyEmbeddable 𝕜 d (⊤ : SimpleGraph (Fin d)) := by
  let f : Fin d → EuclideanSpace 𝕜 (Fin d) := fun i ↦ EuclideanSpace.single i (1 : 𝕜)
  have hon : Orthonormal 𝕜 f := EuclideanSpace.orthonormal_single
  refine ⟨f, fun i ↦ hon.norm_eq_one i, fun i j hij ↦ ?_, fun i j hij ↦ hon.inner_eq_zero hij⟩
  have heq : f ∘ ![i, j] = ![f i, f j] := by ext a; fin_cases a <;> rfl
  rw [← heq]
  exact hon.linearIndependent.comp ![i, j] fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all

/-- Concrete `3`-dimensional orthogonal embeddability witness: the complete graph `K_3` embeds
via the standard orthonormal basis vectors of `EuclideanSpace 𝕜 (Fin 3)`. -/
theorem isOrthogonallyEmbeddable_completeGraph_fin_three (𝕜 : Type*) [RCLike 𝕜] :
    IsOrthogonallyEmbeddable 𝕜 3 (⊤ : SimpleGraph (Fin 3)) :=
  isOrthogonallyEmbeddable_completeGraph_fin 𝕜 3

/-- A simple graph `G` is a **Kochen–Specker graph** (KS graph) in dimension `d` over `𝕜` if it
is orthogonally embeddable in `EuclideanSpace 𝕜 (Fin d)` and is not `d`-KS colorable. -/
def IsKSGraph (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  IsOrthogonallyEmbeddable 𝕜 d G ∧ ¬ IsKSColorable d G

/-- Characterization of `PaperLib.SimpleGraph.IsKSGraph`. -/
theorem isKSGraph_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {V : Type*} {G : SimpleGraph V} :
    IsKSGraph 𝕜 d G ↔ IsOrthogonallyEmbeddable 𝕜 d G ∧ ¬ IsKSColorable d G := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsKSGraph` in dimension `3` via `010`-colorability. -/
theorem isKSGraph_three_iff {𝕜 : Type*} [RCLike 𝕜] {V : Type*} {G : SimpleGraph V} :
    IsKSGraph 𝕜 3 G ↔ IsOrthogonallyEmbeddable 𝕜 3 G ∧ ¬ Is010Colorable G := Iff.rfl

/-- For every `d ≥ 1`, the complete graph `K_d` is not a Kochen–Specker graph in dimension `d`. -/
theorem not_isKSGraph_top_fin (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 0 < d) :
    ¬ IsKSGraph 𝕜 d (⊤ : SimpleGraph (Fin d)) :=
  fun h ↦ h.2 (isKSColorable_top_fin hd)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsKSGraph`. -/
theorem Iso.isKSGraph_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsKSGraph 𝕜 d G ↔ IsKSGraph 𝕜 d H :=
  and_congr (Iso.isOrthogonallyEmbeddable_iff e) (Iso.isKSColorable_iff e).not

/-- Existence of a Kochen–Specker vector system in dimension `d` over `𝕜` is equivalent to the
existence of a finite Kochen–Specker graph in dimension `d` over `𝕜` (for vertex types in any
universe). -/
theorem exists_isKSVectorSystem_iff_exists_isKSGraph.{u, v} (𝕜 : Type u) [RCLike 𝕜] (d : ℕ) :
    (∃ S : Finset (EuclideanSpace 𝕜 (Fin d)), IsKSVectorSystem 𝕜 S) ↔
      ∃ (V : Type v), Finite V ∧ ∃ G : SimpleGraph V, IsKSGraph 𝕜 d G := by
  constructor
  · rintro ⟨S, hS, hnc⟩
    let G₀ : SimpleGraph ↥S := orthogonalityGraphVec 𝕜 Subtype.val
    let e : ↥S ≃ ULift.{v} (Fin S.card) :=
      (Fintype.equivFin ↥S).trans ((finCongr (Fintype.card_coe S)).trans Equiv.ulift.symm)
    exact ⟨ULift.{v} (Fin S.card), inferInstance, G₀.map e.toEmbedding,
      (Iso.isKSGraph_iff (Iso.map e G₀)).mp ⟨orthogonallyEmbeddable_orthogonalityGraphVec hS, hnc⟩⟩
  · rintro ⟨V, _, G, hGemb, hGnc⟩
    rcases isOrthogonallyEmbeddable_iff_exists_subgraph_orthogonalityGraph.mp hGemb with
      ⟨S, φ, hS, _⟩
    exact ⟨S, hS, fun hcol ↦ hGnc (IsKSColorable.of_hom φ hcol)⟩

/-- Exact cardinality correspondence: there exists a Kochen–Specker vector system of size `n` in
dimension `d` over `𝕜` if and only if there exists a Kochen–Specker graph on `Fin n`. -/
theorem exists_isKSVectorSystem_card_iff_exists_isKSGraph_fin (𝕜 : Type*) [RCLike 𝕜]
    (d n : ℕ) :
    (∃ S : Finset (EuclideanSpace 𝕜 (Fin d)), S.card = n ∧ IsKSVectorSystem 𝕜 S) ↔
      ∃ G : SimpleGraph (Fin n), IsKSGraph 𝕜 d G := by
  constructor
  · rintro ⟨S, hcard, hS, hnc⟩
    let G₀ : SimpleGraph ↥S := orthogonalityGraphVec 𝕜 Subtype.val
    let e : ↥S ≃ Fin n :=
      (Fintype.equivFin ↥S).trans (finCongr ((Fintype.card_coe S).trans hcard))
    exact ⟨G₀.map e.toEmbedding,
      (Iso.isKSGraph_iff (Iso.map e G₀)).mp ⟨orthogonallyEmbeddable_orthogonalityGraphVec hS, hnc⟩⟩
  · rintro ⟨G, hGemb, hGnc⟩
    obtain ⟨S, hcard, hS, φ, _⟩ := exists_unitVectorSystem_hom_of_embeddable hGemb
    exact ⟨S, by simpa using hcard, hS, fun hcol ↦ hGnc (IsKSColorable.of_hom φ hcol)⟩

end OrthogonalEmbeddable

/-! ### 4. Minimal Kochen–Specker Graphs -/

section MinimalKSGraph

private def coeSubgraphIso {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (H' : H.coe.Subgraph) : (H.coeSubgraph H').coe ≃g H'.coe where
  toFun v :=
    have hv1 : v.1 ∈ H.verts := by rcases v.2 with ⟨⟨y, hy⟩, _, rfl⟩; exact hy
    ⟨⟨v.1, hv1⟩, by rcases v.2 with ⟨⟨y, hy⟩, hy', rfl⟩; exact hy'⟩
  invFun w := ⟨w.1.1, Set.mem_image_of_mem _ w.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_rel_iff' {u v} := by
    rcases u with ⟨u, ⟨⟨u', hu'⟩, _, rfl⟩⟩; rcases v with ⟨v, ⟨⟨v', hv'⟩, _, rfl⟩⟩
    rw [Subgraph.coe_adj, Subgraph.coe_adj, Subgraph.coeSubgraph_adj]
    exact ⟨fun hadj ↦ ⟨hu', hv', hadj⟩, fun ⟨_, _, hadj⟩ ↦ hadj⟩

private noncomputable def subgraphSize {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) : ℕ := by
  classical
  exact H.verts.toFinset.card + H.edgeSet.toFinset.card

private lemma subgraphSize_lt_of_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} (hlt : H₁ < H₂) : subgraphSize H₁ < subgraphSize H₂ := by
  classical
  have hvSub : H₁.verts.toFinset ⊆ H₂.verts.toFinset := fun v hv ↦
    Set.mem_toFinset.mpr (hlt.le.1 (Set.mem_toFinset.mp hv))
  have heSub : H₁.edgeSet.toFinset ⊆ H₂.edgeSet.toFinset := fun e he ↦
    Set.mem_toFinset.mpr (Subgraph.edgeSet_mono hlt.le (Set.mem_toFinset.mp he))
  by_cases hvEq : H₁.verts = H₂.verts
  · have heSS : H₁.edgeSet.toFinset ⊂ H₂.edgeSet.toFinset := ssubset_iff_subset_ne.mpr
      ⟨heSub, fun h ↦ hlt.ne <| Subgraph.ext hvEq <| by
        ext u v; simpa [Subgraph.mem_edgeSet] using Finset.ext_iff.mp h s(u, v)⟩
    simpa only [subgraphSize] using
      Nat.add_lt_add_of_le_of_lt (Finset.card_le_card hvSub) (Finset.card_lt_card heSS)
  · have hvSS : H₁.verts.toFinset ⊂ H₂.verts.toFinset := ssubset_iff_subset_ne.mpr
      ⟨hvSub, fun h ↦ hvEq <| by ext v; simpa [Set.mem_toFinset] using Finset.ext_iff.mp h v⟩
    simpa only [subgraphSize] using
      Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card hvSS) (Finset.card_le_card heSub)

private lemma exists_minimal_subgraph_prop.{u} {V : Type u} [Finite V] {G : SimpleGraph V}
    (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (hiso : ∀ {W₁ W₂ : Type u} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂},
      (G₁ ≃g G₂) → P G₁ → P G₂)
    (hG : P G) :
    ∃ H : G.Subgraph, P H.coe ∧ ∀ H' : H.coe.Subgraph, H' ≠ ⊤ → ¬ P H'.coe := by
  classical
  cases nonempty_fintype V
  let s : Finset G.Subgraph := Finset.univ.filter fun H : G.Subgraph ↦ P H.coe
  have htop : (⊤ : G.Subgraph) ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hiso (Subgraph.topIso (G := G)).symm hG⟩
  obtain ⟨H, hHs, hmin⟩ := Finset.exists_min_image s subgraphSize ⟨⊤, htop⟩
  refine ⟨H, (Finset.mem_filter.mp hHs).2, fun H' hH' hP ↦ ?_⟩
  have hKs : H.coeSubgraph H' ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hiso (coeSubgraphIso H H').symm hP⟩
  have hlt_sub : H.coeSubgraph H' < H :=
    lt_of_le_of_ne (Subgraph.coeSubgraph_le H') fun heq ↦ hH' <|
      Subgraph.coeSubgraph_injective H (heq.trans (Subgraph.map_hom_top H).symm)
  exact (subgraphSize_lt_of_lt hlt_sub).not_ge (hmin _ hKs)

/-- A Kochen–Specker graph `G` in dimension `d` is **minimal** if no proper subgraph `H ≠ ⊤` of
`G` is a Kochen–Specker graph in dimension `d`. -/
def IsMinimalKSGraph (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  IsKSGraph 𝕜 d G ∧ ∀ H : G.Subgraph, H ≠ ⊤ → ¬ IsKSGraph 𝕜 d H.coe

/-- Characterization of `PaperLib.SimpleGraph.IsMinimalKSGraph`. -/
theorem isMinimalKSGraph_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {V : Type*} {G : SimpleGraph V} :
    IsMinimalKSGraph 𝕜 d G ↔
      IsKSGraph 𝕜 d G ∧ ∀ H : G.Subgraph, H ≠ ⊤ → ¬ IsKSGraph 𝕜 d H.coe := Iff.rfl

/-- Every finite Kochen–Specker graph contains a minimal Kochen–Specker subgraph. -/
theorem IsKSGraph.exists_isMinimalKSGraph_subgraph {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsKSGraph 𝕜 d G) :
    ∃ H : G.Subgraph, IsMinimalKSGraph 𝕜 d H.coe :=
  exists_minimal_subgraph_prop (fun G ↦ IsKSGraph 𝕜 d G)
    (fun e h ↦ (Iso.isKSGraph_iff e).mp h) hG

private lemma isKSColorable_deleteVerts_of_minimal {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {V : Type*}
    {G : SimpleGraph V} (hG : IsMinimalKSGraph 𝕜 d G) (v : V) :
    IsKSColorable d ((⊤ : G.Subgraph).deleteVerts {v}).coe := by
  let H := (⊤ : G.Subgraph).deleteVerts {v}
  have hne : H ≠ ⊤ := fun h ↦ by have hv : v ∈ H.verts := h ▸ Set.mem_univ v; simp [H] at hv
  by_contra hnc; exact hG.2 H hne ⟨hG.1.1.of_subgraph H, hnc⟩

private lemma isKSColorable_of_deleteVerts_extend {d : ℕ} {V : Type*} {G : SimpleGraph V} (v : V)
    {c₀ : ((⊤ : G.Subgraph).deleteVerts {v}).verts → Bool}
    (hc₀ : IsKSColoring d ((⊤ : G.Subgraph).deleteVerts {v}).coe c₀) (b : Bool)
    (hb1 : b = true → ∀ w (hw : G.Adj v w), c₀ ⟨w, by simp [hw.ne.symm]⟩ = false)
    (hb0 : b = false → ∀ s : Finset V, G.IsNClique d s → v ∈ s →
      ∃ w ∈ s, ∃ hw : w ≠ v, c₀ ⟨w, by simp [hw]⟩ = true) :
    IsKSColorable d G := by
  classical
  let H := (⊤ : G.Subgraph).deleteVerts {v}
  let c : V → Bool := fun w ↦ if hw : w = v then b else c₀ ⟨w, by simp [hw]⟩
  have hpair : ∀ {x y}, G.Adj x y → x = v → c x = true → c y = true → False := by
    rintro x y hxy rfl hcb hcy
    simp only [c, ↓reduceDIte, hxy.ne.symm] at hcb hcy
    exact Bool.false_ne_true ((hb1 hcb y hxy).symm.trans hcy)
  refine ⟨c, fun x y hxy ⟨hx, hy⟩ ↦ ?_, fun s hs hfalse ↦ ?_⟩
  · by_cases hxv : x = v; · exact hpair hxy hxv hx hy
    by_cases hyv : y = v; · exact hpair hxy.symm hyv hy hx
    simp only [c, hxv, hyv, ↓reduceDIte] at hx hy
    exact hc₀.1 _ _ (by simp [hxv, hyv, hxy]) ⟨hx, hy⟩
  · by_cases hvs : v ∈ s
    · have hbv : c v = false := hfalse v hvs
      simp only [c, ↓reduceDIte] at hbv
      obtain ⟨w, hws, hwv, hcw⟩ := hb0 hbv s hs hvs
      have hw0 := hfalse w hws
      simp only [c, hwv, ↓reduceDIte] at hw0
      exact Bool.false_ne_true (hw0.symm.trans hcw)
    · let emb : {x // x ∈ s} ↪ H.verts :=
        ⟨fun x ↦ ⟨x.1, by simp [H, ne_of_mem_of_not_mem x.2 hvs]⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun z : H.verts ↦ z.1) h)⟩
      let s' : Finset H.verts := s.attach.map emb
      have hs' : H.coe.IsNClique d s' := by
        rw [isNClique_iff]
        refine ⟨fun x hx y hy hxy ↦ ?_, by simpa [s'] using hs.card_eq⟩
        rcases Finset.mem_map.mp hx with ⟨x', _, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨y', _, rfl⟩
        have hne : x'.1 ≠ y'.1 := fun heq ↦ hxy (Subtype.ext heq)
        exact ⟨(emb x').2, (emb y').2, hs.1 x'.2 y'.2 hne⟩
      refine hc₀.2 s' hs' fun x hx ↦ ?_
      rcases Finset.mem_map.mp hx with ⟨x', _, rfl⟩
      have hx0 := hfalse x'.1 x'.2
      have hxv : x'.1 ≠ v := ne_of_mem_of_not_mem x'.2 hvs
      simp only [c, hxv, ↓reduceDIte] at hx0
      exact hx0

/-- Every vertex of a minimal Kochen–Specker graph in dimension `d` belongs to at least one
`d`-clique. -/
theorem IsMinimalKSGraph.exists_isNClique {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {V : Type*}
    {G : SimpleGraph V} (hG : IsMinimalKSGraph 𝕜 d G) (v : V) :
    ∃ s : Finset V, G.IsNClique d s ∧ v ∈ s := by
  by_contra hnot
  rcases isKSColorable_deleteVerts_of_minimal hG v with ⟨c₀, hc₀⟩
  exact hG.1.2 <| isKSColorable_of_deleteVerts_extend v hc₀ false
    (fun h ↦ absurd h Bool.false_ne_true) (fun _ s hs hvs ↦ False.elim (hnot ⟨s, hs, hvs⟩))

/-- Every vertex of a finite minimal Kochen–Specker graph in dimension `d` has degree at least
`d`. -/
theorem IsMinimalKSGraph.le_degree {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinimalKSGraph 𝕜 d G) (v : V) : d ≤ G.degree v := by
  by_cases hd0 : d = 0
  · subst hd0; exact Nat.zero_le _
  by_contra hlt; classical
  obtain ⟨s, hs, hvs⟩ := hG.exists_isNClique v
  have hsub : s.erase v ⊆ G.neighborFinset v := fun w hw ↦ by
    rw [Finset.mem_erase] at hw
    exact (G.mem_neighborFinset v w).mpr (hs.1 hvs hw.2 hw.1.symm)
  have hcard_le : (G.neighborFinset v).card ≤ (s.erase v).card := by
    rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hvs, hs.card_eq]
    omega
  have hneigh_eq : G.neighborFinset v = s.erase v :=
    (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
  rcases isKSColorable_deleteVerts_of_minimal hG v with ⟨c₀, hc₀⟩
  let b : Bool := decide (∀ w (hw : w ∈ s.erase v),
    c₀ ⟨w, by simp [(Finset.mem_erase.mp hw).1]⟩ = false)
  refine hG.1.2 <| isKSColorable_of_deleteVerts_extend v hc₀ b (fun hb w hvw ↦ ?_)
    (fun hb t ht hvt ↦ ?_)
  · have hmem : w ∈ s.erase v := hneigh_eq ▸ (G.mem_neighborFinset v w).mpr hvw
    have hb' : ∀ w (hw : w ∈ s.erase v),
        c₀ ⟨w, by simp [(Finset.mem_erase.mp hw).1]⟩ = false := by
      simpa [b] using hb
    exact hb' w hmem
  · have hb' : ¬ ∀ w (hw : w ∈ s.erase v),
        c₀ ⟨w, by simp [(Finset.mem_erase.mp hw).1]⟩ = false := by
      simpa [b] using hb
    push Not at hb'
    rcases hb' with ⟨w, hw_mem, hw_ne⟩
    have ht_sub : t.erase v ⊆ s.erase v := fun x hx ↦ by
      rw [Finset.mem_erase] at hx
      rw [← hneigh_eq, G.mem_neighborFinset]
      exact ht.1 hvt hx.2 hx.1.symm
    have ht_card : (s.erase v).card ≤ (t.erase v).card := by
      rw [Finset.card_erase_of_mem hvs, Finset.card_erase_of_mem hvt, hs.card_eq, ht.card_eq]
    have ht_eq : t.erase v = s.erase v := Finset.eq_of_subset_of_card_le ht_sub ht_card
    have hw_t : w ∈ t.erase v := ht_eq.symm ▸ hw_mem
    exact ⟨w, Finset.mem_of_mem_erase hw_t, (Finset.mem_erase.mp hw_t).1,
      Bool.eq_true_of_not_eq_false hw_ne⟩

/-- Every vertex of a minimal Kochen–Specker graph in dimension `3` lies in at least one
triangle. -/
theorem IsMinimalKSGraph.exists_triangle {𝕜 : Type*} [RCLike 𝕜] {V : Type*}
    {G : SimpleGraph V} (hG : IsMinimalKSGraph 𝕜 3 G) (v : V) :
    ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by
  classical
  obtain ⟨s, hs, hvs⟩ := hG.exists_isNClique v
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  obtain ⟨h1, h2, h3⟩ := is3Clique_triple_iff.mp hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvs
  rcases hvs with rfl | rfl | rfl
  · exact ⟨y, z, h1, h2, h3⟩
  · exact ⟨x, z, h1.symm, h3, h2⟩
  · exact ⟨x, y, h2.symm, h3.symm, h1⟩

/-- Every vertex of a finite minimal Kochen–Specker graph in dimension `3` has degree at least
`3`. -/
theorem IsMinimalKSGraph.three_le_degree {𝕜 : Type*} [RCLike 𝕜] {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinimalKSGraph 𝕜 3 G) (v : V) : 3 ≤ G.degree v :=
  hG.le_degree v

end MinimalKSGraph

/-! ### 5. Minimal Orthogonally Unembeddable Graphs in Dimension `3` and $C_4$-Freeness -/

section MinimalUnembeddable

/-- A simple graph `G` is **minimal orthogonally unembeddable** in dimension `d` over `𝕜` if `G`
is not orthogonally embeddable in `EuclideanSpace 𝕜 (Fin d)`, while every proper subgraph `H ≠ ⊤`
of `G` is orthogonally embeddable. -/
def IsMinimalUnembeddable (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) {V : Type*}
    (G : SimpleGraph V) : Prop :=
  ¬ IsOrthogonallyEmbeddable 𝕜 d G ∧ ∀ H : G.Subgraph, H ≠ ⊤ → IsOrthogonallyEmbeddable 𝕜 d H.coe

/-- Characterization of `PaperLib.SimpleGraph.IsMinimalUnembeddable`. -/
theorem isMinimalUnembeddable_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {V : Type*}
    {G : SimpleGraph V} :
    IsMinimalUnembeddable 𝕜 d G ↔
      ¬ IsOrthogonallyEmbeddable 𝕜 d G ∧
        ∀ H : G.Subgraph, H ≠ ⊤ → IsOrthogonallyEmbeddable 𝕜 d H.coe := Iff.rfl

/-- A finite simple graph fails to be orthogonally embeddable in dimension `d` if and only if it
contains a minimal orthogonally unembeddable subgraph. -/
theorem not_isOrthogonallyEmbeddable_iff_exists_isMinimalUnembeddable {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ} {V : Type*} [Finite V] {G : SimpleGraph V} :
    ¬ IsOrthogonallyEmbeddable 𝕜 d G ↔ ∃ H : G.Subgraph, IsMinimalUnembeddable 𝕜 d H.coe := by
  refine ⟨fun hG ↦ ?_, fun ⟨H, hH, _⟩ hG ↦ hH (hG.of_subgraph H)⟩
  obtain ⟨H, hHn, hmin⟩ :=
    exists_minimal_subgraph_prop (fun G ↦ ¬ IsOrthogonallyEmbeddable 𝕜 d G)
      (fun e h he ↦ h ((Iso.isOrthogonallyEmbeddable_iff e).mpr he)) hG
  exact ⟨H, hHn, fun H' hH' ↦ by_contra fun hn ↦ hmin H' hH' hn⟩

private lemma linearIndependent_ofLp_pair {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {u v : EuclideanSpace 𝕜 (Fin d)} (h : LinearIndependent 𝕜 ![u, v]) :
    LinearIndependent 𝕜 ![u.ofLp, v.ofLp] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  exact fun s t hst ↦ h s t (by ext i; exact congrFun hst i)

private lemma four_cycle_vectors_impossible {𝕜 : Type*} [RCLike 𝕜]
    {u₀ u₁ u₂ u₃ : EuclideanSpace 𝕜 (Fin 3)}
    (hu₀₂ : LinearIndependent 𝕜 ![u₀, u₂]) (hu₁₃ : LinearIndependent 𝕜 ![u₁, u₃])
    (h01 : ⟪u₀, u₁⟫_𝕜 = 0) (h12 : ⟪u₁, u₂⟫_𝕜 = 0)
    (h23 : ⟪u₂, u₃⟫_𝕜 = 0) (h30 : ⟪u₃, u₀⟫_𝕜 = 0) : False := by
  let x₀ : Fin 3 → 𝕜 := star u₀.ofLp; let x₂ : Fin 3 → 𝕜 := star u₂.ofLp
  let y₁ : Fin 3 → 𝕜 := u₁.ofLp; let y₃ : Fin 3 → 𝕜 := u₃.ofLp
  have hp_ne : crossProduct y₁ y₃ ≠ 0 :=
    crossProduct_ne_zero_iff_linearIndependent.mpr (linearIndependent_ofLp_pair hu₁₃)
  have hdot : ∀ {u w : EuclideanSpace 𝕜 (Fin 3)}, ⟪u, w⟫_𝕜 = 0 → w.ofLp ⬝ᵥ star u.ofLp = 0 :=
    fun h ↦ by simpa only [← EuclideanSpace.inner_eq_star_dotProduct] using h
  have hpx : ∀ {u : EuclideanSpace 𝕜 (Fin 3)}, ⟪u, u₁⟫_𝕜 = 0 → ⟪u, u₃⟫_𝕜 = 0 →
      crossProduct (crossProduct y₁ y₃) (star u.ofLp) = 0 := fun h1 h3 ↦ by
    rw [← neg_cross, cross_cross_eq_smul_sub_smul', dotProduct_comm _ y₃, hdot h3, hdot h1]; simp
  have hdep0 : ¬ LinearIndependent 𝕜 ![crossProduct y₁ y₃, x₀] :=
    (crossProduct_ne_zero_iff_linearIndependent.not).mp
      (not_not.mpr (hpx h01 (inner_eq_zero_symm.mp h30)))
  have hdep2 : ¬ LinearIndependent 𝕜 ![crossProduct y₁ y₃, x₂] :=
    (crossProduct_ne_zero_iff_linearIndependent.not).mp
      (not_not.mpr (hpx (inner_eq_zero_symm.mp h12) h23))
  rw [LinearIndependent.pair_iff' hp_ne, not_forall_not] at hdep0 hdep2
  rcases hdep0 with ⟨a, ha⟩; rcases hdep2 with ⟨b, hb⟩
  have hxu₂ : x₂ ≠ 0 := fun h0 ↦ hu₀₂.ne_zero 1 <| by
    have hu2 : u₂ = 0 := by ext i; exact star_eq_zero.mp (congrFun h0 i)
    simp [hu2]
  have hb_ne : b ≠ 0 := fun hb0 ↦ by rw [hb0, zero_smul] at hb; exact hxu₂ hb.symm
  have hlin : (star b) • u₀ + (- star a) • u₂ = 0 := by
    ext i
    have hcomb : b * x₀ i - a * x₂ i = 0 := by
      rw [← ha, ← hb]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    simpa [x₀, x₂, sub_eq_add_neg, mul_comm] using congrArg star hcomb
  exact hb_ne (star_eq_zero.mp ((LinearIndependent.pair_iff.mp hu₀₂) (star b) (-star a) hlin).1)

/-- In dimension `3`, every orthogonally embeddable graph is $C_4$-free: there is no `4`-cycle
`a - b - c - d - a` with `a ≠ c` and `b ≠ d`. -/
theorem IsOrthogonallyEmbeddable.squarefree {𝕜 : Type*} [RCLike 𝕜] {V : Type*}
    {G : SimpleGraph V} (hG : IsOrthogonallyEmbeddable 𝕜 3 G) {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) : ¬ G.Adj d a := by
  intro hda; rcases hG with ⟨f, _, hli, horth⟩
  exact four_cycle_vectors_impossible (hli a c hac) (hli b d hbd)
    (horth a b hab) (horth b c hbc) (horth c d hcd) (horth d a hda)

/-- The `4`-cycle `cycleGraph 4` is not orthogonally embeddable in dimension `3` over any `RCLike`
field `𝕜`. -/
theorem not_isOrthogonallyEmbeddable_cycleGraph_four (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsOrthogonallyEmbeddable 𝕜 3 (cycleGraph 4) := fun h ↦
  h.squarefree (by decide) (by decide)
    (by decide : (cycleGraph 4).Adj 0 1) (by decide : (cycleGraph 4).Adj 1 2)
    (by decide : (cycleGraph 4).Adj 2 3) (by decide : (cycleGraph 4).Adj 3 0)

/-- In dimension `3`, no orthogonally embeddable graph admits an injective graph homomorphism from
`cycleGraph 4`. -/
theorem IsOrthogonallyEmbeddable.isEmpty_injective_hom_cycleGraph_four {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} {G : SimpleGraph V} (hG : IsOrthogonallyEmbeddable 𝕜 3 G) :
    IsEmpty { f : cycleGraph 4 →g G // Function.Injective f } :=
  ⟨fun ⟨f, hf⟩ ↦ not_isOrthogonallyEmbeddable_cycleGraph_four 𝕜 (hG.of_injective_hom f hf)⟩

private lemma linearIndependent_toLp_pair {𝕜 : Type*} [RCLike 𝕜] {u v : Fin 3 → 𝕜}
    (h : LinearIndependent 𝕜 ![u, v]) :
    LinearIndependent 𝕜 ![WithLp.toLp 2 u, WithLp.toLp 2 v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  exact fun s t hst ↦ h s t (by ext i; exact congrFun (congrArg WithLp.ofLp hst) i)

private lemma embeddable_cycleGraph_four_delete_edge (𝕜 : Type*) [RCLike 𝕜] :
    IsOrthogonallyEmbeddable 𝕜 3 ((cycleGraph 4).deleteEdges {s((3 : Fin 4), (0 : Fin 4))}) := by
  rw [isOrthogonallyEmbeddable_iff_nonzero]
  let w : Fin 4 → Fin 3 → 𝕜 := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 1, -1]]
  refine ⟨fun i ↦ WithLp.toLp 2 (w i), ?_, ?_, ?_⟩
  · intro i hi; have hof : w i = 0 := congrArg WithLp.ofLp hi
    fin_cases i <;> simp [w, funext_iff, Fin.forall_fin_succ] at hof
  · intro u v huv
    apply linearIndependent_toLp_pair (crossProduct_ne_zero_iff_linearIndependent.mp ?_)
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd rfl huv
      | (intro h0; simp [w, cross_apply, funext_iff, Fin.forall_fin_succ] at h0)
  · intro u v huv; rw [deleteEdges_adj] at huv; rw [EuclideanSpace.inner_toLp_toLp]
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd huv.1 (by decide)
      | exact absurd huv.2 (by decide)
      | simp [w, dotProduct, Fin.sum_univ_three]

/-- Every proper subgraph of `cycleGraph 4` is orthogonally embeddable in dimension `3`; hence
`cycleGraph 4` is minimal orthogonally unembeddable in dimension `3`. -/
theorem isMinimalUnembeddable_cycleGraph_four (𝕜 : Type*) [RCLike 𝕜] :
    IsMinimalUnembeddable 𝕜 3 (cycleGraph 4) := by
  refine ⟨not_isOrthogonallyEmbeddable_cycleGraph_four 𝕜, fun H hH ↦ ?_⟩
  have hex : ∃ a b : Fin 4, (cycleGraph 4).Adj a b ∧ ¬ H.Adj a b := by
    by_contra hall; push Not at hall; apply hH; ext u v
    · simp only [Subgraph.verts_top, Set.mem_univ, iff_true]
      exact H.edge_vert (hall u (u + 1) (by rw [cycleGraph_adj']; right; simp))
    · simp only [Subgraph.top_adj]; exact ⟨H.adj_sub, hall u v⟩
  rcases hex with ⟨a, b, hab, hnH⟩
  have hrot : ∃ c : Fin 4, ¬ H.Adj c (c + 1) := by
    rw [cycleGraph_adj] at hab; rcases hab with h | h
    · exact ⟨b, fun hadj ↦ hnH (((eq_add_of_sub_eq h).trans (add_comm 1 b)) ▸ hadj.symm)⟩
    · exact ⟨a, ((eq_add_of_sub_eq h).trans (add_comm 1 a)) ▸ hnH⟩
  rcases hrot with ⟨c, hnc⟩
  have h3 : (3 : Fin 4) + (c + 1) = c := by fin_cases c <;> decide
  let φ : H.coe →g (cycleGraph 4).deleteEdges {s((3 : Fin 4), (0 : Fin 4))} :=
    { toFun := fun v ↦ v.1 - (c + 1)
      map_rel' := fun {u v} huv ↦ by
        have huv' : H.Adj u.1 v.1 := huv
        have hadj : (cycleGraph 4).Adj (u.1 - (c + 1)) (v.1 - (c + 1)) := by
          have hsub := H.adj_sub huv'; rw [cycleGraph_adj] at hsub ⊢
          simpa only [sub_sub_sub_cancel_right] using hsub
        rw [deleteEdges_adj]; refine ⟨hadj, fun heq ↦ ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          have hu' := eq_add_of_sub_eq hu <;> have hv' := eq_add_of_sub_eq hv
        · have hu'' : u.1 = c := hu'.trans h3
          have hv'' : v.1 = c + 1 := by simpa only [zero_add] using hv'
          rw [hu'', hv''] at huv'
          exact hnc huv'
        · have hv'' : v.1 = c := hv'.trans h3
          have hu'' : u.1 = c + 1 := by simpa only [zero_add] using hu'
          rw [hv'', hu''] at huv'
          exact hnc huv'.symm }
  exact (embeddable_cycleGraph_four_delete_edge 𝕜).of_injective_hom φ
    (fun _ _ h ↦ Subtype.ext (sub_left_inj.mp h))

private lemma exists_linearIndependent_line_family {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    [Fintype ι] {e₀ e₁ : EuclideanSpace 𝕜 (Fin 3)} (he : LinearIndependent 𝕜 ![e₀, e₁])
    {g : ι → EuclideanSpace 𝕜 (Fin 3)} (hg : ∀ i, g i ≠ 0) :
    ∃ t : Fin (Fintype.card ι + 1), (e₀ + (t.val : 𝕜) • e₁ ≠ 0) ∧
      ∀ i, LinearIndependent 𝕜 ![e₀ + (t.val : 𝕜) • e₁, g i] := by
  let u : Fin (Fintype.card ι + 1) → EuclideanSpace 𝕜 (Fin 3) := fun t ↦ e₀ + (t.val : 𝕜) • e₁
  have hu_nz : ∀ t, u t ≠ 0 := fun t h0 ↦
    one_ne_zero ((LinearIndependent.pair_iff.mp he) 1 (t.val : 𝕜) (by simpa [u] using h0)).1
  have hu_li : ∀ t₁ t₂, t₁ ≠ t₂ → LinearIndependent 𝕜 ![u t₁, u t₂] := fun t₁ t₂ hne ↦ by
    rw [LinearIndependent.pair_iff]; intro a b hab
    have hab' : (a + b) • e₀ + (a * (t₁.val : 𝕜) + b * (t₂.val : 𝕜)) • e₁ = 0 := by
      rw [← hab]; dsimp only [u]; module
    have hs := (LinearIndependent.pair_iff.mp he) _ _ hab'
    have hba : b = -a := eq_neg_of_add_eq_zero_right hs.1
    have hdiff : a * ((t₁.val : 𝕜) - (t₂.val : 𝕜)) = 0 := by
      rw [hba] at hs; linear_combination hs.2
    have ha0 : a = 0 := (mul_eq_zero.mp hdiff).resolve_right fun h0 ↦
      hne (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h0)))
    rw [ha0, neg_zero] at hba; exact ⟨ha0, hba⟩
  by_contra hnone; push Not at hnone
  choose idx hidx using fun t ↦ hnone t (hu_nz t)
  obtain ⟨t₁, t₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt idx (by rw [Fintype.card_fin]; lia)
  let i := idx t₁
  have h1 : ¬ LinearIndependent 𝕜 ![g i, u t₁] := fun h ↦ hidx t₁ (linearIndependent_pair_swap h)
  have h2 : ¬ LinearIndependent 𝕜 ![g i, u t₂] :=
    fun h ↦ (heq ▸ hidx t₂) (linearIndependent_pair_swap h)
  rw [LinearIndependent.pair_iff' (hg i), not_forall_not] at h1 h2
  rcases h1 with ⟨c₁, hc₁⟩; rcases h2 with ⟨c₂, hc₂⟩
  have hc₂_ne : c₂ ≠ 0 := fun hc0 ↦ by rw [hc0, zero_smul] at hc₂; exact hu_nz t₂ hc₂.symm
  have hdep : c₂ • u t₁ + (-c₁) • u t₂ = 0 := by rw [← hc₁, ← hc₂]; module
  exact hc₂_ne ((LinearIndependent.pair_iff.mp (hu_li t₁ t₂ hne)) c₂ (-c₁) hdep).1

/-- Every vertex of a finite minimal orthogonally unembeddable graph in dimension `3` has degree at
least `2`. -/
theorem IsMinimalUnembeddable.two_le_degree {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinimalUnembeddable 𝕜 3 G) (v : V) : 2 ≤ G.degree v := by
  by_contra hlt; classical
  let H : G.Subgraph := (⊤ : G.Subgraph).deleteVerts {v}
  have hne : H ≠ ⊤ := fun h ↦ by have hv : v ∈ H.verts := h ▸ Set.mem_univ v; simp [H] at hv
  have hmem : ∀ {x : V}, x ≠ v → x ∈ H.verts := fun {x} hx ↦ by simp [H, hx]
  obtain ⟨f₀, hf₀_norm, hf₀_li, hf₀_orth⟩ := hG.2 H hne
  have hf₀_nz : ∀ x : H.verts, f₀ x ≠ 0 := fun x hx ↦ by
    have h0 := hf₀_norm x; rw [hx, norm_zero] at h0; exact zero_ne_one h0
  have hex_plane : ∃ e₀ e₁ : EuclideanSpace 𝕜 (Fin 3), LinearIndependent 𝕜 ![e₀, e₁] ∧
      ∀ w : V, G.Adj v w → ∀ hw : w ∈ H.verts,
        ⟪e₀, f₀ ⟨w, hw⟩⟫_𝕜 = 0 ∧ ⟪e₁, f₀ ⟨w, hw⟩⟫_𝕜 = 0 := by
    have hdeg : G.degree v = 0 ∨ G.degree v = 1 := by omega
    rcases hdeg with h0 | h1
    · have hon : Orthonormal 𝕜 (fun i : Fin 3 ↦ EuclideanSpace.single i (1 : 𝕜)) :=
        EuclideanSpace.orthonormal_single
      have hcomp : (fun i : Fin 3 ↦ EuclideanSpace.single i (1 : 𝕜)) ∘ ![0, 1] =
          ![EuclideanSpace.single 0 (1 : 𝕜), EuclideanSpace.single 1 (1 : 𝕜)] := by
        ext a; fin_cases a <;> rfl
      refine ⟨EuclideanSpace.single 0 (1 : 𝕜), EuclideanSpace.single 1 (1 : 𝕜), ?_,
        fun w hvw _ ↦ by have hpos := hvw.degree_pos_left; omega⟩
      rw [← hcomp]
      exact hon.linearIndependent.comp ![0, 1] fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all
    · obtain ⟨w, hvw, hw_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp h1
      let z : EuclideanSpace 𝕜 (Fin 3) := f₀ ⟨w, hmem hvw.ne.symm⟩
      have hz : z ≠ 0 := hf₀_nz ⟨w, hmem hvw.ne.symm⟩
      have : Fact (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 3)) = 2 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      let b : OrthonormalBasis (Fin 2) 𝕜 (𝕜 ∙ z)ᗮ :=
        OrthonormalBasis.fromOrthogonalSpanSingleton 2 hz
      have hcomp : b ∘ ![0, 1] = ![b 0, b 1] := by ext a; fin_cases a <;> rfl
      have he_sub : LinearIndependent 𝕜 ![b 0, b 1] := by
        rw [← hcomp]
        exact b.orthonormal.linearIndependent.comp ![0, 1] fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> simp_all
      refine ⟨(b 0 : EuclideanSpace 𝕜 (Fin 3)), (b 1 : EuclideanSpace 𝕜 (Fin 3)), ?_,
        fun w' hvw' hw' ↦ ?_⟩
      · rw [LinearIndependent.pair_iff] at he_sub ⊢
        exact fun s t hst ↦ he_sub s t (Subtype.ext hst)
      · have hweq : w' = w := hw_uniq w' hvw'; subst hweq
        exact ⟨inner_eq_zero_symm.mp (Submodule.inner_right_of_mem_orthogonal
            (Submodule.mem_span_singleton_self z) (b 0).2),
          inner_eq_zero_symm.mp (Submodule.inner_right_of_mem_orthogonal
            (Submodule.mem_span_singleton_self z) (b 1).2)⟩
  rcases hex_plane with ⟨e₀, e₁, he, horth_plane⟩
  obtain ⟨t, ht_nz, ht_li⟩ := exists_linearIndependent_line_family he hf₀_nz
  let u : EuclideanSpace 𝕜 (Fin 3) := e₀ + (t.val : 𝕜) • e₁
  have hu_orth : ∀ w : V, G.Adj v w → ∀ hw : w ∈ H.verts, ⟪u, f₀ ⟨w, hw⟩⟫_𝕜 = 0 :=
    fun w hvw hw ↦ by
      have ⟨h0, h1⟩ := horth_plane w hvw hw
      rw [inner_add_left, inner_smul_left, h0, h1, mul_zero, zero_add]
  apply hG.1; rw [isOrthogonallyEmbeddable_iff_nonzero]
  let f : V → EuclideanSpace 𝕜 (Fin 3) := fun x ↦ if hx : x = v then u else f₀ ⟨x, hmem hx⟩
  refine ⟨f, fun x ↦ ?_, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · by_cases hx : x = v <;> simp only [f, hx, ↓reduceDIte]; exacts [ht_nz, hf₀_nz _]
  · by_cases hx : x = v <;> by_cases hy : y = v
    · exact absurd (hx.trans hy.symm) hxy
    · subst hx; simp only [f, ↓reduceDIte, hy]; exact ht_li _
    · subst hy; simp only [f, hx, ↓reduceDIte]; exact linearIndependent_pair_swap (ht_li _)
    · simp only [f, hx, hy, ↓reduceDIte]; exact hf₀_li _ _ (fun h ↦ hxy congr(Subtype.val $h))
  · by_cases hx : x = v <;> by_cases hy : y = v
    · exact absurd (hx.trans hy.symm) (G.ne_of_adj hxy)
    · subst hx; simp only [f, ↓reduceDIte, hy]; exact hu_orth y hxy (hmem hy)
    · subst hy; simp only [f, hx, ↓reduceDIte]
      exact inner_eq_zero_symm.mp (hu_orth x hxy.symm (hmem hx))
    · simp only [f, hx, hy, ↓reduceDIte]
      exact hf₀_orth ⟨x, hmem hx⟩ ⟨y, hmem hy⟩ (by simp [H, hx, hy, hxy])

end MinimalUnembeddable

/-! ### 6. Unconditional `8`-Vertex Lower Bound in Dimension `3` -/

section EightVertexBound

private lemma card_inter_neighborFinset_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hsq : ∀ {a b c d : V}, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    {v a : V} (hva : G.Adj v a) :
    (G.neighborFinset a ∩ G.neighborFinset v).card ≤ 1 := by
  rw [Finset.card_le_one]; intro b hb c hc
  rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hb hc
  by_contra hbc; exact hsq hva.ne hbc hb.2 hb.1.symm hc.1 hc.2.symm

private lemma degree_le_card_sdiff_insert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hsq : ∀ {a b c d : V}, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    (hdeg : ∀ w : V, 3 ≤ G.degree w) (v : V) :
    G.degree v ≤ (Finset.univ \ insert v (G.neighborFinset v)).card ∧
      1 + G.degree v + (Finset.univ \ insert v (G.neighborFinset v)).card = Fintype.card V := by
  let S : Finset V := G.neighborFinset v
  let R : Finset V := Finset.univ \ insert v S
  have hinsert_card : (insert v S).card = 1 + G.degree v := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree, add_comm]
  have hR_sum : (insert v S).card + R.card = Fintype.card V := by
    rw [add_comm]; simpa [R] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hdisj : (S : Set V).PairwiseDisjoint (fun a ↦ G.neighborFinset a ∩ R) := by
    intro a ha b hb hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro r hra hrb
    simp only [Finset.mem_inter, G.mem_neighborFinset, R, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, true_and, not_or] at hra hrb
    rw [Finset.mem_coe, G.mem_neighborFinset] at ha hb
    exact hsq (Ne.symm hra.2.1) hab ha hra.1 hrb.1.symm hb.symm
  have hR_ge_each : ∀ a ∈ S, 1 ≤ (G.neighborFinset a ∩ R).card := fun a ha ↦ by
    have hva : G.Adj v a := (G.mem_neighborFinset v a).mp ha
    have hsub : G.neighborFinset a ⊆
        insert v ((G.neighborFinset a ∩ S) ∪ (G.neighborFinset a ∩ R)) := fun w hw ↦ by
      by_cases hwv : w = v <;> by_cases hwS : w ∈ S <;> simp [R, hw, hwv, hwS]
    have hcard_a : G.degree a ≤
        1 + (G.neighborFinset a ∩ S).card + (G.neighborFinset a ∩ R).card := by
      rw [← G.card_neighborFinset_eq_degree]
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le v ((G.neighborFinset a ∩ S) ∪ (G.neighborFinset a ∩ R))
      have h3 := Finset.card_union_le (G.neighborFinset a ∩ S) (G.neighborFinset a ∩ R)
      omega
    have hinter_le : (G.neighborFinset a ∩ S).card ≤ 1 := card_inter_neighborFinset_le_one hsq hva
    have hdeg_a := hdeg a; omega
  have hS_le_R : G.degree v ≤ R.card := by
    calc G.degree v = S.card := (G.card_neighborFinset_eq_degree v).symm
      _ = ∑ _a ∈ S, 1 := by simp
      _ ≤ ∑ a ∈ S, (G.neighborFinset a ∩ R).card := Finset.sum_le_sum hR_ge_each
      _ = (S.biUnion fun a ↦ G.neighborFinset a ∩ R).card := (Finset.card_biUnion hdisj).symm
      _ ≤ R.card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
  exact ⟨hS_le_R, by rw [← hinsert_card]; exact hR_sum⟩

private lemma eight_le_card_of_squarefree_three_le_degree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V}
    (hsq : ∀ {a b c d : V}, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    (hdeg : ∀ [DecidableRel G.Adj] (v : V), 3 ≤ G.degree v) :
    8 ≤ Fintype.card V := by
  classical
  by_contra hlt
  have hle7 : Fintype.card V ≤ 7 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  have hdeg_eq3 : ∀ v : V, G.degree v = 3 := fun v ↦ by
    obtain ⟨h1, h2⟩ := degree_le_card_sdiff_insert hsq (fun w ↦ hdeg w) v
    have h3 := hdeg v; omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨h1, h2⟩ := degree_le_card_sdiff_insert hsq (fun w ↦ hdeg w) v₀
  have hcard7 : Fintype.card V = 7 := by have hv₀ := hdeg_eq3 v₀; omega
  have hhand := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg_eq3, Finset.sum_const, Finset.card_univ, hcard7, smul_eq_mul] at hhand; omega

/-- Every finite Kochen–Specker graph in dimension `3` over any `RCLike` field `𝕜` has at least
`8` vertices. -/
theorem eight_le_card_of_isKSGraph {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsKSGraph 𝕜 3 G) : 8 ≤ Fintype.card V := by
  classical
  obtain ⟨H, hH⟩ := hG.exists_isMinimalKSGraph_subgraph
  have hne : Nonempty H.verts := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    exact hH.1.2 ⟨fun v ↦ False.elim (hempty.false v),
      fun u ↦ False.elim (hempty.false u), fun s hs _ ↦ by
        have hpos : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; decide)
        exact hempty.false hpos.choose⟩
  have h8 : 8 ≤ Fintype.card H.verts :=
    eight_le_card_of_squarefree_three_le_degree (G := H.coe) hH.1.1.squarefree
      (fun v ↦ hH.three_le_degree v)
  exact h8.trans (Fintype.card_subtype_le _)

/-- Every Kochen–Specker vector system in dimension `3` over any `RCLike` field `𝕜` contains at
least `8` vectors. -/
theorem eight_le_card_of_isKSVectorSystem {𝕜 : Type*} [RCLike 𝕜]
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} (hS : IsKSVectorSystem 𝕜 S) : 8 ≤ S.card := by
  have hKS : IsKSGraph 𝕜 3
      (orthogonalityGraphVec 𝕜 (Subtype.val : ↥S → EuclideanSpace 𝕜 (Fin 3))) :=
    ⟨orthogonallyEmbeddable_orthogonalityGraphVec hS.1, hS.2⟩
  simpa only [Fintype.card_coe] using eight_le_card_of_isKSGraph hKS

end EightVertexBound

end PaperLib.SimpleGraph
