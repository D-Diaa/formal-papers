module

public import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber

import Mathlib.Data.Set.Card

/-!
# $k$-Plane Simple Drawings and Maximum Planar Drawing Subgraphs

This module defines $k$-plane simple topological drawings (`SimpleGraph.IsKPlaneDrawing`) and
maximum-edge planar drawing subgraphs (`SimpleGraph.IsMaxPlanarDrawingSubgraph`) on canonical
`SimpleGraph` carriers drawn in `ℂ`, and develops their foundational API under standard Lean
axioms:
- planarity equivalence at `k = 0`, monotonicity in `k` and under spanning subgraphs, and degree
  characterization in terms of crossing edge pairs;
- existence of maximum planar drawing subgraphs for every good topological drawing of a finite
  graph, equality when the ambient drawing is already planar, crossing witnesses for edges outside
  the maximal planar subgraph, and automatic containment of every uncrossed spanning subgraph.

## Main declarations

- `SimpleGraph.IsKPlaneDrawing`, `SimpleGraph.isKPlaneDrawing_def`,
  `SimpleGraph.isKPlaneDrawing_iff`, `SimpleGraph.IsKPlaneDrawing.isSimpleDrawing`,
  `SimpleGraph.IsKPlaneDrawing.isGoodDrawing`,
  `SimpleGraph.IsKPlaneDrawing.subsingleton_inter_image_Ioo`,
  `SimpleGraph.IsKPlaneDrawing.mono_k`, `SimpleGraph.IsKPlaneDrawing.mono`,
  `SimpleGraph.IsPlanarDrawing.isKPlaneDrawing`,
  `SimpleGraph.isKPlaneDrawing_zero_iff_isPlanarDrawing`,
  `SimpleGraph.IsKPlaneDrawing.of_pairWise_atMostOne_crossing`.
- `SimpleGraph.IsMaxPlanarDrawingSubgraph`, `SimpleGraph.isMaxPlanarDrawingSubgraph_def`,
  `SimpleGraph.isMaxPlanarDrawingSubgraph_iff`, `SimpleGraph.IsMaxPlanarDrawingSubgraph.le`,
  `SimpleGraph.IsMaxPlanarDrawingSubgraph.isPlanarDrawing`,
  `SimpleGraph.exists_isMaxPlanarDrawingSubgraph`,
  `SimpleGraph.IsMaxPlanarDrawingSubgraph.eq_of_isPlanarDrawing`,
  `SimpleGraph.IsMaxPlanarDrawingSubgraph.exists_edgePairCrosses_of_mem_sdiff`,
  `SimpleGraph.le_of_isMaxPlanarDrawingSubgraph_of_uncrossed`.
-/

public section

namespace SimpleGraph

open Complex Function Set Topology
open scoped unitInterval

section KPlaneDrawings

variable {V : Type*}

/-- A topological drawing `(ν, γ)` of `G` in `ℂ` is **$k$-plane** (`SimpleGraph.IsKPlaneDrawing`)
when it is a simple topological drawing (`SimpleGraph.IsSimpleDrawing`), every pair of distinct
edges shares at most one interior crossing point, and every edge participates in at most `k`
interior crossings with distinct edges. -/
def IsKPlaneDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (k : ℕ) : Prop :=
  G.IsSimpleDrawing ν γ ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
        ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).Subsingleton) ∧
    ∀ ⦃u v : V⦄ (h : G.Adj u v),
      {q : Sym2 V × ℂ | ∃ (u' v' : V) (h' : G.Adj u' v'),
        q.1 = s(u', v') ∧ s(u, v) ≠ s(u', v') ∧
          q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.ncard ≤ k

/-- Definitional expansion of `SimpleGraph.IsKPlaneDrawing`. -/
theorem isKPlaneDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (k : ℕ) :
    G.IsKPlaneDrawing ν γ k = (G.IsSimpleDrawing ν γ ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) →
          ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).Subsingleton) ∧
      ∀ ⦃u v : V⦄ (h : G.Adj u v),
        {q : Sym2 V × ℂ | ∃ (u' v' : V) (h' : G.Adj u' v'),
          q.1 = s(u', v') ∧ s(u, v) ≠ s(u', v') ∧
            q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.ncard ≤ k) := by
  rfl

/-- Characterization of `SimpleGraph.IsKPlaneDrawing`. -/
@[grind =]
theorem isKPlaneDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {k : ℕ} :
    G.IsKPlaneDrawing ν γ k ↔ G.IsSimpleDrawing ν γ ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) →
          ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).Subsingleton) ∧
      ∀ ⦃u v : V⦄ (h : G.Adj u v),
        {q : Sym2 V × ℂ | ∃ (u' v' : V) (h' : G.Adj u' v'),
          q.1 = s(u', v') ∧ s(u, v) ≠ s(u', v') ∧
            q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.ncard ≤ k := by
  rfl

/-- Every $k$-plane drawing is a simple topological drawing. -/
theorem IsKPlaneDrawing.isSimpleDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {k : ℕ}
    (hD : G.IsKPlaneDrawing ν γ k) : G.IsSimpleDrawing ν γ :=
  (isKPlaneDrawing_iff.mp hD).1

/-- Every $k$-plane drawing is a good topological drawing. -/
theorem IsKPlaneDrawing.isGoodDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {k : ℕ}
    (hD : G.IsKPlaneDrawing ν γ k) : G.IsGoodDrawing ν γ :=
  hD.isSimpleDrawing.isGoodDrawing

/-- In a $k$-plane drawing, any two distinct edges intersect in at most one open-interior
point. -/
theorem IsKPlaneDrawing.subsingleton_inter_image_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {k : ℕ}
    (hD : G.IsKPlaneDrawing ν γ k) {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).Subsingleton :=
  (isKPlaneDrawing_iff.mp hD).2.1 h₁ h₂ hne

/-- Monotonicity of `SimpleGraph.IsKPlaneDrawing` in the crossing bound `k`. -/
theorem IsKPlaneDrawing.mono_k {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {k₁ k₂ : ℕ}
    (hD : G.IsKPlaneDrawing ν γ k₁) (hk : k₁ ≤ k₂) : G.IsKPlaneDrawing ν γ k₂ := by
  rw [isKPlaneDrawing_iff] at hD ⊢
  exact ⟨hD.1, hD.2.1, fun _ _ h ↦ (hD.2.2 h).trans hk⟩

private lemma finite_edgeCrossings [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ)
    {u v : V} (h : G.Adj u v) :
    {q : Sym2 V × ℂ | ∃ (u' v' : V) (h' : G.Adj u' v'),
      q.1 = s(u', v') ∧ s(u, v) ≠ s(u', v') ∧
        q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.Finite := by
  let S : Set (Sym2 V × ℂ) :=
    ⋃ (u' : V) (v' : V) (h' : G.Adj u' v') (_ : s(u, v) ≠ s(u', v')),
      ({s(u', v')} : Set (Sym2 V)) ×ˢ ((γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1))
  have hS_fin : S.Finite := by
    refine Set.finite_iUnion fun u' ↦ Set.finite_iUnion fun v' ↦
      Set.finite_iUnion fun h' ↦ Set.finite_iUnion fun hne ↦ ?_
    exact (Set.finite_singleton _).prod ((isSimpleDrawing_iff.mp hD).2.1 h h' hne)
  refine hS_fin.subset ?_
  rintro ⟨e, z⟩ ⟨u', v', h', rfl, hne, hz⟩
  exact mem_iUnion.mpr ⟨u', mem_iUnion.mpr ⟨v', mem_iUnion.mpr ⟨h', mem_iUnion.mpr
    ⟨hne, mem_singleton _, hz⟩⟩⟩⟩

/-- Restricting a $k$-plane drawing of a finite graph `G` to a spanning subgraph `H ≤ G`. -/
theorem IsKPlaneDrawing.mono [Finite V] {H G : SimpleGraph V} (hle : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {k : ℕ}
    (hD : G.IsKPlaneDrawing ν γ k) :
    H.IsKPlaneDrawing ν (fun _ _ h ↦ γ (hle h)) k := by
  have hS := hD.isSimpleDrawing
  rw [isKPlaneDrawing_iff] at hD ⊢
  refine ⟨?_, fun _ _ _ _ h₁ h₂ hne ↦ hD.2.1 (hle h₁) (hle h₂) hne, fun _ _ h ↦ ?_⟩
  · rw [isSimpleDrawing_iff] at hS ⊢
    exact ⟨hS.1.mono hle, fun _ _ _ _ h₁ h₂ hne ↦ hS.2.1 (hle h₁) (hle h₂) hne,
      fun _ _ _ _ _ _ h₁ h₂ h₃ h12 h13 h23 ↦ hS.2.2 (hle h₁) (hle h₂) (hle h₃) h12 h13 h23⟩
  · refine (Set.ncard_le_ncard ?_ (finite_edgeCrossings hS (hle h))).trans (hD.2.2 (hle h))
    rintro q ⟨u', v', h', hq1, hne, hz⟩
    exact ⟨u', v', hle h', hq1, hne, hz⟩

/-- Every topological planar drawing is $k$-plane for every `k : ℕ`. -/
theorem IsPlanarDrawing.isKPlaneDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) (k : ℕ) : G.IsKPlaneDrawing ν γ k := by
  rw [isKPlaneDrawing_iff]
  refine ⟨hD.isSimpleDrawing, fun _ _ _ _ h₁ h₂ hne ↦ ?_, fun u v h ↦ ?_⟩
  · rw [Set.disjoint_iff_inter_eq_empty.mp (hD.disjoint_image_Ioo h₁ h₂ hne)]
    exact Set.subsingleton_empty
  · have hempty : {q : Sym2 V × ℂ | ∃ (u' v' : V) (h' : G.Adj u' v'),
        q.1 = s(u', v') ∧ s(u, v) ≠ s(u', v') ∧
          q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)} = ∅ := by
      ext ⟨e, z⟩
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨u', v', h', _, hne, hz⟩
      exact Set.disjoint_left.mp (hD.disjoint_image_Ioo h h' hne) hz.1 hz.2
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le k

/-- On a finite vertex set, a topological drawing is $0$-plane if and only if it is planar. -/
@[simp]
theorem isKPlaneDrawing_zero_iff_isPlanarDrawing [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    G.IsKPlaneDrawing ν γ 0 ↔ G.IsPlanarDrawing ν γ := by
  refine ⟨fun hD ↦ ?_, fun hP ↦ hP.isKPlaneDrawing 0⟩
  have hG := hD.isGoodDrawing
  have hS := hD.isSimpleDrawing
  rw [isPlanarDrawing_iff]
  refine ⟨hG.injective_vertex, fun _ _ h ↦ hG.injective_arc h, fun _ _ h ↦ hG.range_symm h,
    fun _ _ h w ↦ hG.vertex_notMem_image_Ioo h w, fun u v u' v' h h' hne ↦ ?_⟩
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have h0 := (isKPlaneDrawing_iff.mp hD).2.2 h
  have hempty : {q : Sym2 V × ℂ | ∃ (a b : V) (hab : G.Adj a b),
      q.1 = s(a, b) ∧ s(u, v) ≠ s(a, b) ∧
        q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ hab '' Ioo (0 : I) 1)} = ∅ :=
    (Set.ncard_eq_zero (finite_edgeCrossings hS h)).mp (Nat.eq_zero_of_le_zero h0)
  have hmem : (s(u', v'), z) ∈ {q : Sym2 V × ℂ | ∃ (a b : V) (hab : G.Adj a b),
      q.1 = s(a, b) ∧ s(u, v) ≠ s(a, b) ∧
        q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ hab '' Ioo (0 : I) 1)} :=
    ⟨u', v', h', rfl, hne, hz1, hz2⟩
  rw [hempty] at hmem
  exact hmem

/-- Ergonomic constructor for `SimpleGraph.IsKPlaneDrawing`: on a finite vertex type, a simple
drawing in which distinct edges intersect in at most one interior point is $k$-plane whenever
every edge crosses at most `k` other edges. -/
theorem IsKPlaneDrawing.of_pairWise_atMostOne_crossing [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {k : ℕ}
    (hS : G.IsSimpleDrawing ν γ)
    (hsub : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
        ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).Subsingleton)
    (hdeg : ∀ e ∈ G.edgeSet, {f ∈ G.edgeSet | G.EdgePairCrosses ν γ s(e, f)}.ncard ≤ k) :
    G.IsKPlaneDrawing ν γ k := by
  rw [isKPlaneDrawing_iff]
  refine ⟨hS, hsub, fun u v h ↦ ?_⟩
  let A : Set (Sym2 V × ℂ) := {q : Sym2 V × ℂ | ∃ (u' v' : V) (h' : G.Adj u' v'),
    q.1 = s(u', v') ∧ s(u, v) ≠ s(u', v') ∧
      q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}
  let B : Set (Sym2 V) := {f ∈ G.edgeSet | G.EdgePairCrosses ν γ s(s(u, v), f)}
  have hG := hS.isGoodDrawing
  have hmaps : MapsTo Prod.fst A B := by
    rintro ⟨e, z⟩ ⟨u', v', h', rfl, hne, hz⟩
    exact ⟨h', (hG.edgePairCrosses_mk_iff h h').mpr ⟨hne, z, hz⟩⟩
  have hinj : InjOn Prod.fst A := by
    rintro ⟨e₁, z₁⟩ ⟨u₁, v₁, h₁, rfl, hne₁, hz₁⟩ ⟨e₂, z₂⟩ ⟨u₂, v₂, h₂, rfl, hne₂, hz₂⟩ hfst
    dsimp only at hfst
    have hz₂' : z₂ ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h₁ '' Ioo (0 : I) 1) := by
      refine ⟨hz₂.1, ?_⟩
      exact (hG.image_Ioo_eq_of_mk_eq h₁ h₂ hfst) ▸ hz₂.2
    exact Prod.ext hfst (hsub h h₁ hne₁ hz₁ hz₂')
  have hcard : A.ncard ≤ B.ncard :=
    Set.ncard_le_ncard_of_injOn Prod.fst hmaps hinj (Set.toFinite B)
  exact hcard.trans (hdeg s(u, v) h)

/-- A spanning subgraph `H ≤ G` is a **maximum planar drawing subgraph** of `G` in `(ν, γ)`
when the restricted drawing on `H` is planar and maximizes `H.edgeSet.ncard` among all spanning
subgraphs of `G` whose restricted drawing is planar. -/
def IsMaxPlanarDrawingSubgraph (G H : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  ∃ hHG : H ≤ G, H.IsPlanarDrawing ν (fun _ _ h ↦ γ (hHG h)) ∧
    ∀ (H' : SimpleGraph V) (hH'G : H' ≤ G),
      H'.IsPlanarDrawing ν (fun _ _ h ↦ γ (hH'G h)) → H'.edgeSet.ncard ≤ H.edgeSet.ncard

/-- Definitional expansion of `SimpleGraph.IsMaxPlanarDrawingSubgraph`. -/
theorem isMaxPlanarDrawingSubgraph_def (G H : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    G.IsMaxPlanarDrawingSubgraph H ν γ =
      (∃ hHG : H ≤ G, H.IsPlanarDrawing ν (fun _ _ h ↦ γ (hHG h)) ∧
        ∀ (H' : SimpleGraph V) (hH'G : H' ≤ G),
          H'.IsPlanarDrawing ν (fun _ _ h ↦ γ (hH'G h)) →
            H'.edgeSet.ncard ≤ H.edgeSet.ncard) := by
  rfl

/-- Characterization of `SimpleGraph.IsMaxPlanarDrawingSubgraph`. -/
@[simp, grind =]
theorem isMaxPlanarDrawingSubgraph_iff {G H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    G.IsMaxPlanarDrawingSubgraph H ν γ ↔
      ∃ hHG : H ≤ G, H.IsPlanarDrawing ν (fun _ _ h ↦ γ (hHG h)) ∧
        ∀ (H' : SimpleGraph V) (hH'G : H' ≤ G),
          H'.IsPlanarDrawing ν (fun _ _ h ↦ γ (hH'G h)) →
            H'.edgeSet.ncard ≤ H.edgeSet.ncard := by
  rfl

/-- Subgraph containment extracted from `SimpleGraph.IsMaxPlanarDrawingSubgraph`. -/
theorem IsMaxPlanarDrawingSubgraph.le {G H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ) : H ≤ G :=
  (isMaxPlanarDrawingSubgraph_iff.mp hMax).1

/-- Planarity of the restricted drawing extracted from
`SimpleGraph.IsMaxPlanarDrawingSubgraph`. -/
theorem IsMaxPlanarDrawingSubgraph.isPlanarDrawing {G H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ) :
    H.IsPlanarDrawing ν (fun _ _ h ↦ γ (hMax.le h)) :=
  (isMaxPlanarDrawingSubgraph_iff.mp hMax).2.1

/-- Every good topological drawing of a finite simple graph admits a maximum planar drawing
subgraph. -/
theorem exists_isMaxPlanarDrawingSubgraph [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ) :
    ∃ H : SimpleGraph V, G.IsMaxPlanarDrawingSubgraph H ν γ := by
  let S : Set ℕ := {m : ℕ | ∃ (H : SimpleGraph V) (hHG : H ≤ G),
    H.IsPlanarDrawing ν (fun _ _ h ↦ γ (hHG h)) ∧ H.edgeSet.ncard = m}
  have hbot_plan : (⊥ : SimpleGraph V).IsPlanarDrawing ν
      (fun _ _ h ↦ γ ((bot_le : (⊥ : SimpleGraph V) ≤ G) h)) := by
    rw [isPlanarDrawing_iff]
    exact ⟨hD.injective_vertex, fun _ _ h ↦ by simp at h,
      fun _ _ h ↦ by simp at h, fun _ _ h ↦ by simp at h,
      fun _ _ _ _ h ↦ by simp at h⟩
  have hSne : S.Nonempty := ⟨0, ⊥, bot_le, hbot_plan, by simp⟩
  have hSbdd : BddAbove S := by
    refine ⟨G.edgeSet.ncard, ?_⟩
    rintro m ⟨H, hHG, _, rfl⟩
    exact Set.ncard_le_ncard (edgeSet_mono hHG) (Set.toFinite G.edgeSet)
  obtain ⟨H, hHG, hHplan, hHm⟩ := Nat.sSup_mem hSne hSbdd
  refine ⟨H, hHG, hHplan, fun H' hH'G hH'plan ↦ ?_⟩
  rw [hHm]
  exact le_csSup hSbdd ⟨H', hH'G, hH'plan, rfl⟩

/-- If `G` itself is planar in `(ν, γ)`, then every maximum planar drawing subgraph equals `G`. -/
theorem IsMaxPlanarDrawingSubgraph.eq_of_isPlanarDrawing [Finite V] {G H : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ) (hG : G.IsPlanarDrawing ν γ) : H = G := by
  obtain ⟨hHG, _, hmax⟩ := isMaxPlanarDrawingSubgraph_iff.mp hMax
  have hle : G.edgeSet.ncard ≤ H.edgeSet.ncard := hmax G le_rfl hG
  have heq : H.edgeSet = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le (edgeSet_mono hHG) hle (Set.toFinite G.edgeSet)
  exact SimpleGraph.edgeSet_inj.mp heq

/-- In any good drawing of a finite graph `G` with maximum planar drawing subgraph `H`, every
edge of `G \ H` crosses at least one edge of `H`. -/
theorem IsMaxPlanarDrawingSubgraph.exists_edgePairCrosses_of_mem_sdiff [Finite V]
    {G H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsGoodDrawing ν γ) (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ)
    {e : Sym2 V} (he : e ∈ G.edgeSet \ H.edgeSet) :
    ∃ f ∈ H.edgeSet, G.EdgePairCrosses ν γ s(e, f) := by
  obtain ⟨hHG, hHplan, hmax⟩ := isMaxPlanarDrawingSubgraph_iff.mp hMax
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he.1
  have huv_notH : ¬ H.Adj u v := he.2
  by_contra hno
  push Not at hno
  let H' : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hH'_le : H' ≤ G := sup_le hHG (by
    intro a b hab
    rw [fromEdgeSet_adj] at hab
    rcases Sym2.eq_iff.mp hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv
    · exact huv.symm)
  have hH'_plan : H'.IsPlanarDrawing ν (fun _ _ h ↦ γ (hH'_le h)) := by
    rw [isPlanarDrawing_iff]
    refine ⟨hD.injective_vertex, fun _ _ h ↦ hD.injective_arc (hH'_le h),
      fun _ _ h ↦ hD.range_symm (hH'_le h),
      fun _ _ h w ↦ hD.vertex_notMem_image_Ioo (hH'_le h) w, fun a b c d hab hcd hne ↦ ?_⟩
    rcases hab with habH | habE <;> rcases hcd with hcdH | hcdE
    · exact hHplan.disjoint_image_Ioo habH hcdH hne
    · rw [fromEdgeSet_adj] at hcdE
      have hcd_eq : s(c, d) = s(u, v) := hcdE.1
      rw [hD.image_Ioo_eq_of_mk_eq (hH'_le (Or.inr hcdE)) huv hcd_eq]
      refine Set.disjoint_iff_inter_eq_empty.mpr ?_
      by_contra hne_int
      have hne_int' :
          ((γ huv '' Ioo (0 : I) 1) ∩ (γ (hHG habH) '' Ioo (0 : I) 1)).Nonempty := by
        rw [Set.inter_comm]
        exact Set.nonempty_iff_ne_empty.mpr hne_int
      exact hno s(a, b) habH ((hD.edgePairCrosses_mk_iff huv (hHG habH)).mpr
        ⟨fun hEq ↦ hne (hEq.symm.trans hcd_eq.symm), hne_int'⟩)
    · rw [fromEdgeSet_adj] at habE
      have hab_eq : s(a, b) = s(u, v) := habE.1
      rw [hD.image_Ioo_eq_of_mk_eq (hH'_le (Or.inr habE)) huv hab_eq]
      refine Set.disjoint_iff_inter_eq_empty.mpr ?_
      by_contra hne_int
      exact hno s(c, d) hcdH ((hD.edgePairCrosses_mk_iff huv (hHG hcdH)).mpr
        ⟨fun hEq ↦ hne (hab_eq.trans hEq), Set.nonempty_iff_ne_empty.mpr hne_int⟩)
    · rw [fromEdgeSet_adj] at habE hcdE
      exact (hne (habE.1.trans hcdE.1.symm)).elim
  have hH'_edges : H'.edgeSet = insert s(u, v) H.edgeSet := by
    ext x
    induction x using Sym2.ind with | _ a b =>
    simp only [H', edgeSet_sup, edgeSet_fromEdgeSet, mem_union, mem_sdiff, mem_singleton_iff,
      mem_insert_iff]
    constructor
    · rintro (h1 | ⟨h2, _⟩)
      · exact Or.inr h1
      · exact Or.inl h2
    · rintro (hEq | h2)
      · right
        refine ⟨hEq, ?_⟩
        rw [hEq]
        change ¬ s(u, v).IsDiag
        simp [huv.ne]
      · exact Or.inl h2
  have hlt : H.edgeSet.ncard < H'.edgeSet.ncard := by
    rw [hH'_edges, Set.ncard_insert_of_notMem huv_notH (Set.toFinite H.edgeSet)]
    omega
  exact (not_lt_of_ge (hmax H' hH'_le hH'_plan)) hlt

/-- If a spanning subgraph `H₀ ≤ G` has no edge crossing any edge of `G` in `(ν, γ)`, then
`H₀ ≤ H` for every maximum planar drawing subgraph `H` of `G`. -/
theorem le_of_isMaxPlanarDrawingSubgraph_of_uncrossed [Finite V] {G H₀ H : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsGoodDrawing ν γ) (hH₀G : H₀ ≤ G)
    (huncross : ∀ e ∈ H₀.edgeSet, ∀ f ∈ G.edgeSet, ¬ G.EdgePairCrosses ν γ s(e, f))
    (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ) : H₀ ≤ H := by
  intro u v huv₀
  by_contra huv_notH
  obtain ⟨f, hfH, hcross⟩ :=
    hMax.exists_edgePairCrosses_of_mem_sdiff hD (e := s(u, v)) ⟨hH₀G huv₀, huv_notH⟩
  exact huncross s(u, v) huv₀ f (edgeSet_mono hMax.le hfH) hcross

end KPlaneDrawings

end SimpleGraph
