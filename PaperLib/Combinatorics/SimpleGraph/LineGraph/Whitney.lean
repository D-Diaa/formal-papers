/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Whitney's Isomorphism Theorem for Line Graphs

This module proves **Whitney's Isomorphism Theorem** for finite simple graphs and derives the
connected and disconnected vertex-count rigidity bounds under line-graph isomorphisms:

1. **Odd triangles and canonical Krausz reconstruction (`|V| ≥ 5`)**: intrinsic odd-triangle
   maximal cliques and the canonical Krausz partition recovering root-graph vertices of degree
   at least `2` and degree `1` from `G.lineGraph`.
2. **Small connected graphs (`|V| ≤ 4`) and Whitney's theorem**: order-four barrier, small-graph
   classification, and the full `{K_3, K_{1,3}}` dichotomy.
3. **Disconnected extension and `[Nontrivial]` witnesses**: componentwise vertex-count rigidity
   without isolated vertices, the `{K_3, K_{1,3}}` exception, and a `5`-vertex rigidity witness.

## Main declarations

- `PaperLib.SimpleGraph.IsOddTriangle`, `PaperLib.SimpleGraph.oddTriangleMaxCliques`,
  `PaperLib.SimpleGraph.canonicalKrauszPartition`,
  `PaperLib.SimpleGraph.isOddTriangle_lineGraph_iff`,
  `PaperLib.SimpleGraph.canonicalKrauszPartition_lineGraph_eq`,
  `PaperLib.SimpleGraph.exists_iso_of_lineGraph_iso_of_five_le`.
- `PaperLib.SimpleGraph.card_le_four_of_lineGraph_iso`, `PaperLib.SimpleGraph.lineGraph_iso_iff`,
  `PaperLib.SimpleGraph.lineGraph_iso_iff_of_preconnected`,
  `PaperLib.SimpleGraph.card_le_of_lineGraph_iso`,
  `PaperLib.SimpleGraph.card_le_of_lineGraph_iso_of_not_isIsolated`.
- `PaperLib.SimpleGraph.lineGraph_completeGraph_fin_three_iso_starGraph_fin_four`,
  `PaperLib.SimpleGraph.fiveVertexRigidityGraph`,
  `PaperLib.SimpleGraph.connected_fiveVertexRigidityGraph`,
  `PaperLib.SimpleGraph.fiveVertexRigidityGraph_rigidity`,
  `PaperLib.SimpleGraph.isEmpty_fiveVertexRigidityGraph_lineGraph_iso_pathGraph_five`.

## References

* Hassler Whitney, *Congruent Graphs and the Connectivity of Graphs*, American Journal of
  Mathematics (1932), DOI `10.2307/2371086`.
* Frank Harary and C. St. J. A. Nash-Williams, *On Eulerian and Hamiltonian Graphs and Line
  Graphs*, Canadian Mathematical Bulletin (1965), DOI `10.4153/cmb-1965-051-3`.
* Michael Doob, *An interrelation between line graphs, eigenvalues, and matroids*, Journal of
  Combinatorial Theory, Series B (1973), DOI `10.1016/0095-8956(73)90030-0`.
* Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer New York
  (1998), DOI `10.1007/978-1-4612-0619-4`.
* Lowell W. Beineke and Jay S. Bagga, *Line Graphs and Line Digraphs*, Developments in
  Mathematics, Springer International Publishing (2021), DOI `10.1007/978-3-030-81386-4`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset

/-! ### 1. Odd Triangles and Canonical Krausz Reconstruction (`|V| ≥ 5`) -/

section OddTriangles

variable {α β V V₁ V₂ : Type*}

/-- A `3`-clique `T` in a simple graph `K` is an *odd triangle* if some vertex `x ∉ T` has an odd
number (`1` or `3`) of neighbors in `T`. -/
@[expose] def IsOddTriangle (K : SimpleGraph α) (T : Finset α) : Prop :=
  K.IsNClique 3 T ∧ ∃ x : α, x ∉ T ∧ Odd ({y : α | y ∈ T ∧ K.Adj x y}.ncard)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsOddTriangle`. -/
lemma isOddTriangle_def (K : SimpleGraph α) (T : Finset α) :
    IsOddTriangle K T =
      (K.IsNClique 3 T ∧ ∃ x : α, x ∉ T ∧ Odd ({y : α | y ∈ T ∧ K.Adj x y}.ncard)) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsOddTriangle`. -/
@[grind =]
theorem isOddTriangle_iff {K : SimpleGraph α} {T : Finset α} :
    IsOddTriangle K T ↔
      K.IsNClique 3 T ∧ ∃ x : α, x ∉ T ∧ Odd ({y : α | y ∈ T ∧ K.Adj x y}.ncard) :=
  Iff.rfl

/-- Graph isomorphisms preserve odd triangles. -/
theorem Iso.isOddTriangle_map_iff {K₁ : SimpleGraph α} {K₂ : SimpleGraph β}
    (φ : K₁ ≃g K₂) {T : Finset α} :
    IsOddTriangle K₂ (T.map φ.toEquiv.toEmbedding) ↔ IsOddTriangle K₁ T := by
  have himg : ∀ x : α,
      {z : β | z ∈ T.map φ.toEquiv.toEmbedding ∧ K₂.Adj (φ x) z} =
        φ '' {y : α | y ∈ T ∧ K₁.Adj x y} := by
    intro x
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
      Set.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hadj⟩
      exact ⟨y, ⟨hy, φ.map_adj_iff.mp hadj⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hadj⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, φ.map_adj_iff.mpr hadj⟩
  constructor
  · rintro ⟨hT, z, hz, hodd⟩
    refine ⟨?_, φ.symm z, fun hmem ↦ hz (Finset.mem_map.mpr ⟨φ.symm z, hmem, by simp⟩), ?_⟩
    · refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
      · have ha' : φ a ∈ T.map φ.toEquiv.toEmbedding := Finset.mem_map.mpr ⟨a, ha, rfl⟩
        have hb' : φ b ∈ T.map φ.toEquiv.toEmbedding := Finset.mem_map.mpr ⟨b, hb, rfl⟩
        exact φ.map_adj_iff.mp (hT.1 ha' hb' (φ.injective.ne hab))
      · simpa [Finset.card_map] using hT.card_eq
    · have hnc : ({z' : β | z' ∈ T.map φ.toEquiv.toEmbedding ∧
          K₂.Adj (φ (φ.symm z)) z'}).ncard =
          ({y : α | y ∈ T ∧ K₁.Adj (φ.symm z) y}).ncard := by
        rw [himg (φ.symm z), Set.ncard_image_of_injective _ φ.injective]
      rw [← hnc]
      simpa using hodd
  · rintro ⟨hT, x, hx, hodd⟩
    refine ⟨?_, φ x, fun hmem ↦ ?_, ?_⟩
    · refine ⟨fun a ha b hb hab ↦ ?_, by simp [hT.card_eq]⟩
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.toEmbedding_apply,
        RelIso.coe_fn_toEquiv] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact φ.map_adj_iff.mpr (hT.1 ha' hb' (ne_of_apply_ne φ hab))
    · simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      exact hx (φ.injective hyx ▸ hy)
    · rw [himg x, Set.ncard_image_of_injective _ φ.injective]
      exact hodd

/-- The set of all maximal cliques of `K` that contain at least one odd triangle. -/
@[expose] def oddTriangleMaxCliques (K : SimpleGraph α) : Set (Set α) :=
  {C : Set α | Maximal K.IsClique C ∧ ∃ T : Finset α, IsOddTriangle K T ∧ (T : Set α) ⊆ C}

/-- Definitional expansion of `PaperLib.SimpleGraph.oddTriangleMaxCliques`. -/
lemma oddTriangleMaxCliques_def (K : SimpleGraph α) :
    oddTriangleMaxCliques K =
      {C : Set α | Maximal K.IsClique C ∧ ∃ T : Finset α, IsOddTriangle K T ∧ (T : Set α) ⊆ C} :=
  rfl

/-- Graph isomorphisms push `PaperLib.SimpleGraph.oddTriangleMaxCliques` forward by image. -/
theorem Iso.oddTriangleMaxCliques_image {K₁ : SimpleGraph α} {K₂ : SimpleGraph β}
    (φ : K₁ ≃g K₂) :
    oddTriangleMaxCliques K₂ = (fun C ↦ φ '' C) '' oddTriangleMaxCliques K₁ := by
  have hmax : ∀ C : Set α, Maximal K₂.IsClique (φ '' C) ↔ Maximal K₁.IsClique C := by
    intro C
    constructor
    · rintro ⟨hC, hmax⟩
      refine ⟨fun x hx y hy hxy ↦ φ.map_adj_iff.mp (hC ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        (φ.injective.ne hxy)), fun D hD hCD x hx ↦ ?_⟩
      have hD' : K₂.IsClique (φ '' D) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact φ.map_adj_iff.mpr (hD ha hb (ne_of_apply_ne φ hab))
      obtain ⟨y, hy, hyx⟩ := hmax hD' (Set.image_mono hCD) ⟨x, hx, rfl⟩
      exact (φ.injective hyx) ▸ hy
    · rintro ⟨hC, hmax⟩
      refine ⟨?_, fun D hD hCD x hx ↦ ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        exact φ.map_adj_iff.mpr (hC hx hy (ne_of_apply_ne φ hxy))
      have hD' : K₁.IsClique (φ.symm '' D) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact φ.symm.map_adj_iff.mpr (hD ha hb (ne_of_apply_ne φ.symm hab))
      have hCD' : C ⊆ φ.symm '' D := by
        intro u hu
        exact ⟨φ u, hCD (Set.mem_image_of_mem φ hu), φ.left_inv u⟩
      have hx' : φ.symm x ∈ C := hmax hD' hCD' (Set.mem_image_of_mem φ.symm hx)
      exact ⟨φ.symm x, hx', φ.right_inv x⟩
  ext D
  simp only [oddTriangleMaxCliques, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hmaxD, T, hT, hTD⟩
    let C : Set α := φ.symm '' D
    have hD_eq : φ '' C = D := by ext z; simp [C]
    refine ⟨C, ⟨(hmax C).mp (hD_eq.symm ▸ hmaxD), ?_⟩, hD_eq⟩
    let T₀ := T.map φ.symm.toEquiv.toEmbedding
    have hT₀ : IsOddTriangle K₁ T₀ := by
      have hmap : T₀.map φ.toEquiv.toEmbedding = T := by
        ext z; simp only [T₀, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
        exact ⟨by rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb,
          fun hz ↦ ⟨φ.symm z, ⟨z, hz, rfl⟩, by simp⟩⟩
      exact (Iso.isOddTriangle_map_iff φ).mp (hmap ▸ hT)
    refine ⟨T₀, hT₀, fun x hx ↦ ?_⟩
    simp only [T₀, Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hTD hy, rfl⟩
  · rintro ⟨C, ⟨hmaxC, T, hT, hTC⟩, rfl⟩
    refine ⟨(hmax C).mpr hmaxC, T.map φ.toEquiv.toEmbedding,
      (Iso.isOddTriangle_map_iff φ).mpr hT, ?_⟩
    intro z hz
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv] at hz
    obtain ⟨x, hx, rfl⟩ := hz; exact ⟨x, hTC hx, rfl⟩

/-- The canonical Krausz partition `𝒦(K)` of a simple graph `K`, consisting of all maximal cliques
containing an odd triangle together with all edges of `K` not covered by any such clique. -/
@[expose] def canonicalKrauszPartition (K : SimpleGraph α) : Set (Set α) :=
  oddTriangleMaxCliques K ∪
    {C : Set α | ∃ x y : α, K.Adj x y ∧
      (¬ ∃ M ∈ oddTriangleMaxCliques K, x ∈ M ∧ y ∈ M) ∧ C = {x, y}}

/-- Definitional expansion of `PaperLib.SimpleGraph.canonicalKrauszPartition`. -/
lemma canonicalKrauszPartition_def (K : SimpleGraph α) :
    canonicalKrauszPartition K =
      (oddTriangleMaxCliques K ∪
        {C : Set α | ∃ x y : α, K.Adj x y ∧
          (¬ ∃ M ∈ oddTriangleMaxCliques K, x ∈ M ∧ y ∈ M) ∧ C = {x, y}}) :=
  rfl

/-- Graph isomorphisms push `PaperLib.SimpleGraph.canonicalKrauszPartition` forward by image. -/
theorem Iso.canonicalKrauszPartition_image {K₁ : SimpleGraph α} {K₂ : SimpleGraph β}
    (φ : K₁ ≃g K₂) :
    canonicalKrauszPartition K₂ = (fun C ↦ φ '' C) '' canonicalKrauszPartition K₁ := by
  have himg_max := Iso.oddTriangleMaxCliques_image φ
  ext D
  simp only [canonicalKrauszPartition, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro (hM | ⟨x, y, hadj, hno, rfl⟩)
    · rw [himg_max] at hM; obtain ⟨M, hM₁, rfl⟩ := hM; exact ⟨M, Or.inl hM₁, rfl⟩
    · refine ⟨{φ.symm x, φ.symm y}, Or.inr ⟨φ.symm x, φ.symm y,
        φ.symm.map_adj_iff.mpr hadj, ?_, rfl⟩, by ext z; simp [eq_comm]⟩
      rintro ⟨M, hM₁, hx, hy⟩
      exact hno ⟨φ '' M, himg_max ▸ ⟨M, hM₁, rfl⟩,
        ⟨φ.symm x, hx, by simp⟩, ⟨φ.symm y, hy, by simp⟩⟩
  · rintro ⟨C, hC | ⟨x, y, hadj, hno, rfl⟩, rfl⟩
    · left; rw [himg_max]; exact ⟨C, hC, rfl⟩
    · right
      refine ⟨φ x, φ y, φ.map_adj_iff.mpr hadj, ?_, by ext z; simp⟩
      rintro ⟨M', hM', hx, hy⟩; rw [himg_max] at hM'
      obtain ⟨M, hM₁, rfl⟩ := hM'; obtain ⟨x', hx', hx_eq⟩ := hx; obtain ⟨y', hy', hy_eq⟩ := hy
      exact hno ⟨M, hM₁, (φ.injective hx_eq) ▸ hx', (φ.injective hy_eq) ▸ hy'⟩

private lemma Connected.exists_adj_mem_notMem {G : SimpleGraph V} (hG : G.Connected)
    {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  obtain ⟨p⟩ := hG u v
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons a b c hab p' ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hab⟩

/-- In a finite connected graph of order at least `5`, a triangle in `G.lineGraph` is an odd
triangle if and only if it is a star triangle. -/
theorem isOddTriangle_lineGraph_iff [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) {T : Finset G.edgeSet} :
    IsOddTriangle G.lineGraph T ↔
      G.lineGraph.IsNClique 3 T ∧ ∃ v : V, (T : Set G.edgeSet) ⊆ starEdges G v := by
  classical
  constructor
  · rintro ⟨hT, e, heT, hodd⟩
    refine ⟨hT, ?_⟩
    rcases triangle_lineGraph_cases hT with hstar | ⟨a, b, c, hab, hac, hbc, ha1, ha2, ha3, hT_eq⟩
    · exact hstar
    · exfalso
      have he_not_pair : ¬ (a ∈ (e : Sym2 V) ∧ b ∈ (e : Sym2 V)) ∧
          ¬ (a ∈ (e : Sym2 V) ∧ c ∈ (e : Sym2 V)) ∧
          ¬ (b ∈ (e : Sym2 V) ∧ c ∈ (e : Sym2 V)) :=
        ⟨fun ⟨ha, hb⟩ ↦ heT ((hT_eq e).mpr (Or.inl ((Sym2.mem_and_mem_iff hab).mp ⟨ha, hb⟩))),
         fun ⟨ha, hc⟩ ↦
           heT ((hT_eq e).mpr (Or.inr (Or.inl ((Sym2.mem_and_mem_iff hac).mp ⟨ha, hc⟩)))),
         fun ⟨hb, hc⟩ ↦
           heT ((hT_eq e).mpr (Or.inr (Or.inr ((Sym2.mem_and_mem_iff hbc).mp ⟨hb, hc⟩))))⟩
      have hsingle_even : ∀ {u v w : V} {huv : G.Adj u v} {huw : G.Adj u w},
          u ∈ (e : Sym2 V) → v ∉ (e : Sym2 V) → w ∉ (e : Sym2 V) → v ≠ w → u ≠ v → u ≠ w →
          (∀ y : G.edgeSet, y ∈ T ↔
            (y : Sym2 V) = s(u, v) ∨ (y : Sym2 V) = s(u, w) ∨ (y : Sym2 V) = s(v, w)) →
          Even ({y : G.edgeSet | y ∈ T ∧ G.lineGraph.Adj e y}.ncard) := by
        intro u v w huv huw hu hv hw hvw huv' huw' hTy
        have hne : (⟨s(u, v), huv⟩ : G.edgeSet) ≠ ⟨s(u, w), huw⟩ := fun heq ↦ by
          have := congrArg Subtype.val heq; simp only [Sym2.eq_iff] at this
          rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hvw h; exact huw' h]
        have hset : {y : G.edgeSet | y ∈ T ∧ G.lineGraph.Adj e y} =
            {⟨s(u, v), huv⟩, ⟨s(u, w), huw⟩} := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
            lineGraph_adj_iff_exists, hTy]
          refine ⟨?_, ?_⟩
          · rintro ⟨hy1 | hy2 | hy3, -, x, hxe, hxy⟩
            · exact Or.inl (Subtype.ext hy1)
            · exact Or.inr (Subtype.ext hy2)
            · rw [hy3, Sym2.mem_iff] at hxy
              exact False.elim (hxy.elim (fun h ↦ hv (h ▸ hxe)) (fun h ↦ hw (h ▸ hxe)))
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, fun h ↦ heT (h ▸ (hTy _).mpr (Or.inl rfl)),
                u, hu, Sym2.mem_mk_left u v⟩
            · exact ⟨Or.inr (Or.inl rfl), fun h ↦ heT (h ▸ (hTy _).mpr (Or.inr (Or.inl rfl))),
                u, hu, Sym2.mem_mk_left u w⟩
        rw [hset, Set.ncard_pair hne]; exact even_two
      have heven : Even ({y : G.edgeSet | y ∈ T ∧ G.lineGraph.Adj e y}.ncard) := by
        by_cases ha : a ∈ (e : Sym2 V)
        · exact hsingle_even (huv := ha1) (huw := ha2) ha (fun hb ↦ he_not_pair.1 ⟨ha, hb⟩)
            (fun hc ↦ he_not_pair.2.1 ⟨ha, hc⟩) hbc hab hac hT_eq
        · by_cases hb : b ∈ (e : Sym2 V)
          · refine hsingle_even (huv := ha1.symm) (huw := ha3) hb ha
              (fun hc ↦ he_not_pair.2.2 ⟨hb, hc⟩) hac hab.symm hbc fun y ↦ ?_
            rw [hT_eq y, Sym2.eq_swap (a := a) (b := b), Sym2.eq_swap (a := a) (b := c)]; tauto
          · by_cases hc : c ∈ (e : Sym2 V)
            · refine hsingle_even (huv := ha2.symm) (huw := ha3.symm) hc ha hb hab hac.symm
                hbc.symm fun y ↦ ?_
              rw [hT_eq y, Sym2.eq_swap (a := a) (b := c), Sym2.eq_swap (a := b) (b := c)]; tauto
            · have hset : {y : G.edgeSet | y ∈ T ∧ G.lineGraph.Adj e y} = ∅ := by
                ext y
                simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                intro hy hadj
                obtain ⟨-, x, hxe, hxy⟩ := lineGraph_adj_iff_exists.mp hadj
                rw [hT_eq] at hy
                rcases hy with hy1 | hy2 | hy3
                · rw [hy1, Sym2.mem_iff] at hxy
                  exact hxy.elim (fun h ↦ ha (h ▸ hxe)) (fun h ↦ hb (h ▸ hxe))
                · rw [hy2, Sym2.mem_iff] at hxy
                  exact hxy.elim (fun h ↦ ha (h ▸ hxe)) (fun h ↦ hc (h ▸ hxe))
                · rw [hy3, Sym2.mem_iff] at hxy
                  exact hxy.elim (fun h ↦ hb (h ▸ hxe)) (fun h ↦ hc (h ▸ hxe))
              rw [hset, Set.ncard_empty]; exact ⟨0, rfl⟩
      exact Nat.not_even_iff_odd.mpr hodd heven
  · rintro ⟨hT, v, hv⟩
    refine ⟨hT, ?_⟩
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ := is3Clique_iff.mp hT
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp (hv (by simp) : e₁ ∈ starEdges G v)
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp (hv (by simp) : e₂ ∈ starEdges G v)
    obtain ⟨w₃, hw₃⟩ := Sym2.mem_iff_exists.mp (hv (by simp) : e₃ ∈ starEdges G v)
    have hne12 : w₁ ≠ w₂ := fun h ↦ h12.ne (Subtype.ext (by rw [hw₁, hw₂, h]))
    have hne13 : w₁ ≠ w₃ := fun h ↦ h13.ne (Subtype.ext (by rw [hw₁, hw₃, h]))
    have hne23 : w₂ ≠ w₃ := fun h ↦ h23.ne (Subtype.ext (by rw [hw₂, hw₃, h]))
    let S : Finset V := {v, w₁, w₂, w₃}
    have hScard : S.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (Finset.card_insert_le _ _ |>.trans (by simp)))))
    have hnot_univ : (S : Set V) ≠ Set.univ := fun heq ↦ by
      have hcard_univ : S.card = Fintype.card V :=
        (Finset.coe_injective (heq.trans Finset.coe_univ.symm)) ▸ Finset.card_univ
      omega
    obtain ⟨u, huS⟩ := Set.ne_univ_iff_exists_notMem (S : Set V) |>.mp hnot_univ
    obtain ⟨x, hxS, y, hyS, hxy⟩ :=
      Connected.exists_adj_mem_notMem hG (show v ∈ (S : Set V) by simp [S]) huS
    let e : G.edgeSet := ⟨s(x, y), hxy⟩
    have heT : e ∉ ({e₁, e₂, e₃} : Finset G.edgeSet) := fun hmem ↦ hyS (by
      simp only [e, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, hw₁, hw₂, hw₃] at hmem
      rcases hmem with h | h | h <;> have hy_s := h ▸ Sym2.mem_mk_right x y <;>
        simp only [Sym2.mem_iff] at hy_s <;> rcases hy_s with rfl | rfl <;> simp [S])
    refine ⟨e, heT, ?_⟩
    simp only [Finset.mem_coe] at hxS hyS
    have he_not_v : x ≠ v → v ∉ (e : Sym2 V) := fun hxv hv_e ↦ by
      simp only [e, Sym2.mem_iff] at hv_e; exact hv_e.elim hxv.symm (fun h ↦ hyS (by simp [S, h]))
    have hleaf_odd : ∀ {w : V} {e₀ ea eb : G.edgeSet} {wa wb : V},
        x = w → w ≠ v → w ≠ wa → w ≠ wb → wa ∈ S → wb ∈ S →
        (e₀ : Sym2 V) = s(v, w) → (ea : Sym2 V) = s(v, wa) → (eb : Sym2 V) = s(v, wb) →
        ({e₁, e₂, e₃} : Finset G.edgeSet) = {e₀, ea, eb} →
        Odd ({z : G.edgeSet |
          z ∈ ({e₁, e₂, e₃} : Finset G.edgeSet) ∧ G.lineGraph.Adj e z}.ncard) := by
      intro w e₀ ea eb wa wb hxw hwv hwa hwb hwaS hwbS he0 hea heb hTperm
      have hset : {z : G.edgeSet |
          z ∈ ({e₁, e₂, e₃} : Finset G.edgeSet) ∧ G.lineGraph.Adj e z} = {e₀} := by
        ext z; rw [hTperm]
        simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
          lineGraph_adj_iff_exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | rfl | rfl, -, t, hte, htz⟩
          · rfl
          · exfalso; rw [hea, Sym2.mem_iff] at htz
            rcases htz with rfl | rfl
            · exact he_not_v (hxw ▸ hwv) hte
            · simp only [e, hxw, Sym2.mem_iff] at hte
              exact hte.elim hwa.symm (fun h ↦ hyS (by simpa [S, h] using hwaS))
          · exfalso; rw [heb, Sym2.mem_iff] at htz
            rcases htz with rfl | rfl
            · exact he_not_v (hxw ▸ hwv) hte
            · simp only [e, hxw, Sym2.mem_iff] at hte
              exact hte.elim hwb.symm (fun h ↦ hyS (by simpa [S, h] using hwbS))
        · rintro rfl
          exact ⟨Or.inl rfl, fun heq ↦ heT (heq ▸ (by rw [hTperm]; simp)), w,
            hxw ▸ Sym2.mem_mk_left _ _, by rw [he0]; exact Sym2.mem_mk_right _ _⟩
      rw [hset, Set.ncard_singleton]; exact odd_one
    have hvw₁ : w₁ ≠ v := (by simpa [hw₁] using e₁.2 : G.Adj v w₁).ne'
    have hvw₂ : w₂ ≠ v := (by simpa [hw₂] using e₂.2 : G.Adj v w₂).ne'
    have hvw₃ : w₃ ≠ v := (by simpa [hw₃] using e₃.2 : G.Adj v w₃).ne'
    have hv₁ : e₁ ∈ starEdges G v := hv (by simp)
    have hv₂ : e₂ ∈ starEdges G v := hv (by simp)
    have hv₃ : e₃ ∈ starEdges G v := hv (by simp)
    rcases (by simpa [S] using hxS : x = v ∨ x = w₁ ∨ x = w₂ ∨ x = w₃) with rfl | rfl | rfl | rfl
    · have hset : {z : G.edgeSet | z ∈ ({e₁, e₂, e₃} : Finset G.edgeSet) ∧ G.lineGraph.Adj e z} =
          ({e₁, e₂, e₃} : Finset G.edgeSet) := by
        ext z; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, and_iff_left_iff_imp]
        intro hz; refine ⟨fun heq ↦ heT (heq ▸ by simp [hz]), ⟨x, Sym2.mem_mk_left x y, ?_⟩⟩
        rcases hz with rfl | rfl | rfl <;> first | exact hv₁ | exact hv₂ | exact hv₃
      rw [hset, Set.ncard_coe_finset, hT.card_eq]; exact ⟨1, rfl⟩
    · exact hleaf_odd rfl hvw₁ hne12 hne13 (by simp [S]) (by simp [S]) hw₁ hw₂ hw₃ rfl
    · exact hleaf_odd rfl hvw₂ hne12.symm hne23 (by simp [S]) (by simp [S]) hw₂ hw₁ hw₃
        (by ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact hleaf_odd rfl hvw₃ hne13.symm hne23.symm (by simp [S]) (by simp [S]) hw₃ hw₁ hw₂
        (by ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

private lemma exists_three_distinct_of_three_le_ncard {α : Type*} {s : Set α}
    (hs : s.Finite) (hcard : 3 ≤ s.ncard) :
    ∃ a b c : α, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have hs' : 3 ≤ hs.toFinset.card := by
    simpa [Set.ncard_eq_toFinset_card s hs] using hcard
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hs'
  obtain ⟨a, b, c, hab, hac, hbc, heqt⟩ := Finset.card_eq_three.mp ht
  rw [heqt] at hts
  exact ⟨a, b, c, hs.mem_toFinset.mp (hts (by simp)), hs.mem_toFinset.mp (hts (by simp)),
    hs.mem_toFinset.mp (hts (by simp)), hab, hac, hbc⟩

/-- In a finite connected graph of order at least `5`, the maximal cliques of `G.lineGraph`
containing an odd triangle are precisely the star cliques `starEdges G v` with
`3 ≤ (G.neighborSet v).ncard`. -/
theorem oddTriangleMaxCliques_lineGraph_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) {C : Set G.edgeSet} :
    C ∈ oddTriangleMaxCliques G.lineGraph ↔
      ∃ v : V, 3 ≤ (G.neighborSet v).ncard ∧ C = starEdges G v := by
  classical
  constructor
  · rintro ⟨⟨hC, hmax⟩, T, hT, hTC⟩
    obtain ⟨hT3, v, hv⟩ := (isOddTriangle_lineGraph_iff hG hcard).mp hT
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ := is3Clique_iff.mp hT3
    have hsub : C ⊆ starEdges G v :=
      clique_lineGraph_subset_starEdges_of_star_triangle hC
        (hTC (by simp)) (hTC (by simp)) (hTC (by simp)) h12.ne h13.ne h23.ne
        (hv (by simp)) (hv (by simp)) (hv (by simp))
    have hCeq : C = starEdges G v :=
      Set.Subset.antisymm hsub (hmax (isClique_starEdges G v) hsub)
    refine ⟨v, ?_, hCeq⟩
    rw [← ncard_starEdges, ← hCeq]
    have h3 : (({e₁, e₂, e₃} : Finset G.edgeSet) : Set G.edgeSet).ncard ≤ C.ncard :=
      Set.ncard_le_ncard (by simpa using hTC) (Set.toFinite C)
    rw [Set.ncard_coe_finset, hT3.card_eq] at h3; exact h3
  · rintro ⟨v, hdeg, rfl⟩
    have h3 : 3 ≤ (starEdges G v).ncard := by rwa [ncard_starEdges]
    obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23⟩ :=
      exists_three_distinct_of_three_le_ncard (Set.toFinite _) h3
    let T : Finset G.edgeSet := {e₁, e₂, e₃}
    have hT3 : G.lineGraph.IsNClique 3 T := by
      rw [is3Clique_triple_iff]; have hcl := isClique_starEdges G v
      exact ⟨hcl he₁ he₂ h12, hcl he₁ he₃ h13, hcl he₂ he₃ h23⟩
    have hT_sub : (T : Set G.edgeSet) ⊆ starEdges G v := fun e he ↦ by
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he; rcases he with rfl | rfl | rfl <;> assumption
    exact ⟨⟨isClique_starEdges G v, fun D hD hsub ↦
      clique_lineGraph_subset_starEdges_of_star_triangle hD
        (hsub he₁) (hsub he₂) (hsub he₃) h12 h13 h23 he₁ he₂ he₃⟩,
      T, (isOddTriangle_lineGraph_iff hG hcard).mpr ⟨hT3, v, hT_sub⟩, hT_sub⟩

/-- In a finite connected graph of order at least `5`, the canonical Krausz partition
`canonicalKrauszPartition G.lineGraph` consists precisely of the star cliques `starEdges G v`
for vertices `v` of degree at least `2`. -/
theorem canonicalKrauszPartition_lineGraph_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) {C : Set G.edgeSet} :
    C ∈ canonicalKrauszPartition G.lineGraph ↔
      ∃ v : V, 2 ≤ (G.neighborSet v).ncard ∧ C = starEdges G v := by
  classical
  constructor
  · rintro (hM | ⟨e₁, e₂, hadj, hno, rfl⟩)
    · obtain ⟨v, h3, rfl⟩ := (oddTriangleMaxCliques_lineGraph_eq hG hcard).mp hM
      exact ⟨v, by omega, rfl⟩
    · obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
      have hsub : {e₁, e₂} ⊆ starEdges G v := fun e he ↦ by rcases he with rfl | rfl <;> assumption
      have h2 : 2 ≤ (G.neighborSet v).ncard := by
        rw [← ncard_starEdges]
        exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
      have hlt3 : (G.neighborSet v).ncard < 3 := by
        by_contra! h3
        exact hno ⟨starEdges G v, (oddTriangleMaxCliques_lineGraph_eq hG hcard).mpr ⟨v, h3, rfl⟩,
          hv₁, hv₂⟩
      have hcard2 : (starEdges G v).ncard = 2 := by rw [ncard_starEdges]; omega
      exact ⟨v, h2, Set.eq_of_subset_of_ncard_le hsub (by rw [hcard2, Set.ncard_pair hne])
        (Set.toFinite _)⟩
  · rintro ⟨v, h2, rfl⟩
    by_cases h3 : 3 ≤ (G.neighborSet v).ncard
    · exact Or.inl ((oddTriangleMaxCliques_lineGraph_eq hG hcard).mpr ⟨v, h3, rfl⟩)
    · right
      have hcard2 : (starEdges G v).ncard = 2 := by rw [ncard_starEdges]; omega
      have hfin : (starEdges G v).Finite := Set.toFinite _
      have hfin2 : hfin.toFinset.card = 2 := by
        simpa [Set.ncard_eq_toFinset_card _ hfin] using hcard2
      obtain ⟨e₁, e₂, hne, hset⟩ := Finset.card_eq_two.mp hfin2
      have hstar_eq : starEdges G v = {e₁, e₂} := by
        ext e; have := Finset.ext_iff.mp hset e; simpa [hfin.mem_toFinset] using this
      have he₁ : e₁ ∈ starEdges G v := by rw [hstar_eq]; simp
      have he₂ : e₂ ∈ starEdges G v := by rw [hstar_eq]; simp
      refine ⟨e₁, e₂, isClique_starEdges G v he₁ he₂ hne, ?_, hstar_eq⟩
      rintro ⟨M, hM, hm₁, hm₂⟩
      obtain ⟨u, h3u, rfl⟩ := (oddTriangleMaxCliques_lineGraph_eq hG hcard).mp hM
      have huv : u ≠ v := fun heq ↦ h3 (heq ▸ h3u)
      have hsub := starEdges_inter_subset (G := G) huv
      exact hne (Subtype.ext ((hsub ⟨hm₁, he₁⟩).trans (hsub ⟨hm₂, he₂⟩).symm))

/-- In a finite connected graph of order at least `5`, `canonicalKrauszPartition G.lineGraph` is a
Krausz partition of `G.lineGraph`. -/
theorem canonicalKrauszPartition_lineGraph_isKrauszPartition [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) :
    IsKrauszPartition G.lineGraph (canonicalKrauszPartition G.lineGraph) := by
  rw [isKrauszPartition_iff_triple]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ hC; obtain ⟨v, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp hC
    exact isClique_starEdges G v
  · intro e₁ e₂ hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
    have hsub : {e₁, e₂} ⊆ starEdges G v := fun e he ↦ by rcases he with rfl | rfl <;> assumption
    have h2 : 2 ≤ (G.neighborSet v).ncard := by
      rw [← ncard_starEdges]
      exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
    refine ⟨starEdges G v,
      ⟨(canonicalKrauszPartition_lineGraph_eq hG hcard).mpr ⟨v, h2, rfl⟩, hv₁, hv₂⟩, ?_⟩
    rintro C ⟨hC, hc₁, hc₂⟩
    obtain ⟨u, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp hC
    by_cases huv : u = v
    · rw [huv]
    · have hsub' := starEdges_inter_subset (G := G) huv
      exact False.elim (hne (Subtype.ext ((hsub' ⟨hc₁, hv₁⟩).trans (hsub' ⟨hc₂, hv₂⟩).symm)))
  · rintro e C₁ h₁ C₂ h₂ C₃ h₃ he₁ he₂ he₃
    obtain ⟨v₁, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp h₁
    obtain ⟨v₂, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp h₂
    obtain ⟨v₃, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp h₃
    rcases e with ⟨e_val, _⟩
    induction e_val using Sym2.ind with
    | _ a b =>
      simp only [mem_starEdges_iff, Sym2.mem_iff] at he₁ he₂ he₃
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> rcases he₃ with rfl | rfl <;> simp

private lemma Connected.ncard_neighborSet_pos [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h2 : 2 ≤ Fintype.card V) (v : V) : 1 ≤ (G.neighborSet v).ncard := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
  exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨w, hw⟩

private lemma subsingleton_of_ncard_le_one {α : Type*} {s : Set α}
    (hs : s.Finite) (hle : s.ncard ≤ 1) : s.Subsingleton :=
  Set.encard_le_one_iff_subsingleton.mp (by rw [← hs.cast_ncard_eq]; exact Nat.cast_le.mpr hle)

private lemma Connected.not_adj_of_ncard_eq_one [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h3 : 3 ≤ Fintype.card V) {u v : V}
    (hu : (G.neighborSet u).ncard = 1) (hv : (G.neighborSet v).ncard = 1) : ¬ G.Adj u v := by
  intro hadj
  have hSu : G.neighborSet u = {v} := Set.eq_of_subset_of_ncard_le
    (fun w hw ↦ subsingleton_of_ncard_le_one (Set.toFinite _) (by omega) hw hadj)
    (by rw [hu, Set.ncard_singleton]) (Set.toFinite _)
  have hSv : G.neighborSet v = {u} := Set.eq_of_subset_of_ncard_le
    (fun w hw ↦ subsingleton_of_ncard_le_one (Set.toFinite _) (by omega) hw hadj.symm)
    (by rw [hv, Set.ncard_singleton]) (Set.toFinite _)
  have hnot : ({u, v} : Set V) ≠ Set.univ := fun heq ↦ by
    have hcard_le : ({u, v} : Set V).ncard ≤ 2 := by by_cases huv : u = v <;> simp [huv]
    rw [heq, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard_le; omega
  obtain ⟨w, hw⟩ := Set.ne_univ_iff_exists_notMem ({u, v} : Set V) |>.mp hnot
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Connected.exists_adj_mem_notMem hG (show u ∈ ({u, v} : Set V) by simp) hw
  rcases hx with rfl | rfl
  · have hy_mem : y ∈ G.neighborSet x := hxy
    rw [hSu, Set.mem_singleton_iff] at hy_mem; exact hy (by simp [hy_mem])
  · have hy_mem : y ∈ G.neighborSet x := hxy
    rw [hSv, Set.mem_singleton_iff] at hy_mem; exact hy (by simp [hy_mem])

private def isUniqueKrauszMem (ℐ : Set (Set α)) (x : α) : Prop :=
  ∃! C, C ∈ ℐ ∧ x ∈ C

private lemma Iso.isUniqueKrauszMem_image_iff {K₁ : SimpleGraph α} {K₂ : SimpleGraph β}
    (φ : K₁ ≃g K₂) (ℐ : Set (Set α)) (x : α) :
    isUniqueKrauszMem ((fun C ↦ φ '' C) '' ℐ) (φ x) ↔ isUniqueKrauszMem ℐ x := by
  constructor
  · rintro ⟨_, ⟨⟨C, hC, rfl⟩, hx⟩, huniq⟩
    have hxC : x ∈ C := by obtain ⟨y, hy, hyx⟩ := hx; exact (φ.injective hyx) ▸ hy
    refine ⟨C, ⟨hC, hxC⟩, fun C' ⟨hC', hx'⟩ ↦ ?_⟩
    have heq := huniq (φ '' C') ⟨⟨C', hC', rfl⟩, Set.mem_image_of_mem φ hx'⟩
    ext z; constructor <;> intro hz <;>
      [obtain ⟨w, hw, hwz⟩ := (Set.ext_iff.mp heq (φ z)).mp (Set.mem_image_of_mem φ hz);
       obtain ⟨w, hw, hwz⟩ := (Set.ext_iff.mp heq (φ z)).mpr (Set.mem_image_of_mem φ hz)] <;>
      exact (φ.injective hwz) ▸ hw
  · rintro ⟨C, ⟨hC, hx⟩, huniq⟩
    refine ⟨φ '' C, ⟨⟨C, hC, rfl⟩, Set.mem_image_of_mem φ hx⟩, ?_⟩
    rintro _ ⟨⟨C', hC', rfl⟩, hx'⟩; obtain ⟨y, hy, hyx⟩ := hx'
    rw [huniq C' ⟨hC', (φ.injective hyx) ▸ hy⟩]

private lemma isUniqueKrauszMem_canonical_iff [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) (e : G.edgeSet) :
    isUniqueKrauszMem (canonicalKrauszPartition G.lineGraph) e ↔
      ∃ v : V, (G.neighborSet v).ncard = 1 ∧ e ∈ starEdges G v := by
  have h3 : 3 ≤ Fintype.card V := by omega
  have h2 : 2 ≤ Fintype.card V := by omega
  have hside : ∀ {x y : V} {e₀ : G.edgeSet}, G.Adj x y → (e₀ : Sym2 V) = s(x, y) →
      (∀ C ∈ canonicalKrauszPartition G.lineGraph, e₀ ∈ C → C = starEdges G y) →
      (G.neighborSet x).ncard = 1 := fun {x y e₀} hadj he₀ huniq ↦ by
    by_contra hx1
    have hx_pos := Connected.ncard_neighborSet_pos hG h2 x
    have hx2 : 2 ≤ (G.neighborSet x).ncard := by omega
    have heq := huniq (starEdges G x)
      ((canonicalKrauszPartition_lineGraph_eq hG hcard).mpr ⟨x, hx2, rfl⟩) (by simp [he₀])
    exact hadj.ne (starEdges_eq_implies_eq_of_two_le hx2 heq)
  have hcov : ∀ {x y : V} {e₀ : G.edgeSet}, G.Adj x y → (e₀ : Sym2 V) = s(x, y) →
      (G.neighborSet x).ncard = 1 →
      isUniqueKrauszMem (canonicalKrauszPartition G.lineGraph) e₀ := fun {x y e₀} hadj he₀ hx1 ↦ by
    have hy2 : 2 ≤ (G.neighborSet y).ncard := by
      have hy_pos := Connected.ncard_neighborSet_pos hG h2 y
      by_contra hy1
      exact Connected.not_adj_of_ncard_eq_one hG h3 hx1 (by omega) hadj
    refine ⟨starEdges G y,
      ⟨(canonicalKrauszPartition_lineGraph_eq hG hcard).mpr ⟨y, hy2, rfl⟩, by simp [he₀]⟩, ?_⟩
    rintro C ⟨hC, heC⟩
    obtain ⟨u, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp hC
    simp only [mem_starEdges_iff, he₀, Sym2.mem_iff] at heC
    rcases heC with rfl | rfl
    · exact False.elim (by omega)
    · rfl
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ a b =>
    constructor
    · rintro ⟨C, ⟨hC, heC⟩, huniq⟩
      obtain ⟨v, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp hC
      simp only [mem_starEdges_iff, Sym2.mem_iff] at heC
      rcases heC with rfl | rfl
      · exact ⟨b, hside he.symm Sym2.eq_swap fun C' hC' he' ↦ huniq C' ⟨hC', he'⟩,
          Sym2.mem_mk_right _ _⟩
      · exact ⟨a, hside he rfl fun C' hC' he' ↦ huniq C' ⟨hC', he'⟩,
          Sym2.mem_mk_left _ _⟩
    · rintro ⟨v, hv1, hev⟩
      simp only [mem_starEdges_iff, Sym2.mem_iff] at hev
      rcases hev with rfl | rfl
      · exact hcov he rfl hv1
      · exact hcov he.symm Sym2.eq_swap hv1

private noncomputable def whitneyStarBij [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (h5 : 5 ≤ Fintype.card V) :
    {v : V // 2 ≤ (G.neighborSet v).ncard} ≃ ↥(canonicalKrauszPartition G.lineGraph) :=
  Equiv.ofBijective (fun v ↦ ⟨starEdges G v.1,
    (canonicalKrauszPartition_lineGraph_eq hG h5).mpr ⟨v.1, v.2, rfl⟩⟩) <| by
    refine ⟨fun u v heq ↦ Subtype.ext (starEdges_eq_implies_eq_of_two_le u.2
      (congrArg Subtype.val heq)), fun ⟨C, hC⟩ ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG h5).mp hC
    exact ⟨⟨v, hv⟩, rfl⟩

private lemma exists_edge_mem_starEdges [Finite V] (G : SimpleGraph V)
    (v : {v : V // (G.neighborSet v).ncard = 1}) :
    ∃ e : G.edgeSet, e ∈ starEdges G v.1 := by
  have hne : (starEdges G v.1).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), ncard_starEdges, v.2]; exact Nat.zero_lt_one
  exact hne

private noncomputable def whitneyLeafBij [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (h5 : 5 ≤ Fintype.card V) :
    {v : V // (G.neighborSet v).ncard = 1} ≃
      {e : G.edgeSet // isUniqueKrauszMem (canonicalKrauszPartition G.lineGraph) e} :=
  Equiv.ofBijective (fun v ↦ ⟨(exists_edge_mem_starEdges G v).choose,
    (isUniqueKrauszMem_canonical_iff hG h5 _).mpr
      ⟨v.1, v.2, (exists_edge_mem_starEdges G v).choose_spec⟩⟩) <| by
    refine ⟨fun u v heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hu_mem := (exists_edge_mem_starEdges G u).choose_spec
      have hv_mem : (exists_edge_mem_starEdges G u).choose ∈ starEdges G v.1 := by
        have h := congrArg Subtype.val heq; dsimp only at h; rw [h]
        exact (exists_edge_mem_starEdges G v).choose_spec
      by_contra huv
      have hsub : ((exists_edge_mem_starEdges G u).choose : Sym2 V) = s(u.1, v.1) :=
        starEdges_inter_subset (fun h ↦ huv (Subtype.ext h)) ⟨hu_mem, hv_mem⟩
      exact Connected.not_adj_of_ncard_eq_one hG (by omega) u.2 v.2
        (by simpa [hsub] using (exists_edge_mem_starEdges G u).choose.2)
    · obtain ⟨v, hv1, hev⟩ := (isUniqueKrauszMem_canonical_iff hG h5 e).mp he
      exact ⟨⟨v, hv1⟩, Subtype.ext (subsingleton_of_ncard_le_one (Set.toFinite _)
        (by rw [ncard_starEdges, hv1]) (exists_edge_mem_starEdges G ⟨v, hv1⟩).choose_spec hev)⟩

private lemma whitneyLeaf_mem_adj [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (h5 : 5 ≤ Fintype.card V) {x y : V}
    (hx : 2 ≤ (G.neighborSet x).ncard) (hy1 : (G.neighborSet y).ncard = 1) :
    G.Adj x y ↔ (whitneyLeafBij G hG h5 ⟨y, hy1⟩).1 ∈ starEdges G x := by
  have hxy : x ≠ y := fun h ↦ by subst h; omega
  have he_mem : (whitneyLeafBij G hG h5 ⟨y, hy1⟩).1 ∈ starEdges G y :=
    (exists_edge_mem_starEdges G ⟨y, hy1⟩).choose_spec
  constructor
  · intro hadj
    have hsub : starEdges G y = {⟨s(x, y), hadj⟩} := by
      refine Set.eq_of_subset_of_ncard_le (fun e he ↦ ?_)
        (by rw [ncard_starEdges, hy1, Set.ncard_singleton]) (Set.toFinite _)
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he
      have hwx : w = x := subsingleton_of_ncard_le_one (Set.toFinite _) (le_of_eq hy1)
        (by simpa [hw] using e.2) hadj.symm
      exact Subtype.ext (by rw [hw, hwx, Sym2.eq_swap])
    have he_eq : (whitneyLeafBij G hG h5 ⟨y, hy1⟩).1 = ⟨s(x, y), hadj⟩ := by
      simpa [hsub] using he_mem
    rw [he_eq]; exact Sym2.mem_mk_left x y
  · intro hx_mem
    have hadj := (whitneyLeafBij G hG h5 ⟨y, hy1⟩).1.2
    rw [starEdges_inter_subset hxy ⟨hx_mem, he_mem⟩] at hadj; exact hadj

private noncomputable def whitneyPart [Fintype V] (F : SimpleGraph V) (hF : F.Connected)
    (hF5 : 5 ≤ Fintype.card V) :
    V ≃ {v : V // 2 ≤ (F.neighborSet v).ncard} ⊕ {v : V // (F.neighborSet v).ncard = 1} where
  toFun x := if hx : 2 ≤ (F.neighborSet x).ncard then Sum.inl ⟨x, hx⟩
    else Sum.inr ⟨x, by have := Connected.ncard_neighborSet_pos hF (by omega) x; omega⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv x := by dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨x, hx⟩ | ⟨x, hx⟩ <;> dsimp only [Sum.elim] <;> split_ifs <;> first | rfl | omega

/-- **Whitney reconstruction for graphs of order at least `5`**: if finite connected simple graphs
`G` and `H` both have at least `5` vertices and isomorphic line graphs, then `G ≃g H`. -/
theorem exists_iso_of_lineGraph_iso_of_five_le [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected)
    (h1 : 5 ≤ Fintype.card V₁) (h2 : 5 ≤ Fintype.card V₂)
    (φ : G.lineGraph ≃g H.lineGraph) : Nonempty (G ≃g H) := by
  classical
  let sG := whitneyStarBij G hG h1; let sH := whitneyStarBij H hH h2
  let lG := whitneyLeafBij G hG h1; let lH := whitneyLeafBij H hH h2
  have himg_eq := Iso.canonicalKrauszPartition_image φ
  have himg_inv : ∀ (C : Set G.edgeSet), φ.symm '' (φ '' C) = C := fun C ↦ by
    ext e; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩; simpa using he',
      fun he ↦ ⟨φ e, ⟨e, he, rfl⟩, φ.symm_apply_apply e⟩⟩
  let mapStar : ↥(canonicalKrauszPartition G.lineGraph) ≃
      ↥(canonicalKrauszPartition H.lineGraph) :=
    { toFun := fun C ↦ ⟨φ '' C.1, himg_eq ▸ Set.mem_image_of_mem _ C.2⟩
      invFun := fun D ↦ ⟨φ.symm '' D.1, by
        let S : Set H.edgeSet := D.1; have hS : S = D.1 := rfl
        have hmem : S ∈ canonicalKrauszPartition H.lineGraph := D.2
        rw [himg_eq] at hmem; obtain ⟨C, hC, hCeq⟩ := hmem
        rw [← hS, ← hCeq]; simpa [himg_inv C] using hC⟩
      left_inv := fun C ↦ Subtype.ext (himg_inv C.1)
      right_inv := fun D ↦ Subtype.ext (by
        ext f; simp only [Set.mem_image]
        exact ⟨by rintro ⟨_, ⟨f', hf', rfl⟩, rfl⟩; simpa using hf',
          fun hf ↦ ⟨φ.symm f, ⟨f, hf, rfl⟩, φ.apply_symm_apply f⟩⟩) }
  let mapLeaf : {e : G.edgeSet // isUniqueKrauszMem (canonicalKrauszPartition G.lineGraph) e} ≃
      {f : H.edgeSet // isUniqueKrauszMem (canonicalKrauszPartition H.lineGraph) f} :=
    { toFun := fun e ↦
        ⟨φ e.1, by rw [himg_eq, Iso.isUniqueKrauszMem_image_iff φ]; exact e.2⟩
      invFun := fun f ↦ ⟨φ.symm f.1, by
        have hmem : isUniqueKrauszMem ((fun C ↦ φ '' C) '' canonicalKrauszPartition G.lineGraph)
            (φ (φ.symm f.1)) := by simpa [himg_eq] using f.2
        exact (Iso.isUniqueKrauszMem_image_iff φ _ _).mp hmem⟩
      left_inv := fun e ↦ Subtype.ext (φ.symm_apply_apply e.1)
      right_inv := fun f ↦ Subtype.ext (φ.apply_symm_apply f.1) }
  let eStar := (sG.trans mapStar).trans sH.symm
  let eLeaf := (lG.trans mapLeaf).trans lH.symm
  let eqv : V₁ ≃ V₂ :=
    ((whitneyPart G hG h1).trans (Equiv.sumCongr eStar eLeaf)).trans (whitneyPart H hH h2).symm
  have hstar_eq : ∀ (x : V₁) (hx : 2 ≤ (G.neighborSet x).ncard),
      eqv x = (eStar ⟨x, hx⟩).1 ∧ starEdges H (eqv x) = φ '' starEdges G x := fun x hx ↦ by
    have heqv : eqv x = (eStar ⟨x, hx⟩).1 := by
      dsimp only [eqv, whitneyPart, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      split_ifs; rfl
    exact ⟨heqv, heqv ▸ congrArg Subtype.val (sH.apply_symm_apply (mapStar (sG ⟨x, hx⟩)))⟩
  have hleaf_eq : ∀ (x : V₁) (hx : (G.neighborSet x).ncard = 1),
      eqv x = (eLeaf ⟨x, hx⟩).1 ∧ (lH (eLeaf ⟨x, hx⟩)).1 = φ (lG ⟨x, hx⟩).1 := fun x hx ↦ by
    have heqv : eqv x = (eLeaf ⟨x, hx⟩).1 := by
      dsimp only [eqv, whitneyPart, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      split_ifs <;> first | omega | rfl
    exact ⟨heqv, congrArg Subtype.val (lH.apply_symm_apply (mapLeaf (lG ⟨x, hx⟩)))⟩
  refine ⟨{ toEquiv := eqv, map_rel_iff' := fun {x y} ↦ ?_ }⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hx : 2 ≤ (G.neighborSet x).ncard <;> by_cases hy : 2 ≤ (G.neighborSet y).ncard
    · obtain ⟨_, hx_star⟩ := hstar_eq x hx; obtain ⟨_, hy_star⟩ := hstar_eq y hy
      rw [← starEdges_inter_nonempty_iff (eqv.injective.ne hxy),
        ← starEdges_inter_nonempty_iff hxy, hx_star, hy_star,
        ← Set.image_inter φ.injective, Set.image_nonempty]
    · have hy1 : (G.neighborSet y).ncard = 1 := by
        have := Connected.ncard_neighborSet_pos hG (by omega) y; omega
      obtain ⟨hx_eqv, hx_star⟩ := hstar_eq x hx; obtain ⟨hy_eqv, hy_leaf⟩ := hleaf_eq y hy1
      rw [hx_eqv, hy_eqv, whitneyLeaf_mem_adj H hH h2 (eStar ⟨x, hx⟩).2 (eLeaf ⟨y, hy1⟩).2,
        whitneyLeaf_mem_adj G hG h1 hx hy1]
      have hmem_eq : (lH (eLeaf ⟨y, hy1⟩)).1 ∈ starEdges H (eStar ⟨x, hx⟩).1 ↔
          φ (lG ⟨y, hy1⟩).1 ∈ φ '' starEdges G x := by rw [← hx_eqv, hx_star, hy_leaf]
      simpa [Set.mem_image, φ.injective.eq_iff] using hmem_eq
    · have hx1 : (G.neighborSet x).ncard = 1 := by
        have := Connected.ncard_neighborSet_pos hG (by omega) x; omega
      obtain ⟨hx_eqv, hx_leaf⟩ := hleaf_eq x hx1; obtain ⟨hy_eqv, hy_star⟩ := hstar_eq y hy
      rw [adj_comm H, adj_comm G, hx_eqv, hy_eqv,
        whitneyLeaf_mem_adj H hH h2 (eStar ⟨y, hy⟩).2 (eLeaf ⟨x, hx1⟩).2,
        whitneyLeaf_mem_adj G hG h1 hy hx1]
      have hmem_eq : (lH (eLeaf ⟨x, hx1⟩)).1 ∈ starEdges H (eStar ⟨y, hy⟩).1 ↔
          φ (lG ⟨x, hx1⟩).1 ∈ φ '' starEdges G y := by rw [← hy_eqv, hy_star, hx_leaf]
      simpa [Set.mem_image, φ.injective.eq_iff] using hmem_eq
    · have hx1 : (G.neighborSet x).ncard = 1 := by
        have := Connected.ncard_neighborSet_pos hG (by omega) x; omega
      have hy1 : (G.neighborSet y).ncard = 1 := by
        have := Connected.ncard_neighborSet_pos hG (by omega) y; omega
      obtain ⟨hx_eqv, _⟩ := hleaf_eq x hx1; obtain ⟨hy_eqv, _⟩ := hleaf_eq y hy1
      rw [hx_eqv, hy_eqv]
      exact ⟨fun h ↦ False.elim (Connected.not_adj_of_ncard_eq_one hH (by omega)
        (eLeaf ⟨x, hx1⟩).2 (eLeaf ⟨y, hy1⟩).2 h),
        fun h ↦ False.elim (Connected.not_adj_of_ncard_eq_one hG (by omega) hx1 hy1 h)⟩

end OddTriangles

/-! ### 2. Small Connected Graphs (`|V| ≤ 4`) and Whitney's Isomorphism Theorem -/

section WhitneyTheorem

variable {V V₁ V₂ : Type*}

private lemma degree_eq_of_eq_top [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G = ⊤) (v : V) : G.degree v = Fintype.card V - 1 := by
  subst h; simp

private def pawGraph : SimpleGraph (Fin 4) :=
  starGraph (0 : Fin 4) ⊔ _root_.SimpleGraph.fromEdgeSet {s(1, 2)}

private def diamondGraph : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}

private lemma neighborFinset_eq_pair_of_degree_eq_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q r : V}
    (hqr : q ≠ r) (hpq : G.Adj p q) (hpr : G.Adj p r) (hdeg : G.degree p = 2) :
    G.neighborFinset p = {q, r} := by
  refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
    (by rw [Finset.card_pair hqr, card_neighborFinset_eq_degree, hdeg])).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp [hpq, hpr]

private lemma neighborFinset_eq_singleton_of_degree_eq_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q : V}
    (hpq : G.Adj p q) (hdeg : G.degree p = 1) : G.neighborFinset p = {q} := by
  classical
  exact (Finset.eq_of_subset_of_card_le (fun z hz ↦ by simp_all)
    (by rw [Finset.card_singleton, card_neighborFinset_eq_degree, hdeg])).symm

private lemma adj_of_universal_fin4 [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hV : Fintype.card V = 4) {r v : V} (hr : G.degree r = 3)
    (hne : v ≠ r) : G.Adj r v := by
  classical
  have hsub : G.neighborFinset r = {r}ᶜ := by
    refine Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by simp [(G.mem_neighborFinset r z).mp hz |>.ne']) ?_
    rw [Finset.card_compl, Finset.card_singleton, hV, card_neighborFinset_eq_degree, hr]
  have hv_mem : v ∈ ({r}ᶜ : Finset V) := by simp [hne]
  rw [← hsub, mem_neighborFinset] at hv_mem
  exact hv_mem

private lemma fin4_all_deg_eq_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 4) (hsum : ∑ v : V, G.degree v = 8)
    (h2 : ∀ v : V, G.degree v ≤ 2) : ∀ v : V, G.degree v = 2 := fun v ↦ by
  have hzero : ∑ w : V, (2 - G.degree w) = 0 := by
    have hadd : ∑ w : V, (2 - G.degree w + G.degree w) = ∑ _w : V, (2 : ℕ) :=
      Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel (h2 w)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hV, smul_eq_mul, hsum] at hadd
    omega
  have := Finset.sum_eq_zero_iff.mp hzero v (Finset.mem_univ v); have := h2 v; omega

private lemma finset4_eq_univ [Fintype V] [DecidableEq V] (hV : Fintype.card V = 4)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset V) = Finset.univ :=
  Finset.eq_univ_of_card _ (by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd, hV])

/-- If `G` and `H` are finite connected graphs without isolated vertices and `Fintype.card V₁ ≤ 4`,
then `G.lineGraph ≃g H.lineGraph` forces `Fintype.card V₂ ≤ 4`. -/
theorem card_le_four_of_lineGraph_iso [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected) (hH_iso : ∀ w : V₂, (H.neighborSet w).Nonempty)
    (h4 : Fintype.card V₁ ≤ 4) (hL : Nonempty (G.lineGraph ≃g H.lineGraph)) :
    Fintype.card V₂ ≤ 4 := by
  classical
  obtain ⟨φ⟩ := hL
  have hG_deg : ∀ v : V₁, (G.neighborSet v).encard ≤ 3 := fun v ↦ by
    have hsub : G.neighborSet v ⊆ ((({v} : Finset V₁)ᶜ : Finset V₁) : Set V₁) := fun w hw ↦ by
      simp [((G.mem_neighborSet v w).mp hw).ne']
    have hle : ((({v} : Finset V₁)ᶜ : Finset V₁) : Set V₁).encard ≤ 3 := by
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_compl, Finset.card_singleton]
      exact_mod_cast (by omega : Fintype.card V₁ - 1 ≤ 3)
    exact (Set.encard_le_encard hsub).trans hle
  have hH_cf4 : H.lineGraph.CliqueFree 4 :=
    (cliqueFree_lineGraph_four_of_forall_encard_le_three hG_deg).comap
      φ.symm.toEmbedding.isContained
  have hH_deg3 : ∀ w : V₂, H.degree w ≤ 3 :=
    fun w ↦ Nat.le_of_lt_succ (degree_le_of_cliqueFree_lineGraph_succ hH_cf4 w)
  have hH_deg1 : ∀ w : V₂, 1 ≤ H.degree w :=
    fun w ↦ H.degree_pos_iff_nonempty.mpr (hH_iso w)
  let m := Nat.card G.edgeSet
  have hm_eq : m = Nat.card H.edgeSet := Nat.card_congr φ.toEquiv
  have hl_eq : Nat.card G.lineGraph.edgeSet = Nat.card H.lineGraph.edgeSet :=
    Nat.card_congr φ.mapEdgeSet
  have hm_le6 := card_edgeSet_le_choose_two G
  have hV2_le : Fintype.card V₂ ≤ m + 1 := by
    simpa [hm_eq, Nat.card_eq_fintype_card] using hH.card_vert_le_card_edgeSet_add_one
  by_contra! h5
  have hm4 : 4 ≤ m := by omega
  have hV1_4 : Fintype.card V₁ = 4 := by
    by_contra hne
    have h3 : Fintype.card V₁ ≤ 3 := by omega
    have hch : (Fintype.card V₁).choose 2 ≤ 3 := by
      rcases (show Fintype.card V₁ = 0 ∨ Fintype.card V₁ = 1 ∨
        Fintype.card V₁ = 2 ∨ Fintype.card V₁ = 3 by omega) with h | h | h | h <;> simp [h]
    omega
  have hm6 : m ≤ 6 := hm_le6.trans (by rw [hV1_4]; decide)
  have hsum_H : ∑ w : V₂, H.degree w = 2 * m := by
    rw [H.sum_degrees_eq_twice_card_edges, ← card_edgeSet, ← Nat.card_eq_fintype_card, ← hm_eq]
  have hH_bound := sum_degree_mul_pred_le hH_deg3 hH_deg1
  rw [hsum_H] at hH_bound
  have hsum_G : ∑ v : V₁, G.degree v = 2 * m := by
    rw [G.sum_degrees_eq_twice_card_edges, ← card_edgeSet, ← Nat.card_eq_fintype_card]
  have hG_line : 2 * Nat.card G.lineGraph.edgeSet = ∑ v : V₁, G.degree v * (G.degree v - 1) := by
    rw [two_mul_natCard_edgeSet_lineGraph]; simp_rw [G.ncard_neighborSet]
  rcases (show m = 4 ∨ m = 5 ∨ m = 6 by omega) with hm | hm | hm
  · have hV2_5 : Fintype.card V₂ = 5 := by omega
    by_cases hex3 : ∃ v₀ : V₁, G.degree v₀ = 3
    · obtain ⟨v₀, hv₀⟩ := hex3
      have hquad : ∀ d : ℕ, 2 * d ≤ d * (d - 1) + 2 := fun d ↦ by
        rcases d with _ | _ | d
        · simp
        · simp
        · rw [show d + 1 + 1 = d + 2 by omega, show d + 2 - 1 = d + 1 by omega,
            Nat.mul_add, Nat.add_mul]; omega
      have hrem_sum : ∑ v ∈ Finset.univ.erase v₀, G.degree v = 5 := by
        have := Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ v₀); omega
      have hrem_lb : 2 * 5 ≤ ∑ v ∈ Finset.univ.erase v₀, (G.degree v * (G.degree v - 1) + 2) :=
        calc
          2 * 5 = ∑ v ∈ Finset.univ.erase v₀, 2 * G.degree v := by rw [← Finset.mul_sum, hrem_sum]
          _ ≤ ∑ v ∈ Finset.univ.erase v₀, (G.degree v * (G.degree v - 1) + 2) :=
            Finset.sum_le_sum fun v _ ↦ hquad (G.degree v)
      rw [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hV1_4, smul_eq_mul]
        at hrem_lb
      have hsplit := Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v * (G.degree v - 1))
        (Finset.mem_univ v₀)
      rw [hv₀] at hsplit; omega
    · push Not at hex3
      have hG_deg2' : ∀ v : V₁, G.degree v ≤ 2 := fun v ↦ by
        have h3 : (G.neighborSet v).encard ≤ 3 := hG_deg v
        rw [G.encard_neighborSet] at h3; have hle3 : G.degree v ≤ 3 := Nat.cast_le.mp h3
        have := hex3 v; omega
      have hG_all2 : ∀ v : V₁, G.degree v = 2 :=
        fin4_all_deg_eq_two hV1_4 (by omega) hG_deg2'
      have hG_line8 : 2 * Nat.card G.lineGraph.edgeSet = 8 := by
        rw [hG_line]; simp_rw [hG_all2]; simp [smul_eq_mul, hV1_4]
      have hG_cf3 : G.CliqueFree 3 := by
        intro T hT
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hT
        obtain ⟨u, hua, hub, huc⟩ := fin4_compl_triple hV1_4 hab.ne hac.ne hbc.ne
        have hu_not : u ∉ ({a, b, c} : Set V₁) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hua, hub, huc⟩
        obtain ⟨x, hx, y, hy, hxy⟩ :=
          Connected.exists_adj_mem_notMem hG (show a ∈ ({a, b, c} : Set V₁) by simp) hu_not
        have habc := is3Clique_triple_iff.mp hT
        have hnf_sub : ∀ {p q r : V₁}, q ≠ r → G.Adj p q → G.Adj p r → p = x →
            y ∈ ({q, r} : Finset V₁) := fun hqr hpq hpr hpx ↦ by
          rw [← neighborFinset_eq_pair_of_degree_eq_two hqr hpq hpr (hG_all2 _),
            G.mem_neighborFinset, hpx]; exact hxy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl
        · have := hnf_sub hbc.ne habc.1 habc.2.1 rfl
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact hy (by tauto)
        · have := hnf_sub hac.ne habc.1.symm habc.2.2 rfl
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact hy (by tauto)
        · have := hnf_sub hab.ne habc.2.1.symm habc.2.2.symm rfl
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact hy (by tauto)
      have hH_cfL3 : H.lineGraph.CliqueFree 3 :=
        (cliqueFree_lineGraph_three_of_cliqueFree_of_encard_le_two hG_cf3 fun v ↦ by
          rw [G.encard_neighborSet, hG_all2 v]; decide).comap φ.symm.toEmbedding.isContained
      have hH_line6 := sum_degree_mul_pred_le
        (fun w ↦ Nat.le_of_lt_succ (degree_le_of_cliqueFree_lineGraph_succ hH_cfL3 w)) hH_deg1
      rw [hsum_H] at hH_line6; omega
  · have hquad : ∀ d : ℕ, 4 * d ≤ d * (d - 1) + 6 := fun d ↦ by
      rcases d with _ | _ | _ | _ | d
      · simp
      · simp
      · simp
      · simp
      · rw [show d + 1 + 1 + 1 + 1 = d + 4 by omega, show d + 4 - 1 = d + 3 by omega]
        simp only [Nat.mul_add, Nat.add_mul]; omega
    have hlb : 4 * (2 * m) ≤ ∑ v : V₁, (G.degree v * (G.degree v - 1) + 6) := calc
      4 * (2 * m) = ∑ v : V₁, 4 * G.degree v := by rw [← Finset.mul_sum, hsum_G]
      _ ≤ ∑ v : V₁, (G.degree v * (G.degree v - 1) + 6) :=
        Finset.sum_le_sum fun v _ ↦ hquad (G.degree v)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hV1_4, smul_eq_mul,
      ← hG_line] at hlb; omega
  · have hGtop : G = ⊤ := eq_top_of_card_edgeFinset_eq_choose_two (by
      rw [← card_edgeSet, ← Nat.card_eq_fintype_card, hV1_4]; exact hm)
    have hdeg3 : ∀ v : V₁, G.degree v = 3 := fun v ↦ by rw [degree_eq_of_eq_top hGtop, hV1_4]
    have hG_line24 : 2 * Nat.card G.lineGraph.edgeSet = 24 := by
      rw [hG_line]; simp_rw [hdeg3]; simp [smul_eq_mul, hV1_4]
    omega

private lemma hcyc4_adj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j ↔
    (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
    (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 0 ∨ j = 2)) := by decide

private lemma hpath4_adj : ∀ i j : Fin 4, (pathGraph 4).Adj i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
    (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ j = 2) := by decide

private lemma small_connected_classify [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (h2 : 2 ≤ Fintype.card V) (h4 : Fintype.card V ≤ 4) :
    (Nat.card G.edgeSet = 1 ∧ Nonempty (G ≃g completeGraph (Fin 2))) ∨
    (Nat.card G.edgeSet = 2 ∧ Nonempty (G ≃g starGraph (0 : Fin 3))) ∨
    (Nat.card G.edgeSet = 3 ∧ Nat.card G.lineGraph.edgeSet = 3 ∧
      (Nonempty (G ≃g completeGraph (Fin 3)) ∨ Nonempty (G ≃g starGraph (0 : Fin 4)))) ∨
    (Nat.card G.edgeSet = 3 ∧ Nat.card G.lineGraph.edgeSet = 2 ∧ Nonempty (G ≃g pathGraph 4)) ∨
    (Nat.card G.edgeSet = 4 ∧ Nat.card G.lineGraph.edgeSet = 4 ∧ Nonempty (G ≃g cycleGraph 4)) ∨
    (Nat.card G.edgeSet = 4 ∧ Nat.card G.lineGraph.edgeSet = 5 ∧ Nonempty (G ≃g pawGraph)) ∨
    (Nat.card G.edgeSet = 5 ∧ Nonempty (G ≃g diamondGraph)) ∨
    (Nat.card G.edgeSet = 6 ∧ Nonempty (G ≃g completeGraph (Fin 4))) := by
  classical
  let m := Nat.card G.edgeSet
  have hm_lb : Fintype.card V ≤ m + 1 := by
    simpa [m, Nat.card_eq_fintype_card] using hG.card_vert_le_card_edgeSet_add_one
  have hm_ub : m ≤ (Fintype.card V).choose 2 := card_edgeSet_le_choose_two G
  have hdeg1 : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
    have := Connected.ncard_neighborSet_pos hG h2 v; rwa [G.ncard_neighborSet] at this
  have hsum : ∑ v : V, G.degree v = 2 * m := by
    rw [G.sum_degrees_eq_twice_card_edges, ← card_edgeSet, ← Nat.card_eq_fintype_card]
  have hG_line : 2 * Nat.card G.lineGraph.edgeSet = ∑ v : V, G.degree v * (G.degree v - 1) := by
    rw [two_mul_natCard_edgeSet_lineGraph]; simp_rw [G.ncard_neighborSet]
  rcases (show Fintype.card V = 2 ∨ Fintype.card V = 3 ∨ Fintype.card V = 4 by omega) with
    hV | hV | hV
  · have hm1 : m = 1 := by rw [hV] at hm_ub hm_lb; change m ≤ 1 at hm_ub; omega
    have htop : G = ⊤ := eq_top_of_card_edgeFinset_eq_choose_two (by
      rw [← card_edgeSet, ← Nat.card_eq_fintype_card, hV]; exact hm1)
    exact Or.inl ⟨hm1, ⟨htop ▸ _root_.SimpleGraph.Iso.completeGraph (Fintype.equivFinOfCardEq hV)⟩⟩
  · have hm23 : m = 2 ∨ m = 3 := by rw [hV] at hm_ub hm_lb; change m ≤ 3 at hm_ub; omega
    rcases hm23 with hm2 | hm3
    · obtain ⟨a, b, hab, _, hne_adj⟩ := exists_unique_nonedge_of_card_edgeFinset (G := G) (by
        rw [← card_edgeSet, ← Nat.card_eq_fintype_card, hV]; change m + 1 = 3; omega)
      have hc_pos : 0 < ({a, b} : Finset V)ᶜ.card := by
        rw [Finset.card_compl, Finset.card_pair hab, hV]; decide
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hc_pos
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hc
      refine Or.inr (Or.inl ⟨hm2, nonempty_iso_of_fin_adj hV ![c, a, b]
        (fin3_vec_inj hc.1 hc.2 hab) ?_⟩)
      intro i j; fin_cases i <;> fin_cases j <;>
        simp [starGraph_adj, hne_adj, hc.1, hc.2, hc.1.symm, hc.2.symm, hab, hab.symm, Sym2.eq_swap]
    · have htop : G = ⊤ := eq_top_of_card_edgeFinset_eq_choose_two (by
        rw [← card_edgeSet, ← Nat.card_eq_fintype_card, hV]; exact hm3)
      have hdeg2 : ∀ v : V, G.degree v = 2 := fun v ↦ by rw [degree_eq_of_eq_top htop, hV]
      have hl3 : Nat.card G.lineGraph.edgeSet = 3 := by
        have h2 : 2 * Nat.card G.lineGraph.edgeSet = 6 := by
          rw [hG_line]; simp_rw [hdeg2]; simp [smul_eq_mul, hV]
        omega
      exact Or.inr (Or.inr (Or.inl ⟨hm3, hl3,
        Or.inl ⟨htop ▸ _root_.SimpleGraph.Iso.completeGraph (Fintype.equivFinOfCardEq hV)⟩⟩))
  · have hm36 : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by
      have hm_ub' : m ≤ (Fintype.card V).choose 2 := hm_ub
      rw [hV] at hm_ub' hm_lb; change m ≤ 6 at hm_ub'; omega
    rcases hm36 with hm3 | hm4 | hm5 | hm6
    · by_cases hex3 : ∃ r : V, G.degree r = 3
      · obtain ⟨r, hr⟩ := hex3
        have hrem : ∑ v ∈ Finset.univ.erase r, G.degree v = 3 := by
          have := Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ r); omega
        have hdeg_other : ∀ v : V, v ≠ r → G.degree v = 1 := fun v hv ↦ by
          have hsub : ∑ w ∈ Finset.univ.erase r, (G.degree w - 1) = 0 := by
            have hc : (Finset.univ.erase r).card = ∑ _w ∈ Finset.univ.erase r, 1 := by simp
            have hadd : ∑ w ∈ Finset.univ.erase r, (G.degree w - 1 + 1) =
                ∑ w ∈ Finset.univ.erase r, G.degree w :=
              Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel (hdeg1 w)
            rw [Finset.sum_add_distrib, ← hc, Finset.card_erase_of_mem (Finset.mem_univ r),
              Finset.card_univ, hV, hrem] at hadd; omega
          have := Finset.sum_eq_zero_iff.mp hsub v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
          have := hdeg1 v; omega
        have hl3 : Nat.card G.lineGraph.edgeSet = 3 := by
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun v ↦ G.degree v * (G.degree v - 1)) (Finset.mem_univ r)
          have hzero : ∑ v ∈ Finset.univ.erase r, G.degree v * (G.degree v - 1) = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by rw [hdeg_other v (Finset.mem_erase.mp hv).1]; rfl
          rw [hr, hzero] at hsplit; omega
        have hcomp_nc : ({r}ᶜ : Set V).ncard = 3 := by
          have hset : ({r}ᶜ : Set V) = ((({r} : Finset V)ᶜ : Finset V) : Set V) := by
            simp [Finset.coe_compl]
          rw [hset, Set.ncard_coe_finset, Finset.card_compl, Finset.card_singleton, hV]
        obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
          exists_three_distinct_of_three_le_ncard (Set.toFinite _) (le_of_eq hcomp_nc.symm)
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ← ne_eq] at ha hb hc
        have hadj_r : ∀ v : V, v ≠ r → G.Adj r v := fun v hv ↦ adj_of_universal_fin4 hV hr hv
        have hadj_r' : ∀ v : V, v ≠ r → G.Adj v r := fun v hv ↦ (hadj_r v hv).symm
        have hno_edge : ∀ u v : V, u ≠ r → v ≠ r → ¬ G.Adj u v := fun u v hu hv huv ↦ by
          have hnf := neighborFinset_eq_singleton_of_degree_eq_one (hadj_r' u hu) (hdeg_other u hu)
          exact hv (Finset.mem_singleton.mp (hnf ▸ (G.mem_neighborFinset u v).mpr huv))
        refine Or.inr (Or.inr (Or.inl ⟨hm3, hl3, Or.inr (nonempty_iso_of_fin_adj hV ![r, a, b, c]
          (fin4_vec_inj ha.symm hb.symm hc.symm hab hac hbc) ?_)⟩))
        intro i j; fin_cases i <;> fin_cases j <;>
          simp [starGraph_adj, hadj_r, hadj_r', ha, hb, hc, hno_edge]
      · push Not at hex3
        have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
          have hlt : G.degree v < 4 := by simpa [hV] using G.degree_lt_card_verts v
          have := hex3 v; omega
        have hl2 : Nat.card G.lineGraph.edgeSet = 2 := by
          have hterm : ∑ v : V, G.degree v * (G.degree v - 1) = ∑ v : V, 2 * (G.degree v - 1) :=
            Finset.sum_congr rfl fun v _ ↦ by
              have := hdeg1 v; have := hdeg2 v
              rcases (show G.degree v = 1 ∨ G.degree v = 2 by omega) with h | h <;> simp [h]
          have hsub : ∑ v : V, (G.degree v - 1) + Fintype.card V = ∑ v : V, G.degree v := by
            have hc : Fintype.card V = ∑ _v : V, 1 := by simp
            rw [hc, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hdeg1 v)
          rw [hterm, ← Finset.mul_sum] at hG_line; omega
        have hex1 : ∃ x₁ : V, G.degree x₁ = 1 := by
          by_contra! hall2
          have : ∑ v : V, G.degree v = 8 := by
            have h2v : ∀ v : V, G.degree v = 2 := fun v ↦ by
              have := hall2 v; have := hdeg1 v; have := hdeg2 v; omega
            simp_rw [h2v]; simp [smul_eq_mul, hV]
          omega
        obtain ⟨x₁, hx1⟩ := hex1
        obtain ⟨x₂, hx12⟩ := G.degree_pos_iff_exists_adj x₁ |>.mp (by omega)
        have hnf1 := neighborFinset_eq_singleton_of_degree_eq_one hx12 hx1
        have hx2_deg : G.degree x₂ = 2 := by
          by_contra hne2
          have hx2_1 : G.degree x₂ = 1 := by have := hdeg1 x₂; have := hdeg2 x₂; omega
          exact Connected.not_adj_of_ncard_eq_one hG (by omega)
            (by rw [G.ncard_neighborSet, hx1]) (by rw [G.ncard_neighborSet, hx2_1]) hx12
        have hcard_er : 0 < ((G.neighborFinset x₂).erase x₁).card := by
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x₂ x₁).mpr hx12.symm),
            card_neighborFinset_eq_degree, hx2_deg]; omega
        obtain ⟨x₃, hx3_mem⟩ := Finset.card_pos.mp hcard_er
        obtain ⟨h31, hx23⟩ := Finset.mem_erase.mp hx3_mem; rw [G.mem_neighborFinset] at hx23
        have h12 := hx12.ne; have h23 := hx23.ne; have h13 := h31.symm
        have hnf2 := neighborFinset_eq_pair_of_degree_eq_two h13 hx12.symm hx23 hx2_deg
        obtain ⟨x₄, h41, h42, h43⟩ := fin4_compl_triple hV h12 h13 h23
        have hna13 : ¬ G.Adj x₁ x₃ := fun h ↦
          h23.symm (Finset.mem_singleton.mp (hnf1 ▸ (G.mem_neighborFinset x₁ x₃).mpr h))
        have hna14 : ¬ G.Adj x₁ x₄ := fun h ↦
          h42 (Finset.mem_singleton.mp (hnf1 ▸ (G.mem_neighborFinset x₁ x₄).mpr h))
        have hna24 : ¬ G.Adj x₂ x₄ := fun h ↦ by
          have := hnf2 ▸ (G.mem_neighborFinset x₂ x₄).mpr h; simp [h41, h43] at this
        obtain ⟨w, hw⟩ := G.degree_pos_iff_exists_adj x₄ |>.mp (hdeg1 x₄)
        have hwa : w ≠ x₄ := hw.ne'
        have huniv := finset4_eq_univ hV h12 h13 h41.symm h23 h42.symm h43.symm
        have hx34 : G.Adj x₃ x₄ := by
          have hmem : w ∈ ({x₁, x₂, x₃, x₄} : Finset V) := huniv ▸ Finset.mem_univ w
          have hsub : w = x₁ ∨ w = x₂ ∨ w = x₃ ∨ w = x₄ := by
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
          rcases hsub with rfl | rfl | rfl | rfl <;>
            first | exact False.elim (hna14 hw.symm) | exact False.elim (hna24 hw.symm) |
              exact hw.symm | exact False.elim (hwa rfl)
        have hna13' : ¬ G.Adj x₃ x₁ := fun h ↦ hna13 h.symm
        have hna14' : ¬ G.Adj x₄ x₁ := fun h ↦ hna14 h.symm
        have hna24' : ¬ G.Adj x₄ x₂ := fun h ↦ hna24 h.symm
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hm3, hl2, nonempty_iso_of_fin_adj hV
          ![x₁, x₂, x₃, x₄] (fin4_vec_inj h12 h13 h41.symm h23 h42.symm h43.symm) ?_⟩)))
        intro i j; fin_cases i <;> fin_cases j <;>
          simp [hpath4_adj, hx12, hx12.symm, hx23, hx23.symm, hx34, hx34.symm,
            hna13, hna13', hna14, hna14', hna24, hna24']
    · by_cases hex3 : ∃ a : V, G.degree a = 3
      · obtain ⟨a, ha3⟩ := hex3
        have hadj_a : ∀ v : V, v ≠ a → G.Adj a v := fun v hv ↦ adj_of_universal_fin4 hV ha3 hv
        have hadj_a' : ∀ v : V, v ≠ a → G.Adj v a := fun v hv ↦ (hadj_a v hv).symm
        have hrem : ∑ v ∈ Finset.univ.erase a, G.degree v = 5 := by
          have := Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ a); omega
        have hex_d : ∃ d ∈ Finset.univ.erase a, G.degree d = 1 := by
          by_contra! hno1
          have hc : (Finset.univ.erase a).card = 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hV]
          have hge6 : 6 ≤ ∑ v ∈ Finset.univ.erase a, G.degree v := calc
            6 = ∑ _v ∈ Finset.univ.erase a, 2 := by simp [hc]
            _ ≤ ∑ v ∈ Finset.univ.erase a, G.degree v :=
              Finset.sum_le_sum fun v hv ↦ by have := hdeg1 v; have := hno1 v hv; omega
          omega
        obtain ⟨d, hd_mem, hd1⟩ := hex_d
        have hda : d ≠ a := (Finset.mem_erase.mp hd_mem).1
        have hbc_card : ((Finset.univ.erase a).erase d).card = 2 := by
          rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, hV]
        obtain ⟨b, c, hbc, hbc_eq⟩ := Finset.card_eq_two.mp hbc_card
        have hb_mem : b ∈ (Finset.univ.erase a).erase d := hbc_eq ▸ by simp
        have hc_mem : c ∈ (Finset.univ.erase a).erase d := hbc_eq ▸ by simp
        have hba := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).1
        have hbd := (Finset.mem_erase.mp hb_mem).1
        have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
        have hcd := (Finset.mem_erase.mp hc_mem).1
        have hnf_d := neighborFinset_eq_singleton_of_degree_eq_one (hadj_a' d hda) hd1
        have hndb : ¬ G.Adj d b := fun h ↦
          hba (Finset.mem_singleton.mp (hnf_d ▸ (G.mem_neighborFinset d b).mpr h))
        have hndc : ¬ G.Adj d c := fun h ↦
          hca (Finset.mem_singleton.mp (hnf_d ▸ (G.mem_neighborFinset d c).mpr h))
        have huniv := finset4_eq_univ hV hba.symm hca.symm hda.symm hbc hbd hcd
        have hsub_b : G.neighborFinset b ⊆ {a, c} := fun z hz ↦ by
          have hzb : z ≠ b := ((G.mem_neighborFinset b z).mp hz).ne'
          have hzd : z ≠ d := fun h ↦ hndb (h ▸ (G.mem_neighborFinset b z).mp hz).symm
          have := huniv ▸ Finset.mem_univ z
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        have hsub_c : G.neighborFinset c ⊆ {a, b} := fun z hz ↦ by
          have hzc : z ≠ c := ((G.mem_neighborFinset c z).mp hz).ne'
          have hzd : z ≠ d := fun h ↦ hndc (h ▸ (G.mem_neighborFinset c z).mp hz).symm
          have := huniv ▸ Finset.mem_univ z
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        have hb_le2 : G.degree b ≤ 2 := by simpa [Finset.card_pair hca.symm] using
          (card_neighborFinset_eq_degree _ _).symm.trans_le (Finset.card_le_card hsub_b)
        have hc_le2 : G.degree c ≤ 2 := by simpa [Finset.card_pair hba.symm] using
          (card_neighborFinset_eq_degree _ _).symm.trans_le (Finset.card_le_card hsub_c)
        have hrem_split : G.degree d + (G.degree b + G.degree c) = 5 := by
          have h1 := Finset.add_sum_erase (Finset.univ.erase a) (fun v ↦ G.degree v) hd_mem
          have h2' : ∑ v ∈ (Finset.univ.erase a).erase d, G.degree v = G.degree b + G.degree c := by
            rw [hbc_eq, Finset.sum_pair hbc]
          omega
        have hb2 : G.degree b = 2 := by omega
        have hc2 : G.degree c = 2 := by omega
        have hl5 : Nat.card G.lineGraph.edgeSet = 5 := by
          have h1 := Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v * (G.degree v - 1))
            (Finset.mem_univ a)
          have h2' := Finset.add_sum_erase (Finset.univ.erase a)
            (fun v ↦ G.degree v * (G.degree v - 1)) hd_mem
          have h3' : ∑ v ∈ (Finset.univ.erase a).erase d, G.degree v * (G.degree v - 1) =
              G.degree b * (G.degree b - 1) + G.degree c * (G.degree c - 1) := by
            rw [hbc_eq, Finset.sum_pair hbc]
          rw [ha3] at h1; rw [hd1] at h2'; rw [hb2, hc2] at h3'; omega
        have hbc_adj : G.Adj b c := (G.mem_neighborFinset b c).mp ((Finset.eq_of_subset_of_card_le
          hsub_b (by rw [Finset.card_pair hca.symm, card_neighborFinset_eq_degree, hb2])) ▸ by simp)
        have hndb' : ¬ G.Adj b d := fun h ↦ hndb h.symm
        have hndc' : ¬ G.Adj c d := fun h ↦ hndc h.symm
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm4, hl5,
          nonempty_iso_of_fin_adj hV ![a, b, c, d]
            (fin4_vec_inj hba.symm hca.symm hda.symm hbc hbd hcd) ?_⟩)))))
        intro i j; fin_cases i <;> fin_cases j <;> simp [pawGraph, starGraph_adj, hadj_a, hadj_a',
          hba, hca, hda, hbc_adj, hbc_adj.symm, hndb, hndb', hndc, hndc']
      · push Not at hex3
        have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
          have hlt : G.degree v < 4 := by simpa [hV] using G.degree_lt_card_verts v
          have := hex3 v; omega
        have hall2 : ∀ v : V, G.degree v = 2 := fin4_all_deg_eq_two hV (by omega) hdeg2
        have hl4 : Nat.card G.lineGraph.edgeSet = 4 := by
          have h2 : 2 * Nat.card G.lineGraph.edgeSet = 8 := by
            rw [hG_line]; simp_rw [hall2]; simp [smul_eq_mul, hV]
          omega
        obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
        obtain ⟨v₁, v₃, hv13, hv0_nf⟩ := Finset.card_eq_two.mp
          (by rw [card_neighborFinset_eq_degree, hall2 v₀] : (G.neighborFinset v₀).card = 2)
        have hv01 : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp (hv0_nf ▸ by simp)
        have hv03 : G.Adj v₀ v₃ := (G.mem_neighborFinset v₀ v₃).mp (hv0_nf ▸ by simp)
        obtain ⟨v₂, h20, h21, h23⟩ := fin4_compl_triple hV hv01.ne hv03.ne hv13
        have hna02 : ¬ G.Adj v₀ v₂ := fun h ↦ by
          have := hv0_nf ▸ (G.mem_neighborFinset v₀ v₂).mpr h; simp [h21, h23] at this
        have huniv := finset4_eq_univ hV hv01.ne h20.symm hv03.ne h21.symm hv13 h23
        have hnf2 : G.neighborFinset v₂ = {v₁, v₃} := by
          refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
            (by rw [Finset.card_pair hv13, card_neighborFinset_eq_degree, hall2 v₂])
          have hz2 : z ≠ v₂ := ((G.mem_neighborFinset v₂ z).mp hz).ne'
          have hz0 : z ≠ v₀ := fun h ↦ hna02 (h ▸ (G.mem_neighborFinset v₂ z).mp hz).symm
          have := huniv ▸ Finset.mem_univ z
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        have hv21 : G.Adj v₂ v₁ := (G.mem_neighborFinset v₂ v₁).mp (hnf2 ▸ by simp)
        have hv23 : G.Adj v₂ v₃ := (G.mem_neighborFinset v₂ v₃).mp (hnf2 ▸ by simp)
        have hna13 : ¬ G.Adj v₁ v₃ := fun h ↦ by
          have hsub : ({v₀, v₂, v₃} : Finset V) ⊆ G.neighborFinset v₁ := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> simp [hv01.symm, hv21.symm, h]
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [h20.symm, hv03.ne]), Finset.card_pair h23,
            card_neighborFinset_eq_degree, hall2 v₁] at hle; omega
        have hna02' : ¬ G.Adj v₂ v₀ := fun h ↦ hna02 h.symm
        have hna13' : ¬ G.Adj v₃ v₁ := fun h ↦ hna13 h.symm
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm4, hl4, nonempty_iso_of_fin_adj hV
          ![v₀, v₁, v₂, v₃] (fin4_vec_inj hv01.ne h20.symm hv03.ne h21.symm hv13 h23) ?_⟩))))
        intro i j; fin_cases i <;> fin_cases j <;>
          simp [hcyc4_adj, hv01, hv01.symm, hv03, hv03.symm, hv21, hv21.symm,
            hv23, hv23.symm, hna02, hna02', hna13, hna13']
    · obtain ⟨a, b, hab, _, hne_adj⟩ := exists_unique_nonedge_of_card_edgeFinset (G := G) (by
        rw [← card_edgeSet, ← Nat.card_eq_fintype_card, hV]; change m + 1 = 6; omega)
      obtain ⟨c, hca, hcb⟩ := fin4_compl_pair hV hab
      obtain ⟨d, hda, hdb, hdc⟩ := fin4_compl_triple hV hab hca.symm hcb.symm
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm5,
        nonempty_iso_of_fin_adj hV ![a, b, c, d]
          (fin4_vec_inj hab hca.symm hda.symm hcb.symm hdb.symm hdc.symm) ?_⟩))))))
      intro i j; fin_cases i <;> fin_cases j <;>
        simp [diamondGraph, hne_adj, hab, hab.symm, hca, hca.symm, hcb, hcb.symm,
          hda, hda.symm, hdb, hdb.symm, hdc, hdc.symm, Sym2.eq_swap]
    · have htop : G = ⊤ := eq_top_of_card_edgeFinset_eq_choose_two (by
        rw [← card_edgeSet, ← Nat.card_eq_fintype_card, hV]; exact hm6)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm6,
        ⟨htop ▸ _root_.SimpleGraph.Iso.completeGraph (Fintype.equivFinOfCardEq hV)⟩⟩))))))

private lemma nonempty_iso_of_lineGraph_iso_of_card_le_four [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected)
    (hG2 : 2 ≤ Fintype.card V₁) (hH2 : 2 ≤ Fintype.card V₂)
    (hG4 : Fintype.card V₁ ≤ 4) (hH4 : Fintype.card V₂ ≤ 4)
    (φ : G.lineGraph ≃g H.lineGraph) :
    Nonempty (G ≃g H) ∨
      (Nonempty (G ≃g completeGraph (Fin 3)) ∧ Nonempty (H ≃g starGraph (0 : Fin 4))) ∨
      (Nonempty (G ≃g starGraph (0 : Fin 4)) ∧ Nonempty (H ≃g completeGraph (Fin 3))) := by
  have hm : Nat.card G.edgeSet = Nat.card H.edgeSet := Nat.card_congr φ.toEquiv
  have hl : Nat.card G.lineGraph.edgeSet = Nat.card H.lineGraph.edgeSet :=
    Nat.card_congr φ.mapEdgeSet
  rcases small_connected_classify G hG hG2 hG4 with
    ⟨hm1, ⟨g1⟩⟩ | ⟨hm2, ⟨g2⟩⟩ | ⟨hm3, hl3, g3⟩ | ⟨hm3, hl2, ⟨g4⟩⟩ |
    ⟨hm4, hl4, ⟨g5⟩⟩ | ⟨hm4, hl5, ⟨g6⟩⟩ | ⟨hm5, ⟨g7⟩⟩ | ⟨hm6, ⟨g8⟩⟩ <;>
  rcases small_connected_classify H hH hH2 hH4 with
    ⟨hm1', ⟨h1⟩⟩ | ⟨hm2', ⟨h2⟩⟩ | ⟨hm3', hl3', h3⟩ | ⟨hm3', hl2', ⟨h4⟩⟩ |
    ⟨hm4', hl4', ⟨h5⟩⟩ | ⟨hm4', hl5', ⟨h6⟩⟩ | ⟨hm5', ⟨h7⟩⟩ | ⟨hm6', ⟨h8⟩⟩
  all_goals try exact False.elim (by omega)
  · exact Or.inl ⟨g1.trans h1.symm⟩
  · exact Or.inl ⟨g2.trans h2.symm⟩
  · rcases g3 with hG3 | hG3 <;> rcases h3 with hH3 | hH3
    · obtain ⟨g⟩ := hG3; obtain ⟨h⟩ := hH3; exact Or.inl ⟨g.trans h.symm⟩
    · exact Or.inr (Or.inl ⟨hG3, hH3⟩)
    · exact Or.inr (Or.inr ⟨hG3, hH3⟩)
    · obtain ⟨g⟩ := hG3; obtain ⟨h⟩ := hH3; exact Or.inl ⟨g.trans h.symm⟩
  · exact Or.inl ⟨g4.trans h4.symm⟩
  · exact Or.inl ⟨g5.trans h5.symm⟩
  · exact Or.inl ⟨g6.trans h6.symm⟩
  · exact Or.inl ⟨g7.trans h7.symm⟩
  · exact Or.inl ⟨g8.trans h8.symm⟩

/-- **Whitney's isomorphism theorem (preconnected form)**: for finite preconnected simple graphs
`G` and `H` with no isolated vertices, `G.lineGraph ≃g H.lineGraph` if and only if `G ≃g H` or
`{G, H} = {K_3, K_{1,3}}`. -/
theorem lineGraph_iso_iff_of_preconnected [Finite V₁] [Finite V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Preconnected) (hH : H.Preconnected)
    (hG_iso : ∀ v : V₁, (G.neighborSet v).Nonempty)
    (hH_iso : ∀ w : V₂, (H.neighborSet w).Nonempty) :
    Nonempty (G.lineGraph ≃g H.lineGraph) ↔
      Nonempty (G ≃g H) ∨
        (Nonempty (G ≃g completeGraph (Fin 3)) ∧ Nonempty (H ≃g starGraph (0 : Fin 4))) ∨
        (Nonempty (G ≃g starGraph (0 : Fin 4)) ∧ Nonempty (H ≃g completeGraph (Fin 3))) := by
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  constructor
  · rintro ⟨φ⟩
    by_cases hE₁ : IsEmpty V₁
    · have hE_edge : IsEmpty H.edgeSet := Equiv.isEmpty φ.symm.toEquiv
      have hE₂ : IsEmpty V₂ := ⟨fun w ↦ by
        obtain ⟨w', hw'⟩ := hH_iso w
        exact hE_edge.false ⟨s(w, w'), hw'⟩⟩
      let eEmpty : G ≃g H :=
        { toEquiv := Equiv.equivOfIsEmpty V₁ V₂
          map_rel_iff' := fun {a} ↦ isEmptyElim a }
      exact Or.inl ⟨eEmpty⟩
    · rw [not_isEmpty_iff] at hE₁
      obtain ⟨v⟩ := hE₁; obtain ⟨v', hv'⟩ := hG_iso v
      have hH_edge : Nonempty H.edgeSet := ⟨φ ⟨s(v, v'), hv'⟩⟩
      have hE₂ : Nonempty V₂ := by
        obtain ⟨⟨e, _⟩⟩ := hH_edge; induction e using Sym2.ind with | _ a _ => exact ⟨a⟩
      obtain ⟨w⟩ := hE₂; obtain ⟨w', hw'⟩ := hH_iso w
      have : Nonempty V₁ := ⟨v⟩; have : Nonempty V₂ := ⟨w⟩
      have hG2 : 2 ≤ Fintype.card V₁ := Fintype.one_lt_card_iff.mpr ⟨v, v', hv'.ne⟩
      have hH2 : 2 ≤ Fintype.card V₂ := Fintype.one_lt_card_iff.mpr ⟨w, w', hw'.ne⟩
      by_cases h4 : Fintype.card V₁ ≤ 4
      · exact nonempty_iso_of_lineGraph_iso_of_card_le_four ⟨hG⟩ ⟨hH⟩ hG2 hH2 h4
          (card_le_four_of_lineGraph_iso ⟨hG⟩ ⟨hH⟩ hH_iso h4 ⟨φ⟩) φ
      · have h5₂ : 5 ≤ Fintype.card V₂ := by
          by_contra! hH4
          exact h4 (card_le_four_of_lineGraph_iso ⟨hH⟩ ⟨hG⟩ hG_iso (by omega) ⟨φ.symm⟩)
        exact Or.inl (exists_iso_of_lineGraph_iso_of_five_le ⟨hG⟩ ⟨hH⟩ (by omega) h5₂ φ)
  · have hK3 : (completeGraph (Fin 3)).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph :=
      completeGraphFinThreeIsoLineGraph.symm.trans
        completeGraphFinThreeIsoLineGraphStarGraphFinFour
    rintro (he | ⟨hG3, hH3⟩ | ⟨hG3, hH3⟩)
    · obtain ⟨e⟩ := he; exact ⟨e.lineGraph⟩
    · obtain ⟨eG⟩ := hG3; obtain ⟨eH⟩ := hH3
      exact ⟨(eG.lineGraph.trans hK3).trans eH.lineGraph.symm⟩
    · obtain ⟨eG⟩ := hG3; obtain ⟨eH⟩ := hH3
      exact ⟨(eG.lineGraph.trans hK3.symm).trans eH.lineGraph.symm⟩

/-- **Whitney's isomorphism theorem**: for finite connected simple graphs `G` and `H` with no
isolated vertices, `G.lineGraph ≃g H.lineGraph` if and only if `G ≃g H` or
`{G, H} = {K_3, K_{1,3}}`. -/
theorem lineGraph_iso_iff [Finite V₁] [Finite V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected)
    (hG_iso : ∀ v : V₁, (G.neighborSet v).Nonempty)
    (hH_iso : ∀ w : V₂, (H.neighborSet w).Nonempty) :
    Nonempty (G.lineGraph ≃g H.lineGraph) ↔
      Nonempty (G ≃g H) ∨
        (Nonempty (G ≃g completeGraph (Fin 3)) ∧ Nonempty (H ≃g starGraph (0 : Fin 4))) ∨
        (Nonempty (G ≃g starGraph (0 : Fin 4)) ∧ Nonempty (H ≃g completeGraph (Fin 3))) :=
  lineGraph_iso_iff_of_preconnected hG.preconnected hH.preconnected hG_iso hH_iso

/-- **Connected vertex-count bound**: if finite connected graphs `G` and `H` have no isolated
vertices, `G.lineGraph ≃g H.lineGraph`, and `G ≇ starGraph (0 : Fin 4)`, then
`Fintype.card V₁ ≤ Fintype.card V₂`. -/
theorem card_le_of_lineGraph_iso [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected)
    (hG_iso : ∀ v : V₁, (G.neighborSet v).Nonempty)
    (hH_iso : ∀ w : V₂, (H.neighborSet w).Nonempty)
    (hL : Nonempty (G.lineGraph ≃g H.lineGraph))
    (hno : IsEmpty (G ≃g starGraph (0 : Fin 4))) :
    Fintype.card V₁ ≤ Fintype.card V₂ := by
  rcases (lineGraph_iso_iff hG hH hG_iso hH_iso).mp hL with he | ⟨hG3, hH3⟩ | ⟨hG3, -⟩
  · obtain ⟨e⟩ := he; exact le_of_eq e.card_eq
  · obtain ⟨eG⟩ := hG3; obtain ⟨eH⟩ := hH3
    have h1 : Fintype.card V₁ = 3 := by simpa using eG.card_eq
    have h2 : Fintype.card V₂ = 4 := by simpa using eH.card_eq
    omega
  · obtain ⟨eG⟩ := hG3; exact False.elim (hno.false eG)

end WhitneyTheorem

/-! ### 3. Disconnected Vertex-Count Rigidity -/

section DisconnectedExtension

variable {V₁ V₂ : Type*}

/-- **Disconnected vertex-count bound**: if finite simple graphs `G` and `H` have no isolated
vertices, `G.lineGraph ≃g H.lineGraph`, and no connected component of `G` is isomorphic to
`starGraph (0 : Fin 4)`, then `Fintype.card V₁ ≤ Fintype.card V₂`. -/
theorem card_le_of_lineGraph_iso_of_not_isIsolated [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG_iso : ∀ v : V₁, (G.neighborSet v).Nonempty)
    (hH_iso : ∀ w : V₂, (H.neighborSet w).Nonempty)
    (hL : Nonempty (G.lineGraph ≃g H.lineGraph))
    (hno : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g starGraph (0 : Fin 4))) :
    Fintype.card V₁ ≤ Fintype.card V₂ := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let _ : ∀ c : G.ConnectedComponent, Fintype c := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ d : H.ConnectedComponent, Fintype d := fun _ ↦ Fintype.ofFinite _
  obtain ⟨φ⟩ := hL
  let eG := ConnectedComponent.lineGraphEquiv G hG_iso
  let eH := ConnectedComponent.lineGraphEquiv H hH_iso
  let ψ : G.ConnectedComponent ≃ H.ConnectedComponent :=
    (eG.trans φ.connectedComponentEquiv).trans eH.symm
  have hcomp_iso : ∀ c : G.ConnectedComponent,
      Nonempty ((c.toSimpleGraph).lineGraph ≃g ((ψ c).toSimpleGraph).lineGraph) := fun c ↦ by
    let d₁ := eG c; let d₂ := φ.connectedComponentEquiv d₁
    have hd₂ : eH (ψ c) = d₂ := eH.apply_symm_apply _
    let mid : d₁.toSimpleGraph ≃g d₂.toSimpleGraph :=
      { toEquiv := _root_.SimpleGraph.ConnectedComponent.isoEquivSupp φ d₁
        map_rel_iff' := fun {a b} ↦ φ.map_rel_iff }
    exact ⟨((ConnectedComponent.lineGraphIso G hG_iso c).trans mid).trans
      (hd₂ ▸ (ConnectedComponent.lineGraphIso H hH_iso (ψ c)).symm)⟩
  have hcard_le : ∀ c : G.ConnectedComponent, Fintype.card c ≤ Fintype.card (ψ c) := fun c ↦
    card_le_of_lineGraph_iso c.connected_toSimpleGraph (ψ c).connected_toSimpleGraph
      (fun ⟨v, hv⟩ ↦ by
        obtain ⟨u, hu⟩ := hG_iso v; exact ⟨⟨u, (c.mem_supp_congr_adj hu).mp hv⟩, hu⟩)
      (fun ⟨w, hw⟩ ↦ by
        obtain ⟨u, hu⟩ := hH_iso w; exact ⟨⟨u, ((ψ c).mem_supp_congr_adj hu).mp hw⟩, hu⟩)
      (hcomp_iso c) (hno c)
  calc Fintype.card V₁ = Fintype.card (Σ c : G.ConnectedComponent, c) :=
        Fintype.card_congr G.verticesEquivSigmaConnectedComponent
    _ = ∑ c : G.ConnectedComponent, Fintype.card c := Fintype.card_sigma
    _ ≤ ∑ c : G.ConnectedComponent, Fintype.card (ψ c) := Finset.sum_le_sum fun c _ ↦ hcard_le c
    _ = ∑ d : H.ConnectedComponent, Fintype.card d := Fintype.sum_equiv ψ _ _ (fun _ ↦ rfl)
    _ = Fintype.card (Σ d : H.ConnectedComponent, d) := (Fintype.card_sigma).symm
    _ = Fintype.card V₂ := (Fintype.card_congr H.verticesEquivSigmaConnectedComponent).symm

end DisconnectedExtension

section Witnesses

/-- Positive `[Nontrivial]` exception witness: `(completeGraph (Fin 3)).lineGraph` and
`(starGraph (0 : Fin 4)).lineGraph` are isomorphic while `completeGraph (Fin 3)` and
`starGraph (0 : Fin 4)` are non-isomorphic. -/
theorem lineGraph_completeGraph_fin_three_iso_starGraph_fin_four :
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 4) ∧
      Nonempty ((completeGraph (Fin 3)).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph) ∧
      IsEmpty (completeGraph (Fin 3) ≃g starGraph (0 : Fin 4)) :=
  ⟨inferInstance, inferInstance,
    ⟨completeGraphFinThreeIsoLineGraph.symm.trans
      completeGraphFinThreeIsoLineGraphStarGraphFinFour⟩,
    ⟨fun e ↦ by have := e.card_eq; simp at this⟩⟩

/-- A `5`-vertex non-regular connected graph (`K_{1,4}` plus one edge between two leaves)
witnessing Whitney rigidity on `5` vertices. -/
@[expose] def fiveVertexRigidityGraph : SimpleGraph (Fin 5) :=
  _root_.SimpleGraph.mk (fun x y ↦ x ≠ y ∧ ((x = 0 ∨ y = 0) ∨ s(x, y) = s(1, 2)))

/-- Decidable adjacency on `PaperLib.SimpleGraph.fiveVertexRigidityGraph`. -/
instance instDecidableRelFiveVertexRigidityGraphAdj : DecidableRel fiveVertexRigidityGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ ((x = 0 ∨ y = 0) ∨ s(x, y) = s(1, 2))))

/-- `fiveVertexRigidityGraph` is connected with no isolated vertices. -/
theorem connected_fiveVertexRigidityGraph :
    fiveVertexRigidityGraph.Connected ∧
      ∀ v : Fin 5, (fiveVertexRigidityGraph.neighborSet v).Nonempty := by
  have hle : starGraph (0 : Fin 5) ≤ fiveVertexRigidityGraph := fun _ _ ⟨hne, hor⟩ ↦
    ⟨hne, Or.inl hor⟩
  have hconn : fiveVertexRigidityGraph.Connected := (connected_starGraph (0 : Fin 5)).mono hle
  have hnt : Nontrivial (Fin 5) := inferInstance
  exact ⟨hconn, fun v ↦ hconn.preconnected.exists_adj_of_nontrivial v⟩

/-- Positive `[Nontrivial]` rigidity witness on `5` vertices: any finite connected graph `H`
without isolated vertices whose line graph is isomorphic to `fiveVertexRigidityGraph.lineGraph`
is isomorphic to `fiveVertexRigidityGraph`. -/
theorem fiveVertexRigidityGraph_rigidity {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.Connected) (hH_iso : ∀ w : W, (H.neighborSet w).Nonempty)
    (hL : Nonempty (fiveVertexRigidityGraph.lineGraph ≃g H.lineGraph)) :
    Nontrivial (Fin 5) ∧ Nonempty (fiveVertexRigidityGraph ≃g H) := by
  refine ⟨inferInstance, ?_⟩
  rcases (lineGraph_iso_iff connected_fiveVertexRigidityGraph.1 hH
      connected_fiveVertexRigidityGraph.2 hH_iso).mp hL with
    he | ⟨⟨eG⟩, -⟩ | ⟨⟨eG⟩, -⟩
  · exact he
  · have := eG.card_eq; simp at this
  · have := eG.card_eq; simp at this

/-- Negative `[Nontrivial]` separation witness: `fiveVertexRigidityGraph.lineGraph` is not
isomorphic to `(pathGraph 5).lineGraph`. -/
theorem isEmpty_fiveVertexRigidityGraph_lineGraph_iso_pathGraph_five :
    Nontrivial (Fin 5) ∧
      IsEmpty (fiveVertexRigidityGraph.lineGraph ≃g (pathGraph 5).lineGraph) := by
  refine ⟨inferInstance, ⟨fun φ ↦ ?_⟩⟩
  have h1 : fiveVertexRigidityGraph.edgeFinset.card = 5 := by decide
  have h2 : (pathGraph 5).edgeFinset.card = 4 := by decide
  rw [← card_edgeSet] at h1 h2
  have heq := Fintype.card_congr φ.toEquiv
  omega

end Witnesses

end PaperLib.SimpleGraph
