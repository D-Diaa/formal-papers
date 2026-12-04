/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.SimpleGraph.StarPartition

/-!
# Induced Star Partitions, Simple Weak Components, and Star Potential in Digraphs

This module develops induced star partitions for finite loopless directed graphs (`Digraph V`),
lifting the Erdős–Gyárfás–Kohayakawa rooted star partition theorem from
`PaperLib.Combinatorics.SimpleGraph.StarPartition` to weakly connected and general digraphs:

1. **Induced stars in a digraph (`Digraph.IsInducedStar`)**: finite vertex subsets whose induced
   inclusive underlying simple graph is a star of order at least `2`, with center-adjacency and
   pair characterizations, converse and induced-subdigraph transport
   (`Digraph.isInducedStar_induce_iff`, `Digraph.arcCountBetween_induce`), arc-count lower bounds
   (`P.card - 1 ≤ D.arcCountBetween P P` and `P.card ≤ D.arcCountBetween P P` in the presence of a
   bidirected edge), and the center total-degree upper bound
   (`D.arcCountBetween P P ≤ D.totalDegree c`).
2. **Simple weakly connected components and star potential (`Digraph.WCC.IsSimple`,
   `Digraph.simpleComponentCount`, `Digraph.starPotential`)**: oriented weak components, the count
   `τ(D)` of simple components, the star potential `L(D) = (|V| - τ(D)) / 2`, nonnegativity,
   converse and empty-digraph identities, connected-digraph evaluations, and the componentwise
   summation identity `Digraph.starPotential_eq_sum_wcc`.
3. **Connected digraph star partitions (`Digraph.exists_star_partition_of_connected`)**: every
   finite loopless weakly connected digraph admits a pairwise-disjoint vertex partition into
   induced stars and at most one singleton whose internal arc sum is at least `(|V| - 1) / 2`,
   and at least `|V| / 2` whenever the digraph is not oriented (contains a bidirected pair).
4. **General digraph star partitions (`Digraph.exists_star_partition`)**: applying the connected
   theorem componentwise partitions any finite loopless digraph into induced stars and singletons
   whose internal arc sum is at least `D.starPotential`.
5. **Concrete nontrivial witnesses**: explicit positive and negative witnesses on `Fin 2` and
   `Fin 3` separating induced stars from triangles and singletons, separating simple from
   non-simple weak components, and evaluating `Digraph.simpleComponentCount` and
   `Digraph.starPotential` on single-arc, bidirected, and out-star digraphs.

## Main declarations

- `Digraph.IsInducedStar`, `Digraph.isInducedStar_def`, `Digraph.isInducedStar_iff`,
  `Digraph.IsInducedStar.two_le_card`, `Digraph.isInducedStar_iff_exists_center`,
  `Digraph.IsInducedStar.exists_center`, `Digraph.isInducedStar_pair_iff`,
  `Digraph.isInducedStar_reverse_iff`, `Digraph.isInducedStar_induce_iff`,
  `Digraph.arcCountBetween_induce`, `Digraph.IsInducedStar.card_sub_one_le_arcCountBetween`,
  `Digraph.IsInducedStar.card_le_arcCountBetween_of_exists_bidirected`,
  `Digraph.two_le_arcCountBetween_pair`, `Digraph.arcCountBetween_self_le_totalDegree`,
  `Digraph.IsInducedStar.exists_center_arcCountBetween_le_totalDegree`
- `Digraph.WCC.connected_induce`, `Digraph.WCC.sum_card_finset`, `Digraph.WCC.IsSimple`,
  `Digraph.WCC.isSimple_def`, `Digraph.WCC.isSimple_iff`, `Digraph.WCC.isSimple_iff_forall`,
  `Digraph.WCC.isSimple_of_isOriented`, `Digraph.WCC.isSimple_of_card_eq_one`
- `Digraph.simpleComponentCount`, `Digraph.simpleComponentCount_def`,
  `Digraph.simpleComponentCount_eq_card_filter`, `Digraph.simpleComponentCount_le_card`,
  `Digraph.simpleComponentCount_reverse`, `Digraph.simpleComponentCount_bot`,
  `Digraph.simpleComponentCount_of_connected_of_isOriented`,
  `Digraph.simpleComponentCount_of_connected_of_not_isOriented`
- `Digraph.starPotential`, `Digraph.starPotential_def`, `Digraph.starPotential_nonneg`,
  `Digraph.two_mul_starPotential_add_simpleComponentCount`, `Digraph.starPotential_eq_sum_wcc`,
  `Digraph.starPotential_reverse`, `Digraph.starPotential_bot`,
  `Digraph.starPotential_of_connected_of_isOriented`,
  `Digraph.starPotential_of_connected_of_not_isOriented`
- `Digraph.exists_star_partition_of_connected`, `Digraph.exists_star_partition`
- `Digraph.isInducedStar_outStarFinThree_univ`,
  `Digraph.not_isInducedStar_outStarFinThree_singleton`,
  `Digraph.not_isInducedStar_top_loopless_fin3_univ`, `Digraph.isSimple_singleArcFinTwo_wcc`,
  `Digraph.not_isSimple_top_loopless_fin2_wcc`, `Digraph.starPotential_singleArcFinTwo`,
  `Digraph.starPotential_top_loopless_fin2`, `Digraph.starPotential_outStarFinThree`
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### 1. Induced Stars and Arc Bounds in a Digraph -/

section InducedStar

variable {V : Type*}

private lemma toSimpleGraphInclusive_adj_iff (D : Digraph V) {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := Iff.rfl

/-- A finite vertex subset `P` of a digraph `D` is an *induced star* if it is an induced star of
the inclusive underlying simple graph `D.toSimpleGraphInclusive` (that is, its induced underlying
graph is a star on at least `2` vertices). -/
def IsInducedStar (D : Digraph V) (P : Finset V) : Prop :=
  D.toSimpleGraphInclusive.IsInducedStar P

/-- Definitional expansion of `Digraph.IsInducedStar`. -/
lemma isInducedStar_def (D : Digraph V) (P : Finset V) :
    D.IsInducedStar P = D.toSimpleGraphInclusive.IsInducedStar P := rfl

/-- Characterization of `Digraph.IsInducedStar` via the inclusive underlying simple graph. -/
@[simp, grind =]
lemma isInducedStar_iff (D : Digraph V) (P : Finset V) :
    D.IsInducedStar P ↔ D.toSimpleGraphInclusive.IsInducedStar P := Iff.rfl

/-- Every induced star in a digraph has at least `2` vertices. -/
theorem IsInducedStar.two_le_card {D : Digraph V} {P : Finset V} (h : D.IsInducedStar P) :
    2 ≤ P.card :=
  SimpleGraph.IsInducedStar.two_le_card h

/-- A finite vertex subset `P` is an induced star of `D` iff `2 ≤ P.card` and there exists a
center `c ∈ P` such that for all distinct `x, y ∈ P`, an arc joins `x` and `y` in at least one
direction iff one of `x, y` is `c`. -/
theorem isInducedStar_iff_exists_center {D : Digraph V} {P : Finset V} :
    D.IsInducedStar P ↔
      2 ≤ P.card ∧
        ∃ c ∈ P, ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (D.Adj x y ∨ D.Adj y x ↔ x = c ∨ y = c) := by
  rw [isInducedStar_iff, SimpleGraph.isInducedStar_iff_exists_center]
  refine and_congr_right fun _ ↦ exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [toSimpleGraphInclusive_adj_iff]
  constructor
  · intro h hne
    simpa [hne] using h
  · intro h
    by_cases hne : x = y
    · simp [hne]
    · simp [hne, h hne]

/-- Every induced star `P` of `D` has a center vertex `c ∈ P` whose incident undirected edges
within `P` are precisely the pairs of distinct vertices in `P` joined by at least one arc. -/
theorem IsInducedStar.exists_center {D : Digraph V} {P : Finset V} (h : D.IsInducedStar P) :
    ∃ c ∈ P, ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (D.Adj x y ∨ D.Adj y x ↔ x = c ∨ y = c) :=
  (isInducedStar_iff_exists_center.mp h).2

/-- A two-element vertex subset `{u, v}` (`u ≠ v`) is an induced star of `D` iff at least one arc
joins `u` and `v`. -/
theorem isInducedStar_pair_iff [DecidableEq V] {D : Digraph V} {u v : V} (hne : u ≠ v) :
    D.IsInducedStar {u, v} ↔ D.Adj u v ∨ D.Adj v u := by
  rw [isInducedStar_iff, SimpleGraph.isInducedStar_pair_iff hne, toSimpleGraphInclusive_adj_iff]
  simp [hne]

/-- Arc reversal preserves and reflects induced stars. -/
theorem isInducedStar_reverse_iff {D : Digraph V} {P : Finset V} :
    D.reverse.IsInducedStar P ↔ D.IsInducedStar P := by
  rw [isInducedStar_iff, isInducedStar_iff, toSimpleGraphInclusive_reverse]

/-- Transport of induced stars between an induced subdigraph `D.induce S` and `D` via subtype
embedding. -/
theorem isInducedStar_induce_iff (D : Digraph V) (S : Set V) (P : Finset S) :
    (D.induce S).IsInducedStar P ↔
      D.IsInducedStar (P.map (Function.Embedding.subtype (· ∈ S))) := by
  rw [isInducedStar_iff_exists_center, isInducedStar_iff_exists_center, Finset.card_map]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨c, hcP, hcenter⟩
    refine ⟨c.1, Finset.mem_map.mpr ⟨c, hcP, rfl⟩, fun x hx y hy hne ↦ ?_⟩
    obtain ⟨x', hx'P, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy'P, rfl⟩ := Finset.mem_map.mp hy
    have hne' : x' ≠ y' := fun h ↦ hne (congrArg Subtype.val h)
    simpa [induce_adj, Subtype.ext_iff] using hcenter x' hx'P y' hy'P hne'
  · rintro ⟨c, hc, hcenter⟩
    obtain ⟨c', hc'P, rfl⟩ := Finset.mem_map.mp hc
    refine ⟨c', hc'P, fun x hx y hy hne ↦ ?_⟩
    have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    have hx' : x.1 ∈ P.map (Function.Embedding.subtype (· ∈ S)) :=
      Finset.mem_map.mpr ⟨x, hx, rfl⟩
    have hy' : y.1 ∈ P.map (Function.Embedding.subtype (· ∈ S)) :=
      Finset.mem_map.mpr ⟨y, hy, rfl⟩
    simpa [induce_adj, Subtype.ext_iff] using hcenter x.1 hx' y.1 hy' hne'

/-- The number of arcs between `A` and `B` in `D.induce S` equals the number of arcs in `D`
between their subtype-embedded images. -/
theorem arcCountBetween_induce (D : Digraph V) (S : Set V) (A B : Finset S) :
    (D.induce S).arcCountBetween A B =
      D.arcCountBetween
        (A.map (Function.Embedding.subtype (· ∈ S)))
        (B.map (Function.Embedding.subtype (· ∈ S))) := by
  classical
  rw [arcCountBetween_eq_card_filter, arcCountBetween_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, induce_adj] at hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨p.1, hp.1.1, rfl⟩,
        Finset.mem_map.mpr ⟨p.2, hp.1.2, rfl⟩⟩, hp.2⟩
  · intro p₁ _ p₂ _ hEq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hEq)) (Subtype.ext (congrArg Prod.snd hEq))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hq
    obtain ⟨⟨⟨a, ha, haq⟩, ⟨b, hb, hbq⟩⟩, hadj⟩ := hq
    refine ⟨(a, b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, hb⟩, induce_adj.mpr ?_⟩, Prod.ext haq hbq⟩
    rw [Function.Embedding.subtype_apply] at haq hbq
    rw [haq, hbq]
    exact hadj

private lemma starArcMap_mapsTo_and_injOn [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {P : Finset V} {c : V} (hcP : c ∈ P)
    (hcenter : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (D.Adj x y ∨ D.Adj y x ↔ x = c ∨ y = c)) :
    let f : V → V × V := fun x ↦ if D.Adj c x then (c, x) else (x, c)
    Set.MapsTo f (P.erase c : Set V) (((P ×ˢ P).filter fun p ↦ D.Adj p.1 p.2) : Set (V × V)) ∧
      Set.InjOn f (P.erase c : Set V) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have hx_ne : x ≠ c := (Finset.mem_erase.mp hx).1
    have hxP : x ∈ P := (Finset.mem_erase.mp hx).2
    have hadj : D.Adj c x ∨ D.Adj x c := (hcenter c hcP x hxP hx_ne.symm).mpr (Or.inl rfl)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    split_ifs with hcx
    · exact ⟨⟨hcP, hxP⟩, hcx⟩
    · exact ⟨⟨hxP, hcP⟩, hadj.resolve_left hcx⟩
  · have hx_ne : x ≠ c := (Finset.mem_erase.mp hx).1
    have hy_ne : y ≠ c := (Finset.mem_erase.mp hy).1
    dsimp only at hxy
    split_ifs at hxy with hcx hcy hcy
    · exact congrArg Prod.snd hxy
    · exact (hy_ne (congrArg Prod.fst hxy).symm).elim
    · exact (hx_ne (congrArg Prod.fst hxy)).elim
    · exact congrArg Prod.fst hxy

/-- Every induced star `P` in a digraph `D` contains at least `P.card - 1` directed arcs. -/
theorem IsInducedStar.card_sub_one_le_arcCountBetween {D : Digraph V} {P : Finset V}
    (h : D.IsInducedStar P) :
    P.card - 1 ≤ D.arcCountBetween P P := by
  classical
  obtain ⟨c, hcP, hcenter⟩ := h.exists_center
  obtain ⟨hmaps, hinj⟩ := starArcMap_mapsTo_and_injOn hcP hcenter
  rw [arcCountBetween_eq_card_filter, ← Finset.card_erase_of_mem hcP]
  exact Finset.card_le_card_of_injOn _ (fun x hx ↦ hmaps hx) hinj

/-- If an induced star `P` of `D` contains a pair of opposite arcs between two distinct vertices,
then `P` contains at least `P.card` directed arcs. -/
theorem IsInducedStar.card_le_arcCountBetween_of_exists_bidirected {D : Digraph V} {P : Finset V}
    (h : D.IsInducedStar P) (hbi : ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ D.Adj u v ∧ D.Adj v u) :
    P.card ≤ D.arcCountBetween P P := by
  classical
  obtain ⟨c, hcP, hcenter⟩ := h.exists_center
  obtain ⟨u, huP, v, hvP, huv_ne, huv, hvu⟩ := hbi
  have hbi_c : ∃ w ∈ P.erase c, D.Adj c w ∧ D.Adj w c := by
    rcases (hcenter u huP v hvP huv_ne).mp (Or.inl huv) with rfl | rfl
    · exact ⟨v, Finset.mem_erase.mpr ⟨huv_ne.symm, hvP⟩, huv, hvu⟩
    · exact ⟨u, Finset.mem_erase.mpr ⟨huv_ne, huP⟩, hvu, huv⟩
  obtain ⟨w, hw_er, hcw, hwc⟩ := hbi_c
  have hw_ne : w ≠ c := (Finset.mem_erase.mp hw_er).1
  have hwP : w ∈ P := (Finset.mem_erase.mp hw_er).2
  rw [arcCountBetween_eq_card_filter]
  let f : V → V × V := fun x ↦ if D.Adj c x then (c, x) else (x, c)
  obtain ⟨hmaps, hf_inj⟩ := starArcMap_mapsTo_and_injOn hcP hcenter
  have hwc_not_img : (w, c) ∉ (P.erase c).image f := by
    intro hmem
    obtain ⟨x, hx_er, hfx⟩ := Finset.mem_image.mp hmem
    simp only [f] at hfx
    split_ifs at hfx with hcx
    · exact hw_ne (congrArg Prod.fst hfx).symm
    · exact hcx ((show x = w from congrArg Prod.fst hfx) ▸ hcw)
  have hsub : insert (w, c) ((P.erase c).image f) ⊆ (P ×ˢ P).filter fun p ↦ D.Adj p.1 p.2 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp_img
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hwP, hcP⟩, hwc⟩
    · obtain ⟨x, hx_er, rfl⟩ := Finset.mem_image.mp hp_img
      exact hmaps hx_er
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hwc_not_img, Finset.card_image_of_injOn hf_inj,
    Finset.card_erase_of_mem hcP] at hcard_le
  have hpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨c, hcP⟩
  omega

/-- Two distinct vertices joined by opposite arcs contribute at least `2` arcs inside `{u, v}`. -/
theorem two_le_arcCountBetween_pair [DecidableEq V] {D : Digraph V} {u v : V} (hne : u ≠ v)
    (huv : D.Adj u v) (hvu : D.Adj v u) :
    2 ≤ D.arcCountBetween {u, v} {u, v} := by
  have hstar : D.IsInducedStar {u, v} := (isInducedStar_pair_iff hne).mpr (Or.inl huv)
  have hle := hstar.card_le_arcCountBetween_of_exists_bidirected
    ⟨u, Finset.mem_insert_self u {v}, v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v),
      hne, huv, hvu⟩
  simpa [Finset.card_pair hne] using hle

/-- If every arc of `D` inside `P` is incident with a vertex `c`, then the number of arcs inside
`P` is at most the total degree `D.totalDegree c`. -/
theorem arcCountBetween_self_le_totalDegree [Fintype V] {D : Digraph V} {P : Finset V} {c : V}
    (hinc : ∀ x ∈ P, ∀ y ∈ P, D.Adj x y → x = c ∨ y = c) :
    D.arcCountBetween P P ≤ D.totalDegree c := by
  classical
  rw [arcCountBetween_eq_card_filter, totalDegree_def, outDegree_eq_card_filter,
    inDegree_eq_card_filter]
  let A_out : Finset (V × V) := (Finset.univ.filter (fun y : V ↦ D.Adj c y)).image (fun y ↦ (c, y))
  let A_in : Finset (V × V) := (Finset.univ.filter (fun x : V ↦ D.Adj x c)).image (fun x ↦ (x, c))
  have hsub : (P ×ˢ P).filter (fun p ↦ D.Adj p.1 p.2) ⊆ A_out ∪ A_in := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rcases hinc p.1 hp.1.1 p.2 hp.1.2 hp.2 with hc1 | hc2
    · refine Finset.mem_union_left A_in (Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, hc1 ▸ hp.2⟩
      · exact Prod.ext hc1.symm rfl
    · refine Finset.mem_union_right A_out (Finset.mem_image.mpr ⟨p.1, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, hc2 ▸ hp.2⟩
      · exact Prod.ext rfl hc2.symm
  have hcard_out : A_out.card = #{y : V | D.Adj c y} :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)
  have hcard_in : A_in.card = #{x : V | D.Adj x c} :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A_out A_in).trans_eq
    (by rw [hcard_out, hcard_in]))

/-- In a finite loopless digraph `D`, every induced star `P` has a center `c ∈ P` whose total
degree bounds the number of arcs inside `P`. -/
theorem IsInducedStar.exists_center_arcCountBetween_le_totalDegree [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {P : Finset V} (h : D.IsInducedStar P) :
    ∃ c ∈ P, D.arcCountBetween P P ≤ D.totalDegree c := by
  obtain ⟨c, hcP, hcenter⟩ := h.exists_center
  refine ⟨c, hcP, arcCountBetween_self_le_totalDegree fun x hx y hy hxy ↦ ?_⟩
  exact (hcenter x hx y hy (hloop.ne_of_adj hxy)).mp (Or.inl hxy)

end InducedStar

/-! ### 2. Simple Weakly Connected Components and Star Potential -/

section SimpleComponentsAndPotential

variable {V : Type*}

/-- The inclusive underlying simple graph of the subdigraph induced on a weakly connected
component carrier is connected. -/
theorem WCC.connected_induce {D : Digraph V} (C : D.WCC) :
    (D.induce C.carrier).toSimpleGraphInclusive.Connected := by
  obtain ⟨v₀, hv₀⟩ := C.carrier_nonempty
  refine @SimpleGraph.Connected.mk _ (D.induce C.carrier).toSimpleGraphInclusive (fun a b ↦ ?_)
    ⟨⟨v₀, hv₀⟩⟩
  have hreach : D.toSimpleGraphInclusive.Reachable a.1 b.1 :=
    toWCC_eq_iff_reachable.mp (a.2.trans b.2.symm)
  obtain ⟨w⟩ := hreach
  suffices ∀ {x y : V} (p : D.toSimpleGraphInclusive.Walk x y)
      (hx : x ∈ C.carrier) (hy : y ∈ C.carrier),
      (D.induce C.carrier).toSimpleGraphInclusive.Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
    this w a.2 b.2
  intro x y p
  induction p with
  | nil =>
    intro hx hy
    exact SimpleGraph.Reachable.rfl
  | @cons x₁ x₂ x₃ hadj p' ih =>
    intro hx₁ hx₃
    have hx₂ : x₂ ∈ C.carrier := by
      rcases (toSimpleGraphInclusive_adj_iff D).mp hadj with ⟨_, h12 | h21⟩
      · exact WCC.mem_carrier_of_adj_left hx₁ h12
      · exact WCC.mem_carrier_of_adj_right hx₁ h21
    have hstep : (D.induce C.carrier).toSimpleGraphInclusive.Adj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := by
      rw [toSimpleGraphInclusive_adj_iff] at hadj ⊢
      refine ⟨fun h ↦ hadj.1 (congrArg Subtype.val h), ?_⟩
      simpa [induce_adj] using hadj.2
    exact hstep.reachable.trans (ih hx₂ hx₃)

/-- The sum of the cardinalities of all weakly connected components equals `Fintype.card V`. -/
theorem WCC.sum_card_finset [Fintype V] {D : Digraph V} [Fintype D.WCC] :
    ∑ C : D.WCC, C.finset.card = Fintype.card V := by
  classical
  rw [← Finset.card_univ, ← WCC.biUnion_finset (D := D), Finset.card_biUnion]
  exact fun _ _ _ _ hne ↦ WCC.disjoint_finset_of_ne hne

/-- A weakly connected component `C` of `D` is *simple* if the subdigraph induced on `C.carrier`
is oriented (contains no pair of opposite arcs and no self-loops). -/
def WCC.IsSimple {D : Digraph V} (C : D.WCC) : Prop := (D.induce C.carrier).IsOriented

/-- Definitional expansion of `Digraph.WCC.IsSimple`. -/
lemma WCC.isSimple_def {D : Digraph V} (C : D.WCC) :
    C.IsSimple = (D.induce C.carrier).IsOriented := rfl

/-- Characterization of `Digraph.WCC.IsSimple` via orientation of the induced component. -/
@[simp, grind =] lemma WCC.isSimple_iff {D : Digraph V} {C : D.WCC} :
    C.IsSimple ↔ (D.induce C.carrier).IsOriented := Iff.rfl

/-- Elementwise characterization of `Digraph.WCC.IsSimple`. -/
theorem WCC.isSimple_iff_forall {D : Digraph V} {C : D.WCC} :
    C.IsSimple ↔ ∀ ⦃u v : V⦄, u ∈ C.carrier → v ∈ C.carrier → D.Adj u v → ¬ D.Adj v u := by
  rw [WCC.isSimple_iff, isOriented_iff]
  exact ⟨fun h u v hu hv huv hvu ↦ h (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)
      (induce_adj.mpr huv) (induce_adj.mpr hvu),
    fun h u v huv hvu ↦ h u.2 v.2 (induce_adj.mp huv) (induce_adj.mp hvu)⟩

/-- Every weakly connected component of an oriented digraph is simple. -/
theorem WCC.isSimple_of_isOriented {D : Digraph V} (h : D.IsOriented) (C : D.WCC) : C.IsSimple :=
  h.induce C.carrier

/-- Every isolated vertex (component of size `1`) in a loopless digraph is a simple component. -/
theorem WCC.isSimple_of_card_eq_one [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {C : D.WCC} (hcard : C.finset.card = 1) : C.IsSimple := by
  rw [WCC.isSimple_iff_forall]
  intro u v hu hv huv _
  have huv_eq : u = v :=
    Finset.card_le_one.mp hcard.le u (WCC.mem_finset.mpr hu) v (WCC.mem_finset.mpr hv)
  exact hloop.not_adj_self u (huv_eq ▸ huv)

/-- The number `τ(D)` of simple weakly connected components of a digraph `D`. -/
noncomputable def simpleComponentCount (D : Digraph V) : ℕ :=
  ({C : D.WCC | C.IsSimple}).ncard

/-- Definitional expansion of `Digraph.simpleComponentCount`. -/
lemma simpleComponentCount_def (D : Digraph V) :
    D.simpleComponentCount = ({C : D.WCC | C.IsSimple}).ncard := rfl

/-- On a decidable simplicity predicate with `[Fintype D.WCC]`, `D.simpleComponentCount` equals
`#{C : D.WCC | C.IsSimple}`. -/
theorem simpleComponentCount_eq_card_filter (D : Digraph V) [Fintype D.WCC]
    [DecidablePred (WCC.IsSimple (D := D))] :
    D.simpleComponentCount = #{C : D.WCC | C.IsSimple} := by
  rw [simpleComponentCount_def, ← Set.ncard_coe_finset]; congr 1; ext C; simp

/-- The number of simple weakly connected components never exceeds the number of vertices. -/
theorem simpleComponentCount_le_card [Fintype V] (D : Digraph V) :
    D.simpleComponentCount ≤ Fintype.card V := by
  classical
  let _ : Finite D.WCC := Finite.of_surjective D.toWCC D.toWCC_surjective
  let _ : Fintype D.WCC := Fintype.ofFinite D.WCC
  rw [simpleComponentCount_eq_card_filter]
  calc
    #{C : D.WCC | C.IsSimple} ≤ Fintype.card D.WCC := Finset.card_filter_le _ _
    _ = ∑ _C : D.WCC, 1 := by simp
    _ ≤ ∑ C : D.WCC, C.finset.card := Finset.sum_le_sum fun C _ ↦ WCC.card_finset_pos C
    _ = Fintype.card V := WCC.sum_card_finset

/-- Arc reversal preserves the number of simple weakly connected components. -/
@[simp] theorem simpleComponentCount_reverse (D : Digraph V) :
    D.reverse.simpleComponentCount = D.simpleComponentCount := by
  rw [simpleComponentCount_def, simpleComponentCount_def]
  have hbij : Set.BijOn (D.wccReverseEquiv)
      {C : D.reverse.WCC | C.IsSimple} {C : D.WCC | C.IsSimple} := by
    refine ⟨?_, D.wccReverseEquiv.injective.injOn, ?_⟩
    · intro C hC
      simp only [Set.mem_ofPred_eq, WCC.isSimple_iff] at hC ⊢
      rwa [carrier_wccReverseEquiv, ← isOriented_reverse_iff, reverse_induce]
    · intro C hC
      refine ⟨D.wccReverseEquiv.symm C, ?_, D.wccReverseEquiv.apply_symm_apply C⟩
      simp only [Set.mem_ofPred_eq, WCC.isSimple_iff] at hC ⊢
      have hcar : (D.wccReverseEquiv.symm C).carrier = C.carrier := by
        simpa using (carrier_wccReverseEquiv D (D.wccReverseEquiv.symm C)).symm
      rw [hcar, ← reverse_induce, isOriented_reverse_iff]; exact hC
  exact Set.ncard_congr (fun C _ ↦ D.wccReverseEquiv C)
    (fun C hC ↦ hbij.mapsTo hC) (fun _ _ h₁ h₂ hEq ↦ hbij.injOn h₁ h₂ hEq)
    (fun C hC ↦ by obtain ⟨W, hW, rfl⟩ := hbij.surjOn hC; exact ⟨W, hW, rfl⟩)

/-- In the empty digraph `⊥`, every vertex forms its own simple component, so
`(⊥ : Digraph V).simpleComponentCount = Fintype.card V`. -/
@[simp] theorem simpleComponentCount_bot [Fintype V] :
    (⊥ : Digraph V).simpleComponentCount = Fintype.card V := by
  classical
  let _ : Finite (⊥ : Digraph V).WCC :=
    Finite.of_surjective (⊥ : Digraph V).toWCC (⊥ : Digraph V).toWCC_surjective
  let _ : Fintype (⊥ : Digraph V).WCC := Fintype.ofFinite _
  rw [simpleComponentCount_eq_card_filter,
    Finset.filter_true_of_mem fun C _ ↦ WCC.isSimple_of_isOriented isOriented_bot C,
    Finset.card_univ]
  have hinj : Injective (⊥ : Digraph V).toWCC := by
    intro u v huv
    rw [toWCC_eq_iff_reachable, toSimpleGraphInclusive_bot] at huv
    obtain ⟨w⟩ := huv
    cases w with | nil => rfl | cons hadj _ => exact hadj.elim
  exact (Fintype.card_of_bijective ⟨hinj, (⊥ : Digraph V).toWCC_surjective⟩).symm

/-- A weakly connected oriented digraph has exactly one simple component. -/
theorem simpleComponentCount_of_connected_of_isOriented {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Connected) (hor : D.IsOriented) :
    D.simpleComponentCount = 1 := by
  obtain ⟨v₀⟩ := hconn.nonempty
  rw [simpleComponentCount_def]
  have hset : {C : D.WCC | C.IsSimple} = {D.toWCC v₀} := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun _ ↦ ?_, fun hEq ↦ hEq ▸ WCC.isSimple_of_isOriented hor (D.toWCC v₀)⟩
    obtain ⟨v, rfl⟩ := D.toWCC_surjective C
    exact toWCC_eq_iff_reachable.mpr (hconn v v₀)
  rw [hset, Set.ncard_singleton]

/-- A weakly connected non-oriented digraph has no simple components. -/
theorem simpleComponentCount_of_connected_of_not_isOriented {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Connected) (hnor : ¬ D.IsOriented) :
    D.simpleComponentCount = 0 := by
  rw [simpleComponentCount_def]
  have hset : {C : D.WCC | C.IsSimple} = ∅ := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hsimp; apply hnor; rw [isOriented_iff]
    intro u v huv hvu
    obtain ⟨v₀, rfl⟩ := D.toWCC_surjective C
    exact WCC.isSimple_iff_forall.mp hsimp (toWCC_eq_iff_reachable.mpr (hconn u v₀))
      (toWCC_eq_iff_reachable.mpr (hconn v v₀)) huv hvu
  rw [hset, Set.ncard_empty]

/-- The star potential `L(D) = (|V| - τ(D)) / 2` of a finite digraph `D`, where `τ(D)` is the
number of simple weakly connected components of `D`. -/
noncomputable def starPotential [Fintype V] (D : Digraph V) : ℝ :=
  ((Fintype.card V : ℝ) - (D.simpleComponentCount : ℝ)) / 2

/-- Definitional expansion of `Digraph.starPotential`. -/
lemma starPotential_def [Fintype V] (D : Digraph V) :
    D.starPotential = ((Fintype.card V : ℝ) - (D.simpleComponentCount : ℝ)) / 2 := rfl

/-- The star potential of any finite digraph is nonnegative. -/
theorem starPotential_nonneg [Fintype V] (D : Digraph V) : 0 ≤ D.starPotential := by
  rw [starPotential_def]
  have hle : (D.simpleComponentCount : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.mpr D.simpleComponentCount_le_card
  linarith

/-- Exact linear identity `2 * D.starPotential + D.simpleComponentCount = Fintype.card V`. -/
theorem two_mul_starPotential_add_simpleComponentCount [Fintype V] (D : Digraph V) :
    2 * D.starPotential + (D.simpleComponentCount : ℝ) = (Fintype.card V : ℝ) := by
  rw [starPotential_def]; ring

/-- Componentwise decomposition of `Digraph.starPotential`: each simple weak component `C`
contributes `(|C| - 1) / 2` and each non-simple weak component `C` contributes `|C| / 2`. -/
theorem starPotential_eq_sum_wcc [Fintype V] (D : Digraph V) [Fintype D.WCC]
    [DecidablePred (WCC.IsSimple (D := D))] :
    D.starPotential =
      ∑ C : D.WCC,
        if C.IsSimple then ((C.finset.card : ℝ) - 1) / 2 else (C.finset.card : ℝ) / 2 := by
  have hterm : ∀ C : D.WCC,
      (if C.IsSimple then ((C.finset.card : ℝ) - 1) / 2 else (C.finset.card : ℝ) / 2) =
        (C.finset.card : ℝ) / 2 - (if C.IsSimple then (1 : ℝ) else 0) / 2 := fun C ↦ by
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hcard : (∑ C : D.WCC, (C.finset.card : ℝ)) = (Fintype.card V : ℝ) := by
    rw [← Nat.cast_sum, WCC.sum_card_finset]
  have hsimp : (∑ C : D.WCC, if C.IsSimple then (1 : ℝ) else 0) =
      (D.simpleComponentCount : ℝ) := by
    rw [simpleComponentCount_eq_card_filter, Finset.sum_boole]
  rw [hcard, hsimp, starPotential_def]; ring

/-- Arc reversal preserves the star potential. -/
@[simp] theorem starPotential_reverse [Fintype V] (D : Digraph V) :
    D.reverse.starPotential = D.starPotential := by
  rw [starPotential_def, starPotential_def, simpleComponentCount_reverse]

/-- The empty digraph `⊥` has star potential `0`. -/
@[simp] theorem starPotential_bot [Fintype V] : (⊥ : Digraph V).starPotential = 0 := by
  rw [starPotential_def, simpleComponentCount_bot, sub_self, zero_div]

/-- For a weakly connected oriented digraph, `D.starPotential = (|V| - 1) / 2`. -/
theorem starPotential_of_connected_of_isOriented [Fintype V] {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Connected) (hor : D.IsOriented) :
    D.starPotential = ((Fintype.card V : ℝ) - 1) / 2 := by
  rw [starPotential_def, simpleComponentCount_of_connected_of_isOriented hconn hor, Nat.cast_one]

/-- For a weakly connected non-oriented digraph, `D.starPotential = |V| / 2`. -/
theorem starPotential_of_connected_of_not_isOriented [Fintype V] {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Connected) (hnor : ¬ D.IsOriented) :
    D.starPotential = (Fintype.card V : ℝ) / 2 := by
  rw [starPotential_def, simpleComponentCount_of_connected_of_not_isOriented hconn hnor,
    Nat.cast_zero, sub_zero]

end SimpleComponentsAndPotential

/-! ### 3. Star Partitions for Connected and General Digraphs -/

section StarPartitions

variable {V : Type*}

private lemma sum_card_eq_card_of_partition [Fintype V] {F : Finset (Finset V)}
    (hdisj : (F : Set (Finset V)).PairwiseDisjoint id)
    (hcov : ∀ v : V, ∃ P ∈ F, v ∈ P) :
    ∑ P ∈ F, P.card = Fintype.card V := by
  classical
  have huniv : F.biUnion id = Finset.univ := by
    ext v; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]; exact hcov v
  rw [← Finset.card_univ, ← huniv, Finset.card_biUnion hdisj]; rfl

private lemma card_filter_singleton_le_one {H : Digraph V} {u : V} {F : Finset (Finset V)}
    (hparts : ∀ P ∈ F, H.IsInducedStar P ∨ P = {u}) :
    #{P ∈ F | P.card = 1} ≤ 1 := by
  classical
  have hsub : F.filter (fun P ↦ P.card = 1) ⊆ {{u}} := by
    intro P hP; simp only [Finset.mem_filter] at hP
    rcases hparts P hP.1 with hstar | rfl
    · have := hstar.two_le_card; omega
    · exact Finset.mem_singleton_self ({u} : Finset V)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton ({u} : Finset V))

private lemma sum_card_sub_one_le_sum_arcCountBetween {H : Digraph V} {u : V}
    {F : Finset (Finset V)} (hparts : ∀ P ∈ F, H.IsInducedStar P ∨ P = {u}) :
    ∑ P ∈ F, (P.card - 1) ≤ ∑ P ∈ F, H.arcCountBetween P P :=
  Finset.sum_le_sum fun P hP ↦
    (hparts P hP).elim IsInducedStar.card_sub_one_le_arcCountBetween fun hEq ↦ by simp [hEq]

private lemma exists_star_partition_swap_bidirected [Fintype V] {H : Digraph V} {u v : V}
    {F : Finset (Finset V)} (huv_ne : u ≠ v) (huv : H.Adj u v) (hvu : H.Adj v u)
    (hdisj : (F : Set (Finset V)).PairwiseDisjoint id)
    (hcov : ∀ x : V, ∃ P ∈ F, x ∈ P)
    (hparts : ∀ P ∈ F, H.IsInducedStar P ∨ P = {u})
    (hu_mem : {u} ∈ F) (hle_two : ∀ P ∈ F, P.card ≤ 2) :
    ∃ F' : Finset (Finset V),
      (F' : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ x : V, ∃ P ∈ F', x ∈ P) ∧
      (∀ P ∈ F', H.IsInducedStar P ∨ P.card = 1) ∧
      #{P ∈ F' | P.card = 1} ≤ 1 ∧
      (Fintype.card V : ℝ) / 2 ≤ ∑ P ∈ F', (H.arcCountBetween P P : ℝ) := by
  classical
  obtain ⟨P₀, hP₀_mem, hvP₀⟩ := hcov v
  have hP₀_ne_u : P₀ ≠ {u} := fun hEq ↦ huv_ne.symm (Finset.mem_singleton.mp (hEq ▸ hvP₀))
  have hP₀_star : H.IsInducedStar P₀ := (hparts P₀ hP₀_mem).resolve_right hP₀_ne_u
  have hP₀_card : P₀.card = 2 := by
    have h2 := hP₀_star.two_le_card
    have hlt := hle_two P₀ hP₀_mem
    omega
  have her_card : (P₀.erase v).card = 1 := by
    rw [Finset.card_erase_of_mem hvP₀, hP₀_card]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp her_card
  have hw_er : w ∈ P₀.erase v := hw_eq ▸ Finset.mem_singleton_self w
  have hwv : w ≠ v := (Finset.mem_erase.mp hw_er).1
  have hwP₀ : w ∈ P₀ := (Finset.mem_erase.mp hw_er).2
  have hP₀_eq : P₀ = {v, w} := by rw [← Finset.insert_erase hvP₀, hw_eq]
  have hdisj_u_P₀ : Disjoint ({u} : Finset V) P₀ := hdisj hu_mem hP₀_mem hP₀_ne_u.symm
  have hwu : w ≠ u := fun hEq ↦
    Finset.disjoint_left.mp hdisj_u_P₀ (Finset.mem_singleton_self u) (hEq ▸ hwP₀)
  let F₀ : Finset (Finset V) := (F.erase {u}).erase P₀
  let F' : Finset (Finset V) := insert {u, v} (insert {w} F₀)
  have hQ_avoid : ∀ Q ∈ F₀, u ∉ Q ∧ v ∉ Q ∧ w ∉ Q := by
    intro Q hQ
    have hQ_ne_P₀ : Q ≠ P₀ := (Finset.mem_erase.mp hQ).1
    have hQ_er : Q ∈ F.erase {u} := (Finset.mem_erase.mp hQ).2
    have hQ_ne_u : Q ≠ {u} := (Finset.mem_erase.mp hQ_er).1
    have hQ_mem : Q ∈ F := (Finset.mem_erase.mp hQ_er).2
    have hdu : Disjoint ({u} : Finset V) Q := hdisj hu_mem hQ_mem hQ_ne_u.symm
    have hdP₀ : Disjoint P₀ Q := hdisj hP₀_mem hQ_mem hQ_ne_P₀.symm
    exact ⟨fun huQ ↦ Finset.disjoint_left.mp hdu (Finset.mem_singleton_self u) huQ,
      fun hvQ ↦ Finset.disjoint_left.mp hdP₀ hvP₀ hvQ,
      fun hwQ ↦ Finset.disjoint_left.mp hdP₀ hwP₀ hwQ⟩
  have hw_not_mem : {w} ∉ F₀ := fun hw_in ↦
    (hQ_avoid {w} hw_in).2.2 (Finset.mem_singleton_self w)
  have huv_ne_w : ({u, v} : Finset V) ≠ {w} := fun hEq ↦
    hwu.symm (Finset.mem_singleton.mp (hEq ▸ Finset.mem_insert_self u {v}))
  have huv_not_mem : {u, v} ∉ insert {w} F₀ := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with hEq | hIn
    · exact huv_ne_w hEq
    · exact (hQ_avoid {u, v} hIn).1 (Finset.mem_insert_self u {v})
  have hdisj' : (F' : Set (Finset V)).PairwiseDisjoint id := by
    have hdisj₀ : (F₀ : Set (Finset V)).PairwiseDisjoint id :=
      hdisj.subset fun Q hQ ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQ)
    have hdisj₁ : ((insert {w} F₀ : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
      rw [Finset.coe_insert]
      exact hdisj₀.insert fun Q hQ _ ↦ Finset.disjoint_singleton_left.mpr (hQ_avoid Q hQ).2.2
    rw [Finset.coe_insert]
    refine hdisj₁.insert fun Q hQ _ ↦ ?_
    rcases Finset.mem_insert.mp hQ with rfl | hQ₀
    · exact Finset.disjoint_singleton_right.mpr (by simp [hwu, hwv])
    · exact Finset.disjoint_left.mpr fun x hxuv hxQ ↦ by
        rcases Finset.mem_insert.mp hxuv with rfl | hxv
        · exact (hQ_avoid Q hQ₀).1 hxQ
        · exact (hQ_avoid Q hQ₀).2.1 ((Finset.mem_singleton.mp hxv) ▸ hxQ)
  have hcov' : ∀ x : V, ∃ P ∈ F', x ∈ P := by
    intro x
    by_cases hxu : x = u
    · exact ⟨{u, v}, Finset.mem_insert_self _ _, by simp [hxu]⟩
    · by_cases hxv : x = v
      · exact ⟨{u, v}, Finset.mem_insert_self _ _, by simp [hxv]⟩
      · by_cases hxw : x = w
        · exact ⟨{w}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [hxw]⟩
        · obtain ⟨Q, hQ_mem, hxQ⟩ := hcov x
          have hQ_ne_u : Q ≠ {u} := fun hEq ↦ hxu (Finset.mem_singleton.mp (hEq ▸ hxQ))
          have hQ_ne_P₀ : Q ≠ P₀ := by
            intro hEq
            rw [hEq, hP₀_eq, Finset.mem_insert, Finset.mem_singleton] at hxQ
            exact hxQ.elim hxv hxw
          have hQ₀ : Q ∈ F₀ :=
            Finset.mem_erase.mpr ⟨hQ_ne_P₀, Finset.mem_erase.mpr ⟨hQ_ne_u, hQ_mem⟩⟩
          exact ⟨Q, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hQ₀), hxQ⟩
  have hparts' : ∀ P ∈ F', H.IsInducedStar P ∨ P = {w} := by
    intro P hP
    rcases Finset.mem_insert.mp hP with rfl | hP₁
    · exact Or.inl ((isInducedStar_pair_iff huv_ne).mpr (Or.inl huv))
    · rcases Finset.mem_insert.mp hP₁ with rfl | hP₀'
      · exact Or.inr rfl
      · have hP_u := Finset.mem_erase.mp (Finset.mem_erase.mp hP₀').2
        exact Or.inl ((hparts P hP_u.2).resolve_right hP_u.1)
  have hcard_split : Fintype.card V = 3 + ∑ Q ∈ F₀, Q.card := by
    have hP₀_er : P₀ ∈ F.erase {u} := Finset.mem_erase.mpr ⟨hP₀_ne_u, hP₀_mem⟩
    have hsum := sum_card_eq_card_of_partition hdisj hcov
    rw [← Finset.add_sum_erase F (fun P ↦ P.card) hu_mem, Finset.card_singleton,
      ← Finset.add_sum_erase (F.erase {u}) (fun P ↦ P.card) hP₀_er, hP₀_card] at hsum
    dsimp only [F₀]
    omega
  have harc_split :
      ∑ P ∈ F', H.arcCountBetween P P =
        H.arcCountBetween {u, v} {u, v} + H.arcCountBetween {w} {w} +
          ∑ Q ∈ F₀, H.arcCountBetween Q Q := by
    rw [Finset.sum_insert huv_not_mem, Finset.sum_insert hw_not_mem, add_assoc]
  have harc_uv : 2 ≤ H.arcCountBetween {u, v} {u, v} :=
    two_le_arcCountBetween_pair huv_ne huv hvu
  have hrest : ∑ Q ∈ F₀, Q.card ≤ 2 * ∑ Q ∈ F₀, H.arcCountBetween Q Q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Q hQ ↦ ?_
    have hQ_u := Finset.mem_erase.mp (Finset.mem_erase.mp hQ).2
    have hQ_star : H.IsInducedStar Q := (hparts Q hQ_u.2).resolve_right hQ_u.1
    have hQ_card := hQ_star.two_le_card
    have hQ_arc := hQ_star.card_sub_one_le_arcCountBetween
    omega
  have hnat_arc : Fintype.card V ≤ 2 * ∑ P ∈ F', H.arcCountBetween P P := by omega
  have hreal : (Fintype.card V : ℝ) / 2 ≤ ∑ P ∈ F', (H.arcCountBetween P P : ℝ) := by
    have hcast : (Fintype.card V : ℝ) ≤ 2 * ∑ P ∈ F', (H.arcCountBetween P P : ℝ) := by
      exact_mod_cast hnat_arc
    linarith
  exact ⟨F', hdisj', hcov', fun P hP ↦ (hparts' P hP).imp id (fun hEq ↦ by simp [hEq]),
    card_filter_singleton_le_one hparts', hreal⟩

/-- **Connected Digraph Star Partition**: every finite loopless weakly connected digraph `H`
admits a pairwise-disjoint vertex partition into induced stars and at most one singleton whose
internal arc sum is at least `(|V| - 1) / 2`, and at least `|V| / 2` whenever `H` is not
oriented (contains a pair of opposite arcs). -/
theorem exists_star_partition_of_connected [Fintype V] {H : Digraph V}
    (hloop : H.IsLoopless) (hconn : H.toSimpleGraphInclusive.Connected) :
    ∃ F : Finset (Finset V),
      (F : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ v : V, ∃ P ∈ F, v ∈ P) ∧
      (∀ P ∈ F, H.IsInducedStar P ∨ P.card = 1) ∧
      #{P ∈ F | P.card = 1} ≤ 1 ∧
      ((Fintype.card V : ℝ) - 1) / 2 ≤ ∑ P ∈ F, (H.arcCountBetween P P : ℝ) ∧
      (¬ H.IsOriented → (Fintype.card V : ℝ) / 2 ≤ ∑ P ∈ F, (H.arcCountBetween P P : ℝ)) := by
  classical
  by_cases hor : H.IsOriented
  · obtain ⟨u⟩ := hconn.nonempty
    obtain ⟨F, hdisj, hcov, hparts⟩ := hconn.exists_star_partition_rooted u
    have hparts_dg : ∀ P ∈ F, H.IsInducedStar P ∨ P = {u} := fun P hP ↦ hparts P hP
    have hnat_edge : Fintype.card V - 1 ≤ 2 * ∑ P ∈ F, (P.card - 1) :=
      SimpleGraph.card_sub_one_le_two_mul_sum_star_card_sub_one hdisj hcov hparts
    have hnat_arc : Fintype.card V ≤ 2 * ∑ P ∈ F, H.arcCountBetween P P + 1 := by
      have harc := sum_card_sub_one_le_sum_arcCountBetween hparts_dg
      omega
    have hreal : ((Fintype.card V : ℝ) - 1) / 2 ≤ ∑ P ∈ F, (H.arcCountBetween P P : ℝ) := by
      have hcast : (Fintype.card V : ℝ) ≤ 2 * ∑ P ∈ F, (H.arcCountBetween P P : ℝ) + 1 := by
        exact_mod_cast hnat_arc
      linarith
    exact ⟨F, hdisj, hcov, fun P hP ↦ (hparts_dg P hP).imp id (fun hEq ↦ by simp [hEq]),
      card_filter_singleton_le_one hparts_dg, hreal, fun hnor ↦ (hnor hor).elim⟩
  · have hbi : ∃ u v : V, H.Adj u v ∧ H.Adj v u := by
      rw [isOriented_iff] at hor
      push Not at hor
      exact hor
    obtain ⟨u, v, huv, hvu⟩ := hbi
    have huv_ne : u ≠ v := hloop.ne_of_adj huv
    obtain ⟨F, hdisj, hcov, hparts⟩ := hconn.exists_star_partition_rooted u
    have hparts_dg : ∀ P ∈ F, H.IsInducedStar P ∨ P = {u} := fun P hP ↦ hparts P hP
    by_cases hcond : {u} ∉ F ∨ ∃ P ∈ F, 3 ≤ P.card
    · have hnat_edge : Fintype.card V ≤ 2 * ∑ P ∈ F, (P.card - 1) :=
        SimpleGraph.card_le_two_mul_sum_star_card_sub_one_of_not_singleton_or_large
          hdisj hcov hparts hcond
      have hnat_arc : Fintype.card V ≤ 2 * ∑ P ∈ F, H.arcCountBetween P P :=
        hnat_edge.trans (Nat.mul_le_mul_left 2 (sum_card_sub_one_le_sum_arcCountBetween hparts_dg))
      have hreal : (Fintype.card V : ℝ) / 2 ≤ ∑ P ∈ F, (H.arcCountBetween P P : ℝ) := by
        have hcast : (Fintype.card V : ℝ) ≤ 2 * ∑ P ∈ F, (H.arcCountBetween P P : ℝ) := by
          exact_mod_cast hnat_arc
        linarith
      exact ⟨F, hdisj, hcov, fun P hP ↦ (hparts_dg P hP).imp id (fun hEq ↦ by simp [hEq]),
        card_filter_singleton_le_one hparts_dg, by linarith, fun _ ↦ hreal⟩
    · push Not at hcond
      obtain ⟨F', hdisj', hcov', hparts', hsing', hreal'⟩ :=
        exists_star_partition_swap_bidirected huv_ne huv hvu hdisj hcov hparts_dg hcond.1
          (fun P hP ↦ Nat.lt_succ_iff.mp (hcond.2 P hP))
      exact ⟨F', hdisj', hcov', hparts', hsing', by linarith, fun _ ↦ hreal'⟩

/-- **Digraph Star Partition**: every finite loopless digraph `H` admits a pairwise-disjoint
vertex partition into induced stars and singletons whose internal arc sum is at least
`H.starPotential`. -/
theorem exists_star_partition [Fintype V] {H : Digraph V} (hloop : H.IsLoopless) :
    ∃ F : Finset (Finset V),
      (F : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ v : V, ∃ P ∈ F, v ∈ P) ∧
      (∀ P ∈ F, H.IsInducedStar P ∨ P.card = 1) ∧
      H.starPotential ≤ ∑ P ∈ F, (H.arcCountBetween P P : ℝ) := by
  classical
  let _ : Finite H.WCC := Finite.of_surjective H.toWCC H.toWCC_surjective
  let _ : Fintype H.WCC := Fintype.ofFinite H.WCC
  have hcomp_ex : ∀ C : H.WCC,
      ∃ G : Finset (Finset C.carrier),
        (G : Set (Finset C.carrier)).PairwiseDisjoint id ∧
        (∀ v : C.carrier, ∃ Q ∈ G, v ∈ Q) ∧
        (∀ Q ∈ G, (H.induce C.carrier).IsInducedStar Q ∨ Q.card = 1) ∧
        (if C.IsSimple then ((C.finset.card : ℝ) - 1) / 2 else (C.finset.card : ℝ) / 2) ≤
          ∑ Q ∈ G, ((H.induce C.carrier).arcCountBetween Q Q : ℝ) := by
    intro C
    obtain ⟨G, hdisj, hcov, hparts, _, hsimp, hnonsimp⟩ :=
      exists_star_partition_of_connected (hloop.induce C.carrier) C.connected_induce
    have hcard_eq : Fintype.card C.carrier = C.finset.card := by
      rw [← Set.ncard_coe_finset, WCC.coe_finset, Set.ncard_eq_toFinset_card']
      simp [Fintype.card_subtype]
    refine ⟨G, hdisj, hcov, hparts, ?_⟩
    rw [← hcard_eq]
    split_ifs with hC
    · exact hsimp
    · exact hnonsimp hC
  let GC (C : H.WCC) : Finset (Finset C.carrier) := (hcomp_ex C).choose
  have hGC_disj : ∀ C : H.WCC, (GC C : Set (Finset C.carrier)).PairwiseDisjoint id :=
    fun C ↦ (hcomp_ex C).choose_spec.1
  have hGC_cov : ∀ C : H.WCC, ∀ v : C.carrier, ∃ Q ∈ GC C, v ∈ Q :=
    fun C ↦ (hcomp_ex C).choose_spec.2.1
  have hGC_parts : ∀ C : H.WCC, ∀ Q ∈ GC C, (H.induce C.carrier).IsInducedStar Q ∨ Q.card = 1 :=
    fun C ↦ (hcomp_ex C).choose_spec.2.2.1
  have hGC_bound : ∀ C : H.WCC,
      (if C.IsSimple then ((C.finset.card : ℝ) - 1) / 2 else (C.finset.card : ℝ) / 2) ≤
        ∑ Q ∈ GC C, ((H.induce C.carrier).arcCountBetween Q Q : ℝ) :=
    fun C ↦ (hcomp_ex C).choose_spec.2.2.2
  let liftEmb (C : H.WCC) : Finset C.carrier ↪ Finset V :=
    ⟨fun Q ↦ Q.map (Function.Embedding.subtype (· ∈ C.carrier)),
      Finset.map_injective (Function.Embedding.subtype (· ∈ C.carrier))⟩
  let FC (C : H.WCC) : Finset (Finset V) := (GC C).map (liftEmb C)
  let F : Finset (Finset V) := Finset.univ.biUnion FC
  have hmem_carrier : ∀ {C : H.WCC} {P : Finset V}, P ∈ FC C → ∀ x ∈ P, x ∈ C.carrier := by
    intro C P hP x hx
    obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp hP
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  have hnonempty : ∀ {C : H.WCC} {P : Finset V}, P ∈ FC C → P.Nonempty := by
    intro C P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp hP
    have hQpos : 0 < Q.card := by
      rcases hGC_parts C Q hQ with hstar | h1
      · have := hstar.two_le_card; omega
      · omega
    exact Finset.card_pos.mp (by simpa [liftEmb] using hQpos)
  have hFC_disj : ((Finset.univ : Finset H.WCC) : Set H.WCC).PairwiseDisjoint FC := by
    intro C₁ _ C₂ _ hne
    refine Finset.disjoint_left.mpr fun P hP₁ hP₂ ↦ ?_
    obtain ⟨x, hx⟩ := hnonempty hP₁
    exact hne ((hmem_carrier hP₁ x hx).symm.trans (hmem_carrier hP₂ x hx))
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro P₁ hP₁ P₂ hP₂ hne
    obtain ⟨C₁, _, hP₁C⟩ := Finset.mem_biUnion.mp hP₁
    obtain ⟨C₂, _, hP₂C⟩ := Finset.mem_biUnion.mp hP₂
    by_cases hC : C₁ = C₂
    · subst hC
      obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_map.mp hP₁C
      obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_map.mp hP₂C
      have hQne : Q₁ ≠ Q₂ := fun hEq ↦ hne (congrArg (liftEmb C₁) hEq)
      have hdQ : Disjoint Q₁ Q₂ := hGC_disj C₁ hQ₁ hQ₂ hQne
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
        obtain ⟨y₂, hy₂, hval⟩ := Finset.mem_map.mp hx₂
        have hy : y₁ = y₂ := Subtype.ext hval.symm
        exact Finset.disjoint_left.mp hdQ hy₁ (hy ▸ hy₂)
    · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hC ((hmem_carrier hP₁C x hx₁).symm.trans (hmem_carrier hP₂C x hx₂))
  · intro v
    obtain ⟨Q, hQ, hvQ⟩ := hGC_cov (H.toWCC v) ⟨v, rfl⟩
    refine ⟨liftEmb (H.toWCC v) Q, Finset.mem_biUnion.mpr
      ⟨H.toWCC v, Finset.mem_univ _, Finset.mem_map.mpr ⟨Q, hQ, rfl⟩⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨⟨v, rfl⟩, hvQ, rfl⟩
  · intro P hP
    obtain ⟨C, _, hPC⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp hPC
    rcases hGC_parts C Q hQ with hstar | h1
    · exact Or.inl ((isInducedStar_induce_iff H C.carrier Q).mp hstar)
    · exact Or.inr (by simpa [liftEmb] using h1)
  · rw [starPotential_eq_sum_wcc H, Finset.sum_biUnion hFC_disj]
    refine Finset.sum_le_sum fun C _ ↦ ?_
    calc
      (if C.IsSimple then ((C.finset.card : ℝ) - 1) / 2 else (C.finset.card : ℝ) / 2)
          ≤ ∑ Q ∈ GC C, ((H.induce C.carrier).arcCountBetween Q Q : ℝ) := hGC_bound C
      _ = ∑ Q ∈ GC C, (H.arcCountBetween (liftEmb C Q) (liftEmb C Q) : ℝ) := by
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          rw [arcCountBetween_induce]; rfl
      _ = ∑ P ∈ FC C, (H.arcCountBetween P P : ℝ) :=
          (Finset.sum_map (GC C) (liftEmb C) (fun P ↦ (H.arcCountBetween P P : ℝ))).symm

end StarPartitions

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive induced-star witness on `Fin 3`: `Finset.univ` is an induced star of
`Digraph.outStarFinThree` (centered at `0`). -/
theorem isInducedStar_outStarFinThree_univ :
    outStarFinThree.IsInducedStar Finset.univ := by
  rw [isInducedStar_iff_exists_center]
  refine ⟨by decide, 0, Finset.mem_univ 0, fun x _ y _ hne ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> simp_all

/-- Negative induced-star witness on `Fin 3`: the singleton `{0}` fails the cardinality requirement
`2 ≤ P.card` of `Digraph.IsInducedStar`. -/
theorem not_isInducedStar_outStarFinThree_singleton :
    ¬ outStarFinThree.IsInducedStar {0} := fun h ↦ by have := h.two_le_card; simp at this

/-- Negative induced-star witness on `Fin 3`: `Finset.univ` is not an induced star of the
complete loopless digraph `(⊤ : Digraph (Fin 3)).loopless` (whose underlying simple graph is a
triangle). -/
theorem not_isInducedStar_top_loopless_fin3_univ :
    ¬ ((⊤ : Digraph (Fin 3)).loopless).IsInducedStar Finset.univ := by
  rw [isInducedStar_iff, toSimpleGraphInclusive_loopless, toSimpleGraphInclusive_top]
  exact SimpleGraph.not_isInducedStar_top_fin3_univ

private lemma isOriented_singleArcFinTwo : (ofArcSet {((0 : Fin 2), (1 : Fin 2))}).IsOriented := by
  intro u v huv hvu
  simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at huv hvu
  exact Fin.zero_ne_one (huv.1.symm.trans hvu.2)

/-- Positive witness for `Digraph.WCC.IsSimple` on `Fin 2`: the single-arc digraph
`ofArcSet {(0, 1)}` has a simple weakly connected component. -/
theorem isSimple_singleArcFinTwo_wcc :
    ((ofArcSet {((0 : Fin 2), (1 : Fin 2))}).toWCC 0).IsSimple :=
  WCC.isSimple_of_isOriented isOriented_singleArcFinTwo _

/-- Negative witness for `Digraph.WCC.IsSimple` on `Fin 2`: the bidirected loopless complete
digraph `(⊤ : Digraph (Fin 2)).loopless` has a non-simple weakly connected component. -/
theorem not_isSimple_top_loopless_fin2_wcc :
    ¬ (((⊤ : Digraph (Fin 2)).loopless).toWCC 0).IsSimple := by
  rw [WCC.isSimple_iff_forall]
  intro h
  have h01 : ((⊤ : Digraph (Fin 2)).loopless).Adj 0 1 :=
    (loopless_adj _ _ _).mpr ⟨trivial, by decide⟩
  have h10 : ((⊤ : Digraph (Fin 2)).loopless).Adj 1 0 :=
    (loopless_adj _ _ _).mpr ⟨trivial, by decide⟩
  have h0_mem : (0 : Fin 2) ∈ (((⊤ : Digraph (Fin 2)).loopless).toWCC 0).carrier := rfl
  exact h h0_mem (WCC.mem_carrier_of_adj_left h0_mem h01) h01 h10

/-- The single-arc digraph on `Fin 2` has `starPotential = 1 / 2`. -/
theorem starPotential_singleArcFinTwo :
    (ofArcSet {((0 : Fin 2), (1 : Fin 2))}).starPotential = 1 / 2 := by
  have hconn : (ofArcSet {((0 : Fin 2), (1 : Fin 2))}).toSimpleGraphInclusive.Connected := by
    refine @SimpleGraph.Connected.mk _ _ (fun u v ↦ ?_) ⟨0⟩
    have h01 : (ofArcSet {((0 : Fin 2), (1 : Fin 2))}).toSimpleGraphInclusive.Adj 0 1 :=
      ⟨by decide, Or.inl (by simp)⟩
    fin_cases u <;> fin_cases v
    exacts [.rfl, h01.reachable, h01.symm.reachable, .rfl]
  rw [starPotential_of_connected_of_isOriented hconn isOriented_singleArcFinTwo]; norm_num

/-- The bidirected loopless complete digraph on `Fin 2` has `starPotential = 1`. -/
theorem starPotential_top_loopless_fin2 :
    ((⊤ : Digraph (Fin 2)).loopless).starPotential = 1 := by
  have hconn : ((⊤ : Digraph (Fin 2)).loopless).toSimpleGraphInclusive.Connected := by
    rw [toSimpleGraphInclusive_loopless, toSimpleGraphInclusive_top]
    exact SimpleGraph.connected_top
  have hnor : ¬ ((⊤ : Digraph (Fin 2)).loopless).IsOriented := fun h ↦
    h (u := 0) (v := 1) ((loopless_adj _ _ _).mpr ⟨trivial, by decide⟩)
      ((loopless_adj _ _ _).mpr ⟨trivial, by decide⟩)
  rw [starPotential_of_connected_of_not_isOriented hconn hnor]; norm_num

/-- The directed out-star `outStarFinThree` on `Fin 3` has `starPotential = 1`. -/
theorem starPotential_outStarFinThree : outStarFinThree.starPotential = 1 := by
  have hor : outStarFinThree.IsOriented := by
    intro u v huv hvu
    rw [outStarFinThree_adj] at huv hvu
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hvu
  rw [starPotential_of_connected_of_isOriented ⟨preconnected_outStarFinThree⟩ hor]; norm_num

end Witnesses

end Digraph
