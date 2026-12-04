/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Sort
public import TauCeti.Combinatorics.Hypergraph.Basic

/-!
# Ordered Hypergraph Matchings, $r$-Patterns, and $P$-Cliques

Combinatorial theory of ordered $r$-uniform hypergraph matchings on linearly ordered vertex sets,
normalized $r$-patterns, pairwise relative edge patterns, homogeneous $P$-cliques, and Ramsey
matching numbers:

1. **Ordered $r$-uniform hypergraph matchings (`PaperLib.Finset.OrderedMatching`)**: a finite
   collection of pairwise disjoint $r$-element subsets of a linearly ordered type `V`, extending
   `TauCeti.UniformHypergraph r V`, equipped with size (`size`), edge-subset restriction
   (`submatching`), vertex union (`vertexSet`), order-embedding pushforwards (`map`), and integer
   realization (`exists_int_realization`).
2. **$r$-patterns (`PaperLib.Finset.OrderedMatching.Pattern`)**: binary words `Fin (2 * r) → Bool`
   (`true` for `A`, `false` for `B`) starting with `A` whenever `0 < r` and containing exactly `r`
   occurrences of `A` and `r` occurrences of `B`.
3. **Relative edge-pair patterns (`edgePairPattern`) and $P$-cliques (`IsPatternClique`,
   `maxCliqueSize`, `maxAnyCliqueSize`, `ramseyMatchingNumber`)**: for two disjoint $r$-element
   subsets `e, f` of a linear order `V`, the canonical $r$-pattern obtained by sorting `e ∪ f` and
   recording membership in the edge containing `min (e ∪ f)`, together with symmetry, strictly
   monotone invariance, maximum $P$-clique size $L_P(\mathcal{H})$, maximum homogeneous clique size
   $L(\mathcal{H})$, and the Ramsey matching function $L_r(n)$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Finset.OrderedMatching`: ordered $r$-uniform hypergraph matching extending
  `TauCeti.UniformHypergraph r V` with pairwise disjoint edges.
- `PaperLib.Finset.OrderedMatching.size`, `PaperLib.Finset.OrderedMatching.submatching`,
  `PaperLib.Finset.OrderedMatching.vertexSet`, `PaperLib.Finset.OrderedMatching.map`: cardinality,
  edge-subset restriction, vertex union, and order-embedding pushforward of an ordered matching.
- `PaperLib.Finset.OrderedMatching.Pattern`: normalized $r$-patterns of length `2 * r` over
  `{A, B}`.
- `PaperLib.Finset.OrderedMatching.firstEdge`, `PaperLib.Finset.OrderedMatching.edgePairPattern`:
  edge containing the minimum vertex of `e ∪ f` and the induced relative $r$-pattern.
- `PaperLib.Finset.OrderedMatching.IsPatternClique`,
  `PaperLib.Finset.OrderedMatching.maxCliqueSize`,
  `PaperLib.Finset.OrderedMatching.maxAnyCliqueSize`,
  `PaperLib.Finset.OrderedMatching.ramseyMatchingNumber`: homogeneous $P$-cliques, maximum
  clique sizes $L_P(\mathcal{H})$ and $L(\mathcal{H})$, and the Ramsey matching number $L_r(n)$.

## Main results

- `PaperLib.Finset.OrderedMatching.ext`, `PaperLib.Finset.OrderedMatching.card_eq`,
  `PaperLib.Finset.OrderedMatching.disjoint_of_ne`, `PaperLib.Finset.OrderedMatching.size_map`,
  `PaperLib.Finset.OrderedMatching.exists_size_eq`: extensionality, uniformity, disjointness,
  pushforward size invariance, and explicit block realization on `ℤ`.
- `PaperLib.Finset.OrderedMatching.Pattern.count_B`,
  `PaperLib.Finset.OrderedMatching.edgePairPattern_symm`,
  `PaperLib.Finset.OrderedMatching.edgePairPattern_image`,
  `PaperLib.Finset.OrderedMatching.edgePairPattern_map`: balanced letter counts, symmetry, and
  strictly monotone invariance of relative edge-pair patterns.
- `PaperLib.Finset.OrderedMatching.maxCliqueSize_le_iff`,
  `PaperLib.Finset.OrderedMatching.maxCliqueSize_le_one_iff`,
  `PaperLib.Finset.OrderedMatching.maxCliqueSize_map`,
  `PaperLib.Finset.OrderedMatching.maxAnyCliqueSize_le_iff`,
  `PaperLib.Finset.OrderedMatching.maxAnyCliqueSize_map`,
  `PaperLib.Finset.OrderedMatching.exists_int_realization`: characterizations and order-embedding
  invariance of maximum clique sizes, together with integer realization.
- `PaperLib.Finset.OrderedMatching.ramseyMatchingNumber_le_maxAnyCliqueSize`,
  `PaperLib.Finset.OrderedMatching.exists_orderedMatching_attains_ramseyMatchingNumber`,
  `PaperLib.Finset.OrderedMatching.le_ramseyMatchingNumber_iff`: universality, attainment, and
  lower-bound characterization of $L_r(n)$.

## References

* [B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*][bollobas1986] (1986), Cambridge University Press, Ch. 1, §§1–3, ISBN 0521330599.
* [M. Aigner, *Combinatorial theory*][aigner1997] (1997), Springer-Verlag, Berlin, Ch. I–II,
  doi:10.1007/978-3-642-59101-3, ISBN 3-540-61787-6, MR1434477.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Springer, Ch. 9, doi:10.1007/978-3-662-70107-2.

## Tags

ordered matching, uniform hypergraph, pattern, clique, Ramsey theory
-/

public section

namespace PaperLib.Finset

/-! ### Ordered $r$-uniform hypergraph matchings -/

/-- An **ordered $r$-uniform hypergraph matching** on a linearly ordered vertex type `V`: a finite
`TauCeti.UniformHypergraph r V` whose hyperedges are pairwise disjoint. -/
structure OrderedMatching (r : ℕ) (V : Type*) [LinearOrder V]
    extends TauCeti.UniformHypergraph r V where
  /-- Distinct hyperedges are pairwise disjoint. -/
  pairwise_disjoint : (edges : Set (Finset V)).PairwiseDisjoint id

namespace OrderedMatching

section Matching

variable {r : ℕ} {V : Type*} [LinearOrder V]

/-- Two ordered matchings with equal edge finsets are equal. -/
@[ext]
theorem ext {H₁ H₂ : OrderedMatching r V} (h : H₁.edges = H₂.edges) :
    H₁ = H₂ := by
  cases H₁; cases H₂
  simp only [OrderedMatching.mk.injEq]
  exact TauCeti.UniformHypergraph.ext h

/-- Uniform cardinality of each edge in an ordered matching `H`. -/
theorem card_eq (H : OrderedMatching r V) (e : Finset V) (he : e ∈ H.edges) :
    e.card = r :=
  H.edge_card e he

/-- Number of edges in an ordered matching `H`. -/
@[expose]
def size (H : OrderedMatching r V) : ℕ := H.edges.card

/-- Definitional characterization of `OrderedMatching.size`. -/
theorem size_def (H : OrderedMatching r V) : H.size = H.edges.card := rfl

/-- The size of an ordered matching equals the cardinality of its edge set. -/
@[simp, grind =]
lemma size_eq_card (H : OrderedMatching r V) : H.size = H.edges.card := rfl

/-- Restrict an ordered matching `H` to a subset `S ⊆ H.edges` of its edges. -/
@[expose]
def submatching (H : OrderedMatching r V) (S : Finset (Finset V))
    (hS : S ⊆ H.edges) : OrderedMatching r V where
  edges := S
  edge_card := fun e he ↦ H.card_eq e (hS he)
  pairwise_disjoint := H.pairwise_disjoint.subset (Finset.coe_subset.mpr hS)

/-- The edge set of `H.submatching S hS` is `S`. -/
@[simp, grind =]
lemma submatching_edges (H : OrderedMatching r V)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) :
    (H.submatching S hS).edges = S := rfl

/-- Disjointness of two distinct edges in an ordered matching. -/
theorem disjoint_of_ne (H : OrderedMatching r V) {e f : Finset V}
    (he : e ∈ H.edges) (hf : f ∈ H.edges) (hne : e ≠ f) : Disjoint e f :=
  H.pairwise_disjoint he hf hne

/-- The vertex set of an ordered matching `H`, defined as the union of its edges. -/
@[expose]
def vertexSet (H : OrderedMatching r V) : Finset V :=
  H.edges.biUnion id

/-- Definitional characterization of `OrderedMatching.vertexSet`. -/
theorem vertexSet_def (H : OrderedMatching r V) :
    H.vertexSet = H.edges.biUnion id := rfl

/-- Membership in `H.vertexSet` means belonging to some edge of `H`. -/
@[simp, grind =]
lemma mem_vertexSet (H : OrderedMatching r V) {v : V} :
    v ∈ H.vertexSet ↔ ∃ e ∈ H.edges, v ∈ e := by
  simp only [vertexSet, Finset.mem_biUnion, id_eq]

/-- Map an ordered matching along an order embedding `φ : V ↪o W`. -/
@[expose]
def map {W : Type*} [LinearOrder W] (H : OrderedMatching r V) (φ : V ↪o W) :
    OrderedMatching r W where
  edges := H.edges.image (fun e ↦ e.map φ.toEmbedding)
  edge_card := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rw [Finset.card_map, H.card_eq e he]
  pairwise_disjoint := by
    intro e₁' he₁' e₂' he₂' hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁') with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂') with ⟨e₂, he₂, rfl⟩
    have h12 : e₁ ≠ e₂ := fun h ↦ hne (h ▸ rfl)
    exact (Finset.disjoint_map φ.toEmbedding).mpr (H.disjoint_of_ne he₁ he₂ h12)

/-- The edge set of `H.map φ` is the image of `H.edges` under `Finset.map φ.toEmbedding`. -/
@[simp, grind =]
lemma edges_map {W : Type*} [LinearOrder W] (H : OrderedMatching r V) (φ : V ↪o W) :
    (H.map φ).edges = H.edges.image (fun e ↦ e.map φ.toEmbedding) := rfl

/-- Mapping an ordered matching along an order embedding preserves its size. -/
theorem size_map {W : Type*} [LinearOrder W] (H : OrderedMatching r V) (φ : V ↪o W) :
    (H.map φ).size = H.size := by
  simp only [size, map]
  refine Finset.card_image_of_injective _ fun _ _ h ↦ ?_
  exact Finset.map_injective φ.toEmbedding h

end Matching

/-! ### $r$-patterns and relative edge patterns -/

section Patterns

/-- An **$r$-pattern**: a word of length `2 * r` over `{A, B}` (`true` for `A`, `false` for `B`)
containing exactly `r` occurrences of `A` and starting with `A` whenever `0 < r`. -/
@[ext]
structure Pattern (r : ℕ) where
  /-- The letter at each position (`true` = `A`, `false` = `B`). -/
  letter : Fin (2 * r) → Bool
  /-- For `0 < r`, the pattern begins with `A` (`true`). -/
  starts_with_A : ∀ h : 0 < 2 * r, letter ⟨0, h⟩ = true
  /-- Exactly `r` positions carry the letter `A` (`true`). -/
  count_A : (Finset.univ.filter (fun i : Fin (2 * r) ↦ letter i = true)).card = r
  deriving DecidableEq

noncomputable instance instFintypePattern (r : ℕ) : Fintype (Pattern r) := by
  classical
  let emb : Pattern r ↪ (Fin (2 * r) → Bool) :=
    ⟨Pattern.letter, fun _ _ h ↦ Pattern.ext h⟩
  exact Fintype.ofInjective emb emb.injective

/-- For every `r : ℕ`, `Pattern r` is nonempty (witnessed by `A^r B^r`). -/
instance instNonemptyPattern (r : ℕ) : Nonempty (Pattern r) :=
  ⟨{ letter := fun i ↦ decide (i.1 < r)
     starts_with_A := fun hr2 ↦ by simp only [decide_eq_true_eq]; omega
     count_A := by
       have himg : (Finset.univ.filter (fun i : Fin (2 * r) ↦
           decide (i.1 < r) = true)).image Fin.val = Finset.range r := by
         ext n
         simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
           decide_eq_true_eq, Finset.mem_range]
         exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun hn ↦ ⟨⟨n, by omega⟩, hn, rfl⟩⟩
       rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range] }⟩

/-- Every $r$-pattern has exactly `r` occurrences of `B` (`false`). -/
theorem Pattern.count_B {r : ℕ} (P : Pattern r) :
    (Finset.univ.filter (fun i : Fin (2 * r) ↦ P.letter i = false)).card = r := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * r)))) (fun i ↦ P.letter i = true)
  have hfalse : Finset.univ.filter (fun i : Fin (2 * r) ↦ P.letter i = false) =
      Finset.univ.filter (fun i : Fin (2 * r) ↦ ¬ (P.letter i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.eq_false_iff]
  rw [hfalse]
  rw [Finset.card_univ, Fintype.card_fin, P.count_A] at hsum
  omega

/-- Given two disjoint `r`-element subsets `e, f` of a linear order `V`, return the
member of `{e, f}` containing the minimum element of `e ∪ f` (or `e` when `r = 0`). -/
noncomputable def firstEdge {r : ℕ} {V : Type*} [LinearOrder V]
    (e f : Finset V) (he : e.card = r) (hf : f.card = r) : Finset V :=
  if h : 0 < r then
    have hne_e : e.Nonempty := Finset.card_pos.mp (he ▸ h)
    have hne_f : f.Nonempty := Finset.card_pos.mp (hf ▸ h)
    if e.min' hne_e ≤ f.min' hne_f then e else f
  else e

private lemma firstEdge_subset {r : ℕ} {V : Type*} [LinearOrder V]
    (e f : Finset V) (he : e.card = r) (hf : f.card = r) :
    firstEdge e f he hf ⊆ e ∪ f := by
  dsimp only [firstEdge]
  split_ifs
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right
  · exact Finset.subset_union_left

private lemma firstEdge_card {r : ℕ} {V : Type*} [LinearOrder V]
    (e f : Finset V) (he : e.card = r) (hf : f.card = r) :
    (firstEdge e f he hf).card = r := by
  dsimp only [firstEdge]
  split_ifs <;> assumption

private lemma firstEdge_symm {r : ℕ} {V : Type*} [LinearOrder V]
    {e f : Finset V} (he : e.card = r) (hf : f.card = r) (hdisj : Disjoint e f) :
    firstEdge f e hf he = firstEdge e f he hf := by
  dsimp only [firstEdge]
  by_cases hr : 0 < r
  · rw [dite_eq_left hr, dite_eq_left hr]
    have hne_e : e.Nonempty := Finset.card_pos.mp (he ▸ hr)
    have hne_f : f.Nonempty := Finset.card_pos.mp (hf ▸ hr)
    by_cases hfe : f.min' hne_f ≤ e.min' hne_e
    · rw [ite_eq_left hfe]
      have hef : ¬ e.min' hne_e ≤ f.min' hne_f := by
        intro hle
        have heq : f.min' hne_f = e.min' hne_e := le_antisymm hfe hle
        exact Finset.disjoint_left.mp hdisj (Finset.min'_mem e hne_e)
          (heq ▸ Finset.min'_mem f hne_f)
      rw [ite_eq_right hef]
    · rw [ite_eq_right hfe, ite_eq_left (le_of_not_ge hfe)]
  · rw [dite_eq_right hr, dite_eq_right hr]
    have hr0 : r = 0 := by omega
    rw [Finset.card_eq_zero.mp (he.trans hr0), Finset.card_eq_zero.mp (hf.trans hr0)]

private lemma min'_image_of_strictMonoOn {V W : Type*} [LinearOrder V] [LinearOrder W]
    {ψ : V → W} {s u : Finset V} (hs : s.Nonempty) (hsu : s ⊆ u)
    (hψ : StrictMonoOn ψ (u : Set V)) :
    (s.image ψ).min' (hs.image ψ) = ψ (s.min' hs) := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ _))
  · rcases Finset.mem_image.mp (Finset.min'_mem (s.image ψ) (hs.image ψ)) with ⟨v, hv, hveq⟩
    rw [← hveq]
    rcases eq_or_lt_of_le (Finset.min'_le _ _ hv) with hmin_eq | hmin_lt
    · rw [hmin_eq]
    · exact le_of_lt (hψ (hsu (Finset.min'_mem _ _)) (hsu hv) hmin_lt)

/-- The canonical **$r$-pattern** formed by two disjoint `r`-element sets `e, f` in a linear order
`V`: sort `e ∪ f` increasingly into `Fin (2 * r)` and mark positions belonging to `firstEdge e f`
as `true` (`A`) and the remaining positions as `false` (`B`). -/
noncomputable def edgePairPattern {r : ℕ} {V : Type*} [LinearOrder V]
    (e f : Finset V) (he : e.card = r) (hf : f.card = r) (hdisj : Disjoint e f) :
    Pattern r := by
  classical
  have hcard : (e ∪ f).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, he, hf]; omega
  let emb : Fin (2 * r) ↪o V := (e ∪ f).orderEmbOfFin hcard
  let A : Finset V := firstEdge e f he hf
  have hA_sub : A ⊆ e ∪ f := firstEdge_subset e f he hf
  have hA_card : A.card = r := firstEdge_card e f he hf
  refine ⟨fun i ↦ decide (emb i ∈ A), ?_, ?_⟩
  · -- Step 1: When `0 < r`, position `0` maps to `min (e ∪ f) ∈ firstEdge e f`.
    intro hr2
    have hr : 0 < r := by omega
    have hne_e : e.Nonempty := Finset.card_pos.mp (he ▸ hr)
    have hne_f : f.Nonempty := Finset.card_pos.mp (hf ▸ hr)
    have hne_u : (e ∪ f).Nonempty := hne_e.mono Finset.subset_union_left
    have hmin_eq : emb ⟨0, hr2⟩ = (e ∪ f).min' hne_u := by
      apply le_antisymm
      · have hmem : (e ∪ f).min' hne_u ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr (Finset.min'_mem _ hne_u)
        rcases hmem with ⟨k, hk⟩
        rw [← hk]
        exact emb.monotone (Nat.zero_le _)
      · exact Finset.min'_le _ _ (Finset.orderEmbOfFin_mem _ hcard _)
    have hmin_mem : (e ∪ f).min' hne_u ∈ A := by
      dsimp only [A, firstEdge]
      rw [dite_eq_left hr, Finset.min'_union hne_e hne_f]
      split_ifs with hle
      · rw [min_eq_left hle]; exact Finset.min'_mem e hne_e
      · rw [min_eq_right (le_of_not_ge hle)]; exact Finset.min'_mem f hne_f
    exact decide_eq_true (hmin_eq ▸ hmin_mem)
  · -- Step 2: The `A`-positions push forward bijectively via `emb` onto `A`.
    have himg : (Finset.univ.filter (fun i : Fin (2 * r) ↦ decide (emb i ∈ A) = true)).image
        emb = A := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        have hmem : v ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr (hA_sub hv)
        rcases hmem with ⟨i, hi⟩
        exact ⟨i, hi.symm ▸ hv, hi⟩
    rw [← Finset.card_image_of_injective _ emb.injective, himg, hA_card]

/-- When `0 < r` and `e.min' ≤ f.min'`, `firstEdge e f he hf = e`. -/
theorem firstEdge_eq_left {r : ℕ} {V : Type*} [LinearOrder V]
    {e f : Finset V} (he : e.card = r) (hf : f.card = r) (hr : 0 < r)
    (hle : e.min' (Finset.card_pos.mp (he ▸ hr)) ≤
      f.min' (Finset.card_pos.mp (hf ▸ hr))) :
    firstEdge e f he hf = e := by
  dsimp only [firstEdge]
  rw [dite_eq_left hr, ite_eq_left hle]

/-- When `0 < r` and `f.min' < e.min'`, `firstEdge e f he hf = f`. -/
theorem firstEdge_eq_right {r : ℕ} {V : Type*} [LinearOrder V]
    {e f : Finset V} (he : e.card = r) (hf : f.card = r) (hr : 0 < r)
    (hlt : f.min' (Finset.card_pos.mp (hf ▸ hr)) <
      e.min' (Finset.card_pos.mp (he ▸ hr))) :
    firstEdge e f he hf = f := by
  dsimp only [firstEdge]
  rw [dite_eq_left hr, ite_eq_right (not_le_of_gt hlt)]

/-- Evaluation of the `k`-th letter of `edgePairPattern e f`. -/
theorem edgePairPattern_letter {r : ℕ} {V : Type*} [LinearOrder V]
    (e f : Finset V) (he : e.card = r) (hf : f.card = r) (hdisj : Disjoint e f)
    (hcard : (e ∪ f).card = 2 * r) (k : Fin (2 * r)) :
    (edgePairPattern e f he hf hdisj).letter k =
      decide ((e ∪ f).orderEmbOfFin hcard k ∈ firstEdge e f he hf) := by
  unfold edgePairPattern
  rfl

/-- Symmetry of `edgePairPattern`: swapping `e` and `f` yields the exact same $r$-pattern. -/
theorem edgePairPattern_symm {r : ℕ} {V : Type*} [LinearOrder V]
    (e f : Finset V) (he : e.card = r) (hf : f.card = r) (hdisj : Disjoint e f) :
    edgePairPattern f e hf he hdisj.symm = edgePairPattern e f he hf hdisj := by
  classical
  ext i
  simp only [edgePairPattern]
  have hunion : f ∪ e = e ∪ f := Finset.union_comm f e
  have hfirst : firstEdge f e hf he = firstEdge e f he hf := firstEdge_symm he hf hdisj
  have hcard1 : (f ∪ e).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj.symm, hf, he]; omega
  have hcard2 : (e ∪ f).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, he, hf]; omega
  have hemb : ((f ∪ e).orderEmbOfFin hcard1 : Fin (2 * r) → V) =
      ((e ∪ f).orderEmbOfFin hcard2 : Fin (2 * r) → V) := by
    refine Finset.orderEmbOfFin_unique hcard2 (fun k ↦ ?_) ((f ∪ e).orderEmbOfFin hcard1).strictMono
    rw [← hunion]
    exact Finset.orderEmbOfFin_mem (f ∪ e) hcard1 k
  have hemb_i : (f ∪ e).orderEmbOfFin hcard1 i = (e ∪ f).orderEmbOfFin hcard2 i :=
    congr_fun hemb i
  simp only [hemb_i, hfirst]

/-- Pushing two disjoint `r`-element edges along a map `ψ : V → W` that is strictly monotone
on `e ∪ f` preserves their relative `edgePairPattern`. -/
theorem edgePairPattern_image {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    {e f : Finset V} (he : e.card = r) (hf : f.card = r) (hdisj : Disjoint e f)
    (ψ : V → W) (hψ : ∀ a ∈ e ∪ f, ∀ b ∈ e ∪ f, a < b → ψ a < ψ b)
    (he' : (e.image ψ).card = r) (hf' : (f.image ψ).card = r)
    (hdisj' : Disjoint (e.image ψ) (f.image ψ)) :
    edgePairPattern (e.image ψ) (f.image ψ) he' hf' hdisj' =
      edgePairPattern e f he hf hdisj := by
  classical
  -- Step 1: Express strict monotonicity on `e ∪ f` as `StrictMonoOn` and deduce injectivity.
  have hψ_on : StrictMonoOn ψ (e ∪ f : Finset V) := fun a ha b hb hab ↦
    hψ a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab
  have hinj_u : Set.InjOn ψ (e ∪ f : Finset V) := hψ_on.injOn
  ext i
  simp only [edgePairPattern]
  -- Step 2: Identify the sorted enumeration of `(e ∪ f).image ψ` with `ψ ∘ orderEmbOfFin`.
  have hcard : (e ∪ f).card = 2 * r := by rw [Finset.card_union_of_disjoint hdisj, he, hf]; omega
  have hcard' : (e.image ψ ∪ f.image ψ).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj', he', hf']; omega
  have hunion : e.image ψ ∪ f.image ψ = (e ∪ f).image ψ := (Finset.image_union _ _).symm
  have hfun : (fun k : Fin (2 * r) ↦ ψ ((e ∪ f).orderEmbOfFin hcard k)) =
      ((e.image ψ ∪ f.image ψ).orderEmbOfFin hcard' : Fin (2 * r) → W) := by
    refine Finset.orderEmbOfFin_unique hcard' ?_ ?_
    · intro k
      rw [hunion]
      exact Finset.mem_image_of_mem ψ (Finset.orderEmbOfFin_mem _ hcard k)
    · intro a b hab
      have ha_mem := Finset.orderEmbOfFin_mem (e ∪ f) hcard a
      have hb_mem := Finset.orderEmbOfFin_mem (e ∪ f) hcard b
      exact hψ _ ha_mem _ hb_mem (((e ∪ f).orderEmbOfFin hcard).strictMono hab)
  have hemb_i : (e.image ψ ∪ f.image ψ).orderEmbOfFin hcard' i =
      ψ ((e ∪ f).orderEmbOfFin hcard i) := (congr_fun hfun i).symm
  -- Step 3: Show `firstEdge` commutes with `Finset.image ψ`.
  have hfirst : firstEdge (e.image ψ) (f.image ψ) he' hf' =
      (firstEdge e f he hf).image ψ := by
    dsimp only [firstEdge]
    by_cases hr : 0 < r
    · rw [dite_eq_left hr, dite_eq_left hr]
      have hne_e : e.Nonempty := Finset.card_pos.mp (he ▸ hr)
      have hne_f : f.Nonempty := Finset.card_pos.mp (hf ▸ hr)
      have hle_iff : (e.image ψ).min' (hne_e.image ψ) ≤
          (f.image ψ).min' (hne_f.image ψ) ↔ e.min' hne_e ≤ f.min' hne_f := by
        rw [min'_image_of_strictMonoOn hne_e Finset.subset_union_left hψ_on,
          min'_image_of_strictMonoOn hne_f Finset.subset_union_right hψ_on]
        exact hψ_on.le_iff_le
          (Finset.mem_coe.mpr (Finset.mem_union_left f (Finset.min'_mem e hne_e)))
          (Finset.mem_coe.mpr (Finset.mem_union_right e (Finset.min'_mem f hne_f)))
      by_cases hle : e.min' hne_e ≤ f.min' hne_f
      · rw [ite_eq_left (hle_iff.mpr hle), ite_eq_left hle]
      · rw [ite_eq_right (fun h ↦ hle (hle_iff.mp h)), ite_eq_right hle]
    · rw [dite_eq_right hr, dite_eq_right hr]
  -- Step 4: Match the membership predicates using injectivity of `ψ` on `e ∪ f`.
  have hfirst_sub : firstEdge e f he hf ⊆ e ∪ f := firstEdge_subset e f he hf
  simp only [hemb_i, hfirst, Finset.mem_image]
  congr 1
  simp only [eq_iff_iff]
  constructor
  · rintro ⟨v, hv, hveq⟩
    have hv' := hinj_u (Finset.mem_coe.mpr (hfirst_sub hv))
      (Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem (e ∪ f) hcard i)) hveq
    exact hv' ▸ hv
  · intro hv
    exact ⟨_, hv, rfl⟩

/-- Order-embedding invariance of `edgePairPattern`. -/
theorem edgePairPattern_map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (φ : V ↪o W) (e f : Finset V) (he : e.card = r) (hf : f.card = r) (hdisj : Disjoint e f) :
    edgePairPattern (e.map φ.toEmbedding) (f.map φ.toEmbedding)
      (by rw [Finset.card_map, he]) (by rw [Finset.card_map, hf])
      ((Finset.disjoint_map φ.toEmbedding).mpr hdisj) =
      edgePairPattern e f he hf hdisj := by
  have he_eq : e.map φ.toEmbedding = e.image φ := by
    ext w; simp only [Finset.mem_map, Finset.mem_image, RelEmbedding.coe_toEmbedding]
  have hf_eq : f.map φ.toEmbedding = f.image φ := by
    ext w; simp only [Finset.mem_map, Finset.mem_image, RelEmbedding.coe_toEmbedding]
  simp_rw [he_eq, hf_eq]
  exact edgePairPattern_image he hf hdisj φ
    (fun _ _ _ _ h ↦ φ.strictMono h)
    (by rw [← he_eq, Finset.card_map, he])
    (by rw [← hf_eq, Finset.card_map, hf])
    (by rw [← he_eq, ← hf_eq]; exact (Finset.disjoint_map φ.toEmbedding).mpr hdisj)

/-- A subcollection `S ⊆ H.edges` of an ordered matching `H` is a **$P$-clique** if every pair
of distinct edges `e, f ∈ S` forms the $r$-pattern `P`. -/
@[expose]
def IsPatternClique {r : ℕ} {V : Type*} [LinearOrder V] (H : OrderedMatching r V)
    (P : Pattern r) (S : Finset (Finset V)) : Prop :=
  S ⊆ H.edges ∧
    ∀ e (he : e ∈ S) f (hf : f ∈ S) (hne : e ≠ f),
      ∃ hsub : S ⊆ H.edges,
        edgePairPattern e f (H.card_eq e (hsub he)) (H.card_eq f (hsub hf))
          (H.disjoint_of_ne (hsub he) (hsub hf) hne) = P

/-- Definitional characterization of `IsPatternClique`. -/
theorem isPatternClique_def {r : ℕ} {V : Type*} [LinearOrder V] (H : OrderedMatching r V)
    (P : Pattern r) (S : Finset (Finset V)) :
    IsPatternClique H P S ↔
      S ⊆ H.edges ∧
        ∀ e (he : e ∈ S) f (hf : f ∈ S) (hne : e ≠ f),
          ∃ hsub : S ⊆ H.edges,
            edgePairPattern e f (H.card_eq e (hsub he)) (H.card_eq f (hsub hf))
              (H.disjoint_of_ne (hsub he) (hsub hf) hne) = P := Iff.rfl

/-- Extract the pairwise pattern equality from `IsPatternClique H P S`. -/
theorem IsPatternClique.pattern_eq {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} {P : Pattern r} {S : Finset (Finset V)}
    (hS : IsPatternClique H P S) {e f : Finset V} (he : e ∈ S) (hf : f ∈ S) (hne : e ≠ f) :
    edgePairPattern e f (H.card_eq e (hS.1 he)) (H.card_eq f (hS.1 hf))
      (H.disjoint_of_ne (hS.1 he) (hS.1 hf) hne) = P :=
  (hS.2 e he f hf hne).2

/-- Constructor for `IsPatternClique` avoiding redundant `S ⊆ H.edges` witnesses. -/
theorem isPatternClique_of_forall {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} {P : Pattern r} {S : Finset (Finset V)}
    (hsub : S ⊆ H.edges)
    (hpair : ∀ e (he : e ∈ S) f (hf : f ∈ S) (hne : e ≠ f),
      edgePairPattern e f (H.card_eq e (hsub he)) (H.card_eq f (hsub hf))
        (H.disjoint_of_ne (hsub he) (hsub hf) hne) = P) :
    IsPatternClique H P S :=
  ⟨hsub, fun e he f hf hne ↦ ⟨hsub, hpair e he f hf hne⟩⟩

/-- Any subset of a $P$-clique is a $P$-clique. -/
theorem IsPatternClique.subset {r : ℕ} {V : Type*} [LinearOrder V] {H : OrderedMatching r V}
    {P : Pattern r} {S T : Finset (Finset V)} (hT : IsPatternClique H P T) (hST : S ⊆ T) :
    IsPatternClique H P S :=
  isPatternClique_of_forall (hST.trans hT.1) fun _ he _ hf hne ↦
    hT.pattern_eq (hST he) (hST hf) hne

/-- A $P$-clique in a submatching is a $P$-clique in the ambient matching. -/
theorem IsPatternClique.of_submatching {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} {S T : Finset (Finset V)} (hT : T ⊆ H.edges) {P : Pattern r}
    (hS : IsPatternClique (H.submatching T hT) P S) :
    IsPatternClique H P S :=
  isPatternClique_of_forall (hS.1.trans hT) fun _ he _ hf hne ↦ hS.pattern_eq he hf hne

/-- The empty edge set is always a $P$-clique. -/
theorem isPatternClique_empty {r : ℕ} {V : Type*} [LinearOrder V] (H : OrderedMatching r V)
    (P : Pattern r) : IsPatternClique H P ∅ :=
  isPatternClique_of_forall (Finset.empty_subset _) fun _ he ↦ (Finset.notMem_empty _ he).elim

/-- Every singleton `{e}` with `e ∈ H.edges` is a $P$-clique. -/
theorem isPatternClique_singleton {r : ℕ} {V : Type*} [LinearOrder V] (H : OrderedMatching r V)
    (P : Pattern r) {e : Finset V} (he : e ∈ H.edges) : IsPatternClique H P {e} :=
  isPatternClique_of_forall (Finset.singleton_subset_iff.mpr he) fun _ hx _ hy hne ↦
    (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim

/-- Mapping a matching along an order embedding `φ : V ↪o W` preserves $P$-cliques. -/
theorem IsPatternClique.map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    {H : OrderedMatching r V} {P : Pattern r} {S : Finset (Finset V)}
    (hS : IsPatternClique H P S) (φ : V ↪o W) :
    IsPatternClique (H.map φ) P (S.image (fun e ↦ e.map φ.toEmbedding)) := by
  refine isPatternClique_of_forall (Finset.image_subset_image hS.1) ?_
  intro e' he' f' hf' hne
  rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
  rcases Finset.mem_image.mp hf' with ⟨f, hf, rfl⟩
  have hef : e ≠ f := fun h ↦ hne (h ▸ rfl)
  rw [edgePairPattern_map φ e f (H.card_eq e (hS.1 he)) (H.card_eq f (hS.1 hf))
    (H.disjoint_of_ne (hS.1 he) (hS.1 hf) hef)]
  exact hS.pattern_eq he hf hef

/-- Pullback of a $P$-clique along `OrderedMatching.map`. -/
theorem exists_isPatternClique_of_map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    {H : OrderedMatching r V} {P : Pattern r} {φ : V ↪o W} {S' : Finset (Finset W)}
    (hS' : IsPatternClique (H.map φ) P S') :
    ∃ S : Finset (Finset V), IsPatternClique H P S ∧ S.card = S'.card := by
  classical
  let S : Finset (Finset V) := H.edges.filter (fun e ↦ e.map φ.toEmbedding ∈ S')
  have himg : S.image (fun e ↦ e.map φ.toEmbedding) = S' := by
    ext e'
    simp only [Finset.mem_image, Finset.mem_filter, S]
    constructor
    · rintro ⟨e, ⟨_, hmem⟩, rfl⟩; exact hmem
    · intro he'
      rcases Finset.mem_image.mp (hS'.1 he') with ⟨e, heH, rfl⟩
      exact ⟨e, ⟨heH, he'⟩, rfl⟩
  refine ⟨S, isPatternClique_of_forall (Finset.filter_subset _ _) ?_, ?_⟩
  · intro e he f hf hne
    have heH : e ∈ H.edges := (Finset.mem_filter.mp he).1
    have hfH : f ∈ H.edges := (Finset.mem_filter.mp hf).1
    have he' : e.map φ.toEmbedding ∈ S' := (Finset.mem_filter.mp he).2
    have hf' : f.map φ.toEmbedding ∈ S' := (Finset.mem_filter.mp hf).2
    have hne' : e.map φ.toEmbedding ≠ f.map φ.toEmbedding :=
      fun h ↦ hne (Finset.map_injective φ.toEmbedding h)
    have hpat := hS'.pattern_eq he' hf' hne'
    rwa [edgePairPattern_map φ e f (H.card_eq e heH) (H.card_eq f hfH)
      (H.disjoint_of_ne heH hfH hne)] at hpat
  · rw [← himg, Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.map_injective φ.toEmbedding h)]

/-- Equivalence of clique bounds under `OrderedMatching.map`. -/
theorem forall_clique_card_le_map_iff {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (H : OrderedMatching r V) (φ : V ↪o W) (P : Pattern r) (m : ℕ) :
    (∀ S', IsPatternClique (H.map φ) P S' → S'.card ≤ m) ↔
    (∀ S, IsPatternClique H P S → S.card ≤ m) := by
  constructor
  · intro h S hS
    have hle := h _ (hS.map φ)
    rwa [Finset.card_image_of_injective _ (fun _ _ eq ↦ Finset.map_injective _ eq)] at hle
  · intro h S' hS'
    obtain ⟨S, hS, hcard⟩ := exists_isPatternClique_of_map hS'
    rw [← hcard]; exact h S hS

/-- **Integer realization**: every ordered $r$-uniform hypergraph matching `H` on an arbitrary
linearly ordered vertex type `V` is order-isomorphic to an ordered matching `H'` on `ℤ` of the
same size and with identical $P$-clique bounds for every $r$-pattern `P`. -/
theorem exists_int_realization {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) :
    ∃ H' : OrderedMatching r ℤ,
      H'.size = H.size ∧
      ∀ (P : Pattern r) (m : ℕ),
        (∀ S, IsPatternClique H P S → S.card ≤ m) ↔
        (∀ S', IsPatternClique H' P S' → S'.card ≤ m) := by
  classical
  -- Step 1: Enumerate `H.vertexSet` via `embV` and pull edges back to `Fin H.vertexSet.card`.
  let embV : Fin H.vertexSet.card ↪o V := H.vertexSet.orderEmbOfFin rfl
  let embZ : Fin H.vertexSet.card ↪o ℤ :=
    OrderEmbedding.ofStrictMono (fun k : Fin H.vertexSet.card ↦ ((k : ℕ) : ℤ))
      (fun a b hab ↦ Int.ofNat_lt.mpr hab)
  let pullEdge (e : Finset V) : Finset (Fin H.vertexSet.card) :=
    Finset.univ.filter (fun k ↦ embV k ∈ e)
  have hmap_pull : ∀ e ∈ H.edges, (pullEdge e).map embV.toEmbedding = e := by
    intro e he
    ext v
    simp only [Finset.mem_map, pullEdge, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hv
      have hv_mem : v ∈ Set.range embV := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (H.mem_vertexSet.mpr ⟨e, he, hv⟩)
      rcases hv_mem with ⟨k, rfl⟩
      exact ⟨k, hv, rfl⟩
  -- Step 2: Build the matching `Hfin` on `Fin H.vertexSet.card` satisfying `Hfin.map embV = H`.
  let Hfin : OrderedMatching r (Fin H.vertexSet.card) :=
    { edges := H.edges.image pullEdge
      edge_card := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        have hc := hmap_pull e he
        have hcm : ((pullEdge e).map embV.toEmbedding).card = (pullEdge e).card :=
          Finset.card_map _
        rw [← hcm, hc, H.card_eq e he]
      pairwise_disjoint := by
        intro e₁' he₁' e₂' he₂' hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁') with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂') with ⟨e₂, he₂, rfl⟩
        have h12 : e₁ ≠ e₂ := fun h ↦ hne (h ▸ rfl)
        refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
        have h1 : embV k ∈ e₁ := (Finset.mem_filter.mp hk₁).2
        have h2 : embV k ∈ e₂ := (Finset.mem_filter.mp hk₂).2
        exact Finset.disjoint_left.mp (H.disjoint_of_ne he₁ he₂ h12) h1 h2 }
  have hHfin_map : Hfin.map embV = H := by
    ext e
    simp only [map, Hfin, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
      rw [hmap_pull e₀ he₀]; exact he₀
    · intro he
      exact ⟨pullEdge e, ⟨e, he, rfl⟩, hmap_pull e he⟩
  -- Step 3: Push `Hfin` forward along `embZ : Fin H.vertexSet.card ↪o ℤ` and transport bounds.
  refine ⟨Hfin.map embZ, ?_, ?_⟩
  · rw [size_map]
    have hsz := congr_arg size hHfin_map
    rwa [size_map] at hsz
  · intro P m
    have hV := forall_clique_card_le_map_iff Hfin embV P m
    have hZ := forall_clique_card_le_map_iff Hfin embZ P m
    rw [hHfin_map] at hV
    exact hV.trans hZ.symm

/-- The maximum size $L_P(\mathcal{H})$ of a $P$-clique contained in `H`. -/
noncomputable def maxCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (P : Pattern r) : ℕ := by
  classical
  exact ((H.edges.powerset.filter (IsPatternClique H P)).image Finset.card).max'
    ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, isPatternClique_empty H P⟩, Finset.card_empty⟩⟩

/-- Every $P$-clique `S` in `H` satisfies `S.card ≤ maxCliqueSize H P`. -/
theorem card_le_maxCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} {P : Pattern r} {S : Finset (Finset V)}
    (hS : IsPatternClique H P S) :
    S.card ≤ maxCliqueSize H P := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS⟩, rfl⟩)

/-- There exists a $P$-clique in `H` attaining `maxCliqueSize H P`. -/
theorem exists_isPatternClique_card_eq_maxCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (P : Pattern r) :
    ∃ S, IsPatternClique H P S ∧ S.card = maxCliqueSize H P := by
  classical
  have hmem := Finset.max'_mem
    ((H.edges.powerset.filter (IsPatternClique H P)).image Finset.card)
    ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, isPatternClique_empty H P⟩, Finset.card_empty⟩⟩
  rcases Finset.mem_image.mp hmem with ⟨S, hS, hcard⟩
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard⟩

/-- Equivalent characterization of `maxCliqueSize H P ≤ m`. -/
lemma maxCliqueSize_le_iff {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (P : Pattern r) (m : ℕ) :
    maxCliqueSize H P ≤ m ↔ ∀ S, IsPatternClique H P S → S.card ≤ m := by
  constructor
  · intro h S hS; exact (card_le_maxCliqueSize hS).trans h
  · intro h
    obtain ⟨S, hS, hcard⟩ := exists_isPatternClique_card_eq_maxCliqueSize H P
    exact hcard ▸ h S hS

/-- If `H` is nonempty, `1 ≤ maxCliqueSize H P`. -/
theorem one_le_maxCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} (hne : H.edges.Nonempty) (P : Pattern r) :
    1 ≤ maxCliqueSize H P := by
  obtain ⟨e, he⟩ := hne
  simpa using card_le_maxCliqueSize (isPatternClique_singleton H P he)

/-- `maxCliqueSize H P ≤ 1` if and only if no pair of distinct edges in `H` forms pattern `P`. -/
theorem maxCliqueSize_le_one_iff {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (P : Pattern r) :
    maxCliqueSize H P ≤ 1 ↔
      ∀ e (he : e ∈ H.edges) f (hf : f ∈ H.edges) (hne : e ≠ f),
        edgePairPattern e f (H.card_eq e he) (H.card_eq f hf)
          (H.disjoint_of_ne he hf hne) ≠ P := by
  rw [maxCliqueSize_le_iff]
  constructor
  · intro h e he f hf hne hpat
    have hsub : ({e, f} : Finset (Finset V)) ⊆ H.edges :=
      Finset.insert_subset_iff.mpr ⟨he, Finset.singleton_subset_iff.mpr hf⟩
    have hcl : IsPatternClique H P {e, f} := by
      refine isPatternClique_of_forall hsub ?_
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hpat
      · rw [edgePairPattern_symm]; exact hpat
      · exact (hxy rfl).elim
    have hcard := h {e, f} hcl
    rw [Finset.card_pair hne] at hcard
    omega
  · intro h S hS
    refine Finset.card_le_one.mpr fun e he f hf ↦ ?_
    by_contra hne
    exact h e (hS.1 he) f (hS.1 hf) hne (hS.pattern_eq he hf hne)

/-- Mapping along an order embedding `φ : V ↪o W` preserves `maxCliqueSize`. -/
theorem maxCliqueSize_map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (H : OrderedMatching r V) (φ : V ↪o W) (P : Pattern r) :
    maxCliqueSize (H.map φ) P = maxCliqueSize H P := by
  apply le_antisymm
  · rw [maxCliqueSize_le_iff, forall_clique_card_le_map_iff H φ P]
    intro S hS; exact card_le_maxCliqueSize hS
  · rw [maxCliqueSize_le_iff, ← forall_clique_card_le_map_iff H φ P]
    intro S' hS'; exact card_le_maxCliqueSize hS'

/-- The maximum size $L(\mathcal{H})$ of a $P$-clique contained in `H`, over all $r$-patterns
`P : Pattern r`. -/
noncomputable def maxAnyCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) : ℕ :=
  Finset.univ.sup (maxCliqueSize H)

/-- Definitional characterization of `maxAnyCliqueSize`. -/
theorem maxAnyCliqueSize_def {r : ℕ} {V : Type*} [LinearOrder V] (H : OrderedMatching r V) :
    maxAnyCliqueSize H = Finset.univ.sup (maxCliqueSize H) := by
  unfold maxAnyCliqueSize
  rfl

/-- For every pattern `P`, `maxCliqueSize H P ≤ maxAnyCliqueSize H`. -/
theorem maxCliqueSize_le_maxAnyCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (P : Pattern r) :
    maxCliqueSize H P ≤ maxAnyCliqueSize H :=
  Finset.le_sup (Finset.mem_univ P)

/-- There exist a pattern `P` and a `P`-clique `S` in `H` attaining `maxAnyCliqueSize H`. -/
theorem exists_isPatternClique_card_eq_maxAnyCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) :
    ∃ P : Pattern r, ∃ S : Finset (Finset V),
      IsPatternClique H P S ∧ S.card = maxAnyCliqueSize H := by
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (maxCliqueSize H)
  obtain ⟨S, hS, hcard⟩ := exists_isPatternClique_card_eq_maxCliqueSize H P
  exact ⟨P, S, hS, hcard.trans hP.symm⟩

/-- Every `k ≤ maxAnyCliqueSize H` is attained by a `P`-clique in `H` for some `P`. -/
theorem exists_isPatternClique_card_eq_of_le {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) {k : ℕ} (hk : k ≤ maxAnyCliqueSize H) :
    ∃ P : Pattern r, ∃ S : Finset (Finset V), IsPatternClique H P S ∧ S.card = k := by
  obtain ⟨P, T, hT, hcard⟩ := exists_isPatternClique_card_eq_maxAnyCliqueSize H
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq (hcard ▸ hk)
  exact ⟨P, S, hT.subset hST, hScard⟩

/-- Equivalent characterization of `maxAnyCliqueSize H ≤ m`. -/
lemma maxAnyCliqueSize_le_iff {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (m : ℕ) :
    maxAnyCliqueSize H ≤ m ↔ ∀ (P : Pattern r) S, IsPatternClique H P S → S.card ≤ m := by
  simp only [maxAnyCliqueSize, Finset.sup_le_iff, Finset.mem_univ, forall_true_left,
    maxCliqueSize_le_iff]

/-- If `H` is nonempty, `1 ≤ maxAnyCliqueSize H`. -/
theorem one_le_maxAnyCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} (hne : H.edges.Nonempty) :
    1 ≤ maxAnyCliqueSize H := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Pattern r))
  exact (one_le_maxCliqueSize hne P).trans (maxCliqueSize_le_maxAnyCliqueSize H P)

/-- Restricting to a submatching cannot increase `maxAnyCliqueSize`. -/
theorem maxAnyCliqueSize_submatching_le {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) {S : Finset (Finset V)} (hS : S ⊆ H.edges) :
    maxAnyCliqueSize (H.submatching S hS) ≤ maxAnyCliqueSize H := by
  rw [maxAnyCliqueSize_le_iff]
  intro P T hT
  exact (card_le_maxCliqueSize (hT.of_submatching hS)).trans
    (maxCliqueSize_le_maxAnyCliqueSize H P)

/-- Mapping an ordered matching along an order embedding preserves `maxAnyCliqueSize`. -/
theorem maxAnyCliqueSize_map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (H : OrderedMatching r V) (φ : V ↪o W) :
    maxAnyCliqueSize (H.map φ) = maxAnyCliqueSize H := by
  apply le_antisymm
  · rw [maxAnyCliqueSize_le_iff]
    intro P S' hS'
    obtain ⟨S, hS, hcard⟩ := exists_isPatternClique_of_map hS'
    rw [← hcard]
    exact (card_le_maxCliqueSize hS).trans (maxCliqueSize_le_maxAnyCliqueSize H P)
  · rw [maxAnyCliqueSize_le_iff]
    intro P S hS
    have hcard : (S.image (fun e ↦ e.map φ.toEmbedding)).card = S.card :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.map_injective φ.toEmbedding h)
    rw [← hcard]
    exact (card_le_maxCliqueSize (hS.map φ)).trans (maxCliqueSize_le_maxAnyCliqueSize (H.map φ) P)

/-- For `0 < r` and any `n : ℕ`, there exists an ordered `r`-uniform matching on `ℤ` of size `n`. -/
theorem exists_size_eq {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ∃ H : OrderedMatching r ℤ, H.size = n := by
  classical
  let block (k : ℕ) : Finset ℤ :=
    (Finset.range r).image (fun j ↦ ((k * r + j : ℕ) : ℤ))
  have hdisj_block : ∀ {k₁ k₂ : ℕ}, k₁ ≠ k₂ → Disjoint (block k₁) (block k₂) := by
    intro k₁ k₂ hk
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases Finset.mem_image.mp hz₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨j₂, hj₂, heq⟩
    rw [Finset.mem_range] at hj₁ hj₂
    have hnat : k₁ * r + j₁ = k₂ * r + j₂ := by omega
    have hdiv : k₁ = k₂ := by
      have h1 := congr_arg (· / r) hnat
      rw [Nat.mul_comm k₁ r, Nat.mul_comm k₂ r, Nat.mul_add_div hr, Nat.mul_add_div hr,
        Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂] at h1
      exact h1
    exact hk hdiv
  have hinj_block : Function.Injective block := by
    intro k₁ k₂ heq
    by_contra hk
    have hmem : ((k₁ * r : ℕ) : ℤ) ∈ block k₁ :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr, by simp⟩
    exact Finset.disjoint_left.mp (hdisj_block hk) hmem (heq ▸ hmem)
  refine ⟨{ edges := (Finset.range n).image block, edge_card := ?_, pairwise_disjoint := ?_ }, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨k₂, _, rfl⟩
    exact hdisj_block (fun h ↦ hne (h ▸ rfl))
  · rw [size, Finset.card_image_of_injective _ hinj_block, Finset.card_range]

/-- The Ramsey function $L_r(n)$: the minimum of `maxAnyCliqueSize H` over all `r`-uniform ordered
hypergraph matchings `H` on `ℤ` with `n` edges. -/
noncomputable def ramseyMatchingNumber (r n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ H : OrderedMatching r ℤ, H.size = n ∧ maxAnyCliqueSize H = k}

/-- Every `r`-uniform ordered matching `H` of size `n` on an arbitrary linear order `V` satisfies
`ramseyMatchingNumber r n ≤ maxAnyCliqueSize H`. -/
theorem ramseyMatchingNumber_le_maxAnyCliqueSize {r n : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (hsz : H.size = n) :
    ramseyMatchingNumber r n ≤ maxAnyCliqueSize H := by
  obtain ⟨H', hH'_sz, hH'_cliques⟩ := H.exists_int_realization
  have hL : maxAnyCliqueSize H' = maxAnyCliqueSize H := by
    apply le_antisymm
    · rw [maxAnyCliqueSize_le_iff]
      intro P S' hS'
      exact (hH'_cliques P (maxAnyCliqueSize H)).mp
        (fun S hS ↦ (card_le_maxCliqueSize hS).trans (maxCliqueSize_le_maxAnyCliqueSize H P)) S' hS'
    · rw [maxAnyCliqueSize_le_iff]
      intro P S hS
      exact (hH'_cliques P (maxAnyCliqueSize H')).mpr
        (fun S' hS' ↦ (card_le_maxCliqueSize hS').trans (maxCliqueSize_le_maxAnyCliqueSize H' P)) S
        hS
  rw [← hL]
  exact Nat.sInf_le ⟨H', hH'_sz.trans hsz, rfl⟩

/-- For `0 < r` and `n : ℕ`, `ramseyMatchingNumber r n` is attained by some `r`-uniform matching on
`ℤ` of size `n`. -/
theorem exists_orderedMatching_attains_ramseyMatchingNumber {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ∃ H : OrderedMatching r ℤ, H.size = n ∧ maxAnyCliqueSize H = ramseyMatchingNumber r n := by
  obtain ⟨H₀, hsz₀⟩ := exists_size_eq hr n
  have hne : {k : ℕ | ∃ H : OrderedMatching r ℤ, H.size = n ∧ maxAnyCliqueSize H = k}.Nonempty :=
    ⟨maxAnyCliqueSize H₀, H₀, hsz₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Lower bound criterion for `ramseyMatchingNumber r n` (`0 < r`). -/
theorem le_ramseyMatchingNumber_iff {r : ℕ} (hr : 0 < r) (n m : ℕ) :
    m ≤ ramseyMatchingNumber r n ↔
      ∀ H : OrderedMatching r ℤ, H.size = n → m ≤ maxAnyCliqueSize H := by
  constructor
  · intro h H hsz
    exact h.trans (ramseyMatchingNumber_le_maxAnyCliqueSize H hsz)
  · intro h
    obtain ⟨H, hsz, hL⟩ := exists_orderedMatching_attains_ramseyMatchingNumber hr n
    rw [← hL]
    exact h H hsz

end Patterns

end OrderedMatching

-- Sanity check: a non-empty `2`-uniform ordered matching on `ℤ` satisfies `1 ≤ maxAnyCliqueSize`.
example : ∃ H : OrderedMatching 2 ℤ, H.size = 3 ∧ 1 ≤ H.maxAnyCliqueSize := by
  obtain ⟨H, hsz⟩ := OrderedMatching.exists_size_eq (r := 2) (by decide) 3
  have hne : H.edges.Nonempty :=
    Finset.card_pos.mp (by rw [← OrderedMatching.size_eq_card, hsz]; decide)
  exact ⟨H, hsz, OrderedMatching.one_le_maxAnyCliqueSize hne⟩

end PaperLib.Finset
