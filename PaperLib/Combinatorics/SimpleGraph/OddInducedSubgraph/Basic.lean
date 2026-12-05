module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Odd Graphs, Prescribed Degree Parities, and Extremal Induced Subgraph Orders

Develops the foundational graph-theoretic framework for odd induced subgraphs and induced subgraphs
with prescribed vertex-degree parities on canonical `SimpleGraph` carriers:

1. **Odd graphs (`PaperLib.SimpleGraph.IsOddGraph`)**: graphs in which every vertex has odd degree
   `Odd (G.neighborSet v).ncard`, absence of isolated vertices, isomorphism invariance, and even
   vertex-set cardinality on finite vertex types via the handshaking lemma.
2. **Subset degree (`PaperLib.SimpleGraph.subsetDegree`)**: $d_S(v) = |N_G(v) \cap S|$ defined
   without decidability assumptions via `Set.ncard`, together with bridges to `Finset.filter`,
   `SimpleGraph.neighborFinset`, `SimpleGraph.degree`, induced subgraphs `G.induce`, graph
   complements, disjoint sums, and graph isomorphisms.
3. **Prescribed parity admissibility and odd induced sets
   (`PaperLib.SimpleGraph.IsParityAdmissible`, `PaperLib.SimpleGraph.IsOddInducedSet`)**: for a
   binary parity labeling $\ell : V \to \mathrm{Fin}\,2$, $\ell$-admissibility requires
   $d_S(v) \equiv \ell(v) \pmod{2}$ for all $v \in S$, specializing at the all-one labeling
   $\mathbf{1}$ to odd induced vertex subsets $S$ (whose induced subgraphs $G[S]$ are odd graphs
   of even order).
4. **Finite admissible collections and extremal parameters
   (`PaperLib.SimpleGraph.parityAdmissibleFinset`, `PaperLib.SimpleGraph.oddInducedFinset`,
   `PaperLib.SimpleGraph.maxParityAdmissibleOrder`, `PaperLib.SimpleGraph.maxOddInducedOrder`,
   `PaperLib.SimpleGraph.minParityAdmissibleOrder`)**: the finite family $\mathcal{A}_\ell(G)$ and
   the extremal orders $h_\ell(G)$, $f_{\mathrm{o}}(G) = h_{\mathbf{1}}(G)$, and
   $f_{\mathrm{oe}}(G) = \min_\ell h_\ell(G)$, including isomorphism invariance and exact
   additivity (hence superadditivity) over disjoint graph sums $G \oplus_g H$.
5. **Concrete sharpness witnesses**: edgeless and complete graphs, $f_{\mathrm{oe}}(K_2) = 1$, and
   Caro's $7$-vertex witness $\overline{C_7}$ (`(cycleGraph 7)ᶜ`), which has no isolated vertices
   and satisfies $f_{\mathrm{o}}(\overline{C_7}) = 2$.

## Main declarations

- **Odd graphs**: `PaperLib.SimpleGraph.IsOddGraph`, `PaperLib.SimpleGraph.isOddGraph_iff_degree`,
  `PaperLib.SimpleGraph.IsOddGraph.not_isIsolated`, `PaperLib.SimpleGraph.not_isOddGraph_bot`,
  `PaperLib.SimpleGraph.Iso.isOddGraph_iff`, `PaperLib.SimpleGraph.IsOddGraph.even_card`.
- **Subset degree**: `PaperLib.SimpleGraph.subsetDegree`,
  `PaperLib.SimpleGraph.subsetDegree_eq_card_filter`,
  `PaperLib.SimpleGraph.subsetDegree_eq_card_neighborFinset_inter`,
  `PaperLib.SimpleGraph.subsetDegree_induce`,
  `PaperLib.SimpleGraph.subsetDegree_add_subsetDegree_compl_of_mem`,
  `PaperLib.SimpleGraph.Iso.subsetDegree_map`.
- **Parity admissibility & odd induced sets**: `PaperLib.SimpleGraph.IsParityAdmissible`,
  `PaperLib.SimpleGraph.IsOddInducedSet`, `PaperLib.SimpleGraph.isParityAdmissible_one_iff`,
  `PaperLib.SimpleGraph.isOddInducedSet_iff_isOddGraph_induce`,
  `PaperLib.SimpleGraph.IsOddInducedSet.even_card`,
  `PaperLib.SimpleGraph.exists_isOddInducedSet_card_two_of_adj`.
- **Extremal parameters & disjoint sums**: `PaperLib.SimpleGraph.parityAdmissibleFinset`,
  `PaperLib.SimpleGraph.oddInducedFinset`, `PaperLib.SimpleGraph.maxParityAdmissibleOrder`,
  `PaperLib.SimpleGraph.maxOddInducedOrder`, `PaperLib.SimpleGraph.minParityAdmissibleOrder`,
  `PaperLib.SimpleGraph.even_maxOddInducedOrder`,
  `PaperLib.SimpleGraph.minParityAdmissibleOrder_le_maxOddInducedOrder`,
  `PaperLib.SimpleGraph.maxParityAdmissibleOrder_sum`,
  `PaperLib.SimpleGraph.maxOddInducedOrder_sum`,
  `PaperLib.SimpleGraph.minParityAdmissibleOrder_sum`,
  `PaperLib.SimpleGraph.add_minParityAdmissibleOrder_le_sum`.
- **Benchmark witnesses**: `PaperLib.SimpleGraph.maxOddInducedOrder_bot`,
  `PaperLib.SimpleGraph.minParityAdmissibleOrder_bot`,
  `PaperLib.SimpleGraph.maxOddInducedOrder_top`,
  `PaperLib.SimpleGraph.minParityAdmissibleOrder_top_fin_two`,
  `PaperLib.SimpleGraph.not_isIsolated_compl_cycleGraph_seven`,
  `PaperLib.SimpleGraph.maxOddInducedOrder_compl_cycleGraph_seven`.

## References

- A. Amahashi, *On factors with all degrees odd*, Graphs and Combinatorics 1 (1985), 111–114.
- A. D. Scott, *Large induced subgraphs with all degrees odd*, Combinatorics, Probability and
  Computing 1 (1992), 335–349.
- Y. Caro, *On induced subgraphs with odd degrees*, Discrete Mathematics 132 (1994), 23–28.
- A. D. Scott, *On induced subgraphs with all degrees odd*, Graphs and Combinatorics 17 (2001),
  539–553.
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Odd Graphs -/

section OddGraphs

variable {V W : Type*}

/-- A simple graph `G` is an **odd graph** if every vertex `v` has an odd (and hence finite) number
of neighbors `(G.neighborSet v).ncard`. -/
@[expose] def IsOddGraph (G : SimpleGraph V) : Prop :=
  ∀ v : V, Odd (G.neighborSet v).ncard

/-- Definitional expansion of `PaperLib.SimpleGraph.IsOddGraph`. -/
theorem isOddGraph_def (G : SimpleGraph V) :
    IsOddGraph G = ∀ v : V, Odd (G.neighborSet v).ncard := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsOddGraph` via `Set.ncard` of every neighbor set. -/
@[grind =]
theorem isOddGraph_iff {G : SimpleGraph V} :
    IsOddGraph G ↔ ∀ v : V, Odd (G.neighborSet v).ncard := Iff.rfl

private lemma ncard_neighborSet_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (G.neighborSet v).ncard = G.degree v :=
  (congrArg Set.ncard (G.coe_neighborFinset v).symm).trans
    (Set.ncard_coe_finset (G.neighborFinset v))

/-- On a finite vertex type with decidable adjacency, `G` is an odd graph if and only if every
vertex has odd `G.degree`. -/
theorem isOddGraph_iff_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsOddGraph G ↔ ∀ v : V, Odd (G.degree v) := by
  simp_rw [isOddGraph_iff, ncard_neighborSet_eq_degree G]

/-- No vertex of an odd graph is isolated. -/
theorem IsOddGraph.not_isIsolated {G : SimpleGraph V} (hG : IsOddGraph G) {v : V} :
    ¬ G.IsIsolated v := fun hv ↦ by
  have hodd := hG v
  rw [hv.neighborSet_eq_empty, Set.ncard_empty] at hodd
  exact Nat.not_odd_zero hodd

/-- On a nonempty vertex type, the edgeless graph `⊥` is not an odd graph. -/
theorem not_isOddGraph_bot [Nonempty V] : ¬ IsOddGraph (⊥ : SimpleGraph V) := fun h ↦
  let ⟨v⟩ := ‹Nonempty V›
  h.not_isIsolated (v := v) fun _ hadj ↦ hadj

private lemma iso_image_neighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    e '' G.neighborSet v = H.neighborSet (e v) := by
  ext w
  simp only [Set.mem_image, mem_neighborSet]
  refine ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ e.map_adj_iff.mpr hu,
    fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  have hvw : G.Adj (e.symm (e v)) (e.symm w) := e.symm.map_adj_iff.mpr hw
  rwa [e.symm_apply_apply] at hvw

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsOddGraph`. -/
theorem Iso.isOddGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsOddGraph G ↔ IsOddGraph H := by
  refine ⟨fun hG w ↦ ?_, fun hH v ↦ ?_⟩
  · rw [← e.apply_symm_apply w, ← iso_image_neighborSet e (e.symm w),
      Set.ncard_image_of_injective _ e.injective]
    exact hG (e.symm w)
  · rw [← Set.ncard_image_of_injective _ e.injective, iso_image_neighborSet e v]
    exact hH (e v)

/-- By the handshaking lemma, every finite odd graph has an even number of vertices. -/
theorem IsOddGraph.even_card [Fintype V] {G : SimpleGraph V} (hG : IsOddGraph G) :
    Even (Fintype.card V) := by
  classical
  have h := G.even_card_odd_degree_vertices
  have hfilt : Finset.univ.filter (fun v : V ↦ Odd (G.degree v)) = Finset.univ :=
    Finset.filter_true_of_mem fun v _ ↦ isOddGraph_iff_degree.mp hG v
  rwa [hfilt, Finset.card_univ] at h

end OddGraphs

/-! ### 2. Subset Degree $d_S(v) = |N_G(v) \cap S|$ -/

section SubsetDegree

variable {V W : Type*}

/-- The **subset degree** $d_S(v) = |N_G(v) \cap S|$ of a vertex `v` with respect to a finite
vertex subset `S` in `G`. -/
noncomputable def subsetDegree (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  (G.neighborSet v ∩ (S : Set V)).ncard

/-- Definitional expansion of `PaperLib.SimpleGraph.subsetDegree`. -/
theorem subsetDegree_def (G : SimpleGraph V) (S : Finset V) (v : V) :
    subsetDegree G S v = (G.neighborSet v ∩ (S : Set V)).ncard := by rfl

/-- The subset degree of any vertex in the empty finset is `0`. -/
@[simp, grind =]
theorem subsetDegree_empty (G : SimpleGraph V) (v : V) : subsetDegree G ∅ v = 0 := by
  simp [subsetDegree]

/-- On a finite vertex type, the subset degree in `Finset.univ` equals `(G.neighborSet v).ncard`. -/
theorem subsetDegree_univ [Fintype V] (G : SimpleGraph V) (v : V) :
    subsetDegree G Finset.univ v = (G.neighborSet v).ncard := by
  simp [subsetDegree]

/-- On a finite vertex type with decidable adjacency, the subset degree in `Finset.univ` equals
`G.degree v`. -/
theorem subsetDegree_univ_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    subsetDegree G Finset.univ v = G.degree v := by
  rw [subsetDegree_univ G v, ncard_neighborSet_eq_degree G v]

/-- With decidable adjacency, `G.subsetDegree S v` equals `(S.filter (G.Adj v)).card`. -/
theorem subsetDegree_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : V) : subsetDegree G S v = (S.filter (G.Adj v)).card := by
  have hset : ((S.filter (G.Adj v) : Finset V) : Set V) = G.neighborSet v ∩ (S : Set V) := by
    ext u
    simp [and_comm]
  rw [subsetDegree, ← hset, Set.ncard_coe_finset]

/-- On a finite vertex type with decidable vertex equality and decidable adjacency,
`G.subsetDegree S v` equals `(G.neighborFinset v ∩ S).card`. -/
theorem subsetDegree_eq_card_neighborFinset_inter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : V) :
    subsetDegree G S v = (G.neighborFinset v ∩ S).card := by
  have hset : ((G.neighborFinset v ∩ S : Finset V) : Set V) = G.neighborSet v ∩ (S : Set V) := by
    rw [Finset.coe_inter, G.coe_neighborFinset v]
  exact (congrArg Set.ncard hset.symm).trans (Set.ncard_coe_finset _)

/-- The subset degree of `v` in `S` never exceeds `S.card`. -/
theorem subsetDegree_le_card (G : SimpleGraph V) (S : Finset V) (v : V) :
    subsetDegree G S v ≤ S.card := by
  classical
  rw [subsetDegree_eq_card_filter G]
  exact Finset.card_filter_le S (G.Adj v)

/-- If `v` is adjacent to `u`, then `G.subsetDegree {u} v = 1`. -/
theorem subsetDegree_singleton_of_adj {G : SimpleGraph V} {v u : V} (h : G.Adj v u) :
    subsetDegree G {u} v = 1 := by
  rw [subsetDegree, Finset.coe_singleton,
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h), Set.ncard_singleton]

/-- If `v` is not adjacent to `u`, then `G.subsetDegree {u} v = 0`. -/
theorem subsetDegree_singleton_of_not_adj {G : SimpleGraph V} {v u : V} (h : ¬ G.Adj v u) :
    subsetDegree G {u} v = 0 := by
  have hemp : G.neighborSet v ∩ ({u} : Set V) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦
      h (Set.mem_singleton_iff.mp hx2 ▸ hx1)
  rw [subsetDegree, Finset.coe_singleton, hemp, Set.ncard_empty]

/-- In the edgeless graph `⊥`, every subset degree is `0`. -/
@[simp, grind =]
theorem subsetDegree_bot (S : Finset V) (v : V) :
    subsetDegree (⊥ : SimpleGraph V) S v = 0 := by
  simp [subsetDegree]

/-- For every vertex `v ∈ S`, its subset degrees in `G` and in the complement `Gᶜ` satisfy
`G.subsetDegree S v + Gᶜ.subsetDegree S v + 1 = S.card`. -/
theorem subsetDegree_add_subsetDegree_compl_of_mem (G : SimpleGraph V) {S : Finset V} {v : V}
    (hv : v ∈ S) : subsetDegree G S v + subsetDegree Gᶜ S v + 1 = S.card := by
  classical
  rw [subsetDegree_eq_card_filter G, subsetDegree_eq_card_filter Gᶜ]
  have h1 : S.filter (G.Adj v) = (S.erase v).filter (G.Adj v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
    exact ⟨fun ⟨hu, hadj⟩ ↦ ⟨⟨hadj.ne.symm, hu⟩, hadj⟩, fun ⟨⟨_, hu⟩, hadj⟩ ↦ ⟨hu, hadj⟩⟩
  have h2 : S.filter (Gᶜ.Adj v) = (S.erase v).filter (fun u ↦ ¬ G.Adj v u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, compl_adj, ne_eq]
    exact ⟨fun ⟨hu, hne, hna⟩ ↦ ⟨⟨Ne.symm hne, hu⟩, hna⟩,
      fun ⟨⟨hne, hu⟩, hna⟩ ↦ ⟨hu, Ne.symm hne, hna⟩⟩
  rw [h1, h2, Finset.card_filter_add_card_filter_not, Finset.card_erase_add_one hv]

/-- In the complete graph `⊤`, every vertex `v ∈ S` has subset degree `S.card - 1`. -/
theorem subsetDegree_top_of_mem {S : Finset V} {v : V} (hv : v ∈ S) :
    subsetDegree (⊤ : SimpleGraph V) S v = S.card - 1 := by
  have h := subsetDegree_add_subsetDegree_compl_of_mem (⊥ : SimpleGraph V) hv
  rw [compl_bot, subsetDegree_bot, zero_add] at h
  omega

/-- The neighbor-set cardinality of `v : (S : Set V)` in the induced subgraph `G.induce (S : Set V)`
equals `G.subsetDegree S v.1`. -/
theorem subsetDegree_induce (G : SimpleGraph V) (S : Finset V) (v : (S : Set V)) :
    ((G.induce (S : Set V)).neighborSet v).ncard = subsetDegree G S v.1 := by
  have himg : Subtype.val '' (G.induce (S : Set V)).neighborSet v =
      G.neighborSet v.1 ∩ (S : Set V) := by
    ext u
    simp only [Set.mem_image, mem_neighborSet, induce_adj, Set.mem_inter_iff, Finset.mem_coe,
      Subtype.exists]
    exact ⟨fun ⟨w, hw, hadj, hwu⟩ ↦ hwu ▸ ⟨hadj, hw⟩, fun ⟨hadj, hu⟩ ↦ ⟨u, hu, hadj, rfl⟩⟩
  rw [subsetDegree, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.subsetDegree` under `Finset.map`. -/
theorem Iso.subsetDegree_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V)
    (v : V) : subsetDegree H (S.map e.toEquiv.toEmbedding) (e v) = subsetDegree G S v := by
  have himg : e '' (G.neighborSet v ∩ (S : Set V)) =
      H.neighborSet (e v) ∩ ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
    ext w
    simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet, Finset.mem_coe, Finset.mem_map,
      Equiv.toEmbedding_apply]
    refine ⟨fun ⟨u, ⟨hadj, hu⟩, hwu⟩ ↦ hwu ▸ ⟨e.map_adj_iff.mpr hadj, u, hu, rfl⟩, ?_⟩
    rintro ⟨hadj, u, hu, rfl⟩
    exact ⟨u, ⟨e.map_adj_iff.mp hadj, hu⟩, rfl⟩
  rw [subsetDegree, subsetDegree, ← himg, Set.ncard_image_of_injective _ e.injective]

end SubsetDegree

/-! ### 3. Prescribed Parity Admissibility and Odd Induced Sets -/

section ParityAdmissible

variable {V W : Type*}

/-- For a binary labeling `ℓ : V → Fin 2`, a finite vertex subset `S` is **parity-admissible**
($\ell$-admissible) in `G` if `G.subsetDegree S v ≡ (ℓ v).val [MOD 2]` for every `v ∈ S`. -/
@[expose] def IsParityAdmissible (G : SimpleGraph V) (ℓ : V → Fin 2) (S : Finset V) : Prop :=
  ∀ v ∈ S, subsetDegree G S v ≡ (ℓ v).val [MOD 2]

/-- Definitional expansion of `PaperLib.SimpleGraph.IsParityAdmissible`. -/
theorem isParityAdmissible_def (G : SimpleGraph V) (ℓ : V → Fin 2) (S : Finset V) :
    IsParityAdmissible G ℓ S = ∀ v ∈ S, subsetDegree G S v ≡ (ℓ v).val [MOD 2] := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsParityAdmissible`. -/
@[grind =]
theorem isParityAdmissible_iff {G : SimpleGraph V} {ℓ : V → Fin 2} {S : Finset V} :
    IsParityAdmissible G ℓ S ↔ ∀ v ∈ S, subsetDegree G S v ≡ (ℓ v).val [MOD 2] := Iff.rfl

/-- The empty vertex set is parity-admissible for every labeling `ℓ`. -/
@[simp, grind .]
theorem isParityAdmissible_empty (G : SimpleGraph V) (ℓ : V → Fin 2) :
    IsParityAdmissible G ℓ ∅ := fun _ hv ↦ absurd hv (Finset.notMem_empty _)

/-- Modulo-`2` remainder characterization of `PaperLib.SimpleGraph.IsParityAdmissible`. -/
theorem isParityAdmissible_iff_mod_two {G : SimpleGraph V} {ℓ : V → Fin 2} {S : Finset V} :
    IsParityAdmissible G ℓ S ↔ ∀ v ∈ S, subsetDegree G S v % 2 = (ℓ v).val := by
  refine forall₂_congr fun v _ ↦ ?_
  rw [Nat.ModEq, Nat.mod_eq_of_lt (ℓ v).isLt]

/-- Graph isomorphisms transport `PaperLib.SimpleGraph.IsParityAdmissible` along `Finset.map` and
precomposition of the parity labeling. -/
theorem Iso.isParityAdmissible_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {ℓ : W → Fin 2} {S : Finset V} :
    IsParityAdmissible H ℓ (S.map e.toEquiv.toEmbedding) ↔ IsParityAdmissible G (ℓ ∘ e) S := by
  simp only [isParityAdmissible_iff, Finset.mem_map, Equiv.toEmbedding_apply, Function.comp_apply]
  refine ⟨fun h v hv ↦ ?_, fun h w ⟨v, hv, hvw⟩ ↦ ?_⟩
  · simpa [Iso.subsetDegree_map e S v] using h (e v) ⟨v, hv, rfl⟩
  · subst hvw
    simpa [Iso.subsetDegree_map e S v] using h v hv

/-- A finite vertex subset `S` is an **odd induced set** of `G` if every vertex `v ∈ S` has odd
subset degree `G.subsetDegree S v`. -/
@[expose] def IsOddInducedSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, Odd (subsetDegree G S v)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsOddInducedSet`. -/
theorem isOddInducedSet_def (G : SimpleGraph V) (S : Finset V) :
    IsOddInducedSet G S = ∀ v ∈ S, Odd (subsetDegree G S v) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsOddInducedSet`. -/
@[grind =]
theorem isOddInducedSet_iff {G : SimpleGraph V} {S : Finset V} :
    IsOddInducedSet G S ↔ ∀ v ∈ S, Odd (subsetDegree G S v) := Iff.rfl

/-- The empty vertex set is an odd induced set in every graph `G`. -/
@[simp, grind .]
theorem isOddInducedSet_empty (G : SimpleGraph V) : IsOddInducedSet G ∅ :=
  fun _ hv ↦ absurd hv (Finset.notMem_empty _)

/-- Parity admissibility for the all-one labeling `1 : V → Fin 2` is equivalent to
`PaperLib.SimpleGraph.IsOddInducedSet`. -/
@[simp, grind =]
theorem isParityAdmissible_one_iff {G : SimpleGraph V} {S : Finset V} :
    IsParityAdmissible G 1 S ↔ IsOddInducedSet G S := by
  rw [isParityAdmissible_iff_mod_two, isOddInducedSet_iff]
  exact forall₂_congr fun _ _ ↦ Nat.odd_iff.symm

/-- A finite vertex subset `S` is an odd induced set of `G` if and only if the induced subgraph
`G.induce (S : Set V)` is an odd graph. -/
theorem isOddInducedSet_iff_isOddGraph_induce {G : SimpleGraph V} {S : Finset V} :
    IsOddInducedSet G S ↔ IsOddGraph (G.induce (S : Set V)) := by
  rw [isOddInducedSet_iff, isOddGraph_iff, Subtype.forall]
  refine forall₂_congr fun v hv ↦ ?_
  rw [subsetDegree_induce G S ⟨v, hv⟩]

/-- Every odd induced set `S` has even cardinality. -/
theorem IsOddInducedSet.even_card {G : SimpleGraph V} {S : Finset V} (hS : IsOddInducedSet G S) :
    Even S.card := by
  have hodd : IsOddGraph (G.induce (S : Set V)) := isOddInducedSet_iff_isOddGraph_induce.mp hS
  have hev : Even (Fintype.card (S : Set V)) := hodd.even_card
  have hcard : Fintype.card (S : Set V) = S.card :=
    (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)).trans
      (Fintype.card_coe S)
  rwa [hcard] at hev

/-- Any edge `G.Adj u v` yields a `2`-element odd induced subset `{u, v}` of `G`. -/
theorem exists_isOddInducedSet_card_two_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    ∃ S : Finset V, IsOddInducedSet G S ∧ S.card = 2 := by
  classical
  refine ⟨{u, v}, fun w hw ↦ ?_, Finset.card_pair h.ne⟩
  rcases Finset.mem_insert.mp hw with hwu | hw'
  · subst hwu
    have heq : ({w, v} : Finset V).filter (G.Adj w) = {v} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hx, hadj⟩ ↦ hx.resolve_left hadj.ne.symm, ?_⟩
      rintro rfl
      exact ⟨Or.inr rfl, h⟩
    rw [subsetDegree_eq_card_filter G, heq, Finset.card_singleton]
    exact odd_one
  · rw [Finset.mem_singleton.mp hw']
    have heq : ({u, v} : Finset V).filter (G.Adj v) = {u} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hx, hadj⟩ ↦ hx.resolve_right hadj.ne.symm, ?_⟩
      rintro rfl
      exact ⟨Or.inl rfl, h.symm⟩
    rw [subsetDegree_eq_card_filter G, heq, Finset.card_singleton]
    exact odd_one

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsOddInducedSet` along `Finset.map`. -/
theorem Iso.isOddInducedSet_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Finset V} :
    IsOddInducedSet H (S.map e.toEquiv.toEmbedding) ↔ IsOddInducedSet G S := by
  rw [← isParityAdmissible_one_iff, ← isParityAdmissible_one_iff]
  exact Iso.isParityAdmissible_map_iff e

end ParityAdmissible

/-! ### 4. Finite Collections, Extremal Parameters, and Disjoint Graph Sums -/

section ExtremalParameters

variable {V W : Type*} [Fintype V]

/-- The finite collection $\mathcal{A}_\ell(G)$ of all `ℓ`-admissible vertex subsets of a finite
simple graph `G`. -/
noncomputable def parityAdmissibleFinset (G : SimpleGraph V) (ℓ : V → Fin 2) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter (IsParityAdmissible G ℓ)

/-- Definitional expansion of `PaperLib.SimpleGraph.parityAdmissibleFinset`. -/
theorem parityAdmissibleFinset_def (G : SimpleGraph V) (ℓ : V → Fin 2) :
    parityAdmissibleFinset G ℓ =
      @Finset.filter (Finset V) (IsParityAdmissible G ℓ) (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership in `G.parityAdmissibleFinset ℓ` is equivalent to `G.IsParityAdmissible ℓ S`. -/
@[simp, grind =]
theorem mem_parityAdmissibleFinset {G : SimpleGraph V} {ℓ : V → Fin 2} {S : Finset V} :
    S ∈ parityAdmissibleFinset G ℓ ↔ IsParityAdmissible G ℓ S := by
  simp [parityAdmissibleFinset_def]

/-- The empty finset belongs to `G.parityAdmissibleFinset ℓ`. -/
theorem empty_mem_parityAdmissibleFinset (G : SimpleGraph V) (ℓ : V → Fin 2) :
    ∅ ∈ parityAdmissibleFinset G ℓ :=
  mem_parityAdmissibleFinset.mpr (isParityAdmissible_empty G ℓ)

/-- The collection `G.parityAdmissibleFinset ℓ` is always nonempty. -/
theorem parityAdmissibleFinset_nonempty (G : SimpleGraph V) (ℓ : V → Fin 2) :
    (parityAdmissibleFinset G ℓ).Nonempty :=
  ⟨∅, empty_mem_parityAdmissibleFinset G ℓ⟩

/-- The finite collection $\mathcal{A}_{\mathbf{1}}(G)$ of all odd induced vertex subsets of a
finite simple graph `G`. -/
noncomputable def oddInducedFinset (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (IsOddInducedSet G)

/-- Definitional expansion of `PaperLib.SimpleGraph.oddInducedFinset`. -/
theorem oddInducedFinset_def (G : SimpleGraph V) :
    oddInducedFinset G =
      @Finset.filter (Finset V) (IsOddInducedSet G) (Classical.decPred _) Finset.univ := by rfl

/-- Membership in `G.oddInducedFinset` is equivalent to `G.IsOddInducedSet S`. -/
@[simp, grind =]
theorem mem_oddInducedFinset {G : SimpleGraph V} {S : Finset V} :
    S ∈ oddInducedFinset G ↔ IsOddInducedSet G S := by
  simp [oddInducedFinset_def]

/-- At the all-one labeling `1`, `G.parityAdmissibleFinset 1` coincides with
`G.oddInducedFinset`. -/
@[simp, grind =]
theorem parityAdmissibleFinset_one (G : SimpleGraph V) :
    parityAdmissibleFinset G 1 = oddInducedFinset G := by
  ext S
  simp

/-- The collection `G.oddInducedFinset` is always nonempty. -/
theorem oddInducedFinset_nonempty (G : SimpleGraph V) : (oddInducedFinset G).Nonempty := by
  rw [← parityAdmissibleFinset_one G]
  exact parityAdmissibleFinset_nonempty G 1

/-- The maximum order $h_\ell(G) = \max \{|S| : S \in \mathcal{A}_\ell(G)\}$ of an `ℓ`-admissible
subset of `G`. -/
noncomputable def maxParityAdmissibleOrder (G : SimpleGraph V) (ℓ : V → Fin 2) : ℕ :=
  ((parityAdmissibleFinset G ℓ).image Finset.card).max'
    ((parityAdmissibleFinset_nonempty G ℓ).image Finset.card)

/-- Definitional expansion of `PaperLib.SimpleGraph.maxParityAdmissibleOrder`. -/
theorem maxParityAdmissibleOrder_def (G : SimpleGraph V) (ℓ : V → Fin 2) :
    maxParityAdmissibleOrder G ℓ =
      ((parityAdmissibleFinset G ℓ).image Finset.card).max'
        ((parityAdmissibleFinset_nonempty G ℓ).image Finset.card) := by rfl

/-- Every `ℓ`-admissible subset `S` of `G` has cardinality at most
`G.maxParityAdmissibleOrder ℓ`. -/
theorem IsParityAdmissible.card_le_maxParityAdmissibleOrder {G : SimpleGraph V} {ℓ : V → Fin 2}
    {S : Finset V} (hS : IsParityAdmissible G ℓ S) :
    S.card ≤ maxParityAdmissibleOrder G ℓ :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem Finset.card (mem_parityAdmissibleFinset.mpr hS))

/-- There exists an `ℓ`-admissible subset `S` attaining `S.card = G.maxParityAdmissibleOrder ℓ`. -/
theorem exists_isParityAdmissible_card_eq_maxParityAdmissibleOrder (G : SimpleGraph V)
    (ℓ : V → Fin 2) :
    ∃ S : Finset V, IsParityAdmissible G ℓ S ∧ S.card = maxParityAdmissibleOrder G ℓ := by
  obtain ⟨S, hS, hcard⟩ := Finset.mem_image.mp <|
    Finset.max'_mem ((parityAdmissibleFinset G ℓ).image Finset.card)
      ((parityAdmissibleFinset_nonempty G ℓ).image Finset.card)
  exact ⟨S, mem_parityAdmissibleFinset.mp hS, hcard⟩

/-- Upper-bound characterization for `PaperLib.SimpleGraph.maxParityAdmissibleOrder`. -/
theorem maxParityAdmissibleOrder_le_iff {G : SimpleGraph V} {ℓ : V → Fin 2} {k : ℕ} :
    maxParityAdmissibleOrder G ℓ ≤ k ↔ ∀ S : Finset V, IsParityAdmissible G ℓ S → S.card ≤ k :=
  ⟨fun hk _ hS ↦ hS.card_le_maxParityAdmissibleOrder.trans hk, fun h ↦ by
    obtain ⟨S, hS, hcard⟩ := exists_isParityAdmissible_card_eq_maxParityAdmissibleOrder G ℓ
    exact hcard ▸ h S hS⟩

/-- For every parity labeling `ℓ`, `G.maxParityAdmissibleOrder ℓ ≤ Fintype.card V`. -/
theorem maxParityAdmissibleOrder_le_card (G : SimpleGraph V) (ℓ : V → Fin 2) :
    maxParityAdmissibleOrder G ℓ ≤ Fintype.card V :=
  maxParityAdmissibleOrder_le_iff.mpr fun S _ ↦ S.card_le_univ

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.maxParityAdmissibleOrder` under
precomposition of the parity labeling. -/
theorem Iso.maxParityAdmissibleOrder_comp [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ℓ : W → Fin 2) :
    maxParityAdmissibleOrder G (ℓ ∘ e) = maxParityAdmissibleOrder H ℓ := by
  refine le_antisymm (maxParityAdmissibleOrder_le_iff.mpr fun S hS ↦ ?_)
    (maxParityAdmissibleOrder_le_iff.mpr fun T hT ↦ ?_)
  · rw [← Finset.card_map e.toEquiv.toEmbedding]
    exact ((Iso.isParityAdmissible_map_iff e).mpr hS).card_le_maxParityAdmissibleOrder
  · rw [← Finset.card_map e.symm.toEquiv.toEmbedding]
    have heq : (ℓ ∘ ⇑e) ∘ ⇑e.symm = ℓ := by ext w; simp
    have hT' : IsParityAdmissible G (ℓ ∘ ⇑e) (T.map e.symm.toEquiv.toEmbedding) :=
      (Iso.isParityAdmissible_map_iff e.symm).mpr (heq.symm ▸ hT)
    exact hT'.card_le_maxParityAdmissibleOrder

/-- The maximum order $f_{\mathrm{o}}(G) = \max \{|S| : S \in \mathcal{A}_{\mathbf{1}}(G)\}$ of an
odd induced subgraph of `G`. -/
noncomputable def maxOddInducedOrder (G : SimpleGraph V) : ℕ :=
  ((oddInducedFinset G).image Finset.card).max' ((oddInducedFinset_nonempty G).image Finset.card)

/-- Definitional expansion of `PaperLib.SimpleGraph.maxOddInducedOrder`. -/
theorem maxOddInducedOrder_def (G : SimpleGraph V) :
    maxOddInducedOrder G =
      ((oddInducedFinset G).image Finset.card).max'
        ((oddInducedFinset_nonempty G).image Finset.card) := by rfl

/-- At the all-one labeling `1`, $h_{\mathbf{1}}(G) = f_{\mathrm{o}}(G)$. -/
@[simp, grind =]
theorem maxParityAdmissibleOrder_one (G : SimpleGraph V) :
    maxParityAdmissibleOrder G 1 = maxOddInducedOrder G := by
  simp [maxParityAdmissibleOrder, maxOddInducedOrder]

/-- Every odd induced set `S` of `G` has cardinality at most `G.maxOddInducedOrder`. -/
theorem IsOddInducedSet.card_le_maxOddInducedOrder {G : SimpleGraph V} {S : Finset V}
    (hS : IsOddInducedSet G S) : S.card ≤ maxOddInducedOrder G :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem Finset.card (mem_oddInducedFinset.mpr hS))

/-- There exists an odd induced set `S` attaining `S.card = G.maxOddInducedOrder`. -/
theorem exists_isOddInducedSet_card_eq_maxOddInducedOrder (G : SimpleGraph V) :
    ∃ S : Finset V, IsOddInducedSet G S ∧ S.card = maxOddInducedOrder G := by
  obtain ⟨S, hS, hcard⟩ := Finset.mem_image.mp <|
    Finset.max'_mem ((oddInducedFinset G).image Finset.card)
      ((oddInducedFinset_nonempty G).image Finset.card)
  exact ⟨S, mem_oddInducedFinset.mp hS, hcard⟩

/-- Upper-bound characterization for `PaperLib.SimpleGraph.maxOddInducedOrder`. -/
theorem maxOddInducedOrder_le_iff {G : SimpleGraph V} {k : ℕ} :
    maxOddInducedOrder G ≤ k ↔ ∀ S : Finset V, IsOddInducedSet G S → S.card ≤ k :=
  ⟨fun hk _ hS ↦ hS.card_le_maxOddInducedOrder.trans hk, fun h ↦ by
    obtain ⟨S, hS, hcard⟩ := exists_isOddInducedSet_card_eq_maxOddInducedOrder G
    exact hcard ▸ h S hS⟩

/-- For every finite simple graph `G`, `G.maxOddInducedOrder` is even. -/
theorem even_maxOddInducedOrder (G : SimpleGraph V) : Even (maxOddInducedOrder G) := by
  obtain ⟨S, hS, hcard⟩ := exists_isOddInducedSet_card_eq_maxOddInducedOrder G
  exact hcard ▸ hS.even_card

/-- For every finite simple graph `G`, `G.maxOddInducedOrder ≤ Fintype.card V`. -/
theorem maxOddInducedOrder_le_card (G : SimpleGraph V) :
    maxOddInducedOrder G ≤ Fintype.card V :=
  maxOddInducedOrder_le_iff.mpr fun S _ ↦ S.card_le_univ

/-- Every finite simple graph possessing at least one edge `G.Adj u v` satisfies
`2 ≤ G.maxOddInducedOrder`. -/
theorem two_le_maxOddInducedOrder_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    2 ≤ maxOddInducedOrder G := by
  obtain ⟨S, hS, hcard⟩ := exists_isOddInducedSet_card_two_of_adj h
  exact hcard ▸ hS.card_le_maxOddInducedOrder

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.maxOddInducedOrder`. -/
theorem Iso.maxOddInducedOrder_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : maxOddInducedOrder G = maxOddInducedOrder H := by
  rw [← maxParityAdmissibleOrder_one G, ← maxParityAdmissibleOrder_one H,
    ← Iso.maxParityAdmissibleOrder_comp e 1]
  rfl

/-- The worst-case prescribed-parity induced subgraph order
$f_{\mathrm{oe}}(G) = \min_{\ell : V \to \mathrm{Fin}\,2} h_\ell(G)$. -/
noncomputable def minParityAdmissibleOrder (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.image (maxParityAdmissibleOrder G)).min'
    (Finset.univ_nonempty.image (maxParityAdmissibleOrder G))

/-- Definitional expansion of `PaperLib.SimpleGraph.minParityAdmissibleOrder`. -/
theorem minParityAdmissibleOrder_def (G : SimpleGraph V) :
    minParityAdmissibleOrder G =
      (@Finset.univ (V → Fin 2) (@Pi.instFintype V (fun _ ↦ Fin 2) (Classical.decEq V) _ _)
        |>.image (maxParityAdmissibleOrder G)).min'
        ((@Finset.univ_nonempty (V → Fin 2)
          (@Pi.instFintype V (fun _ ↦ Fin 2) (Classical.decEq V) _ _) _).image
          (maxParityAdmissibleOrder G)) := by rfl

/-- For every parity labeling `ℓ`, `G.minParityAdmissibleOrder ≤ G.maxParityAdmissibleOrder ℓ`. -/
theorem minParityAdmissibleOrder_le_maxParityAdmissibleOrder (G : SimpleGraph V)
    (ℓ : V → Fin 2) : minParityAdmissibleOrder G ≤ maxParityAdmissibleOrder G ℓ := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ))

/-- There exists a parity labeling `ℓ` attaining
`G.maxParityAdmissibleOrder ℓ = G.minParityAdmissibleOrder`. -/
theorem exists_maxParityAdmissibleOrder_eq_minParityAdmissibleOrder (G : SimpleGraph V) :
    ∃ ℓ : V → Fin 2, maxParityAdmissibleOrder G ℓ = minParityAdmissibleOrder G := by
  classical
  obtain ⟨ℓ, _, hℓ⟩ := Finset.mem_image.mp <|
    Finset.min'_mem (Finset.univ.image (maxParityAdmissibleOrder G))
      (Finset.univ_nonempty.image (maxParityAdmissibleOrder G))
  exact ⟨ℓ, hℓ⟩

/-- Lower-bound characterization for `PaperLib.SimpleGraph.minParityAdmissibleOrder`. -/
theorem le_minParityAdmissibleOrder_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ minParityAdmissibleOrder G ↔ ∀ ℓ : V → Fin 2, k ≤ maxParityAdmissibleOrder G ℓ :=
  ⟨fun hk ℓ ↦ hk.trans (minParityAdmissibleOrder_le_maxParityAdmissibleOrder G ℓ), fun h ↦ by
    obtain ⟨ℓ, hℓ⟩ := exists_maxParityAdmissibleOrder_eq_minParityAdmissibleOrder G
    exact hℓ ▸ h ℓ⟩

/-- For every finite simple graph `G`, $f_{\mathrm{oe}}(G) \le f_{\mathrm{o}}(G)$. -/
theorem minParityAdmissibleOrder_le_maxOddInducedOrder (G : SimpleGraph V) :
    minParityAdmissibleOrder G ≤ maxOddInducedOrder G := by
  rw [← maxParityAdmissibleOrder_one G]
  exact minParityAdmissibleOrder_le_maxParityAdmissibleOrder G 1

/-- For every finite simple graph `G`, `G.minParityAdmissibleOrder ≤ Fintype.card V`. -/
theorem minParityAdmissibleOrder_le_card (G : SimpleGraph V) :
    minParityAdmissibleOrder G ≤ Fintype.card V :=
  (minParityAdmissibleOrder_le_maxOddInducedOrder G).trans (maxOddInducedOrder_le_card G)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.minParityAdmissibleOrder`. -/
theorem Iso.minParityAdmissibleOrder_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : minParityAdmissibleOrder G = minParityAdmissibleOrder H := by
  refine le_antisymm ?_ ?_
  · refine le_minParityAdmissibleOrder_iff.mpr fun ℓ ↦ ?_
    rw [← Iso.maxParityAdmissibleOrder_comp e ℓ]
    exact minParityAdmissibleOrder_le_maxParityAdmissibleOrder G (ℓ ∘ e)
  · refine le_minParityAdmissibleOrder_iff.mpr fun ℓ ↦ ?_
    rw [← Iso.maxParityAdmissibleOrder_comp e.symm ℓ]
    exact minParityAdmissibleOrder_le_maxParityAdmissibleOrder H (ℓ ∘ e.symm)

end ExtremalParameters

/-! #### Disjoint Sums of Graphs -/

section DisjointSum

variable {V W : Type*}

/-- Subset degree of a left vertex `Sum.inl v` in a disjoint graph sum `G ⊕g H`. -/
@[simp, grind =]
theorem subsetDegree_sum_inl (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset (V ⊕ W))
    (v : V) : subsetDegree (G ⊕g H) S (.inl v) = subsetDegree G S.toLeft v := by
  have himg : Sum.inl '' (G.neighborSet v ∩ (S.toLeft : Set V)) =
      (G ⊕g H).neighborSet (.inl v) ∩ (S : Set (V ⊕ W)) := by
    ext x
    cases x with
    | inl u =>
      simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet, Finset.mem_coe,
        Finset.mem_toLeft, Sum.inl.injEq, sum_adj_inl, exists_eq_right]
    | inr w => simp
  rw [subsetDegree, subsetDegree, ← himg, Set.ncard_image_of_injective _ Sum.inl_injective]

/-- Subset degree of a right vertex `Sum.inr w` in a disjoint graph sum `G ⊕g H`. -/
@[simp, grind =]
theorem subsetDegree_sum_inr (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset (V ⊕ W))
    (w : W) : subsetDegree (G ⊕g H) S (.inr w) = subsetDegree H S.toRight w := by
  have himg : Sum.inr '' (H.neighborSet w ∩ (S.toRight : Set W)) =
      (G ⊕g H).neighborSet (.inr w) ∩ (S : Set (V ⊕ W)) := by
    ext x
    cases x with
    | inl u => simp
    | inr u =>
      simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet, Finset.mem_coe,
        Finset.mem_toRight, Sum.inr.injEq, sum_adj_inr, exists_eq_right]
  rw [subsetDegree, subsetDegree, ← himg, Set.ncard_image_of_injective _ Sum.inr_injective]

/-- A subset `S` of `V ⊕ W` is `ℓ`-admissible in `G ⊕g H` iff its left and right projections
`S.toLeft` and `S.toRight` are admissible in `G` and `H` for `ℓ ∘ Sum.inl` and `ℓ ∘ Sum.inr`. -/
theorem isParityAdmissible_sum_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {ℓ : V ⊕ W → Fin 2} {S : Finset (V ⊕ W)} :
    IsParityAdmissible (G ⊕g H) ℓ S ↔
      IsParityAdmissible G (ℓ ∘ Sum.inl) S.toLeft ∧
        IsParityAdmissible H (ℓ ∘ Sum.inr) S.toRight := by
  constructor
  · intro h
    refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · simpa [subsetDegree_sum_inl] using h (.inl v) (Finset.mem_toLeft.mp hv)
    · simpa [subsetDegree_sum_inr] using h (.inr w) (Finset.mem_toRight.mp hw)
  · rintro ⟨hG, hH⟩ (v | w) hmem
    · simpa [subsetDegree_sum_inl] using hG v (Finset.mem_toLeft.mpr hmem)
    · simpa [subsetDegree_sum_inr] using hH w (Finset.mem_toRight.mpr hmem)

/-- A disjoint finset sum `S₁.disjSum S₂` is `ℓ`-admissible in `G ⊕g H` iff `S₁` is admissible in
`G` for `ℓ ∘ Sum.inl` and `S₂` is admissible in `H` for `ℓ ∘ Sum.inr`. -/
theorem isParityAdmissible_sum_disjSum_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {ℓ : V ⊕ W → Fin 2} {S₁ : Finset V} {S₂ : Finset W} :
    IsParityAdmissible (G ⊕g H) ℓ (S₁.disjSum S₂) ↔
      IsParityAdmissible G (ℓ ∘ Sum.inl) S₁ ∧ IsParityAdmissible H (ℓ ∘ Sum.inr) S₂ := by
  rw [isParityAdmissible_sum_iff, Finset.toLeft_disjSum, Finset.toRight_disjSum]

/-- A subset `S` of `V ⊕ W` is an odd induced set in `G ⊕g H` iff `S.toLeft` and `S.toRight` are
odd induced sets in `G` and `H`. -/
theorem isOddInducedSet_sum_iff {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset (V ⊕ W)} :
    IsOddInducedSet (G ⊕g H) S ↔ IsOddInducedSet G S.toLeft ∧ IsOddInducedSet H S.toRight := by
  simp only [← isParityAdmissible_one_iff]
  exact isParityAdmissible_sum_iff

/-- For every parity labeling `ℓ` on `V ⊕ W`, `maxParityAdmissibleOrder` is additive over
disjoint graph sums `G ⊕g H`. -/
theorem maxParityAdmissibleOrder_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (ℓ : V ⊕ W → Fin 2) :
    maxParityAdmissibleOrder (G ⊕g H) ℓ =
      maxParityAdmissibleOrder G (ℓ ∘ Sum.inl) + maxParityAdmissibleOrder H (ℓ ∘ Sum.inr) := by
  refine le_antisymm ?_ ?_
  · refine maxParityAdmissibleOrder_le_iff.mpr fun S hS ↦ ?_
    obtain ⟨hG, hH⟩ := isParityAdmissible_sum_iff.mp hS
    rw [← Finset.card_toLeft_add_card_toRight]
    exact Nat.add_le_add hG.card_le_maxParityAdmissibleOrder hH.card_le_maxParityAdmissibleOrder
  · obtain ⟨S₁, hS₁, hcard₁⟩ := exists_isParityAdmissible_card_eq_maxParityAdmissibleOrder G
      (ℓ ∘ Sum.inl)
    obtain ⟨S₂, hS₂, hcard₂⟩ := exists_isParityAdmissible_card_eq_maxParityAdmissibleOrder H
      (ℓ ∘ Sum.inr)
    have h12 : IsParityAdmissible (G ⊕g H) ℓ (S₁.disjSum S₂) :=
      isParityAdmissible_sum_disjSum_iff.mpr ⟨hS₁, hS₂⟩
    rw [← hcard₁, ← hcard₂, ← Finset.card_disjSum]
    exact h12.card_le_maxParityAdmissibleOrder

/-- Maximum odd induced subgraph order $f_{\mathrm{o}}$ is additive over disjoint graph sums
`G ⊕g H`. -/
theorem maxOddInducedOrder_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    maxOddInducedOrder (G ⊕g H) = maxOddInducedOrder G + maxOddInducedOrder H := by
  rw [← maxParityAdmissibleOrder_one (G ⊕g H), maxParityAdmissibleOrder_sum]
  have h1 : (1 : V ⊕ W → Fin 2) ∘ Sum.inl = 1 := rfl
  have h2 : (1 : V ⊕ W → Fin 2) ∘ Sum.inr = 1 := rfl
  rw [h1, h2, maxParityAdmissibleOrder_one, maxParityAdmissibleOrder_one]

/-- Worst-case prescribed-parity induced subgraph order $f_{\mathrm{oe}}$ is additive over disjoint
graph sums `G ⊕g H`. -/
theorem minParityAdmissibleOrder_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    minParityAdmissibleOrder (G ⊕g H) =
      minParityAdmissibleOrder G + minParityAdmissibleOrder H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℓ₁, hℓ₁⟩ := exists_maxParityAdmissibleOrder_eq_minParityAdmissibleOrder G
    obtain ⟨ℓ₂, hℓ₂⟩ := exists_maxParityAdmissibleOrder_eq_minParityAdmissibleOrder H
    calc minParityAdmissibleOrder (G ⊕g H)
        ≤ maxParityAdmissibleOrder (G ⊕g H) (Sum.elim ℓ₁ ℓ₂) :=
          minParityAdmissibleOrder_le_maxParityAdmissibleOrder (G ⊕g H) _
      _ = maxParityAdmissibleOrder G ℓ₁ + maxParityAdmissibleOrder H ℓ₂ :=
          maxParityAdmissibleOrder_sum G H (Sum.elim ℓ₁ ℓ₂)
      _ = minParityAdmissibleOrder G + minParityAdmissibleOrder H := by rw [hℓ₁, hℓ₂]
  · refine le_minParityAdmissibleOrder_iff.mpr fun ℓ ↦ ?_
    rw [maxParityAdmissibleOrder_sum]
    exact Nat.add_le_add (minParityAdmissibleOrder_le_maxParityAdmissibleOrder G _)
      (minParityAdmissibleOrder_le_maxParityAdmissibleOrder H _)

/-- Superadditivity of `PaperLib.SimpleGraph.minParityAdmissibleOrder` over disjoint graph sums
`G ⊕g H`. -/
theorem add_minParityAdmissibleOrder_le_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    minParityAdmissibleOrder G + minParityAdmissibleOrder H ≤
      minParityAdmissibleOrder (G ⊕g H) :=
  (minParityAdmissibleOrder_sum G H).ge

end DisjointSum

/-! ### 5. Concrete Benchmark Witnesses (Including $\overline{C_7}$) -/

section Witnesses

/-- On any finite vertex type, the edgeless graph `⊥` has `maxOddInducedOrder = 0`. -/
@[simp]
theorem maxOddInducedOrder_bot {V : Type*} [Fintype V] :
    maxOddInducedOrder (⊥ : SimpleGraph V) = 0 := by
  refine Nat.eq_zero_of_le_zero <| maxOddInducedOrder_le_iff.mpr fun S hS ↦ ?_
  by_cases hne : S.Nonempty
  · obtain ⟨v, hv⟩ := hne
    have hodd := hS v hv
    rw [subsetDegree_bot] at hodd
    exact absurd hodd Nat.not_odd_zero
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]

/-- On any finite vertex type, the edgeless graph `⊥` has `minParityAdmissibleOrder = 0`. -/
@[simp]
theorem minParityAdmissibleOrder_bot {V : Type*} [Fintype V] :
    minParityAdmissibleOrder (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero <|
    (minParityAdmissibleOrder_le_maxOddInducedOrder (⊥ : SimpleGraph V)).trans (by simp)

/-- On any finite vertex type `V`, the complete graph `⊤` satisfies
`maxOddInducedOrder = 2 * (Fintype.card V / 2)`. -/
theorem maxOddInducedOrder_top {V : Type*} [Fintype V] :
    maxOddInducedOrder (⊤ : SimpleGraph V) = 2 * (Fintype.card V / 2) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm⟩ := even_maxOddInducedOrder (⊤ : SimpleGraph V)
    have hle := maxOddInducedOrder_le_card (⊤ : SimpleGraph V)
    omega
  · have hk : 2 * (Fintype.card V / 2) ≤ (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]
      exact Nat.mul_div_le (Fintype.card V) 2
    obtain ⟨S, -, hcard⟩ := Finset.exists_subset_card_eq hk
    have hodd : IsOddInducedSet (⊤ : SimpleGraph V) S := fun v hv ↦ by
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
      rw [subsetDegree_top_of_mem hv]
      refine ⟨Fintype.card V / 2 - 1, ?_⟩
      omega
    exact hcard ▸ hodd.card_le_maxOddInducedOrder

/-- On `Fin 2`, the complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`) satisfies
$f_{\mathrm{oe}}(K_2) = 1$, strictly below $f_{\mathrm{o}}(K_2) = 2$. -/
theorem minParityAdmissibleOrder_top_fin_two :
    minParityAdmissibleOrder (⊤ : SimpleGraph (Fin 2)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine (minParityAdmissibleOrder_le_maxParityAdmissibleOrder (⊤ : SimpleGraph (Fin 2)) 0).trans
      (maxParityAdmissibleOrder_le_iff.mpr fun S hS ↦ ?_)
    by_contra hlt
    have hcard : S.card = 2 := by
      have hle : S.card ≤ 2 := S.card_le_univ
      omega
    have huniv : S = Finset.univ := Finset.eq_univ_of_card S hcard
    subst huniv
    have h0 : subsetDegree (⊤ : SimpleGraph (Fin 2)) Finset.univ 0 % 2 = 0 :=
      isParityAdmissible_iff_mod_two.mp hS 0 (Finset.mem_univ 0)
    rw [subsetDegree_top_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin] at h0
    omega
  · refine le_minParityAdmissibleOrder_iff.mpr fun ℓ ↦ ?_
    by_cases h0 : ℓ 0 = 0
    · have hadm : IsParityAdmissible (⊤ : SimpleGraph (Fin 2)) ℓ {0} := by
        rw [isParityAdmissible_iff_mod_two]
        intro v hv
        rw [Finset.mem_singleton.mp hv, subsetDegree_top_of_mem (Finset.mem_singleton_self 0),
          Finset.card_singleton, h0]
        rfl
      simpa using hadm.card_le_maxParityAdmissibleOrder
    · by_cases h1 : ℓ 1 = 0
      · have hadm : IsParityAdmissible (⊤ : SimpleGraph (Fin 2)) ℓ {1} := by
          rw [isParityAdmissible_iff_mod_two]
          intro v hv
          rw [Finset.mem_singleton.mp hv, subsetDegree_top_of_mem (Finset.mem_singleton_self 1),
            Finset.card_singleton, h1]
          rfl
        simpa using hadm.card_le_maxParityAdmissibleOrder
      · have hfin2 : ∀ c : Fin 2, c ≠ 0 → c = 1 := fun ⟨k, hk⟩ hc ↦
          match k with
          | 0 => absurd rfl hc
          | 1 => rfl
        have hℓ : ℓ = 1 := funext fun ⟨i, _hi⟩ ↦
          match i with
          | 0 => hfin2 (ℓ 0) h0
          | 1 => hfin2 (ℓ 1) h1
        rw [hℓ, maxParityAdmissibleOrder_one, maxOddInducedOrder_top, Fintype.card_fin]
        decide

private lemma compl_cycleGraph_seven_adj_add_two (v : Fin 7) :
    (cycleGraph 7)ᶜ.Adj v (v + 2) := by
  rw [compl_adj, cycleGraph_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (· - v) h.symm
    simp [add_sub_cancel_left] at this
  · rcases h with h | h
    · have h1 : (-2 : Fin 7) = 1 := by
        rwa [sub_add_eq_sub_sub, sub_self, zero_sub] at h
      exact absurd h1 (by decide)
    · rw [add_sub_cancel_left] at h
      exact absurd h (by decide)

/-- Every vertex of `(cycleGraph 7)ᶜ` ($\overline{C_7}$) is non-isolated. -/
theorem not_isIsolated_compl_cycleGraph_seven (v : Fin 7) :
    ¬ (cycleGraph 7)ᶜ.IsIsolated v :=
  fun hv ↦ hv (v + 2) (compl_cycleGraph_seven_adj_add_two v)

private lemma not_isOddInducedSet_compl_cycleGraph_seven_of_card_eq_six
    {S : Finset (Fin 7)} (hS : IsOddInducedSet (cycleGraph 7)ᶜ S) (hcard : S.card = 6) :
    False := by
  have hcompl : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hcard]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcompl
  have hv_notMem : v ∉ S := by
    have hmem : v ∈ Finset.univ \ S := hv ▸ Finset.mem_singleton_self v
    exact (Finset.mem_sdiff.mp hmem).2
  have hS_eq : S = Finset.univ.erase v := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun hx hxv ↦ hv_notMem (hxv ▸ hx), fun hne ↦ ?_⟩
    by_contra hx
    have hx' : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    rw [hv, Finset.mem_singleton] at hx'
    exact hne hx'
  have hw_mem : v + 1 ∈ S := by
    rw [hS_eq, Finset.mem_erase]
    refine ⟨fun h ↦ ?_, Finset.mem_univ _⟩
    have h1 : (1 : Fin 7) = 0 := by simpa [add_sub_cancel_left] using congrArg (· - v) h
    exact absurd h1 (by decide)
  have hw2_mem : v + 2 ∈ S := by
    rw [hS_eq, Finset.mem_erase]
    refine ⟨fun h ↦ ?_, Finset.mem_univ _⟩
    have h2 : (2 : Fin 7) = 0 := by simpa [add_sub_cancel_left] using congrArg (· - v) h
    exact absurd h2 (by decide)
  have hdeg1 : subsetDegree (cycleGraph 7) S (v + 1) = 1 := by
    rw [subsetDegree_eq_card_neighborFinset_inter, cycleGraph_neighborFinset]
    have hpair : ({v + 1 - 1, v + 1 + 1} ∩ S : Finset (Fin 7)) = {v + 2} := by
      have ha : v + 1 - 1 = v := add_sub_cancel_right v 1
      have hb : v + 1 + 1 = v + 2 := by rw [add_assoc]; rfl
      rw [ha, hb]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_left fun hxv ↦ hv_notMem (hxv ▸ hxS), ?_⟩
      rintro rfl
      exact ⟨Or.inr rfl, hw2_mem⟩
    rw [hpair, Finset.card_singleton]
  have hsum := subsetDegree_add_subsetDegree_compl_of_mem (cycleGraph 7) hw_mem
  rw [hdeg1, hcard] at hsum
  have hd4 : subsetDegree (cycleGraph 7)ᶜ S (v + 1) = 4 := by omega
  have hodd := hS (v + 1) hw_mem
  rw [hd4] at hodd
  exact absurd hodd (by decide)

private lemma not_isOddInducedSet_compl_cycleGraph_seven_of_card_eq_four
    {S : Finset (Fin 7)} (hS : IsOddInducedSet (cycleGraph 7)ᶜ S) (hcard : S.card = 4) :
    False := by
  have hev : ∀ u ∈ S, Even (subsetDegree (cycleGraph 7) S u) := fun u hu ↦ by
    have hsum := subsetDegree_add_subsetDegree_compl_of_mem (cycleGraph 7) hu
    obtain ⟨k, hk⟩ := hS u hu
    rw [hcard, hk] at hsum
    exact ⟨1 - k, by omega⟩
  have hstep : ∀ u ∈ S, u + 1 ∈ S → u + 1 + 1 ∈ S := fun u hu hu1 ↦ by
    have hd := hev (u + 1) hu1
    rw [subsetDegree_eq_card_neighborFinset_inter, cycleGraph_neighborFinset] at hd
    have ha : u + 1 - 1 = u := add_sub_cancel_right u 1
    rw [ha] at hd
    by_contra hu2
    have hpair : ({u, u + 1 + 1} ∩ S : Finset (Fin 7)) = {u} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_right fun hxu2 ↦ hu2 (hxu2 ▸ hxS), ?_⟩
      rintro rfl
      exact ⟨Or.inl rfl, hu⟩
    rw [hpair, Finset.card_singleton] at hd
    exact absurd hd (by decide)
  by_cases hadj : ∃ u ∈ S, u + 1 ∈ S
  · obtain ⟨u, hu0, hu1⟩ := hadj
    have hu2 : u + 1 + 1 ∈ S := hstep u hu0 hu1
    have hu3 : u + 1 + 1 + 1 ∈ S := hstep (u + 1) hu1 hu2
    have hu4 : u + 1 + 1 + 1 + 1 ∈ S := hstep (u + 1 + 1) hu2 hu3
    have hu5 : u + 1 + 1 + 1 + 1 + 1 ∈ S := hstep (u + 1 + 1 + 1) hu3 hu4
    have hu6 : u + 1 + 1 + 1 + 1 + 1 + 1 ∈ S := hstep (u + 1 + 1 + 1 + 1) hu4 hu5
    have hshift : ∀ d : Fin 7, u + d ∈ S := fun ⟨k, _hk⟩ ↦
      match k with
      | 0 => (add_zero u).symm ▸ hu0
      | 1 => hu1
      | 2 => (show u + (2 : Fin 7) = u + 1 + 1 by rw [add_assoc]; rfl) ▸ hu2
      | 3 => (show u + (3 : Fin 7) = u + 1 + 1 + 1 by simp [add_assoc]) ▸ hu3
      | 4 => (show u + (4 : Fin 7) = u + 1 + 1 + 1 + 1 by simp [add_assoc]) ▸ hu4
      | 5 => (show u + (5 : Fin 7) = u + 1 + 1 + 1 + 1 + 1 by simp [add_assoc]) ▸ hu5
      | 6 => (show u + (6 : Fin 7) = u + 1 + 1 + 1 + 1 + 1 + 1 by simp [add_assoc]) ▸ hu6
    have huniv : S = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      simpa [add_sub_cancel] using hshift (x - u)
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · push Not at hadj
    let T : Finset (Fin 7) := S.image (· + 1)
    have hT_card : T.card = 4 := by
      rw [Finset.card_image_of_injective S (add_left_injective 1), hcard]
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦ by
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hxT
      exact hadj u huS hxS
    have hle : (S ∪ T).card ≤ 7 := by
      simpa using (S ∪ T).card_le_univ
    rw [Finset.card_union_of_disjoint hdisj, hcard, hT_card] at hle
    omega

/-- Caro's witness $\overline{C_7}$ (`(cycleGraph 7)ᶜ`) has maximum odd induced subgraph order
$f_{\mathrm{o}}(\overline{C_7}) = 2$, witnessing $f_{\mathrm{o}}(\overline{C_7}) / 7 = 2 / 7$. -/
theorem maxOddInducedOrder_compl_cycleGraph_seven :
    maxOddInducedOrder (cycleGraph 7)ᶜ = 2 := by
  refine le_antisymm ?_
    (two_le_maxOddInducedOrder_of_adj (compl_cycleGraph_seven_adj_add_two 0))
  refine maxOddInducedOrder_le_iff.mpr fun S hS ↦ ?_
  have hev : Even S.card := hS.even_card
  have hle : S.card ≤ 7 := by simpa using S.card_le_univ
  obtain ⟨k, hk⟩ := hev
  by_contra hgt
  have h46 : S.card = 4 ∨ S.card = 6 := by omega
  rcases h46 with h4 | h6
  · exact not_isOddInducedSet_compl_cycleGraph_seven_of_card_eq_four hS h4
  · exact not_isOddInducedSet_compl_cycleGraph_seven_of_card_eq_six hS h6

end Witnesses

end PaperLib.SimpleGraph
