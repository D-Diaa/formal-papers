module

public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Degree-Bounded `k`-Independent Sets and `k`-Independence Number

This module develops reusable foundations under standard Lean axioms for degree-bounded
$k$-independent sets (also known as dissociation sets when $k = 2$) and the $k$-independence
number $\beta_k(G)$ on canonical Mathlib `SimpleGraph` carriers (finite or infinite).

A vertex subset $S \subseteq V(G)$ is $k$-independent (`PaperLib.SimpleGraph.IsDegKIndepSet G k S`)
if every vertex $v \in S$ has strictly fewer than $k$ neighbors in $S$, formalized via extended
cardinality as `(G.neighborSet v ∩ S).encard < k`. Using strict inequality `< k` on `Set.encard`
avoids natural-number subtraction clamping (`0 - 1 = 0`) and works uniformly for all `k : ℕ` and
all vertex types `V : Type*` without `[Fintype V]`.

## Main definitions

- **Core predicates and invariant**: `PaperLib.SimpleGraph.IsDegKIndepSet`,
  `PaperLib.SimpleGraph.IsNDegKIndepSet`, `PaperLib.SimpleGraph.degKIndepNum`.

## Main results

- **Characterizations and structural laws for `IsDegKIndepSet`**:
  `PaperLib.SimpleGraph.isDegKIndepSet_def`, `PaperLib.SimpleGraph.isDegKIndepSet_iff`,
  `PaperLib.SimpleGraph.isDegKIndepSet_zero_iff`,
  `PaperLib.SimpleGraph.isDegKIndepSet_one_iff_isIndepSet`,
  `PaperLib.SimpleGraph.isDegKIndepSet_succ_iff`, `PaperLib.SimpleGraph.isDegKIndepSet_two_iff`,
  `PaperLib.SimpleGraph.isDegKIndepSet_two_iff_subsingleton`,
  `PaperLib.SimpleGraph.isDegKIndepSet_empty`, `PaperLib.SimpleGraph.isDegKIndepSet_singleton`,
  `PaperLib.SimpleGraph.isDegKIndepSet_singleton_iff`,
  `PaperLib.SimpleGraph.isDegKIndepSet_of_subsingleton`,
  `PaperLib.SimpleGraph.isDegKIndepSet_pair`,
  `PaperLib.SimpleGraph.IsDegKIndepSet.mono_k`,
  `PaperLib.SimpleGraph.IsIndepSet.isDegKIndepSet`,
  `PaperLib.SimpleGraph.IsDegKIndepSet.subset`, `PaperLib.SimpleGraph.IsDegKIndepSet.of_le`,
  `PaperLib.SimpleGraph.isDegKIndepSet_bot`, `PaperLib.SimpleGraph.isDegKIndepSet_bot_iff`,
  `PaperLib.SimpleGraph.isDegKIndepSet_top_iff`,
  `PaperLib.SimpleGraph.Embedding.isDegKIndepSet_image_iff`,
  `PaperLib.SimpleGraph.isDegKIndepSet_induce_iff`,
  `PaperLib.SimpleGraph.Iso.isDegKIndepSet_image_iff`,
  `PaperLib.SimpleGraph.Iso.isDegKIndepSet_preimage_iff`,
  `PaperLib.SimpleGraph.isDegKIndepSet_sum_iff`,
  `PaperLib.SimpleGraph.isDegKIndepSet_iff_ncard_of_finite`,
  `PaperLib.SimpleGraph.isDegKIndepSet_iff_ncard`,
  `PaperLib.SimpleGraph.isDegKIndepSet_iff_card_filter`,
  `PaperLib.SimpleGraph.isDegKIndepSet_iff_card_neighborFinset_inter`.
- **Properties and exact evaluations of `degKIndepNum`**:
  `PaperLib.SimpleGraph.degKIndepNum_def`,
  `PaperLib.SimpleGraph.nonempty_setOf_isNDegKIndepSet`,
  `PaperLib.SimpleGraph.bddAbove_setOf_isNDegKIndepSet`,
  `PaperLib.SimpleGraph.exists_isNDegKIndepSet_degKIndepNum`,
  `PaperLib.SimpleGraph.IsDegKIndepSet.card_le_degKIndepNum`,
  `PaperLib.SimpleGraph.IsDegKIndepSet.ncard_le_degKIndepNum`,
  `PaperLib.SimpleGraph.degKIndepNum_le_iff`, `PaperLib.SimpleGraph.le_degKIndepNum_iff`,
  `PaperLib.SimpleGraph.degKIndepNum_zero`, `PaperLib.SimpleGraph.degKIndepNum_one`,
  `PaperLib.SimpleGraph.degKIndepNum_mono`, `PaperLib.SimpleGraph.indepNum_le_degKIndepNum`,
  `PaperLib.SimpleGraph.indepNum_le_degKIndepNum_two`,
  `PaperLib.SimpleGraph.degKIndepNum_of_le`, `PaperLib.SimpleGraph.degKIndepNum_le_natCard`,
  `PaperLib.SimpleGraph.degKIndepNum_le_card`, `PaperLib.SimpleGraph.degKIndepNum_of_isEmpty`,
  `PaperLib.SimpleGraph.degKIndepNum_eq_zero_iff`,
  `PaperLib.SimpleGraph.degKIndepNum_bot_eq_natCard`, `PaperLib.SimpleGraph.degKIndepNum_bot`,
  `PaperLib.SimpleGraph.degKIndepNum_compl_top`, `PaperLib.SimpleGraph.degKIndepNum_top`,
  `PaperLib.SimpleGraph.degKIndepNum_eq_card_iff`,
  `PaperLib.SimpleGraph.Embedding.degKIndepNum_le`,
  `PaperLib.SimpleGraph.Iso.degKIndepNum_eq`, `PaperLib.SimpleGraph.degKIndepNum_induce_le`,
  `PaperLib.SimpleGraph.degKIndepNum_sum`.
- **Non-vacuity and separation witnesses**:
  `PaperLib.SimpleGraph.isDegKIndepSet_two_top_fin_three_pair`,
  `PaperLib.SimpleGraph.not_isDegKIndepSet_two_top_fin_three_univ`,
  `PaperLib.SimpleGraph.isNDegKIndepSet_two_top_fin_three_pair`,
  `PaperLib.SimpleGraph.not_isNDegKIndepSet_two_top_fin_three_univ`,
  `PaperLib.SimpleGraph.indepNum_top_fin_three`,
  `PaperLib.SimpleGraph.degKIndepNum_two_top_fin_three`,
  `PaperLib.SimpleGraph.indepNum_lt_degKIndepNum_two_top_fin_three`.

## References

- M. Chellali, O. Favaron, A. Hansberg, and L. Volkmann, "$k$-Domination and $k$-Independence in
  Graphs: A Survey," *Graphs and Combinatorics* **28** (2012), 1–55,
  `doi:10.1007/s00373-011-1040-3`.
- M. Yannakakis, "Node-Deletion Problems on Bipartite Graphs," *SIAM Journal on Computing* **10**
  (1981), no. 2, 310–327, `doi:10.1137/0210022`.
- Y. Orlovich, A. Dolgui, G. Finke, V. Gordon, and F. Werner, "The complexity of dissociation set
  problems in graphs," *Discrete Applied Mathematics* **159** (2011), no. 13, 1352–1366,
  `doi:10.1016/j.dam.2011.04.023`.
- P. Erdős and A. Hajnal, "On decomposition of graphs," *Acta Mathematica Academiae Scientiarum
  Hungaricae* **18** (1967), 359–377, `doi:10.1007/bf02280296`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics **244**, Springer,
  2008, `doi:10.1007/978-1-84628-970-5`.
- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, 6th ed., Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.

## Tags

simple graph, k-independent set, k-independence number, dissociation set, bounded degree
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

variable {V W : Type*}

/-! ### Degree-bounded `k`-independent sets -/

section IsDegKIndepSet

/-- A subset `S` of vertices of `G` is **degree-bounded `k`-independent** if every vertex `v ∈ S`
has strictly fewer than `k` neighbors in `S` (measured by `Set.encard`).

Using `< k` rather than `≤ k - 1` avoids natural-number subtraction clamping at `k = 0` and gives
the exact equivalences `S = ∅` at `k = 0`, `G.IsIndepSet S` at `k = 1`, and
`∀ v ∈ S, (G.neighborSet v ∩ S).encard ≤ 1` at `k = 2`. -/
@[expose]
def IsDegKIndepSet (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∀ v ∈ S, (G.neighborSet v ∩ S).encard < k

/-- Definitional expansion of `PaperLib.SimpleGraph.IsDegKIndepSet`. -/
lemma isDegKIndepSet_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsDegKIndepSet G k S = ∀ v ∈ S, (G.neighborSet v ∩ S).encard < k := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsDegKIndepSet` by extended cardinality of internal
neighborhoods. -/
@[grind =]
lemma isDegKIndepSet_iff (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsDegKIndepSet G k S ↔ ∀ v ∈ S, (G.neighborSet v ∩ S).encard < k := Iff.rfl

/-- A set is `0`-independent if and only if it is empty. -/
theorem isDegKIndepSet_zero_iff (G : SimpleGraph V) (S : Set V) :
    IsDegKIndepSet G 0 S ↔ S = ∅ := by
  simp [isDegKIndepSet_iff, Set.eq_empty_iff_forall_notMem]

/-- A set is `1`-independent if and only if it is an independent set (`SimpleGraph.IsIndepSet`). -/
theorem isDegKIndepSet_one_iff_isIndepSet (G : SimpleGraph V) (S : Set V) :
    IsDegKIndepSet G 1 S ↔ G.IsIndepSet S := by
  rw [isDegKIndepSet_iff, isIndepSet_iff]
  refine ⟨fun h v hv w hw _ hadj ↦ ?_, fun h v hv ↦ ?_⟩
  · have hempty : G.neighborSet v ∩ S = ∅ :=
      Set.encard_eq_zero.mp (Order.lt_one_iff.mp (by simpa using h v hv))
    exact hempty.subset ⟨hadj, hw⟩
  · have hempty : G.neighborSet v ∩ S = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hadj hw ↦ h hv hw hadj.ne hadj
    simp [hempty]

/-- A set is `(k + 1)`-independent if and only if every vertex in `S` has at most `k` neighbors
in `S`. -/
theorem isDegKIndepSet_succ_iff (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsDegKIndepSet G (k + 1) S ↔ ∀ v ∈ S, (G.neighborSet v ∩ S).encard ≤ k := by
  rw [isDegKIndepSet_iff]
  refine forall₂_congr fun v _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact ENat.lt_add_one_iff (by simp)

/-- A set is `2`-independent if and only if every vertex in `S` has at most `1` neighbor in `S`. -/
theorem isDegKIndepSet_two_iff (G : SimpleGraph V) (S : Set V) :
    IsDegKIndepSet G 2 S ↔ ∀ v ∈ S, (G.neighborSet v ∩ S).encard ≤ 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, isDegKIndepSet_succ_iff]
  simp

/-- A set is `2`-independent if and only if the internal neighborhood of every vertex in `S` is a
subsingleton. -/
theorem isDegKIndepSet_two_iff_subsingleton (G : SimpleGraph V) (S : Set V) :
    IsDegKIndepSet G 2 S ↔ ∀ v ∈ S, (G.neighborSet v ∩ S).Subsingleton := by
  rw [isDegKIndepSet_two_iff]
  exact forall₂_congr fun _ _ ↦ Set.encard_le_one_iff_subsingleton

/-- The empty set is `k`-independent for every `k : ℕ`. -/
theorem isDegKIndepSet_empty (G : SimpleGraph V) (k : ℕ) : IsDegKIndepSet G k ∅ := by
  simp [isDegKIndepSet_iff]

/-- Any singleton vertex set is `k`-independent whenever `1 ≤ k`. -/
theorem isDegKIndepSet_singleton (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) (v : V) :
    IsDegKIndepSet G k {v} := by
  rw [isDegKIndepSet_iff]
  rintro w hw
  have hmem : w = v := hw
  subst hmem
  have hempty : G.neighborSet w ∩ {w} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro hadj rfl
    exact G.loopless.irrefl _ hadj
  rw [hempty, Set.encard_empty]
  exact_mod_cast hk

/-- A singleton `{v}` is `k`-independent if and only if `1 ≤ k`. -/
theorem isDegKIndepSet_singleton_iff (G : SimpleGraph V) (k : ℕ) (v : V) :
    IsDegKIndepSet G k {v} ↔ 1 ≤ k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ isDegKIndepSet_singleton G hk v⟩
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  exact Set.singleton_ne_empty v ((isDegKIndepSet_zero_iff G {v}).mp h)

/-- Any subsingleton set is `k`-independent whenever `1 ≤ k`. -/
theorem isDegKIndepSet_of_subsingleton (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) {S : Set V}
    (hS : S.Subsingleton) : IsDegKIndepSet G k S := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨v, rfl⟩
  · exact isDegKIndepSet_empty G k
  · exact isDegKIndepSet_singleton G hk v

/-- `k`-independence is monotone in `k`. -/
theorem IsDegKIndepSet.mono_k {G : SimpleGraph V} {k₁ k₂ : ℕ} {S : Set V}
    (h : IsDegKIndepSet G k₁ S) (hk : k₁ ≤ k₂) : IsDegKIndepSet G k₂ S :=
  fun v hv ↦ lt_of_lt_of_le (h v hv) (Nat.cast_le.mpr hk)

/-- Any pair `{u, v}` is `k`-independent whenever `2 ≤ k`. -/
theorem isDegKIndepSet_pair (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) (u v : V) :
    IsDegKIndepSet G k {u, v} := by
  refine IsDegKIndepSet.mono_k ?_ hk
  rw [isDegKIndepSet_two_iff_subsingleton]
  intro w hw x hx y hy
  rcases hw with rfl | rfl
  · rcases hx.2 with rfl | rfl
    · exact (G.loopless.irrefl _ hx.1).elim
    · rcases hy.2 with rfl | rfl
      · exact (G.loopless.irrefl _ hy.1).elim
      · rfl
  · rcases hx.2 with rfl | rfl
    · rcases hy.2 with rfl | rfl
      · rfl
      · exact (G.loopless.irrefl _ hy.1).elim
    · exact (G.loopless.irrefl _ hx.1).elim

/-- Every independent set is `k`-independent for every `1 ≤ k`. -/
theorem IsIndepSet.isDegKIndepSet {G : SimpleGraph V} {S : Set V} (hS : G.IsIndepSet S)
    {k : ℕ} (hk : 1 ≤ k) : IsDegKIndepSet G k S :=
  ((isDegKIndepSet_one_iff_isIndepSet G S).mpr hS).mono_k hk

/-- `k`-independence is hereditary (downward closed under subsets). -/
theorem IsDegKIndepSet.subset {G : SimpleGraph V} {k : ℕ} {S T : Set V}
    (h : IsDegKIndepSet G k S) (hT : T ⊆ S) : IsDegKIndepSet G k T :=
  fun v hv ↦ lt_of_le_of_lt
    (Set.encard_le_encard (Set.inter_subset_inter_right _ hT)) (h v (hT hv))

/-- `k`-independence is antitone in the graph `G`: removing edges preserves `k`-independence. -/
theorem IsDegKIndepSet.of_le {G₁ G₂ : SimpleGraph V} {k : ℕ} {S : Set V}
    (h : IsDegKIndepSet G₂ k S) (hG : G₁ ≤ G₂) : IsDegKIndepSet G₁ k S :=
  fun v hv ↦ lt_of_le_of_lt
    (Set.encard_le_encard (Set.inter_subset_inter_left _ (fun _ hw ↦ hG hw))) (h v hv)

/-- In the edgeless graph `⊥`, every vertex subset is `k`-independent whenever `1 ≤ k`. -/
theorem isDegKIndepSet_bot {k : ℕ} (hk : 1 ≤ k) (S : Set V) :
    IsDegKIndepSet (⊥ : SimpleGraph V) k S := by
  intro v _
  have hempty : (⊥ : SimpleGraph V).neighborSet v ∩ S = ∅ := by simp
  rw [hempty, Set.encard_empty]
  exact_mod_cast hk

/-- In the edgeless graph `⊥`, a subset `S` is `k`-independent if and only if `S = ∅` or `1 ≤ k`. -/
theorem isDegKIndepSet_bot_iff (k : ℕ) (S : Set V) :
    IsDegKIndepSet (⊥ : SimpleGraph V) k S ↔ S = ∅ ∨ 1 ≤ k := by
  by_cases hk : k = 0
  · subst hk
    rw [isDegKIndepSet_zero_iff]
    simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    exact iff_of_true (isDegKIndepSet_bot hk1 S) (Or.inr hk1)

/-- In the complete graph `⊤`, a subset `S` is `k`-independent if and only if `S.encard ≤ k`. -/
theorem isDegKIndepSet_top_iff (k : ℕ) (S : Set V) :
    IsDegKIndepSet (⊤ : SimpleGraph V) k S ↔ S.encard ≤ k := by
  cases k with
  | zero =>
    rw [isDegKIndepSet_zero_iff]
    simp
  | succ k =>
    have hdiff (v : V) : (⊤ : SimpleGraph V).neighborSet v ∩ S = S \ {v} := by
      ext w
      simp [ne_comm, and_comm]
    rw [isDegKIndepSet_succ_iff]
    refine ⟨fun h ↦ ?_, fun h v hv ↦ ?_⟩
    · by_cases hS : S = ∅
      · simp [hS]
      · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hS
        have hle : (S \ {v}).encard ≤ k := hdiff v ▸ h v hv
        rw [← Set.encard_sdiff_singleton_add_one hv, Nat.cast_add, Nat.cast_one]
        exact add_le_add hle le_rfl
    · rw [hdiff v]
      have hadd : (S \ {v}).encard + 1 ≤ (k : ℕ∞) + 1 := by
        simpa [Set.encard_sdiff_singleton_add_one hv, Nat.cast_add] using h
      exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hadd

/-- A graph embedding preserves and reflects `k`-independence on images. -/
theorem Embedding.isDegKIndepSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {k : ℕ} {S : Set V} :
    IsDegKIndepSet H k (f '' S) ↔ IsDegKIndepSet G k S := by
  have himg (v : V) : f '' (G.neighborSet v ∩ S) = H.neighborSet (f v) ∩ f '' S := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨hadj, hu⟩, rfl⟩
      exact ⟨f.map_adj_iff.mpr hadj, u, hu, rfl⟩
    · rintro ⟨hadj, u, hu, rfl⟩
      exact ⟨u, ⟨f.map_adj_iff.mp hadj, hu⟩, rfl⟩
  rw [isDegKIndepSet_iff, isDegKIndepSet_iff]
  constructor
  · intro h v hv
    rw [← f.injective.encard_image, himg v]
    exact h (f v) ⟨v, hv, rfl⟩
  · rintro h _ ⟨v, hv, rfl⟩
    rw [← himg v, f.injective.encard_image]
    exact h v hv

/-- A subset `T` of an induced subgraph `G.induce S` is `k`-independent if and only if its image
`Subtype.val '' T` is `k`-independent in `G`. -/
theorem isDegKIndepSet_induce_iff (G : SimpleGraph V) (S : Set V) (k : ℕ) (T : Set S) :
    IsDegKIndepSet (G.induce S) k T ↔ IsDegKIndepSet G k (Subtype.val '' T) :=
  (Embedding.isDegKIndepSet_image_iff (Embedding.induce S) (k := k) (S := T)).symm

/-- A graph isomorphism preserves and reflects `k`-independence on images. -/
theorem Iso.isDegKIndepSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} {S : Set V} : IsDegKIndepSet H k (e '' S) ↔ IsDegKIndepSet G k S :=
  Embedding.isDegKIndepSet_image_iff e.toEmbedding

/-- A graph isomorphism preserves and reflects `k`-independence on preimages. -/
theorem Iso.isDegKIndepSet_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} {T : Set W} : IsDegKIndepSet G k (e ⁻¹' T) ↔ IsDegKIndepSet H k T := by
  simpa [Set.image_preimage_eq _ e.surjective] using
    (Iso.isDegKIndepSet_image_iff e (k := k) (S := e ⁻¹' T)).symm

/-- A subset `S` of a disjoint sum `G ⊕g H` is `k`-independent if and only if its restrictions to
the left and right summands are `k`-independent in `G` and `H`, respectively. -/
theorem isDegKIndepSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (S : Set (V ⊕ W)) :
    IsDegKIndepSet (G ⊕g H) k S ↔
      IsDegKIndepSet G k (Sum.inl ⁻¹' S) ∧ IsDegKIndepSet H k (Sum.inr ⁻¹' S) := by
  have hleft (v : V) :
      (G ⊕g H).neighborSet (.inl v) ∩ S = Sum.inl '' (G.neighborSet v ∩ Sum.inl ⁻¹' S) := by
    ext (u | w) <;> simp
  have hright (w : W) :
      (G ⊕g H).neighborSet (.inr w) ∩ S = Sum.inr '' (H.neighborSet w ∩ Sum.inr ⁻¹' S) := by
    ext (u | u) <;> simp
  refine ⟨fun h ↦ ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩, ?_⟩
  · have := h (.inl v) hv
    rwa [hleft v, Sum.inl_injective.encard_image] at this
  · have := h (.inr w) hw
    rwa [hright w, Sum.inr_injective.encard_image] at this
  · rintro ⟨hG, hH⟩ (v | w) hx
    · rw [hleft v, Sum.inl_injective.encard_image]
      exact hG v hx
    · rw [hright w, Sum.inr_injective.encard_image]
      exact hH w hx

/-- Characterization of `k`-independence via `Set.ncard` for a finite vertex subset `S`. -/
theorem isDegKIndepSet_iff_ncard_of_finite (G : SimpleGraph V) (k : ℕ) {S : Set V}
    (hS : S.Finite) :
    IsDegKIndepSet G k S ↔ ∀ v ∈ S, (G.neighborSet v ∩ S).ncard < k := by
  rw [isDegKIndepSet_iff]
  refine forall₂_congr fun v _ ↦ ?_
  rw [← (hS.subset Set.inter_subset_right).cast_ncard_eq, Nat.cast_lt]

/-- Characterization of `k`-independence via `Set.ncard` on a finite vertex type `V`. -/
theorem isDegKIndepSet_iff_ncard [Finite V] (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsDegKIndepSet G k S ↔ ∀ v ∈ S, (G.neighborSet v ∩ S).ncard < k :=
  isDegKIndepSet_iff_ncard_of_finite G k (Set.toFinite S)

/-- Characterization of `k`-independence for a `Finset V` via `Finset.filter` cardinality. -/
theorem isDegKIndepSet_iff_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (s : Finset V) :
    IsDegKIndepSet G k (s : Set V) ↔ ∀ v ∈ s, (s.filter (G.Adj v)).card < k := by
  rw [isDegKIndepSet_iff]
  refine forall₂_congr fun v _ ↦ ?_
  have heq : G.neighborSet v ∩ (s : Set V) = (s.filter (G.Adj v) : Set V) := by
    ext w
    simp [and_comm]
  rw [heq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]

/-- Characterization of `k`-independence for a `Finset V` via `neighborFinset` intersection
cardinality on a finite vertex type `V`. -/
theorem isDegKIndepSet_iff_card_neighborFinset_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (s : Finset V) :
    IsDegKIndepSet G k (s : Set V) ↔ ∀ v ∈ s, (G.neighborFinset v ∩ s).card < k := by
  rw [isDegKIndepSet_iff_card_filter G]
  have hfilt (v : V) : s.filter (G.Adj v) = G.neighborFinset v ∩ s := by
    ext w
    simp [and_comm]
  simp_rw [hfilt]

/-- Decidability of `IsDegKIndepSet G k (s : Set V)` for a `Finset V` when adjacency is
decidable. -/
instance instDecidableIsDegKIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (s : Finset V) : Decidable (IsDegKIndepSet G k (s : Set V)) :=
  decidable_of_iff' _ (isDegKIndepSet_iff_card_filter G k s)

end IsDegKIndepSet

/-! ### Size-indexed `k`-independent finsets -/

section IsNDegKIndepSet

/-- A finite set `s : Finset V` is an **`n`-element `k`-independent set** of `G` if `s` is
degree-bounded `k`-independent in `G` and has cardinality `n`. -/
@[expose]
def IsNDegKIndepSet (G : SimpleGraph V) (k n : ℕ) (s : Finset V) : Prop :=
  IsDegKIndepSet G k (s : Set V) ∧ s.card = n

/-- Definitional expansion of `PaperLib.SimpleGraph.IsNDegKIndepSet`. -/
lemma isNDegKIndepSet_def (G : SimpleGraph V) (k n : ℕ) (s : Finset V) :
    IsNDegKIndepSet G k n s = (IsDegKIndepSet G k (s : Set V) ∧ s.card = n) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsNDegKIndepSet` as `k`-independence and cardinality
`n`. -/
@[grind =]
lemma isNDegKIndepSet_iff (G : SimpleGraph V) (k n : ℕ) (s : Finset V) :
    IsNDegKIndepSet G k n s ↔ IsDegKIndepSet G k (s : Set V) ∧ s.card = n := Iff.rfl

/-- An `n`-element `k`-independent set is `k`-independent. -/
lemma IsNDegKIndepSet.isDegKIndepSet {G : SimpleGraph V} {k n : ℕ} {s : Finset V}
    (h : IsNDegKIndepSet G k n s) : IsDegKIndepSet G k (s : Set V) := h.1

/-- An `n`-element `k`-independent set has cardinality `n`. -/
lemma IsNDegKIndepSet.card_eq {G : SimpleGraph V} {k n : ℕ} {s : Finset V}
    (h : IsNDegKIndepSet G k n s) : s.card = n := h.2

/-- An `n`-element `1`-independent set is precisely a Mathlib `SimpleGraph.IsNIndepSet`. -/
theorem isNDegKIndepSet_one_iff_isNIndepSet (G : SimpleGraph V) (n : ℕ) (s : Finset V) :
    IsNDegKIndepSet G 1 n s ↔ G.IsNIndepSet n s := by
  rw [isNDegKIndepSet_iff, isNIndepSet_iff, isDegKIndepSet_one_iff_isIndepSet]

/-- An `n`-element `0`-independent set exists only for `s = ∅` and `n = 0`. -/
theorem isNDegKIndepSet_zero_iff (G : SimpleGraph V) (n : ℕ) (s : Finset V) :
    IsNDegKIndepSet G 0 n s ↔ s = ∅ ∧ n = 0 := by
  rw [isNDegKIndepSet_iff, isDegKIndepSet_zero_iff, Finset.coe_eq_empty]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [h1] using h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by simp [h1, h2]⟩⟩

/-- The empty finset is an `n`-element `k`-independent set if and only if `n = 0`. -/
theorem isNDegKIndepSet_empty_iff (G : SimpleGraph V) (k n : ℕ) :
    IsNDegKIndepSet G k n ∅ ↔ n = 0 := by
  simp [isNDegKIndepSet_iff, isDegKIndepSet_empty, eq_comm]

/-- `IsNDegKIndepSet` is monotone in `k`. -/
theorem IsNDegKIndepSet.mono_k {G : SimpleGraph V} {k₁ k₂ n : ℕ} {s : Finset V}
    (h : IsNDegKIndepSet G k₁ n s) (hk : k₁ ≤ k₂) : IsNDegKIndepSet G k₂ n s :=
  ⟨h.1.mono_k hk, h.2⟩

/-- `IsNDegKIndepSet` is antitone in the graph `G`. -/
theorem IsNDegKIndepSet.of_le {G₁ G₂ : SimpleGraph V} {k n : ℕ} {s : Finset V}
    (h : IsNDegKIndepSet G₂ k n s) (hG : G₁ ≤ G₂) : IsNDegKIndepSet G₁ k n s :=
  ⟨h.1.of_le hG, h.2⟩

/-- A graph embedding preserves and reflects `IsNDegKIndepSet` under `Finset.map`. -/
theorem Embedding.isNDegKIndepSet_map_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {k n : ℕ} {s : Finset V} :
    IsNDegKIndepSet H k n (s.map f.toEmbedding) ↔ IsNDegKIndepSet G k n s := by
  rw [isNDegKIndepSet_iff, isNDegKIndepSet_iff, Finset.coe_map, Finset.card_map]
  exact and_congr_left fun _ ↦ Embedding.isDegKIndepSet_image_iff f

/-- `IsNDegKIndepSet` in an induced subgraph corresponds to mapping via subtype coercion. -/
theorem isNDegKIndepSet_induce_iff (G : SimpleGraph V) (S : Set V) (k n : ℕ) (t : Finset S) :
    IsNDegKIndepSet (G.induce S) k n t ↔ IsNDegKIndepSet G k n (t.map (.subtype _)) :=
  (Embedding.isNDegKIndepSet_map_iff (Embedding.induce S) (k := k) (n := n) (s := t)).symm

/-- Decidability of `IsNDegKIndepSet G k n s` when adjacency is decidable. -/
instance instDecidableIsNDegKIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] (k n : ℕ)
    (s : Finset V) : Decidable (IsNDegKIndepSet G k n s) :=
  decidable_of_iff' _ (isNDegKIndepSet_iff G k n s)

end IsNDegKIndepSet

/-! ### The `k`-independence number -/

section DegKIndepNum

/-- The **`k`-independence number** $\beta_k(G)$ of a simple graph `G`: the supremum of the
cardinalities of finite degree-bounded `k`-independent sets of `G`.

Matches Mathlib's `SimpleGraph.indepNum` pattern verbatim (`degKIndepNum G 1 = G.indepNum`). -/
@[expose]
noncomputable def degKIndepNum (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {n | ∃ s : Finset V, IsNDegKIndepSet G k n s}

/-- Definitional expansion of `PaperLib.SimpleGraph.degKIndepNum`. -/
lemma degKIndepNum_def (G : SimpleGraph V) (k : ℕ) :
    degKIndepNum G k = sSup {n | ∃ s : Finset V, IsNDegKIndepSet G k n s} := rfl

/-- The set of cardinalities of `k`-independent finsets is always nonempty (containing `0`,
witnessed by `∅`). -/
theorem nonempty_setOf_isNDegKIndepSet (G : SimpleGraph V) (k : ℕ) :
    {n | ∃ s : Finset V, IsNDegKIndepSet G k n s}.Nonempty :=
  ⟨0, ∅, by rw [isNDegKIndepSet_empty_iff]⟩

/-- On a finite vertex type `V`, the set of cardinalities of `k`-independent finsets is bounded
above by `Nat.card V`. -/
theorem bddAbove_setOf_isNDegKIndepSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {n | ∃ s : Finset V, IsNDegKIndepSet G k n s} :=
  ⟨Nat.card V, fun _ ⟨s, _, hcard⟩ ↦ hcard ▸ s.card_le_natCard⟩

/-- Every graph admits a finite `k`-independent set whose cardinality equals `degKIndepNum G k`.
(When the set of cardinalities is unbounded in `ℕ`, `sSup = 0`, witnessed by `∅`.) -/
theorem exists_isNDegKIndepSet_degKIndepNum (G : SimpleGraph V) (k : ℕ) :
    ∃ s : Finset V, IsNDegKIndepSet G k (degKIndepNum G k) s := by
  by_cases h : BddAbove {n | ∃ s : Finset V, IsNDegKIndepSet G k n s}
  · exact Nat.sSup_mem (nonempty_setOf_isNDegKIndepSet G k) h
  · rw [degKIndepNum_def, Nat.sSup_of_not_bddAbove h]
    exact ⟨∅, by rw [isNDegKIndepSet_empty_iff]⟩

/-- The cardinality of any `k`-independent finset is at most `degKIndepNum G k` on a finite type. -/
theorem IsDegKIndepSet.card_le_degKIndepNum [Finite V] {G : SimpleGraph V} {k : ℕ} {s : Finset V}
    (hs : IsDegKIndepSet G k (s : Set V)) : s.card ≤ degKIndepNum G k :=
  le_csSup (bddAbove_setOf_isNDegKIndepSet G k) ⟨s, hs, rfl⟩

/-- The `Set.ncard` of any `k`-independent set is at most `degKIndepNum G k` on a finite type. -/
theorem IsDegKIndepSet.ncard_le_degKIndepNum [Finite V] {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : IsDegKIndepSet G k S) : S.ncard ≤ degKIndepNum G k := by
  have hfin := Set.toFinite S
  rw [Set.ncard_eq_toFinset_card S hfin]
  have hs : IsDegKIndepSet G k (hfin.toFinset : Set V) := by simpa using hS
  exact hs.card_le_degKIndepNum

/-- Upper-bound characterization of `degKIndepNum G k` on a finite vertex type. -/
theorem degKIndepNum_le_iff [Finite V] (G : SimpleGraph V) (k m : ℕ) :
    degKIndepNum G k ≤ m ↔ ∀ s : Finset V, IsDegKIndepSet G k (s : Set V) → s.card ≤ m :=
  ⟨fun hm _ hs ↦ hs.card_le_degKIndepNum.trans hm, fun h ↦
    csSup_le (nonempty_setOf_isNDegKIndepSet G k) fun _ ⟨s, hs, hcard⟩ ↦ hcard ▸ h s hs⟩

/-- Lower-bound characterization of `degKIndepNum G k` on a finite vertex type. -/
theorem le_degKIndepNum_iff [Finite V] (G : SimpleGraph V) (k m : ℕ) :
    m ≤ degKIndepNum G k ↔ ∃ s : Finset V, IsNDegKIndepSet G k m s := by
  refine ⟨fun hm ↦ ?_, fun ⟨s, hs, hcard⟩ ↦ hcard ▸ hs.card_le_degKIndepNum⟩
  obtain ⟨s, hs, hcard⟩ := exists_isNDegKIndepSet_degKIndepNum G k
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (hm.trans_eq hcard.symm)
  exact ⟨t, hs.subset (Finset.coe_subset.mpr hts), ht⟩

/-- The `0`-independence number of any graph is `0`. -/
@[simp]
theorem degKIndepNum_zero (G : SimpleGraph V) : degKIndepNum G 0 = 0 := by
  have hset : {n | ∃ s : Finset V, IsNDegKIndepSet G 0 n s} = {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isNDegKIndepSet_zero_iff,
      exists_and_right, exists_eq, true_and]
  rw [degKIndepNum_def, hset, csSup_singleton]

/-- The `1`-independence number equals Mathlib's `SimpleGraph.indepNum` unconditionally. -/
@[simp]
theorem degKIndepNum_one (G : SimpleGraph V) : degKIndepNum G 1 = G.indepNum := by
  simp only [degKIndepNum, indepNum, isNDegKIndepSet_one_iff_isNIndepSet]

/-- On a finite vertex type, `degKIndepNum G` is monotone in `k`. -/
theorem degKIndepNum_mono [Finite V] (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    degKIndepNum G k₁ ≤ degKIndepNum G k₂ :=
  csSup_le_csSup (bddAbove_setOf_isNDegKIndepSet G k₂)
    (nonempty_setOf_isNDegKIndepSet G k₁) fun _ ⟨s, hs⟩ ↦ ⟨s, hs.mono_k hk⟩

/-- On a finite vertex type, `G.indepNum ≤ degKIndepNum G k` for every `1 ≤ k`. -/
theorem indepNum_le_degKIndepNum [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.indepNum ≤ degKIndepNum G k :=
  degKIndepNum_one G ▸ degKIndepNum_mono G hk

/-- On a finite vertex type, the independence number is bounded above by the `2`-independence
number: `G.indepNum ≤ degKIndepNum G 2`. -/
theorem indepNum_le_degKIndepNum_two [Finite V] (G : SimpleGraph V) :
    G.indepNum ≤ degKIndepNum G 2 :=
  indepNum_le_degKIndepNum G (by decide)

/-- On a finite vertex type, `degKIndepNum` is antitone in the graph `G`. -/
theorem degKIndepNum_of_le [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (k : ℕ) :
    degKIndepNum G₂ k ≤ degKIndepNum G₁ k :=
  csSup_le_csSup (bddAbove_setOf_isNDegKIndepSet G₁ k)
    (nonempty_setOf_isNDegKIndepSet G₂ k) fun _ ⟨s, hs⟩ ↦ ⟨s, hs.of_le h⟩

/-- On a finite vertex type, `degKIndepNum G k` is bounded above by `Nat.card V`. -/
theorem degKIndepNum_le_natCard [Finite V] (G : SimpleGraph V) (k : ℕ) :
    degKIndepNum G k ≤ Nat.card V :=
  csSup_le (nonempty_setOf_isNDegKIndepSet G k) fun _ ⟨s, _, hcard⟩ ↦ hcard ▸ s.card_le_natCard

/-- On a `Fintype` vertex set, `degKIndepNum G k` is bounded above by `Fintype.card V`. -/
theorem degKIndepNum_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    degKIndepNum G k ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using degKIndepNum_le_natCard G k

/-- On an empty vertex type, `degKIndepNum G k = 0`. -/
@[simp]
theorem degKIndepNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    degKIndepNum G k = 0 :=
  Nat.le_zero.mp <| csSup_le (nonempty_setOf_isNDegKIndepSet G k) fun _ ⟨s, _, hcard⟩ ↦ by
    simp [s.eq_empty_of_isEmpty, ← hcard]

/-- On a finite vertex type, `degKIndepNum G k = 0` if and only if `k = 0` or `V` is empty. -/
theorem degKIndepNum_eq_zero_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    degKIndepNum G k = 0 ↔ k = 0 ∨ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hk ↦ hk ▸ degKIndepNum_zero G) fun _ ↦
    degKIndepNum_of_isEmpty G k⟩
  by_contra hne
  push Not at hne
  obtain ⟨hk, ⟨v⟩⟩ := hne
  have h1 : 1 ≤ degKIndepNum G k := by
    have hs : IsDegKIndepSet G k (({v} : Finset V) : Set V) := by
      simpa using isDegKIndepSet_singleton G (Nat.pos_of_ne_zero hk) v
    simpa using hs.card_le_degKIndepNum
  omega

/-- On any vertex type (finite or infinite), the `k`-independence number of the edgeless graph `⊥`
equals `Nat.card V` whenever `1 ≤ k`. -/
theorem degKIndepNum_bot_eq_natCard {k : ℕ} (hk : 1 ≤ k) :
    degKIndepNum (⊥ : SimpleGraph V) k = Nat.card V := by
  cases finite_or_infinite V
  · have := Fintype.ofFinite V
    refine le_antisymm (degKIndepNum_le_natCard (⊥ : SimpleGraph V) k) ?_
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact (isDegKIndepSet_bot hk _).card_le_degKIndepNum
  · rw [Nat.card_eq_zero_of_infinite, degKIndepNum_def]
    have hset : {n | ∃ s : Finset V, IsNDegKIndepSet (⊥ : SimpleGraph V) k n s} = Set.univ :=
      Set.eq_univ_of_forall fun n ↦
        (Finset.exists_card_eq n).imp fun s hs ↦ ⟨isDegKIndepSet_bot hk _, hs⟩
    rw [hset]
    exact Set.Infinite.Nat.sSup_eq_zero Set.infinite_univ

/-- On a finite vertex type, the `k`-independence number of the edgeless graph `⊥` is
`Fintype.card V` whenever `1 ≤ k`. -/
@[simp]
theorem degKIndepNum_bot [Fintype V] {k : ℕ} (hk : 1 ≤ k) :
    degKIndepNum (⊥ : SimpleGraph V) k = Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using degKIndepNum_bot_eq_natCard (V := V) hk

/-- On a finite vertex type, the `k`-independence number of `(⊤ : SimpleGraph V)ᶜ` is
`Fintype.card V` whenever `1 ≤ k`. -/
theorem degKIndepNum_compl_top [Fintype V] {k : ℕ} (hk : 1 ≤ k) :
    degKIndepNum (⊤ : SimpleGraph V)ᶜ k = Fintype.card V := by
  rw [compl_top]
  exact degKIndepNum_bot hk

/-- On a finite vertex type, the `k`-independence number of the complete graph `⊤` is
`min k (Fintype.card V)`. -/
@[simp]
theorem degKIndepNum_top [Fintype V] (k : ℕ) :
    degKIndepNum (⊤ : SimpleGraph V) k = min k (Fintype.card V) := by
  refine le_antisymm ?_ ?_
  · rw [degKIndepNum_le_iff]
    intro s hs
    rw [isDegKIndepSet_top_iff, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hs
    exact le_min hs (Finset.card_le_univ s)
  · obtain ⟨s, -, hcard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset V)) (n := min k (Fintype.card V)) (by simp)
    have hs : IsDegKIndepSet (⊤ : SimpleGraph V) k (s : Set V) := by
      rw [isDegKIndepSet_top_iff, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le, hcard]
      exact min_le_left _ _
    exact hcard ▸ hs.card_le_degKIndepNum

/-- On a finite vertex type, `degKIndepNum G k = Fintype.card V` if and only if all of `Set.univ`
is `k`-independent in `G`. -/
theorem degKIndepNum_eq_card_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    degKIndepNum G k = Fintype.card V ↔ IsDegKIndepSet G k Set.univ := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (degKIndepNum_le_card G k) ?_⟩
  · obtain ⟨s, hs, hcard⟩ := exists_isNDegKIndepSet_degKIndepNum G k
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (hcard.trans h)
    simpa [huniv] using hs
  · have huniv : IsDegKIndepSet G k ((Finset.univ : Finset V) : Set V) := by simpa using h
    simpa using huniv.card_le_degKIndepNum

/-- A graph embedding into a finite graph does not increase the `k`-independence number. -/
theorem Embedding.degKIndepNum_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (k : ℕ) : degKIndepNum G k ≤ degKIndepNum H k := by
  obtain ⟨s, hs⟩ := exists_isNDegKIndepSet_degKIndepNum G k
  have hmap : IsNDegKIndepSet H k (degKIndepNum G k) (s.map f.toEmbedding) :=
    (Embedding.isNDegKIndepSet_map_iff f).mpr hs
  exact hmap.card_eq ▸ hmap.isDegKIndepSet.card_le_degKIndepNum

/-- Graph isomorphisms preserve the `k`-independence number unconditionally. -/
theorem Iso.degKIndepNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    degKIndepNum G k = degKIndepNum H k := by
  simp only [degKIndepNum_def]
  congr 1
  ext n
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.map e.toEmbedding.toEmbedding,
      (Embedding.isNDegKIndepSet_map_iff e.toEmbedding).mpr hs⟩,
    fun ⟨t, ht⟩ ↦ ⟨t.map e.symm.toEmbedding.toEmbedding,
      (Embedding.isNDegKIndepSet_map_iff e.symm.toEmbedding).mpr ht⟩⟩

/-- The `k`-independence number of an induced subgraph is at most that of the ambient graph. -/
theorem degKIndepNum_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) (k : ℕ) :
    degKIndepNum (G.induce S) k ≤ degKIndepNum G k :=
  Embedding.degKIndepNum_le (Embedding.induce S) k

/-- On finite graphs, the `k`-independence number is additive over disjoint sums:
`degKIndepNum (G ⊕g H) k = degKIndepNum G k + degKIndepNum H k`. -/
@[simp]
theorem degKIndepNum_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    degKIndepNum (G ⊕g H) k = degKIndepNum G k + degKIndepNum H k := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hcard⟩ := exists_isNDegKIndepSet_degKIndepNum (G ⊕g H) k
    have hsplit : s = s.toLeft.disjSum s.toRight := by
      ext (v | w) <;> simp
    have hboth := (isDegKIndepSet_sum_iff G H k (s : Set (V ⊕ W))).mp hs
    have hL : (s.toLeft : Set V) = Sum.inl ⁻¹' (s : Set (V ⊕ W)) := by
      ext v
      simp
    have hR : (s.toRight : Set W) = Sum.inr ⁻¹' (s : Set (V ⊕ W)) := by
      ext w
      simp
    rw [← hcard, hsplit, Finset.card_disjSum]
    exact Nat.add_le_add (hL.symm ▸ hboth.1).card_le_degKIndepNum
      (hR.symm ▸ hboth.2).card_le_degKIndepNum
  · obtain ⟨sL, hsL, hcardL⟩ := exists_isNDegKIndepSet_degKIndepNum G k
    obtain ⟨sR, hsR, hcardR⟩ := exists_isNDegKIndepSet_degKIndepNum H k
    let s : Finset (V ⊕ W) := sL.disjSum sR
    have hs_inl : Sum.inl ⁻¹' (s : Set (V ⊕ W)) = (sL : Set V) := by
      ext v
      simp [s]
    have hs_inr : Sum.inr ⁻¹' (s : Set (V ⊕ W)) = (sR : Set W) := by
      ext w
      simp [s]
    have hs : IsDegKIndepSet (G ⊕g H) k (s : Set (V ⊕ W)) :=
      (isDegKIndepSet_sum_iff G H k (s : Set (V ⊕ W))).mpr ⟨hs_inl ▸ hsL, hs_inr ▸ hsR⟩
    have hcard : s.card = degKIndepNum G k + degKIndepNum H k := by
      simp [s, hcardL, hcardR]
    exact hcard ▸ hs.card_le_degKIndepNum

end DegKIndepNum

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness on the nontrivial complete graph `⊤ : SimpleGraph (Fin 3)`:
the pair `{0, 1}` is `2`-independent. -/
theorem isDegKIndepSet_two_top_fin_three_pair :
    IsDegKIndepSet (⊤ : SimpleGraph (Fin 3)) 2 ({0, 1} : Set (Fin 3)) :=
  isDegKIndepSet_pair (⊤ : SimpleGraph (Fin 3)) le_rfl 0 1

/-- Negative witness on the nontrivial complete graph `⊤ : SimpleGraph (Fin 3)`:
`Set.univ` is not `2`-independent (every vertex has `2` neighbors). -/
theorem not_isDegKIndepSet_two_top_fin_three_univ :
    ¬ IsDegKIndepSet (⊤ : SimpleGraph (Fin 3)) 2 (Set.univ : Set (Fin 3)) := by
  rw [isDegKIndepSet_top_iff]
  simp [show ¬ (3 : ℕ∞) ≤ 2 from by decide]

/-- Positive witness for `IsNDegKIndepSet` on `⊤ : SimpleGraph (Fin 3)`:
`({0, 1} : Finset (Fin 3))` is a `2`-element `2`-independent set. -/
theorem isNDegKIndepSet_two_top_fin_three_pair :
    IsNDegKIndepSet (⊤ : SimpleGraph (Fin 3)) 2 2 ({0, 1} : Finset (Fin 3)) :=
  ⟨by simpa using isDegKIndepSet_two_top_fin_three_pair, by decide⟩

/-- Negative witness for `IsNDegKIndepSet` on `⊤ : SimpleGraph (Fin 3)`:
`Finset.univ` is not a `3`-element `2`-independent set. -/
theorem not_isNDegKIndepSet_two_top_fin_three_univ :
    ¬ IsNDegKIndepSet (⊤ : SimpleGraph (Fin 3)) 2 3 (Finset.univ : Finset (Fin 3)) :=
  fun h ↦ not_isDegKIndepSet_two_top_fin_three_univ (by simpa using h.1)

/-- The independence number of `⊤ : SimpleGraph (Fin 3)` equals `1`. -/
theorem indepNum_top_fin_three : (⊤ : SimpleGraph (Fin 3)).indepNum = 1 := by
  rw [← degKIndepNum_one, degKIndepNum_top]
  simp

/-- The `2`-independence number of `⊤ : SimpleGraph (Fin 3)` equals `2`. -/
theorem degKIndepNum_two_top_fin_three : degKIndepNum (⊤ : SimpleGraph (Fin 3)) 2 = 2 := by
  rw [degKIndepNum_top]
  simp

/-- Strict separation on the nontrivial graph `⊤ : SimpleGraph (Fin 3)`:
`indepNum = 1 < 2 = degKIndepNum 2`. -/
theorem indepNum_lt_degKIndepNum_two_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).indepNum < degKIndepNum (⊤ : SimpleGraph (Fin 3)) 2 := by
  rw [indepNum_top_fin_three, degKIndepNum_two_top_fin_three]
  decide

end Witnesses

end PaperLib.SimpleGraph
