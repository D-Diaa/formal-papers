module

public import PaperLib.Combinatorics.GraphMinor.PumpkinVertexPacking
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Induced-Subgraph Treewidth, Discrete IVT, and Partition-Based Packing Thresholds

Under standard Lean axioms, induced-subgraph treewidth bounds, the discrete intermediate value
theorem for treewidth,
disjoint induced packing aggregation, partition-vs-disjoint-subset equivalence, the
treewidth-to-pumpkin-packing threshold predicate, and canonical (under standard Lean axioms)
treewidth-packing and
treewidth-partition predicates (all strictly (under standard Lean axioms) `Prop` predicates, never
`megatheorem`):

1. **Induced-subgraph treewidth and discrete IVT**:
   `treewidth_induce_mono`, `treewidth_induce_empty`, `treewidth_induce_insert_le`,
   `treewidth_induce_union_le_add_ncard`, `treewidth_induce_le_sdiff_add_ncard`,
   `exists_subset_of_treewidth_le_induce`, `exists_subset_treewidth_eq`.
2. **Disjoint induced packing aggregation and partition equivalence**:
   `two_mul_le_natCard_of_isVertexPumpkinPacking`, `two_mul_pumpkinVertexPack_le_natCard`,
   `isVertexPumpkinPacking_of_disjoint_of_hasPumpkinMinor`,
   `le_pumpkinVertexPack_of_disjoint_of_hasPumpkinMinor`,
   `le_pumpkinVertexPack_of_disjoint_of_le_treewidth`,
   `le_pumpkinVertexPack_of_disjoint_of_two_mul_sub_one_le_treewidth`,
   `le_pumpkinVertexPack_of_disjoint_of_two_mul_le_treewidth`,
   `exists_partition_treewidth_ge_iff_exists_disjoint`,
   `exists_partition_treewidth_ge_one`, `two_mul_le_natCard_of_disjoint_one_le_treewidth`.
3. **Exact unconditional `r = 1` duality & `IsTreewidthPumpkinPackingThreshold`**:
   `pumpkinVertexCover_one_le_two_mul_pumpkinVertexPack`,
   `treewidth_le_two_mul_pumpkinVertexPack_one`, `IsTreewidthPumpkinPackingThreshold`,
   `isTreewidthPumpkinPackingThreshold_one`,
   `one_le_pumpkinVertexPack_of_two_mul_sq_le_treewidth`.
4. **Canonical (under standard Lean axioms) treewidth-packing and partition predicates**:
   * `HasFominPumpkinPacking` (Fomin–Lokshtanov–Misra–Philip–Saurabh 2013),
   * `IsQuadraticVertexErdosPosaGapForPumpkin` (quadratic vertex-Erdős–Pósa gap for $\theta_r$),
   * `IsTreewidthPartitionPolylog`, `HasTreewidthPartitionSq`, and `HasTreewidthPartitionCu`
     (Chekuri–Chuzhoy 2013), explicitly guarded by `∀ t, 0 < f t` so division never hits `/ 0 = 0`.
5. **Non-vacuity and sharpness witnesses**:
   exact `[Nontrivial]` separation witnesses for `IsTreewidthPumpkinPackingThreshold` (`2 * k - 1`
   vs `0`, `2 * k - 2`, and `k` at `r = 2`), `IsQuadraticVertexErdosPosaGapForPumpkin` (`c = 2` vs
   `c = 0` at `r = 1`), and constant-function sharpness lower bounds for
   `IsTreewidthPartitionPolylog` via `completeGraph (Fin 3)`.

## Main declarations

* `SimpleGraph.treewidth_induce_mono`, `SimpleGraph.treewidth_induce_empty`,
  `SimpleGraph.treewidth_induce_insert_le`, `SimpleGraph.treewidth_induce_union_le_add_ncard`,
  `SimpleGraph.treewidth_induce_le_sdiff_add_ncard`,
  `SimpleGraph.exists_subset_of_treewidth_le_induce`, `SimpleGraph.exists_subset_treewidth_eq`.
* `SimpleGraph.two_mul_le_natCard_of_isVertexPumpkinPacking`,
  `SimpleGraph.isVertexPumpkinPacking_of_disjoint_of_hasPumpkinMinor`,
  `SimpleGraph.le_pumpkinVertexPack_of_disjoint_of_le_treewidth`,
  `SimpleGraph.exists_partition_treewidth_ge_iff_exists_disjoint`,
  `SimpleGraph.exists_partition_treewidth_ge_one`.
* `SimpleGraph.IsTreewidthPumpkinPackingThreshold`, `SimpleGraph.HasFominPumpkinPacking`,
  `SimpleGraph.IsQuadraticVertexErdosPosaGapForPumpkin`,
  `SimpleGraph.IsTreewidthPartitionPolylog`, `SimpleGraph.HasTreewidthPartitionSq`,
  `SimpleGraph.HasTreewidthPartitionCu`.
* `SimpleGraph.exists_nontrivial_isTreewidthPumpkinPackingThreshold_and_not`,
  `SimpleGraph.exists_nontrivial_isQuadraticVertexErdosPosaGapForPumpkin_and_not`,
  `SimpleGraph.not_isTreewidthPartitionPolylog_of_const_le`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-! ### Induced-subgraph treewidth and discrete intermediate value theorem -/

section InducedTreewidth

private theorem tw_induce_congr [Finite V] (G : SimpleGraph V) {s₁ s₂ : Set V} (h : s₁ = s₂) :
    (G.induce s₁).treewidth = (G.induce s₂).treewidth := by
  subst h; rfl

private theorem tw_induce_univ [Finite V] (G : SimpleGraph V) :
    (G.induce Set.univ).treewidth = G.treewidth :=
  Iso.treewidth_eq { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }

/-- Induced-subgraph monotonicity of `SimpleGraph.treewidth`. -/
theorem treewidth_induce_mono [Finite V] (G : SimpleGraph V) {s₁ s₂ : Set V} (h : s₁ ⊆ s₂) :
    (G.induce s₁).treewidth ≤ (G.induce s₂).treewidth :=
  (IsMinor.of_injective_of_adj (Set.inclusion_injective h) fun _ _ hadj ↦ hadj).treewidth_le

/-- The induced subgraph on the empty vertex set has treewidth `0`. -/
@[simp]
theorem treewidth_induce_empty [Finite V] (G : SimpleGraph V) :
    (G.induce ∅).treewidth = 0 :=
  treewidth_eq_zero_iff.mpr <| by ext ⟨_, hx⟩ _; exact hx.elim

/-- Inserting a single vertex into an induced subgraph increases treewidth by at most `1`. -/
theorem treewidth_induce_insert_le [Finite V] (G : SimpleGraph V) (v : V) (s : Set V) :
    (G.induce (insert v s)).treewidth ≤ (G.induce s).treewidth + 1 := by
  classical
  obtain ⟨n, T, X, hTD, hbags⟩ := (G.induce s).hasTreewidthLe_treewidth
  let emb : s → (insert v s : Set V) := Set.inclusion (Set.subset_insert v s)
  let v₀ : (insert v s : Set V) := ⟨v, Set.mem_insert v s⟩
  let Y : Fin n → Set (insert v s : Set V) := fun t ↦ insert v₀ (emb '' X t)
  rw [treewidth_le_iff]
  refine ⟨n, T, Y, ⟨hTD.isTree, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxv : x.1 = v
    · obtain ⟨t₀⟩ := hTD.isTree.1.nonempty
      exact ⟨t₀, Or.inl (Subtype.ext hxv)⟩
    · have hxs : x.1 ∈ s := (Set.mem_insert_iff.mp x.2).resolve_left hxv
      obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex ⟨x.1, hxs⟩
      exact ⟨t, Or.inr ⟨⟨x.1, hxs⟩, ht, rfl⟩⟩
  · intro x y hadj
    by_cases hxv : x.1 = v
    · have hys : y.1 ∈ s :=
        (Set.mem_insert_iff.mp y.2).resolve_left fun hy ↦ G.ne_of_adj hadj (hxv.trans hy.symm)
      obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex ⟨y.1, hys⟩
      exact ⟨t, Or.inl (Subtype.ext hxv), Or.inr ⟨⟨y.1, hys⟩, ht, rfl⟩⟩
    · have hxs : x.1 ∈ s := (Set.mem_insert_iff.mp x.2).resolve_left hxv
      by_cases hyv : y.1 = v
      · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex ⟨x.1, hxs⟩
        exact ⟨t, Or.inr ⟨⟨x.1, hxs⟩, ht, rfl⟩, Or.inl (Subtype.ext hyv)⟩
      · have hys : y.1 ∈ s := (Set.mem_insert_iff.mp y.2).resolve_left hyv
        obtain ⟨t, htx, hty⟩ := hTD.exists_bag_of_adj (u := ⟨x.1, hxs⟩) (v := ⟨y.1, hys⟩) hadj
        exact ⟨t, Or.inr ⟨⟨x.1, hxs⟩, htx, rfl⟩, Or.inr ⟨⟨y.1, hys⟩, hty, rfl⟩⟩
  · intro x
    by_cases hxv : x.1 = v
    · have hset : {t : Fin n | x ∈ Y t} = Set.univ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact Or.inl (Subtype.ext hxv)
      rw [hset]
      let e : T.induce Set.univ ≃g T :=
        { toEquiv := Equiv.Set.univ (Fin n), map_rel_iff' := Iff.rfl }
      exact e.preconnected_iff.mpr hTD.isTree.1.preconnected
    · have hxs : x.1 ∈ s := (Set.mem_insert_iff.mp x.2).resolve_left hxv
      have hset : {t : Fin n | x ∈ Y t} = {t : Fin n | (⟨x.1, hxs⟩ : s) ∈ X t} := by
        ext t
        constructor
        · rintro (hxeq | ⟨z, hz, hzx⟩)
          · exact (hxv (congrArg Subtype.val hxeq)).elim
          · have hzx' : emb z = emb ⟨x.1, hxs⟩ := hzx
            exact (Set.inclusion_injective (Set.subset_insert v s) hzx') ▸ hz
        · intro ht; exact Or.inr ⟨⟨x.1, hxs⟩, ht, rfl⟩
      rw [hset]
      exact hTD.preconnected_fiber ⟨x.1, hxs⟩
  · refine ⟨Set.toFinite _, ?_⟩
    calc (Y t).ncard
        ≤ (emb '' X t).ncard + 1 := Set.ncard_insert_le v₀ (emb '' X t)
      _ = (X t).ncard + 1 := by
          rw [Set.ncard_image_of_injective _ (Set.inclusion_injective (Set.subset_insert v s))]
      _ ≤ (G.induce s).treewidth + 1 + 1 := Nat.add_le_add_right (hbags t).2 1

/-- Adding a set `t` of vertices to an induced subgraph `G.induce s` increases treewidth by at
most `t.ncard`. -/
theorem treewidth_induce_union_le_add_ncard [Finite V] (G : SimpleGraph V) (s t : Set V) :
    (G.induce (s ∪ t)).treewidth ≤ (G.induce s).treewidth + t.ncard := by
  classical
  have hfin : t.Finite := Set.toFinite t
  have haux : ∀ F : Finset V,
      (G.induce (s ∪ (F : Set V))).treewidth ≤ (G.induce s).treewidth + F.card := by
    intro F
    induction F using Finset.induction with
    | empty =>
      rw [Finset.card_empty, Nat.add_zero,
        tw_induce_congr G (show s ∪ ((∅ : Finset V) : Set V) = s by simp)]
    | @insert x F hx ih =>
      rw [Finset.card_insert_of_notMem hx,
        tw_induce_congr G (show s ∪ (insert x F : Finset V) = insert x (s ∪ F) by
          rw [Finset.coe_insert, Set.union_insert])]
      exact (G.treewidth_induce_insert_le x (s ∪ (F : Set V))).trans (Nat.add_le_add_right ih 1)
  have h := haux hfin.toFinset
  rw [tw_induce_congr G (show s ∪ (hfin.toFinset : Set V) = s ∪ t by
    rw [Set.Finite.coe_toFinset])] at h
  rwa [Set.ncard_eq_toFinset_card t hfin]

/-- Deleting a set `S` from an induced subgraph `G.induce U` reduces treewidth by at most
`S.ncard`. -/
theorem treewidth_induce_le_sdiff_add_ncard [Finite V] (G : SimpleGraph V) (U S : Set V) :
    (G.induce U).treewidth ≤ (G.induce (U \ S)).treewidth + S.ncard :=
  (G.treewidth_induce_mono (by rw [Set.sdiff_union_self]; exact Set.subset_union_left)).trans
    (G.treewidth_induce_union_le_add_ncard (U \ S) S)

private theorem tw_le_compl_add_ncard [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.treewidth ≤ (G.induce Sᶜ).treewidth + S.ncard := by
  have h := G.treewidth_induce_union_le_add_ncard Sᶜ S
  rwa [tw_induce_congr G (Set.compl_union_self S), tw_induce_univ] at h

/-- **Discrete intermediate value theorem for treewidth** on an induced subgraph: for every
`t ≤ (G.induce U).treewidth`, there exists a subset `s ⊆ U` with `(G.induce s).treewidth = t`. -/
theorem exists_subset_of_treewidth_le_induce [Finite V] (G : SimpleGraph V) {U : Set V} {t : ℕ}
    (ht : t ≤ (G.induce U).treewidth) :
    ∃ s ⊆ U, (G.induce s).treewidth = t := by
  classical
  have haux : ∀ F : Finset V, ∀ m ≤ (G.induce (F : Set V)).treewidth,
      ∃ s ⊆ (F : Set V), (G.induce s).treewidth = m := by
    intro F
    induction F using Finset.induction with
    | empty =>
      intro m hm
      rw [tw_induce_congr G Finset.coe_empty, treewidth_induce_empty] at hm
      exact ⟨∅, Set.empty_subset _, by rw [treewidth_induce_empty]; omega⟩
    | @insert x F _ ih =>
      intro m hm
      rw [tw_induce_congr G (Finset.coe_insert x F)] at hm
      by_cases hm' : m ≤ (G.induce (F : Set V)).treewidth
      · obtain ⟨s, hsF, hsm⟩ := ih m hm'
        exact ⟨s, hsF.trans (by rw [Finset.coe_insert]; exact Set.subset_insert x _), hsm⟩
      · have hstep := G.treewidth_induce_insert_le x (F : Set V)
        refine ⟨(insert x F : Finset V), Set.Subset.rfl, ?_⟩
        rw [tw_induce_congr G (Finset.coe_insert x F)]
        omega
  have hfin : U.Finite := Set.toFinite U
  obtain ⟨s, hs, htw⟩ := haux hfin.toFinset t
    (by rwa [tw_induce_congr G (Set.Finite.coe_toFinset hfin)])
  exact ⟨s, by rwa [Set.Finite.coe_toFinset] at hs, htw⟩

/-- **Discrete intermediate value theorem for treewidth**: for every `t ≤ G.treewidth`, there
exists a vertex subset `s : Set V` with `(G.induce s).treewidth = t`. -/
theorem exists_subset_treewidth_eq [Finite V] (G : SimpleGraph V) {t : ℕ}
    (ht : t ≤ G.treewidth) : ∃ s : Set V, (G.induce s).treewidth = t := by
  obtain ⟨s, -, hs⟩ := G.exists_subset_of_treewidth_le_induce (U := Set.univ) (t := t)
    (by rw [tw_induce_univ]; exact ht)
  exact ⟨s, hs⟩

end InducedTreewidth

/-! ### Disjoint induced packing aggregation and partition equivalence -/

section DisjointAggregation

/-- Every vertex $\theta_r$-packing of size `k` requires at least `2 * k` distinct vertices. -/
theorem two_mul_le_natCard_of_isVertexPumpkinPacking [Finite V] {G : SimpleGraph V} {r k : ℕ}
    (h : G.IsVertexPumpkinPacking r k) : 2 * k ≤ Nat.card V := by
  obtain ⟨A, B, hM, hD⟩ := h
  let f : Fin k ⊕ Fin k → V := Sum.elim (fun i ↦ (hM i).nonempty_left.some)
    (fun i ↦ (hM i).nonempty_right.some)
  let idx : Fin k ⊕ Fin k → Fin k := Sum.elim id id
  have hmem : ∀ z, f z ∈ A (idx z) ∪ B (idx z) := fun z ↦ by
    cases z with
    | inl i => exact Or.inl (hM i).nonempty_left.some_mem
    | inr i => exact Or.inr (hM i).nonempty_right.some_mem
  have hinj : Function.Injective f := fun x y hxy ↦ by
    by_cases hij : idx x = idx y
    · cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl hij
        | inr j =>
          dsimp only [idx, Sum.elim_inl, Sum.elim_inr, id] at hij; subst hij
          dsimp only [f, Sum.elim_inl, Sum.elim_inr] at hxy
          exact (Set.disjoint_left.mp (hM i).disjoint
            (hM i).nonempty_left.some_mem (hxy ▸ (hM i).nonempty_right.some_mem)).elim
      | inr i =>
        cases y with
        | inl j =>
          dsimp only [idx, Sum.elim_inl, Sum.elim_inr, id] at hij; subst hij
          dsimp only [f, Sum.elim_inl, Sum.elim_inr] at hxy
          exact (Set.disjoint_left.mp (hM i).disjoint.symm
            (hM i).nonempty_right.some_mem (hxy ▸ (hM i).nonempty_left.some_mem)).elim
        | inr j => exact congrArg Sum.inr hij
    · exact (Set.disjoint_left.mp (hD hij) (hmem x) (hxy ▸ hmem y)).elim
  have hle : (Set.univ : Set (Fin k ⊕ Fin k)).ncard ≤ (Set.univ : Set V).ncard :=
    Set.ncard_le_ncard_of_injOn f (fun _ _ ↦ Set.mem_univ _) hinj.injOn Set.finite_univ
  rw [Set.ncard_univ, Set.ncard_univ, Nat.card_sum, Nat.card_fin] at hle
  omega

/-- On a finite graph, `2 * G.pumpkinVertexPack r ≤ Nat.card V` for every `r`. -/
theorem two_mul_pumpkinVertexPack_le_natCard [Finite V] (G : SimpleGraph V) (r : ℕ) :
    2 * G.pumpkinVertexPack r ≤ Nat.card V :=
  two_mul_le_natCard_of_isVertexPumpkinPacking (G.isVertexPumpkinPacking_pumpkinVertexPack r)

/-- Any family of `k` pairwise disjoint vertex subsets whose induced subgraphs each contain a
$\theta_r$-minor yields a vertex $\theta_r$-packing of size `k` in `G`. -/
theorem isVertexPumpkinPacking_of_disjoint_of_hasPumpkinMinor {G : SimpleGraph V} {r k : ℕ}
    {U : Fin k → Set V} (hD : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hminor : ∀ i, (G.induce (U i)).HasPumpkinMinor r) :
    G.IsVertexPumpkinPacking r k := by
  classical
  let A : Fin k → Set V := fun i ↦ Subtype.val '' (hminor i).choose
  let B : Fin k → Set V := fun i ↦ Subtype.val '' (hminor i).choose_spec.choose
  refine ⟨A, B, fun i ↦ (hminor i).choose_spec.choose_spec.map_induce, fun i j hij ↦ ?_⟩
  dsimp only
  refine (hD hij).mono ?_ ?_ <;> (rintro _ (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact x.2)

/-- Packing lower bound from `k` pairwise disjoint induced subgraphs each containing a
$\theta_r$-minor. -/
theorem le_pumpkinVertexPack_of_disjoint_of_hasPumpkinMinor [Finite V] {G : SimpleGraph V}
    {r k : ℕ} {U : Fin k → Set V} (hD : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hminor : ∀ i, (G.induce (U i)).HasPumpkinMinor r) :
    k ≤ G.pumpkinVertexPack r :=
  le_pumpkinVertexPack_iff.mpr (isVertexPumpkinPacking_of_disjoint_of_hasPumpkinMinor hD hminor)

/-- Packing lower bound from `k` pairwise disjoint induced subgraphs each of treewidth at least
`r` (`1 ≤ r`, sharp via Reed–Wood Lemma 3.2). -/
theorem le_pumpkinVertexPack_of_disjoint_of_le_treewidth [Finite V] {G : SimpleGraph V}
    {r k : ℕ} (hr : 1 ≤ r) {U : Fin k → Set V}
    (hD : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (htw : ∀ i, r ≤ (G.induce (U i)).treewidth) :
    k ≤ G.pumpkinVertexPack r :=
  le_pumpkinVertexPack_of_disjoint_of_hasPumpkinMinor hD fun i ↦
    hasPumpkinMinor_of_le_treewidth (G.induce (U i)) hr (htw i)

/-- Packing lower bound from `k` pairwise disjoint induced subgraphs each of treewidth at least
`2 * r - 1` (`1 ≤ r`). -/
theorem le_pumpkinVertexPack_of_disjoint_of_two_mul_sub_one_le_treewidth [Finite V]
    {G : SimpleGraph V} {r k : ℕ} (hr : 1 ≤ r) {U : Fin k → Set V}
    (hD : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (htw : ∀ i, 2 * r - 1 ≤ (G.induce (U i)).treewidth) :
    k ≤ G.pumpkinVertexPack r :=
  le_pumpkinVertexPack_of_disjoint_of_le_treewidth hr hD fun i ↦
    le_trans (by omega : r ≤ 2 * r - 1) (htw i)

/-- Packing lower bound from `k` pairwise disjoint induced subgraphs each of treewidth at least
`2 * r` (`1 ≤ r`). -/
theorem le_pumpkinVertexPack_of_disjoint_of_two_mul_le_treewidth [Finite V] {G : SimpleGraph V}
    {r k : ℕ} (hr : 1 ≤ r) {U : Fin k → Set V}
    (hD : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (htw : ∀ i, 2 * r ≤ (G.induce (U i)).treewidth) :
    k ≤ G.pumpkinVertexPack r :=
  le_pumpkinVertexPack_of_disjoint_of_le_treewidth hr hD fun i ↦
    le_trans (by omega : r ≤ 2 * r) (htw i)

/-- For `1 ≤ h`, admitting a full vertex partition into `h` parts of induced treewidth `≥ p` is
equivalent to admitting `h` pairwise disjoint vertex subsets of induced treewidth `≥ p`. -/
theorem exists_partition_treewidth_ge_iff_exists_disjoint [Finite V] (G : SimpleGraph V)
    {h p : ℕ} (hh : 1 ≤ h) :
    (∃ U : Fin h → Set V, Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
        (⋃ i, U i) = Set.univ ∧ ∀ i, p ≤ (G.induce (U i)).treewidth) ↔
      (∃ U : Fin h → Set V, Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
        ∀ i, p ≤ (G.induce (U i)).treewidth) := by
  classical
  refine ⟨fun ⟨U, hD, _, htw⟩ ↦ ⟨U, hD, htw⟩, fun ⟨U, hD, htw⟩ ↦ ?_⟩
  let i₀ : Fin h := ⟨0, hh⟩
  let R : Set V := (⋃ i, U i)ᶜ
  have hDR : ∀ j : Fin h, Disjoint R (U j) := fun j ↦
    Set.disjoint_left.mpr fun x hxR hxj ↦ hxR (Set.mem_iUnion.mpr ⟨j, hxj⟩)
  let W : Fin h → Set V := fun i ↦ if i = i₀ then U i₀ ∪ R else U i
  refine ⟨W, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
  · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact (hij (hi.trans hj.symm)).elim
    · simp only [W, hi, hj, ↓reduceIte]; subst hi; exact (hD hij).union_left (hDR j)
    · simp only [W, hi, hj, ↓reduceIte]; subst hj; exact (hD hij).union_right (hDR i).symm
    · simp only [W, hi, hj, ↓reduceIte]; exact hD hij
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      refine ⟨i, ?_⟩
      dsimp only [W]; split_ifs with h0
      · subst h0; exact Or.inl hi
      · exact hi
    · exact ⟨i₀, by dsimp only [W]; simp only [↓reduceIte]; exact Or.inr hx⟩
  · by_cases h0 : i = i₀
    · rw [tw_induce_congr G (show W i = U i₀ ∪ R by simp only [W, h0, ↓reduceIte])]
      exact (htw i₀).trans (G.treewidth_induce_mono Set.subset_union_left)
    · rw [tw_induce_congr G (show W i = U i by simp only [W, h0, ↓reduceIte])]
      exact htw i

/-- Unconditional `h = 1` base case for treewidth partitions: if `p ≤ G.treewidth`, the trivial
1-part partition `fun _ ↦ Set.univ` has induced treewidth at least `p`. -/
theorem exists_partition_treewidth_ge_one [Finite V] (G : SimpleGraph V) {p : ℕ}
    (hp : p ≤ G.treewidth) :
    ∃ U : Fin 1 → Set V, Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
      (⋃ i, U i) = Set.univ ∧ ∀ i, p ≤ (G.induce (U i)).treewidth :=
  ⟨fun _ ↦ Set.univ, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    Set.iUnion_const Set.univ, fun _ ↦ by simpa [tw_induce_univ] using hp⟩

/-- Every family of `h` pairwise disjoint vertex subsets whose induced subgraphs each have
treewidth at least `1` requires at least `2 * h` vertices. -/
theorem two_mul_le_natCard_of_disjoint_one_le_treewidth [Finite V] {G : SimpleGraph V} {h : ℕ}
    {U : Fin h → Set V} (hD : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (htw : ∀ i, 1 ≤ (G.induce (U i)).treewidth) :
    2 * h ≤ Nat.card V :=
  two_mul_le_natCard_of_isVertexPumpkinPacking <|
    isVertexPumpkinPacking_of_disjoint_of_hasPumpkinMinor hD fun i ↦
      hasPumpkinMinor_of_le_treewidth (G.induce (U i)) le_rfl (htw i)

end DisjointAggregation

/-! ### Exact unconditional `r = 1` duality and treewidth packing threshold -/

section MatchingBaseCase

private lemma isVertexPumpkinModel_one_pair {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.IsVertexPumpkinModel 1 {u} {v} := by
  have hsing : ∀ w : V, (G.induce ({w} : Set V)).Connected := fun w ↦
    (connected_iff _).mpr ⟨fun a b ↦ by rw [Subtype.ext (a.2.trans b.2.symm)], ⟨⟨w, rfl⟩⟩⟩
  refine ⟨⟨u, rfl⟩, ⟨v, rfl⟩, hsing u, hsing v, Set.disjoint_singleton.mpr (G.ne_of_adj h), ?_⟩
  exact Set.one_le_encard_iff_nonempty.mpr ⟨s(u, v), G.mem_edgeSet.mpr h, u, rfl, v, rfl, rfl⟩

private theorem exists_edge_cover_ncard_le_two_mul_pack [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, S.ncard ≤ 2 * G.pumpkinVertexPack 1 ∧
      ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S ∨ y ∈ S := by
  classical
  set p := G.pumpkinVertexPack 1
  obtain ⟨A, B, hM, hD⟩ := G.isVertexPumpkinPacking_pumpkinVertexPack 1
  let pick : Fin p → V × V := fun i ↦
    let h := (hM i).exists_adj_cross le_rfl; (h.choose, h.choose_spec.2.choose)
  have hpickA : ∀ i, (pick i).1 ∈ A i := fun i ↦ ((hM i).exists_adj_cross le_rfl).choose_spec.1
  have hpickB : ∀ i, (pick i).2 ∈ B i := fun i ↦
    ((hM i).exists_adj_cross le_rfl).choose_spec.2.choose_spec.1
  have hpickAdj : ∀ i, G.Adj (pick i).1 (pick i).2 := fun i ↦
    ((hM i).exists_adj_cross le_rfl).choose_spec.2.choose_spec.2
  let S : Set V := Set.range (fun i ↦ (pick i).1) ∪ Set.range (fun i ↦ (pick i).2)
  refine ⟨S, ?_, ?_⟩
  · have hrange : ∀ g : Fin p → V, (Set.range g).ncard ≤ p := fun g ↦ by
      simpa [Set.image_univ, Set.ncard_univ, Nat.card_fin] using
        Set.ncard_image_le (f := g) (s := (Set.univ : Set (Fin p))) Set.finite_univ
    calc S.ncard
        ≤ (Set.range (fun i ↦ (pick i).1)).ncard + (Set.range (fun i ↦ (pick i).2)).ncard :=
          Set.ncard_union_le _ _
      _ ≤ p + p := Nat.add_le_add (hrange _) (hrange _)
      _ = 2 * p := (Nat.two_mul p).symm
  · intro x y hxy
    by_contra hnot; push Not at hnot; obtain ⟨hxS, hyS⟩ := hnot
    have hdisj_last : ∀ i₀ : Fin p,
        Disjoint (({(pick i₀).1} : Set V) ∪ {(pick i₀).2}) (({x} : Set V) ∪ {y}) := by
      intro i₀; refine Set.disjoint_left.mpr ?_
      rintro z (rfl | rfl) (rfl | rfl)
      exacts [hxS (Or.inl ⟨i₀, rfl⟩), hyS (Or.inl ⟨i₀, rfl⟩),
        hxS (Or.inr ⟨i₀, rfl⟩), hyS (Or.inr ⟨i₀, rfl⟩)]
    let A' : Fin (p + 1) → Set V := Fin.snoc (fun i : Fin p ↦ {(pick i).1}) {x}
    let B' : Fin (p + 1) → Set V := Fin.snoc (fun i : Fin p ↦ {(pick i).2}) {y}
    have hpack : G.IsVertexPumpkinPacking 1 (p + 1) := by
      refine ⟨A', B', fun i ↦ ?_, fun i j ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · simpa [A', B', Fin.snoc_last] using isVertexPumpkinModel_one_pair hxy
        · simpa [A', B', Fin.snoc_castSucc] using isVertexPumpkinModel_one_pair (hpickAdj i₀)
      · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;>
          refine Fin.lastCases (fun hij ↦ ?_) (fun j₀ hij ↦ ?_) j
        · exact (hij rfl).elim
        · simpa [A', B', Fin.snoc_last, Fin.snoc_castSucc] using (hdisj_last j₀).symm
        · simpa [A', B', Fin.snoc_last, Fin.snoc_castSucc] using hdisj_last i₀
        · have hij' : i₀ ≠ j₀ := fun h ↦ hij (congrArg Fin.castSucc h)
          have hsub : ∀ i₁ : Fin p,
              ({(pick i₁).1} : Set V) ∪ {(pick i₁).2} ⊆ A i₁ ∪ B i₁ := fun i₁ ↦
            Set.union_subset_union (Set.singleton_subset_iff.mpr (hpickA i₁))
              (Set.singleton_subset_iff.mpr (hpickB i₁))
          simpa [A', B', Fin.snoc_castSucc] using (hD hij').mono (hsub i₀) (hsub j₀)
    have hle : p + 1 ≤ p := le_pumpkinVertexPack_iff.mpr hpack
    omega

/-- Unconditional 2-approximation for `r = 1`: `G.pumpkinVertexCover 1 ≤ 2 * G.pumpkinVertexPack 1`
(the endpoints of a maximum matching cover every edge and hence every $\theta_1$-model). -/
theorem pumpkinVertexCover_one_le_two_mul_pumpkinVertexPack [Finite V] (G : SimpleGraph V) :
    G.pumpkinVertexCover 1 ≤ 2 * G.pumpkinVertexPack 1 := by
  obtain ⟨S, hcard, hcov⟩ := exists_edge_cover_ncard_le_two_mul_pack G
  have hhit : G.IsPumpkinVertexHittingSet 1 S := fun A B hAB ↦ by
    obtain ⟨u, huA, v, hvB, huv⟩ := hAB.exists_adj_cross le_rfl
    rcases hcov huv with huS | hvS
    · exact ⟨u, huS, Or.inl huA⟩
    · exact ⟨v, hvS, Or.inr hvB⟩
  exact hhit.pumpkinVertexCover_le.trans hcard

/-- Unconditional sharp treewidth bound for `r = 1`: `G.treewidth ≤ 2 * G.pumpkinVertexPack 1`
(deleting the endpoints of a maximum matching leaves an edgeless graph of treewidth `0`). -/
theorem treewidth_le_two_mul_pumpkinVertexPack_one [Finite V] (G : SimpleGraph V) :
    G.treewidth ≤ 2 * G.pumpkinVertexPack 1 := by
  obtain ⟨S, hcard, hcov⟩ := exists_edge_cover_ncard_le_two_mul_pack G
  have hbot : G.induce Sᶜ = ⊥ := by
    ext x y
    simp only [induce_adj, bot_adj, iff_false]
    intro hadj; rcases hcov hadj with hx | hy
    · exact x.2 hx
    · exact y.2 hy
  calc G.treewidth
      ≤ (G.induce Sᶜ).treewidth + S.ncard := tw_le_compl_add_ncard G S
    _ = S.ncard := by rw [hbot, treewidth_bot, Nat.zero_add]
    _ ≤ 2 * G.pumpkinVertexPack 1 := hcard

end MatchingBaseCase

/-! ### Treewidth packing threshold predicate -/

section PackingThreshold

/-- A function `h : ℕ → ℕ` is a *treewidth packing threshold for $\theta_r$* if every finite
simple graph `G` on `V : Type` with `h k ≤ G.treewidth` (`1 ≤ k`) contains at least `k`
vertex-disjoint $\theta_r$-models. -/
def IsTreewidthPumpkinPackingThreshold (r : ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (k : ℕ),
    1 ≤ k → h k ≤ G.treewidth → k ≤ G.pumpkinVertexPack r

/-- Definitional expansion of `SimpleGraph.IsTreewidthPumpkinPackingThreshold`. -/
lemma isTreewidthPumpkinPackingThreshold_def (r : ℕ) (h : ℕ → ℕ) :
    IsTreewidthPumpkinPackingThreshold r h =
      ∀ (V : Type) [Finite V] (G : SimpleGraph V) (k : ℕ),
        1 ≤ k → h k ≤ G.treewidth → k ≤ G.pumpkinVertexPack r := rfl

/-- Characterization of `SimpleGraph.IsTreewidthPumpkinPackingThreshold`. -/
@[simp, grind =]
lemma isTreewidthPumpkinPackingThreshold_iff {r : ℕ} {h : ℕ → ℕ} :
    IsTreewidthPumpkinPackingThreshold r h ↔
      ∀ (V : Type) [Finite V] (G : SimpleGraph V) (k : ℕ),
        1 ≤ k → h k ≤ G.treewidth → k ≤ G.pumpkinVertexPack r := Iff.rfl

/-- Universe-polymorphic application of `IsTreewidthPumpkinPackingThreshold` via
`Finite.equivFin`. -/
theorem IsTreewidthPumpkinPackingThreshold.le_pumpkinVertexPack.{u} {r : ℕ} {h : ℕ → ℕ}
    (ht : IsTreewidthPumpkinPackingThreshold r h) {V : Type u} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) (htw : h k ≤ G.treewidth) :
    k ≤ G.pumpkinVertexPack r := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let φ : G ≃g G.map e := Iso.map e G
  have hle := ht (Fin (Nat.card V)) (G.map e) k hk (by rwa [← φ.treewidth_eq])
  rwa [φ.pumpkinVertexPack_eq r] at hle

/-- Contrapositive form: if `G.pumpkinVertexPack r < k` (`1 ≤ k`), then `G.treewidth < h k`. -/
theorem IsTreewidthPumpkinPackingThreshold.treewidth_lt_of_pumpkinVertexPack_lt.{u}
    {r : ℕ} {h : ℕ → ℕ} (ht : IsTreewidthPumpkinPackingThreshold r h)
    {V : Type u} [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (hlt : G.pumpkinVertexPack r < k) : G.treewidth < h k := by
  by_contra hge
  have hle := ht.le_pumpkinVertexPack G hk (by omega)
  omega

/-- Contrapositive at the exact packing number: `G.pumpkinVertexPack r = k → tw(G) < h (k + 1)`. -/
theorem IsTreewidthPumpkinPackingThreshold.treewidth_lt_succ.{u} {r : ℕ} {h : ℕ → ℕ}
    (ht : IsTreewidthPumpkinPackingThreshold r h) {V : Type u} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hpack : G.pumpkinVertexPack r = k) : G.treewidth < h (k + 1) :=
  ht.treewidth_lt_of_pumpkinVertexPack_lt G (Nat.succ_pos k) (by omega)

/-- Monotonicity of `IsTreewidthPumpkinPackingThreshold` in the threshold function. -/
theorem IsTreewidthPumpkinPackingThreshold.mono {r : ℕ} {h₁ h₂ : ℕ → ℕ}
    (ht : IsTreewidthPumpkinPackingThreshold r h₁) (hle : ∀ k, 1 ≤ k → h₁ k ≤ h₂ k) :
    IsTreewidthPumpkinPackingThreshold r h₂ :=
  fun V _ G k hk htw ↦ ht V G k hk ((hle k hk).trans htw)

/-- Exact unconditional treewidth packing threshold for `r = 1`: `2 * k - 1 ≤ G.treewidth` forces
`k ≤ G.pumpkinVertexPack 1` (sharp on `completeGraph (Fin (2 * k - 1))`). -/
theorem isTreewidthPumpkinPackingThreshold_one :
    IsTreewidthPumpkinPackingThreshold 1 (fun k ↦ 2 * k - 1) := by
  intro V _ G k hk htw
  dsimp only at htw
  have hbd := G.treewidth_le_two_mul_pumpkinVertexPack_one
  omega

/-- Unconditional `k = 1` quadratic base case (via Reed–Wood Lemma 3.2): for `1 ≤ r`,
`2 * 1 ^ 2 * r ^ 2 ≤ G.treewidth` implies `1 ≤ G.pumpkinVertexPack r`. -/
theorem one_le_pumpkinVertexPack_of_two_mul_sq_le_treewidth [Finite V] (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) (htw : 2 * 1 ^ 2 * r ^ 2 ≤ G.treewidth) :
    1 ≤ G.pumpkinVertexPack r := by
  have hle : r ≤ 2 * 1 ^ 2 * r ^ 2 := by
    calc r = r * 1 := (Nat.mul_one r).symm
      _ ≤ r * r := Nat.mul_le_mul_left r hr
      _ = r ^ 2 := (pow_two r).symm
      _ ≤ 2 * 1 ^ 2 * r ^ 2 := by
          simpa only [one_pow, mul_one] using Nat.le_mul_of_pos_left (r ^ 2) (by decide : 0 < 2)
  exact one_le_pumpkinVertexPack_of_le_treewidth G hr (hle.trans htw)

end PackingThreshold

/-! ### Canonical (under standard Lean axioms) external-pillar predicates -/

section ExternalPillars

/-- **Quadratic treewidth-to-pumpkin packing** (Fomin–Lokshtanov–Misra–Philip–Saurabh 2013):
every finite simple graph with `2 * k ^ 2 * r ^ 2 ≤ G.treewidth` (`1 ≤ k`, `1 ≤ r`) contains at
least `k` vertex-disjoint models of $\theta_r$. Formulated strictly as a (under standard Lean
axioms)
`Prop`. -/
def HasFominPumpkinPacking : Prop :=
  ∀ (k r : ℕ), 1 ≤ k → 1 ≤ r → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    2 * k ^ 2 * r ^ 2 ≤ G.treewidth → k ≤ G.pumpkinVertexPack r

/-- Definitional expansion of `SimpleGraph.HasFominPumpkinPacking`. -/
lemma hasFominPumpkinPacking_def :
    HasFominPumpkinPacking =
      ∀ (k r : ℕ), 1 ≤ k → 1 ≤ r → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        2 * k ^ 2 * r ^ 2 ≤ G.treewidth → k ≤ G.pumpkinVertexPack r := rfl

/-- Characterization of `SimpleGraph.HasFominPumpkinPacking`. -/
@[simp, grind =]
lemma hasFominPumpkinPacking_iff :
    HasFominPumpkinPacking ↔
      ∀ (k r : ℕ), 1 ≤ k → 1 ≤ r → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        2 * k ^ 2 * r ^ 2 ≤ G.treewidth → k ≤ G.pumpkinVertexPack r := Iff.rfl

/-- `HasFominPumpkinPacking` yields a quadratic treewidth packing threshold for every `1 ≤ r`. -/
theorem HasFominPumpkinPacking.isTreewidthPumpkinPackingThreshold
    (hF : HasFominPumpkinPacking) {r : ℕ} (hr : 1 ≤ r) :
    IsTreewidthPumpkinPackingThreshold r (fun k ↦ 2 * k ^ 2 * r ^ 2) :=
  fun V _ G k hk htw ↦ hF k r hk hr V G htw

/-- Universe-polymorphic application of `HasFominPumpkinPacking`. -/
theorem HasFominPumpkinPacking.le_pumpkinVertexPack.{u} (hF : HasFominPumpkinPacking)
    {V : Type u} [Finite V] (G : SimpleGraph V) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (htw : 2 * k ^ 2 * r ^ 2 ≤ G.treewidth) : k ≤ G.pumpkinVertexPack r :=
  (hF.isTreewidthPumpkinPackingThreshold hr).le_pumpkinVertexPack G hk htw

/-- **Quadratic vertex-Erdős–Pósa gap for $\theta_r$**:
`G.pumpkinVertexCover r ≤ c * (G.pumpkinVertexPack r) ^ 2 * r ^ 2` for every finite graph `G`. -/
def IsQuadraticVertexErdosPosaGapForPumpkin (r c : ℕ) : Prop :=
  IsVertexErdosPosaGapForPumpkin r (fun k ↦ c * k ^ 2 * r ^ 2)

/-- Definitional expansion of `SimpleGraph.IsQuadraticVertexErdosPosaGapForPumpkin`. -/
lemma isQuadraticVertexErdosPosaGapForPumpkin_def (r c : ℕ) :
    IsQuadraticVertexErdosPosaGapForPumpkin r c =
      IsVertexErdosPosaGapForPumpkin r (fun k ↦ c * k ^ 2 * r ^ 2) := rfl

/-- Characterization of `SimpleGraph.IsQuadraticVertexErdosPosaGapForPumpkin`. -/
@[simp, grind =]
lemma isQuadraticVertexErdosPosaGapForPumpkin_iff {r c : ℕ} :
    IsQuadraticVertexErdosPosaGapForPumpkin r c ↔
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        G.pumpkinVertexCover r ≤ c * (G.pumpkinVertexPack r) ^ 2 * r ^ 2 := Iff.rfl

/-- Universe-polymorphic application of `IsQuadraticVertexErdosPosaGapForPumpkin`. -/
theorem IsQuadraticVertexErdosPosaGapForPumpkin.apply.{u} {r c : ℕ}
    (h : IsQuadraticVertexErdosPosaGapForPumpkin r c) {V : Type u} [Finite V]
    (G : SimpleGraph V) : G.pumpkinVertexCover r ≤ c * (G.pumpkinVertexPack r) ^ 2 * r ^ 2 :=
  IsVertexErdosPosaGapForPumpkin.apply h G

/-- Monotonicity of `IsQuadraticVertexErdosPosaGapForPumpkin` in the constant `c`. -/
theorem IsQuadraticVertexErdosPosaGapForPumpkin.mono {r c₁ c₂ : ℕ}
    (h : IsQuadraticVertexErdosPosaGapForPumpkin r c₁) (hc : c₁ ≤ c₂) :
    IsQuadraticVertexErdosPosaGapForPumpkin r c₂ := fun V _ G ↦
  (h V G).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))

/-- Unconditional positive witness for `IsQuadraticVertexErdosPosaGapForPumpkin`: at `r = 1`,
constant `c = 2` holds for every finite graph `G`. -/
theorem isQuadraticVertexErdosPosaGapForPumpkin_one_two :
    IsQuadraticVertexErdosPosaGapForPumpkin 1 2 := by
  intro V _ G
  set p := G.pumpkinVertexPack 1
  have hp : p ≤ p ^ 2 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · calc p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * p := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hp0)
        _ = p ^ 2 := (pow_two p).symm
  calc G.pumpkinVertexCover 1
      ≤ 2 * p := G.pumpkinVertexCover_one_le_two_mul_pumpkinVertexPack
    _ ≤ 2 * p ^ 2 := Nat.mul_le_mul_left 2 hp
    _ = 2 * p ^ 2 * 1 ^ 2 := by simp

/-- For `t ≥ 2`, `1 ≤ log₂(t)`. -/
theorem one_le_logb_two_nat {t : ℕ} (ht : 2 ≤ t) : (1 : ℝ) ≤ Real.logb 2 (t : ℝ) := by
  have h2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
    _ ≤ Real.logb 2 (t : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

/-- For `t ≥ 2`, `0 < log₂(t)`. -/
theorem logb_two_nat_pos {t : ℕ} (ht : 2 ≤ t) : (0 : ℝ) < Real.logb 2 (t : ℝ) :=
  lt_of_lt_of_le zero_lt_one (one_le_logb_two_nat ht)

/-- **Unified Chekuri–Chuzhoy polylogarithmic treewidth-partition predicate**:
a strictly positive function `f : ℕ → ℝ` (guarded by `∀ t, 0 < f t` so division never hits
`/ 0 = 0`) of polylogarithmic growth `f t ≤ A * (log₂ t) ^ α` witnesses exponent pair
`(e_h, e_p)` if whenever `h ^ e_h * p ^ e_p ≤ tw(G) / f(tw(G))` (`1 ≤ h`, `1 ≤ p`), `G` can be
partitioned into `h` pairwise disjoint vertex subsets each inducing treewidth at least `p`. -/
def IsTreewidthPartitionPolylog (e_h e_p : ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ t : ℕ, 0 < f t) ∧
  (∃ (A : ℝ) (α t₀ : ℕ), 0 < A ∧
    ∀ t : ℕ, t₀ ≤ t → 2 ≤ t → f t ≤ A * (Real.logb 2 (t : ℝ)) ^ α) ∧
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (h p : ℕ), 1 ≤ h → 1 ≤ p →
    ((h ^ e_h * p ^ e_p : ℕ) : ℝ) ≤ (G.treewidth : ℝ) / f G.treewidth →
    ∃ U : Fin h → Set V, Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
      (⋃ i, U i) = Set.univ ∧ ∀ i, p ≤ (G.induce (U i)).treewidth

/-- Definitional expansion of `SimpleGraph.IsTreewidthPartitionPolylog`. -/
lemma isTreewidthPartitionPolylog_def (e_h e_p : ℕ) (f : ℕ → ℝ) :
    IsTreewidthPartitionPolylog e_h e_p f =
      ((∀ t : ℕ, 0 < f t) ∧
      (∃ (A : ℝ) (α t₀ : ℕ), 0 < A ∧
        ∀ t : ℕ, t₀ ≤ t → 2 ≤ t → f t ≤ A * (Real.logb 2 (t : ℝ)) ^ α) ∧
      ∀ (V : Type) [Finite V] (G : SimpleGraph V) (h p : ℕ), 1 ≤ h → 1 ≤ p →
        ((h ^ e_h * p ^ e_p : ℕ) : ℝ) ≤ (G.treewidth : ℝ) / f G.treewidth →
        ∃ U : Fin h → Set V, Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
          (⋃ i, U i) = Set.univ ∧ ∀ i, p ≤ (G.induce (U i)).treewidth) := rfl

/-- Characterization of `SimpleGraph.IsTreewidthPartitionPolylog`. -/
@[simp, grind =]
lemma isTreewidthPartitionPolylog_iff {e_h e_p : ℕ} {f : ℕ → ℝ} :
    IsTreewidthPartitionPolylog e_h e_p f ↔
      (∀ t : ℕ, 0 < f t) ∧
      (∃ (A : ℝ) (α t₀ : ℕ), 0 < A ∧
        ∀ t : ℕ, t₀ ≤ t → 2 ≤ t → f t ≤ A * (Real.logb 2 (t : ℝ)) ^ α) ∧
      ∀ (V : Type) [Finite V] (G : SimpleGraph V) (h p : ℕ), 1 ≤ h → 1 ≤ p →
        ((h ^ e_h * p ^ e_p : ℕ) : ℝ) ≤ (G.treewidth : ℝ) / f G.treewidth →
        ∃ U : Fin h → Set V, Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
          (⋃ i, U i) = Set.univ ∧ ∀ i, p ≤ (G.induce (U i)).treewidth := Iff.rfl

/-- Strict positivity guard extracted from `IsTreewidthPartitionPolylog`. -/
theorem IsTreewidthPartitionPolylog.pos {e_h e_p : ℕ} {f : ℕ → ℝ}
    (hf : IsTreewidthPartitionPolylog e_h e_p f) (t : ℕ) : 0 < f t := hf.1 t

/-- Polylogarithmic upper-bound witness extracted from `IsTreewidthPartitionPolylog`. -/
theorem IsTreewidthPartitionPolylog.polylog_bound {e_h e_p : ℕ} {f : ℕ → ℝ}
    (hf : IsTreewidthPartitionPolylog e_h e_p f) :
    ∃ (A : ℝ) (α t₀ : ℕ), 0 < A ∧
      ∀ t : ℕ, t₀ ≤ t → 2 ≤ t → f t ≤ A * (Real.logb 2 (t : ℝ)) ^ α := hf.2.1

/-- Bridge between the division and multiplication inequalities using `0 < f t`. -/
theorem IsTreewidthPartitionPolylog.le_div_iff_mul_le {e_h e_p : ℕ} {f : ℕ → ℝ}
    (hf : IsTreewidthPartitionPolylog e_h e_p f) {a : ℝ} (t : ℕ) :
    a ≤ (t : ℝ) / f t ↔ a * f t ≤ (t : ℝ) :=
  le_div_iff₀ (hf.pos t)

/-- Universe-polymorphic partition extraction from `IsTreewidthPartitionPolylog` via
`Finite.equivFin`. -/
theorem IsTreewidthPartitionPolylog.exists_partition.{u} {e_h e_p : ℕ} {f : ℕ → ℝ}
    (hf : IsTreewidthPartitionPolylog e_h e_p f) {V : Type u} [Finite V] (G : SimpleGraph V)
    {h p : ℕ} (hh : 1 ≤ h) (hp : 1 ≤ p)
    (htw : ((h ^ e_h * p ^ e_p : ℕ) : ℝ) ≤ (G.treewidth : ℝ) / f G.treewidth) :
    ∃ U : Fin h → Set V, Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
      (⋃ i, U i) = Set.univ ∧ ∀ i, p ≤ (G.induce (U i)).treewidth := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let φ : G ≃g G.map e := Iso.map e G
  have htw' : ((h ^ e_h * p ^ e_p : ℕ) : ℝ) ≤
      ((G.map e).treewidth : ℝ) / f (G.map e).treewidth := by
    rwa [← φ.treewidth_eq]
  obtain ⟨U, hD, hcov, hpart⟩ := hf.2.2 (Fin (Nat.card V)) (G.map e) h p hh hp htw'
  refine ⟨fun i ↦ e ⁻¹' U i, fun i j hij ↦ (hD hij).preimage e, ?_, fun i ↦ ?_⟩
  · rw [← Set.preimage_iUnion, hcov, Set.preimage_univ]
  · let ψ : G.induce (e ⁻¹' U i) ≃g (G.map e).induce (U i) :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_rel_iff' := @fun x y ↦ by
          change (G.map e).Adj (e x.1) (e y.1) ↔ G.Adj x.1 y.1
          exact φ.map_rel_iff }
    rw [ψ.treewidth_eq]
    exact hpart i

/-- Universe-polymorphic pairwise-disjoint high-treewidth extraction. -/
theorem IsTreewidthPartitionPolylog.exists_disjoint.{u} {e_h e_p : ℕ} {f : ℕ → ℝ}
    (hf : IsTreewidthPartitionPolylog e_h e_p f) {V : Type u} [Finite V] (G : SimpleGraph V)
    {h p : ℕ} (hh : 1 ≤ h) (hp : 1 ≤ p)
    (htw : ((h ^ e_h * p ^ e_p : ℕ) : ℝ) ≤ (G.treewidth : ℝ) / f G.treewidth) :
    ∃ U : Fin h → Set V, Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
      ∀ i, p ≤ (G.induce (U i)).treewidth :=
  let ⟨U, hD, _, hpart⟩ := hf.exists_partition G hh hp htw
  ⟨U, hD, hpart⟩

/-- Universe-polymorphic pumpkin packing bound directly from `IsTreewidthPartitionPolylog` via
Reed–Wood Lemma 3.2 (`hasPumpkinMinor_of_le_treewidth`). -/
theorem IsTreewidthPartitionPolylog.le_pumpkinVertexPack_of_le_treewidth.{u}
    {e_h e_p : ℕ} {f : ℕ → ℝ} (hf : IsTreewidthPartitionPolylog e_h e_p f)
    {V : Type u} [Finite V] (G : SimpleGraph V) {h r : ℕ} (hh : 1 ≤ h) (hr : 1 ≤ r)
    (htw : ((h ^ e_h * r ^ e_p : ℕ) : ℝ) ≤ (G.treewidth : ℝ) / f G.treewidth) :
    h ≤ G.pumpkinVertexPack r := by
  obtain ⟨U, hD, hpart⟩ := hf.exists_disjoint G hh hr htw
  exact le_pumpkinVertexPack_of_disjoint_of_le_treewidth hr hD hpart

/-- **Quadratic-target treewidth partition property** (Chekuri–Chuzhoy 2013):
there exists a positive polylogarithmic function `f` such that `h * p ^ 2 ≤ tw(G) / f(tw(G))`
implies a partition of `G` into `h` vertex-disjoint induced subgraphs of treewidth `≥ p`. -/
def HasTreewidthPartitionSq : Prop :=
  ∃ f : ℕ → ℝ, IsTreewidthPartitionPolylog 1 2 f

/-- Definitional expansion of `SimpleGraph.HasTreewidthPartitionSq`. -/
lemma hasTreewidthPartitionSq_def :
    HasTreewidthPartitionSq = ∃ f : ℕ → ℝ, IsTreewidthPartitionPolylog 1 2 f := rfl

/-- Characterization of `SimpleGraph.HasTreewidthPartitionSq`. -/
@[simp, grind =]
lemma hasTreewidthPartitionSq_iff :
    HasTreewidthPartitionSq ↔ ∃ f : ℕ → ℝ, IsTreewidthPartitionPolylog 1 2 f := Iff.rfl

/-- Universe-polymorphic partition extraction from `HasTreewidthPartitionSq`. -/
theorem HasTreewidthPartitionSq.exists_partition.{u} (hSq : HasTreewidthPartitionSq) :
    ∃ f : ℕ → ℝ, (∀ t, 0 < f t) ∧
      (∃ (A : ℝ) (α t₀ : ℕ), 0 < A ∧
        ∀ t : ℕ, t₀ ≤ t → 2 ≤ t → f t ≤ A * (Real.logb 2 (t : ℝ)) ^ α) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) {h p : ℕ}, 1 ≤ h → 1 ≤ p →
        ((h * p ^ 2 : ℕ) : ℝ) ≤ (G.treewidth : ℝ) / f G.treewidth →
        ∃ U : Fin h → Set V, Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
          (⋃ i, U i) = Set.univ ∧ ∀ i, p ≤ (G.induce (U i)).treewidth := by
  obtain ⟨f, hf⟩ := hSq
  exact ⟨f, hf.pos, hf.polylog_bound, fun {V} _ G {h p} hh hp htw ↦
    hf.exists_partition G hh hp (by simpa only [pow_one] using htw)⟩

/-- **Cubic-part treewidth partition property** (Chekuri–Chuzhoy 2013):
there exists a positive polylogarithmic function `f` such that `h ^ 3 * p ≤ tw(G) / f(tw(G))`
implies a partition of `G` into `h` vertex-disjoint induced subgraphs of treewidth `≥ p`. -/
def HasTreewidthPartitionCu : Prop :=
  ∃ f : ℕ → ℝ, IsTreewidthPartitionPolylog 3 1 f

/-- Definitional expansion of `SimpleGraph.HasTreewidthPartitionCu`. -/
lemma hasTreewidthPartitionCu_def :
    HasTreewidthPartitionCu = ∃ f : ℕ → ℝ, IsTreewidthPartitionPolylog 3 1 f := rfl

/-- Characterization of `SimpleGraph.HasTreewidthPartitionCu`. -/
@[simp, grind =]
lemma hasTreewidthPartitionCu_iff :
    HasTreewidthPartitionCu ↔ ∃ f : ℕ → ℝ, IsTreewidthPartitionPolylog 3 1 f := Iff.rfl

/-- Universe-polymorphic partition extraction from `HasTreewidthPartitionCu`. -/
theorem HasTreewidthPartitionCu.exists_partition.{u} (hCu : HasTreewidthPartitionCu) :
    ∃ f : ℕ → ℝ, (∀ t, 0 < f t) ∧
      (∃ (A : ℝ) (α t₀ : ℕ), 0 < A ∧
        ∀ t : ℕ, t₀ ≤ t → 2 ≤ t → f t ≤ A * (Real.logb 2 (t : ℝ)) ^ α) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) {h p : ℕ}, 1 ≤ h → 1 ≤ p →
        ((h ^ 3 * p : ℕ) : ℝ) ≤ (G.treewidth : ℝ) / f G.treewidth →
        ∃ U : Fin h → Set V, Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
          (⋃ i, U i) = Set.univ ∧ ∀ i, p ≤ (G.induce (U i)).treewidth := by
  obtain ⟨f, hf⟩ := hCu
  exact ⟨f, hf.pos, hf.polylog_bound, fun {V} _ G {h p} hh hp htw ↦
    hf.exists_partition G hh hp (by simpa only [pow_one] using htw)⟩

end ExternalPillars

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Constant `0` is not a treewidth packing threshold for `r = 1` (witnessed by `⊥` on `Fin 2`). -/
theorem not_isTreewidthPumpkinPackingThreshold_zero :
    ¬ IsTreewidthPumpkinPackingThreshold 1 (fun _ ↦ 0) := by
  intro ht
  have hle := ht (Fin 2) (⊥ : SimpleGraph (Fin 2)) 1 le_rfl (Nat.zero_le _)
  have hno : ¬ (⊥ : SimpleGraph (Fin 2)).HasPumpkinMinor 1 := by
    rw [hasPumpkinMinor_one_iff_exists_adj]; simp
  have h0 : (⊥ : SimpleGraph (Fin 2)).pumpkinVertexPack 1 = 0 :=
    (pumpkinVertexPack_eq_zero_iff _ _).mpr hno
  omega

/-- Sharpness of `isTreewidthPumpkinPackingThreshold_one`: `2 * k - 2` fails at `k = 2` on
`completeGraph (Fin 3)` (`tw = 2`, while `2 * pack ≤ 3` forces `pack ≤ 1`). -/
theorem not_isTreewidthPumpkinPackingThreshold_one_sub :
    ¬ IsTreewidthPumpkinPackingThreshold 1 (fun k ↦ 2 * k - 2) := by
  intro ht
  have htw : 2 * 2 - 2 ≤ (completeGraph (Fin 3)).treewidth := by rw [treewidth_completeGraph_fin]
  have hle := ht (Fin 3) (completeGraph (Fin 3)) 2 (by decide) htw
  have hcard := two_mul_pumpkinVertexPack_le_natCard (completeGraph (Fin 3)) 1
  rw [Nat.card_fin] at hcard
  omega

/-- Linear threshold `fun k ↦ k` fails for `r = 2` at `k = 2` on `completeGraph (Fin 3)`. -/
theorem not_isTreewidthPumpkinPackingThreshold_id_two :
    ¬ IsTreewidthPumpkinPackingThreshold 2 (fun k ↦ k) := by
  intro ht
  have htw : 2 ≤ (completeGraph (Fin 3)).treewidth := by rw [treewidth_completeGraph_fin]
  have hle := ht (Fin 3) (completeGraph (Fin 3)) 2 (by decide) htw
  have hcard := two_mul_pumpkinVertexPack_le_natCard (completeGraph (Fin 3)) 2
  rw [Nat.card_fin] at hcard
  omega

/-- `[Nontrivial]` separation witness for `SimpleGraph.IsTreewidthPumpkinPackingThreshold`. -/
theorem exists_nontrivial_isTreewidthPumpkinPackingThreshold_and_not :
    IsTreewidthPumpkinPackingThreshold 1 (fun k ↦ 2 * k - 1) ∧
      ¬ IsTreewidthPumpkinPackingThreshold 1 (fun k ↦ 2 * k - 2) :=
  ⟨isTreewidthPumpkinPackingThreshold_one, not_isTreewidthPumpkinPackingThreshold_one_sub⟩

/-- Constant `c = 0` fails for `IsQuadraticVertexErdosPosaGapForPumpkin 1 0` on
`completeGraph (Fin 2)`. -/
theorem not_isQuadraticVertexErdosPosaGapForPumpkin_one_zero :
    ¬ IsQuadraticVertexErdosPosaGapForPumpkin 1 0 := by
  intro h
  have hcov : (completeGraph (Fin 2)).pumpkinVertexCover 1 ≤ 0 := by
    simpa using h (Fin 2) (completeGraph (Fin 2))
  have hpack : 1 ≤ (completeGraph (Fin 2)).pumpkinVertexPack 1 :=
    (one_le_pumpkinVertexPack_iff_hasPumpkinMinor _ _).mpr
      ⟨{0}, {1}, isVertexPumpkinModel_completeGraph_fin2⟩
  have hdual := (completeGraph (Fin 2)).pumpkinVertexPack_le_pumpkinVertexCover 1
  omega

/-- `[Nontrivial]` separation witness for
`SimpleGraph.IsQuadraticVertexErdosPosaGapForPumpkin`. -/
theorem exists_nontrivial_isQuadraticVertexErdosPosaGapForPumpkin_and_not :
    IsQuadraticVertexErdosPosaGapForPumpkin 1 2 ∧
      ¬ IsQuadraticVertexErdosPosaGapForPumpkin 1 0 :=
  ⟨isQuadraticVertexErdosPosaGapForPumpkin_one_two,
   not_isQuadraticVertexErdosPosaGapForPumpkin_one_zero⟩

/-- General sharpness lower bound for `IsTreewidthPartitionPolylog`: no constant function
`c ≤ 2 / 2 ^ e_h` (`0 < c`) satisfies `IsTreewidthPartitionPolylog e_h e_p`, witnessed by
`completeGraph (Fin 3)` (`tw = 2`, `h = 2`, `p = 1`, where `2 * 2 = 4 > 3`). -/
theorem not_isTreewidthPartitionPolylog_of_const_le {e_h e_p : ℕ} {c : ℝ}
    (hc : 0 < c) (hle : c ≤ (2 : ℝ) / ((2 : ℝ) ^ e_h)) :
    ¬ IsTreewidthPartitionPolylog e_h e_p (fun _ ↦ c) := by
  intro hf
  have htw : (completeGraph (Fin 3)).treewidth = 2 := treewidth_completeGraph_fin 3
  have hineq : ((2 ^ e_h * 1 ^ e_p : ℕ) : ℝ) ≤
      ((completeGraph (Fin 3)).treewidth : ℝ) / c := by
    rw [htw, one_pow, mul_one, Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ hc]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ e_h := by positivity
    calc (2 : ℝ) ^ e_h * c
        ≤ (2 : ℝ) ^ e_h * ((2 : ℝ) / (2 : ℝ) ^ e_h) :=
          mul_le_mul_of_nonneg_left hle hpow_pos.le
      _ = 2 := mul_div_cancel₀ 2 hpow_pos.ne'
  obtain ⟨U, hD, _, hpart⟩ := hf.exists_partition (completeGraph (Fin 3))
    (by decide : 1 ≤ 2) le_rfl hineq
  have hcard := two_mul_le_natCard_of_disjoint_one_le_treewidth hD hpart
  rw [Nat.card_fin] at hcard
  omega

/-- Constant `f ≡ 1` fails for `IsTreewidthPartitionPolylog 1 2` on `completeGraph (Fin 3)`. -/
theorem not_isTreewidthPartitionPolylog_sq_one :
    ¬ IsTreewidthPartitionPolylog 1 2 (fun _ ↦ (1 : ℝ)) :=
  not_isTreewidthPartitionPolylog_of_const_le (by norm_num) (by norm_num)

/-- Constant `f ≡ 1 / 2` fails for `IsTreewidthPartitionPolylog 1 2` on `completeGraph (Fin 3)`. -/
theorem not_isTreewidthPartitionPolylog_sq_half :
    ¬ IsTreewidthPartitionPolylog 1 2 (fun _ ↦ (1 : ℝ) / 2) :=
  not_isTreewidthPartitionPolylog_of_const_le (by norm_num) (by norm_num)

/-- Constant `f ≡ 1 / 4` fails for `IsTreewidthPartitionPolylog 3 1` on `completeGraph (Fin 3)`. -/
theorem not_isTreewidthPartitionPolylog_cu_quarter :
    ¬ IsTreewidthPartitionPolylog 3 1 (fun _ ↦ (1 : ℝ) / 4) :=
  not_isTreewidthPartitionPolylog_of_const_le (by norm_num) (by norm_num)

end Witnesses

end SimpleGraph
