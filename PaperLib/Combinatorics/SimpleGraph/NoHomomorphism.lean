module

public import PaperLib.Combinatorics.SimpleGraph.TensorPower

import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Maximum Independent Sets, Tensor Powers, and the No-Homomorphism Theorem

This module develops the set-level API and vertex-transitive orbit-counting identities for maximum
independent sets (`SimpleGraph.maxIndepSets`), proves functorial congruence, vertex-transitivity,
and bipartiteness invariance for indexed tensor products and tensor powers, establishes the
Albertson--Collins No-Homomorphism Theorem (1985) together with its equality characterization, the
Cameron--Ku induced-subgraph independence ratio bound (2003), and the exact independence number of
positive tensor powers of vertex-transitive graphs, derives the `1 / 2` bipartite threshold and the
closed-neighborhood independence ratio bound with replacement rigidity, and provides concrete
benchmark and sharpness witnesses on `cycleGraph 5`, `cycleGraph 4`, and `pathGraph 3`.

## Main declarations

* **Set-level maximum independent sets and orbit counting**: `SimpleGraph.maxIndepSets`,
  `SimpleGraph.mem_maxIndepSets`, `SimpleGraph.coe_mem_maxIndepSets`,
  `SimpleGraph.maxIndepSets_nonempty`, `SimpleGraph.Iso.image_mem_maxIndepSets_iff`,
  `SimpleGraph.Iso.preimage_mem_maxIndepSets_iff`, `SimpleGraph.mem_maxIndepSets_of_isEmpty`,
  `SimpleGraph.mem_maxIndepSets_bot`, `SimpleGraph.maxIndepSets_bot`,
  `SimpleGraph.mem_maxIndepSets_top_of_nonempty`,
  `SimpleGraph.IsVertexTransitive.ncard_maxIndepSets_mem_eq`,
  `SimpleGraph.IsVertexTransitive.card_mul_ncard_maxIndepSets_mem`,
  `SimpleGraph.IsVertexTransitive.card_mul_finsum_ncard_inter_maxIndepSets`.
* **Tensor symmetries, vertex-transitivity, and bipartiteness**:
  `SimpleGraph.Iso.piTensorProdCongr`, `SimpleGraph.IsVertexTransitive.tensorProd`,
  `SimpleGraph.IsVertexTransitive.piTensorProd`, `SimpleGraph.IsVertexTransitive.tensorPow`,
  `SimpleGraph.IsVertexTransitive.exists_adj_of_ne_bot`, `SimpleGraph.isBipartite_tensorPow_iff`,
  `SimpleGraph.not_isBipartite_tensorPow`, `SimpleGraph.ne_bot_of_not_isBipartite`,
  `SimpleGraph.three_le_fintypeCard_of_not_isBipartite`.
* **Albertson--Collins No-Homomorphism Theorem, induced subgraphs, and tensor powers**:
  `SimpleGraph.IsVertexTransitive.card_mul_finsum_ncard_preimage`,
  `SimpleGraph.IsVertexTransitive.indepNum_mul_card_le_of_hom`,
  `SimpleGraph.IsVertexTransitive.indepNum_div_card_le_of_hom`,
  `SimpleGraph.IsVertexTransitive.indepNum_div_card_eq_iff_of_hom`,
  `SimpleGraph.IsVertexTransitive.ncard_mul_indepNum_le_induce`,
  `SimpleGraph.IsVertexTransitive.indepNum_div_card_le_induce`,
  `SimpleGraph.IsVertexTransitive.preimage_mem_maxIndepSets_induce_of_eq`,
  `SimpleGraph.IsVertexTransitive.ncard_inter_eq_indepNum_induce_of_eq`,
  `SimpleGraph.IsVertexTransitive.indepNum_div_card_eq_induce_iff`,
  `SimpleGraph.max_indepNum_mul_card_le_tensorProd`,
  `SimpleGraph.IsVertexTransitive.indepNum_tensorPow`,
  `SimpleGraph.IsVertexTransitive.indepNum_tensorPow_div_card`.
* **Vertex-transitive bipartite threshold and closed-neighborhood ratio bound**:
  `SimpleGraph.IsVertexTransitive.two_mul_indepNum_le_card`,
  `SimpleGraph.IsVertexTransitive.indepNum_div_card_le_one_half`,
  `SimpleGraph.cycleGraph_isVertexTransitive_all`, `SimpleGraph.indepNum_cycleGraph_of_two_le`,
  `SimpleGraph.IsVertexTransitive.indepNum_div_card_eq_one_half_iff_isBipartite`,
  `SimpleGraph.IsIndepSet.sdiff_setClosedNeighborSet_union`,
  `SimpleGraph.ncard_le_ncard_inter_setClosedNeighborSet_of_mem`,
  `SimpleGraph.ncard_inter_setClosedNeighborSet_eq_iff_mem_maxIndepSets`,
  `SimpleGraph.IsVertexTransitive.ncard_mul_card_le_indepNum_mul_setClosedNeighborSet`,
  `SimpleGraph.IsVertexTransitive.ncard_div_setClosedNeighborSet_le`,
  `SimpleGraph.nonempty_of_ncard_div_setClosedNeighborSet_eq`,
  `SimpleGraph.IsVertexTransitive.ncard_inter_setClosedNeighborSet_eq_of_eq`,
  `SimpleGraph.IsVertexTransitive.sdiff_setClosedNeighborSet_union_mem_of_eq`,
  `SimpleGraph.IsVertexTransitive.exists_mem_maxIndepSets_subset_of_eq`.
* **Concrete benchmarks and sharpness witnesses**:
  `SimpleGraph.indepNum_div_card_cycleGraph_five`,
  `SimpleGraph.cycleGraph_five_noHomomorphism_benchmark`,
  `SimpleGraph.isEmpty_hom_cycleGraph_three_cycleGraph_five`,
  `SimpleGraph.indepNum_div_card_cycleGraph_four`,
  `SimpleGraph.cycleGraph_four_bipartite_ratio_benchmark`,
  `SimpleGraph.not_pathGraph_three_isVertexTransitive`,
  `SimpleGraph.indepNum_div_card_pathGraph_three`,
  `SimpleGraph.pathGraph_three_sharpness_benchmark`.
-/

@[expose] public section

namespace SimpleGraph

section PrivateHelpers

@[instance_reducible]
private noncomputable def autFintype {V : Type*} [Finite V] (G : SimpleGraph V) :
    Fintype (G ≃g G) :=
  have : Finite (G ≃g G) :=
    Finite.of_injective (fun σ : G ≃g G ↦ (σ : V → V)) DFunLike.coe_injective
  Fintype.ofFinite (G ≃g G)

private lemma ncard_le_indepNum_of_isIndepSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsIndepSet S) : S.ncard ≤ G.indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hind : G.IsIndepSet (S.toFinset : Set V) := by simpa [Set.coe_toFinset] using hS
  rw [Set.ncard_eq_toFinset_card']
  exact hind.card_le_indepNum

private lemma ncard_pos_of_nonempty {α : Type*} [Finite α] {s : Set α} (hs : s.Nonempty) :
    0 < s.ncard := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Set.ncard_eq_toFinset_card']
  exact Finset.card_pos.mpr (Set.toFinset_nonempty.mpr hs)

private lemma ncard_sdiff_add_ncard_inter {V : Type*} [Finite V] (S T : Set V) :
    (S \ T).ncard + (S ∩ T).ncard = S.ncard := by
  have hu := Set.ncard_union_eq (Set.disjoint_sdiff_inter (s := S) (t := T))
    (Set.toFinite _) (Set.toFinite _)
  rw [Set.sdiff_union_inter] at hu
  exact hu.symm

end PrivateHelpers

/-! ### 1. Set-Level Maximum Independent Sets and Vertex-Transitive Orbit Counting -/

section MaxIndepSetsBasic

variable {V W : Type*}

/-- The family of set-level maximum independent sets of a finite-vertex simple graph `G`,
consisting of those vertex subsets `S : Set V` arising from a `Finset V` satisfying
`G.IsMaximumIndepSet`. -/
def maxIndepSets [Finite V] (G : SimpleGraph V) : Set (Set V) :=
  {S : Set V | ∃ s : Finset V, (s : Set V) = S ∧ G.IsMaximumIndepSet s}

/-- Definitional formula for `SimpleGraph.maxIndepSets`. -/
theorem maxIndepSets_def [Finite V] (G : SimpleGraph V) :
    G.maxIndepSets = {S : Set V | ∃ s : Finset V, (s : Set V) = S ∧ G.IsMaximumIndepSet s} := rfl

/-- A finset `s : Finset V` coerces into `G.maxIndepSets` if and only if `G.IsMaximumIndepSet s`. -/
@[grind =]
theorem coe_mem_maxIndepSets [Finite V] {G : SimpleGraph V} {s : Finset V} :
    (s : Set V) ∈ G.maxIndepSets ↔ G.IsMaximumIndepSet s := by
  refine ⟨?_, fun hs ↦ ⟨s, rfl, hs⟩⟩
  rintro ⟨t, hts, ht⟩
  rwa [Finset.coe_inj.mp hts] at ht

/-- A vertex subset `S : Set V` belongs to `G.maxIndepSets` if and only if `S` is an independent
set of `G` and `S.ncard = G.indepNum`. -/
@[simp, grind =]
theorem mem_maxIndepSets [Finite V] {G : SimpleGraph V} {S : Set V} :
    S ∈ G.maxIndepSets ↔ G.IsIndepSet S ∧ S.ncard = G.indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨s, rfl, hs⟩
    exact ⟨hs.isIndepSet, by rw [Set.ncard_coe_finset, G.maximumIndepSet_card_eq_indepNum s hs]⟩
  · rintro ⟨hI, hcard⟩
    refine ⟨S.toFinset, Set.coe_toFinset S, ⟨by simpa [Set.coe_toFinset] using hI, fun t ht ↦ ?_⟩⟩
    rw [← Set.ncard_eq_toFinset_card', hcard]
    exact ht.card_le_indepNum

/-- Every simple graph on a finite vertex type admits at least one maximum independent set. -/
theorem maxIndepSets_nonempty [Finite V] (G : SimpleGraph V) : G.maxIndepSets.Nonempty := by
  obtain ⟨s, hs⟩ := G.maximumIndepSet_exists
  exact ⟨s, coe_mem_maxIndepSets.mpr hs⟩

/-- Graph isomorphisms preserve and reflect membership in `maxIndepSets` under set images. -/
theorem Iso.image_mem_maxIndepSets_iff [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {S : Set V} :
    e '' S ∈ H.maxIndepSets ↔ S ∈ G.maxIndepSets := by
  rw [mem_maxIndepSets, mem_maxIndepSets, Set.ncard_image_of_injective S e.injective,
    indepNum_eq_of_iso e]
  refine and_congr_left' ⟨fun h u hu v hv huv hadj ↦ ?_, fun h x hx y hy hxy hadj ↦ ?_⟩
  · exact h (Set.mem_image_of_mem e hu) (Set.mem_image_of_mem e hv)
      (e.injective.ne huv) (e.map_adj_iff.mpr hadj)
  · obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact h hu hv (fun huv ↦ hxy (congrArg e huv)) (e.map_adj_iff.mp hadj)

/-- Graph isomorphisms preserve and reflect membership in `maxIndepSets` under set preimages. -/
theorem Iso.preimage_mem_maxIndepSets_iff [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {T : Set W} :
    e ⁻¹' T ∈ G.maxIndepSets ↔ T ∈ H.maxIndepSets := by
  have hpre : e ⁻¹' T = e.symm '' T :=
    Set.ext fun v ↦ ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩,
      fun ⟨_, hw, h⟩ ↦ by subst h; simpa using hw⟩
  rw [hpre, e.symm.image_mem_maxIndepSets_iff]

/-- On an empty vertex type, the unique maximum independent set is `∅`. -/
theorem mem_maxIndepSets_of_isEmpty [IsEmpty V] (G : SimpleGraph V) {S : Set V} :
    S ∈ G.maxIndepSets ↔ S = ∅ := by
  simp [Set.eq_empty_of_isEmpty S]

/-- On the edgeless graph `⊥`, a subset belongs to `maxIndepSets` if and only if it equals
`Set.univ`. -/
@[grind =]
theorem mem_maxIndepSets_bot [Finite V] {S : Set V} :
    S ∈ (⊥ : SimpleGraph V).maxIndepSets ↔ S = Set.univ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [mem_maxIndepSets, indepNum_bot]
  have hind : (⊥ : SimpleGraph V).IsIndepSet S := fun _ _ _ _ _ hadj ↦ hadj
  simp only [hind, true_and]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hcard : S.toFinset.card = Fintype.card V := by
    rw [← Set.ncard_eq_toFinset_card', h, Nat.card_eq_fintype_card]
  rw [← Set.coe_toFinset S, Finset.eq_univ_of_card S.toFinset hcard, Finset.coe_univ]

/-- On the edgeless graph `⊥`, the family of maximum independent sets is `{Set.univ}`. -/
@[simp]
theorem maxIndepSets_bot [Finite V] :
    (⊥ : SimpleGraph V).maxIndepSets = {Set.univ} :=
  Set.ext fun _ ↦ mem_maxIndepSets_bot

/-- On the complete graph `⊤` over a nonempty finite vertex type, the maximum independent sets are
precisely the singleton sets `{v}`. -/
theorem mem_maxIndepSets_top_of_nonempty [Finite V] [Nonempty V] {S : Set V} :
    S ∈ (⊤ : SimpleGraph V).maxIndepSets ↔ ∃ v : V, S = {v} := by
  rw [mem_maxIndepSets, indepNum_top_of_nonempty, Set.ncard_eq_one]
  refine ⟨fun h ↦ h.2, ?_⟩
  rintro ⟨v, rfl⟩
  exact ⟨fun _ hu _ hv huv _ ↦ huv (hu.trans hv.symm), ⟨v, rfl⟩⟩

/-- In a finite-vertex vertex-transitive graph `G`, the number of maximum independent sets
containing `u` equals the number containing `v` for all `u, v : V`. -/
theorem IsVertexTransitive.ncard_maxIndepSets_mem_eq [Finite V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (u v : V) :
    {S ∈ G.maxIndepSets | u ∈ S}.ncard = {S ∈ G.maxIndepSets | v ∈ S}.ncard := by
  obtain ⟨φ, rfl⟩ := hvt u v
  have hEq : (Set.image φ) '' {S ∈ G.maxIndepSets | u ∈ S} =
      {T ∈ G.maxIndepSets | φ u ∈ T} := by
    ext T
    refine ⟨?_, ?_⟩
    · rintro ⟨S, ⟨hS, huS⟩, rfl⟩
      exact ⟨(φ.image_mem_maxIndepSets_iff).mpr hS, Set.mem_image_of_mem φ huS⟩
    · rintro ⟨hT, huT⟩
      exact ⟨φ.symm '' T, ⟨(φ.symm.image_mem_maxIndepSets_iff).mpr hT,
        ⟨φ u, huT, φ.symm_apply_apply u⟩⟩, by ext w; simp [φ.apply_symm_apply]⟩
  rw [← hEq, Set.ncard_image_of_injective _ (Set.image_injective.mpr φ.injective)]

end MaxIndepSetsBasic

section MaxIndepSetsOrbitCount

variable {V : Type*} [Fintype V]

/-- Orbit-incidence identity for maximum independent sets of a finite vertex-transitive graph:
`|V| * |{S ∈ G.maxIndepSets | u ∈ S}| = G.indepNum * |G.maxIndepSets|`. -/
theorem IsVertexTransitive.card_mul_ncard_maxIndepSets_mem {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (u : V) :
    Fintype.card V * {S ∈ G.maxIndepSets | u ∈ S}.ncard =
      G.indepNum * G.maxIndepSets.ncard := by
  classical
  let ℳ : Finset (Set V) := G.maxIndepSets.toFinset
  have hmem (v : V) :
      {S ∈ G.maxIndepSets | v ∈ S}.ncard = ∑ S ∈ ℳ, if v ∈ S then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
    congr 1
    ext S
    simp [ℳ]
  have hS (S : Set V) (hSM : S ∈ ℳ) :
      (∑ v : V, if v ∈ S then 1 else 0) = G.indepNum := by
    have hcard : (Finset.univ.filter (fun v : V ↦ v ∈ S)).card = S.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext v
      simp
    rw [← Finset.card_filter, hcard, (mem_maxIndepSets.mp (Set.mem_toFinset.mp hSM)).2]
  calc Fintype.card V * {S ∈ G.maxIndepSets | u ∈ S}.ncard
      = ∑ _v : V, {S ∈ G.maxIndepSets | u ∈ S}.ncard := by simp
    _ = ∑ v : V, {S ∈ G.maxIndepSets | v ∈ S}.ncard :=
        Finset.sum_congr rfl fun v _ ↦ hvt.ncard_maxIndepSets_mem_eq u v
    _ = ∑ v : V, ∑ S ∈ ℳ, (if v ∈ S then 1 else 0) :=
        Finset.sum_congr rfl fun v _ ↦ hmem v
    _ = ∑ S ∈ ℳ, ∑ v : V, (if v ∈ S then 1 else 0) := Finset.sum_comm
    _ = ∑ _S ∈ ℳ, G.indepNum := Finset.sum_congr rfl hS
    _ = G.indepNum * G.maxIndepSets.ncard := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']

/-- Subset-incidence identity for maximum independent sets of a finite vertex-transitive graph: for
every `B : Set V`, `|V| * ∑_{S ∈ G.maxIndepSets} |S ∩ B| = G.indepNum * |B| * |G.maxIndepSets|`. -/
theorem IsVertexTransitive.card_mul_finsum_ncard_inter_maxIndepSets {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (B : Set V) :
    Fintype.card V * ∑ᶠ S ∈ G.maxIndepSets, (S ∩ B).ncard =
      G.indepNum * B.ncard * G.maxIndepSets.ncard := by
  classical
  let ℳ : Finset (Set V) := G.maxIndepSets.toFinset
  have hfinsum : (∑ᶠ S ∈ G.maxIndepSets, (S ∩ B).ncard) = ∑ S ∈ ℳ, (S ∩ B).ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite G.maxIndepSets)]
    exact Finset.sum_congr (by ext S; simp [ℳ]) fun _ _ ↦ rfl
  have hinter (S : Set V) :
      (S ∩ B).ncard = ∑ b ∈ B.toFinset, if b ∈ S then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
    congr 1
    ext v
    simp [and_comm]
  have hmem (b : V) :
      (∑ S ∈ ℳ, if b ∈ S then 1 else 0) = {S ∈ G.maxIndepSets | b ∈ S}.ncard := by
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
    congr 1
    ext S
    simp [ℳ]
  rw [hfinsum]
  calc Fintype.card V * ∑ S ∈ ℳ, (S ∩ B).ncard
      = Fintype.card V * ∑ S ∈ ℳ, ∑ b ∈ B.toFinset, (if b ∈ S then 1 else 0) := by
          congr 1; exact Finset.sum_congr rfl fun S _ ↦ hinter S
    _ = Fintype.card V * ∑ b ∈ B.toFinset, ∑ S ∈ ℳ, (if b ∈ S then 1 else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ b ∈ B.toFinset, Fintype.card V * {S ∈ G.maxIndepSets | b ∈ S}.ncard := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [hmem b]
    _ = ∑ _b ∈ B.toFinset, G.indepNum * G.maxIndepSets.ncard :=
          Finset.sum_congr rfl fun b _ ↦ hvt.card_mul_ncard_maxIndepSets_mem b
    _ = G.indepNum * B.ncard * G.maxIndepSets.ncard := by
          rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card']
          ring

end MaxIndepSetsOrbitCount

/-! ### 2. Functorial Symmetries, Vertex-Transitivity, and Bipartiteness of Tensor Powers -/

section TensorSymmetryAndBipartite

variable {ι : Type*} {U U₁ U₂ U₃ : ι → Type*} {V W : Type*}

/-- Coordinatewise congruence isomorphism between indexed tensor products `piTensorProd G₁` and
`piTensorProd G₂` induced by a family of graph isomorphisms `e : ∀ i, G₁ i ≃g G₂ i`. -/
def Iso.piTensorProdCongr {G₁ : ∀ i, SimpleGraph (U₁ i)} {G₂ : ∀ i, SimpleGraph (U₂ i)}
    (e : ∀ i, G₁ i ≃g G₂ i) : piTensorProd G₁ ≃g piTensorProd G₂ where
  toFun x i := e i (x i)
  invFun y i := (e i).symm (y i)
  left_inv x := funext fun i ↦ (e i).symm_apply_apply (x i)
  right_inv y := funext fun i ↦ (e i).apply_symm_apply (y i)
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, piTensorProd_adj, (e _).map_rel_iff]

/-- Definitional formula for the forward map of `SimpleGraph.Iso.piTensorProdCongr`. -/
theorem Iso.piTensorProdCongr_def {G₁ : ∀ i, SimpleGraph (U₁ i)} {G₂ : ∀ i, SimpleGraph (U₂ i)}
    (e : ∀ i, G₁ i ≃g G₂ i) :
    (Iso.piTensorProdCongr e : (∀ i, U₁ i) → (∀ i, U₂ i)) = fun x i ↦ e i (x i) := rfl

@[simp, grind =]
theorem Iso.piTensorProdCongr_apply {G₁ : ∀ i, SimpleGraph (U₁ i)} {G₂ : ∀ i, SimpleGraph (U₂ i)}
    (e : ∀ i, G₁ i ≃g G₂ i) (x : ∀ i, U₁ i) (i : ι) :
    Iso.piTensorProdCongr e x i = e i (x i) := rfl

@[simp, grind =]
theorem Iso.piTensorProdCongr_symm_apply {G₁ : ∀ i, SimpleGraph (U₁ i)}
    {G₂ : ∀ i, SimpleGraph (U₂ i)} (e : ∀ i, G₁ i ≃g G₂ i) (y : ∀ i, U₂ i) (i : ι) :
    (Iso.piTensorProdCongr e).symm y i = (e i).symm (y i) := rfl

/-- Coordinatewise congruence of identity graph isomorphisms is the identity isomorphism on
`piTensorProd G`. -/
@[simp]
theorem Iso.piTensorProdCongr_refl {G : ∀ i, SimpleGraph (U i)} :
    Iso.piTensorProdCongr (fun i ↦ (Iso.refl : G i ≃g G i)) = Iso.refl := by
  ext x i
  rfl

/-- Coordinatewise congruence of graph isomorphisms commutes with familywise composition. -/
theorem Iso.piTensorProdCongr_trans {G₁ : ∀ i, SimpleGraph (U₁ i)} {G₂ : ∀ i, SimpleGraph (U₂ i)}
    {G₃ : ∀ i, SimpleGraph (U₃ i)} (e₁ : ∀ i, G₁ i ≃g G₂ i) (e₂ : ∀ i, G₂ i ≃g G₃ i) :
    (Iso.piTensorProdCongr e₁).trans (Iso.piTensorProdCongr e₂) =
      Iso.piTensorProdCongr (fun i ↦ (e₁ i).trans (e₂ i)) := by
  ext x i
  rfl

/-- The tensor product of two vertex-transitive simple graphs is vertex-transitive. -/
theorem IsVertexTransitive.tensorProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsVertexTransitive) (hH : H.IsVertexTransitive) :
    (G.tensorProd H).IsVertexTransitive := by
  intro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  obtain ⟨φ, hφ⟩ := hG u₁ u₂
  obtain ⟨ψ, hψ⟩ := hH w₁ w₂
  exact ⟨Iso.tensorProdCongr φ ψ, Prod.ext hφ hψ⟩

/-- An indexed tensor product of vertex-transitive simple graphs is vertex-transitive. -/
theorem IsVertexTransitive.piTensorProd {G : ∀ i, SimpleGraph (U i)}
    (hG : ∀ i, (G i).IsVertexTransitive) :
    (SimpleGraph.piTensorProd G).IsVertexTransitive := by
  intro x y
  choose φ hφ using fun i ↦ hG i (x i) (y i)
  exact ⟨Iso.piTensorProdCongr φ, funext hφ⟩

/-- Every tensor power `G.tensorPow n` of a vertex-transitive simple graph `G` is
vertex-transitive. -/
theorem IsVertexTransitive.tensorPow {G : SimpleGraph V} (hG : G.IsVertexTransitive) (n : ℕ) :
    (G.tensorPow n).IsVertexTransitive := by
  rw [tensorPow_def]
  exact IsVertexTransitive.piTensorProd fun _ ↦ hG

/-- In a vertex-transitive simple graph `G ≠ ⊥`, every vertex has at least one neighbor. -/
theorem IsVertexTransitive.exists_adj_of_ne_bot {G : SimpleGraph V} (hvt : G.IsVertexTransitive)
    (hne : G ≠ ⊥) (u : V) : ∃ v : V, G.Adj u v := by
  have hex : ∃ x y : V, G.Adj x y := by
    by_contra! hno
    exact hne
      (SimpleGraph.ext <| funext fun x ↦ funext fun y ↦ propext ⟨fun h ↦ hno x y h, False.elim⟩)
  obtain ⟨x, y, hxy⟩ := hex
  obtain ⟨φ, rfl⟩ := hvt x u
  exact ⟨φ y, φ.map_adj_iff.mpr hxy⟩

/-- For positive `n`, the tensor power `G.tensorPow n` is bipartite if and only if `G` is
bipartite. -/
theorem isBipartite_tensorPow_iff {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) :
    (G.tensorPow n).IsBipartite ↔ G.IsBipartite := by
  refine ⟨fun ⟨c⟩ ↦ ⟨c.comp (tensorPowDiagHom hn fun _ ↦ Hom.id)⟩, fun ⟨c⟩ ↦ ?_⟩
  rw [tensorPow_def]
  exact ⟨c.comp (piTensorProdProj (fun _ : Fin n ↦ G) ⟨0, hn⟩)⟩

/-- For positive `n`, if `G` is not bipartite then `G.tensorPow n` is not bipartite. -/
theorem not_isBipartite_tensorPow {G : SimpleGraph V} {n : ℕ} (hn : 0 < n)
    (hG : ¬ G.IsBipartite) : ¬ (G.tensorPow n).IsBipartite :=
  mt (isBipartite_tensorPow_iff hn).mp hG

/-- Every non-bipartite simple graph has at least one edge (`G ≠ ⊥`). -/
theorem ne_bot_of_not_isBipartite {G : SimpleGraph V} (hG : ¬ G.IsBipartite) : G ≠ ⊥ := by
  rintro rfl
  exact hG ⟨Coloring.mk (fun _ ↦ 0) fun h ↦ False.elim h⟩

/-- Every non-bipartite simple graph on a finite vertex type has at least three vertices. -/
theorem three_le_fintypeCard_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    (hG : ¬ G.IsBipartite) : 3 ≤ Fintype.card V := by
  by_contra! hlt
  exact hG (G.colorable_of_fintype.mono (by omega))

end TensorSymmetryAndBipartite

/-! ### 3. Albertson--Collins No-Homomorphism Theorem, Induced Subgraphs, and Tensor Powers -/

section NoHomomorphism

variable {V W : Type*}

private lemma card_mul_card_aut_eq [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (u v : V) :
    Fintype.card V * {σ : G ≃g G | σ u = v}.ncard = Nat.card (G ≃g G) := by
  classical
  let _ : Fintype (G ≃g G) := autFintype G
  have hfib (v' : V) : {σ : G ≃g G | σ u = v'}.ncard = {σ : G ≃g G | σ u = v}.ncard := by
    obtain ⟨τ, rfl⟩ := hvt v v'
    have hEq : (fun σ : G ≃g G ↦ σ.trans τ) '' {σ : G ≃g G | σ u = v} =
        {σ' : G ≃g G | σ' u = τ v} := by
      ext σ'
      refine ⟨fun ⟨σ, hσ, h⟩ ↦ h ▸ congrArg τ hσ, fun hσ' ↦ ⟨σ'.trans τ.symm, ?_, ?_⟩⟩
      · simpa [RelIso.trans_apply] using congrArg τ.symm hσ'
      · ext x; simp
    rw [← hEq, Set.ncard_image_of_injective]
    intro σ₁ σ₂ h
    ext x
    exact τ.injective (DFunLike.congr_fun h x)
  have hcnt (v' : V) :
      {σ : G ≃g G | σ u = v'}.ncard = (Finset.univ.filter fun σ : G ≃g G ↦ σ u = v').card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext σ; simp
  calc Fintype.card V * {σ : G ≃g G | σ u = v}.ncard
      = ∑ _v' : V, {σ : G ≃g G | σ u = v}.ncard := by simp
    _ = ∑ v' : V, {σ : G ≃g G | σ u = v'}.ncard :=
        Finset.sum_congr rfl fun v' _ ↦ (hfib v').symm
    _ = ∑ v' : V, (Finset.univ.filter fun σ : G ≃g G ↦ σ u = v').card :=
        Finset.sum_congr rfl fun v' _ ↦ hcnt v'
    _ = Fintype.card (G ≃g G) := by
        simpa using Finset.card_eq_sum_card_fiberwise
          (f := fun σ : G ≃g G ↦ σ u) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _) |>.symm
    _ = Nat.card (G ≃g G) := (Nat.card_eq_fintype_card).symm

/-- Automorphism double-counting identity on a finite vertex-transitive graph `G`: for any finite
type `W`, map `f : W → V`, and subset `I : Set V`,
`|V| * ∑_{σ : G ≃g G} |{w | σ (f w) ∈ I}| = |Aut(G)| * (|I| * |W|)`. -/
theorem IsVertexTransitive.card_mul_finsum_ncard_preimage [Fintype V] [Fintype W]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) (f : W → V) (I : Set V) :
    Fintype.card V * ∑ᶠ σ : G ≃g G, {w : W | σ (f w) ∈ I}.ncard =
      Nat.card (G ≃g G) * (I.ncard * Fintype.card W) := by
  classical
  let _ : Fintype (G ≃g G) := autFintype G
  rw [finsum_eq_sum_of_fintype]
  have hpre (σ : G ≃g G) :
      {w : W | σ (f w) ∈ I}.ncard =
        ∑ w : W, ∑ v ∈ I.toFinset, if σ (f w) = v then 1 else 0 := by
    have h1 : {w : W | σ (f w) ∈ I}.ncard = ∑ w : W, if σ (f w) ∈ I then 1 else 0 := by
      rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
      congr 1; ext w; simp
    rw [h1]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : σ (f w) ∈ I
    · simp [hw, Set.mem_toFinset.mpr hw]
    · have hw' : σ (f w) ∉ I.toFinset := by simpa using hw
      simp [hw, hw']
  have haut (u v : V) :
      (∑ σ : G ≃g G, if σ u = v then 1 else 0) = {σ : G ≃g G | σ u = v}.ncard := by
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
    congr 1; ext σ; simp
  calc Fintype.card V * ∑ σ : G ≃g G, {w : W | σ (f w) ∈ I}.ncard
      = Fintype.card V * ∑ σ : G ≃g G, ∑ w : W, ∑ v ∈ I.toFinset,
          (if σ (f w) = v then 1 else 0) := by
          congr 1; exact Finset.sum_congr rfl fun σ _ ↦ hpre σ
    _ = Fintype.card V * ∑ w : W, ∑ v ∈ I.toFinset, ∑ σ : G ≃g G,
          (if σ (f w) = v then 1 else 0) := by
          congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ w : W, ∑ v ∈ I.toFinset, Fintype.card V * {σ : G ≃g G | σ (f w) = v}.ncard := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by rw [haut (f w) v]
    _ = ∑ _w : W, ∑ _v ∈ I.toFinset, Nat.card (G ≃g G) :=
          Finset.sum_congr rfl fun w _ ↦
            Finset.sum_congr rfl fun v _ ↦ card_mul_card_aut_eq hvt (f w) v
    _ = Nat.card (G ≃g G) * (I.ncard * Fintype.card W) := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Set.ncard_eq_toFinset_card']
          ring

/-- **Albertson--Collins No-Homomorphism Theorem (cleared-denominator form)**: if `G` is a finite
vertex-transitive simple graph and `φ : H →g G` is a graph homomorphism from a finite simple graph
`H`, then `G.indepNum * Fintype.card W ≤ H.indepNum * Fintype.card V`. -/
theorem IsVertexTransitive.indepNum_mul_card_le_of_hom [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hvt : G.IsVertexTransitive) (φ : H →g G) :
    G.indepNum * Fintype.card W ≤ H.indepNum * Fintype.card V := by
  let _ : Fintype (G ≃g G) := autFintype G
  obtain ⟨I, hImax⟩ := G.maxIndepSets_nonempty
  obtain ⟨hI, hIcard⟩ := mem_maxIndepSets.mp hImax
  have hsum : ∑ᶠ σ : G ≃g G, {w : W | σ (φ w) ∈ I}.ncard ≤ Nat.card (G ≃g G) * H.indepNum := by
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    calc ∑ σ : G ≃g G, {w : W | σ (φ w) ∈ I}.ncard
        ≤ ∑ _σ : G ≃g G, H.indepNum :=
          Finset.sum_le_sum fun σ _ ↦ ncard_le_indepNum_of_isIndepSet (hI.preimage (σ.toHom.comp φ))
      _ = Fintype.card (G ≃g G) * H.indepNum := by simp
  have hmul : Nat.card (G ≃g G) * (G.indepNum * Fintype.card W) ≤
      Nat.card (G ≃g G) * (H.indepNum * Fintype.card V) := by
    calc Nat.card (G ≃g G) * (G.indepNum * Fintype.card W)
        = Fintype.card V * ∑ᶠ σ : G ≃g G, {w : W | σ (φ w) ∈ I}.ncard := by
          rw [← hIcard, ← hvt.card_mul_finsum_ncard_preimage φ I]
      _ ≤ Fintype.card V * (Nat.card (G ≃g G) * H.indepNum) :=
          Nat.mul_le_mul_left (Fintype.card V) hsum
      _ = Nat.card (G ≃g G) * (H.indepNum * Fintype.card V) := by ring
  exact Nat.le_of_mul_le_mul_left hmul Nat.card_pos

/-- **Albertson--Collins No-Homomorphism Theorem (ratio form)**: for nonempty finite simple graphs
`G` and `H` with `G` vertex-transitive, the existence of a homomorphism `φ : H →g G` implies
`(G.indepNum : ℝ) / Fintype.card V ≤ (H.indepNum : ℝ) / Fintype.card W`. -/
theorem IsVertexTransitive.indepNum_div_card_le_of_hom [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hvt : G.IsVertexTransitive) (φ : H →g G) :
    (G.indepNum : ℝ) / Fintype.card V ≤ (H.indepNum : ℝ) / Fintype.card W := by
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hW : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff₀ hV hW]
  exact_mod_cast hvt.indepNum_mul_card_le_of_hom φ

/-- **Equality characterization in the No-Homomorphism Theorem**: for nonempty finite simple graphs
`G` and `H` with `G` vertex-transitive and `φ : H →g G`, the independence ratios of `G` and `H` are
equal if and only if the preimage `φ ⁻¹' I` of every maximum independent set `I` of `G` is a
maximum independent set of `H`. -/
theorem IsVertexTransitive.indepNum_div_card_eq_iff_of_hom [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hvt : G.IsVertexTransitive) (φ : H →g G) :
    (G.indepNum : ℝ) / Fintype.card V = (H.indepNum : ℝ) / Fintype.card W ↔
      ∀ I ∈ G.maxIndepSets, φ ⁻¹' I ∈ H.maxIndepSets := by
  let _ : Fintype (G ≃g G) := autFintype G
  have hVpos : 0 < Fintype.card V := Fintype.card_pos
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hVpos
  have hW : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_div_iff hV.ne' hW.ne']
  norm_cast
  constructor
  · intro heq I hImax
    obtain ⟨hI, hIcard⟩ := mem_maxIndepSets.mp hImax
    have hid := hvt.card_mul_finsum_ncard_preimage φ I
    rw [finsum_eq_sum_of_fintype, hIcard, heq, Nat.card_eq_fintype_card] at hid
    have hrhs : Fintype.card (G ≃g G) * (H.indepNum * Fintype.card V) =
        Fintype.card V * ∑ _σ : G ≃g G, H.indepNum := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
    rw [hrhs] at hid
    have hsum_eq : (∑ σ : G ≃g G, {w : W | σ (φ w) ∈ I}.ncard) = ∑ _σ : G ≃g G, H.indepNum :=
      Nat.eq_of_mul_eq_mul_left hVpos hid
    have hall := (Finset.sum_eq_sum_iff_of_le (fun σ _ ↦
      ncard_le_indepNum_of_isIndepSet (hI.preimage (σ.toHom.comp φ)))).mp hsum_eq
    exact mem_maxIndepSets.mpr ⟨hI.preimage φ, hall Iso.refl (Finset.mem_univ _)⟩
  · intro hall
    obtain ⟨I₀, hI₀⟩ := G.maxIndepSets_nonempty
    have hterm (σ : G ≃g G) : {w : W | σ (φ w) ∈ I₀}.ncard = H.indepNum :=
      (mem_maxIndepSets.mp (hall (σ ⁻¹' I₀) ((σ.preimage_mem_maxIndepSets_iff).mpr hI₀))).2
    have hid := hvt.card_mul_finsum_ncard_preimage φ I₀
    rw [finsum_eq_sum_of_fintype, (mem_maxIndepSets.mp hI₀).2] at hid
    have hsum : (∑ σ : G ≃g G, {w : W | σ (φ w) ∈ I₀}.ncard) =
        Nat.card (G ≃g G) * H.indepNum := by
      simp [hterm, Nat.card_eq_fintype_card]
    rw [hsum] at hid
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (by linarith)

/-- **Induced-subgraph independence inequality (cleared-denominator form)**: in a finite
vertex-transitive simple graph `G`, every vertex subset `B : Set V` satisfies
`B.ncard * G.indepNum ≤ Fintype.card V * (G.induce B).indepNum`. -/
theorem IsVertexTransitive.ncard_mul_indepNum_le_induce [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (B : Set V) :
    B.ncard * G.indepNum ≤ Fintype.card V * (G.induce B).indepNum := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  have h := hvt.indepNum_mul_card_le_of_hom (Embedding.induce B).toHom
  rw [← Nat.card_eq_fintype_card (α := B), Nat.card_coe_set_eq] at h
  linarith

/-- **Induced-subgraph independence ratio bound (Cameron--Ku)**: in a finite vertex-transitive
simple graph `G`, every nonempty subset `B : Set V` satisfies
`(G.indepNum : ℝ) / Fintype.card V ≤ ((G.induce B).indepNum : ℝ) / B.ncard`. -/
theorem IsVertexTransitive.indepNum_div_card_le_induce [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) {B : Set V} (hB : B.Nonempty) :
    (G.indepNum : ℝ) / Fintype.card V ≤ ((G.induce B).indepNum : ℝ) / B.ncard := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  have : Nonempty B := hB.to_subtype
  have : Nonempty V := ⟨hB.some⟩
  have hBcard : (Fintype.card B : ℝ) = B.ncard := by
    exact_mod_cast (Nat.card_eq_fintype_card (α := B)).symm.trans (Nat.card_coe_set_eq B)
  rw [← hBcard]
  exact hvt.indepNum_div_card_le_of_hom (Embedding.induce B).toHom

private lemma indepNum_div_card_eq_induce_preimage_iff [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) {B : Set V} (hB : B.Nonempty) :
    (G.indepNum : ℝ) / Fintype.card V = ((G.induce B).indepNum : ℝ) / B.ncard ↔
      ∀ S ∈ G.maxIndepSets, (Subtype.val : B → V) ⁻¹' S ∈ (G.induce B).maxIndepSets := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  have : Nonempty B := hB.to_subtype
  have : Nonempty V := ⟨hB.some⟩
  have hBcard : (Fintype.card B : ℝ) = B.ncard := by
    exact_mod_cast (Nat.card_eq_fintype_card (α := B)).symm.trans (Nat.card_coe_set_eq B)
  rw [← hBcard]
  exact hvt.indepNum_div_card_eq_iff_of_hom (Embedding.induce B).toHom

/-- If a nonempty subset `B : Set V` of a finite vertex-transitive graph `G` attains equality in the
induced-subgraph ratio bound, then `(Subtype.val : B → V) ⁻¹' S` is a maximum independent set of
`G.induce B` for every `S ∈ G.maxIndepSets`. -/
theorem IsVertexTransitive.preimage_mem_maxIndepSets_induce_of_eq [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) {B : Set V} (hB : B.Nonempty)
    (heq : (G.indepNum : ℝ) / Fintype.card V = ((G.induce B).indepNum : ℝ) / B.ncard) :
    ∀ S ∈ G.maxIndepSets, (Subtype.val : B → V) ⁻¹' S ∈ (G.induce B).maxIndepSets :=
  (indepNum_div_card_eq_induce_preimage_iff hvt hB).mp heq

/-- If a nonempty subset `B : Set V` of a finite vertex-transitive graph `G` attains equality in the
induced-subgraph ratio bound, then `(S ∩ B).ncard = (G.induce B).indepNum` for every
`S ∈ G.maxIndepSets`. -/
theorem IsVertexTransitive.ncard_inter_eq_indepNum_induce_of_eq [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) {B : Set V} (hB : B.Nonempty)
    (heq : (G.indepNum : ℝ) / Fintype.card V = ((G.induce B).indepNum : ℝ) / B.ncard) :
    ∀ S ∈ G.maxIndepSets, (S ∩ B).ncard = (G.induce B).indepNum := by
  intro S hS
  have hpre := hvt.preimage_mem_maxIndepSets_induce_of_eq hB heq S hS
  have himg : Subtype.val '' ((Subtype.val : B → V) ⁻¹' S) = S ∩ B := by ext v; simp [and_comm]
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (mem_maxIndepSets.mp hpre).2

/-- Equality characterization for the induced-subgraph independence ratio bound on a finite
vertex-transitive graph `G` and nonempty `B : Set V`. -/
theorem IsVertexTransitive.indepNum_div_card_eq_induce_iff [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) {B : Set V} (hB : B.Nonempty) :
    (G.indepNum : ℝ) / Fintype.card V = ((G.induce B).indepNum : ℝ) / B.ncard ↔
      ∀ S ∈ G.maxIndepSets, (S ∩ B).ncard = (G.induce B).indepNum := by
  refine ⟨hvt.ncard_inter_eq_indepNum_induce_of_eq hB, fun hall ↦ ?_⟩
  rw [indepNum_div_card_eq_induce_preimage_iff hvt hB]
  intro S hS
  have himg : Subtype.val '' ((Subtype.val : B → V) ⁻¹' S) = S ∩ B := by ext v; simp [and_comm]
  refine mem_maxIndepSets.mpr ⟨(mem_maxIndepSets.mp hS).1.preimage (Embedding.induce B).toHom, ?_⟩
  rw [← hall S hS, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Universal lower bound on the independence number of a tensor product of finite simple graphs:
`max (G.indepNum * Fintype.card W) (H.indepNum * Fintype.card V) ≤ (G.tensorProd H).indepNum`. -/
theorem max_indepNum_mul_card_le_tensorProd [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    max (G.indepNum * Fintype.card W) (H.indepNum * Fintype.card V) ≤
      (G.tensorProd H).indepNum := by
  classical
  refine max_le ?_ ?_
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have hind : (G.tensorProd H).IsIndepSet ((I ×ˢ (Finset.univ : Finset W) : Finset (V × W)) :
        Set (V × W)) := by
      simpa [Finset.coe_product] using hI.isIndepSet.prod_left H Set.univ
    simpa [Finset.card_product, hI.card_eq] using hind.card_le_indepNum
  · obtain ⟨J, hJ⟩ := H.exists_isNIndepSet_indepNum
    have hind : (G.tensorProd H).IsIndepSet (((Finset.univ : Finset V) ×ˢ J : Finset (V × W)) :
        Set (V × W)) := by
      simpa [Finset.coe_product] using hJ.isIndepSet.prod_right G Set.univ
    simpa [Finset.card_product, hJ.card_eq, mul_comm] using hind.card_le_indepNum

/-- Exact independence number of positive tensor powers of a finite vertex-transitive simple graph:
for `0 < n`, `(G.tensorPow n).indepNum = G.indepNum * Fintype.card V ^ (n - 1)`. -/
theorem IsVertexTransitive.indepNum_tensorPow [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) {n : ℕ} (hn : 0 < n) :
    (G.tensorPow n).indepNum = G.indepNum * Fintype.card V ^ (n - 1) := by
  by_cases hV : Nonempty V
  · let π : G.tensorPow n →g G := piTensorProdProj (fun _ : Fin n ↦ G) ⟨0, hn⟩
    let δ : G →g G.tensorPow n := tensorPowDiagHom hn fun _ ↦ Hom.id
    have heq : (G.tensorPow n).indepNum * Fintype.card V =
        G.indepNum * Fintype.card (Fin n → V) :=
      le_antisymm ((hvt.tensorPow n).indepNum_mul_card_le_of_hom δ)
        (hvt.indepNum_mul_card_le_of_hom π)
    have hpow : Fintype.card (Fin n → V) = Fintype.card V ^ (n - 1) * Fintype.card V := by
      rw [Fintype.card_fun, Fintype.card_fin, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow, ← mul_assoc] at heq
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos heq
  · rw [not_nonempty_iff] at hV
    have : IsEmpty (Fin n → V) := ⟨fun f ↦ hV.false (f ⟨0, hn⟩)⟩
    simp

/-- Independence ratio invariance for positive tensor powers of a nonempty finite vertex-transitive
simple graph. -/
theorem IsVertexTransitive.indepNum_tensorPow_div_card [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) {n : ℕ} (hn : 0 < n) :
    ((G.tensorPow n).indepNum : ℝ) / Fintype.card (Fin n → V) =
      (G.indepNum : ℝ) / Fintype.card V := by
  let π : G.tensorPow n →g G := piTensorProdProj (fun _ : Fin n ↦ G) ⟨0, hn⟩
  let δ : G →g G.tensorPow n := tensorPowDiagHom hn fun _ ↦ Hom.id
  exact le_antisymm ((hvt.tensorPow n).indepNum_div_card_le_of_hom δ)
    (hvt.indepNum_div_card_le_of_hom π)

end NoHomomorphism

/-! ### 4. Vertex-Transitive Bipartite Ratio and Closed-Neighborhood Ratio Bound -/

section BipartiteAndClosedNeighborhood

variable {V : Type*}

/-- Every finite vertex-transitive simple graph `G ≠ ⊥` satisfies `2 * G.indepNum ≤ Fintype.card V`.
-/
theorem IsVertexTransitive.two_mul_indepNum_le_card [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (hne : G ≠ ⊥) :
    2 * G.indepNum ≤ Fintype.card V := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra! hno
    exact hne
      (SimpleGraph.ext <| funext fun x ↦ funext fun y ↦ propext ⟨fun h ↦ hno x y h, False.elim⟩)
  obtain ⟨u, v, huv⟩ := hex
  let φ : (⊤ : SimpleGraph (Fin 2)) →g G :=
    { toFun := ![u, v]
      map_rel' := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [huv.symm] }
  have h := hvt.indepNum_mul_card_le_of_hom φ
  rw [Fintype.card_fin, indepNum_top_of_nonempty, one_mul, mul_comm] at h
  exact h

/-- Every nonempty finite vertex-transitive simple graph `G ≠ ⊥` has independence ratio at most
`1 / 2`. -/
theorem IsVertexTransitive.indepNum_div_card_le_one_half [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) (hne : G ≠ ⊥) :
    (G.indepNum : ℝ) / Fintype.card V ≤ 1 / 2 := by
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff₀ hV (by norm_num : (0 : ℝ) < 2)]
  have h := hvt.two_mul_indepNum_le_card hne
  exact_mod_cast (by linarith : G.indepNum * 2 ≤ 1 * Fintype.card V)

/-- For every `n : ℕ`, the cycle graph `cycleGraph n` is vertex-transitive. -/
theorem cycleGraph_isVertexTransitive_all (n : ℕ) : (cycleGraph n).IsVertexTransitive := by
  cases n with
  | zero => exact fun u ↦ u.elim0
  | succ m =>
    rw [cycleGraph_eq_circulantGraph m]
    exact circulantGraph_isVertexTransitive {1}

private lemma even_fin_sub_val_ne_one {N a b : ℕ} (hb : 2 * b + 1 < N)
    (u v : Fin N) (hu : u.val = 2 * a) (hv : v.val = 2 * b) :
    (u - v).val ≠ 1 := by
  rcases Nat.lt_or_ge u.val v.val with hlt | hge
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]
    omega
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)]
    omega

/-- For every `n ≥ 2`, the independence number of `cycleGraph n` is `n / 2`. -/
theorem indepNum_cycleGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) : (cycleGraph n).indepNum = n / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hne : cycleGraph (m + 2) ≠ ⊥ := by
    intro h
    have hadj : (cycleGraph (m + 2)).Adj 1 0 := cycleGraph_adj.mpr (Or.inl (by simp))
    rw [h] at hadj
    exact hadj
  refine le_antisymm ?_ ?_
  · have h2 := (cycleGraph_isVertexTransitive_all (m + 2)).two_mul_indepNum_le_card hne
    rw [Fintype.card_fin] at h2
    omega
  · let f : Fin ((m + 2) / 2) → Fin (m + 2) := fun j ↦ ⟨2 * j.val, by omega⟩
    have hf : Function.Injective f := fun a b h ↦ by
      have hv := congrArg Fin.val h; dsimp only [f] at hv; exact Fin.ext (by omega)
    let s : Finset (Fin (m + 2)) := Finset.univ.map ⟨f, hf⟩
    have hind : (cycleGraph (m + 2)).IsIndepSet (s : Set (Fin (m + 2))) := by
      intro x hx y hy _ hadj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
      rcases cycleGraph_adj'.mp hadj with h1 | h2
      · exact even_fin_sub_val_ne_one (by omega) (f i) (f j) rfl rfl h1
      · exact even_fin_sub_val_ne_one (by omega) (f j) (f i) rfl rfl h2
    simpa [s] using hind.card_le_indepNum

private def closedWalkCycleHom {G : SimpleGraph V} {u : V} (p : G.Walk u u) (hp : 3 ≤ p.length) :
    cycleGraph p.length →g G where
  toFun i := p.getVert i.val
  map_rel' := by
    intro i j hij
    have key {a b : Fin p.length} (h : (b - a).val = 1) :
        G.Adj (p.getVert a.val) (p.getVert b.val) := by
      rcases Nat.lt_or_ge b.val a.val with hba | hab
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hba)] at h
        rw [show a.val = p.length - 1 by omega, show b.val = 0 by omega, Walk.getVert_zero]
        exact p.adj_penultimate fun hnil ↦ by cases hnil; simp at hp
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hab)] at h
        rw [show b.val = a.val + 1 by omega]
        exact p.adj_getVert_succ a.isLt
    exact (cycleGraph_adj'.mp hij).elim (fun h ↦ (key h).symm) key

/-- **Bipartite characterization of equality at `1 / 2`**: a nonempty finite vertex-transitive
simple graph `G ≠ ⊥` satisfies `(G.indepNum : ℝ) / Fintype.card V = 1 / 2` if and only if `G` is
bipartite. -/
theorem IsVertexTransitive.indepNum_div_card_eq_one_half_iff_isBipartite [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) (hne : G ≠ ⊥) :
    (G.indepNum : ℝ) / Fintype.card V = 1 / 2 ↔ G.IsBipartite := by
  constructor
  · intro heq
    have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have heq_nat : 2 * G.indepNum = Fintype.card V := by
      rw [div_eq_div_iff hV.ne' (by norm_num : (2 : ℝ) ≠ 0)] at heq
      have h' : G.indepNum * 2 = 1 * Fintype.card V := by exact_mod_cast heq
      linarith
    refine isBipartite_iff_forall_walk_even_length.mpr fun u w ↦ ?_
    by_contra hnot_even
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnot_even
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · cases w with
        | nil => simp at hk
        | @cons _ _ _ hadj q =>
          cases q with
          | nil => exact False.elim (G.loopless.irrefl u hadj)
          | cons _ _ => simp at hk
      · exact hpos
    have hlen3 : 3 ≤ w.length := by omega
    have hhom := hvt.indepNum_mul_card_le_of_hom (closedWalkCycleHom w hlen3)
    rw [Fintype.card_fin, indepNum_cycleGraph_of_two_le (by omega), hk,
      show (2 * k + 1) / 2 = k by omega] at hhom
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    nlinarith
  · rintro ⟨c⟩
    have htop_vt : (⊤ : SimpleGraph (Fin 2)).IsVertexTransitive := fun u v ↦
      ⟨{ toEquiv := Equiv.swap u v, map_rel_iff' := by simp }, Equiv.swap_apply_left u v⟩
    have hge := htop_vt.indepNum_div_card_le_of_hom c
    rw [indepNum_top_of_nonempty, Fintype.card_fin] at hge
    norm_num at hge
    exact le_antisymm (hvt.indepNum_div_card_le_one_half hne) hge

/-- **Independent-set replacement lemma**: for any two independent sets `S` and `A` of `G`,
`(S \ G.setClosedNeighborSet A) ∪ A` is an independent set of `G`. -/
theorem IsIndepSet.sdiff_setClosedNeighborSet_union {G : SimpleGraph V} {S A : Set V}
    (hS : G.IsIndepSet S) (hA : G.IsIndepSet A) :
    G.IsIndepSet ((S \ G.setClosedNeighborSet A) ∪ A) := by
  intro x hx y hy hxy hadj
  rcases hx with ⟨hxS, hxN⟩ | hxA <;> rcases hy with ⟨hyS, hyN⟩ | hyA
  · exact hS hxS hyS hxy hadj
  · exact hxN ((G.mem_setClosedNeighborSet A x).mpr (Or.inr ⟨y, hyA, hadj.symm⟩))
  · exact hyN ((G.mem_setClosedNeighborSet A y).mpr (Or.inr ⟨x, hxA, hadj⟩))
  · exact hA hxA hyA hxy hadj

/-- On a finite-vertex graph `G`, every independent set `A` and every `S ∈ G.maxIndepSets` satisfy
`A.ncard ≤ (S ∩ G.setClosedNeighborSet A).ncard`. -/
theorem ncard_le_ncard_inter_setClosedNeighborSet_of_mem [Finite V] {G : SimpleGraph V}
    {A S : Set V} (hA : G.IsIndepSet A) (hS : S ∈ G.maxIndepSets) :
    A.ncard ≤ (S ∩ G.setClosedNeighborSet A).ncard := by
  obtain ⟨hS_ind, hS_card⟩ := mem_maxIndepSets.mp hS
  have hS'_le := ncard_le_indepNum_of_isIndepSet (hS_ind.sdiff_setClosedNeighborSet_union hA)
  have hdisj : Disjoint (S \ G.setClosedNeighborSet A) A :=
    Set.disjoint_left.mpr fun v hv hvA ↦ hv.2 ((G.mem_setClosedNeighborSet A v).mpr (Or.inl hvA))
  have hunion := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hsplit := ncard_sdiff_add_ncard_inter S (G.setClosedNeighborSet A)
  omega

/-- On a finite-vertex graph `G`, for an independent set `A` and `S ∈ G.maxIndepSets`, equality
`(S ∩ G.setClosedNeighborSet A).ncard = A.ncard` holds if and only if the replacement set
`(S \ G.setClosedNeighborSet A) ∪ A` belongs to `G.maxIndepSets`. -/
theorem ncard_inter_setClosedNeighborSet_eq_iff_mem_maxIndepSets [Finite V] {G : SimpleGraph V}
    {A S : Set V} (hA : G.IsIndepSet A) (hS : S ∈ G.maxIndepSets) :
    (S ∩ G.setClosedNeighborSet A).ncard = A.ncard ↔
      (S \ G.setClosedNeighborSet A) ∪ A ∈ G.maxIndepSets := by
  obtain ⟨hS_ind, hS_card⟩ := mem_maxIndepSets.mp hS
  have hdisj : Disjoint (S \ G.setClosedNeighborSet A) A :=
    Set.disjoint_left.mpr fun v hv hvA ↦ hv.2 ((G.mem_setClosedNeighborSet A v).mpr (Or.inl hvA))
  have hunion := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hsplit := ncard_sdiff_add_ncard_inter S (G.setClosedNeighborSet A)
  rw [mem_maxIndepSets, and_iff_right (hS_ind.sdiff_setClosedNeighborSet_union hA)]
  omega

/-- **Closed-neighborhood independence inequality (cleared-denominator form)**: in a finite
vertex-transitive simple graph `G`, every independent set `A : Set V` satisfies
`A.ncard * Fintype.card V ≤ G.indepNum * (G.setClosedNeighborSet A).ncard`. -/
theorem IsVertexTransitive.ncard_mul_card_le_indepNum_mul_setClosedNeighborSet [Fintype V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) {A : Set V} (hA : G.IsIndepSet A) :
    A.ncard * Fintype.card V ≤ G.indepNum * (G.setClosedNeighborSet A).ncard := by
  classical
  let ℳ : Finset (Set V) := G.maxIndepSets.toFinset
  have hMpos : 0 < G.maxIndepSets.ncard := ncard_pos_of_nonempty G.maxIndepSets_nonempty
  have hid := hvt.card_mul_finsum_ncard_inter_maxIndepSets (G.setClosedNeighborSet A)
  have hfinsum : (∑ᶠ S ∈ G.maxIndepSets, (S ∩ G.setClosedNeighborSet A).ncard) =
      ∑ S ∈ ℳ, (S ∩ G.setClosedNeighborSet A).ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite G.maxIndepSets)]
    exact Finset.sum_congr (by ext S; simp [ℳ]) fun _ _ ↦ rfl
  rw [hfinsum] at hid
  have hsum_le : G.maxIndepSets.ncard * A.ncard ≤
      ∑ S ∈ ℳ, (S ∩ G.setClosedNeighborSet A).ncard := by
    calc G.maxIndepSets.ncard * A.ncard
        = ∑ _S ∈ ℳ, A.ncard := by simp [ℳ, Set.ncard_eq_toFinset_card']
      _ ≤ ∑ S ∈ ℳ, (S ∩ G.setClosedNeighborSet A).ncard :=
          Finset.sum_le_sum fun S hSM ↦
            ncard_le_ncard_inter_setClosedNeighborSet_of_mem hA (Set.mem_toFinset.mp hSM)
  have hmul : G.maxIndepSets.ncard * (A.ncard * Fintype.card V) ≤
      G.maxIndepSets.ncard * (G.indepNum * (G.setClosedNeighborSet A).ncard) := by
    calc G.maxIndepSets.ncard * (A.ncard * Fintype.card V)
        = Fintype.card V * (G.maxIndepSets.ncard * A.ncard) := by ring
      _ ≤ Fintype.card V * ∑ S ∈ ℳ, (S ∩ G.setClosedNeighborSet A).ncard :=
          Nat.mul_le_mul_left (Fintype.card V) hsum_le
      _ = G.indepNum * (G.setClosedNeighborSet A).ncard * G.maxIndepSets.ncard := hid
      _ = G.maxIndepSets.ncard * (G.indepNum * (G.setClosedNeighborSet A).ncard) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hMpos

/-- **Closed-neighborhood independence ratio bound**: in a nonempty finite vertex-transitive simple
graph `G`, every independent set `A : Set V` satisfies
`(A.ncard : ℝ) / (G.setClosedNeighborSet A).ncard ≤ (G.indepNum : ℝ) / Fintype.card V`. -/
theorem IsVertexTransitive.ncard_div_setClosedNeighborSet_le [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) {A : Set V} (hA : G.IsIndepSet A) :
    (A.ncard : ℝ) / (G.setClosedNeighborSet A).ncard ≤
      (G.indepNum : ℝ) / Fintype.card V := by
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp only [Set.ncard_empty, CharP.cast_eq_zero, zero_div]
    positivity
  · have hNne : (G.setClosedNeighborSet A).Nonempty :=
      hAne.mono fun v hv ↦ (G.mem_setClosedNeighborSet A v).mpr (Or.inl hv)
    have hN : (0 : ℝ) < (G.setClosedNeighborSet A).ncard :=
      Nat.cast_pos.mpr (ncard_pos_of_nonempty hNne)
    rw [div_le_div_iff₀ hN hV]
    exact_mod_cast hvt.ncard_mul_card_le_indepNum_mul_setClosedNeighborSet hA

/-- On any nonempty finite-vertex graph `G`, any vertex subset `A : Set V` satisfying
`(A.ncard : ℝ) / (G.setClosedNeighborSet A).ncard = (G.indepNum : ℝ) / Fintype.card V` is
nonempty. -/
theorem nonempty_of_ncard_div_setClosedNeighborSet_eq [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {A : Set V}
    (heq : (A.ncard : ℝ) / (G.setClosedNeighborSet A).ncard =
      (G.indepNum : ℝ) / Fintype.card V) :
    A.Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp only [Set.ncard_empty, CharP.cast_eq_zero, zero_div] at heq
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hind : G.IsIndepSet (({v₀} : Finset V) : Set V) := by
      intro _ hu _ hv huv _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
      exact huv (hu.trans hv.symm)
    have h1 : 1 ≤ G.indepNum := by simpa using hind.card_le_indepNum
    have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hpos : (0 : ℝ) < (G.indepNum : ℝ) / Fintype.card V := by positivity
    linarith
  · exact hAne

/-- **Closed-neighborhood equality rigidity (intersection size)**: if an independent set `A` of a
nonempty finite vertex-transitive graph `G` attains
`(A.ncard : ℝ) / (G.setClosedNeighborSet A).ncard = (G.indepNum : ℝ) / Fintype.card V`, then
`(S ∩ G.setClosedNeighborSet A).ncard = A.ncard` for every `S ∈ G.maxIndepSets`. -/
theorem IsVertexTransitive.ncard_inter_setClosedNeighborSet_eq_of_eq [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) {A : Set V} (hA : G.IsIndepSet A)
    (heq : (A.ncard : ℝ) / (G.setClosedNeighborSet A).ncard =
      (G.indepNum : ℝ) / Fintype.card V) :
    ∀ S ∈ G.maxIndepSets, (S ∩ G.setClosedNeighborSet A).ncard = A.ncard := by
  classical
  have hAne : A.Nonempty := nonempty_of_ncard_div_setClosedNeighborSet_eq heq
  have hNne : (G.setClosedNeighborSet A).Nonempty :=
    hAne.mono fun v hv ↦ (G.mem_setClosedNeighborSet A v).mpr (Or.inl hv)
  have hVpos : 0 < Fintype.card V := Fintype.card_pos
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hVpos
  have hN : (0 : ℝ) < (G.setClosedNeighborSet A).ncard :=
    Nat.cast_pos.mpr (ncard_pos_of_nonempty hNne)
  rw [div_eq_div_iff hN.ne' hV.ne'] at heq
  have heq_nat : A.ncard * Fintype.card V = G.indepNum * (G.setClosedNeighborSet A).ncard := by
    exact_mod_cast heq
  let ℳ : Finset (Set V) := G.maxIndepSets.toFinset
  have hid := hvt.card_mul_finsum_ncard_inter_maxIndepSets (G.setClosedNeighborSet A)
  have hfinsum : (∑ᶠ S ∈ G.maxIndepSets, (S ∩ G.setClosedNeighborSet A).ncard) =
      ∑ S ∈ ℳ, (S ∩ G.setClosedNeighborSet A).ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite G.maxIndepSets)]
    exact Finset.sum_congr (by ext S; simp [ℳ]) fun _ _ ↦ rfl
  rw [hfinsum, ← heq_nat] at hid
  have hrhs : A.ncard * Fintype.card V * G.maxIndepSets.ncard =
      Fintype.card V * ∑ _S ∈ ℳ, A.ncard := by
    simp only [Finset.sum_const, smul_eq_mul, ℳ, Set.ncard_eq_toFinset_card']
    ring
  rw [hrhs] at hid
  have hsum_eq : (∑ S ∈ ℳ, (S ∩ G.setClosedNeighborSet A).ncard) = ∑ _S ∈ ℳ, A.ncard :=
    Nat.eq_of_mul_eq_mul_left hVpos hid
  have hall := (Finset.sum_eq_sum_iff_of_le (fun S hSM ↦
    ncard_le_ncard_inter_setClosedNeighborSet_of_mem hA (Set.mem_toFinset.mp hSM))).mp
      hsum_eq.symm
  exact fun S hS ↦ (hall S (Set.mem_toFinset.mpr hS)).symm

/-- **Closed-neighborhood equality rigidity (replacement closure)**: if an independent set `A` of a
nonempty finite vertex-transitive graph `G` attains
`(A.ncard : ℝ) / (G.setClosedNeighborSet A).ncard = (G.indepNum : ℝ) / Fintype.card V`, then
`(S \ G.setClosedNeighborSet A) ∪ A ∈ G.maxIndepSets` for every `S ∈ G.maxIndepSets`. -/
theorem IsVertexTransitive.sdiff_setClosedNeighborSet_union_mem_of_eq [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) {A : Set V} (hA : G.IsIndepSet A)
    (heq : (A.ncard : ℝ) / (G.setClosedNeighborSet A).ncard =
      (G.indepNum : ℝ) / Fintype.card V) :
    ∀ S ∈ G.maxIndepSets, (S \ G.setClosedNeighborSet A) ∪ A ∈ G.maxIndepSets := fun S hS ↦
  (ncard_inter_setClosedNeighborSet_eq_iff_mem_maxIndepSets hA hS).mp
    (hvt.ncard_inter_setClosedNeighborSet_eq_of_eq hA heq S hS)

/-- **Closed-neighborhood equality rigidity (extension to a maximum independent set)**: if an
independent set `A` of a nonempty finite vertex-transitive graph `G` attains
`(A.ncard : ℝ) / (G.setClosedNeighborSet A).ncard = (G.indepNum : ℝ) / Fintype.card V`, then `A`
is contained in at least one maximum independent set `S ∈ G.maxIndepSets`. -/
theorem IsVertexTransitive.exists_mem_maxIndepSets_subset_of_eq [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) {A : Set V} (hA : G.IsIndepSet A)
    (heq : (A.ncard : ℝ) / (G.setClosedNeighborSet A).ncard =
      (G.indepNum : ℝ) / Fintype.card V) :
    ∃ S ∈ G.maxIndepSets, A ⊆ S := by
  obtain ⟨S₀, hS₀⟩ := G.maxIndepSets_nonempty
  exact ⟨(S₀ \ G.setClosedNeighborSet A) ∪ A,
    hvt.sdiff_setClosedNeighborSet_union_mem_of_eq hA heq S₀ hS₀, Set.subset_union_right⟩

end BipartiteAndClosedNeighborhood

/-! ### 5. Concrete Nontrivial Benchmark and Sharpness Witnesses -/

section Benchmarks

/-- The independence ratio of the 5-cycle `cycleGraph 5` is `2 / 5`. -/
theorem indepNum_div_card_cycleGraph_five :
    ((cycleGraph 5).indepNum : ℝ) / Fintype.card (Fin 5) = 2 / 5 := by
  rw [indepNum_cycleGraph_of_two_le (by decide), Fintype.card_fin]
  norm_num

/-- Non-bipartite vertex-transitive benchmark on `cycleGraph 5`: `C_5` is vertex-transitive and not
bipartite, with independence ratio `2 / 5 < 1 / 2`. -/
theorem cycleGraph_five_noHomomorphism_benchmark :
    (cycleGraph 5).IsVertexTransitive ∧ ¬ (cycleGraph 5).IsBipartite ∧
      ((cycleGraph 5).indepNum : ℝ) / Fintype.card (Fin 5) = 2 / 5 ∧
      ((cycleGraph 5).indepNum : ℝ) / Fintype.card (Fin 5) < 1 / 2 := by
  have hvt := cycleGraph_isVertexTransitive_all 5
  have hne : cycleGraph 5 ≠ ⊥ := by
    intro h; have hadj : (cycleGraph 5).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have hrat := indepNum_div_card_cycleGraph_five
  have hnbip : ¬ (cycleGraph 5).IsBipartite := by
    rw [← hvt.indepNum_div_card_eq_one_half_iff_isBipartite hne, hrat]; norm_num
  exact ⟨hvt, hnbip, hrat, by rw [hrat]; norm_num⟩

/-- Concrete obstruction via the No-Homomorphism Theorem: there is no graph homomorphism from
`cycleGraph 3` to `cycleGraph 5`. -/
theorem isEmpty_hom_cycleGraph_three_cycleGraph_five :
    IsEmpty (cycleGraph 3 →g cycleGraph 5) :=
  ⟨fun φ ↦ by
    have h := (cycleGraph_isVertexTransitive_all 5).indepNum_mul_card_le_of_hom φ
    rw [indepNum_cycleGraph_of_two_le (by decide), indepNum_cycleGraph_of_two_le (by decide),
      Fintype.card_fin, Fintype.card_fin] at h
    omega⟩

/-- The independence ratio of the 4-cycle `cycleGraph 4` is `1 / 2`. -/
theorem indepNum_div_card_cycleGraph_four :
    ((cycleGraph 4).indepNum : ℝ) / Fintype.card (Fin 4) = 1 / 2 := by
  rw [indepNum_cycleGraph_of_two_le (by decide), Fintype.card_fin]
  norm_num

/-- Bipartite vertex-transitive benchmark on `cycleGraph 4`: `C_4` has edges, is vertex-transitive,
is bipartite, and attains the upper threshold `1 / 2`. -/
theorem cycleGraph_four_bipartite_ratio_benchmark :
    (cycleGraph 4).IsVertexTransitive ∧ cycleGraph 4 ≠ ⊥ ∧ (cycleGraph 4).IsBipartite ∧
      ((cycleGraph 4).indepNum : ℝ) / Fintype.card (Fin 4) = 1 / 2 := by
  refine ⟨cycleGraph_isVertexTransitive_all 4, ?_, IsBipartite.cycleGraph_of_even (by decide),
    indepNum_div_card_cycleGraph_four⟩
  intro h; have hadj : (cycleGraph 4).Adj 0 1 := by decide
  rw [h] at hadj; exact hadj

private lemma indepNum_pathGraph_three : (pathGraph 3).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (pathGraph 3).exists_isNIndepSet_indepNum
    have hnot_univ : s ≠ Finset.univ := fun huniv ↦ by
      subst huniv
      exact hs.isIndepSet (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ (1 : Fin 3))
        (by decide) (by decide)
    have hlt : s.card < 3 := by
      simpa using Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, hnot_univ⟩)
    rw [← hs.card_eq]; omega
  · have hind : (pathGraph 3).IsIndepSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
      intro x hx y hy hxy hadj
      fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]
    simpa using hind.card_le_indepNum

/-- The 3-vertex path `pathGraph 3` is not vertex-transitive. -/
theorem not_pathGraph_three_isVertexTransitive : ¬ (pathGraph 3).IsVertexTransitive := by
  intro hvt
  have hne : pathGraph 3 ≠ ⊥ := by
    intro h; have hadj : (pathGraph 3).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have hle := hvt.two_mul_indepNum_le_card hne
  rw [indepNum_pathGraph_three, Fintype.card_fin] at hle
  omega

/-- The independence ratio of `pathGraph 3` is `2 / 3`. -/
theorem indepNum_div_card_pathGraph_three :
    ((pathGraph 3).indepNum : ℝ) / Fintype.card (Fin 3) = 2 / 3 := by
  rw [indepNum_pathGraph_three, Fintype.card_fin]
  norm_num

/-- Sharpness witness on `pathGraph 3`: `P_3` has edges and is not vertex-transitive, its
independence ratio `2 / 3` strictly exceeds `1 / 2`, and the edge homomorphism `K_2 →g P_3`
reverses the No-Homomorphism inequality when target vertex-transitivity is omitted. -/
theorem pathGraph_three_sharpness_benchmark :
    pathGraph 3 ≠ ⊥ ∧ ¬ (pathGraph 3).IsVertexTransitive ∧
      1 / 2 < ((pathGraph 3).indepNum : ℝ) / Fintype.card (Fin 3) ∧
      Nonempty ((⊤ : SimpleGraph (Fin 2)) →g pathGraph 3) ∧
      (((⊤ : SimpleGraph (Fin 2)).indepNum : ℝ) / Fintype.card (Fin 2)) <
        ((pathGraph 3).indepNum : ℝ) / Fintype.card (Fin 3) := by
  have hne : pathGraph 3 ≠ ⊥ := by
    intro h; have hadj : (pathGraph 3).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  let φ : (⊤ : SimpleGraph (Fin 2)) →g pathGraph 3 :=
    { toFun := ![0, 1]
      map_rel' := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj] }
  refine ⟨hne, not_pathGraph_three_isVertexTransitive, ?_, ⟨φ⟩, ?_⟩
  · rw [indepNum_div_card_pathGraph_three]; norm_num
  · rw [indepNum_top_of_nonempty, Fintype.card_fin, indepNum_div_card_pathGraph_three]; norm_num

end Benchmarks

end SimpleGraph
