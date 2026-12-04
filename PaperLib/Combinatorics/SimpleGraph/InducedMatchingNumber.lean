module

public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber

import PaperLib.Combinatorics.ExtremalGraphTheory.InducedMatching

/-!
# Induced Matching Number and Maximum Induced Matchings of Simple Graphs

This module defines vertex saturation under edge sets (`SimpleGraph.IsMatchingSaturated`), the
induced matching number (`SimpleGraph.inducedMatchingNumber`), and maximum induced matchings
(`SimpleGraph.IsMaximumInducedMatching`) on simple graphs, and establishes attainment and order
characterizations on finite vertex types, comparison with `SimpleGraph.matchingNumber`, behavior
under induced subgraph embeddings and graph isomorphisms, additivity over disjoint graph sums, and
exact evaluations on `pathGraph 4` and `pathGraph 5`.

## Main declarations

- **Vertex saturation and maximum induced matchings**:
  `SimpleGraph.IsMatchingSaturated`, `SimpleGraph.isMatchingSaturated_def`,
  `SimpleGraph.isMatchingSaturated_iff`, `SimpleGraph.isMatchingSaturated_empty`,
  `SimpleGraph.isMatchingSaturated_singleton_iff`, `SimpleGraph.isMatchingSaturated_insert_iff`,
  `SimpleGraph.inducedMatchingNumber`, `SimpleGraph.inducedMatchingNumber_def`,
  `SimpleGraph.IsMaximumInducedMatching`, `SimpleGraph.isMaximumInducedMatching_def`,
  `SimpleGraph.isMaximumInducedMatching_iff`.
- **Finite attainment, characterizations, and bounds**:
  `SimpleGraph.IsInducedMatching.ncard_le_inducedMatchingNumber`,
  `SimpleGraph.IsInducedMatching.card_le_inducedMatchingNumber`,
  `SimpleGraph.exists_isInducedMatching_ncard_eq_inducedMatchingNumber`,
  `SimpleGraph.exists_isMaximumInducedMatching`,
  `SimpleGraph.isMaximumInducedMatching_iff_ncard_eq`,
  `SimpleGraph.le_inducedMatchingNumber_iff`, `SimpleGraph.inducedMatchingNumber_le_iff`,
  `SimpleGraph.inducedMatchingNumber_eq_iff`, `SimpleGraph.inducedMatchingNumber_bot`,
  `SimpleGraph.inducedMatchingNumber_eq_zero_iff`, `SimpleGraph.inducedMatchingNumber_pos_iff`,
  `SimpleGraph.two_mul_inducedMatchingNumber_le_card`,
  `SimpleGraph.inducedMatchingNumber_le_matchingNumber`.
- **Functoriality, disjoint sums, and witnesses**:
  `SimpleGraph.Embedding.inducedMatchingNumber_le`, `SimpleGraph.Iso.inducedMatchingNumber_eq`,
  `SimpleGraph.inducedMatchingNumber_sum`,
  `SimpleGraph.inducedMatchingNumber_pathGraph_four`,
  `SimpleGraph.inducedMatchingNumber_pathGraph_five`.
-/

public section

namespace SimpleGraph

/-! ### 1. Vertex Saturation, Induced Matching Number, and Maximum Induced Matchings -/

section Defs

variable {V : Type*}

/-- A vertex `v : V` is **saturated** by an edge set `M : Set (Sym2 V)` if `v` belongs to some edge
`e ∈ M`. -/
def IsMatchingSaturated (M : Set (Sym2 V)) (v : V) : Prop :=
  ∃ e ∈ M, v ∈ e

/-- Definitional expansion of `SimpleGraph.IsMatchingSaturated`. -/
lemma isMatchingSaturated_def (M : Set (Sym2 V)) (v : V) :
    IsMatchingSaturated M v = (∃ e ∈ M, v ∈ e) :=
  (rfl)

-- `@[simp]` omitted so empty/singleton/insert simp lemmas remain in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsMatchingSaturated`. -/
@[grind =]
theorem isMatchingSaturated_iff {M : Set (Sym2 V)} {v : V} :
    IsMatchingSaturated M v ↔ ∃ e ∈ M, v ∈ e :=
  Iff.rfl

/-- No vertex is saturated by the empty edge set. -/
@[simp]
theorem isMatchingSaturated_empty (v : V) : ¬ IsMatchingSaturated (∅ : Set (Sym2 V)) v := by
  rintro ⟨_, h, _⟩
  exact h

/-- A vertex `v` is saturated by a singleton `{e}` if and only if `v ∈ e`. -/
@[simp]
theorem isMatchingSaturated_singleton_iff {e : Sym2 V} {v : V} :
    IsMatchingSaturated {e} v ↔ v ∈ e := by
  simp [isMatchingSaturated_iff]

/-- A vertex `v` is saturated by `insert e M` if and only if `v ∈ e` or `v` is saturated by `M`. -/
@[simp]
theorem isMatchingSaturated_insert_iff {e : Sym2 V} {M : Set (Sym2 V)} {v : V} :
    IsMatchingSaturated (insert e M) v ↔ v ∈ e ∨ IsMatchingSaturated M v := by
  simp [isMatchingSaturated_iff]

/-- The **induced matching number** `im(G)` of a simple graph `G : SimpleGraph V`, defined as the
supremum of cardinalities `M.ncard` over all finite induced matchings `M` of `G`. -/
noncomputable def inducedMatchingNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : Set (Sym2 V), M.Finite ∧ M.ncard = k ∧ G.IsInducedMatching M}

/-- Definitional expansion of `SimpleGraph.inducedMatchingNumber`. -/
lemma inducedMatchingNumber_def (G : SimpleGraph V) :
    G.inducedMatchingNumber =
      sSup {k : ℕ | ∃ M : Set (Sym2 V), M.Finite ∧ M.ncard = k ∧ G.IsInducedMatching M} :=
  (rfl)

/-- An edge set `M : Set (Sym2 V)` is a **maximum induced matching** of `G` if `M` is a finite
induced matching of `G` of maximum cardinality among all finite induced matchings of `G`. -/
def IsMaximumInducedMatching (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  G.IsInducedMatching M ∧ M.Finite ∧
    ∀ ⦃M' : Set (Sym2 V)⦄, M'.Finite → G.IsInducedMatching M' → M'.ncard ≤ M.ncard

/-- Definitional expansion of `SimpleGraph.IsMaximumInducedMatching`. -/
lemma isMaximumInducedMatching_def (G : SimpleGraph V) (M : Set (Sym2 V)) :
    G.IsMaximumInducedMatching M =
      (G.IsInducedMatching M ∧ M.Finite ∧
        ∀ ⦃M' : Set (Sym2 V)⦄, M'.Finite → G.IsInducedMatching M' → M'.ncard ≤ M.ncard) :=
  (rfl)

/-- Logical characterization of `SimpleGraph.IsMaximumInducedMatching`. -/
@[grind =]
theorem isMaximumInducedMatching_iff {G : SimpleGraph V} {M : Set (Sym2 V)} :
    G.IsMaximumInducedMatching M ↔
      G.IsInducedMatching M ∧ M.Finite ∧
        ∀ ⦃M' : Set (Sym2 V)⦄, M'.Finite → G.IsInducedMatching M' → M'.ncard ≤ M.ncard :=
  Iff.rfl

end Defs

/-! ### 2. Finite Attainment, Characterizations, and Bounds -/

section FiniteAPI

private def inducedMatchingCardSet {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {k : ℕ | ∃ M : Set (Sym2 V), M.Finite ∧ M.ncard = k ∧ G.IsInducedMatching M}

private lemma zero_mem_inducedMatchingCardSet {V : Type*} (G : SimpleGraph V) :
    0 ∈ inducedMatchingCardSet G :=
  ⟨∅, Set.finite_empty, Set.ncard_empty _, isInducedMatching_empty⟩

private lemma bddAbove_inducedMatchingCardSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove (inducedMatchingCardSet G) := by
  have _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨M, _, rfl, hM⟩
  have h2 := hM.two_mul_ncard_le_card
  omega

/-- On the edgeless graph `⊥`, the induced matching number is `0`. -/
@[simp]
theorem inducedMatchingNumber_bot (V : Type*) :
    (⊥ : SimpleGraph V).inducedMatchingNumber = 0 := by
  rw [inducedMatchingNumber_def]
  have hset : {k : ℕ | ∃ M : Set (Sym2 V), M.Finite ∧ M.ncard = k ∧
      (⊥ : SimpleGraph V).IsInducedMatching M} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, isInducedMatching_bot_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨M, _, rfl, rfl⟩
      exact Set.ncard_empty _
    · rintro rfl
      exact ⟨∅, Set.finite_empty, Set.ncard_empty _, rfl⟩
  rw [hset, csSup_singleton]

/-- Every induced matching of a finite simple graph has cardinality at most
`G.inducedMatchingNumber`. -/
theorem IsInducedMatching.ncard_le_inducedMatchingNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : Set (Sym2 V)} (hM : G.IsInducedMatching M) :
    M.ncard ≤ G.inducedMatchingNumber := by
  rw [inducedMatchingNumber_def]
  exact le_csSup (bddAbove_inducedMatchingCardSet G) ⟨M, Set.toFinite M, rfl, hM⟩

/-- Every `Finset` induced matching of a finite simple graph has cardinality at most
`G.inducedMatchingNumber`. -/
theorem IsInducedMatching.card_le_inducedMatchingNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsInducedMatching (M : Set (Sym2 V))) :
    M.card ≤ G.inducedMatchingNumber := by
  simpa [Set.ncard_coe_finset] using hM.ncard_le_inducedMatchingNumber

/-- Every finite simple graph `G` admits an induced matching of cardinality
`G.inducedMatchingNumber`. -/
theorem exists_isInducedMatching_ncard_eq_inducedMatchingNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∃ M : Set (Sym2 V), M.ncard = G.inducedMatchingNumber ∧ G.IsInducedMatching M := by
  have hmem : G.inducedMatchingNumber ∈ inducedMatchingCardSet G :=
    Nat.sSup_mem ⟨0, zero_mem_inducedMatchingCardSet G⟩ (bddAbove_inducedMatchingCardSet G)
  rcases hmem with ⟨M, _, hcard, hM⟩
  exact ⟨M, hcard, hM⟩

/-- On a finite vertex type, `M` is a maximum induced matching of `G` if and only if `M` is an
induced matching with `M.ncard = G.inducedMatchingNumber`. -/
theorem isMaximumInducedMatching_iff_ncard_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : Set (Sym2 V)} :
    G.IsMaximumInducedMatching M ↔
      G.IsInducedMatching M ∧ M.ncard = G.inducedMatchingNumber := by
  rw [isMaximumInducedMatching_iff]
  constructor
  · rintro ⟨hM, _, hmax⟩
    obtain ⟨M₀, hcard₀, hM₀⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
    refine ⟨hM, le_antisymm hM.ncard_le_inducedMatchingNumber ?_⟩
    rw [← hcard₀]
    exact hmax (Set.toFinite M₀) hM₀
  · rintro ⟨hM, hcard⟩
    refine ⟨hM, Set.toFinite M, fun M' _ hM' ↦ ?_⟩
    rw [hcard]
    exact hM'.ncard_le_inducedMatchingNumber

/-- Every finite simple graph possesses at least one maximum induced matching. -/
theorem exists_isMaximumInducedMatching {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ M : Set (Sym2 V), G.IsMaximumInducedMatching M := by
  obtain ⟨M, hcard, hM⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
  exact ⟨M, isMaximumInducedMatching_iff_ncard_eq.mpr ⟨hM, hcard⟩⟩

/-- On a finite vertex type, `k ≤ G.inducedMatchingNumber` if and only if `G` admits an induced
matching of cardinality `k`. -/
theorem le_inducedMatchingNumber_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.inducedMatchingNumber ↔
      ∃ M : Set (Sym2 V), M.ncard = k ∧ G.IsInducedMatching M := by
  constructor
  · intro hk
    obtain ⟨M₀, hcard₀, hM₀⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
    have hle : k ≤ M₀.ncard := by omega
    obtain ⟨M, hsub, hcard⟩ := Set.exists_subset_card_eq hle
    exact ⟨M, hcard, hM₀.mono_subset hsub⟩
  · rintro ⟨M, rfl, hM⟩
    exact hM.ncard_le_inducedMatchingNumber

/-- On a finite vertex type, `G.inducedMatchingNumber ≤ k` if and only if every induced matching of
`G` has cardinality at most `k`. -/
theorem inducedMatchingNumber_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.inducedMatchingNumber ≤ k ↔
      ∀ M : Set (Sym2 V), G.IsInducedMatching M → M.ncard ≤ k := by
  constructor
  · intro hk M hM
    exact hM.ncard_le_inducedMatchingNumber.trans hk
  · intro hall
    obtain ⟨M, hcard, hM⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
    rw [← hcard]
    exact hall M hM

/-- Characterization of `G.inducedMatchingNumber = k` on a finite vertex type. -/
theorem inducedMatchingNumber_eq_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.inducedMatchingNumber = k ↔
      (∃ M : Set (Sym2 V), M.ncard = k ∧ G.IsInducedMatching M) ∧
        ∀ M : Set (Sym2 V), G.IsInducedMatching M → M.ncard ≤ k := by
  rw [le_antisymm_iff, inducedMatchingNumber_le_iff, le_inducedMatchingNumber_iff, and_comm]

/-- On a finite vertex type, `G.inducedMatchingNumber = 0` if and only if `G = ⊥`. -/
theorem inducedMatchingNumber_eq_zero_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.inducedMatchingNumber = 0 ↔ G = ⊥ := by
  constructor
  · intro h0
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have h1 : ({s(u, v)} : Set (Sym2 V)).ncard ≤ 0 := by
      rw [← h0]
      exact (isInducedMatching_singleton_iff.mpr huv).ncard_le_inducedMatchingNumber
    rw [Set.ncard_singleton] at h1
    omega
  · rintro rfl
    exact inducedMatchingNumber_bot V

/-- On a finite vertex type, `1 ≤ G.inducedMatchingNumber` if and only if `G ≠ ⊥`. -/
theorem inducedMatchingNumber_pos_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    1 ≤ G.inducedMatchingNumber ↔ G ≠ ⊥ := by
  rw [← not_iff_not]
  push Not
  simpa [Nat.lt_one_iff] using inducedMatchingNumber_eq_zero_iff (G := G)

/-- On a finite vertex type, `2 * G.inducedMatchingNumber ≤ Fintype.card V`. -/
theorem two_mul_inducedMatchingNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    2 * G.inducedMatchingNumber ≤ Fintype.card V := by
  obtain ⟨M, hcard, hM⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
  rw [← hcard]
  exact hM.two_mul_ncard_le_card

/-- On a finite vertex type, the induced matching number is bounded above by the ordinary matching
number: `G.inducedMatchingNumber ≤ G.matchingNumber`. -/
theorem inducedMatchingNumber_le_matchingNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.inducedMatchingNumber ≤ G.matchingNumber := by
  classical
  obtain ⟨M, hcard, hM⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
  rw [← hcard]
  let MF : Finset (Sym2 V) := (Set.toFinite M).toFinset
  have hMF_coe : (MF : Set (Sym2 V)) = M := Set.Finite.coe_toFinset _
  have hncard : M.ncard = MF.card := by rw [← hMF_coe, Set.ncard_coe_finset]
  rw [hncard, le_matchingNumber_iff]
  let φ : Fin MF.card ≃ MF := (Finset.equivFin MF).symm
  let f : Fin MF.card → V := fun i ↦ ((φ i).1 : Sym2 V).out.1
  let g : Fin MF.card → V := fun i ↦ ((φ i).1 : Sym2 V).out.2
  have hadj : ∀ i : Fin MF.card, G.Adj (f i) (g i) := fun i ↦ by
    have heM : (φ i).1 ∈ M := hMF_coe ▸ (φ i).2
    change s(f i, g i) ∈ G.edgeSet
    rw [Sym2.mk_fst_out_snd_out (φ i).1]
    exact hM.subset_edgeSet heM
  have hf_mem : ∀ i : Fin MF.card, f i ∈ ((φ i).1 : Sym2 V) := fun i ↦ Sym2.out_fst_mem _
  have hg_mem : ∀ i : Fin MF.card, g i ∈ ((φ i).1 : Sym2 V) := fun i ↦ Sym2.out_snd_mem _
  refine cliqueUnion_two_isContained_iff.mpr ⟨f, g, ?_, ?_, ?_, hadj⟩
  · intro i j hij
    by_contra hne
    have hne_e : (φ i).1 ≠ (φ j).1 := fun h ↦ hne (φ.injective (Subtype.ext h))
    exact hM.not_mem_of_ne (hMF_coe ▸ (φ i).2) (hMF_coe ▸ (φ j).2) hne_e
      (hf_mem i) (hij ▸ hf_mem j)
  · intro i j hij
    by_contra hne
    have hne_e : (φ i).1 ≠ (φ j).1 := fun h ↦ hne (φ.injective (Subtype.ext h))
    exact hM.not_mem_of_ne (hMF_coe ▸ (φ i).2) (hMF_coe ▸ (φ j).2) hne_e
      (hg_mem i) (hij ▸ hg_mem j)
  · intro i j hij
    by_cases hEq : i = j
    · subst hEq
      exact G.ne_of_adj (hadj i) hij
    · have hne_e : (φ i).1 ≠ (φ j).1 := fun h ↦ hEq (φ.injective (Subtype.ext h))
      exact hM.not_mem_of_ne (hMF_coe ▸ (φ i).2) (hMF_coe ▸ (φ j).2) hne_e
        (hf_mem i) (hij ▸ hg_mem j)

end FiniteAPI

/-! ### 3. Functoriality, Disjoint Graph Sums, and Path Witnesses -/

section FunctorialityAndSums

/-- An induced subgraph embedding into a finite simple graph preserves or increases the induced
matching number. -/
theorem Embedding.inducedMatchingNumber_le {V W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.inducedMatchingNumber ≤ H.inducedMatchingNumber := by
  have _ : Finite V := Finite.of_injective f f.injective
  obtain ⟨M, hcard, hM⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
  rw [← hcard]
  have hM' : H.IsInducedMatching (Sym2.map f '' M) := hM.of_embedding f
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  rw [← Set.ncard_image_of_injective M hinj]
  exact hM'.ncard_le_inducedMatchingNumber

/-- Graph isomorphisms preserve the induced matching number without any finiteness assumptions. -/
theorem Iso.inducedMatchingNumber_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.inducedMatchingNumber = H.inducedMatchingNumber := by
  rw [inducedMatchingNumber_def, inducedMatchingNumber_def]
  congr 1
  ext k
  constructor
  · rintro ⟨M, hfin, rfl, hM⟩
    refine ⟨Sym2.map e '' M, hfin.image _, ?_, hM.of_iso e⟩
    exact Set.ncard_image_of_injective M (Sym2.map.injective e.injective)
  · rintro ⟨M, hfin, rfl, hM⟩
    refine ⟨Sym2.map e.symm '' M, hfin.image _, ?_, hM.of_iso e.symm⟩
    exact Set.ncard_image_of_injective M (Sym2.map.injective e.symm.injective)

private def sumInlEmb {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : G ↪g G ⊕g H where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := by simp

private def sumInrEmb {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : H ↪g G ⊕g H where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := by simp

/-- On finite vertex types, the induced matching number is additive over disjoint graph sums
`G ⊕g H`. -/
theorem inducedMatchingNumber_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).inducedMatchingNumber = G.inducedMatchingNumber + H.inducedMatchingNumber := by
  apply le_antisymm
  · rw [inducedMatchingNumber_le_iff]
    intro M hM
    let M₁ : Set (Sym2 V) := Sym2.map Sum.inl ⁻¹' M
    let M₂ : Set (Sym2 W) := Sym2.map Sum.inr ⁻¹' M
    have hM₁ : G.IsInducedMatching M₁ := by
      refine isInducedMatching_iff.mpr ⟨?_, ?_⟩
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : (G ⊕g H).Adj (Sum.inl u) (Sum.inl v) := hM.subset_edgeSet he
          simpa using hadj
      · intro e₁ he₁ e₂ he₂ hne u hu v hv
        have hne' : Sym2.map (Sum.inl : V → V ⊕ W) e₁ ≠ Sym2.map Sum.inl e₂ :=
          fun h ↦ hne (Sym2.map.injective Sum.inl_injective h)
        have hu' : (Sum.inl u : V ⊕ W) ∈ Sym2.map Sum.inl e₁ := Sym2.mem_map.mpr ⟨u, hu, rfl⟩
        have hv' : (Sum.inl v : V ⊕ W) ∈ Sym2.map Sum.inl e₂ := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
        refine ⟨fun hEq ↦ hM.not_mem_of_ne he₁ he₂ hne' hu' (hEq ▸ hv'), fun hadj ↦ ?_⟩
        exact hM.not_adj he₁ he₂ hne' hu' hv' (by simpa using hadj)
    have hM₂ : H.IsInducedMatching M₂ := by
      refine isInducedMatching_iff.mpr ⟨?_, ?_⟩
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : (G ⊕g H).Adj (Sum.inr u) (Sum.inr v) := hM.subset_edgeSet he
          simpa using hadj
      · intro e₁ he₁ e₂ he₂ hne u hu v hv
        have hne' : Sym2.map (Sum.inr : W → V ⊕ W) e₁ ≠ Sym2.map Sum.inr e₂ :=
          fun h ↦ hne (Sym2.map.injective Sum.inr_injective h)
        have hu' : (Sum.inr u : V ⊕ W) ∈ Sym2.map Sum.inr e₁ := Sym2.mem_map.mpr ⟨u, hu, rfl⟩
        have hv' : (Sum.inr v : V ⊕ W) ∈ Sym2.map Sum.inr e₂ := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
        refine ⟨fun hEq ↦ hM.not_mem_of_ne he₁ he₂ hne' hu' (hEq ▸ hv'), fun hadj ↦ ?_⟩
        exact hM.not_adj he₁ he₂ hne' hu' hv' (by simpa using hadj)
    have hpart : M = (Sym2.map Sum.inl '' M₁) ∪ (Sym2.map Sum.inr '' M₂) := by
      ext e
      simp only [Set.mem_union, Set.mem_image, M₁, M₂, Set.mem_preimage]
      constructor
      · intro he
        have hadj := hM.subset_edgeSet he
        induction e using Sym2.ind with
        | _ x y =>
          rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
          · exact Or.inl ⟨s(u₁, u₂), he, rfl⟩
          · simp at hadj
          · simp at hadj
          · exact Or.inr ⟨s(w₁, w₂), he, rfl⟩
      · rintro (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩)
        · exact he₁
        · exact he₂
    have hdisj : Disjoint (Sym2.map Sum.inl '' M₁) (Sym2.map Sum.inr '' M₂) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨e₁, _, rfl⟩ ⟨e₂, _, hEq⟩
      induction e₁ using Sym2.ind with
      | _ u v =>
        have hmem : (Sum.inl u : V ⊕ W) ∈ Sym2.map (Sum.inr : W → V ⊕ W) e₂ := by
          rw [hEq]
          exact Sym2.mem_map.mpr ⟨u, Sym2.mem_mk_left u v, rfl⟩
        rcases Sym2.mem_map.mp hmem with ⟨w, _, hw⟩
        exact Sum.inr_ne_inl hw
    rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective M₁ (Sym2.map.injective Sum.inl_injective),
      Set.ncard_image_of_injective M₂ (Sym2.map.injective Sum.inr_injective)]
    exact Nat.add_le_add hM₁.ncard_le_inducedMatchingNumber hM₂.ncard_le_inducedMatchingNumber
  · obtain ⟨M₁, hcard₁, hM₁⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
    obtain ⟨M₂, hcard₂, hM₂⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber H
    let E₁ : Set (Sym2 (V ⊕ W)) := Sym2.map (sumInlEmb G H) '' M₁
    let E₂ : Set (Sym2 (V ⊕ W)) := Sym2.map (sumInrEmb G H) '' M₂
    have hE₁ : (G ⊕g H).IsInducedMatching E₁ := hM₁.of_embedding (sumInlEmb G H)
    have hE₂ : (G ⊕g H).IsInducedMatching E₂ := hM₂.of_embedding (sumInrEmb G H)
    have hdisj : Disjoint E₁ E₂ := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨e₁, _, rfl⟩ ⟨e₂, _, hEq⟩
      induction e₁ using Sym2.ind with
      | _ u v =>
        have hmem : (Sum.inl u : V ⊕ W) ∈ Sym2.map (sumInrEmb G H) e₂ := by
          rw [hEq]
          exact Sym2.mem_map.mpr ⟨u, Sym2.mem_mk_left u v, rfl⟩
        rcases Sym2.mem_map.mp hmem with ⟨w, _, hw⟩
        exact Sum.inr_ne_inl hw
    have hunion : (G ⊕g H).IsInducedMatching (E₁ ∪ E₂) := by
      refine isInducedMatching_iff.mpr ⟨?_, ?_⟩
      · rintro e (he₁ | he₂)
        · exact hE₁.subset_edgeSet he₁
        · exact hE₂.subset_edgeSet he₂
      · rintro e₁ (he₁ | he₁) e₂ (he₂ | he₂) hne x hx y hy
        · exact ⟨fun hEq ↦ hE₁.not_mem_of_ne he₁ he₂ hne hx (hEq ▸ hy),
            hE₁.not_adj he₁ he₂ hne hx hy⟩
        · rcases he₁ with ⟨a₁, _, rfl⟩
          rcases he₂ with ⟨a₂, _, rfl⟩
          rcases Sym2.mem_map.mp hx with ⟨u, _, rfl⟩
          rcases Sym2.mem_map.mp hy with ⟨w, _, rfl⟩
          exact ⟨Sum.inl_ne_inr, by simp [sumInlEmb, sumInrEmb]⟩
        · rcases he₁ with ⟨a₁, _, rfl⟩
          rcases he₂ with ⟨a₂, _, rfl⟩
          rcases Sym2.mem_map.mp hx with ⟨w, _, rfl⟩
          rcases Sym2.mem_map.mp hy with ⟨u, _, rfl⟩
          exact ⟨Sum.inr_ne_inl, by simp [sumInlEmb, sumInrEmb]⟩
        · exact ⟨fun hEq ↦ hE₂.not_mem_of_ne he₁ he₂ hne hx (hEq ▸ hy),
            hE₂.not_adj he₁ he₂ hne hx hy⟩
    have hcard_union : (E₁ ∪ E₂).ncard = G.inducedMatchingNumber + H.inducedMatchingNumber := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective M₁ (Sym2.map.injective (sumInlEmb G H).injective),
        Set.ncard_image_of_injective M₂ (Sym2.map.injective (sumInrEmb G H).injective),
        hcard₁, hcard₂]
    rw [← hcard_union]
    exact hunion.ncard_le_inducedMatchingNumber

/-- The path graph `pathGraph 4` has induced matching number `1`. -/
theorem inducedMatchingNumber_pathGraph_four :
    (pathGraph 4).inducedMatchingNumber = 1 := by
  apply le_antisymm
  · rw [inducedMatchingNumber_le_iff]
    intro M hM
    by_contra! hgt
    have hle : 2 ≤ M.ncard := by omega
    obtain ⟨M', hsub, hcard⟩ := Set.exists_subset_card_eq hle
    have hM' := hM.mono_subset hsub
    exact not_exists_isInducedMatching_card_two_pathGraph_four
      (exists_set_isInducedMatching_ncard_two_iff.mp ⟨M', hcard, hM'⟩)
  · have h1 := isInducedMatching_singleton_pathGraph_four.ncard_le_inducedMatchingNumber
    simpa using h1

/-- The path graph `pathGraph 5` has induced matching number `2`. -/
theorem inducedMatchingNumber_pathGraph_five :
    (pathGraph 5).inducedMatchingNumber = 2 := by
  apply le_antisymm
  · have h2 := two_mul_inducedMatchingNumber_le_card (pathGraph 5)
    rw [Fintype.card_fin] at h2
    omega
  · rw [le_inducedMatchingNumber_iff, exists_set_isInducedMatching_ncard_two_iff]
    exact exists_isInducedMatching_card_two_pathGraph_five

end FunctorialityAndSums

end SimpleGraph
