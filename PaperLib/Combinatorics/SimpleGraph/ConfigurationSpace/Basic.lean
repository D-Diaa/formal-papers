module

public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Line-Graph Matching Equivalences and Neighborhood Counting Utilities

Reusable foundations connecting independent sets in `SimpleGraph.lineGraph` to matchings in the
base graph, together with general neighborhood-complement and finite-cardinality helpers used
throughout configuration-space constructions:

1. **Line-graph matchings**: `SimpleGraph.isIndepSet_lineGraph_iff_isMatchingSet`,
   `SimpleGraph.isIndepSet_lineGraph_iff_isEdgeMatching`,
   `SimpleGraph.lineGraphIndepEquivEdgeMatching`,
   `SimpleGraph.lineGraphIndepFinsetsEquivMatchingFinsets`,
   `SimpleGraph.lineGraphIndepSetFinsetEquivEdgeMatchings` (with `_def`, `_apply_coe`, and
   `_symm_iff` unfolding API), and `SimpleGraph.unique_mem_of_lineGraph_indep`.
2. **Neighborhood and cardinality utilities**: `SimpleGraph.card_finsetNeighborFinset_of_compl`,
   `SimpleGraph.ncard_setNeighborSet_of_finset`, `SimpleGraph.natCard_filter_eq_card`,
   `SimpleGraph.card_pi_equiv_fin`, and `SimpleGraph.neighborFinsetEquivOfEq`.
-/

public section

namespace SimpleGraph

section LineGraphMatching

private noncomputable def liftMatchingFinset {W : Type*} {G : SimpleGraph W}
    (M : Finset (Sym2 W)) (hM : ∀ e ∈ M, e ∈ G.edgeSet) : Finset ↥G.edgeSet :=
  M.attach.map ⟨fun e ↦ ⟨e.1, hM e.1 e.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

private lemma mem_liftMatchingFinset_iff {W : Type*} {G : SimpleGraph W}
    {M : Finset (Sym2 W)} {hM : ∀ e ∈ M, e ∈ G.edgeSet} (u : ↥G.edgeSet) :
    u ∈ liftMatchingFinset M hM ↔ u.1 ∈ M := by
  simp only [liftMatchingFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨e, he, h⟩ ↦ h ▸ he, fun hu ↦ ⟨u.1, hu, Subtype.ext rfl⟩⟩

private lemma map_liftMatchingFinset {W : Type*} {G : SimpleGraph W}
    {M : Finset (Sym2 W)} {hM : ∀ e ∈ M, e ∈ G.edgeSet} :
    (liftMatchingFinset M hM).map (Function.Embedding.subtype _) = M := by
  ext e
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, mem_liftMatchingFinset_iff]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ hu, fun he ↦ ⟨⟨e, hM e he⟩, he, rfl⟩⟩

/-- Independent sets in `G.lineGraph` correspond to matching sets of `G`. -/
theorem isIndepSet_lineGraph_iff_isMatchingSet {W : Type*} (G : SimpleGraph W)
    (S : Set ↥G.edgeSet) : G.lineGraph.IsIndepSet S ↔ G.IsMatchingSet (Subtype.val '' S) := by
  rw [isIndepSet_iff, isMatchingSet_iff]
  refine ⟨fun hS ↦ ⟨by rintro _ ⟨u, -, rfl⟩; exact u.2, ?_⟩,
    fun ⟨_, hpw⟩ u hu v hv hne hadj ↦ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    rw [Set.disjoint_left]
    intro x hxu hxv
    exact hS hu hv (fun h ↦ hne (congrArg Subtype.val h))
      ((lineGraph_adj_iff_exists (G := G)).mpr
        ⟨fun h ↦ hne (congrArg Subtype.val h), x, hxu, hxv⟩)
  · obtain ⟨-, x, hxu, hxv⟩ := (lineGraph_adj_iff_exists (G := G)).mp hadj
    exact Set.disjoint_left.mp
      (hpw ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (fun h ↦ hne (Subtype.ext h))) hxu hxv

/-- Independent finsets in `G.lineGraph` correspond to edge matchings of `G`. -/
theorem isIndepSet_lineGraph_iff_isEdgeMatching {W : Type*} (G : SimpleGraph W)
    (S : Finset ↥G.edgeSet) :
    G.lineGraph.IsIndepSet (S : Set _) ↔
      G.IsEdgeMatching S.card (S.map (Function.Embedding.subtype _)) := by
  rw [isIndepSet_lineGraph_iff_isMatchingSet, isEdgeMatching_iff_isMatchingSet, Finset.card_map]
  simp only [Finset.coe_map, Function.Embedding.coe_subtype, and_true]

/-- Equivalence between independent finsets of `L = G.lineGraph` and edge matchings of `G`. -/
noncomputable def lineGraphIndepEquivEdgeMatching {W : Type*} (G : SimpleGraph W)
    (L : SimpleGraph ↥G.edgeSet) (hL : L = G.lineGraph) :
    {S : Finset ↥G.edgeSet // L.IsIndepSet (S : Set _)} ≃
      {M : Finset (Sym2 W) // G.IsEdgeMatching M.card M} where
  toFun S := ⟨S.1.map (Function.Embedding.subtype _), by
    rw [Finset.card_map]
    exact (isIndepSet_lineGraph_iff_isEdgeMatching G S.1).mp (hL ▸ S.2)⟩
  invFun M :=
    let hM : ∀ e ∈ M.1, e ∈ G.edgeSet := fun _ he ↦
      ((isEdgeMatching_iff_isMatchingSet _ _ _).mp M.2).1.1 he
    ⟨liftMatchingFinset M.1 hM, hL ▸ (isIndepSet_lineGraph_iff_isEdgeMatching G _).mpr (by
      rw [← Finset.card_map (Function.Embedding.subtype _), map_liftMatchingFinset]
      exact M.2)⟩
  left_inv S := by
    apply Subtype.ext; ext u
    simp only [mem_liftMatchingFinset_iff, Finset.mem_map, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨v, hv, h⟩ ↦ Subtype.ext h ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
  right_inv M := by dsimp only; exact Subtype.ext map_liftMatchingFinset

theorem lineGraphIndepEquivEdgeMatching_def {W : Type*} (G : SimpleGraph W)
    (L : SimpleGraph ↥G.edgeSet) (hL : L = G.lineGraph)
    (S : {S : Finset ↥G.edgeSet // L.IsIndepSet (S : Set _)}) :
    ((lineGraphIndepEquivEdgeMatching G L hL S).1 : Finset (Sym2 W)) =
      S.1.map (Function.Embedding.subtype _) := by
  simp [lineGraphIndepEquivEdgeMatching]

@[simp, grind =]
theorem lineGraphIndepEquivEdgeMatching_apply_coe {W : Type*} (G : SimpleGraph W)
    (L : SimpleGraph ↥G.edgeSet) (hL : L = G.lineGraph)
    (S : {S : Finset ↥G.edgeSet // L.IsIndepSet (S : Set _)}) :
    ((lineGraphIndepEquivEdgeMatching G L hL S).1 : Finset (Sym2 W)) =
      S.1.map (Function.Embedding.subtype _) :=
  lineGraphIndepEquivEdgeMatching_def G L hL S

@[simp, grind =]
theorem mem_lineGraphIndepEquivEdgeMatching_symm_iff {W : Type*} (G : SimpleGraph W)
    (L : SimpleGraph ↥G.edgeSet) (hL : L = G.lineGraph)
    (M : {M : Finset (Sym2 W) // G.IsEdgeMatching M.card M}) (u : ↥G.edgeSet) :
    u ∈ ((lineGraphIndepEquivEdgeMatching G L hL).symm M).1 ↔ u.1 ∈ M.1 := by
  simp only [lineGraphIndepEquivEdgeMatching, Equiv.coe_fn_symm_mk]
  exact mem_liftMatchingFinset_iff u

/-- Equivalence between `L.indepFinsets` and `G.matchingFinsets` when `L = G.lineGraph`. -/
noncomputable def lineGraphIndepFinsetsEquivMatchingFinsets {W : Type*} [Fintype W]
    (G : SimpleGraph W) [Fintype ↥G.edgeSet] (L : SimpleGraph ↥G.edgeSet)
    (hL : L = G.lineGraph) : L.indepFinsets ≃ G.matchingFinsets where
  toFun S := ⟨S.1.map (Function.Embedding.subtype _), (mem_matchingFinsets _ _).mpr
    ((isIndepSet_lineGraph_iff_isEdgeMatching G S.1).mp
      (hL ▸ (mem_indepFinsets _ _).mp S.2)).1⟩
  invFun M :=
    let hM : ∀ e ∈ M.1, e ∈ G.edgeSet := fun _ he ↦ ((mem_matchingFinsets _ _).mp M.2).1 he
    ⟨liftMatchingFinset M.1 hM, (mem_indepFinsets _ _).mpr
      (hL ▸ (isIndepSet_lineGraph_iff_isEdgeMatching G _).mpr (by
        rw [← Finset.card_map (Function.Embedding.subtype _), map_liftMatchingFinset]
        exact ⟨(mem_matchingFinsets _ _).mp M.2, rfl⟩))⟩
  left_inv S := by
    apply Subtype.ext; ext u
    simp only [mem_liftMatchingFinset_iff, Finset.mem_map, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨v, hv, h⟩ ↦ Subtype.ext h ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
  right_inv M := by dsimp only; exact Subtype.ext map_liftMatchingFinset

theorem lineGraphIndepFinsetsEquivMatchingFinsets_def {W : Type*} [Fintype W]
    (G : SimpleGraph W) [Fintype ↥G.edgeSet] (L : SimpleGraph ↥G.edgeSet)
    (hL : L = G.lineGraph) (S : L.indepFinsets) :
    ((lineGraphIndepFinsetsEquivMatchingFinsets G L hL S).1 : Finset (Sym2 W)) =
      S.1.map (Function.Embedding.subtype _) := by
  simp [lineGraphIndepFinsetsEquivMatchingFinsets]

@[simp, grind =]
theorem lineGraphIndepFinsetsEquivMatchingFinsets_apply_coe {W : Type*} [Fintype W]
    (G : SimpleGraph W) [Fintype ↥G.edgeSet] (L : SimpleGraph ↥G.edgeSet)
    (hL : L = G.lineGraph) (S : L.indepFinsets) :
    ((lineGraphIndepFinsetsEquivMatchingFinsets G L hL S).1 : Finset (Sym2 W)) =
      S.1.map (Function.Embedding.subtype _) :=
  lineGraphIndepFinsetsEquivMatchingFinsets_def G L hL S

@[simp, grind =]
theorem mem_lineGraphIndepFinsetsEquivMatchingFinsets_symm_iff {W : Type*} [Fintype W]
    (G : SimpleGraph W) [Fintype ↥G.edgeSet] (L : SimpleGraph ↥G.edgeSet)
    (hL : L = G.lineGraph) (M : G.matchingFinsets) (u : ↥G.edgeSet) :
    u ∈ ((lineGraphIndepFinsetsEquivMatchingFinsets G L hL).symm M).1 ↔ u.1 ∈ M.1 := by
  simp only [lineGraphIndepFinsetsEquivMatchingFinsets, Equiv.coe_fn_symm_mk]
  exact mem_liftMatchingFinset_iff u

/-- Equivalence between `L.indepSetFinset r` and `G.edgeMatchings r` when `L = G.lineGraph`. -/
noncomputable def lineGraphIndepSetFinsetEquivEdgeMatchings {W : Type*} [Fintype W]
    [DecidableEq W] (G : SimpleGraph W) [Fintype ↥G.edgeSet] (L : SimpleGraph ↥G.edgeSet)
    (hL : L = G.lineGraph) [DecidableRel L.Adj] (r : ℕ) :
    L.indepSetFinset r ≃ G.edgeMatchings r where
  toFun S := ⟨S.1.map (Function.Embedding.subtype _), mem_edgeMatchings_iff.mpr (by
    have hS := mem_indepSetFinset_iff.mp S.2
    have h := (isIndepSet_lineGraph_iff_isEdgeMatching G S.1).mp (hL ▸ hS.isIndepSet)
    rwa [hS.card_eq] at h)⟩
  invFun M :=
    let hM := mem_edgeMatchings_iff.mp M.2
    let hMe : ∀ e ∈ M.1, e ∈ G.edgeSet := fun _ he ↦
      ((isEdgeMatching_iff_isMatchingSet _ _ _).mp hM).1.1 he
    let S := liftMatchingFinset M.1 hMe
    ⟨S, mem_indepSetFinset_iff.mpr ⟨hL ▸ (isIndepSet_lineGraph_iff_isEdgeMatching G S).mpr (by
      rw [← Finset.card_map (Function.Embedding.subtype _), map_liftMatchingFinset, hM.2]
      exact hM), by
      rw [← Finset.card_map (Function.Embedding.subtype _), map_liftMatchingFinset, hM.2]⟩⟩
  left_inv S := by
    apply Subtype.ext; ext u
    simp only [mem_liftMatchingFinset_iff, Finset.mem_map, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨v, hv, h⟩ ↦ Subtype.ext h ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
  right_inv M := by dsimp only; exact Subtype.ext map_liftMatchingFinset

theorem lineGraphIndepSetFinsetEquivEdgeMatchings_def {W : Type*} [Fintype W]
    [DecidableEq W] (G : SimpleGraph W) [Fintype ↥G.edgeSet] (L : SimpleGraph ↥G.edgeSet)
    (hL : L = G.lineGraph) [DecidableRel L.Adj] (r : ℕ) (S : L.indepSetFinset r) :
    ((lineGraphIndepSetFinsetEquivEdgeMatchings G L hL r S).1 : Finset (Sym2 W)) =
      S.1.map (Function.Embedding.subtype _) := by
  simp [lineGraphIndepSetFinsetEquivEdgeMatchings]

@[simp, grind =]
theorem lineGraphIndepSetFinsetEquivEdgeMatchings_apply_coe {W : Type*} [Fintype W]
    [DecidableEq W] (G : SimpleGraph W) [Fintype ↥G.edgeSet] (L : SimpleGraph ↥G.edgeSet)
    (hL : L = G.lineGraph) [DecidableRel L.Adj] (r : ℕ) (S : L.indepSetFinset r) :
    ((lineGraphIndepSetFinsetEquivEdgeMatchings G L hL r S).1 : Finset (Sym2 W)) =
      S.1.map (Function.Embedding.subtype _) :=
  lineGraphIndepSetFinsetEquivEdgeMatchings_def G L hL r S

@[simp, grind =]
theorem mem_lineGraphIndepSetFinsetEquivEdgeMatchings_symm_iff {W : Type*} [Fintype W]
    [DecidableEq W] (G : SimpleGraph W) [Fintype ↥G.edgeSet] (L : SimpleGraph ↥G.edgeSet)
    (hL : L = G.lineGraph) [DecidableRel L.Adj] (r : ℕ) (M : G.edgeMatchings r)
    (u : ↥G.edgeSet) :
    u ∈ ((lineGraphIndepSetFinsetEquivEdgeMatchings G L hL r).symm M).1 ↔ u.1 ∈ M.1 := by
  simp only [lineGraphIndepSetFinsetEquivEdgeMatchings, Equiv.coe_fn_symm_mk]
  exact mem_liftMatchingFinset_iff u

/-- In an independent set of `G.lineGraph`, at most one edge can be incident to a vertex `x`. -/
theorem unique_mem_of_lineGraph_indep {W : Type*} {G : SimpleGraph W}
    {S : Finset ↥G.edgeSet} (hS : G.lineGraph.IsIndepSet (S : Set _))
    {u₁ u₂ : ↥G.edgeSet} (h₁ : u₁ ∈ S) (h₂ : u₂ ∈ S) {x : W}
    (hx₁ : x ∈ (u₁ : Sym2 W)) (hx₂ : x ∈ (u₂ : Sym2 W)) : u₁ = u₂ :=
  by_contra fun hne ↦ hS h₁ h₂ hne ((lineGraph_adj_iff_exists (G := G)).mpr ⟨hne, x, hx₁, hx₂⟩)

end LineGraphMatching

section NeighborhoodUtilities

/-- Open-neighborhood cardinality of an independent finset via closed-neighborhood complement. -/
theorem card_finsetNeighborFinset_of_compl {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) {S : Finset W} (hS : G.IsIndepSet (S : Set _)) :
    (G.finsetNeighborFinset S).card =
      Fintype.card W - (Finset.univ \ G.finsetClosedNeighborFinset S).card - S.card := by
  classical
  have hdisj : Disjoint (G.finsetNeighborFinset S) S := Finset.disjoint_left.mpr fun v hvN hvS ↦ by
    obtain ⟨u, huS, hadj⟩ := (mem_finsetNeighborFinset _ _ _).mp hvN
    exact hS huS hvS hadj.ne hadj
  have hpart : (Finset.univ \ G.finsetClosedNeighborFinset S).card +
      (G.finsetClosedNeighborFinset S).card = Fintype.card W := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hunion : (G.finsetClosedNeighborFinset S).card =
      (G.finsetNeighborFinset S).card + S.card := by
    rw [finsetClosedNeighborFinset_def, Finset.card_union_of_disjoint]; convert hdisj
  have hsub : (G.finsetClosedNeighborFinset S).card ≤ Fintype.card W := by
    simpa using (G.finsetClosedNeighborFinset S).card_le_univ
  omega

/-- Transfers a finset-neighborhood cardinality formula on independent sets to `Set.ncard`. -/
theorem ncard_setNeighborSet_of_finset {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) {S : Set W} {f : ℕ → ℕ}
    (hf : ∀ T : Finset W, G.IsIndepSet (T : Set _) → (G.finsetNeighborFinset T).card = f T.card)
    (hS : G.IsIndepSet S) : (G.setNeighborSet S).ncard = f S.ncard := by
  classical
  have hfin := Set.toFinite S
  have hScoe : (hfin.toFinset : Set _) = S := hfin.coe_toFinset
  have hcard : S.ncard = hfin.toFinset.card := by
    rw [← Set.ncard_coe_finset hfin.toFinset, hScoe]
  rw [hcard, show G.setNeighborSet S = (G.finsetNeighborFinset hfin.toFinset : Set _) by
    rw [coe_finsetNeighborFinset, hScoe], Set.ncard_coe_finset]
  exact hf hfin.toFinset (hScoe.symm ▸ hS)

/-- `Nat.card` of a subtype equals the cardinality of an equivalent finset. -/
theorem natCard_filter_eq_card {α : Type*} [Finite α] {P : α → Prop} {F : Finset α}
    (hF : ∀ x, x ∈ F ↔ P x) : Nat.card {x : α // P x} = F.card := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, (hF x.1).mpr x.2⟩, fun x ↦ ⟨x.1, (hF x.1).mp x.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Product of factorials counting dependent labelings `∀ i : ι, α i ≃ Fin (f i)`. -/
theorem card_pi_equiv_fin {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {f : ι → ℕ}
    (h : ∀ i, Fintype.card (α i) = f i) :
    Fintype.card (∀ i : ι, α i ≃ Fin (f i)) = ∏ i : ι, (f i).factorial := by
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hc : Fintype.card (α i) = Fintype.card (Fin (f i)) :=
    (h i).trans (Fintype.card_fin _).symm
  rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq hc) (Equiv.refl _)),
    Fintype.card_perm, Fintype.card_fin]

/-- Transport of `neighborFinset z` across graph equality `G₁ = G₂`. -/
def neighborFinsetEquivOfEq {γ : Type*} {G₁ G₂ : SimpleGraph γ} [G₁.LocallyFinite]
    [G₂.LocallyFinite] (h : G₁ = G₂) (z : γ) : G₁.neighborFinset z ≃ G₂.neighborFinset z where
  toFun u := ⟨u.1, (G₂.mem_neighborFinset z u.1).mpr (h ▸ (G₁.mem_neighborFinset z u.1).mp u.2)⟩
  invFun u :=
    ⟨u.1, (G₁.mem_neighborFinset z u.1).mpr (h.symm ▸ (G₂.mem_neighborFinset z u.1).mp u.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem neighborFinsetEquivOfEq_def {γ : Type*} {G₁ G₂ : SimpleGraph γ} [G₁.LocallyFinite]
    [G₂.LocallyFinite] (h : G₁ = G₂) (z : γ) (u : G₁.neighborFinset z) :
    (neighborFinsetEquivOfEq h z u).1 = u.1 := by
  simp [neighborFinsetEquivOfEq]

@[simp]
theorem neighborFinsetEquivOfEq_apply_coe {γ : Type*} {G₁ G₂ : SimpleGraph γ} [G₁.LocallyFinite]
    [G₂.LocallyFinite] (h : G₁ = G₂) (z : γ) (u : G₁.neighborFinset z) :
    (neighborFinsetEquivOfEq h z u).1 = u.1 :=
  neighborFinsetEquivOfEq_def h z u

@[simp]
theorem neighborFinsetEquivOfEq_symm_apply_coe {γ : Type*} {G₁ G₂ : SimpleGraph γ}
    [G₁.LocallyFinite] [G₂.LocallyFinite] (h : G₁ = G₂) (z : γ) (u : G₂.neighborFinset z) :
    ((neighborFinsetEquivOfEq h z).symm u).1 = u.1 := by
  simp [neighborFinsetEquivOfEq]

end NeighborhoodUtilities

end SimpleGraph
