module

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.SimpleGraph.FactorCritical
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# Tutte–Berge Formula, Relative Tutte Saturation, and Factor-Critical Violators

This module develops core finite matching theory on canonical `Mathlib` and `PaperLib`
`SimpleGraph` carriers (`SimpleGraph.maxMatchingSize`, `SimpleGraph.IsMatchOn`,
`SimpleGraph.maxMatchedOn`, `SimpleGraph.IsTutteViolator`, `SimpleGraph.Subgraph.IsMatching`,
`SimpleGraph.Subgraph.IsPerfectMatching`, and `SimpleGraph.IsFactorCritical`):

1. **Matching-number bridge and relative odd components**: connects `G.maxMatchedOn Finset.univ`
   with `2 * G.maxMatchingSize`, and defines `G.relOddComponents A S` counting odd-order
   components of `G - S` whose vertices all lie in `A`.
2. **Tutte–Berge minimax formula**: establishes the weak upper bound
   `2 * G.maxMatchingSize + o(G - S) ≤ |V| + |S|` for every `S : Set V`, and constructs an
   attaining barrier `S : Finset V` (via `G.gallaiEdmondsA Finset.univ`) whose remaining
   components are all either odd or admit a perfect matching.
3. **Relative Tutte saturation criterion**: proves that if `G.relOddComponents A S ≤ S.ncard`
   for all `S : Set V`, then `G` admits a matching `M : G.Subgraph` saturating `A`
   (`A ⊆ M.verts`).
4. **Factor-criticality at maximum violators**: proves that at any maximum-cardinality Tutte
   violator `S` of a graph without a perfect matching, every component of `G - S` is
   factor-critical, and at any maximum-cardinality relative violator `S` for `A`, every odd
   component of `G - S` contained in `A` is factor-critical.
5. **Concrete witnesses**: matching numbers of `K₃`, `K₄`, `K₅`, the `S = ∅` Tutte–Berge and
   factor-critical component witnesses on `K₃`, and positive/negative `relOddComponents`
   saturation witnesses on `Fin 3`.

## Main declarations

- `SimpleGraph.maxMatchedOn_univ_eq_two_mul_maxMatchingSize`:
  `G.maxMatchedOn Finset.univ = 2 * G.maxMatchingSize`.
- `SimpleGraph.relOddComponents`, `SimpleGraph.relOddComponents_def`,
  `SimpleGraph.relOddComponents_univ`, `SimpleGraph.relOddComponents_le_oddComponents`:
  relative odd-component count `o_{G[A]}(G - S)` and its `Set.univ` specialization.
- `SimpleGraph.two_mul_maxMatchingSize_add_oddComponents_le`,
  `SimpleGraph.exists_tutteBerge_barrier`: the Tutte–Berge upper bound and barrier existence.
- `SimpleGraph.exists_isMatching_saturating_of_relOddComponents_le`: relative Tutte
  saturation criterion for a prescribed subset `A : Set V`.
- `SimpleGraph.isFactorCritical_connectedComponent_of_max_isTutteViolator`,
  `SimpleGraph.isFactorCritical_connectedComponent_of_max_relOddComponents`: factor-criticality
  of components at maximum Tutte violators and maximum relative violators.
- `SimpleGraph.maxMatchingSize_top_fin_three`, `SimpleGraph.maxMatchingSize_top_fin_four`,
  `SimpleGraph.maxMatchingSize_top_fin_five`, `SimpleGraph.isRegularOfDegree_top_fin_four_five`,
  `SimpleGraph.tutteBerge_witness_top_fin_three`,
  `SimpleGraph.factorCritical_components_witness_top_fin_three`,
  `SimpleGraph.relOddComponents_witness_fin_three`: concrete matching and factor-criticality
  witnesses.
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. Matching-Number Bridge and Relative Odd Components -/

section MatchingBridgeAndRelOdd

variable {V : Type*}

/-- The number `o_{G[A]}(G - S)` of odd-order connected components of
`(⊤ : G.Subgraph).deleteVerts S` whose vertices all belong to `A`. -/
noncomputable def relOddComponents (G : SimpleGraph V) (A S : Set V) : ℕ :=
  (((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents ∩ {K | ∀ v ∈ K.supp, v.1 ∈ A}).ncard

/-- Definitional equality for `SimpleGraph.relOddComponents`. -/
theorem relOddComponents_def (G : SimpleGraph V) (A S : Set V) :
    G.relOddComponents A S =
      (((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents ∩
        {K | ∀ v ∈ K.supp, v.1 ∈ A}).ncard := by
  rfl

/-- Specializing `SimpleGraph.relOddComponents` to `A = Set.univ` recovers the total odd-component
count `((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard`. -/
@[simp, grind =]
theorem relOddComponents_univ (G : SimpleGraph V) (S : Set V) :
    G.relOddComponents Set.univ S = ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard := by
  rw [relOddComponents_def]
  have hsub : {K : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent |
      ∀ v ∈ K.supp, v.1 ∈ (Set.univ : Set V)} = Set.univ := by ext K; simp
  rw [hsub, Set.inter_univ]

/-- The relative odd-component count never exceeds the total odd-component count. -/
theorem relOddComponents_le_oddComponents [Finite V] (G : SimpleGraph V) (A S : Set V) :
    G.relOddComponents A S ≤ ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard := by
  rw [relOddComponents_def]
  exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)

private lemma exists_isMatchOn_of_isMatchingSet [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    ∃ m : V → Option V, G.IsMatchOn Finset.univ m ∧ matchedOn Finset.univ m = 2 * M.card := by
  classical
  let m : V → Option V := fun u ↦
    if h : ∃ w, s(u, w) ∈ M then some (Classical.choose h) else none
  have hm : G.IsMatchOn Finset.univ m := by
    rw [isMatchOn_def]
    refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · simp only [m] at huv
      split_ifs at huv with hex
      cases huv
      exact ⟨mem_univ _, mem_univ _, G.mem_edgeSet.mp (hM.1 (Classical.choose_spec hex))⟩
    · simp only [m] at huv
      split_ifs at huv with hex
      cases huv
      set v := Classical.choose hex
      have hmem : s(u, v) ∈ M := Classical.choose_spec hex
      have hexv : ∃ w, s(v, w) ∈ M := ⟨u, by rwa [Sym2.eq_swap]⟩
      simp only [m, hexv, ↓reduceDIte, Option.some.injEq]
      rcases Sym2.eq_iff.mp (hM.eq_of_mem (Classical.choose_spec hexv) hmem
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)) with ⟨hvu, _⟩ | ⟨_, hwu⟩
      · exact (hM.not_isDiag hmem (Sym2.mk_isDiag_iff.mpr hvu.symm)).elim
      · exact hwu
  have hverts : (Finset.univ.filter fun u ↦ (m u).isSome) = edgeMatchingVerts M := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_edgeMatchingVerts_iff, m]
    refine ⟨fun hs ↦ ?_, fun ⟨e, heM, hue⟩ ↦ ?_⟩
    · split_ifs at hs with hex
      · exact ⟨s(u, Classical.choose hex), Classical.choose_spec hex, Sym2.mem_mk_left _ _⟩
      · simp at hs
    · induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact by simp [show ∃ w, s(u, w) ∈ M from ⟨b, heM⟩]
      · exact by simp [show ∃ w, s(u, w) ∈ M from ⟨a, by rwa [Sym2.eq_swap]⟩]
  refine ⟨m, hm, ?_⟩
  rw [matchedOn_def, hverts, hM.card_edgeMatchingVerts]

private lemma exists_isMatchingSet_of_isMatchOn [Fintype V] {G : SimpleGraph V}
    {m : V → Option V} (hm : G.IsMatchOn Finset.univ m) :
    ∃ M : Finset (Sym2 V),
      G.IsMatchingSet (M : Set (Sym2 V)) ∧ 2 * M.card = matchedOn Finset.univ m := by
  classical
  let M : Finset (Sym2 V) := Finset.univ.biUnion fun u ↦
    match m u with | none => ∅ | some v => {s(u, v)}
  have hMmem : ∀ e, e ∈ M ↔ ∃ u v, m u = some v ∧ e = s(u, v) := fun e ↦ by
    simp only [M, mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, v, hmu, hEq⟩ ↦ ⟨u, by simp [hmu, hEq]⟩⟩
    cases hmu : m u with
    | none => simp [hmu] at hu
    | some v => simp only [hmu, mem_singleton] at hu; exact ⟨u, v, hmu, hu⟩
  have hM : G.IsMatchingSet (M : Set (Sym2 V)) := by
    rw [isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_⟩
    · obtain ⟨u, v, hmu, rfl⟩ := (hMmem e).mp he
      exact G.mem_edgeSet.mpr (hm.1 u v hmu).2.2
    · obtain ⟨u₁, v₁, hm₁, rfl⟩ := (hMmem e₁).mp he₁
      obtain ⟨u₂, v₂, hm₂, rfl⟩ := (hMmem e₂).mp he₂
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
      · exact congrArg (s(w, ·)) (Option.some.inj (hm₁.symm.trans hm₂))
      · rw [Sym2.eq_swap]
        exact congrArg (s(·, w)) (Option.some.inj (hm₁.symm.trans (hm.2 u₂ w hm₂)))
      · rw [Sym2.eq_swap]
        exact congrArg (s(w, ·)) (Option.some.inj ((hm.2 u₁ w hm₁).symm.trans hm₂))
      · exact congrArg (s(·, w))
          (Option.some.inj ((hm.2 u₁ w hm₁).symm.trans (hm.2 u₂ w hm₂)))
  have hverts : edgeMatchingVerts M = Finset.univ.filter fun u ↦ (m u).isSome := by
    ext w
    simp only [mem_edgeMatchingVerts_iff, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨e, heM, hwe⟩ ↦ ?_, fun hs ↦ ?_⟩
    · obtain ⟨u, v, hmu, rfl⟩ := (hMmem e).mp heM
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · simp [hmu]
      · simp [hm.2 u w hmu]
    · obtain ⟨v, hmv⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨s(w, v), (hMmem _).mpr ⟨w, v, hmv, rfl⟩, Sym2.mem_mk_left w v⟩
  refine ⟨M, hM, ?_⟩
  rw [← hM.card_edgeMatchingVerts, hverts, matchedOn_def]

/-- Bridge between the Gallai–Edmonds maximum matched vertex count `G.maxMatchedOn Finset.univ`
and `2 * G.maxMatchingSize`. -/
theorem maxMatchedOn_univ_eq_two_mul_maxMatchingSize [Fintype V] (G : SimpleGraph V) :
    G.maxMatchedOn Finset.univ = 2 * G.maxMatchingSize := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
    obtain ⟨M, hM, hcard⟩ := exists_isMatchingSet_of_isMatchOn hm
    have hle := hM.card_le_maxMatchingSize
    omega
  · obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    obtain ⟨m, hm, hmc⟩ := exists_isMatchOn_of_isMatchingSet hM
    have hle := matchedOn_le_maxMatchedOn hm
    omega

end MatchingBridgeAndRelOdd

/-! ### 2. Structural Helpers for Components and Vertex Deletion -/

section ComponentHelpers

private lemma ncard_le_of_inj {α β : Type*} {s : Set α} {t : Set β}
    (ht : t.Finite) (f : s → t) (hf : Function.Injective f) : s.ncard ≤ t.ncard := by
  have : Finite t := ht.to_subtype
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf

private lemma deleteVerts_coe_adj_sub {W : Type*} {H : SimpleGraph W} {S : Set W}
    {u v : ((⊤ : H.Subgraph).deleteVerts S).verts}
    (h : ((⊤ : H.Subgraph).deleteVerts S).coe.Adj u v) : H.Adj u.1 v.1 :=
  Subgraph.coe_adj_sub ((⊤ : H.Subgraph).deleteVerts S) u v h

private lemma deleteVerts_coe_adj_mk {W : Type*} {H : SimpleGraph W} {S : Set W}
    {u v : ((⊤ : H.Subgraph).deleteVerts S).verts} (h : H.Adj u.1 v.1) :
    ((⊤ : H.Subgraph).deleteVerts S).coe.Adj u v :=
  Subgraph.Adj.coe
    (Subgraph.deleteVerts_adj.mpr ⟨trivial, u.2.2, trivial, v.2.2, Subgraph.top_adj.mpr h⟩)

private lemma mem_supp_of_reachable {W : Type*} {H : SimpleGraph W} {C : H.ConnectedComponent}
    {u v : W} (hu : u ∈ C.supp) (h : H.Reachable u v) : v ∈ C.supp := by
  rw [ConnectedComponent.mem_supp_iff]
  exact (ConnectedComponent.sound h.symm).trans ((ConnectedComponent.mem_supp_iff C u).mp hu)

private lemma reachable_of_mem_supp_pair {W : Type*} {H : SimpleGraph W}
    {C : H.ConnectedComponent} {u v : W} (hu : u ∈ C.supp) (hv : v ∈ C.supp) :
    H.Reachable u v :=
  ConnectedComponent.exact
    (((ConnectedComponent.mem_supp_iff C u).mp hu).trans
      ((ConnectedComponent.mem_supp_iff C v).mp hv).symm)

private lemma card_oddComponents_le_card_verts {W : Type*} [Finite W] (H : SimpleGraph W) :
    H.oddComponents.ncard ≤ Nat.card W := by
  rw [← Set.ncard_univ]
  refine ncard_le_of_inj (Set.toFinite _) (fun C ↦ ⟨C.1.nonempty_supp.some, Set.mem_univ _⟩) ?_
  intro C₁ C₂ heq
  have hval : C₁.1.nonempty_supp.some = C₂.1.nonempty_supp.some := Subtype.ext_iff.mp heq
  exact Subtype.ext (ConnectedComponent.eq_of_common_vertex C₁.1.nonempty_supp.some_mem
    (hval ▸ C₂.1.nonempty_supp.some_mem))

private lemma card_deleteVerts_add_ncard {W : Type*} [Finite W]
    (H : SimpleGraph W) (S : Set W) :
    Nat.card ((⊤ : H.Subgraph).deleteVerts S).verts + S.ncard = Nat.card W := by
  rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.sdiff_eq, Set.univ_inter,
    Nat.card_coe_set_eq]
  exact Set.ncard_compl_add_ncard S

private def deleteVertsEmptyIso {W : Type*} (H : SimpleGraph W) :
    ((⊤ : H.Subgraph).deleteVerts (∅ : Set W)).coe ≃g H where
  toFun := fun x ↦ x.1
  invFun := fun v ↦ ⟨v, trivial, Set.notMem_empty v⟩
  left_inv := fun _ ↦ Subtype.ext rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    intro a b
    dsimp
    exact ⟨fun h ↦ deleteVerts_coe_adj_mk h, fun h ↦ deleteVerts_coe_adj_sub h⟩

private lemma oddComponents_ge_add_two_of_isTutteViolator_even {W : Type*} [Finite W]
    {H : SimpleGraph W} (heven : Even (Nat.card W)) {U : Set W}
    (hviol : H.IsTutteViolator U) :
    U.ncard + 2 ≤ ((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard := by
  set k := ((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard
  have hk_gt : U.ncard < k := hviol
  have hK_card := card_deleteVerts_add_ncard H U
  have hk_odd_iff : Odd k ↔ Odd U.ncard := by
    rw [odd_ncard_oddComponents]
    obtain ⟨r, hr⟩ := heven
    constructor <;> intro h <;> obtain ⟨s, hs⟩ := h <;> exact ⟨r - s - 1, by omega⟩
  by_contra hlt
  have heq : k = U.ncard + 1 := by omega
  rw [heq] at hk_odd_iff
  by_cases hUodd : Odd U.ncard
  · have hkodd : Odd (U.ncard + 1) := hk_odd_iff.mpr hUodd
    obtain ⟨a, ha⟩ := hUodd; obtain ⟨b, hb⟩ := hkodd; omega
  · exact hUodd (hk_odd_iff.mp (Nat.not_odd_iff_even.mp hUodd).add_one)

private lemma iso_oddComponents_ncard_eq {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    H₁.oddComponents.ncard = H₂.oddComponents.ncard := by
  refine Set.ncard_congr (fun C _ ↦ e.connectedComponentEquiv C) ?_ ?_ ?_
  · intro C hC
    have hcard : (e.connectedComponentEquiv C).supp.ncard = C.supp.ncard := by
      rw [ConnectedComponent.ncard_supp, C.ncard_supp]
      exact (Nat.card_congr (C.isoEquivSupp e)).symm
    exact show Odd (e.connectedComponentEquiv C).supp.ncard from hcard ▸ hC
  · intro C₁ _ C₂ _ h; exact e.connectedComponentEquiv.injective h
  · intro D hD
    refine ⟨e.connectedComponentEquiv.symm D, ?_, e.connectedComponentEquiv.apply_symm_apply D⟩
    have hcard : (e.connectedComponentEquiv.symm D).supp.ncard = D.supp.ncard := by
      rw [ConnectedComponent.ncard_supp, D.ncard_supp]
      exact (Nat.card_congr (D.isoEquivSupp e.symm)).symm
    exact show Odd (e.connectedComponentEquiv.symm D).supp.ncard from hcard ▸ hD

private def deleteVertsInduceComplIso {W : Type*} (H : SimpleGraph W) (v : W)
    (U : Set ({v}ᶜ : Set W)) :
    ((⊤ : (H.induce ({v}ᶜ : Set W)).Subgraph).deleteVerts U).coe ≃g
      ((⊤ : H.Subgraph).deleteVerts (insert v (Subtype.val '' U))).coe where
  toFun x := ⟨x.1.1, trivial, by
    intro h
    rcases h with h | ⟨y, hyU, hy⟩
    · exact x.1.2 h
    · exact x.2.2 (Subtype.ext hy.symm ▸ hyU)⟩
  invFun y := ⟨⟨y.1, fun h ↦ y.2.2 (Or.inl h)⟩, trivial,
    fun hyU ↦ y.2.2 (Or.inr ⟨_, hyU, rfl⟩)⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_rel_iff' := by
    intro a b
    dsimp
    exact ⟨fun h ↦ deleteVerts_coe_adj_mk
        (show H.Adj _ _ from deleteVerts_coe_adj_sub h),
      fun h ↦ deleteVerts_coe_adj_mk
        (show (H.induce ({v}ᶜ : Set W)).Adj _ _ from deleteVerts_coe_adj_sub h)⟩

private lemma exists_component_eq_of_subset_disjoint {W : Type*} {H : SimpleGraph W}
    {S T : Set W} (hST : S ⊆ T)
    (C : ((⊤ : H.Subgraph).deleteVerts S).coe.ConnectedComponent)
    (hdisj : Disjoint (Subtype.val '' C.supp) T) :
    ∃ C' : ((⊤ : H.Subgraph).deleteVerts T).coe.ConnectedComponent,
      Subtype.val '' C'.supp = Subtype.val '' C.supp := by
  let H_S := ((⊤ : H.Subgraph).deleteVerts S).coe
  let H_T := ((⊤ : H.Subgraph).deleteVerts T).coe
  obtain ⟨x, hxC⟩ := C.nonempty_supp
  have hxT : x.1 ∉ T := Set.disjoint_left.mp hdisj ⟨x, hxC, rfl⟩
  let x' : ((⊤ : H.Subgraph).deleteVerts T).verts := ⟨x.1, trivial, hxT⟩
  let C' : H_T.ConnectedComponent := H_T.connectedComponentMk x'
  have hx'C' : x' ∈ C'.supp := ConnectedComponent.connectedComponentMk_mem
  refine ⟨C', Set.Subset.antisymm ?_ ?_⟩
  · rintro w ⟨y', hy'C', rfl⟩
    have hreach : H_T.Reachable x' y' := reachable_of_mem_supp_pair hx'C' hy'C'
    let inc : H_T →g H_S :=
      { toFun := fun z ↦ ⟨z.1, trivial, fun hzS ↦ z.2.2 (hST hzS)⟩
        map_rel' := fun hadj ↦ by
          have hH : H.Adj _ _ := deleteVerts_coe_adj_sub hadj
          exact deleteVerts_coe_adj_mk hH }
    exact ⟨inc y', mem_supp_of_reachable hxC (hreach.map inc), rfl⟩
  · rintro w ⟨y, hyC, rfl⟩
    have hyT : y.1 ∉ T := Set.disjoint_left.mp hdisj ⟨y, hyC, rfl⟩
    obtain ⟨p⟩ : H_S.Reachable x y := reachable_of_mem_supp_pair hxC hyC
    have hwalk : ∀ {a₀ b₀ : ((⊤ : H.Subgraph).deleteVerts S).verts}
        (q : H_S.Walk a₀ b₀), a₀ ∈ C.supp →
        ∃ (haT : a₀.1 ∉ T) (hbT : b₀.1 ∉ T),
          H_T.Reachable ⟨a₀.1, trivial, haT⟩ ⟨b₀.1, trivial, hbT⟩ := by
      intro a₀ b₀ q
      induction q with
      | nil =>
        intro haC
        have haT : _ ∉ T := Set.disjoint_left.mp hdisj ⟨_, haC, rfl⟩
        exact ⟨haT, haT, Reachable.refl _⟩
      | @cons a b c hab q ih =>
        intro haC
        have haT : a.1 ∉ T := Set.disjoint_left.mp hdisj ⟨a, haC, rfl⟩
        obtain ⟨hbT, hcT, hbc⟩ := ih ((C.mem_supp_congr_adj hab).mp haC)
        have habH : H.Adj a.1 b.1 := deleteVerts_coe_adj_sub hab
        have habT : H_T.Adj ⟨a.1, trivial, haT⟩ ⟨b.1, trivial, hbT⟩ :=
          deleteVerts_coe_adj_mk habH
        exact ⟨haT, hcT, habT.reachable.trans hbc⟩
    obtain ⟨_, _, hreachT⟩ := hwalk p hxC
    exact ⟨⟨y.1, trivial, hyT⟩, mem_supp_of_reachable hx'C' hreachT, rfl⟩

private lemma exists_component_of_induce_deleteVerts {W : Type*} {H : SimpleGraph W}
    {S T : Set W} (hST : S ⊆ T)
    (K : ((⊤ : H.Subgraph).deleteVerts S).coe.ConnectedComponent)
    {U : Set K.supp} (hU : ∀ z : K.supp, z ∈ U ↔ z.1.1 ∈ T)
    (D : ((⊤ : K.toSimpleGraph.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    ∃ D' : ((⊤ : H.Subgraph).deleteVerts T).coe.ConnectedComponent,
      Subtype.val '' D'.supp = (fun z : K.supp ↦ z.1.1) '' (Subtype.val '' D.supp) := by
  let H_S := ((⊤ : H.Subgraph).deleteVerts S).coe
  let H_T := ((⊤ : H.Subgraph).deleteVerts T).coe
  let Q := ((⊤ : K.toSimpleGraph.Subgraph).deleteVerts U).coe
  obtain ⟨d, hdD⟩ := D.nonempty_supp
  have hdT : d.1.1.1 ∉ T := fun h ↦ d.2.2 ((hU d.1).mpr h)
  let d' : ((⊤ : H.Subgraph).deleteVerts T).verts := ⟨d.1.1.1, trivial, hdT⟩
  let D' : H_T.ConnectedComponent := H_T.connectedComponentMk d'
  have hd'D' : d' ∈ D'.supp := ConnectedComponent.connectedComponentMk_mem
  refine ⟨D', Set.Subset.antisymm ?_ ?_⟩
  · rintro w ⟨y', hy'D', rfl⟩
    obtain ⟨p⟩ : H_T.Reachable d' y' := reachable_of_mem_supp_pair hd'D' hy'D'
    have hwalk : ∀ {a₀ b₀ : ((⊤ : H.Subgraph).deleteVerts T).verts}
        (q : H_T.Walk a₀ b₀)
        (haK : (⟨a₀.1, trivial, fun h ↦ a₀.2.2 (hST h)⟩ :
          ((⊤ : H.Subgraph).deleteVerts S).verts) ∈ K.supp),
        ∃ (hbK : (⟨b₀.1, trivial, fun h ↦ b₀.2.2 (hST h)⟩ :
          ((⊤ : H.Subgraph).deleteVerts S).verts) ∈ K.supp),
          Q.Reachable
            ⟨⟨⟨a₀.1, trivial, fun h ↦ a₀.2.2 (hST h)⟩, haK⟩, trivial,
              fun h ↦ a₀.2.2 ((hU _).mp h)⟩
            ⟨⟨⟨b₀.1, trivial, fun h ↦ b₀.2.2 (hST h)⟩, hbK⟩, trivial,
              fun h ↦ b₀.2.2 ((hU _).mp h)⟩ := by
      intro a₀ b₀ q
      induction q with
      | nil => intro haK; exact ⟨haK, Reachable.refl _⟩
      | @cons a b c hab q ih =>
        intro haK
        have habH : H.Adj a.1 b.1 := deleteVerts_coe_adj_sub hab
        have habS : H_S.Adj ⟨a.1, trivial, fun h ↦ a.2.2 (hST h)⟩
            ⟨b.1, trivial, fun h ↦ b.2.2 (hST h)⟩ :=
          deleteVerts_coe_adj_mk habH
        have hbK : (⟨b.1, trivial, fun h ↦ b.2.2 (hST h)⟩ :
            ((⊤ : H.Subgraph).deleteVerts S).verts) ∈ K.supp :=
          (K.mem_supp_congr_adj habS).mp haK
        obtain ⟨hcK, hbc⟩ := ih hbK
        have habK : K.toSimpleGraph.Adj ⟨⟨a.1, trivial, fun h ↦ a.2.2 (hST h)⟩, haK⟩
            ⟨⟨b.1, trivial, fun h ↦ b.2.2 (hST h)⟩, hbK⟩ :=
          (K.toSimpleGraph_adj haK hbK).mpr habS
        have habQ : Q.Adj
            ⟨⟨⟨a.1, trivial, fun h ↦ a.2.2 (hST h)⟩, haK⟩, trivial,
              fun h ↦ a.2.2 ((hU _).mp h)⟩
            ⟨⟨⟨b.1, trivial, fun h ↦ b.2.2 (hST h)⟩, hbK⟩, trivial,
              fun h ↦ b.2.2 ((hU _).mp h)⟩ :=
          deleteVerts_coe_adj_mk habK
        exact ⟨hcK, habQ.reachable.trans hbc⟩
    obtain ⟨hyK, hreachQ⟩ := hwalk p d.1.2
    let y_Q : ((⊤ : K.toSimpleGraph.Subgraph).deleteVerts U).verts :=
      ⟨⟨⟨y'.1, trivial, fun h ↦ y'.2.2 (hST h)⟩, hyK⟩, trivial, fun h ↦ y'.2.2 ((hU _).mp h)⟩
    exact ⟨y_Q.1, ⟨y_Q, mem_supp_of_reachable hdD hreachQ, rfl⟩, rfl⟩
  · rintro w ⟨z, ⟨z', hz'D, rfl⟩, rfl⟩
    have hreach : Q.Reachable d z' := reachable_of_mem_supp_pair hdD hz'D
    let toHT : Q →g H_T :=
      { toFun := fun u ↦ ⟨u.1.1.1, trivial, fun h ↦ u.2.2 ((hU u.1).mpr h)⟩
        map_rel' := fun hadj ↦ by
          have hK : K.toSimpleGraph.Adj _ _ := deleteVerts_coe_adj_sub hadj
          have hHS : H_S.Adj _ _ := (K.toSimpleGraph_adj _ _).mp hK
          have hH : H.Adj _ _ := deleteVerts_coe_adj_sub hHS
          exact deleteVerts_coe_adj_mk hH }
    exact ⟨toHT z', mem_supp_of_reachable hd'D' (hreach.map toHT), rfl⟩

private lemma ncard_relOdd_diff_singleton_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (A : Set V) {S T : Finset V} (hST : (S : Set V) ⊆ (T : Set V))
    (K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent)
    (hdisj_ne : ∀ C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent,
      C ≠ K → Disjoint (Subtype.val '' C.supp) (T : Set V)) :
    ((((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents ∩
        {C | ∀ w ∈ C.supp, w.1 ∈ A}) \ {K}).ncard ≤
      ((((⊤ : G.Subgraph).deleteVerts (T : Set V)).coe.oddComponents ∩
        {C | ∀ w ∈ C.supp, w.1 ∈ A}) ∩
        {C | Disjoint (Subtype.val '' C.supp) (Subtype.val '' K.supp)}).ncard := by
  refine ncard_le_of_inj (Set.toFinite _) (fun C ↦
    let h := exists_component_eq_of_subset_disjoint hST C.1 (hdisj_ne C.1 C.2.2)
    ⟨h.choose, ?_⟩) ?_
  · have hsupp := (exists_component_eq_of_subset_disjoint hST C.1 (hdisj_ne C.1 C.2.2)).choose_spec
    set C' := (exists_component_eq_of_subset_disjoint hST C.1 (hdisj_ne C.1 C.2.2)).choose
    have hncard : C'.supp.ncard = C.1.supp.ncard := by
      rw [← Set.ncard_image_of_injective C'.supp Subtype.val_injective,
        ← Set.ncard_image_of_injective C.1.supp Subtype.val_injective, hsupp]
    have hA' : ∀ w ∈ C'.supp, w.1 ∈ A := fun w hw ↦ by
      have hw_in : w.1 ∈ Subtype.val '' C.1.supp := hsupp ▸ ⟨w, hw, rfl⟩
      obtain ⟨u, huC, huw⟩ := hw_in
      exact huw ▸ C.2.1.2 u huC
    have hdisjK' : Disjoint (Subtype.val '' C'.supp) (Subtype.val '' K.supp) := by
      rw [hsupp, Set.disjoint_left]
      rintro x ⟨u, huC, rfl⟩ ⟨v', hv'K, huv'⟩
      exact C.2.2 (ConnectedComponent.eq_of_common_vertex huC (Subtype.ext huv'.symm ▸ hv'K))
    exact ⟨⟨show Odd C'.supp.ncard from hncard ▸ C.2.1.1, hA'⟩, hdisjK'⟩
  · intro C₁ C₂ heq
    have hs₁ := (exists_component_eq_of_subset_disjoint hST C₁.1 (hdisj_ne C₁.1 C₁.2.2)).choose_spec
    have hs₂ := (exists_component_eq_of_subset_disjoint hST C₂.1 (hdisj_ne C₂.1 C₂.2.2)).choose_spec
    have hCeq : (exists_component_eq_of_subset_disjoint hST C₁.1 (hdisj_ne C₁.1 C₁.2.2)).choose =
        (exists_component_eq_of_subset_disjoint hST C₂.1 (hdisj_ne C₂.1 C₂.2.2)).choose :=
      Subtype.ext_iff.mp heq
    have hsupp_eq : Subtype.val '' C₁.1.supp = Subtype.val '' C₂.1.supp :=
      hs₁.symm.trans (hCeq ▸ hs₂)
    obtain ⟨w₁, hw₁⟩ := C₁.1.nonempty_supp
    have hw₁_in : w₁.1 ∈ Subtype.val '' C₂.1.supp := hsupp_eq ▸ ⟨w₁, hw₁, rfl⟩
    obtain ⟨w₂, hw₂, hww⟩ := hw₁_in
    exact Subtype.ext (ConnectedComponent.eq_of_common_vertex hw₁ (Subtype.ext hww ▸ hw₂))

end ComponentHelpers

/-! ### 3. The Tutte–Berge Minimax Formula -/

section TutteBerge

variable {V : Type*}

/-- **Tutte–Berge upper bound**: for any finite simple graph `G` and any vertex subset `S : Set V`,
`2 * G.maxMatchingSize + o(G - S) ≤ Fintype.card V + S.ncard`. -/
theorem two_mul_maxMatchingSize_add_oddComponents_le [Fintype V] (G : SimpleGraph V)
    (S : Set V) :
    2 * G.maxMatchingSize + ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard ≤
      Fintype.card V + S.ncard := by
  classical
  obtain ⟨M, hM, hMcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  obtain ⟨m, hm, hmcard⟩ := exists_isMatchOn_of_isMatchingSet hM
  have hm_two : matchedOn Finset.univ m = 2 * G.maxMatchingSize := hmcard.trans (by rw [hMcard])
  let H := ((⊤ : G.Subgraph).deleteVerts S).coe
  have hcomp_prop :
      ∀ K ∈ H.oddComponents, ∃ v ∈ K.supp, m v.1 = none ∨ ∃ y ∈ S, m v.1 = some y := by
    intro K hK
    by_contra hno
    push Not at hno
    let T : Finset V := K.supp.toFinset.image Subtype.val
    let mT : V → Option V := fun x ↦ if x ∈ T then m x else none
    have h_stay : ∀ v ∈ K.supp, ∃ y, m v.1 = some y ∧ y ∉ S ∧
        ∃ hyS : y ∈ ((⊤ : G.Subgraph).deleteVerts S).verts,
          (⟨y, hyS⟩ : ((⊤ : G.Subgraph).deleteVerts S).verts) ∈ K.supp := by
      intro v hvK
      have hnv := hno v hvK
      obtain ⟨y, hmy⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hnv.1)
      have hy_notS : y ∉ S := fun hyS ↦ hnv.2 y hyS hmy
      have hy_verts : y ∈ ((⊤ : G.Subgraph).deleteVerts S).verts := ⟨trivial, hy_notS⟩
      have hadjH : H.Adj v ⟨y, hy_verts⟩ := deleteVerts_coe_adj_mk (hm.1 v.1 y hmy).2.2
      exact ⟨y, hmy, hy_notS, hy_verts, (K.mem_supp_congr_adj hadjH).mp hvK⟩
    have h_mem_y : ∀ {u w : V}, mT u = some w →
        ∃ (huT : u ∈ T) (v : ((⊤ : G.Subgraph).deleteVerts S).verts) (hvK : v ∈ K.supp),
          v.1 = u ∧ m u = some w ∧ w ∈ T ∧ G.Adj u w := by
      intro u w huw
      by_cases huT : u ∈ T
      · simp only [mT, huT, ↓reduceIte] at huw
        obtain ⟨v, hvK, rfl⟩ : ∃ v ∈ K.supp, v.1 = u := by simpa [T] using huT
        obtain ⟨y, hmy, _, hy_verts, hyK⟩ := h_stay v hvK
        obtain rfl : y = w := Option.some.inj (hmy.symm.trans huw)
        exact ⟨huT, v, hvK, rfl, hmy,
          mem_image.mpr ⟨⟨y, hy_verts⟩, Set.mem_toFinset.mpr hyK, rfl⟩, (hm.1 v.1 y hmy).2.2⟩
      · simp only [mT, huT, ↓reduceIte] at huw; cases huw
    have hmT : G.IsMatchOn T mT := by
      rw [isMatchOn_def]
      refine ⟨fun u w huw ↦ ?_, fun u w huw ↦ ?_⟩
      · obtain ⟨huT, _, _, _, _, hwT, hadj⟩ := h_mem_y huw
        exact ⟨huT, hwT, hadj⟩
      · obtain ⟨_, _, _, _, hmu, hwT, _⟩ := h_mem_y huw
        simp [mT, hwT, hm.2 u w hmu]
    have hmatched_eq : matchedOn T mT = T.card := by
      rw [matchedOn_def]
      have hfilt : T.filter (fun x ↦ (mT x).isSome) = T := by
        rw [filter_eq_self]
        intro x hxT
        obtain ⟨v, hvK, rfl⟩ : ∃ v ∈ K.supp, v.1 = x := by simpa [T] using hxT
        obtain ⟨y, hmy, _⟩ := h_stay v hvK
        simp [mT, hxT, hmy]
      rw [hfilt]
    have hTeven : Even T.card := hmatched_eq ▸ even_matchedOn hmT
    have hTcard : T.card = K.supp.ncard := by
      rw [card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
    rw [hTcard] at hTeven
    exact (Nat.not_even_iff_odd.mpr hK) hTeven
  let U₁ : Set H.ConnectedComponent := {K ∈ H.oddComponents | ∃ v ∈ K.supp, m v.1 = none}
  let U₂ : Set H.ConnectedComponent := H.oddComponents \ U₁
  have hU_union : H.oddComponents = U₁ ∪ U₂ := by
    ext K; simp only [U₁, U₂, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
  have hU_disj : Disjoint U₁ U₂ := disjoint_sdiff_self_right
  have hU₁_le : U₁.ncard ≤ {x : V | m x = none}.ncard := by
    refine ncard_le_of_inj (Set.toFinite _) (fun K ↦
      ⟨(Classical.choose K.2.2).1, (Classical.choose_spec K.2.2).2⟩) fun K₁ K₂ heq ↦ ?_
    dsimp only at heq
    have hval : (Classical.choose K₁.2.2).1 = (Classical.choose K₂.2.2).1 :=
      congrArg (fun p : {x : V | m x = none} ↦ p.1) heq
    have hsub : Classical.choose K₁.2.2 = Classical.choose K₂.2.2 := Subtype.ext hval
    exact Subtype.ext (ConnectedComponent.eq_of_common_vertex
      (Classical.choose_spec K₁.2.2).1 (hsub ▸ (Classical.choose_spec K₂.2.2).1))
  have hU₂_le : U₂.ncard ≤ S.ncard := by
    have hU₂_ex : ∀ K ∈ U₂, ∃ v ∈ K.supp, ∃ y ∈ S, m v.1 = some y := by
      intro K ⟨hKodd, hKnU₁⟩
      obtain ⟨v, hvK, hnone | ⟨y, hyS, hmy⟩⟩ := hcomp_prop K hKodd
      · exact (hKnU₁ ⟨hKodd, v, hvK, hnone⟩).elim
      · exact ⟨v, hvK, y, hyS, hmy⟩
    refine ncard_le_of_inj (Set.toFinite _) (fun K ↦
      let hex := hU₂_ex K.1 K.2
      ⟨Classical.choose (Classical.choose_spec hex).2,
       (Classical.choose_spec (Classical.choose_spec hex).2).1⟩) fun K₁ K₂ heq ↦ ?_
    have hex₁ := hU₂_ex K₁.1 K₁.2; have hex₂ := hU₂_ex K₂.1 K₂.2
    set v₁ := Classical.choose hex₁; set v₂ := Classical.choose hex₂
    have hm₁ : m v₁.1 = some (Classical.choose (Classical.choose_spec hex₁).2) :=
      (Classical.choose_spec (Classical.choose_spec hex₁).2).2
    have hm₂ : m v₂.1 = some (Classical.choose (Classical.choose_spec hex₂).2) :=
      (Classical.choose_spec (Classical.choose_spec hex₂).2).2
    have hy_eq : Classical.choose (Classical.choose_spec hex₁).2 =
        Classical.choose (Classical.choose_spec hex₂).2 := congrArg Subtype.val heq
    have hv_eq : v₁.1 = v₂.1 :=
      Option.some.inj ((hm.2 _ _ hm₁).symm.trans (hy_eq ▸ hm.2 _ _ hm₂))
    have hv_mem : v₁ ∈ K₂.1.supp := (Subtype.ext hv_eq : v₁ = v₂) ▸ (Classical.choose_spec hex₂).1
    exact Subtype.ext (ConnectedComponent.eq_of_common_vertex
      (Classical.choose_spec hex₁).1 hv_mem)
  have hunmatched_eq : {x : V | m x = none}.ncard = unmatchedOn Finset.univ m := by
    rw [unmatchedOn_def, Set.ncard_eq_toFinset_card']; congr 1; ext x; simp
  have hsum := matchedOn_add_unmatchedOn Finset.univ m
  rw [card_univ, hm_two] at hsum
  have htot : H.oddComponents.ncard = U₁.ncard + U₂.ncard := by
    rw [hU_union]; exact Set.ncard_union_eq hU_disj (Set.toFinite _) (Set.toFinite _)
  dsimp only [H] at htot
  omega

/-- **Tutte–Berge Minimax Theorem**: every finite simple graph `G` admits a vertex subset
`S : Finset V` (realized by the Gallai–Edmonds barrier `G.gallaiEdmondsA Finset.univ`) achieving
`2 * G.maxMatchingSize + o(G - S) = Fintype.card V + S.card`, such that every connected component
of `G - S` has odd cardinality or admits a perfect matching. -/
theorem exists_tutteBerge_barrier [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V,
      2 * G.maxMatchingSize +
          ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents.ncard =
        Fintype.card V + S.card ∧
      ∀ K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent,
        Odd (Nat.card K.supp) ∨ ∃ M : Subgraph K.toSimpleGraph, M.IsPerfectMatching := by
  classical
  obtain ⟨hodd, hform⟩ := G.gallai_edmonds_structure Finset.univ
  obtain ⟨hCbasic, hCclosed, _, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hdisjDA := G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
  set D := G.gallaiEdmondsD Finset.univ
  set A := G.gallaiEdmondsA Finset.univ
  set Comps := G.gallaiEdmondsComps Finset.univ
  let H := ((⊤ : G.Subgraph).deleteVerts (A : Set V)).coe
  have hno_DC : ∀ u ∈ D, ∀ v : V, v ∉ D → v ∉ A → ¬ G.Adj u v := fun u huD v hvD hvA huv ↦
    hvA (mem_gallaiEdmondsA.mpr ⟨mem_univ v, hvD, u, huD, huv⟩)
  have hcomp_in_D : ∀ K₀ ∈ Comps,
      ∃ K : H.ConnectedComponent,
        Subtype.val '' K.supp = (K₀ : Set V) ∧ Odd K.supp.ncard := by
    intro K₀ hK₀
    obtain ⟨u, huK₀⟩ := (hCbasic K₀ hK₀).1
    have huA : u ∉ A := Finset.disjoint_left.mp hdisjDA ((hCbasic K₀ hK₀).2.1 huK₀)
    let uH : ((⊤ : G.Subgraph).deleteVerts (A : Set V)).verts := ⟨u, trivial, huA⟩
    let K : H.ConnectedComponent := H.connectedComponentMk uH
    have huHK : uH ∈ K.supp := ConnectedComponent.connectedComponentMk_mem
    have hsupp : Subtype.val '' K.supp = (K₀ : Set V) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro w ⟨vH, hvK, rfl⟩
        obtain ⟨p⟩ : H.Reachable uH vH := reachable_of_mem_supp_pair huHK hvK
        have hwalk : ∀ {a₀ b₀ : ((⊤ : G.Subgraph).deleteVerts (A : Set V)).verts}
            (q : H.Walk a₀ b₀), a₀.1 ∈ K₀ → b₀.1 ∈ K₀ := by
          intro a₀ b₀ q
          induction q with
          | nil => intro haK₀; exact haK₀
          | @cons a b c hab q ih =>
            intro haK₀
            have haD : a.1 ∈ D := (hCbasic K₀ hK₀).2.1 haK₀
            have habG : G.Adj a.1 b.1 := deleteVerts_coe_adj_sub hab
            have hbD : b.1 ∈ D := by
              by_contra hbNotD; exact hno_DC a.1 haD b.1 hbNotD b.2.2 habG
            exact ih (hCclosed K₀ hK₀ a.1 haK₀ b.1 hbD habG)
        exact hwalk p huK₀
      · intro w hwK₀
        have hwA : w ∉ A := Finset.disjoint_left.mp hdisjDA ((hCbasic K₀ hK₀).2.1 hwK₀)
        obtain ⟨p⟩ := (hCbasic K₀ hK₀).2.2 ⟨u, huK₀⟩ ⟨w, hwK₀⟩
        let lift : G.induce (K₀ : Set V) →g H :=
          { toFun := fun z ↦ ⟨z.1, trivial, Finset.disjoint_left.mp hdisjDA
              ((hCbasic K₀ hK₀).2.1 z.2)⟩
            map_rel' := fun hadj ↦ deleteVerts_coe_adj_mk hadj }
        exact ⟨⟨w, trivial, hwA⟩, mem_supp_of_reachable huHK (p.map lift).reachable, rfl⟩
    have hcard_eq : K.supp.ncard = K₀.card := by
      rw [← Set.ncard_image_of_injective K.supp Subtype.val_injective, hsupp, Set.ncard_coe_finset]
    exact ⟨K, hsupp, hcard_eq ▸ hodd K₀ hK₀⟩
  obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
  obtain ⟨htightA, _⟩ := G.gallai_edmonds_tightness hm hmax
  have hcomp_dich : ∀ K : H.ConnectedComponent,
      (∃ K₀ ∈ Comps, Subtype.val '' K.supp = (K₀ : Set V) ∧ Odd K.supp.ncard) ∨
      (∃ M : Subgraph K.toSimpleGraph, M.IsPerfectMatching) := by
    intro K
    by_cases hD : ∃ v ∈ K.supp, v.1 ∈ D
    · obtain ⟨v, hvK, hvD⟩ := hD
      obtain ⟨K₀, hK₀, hvK₀⟩ := mem_biUnion.mp (by rwa [hCun] : v.1 ∈ Comps.biUnion id)
      obtain ⟨K', hsupp', hodd'⟩ := hcomp_in_D K₀ hK₀
      have hv_in : v.1 ∈ Subtype.val '' K'.supp := hsupp' ▸ hvK₀
      obtain ⟨v', hv'K', hvv'⟩ := hv_in
      have hKK' : K = K' := ConnectedComponent.eq_of_common_vertex hvK (Subtype.ext hvv' ▸ hv'K')
      exact Or.inl ⟨K₀, hK₀, hKK' ▸ hsupp', hKK' ▸ hodd'⟩
    · push Not at hD
      have h_stay : ∀ v ∈ K.supp, ∃ w ∈ K.supp, m v.1 = some w.1 := by
        intro v hvK
        have hv_notD : v.1 ∉ D := hD v hvK
        have hv_notA : v.1 ∉ A := v.2.2
        have hm_some : (m v.1).isSome := by
          by_contra hnone
          exact hv_notD (mem_gallaiEdmondsD.mpr
            ⟨mem_univ _, m, hm, hmax, Option.not_isSome_iff_eq_none.mp hnone⟩)
        obtain ⟨y, hmy⟩ := Option.isSome_iff_exists.mp hm_some
        have hadjG : G.Adj v.1 y := (hm.1 v.1 y hmy).2.2
        have hy_notD : y ∉ D := fun hyD ↦ hv_notA (mem_gallaiEdmondsA.mpr
          ⟨mem_univ _, hv_notD, y, hyD, hadjG.symm⟩)
        have hy_notA : y ∉ A := fun hyA ↦ by
          obtain ⟨d, hdD, hmad⟩ := htightA y hyA
          exact hv_notD (Option.some.inj ((hm.2 v.1 y hmy).symm.trans hmad) ▸ hdD)
        have hy_verts : y ∈ ((⊤ : G.Subgraph).deleteVerts (A : Set V)).verts := ⟨trivial, hy_notA⟩
        exact ⟨⟨y, hy_verts⟩,
          (K.mem_supp_congr_adj (deleteVerts_coe_adj_mk hadjG)).mp hvK, hmy⟩
      let M : Subgraph K.toSimpleGraph :=
        { verts := Set.univ
          Adj := fun a b ↦ m a.1.1 = some b.1.1
          adj_sub := fun {a b} hab ↦ by
            simp only [ConnectedComponent.toSimpleGraph, induce_adj]
            exact deleteVerts_coe_adj_mk (hm.1 a.1.1 b.1.1 hab).2.2
          edge_vert := fun _ ↦ Set.mem_univ _
          symm := ⟨fun a b hab ↦ hm.2 a.1.1 b.1.1 hab⟩ }
      refine Or.inr ⟨M, Subgraph.isPerfectMatching_iff.mpr fun a ↦ ?_⟩
      obtain ⟨w, hwK, hmw⟩ := h_stay a.1 a.2
      exact ⟨⟨w, hwK⟩, hmw, fun b (hb : m a.1.1 = some b.1.1) ↦
        Subtype.ext (Subtype.ext (Option.some.inj (hb.symm.trans hmw)))⟩
  have hodd_eq : H.oddComponents.ncard = Comps.card := by
    rw [← Set.ncard_coe_finset Comps]
    refine le_antisymm ?_ ?_
    · have hex : ∀ K ∈ H.oddComponents,
          ∃ K₀ ∈ Comps, Subtype.val '' K.supp = (K₀ : Set V) := by
        intro K hK
        rcases hcomp_dich K with ⟨K₀, hK₀, hsupp, _⟩ | ⟨M, hM⟩
        · exact ⟨K₀, hK₀, hsupp⟩
        · have hev : Even (Nat.card ↥K) := by
            rw [Nat.card_eq_fintype_card]; exact hM.even_card
          have heven : Even K.supp.ncard := by
            rw [← Nat.card_coe_set_eq]; exact hev
          exact ((Nat.not_even_iff_odd.mpr hK) heven).elim
      refine ncard_le_of_inj (Set.toFinite _) (fun K ↦
        ⟨(hex K.1 K.2).choose, mem_coe.mpr (hex K.1 K.2).choose_spec.1⟩) fun K₁ K₂ heq ↦ ?_
      have hK₀_eq : (hex K₁.1 K₁.2).choose = (hex K₂.1 K₂.2).choose := congrArg Subtype.val heq
      have hsupp_eq : Subtype.val '' K₁.1.supp = Subtype.val '' K₂.1.supp :=
        (hex K₁.1 K₁.2).choose_spec.2.trans (hK₀_eq ▸ (hex K₂.1 K₂.2).choose_spec.2.symm)
      obtain ⟨w₁, hw₁⟩ := K₁.1.nonempty_supp
      have hw₁_in : w₁.1 ∈ Subtype.val '' K₂.1.supp := hsupp_eq ▸ ⟨w₁, hw₁, rfl⟩
      obtain ⟨w₂, hw₂, hww⟩ := hw₁_in
      exact Subtype.ext (ConnectedComponent.eq_of_common_vertex hw₁ (Subtype.ext hww ▸ hw₂))
    · refine ncard_le_of_inj (Set.toFinite _) (fun K₀ ↦
        ⟨(hcomp_in_D K₀.1 K₀.2).choose,
         (hcomp_in_D K₀.1 K₀.2).choose_spec.2⟩) fun K₁ K₂ heq ↦ ?_
      have hK_eq : (hcomp_in_D K₁.1 K₁.2).choose = (hcomp_in_D K₂.1 K₂.2).choose :=
        congrArg Subtype.val heq
      have hsupp_eq : (K₁.1 : Set V) = (K₂.1 : Set V) :=
        (hcomp_in_D K₁.1 K₁.2).choose_spec.1.symm.trans
          (hK_eq ▸ (hcomp_in_D K₂.1 K₂.2).choose_spec.1)
      exact Subtype.ext (Finset.coe_injective hsupp_eq)
  refine ⟨A, ?_, fun K ↦ ?_⟩
  · rw [← G.maxMatchedOn_univ_eq_two_mul_maxMatchingSize, hodd_eq]
    rw [Finset.card_univ] at hform
    omega
  · rcases hcomp_dich K with ⟨_, _, _, hoddK⟩ | ⟨M, hM⟩
    · exact Or.inl (by rw [Nat.card_coe_set_eq]; exact hoddK)
    · exact Or.inr ⟨M, hM⟩

end TutteBerge

/-! ### 4. Relative Tutte Saturation Criterion -/

section RelativeTutteSaturation

variable {V : Type*}

private def auxSatGraph (G : SimpleGraph V) (A : Set V) : SimpleGraph (V ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => u ≠ v
    | Sum.inl u, Sum.inr _ => u ∉ A
    | Sum.inr _, Sum.inl v => v ∉ A
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> simp only at h
    · exact G.loopless.irrefl _ h
    · exact h rfl⟩

private lemma exists_isMatching_saturating_of_auxSatGraph_perfectMatching
    {G : SimpleGraph V} {A : Set V} {M : Subgraph (auxSatGraph G A)}
    (hM : M.IsPerfectMatching) :
    ∃ M₀ : G.Subgraph, M₀.IsMatching ∧ A ⊆ M₀.verts := by
  let M₀ : G.Subgraph :=
    { verts := {u : V | ∃ v : V, M.Adj (Sum.inl u) (Sum.inl v)}
      Adj := fun u v ↦ M.Adj (Sum.inl u) (Sum.inl v)
      adj_sub := fun huv ↦ M.adj_sub huv
      edge_vert := fun huv ↦ ⟨_, huv⟩
      symm := ⟨fun _ _ huv ↦ huv.symm⟩ }
  refine ⟨M₀, fun u ⟨v, huv⟩ ↦ ⟨v, huv, fun w huw ↦ Sum.inl.inj (hM.1.eq_of_adj_left huv huw).symm⟩,
    fun a haA ↦ ?_⟩
  obtain ⟨y, hy, -⟩ := hM.1 (hM.2 (Sum.inl a))
  cases y with
  | inl b => exact ⟨b, hy⟩
  | inr b => exact ((show (auxSatGraph G A).Adj (Sum.inl a) (Sum.inr b) from M.adj_sub hy) haA).elim

/-- **Relative Tutte Saturation Criterion**: if `G.relOddComponents A S ≤ S.ncard` for every
subset `S : Set V`, then `G` admits a matching `M : G.Subgraph` saturating every vertex of `A`
(`A ⊆ M.verts`). -/
theorem exists_isMatching_saturating_of_relOddComponents_le [Finite V]
    {G : SimpleGraph V} {A : Set V} (h : ∀ S : Set V, G.relOddComponents A S ≤ S.ncard) :
    ∃ M : G.Subgraph, M.IsMatching ∧ A ⊆ M.verts := by
  classical
  let H := auxSatGraph G A
  by_cases hPM : ∃ M : Subgraph H, M.IsPerfectMatching
  · obtain ⟨M, hM⟩ := hPM
    exact exists_isMatching_saturating_of_auxSatGraph_perfectMatching hM
  · exfalso
    rw [SimpleGraph.tutte] at hPM
    push Not at hPM
    obtain ⟨T, hviol⟩ := hPM
    have hHeven : Even (Nat.card (V ⊕ V)) := ⟨Nat.card V, by rw [Nat.card_sum, ← two_mul]⟩
    have hT_ge : T.ncard + 2 ≤ ((⊤ : H.Subgraph).deleteVerts T).coe.oddComponents.ncard :=
      oddComponents_ge_add_two_of_isTutteViolator_even hHeven hviol
    let H_T := ((⊤ : H.Subgraph).deleteVerts T).coe
    have hnot_all_inr : ¬ Set.range (Sum.inr : V → V ⊕ V) ⊆ T := by
      intro hsub
      have hcard_inr : Nat.card V ≤ T.ncard := by
        have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_range_of_injective Sum.inr_injective] at h1
      have hcomps_le := card_oddComponents_le_card_verts H_T
      have hsum := card_deleteVerts_add_ncard H T
      rw [Nat.card_sum] at hsum
      dsimp only [H_T] at hcomps_le hT_ge
      omega
    rw [Set.not_subset] at hnot_all_inr
    obtain ⟨_, ⟨b₀, rfl⟩, hb₀T⟩ := hnot_all_inr
    let v₀ : ((⊤ : H.Subgraph).deleteVerts T).verts := ⟨Sum.inr b₀, trivial, hb₀T⟩
    let K₀ : H_T.ConnectedComponent := H_T.connectedComponentMk v₀
    have hv₀K₀ : v₀ ∈ K₀.supp := ConnectedComponent.connectedComponentMk_mem
    have hin_K₀_inr : ∀ (b : V) (hb : Sum.inr b ∉ T),
        (⟨Sum.inr b, trivial, hb⟩ : ((⊤ : H.Subgraph).deleteVerts T).verts) ∈ K₀.supp := by
      intro b hb
      by_cases hbb₀ : b = b₀
      · subst hbb₀; exact hv₀K₀
      · have hadjH : H.Adj (Sum.inr b₀) (Sum.inr b) := Ne.symm hbb₀
        exact (K₀.mem_supp_congr_adj (deleteVerts_coe_adj_mk hadjH)).mp hv₀K₀
    have hin_K₀_notA : ∀ (x : V) (hxA : x ∉ A) (hxT : Sum.inl x ∉ T),
        (⟨Sum.inl x, trivial, hxT⟩ : ((⊤ : H.Subgraph).deleteVerts T).verts) ∈ K₀.supp := by
      intro x hxA hxT
      have hadjH : H.Adj (Sum.inr b₀) (Sum.inl x) := hxA
      exact (K₀.mem_supp_congr_adj (deleteVerts_coe_adj_mk hadjH)).mp hv₀K₀
    let S : Set V := Sum.inl ⁻¹' T
    have hS_le_T : S.ncard ≤ T.ncard := by
      rw [← Set.ncard_image_of_injective S Sum.inl_injective]
      exact Set.ncard_le_ncard (Set.image_preimage_subset Sum.inl T) (Set.toFinite _)
    let G_S := ((⊤ : G.Subgraph).deleteVerts S).coe
    have hcomp_lift : ∀ K : H_T.ConnectedComponent, K ≠ K₀ →
        ∃ C : G_S.ConnectedComponent,
          Subtype.val '' K.supp = Sum.inl '' (Subtype.val '' C.supp) ∧
          (∀ z ∈ C.supp, z.1 ∈ A) := by
      intro K hKK₀
      have hK_onlyA : ∀ w ∈ K.supp, ∃ x ∈ A, ∃ hxS : x ∉ S, w.1 = Sum.inl x := by
        intro w hwK
        cases hw1 : w.1 with
        | inr b =>
          have hbT : Sum.inr b ∉ T := hw1 ▸ w.2.2
          have heq : w = ⟨Sum.inr b, trivial, hbT⟩ := Subtype.ext hw1
          have hwK₀ : w ∈ K₀.supp := heq ▸ hin_K₀_inr b hbT
          exact (hKK₀ (ConnectedComponent.eq_of_common_vertex hwK hwK₀)).elim
        | inl x =>
          have hxT : Sum.inl x ∉ T := hw1 ▸ w.2.2
          by_cases hxA : x ∈ A
          · exact ⟨x, hxA, hxT, rfl⟩
          · have heq : w = ⟨Sum.inl x, trivial, hxT⟩ := Subtype.ext hw1
            have hwK₀ : w ∈ K₀.supp := heq ▸ hin_K₀_notA x hxA hxT
            exact (hKK₀ (ConnectedComponent.eq_of_common_vertex hwK hwK₀)).elim
      obtain ⟨w₀, hw₀K⟩ := K.nonempty_supp
      obtain ⟨x₀, hx₀A, hx₀S, hwx₀⟩ := hK_onlyA w₀ hw₀K
      let C : G_S.ConnectedComponent := G_S.connectedComponentMk ⟨x₀, trivial, hx₀S⟩
      have hx₀C : (⟨x₀, trivial, hx₀S⟩ : ((⊤ : G.Subgraph).deleteVerts S).verts) ∈ C.supp :=
        ConnectedComponent.connectedComponentMk_mem
      have hzK_of_hzC : ∀ z ∈ C.supp,
          (⟨Sum.inl z.1, trivial, z.2.2⟩ : ((⊤ : H.Subgraph).deleteVerts T).verts) ∈ K.supp := by
        intro z hzC
        let inc : G_S →g H_T :=
          { toFun := fun q ↦ ⟨Sum.inl q.1, trivial, q.2.2⟩
            map_rel' := fun hadj ↦ deleteVerts_coe_adj_mk (deleteVerts_coe_adj_sub hadj) }
        have hreachH := (reachable_of_mem_supp_pair hx₀C hzC).map inc
        have hw₀_eq : w₀ = ⟨Sum.inl x₀, trivial, hx₀S⟩ := Subtype.ext hwx₀
        have hw₀'_mem : (⟨Sum.inl x₀, trivial, hx₀S⟩ :
            ((⊤ : H.Subgraph).deleteVerts T).verts) ∈ K.supp := hw₀_eq ▸ hw₀K
        exact mem_supp_of_reachable hw₀'_mem hreachH
      refine ⟨C, Set.Subset.antisymm ?_ ?_, fun z hzC ↦ ?_⟩
      · rintro u ⟨w, hwK, rfl⟩
        obtain ⟨x, _, hxS, hwx⟩ := hK_onlyA w hwK
        obtain ⟨p⟩ : H_T.Reachable w₀ w := reachable_of_mem_supp_pair hw₀K hwK
        have hwalk : ∀ {a₀ b₀ : ((⊤ : H.Subgraph).deleteVerts T).verts}
            (q : H_T.Walk a₀ b₀), a₀ ∈ K.supp →
            ∃ (xa xb : V) (hxa : xa ∉ S) (hxb : xb ∉ S),
              a₀.1 = Sum.inl xa ∧ b₀.1 = Sum.inl xb ∧
                G_S.Reachable ⟨xa, trivial, hxa⟩ ⟨xb, trivial, hxb⟩ := by
          intro a₀ b₀ q
          induction q with
          | nil =>
            intro haK
            obtain ⟨xa, _, hxaS, ha1⟩ := hK_onlyA _ haK
            exact ⟨xa, xa, hxaS, hxaS, ha1, ha1, Reachable.refl _⟩
          | @cons a b c hab q ih =>
            intro haK
            obtain ⟨xa, _, hxaS, ha1⟩ := hK_onlyA a haK
            obtain ⟨xb, xc, hxbS, hxcS, hb1, hc1, hbc⟩ :=
              ih ((K.mem_supp_congr_adj hab).mp haK)
            have habG : G.Adj xa xb := by
              have h1 : H.Adj a.1 b.1 := deleteVerts_coe_adj_sub hab
              rwa [ha1, hb1] at h1
            have habGS : G_S.Adj ⟨xa, trivial, hxaS⟩ ⟨xb, trivial, hxbS⟩ :=
              deleteVerts_coe_adj_mk habG
            exact ⟨xa, xc, hxaS, hxcS, ha1, hc1, habGS.reachable.trans hbc⟩
        obtain ⟨xa, xb, hxaS, hxbS, ha1, hb1, hreachG⟩ := hwalk p hw₀K
        have hxa_eq : xa = x₀ := Sum.inl.inj (ha1.symm.trans hwx₀)
        have hxb_eq : xb = x := Sum.inl.inj (hb1.symm.trans hwx)
        subst hxa_eq
        rw [hwx, ← hxb_eq]
        exact ⟨xb, ⟨⟨xb, trivial, hxbS⟩, mem_supp_of_reachable hx₀C hreachG, rfl⟩, rfl⟩
      · rintro u ⟨x, ⟨z, hzC, rfl⟩, rfl⟩
        exact ⟨⟨Sum.inl z.1, trivial, z.2.2⟩, hzK_of_hzC z hzC, rfl⟩
      · obtain ⟨x, hxA, _, hx⟩ := hK_onlyA ⟨Sum.inl z.1, trivial, z.2.2⟩ (hzK_of_hzC z hzC)
        exact Sum.inl.inj hx ▸ hxA
    have hcard_inj : (H_T.oddComponents \ {K₀}).ncard ≤ G.relOddComponents A S := by
      rw [relOddComponents_def]
      refine ncard_le_of_inj (Set.toFinite _) (fun K ↦
        ⟨(hcomp_lift K.1 K.2.2).choose, ?_⟩) fun K₁ K₂ heq ↦ ?_
      · have hspec := (hcomp_lift K.1 K.2.2).choose_spec
        have hncard : (hcomp_lift K.1 K.2.2).choose.supp.ncard = K.1.supp.ncard := by
          have h1 := Set.ncard_image_of_injective (hcomp_lift K.1 K.2.2).choose.supp
            Subtype.val_injective
          have h2 := Set.ncard_image_of_injective
            (Subtype.val '' (hcomp_lift K.1 K.2.2).choose.supp)
            (Sum.inl_injective : Function.Injective (Sum.inl : V → V ⊕ V))
          have h3 := Set.ncard_image_of_injective K.1.supp Subtype.val_injective
          rw [← hspec.1, h3] at h2
          exact h1.symm.trans h2.symm
        exact ⟨show Odd (hcomp_lift K.1 K.2.2).choose.supp.ncard from hncard ▸ K.2.1, hspec.2⟩
      · have hCeq : (hcomp_lift K₁.1 K₁.2.2).choose = (hcomp_lift K₂.1 K₂.2.2).choose :=
          congrArg Subtype.val heq
        have hsupp_eq : Subtype.val '' K₁.1.supp = Subtype.val '' K₂.1.supp := by
          rw [(hcomp_lift K₁.1 K₁.2.2).choose_spec.1,
            (hcomp_lift K₂.1 K₂.2.2).choose_spec.1, hCeq]
        obtain ⟨w₁, hw₁⟩ := K₁.1.nonempty_supp
        have hw₁_in : w₁.1 ∈ Subtype.val '' K₂.1.supp := hsupp_eq ▸ ⟨w₁, hw₁, rfl⟩
        obtain ⟨w₂, hw₂, hw₁₂⟩ := hw₁_in
        exact Subtype.ext (ConnectedComponent.eq_of_common_vertex hw₁ (Subtype.ext hw₁₂ ▸ hw₂))
    have hdiff_ge : H_T.oddComponents.ncard - 1 ≤ (H_T.oddComponents \ {K₀}).ncard := by
      have hle := Set.ncard_le_ncard_sdiff_add_ncard H_T.oddComponents {K₀} (Set.toFinite _)
      rw [Set.ncard_singleton] at hle
      omega
    dsimp only [H_T] at hdiff_ge hcard_inj
    exact Nat.not_lt_of_ge (h S) (by omega)

end RelativeTutteSaturation

/-! ### 5. Factor-Criticality at Maximum Tutte Violators -/

section FactorCriticalViolators

variable {V : Type*}

private lemma relOdd_induce_delete_bound [Finite V] (G : SimpleGraph V) (A : Set V)
    {S : Finset V} {K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent}
    (hKodd : K ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents)
    (hKA : ∀ v ∈ K.supp, v.1 ∈ A) (v : K.supp) (U : Set ({v}ᶜ : Set K.supp)) :
    ∃ T : Finset V,
      T.card = S.card + U.ncard + 1 ∧
      G.relOddComponents A (S : Set V) - 1 +
          ((⊤ : (K.toSimpleGraph.induce ({v}ᶜ : Set K.supp)).Subgraph).deleteVerts
            U).coe.oddComponents.ncard ≤
        G.relOddComponents A (T : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let K_v := K.toSimpleGraph.induce ({v}ᶜ : Set K.supp)
  let U_K : Set K.supp := insert v (Subtype.val '' U)
  have hU_K_card : U_K.ncard = U.ncard + 1 := by
    have hv_not : v ∉ Subtype.val '' U := by rintro ⟨x, -, hx⟩; exact x.2 hx
    rw [Set.ncard_insert_of_notMem hv_not (Set.toFinite _),
      Set.ncard_image_of_injective U Subtype.val_injective]
  let Q := ((⊤ : K.toSimpleGraph.Subgraph).deleteVerts U_K).coe
  have hQ_eq : Q.oddComponents.ncard = ((⊤ : K_v.Subgraph).deleteVerts U).coe.oddComponents.ncard :=
    (iso_oddComponents_ncard_eq (deleteVertsInduceComplIso K.toSimpleGraph v U)).symm
  let U_V : Finset V := Finset.univ.filter fun x : V ↦ ∃ z ∈ U_K, z.1.1 = x
  let T : Finset V := S ∪ U_V
  let H_S := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  let H_T := ((⊤ : G.Subgraph).deleteVerts (T : Set V)).coe
  have hUV_coe : (U_V : Set V) = (fun z : K.supp ↦ z.1.1) '' U_K := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image, U_V]
  have hS_disj_UV : Disjoint S U_V := Finset.disjoint_left.mpr fun x hxS hxUV ↦ by
    obtain ⟨z, -, hzx⟩ := Finset.mem_filter.mp hxUV |>.2
    exact z.1.2.2 (hzx ▸ hxS)
  have hT_card : T.card = S.card + U.ncard + 1 := by
    have hinj_map : Function.Injective (fun z : K.supp ↦ z.1.1) :=
      fun a b hab ↦ Subtype.ext (Subtype.ext hab)
    have hUV_card : U_V.card = U_K.ncard := by
      rw [← Set.ncard_coe_finset, hUV_coe, Set.ncard_image_of_injective _ hinj_map]
    rw [Finset.card_union_of_disjoint hS_disj_UV, hUV_card, hU_K_card]
    omega
  have hST : (S : Set V) ⊆ (T : Set V) := Finset.coe_subset.mpr Finset.subset_union_left
  have hUV_in_K : (U_V : Set V) ⊆ Subtype.val '' K.supp := fun x hx ↦ by
    rw [hUV_coe] at hx
    obtain ⟨z, -, hzx⟩ := hx
    exact ⟨z.1, z.2, hzx⟩
  let relSet (R : Set V) : Set ((⊤ : G.Subgraph).deleteVerts R).coe.ConnectedComponent :=
    ((⊤ : G.Subgraph).deleteVerts R).coe.oddComponents ∩ {C | ∀ w ∈ C.supp, w.1 ∈ A}
  have hdisj_of_ne : ∀ C : H_S.ConnectedComponent, C ≠ K →
      Disjoint (Subtype.val '' C.supp) (T : Set V) := by
    intro C hCK
    rw [Set.disjoint_left]
    rintro x ⟨w, hwC, rfl⟩ hxT
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hxT) with hxS | hxUV
    · exact w.2.2 hxS
    · obtain ⟨w', hw'K, hww'⟩ := hUV_in_K hxUV
      exact hCK (ConnectedComponent.eq_of_common_vertex hwC (Subtype.ext hww'.symm ▸ hw'K))
  have hFam1 := ncard_relOdd_diff_singleton_le G A hST K hdisj_of_ne
  have hU_char : ∀ z : K.supp, z ∈ U_K ↔ z.1.1 ∈ (T : Set V) := fun z ↦ by
    constructor
    · intro hz
      exact Finset.mem_coe.mpr (Finset.mem_union_right S
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz, rfl⟩⟩))
    · intro hzT
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hzT) with hzS | hzUV
      · exact (z.1.2.2 hzS).elim
      · obtain ⟨z', hz', hzz'⟩ := (Finset.mem_filter.mp hzUV).2
        exact (Subtype.ext (Subtype.ext hzz'.symm) : z = z') ▸ hz'
  have hFam2 : Q.oddComponents.ncard ≤
      (relSet (T : Set V) ∩ {C | Subtype.val '' C.supp ⊆ Subtype.val '' K.supp}).ncard := by
    refine ncard_le_of_inj (Set.toFinite _) (fun D ↦
      ⟨(exists_component_of_induce_deleteVerts hST K hU_char D.1).choose, ?_⟩) fun D₁ D₂ heq ↦ ?_
    · have hsupp := (exists_component_of_induce_deleteVerts hST K hU_char D.1).choose_spec
      set D' := (exists_component_of_induce_deleteVerts hST K hU_char D.1).choose
      have hinj_map : Function.Injective (fun z : K.supp ↦ z.1.1) :=
        fun a b hab ↦ Subtype.ext (Subtype.ext hab)
      have hncard : D'.supp.ncard = D.1.supp.ncard := by
        rw [← Set.ncard_image_of_injective D'.supp Subtype.val_injective, hsupp,
          Set.ncard_image_of_injective _ hinj_map,
          Set.ncard_image_of_injective D.1.supp Subtype.val_injective]
      have hsubK : Subtype.val '' D'.supp ⊆ Subtype.val '' K.supp := by
        rw [hsupp]; rintro x ⟨z, _, rfl⟩; exact ⟨z.1, z.2, rfl⟩
      have hA' : ∀ w ∈ D'.supp, w.1 ∈ A := fun w hw ↦ by
        obtain ⟨u, huK, huw⟩ := hsubK ⟨w, hw, rfl⟩; exact huw ▸ hKA u huK
      exact ⟨⟨show Odd D'.supp.ncard from hncard ▸ D.2, hA'⟩, hsubK⟩
    · have hsupp₁ := (exists_component_of_induce_deleteVerts hST K hU_char D₁.1).choose_spec
      have hsupp₂ := (exists_component_of_induce_deleteVerts hST K hU_char D₂.1).choose_spec
      have hDeq : (exists_component_of_induce_deleteVerts hST K hU_char D₁.1).choose =
          (exists_component_of_induce_deleteVerts hST K hU_char D₂.1).choose :=
        congrArg Subtype.val heq
      have hinj_map : Function.Injective (fun z : K.supp ↦ z.1.1) :=
        fun a b hab ↦ Subtype.ext (Subtype.ext hab)
      have hsupp_eq : Subtype.val '' D₁.1.supp = Subtype.val '' D₂.1.supp :=
        Set.image_injective.mpr hinj_map (hsupp₁.symm.trans (hDeq ▸ hsupp₂))
      obtain ⟨d₁, hd₁⟩ := D₁.1.nonempty_supp
      have hd₁_in : d₁.1 ∈ Subtype.val '' D₂.1.supp := hsupp_eq ▸ ⟨d₁, hd₁, rfl⟩
      obtain ⟨d₂, hd₂, hdd⟩ := hd₁_in
      exact Subtype.ext (ConnectedComponent.eq_of_common_vertex hd₁ (Subtype.ext hdd ▸ hd₂))
  have hFam_disj : Disjoint
      (relSet (T : Set V) ∩ {C | Disjoint (Subtype.val '' C.supp) (Subtype.val '' K.supp)})
      (relSet (T : Set V) ∩ {C | Subtype.val '' C.supp ⊆ Subtype.val '' K.supp}) := by
    rw [Set.disjoint_left]
    rintro C ⟨_, hdisj⟩ ⟨_, hsub⟩
    obtain ⟨w, hw⟩ := C.nonempty_supp
    exact Set.disjoint_left.mp hdisj ⟨w, hw, rfl⟩ (hsub ⟨w, hw, rfl⟩)
  have hsum_rel : (relSet (S : Set V) \ {K}).ncard + Q.oddComponents.ncard ≤
      G.relOddComponents A (T : Set V) := by
    calc (relSet (S : Set V) \ {K}).ncard + Q.oddComponents.ncard
        ≤ (relSet (T : Set V) ∩
              {C | Disjoint (Subtype.val '' C.supp) (Subtype.val '' K.supp)}).ncard +
            (relSet (T : Set V) ∩
              {C | Subtype.val '' C.supp ⊆ Subtype.val '' K.supp}).ncard :=
          Nat.add_le_add hFam1 hFam2
      _ = ((relSet (T : Set V) ∩
              {C | Disjoint (Subtype.val '' C.supp) (Subtype.val '' K.supp)}) ∪
            (relSet (T : Set V) ∩
              {C | Subtype.val '' C.supp ⊆ Subtype.val '' K.supp})).ncard :=
          (Set.ncard_union_eq hFam_disj (Set.toFinite _) (Set.toFinite _)).symm
      _ ≤ (relSet (T : Set V)).ncard :=
          Set.ncard_le_ncard (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
            (Set.toFinite _)
      _ = G.relOddComponents A (T : Set V) := rfl
  have hK_mem : K ∈ relSet (S : Set V) := ⟨hKodd, hKA⟩
  have hS_diff : G.relOddComponents A (S : Set V) - 1 ≤ (relSet (S : Set V) \ {K}).ncard :=
    (Set.ncard_sdiff_singleton_of_mem hK_mem).symm.le
  refine ⟨T, hT_card, ?_⟩
  rw [← hQ_eq]
  omega

/-- **Factor-criticality at maximum relative violators**: if `S : Finset V` maximizes
`Finset.card` among `{T : Finset V | (T : Set V).ncard < G.relOddComponents A (T : Set V)}`,
then every odd connected component `K` of `G - S` whose vertices all lie in `A` is
factor-critical. -/
theorem isFactorCritical_connectedComponent_of_max_relOddComponents [Finite V]
    {G : SimpleGraph V} {A : Set V} {S : Finset V}
    (hS : (S : Set V).ncard < G.relOddComponents A (S : Set V))
    (hmax : ∀ T : Finset V, (T : Set V).ncard < G.relOddComponents A (T : Set V) →
      T.card ≤ S.card)
    {K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent}
    (hKodd : K ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents)
    (hKA : ∀ v ∈ K.supp, v.1 ∈ A) :
    K.toSimpleGraph.IsFactorCritical := by
  classical
  rw [isFactorCritical_iff]
  intro v
  by_contra hnoPM
  have hK_even : Even (Nat.card ({v}ᶜ : Set K.supp)) := by
    have h1 : Nat.card ({v}ᶜ : Set K.supp) + 1 = Nat.card K.supp := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_singleton v, Set.ncard_compl_add_ncard]
    have hK_odd : Odd (Nat.card K.supp) := by
      rw [Nat.card_coe_set_eq]
      exact hKodd
    obtain ⟨m, hm⟩ := hK_odd
    exact ⟨m, by omega⟩
  rw [SimpleGraph.tutte] at hnoPM
  push Not at hnoPM
  obtain ⟨U, hUviol⟩ := hnoPM
  have hU_ge := oddComponents_ge_add_two_of_isTutteViolator_even hK_even hUviol
  obtain ⟨T, hT_card, hT_bound⟩ := relOdd_induce_delete_bound G A hKodd hKA v U
  have hS_ncard : (S : Set V).ncard = S.card := Set.ncard_coe_finset S
  have hT_ncard : (T : Set V).ncard = T.card := Set.ncard_coe_finset T
  have hT_viol : (T : Set V).ncard < G.relOddComponents A (T : Set V) := by omega
  have hT_le := hmax T hT_viol
  omega

/-- **Factor-criticality at maximum Tutte violators**: if `S : Finset V` maximizes
`Finset.card` among `{T : Finset V | G.IsTutteViolator (T : Set V)}`, then every connected
component of `(⊤ : G.Subgraph).deleteVerts (S : Set V)` is factor-critical. -/
theorem isFactorCritical_connectedComponent_of_max_isTutteViolator [Finite V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsTutteViolator (S : Set V))
    (hmax : ∀ T : Finset V, G.IsTutteViolator (T : Set V) → T.card ≤ S.card)
    (K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent) :
    K.toSimpleGraph.IsFactorCritical := by
  classical
  let H_S := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  have hKodd : K ∈ H_S.oddComponents := by
    by_contra hnotodd
    have hKeven : Even K.supp.ncard := Nat.not_odd_iff_even.mp hnotodd
    obtain ⟨v, hvK⟩ := K.nonempty_supp
    let T : Finset V := insert v.1 S
    have hT_card : T.card = S.card + 1 := Finset.card_insert_of_notMem v.2.2
    have hST : (S : Set V) ⊆ (T : Set V) := Finset.coe_subset.mpr (Finset.subset_insert _ _)
    let H_T := ((⊤ : G.Subgraph).deleteVerts (T : Set V)).coe
    have hdisj_of_ne : ∀ C : H_S.ConnectedComponent, C ≠ K →
        Disjoint (Subtype.val '' C.supp) (T : Set V) := by
      intro C hCK
      rw [Set.disjoint_left]
      rintro x ⟨w, hwC, rfl⟩ hxT
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hxT) with hxv | hxS
      · exact hCK (ConnectedComponent.eq_of_common_vertex hwC (Subtype.ext hxv.symm ▸ hvK))
      · exact w.2.2 hxS
    have hFam1_aux := ncard_relOdd_diff_singleton_le G Set.univ hST K hdisj_of_ne
    have h_univ_S : (H_S.oddComponents ∩ {C | ∀ w ∈ C.supp, w.1 ∈ (Set.univ : Set V)}) \ {K} =
        H_S.oddComponents := by
      ext C; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ,
        implies_true, and_true, Set.mem_singleton_iff]
      exact ⟨And.left, fun hC ↦ ⟨hC, fun h ↦ hnotodd (h ▸ hC)⟩⟩
    have h_univ_T : H_T.oddComponents ∩ {C | ∀ w ∈ C.supp, w.1 ∈ (Set.univ : Set V)} =
        H_T.oddComponents := by ext C; simp
    rw [h_univ_S, h_univ_T] at hFam1_aux
    dsimp only [H_S, H_T] at hFam1_aux
    let K_del := ((⊤ : K.toSimpleGraph.Subgraph).deleteVerts ({⟨v, hvK⟩} : Set K.supp)).coe
    have hK_del_odd_total : Odd (Nat.card ((⊤ : K.toSimpleGraph.Subgraph).deleteVerts
        ({⟨v, hvK⟩} : Set K.supp)).verts) := by
      have h1 := card_deleteVerts_add_ncard K.toSimpleGraph ({⟨v, hvK⟩} : Set K.supp)
      have hcard_K : Nat.card K.supp = K.supp.ncard := Nat.card_coe_set_eq K.supp
      have h1' : Nat.card ((⊤ : K.toSimpleGraph.Subgraph).deleteVerts
          ({⟨v, hvK⟩} : Set K.supp)).verts + 1 = K.supp.ncard := by
        simpa [Set.ncard_singleton, hcard_K] using h1
      obtain ⟨m, hm⟩ := hKeven
      have hpos : 0 < K.supp.ncard := (Set.ncard_pos (Set.toFinite _)).mpr K.nonempty_supp
      exact ⟨m - 1, by omega⟩
    obtain ⟨D, hD⟩ := Set.nonempty_of_ncard_ne_zero
      (Nat.ne_of_odd_add ((odd_ncard_oddComponents _).mpr hK_del_odd_total))
    have hU_char : ∀ z : K.supp, z ∈ ({⟨v, hvK⟩} : Set K.supp) ↔ z.1.1 ∈ (T : Set V) := fun z ↦ by
      simp only [Set.mem_singleton_iff, Finset.mem_coe, T, Finset.mem_insert]
      exact ⟨fun hz ↦ Or.inl (congrArg (fun q : K.supp ↦ q.1.1) hz), by
        rintro (hz | hzS)
        · exact Subtype.ext (Subtype.ext hz)
        · exact (z.1.2.2 hzS).elim⟩
    obtain ⟨D', hDsupp⟩ := exists_component_of_induce_deleteVerts hST K hU_char D
    have hD'_odd : D' ∈ H_T.oddComponents := by
      have hinj_map : Function.Injective (fun z : K.supp ↦ z.1.1) :=
        fun a b hab ↦ Subtype.ext (Subtype.ext hab)
      have hncard : D'.supp.ncard = D.supp.ncard := by
        rw [← Set.ncard_image_of_injective D'.supp Subtype.val_injective, hDsupp,
          Set.ncard_image_of_injective _ hinj_map,
          Set.ncard_image_of_injective D.supp Subtype.val_injective]
      exact show Odd D'.supp.ncard from hncard ▸ hD
    have hD'_not_fam1 : D' ∉ H_T.oddComponents ∩
        {C | Disjoint (Subtype.val '' C.supp) (Subtype.val '' K.supp)} := by
      rintro ⟨_, hdisj⟩
      obtain ⟨w, hw⟩ := D'.nonempty_supp
      have hw_in : w.1 ∈ (fun z : K.supp ↦ z.1.1) '' (Subtype.val '' D.supp) :=
        hDsupp ▸ ⟨w, hw, rfl⟩
      obtain ⟨z, _, hzw⟩ := hw_in
      exact Set.disjoint_left.mp hdisj ⟨w, hw, rfl⟩ ⟨z.1, z.2, hzw⟩
    have hT_odd_ge : H_S.oddComponents.ncard + 1 ≤ H_T.oddComponents.ncard := by
      have hsub : insert D' (H_T.oddComponents ∩
          {C | Disjoint (Subtype.val '' C.supp) (Subtype.val '' K.supp)}) ⊆ H_T.oddComponents :=
        Set.insert_subset hD'_odd Set.inter_subset_left
      have h1 := Set.ncard_insert_of_notMem hD'_not_fam1 (Set.toFinite _)
      have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
      dsimp only [H_S, H_T] at h1 h2 ⊢
      omega
    have hT_viol : G.IsTutteViolator (T : Set V) := by
      rw [IsTutteViolator] at hS ⊢
      have hS_nc : (S : Set V).ncard = S.card := Set.ncard_coe_finset S
      have hT_nc : (T : Set V).ncard = T.card := Set.ncard_coe_finset T
      dsimp only [H_S, H_T] at hT_odd_ge
      omega
    have hle := hmax T hT_viol
    omega
  have hS_rel : (S : Set V).ncard < G.relOddComponents Set.univ (S : Set V) := by
    rw [IsTutteViolator] at hS
    simpa [relOddComponents_univ] using hS
  have hmax_rel : ∀ T : Finset V,
      (T : Set V).ncard < G.relOddComponents Set.univ (T : Set V) → T.card ≤ S.card := by
    intro T hT; rw [relOddComponents_univ] at hT; exact hmax T hT
  exact isFactorCritical_connectedComponent_of_max_relOddComponents hS_rel hmax_rel hKodd
    (fun _ _ ↦ Set.mem_univ _)

end FactorCriticalViolators

/-! ### 6. Concrete Matching and Factor-Criticality Witnesses -/

section Witnesses

private lemma card_oddComponents_top_fin {V : Type*} [Fintype V] [Nonempty V]
    (hodd : Odd (Fintype.card V)) :
    ((⊤ : (⊤ : SimpleGraph V).Subgraph).deleteVerts (∅ : Set V)).coe.oddComponents.ncard = 1 := by
  let H := ((⊤ : (⊤ : SimpleGraph V).Subgraph).deleteVerts (∅ : Set V)).coe
  let e := deleteVertsEmptyIso (⊤ : SimpleGraph V)
  have hconn : H.Connected := e.connected_iff.mpr connected_top
  have heq_univ : H.oddComponents = Set.univ := by
    ext C
    simp only [oddComponents, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hsupp : C.supp = Set.univ := by
      ext x
      rw [ConnectedComponent.mem_supp_iff]
      simp only [Set.mem_univ, iff_true]
      exact (ConnectedComponent.sound (hconn x C.nonempty_supp.some)).trans
        ((ConnectedComponent.mem_supp_iff C _).mp C.nonempty_supp.some_mem)
    rw [hsupp, Set.ncard_univ, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    exact hodd
  rw [heq_univ, Set.ncard_univ]
  exact card_connectedComponent_eq_one_iff.mpr hconn

private lemma isMatchingSet_pair_top_fin (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).IsMatchingSet
      ({s((0 : Fin n), 1), s(2, 3)} : Set (Sym2 (Fin n))) := by
  rw [isMatchingSet_iff]
  have hv0 : (0 : Fin n).val = 0 := rfl
  have hv1 : (1 : Fin n).val = 1 := by
    change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  have hv2 : (2 : Fin n).val = 2 := by
    change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
  have hv3 : (3 : Fin n).val = 3 := by
    change 3 % n = 3; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by
    intro e he
    rcases he with rfl | rfl <;>
      · simp only [mem_edgeSet, top_adj, ne_eq, Fin.ext_iff]
        omega, ?_⟩
  intro e₁ he₁ e₂ he₂ hne
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
  · exact hne rfl
  · simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
      · have hval := congrArg Fin.val h; omega
  · simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
      · have hval := congrArg Fin.val h; omega
  · exact hne rfl

private lemma oddComponents_top_fin3_singleton (a : Fin 3) :
    ((⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph).deleteVerts ({a} : Set (Fin 3))).coe.oddComponents =
      ∅ := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  let H_a := ((⊤ : K3.Subgraph).deleteVerts ({a} : Set (Fin 3))).coe
  have h2_verts : Nat.card ((⊤ : K3.Subgraph).deleteVerts ({a} : Set (Fin 3))).verts = 2 := by
    have hsum := card_deleteVerts_add_ncard K3 ({a} : Set (Fin 3))
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton] at hsum
    omega
  have hne : Nonempty ((⊤ : K3.Subgraph).deleteVerts ({a} : Set (Fin 3))).verts :=
    (Nat.card_pos_iff.mp (by rw [h2_verts]; decide)).1
  have hconn : H_a.Connected := Connected.mk fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl _
    · exact (deleteVerts_coe_adj_mk (fun h ↦ hxy (Subtype.ext h))).reachable
  ext C
  simp only [oddComponents, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    Nat.not_odd_iff_even]
  have hsupp : C.supp = Set.univ := by
    ext x
    rw [ConnectedComponent.mem_supp_iff]
    simp only [Set.mem_univ, iff_true]
    exact (ConnectedComponent.sound (hconn x C.nonempty_supp.some)).trans
      ((ConnectedComponent.mem_supp_iff C _).mp C.nonempty_supp.some_mem)
  rw [hsupp, Set.ncard_univ]
  change Even (Nat.card ((⊤ : K3.Subgraph).deleteVerts ({a} : Set (Fin 3))).verts)
  rw [h2_verts]
  exact ⟨1, rfl⟩

/-- Concrete matching-number witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`): `maxMatchingSize = 1`. -/
theorem maxMatchingSize_top_fin_three : (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = 1 := by
  refine le_antisymm ?_ ?_
  · have hle := two_mul_maxMatchingSize_le_card (⊤ : SimpleGraph (Fin 3))
    simp only [Fintype.card_fin] at hle; omega
  · exact le_maxMatchingSize_of_hasMatchingOfSize ⟨{s((0 : Fin 3), 1)}, by simp, rfl⟩

/-- Concrete matching-number witness on `K₄` (`⊤ : SimpleGraph (Fin 4)`): `maxMatchingSize = 2`. -/
theorem maxMatchingSize_top_fin_four : (⊤ : SimpleGraph (Fin 4)).maxMatchingSize = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := two_mul_maxMatchingSize_le_card (⊤ : SimpleGraph (Fin 4))
    simp only [Fintype.card_fin] at hle; omega
  · exact le_maxMatchingSize_of_hasMatchingOfSize
      ⟨{s((0 : Fin 4), 1), s(2, 3)}, by simpa using isMatchingSet_pair_top_fin 4 (by omega),
       Finset.card_pair (by decide)⟩

/-- Concrete matching-number witness on `K₅` (`⊤ : SimpleGraph (Fin 5)`): `maxMatchingSize = 2`. -/
theorem maxMatchingSize_top_fin_five : (⊤ : SimpleGraph (Fin 5)).maxMatchingSize = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := two_mul_maxMatchingSize_le_card (⊤ : SimpleGraph (Fin 5))
    simp only [Fintype.card_fin] at hle; omega
  · exact le_maxMatchingSize_of_hasMatchingOfSize
      ⟨{s((0 : Fin 5), 1), s(2, 3)}, by simpa using isMatchingSet_pair_top_fin 5 (by omega),
       Finset.card_pair (by decide)⟩

/-- Regularity and matching-number witness for `K₄` (`3`-regular with `α'(K₄) = 2`) and `K₅`
(`4`-regular with `α'(K₅) = 2`). -/
theorem isRegularOfDegree_top_fin_four_five :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (⊤ : SimpleGraph (Fin 4)).maxMatchingSize = 2 ∧
      (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 ∧
      (⊤ : SimpleGraph (Fin 5)).maxMatchingSize = 2 :=
  ⟨fun v ↦ by simp, maxMatchingSize_top_fin_four,
   fun v ↦ by simp, maxMatchingSize_top_fin_five⟩

/-- Tutte–Berge witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`): `S = ∅` achieves equality
`2 * α'(K₃) + o(K₃ - ∅) = 3 + 0`, and `∅` is the unique (hence maximum-cardinality) Tutte
violator of `K₃`. -/
theorem tutteBerge_witness_top_fin_three :
    let K3 : SimpleGraph (Fin 3) := ⊤
    2 * K3.maxMatchingSize +
        ((⊤ : K3.Subgraph).deleteVerts (∅ : Set (Fin 3))).coe.oddComponents.ncard =
      Fintype.card (Fin 3) + (∅ : Finset (Fin 3)).card ∧
    K3.IsTutteViolator (∅ : Set (Fin 3)) ∧
    ∀ T : Finset (Fin 3), K3.IsTutteViolator (T : Set (Fin 3)) →
      T.card ≤ (∅ : Finset (Fin 3)).card := by
  intro K3
  have hodd1 : ((⊤ : K3.Subgraph).deleteVerts (∅ : Set (Fin 3))).coe.oddComponents.ncard = 1 :=
    card_oddComponents_top_fin (by decide : Odd (Fintype.card (Fin 3)))
  refine ⟨by rw [maxMatchingSize_top_fin_three, hodd1]; simp,
    by rw [IsTutteViolator, hodd1]; simp, fun T hT ↦ ?_⟩
  rw [IsTutteViolator] at hT
  have h1 := card_oddComponents_le_card_verts ((⊤ : K3.Subgraph).deleteVerts (T : Set (Fin 3))).coe
  have h2 := card_deleteVerts_add_ncard K3 (T : Set (Fin 3))
  have hT_nc : (T : Set (Fin 3)).ncard = T.card := Set.ncard_coe_finset T
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  have hT_le1 : T.card ≤ 1 := by omega
  by_cases hT0 : T.card = 0
  · exact hT0.le
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
    rw [Finset.coe_singleton, oddComponents_top_fin3_singleton a, Set.ncard_empty] at hT
    omega

/-- Factor-criticality witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`): at the maximum Tutte
violator `S = ∅`, every connected component of `K₃ - ∅` is factor-critical (and in fact there is
a single component of cardinality `3`, isomorphic to `K₃`). -/
theorem factorCritical_components_witness_top_fin_three :
    let K3 : SimpleGraph (Fin 3) := ⊤
    (∀ K : ((⊤ : K3.Subgraph).deleteVerts (∅ : Set (Fin 3))).coe.ConnectedComponent,
      K.toSimpleGraph.IsFactorCritical) ∧
    (∀ K : ((⊤ : K3.Subgraph).deleteVerts (∅ : Set (Fin 3))).coe.ConnectedComponent,
      Nat.card K.supp = 3) := by
  intro K3
  obtain ⟨_, hviol, hmax⟩ := tutteBerge_witness_top_fin_three
  have hviol' : K3.IsTutteViolator ((∅ : Finset (Fin 3)) : Set (Fin 3)) := by
    simpa only [Finset.coe_empty] using hviol
  have hfc : ∀ (S₀ : Set (Fin 3)), S₀ = (∅ : Finset (Fin 3)) →
      ∀ K : ((⊤ : K3.Subgraph).deleteVerts S₀).coe.ConnectedComponent,
        K.toSimpleGraph.IsFactorCritical := by
    rintro _ rfl K
    exact isFactorCritical_connectedComponent_of_max_isTutteViolator hviol' hmax K
  refine ⟨hfc (∅ : Set (Fin 3)) Finset.coe_empty.symm, fun K ↦ ?_⟩
  let e := deleteVertsEmptyIso K3
  have hconn := e.connected_iff.mpr (connected_top : K3.Connected)
  have hsupp : K.supp = Set.univ := by
    ext x
    rw [ConnectedComponent.mem_supp_iff]
    simp only [Set.mem_univ, iff_true]
    exact (ConnectedComponent.sound (hconn x K.nonempty_supp.some)).trans
      ((ConnectedComponent.mem_supp_iff K _).mp K.nonempty_supp.some_mem)
  rw [hsupp, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_congr e.toEquiv]
  simp

/-- Positive and negative `relOddComponents` / relative saturation witnesses on `K₃` (`Fin 3`):
with `A = {0, 1}`, every `S : Set (Fin 3)` satisfies `K3.relOddComponents A S ≤ S.ncard` (giving
a matching saturating `{0, 1}`), whereas for `A = Set.univ`, `S = ∅` violates the inequality. -/
theorem relOddComponents_witness_fin_three :
    let K3 : SimpleGraph (Fin 3) := ⊤
    let A : Set (Fin 3) := {0, 1}
    (∀ S : Set (Fin 3), K3.relOddComponents A S ≤ S.ncard) ∧
    (∃ M : K3.Subgraph, M.IsMatching ∧ A ⊆ M.verts) ∧
    (0 : ℕ) < K3.relOddComponents Set.univ ∅ := by
  intro K3 A
  have hsat : ∀ S : Set (Fin 3), K3.relOddComponents A S ≤ S.ncard := by
    intro S
    by_cases hS0 : S.ncard = 0
    · obtain rfl := (Set.ncard_eq_zero (Set.toFinite S)).mp hS0
      have h0 : K3.relOddComponents A ∅ = 0 := by
        rw [relOddComponents_def]
        have hem : (((⊤ : K3.Subgraph).deleteVerts (∅ : Set (Fin 3))).coe.oddComponents ∩
            {K | ∀ v ∈ K.supp, v.1 ∈ A}) = ∅ := by
          ext K
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and, not_forall]
          intro _
          have hconn := (deleteVertsEmptyIso K3).connected_iff.mpr (connected_top : K3.Connected)
          let v2 : ((⊤ : K3.Subgraph).deleteVerts (∅ : Set (Fin 3))).verts :=
            ⟨2, trivial, Set.notMem_empty 2⟩
          refine ⟨v2, (ConnectedComponent.mem_supp_iff K v2).mpr
            ((ConnectedComponent.sound (hconn v2 K.nonempty_supp.some)).trans
              ((ConnectedComponent.mem_supp_iff K _).mp K.nonempty_supp.some_mem)), ?_⟩
          simp [A, v2]
        rw [hem, Set.ncard_empty]
      omega
    · have hS_pos : 1 ≤ S.ncard := Nat.pos_of_ne_zero hS0
      by_cases hS1 : S.ncard = 1
      · obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hS1
        have hle := relOddComponents_le_oddComponents K3 A {a}
        rw [oddComponents_top_fin3_singleton a, Set.ncard_empty] at hle
        omega
      · have hS_ge2 : 2 ≤ S.ncard := by omega
        have h1 := (relOddComponents_le_oddComponents K3 A S).trans
          (card_oddComponents_le_card_verts ((⊤ : K3.Subgraph).deleteVerts S).coe)
        have h2 := card_deleteVerts_add_ncard K3 S
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
        omega
  refine ⟨hsat, exists_isMatching_saturating_of_relOddComponents_le hsat, ?_⟩
  rw [relOddComponents_univ]
  have h1 : ((⊤ : K3.Subgraph).deleteVerts (∅ : Set (Fin 3))).coe.oddComponents.ncard = 1 :=
    card_oddComponents_top_fin (by decide : Odd (Fintype.card (Fin 3)))
  omega

end Witnesses

end SimpleGraph
