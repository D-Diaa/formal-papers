module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.Domination.Independent
public import PaperLib.Combinatorics.Domination.MultiDomination
public import PaperLib.Combinatorics.Domination.PerfectDomination
public import PaperLib.Combinatorics.SimpleGraph.Irredundance.Basic
public import PaperLib.Combinatorics.TotalDomination.Basic
public import PaperLib.Combinatorics.SimpleGraph.TupleDomination

/-!
# Support Vertices, External Private Neighborhoods, and $k = 2$ Multiple Domination

Foundational API extending `SimpleGraph.IsSupportVertex`,
`PaperLib.SimpleGraph.extPrivateNeighborSet`, `PaperLib.SimpleGraph.IsTupleDominatingSet` /
`PaperLib.SimpleGraph.tupleDominationNumber` (at $k = 2$, double domination of Harary and Haynes,
1996, 2000), and `SimpleGraph.IsMultiDominatingSet` / `SimpleGraph.multiDominationNumber` (at
$k = 2$, $2$-domination of Fink and Jacobson, 1985) on canonical `Mathlib` `SimpleGraph` carriers
under standard Lean axioms.

## Main declarations

- **Support vertex sets and minimum-degree consequences**: `SimpleGraph.supportVertexSet`,
  `SimpleGraph.supportVertexFinset`, `SimpleGraph.supportVertexFinset_card_le_leafFinset_card`,
  `SimpleGraph.leafFinset_eq_empty_of_two_le_minDegree`,
  `SimpleGraph.supportVertexFinset_eq_empty_of_two_le_minDegree`,
  `SimpleGraph.hasNoIsolatedVertices_of_two_le_minDegree`,
  `SimpleGraph.three_le_card_of_two_le_minDegree`.
- **External private neighborhoods of maximum independent sets**:
  `SimpleGraph.extPrivateNeighborSet_anti`,
  `SimpleGraph.isClique_extPrivateNeighborSet_of_card_eq_indepNum`.
- **Double domination ($k = 2$ tuple domination)**:
  `SimpleGraph.isTupleDominatingSet_two_iff_adj_and_encard`,
  `SimpleGraph.isTupleDominatingSet_two_coe_iff_adj_and_card`,
  `SimpleGraph.isTupleDominatingSet_two_univ_iff`,
  `SimpleGraph.IsTupleDominatingSet.isTotalDominatingSet_of_two_le`,
  `SimpleGraph.IsTupleDominatingSet.hasNoIsolatedVertices_of_two_le`,
  `SimpleGraph.HasNoIsolatedVertices.exists_isTupleDominatingSet_two_card_eq`,
  `SimpleGraph.HasNoIsolatedVertices.totalDominationNumber_le_tupleDominationNumber_two`,
  `SimpleGraph.HasNoIsolatedVertices.dominationNumber_le_tupleDominationNumber_two`,
  `SimpleGraph.HasNoIsolatedVertices.two_le_tupleDominationNumber_two_of_nonempty`,
  `SimpleGraph.tupleDominationNumber_two_le_card_sub_one_of_two_le_minDegree`.
- **$2$-domination ($k = 2$ multi-domination)**:
  `SimpleGraph.isMultiDominatingSet_two_coe_iff_card`,
  `SimpleGraph.leafSet_subset_of_isMultiDominatingSet`,
  `SimpleGraph.dominationNumber_le_multiDominationNumber`,
  `SimpleGraph.HasNoIsolatedVertices.multiDominationNumber_two_le_tupleDominationNumber_two`.
- **Star-graph evaluations**:
  `SimpleGraph.multiDominationNumber_two_starGraph`,
  `SimpleGraph.tupleDominationNumber_two_starGraph`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Support Vertex Set and Minimum-Degree Consequences -/

section SupportVertices

variable {V W : Type*}

/-- The set of all support vertices (vertices adjacent to at least one leaf) of `G`. -/
def supportVertexSet (G : SimpleGraph V) : Set V := {v | G.IsSupportVertex v}

lemma supportVertexSet_def (G : SimpleGraph V) :
    G.supportVertexSet = {v | G.IsSupportVertex v} := by rfl

@[simp, grind =]
lemma mem_supportVertexSet {G : SimpleGraph V} {v : V} :
    v ∈ G.supportVertexSet ↔ G.IsSupportVertex v := Iff.rfl

/-- Graph isomorphisms map `supportVertexSet` onto `supportVertexSet`. -/
theorem Iso.image_supportVertexSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    e '' G.supportVertexSet = H.supportVertexSet := Set.ext fun w ↦
  ⟨by rintro ⟨v, hv, rfl⟩; exact (e.isSupportVertex_iff v).mp hv, fun hw ↦
    ⟨e.symm w, (e.isSupportVertex_iff (e.symm w)).mpr (by simpa using hw), e.apply_symm_apply w⟩⟩

/-- On a finite vertex type, the `Finset` of all support vertices of `G`. -/
noncomputable def supportVertexFinset [Fintype V] (G : SimpleGraph V) : Finset V :=
  G.supportVertexSet.toFinite.toFinset

lemma supportVertexFinset_def [Fintype V] (G : SimpleGraph V) :
    G.supportVertexFinset = G.supportVertexSet.toFinite.toFinset := by rfl

@[simp]
lemma coe_supportVertexFinset [Fintype V] (G : SimpleGraph V) :
    (G.supportVertexFinset : Set V) = G.supportVertexSet :=
  Set.Finite.coe_toFinset _

@[simp, grind =]
lemma mem_supportVertexFinset [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ G.supportVertexFinset ↔ G.IsSupportVertex v := by
  rw [← Finset.mem_coe, coe_supportVertexFinset, mem_supportVertexSet]

/-- The cardinality of `G.supportVertexFinset` equals `G.supportVertexSet.ncard`. -/
theorem card_supportVertexFinset_eq_ncard [Fintype V] (G : SimpleGraph V) :
    G.supportVertexFinset.card = G.supportVertexSet.ncard :=
  (Set.ncard_eq_toFinset_card G.supportVertexSet G.supportVertexSet.toFinite).symm

/-- Every finite graph has at most as many support vertices as leaves. -/
theorem supportVertexFinset_card_le_leafFinset_card [Fintype V] (G : SimpleGraph V) :
    G.supportVertexFinset.card ≤ G.leafFinset.card := by
  classical
  let f : V → V := fun v ↦
    if G.IsLeaf v then v
    else if h : G.IsSupportVertex v then (G.isSupportVertex_iff.mp h).choose
    else v
  refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ hfeq ↦ ?_)
  · rw [Finset.mem_coe, mem_supportVertexFinset] at hv
    rw [Finset.mem_coe, mem_leafFinset]
    by_cases hl : G.IsLeaf v
    · simp only [f, hl, ↓reduceIte]
    · simp only [f, hl, ↓reduceIte, hv, ↓reduceDIte]
      exact (G.isSupportVertex_iff.mp hv).choose_spec.2
  · rw [Finset.mem_coe, mem_supportVertexFinset] at hv₁ hv₂
    by_cases hl₁ : G.IsLeaf v₁ <;> by_cases hl₂ : G.IsLeaf v₂
    · simpa only [f, hl₁, hl₂, ↓reduceIte] using hfeq
    · have hadj₂ : G.Adj v₂ (f v₂) := by
        simp only [f, hl₂, ↓reduceIte, hv₂, ↓reduceDIte]
        exact (G.isSupportVertex_iff.mp hv₂).choose_spec.1
      have hfv₁ : f v₁ = v₁ := by simp only [f, hl₁, ↓reduceIte]
      rw [← hfeq, hfv₁] at hadj₂
      obtain ⟨u, huv₁, hu⟩ := G.isSupportVertex_iff.mp hv₁
      exact absurd (hl₁.eq_of_adj huv₁ hadj₂.symm ▸ hu) hl₂
    · have hadj₁ : G.Adj v₁ (f v₁) := by
        simp only [f, hl₁, ↓reduceIte, hv₁, ↓reduceDIte]
        exact (G.isSupportVertex_iff.mp hv₁).choose_spec.1
      have hfv₂ : f v₂ = v₂ := by simp only [f, hl₂, ↓reduceIte]
      rw [hfeq, hfv₂] at hadj₁
      obtain ⟨u, huv₂, hu⟩ := G.isSupportVertex_iff.mp hv₂
      exact absurd (hl₂.eq_of_adj huv₂ hadj₁.symm ▸ hu) hl₁
    · have hspec₁ : G.Adj v₁ (f v₁) ∧ G.IsLeaf (f v₁) := by
        simp only [f, hl₁, ↓reduceIte, hv₁, ↓reduceDIte]
        exact (G.isSupportVertex_iff.mp hv₁).choose_spec
      have hadj₂ : G.Adj v₂ (f v₂) := by
        simp only [f, hl₂, ↓reduceIte, hv₂, ↓reduceDIte]
        exact (G.isSupportVertex_iff.mp hv₂).choose_spec.1
      rw [← hfeq] at hadj₂
      exact hspec₁.2.eq_of_adj hspec₁.1.symm hadj₂.symm

/-- A finite graph of minimum degree at least `2` has no leaves. -/
theorem leafFinset_eq_empty_of_two_le_minDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) : G.leafFinset = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
  rw [mem_leafFinset, isLeaf_iff_degree_eq_one] at hv
  have hle := G.minDegree_le_degree v
  omega

/-- A finite graph of minimum degree at least `2` has no support vertices. -/
theorem supportVertexFinset_eq_empty_of_two_le_minDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) : G.supportVertexFinset = ∅ := by
  have hle := G.supportVertexFinset_card_le_leafFinset_card
  rw [G.leafFinset_eq_empty_of_two_le_minDegree hδ, Finset.card_empty, Nat.le_zero,
    Finset.card_eq_zero] at hle
  exact hle

/-- Any finite graph of minimum degree at least `2` has at least `3` vertices. -/
theorem three_le_card_of_two_le_minDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) : 3 ≤ Fintype.card V := by
  by_cases hsub : Subsingleton V
  · have hzero := G.minDegree_of_subsingleton
    omega
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨v⟩ : Nonempty V := inferInstance
    have hle := G.minDegree_le_degree v
    have hlt := G.degree_lt_card_verts v
    omega

/-- A finite graph of minimum degree at least `2` has no isolated vertices. -/
theorem hasNoIsolatedVertices_of_two_le_minDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) : G.HasNoIsolatedVertices := by
  have : Nonempty V :=
    Fintype.card_pos_iff.mp (by have := three_le_card_of_two_le_minDegree hδ; omega)
  exact (hasNoIsolatedVertices_iff_one_le_minDegree G).mpr (by omega)

end SupportVertices

/-! ### 2. External Private Neighborhoods of Maximum Independent Sets -/

section ExternalPrivateNeighborhood

variable {V : Type*}

/-- Enlarging `S` to `T` shrinks the external private neighborhood of any `u : V`. -/
lemma extPrivateNeighborSet_anti {G : SimpleGraph V} {S T : Set V} (u : V) (hST : S ⊆ T) :
    extPrivateNeighborSet G u T ⊆ extPrivateNeighborSet G u S := fun w hw ↦ by
  rw [mem_extPrivateNeighborSet] at hw ⊢
  exact ⟨fun hwS ↦ hw.1 (hST hwS), hw.2.1, fun x hxS hxu ↦ hw.2.2 x (hST hxS) hxu⟩

/-- For any maximum independent set `S` (`S.card = G.indepNum`) and any `u ∈ S`, the external
private neighborhood of `u` with respect to `S` is a clique in `G`. -/
theorem isClique_extPrivateNeighborSet_of_card_eq_indepNum [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) (hcard : S.card = G.indepNum) {u : V}
    (hu : u ∈ S) : G.IsClique (extPrivateNeighborSet G u (S : Set V)) := by
  classical
  have := Fintype.ofFinite V
  intro v₁ hv₁ v₂ hv₂ hne
  by_contra hnotadj
  rw [mem_extPrivateNeighborSet] at hv₁ hv₂
  let S' : Finset V := insert v₁ (insert v₂ (S.erase u))
  have hS' : G.IsIndepSet (S' : Set V) := by
    intro x hx y hy hxy hadj
    simp only [S', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
      Set.mem_sdiff_singleton] at hx hy
    rcases hx with rfl | rfl | ⟨hxS, hxu⟩ <;> rcases hy with rfl | rfl | ⟨hyS, hyu⟩
    · exact hxy rfl
    · exact hnotadj hadj
    · exact hv₁.2.2 y (Finset.mem_coe.mpr hyS) hyu hadj.symm
    · exact hnotadj hadj.symm
    · exact hxy rfl
    · exact hv₂.2.2 y (Finset.mem_coe.mpr hyS) hyu hadj.symm
    · exact hv₁.2.2 x (Finset.mem_coe.mpr hxS) hxu hadj
    · exact hv₂.2.2 x (Finset.mem_coe.mpr hxS) hxu hadj
    · exact hS hxS hyS hxy hadj
  have hv₂_notMem : v₂ ∉ S.erase u :=
    fun hm ↦ hv₂.1 (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hm))
  have hv₁_notMem : v₁ ∉ insert v₂ (S.erase u) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hne, fun hm ↦ hv₁.1 (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hm))⟩
  have hcard' : S'.card = G.indepNum + 1 := by
    rw [Finset.card_insert_of_notMem hv₁_notMem, Finset.card_insert_of_notMem hv₂_notMem,
      ← hcard, ← Finset.card_erase_add_one hu]
  have hle := hS'.card_le_indepNum
  omega

end ExternalPrivateNeighborhood

/-! ### 3. Double Domination ($k = 2$ Tuple Domination) -/

section DoubleDomination

variable {V : Type*}

/-- Neighborhood split characterization of double domination (`IsTupleDominatingSet 2`): `D`
double-dominates `G` iff every vertex inside `D` has a neighbor in `D` and every vertex outside
`D` has at least `2` neighbors in `D`. -/
theorem isTupleDominatingSet_two_iff_adj_and_encard (G : SimpleGraph V) (D : Set V) :
    IsTupleDominatingSet G 2 D ↔
      (∀ v ∈ D, ∃ u ∈ D, G.Adj v u) ∧ ∀ v ∉ D, (2 : ℕ∞) ≤ (D ∩ G.neighborSet v).encard := by
  rw [isTupleDominatingSet_iff_isMultiDominatingSet G 2 D, G.isMultiDominatingSet_iff, and_comm]
  simp only [Nat.reduceSubDiff, Nat.cast_one, Set.one_le_encard_iff_nonempty, Set.Nonempty,
    Set.mem_inter_iff, mem_neighborSet, Set.inter_comm]
  exact and_congr (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by tauto) Iff.rfl

/-- Finite-neighborhood finset form of `isTupleDominatingSet_two_iff_adj_and_encard`. -/
theorem isTupleDominatingSet_two_coe_iff_adj_and_card [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) [∀ v, Fintype (G.neighborSet v)] :
    IsTupleDominatingSet G 2 (D : Set V) ↔
      (∀ v ∈ D, ∃ u ∈ D, G.Adj v u) ∧ ∀ v ∉ D, 2 ≤ (D ∩ G.neighborFinset v).card := by
  rw [isTupleDominatingSet_two_iff_adj_and_encard]
  refine and_congr Iff.rfl (forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_)
  have hcoe : ((D ∩ G.neighborFinset v : Finset V) : Set V) = (D : Set V) ∩ G.neighborSet v := by
    rw [Finset.coe_inter, coe_neighborFinset]
  rw [← hcoe, Set.encard_coe_eq_coe_finsetCard]
  norm_cast

@[simp]
theorem isTupleDominatingSet_two_univ_iff (G : SimpleGraph V) :
    IsTupleDominatingSet G 2 Set.univ ↔ G.HasNoIsolatedVertices := by
  simp [isTupleDominatingSet_two_iff_adj_and_encard, hasNoIsolatedVertices_iff]

/-- Every $k$-tuple dominating set with $k \ge 2$ is a total dominating set. -/
lemma IsTupleDominatingSet.isTotalDominatingSet_of_two_le {G : SimpleGraph V} {k : ℕ}
    {D : Set V} (hD : IsTupleDominatingSet G k D) (hk : 2 ≤ k) :
    IsTotalDominatingSet G D := by
  obtain ⟨hin, hout⟩ := (G.isTupleDominatingSet_two_iff_adj_and_encard D).mp (hD.anti_left hk)
  intro v
  by_cases hvD : v ∈ D
  · exact hin v hvD
  · have h1 : (1 : ℕ∞) ≤ (D ∩ G.neighborSet v).encard := le_trans (by decide) (hout v hvD)
    obtain ⟨u, huD, hadj⟩ := Set.one_le_encard_iff_nonempty.mp h1
    exact ⟨u, huD, hadj⟩

/-- Existence of a $k$-tuple dominating set with $k \ge 2$ forces `G` to have no isolated
vertices. -/
lemma IsTupleDominatingSet.hasNoIsolatedVertices_of_two_le {G : SimpleGraph V} {k : ℕ}
    {D : Set V} (hD : IsTupleDominatingSet G k D) (hk : 2 ≤ k) :
    G.HasNoIsolatedVertices :=
  (IsTupleDominatingSet.isTotalDominatingSet_of_two_le hD hk).hasNoIsolatedVertices

/-- Every finite graph without isolated vertices admits a double dominating finset achieving
`tupleDominationNumber G 2`. -/
theorem HasNoIsolatedVertices.exists_isTupleDominatingSet_two_card_eq [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    ∃ D : Finset V, IsTupleDominatingSet G 2 (D : Set V) ∧ D.card = tupleDominationNumber G 2 :=
  exists_isTupleDominatingSet_card_eq_tupleDominationNumber
    ⟨Finset.univ, by simpa [Finset.coe_univ] using hG⟩

/-- In any finite graph without isolated vertices, $\gamma_t(G) \le \gamma_{\times 2}(G)$. -/
theorem HasNoIsolatedVertices.totalDominationNumber_le_tupleDominationNumber_two [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    totalDominationNumber G ≤ tupleDominationNumber G 2 := by
  obtain ⟨D, hD, hcard⟩ := hG.exists_isTupleDominatingSet_two_card_eq
  exact hcard ▸ totalDominationNumber_le_of_isTotalDominatingSet
    (IsTupleDominatingSet.isTotalDominatingSet_of_two_le hD le_rfl)

/-- In any finite graph without isolated vertices, $\gamma(G) \le \gamma_{\times 2}(G)$. -/
theorem HasNoIsolatedVertices.dominationNumber_le_tupleDominationNumber_two [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.dominationNumber ≤ tupleDominationNumber G 2 :=
  (dominationNumber_le_totalDominationNumber hG).trans
    hG.totalDominationNumber_le_tupleDominationNumber_two

/-- In any nonempty finite graph without isolated vertices, $2 \le \gamma_{\times 2}(G)$. -/
theorem HasNoIsolatedVertices.two_le_tupleDominationNumber_two_of_nonempty [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) : 2 ≤ tupleDominationNumber G 2 :=
  (two_le_totalDominationNumber_of_nonempty hG).trans
    hG.totalDominationNumber_le_tupleDominationNumber_two

/-- In any finite graph of minimum degree at least `2`, removing any single vertex from `V` leaves
a double dominating set, so $\gamma_{\times 2}(G) \le |V(G)| - 1$. -/
theorem tupleDominationNumber_two_le_card_sub_one_of_two_le_minDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) :
    tupleDominationNumber G 2 ≤ Fintype.card V - 1 := by
  classical
  have hcard3 := three_le_card_of_two_le_minDegree hδ
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := ‹Nonempty V›
  let D : Finset V := Finset.univ.erase x
  have hD : IsTupleDominatingSet G 2 (D : Set V) := by
    rw [isTupleDominatingSet_coe_iff_closedNeighborFinset]
    intro v
    have hinter : G.closedNeighborFinset v ∩ D = (G.closedNeighborFinset v).erase x := by
      ext w
      simp [D, Finset.mem_erase, and_comm]
    have hclosed : G.closedNeighborFinset v = insert v (G.neighborFinset v) :=
      G.closedNeighborFinset_def v
    have hc : G.degree v + 1 = (G.closedNeighborFinset v).card := by
      rw [hclosed, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
        card_neighborFinset_eq_degree]
    have hdeg := G.minDegree_le_degree v
    have herase := Finset.pred_card_le_card_erase (s := G.closedNeighborFinset v) (a := x)
    rw [hinter]
    omega
  exact (tupleDominationNumber_le_of_isTupleDominatingSet hD).trans_eq
    (Finset.card_erase_of_mem (Finset.mem_univ x) |>.trans (by simp))

end DoubleDomination

/-! ### 4. $2$-Domination ($k = 2$ Multi-Domination) -/

section TwoDomination

variable {V : Type*}

/-- Finite-neighborhood finset characterization of $2$-domination (`IsMultiDominatingSet 2`). -/
theorem isMultiDominatingSet_two_coe_iff_card [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) [∀ v, Fintype (G.neighborSet v)] :
    G.IsMultiDominatingSet 2 (D : Set V) ↔ ∀ v ∉ D, 2 ≤ (D ∩ G.neighborFinset v).card := by
  rw [isMultiDominatingSet_iff]
  refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  have hcoe : ((D ∩ G.neighborFinset v : Finset V) : Set V) = G.neighborSet v ∩ (D : Set V) := by
    rw [Finset.coe_inter, coe_neighborFinset, Set.inter_comm]
  rw [← hcoe, Set.encard_coe_eq_coe_finsetCard]
  norm_cast

/-- Every leaf of `G` belongs to every $k$-dominating set of `G` for $k \ge 2$
(Fink and Jacobson, 1985). -/
theorem leafSet_subset_of_isMultiDominatingSet {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hk : 2 ≤ k) (hD : G.IsMultiDominatingSet k D) : G.leafSet ⊆ D := fun v hv ↦ by
  by_contra hvD
  have hsub : (G.neighborSet v ∩ D).Subsingleton :=
    hv.subsingleton_neighborSet.anti Set.inter_subset_left
  have hle : (G.neighborSet v ∩ D).encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr hsub
  have hk_le : (k : ℕ∞) ≤ 1 := (hD v hvD).trans hle
  have h2_le : (2 : ℕ∞) ≤ 1 := le_trans (by exact_mod_cast hk) hk_le
  exact absurd h2_le (by decide)

/-- The domination number never exceeds the $k$-domination number for $k \ge 1$:
$\gamma(G) \le \gamma_k(G)$. -/
theorem dominationNumber_le_multiDominationNumber [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) : G.dominationNumber ≤ G.multiDominationNumber k := by
  rw [← G.multiDominationNumber_one]
  exact G.multiDominationNumber_mono_right hk

/-- In any finite graph without isolated vertices, $\gamma_2(G) \le \gamma_{\times 2}(G)$. -/
theorem HasNoIsolatedVertices.multiDominationNumber_two_le_tupleDominationNumber_two [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.multiDominationNumber 2 ≤ tupleDominationNumber G 2 := by
  obtain ⟨D, hD, hcard⟩ := hG.exists_isTupleDominatingSet_two_card_eq
  exact hcard ▸ G.multiDominationNumber_le_of_isMultiDominatingSet hD.isMultiDominatingSet

end TwoDomination

/-! ### 5. Exact Evaluations on Star Graphs -/

section Benchmarks

variable {V : Type*}

/-- On a star graph `starGraph r` with at least `3` vertices, the $2$-domination number equals
`Fintype.card V - 1` (achieved by the set of leaves `V \ {r}`; on $K_2$ with `2` vertices,
$\gamma_2(K_2) = 2$). -/
theorem multiDominationNumber_two_starGraph [Fintype V] (r : V) (hcard : 3 ≤ Fintype.card V) :
    (starGraph r).multiDominationNumber 2 = Fintype.card V - 1 := by
  classical
  refine le_antisymm ?_ ?_
  · let D : Finset V := Finset.univ.erase r
    have hD : (starGraph r).IsMultiDominatingSet 2 (D : Set V) := by
      rw [isMultiDominatingSet_iff]
      intro v hvD
      have hvr : v = r := by
        by_contra hne
        exact hvD (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩))
      subst hvr
      have heq : (starGraph v).neighborSet v ∩ (D : Set V) = (D : Set V) := by
        ext w
        simp only [D, Finset.coe_erase, Finset.coe_univ, Set.mem_inter_iff, mem_neighborSet,
          starGraph_adj_center_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Ne.symm h, h⟩⟩
      rw [heq, Set.encard_coe_eq_coe_finsetCard]
      have hDc : D.card = Fintype.card V - 1 := by
        simp [D, Finset.card_erase_of_mem]
      rw [hDc]
      exact_mod_cast (by omega : 2 ≤ Fintype.card V - 1)
    exact ((starGraph r).multiDominationNumber_le_of_isMultiDominatingSet hD).trans_eq
      (by simp [D, Finset.card_erase_of_mem])
  · obtain ⟨D, hD, hDc⟩ := (starGraph r).exists_isMultiDominatingSet_card_eq_multiDominationNumber 2
    rw [← hDc]
    have hsub : Finset.univ.erase r ⊆ D := by
      intro v hv
      have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
      have hleaf : (starGraph r).IsLeaf v := ⟨r, starGraph_center_adj' hvr.symm, fun w hvw ↦ by
        rcases (starGraph_adj.mp hvw).2 with h | h
        · exact absurd h hvr
        · exact h⟩
      exact leafSet_subset_of_isMultiDominatingSet le_rfl hD hleaf
    exact (Finset.card_le_card hsub).trans_eq' (by simp [Finset.card_erase_of_mem])

/-- On any nontrivial star graph `starGraph r` ($|V| \ge 2$), every closed leaf neighborhood has
size `2`, forcing the entire vertex set into any double dominating set:
$\gamma_{\times 2}(K_{1, m}) = |V|$. -/
theorem tupleDominationNumber_two_starGraph [Fintype V] [Nontrivial V] (r : V) :
    tupleDominationNumber (starGraph r) 2 = Fintype.card V := by
  classical
  refine le_antisymm (tupleDominationNumber_le_card (starGraph r) 2) ?_
  obtain ⟨D, hD, hDc⟩ :=
    HasNoIsolatedVertices.exists_isTupleDominatingSet_two_card_eq
      (PaperLib.SimpleGraph.HasNoIsolatedVertices.starGraph r)
  rw [← hDc]
  have hpair : ∀ v ≠ r, ({v, r} : Set V) ⊆ (D : Set V) := fun v hvr ↦ by
    have hclosed : (starGraph r).closedNeighborSet v = {v, r} := by
      ext u
      simp only [mem_closedNeighborSet, starGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.elim Or.inl fun ⟨_, hr⟩ ↦ Or.inr (hr.resolve_left hvr),
        fun h ↦ h.elim Or.inl fun hur ↦ Or.inr ⟨hur ▸ hvr, Or.inr hur⟩⟩
    have h2 : (2 : ℕ∞) ≤ ({v, r} ∩ (D : Set V)).encard :=
      hclosed ▸ (isTupleDominatingSet_iff _ _ _).mp hD v
    intro w hw
    by_contra hwD
    have hss : ({v, r} : Set V) ∩ (D : Set V) ⊆ ({v, r} : Set V) \ {w} :=
      fun z ⟨hz, hzD⟩ ↦ ⟨hz, fun hzw ↦ hwD (hzw ▸ hzD)⟩
    have hsub : (({v, r} : Set V) \ {w}).Subsingleton := by
      intro a ha b hb
      rcases hw with rfl | rfl
      · have ha' : a = r := ha.1.resolve_left ha.2
        have hb' : b = r := hb.1.resolve_left hb.2
        exact ha'.trans hb'.symm
      · have ha' : a = v := ha.1.resolve_right ha.2
        have hb' : b = v := hb.1.resolve_right hb.2
        exact ha'.trans hb'.symm
    have hle1 : (({v, r} : Set V) \ {w}).encard ≤ 1 :=
      Set.encard_le_one_iff_subsingleton.mpr hsub
    exact absurd (h2.trans ((Set.encard_le_encard hss).trans hle1)) (by decide)
  have huniv : Finset.univ ⊆ D := by
    intro v _
    by_cases hvr : v = r
    · subst hvr
      obtain ⟨w, hwr⟩ := exists_ne v
      exact hpair w hwr (Or.inr rfl)
    · exact hpair v hvr (Or.inl rfl)
  exact (Finset.card_le_card huniv).trans_eq' Finset.card_univ.symm

end Benchmarks

end SimpleGraph
