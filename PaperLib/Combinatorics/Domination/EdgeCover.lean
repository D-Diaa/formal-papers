module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.EdgeCover.Number
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber

/-!
# Edge Covers, Edge Cover Number, Gallai's Identity, and the König–Gallai Equality

Edge cover number $\rho(G)$ for simple graphs, defined as the `ℕ`-projection
`(edgeCoverNum G).toNat` of `PaperLib.SimpleGraph.edgeCoverNum`. This file establishes the
bridge between `edgeCoverNumber` and `PaperLib.SimpleGraph.edgeCoverNum`, existence and
isomorphism invariance of minimum edge covers, matching-set bridges to
`SimpleGraph.matchingNumber`, the independence lower bound $\alpha(G) \le \rho(G)$, Gallai's
identity $\alpha'(G) + \rho(G) = |V|$ on isolate-free finite simple graphs, König's matching
identity $\alpha'(G) + \alpha(G) = |V|$ on finite bipartite graphs, the König–Gallai equality
$\rho(G) = \alpha(G)$ on isolate-free finite bipartite graphs, and sharpness on $K_3$.

## Main declarations

- **Edge cover existence and edge cover number**: `SimpleGraph.exists_isEdgeCover_iff`,
  `SimpleGraph.not_isEdgeCover_bot`, `SimpleGraph.edgeCoverNumber`,
  `SimpleGraph.edgeCoverNumber_def`, `SimpleGraph.edgeCoverNumber_eq_toNat_edgeCoverNum`,
  `SimpleGraph.Iso.edgeCoverNumber_eq`, `SimpleGraph.IsEdgeCover.edgeCoverNumber_le_ncard`,
  `SimpleGraph.exists_isEdgeCover_ncard_eq_edgeCoverNumber`,
  `SimpleGraph.edgeCoverNumber_of_isEmpty`.
- **Matching-set bridges and independence lower bound**:
  `SimpleGraph.ncard_biUnion_of_isMatchingSet`, `SimpleGraph.IsMatchingSet.ncard_le_matchingNumber`,
  `SimpleGraph.exists_isMatchingSet_ncard_eq_matchingNumber`,
  `SimpleGraph.two_mul_matchingNumber_le_natCard`, `SimpleGraph.matchingNumber_of_isEmpty`,
  `SimpleGraph.IsIndepSet.ncard_le_ncard_of_isEdgeCover`,
  `SimpleGraph.indepNum_le_edgeCoverNumber`.
- **Gallai's identity**: `SimpleGraph.matchingNumber_add_edgeCoverNumber_eq_natCard`,
  `SimpleGraph.matchingNumber_add_edgeCoverNumber_eq_card`.
- **König's matching theorem and König–Gallai equality**:
  `SimpleGraph.matchingNumber_add_indepNum_le_natCard`,
  `SimpleGraph.IsBipartite.matchingNumber_add_indepNum_eq_natCard`,
  `SimpleGraph.IsBipartite.matchingNumber_add_indepNum_eq_card`,
  `SimpleGraph.IsBipartite.edgeCoverNumber_eq_indepNum`,
  `SimpleGraph.IsBipartite.exists_isEdgeCover_ncard_eq_indepNum`.
- **Non-bipartite sharpness on $K_3$**: `SimpleGraph.neighborSet_top_fin_three_nonempty`,
  `SimpleGraph.indepNum_top_fin_three_eq_one`, `SimpleGraph.matchingNumber_top_fin_three`,
  `SimpleGraph.edgeCoverNumber_top_fin_three`,
  `SimpleGraph.not_isBipartite_and_indepNum_lt_edgeCoverNumber_top_fin_three`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph (IsEdgeCover isEdgeCover_edgeSet_iff edgeCoverNum)

/-! ### 1. Edge Cover Number, Matching-Set Bridges, and Independence Lower Bound -/

section EdgeCoverAndMatching

variable {V W : Type*}

private lemma adj_of_mem_edgeSet_of_mem {G : SimpleGraph V} {e : Sym2 V} {u v : V}
    (he : e ∈ G.edgeSet) (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) : G.Adj u v := by
  induction e with | h a b =>
  have hab : G.Adj a b := G.mem_edgeSet.mp he
  simp only [Sym2.mem_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact hab
  · exact hab.symm
  · exact absurd rfl huv

/-- A simple graph `G` admits an edge cover if and only if every vertex has a nonempty
neighborhood. -/
theorem exists_isEdgeCover_iff (G : SimpleGraph V) :
    (∃ F : Set (Sym2 V), IsEdgeCover G F) ↔ ∀ v : V, (G.neighborSet v).Nonempty :=
  ⟨fun ⟨_, hFsub, hFcov⟩ ↦ (isEdgeCover_edgeSet_iff G).mp ⟨Set.Subset.rfl,
    fun v ↦ let ⟨e, he, hv⟩ := hFcov v; ⟨e, hFsub he, hv⟩⟩,
   fun h ↦ ⟨G.edgeSet, (isEdgeCover_edgeSet_iff G).mpr h⟩⟩

lemma not_isEdgeCover_bot [Nonempty V] (F : Set (Sym2 V)) :
    ¬ IsEdgeCover (⊥ : SimpleGraph V) F :=
  fun h ↦ let ⟨v⟩ := ‹Nonempty V›
    let ⟨_, hw⟩ := (⊥ : SimpleGraph V).exists_isEdgeCover_iff.mp ⟨F, h⟩ v
    hw

/-- The **edge cover number** $\rho(G)$ of a simple graph `G`: the `ℕ`-projection
`(edgeCoverNum G).toNat` of the extended-natural-number edge cover number
`PaperLib.SimpleGraph.edgeCoverNum` (returning `0` when `G` admits no finite edge cover, e.g.,
when `G` has an isolated vertex). -/
noncomputable def edgeCoverNumber (G : SimpleGraph V) : ℕ :=
  (edgeCoverNum G).toNat

/-- Universal bridge between `SimpleGraph.edgeCoverNumber` (`ℕ`) and
`PaperLib.SimpleGraph.edgeCoverNum` (`ℕ∞`): `G.edgeCoverNumber = (edgeCoverNum G).toNat` for every
simple graph `G` on an arbitrary vertex type `V` (including graphs with isolated vertices or no
finite edge cover, where both sides evaluate to `0`). -/
theorem edgeCoverNumber_eq_toNat_edgeCoverNum (G : SimpleGraph V) :
    G.edgeCoverNumber = (edgeCoverNum G).toNat := by
  unfold edgeCoverNumber; rfl

lemma edgeCoverNumber_def (G : SimpleGraph V) :
    G.edgeCoverNumber =
      sInf {k : ℕ | ∃ F : Set (Sym2 V), F.Finite ∧ IsEdgeCover G F ∧ F.ncard = k} := by
  rw [edgeCoverNumber_eq_toNat_edgeCoverNum]
  by_cases hex : ∃ F : Set (Sym2 V), F.Finite ∧ IsEdgeCover G F
  · obtain ⟨F₀, hF₀fin, hF₀cov⟩ := hex
    have hne_top : edgeCoverNum G ≠ ⊤ :=
      ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hF₀fin) hF₀cov.edgeCoverNum_le
    obtain ⟨F, hFenc, hFcov⟩ := PaperLib.SimpleGraph.edgeCoverNum_exists ⟨F₀, hF₀cov⟩
    have hFfin : F.Finite := Set.encard_ne_top_iff.mp (hFenc.symm ▸ hne_top)
    have hFncard : F.ncard = (edgeCoverNum G).toNat := by
      rw [← hFenc, ← hFfin.cast_ncard_eq, ENat.toNat_natCast]
    refine le_antisymm ?_ (Nat.sInf_le ⟨F, hFfin, hFcov, hFncard⟩)
    refine le_csInf ⟨F.ncard, F, hFfin, hFcov, rfl⟩ ?_
    rintro k ⟨F', hF'fin, hF'cov, rfl⟩
    have hle := hF'cov.edgeCoverNum_le
    rw [← hF'fin.cast_ncard_eq] at hle
    exact ENat.toNat_le_of_le_natCast hle
  · have hS : {k : ℕ | ∃ F : Set (Sym2 V), F.Finite ∧ IsEdgeCover G F ∧ F.ncard = k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨F, hFin, hFcov, -⟩
      exact hex ⟨F, hFin, hFcov⟩
    have htop : edgeCoverNum G = ⊤ := by
      rw [PaperLib.SimpleGraph.edgeCoverNum_def]
      refine top_unique (le_iInf fun F ↦ le_iInf fun hFcov ↦ ?_)
      have hFinf : F.Infinite := fun hFin ↦ hex ⟨F, hFin, hFcov⟩
      rw [hFinf.encard_eq]
    rw [hS, Nat.sInf_empty, htop, ENat.toNat_top]

/-- Graph isomorphisms preserve the edge cover number. -/
lemma Iso.edgeCoverNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeCoverNumber = H.edgeCoverNumber := by
  rw [edgeCoverNumber_eq_toNat_edgeCoverNum, edgeCoverNumber_eq_toNat_edgeCoverNum,
    PaperLib.SimpleGraph.Iso.edgeCoverNum_eq e]

lemma IsEdgeCover.edgeCoverNumber_le_ncard {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : IsEdgeCover G F) (hFin : F.Finite) : G.edgeCoverNumber ≤ F.ncard := by
  rw [edgeCoverNumber_eq_toNat_edgeCoverNum]
  have hle := PaperLib.SimpleGraph.IsEdgeCover.edgeCoverNum_le hF
  rw [← hFin.cast_ncard_eq] at hle
  exact ENat.toNat_le_of_le_natCast hle

/-- Every finite simple graph without isolated vertices admits a minimum edge cover achieving
`G.edgeCoverNumber`. -/
theorem exists_isEdgeCover_ncard_eq_edgeCoverNumber [Finite V] {G : SimpleGraph V}
    (hiso : ∀ v : V, (G.neighborSet v).Nonempty) :
    ∃ F : Set (Sym2 V), IsEdgeCover G F ∧ F.ncard = G.edgeCoverNumber := by
  obtain ⟨F, hFcov, hFcard⟩ :=
    PaperLib.SimpleGraph.IsIsolateFree.exists_finset_isEdgeCover_card_eq hiso
  refine ⟨F, hFcov, ?_⟩
  rw [Set.ncard_coe_finset, edgeCoverNumber_eq_toNat_edgeCoverNum, ← hFcard, ENat.toNat_natCast]

@[simp]
lemma edgeCoverNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.edgeCoverNumber = 0 := by
  rw [edgeCoverNumber_eq_toNat_edgeCoverNum, PaperLib.SimpleGraph.edgeCoverNum_of_isEmpty]
  rfl

private lemma finite_sym2_coe (e : Sym2 V) : (e : Set V).Finite := by
  induction e with | h a b =>
  have heq : (s(a, b) : Set V) = {a, b} := by ext x; simp
  rw [heq]
  exact Set.toFinite _

private lemma ncard_sym2_of_mem_edgeSet {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (e : Set V).ncard = 2 := by
  induction e with | h a b =>
  have heq : (s(a, b) : Set V) = {a, b} := by ext x; simp
  rw [heq]
  exact Set.ncard_pair (G.mem_edgeSet.mp he).ne

/-- The set of vertices saturated by a finite matching `M` has cardinality `2 * M.ncard`. -/
theorem ncard_biUnion_of_isMatchingSet {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) (hFin : M.Finite) :
    (⋃ e ∈ M, (e : Set V)).ncard = 2 * M.ncard := by
  classical
  obtain ⟨hMedge, hMdisj⟩ := (G.isMatchingSet_iff M).mp hM
  rw [Set.ncard_eq_toFinset_card M hFin]
  have hmem : ∀ e, e ∈ hFin.toFinset ↔ e ∈ M := fun e ↦ Set.Finite.mem_toFinset hFin
  have hbi : (⋃ e ∈ M, (e : Set V)) = ⋃ e ∈ hFin.toFinset, (e : Set V) := by
    ext v; simp [hmem]
  rw [hbi]
  suffices ∀ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ M →
      (⋃ e ∈ S, (e : Set V)).ncard = 2 * S.card from
    this hFin.toFinset (by intro e he; exact (hmem e).mp he)
  intro S
  refine Finset.induction_on S (by simp) fun e₀ T he₀T ih hSub ↦ ?_
  have he₀M : e₀ ∈ M := hSub (Finset.mem_insert_self e₀ T)
  have hTM : (T : Set (Sym2 V)) ⊆ M :=
    fun e he ↦ hSub (Finset.mem_insert_of_mem he)
  have hdisj : Disjoint (e₀ : Set V) (⋃ e ∈ T, (e : Set V)) :=
    Set.disjoint_iUnion₂_right.mpr fun e he ↦
      hMdisj he₀M (hTM he) (fun h ↦ he₀T (h ▸ he))
  have hTfin : (⋃ e ∈ T, (e : Set V)).Finite :=
    T.finite_toSet.biUnion fun e _ ↦ finite_sym2_coe e
  have hins : (⋃ e ∈ insert e₀ T, (e : Set V)) = (e₀ : Set V) ∪ ⋃ e ∈ T, (e : Set V) := by
    ext v; simp
  rw [hins, Set.ncard_union_eq hdisj (finite_sym2_coe e₀) hTfin,
    ncard_sym2_of_mem_edgeSet (hMedge he₀M), ih hTM, Finset.card_insert_of_notMem he₀T]
  ring

lemma IsMatchingSet.ncard_le_matchingNumber [Finite V] {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) : M.ncard ≤ G.matchingNumber := by
  obtain ⟨hMedge, hMdisj⟩ := (G.isMatchingSet_iff M).mp hM
  let H : G.Subgraph :=
    { verts := ⋃ e ∈ M, (e : Set V)
      Adj := fun u v ↦ s(u, v) ∈ M
      adj_sub := fun {u v} huv ↦ G.mem_edgeSet.mp (hMedge huv)
      edge_vert := fun {u v} huv ↦ Set.mem_iUnion₂.mpr ⟨s(u, v), huv, Sym2.mem_mk_left u v⟩
      symm := ⟨fun {u v} huv ↦ by rwa [Sym2.eq_swap]⟩ }
  have hH : H.IsMatching := by
    intro v hv
    obtain ⟨e, heM, hve⟩ := Set.mem_iUnion₂.mp hv
    induction e using Sym2.ind with | _ a b =>
    have hvw : ∃ w : V, H.Adj v w := by
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨b, heM⟩
      · exact ⟨a, by simpa [H, Sym2.eq_swap] using heM⟩
    obtain ⟨w, hw⟩ := hvw
    refine ⟨w, hw, fun z hz ↦ ?_⟩
    by_contra hzw
    have hswz : s(v, w) ≠ s(v, z) := fun h ↦ by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨hvz, _⟩
      · exact hzw h2.symm
      · exact (G.mem_edgeSet.mp (hMedge hz)).ne hvz
    exact Set.disjoint_left.mp (hMdisj hw hz hswz)
      (Sym2.mem_mk_left v w) (Sym2.mem_mk_left v z)
  let f : H.coe.edgeSet → M := fun e ↦
    ⟨Sym2.map Subtype.val e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ a b =>
      exact he⟩
  have hf_inj : Function.Injective f := fun e₁ e₂ heq ↦
    Subtype.ext (Sym2.map.injective Subtype.coe_injective (congrArg Subtype.val heq))
  have hf_surj : Function.Surjective f := fun ⟨e, heM⟩ ↦ by
    induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ H.verts := Set.mem_iUnion₂.mpr ⟨s(a, b), heM, Sym2.mem_mk_left a b⟩
    have hb : b ∈ H.verts := Set.mem_iUnion₂.mpr ⟨s(a, b), heM, Sym2.mem_mk_right a b⟩
    exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), heM⟩, rfl⟩
  have hcard : H.coe.edgeSet.ncard = M.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  exact hcard ▸ hH.ncard_coe_edgeSet_le_matchingNumber

/-- Every finite simple graph admits a maximum matching achieving `G.matchingNumber`. -/
theorem exists_isMatchingSet_ncard_eq_matchingNumber [Finite V] (G : SimpleGraph V) :
    ∃ M : Set (Sym2 V), G.IsMatchingSet M ∧ M.ncard = G.matchingNumber := by
  obtain ⟨S, hS, _, hScard⟩ := cliqueUnion_two_isContained_iff_exists_isMatching.mp
    G.cliqueUnion_two_isContained_matchingNumber
  let M : Set (Sym2 V) := Sym2.map Subtype.val '' S.coe.edgeSet
  refine ⟨M, (G.isMatchingSet_iff M).mpr ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with | _ a b =>
    exact G.mem_edgeSet.mpr (S.adj_sub he)
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    induction e₁ with | h a₁ b₁ =>
    induction e₂ with | h a₂ b₂ =>
    have hadj₁ : S.Adj a₁.1 b₁.1 := he₁
    have hadj₂ : S.Adj a₂.1 b₂.1 := he₂
    rw [Sym2.map_mk, SetLike.mem_coe, Sym2.mem_iff] at hz₁
    rw [Sym2.map_mk, SetLike.mem_coe, Sym2.mem_iff] at hz₂
    rcases hz₁ with hz₁ | hz₁ <;> rcases hz₂ with hz₂ | hz₂
    · have ha : a₁ = a₂ := Subtype.ext (hz₁.symm.trans hz₂)
      subst ha
      have hb : b₁ = b₂ := Subtype.ext (hS.eq_of_adj_left hadj₁ hadj₂)
      subst hb; rfl
    · have ha : a₁ = b₂ := Subtype.ext (hz₁.symm.trans hz₂)
      subst ha
      have hb : b₁ = a₂ := Subtype.ext (hS.eq_of_adj_left hadj₁ hadj₂.symm)
      subst hb; exact congrArg (Sym2.map Subtype.val) Sym2.eq_swap
    · have hb : b₁ = a₂ := Subtype.ext (hz₁.symm.trans hz₂)
      subst hb
      have ha : a₁ = b₂ := Subtype.ext (hS.eq_of_adj_left hadj₁.symm hadj₂)
      subst ha; exact congrArg (Sym2.map Subtype.val) Sym2.eq_swap
    · have hb : b₁ = b₂ := Subtype.ext (hz₁.symm.trans hz₂)
      subst hb
      have ha : a₁ = a₂ := Subtype.ext (hS.eq_of_adj_right hadj₁ hadj₂)
      subst ha; rfl
  · rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.coe_injective), hScard]

/-- Twice the matching number of a finite simple graph is at most the number of vertices. -/
theorem two_mul_matchingNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    2 * G.matchingNumber ≤ Nat.card V :=
  G.matchingNumber_le_card_div_two

@[simp]
lemma matchingNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.matchingNumber = 0 := by
  have h := G.two_mul_matchingNumber_le_natCard
  simp only [Nat.card_of_isEmpty] at h
  omega

/-- Every independent set `I` of `G` has cardinality at most that of any finite edge cover `F` of
`G`. -/
theorem IsIndepSet.ncard_le_ncard_of_isEdgeCover {G : SimpleGraph V} {I : Set V}
    {F : Set (Sym2 V)} (hI : G.IsIndepSet I) (hF : IsEdgeCover G F) (hFFin : F.Finite) :
    I.ncard ≤ F.ncard := by
  let f : V → Sym2 V := fun v ↦ (hF.2 v).choose
  have hfF : ∀ v, f v ∈ F := fun v ↦ (hF.2 v).choose_spec.1
  have hfmem : ∀ v, v ∈ f v := fun v ↦ (hF.2 v).choose_spec.2
  refine Set.ncard_le_ncard_of_injOn f (fun v _ ↦ hfF v) (fun u hu v hv hfeq ↦ ?_) hFFin
  by_contra huv
  exact hI hu hv huv
    (adj_of_mem_edgeSet_of_mem (hF.1 (hfF u)) (hfmem u) (hfeq ▸ hfmem v) huv)

/-- On any finite simple graph without isolated vertices, the independence number is at most the
edge cover number: $\alpha(G) \le \rho(G)$. -/
theorem indepNum_le_edgeCoverNumber [Finite V] {G : SimpleGraph V}
    (hiso : ∀ v : V, (G.neighborSet v).Nonempty) :
    G.indepNum ≤ G.edgeCoverNumber := by
  rw [edgeCoverNumber_eq_toNat_edgeCoverNum]
  have hle := PaperLib.SimpleGraph.IsIsolateFree.indepNum_le_edgeCoverNum hiso
  have hne := PaperLib.SimpleGraph.IsIsolateFree.edgeCoverNum_ne_top hiso
  rw [← ENat.natCast_toNat hne, Nat.cast_le] at hle
  exact hle

end EdgeCoverAndMatching

/-! ### 2. Gallai's Identity for Matchings and Edge Covers -/

section GallaiIdentity

variable {V : Type*}

/-- **Gallai's identity**: for any finite simple graph `G` without isolated vertices, the matching
number plus the edge cover number equals the number of vertices:
$\alpha'(G) + \rho(G) = |V|$. -/
theorem matchingNumber_add_edgeCoverNumber_eq_natCard [Finite V] {G : SimpleGraph V}
    (hiso : ∀ v : V, (G.neighborSet v).Nonempty) :
    G.matchingNumber + G.edgeCoverNumber = Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [edgeCoverNumber_eq_toNat_edgeCoverNum, Nat.card_eq_fintype_card]
  exact PaperLib.SimpleGraph.IsIsolateFree.matchingNumber_add_edgeCoverNum hiso

/-- `Fintype.card` formulation of Gallai's identity $\alpha'(G) + \rho(G) = |V|$ for finite
simple graphs without isolated vertices. -/
theorem matchingNumber_add_edgeCoverNumber_eq_card [Fintype V] {G : SimpleGraph V}
    (hiso : ∀ v : V, (G.neighborSet v).Nonempty) :
    G.matchingNumber + G.edgeCoverNumber = Fintype.card V := by
  rw [edgeCoverNumber_eq_toNat_edgeCoverNum]
  exact PaperLib.SimpleGraph.IsIsolateFree.matchingNumber_add_edgeCoverNum hiso

end GallaiIdentity

/-! ### 3. König's Matching Identity, the König–Gallai Equality, and Sharpness on $K_3$ -/

section KonigGallai

variable {V : Type*}

/-- Weak duality between matchings and independent sets on any finite simple graph:
$\alpha'(G) + \alpha(G) \le |V|$. -/
theorem matchingNumber_add_indepNum_le_natCard [Finite V] (G : SimpleGraph V) :
    G.matchingNumber + G.indepNum ≤ Nat.card V := by
  have hle : (G.matchingNumber : ℕ∞) + G.indepNum ≤ G.vertexCoverNum + G.indepNum :=
    add_le_add G.matchingNumber_le_vertexCoverNum le_rfl
  have hsum := G.indepNum_add_vertexCoverNum_enat
  rw [add_comm] at hsum
  have hle' : ((G.matchingNumber + G.indepNum : ℕ) : ℕ∞) ≤ (Nat.card V : ℕ∞) := by
    simpa [hsum] using hle
  exact_mod_cast hle'

/-- **König's matching identity**: for any finite bipartite simple graph `G`, the matching number
plus the independence number equals the number of vertices:
$\alpha'(G) + \alpha(G) = |V|$. -/
theorem IsBipartite.matchingNumber_add_indepNum_eq_natCard [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    G.matchingNumber + G.indepNum = Nat.card V := by
  have h1 := hG.matchingNumber_eq_vertexCoverNum
  have h2 := G.indepNum_add_vertexCoverNum_enat
  rw [← h1, add_comm] at h2
  exact_mod_cast h2

/-- `Fintype.card` formulation of König's matching identity $\alpha'(G) + \alpha(G) = |V|$ for
finite bipartite simple graphs. -/
theorem IsBipartite.matchingNumber_add_indepNum_eq_card [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    G.matchingNumber + G.indepNum = Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact hG.matchingNumber_add_indepNum_eq_natCard

/-- **König–Gallai equality**: for any finite bipartite simple graph `G` without isolated
vertices, the edge cover number equals the independence number:
$\rho(G) = \alpha(G)$. -/
theorem IsBipartite.edgeCoverNumber_eq_indepNum [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (hiso : ∀ v : V, (G.neighborSet v).Nonempty) :
    G.edgeCoverNumber = G.indepNum := by
  rw [edgeCoverNumber_eq_toNat_edgeCoverNum,
    PaperLib.SimpleGraph.IsIsolateFree.edgeCoverNum_eq_indepNum_of_isBipartite hiso hG,
    ENat.toNat_natCast]

/-- Every finite bipartite simple graph without isolated vertices admits an edge cover whose
cardinality equals the independence number `G.indepNum`. -/
theorem IsBipartite.exists_isEdgeCover_ncard_eq_indepNum [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (hiso : ∀ v : V, (G.neighborSet v).Nonempty) :
    ∃ F : Set (Sym2 V), IsEdgeCover G F ∧ F.ncard = G.indepNum := by
  obtain ⟨F, hF, hcard⟩ := G.exists_isEdgeCover_ncard_eq_edgeCoverNumber hiso
  exact ⟨F, hF, hcard.trans (hG.edgeCoverNumber_eq_indepNum hiso)⟩

/-- On the triangle $K_3$ (`⊤ : SimpleGraph (Fin 3)`), every vertex has a nonempty neighborhood
(there are no isolated vertices). -/
theorem neighborSet_top_fin_three_nonempty (v : Fin 3) :
    ((⊤ : SimpleGraph (Fin 3)).neighborSet v).Nonempty := by
  obtain ⟨w, hw⟩ := exists_ne v
  exact ⟨w, hw.symm⟩

/-- On the triangle $K_3$ (`⊤ : SimpleGraph (Fin 3)`), the independence number equals `1`. -/
theorem indepNum_top_fin_three_eq_one : (⊤ : SimpleGraph (Fin 3)).indepNum = 1 := by
  rw [← cliqueNum_compl, compl_top, cliqueNum_bot]

/-- On the triangle $K_3$ (`⊤ : SimpleGraph (Fin 3)`), the matching number equals `1`. -/
theorem matchingNumber_top_fin_three : (⊤ : SimpleGraph (Fin 3)).matchingNumber = 1 :=
  matchingNumber_completeGraph_fin3

/-- On the triangle $K_3$ (`⊤ : SimpleGraph (Fin 3)`), the edge cover number equals `2`. -/
theorem edgeCoverNumber_top_fin_three : (⊤ : SimpleGraph (Fin 3)).edgeCoverNumber = 2 := by
  rw [edgeCoverNumber_eq_toNat_edgeCoverNum,
    PaperLib.SimpleGraph.edgeCoverNum_completeGraph_fin3]
  rfl

/-- Sharpness of the bipartiteness hypothesis in the König–Gallai equality: $K_3$ has no isolated
vertices, is not bipartite, and satisfies $\alpha(K_3) = 1 < 2 = \rho(K_3)$. -/
theorem not_isBipartite_and_indepNum_lt_edgeCoverNumber_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite ∧
      (⊤ : SimpleGraph (Fin 3)).indepNum < (⊤ : SimpleGraph (Fin 3)).edgeCoverNumber := by
  refine ⟨fun ⟨C⟩ ↦ ?_, by rw [indepNum_top_fin_three_eq_one, edgeCoverNumber_top_fin_three]; omega⟩
  have h01 : (C 0).1 ≠ (C 1).1 := Fin.val_ne_of_ne (C.valid (by decide))
  have h02 : (C 0).1 ≠ (C 2).1 := Fin.val_ne_of_ne (C.valid (by decide))
  have h12 : (C 1).1 ≠ (C 2).1 := Fin.val_ne_of_ne (C.valid (by decide))
  have := (C 0).2; have := (C 1).2; have := (C 2).2
  omega

end KonigGallai

end SimpleGraph
