module

public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Well-Totally Dominated Graphs and Upper Total Domination

Reusable foundations for inclusion-minimal total dominating sets
(`SimpleGraph.IsMinimalTotalDominatingSet`), the upper total domination number $\Gamma_t(G)$
(`SimpleGraph.upperTotalDominationNumber`), and well-totally dominated (WTD) graphs
(`SimpleGraph.IsWellTotallyDominated`) on canonical Mathlib `SimpleGraph` carriers.

## Main declarations

- **Minimal total dominating sets**: `SimpleGraph.IsMinimalTotalDominatingSet`,
  `SimpleGraph.isMinimalTotalDominatingSet_def`,
  `SimpleGraph.isMinimalTotalDominatingSet_iff_not_sdiff`,
  `SimpleGraph.isMinimalTotalDominatingSet_iff_minimal`,
  `SimpleGraph.IsTotalDominatingSet.exists_isMinimalTotalDominatingSet_subset`,
  `SimpleGraph.HasNoIsolatedVertices.exists_isMinimalTotalDominatingSet`,
  `SimpleGraph.Iso.isMinimalTotalDominatingSet_image_iff`,
  `SimpleGraph.isMinimalTotalDominatingSet_sum_iff`,
  `SimpleGraph.isMinimalTotalDominatingSet_sigmaGraph_iff`.
- **Upper total domination number**: `SimpleGraph.upperTotalDominationNumber`,
  `SimpleGraph.upperTotalDominationNumber_def`,
  `SimpleGraph.exists_isMinimalTotalDominatingSet_card_eq_upperTotalDominationNumber`,
  `SimpleGraph.card_le_upperTotalDominationNumber`,
  `SimpleGraph.totalDominationNumber_le_upperTotalDominationNumber`,
  `SimpleGraph.upperTotalDominationNumber_le_card`,
  `SimpleGraph.Iso.upperTotalDominationNumber_eq`.
- **Well-totally dominated graphs**: `SimpleGraph.IsWellTotallyDominated`,
  `SimpleGraph.isWellTotallyDominated_def`,
  `SimpleGraph.isWellTotallyDominated_iff_ncard`,
  `SimpleGraph.isWellTotallyDominated_iff_finset`,
  `SimpleGraph.isWellTotallyDominated_iff_totalDominationNumber_eq_upperTotalDominationNumber`,
  `SimpleGraph.Iso.isWellTotallyDominated_iff`,
  `SimpleGraph.isWellTotallyDominated_of_not_hasNoIsolatedVertices`,
  `SimpleGraph.HasNoIsolatedVertices.isWellTotallyDominated_sum_iff`,
  `SimpleGraph.isWellTotallyDominated_sigmaGraph_iff_of_hasNoIsolatedVertices`,
  `SimpleGraph.isWellTotallyDominated_top`,
  `SimpleGraph.isWellTotallyDominated_starGraph`,
  `SimpleGraph.isWellTotallyDominated_pathGraph_four`,
  `SimpleGraph.not_isWellTotallyDominated_pathGraph_five`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

section Helpers

private lemma exists_minimal_tds_subset {V : Type*} [Finite V] {P : Set V → Prop} {S : Set V}
    (hS : P S) : ∃ T : Set V, T ⊆ S ∧ P T ∧ ∀ U : Set V, P U → U ⊆ T → U = T := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let fam := Finset.univ.filter fun T : Finset V ↦ (T : Set V) ⊆ S ∧ P (T : Set V)
  obtain ⟨M, hM, hmin⟩ := Finset.exists_min_image fam Finset.card ⟨S.toFinset, by simp [fam, hS]⟩
  have hMp := (Finset.mem_filter.mp hM).2
  refine ⟨M, hMp.1, hMp.2, fun U hU hUM ↦ ?_⟩
  have hUm : U.toFinset ∈ fam := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun x hx ↦ hMp.1 (hUM (by simpa using hx)), by simpa using hU⟩
  have hsub : U.toFinset ⊆ M := by simpa using hUM
  have heq : U.toFinset = M := Finset.eq_of_subset_of_card_le hsub (hmin U.toFinset hUm)
  simpa [Set.coe_toFinset] using congrArg ((↑) : Finset V → Set V) heq

private lemma bddAbove_tds_card_set {V : Type*} [Finite V] (P : Set V → Prop) :
    BddAbove {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k} :=
  let _ : Fintype V := Fintype.ofFinite V
  ⟨Fintype.card V, fun _ ⟨S, _, hc⟩ ↦ hc ▸ S.card_le_univ⟩

private lemma exists_finset_tds_card_eq_sSup {V : Type*} [Finite V] {P : Set V → Prop}
    (h0 : ∃ S : Finset V, P (S : Set V)) :
    ∃ S : Finset V, P (S : Set V) ∧
      S.card = sSup {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k} :=
  Nat.sSup_mem (s := {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k})
    (let ⟨S, hS⟩ := h0; ⟨S.card, S, hS, rfl⟩) (bddAbove_tds_card_set P)

private lemma tds_card_le_sSup {V : Type*} [Finite V] {P : Set V → Prop} {S : Finset V}
    (hS : P (S : Set V)) : S.card ≤ sSup {k | ∃ T : Finset V, P (T : Set V) ∧ T.card = k} :=
  le_csSup (bddAbove_tds_card_set P) ⟨S, hS, rfl⟩

private lemma image_symm_image_tds {V W : Type*} (e : V ≃ W) (T : Set W) :
    e '' (e.symm '' T) = T := by rw [Set.image_image]; simp

private lemma tds_card_set_congr {V W : Type*} {P : Set V → Prop}
    {Q : Set W → Prop} (e : V ≃ W) (hPQ : ∀ S : Set V, Q (e '' S) ↔ P S) :
    {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k} =
      {k | ∃ T : Finset W, Q (T : Set W) ∧ T.card = k} := by
  ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (hPQ (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (hPQ (e.symm '' (T : Set W))).mp (by simpa [image_symm_image_tds])

private lemma preimage_inl_coe_disjSum_tds {V W : Type*} (s : Finset V) (t : Finset W) :
    Sum.inl ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (s : Set V) := by ext; simp

private lemma preimage_inr_coe_disjSum_tds {V W : Type*} (s : Finset V) (t : Finset W) :
    Sum.inr ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (t : Set W) := by ext; simp

private lemma preimage_inl_coe_finset_tds {V W : Type*} (S : Finset (V ⊕ W)) :
    Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext; simp

private lemma preimage_inr_coe_finset_tds {V W : Type*} (S : Finset (V ⊕ W)) :
    Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext; simp

end Helpers

/-! ### 1. Minimal Total Dominating Sets -/

section MinimalTotalDomination

variable {V W : Type*}

/-- A vertex set `S` is a **minimal total dominating set** of `G` if `S` is a total dominating
set of `G` and no proper subset of `S` is a total dominating set of `G`. -/
@[expose] def IsMinimalTotalDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  IsTotalDominatingSet G S ∧ ∀ T : Set V, IsTotalDominatingSet G T → T ⊆ S → T = S

lemma isMinimalTotalDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalTotalDominatingSet S =
      (IsTotalDominatingSet G S ∧ ∀ T : Set V, IsTotalDominatingSet G T → T ⊆ S → T = S) :=
  rfl

lemma isMinimalTotalDominatingSet_iff {G : SimpleGraph V} {S : Set V} :
    G.IsMinimalTotalDominatingSet S ↔
      IsTotalDominatingSet G S ∧ ∀ T : Set V, IsTotalDominatingSet G T → T ⊆ S → T = S :=
  Iff.rfl

lemma isMinimalTotalDominatingSet_iff_minimal (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalTotalDominatingSet S ↔ Minimal (IsTotalDominatingSet G) S := by
  refine ⟨fun ⟨hS, hmin⟩ ↦ ⟨hS, fun T hT hTS ↦ (hmin T hT hTS).symm.subset⟩,
    fun ⟨hS, hmin⟩ ↦ ⟨hS, fun T hT hTS ↦ Set.Subset.antisymm hTS (hmin hT hTS)⟩⟩

lemma isMinimalTotalDominatingSet_iff_not_sdiff (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalTotalDominatingSet S ↔
      IsTotalDominatingSet G S ∧ ∀ u ∈ S, ¬ IsTotalDominatingSet G (S \ {u}) := by
  refine ⟨fun ⟨hS, hmin⟩ ↦ ⟨hS, fun u hu hP ↦ ?_⟩, fun ⟨hS, hnot⟩ ↦ ⟨hS, fun T hT hTS ↦ ?_⟩⟩
  · rw [← hmin (S \ {u}) hP Set.sdiff_subset] at hu; exact hu.2 rfl
  · by_contra hne
    obtain ⟨u, huS, huT⟩ := (Set.ssubset_iff_exists.mp (lt_of_le_of_ne hTS hne)).2
    exact hnot u huS (hT.mono (Set.subset_sdiff_singleton hTS huT))

lemma IsMinimalTotalDominatingSet.isTotalDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMinimalTotalDominatingSet S) : IsTotalDominatingSet G S :=
  hS.1

lemma IsMinimalTotalDominatingSet.hasNoIsolatedVertices {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMinimalTotalDominatingSet S) : G.HasNoIsolatedVertices :=
  hS.1.hasNoIsolatedVertices

/-- Every total dominating set in a finite graph contains a minimal total dominating set. -/
theorem IsTotalDominatingSet.exists_isMinimalTotalDominatingSet_subset [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsTotalDominatingSet G S) :
    ∃ T : Set V, T ⊆ S ∧ G.IsMinimalTotalDominatingSet T :=
  exists_minimal_tds_subset hS

/-- Every finite graph without isolated vertices admits a minimal total dominating set. -/
theorem HasNoIsolatedVertices.exists_isMinimalTotalDominatingSet [Finite V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    ∃ S : Set V, G.IsMinimalTotalDominatingSet S :=
  let ⟨T, _, hT⟩ :=
    IsTotalDominatingSet.exists_isMinimalTotalDominatingSet_subset
      ((isTotalDominatingSet_univ_iff G).mpr hG)
  ⟨T, hT⟩

lemma Iso.isMinimalTotalDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsMinimalTotalDominatingSet (e '' S) ↔ G.IsMinimalTotalDominatingSet S := by
  refine ⟨fun ⟨hS, hmin⟩ ↦
      ⟨(PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e S).mp hS, fun T hT hTS ↦ ?_⟩,
    fun ⟨hS, hmin⟩ ↦
      ⟨(PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e S).mpr hS, fun T hT hTS ↦ ?_⟩⟩
  · exact Set.image_injective.mpr e.injective
      (hmin (e '' T) ((PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e T).mpr hT)
        (Set.image_mono hTS))
  · have hpre : IsTotalDominatingSet G (e.symm '' T) := by
      have himg : e '' (e.symm '' T) = T := by ext w; simp
      rw [← PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e, himg]; exact hT
    have hsub : e.symm '' T ⊆ S := by
      rintro x ⟨y, hy, rfl⟩; obtain ⟨z, hz, hyz⟩ := hTS hy; simpa [← hyz] using hz
    have heq := congrArg (Set.image e) (hmin (e.symm '' T) hpre hsub)
    have himg : e '' (e.symm '' T) = T := by ext w; simp
    rwa [himg] at heq

instance decidableIsMinimalTotalDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    Decidable (G.IsMinimalTotalDominatingSet (S : Set V)) :=
  decidable_of_iff'
    (IsTotalDominatingSet G (S : Set V) ∧
      ∀ u ∈ S, ¬ IsTotalDominatingSet G ((S.erase u : Finset V) : Set V))
    (by
      rw [isMinimalTotalDominatingSet_iff_not_sdiff]
      simp only [Finset.mem_coe, Finset.coe_erase])

@[simp]
theorem isMinimalTotalDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) :
    (G ⊕g H).IsMinimalTotalDominatingSet S ↔
      G.IsMinimalTotalDominatingSet (Sum.inl ⁻¹' S) ∧
        H.IsMinimalTotalDominatingSet (Sum.inr ⁻¹' S) := by
  classical
  refine ⟨fun ⟨hS, hmin⟩ ↦ ?_, fun ⟨⟨hG, hminG⟩, ⟨hH, hminH⟩⟩ ↦ ?_⟩
  · obtain ⟨hG, hH⟩ := (isTotalDominatingSet_sum_iff G H S).mp hS
    refine ⟨⟨hG, fun T₁ hT₁ hsub ↦ ?_⟩, ⟨hH, fun T₂ hT₂ hsub ↦ ?_⟩⟩
    · let T : Set (V ⊕ W) := Sum.inl '' T₁ ∪ Sum.inr '' (Sum.inr ⁻¹' S)
      have hT_dom : IsTotalDominatingSet (G ⊕g H) T := by
        rw [isTotalDominatingSet_sum_iff]
        refine ⟨?_, ?_⟩
        · convert hT₁ using 1; ext x; simp [T]
        · convert hH using 1; ext y; simp [T]
      have hT_sub : T ⊆ S := by
        rintro (x | y) hxy
        · rcases hxy with ⟨x', hx', h⟩ | ⟨y', _, h⟩
          · cases h; exact hsub hx'
          · cases h
        · rcases hxy with ⟨x', _, h⟩ | ⟨y', hy', h⟩
          · cases h
          · cases h; exact hy'
      have heq := hmin T hT_dom hT_sub
      ext x
      have hx := congrArg (fun A : Set (V ⊕ W) ↦ Sum.inl x ∈ A) heq
      simpa [T] using hx
    · let T : Set (V ⊕ W) := Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' T₂
      have hT_dom : IsTotalDominatingSet (G ⊕g H) T := by
        rw [isTotalDominatingSet_sum_iff]
        refine ⟨?_, ?_⟩
        · convert hG using 1; ext x; simp [T]
        · convert hT₂ using 1; ext y; simp [T]
      have hT_sub : T ⊆ S := by
        rintro (x | y) hxy
        · rcases hxy with ⟨x', hx', h⟩ | ⟨y', _, h⟩
          · cases h; exact hx'
          · cases h
        · rcases hxy with ⟨x', _, h⟩ | ⟨y', hy', h⟩
          · cases h
          · cases h; exact hsub hy'
      have heq := hmin T hT_dom hT_sub
      ext y
      have hy := congrArg (fun A : Set (V ⊕ W) ↦ Sum.inr y ∈ A) heq
      simpa [T] using hy
  · refine ⟨(isTotalDominatingSet_sum_iff G H S).mpr ⟨hG, hH⟩, fun T hT hTS ↦ ?_⟩
    obtain ⟨hTG, hTH⟩ := (isTotalDominatingSet_sum_iff G H T).mp hT
    have hL : Sum.inl ⁻¹' T = Sum.inl ⁻¹' S := hminG _ hTG (Set.preimage_mono hTS)
    have hR : Sum.inr ⁻¹' T = Sum.inr ⁻¹' S := hminH _ hTH (Set.preimage_mono hTS)
    ext (x | y)
    · exact eq_iff_iff.mp (congrArg (fun A : Set V ↦ x ∈ A) hL)
    · exact eq_iff_iff.mp (congrArg (fun A : Set W ↦ y ∈ A) hR)

@[simp]
theorem isMinimalTotalDominatingSet_sigmaGraph_iff {ι : Type*} {U : ι → Type*}
    (G : ∀ i, SimpleGraph (U i)) (S : Set (Σ i, U i)) :
    (sigmaGraph G).IsMinimalTotalDominatingSet S ↔
      ∀ i, (G i).IsMinimalTotalDominatingSet (Sigma.mk i ⁻¹' S) := by
  classical
  refine ⟨fun ⟨hS, hmin⟩ i ↦ ?_, fun h ↦ ?_⟩
  · have hfib := (isTotalDominatingSet_sigmaGraph_iff G S).mp hS
    refine ⟨hfib i, fun Tᵢ hTᵢ hsub ↦ ?_⟩
    let T : Set (Σ j, U j) := {p | (p.1 = i ∧ ∃ u ∈ Tᵢ, p = ⟨i, u⟩) ∨ (p.1 ≠ i ∧ p ∈ S)}
    have hT_dom : IsTotalDominatingSet (sigmaGraph G) T := by
      rw [isTotalDominatingSet_sigmaGraph_iff]
      intro j
      by_cases hj : j = i
      · subst hj
        convert hTᵢ using 1
        ext u; simp [T]
      · convert hfib j using 1
        ext u; simp [T, hj]
    have hT_sub : T ⊆ S := by
      rintro ⟨j, u⟩ hju
      rcases hju with ⟨rfl, u', hu', h⟩ | ⟨_, hS'⟩
      · cases h; exact hsub hu'
      · exact hS'
    have heq := hmin T hT_dom hT_sub
    ext u
    have hu := congrArg (fun A : Set (Σ j, U j) ↦ ⟨i, u⟩ ∈ A) heq
    simpa [T] using hu
  · refine ⟨(isTotalDominatingSet_sigmaGraph_iff G S).mpr fun i ↦ (h i).1, fun T hT hTS ↦ ?_⟩
    have hfib := (isTotalDominatingSet_sigmaGraph_iff G T).mp hT
    ext ⟨i, u⟩
    have hi := (h i).2 _ (hfib i) (Set.preimage_mono hTS)
    exact eq_iff_iff.mp (congrArg (fun A : Set (U i) ↦ u ∈ A) hi)

end MinimalTotalDomination

/-! ### 2. Upper Total Domination Number -/

section UpperTotalDominationNumber

variable {V W : Type*}

/-- The **upper total domination number** $\Gamma_t(G)$ of a finite graph `G`: the maximum
cardinality of a minimal total dominating set in `G` (returning `0` when no total dominating set
exists). -/
noncomputable def upperTotalDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, G.IsMinimalTotalDominatingSet (S : Set V) ∧ S.card = k}

lemma upperTotalDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.upperTotalDominationNumber =
      sSup {k | ∃ S : Finset V, G.IsMinimalTotalDominatingSet (S : Set V) ∧ S.card = k} := by
  rw [upperTotalDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph without isolated vertices admits a minimal total dominating finset
achieving $\Gamma_t(G)$. -/
theorem exists_isMinimalTotalDominatingSet_card_eq_upperTotalDominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    ∃ S : Finset V,
      G.IsMinimalTotalDominatingSet (S : Set V) ∧ S.card = G.upperTotalDominationNumber := by
  classical
  obtain ⟨S, hS⟩ := hG.exists_isMinimalTotalDominatingSet
  rw [upperTotalDominationNumber_def]
  exact exists_finset_tds_card_eq_sSup ⟨S.toFinset, by simpa using hS⟩

lemma card_le_upperTotalDominationNumber [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsMinimalTotalDominatingSet (S : Set V)) :
    S.card ≤ G.upperTotalDominationNumber := by
  rw [upperTotalDominationNumber_def]; exact tds_card_le_sSup hS

/-- For every finite graph without isolated vertices, $\gamma_t(G) \le \Gamma_t(G)$. -/
theorem totalDominationNumber_le_upperTotalDominationNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) :
    totalDominationNumber G ≤ G.upperTotalDominationNumber :=
  let ⟨_, hS, hcard⟩ := exists_isMinimalTotalDominatingSet_card_eq_upperTotalDominationNumber hG
  hcard ▸ totalDominationNumber_le_of_isTotalDominatingSet hS.1

lemma upperTotalDominationNumber_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) : G.upperTotalDominationNumber ≤ Fintype.card V :=
  let ⟨S, _, hcard⟩ := exists_isMinimalTotalDominatingSet_card_eq_upperTotalDominationNumber hG
  hcard ▸ S.card_le_univ

lemma Iso.upperTotalDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.upperTotalDominationNumber = H.upperTotalDominationNumber := by
  simp only [upperTotalDominationNumber_def]
  exact congrArg sSup (tds_card_set_congr e.toEquiv e.isMinimalTotalDominatingSet_image_iff)

end UpperTotalDominationNumber

/-! ### 3. Well-Totally Dominated Graphs -/

section WellTotallyDominated

variable {V W : Type*}

/-- A simple graph `G` is **well-totally dominated** (WTD) if all minimal total dominating sets
of `G` have the same extended cardinality `Set.encard`. -/
@[expose] def IsWellTotallyDominated (G : SimpleGraph V) : Prop :=
  ∀ ⦃S T : Set V⦄, G.IsMinimalTotalDominatingSet S → G.IsMinimalTotalDominatingSet T →
    S.encard = T.encard

lemma isWellTotallyDominated_def (G : SimpleGraph V) :
    G.IsWellTotallyDominated =
      (∀ ⦃S T : Set V⦄, G.IsMinimalTotalDominatingSet S → G.IsMinimalTotalDominatingSet T →
        S.encard = T.encard) := rfl

lemma isWellTotallyDominated_iff {G : SimpleGraph V} :
    G.IsWellTotallyDominated ↔
      ∀ ⦃S T : Set V⦄, G.IsMinimalTotalDominatingSet S → G.IsMinimalTotalDominatingSet T →
        S.encard = T.encard :=
  Iff.rfl

/-- On a finite graph, WTD-ness is equivalent to equality of `Set.ncard` on minimal total
dominating sets. -/
theorem isWellTotallyDominated_iff_ncard [Finite V] {G : SimpleGraph V} :
    G.IsWellTotallyDominated ↔
      ∀ ⦃S T : Set V⦄, G.IsMinimalTotalDominatingSet S → G.IsMinimalTotalDominatingSet T →
        S.ncard = T.ncard := by
  refine ⟨fun h S T hS hT ↦ ?_, fun h S T hS hT ↦ ?_⟩
  · have he := h hS hT
    rwa [← Set.Finite.cast_ncard_eq S.toFinite, ← Set.Finite.cast_ncard_eq T.toFinite,
      Nat.cast_inj] at he
  · rw [← S.toFinite.cast_ncard_eq, ← T.toFinite.cast_ncard_eq, h hS hT]

/-- On a finite vertex type, WTD-ness is equivalent to equality of `Finset.card` on minimal
total dominating finsets. -/
theorem isWellTotallyDominated_iff_finset [Finite V] {G : SimpleGraph V} :
    G.IsWellTotallyDominated ↔
      ∀ ⦃S T : Finset V⦄, G.IsMinimalTotalDominatingSet (S : Set V) →
        G.IsMinimalTotalDominatingSet (T : Set V) → S.card = T.card := by
  classical
  refine ⟨fun h S T hS hT ↦ ?_, fun h S T hS hT ↦ ?_⟩
  · have he := h hS hT
    rwa [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at he
  · have hS' : G.IsMinimalTotalDominatingSet (S.toFinite.toFinset : Set V) := by
      rwa [Set.Finite.coe_toFinset]
    have hT' : G.IsMinimalTotalDominatingSet (T.toFinite.toFinset : Set V) := by
      rwa [Set.Finite.coe_toFinset]
    rw [← S.toFinite.coe_toFinset, ← T.toFinite.coe_toFinset,
      Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, h hS' hT']

/-- A finite graph without isolated vertices is well-totally dominated iff
$\gamma_t(G) = \Gamma_t(G)$. -/
theorem isWellTotallyDominated_iff_totalDominationNumber_eq_upperTotalDominationNumber
    [Fintype V] {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.IsWellTotallyDominated ↔ totalDominationNumber G = G.upperTotalDominationNumber := by
  classical
  rw [isWellTotallyDominated_iff_finset]
  refine ⟨fun h ↦ ?_, fun heq S T hS hT ↦ ?_⟩
  · obtain ⟨S, hS, hSmin⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
    obtain ⟨S', hS'sub, hS'min⟩ :=
      IsTotalDominatingSet.exists_isMinimalTotalDominatingSet_subset hS
    have hS'minF : G.IsMinimalTotalDominatingSet (S'.toFinite.toFinset : Set V) := by
      rwa [Set.Finite.coe_toFinset]
    have hS'subF : S'.toFinite.toFinset ⊆ S := by
      intro x hx; exact hS'sub (S'.toFinite.mem_toFinset.mp hx)
    have hS'card : S'.toFinite.toFinset.card = totalDominationNumber G := by
      refine le_antisymm ?_ (totalDominationNumber_le_of_isTotalDominatingSet hS'minF.1)
      exact (Finset.card_le_card hS'subF).trans_eq hSmin
    obtain ⟨T, hTmin, hTmax⟩ :=
      exists_isMinimalTotalDominatingSet_card_eq_upperTotalDominationNumber hG
    rw [← hS'card, ← hTmax]
    exact h hS'minF hTmin
  · have h₁ : totalDominationNumber G ≤ S.card :=
      totalDominationNumber_le_of_isTotalDominatingSet hS.1
    have h₂ : S.card ≤ G.upperTotalDominationNumber := card_le_upperTotalDominationNumber hS
    have h₃ : totalDominationNumber G ≤ T.card :=
      totalDominationNumber_le_of_isTotalDominatingSet hT.1
    have h₄ : T.card ≤ G.upperTotalDominationNumber := card_le_upperTotalDominationNumber hT
    omega

theorem Iso.isWellTotallyDominated_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsWellTotallyDominated ↔ H.IsWellTotallyDominated := by
  refine ⟨fun hG S T hS hT ↦ ?_, fun hH S T hS hT ↦ ?_⟩
  · have himgS : e '' (e.symm '' S) = S := by ext w; simp
    have himgT : e '' (e.symm '' T) = T := by ext w; simp
    have hS' : G.IsMinimalTotalDominatingSet (e.symm '' S) :=
      (e.isMinimalTotalDominatingSet_image_iff (e.symm '' S)).mp (himgS.symm ▸ hS)
    have hT' : G.IsMinimalTotalDominatingSet (e.symm '' T) :=
      (e.isMinimalTotalDominatingSet_image_iff (e.symm '' T)).mp (himgT.symm ▸ hT)
    simpa [e.symm.injective.encard_image] using hG hS' hT'
  · simpa [e.injective.encard_image] using hH
      ((e.isMinimalTotalDominatingSet_image_iff S).mpr hS)
      ((e.isMinimalTotalDominatingSet_image_iff T).mpr hT)

/-- Any graph with an isolated vertex has no total dominating sets and is therefore vacuously
well-totally dominated. -/
theorem isWellTotallyDominated_of_not_hasNoIsolatedVertices {G : SimpleGraph V}
    (hG : ¬ G.HasNoIsolatedVertices) : G.IsWellTotallyDominated := fun _ _ hS _ ↦
  False.elim (hG hS.hasNoIsolatedVertices)

/-- Disjoint sums of isolate-free graphs are WTD iff each summand is WTD. -/
theorem HasNoIsolatedVertices.isWellTotallyDominated_sum_iff [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasNoIsolatedVertices) (hH : H.HasNoIsolatedVertices) :
    (G ⊕g H).IsWellTotallyDominated ↔ G.IsWellTotallyDominated ∧ H.IsWellTotallyDominated := by
  classical
  rw [isWellTotallyDominated_iff_finset, isWellTotallyDominated_iff_finset,
    isWellTotallyDominated_iff_finset]
  refine ⟨fun h ↦ ⟨fun S₁ T₁ hS₁ hT₁ ↦ ?_, fun S₂ T₂ hS₂ hT₂ ↦ ?_⟩, fun ⟨hGW, hHW⟩ S T hS hT ↦ ?_⟩
  · obtain ⟨B, hB⟩ := hH.exists_isMinimalTotalDominatingSet
    let B' := B.toFinite.toFinset
    have hB' : H.IsMinimalTotalDominatingSet (B' : Set W) := by
      simpa [B', Set.Finite.coe_toFinset] using hB
    have hSB : (G ⊕g H).IsMinimalTotalDominatingSet ((S₁.disjSum B' : Finset (V ⊕ W)) : Set _) := by
      rw [isMinimalTotalDominatingSet_sum_iff, preimage_inl_coe_disjSum_tds,
        preimage_inr_coe_disjSum_tds]
      exact ⟨hS₁, hB'⟩
    have hTB : (G ⊕g H).IsMinimalTotalDominatingSet ((T₁.disjSum B' : Finset (V ⊕ W)) : Set _) := by
      rw [isMinimalTotalDominatingSet_sum_iff, preimage_inl_coe_disjSum_tds,
        preimage_inr_coe_disjSum_tds]
      exact ⟨hT₁, hB'⟩
    have hcard := h hSB hTB
    simp only [Finset.card_disjSum] at hcard
    omega
  · obtain ⟨A, hA⟩ := hG.exists_isMinimalTotalDominatingSet
    let A' := A.toFinite.toFinset
    have hA' : G.IsMinimalTotalDominatingSet (A' : Set V) := by
      simpa [A', Set.Finite.coe_toFinset] using hA
    have hAS : (G ⊕g H).IsMinimalTotalDominatingSet ((A'.disjSum S₂ : Finset (V ⊕ W)) : Set _) := by
      rw [isMinimalTotalDominatingSet_sum_iff, preimage_inl_coe_disjSum_tds,
        preimage_inr_coe_disjSum_tds]
      exact ⟨hA', hS₂⟩
    have hAT : (G ⊕g H).IsMinimalTotalDominatingSet ((A'.disjSum T₂ : Finset (V ⊕ W)) : Set _) := by
      rw [isMinimalTotalDominatingSet_sum_iff, preimage_inl_coe_disjSum_tds,
        preimage_inr_coe_disjSum_tds]
      exact ⟨hA', hT₂⟩
    have hcard := h hAS hAT
    simp only [Finset.card_disjSum] at hcard
    omega
  · rw [← Finset.card_toLeft_add_card_toRight (u := S),
      ← Finset.card_toLeft_add_card_toRight (u := T)]
    have hSLR := (isMinimalTotalDominatingSet_sum_iff G H (S : Set (V ⊕ W))).mp hS
    have hTLR := (isMinimalTotalDominatingSet_sum_iff G H (T : Set (V ⊕ W))).mp hT
    rw [preimage_inl_coe_finset_tds, preimage_inr_coe_finset_tds] at hSLR hTLR
    have hL : S.toLeft.card = T.toLeft.card := hGW hSLR.1 hTLR.1
    have hR : S.toRight.card = T.toRight.card := hHW hSLR.2 hTLR.2
    omega

/-- Finite indexed disjoint unions of isolate-free graphs are WTD iff every summand is WTD. -/
theorem isWellTotallyDominated_sigmaGraph_iff_of_hasNoIsolatedVertices {ι : Type*} [Finite ι]
    {U : ι → Type*} [∀ i, Finite (U i)] {G : ∀ i, SimpleGraph (U i)}
    (hG : ∀ i, (G i).HasNoIsolatedVertices) :
    (sigmaGraph G).IsWellTotallyDominated ↔ ∀ i, (G i).IsWellTotallyDominated := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := fun i ↦ Fintype.ofFinite (U i)
  rw [isWellTotallyDominated_iff_finset]
  refine ⟨fun h i ↦ (isWellTotallyDominated_iff_finset).mpr fun S₁ T₁ hS₁ hT₁ ↦ ?_,
    fun h S T hS hT ↦ ?_⟩
  · choose base hbase using fun j ↦ (hG j).exists_isMinimalTotalDominatingSet
    let f : ∀ j, Finset (U j) := fun j ↦ if hj : j = i then hj ▸ S₁ else (base j).toFinite.toFinset
    let g : ∀ j, Finset (U j) := fun j ↦ if hj : j = i then hj ▸ T₁ else (base j).toFinite.toFinset
    have hf : (sigmaGraph G).IsMinimalTotalDominatingSet
        ((Finset.univ.sigma f : Finset (Σ j, U j)) : Set (Σ j, U j)) := by
      rw [isMinimalTotalDominatingSet_sigmaGraph_iff]
      intro j
      have hpre :
          Sigma.mk j ⁻¹' ((Finset.univ.sigma f : Finset _) : Set _) = (f j : Set (U j)) := by
        ext; simp
      rw [hpre]
      by_cases hj : j = i
      · subst hj; simpa [f] using hS₁
      · simpa [f, hj] using hbase j
    have hg : (sigmaGraph G).IsMinimalTotalDominatingSet
        ((Finset.univ.sigma g : Finset (Σ j, U j)) : Set (Σ j, U j)) := by
      rw [isMinimalTotalDominatingSet_sigmaGraph_iff]
      intro j
      have hpre :
          Sigma.mk j ⁻¹' ((Finset.univ.sigma g : Finset _) : Set _) = (g j : Set (U j)) := by
        ext; simp
      rw [hpre]
      by_cases hj : j = i
      · subst hj; simpa [g] using hT₁
      · simpa [g, hj] using hbase j
    have hcard := h hf hg
    simp only [Finset.card_sigma] at hcard
    have hsum : ∑ j ∈ Finset.univ.erase i, (f j).card =
        ∑ j ∈ Finset.univ.erase i, (g j).card :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [f, g, hji]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (f j).card) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (g j).card) (Finset.mem_univ i), hsum] at hcard
    have heq : (f i).card = (g i).card := by omega
    simpa [f, g] using heq
  · have hSfib := (isMinimalTotalDominatingSet_sigmaGraph_iff G (S : Set (Σ i, U i))).mp hS
    have hTfib := (isMinimalTotalDominatingSet_sigmaGraph_iff G (T : Set (Σ i, U i))).mp hT
    have hSsum : S.card = ∑ i : ι, (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := by
      rw [← Finset.card_sigma]
      congr 1; apply Finset.coe_injective; rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    have hTsum : T.card = ∑ i : ι, (T.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := by
      rw [← Finset.card_sigma]
      congr 1; apply Finset.coe_injective; rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    rw [hSsum, hTsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := (isWellTotallyDominated_iff_finset).mp (h i)
    refine hi (S := S.preimage (Sigma.mk i) sigma_mk_injective.injOn)
      (T := T.preimage (Sigma.mk i) sigma_mk_injective.injOn) ?_ ?_
    · convert hSfib i using 1; ext; simp
    · convert hTfib i using 1; ext; simp

/-- Every finite complete graph is well-totally dominated. -/
theorem isWellTotallyDominated_top [Finite V] : (⊤ : SimpleGraph V).IsWellTotallyDominated := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hnt : Nontrivial V
  · have hlow : 2 ≤ (⊤ : SimpleGraph V).upperTotalDominationNumber := by
      simpa [totalDominationNumber_top] using
        totalDominationNumber_le_upperTotalDominationNumber
          (V := V) PaperLib.SimpleGraph.HasNoIsolatedVertices.top
    have hup : (⊤ : SimpleGraph V).upperTotalDominationNumber ≤ 2 := by
      obtain ⟨S, hS, hcard⟩ :=
        exists_isMinimalTotalDominatingSet_card_eq_upperTotalDominationNumber
          (V := V) PaperLib.SimpleGraph.HasNoIsolatedVertices.top
      rw [← hcard]
      by_contra! hgt
      obtain ⟨u, huS, v, hvS, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      obtain ⟨w, hwS, hwu, hwv⟩ : ∃ w ∈ S, w ≠ u ∧ w ≠ v := by
        have hne : (S.erase u |>.erase v).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hc := congrArg Finset.card hemp
          simp [Finset.card_erase_of_mem, huS, hvS, huv.symm] at hc
          omega
        obtain ⟨w, hw⟩ := hne
        simp only [Finset.mem_erase] at hw
        exact ⟨w, hw.2.2, hw.2.1, hw.1⟩
      have hdom : IsTotalDominatingSet (⊤ : SimpleGraph V) ((S.erase w : Finset V) : Set V) := by
        intro x
        by_cases hxu : x = u
        · exact ⟨v, by simp [hwv.symm, hvS], by simp [hxu, huv]⟩
        · exact ⟨u, by simp [hwu.symm, huS], by simp [hxu]⟩
      have hnot := ((isMinimalTotalDominatingSet_iff_not_sdiff _ _).mp hS).2 w
        (Finset.mem_coe.mpr hwS)
      rw [← Finset.coe_singleton, ← Finset.coe_sdiff] at hnot
      have hser : S \ {w} = S.erase w := by ext; simp [and_comm]
      rw [hser] at hnot
      exact hnot hdom
    rw [isWellTotallyDominated_iff_totalDominationNumber_eq_upperTotalDominationNumber
      PaperLib.SimpleGraph.HasNoIsolatedVertices.top, totalDominationNumber_top]
    omega
  · rw [not_nontrivial_iff_subsingleton] at hnt
    by_cases hne : Nonempty V
    · exact isWellTotallyDominated_of_not_hasNoIsolatedVertices fun hiso ↦
        let ⟨v⟩ := hne; let ⟨w, hw⟩ := hiso v; hw.ne (Subsingleton.elim v w)
    · intro S T _ _
      rw [not_nonempty_iff] at hne
      rw [Set.eq_empty_of_isEmpty S, Set.eq_empty_of_isEmpty T]

/-- Every finite star graph is well-totally dominated. -/
theorem isWellTotallyDominated_starGraph [Finite V] (r : V) :
    (starGraph r).IsWellTotallyDominated := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hnt : Nontrivial V
  · have hlow : 2 ≤ (starGraph r).upperTotalDominationNumber := by
      simpa [totalDominationNumber_starGraph r] using
        totalDominationNumber_le_upperTotalDominationNumber
          (G := starGraph r) (PaperLib.SimpleGraph.HasNoIsolatedVertices.starGraph r)
    have hup : (starGraph r).upperTotalDominationNumber ≤ 2 := by
      obtain ⟨S, hS, hcard⟩ :=
        exists_isMinimalTotalDominatingSet_card_eq_upperTotalDominationNumber
          (G := starGraph r) (PaperLib.SimpleGraph.HasNoIsolatedVertices.starGraph r)
      rw [← hcard]
      obtain ⟨l, hlr⟩ := exists_ne r
      have hrS : r ∈ S := by
        obtain ⟨u, huS, hlu⟩ := hS.1 l
        rw [starGraph_adj] at hlu
        rcases hlu with ⟨_, rfl | rfl⟩
        · exact absurd rfl hlr
        · exact huS
      obtain ⟨u, huS, hru⟩ := hS.1 r
      have hur : u ≠ r := ((starGraph r).ne_of_adj hru).symm
      have hsub : (({r, u} : Finset V) : Set V) ⊆ (S : Set V) := by
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdom : IsTotalDominatingSet (starGraph r) (({r, u} : Finset V) : Set V) := by
        intro v
        by_cases hvr : v = r
        · exact ⟨u, by simp, hvr ▸ hru⟩
        · exact ⟨r, by simp, starGraph_center_adj' (Ne.symm hvr)⟩
      have heq := hS.2 _ hdom hsub
      have hfeq : ({r, u} : Finset V) = S := Finset.coe_injective heq
      rw [← hfeq, Finset.card_pair hur.symm]
    rw [isWellTotallyDominated_iff_totalDominationNumber_eq_upperTotalDominationNumber
      (PaperLib.SimpleGraph.HasNoIsolatedVertices.starGraph r), totalDominationNumber_starGraph r]
    omega
  · rw [not_nontrivial_iff_subsingleton] at hnt
    by_cases hne : Nonempty V
    · exact isWellTotallyDominated_of_not_hasNoIsolatedVertices fun hiso ↦
        let ⟨v⟩ := hne; let ⟨w, hw⟩ := hiso v; hw.ne (Subsingleton.elim v w)
    · intro S T _ _
      rw [not_nonempty_iff] at hne
      rw [Set.eq_empty_of_isEmpty S, Set.eq_empty_of_isEmpty T]

/-- Positive witness: `pathGraph 4` ($P_4$) is well-totally dominated. -/
theorem isWellTotallyDominated_pathGraph_four : (pathGraph 4).IsWellTotallyDominated := by
  rw [isWellTotallyDominated_iff_finset]
  intro S T hS hT
  have hmem : ∀ A : Finset (Fin 4),
      (pathGraph 4).IsMinimalTotalDominatingSet (A : Set (Fin 4)) → A = {1, 2} := by
    intro A hA
    have h1 : (1 : Fin 4) ∈ A := by
      obtain ⟨u, hu, hadj⟩ := hA.1 0
      fin_cases u <;> simp_all [pathGraph_adj]
    have h2 : (2 : Fin 4) ∈ A := by
      obtain ⟨u, hu, hadj⟩ := hA.1 3
      fin_cases u <;> simp_all [pathGraph_adj]
    have hsub : (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) ⊆ (A : Set (Fin 4)) := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have hdom :
        IsTotalDominatingSet (pathGraph 4) (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro v; fin_cases v
      · exact ⟨1, by simp, by decide⟩
      · exact ⟨2, by simp, by decide⟩
      · exact ⟨1, by simp, by decide⟩
      · exact ⟨2, by simp, by decide⟩
    exact Finset.coe_injective (hA.2 _ hdom hsub).symm
  rw [hmem S hS, hmem T hT]

/-- Negative witness: `pathGraph 5` ($P_5$) is not well-totally dominated (admitting minimal
total dominating sets `{1, 2, 3}` of size `3` and `{0, 1, 3, 4}` of size `4`). -/
theorem not_isWellTotallyDominated_pathGraph_five : ¬ (pathGraph 5).IsWellTotallyDominated := by
  rw [isWellTotallyDominated_iff_finset]
  push Not
  have h1 :
      (pathGraph 5).IsMinimalTotalDominatingSet (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
    rw [isMinimalTotalDominatingSet_iff_not_sdiff]
    refine ⟨fun v ↦ ?_, fun u hu hdom ↦ ?_⟩
    · fin_cases v
      · exact ⟨1, by simp, by decide⟩
      · exact ⟨2, by simp, by decide⟩
      · exact ⟨1, by simp, by decide⟩
      · exact ⟨2, by simp, by decide⟩
      · exact ⟨3, by simp, by decide⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · obtain ⟨w, hw, hadj⟩ := hdom 0; fin_cases w <;> simp_all [pathGraph_adj]
      · obtain ⟨w, hw, hadj⟩ := hdom 1; fin_cases w <;> simp_all [pathGraph_adj]
      · obtain ⟨w, hw, hadj⟩ := hdom 4; fin_cases w <;> simp_all [pathGraph_adj]
  have h2 : (pathGraph 5).IsMinimalTotalDominatingSet
      (({0, 1, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
    rw [isMinimalTotalDominatingSet_iff_not_sdiff]
    refine ⟨fun v ↦ ?_, fun u hu hdom ↦ ?_⟩
    · fin_cases v
      · exact ⟨1, by simp, by decide⟩
      · exact ⟨0, by simp, by decide⟩
      · exact ⟨1, by simp, by decide⟩
      · exact ⟨4, by simp, by decide⟩
      · exact ⟨3, by simp, by decide⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · obtain ⟨w, hw, hadj⟩ := hdom 1; fin_cases w <;> simp_all [pathGraph_adj]
      · obtain ⟨w, hw, hadj⟩ := hdom 0; fin_cases w <;> simp_all [pathGraph_adj]
      · obtain ⟨w, hw, hadj⟩ := hdom 4; fin_cases w <;> simp_all [pathGraph_adj]
      · obtain ⟨w, hw, hadj⟩ := hdom 3; fin_cases w <;> simp_all [pathGraph_adj]
  exact ⟨{1, 2, 3}, {0, 1, 3, 4}, h1, h2, by decide⟩

end WellTotallyDominated

end SimpleGraph
