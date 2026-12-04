module

public import PaperLib.Combinatorics.Domination.Independent
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SimpleGraph.Irredundance.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Combinatorics.SimpleGraph.SuperDomination.Basic

/-!
# Maximal Irredundance, Dominating Grundy Sequences, and the Extended Domination Chain

Reusable domination-chain combinatorics on canonical Mathlib `SimpleGraph` and upstream
`PaperLib` irredundance, minimal domination, independent domination, and Grundy domination
carriers under standard Lean axioms, establishing:
- maximal irredundant sets (`SimpleGraph.IsMaximalIrredundantSet`), minimal-vs-irredundant
  characterization, and the lower irredundance number $\mathrm{ir}(G)$
  (`SimpleGraph.lowerIrredundanceNumber`);
- dominating Grundy sequences (`SimpleGraph.IsDominatingGrundySeq`), irredundant enumerations,
  and the degree bound $\gamma_{\mathrm{gr}}(G) \le |V| - \delta(G)$;
- the seven-parameter extended domination chain
  $$\mathrm{ir}(G) \le \gamma(G) \le i_{\mathrm{dom}}(G) \le \alpha(G) \le \Gamma(G) \le
    \mathrm{IR}(G) \le \gamma_{\mathrm{gr}}(G);$$
- the collapse $\alpha(G) = \Gamma(G) = \mathrm{IR}(G)$ on finite bipartite graphs
  (Cockayne–Favaron–Payan–Thomason) and finite chordal graphs (Jacobson–Peters), together with
  sharp non-bipartite non-chordal separation on the triangular prism $K_3 \mathbin{\square} K_2$.

## Main declarations

- **Private neighborhood helpers and maximal irredundance**:
  `SimpleGraph.privateNeighborSet_singleton`, `SimpleGraph.exists_isIrredundantSet_not_isIndepSet`,
  `SimpleGraph.IsMaximalIrredundantSet`, `SimpleGraph.isMaximalIrredundantSet_def`,
  `SimpleGraph.isMaximalIrredundantSet_iff`, `SimpleGraph.IsMaximalIrredundantSet.isIrredundantSet`,
  `SimpleGraph.Iso.isMaximalIrredundantSet_image_iff`,
  `SimpleGraph.IsIrredundantSet.exists_subset_isMaximalIrredundantSet`,
  `SimpleGraph.IsIRSet.isMaximalIrredundantSet`.
- **Minimal and independent dominating set characterizations**:
  `SimpleGraph.IsMinimalDominatingSet.isDominatingSet`,
  `SimpleGraph.isMinimalDominatingSet_iff_isDominatingSet_and_isIrredundantSet`,
  `SimpleGraph.IsMinimalDominatingSet.isIrredundantSet`,
  `SimpleGraph.IsMinimalDominatingSet.isMaximalIrredundantSet`,
  `SimpleGraph.IsIndepDominatingSet.isMinimalDominatingSet`,
  `SimpleGraph.IsIndepSet.exists_subset_isIndepDominatingSet`.
- **Domination-chain invariants and `ncard` API**:
  `SimpleGraph.lowerIrredundanceNumber`, `SimpleGraph.lowerIrredundanceNumber_def`,
  `SimpleGraph.Iso.lowerIrredundanceNumber_eq`, `SimpleGraph.lowerIrredundanceNumber_le_ncard`,
  `SimpleGraph.exists_isMaximalIrredundantSet_ncard_eq_lowerIrredundanceNumber`,
  `SimpleGraph.indepDominationNumber_le_ncard`,
  `SimpleGraph.exists_isIndepDominatingSet_ncard_eq_indepDominationNumber`,
  `SimpleGraph.exists_isMinimalDominatingSet_ncard_eq_upperDominationNumber`,
  `SimpleGraph.IsMinimalDominatingSet.ncard_le_upperDominationNumber`,
  `SimpleGraph.upperDominationNumber_le_iff`,
  `SimpleGraph.exists_isMaximalIrredundantSet_ncard_eq_irNumber`,
  `SimpleGraph.IsMaximalIrredundantSet.ncard_le_irNumber`,
  `SimpleGraph.irNumber_eq_sSup_isMaximalIrredundantSet`, `SimpleGraph.irNumber_le_iff`.
- **Dominating Grundy sequences and degree bound**: `SimpleGraph.IsDominatingGrundySeq`,
  `SimpleGraph.isDominatingGrundySeq_def`, `SimpleGraph.isDominatingGrundySeq_iff`,
  `SimpleGraph.IsGrundySeq.exists_append_isDominatingGrundySeq`,
  `SimpleGraph.exists_isDominatingGrundySeq_length_eq`,
  `SimpleGraph.grundyDominationNumber_eq_sSup_isDominatingGrundySeq`,
  `SimpleGraph.IsIrredundantSet.exists_isGrundySeq_length_eq`,
  `SimpleGraph.grundyDominationNumber_le_card_sub_minDegree`.
- **Extended domination chain and top-three collapse**:
  `SimpleGraph.lowerIrredundanceNumber_le_dominationNumber`,
  `SimpleGraph.indepNum_le_upperDominationNumber`,
  `SimpleGraph.upperDominationNumber_le_irNumber`,
  `SimpleGraph.irNumber_le_grundyDominationNumber`, `SimpleGraph.domination_chain`,
  `SimpleGraph.IsBipartite.indepNum_eq_irNumber`,
  `SimpleGraph.IsBipartite.indepNum_eq_upperDominationNumber`,
  `SimpleGraph.IsBipartite.upperDominationNumber_eq_irNumber`,
  `SimpleGraph.IsChordal.indepNum_eq_irNumber`,
  `SimpleGraph.IsChordal.indepNum_eq_upperDominationNumber`,
  `SimpleGraph.IsChordal.upperDominationNumber_eq_irNumber`,
  `SimpleGraph.not_isBipartite_top_fin_three_boxProd_top_fin_two`,
  `SimpleGraph.not_isChordal_top_fin_three_boxProd_top_fin_two`,
  `SimpleGraph.indepNum_top_fin_three_boxProd_top_fin_two`,
  `SimpleGraph.upperDominationNumber_top_fin_three_boxProd_top_fin_two`,
  `SimpleGraph.irNumber_top_fin_three_boxProd_top_fin_two`.
-/

public section

namespace SimpleGraph

/-! ### 1. Private Neighbor Helpers, Witnesses, and Maximal Irredundant Sets -/

section MaximalIrredundance

variable {V W : Type*}

@[simp]
lemma privateNeighborSet_singleton (G : SimpleGraph V) (v : V) :
    PaperLib.SimpleGraph.privateNeighborSet G v {v} = G.closedNeighborSet v := by
  ext w; simp

/-- Non-degenerate positive witness: on `pathGraph 4`, the adjacent middle pair `{1, 2}` is
irredundant yet not independent. -/
theorem exists_isIrredundantSet_not_isIndepSet :
    ∃ S : Set (Fin 4), PaperLib.SimpleGraph.IsIrredundantSet (pathGraph 4) S ∧
      ¬ (pathGraph 4).IsIndepSet S := by
  refine ⟨{1, 2}, (PaperLib.SimpleGraph.isIrredundantSet_iff (pathGraph 4) {1,
    2}).mpr fun x hx ↦ ?_,
    fun hI ↦ @hI 1 (by simp) 2 (by simp) (by decide) (pathGraph_adj.mpr (Or.inl rfl))⟩
  rcases hx with rfl | rfl
  · refine ⟨0, (PaperLib.SimpleGraph.mem_privateNeighborSet (pathGraph 4) 1 0 {1, 2}).mpr
      ⟨?_, ?_, ?_⟩⟩
    · exact Or.inr (pathGraph_adj.mpr (Or.inr rfl))
    · intro h0; exfalso; rcases h0 with h | h <;> exact absurd h (by decide)
    · intro y hy hne hadj
      have hy2 : y = 2 := by simpa [hne] using hy
      subst hy2; rw [pathGraph_adj] at hadj; omega
  · refine ⟨3, (PaperLib.SimpleGraph.mem_privateNeighborSet (pathGraph 4) 2 3 {1, 2}).mpr
      ⟨?_, ?_, ?_⟩⟩
    · exact Or.inr (pathGraph_adj.mpr (Or.inl rfl))
    · intro h3; exfalso; rcases h3 with h | h <;> exact absurd h (by decide)
    · intro y hy hne hadj
      have hy1 : y = 1 := by simpa [hne] using hy
      subst hy1; rw [pathGraph_adj] at hadj; omega

/-- A vertex set `S` is **maximal irredundant** in `G` if `S` is inclusion-maximal among
irredundant sets of `G`. -/
def IsMaximalIrredundantSet (G : SimpleGraph V) (S : Set V) : Prop :=
  Maximal (PaperLib.SimpleGraph.IsIrredundantSet G) S

lemma isMaximalIrredundantSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMaximalIrredundantSet S = Maximal (PaperLib.SimpleGraph.IsIrredundantSet G) S := by rfl

@[grind =]
theorem isMaximalIrredundantSet_iff {G : SimpleGraph V} {S : Set V} :
    G.IsMaximalIrredundantSet S ↔
      PaperLib.SimpleGraph.IsIrredundantSet G S ∧
        ∀ ⦃T : Set V⦄, PaperLib.SimpleGraph.IsIrredundantSet G T → S ⊆ T → S = T :=
  maximal_subset_iff

lemma IsMaximalIrredundantSet.isIrredundantSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMaximalIrredundantSet S) : PaperLib.SimpleGraph.IsIrredundantSet G S := hS.prop

private lemma isMaximalIrredundantSet_image_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} (hS : G.IsMaximalIrredundantSet S) :
    H.IsMaximalIrredundantSet (e '' S) := by
  rw [isMaximalIrredundantSet_iff] at hS ⊢
  refine ⟨(PaperLib.SimpleGraph.Iso.isIrredundantSet_image_iff e S).mpr hS.1, fun T hT hST ↦ ?_⟩
  have hsub : S ⊆ e.symm '' T := fun x hx ↦ ⟨e x, hST (Set.mem_image_of_mem e hx), by simp⟩
  rw [hS.2 ((PaperLib.SimpleGraph.Iso.isIrredundantSet_image_iff e.symm T).mpr hT) hsub,
    Set.image_image]
  ext w; simp

/-- Graph isomorphisms preserve and reflect maximal irredundant sets. -/
theorem Iso.isMaximalIrredundantSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsMaximalIrredundantSet (e '' S) ↔ G.IsMaximalIrredundantSet S := by
  refine ⟨fun h ↦ ?_, isMaximalIrredundantSet_image_imp e⟩
  have hS : e.symm '' (e '' S) = S := by rw [Set.image_image]; simp
  exact hS ▸ isMaximalIrredundantSet_image_imp e.symm h

/-- On a finite vertex type, every irredundant set extends to a maximal irredundant superset. -/
theorem IsIrredundantSet.exists_subset_isMaximalIrredundantSet [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : PaperLib.SimpleGraph.IsIrredundantSet G S) :
    ∃ T : Set V, S ⊆ T ∧ G.IsMaximalIrredundantSet T :=
  exists_maximal_ge_of_wellFoundedGT (PaperLib.SimpleGraph.IsIrredundantSet G) S hS

/-- Every `IR(G)`-set is maximal irredundant in `G`. -/
lemma IsIRSet.isMaximalIrredundantSet [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : PaperLib.SimpleGraph.IsIRSet G S) : G.IsMaximalIrredundantSet S :=
  isMaximalIrredundantSet_iff.mpr ⟨hS.isIrredundantSet, fun _ hT hST ↦ hS.eq_of_subset hST hT⟩

end MaximalIrredundance

/-! ### 2. Minimal and Independent Dominating Set Characterizations -/

section MinimalAndIndepDomination

variable {V : Type*}

lemma IsMinimalDominatingSet.isDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : PaperLib.SimpleGraph.IsMinimalDominatingSet G D) : G.IsDominatingSet D := hD.1

/-- A subset `D` is a minimal dominating set of `G` if and only if `D` is both dominating and
irredundant in `G`. -/
theorem isMinimalDominatingSet_iff_isDominatingSet_and_isIrredundantSet
    {G : SimpleGraph V} {D : Set V} :
    PaperLib.SimpleGraph.IsMinimalDominatingSet G D ↔
      G.IsDominatingSet D ∧ PaperLib.SimpleGraph.IsIrredundantSet G D := by
  rw [PaperLib.SimpleGraph.isMinimalDominatingSet_iff_not_sdiff,
    PaperLib.SimpleGraph.isIrredundantSet_iff]
  refine and_congr_right fun hD ↦ forall₂_congr fun x _ ↦ ?_
  rw [G.isDominatingSet_iff_setClosedNeighborSet_eq_univ (D \ {x}),
    PaperLib.SimpleGraph.privateNeighborSet_def]
  have hD_univ := (G.isDominatingSet_iff_setClosedNeighborSet_eq_univ D).mp hD
  refine ⟨fun hne ↦ ?_, fun ⟨w, hw⟩ heq ↦ hw.2 (heq ▸ Set.mem_univ w)⟩
  obtain ⟨w, hw⟩ := Set.nonempty_compl.mpr hne
  refine ⟨w, ?_, hw⟩
  have hwD : w ∈ G.setClosedNeighborSet D := hD_univ ▸ Set.mem_univ w
  rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet] at hwD
  obtain ⟨z, hzD, hwz⟩ := Set.mem_iUnion₂.mp hwD
  by_cases hzx : z = x
  · exact hzx ▸ hwz
  · rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet] at hw
    exact (hw (Set.mem_iUnion₂.mpr ⟨z, ⟨hzD, hzx⟩, hwz⟩)).elim

lemma IsMinimalDominatingSet.isIrredundantSet {G : SimpleGraph V} {D : Set V}
    (hD : PaperLib.SimpleGraph.IsMinimalDominatingSet G D) :
    PaperLib.SimpleGraph.IsIrredundantSet G D :=
  (isMinimalDominatingSet_iff_isDominatingSet_and_isIrredundantSet.mp hD).2

/-- Every minimal dominating set of `G` is a maximal irredundant set of `G`. -/
theorem IsMinimalDominatingSet.isMaximalIrredundantSet {G : SimpleGraph V} {D : Set V}
    (hD : PaperLib.SimpleGraph.IsMinimalDominatingSet G D) : G.IsMaximalIrredundantSet D := by
  rw [isMaximalIrredundantSet_def, Set.maximal_iff_forall_insert fun _ _ ht hst ↦ ht.mono hst]
  refine ⟨IsMinimalDominatingSet.isIrredundantSet hD, fun z hz hIr ↦ ?_⟩
  obtain ⟨w, hw⟩ :=
    (PaperLib.SimpleGraph.isIrredundantSet_iff G (insert z D)).mp hIr z (Set.mem_insert z D)
  rw [PaperLib.SimpleGraph.privateNeighborSet_def, Set.insert_sdiff_self_of_notMem hz,
    (G.isDominatingSet_iff_setClosedNeighborSet_eq_univ D).mp
      (IsMinimalDominatingSet.isDominatingSet hD)] at hw
  exact hw.2 trivial

/-- Every independent dominating set of `G` is a minimal dominating set of `G`. -/
theorem IsIndepDominatingSet.isMinimalDominatingSet {G : SimpleGraph V} {I : Set V}
    (hI : G.IsIndepDominatingSet I) : PaperLib.SimpleGraph.IsMinimalDominatingSet G I :=
  isMinimalDominatingSet_iff_isDominatingSet_and_isIrredundantSet.mpr
    ⟨hI.2, PaperLib.SimpleGraph.IsIndepSet.isIrredundantSet hI.1⟩

/-- On a finite vertex type, every independent set extends to an independent dominating superset. -/
theorem IsIndepSet.exists_subset_isIndepDominatingSet [Finite V] {G : SimpleGraph V}
    {I : Set V} (hI : G.IsIndepSet I) :
    ∃ I₀ : Set V, I ⊆ I₀ ∧ G.IsIndepDominatingSet I₀ := by
  obtain ⟨I₀, hsub, hmax⟩ := exists_maximal_ge_of_wellFoundedGT G.IsIndepSet I hI
  exact ⟨I₀, hsub, (isIndepDominatingSet_iff_maximal_isIndepSet G I₀).mpr hmax⟩

end MinimalAndIndepDomination

/-! ### 3. Lower Irredundance Number and `ncard` Invariant API -/

section Invariants

variable {V W : Type*}

/-- The **lower irredundance number** $\mathrm{ir}(G)$: the minimum cardinality of a finite maximal
irredundant set in `G`. -/
noncomputable def lowerIrredundanceNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ G.IsMaximalIrredundantSet S ∧ S.ncard = k}

lemma lowerIrredundanceNumber_def (G : SimpleGraph V) : G.lowerIrredundanceNumber =
    sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ G.IsMaximalIrredundantSet S ∧ S.ncard = k} := by rfl

private lemma ncard_set_eq_of_iso {P : SimpleGraph V → Set V → Prop}
    {Q : SimpleGraph W → Set W → Prop} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (he : ∀ S : Set V, Q H (e '' S) ↔ P G S) (hsym : ∀ T : Set W, P G (e.symm '' T) ↔ Q H T) :
    {k : ℕ | ∃ S : Set V, S.Finite ∧ P G S ∧ S.ncard = k} =
      {k : ℕ | ∃ T : Set W, T.Finite ∧ Q H T ∧ T.ncard = k} := by
  ext k
  exact ⟨fun ⟨S, hfin, hP, hc⟩ ↦ ⟨e '' S, hfin.image e, (he S).mpr hP,
    (Set.ncard_image_of_injective S e.injective).trans hc⟩,
    fun ⟨T, hfin, hQ, hc⟩ ↦ ⟨e.symm '' T, hfin.image e.symm, (hsym T).mpr hQ,
      (Set.ncard_image_of_injective T e.symm.injective).trans hc⟩⟩

/-- Graph isomorphisms preserve the lower irredundance number. -/
theorem Iso.lowerIrredundanceNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.lowerIrredundanceNumber = H.lowerIrredundanceNumber := by
  rw [lowerIrredundanceNumber_def, lowerIrredundanceNumber_def]
  exact congrArg sInf (ncard_set_eq_of_iso e e.isMaximalIrredundantSet_image_iff
    e.symm.isMaximalIrredundantSet_image_iff)

lemma lowerIrredundanceNumber_le_ncard {G : SimpleGraph V} {S : Set V}
    (hfin : S.Finite) (hS : G.IsMaximalIrredundantSet S) :
    G.lowerIrredundanceNumber ≤ S.ncard := by
  rw [lowerIrredundanceNumber_def]
  exact Nat.sInf_le ⟨S, hfin, hS, rfl⟩

private lemma bddAbove_ncard_setOf [Finite V] (P : Set V → Prop) :
    BddAbove {k : ℕ | ∃ S : Set V, S.Finite ∧ P S ∧ S.ncard = k} :=
  ⟨Nat.card V, fun _ ⟨S, _, _, hc⟩ ↦ hc ▸
    (Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)).trans_eq (Set.ncard_univ V)⟩

private lemma nonempty_maximalIrredundant_ncard [Finite V] (G : SimpleGraph V) :
    {k : ℕ | ∃ S : Set V, S.Finite ∧ G.IsMaximalIrredundantSet S ∧ S.ncard = k}.Nonempty :=
  let ⟨S, _, hS⟩ :=
    IsIrredundantSet.exists_subset_isMaximalIrredundantSet
      (PaperLib.SimpleGraph.isIrredundantSet_empty G)
  ⟨S.ncard, S, Set.toFinite S, hS, rfl⟩

/-- Every finite graph admits a maximal irredundant set attaining $\mathrm{ir}(G)$. -/
theorem exists_isMaximalIrredundantSet_ncard_eq_lowerIrredundanceNumber [Finite V]
    (G : SimpleGraph V) :
    ∃ S : Set V, G.IsMaximalIrredundantSet S ∧ S.ncard = G.lowerIrredundanceNumber := by
  rw [lowerIrredundanceNumber_def]
  obtain ⟨S, -, hS, hc⟩ := Nat.sInf_mem (nonempty_maximalIrredundant_ncard G)
  exact ⟨S, hS, hc⟩

lemma indepDominationNumber_le_ncard {G : SimpleGraph V} {I : Set V}
    (hfin : I.Finite) (hI : G.IsIndepDominatingSet I) :
    G.indepDominationNumber ≤ I.ncard := by
  rw [Set.ncard_eq_toFinset_card I hfin]
  exact G.indepDominationNumber_le_of_isIndepDominatingSet
    (by simpa [Set.Finite.coe_toFinset] using hI)

/-- Every finite graph admits an independent dominating set attaining $i_{\mathrm{dom}}(G)$. -/
theorem exists_isIndepDominatingSet_ncard_eq_indepDominationNumber [Finite V]
    (G : SimpleGraph V) :
    ∃ I : Set V, G.IsIndepDominatingSet I ∧ I.ncard = G.indepDominationNumber := by
  obtain ⟨I, hI, hc⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
  exact ⟨(I : Set V), hI, (Set.ncard_coe_finset I).trans hc⟩

/-- Every finite graph admits a minimal dominating set attaining $\Gamma(G)$. -/
theorem exists_isMinimalDominatingSet_ncard_eq_upperDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ D : Set V, PaperLib.SimpleGraph.IsMinimalDominatingSet G D ∧
      D.ncard = PaperLib.SimpleGraph.upperDominationNumber G := by
  obtain ⟨D, hD, hc⟩ :=
    PaperLib.SimpleGraph.exists_isMinimalDominatingSet_card_eq_upperDominationNumber G
  exact ⟨(D : Set V), hD, (Set.ncard_coe_finset D).trans hc⟩

lemma IsMinimalDominatingSet.ncard_le_upperDominationNumber [Fintype V] {G : SimpleGraph V}
    {D : Set V} (hD : PaperLib.SimpleGraph.IsMinimalDominatingSet G D) :
    D.ncard ≤ PaperLib.SimpleGraph.upperDominationNumber G := by
  classical
  let s : Finset V := D.toFinset
  have hs : PaperLib.SimpleGraph.IsMinimalDominatingSet G (s : Set V) := by simpa [s] using hD
  rw [← Set.coe_toFinset D, Set.ncard_coe_finset]
  exact PaperLib.SimpleGraph.card_le_upperDominationNumber hs

lemma upperDominationNumber_le_iff [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    PaperLib.SimpleGraph.upperDominationNumber G ≤ n ↔
      ∀ D : Set V, PaperLib.SimpleGraph.IsMinimalDominatingSet G D → D.ncard ≤ n := by
  refine ⟨fun h D hD ↦ (IsMinimalDominatingSet.ncard_le_upperDominationNumber hD).trans h,
    fun h ↦ ?_⟩
  obtain ⟨D, hD, hcard⟩ := G.exists_isMinimalDominatingSet_ncard_eq_upperDominationNumber
  exact hcard ▸ h D hD

/-- Every finite graph admits a maximal irredundant set attaining $\mathrm{IR}(G)$. -/
theorem exists_isMaximalIrredundantSet_ncard_eq_irNumber [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsMaximalIrredundantSet S ∧ S.ncard = PaperLib.SimpleGraph.irNumber G := by
  obtain ⟨S, hS, hc⟩ := PaperLib.SimpleGraph.exists_isIrredundantSet_ncard_eq_irNumber G
  exact ⟨S, IsIRSet.isMaximalIrredundantSet ((PaperLib.SimpleGraph.isIRSet_iff G S).mpr ⟨hS, hc⟩),
    hc⟩

lemma IsMaximalIrredundantSet.ncard_le_irNumber [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsMaximalIrredundantSet S) :
    S.ncard ≤ PaperLib.SimpleGraph.irNumber G :=
  PaperLib.SimpleGraph.ncard_le_irNumber hS.isIrredundantSet

/-- On a finite vertex type, $\mathrm{IR}(G)$ equals the maximum cardinality over maximal
irredundant sets. -/
theorem irNumber_eq_sSup_isMaximalIrredundantSet [Finite V] (G : SimpleGraph V) :
    PaperLib.SimpleGraph.irNumber G =
      sSup {k : ℕ | ∃ S : Set V, S.Finite ∧ G.IsMaximalIrredundantSet S ∧ S.ncard = k} := by
  obtain ⟨S, hS, hc⟩ := G.exists_isMaximalIrredundantSet_ncard_eq_irNumber
  exact le_antisymm (hc ▸ le_csSup (bddAbove_ncard_setOf _) ⟨S, Set.toFinite S, hS, rfl⟩)
    (csSup_le (nonempty_maximalIrredundant_ncard G)
      fun _ ⟨T, _, hT, hTc⟩ ↦ hTc ▸ hT.ncard_le_irNumber)

lemma irNumber_le_iff [Finite V] (G : SimpleGraph V) (n : ℕ) :
    PaperLib.SimpleGraph.irNumber G ≤ n ↔
      ∀ S : Set V, PaperLib.SimpleGraph.IsIrredundantSet G S → S.ncard ≤ n := by
  refine ⟨fun h S hS ↦ (PaperLib.SimpleGraph.ncard_le_irNumber hS).trans h, fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := PaperLib.SimpleGraph.exists_isIrredundantSet_ncard_eq_irNumber G
  exact hcard ▸ h S hS

end Invariants

/-! ### 4. Dominating Grundy Sequences, Irredundant Enumerations, and the Degree Bound -/

section GrundyDomSeq

variable {V : Type*}

/-- A vertex list `S` is a **dominating Grundy sequence** of `G` if `S` is a Grundy sequence whose
underlying vertex set dominates `G`. -/
def IsDominatingGrundySeq (G : SimpleGraph V) (S : List V) : Prop :=
  G.IsGrundySeq S ∧ G.IsDominatingSet {v | v ∈ S}

lemma isDominatingGrundySeq_def (G : SimpleGraph V) (S : List V) :
    G.IsDominatingGrundySeq S = (G.IsGrundySeq S ∧ G.IsDominatingSet {v | v ∈ S}) := by rfl

@[simp, grind =]
lemma isDominatingGrundySeq_iff {G : SimpleGraph V} {S : List V} :
    G.IsDominatingGrundySeq S ↔ G.IsGrundySeq S ∧ G.IsDominatingSet {v | v ∈ S} := by
  rw [isDominatingGrundySeq_def]

private lemma exists_append_isDominatingGrundySeq_aux [Finite V] {G : SimpleGraph V} :
    ∀ k : ℕ, ∀ {S : List V}, G.IsGrundySeq S → Nat.card V - S.length = k →
      ∃ T : List V, G.IsDominatingGrundySeq (S ++ T) := by
  intro k; induction k with
  | zero =>
    intro S hS hk; refine ⟨[], ?_⟩; rw [List.append_nil]
    refine (G.isDominatingGrundySeq_iff).mpr ⟨hS, fun u huS ↦ by_contra fun hall ↦ ?_⟩
    have hu_not : u ∉ G.setClosedNeighborSet {v | v ∈ S} := fun hm ↦
      ((G.mem_setClosedNeighborSet _ u).mp hm).elim huS fun ⟨v, hv, hadj⟩ ↦ hall ⟨v, hv, hadj.symm⟩
    have hle := ((G.isGrundySeq_concat_iff S u).mpr
      ⟨hS, u, G.self_mem_closedNeighborSet u, hu_not⟩).length_le_natCard
    simp only [List.length_append, List.length_singleton] at hle; omega
  | succ k ih =>
    intro S hS hk
    by_cases hdom : G.IsDominatingSet {v | v ∈ S}
    · exact ⟨[], (G.isDominatingGrundySeq_iff).mpr (by simpa using And.intro hS hdom)⟩
    · rw [isDominatingSet_iff] at hdom; push Not at hdom; obtain ⟨u, huS, hall⟩ := hdom
      have hu_not : u ∉ G.setClosedNeighborSet {v | v ∈ S} := fun hm ↦
        ((G.mem_setClosedNeighborSet _ u).mp hm).elim huS fun ⟨v, hv, hadj⟩ ↦ hall v hv hadj.symm
      have hSu : G.IsGrundySeq (S ++ [u]) :=
        (G.isGrundySeq_concat_iff S u).mpr ⟨hS, u, G.self_mem_closedNeighborSet u, hu_not⟩
      have hle := hSu.length_le_natCard
      simp only [List.length_append, List.length_singleton] at hle
      obtain ⟨T', hT'⟩ := ih hSu (by simp; omega)
      exact ⟨u :: T', by simpa [List.append_assoc] using hT'⟩

/-- Every Grundy sequence of a finite graph extends by appending vertices to a dominating Grundy
sequence. -/
theorem IsGrundySeq.exists_append_isDominatingGrundySeq [Finite V] {G : SimpleGraph V}
    {S : List V} (hS : G.IsGrundySeq S) : ∃ T : List V, G.IsDominatingGrundySeq (S ++ T) :=
  exists_append_isDominatingGrundySeq_aux (Nat.card V - S.length) hS rfl

/-- Every finite graph admits a dominating Grundy sequence attaining $\gamma_{\mathrm{gr}}(G)$. -/
theorem exists_isDominatingGrundySeq_length_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : List V, G.IsDominatingGrundySeq S ∧ S.length = G.grundyDominationNumber := by
  obtain ⟨S, hS, hlen⟩ := exists_isGrundySeq_length_eq G
  exact ⟨S, (G.isDominatingGrundySeq_iff).mpr ⟨hS, hS.isDominatingSet_of_length_eq hlen⟩, hlen⟩

/-- On a finite graph, the Grundy domination number equals the maximum length of a dominating
Grundy sequence. -/
theorem grundyDominationNumber_eq_sSup_isDominatingGrundySeq [Finite V] (G : SimpleGraph V) :
    G.grundyDominationNumber =
      sSup {k : ℕ | ∃ S : List V, G.IsDominatingGrundySeq S ∧ S.length = k} := by
  obtain ⟨S, hS, hlen⟩ := G.exists_isDominatingGrundySeq_length_eq
  have hbdd : BddAbove {k : ℕ | ∃ S : List V, G.IsDominatingGrundySeq S ∧ S.length = k} :=
    ⟨Nat.card V, fun _ ⟨L, hL, hl⟩ ↦ hl ▸ ((G.isDominatingGrundySeq_iff.mp hL).1).length_le_natCard⟩
  exact le_antisymm (hlen ▸ le_csSup hbdd ⟨S, hS, rfl⟩)
    (csSup_le ⟨S.length, S, hS, rfl⟩ fun _ ⟨L, hL, hl⟩ ↦
      hl ▸ ((G.isDominatingGrundySeq_iff.mp hL).1).length_le_grundyDominationNumber)

/-- Every irredundant set `S` in a finite graph can be enumerated as a Grundy sequence of length
`S.ncard`. -/
theorem IsIrredundantSet.exists_isGrundySeq_length_eq [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : PaperLib.SimpleGraph.IsIrredundantSet G S) :
    ∃ L : List V, G.IsGrundySeq L ∧ {v | v ∈ L} = S ∧ L.length = S.ncard := by
  classical
  have hfin : S.Finite := Set.toFinite S
  let F : Finset V := hfin.toFinset
  let L : List V := F.toList
  have hmem : ∀ v, v ∈ L ↔ v ∈ S := fun v ↦ Finset.mem_toList.trans hfin.mem_toFinset
  refine ⟨L, (G.isGrundySeq_iff L).mpr fun i ↦ ?_, Set.ext hmem,
    (Finset.length_toList F).trans (Set.ncard_eq_toFinset_card S hfin).symm⟩
  obtain ⟨w, hw⟩ :=
    (PaperLib.SimpleGraph.isIrredundantSet_iff G S).mp hS L[i] ((hmem L[i]).mp (List.getElem_mem _))
  rw [PaperLib.SimpleGraph.mem_privateNeighborSet] at hw
  refine ⟨w, (mem_grundyFootprint_iff G L i w).mpr ⟨(G.mem_closedNeighborSet _ _).mpr hw.1, ?_⟩⟩
  intro j hj hmem_j
  have hne : L[j] ≠ L[i] := fun heq ↦
    (ne_of_lt hj) (List.nodup_iff_injective_getElem.mp (Finset.nodup_toList F) heq)
  rcases (G.mem_closedNeighborSet _ _).mp hmem_j with rfl | hadj
  · exact hne (hw.2.1 ((hmem L[j]).mp (List.getElem_mem _)))
  · exact hw.2.2 L[j] ((hmem L[j]).mp (List.getElem_mem _)) hne hadj

/-- **Minimum-degree upper bound on Grundy domination**: on every nonempty finite graph `G`,
$\gamma_{\mathrm{gr}}(G) \le |V| - \delta(G)$. -/
theorem grundyDominationNumber_le_card_sub_minDegree [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.grundyDominationNumber ≤ Fintype.card V - G.minDegree := by
  classical
  obtain ⟨S, hS, hlen⟩ := exists_isGrundySeq_length_eq G
  have hpos : 1 ≤ S.length := hlen ▸ G.one_le_grundyDominationNumber
  let i₀ : Fin S.length := ⟨0, hpos⟩
  have hfp0 : G.grundyFootprint S i₀ = G.closedNeighborSet S[i₀] := by
    ext v; simp only [mem_grundyFootprint_iff, and_iff_left_iff_imp]
    exact fun _ j hj ↦ absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero j.1)
  have hdeg : G.minDegree + 1 ≤ (G.grundyFootprint S i₀).ncard := by
    rw [hfp0, ← G.ncard_neighborSet_add_one_eq_ncard_closedNeighborSet S[i₀],
      ← G.coe_neighborFinset S[i₀], Set.ncard_coe_finset]
    exact Nat.add_le_add_right (G.minDegree_le_degree S[i₀]) 1
  have hsplit := (Finset.add_sum_erase Finset.univ (fun i ↦ (G.grundyFootprint S i).ncard)
    (Finset.mem_univ i₀)).symm
  have herase : S.length - 1 ≤ ∑ i ∈ Finset.univ.erase i₀, (G.grundyFootprint S i).ncard :=
    (by simp : S.length - 1 = ∑ _i ∈ Finset.univ.erase i₀, 1).trans_le
      (Finset.sum_le_sum fun i _ ↦ (Set.ncard_pos (Set.toFinite _)).mpr (hS i))
  have hsum : ∑ i : Fin S.length, (G.grundyFootprint S i).ncard ≤ Fintype.card V :=
    (ncard_setClosedNeighborSet_eq_sum_ncard_grundyFootprint G S) ▸
      (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
        ((Set.ncard_univ V).trans Nat.card_eq_fintype_card)
  omega

end GrundyDomSeq

/-! ### 5. The Extended Domination Chain -/

section DominationChain

variable {V : Type*}

/-- On every finite graph `G`, $\mathrm{ir}(G) \le \gamma(G)$. -/
theorem lowerIrredundanceNumber_le_dominationNumber [Fintype V] (G : SimpleGraph V) :
    G.lowerIrredundanceNumber ≤ G.dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨D₀, hsub, hmin⟩ :=
    PaperLib.SimpleGraph.IsDominatingSet.exists_isMinimalDominatingSet_subset hD
  exact (lowerIrredundanceNumber_le_ncard (Set.toFinite D₀)
      (IsMinimalDominatingSet.isMaximalIrredundantSet hmin)).trans
    ((Set.ncard_le_ncard hsub D.finite_toSet).trans_eq ((Set.ncard_coe_finset D).trans hcard))

/-- On every finite graph `G`, $\alpha(G) \le \Gamma(G)$. -/
theorem indepNum_le_upperDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.indepNum ≤ PaperLib.SimpleGraph.upperDominationNumber G := by
  obtain ⟨s, hs⟩ := G.maximumIndepSet_exists
  have hIdom : G.IsIndepDominatingSet (s : Set V) :=
    (isIndepDominatingSet_iff_maximal_isIndepSet G (s : Set V)).mpr (hs.isMaximalIndepSet s)
  exact ((Set.ncard_coe_finset s).trans (G.maximumIndepSet_card_eq_indepNum s hs)).symm.trans_le
    (IsMinimalDominatingSet.ncard_le_upperDominationNumber hIdom.isMinimalDominatingSet)

/-- On every finite graph `G`, $\Gamma(G) \le \mathrm{IR}(G)$. -/
theorem upperDominationNumber_le_irNumber [Fintype V] (G : SimpleGraph V) :
    PaperLib.SimpleGraph.upperDominationNumber G ≤ PaperLib.SimpleGraph.irNumber G := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isMinimalDominatingSet_ncard_eq_upperDominationNumber
  exact hcard ▸ (IsMinimalDominatingSet.isMaximalIrredundantSet hD).ncard_le_irNumber

/-- On every finite graph `G`, $\mathrm{IR}(G) \le \gamma_{\mathrm{gr}}(G)$. -/
theorem irNumber_le_grundyDominationNumber [Finite V] (G : SimpleGraph V) :
    PaperLib.SimpleGraph.irNumber G ≤ G.grundyDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := PaperLib.SimpleGraph.exists_isIrredundantSet_ncard_eq_irNumber G
  obtain ⟨L, hL, -, hlen⟩ := IsIrredundantSet.exists_isGrundySeq_length_eq hS
  exact hcard ▸ hlen ▸ hL.length_le_grundyDominationNumber

/-- **The Extended Domination Chain**: for every finite simple graph `G`,
$\mathrm{ir}(G) \le \gamma(G) \le i_{\mathrm{dom}}(G) \le \alpha(G) \le \Gamma(G) \le
\mathrm{IR}(G) \le \gamma_{\mathrm{gr}}(G)$. -/
theorem domination_chain [Fintype V] (G : SimpleGraph V) :
    G.lowerIrredundanceNumber ≤ G.dominationNumber ∧
      G.dominationNumber ≤ G.indepDominationNumber ∧
      G.indepDominationNumber ≤ G.indepNum ∧
      G.indepNum ≤ PaperLib.SimpleGraph.upperDominationNumber G ∧
      PaperLib.SimpleGraph.upperDominationNumber G ≤ PaperLib.SimpleGraph.irNumber G ∧
      PaperLib.SimpleGraph.irNumber G ≤ G.grundyDominationNumber :=
  ⟨G.lowerIrredundanceNumber_le_dominationNumber, G.dominationNumber_le_indepDominationNumber,
    G.indepDominationNumber_le_indepNum, G.indepNum_le_upperDominationNumber,
    G.upperDominationNumber_le_irNumber, G.irNumber_le_grundyDominationNumber⟩

end DominationChain

/-! ### 6. Top-Three Collapse on Bipartite and Chordal Graphs, and Prism Separation -/

section TopThreeCollapse

variable {V : Type*}

private lemma indepNum_eq_irNumber_of_forall [Finite V] {G : SimpleGraph V}
    (h : ∀ {S : Set V}, PaperLib.SimpleGraph.IsIrredundantSet G S →
      ∃ I : Set V, G.IsIndepSet I ∧ I.ncard = S.ncard) :
    G.indepNum = PaperLib.SimpleGraph.irNumber G := by
  classical
  cases nonempty_fintype V
  refine le_antisymm (PaperLib.SimpleGraph.indepNum_le_irNumber G) ?_
  obtain ⟨S, hS, hScard⟩ := PaperLib.SimpleGraph.exists_isIrredundantSet_ncard_eq_irNumber G
  obtain ⟨I, hI, hIcard⟩ := h hS
  have hIfin : G.IsIndepSet (I.toFinset : Set V) := by simpa using hI
  exact (hScard.symm.trans (hIcard.symm.trans (Set.ncard_eq_toFinset_card' I))).trans_le
    hIfin.card_le_indepNum

private lemma isBipartite_exists_isIndepSet_ncard_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) {S : Set V} (hS : PaperLib.SimpleGraph.IsIrredundantSet G S) :
    ∃ I : Set V, G.IsIndepSet I ∧ I.ncard = S.ncard := by
  classical
  obtain ⟨c⟩ := hG
  have hS' := (PaperLib.SimpleGraph.isIrredundantSet_iff G S).mp hS
  let S₀ : Set V := {x ∈ S | x ∈ PaperLib.SimpleGraph.privateNeighborSet G x S}
  let A : Set V := {x ∈ S \ S₀ | c x = 0}
  let B : Set V := {x ∈ S \ S₀ | c x = 1}
  let p : V → V := fun b ↦ if hb : b ∈ S then (hS' b hb).choose else b
  have hp_mem : ∀ {b}, b ∈ B → p b ∈ PaperLib.SimpleGraph.privateNeighborSet G b S :=
    fun {b} hb ↦ by
      simp only [p, hb.1.1, ↓reduceDIte]; exact (hS' b hb.1.1).choose_spec
  have hp_ne : ∀ {b}, b ∈ B → p b ≠ b := fun {b} hb heq ↦ by
    have hm := hp_mem hb; rw [heq] at hm; exact hb.1.2 ⟨hb.1.1, hm⟩
  have hp_adj : ∀ {b}, b ∈ B → G.Adj b (p b) := fun {b} hb ↦
    ((PaperLib.SimpleGraph.mem_privateNeighborSet G b (p b) S).mp (hp_mem hb)).1.resolve_left
      (hp_ne hb)
  have hp_col : ∀ {b}, b ∈ B → c (p b) = 0 := fun {b} hb ↦ by
    have hne : c b ≠ c (p b) := c.valid (hp_adj hb); rw [hb.2] at hne
    rcases hp : c (p b) with ⟨_ | _ | val, hlt⟩
    · rfl
    · exact (hne hp.symm).elim
    · omega
  have hp_notS : ∀ {b}, b ∈ B → p b ∉ S := fun {b} hb hpS ↦
    hp_ne hb (((PaperLib.SimpleGraph.mem_privateNeighborSet G b (p b) S).mp (hp_mem hb)).2.1 hpS)
  have hp_inj : Set.InjOn p B := fun b₁ hb₁ b₂ hb₂ heq ↦ by_contra fun hne ↦
    ((PaperLib.SimpleGraph.mem_privateNeighborSet G b₁ (p b₁) S).mp (hp_mem hb₁)).2.2
      b₂ hb₂.1.1 (Ne.symm hne) (heq ▸ hp_adj hb₂)
  have hpart : S = S₀ ∪ A ∪ B := by
    ext x; refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun h ↦ h.elim (·.1) (·.1.1)) (·.1.1)⟩
    by_cases hx0 : x ∈ S₀
    · exact Or.inl (Or.inl hx0)
    · rcases hv : c x with ⟨_ | _ | val, hlt⟩
      · exact Or.inl (Or.inr ⟨⟨hx, hx0⟩, hv⟩)
      · exact Or.inr ⟨⟨hx, hx0⟩, hv⟩
      · omega
  have hdisj_B : Disjoint (S₀ ∪ A) B := Set.disjoint_left.mpr fun _ hx hxB ↦
    hx.elim (fun hx0 ↦ hxB.1.2 hx0) fun hxA ↦ absurd (hxA.2.symm.trans hxB.2) (by decide)
  have hdisj_pB : Disjoint (S₀ ∪ A) (p '' B) := Set.disjoint_left.mpr fun _ hx ⟨b, hb, hpb⟩ ↦
    hp_notS hb (hpb ▸ hx.elim (·.1) (·.1.1))
  refine ⟨S₀ ∪ A ∪ p '' B, ?_, ?_⟩
  · have hno_S0 : ∀ {u v}, u ∈ S₀ → v ∈ S₀ ∪ A ∪ p '' B → u ≠ v → ¬ G.Adj u v := by
      rintro u v hu ((hv | hv) | ⟨b, hb, rfl⟩) huv hadj
      · exact (PaperLib.SimpleGraph.self_mem_privateNeighborSet_iff G u S).mp
          hu.2 v hv.1 huv.symm hadj.symm
      · exact (PaperLib.SimpleGraph.self_mem_privateNeighborSet_iff G u S).mp
          hu.2 v hv.1.1 huv.symm hadj.symm
      · exact ((PaperLib.SimpleGraph.mem_privateNeighborSet G b (p b) S).mp (hp_mem hb)).2.2
          u hu.1 (fun h ↦ hb.1.2 (h ▸ hu)) hadj
    have hcol0 : ∀ {w}, w ∈ A ∪ p '' B → c w = 0 := fun {w} hw ↦
      hw.elim (·.2) fun ⟨b, hb, hpb⟩ ↦ hpb ▸ hp_col hb
    intro u hu v hv huv hadj
    rw [Set.union_assoc] at hu hv
    rcases hu with hu0 | huA
    · exact hno_S0 hu0 (by rwa [Set.union_assoc]) huv hadj
    · rcases hv with hv0 | hvA
      · exact hno_S0 hv0 (Set.union_assoc .. ▸ Or.inr huA) huv.symm hadj.symm
      · exact c.valid hadj ((hcol0 huA).trans (hcol0 hvA).symm)
  · rw [Set.ncard_union_eq hdisj_pB (Set.toFinite _) (Set.toFinite _),
      hp_inj.ncard_image, hpart, Set.ncard_union_eq hdisj_B (Set.toFinite _) (Set.toFinite _)]

/-- **Cockayne–Favaron–Payan–Thomason Theorem**: on every finite bipartite graph `G`,
$\alpha(G) = \mathrm{IR}(G)$. -/
theorem IsBipartite.indepNum_eq_irNumber [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) : G.indepNum = PaperLib.SimpleGraph.irNumber G :=
  indepNum_eq_irNumber_of_forall (isBipartite_exists_isIndepSet_ncard_eq hG)

/-- On every finite bipartite graph `G`, $\alpha(G) = \Gamma(G)$. -/
theorem IsBipartite.indepNum_eq_upperDominationNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) : G.indepNum = PaperLib.SimpleGraph.upperDominationNumber G :=
  le_antisymm G.indepNum_le_upperDominationNumber
    (G.upperDominationNumber_le_irNumber.trans_eq hG.indepNum_eq_irNumber.symm)

/-- On every finite bipartite graph `G`, $\Gamma(G) = \mathrm{IR}(G)$. -/
theorem IsBipartite.upperDominationNumber_eq_irNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    PaperLib.SimpleGraph.upperDominationNumber G = PaperLib.SimpleGraph.irNumber G :=
  hG.indepNum_eq_upperDominationNumber.symm.trans hG.indepNum_eq_irNumber

private lemma isChordal_exists_isIndepSet_ncard_eq_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Finite W] (G : SimpleGraph W), Nat.card W = n → G.IsChordal →
      ∀ {S : Set W}, PaperLib.SimpleGraph.IsIrredundantSet G S →
        ∃ I : Set W, G.IsIndepSet I ∧ I.ncard = S.ncard := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro α _ G hn hG S hS
    by_cases hSne : S.Nonempty
    · classical
      have hS' := (PaperLib.SimpleGraph.isIrredundantSet_iff G S).mp hS
      let p : α → α := fun x ↦
        if hx : x ∈ S then
          (if x ∈ PaperLib.SimpleGraph.privateNeighborSet G x S then x else (hS' x hx).choose)
        else x
      have hp_priv : ∀ {x}, x ∈ S → p x ∈ PaperLib.SimpleGraph.privateNeighborSet G x S :=
        fun {x} hx ↦ by
          simp only [p, hx, ↓reduceDIte]; split_ifs with hself
          · exact hself
          · exact (hS' x hx).choose_spec
      let U : Set α := S ∪ p '' S
      have : Nonempty U := hSne.inl.to_subtype
      obtain ⟨u, hu_simp⟩ := (hG.induce U).exists_isSimplicial
      have hu_cl : ∀ {a b : α}, a ∈ U → b ∈ U → a ∈ G.closedNeighborSet u.1 →
          b ∈ G.closedNeighborSet u.1 → b ∈ G.closedNeighborSet a := fun {a b} haU hbU hau hbu ↦ by
        by_cases hba : b = a
        · exact Or.inl hba
        · rcases hau with rfl | hadj_a
          · exact hbu
          · rcases hbu with rfl | hadj_b
            · exact Or.inr hadj_a.symm
            · have hcl := (G.induce U).isSimplicial_iff.mp hu_simp
              exact Or.inr (hcl (x := ⟨a, haU⟩) hadj_a (y := ⟨b, hbU⟩) hadj_b
                (Subtype.coe_ne_coe.mp (Ne.symm hba)))
      have hu_pS : u.1 ∈ p '' S := by
        by_contra hu_not
        have huS : u.1 ∈ S := u.2.resolve_right hu_not
        have hu_not_self : u.1 ∉ PaperLib.SimpleGraph.privateNeighborSet G u.1 S := fun hself ↦
          hu_not ⟨u.1, huS, by simp only [p, huS, hself, ↓reduceDIte, ↓reduceIte]⟩
        have hnot_iso : ¬ ∀ y ∈ S, y ≠ u.1 → ¬ G.Adj y u.1 := fun hall ↦
          hu_not_self ((PaperLib.SimpleGraph.self_mem_privateNeighborSet_iff G u.1 S).mpr hall)
        push Not at hnot_iso; obtain ⟨x₁, hx₁S, hx₁_ne, hadj_x₁u⟩ := hnot_iso
        have hp_u := (PaperLib.SimpleGraph.mem_privateNeighborSet G u.1 (p u.1) S).mp (hp_priv huS)
        have hp_in := hu_cl (Or.inl hx₁S) (Or.inr (Set.mem_image_of_mem p huS))
          (Or.inr hadj_x₁u.symm) ((G.mem_closedNeighborSet u.1 (p u.1)).mpr hp_u.1)
        rcases (G.mem_closedNeighborSet x₁ (p u.1)).mp hp_in with heq | hadj
        · rw [← heq] at hx₁S hx₁_ne; exact hx₁_ne (hp_u.2.1 hx₁S)
        · exact hp_u.2.2 x₁ hx₁S hx₁_ne hadj
      obtain ⟨x₀, hx₀S, hx₀_eq⟩ := hu_pS
      have hu_priv : u.1 ∈ PaperLib.SimpleGraph.privateNeighborSet G x₀ S :=
        hx₀_eq ▸ hp_priv hx₀S
      have hu_priv_spec := (PaperLib.SimpleGraph.mem_privateNeighborSet G x₀ u.1 S).mp hu_priv
      have hx₀_cl : x₀ ∈ G.closedNeighborSet u.1 :=
        (G.mem_closedNeighborSet u.1 x₀).mpr (hu_priv_spec.1.imp Eq.symm Adj.symm)
      let V' : Set α := (G.closedNeighborSet u.1)ᶜ
      let S' : Set α := S \ {x₀}
      have hS'V' : S' ⊆ V' := fun y hy hy_cl ↦ by
        rcases (G.mem_closedNeighborSet u.1 y).mp hy_cl with hyeq | hadj
        · rw [hyeq] at hy; exact hy.2 (hu_priv_spec.2.1 hy.1)
        · exact hu_priv_spec.2.2 y hy.1 hy.2 hadj.symm
      have hpV' : ∀ {y}, y ∈ S' → p y ∈ V' := fun {y} hy hpy_cl ↦ by
        have hpy_spec :=
          (PaperLib.SimpleGraph.mem_privateNeighborSet G y (p y) S).mp (hp_priv hy.1)
        have hpy_in := hu_cl (Or.inl hx₀S) (Or.inr (Set.mem_image_of_mem p hy.1)) hx₀_cl hpy_cl
        rcases (G.mem_closedNeighborSet x₀ (p y)).mp hpy_in with heq | hadj
        · exact hy.2 ((hpy_spec.2.1 (heq.symm ▸ hx₀S)).symm.trans heq)
        · exact hpy_spec.2.2 x₀ hx₀S (Ne.symm hy.2) hadj
      let S'' : Set V' := Subtype.val ⁻¹' S'
      have hS''_irred : PaperLib.SimpleGraph.IsIrredundantSet (G.induce V') S'' :=
        (PaperLib.SimpleGraph.isIrredundantSet_iff (G.induce V') S'').mpr fun y hy ↦ by
          have hpy_spec :=
            (PaperLib.SimpleGraph.mem_privateNeighborSet G y.1 (p y.1) S).mp (hp_priv hy.1)
          refine ⟨⟨p y.1, hpV' hy⟩,
            (PaperLib.SimpleGraph.mem_privateNeighborSet (G.induce V') y ⟨p y.1, hpV' hy⟩ S'').mpr
              ⟨?_, ?_, ?_⟩⟩
          · exact hpy_spec.1.imp (fun h ↦ Subtype.ext h) id
          · intro hmem; exact Subtype.ext (hpy_spec.2.1 hmem.1)
          · intro z hz hzy hadj
            exact hpy_spec.2.2 z.1 hz.1 (Subtype.coe_ne_coe.mpr hzy) hadj
      have hcard_lt : Nat.card V' < n := by
        let _ : Fintype α := Fintype.ofFinite α
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : V' → α) Subtype.coe_injective
          (by rw [Subtype.range_coe]; exact fun huV' ↦ huV' (G.self_mem_closedNeighborSet u.1))
      obtain ⟨I'', hI'', hI''_card⟩ :=
        ih (Nat.card V') hcard_lt (G.induce V') rfl (hG.induce V') hS''_irred
      let I' : Set α := Subtype.val '' I''
      have hu_notI' : u.1 ∉ I' := fun ⟨z, _, hz⟩ ↦ z.2 (hz ▸ G.self_mem_closedNeighborSet u.1)
      refine ⟨insert u.1 I', fun a ha b hb hab hadj ↦ ?_, ?_⟩
      · rcases ha with rfl | ⟨a', ha', rfl⟩ <;> rcases hb with rfl | ⟨b', hb', rfl⟩
        · exact hab rfl
        · exact b'.2 (Or.inr hadj)
        · exact a'.2 (Or.inr hadj.symm)
        · exact hI'' ha' hb' (fun h ↦ hab (congrArg Subtype.val h)) hadj
      · have himg : Subtype.val '' S'' = S' := Set.ext fun y ↦
          ⟨by rintro ⟨z, hz, hzy⟩; exact hzy ▸ hz, fun hy ↦ ⟨⟨y, hS'V' hy⟩, hy, rfl⟩⟩
        rw [Set.ncard_insert_of_notMem hu_notI' (Set.toFinite _),
          Set.ncard_image_of_injective I'' Subtype.coe_injective, hI''_card,
          ← Set.ncard_image_of_injective S'' Subtype.coe_injective, himg]
        exact Set.ncard_sdiff_singleton_add_one hx₀S (Set.toFinite S)
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne]; exact ⟨∅, by simp [IsIndepSet], rfl⟩

/-- **Jacobson–Peters Theorem**: on every finite chordal graph `G`, $\alpha(G) = \mathrm{IR}(G)$. -/
theorem IsChordal.indepNum_eq_irNumber [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) : G.indepNum = PaperLib.SimpleGraph.irNumber G :=
  indepNum_eq_irNumber_of_forall
    (isChordal_exists_isIndepSet_ncard_eq_aux (Nat.card V) G rfl hG)

/-- On every finite chordal graph `G`, $\alpha(G) = \Gamma(G)$. -/
theorem IsChordal.indepNum_eq_upperDominationNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.IsChordal) : G.indepNum = PaperLib.SimpleGraph.upperDominationNumber G :=
  le_antisymm G.indepNum_le_upperDominationNumber
    (G.upperDominationNumber_le_irNumber.trans_eq hG.indepNum_eq_irNumber.symm)

/-- On every finite chordal graph `G`, $\Gamma(G) = \mathrm{IR}(G)$. -/
theorem IsChordal.upperDominationNumber_eq_irNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.IsChordal) :
    PaperLib.SimpleGraph.upperDominationNumber G = PaperLib.SimpleGraph.irNumber G :=
  hG.indepNum_eq_upperDominationNumber.symm.trans hG.indepNum_eq_irNumber

/-! ### Triangular Prism Separation ($K_3 \mathbin{\square} K_2$) -/

/-- The triangular prism $K_3 \mathbin{\square} K_2$ is not bipartite. -/
theorem not_isBipartite_top_fin_three_boxProd_top_fin_two :
    ¬ ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))).IsBipartite := by
  rintro ⟨c⟩
  have h01 : c (0, 0) ≠ c (1, 0) := c.valid (boxProd_adj.mpr (Or.inl ⟨by decide, rfl⟩))
  have h02 : c (0, 0) ≠ c (2, 0) := c.valid (boxProd_adj.mpr (Or.inl ⟨by decide, rfl⟩))
  have h12 : c (1, 0) ≠ c (2, 0) := c.valid (boxProd_adj.mpr (Or.inl ⟨by decide, rfl⟩))
  rcases h0 : c (0, 0) with ⟨v0, hv0⟩; rcases h1 : c (1, 0) with ⟨v1, hv1⟩
  rcases h2 : c (2, 0) with ⟨v2, hv2⟩
  rw [h0, h1] at h01; rw [h0, h2] at h02; rw [h1, h2] at h12
  simp only [ne_eq, Fin.mk.injEq] at h01 h02 h12; omega

/-- The triangular prism $K_3 \mathbin{\square} K_2$ is not chordal. -/
theorem not_isChordal_top_fin_three_boxProd_top_fin_two :
    ¬ ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))).IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]; intro h
  refine (h 4 (by decide)).false
    { toFun := fun | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1)
      inj' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i <;> fin_cases j <;> simp only [boxProd_adj, cycleGraph_adj] <;> decide }

/-- The triangular prism $K_3 \mathbin{\square} K_2$ has independence number `2`. -/
theorem indepNum_top_fin_three_boxProd_top_fin_two :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))).indepNum = 2 := by
  let P := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := P.exists_isNIndepSet_indepNum
    have hinj : Set.InjOn Prod.snd (s : Set (Fin 3 × Fin 2)) := fun x hx y hy h2 ↦
      by_contra fun hne ↦ hs.isIndepSet hx hy hne
        (boxProd_adj.mpr (Or.inl ⟨fun h1 ↦ hne (Prod.ext h1 h2), h2⟩))
    exact hs.card_eq ▸ (Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _)
      hinj).trans_eq (by simp)
  · let s : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 1)}
    have hs : P.IsIndepSet (s : Set (Fin 3 × Fin 2)) := by
      intro x hx y hy hne
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [P, boxProd_adj] at hne ⊢
    exact (by decide : s.card = 2) ▸ hs.card_le_indepNum

private lemma isMinimalDominatingSet_prism_layer_zero :
    PaperLib.SimpleGraph.IsMinimalDominatingSet
      ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2)))
      {p : Fin 3 × Fin 2 | p.2 = 0} := by
  let P := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))
  rw [isMinimalDominatingSet_iff_isDominatingSet_and_isIrredundantSet]
  refine ⟨fun u hu ↦ ⟨(u.1, 0), rfl, by rw [← Prod.eta u, boxProd_adj_right]; exact hu⟩,
    (PaperLib.SimpleGraph.isIrredundantSet_iff P _).mpr fun x hx ↦
      ⟨(x.1, 1), (PaperLib.SimpleGraph.mem_privateNeighborSet P x (x.1, 1) _).mpr ⟨?_, ?_, ?_⟩⟩⟩
  · refine Or.inr (boxProd_adj.mpr (Or.inr ⟨?_, rfl⟩))
    change x.2 ≠ 1
    rw [show x.2 = 0 from hx]; decide
  · intro h1
    have h01 : (1 : Fin 2) = 0 := h1
    exact absurd h01 (by decide)
  · intro y hy hne hadj
    have hy0 : y.2 = 0 := hy
    rcases boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h1⟩
    · exact absurd (show (0 : Fin 2) = 1 from hy0.symm.trans h2) (by decide)
    · exact hne (Prod.ext h1 (hy0.trans hx.symm))

private lemma grundyDominationNumber_prism_le_three :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))).grundyDominationNumber ≤ 3 := by
  classical
  have hmin : 3 ≤ ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))).minDegree :=
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))).le_minDegree_of_forall_le_degree 3
      fun v ↦ by
        rw [degree_boxProd]
        have h1 := (⊤ : SimpleGraph (Fin 3)).minDegree_le_degree v.1
        have h2 := (⊤ : SimpleGraph (Fin 2)).minDegree_le_degree v.2
        simp only [minDegree_top, Fintype.card_fin] at h1 h2; omega
  have hbound := ((⊤ : SimpleGraph (Fin 3)) □
    (⊤ : SimpleGraph (Fin 2))).grundyDominationNumber_le_card_sub_minDegree
  have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := by simp
  omega

/-- The triangular prism $K_3 \mathbin{\square} K_2$ has upper domination number `3`. -/
theorem upperDominationNumber_top_fin_three_boxProd_top_fin_two :
    PaperLib.SimpleGraph.upperDominationNumber
      ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))) = 3 := by
  have hle := IsMinimalDominatingSet.ncard_le_upperDominationNumber
    isMinimalDominatingSet_prism_layer_zero
  have hcard : ({p : Fin 3 × Fin 2 | p.2 = 0} : Set (Fin 3 × Fin 2)).ncard = 3 := by
    rw [show {p : Fin 3 × Fin 2 | p.2 = 0} = Set.univ ×ˢ ({0} : Set (Fin 2)) by ext p; simp,
      Set.ncard_prod]; simp
  have h1 := ((⊤ : SimpleGraph (Fin 3)) □
    (⊤ : SimpleGraph (Fin 2))).upperDominationNumber_le_irNumber
  have h2 := ((⊤ : SimpleGraph (Fin 3)) □
    (⊤ : SimpleGraph (Fin 2))).irNumber_le_grundyDominationNumber
  have h3 := grundyDominationNumber_prism_le_three; omega

/-- The triangular prism $K_3 \mathbin{\square} K_2$ has upper irredundance number `3`. -/
theorem irNumber_top_fin_three_boxProd_top_fin_two :
    PaperLib.SimpleGraph.irNumber ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))) = 3 := by
  have h0 := upperDominationNumber_top_fin_three_boxProd_top_fin_two
  have h1 := ((⊤ : SimpleGraph (Fin 3)) □
    (⊤ : SimpleGraph (Fin 2))).upperDominationNumber_le_irNumber
  have h2 := ((⊤ : SimpleGraph (Fin 3)) □
    (⊤ : SimpleGraph (Fin 2))).irNumber_le_grundyDominationNumber
  have h3 := grundyDominationNumber_prism_le_three; omega

end TopThreeCollapse

end SimpleGraph
