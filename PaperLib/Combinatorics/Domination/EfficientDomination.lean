module

public import PaperLib.Combinatorics.Domination.PerfectDomination
public import PaperLib.Combinatorics.Domination.OpenPacking

/-!
# Efficient Closed and Open Domination via Perfect Dominating Sets

Characterizations and degree-one criteria uniting perfect dominating sets and efficient closed
domination (`PaperLib.Combinatorics.Domination.PerfectDomination`) with open packings and
efficient open domination (`PaperLib.Combinatorics.Domination.OpenPacking`) on `SimpleGraph`
carriers under standard Lean axioms:

- **Unified unique-neighbor characterizations**: efficient closed domination is equivalent to the
  existence of a perfect dominating set inducing an independent ($0$-regular) subgraph, whereas
  efficient open domination is equivalent to the existence of a perfect dominating set inducing a
  uniquely paired ($1$-regular) subgraph.
- **Structural witness and invariant inequalities**: every finite graph with efficient open
  domination admits an isolated-free paired perfect dominating open packing attaining
  $\gamma_t(G)$, yielding $\gamma_p(G) \le \gamma_t(G) = \rho_o(G)$.
- **Universal-dominator criterion and benchmarks**: nontrivial finite graphs with $\gamma(G) = 1$
  and $\delta(G) = 1$ admit efficient open domination with $\gamma_t(G) = 2$, alongside concrete
  witnesses on $C_4$ and $K_{1, 3}$.

## Main declarations

- `SimpleGraph.isEfficientClosedDomination_iff_exists_isPerfectDomination_indep`
- `SimpleGraph.isEfficientOpenDomination_iff_exists_isPerfectDomination_paired`
-
`SimpleGraph.exists_isPerfectDomination_card_eq_totalDominationNumber_of_isEfficientOpenDomination`
- `SimpleGraph.IsEfficientOpenDomination.perfectDominationNumber_le_totalDominationNumber`
- `SimpleGraph.isEfficientOpenDomination_of_dominationNumber_eq_one_of_minDegree_eq_one`
- `SimpleGraph.isEfficientOpenDomination_cycleGraph_four_perfectDomination`
- `SimpleGraph.efficientClosedAndOpenDomination_starGraph_four`
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

section EfficientDomination

variable {V : Type*}

/-- A simple graph `G` admits efficient closed domination if and only if it possesses a subset
that is simultaneously a perfect dominating set and an independent set. -/
theorem isEfficientClosedDomination_iff_exists_isPerfectDomination_indep
    (G : SimpleGraph V) :
    G.IsEfficientClosedDomination ↔
      ∃ S : Set V, G.IsPerfectDomination S ∧ G.IsIndepSet S := by
  rw [isEfficientClosedDomination_iff_exists_isPerfectCode]
  exact exists_congr fun _ ↦ isPerfectCode_iff_isPerfectDomination_and_isIndepSet

/-- A simple graph `G` admits efficient open domination if and only if it possesses a perfect
dominating set `S` in which every vertex `u ∈ S` has a unique neighbor `v ∈ S`. -/
theorem isEfficientOpenDomination_iff_exists_isPerfectDomination_paired
    (G : SimpleGraph V) :
    G.IsEfficientOpenDomination ↔
      ∃ S : Set V, G.IsPerfectDomination S ∧ ∀ u ∈ S, ∃! v ∈ S, G.Adj u v := by
  rw [isEfficientOpenDomination_iff_existsUnique_adj]
  refine exists_congr fun S ↦ ?_
  rw [isPerfectDomination_iff]
  refine ⟨fun h ↦ ⟨fun v _ ↦ h v, fun u _ ↦ h u⟩, fun ⟨hpdom, hpair⟩ v ↦ ?_⟩
  by_cases hv : v ∈ S
  · exact hpair v hv
  · exact hpdom v hv

private lemma biUnion_neighborSet_and_pairwiseDisjoint_of_paired
    {G : SimpleGraph V} {S : Set V}
    (hpdom : G.IsPerfectDomination S) (hpair : ∀ u ∈ S, ∃! v ∈ S, G.Adj u v) :
    (⋃ u ∈ S, G.neighborSet u) = Set.univ ∧ S.PairwiseDisjoint G.neighborSet := by
  classical
  have huniq : ∀ v : V, ∃! u ∈ S, G.Adj v u := fun v ↦
    if hv : v ∈ S then hpair v hv else (G.isPerfectDomination_iff S).mp hpdom v hv
  refine ⟨Set.eq_univ_iff_forall.mpr fun v ↦ ?_, fun u₁ hu₁ u₂ hu₂ hne ↦ ?_⟩
  · obtain ⟨u, ⟨hu, hvu⟩, _⟩ := huniq v
    exact Set.mem_biUnion hu hvu.symm
  · rw [Function.onFun, Set.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨u, _, hu⟩ := huniq v
    exact hne ((hu u₁ ⟨hu₁, ((G.mem_neighborSet u₁ v).mp hv₁).symm⟩).trans
      (hu u₂ ⟨hu₂, ((G.mem_neighborSet u₂ v).mp hv₂).symm⟩).symm)

/-- Every finite graph with efficient open domination admits a finset `S` that is simultaneously
a perfect dominating set, paired without isolated vertices in `G[S]`, an open packing, and a
minimum total dominating set of cardinality $\gamma_t(G)$. -/
theorem exists_isPerfectDomination_card_eq_totalDominationNumber_of_isEfficientOpenDomination
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.IsEfficientOpenDomination) :
    ∃ S : Finset V, G.IsPerfectDomination (S : Set V) ∧
      (∀ u ∈ S, ∃! v ∈ S, G.Adj u v) ∧ G.IsOpenPacking (S : Set V) ∧
      G.openPackingIsolatedFinset S = ∅ ∧ S.card = totalDominationNumber G := by
  obtain ⟨S₀, hpdom₀, hpair₀⟩ :=
    (isEfficientOpenDomination_iff_exists_isPerfectDomination_paired G).mp hG
  have hS_ex : ∃ S : Finset V, (S : Set V) = S₀ := by
    classical
    exact ⟨S₀.toFinset, Set.coe_toFinset S₀⟩
  obtain ⟨S, hcoe⟩ := hS_ex
  have hpdom : G.IsPerfectDomination (S : Set V) := hcoe ▸ hpdom₀
  have hpair : ∀ u ∈ S, ∃! v ∈ S, G.Adj u v := fun u hu ↦ by
    have hu₀ : u ∈ S₀ := hcoe ▸ Finset.mem_coe.mpr hu
    simpa only [← hcoe, Finset.mem_coe] using hpair₀ u hu₀
  have hD := biUnion_neighborSet_and_pairwiseDisjoint_of_paired hpdom
    fun u hu ↦ hpair u (Finset.mem_coe.mp hu)
  refine ⟨S, hpdom, hpair, IsEfficientOpenDomination.isOpenPacking hD, ?_,
    (IsEfficientOpenDomination.card_eq_totalDominationNumber_eq_openPackingNumber hD).1⟩
  ext u
  simp only [mem_openPackingIsolatedFinset, Finset.notMem_empty, iff_false, not_and]
  intro hu hdisj
  obtain ⟨v, ⟨hv, huv⟩, _⟩ := hpair u hu
  exact Set.disjoint_left.mp hdisj huv hv

/-- Every finite graph with efficient open domination satisfies $\gamma_p(G) \le \gamma_t(G)$. -/
theorem IsEfficientOpenDomination.perfectDominationNumber_le_totalDominationNumber
    [Fintype V] {G : SimpleGraph V} (hG : G.IsEfficientOpenDomination) :
    G.perfectDominationNumber ≤ totalDominationNumber G := by
  classical
  obtain ⟨S, hS, -, -, -, hcard⟩ :=
    exists_isPerfectDomination_card_eq_totalDominationNumber_of_isEfficientOpenDomination hG
  exact (G.perfectDominationNumber_le_of_isPerfectDomination hS).trans_eq hcard

/-- Every nontrivial finite graph with domination number `1` and minimum degree `1` admits
efficient open domination and has total domination number `2`. -/
theorem isEfficientOpenDomination_of_dominationNumber_eq_one_of_minDegree_eq_one
    [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdom : G.dominationNumber = 1) (hmin : G.minDegree = 1) :
    G.IsEfficientOpenDomination ∧ totalDominationNumber G = 2 := by
  classical
  obtain ⟨C, hC_dom, hC_card⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (hC_card.trans hdom)
  have hc_dom : G.IsDominatingSet ({c} : Set V) := by simpa using hC_dom
  have hadj_c : ∀ {v : V}, v ≠ c → G.Adj v c := by
    intro v hvc
    obtain ⟨u, hu, hvu⟩ := (G.isDominatingSet_iff ({c} : Set V)).mp hc_dom v
      (Set.notMem_singleton_iff.mpr hvc)
    rwa [Set.mem_singleton_iff.mp hu] at hvu
  obtain ⟨ℓ, hℓc, hdeg_ℓ⟩ : ∃ ℓ : V, ℓ ≠ c ∧ G.degree ℓ = 1 := by
    by_cases hex : ∃ ℓ : V, ℓ ≠ c ∧ G.degree ℓ = 1
    · exact hex
    · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      have hvc : v = c := by_contra fun hne ↦ hex ⟨v, hne, hv.symm.trans hmin⟩
      have hdeg_c : G.degree c = 1 := hvc ▸ hv.symm.trans hmin
      have hsub : Finset.univ.erase c ⊆ G.neighborFinset c := fun w hw ↦
        (G.mem_neighborFinset c w).mpr (hadj_c (Finset.ne_of_mem_erase hw)).symm
      have hcard_le : Fintype.card V ≤ 2 := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
          G.card_neighborFinset_eq_degree, hdeg_c] at h1
        have _hpos : 0 < Fintype.card V := Fintype.card_pos
        omega
      obtain ⟨ℓ, hℓc⟩ := exists_ne c
      refine ⟨ℓ, hℓc, ?_⟩
      have hN_sub : G.neighborFinset ℓ ⊆ {c} := by
        intro w hw
        rw [Finset.mem_singleton]
        by_contra hwc
        have hwℓ : w ≠ ℓ := (G.ne_of_adj ((G.mem_neighborFinset ℓ w).mp hw)).symm
        have h3 : ({w, ℓ, c} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [hwℓ, hwc]),
          Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hℓc),
          Finset.card_singleton] at h3
        omega
      have hN_sup : ({c} : Finset V) ⊆ G.neighborFinset ℓ :=
        Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset ℓ c).mpr (hadj_c hℓc))
      rw [← G.card_neighborFinset_eq_degree, Finset.Subset.antisymm hN_sub hN_sup,
        Finset.card_singleton]
  have hN_ℓ : G.neighborFinset ℓ = {c} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨(G.mem_neighborFinset ℓ c).mpr (hadj_c hℓc), fun w hw ↦ ?_⟩
    have hcard : (G.neighborFinset ℓ).card = 1 :=
      (G.card_neighborFinset_eq_degree ℓ).trans hdeg_ℓ
    exact Finset.card_le_one.mp hcard.le w hw c
      ((G.mem_neighborFinset ℓ c).mpr (hadj_c hℓc))
  have hadj_ℓ_eq : ∀ {v : V}, G.Adj v ℓ → v = c := fun {v} hvℓ ↦
    Finset.mem_singleton.mp (hN_ℓ ▸ (G.mem_neighborFinset ℓ v).mpr hvℓ.symm)
  have hEff : G.IsEfficientOpenDomination := by
    rw [isEfficientOpenDomination_iff_existsUnique_adj]
    refine ⟨({c, ℓ} : Set V), fun v ↦ ?_⟩
    by_cases hvc : v = c
    · subst hvc
      refine ⟨ℓ, ⟨Set.mem_insert_of_mem v (Set.mem_singleton ℓ), (hadj_c hℓc).symm⟩, ?_⟩
      rintro u ⟨huc | huℓ, hcu⟩
      · exact absurd (huc ▸ hcu) (G.loopless.irrefl v)
      · exact huℓ
    · refine ⟨c, ⟨Set.mem_insert c {ℓ}, hadj_c hvc⟩, ?_⟩
      rintro u ⟨huc | huℓ, hvu⟩
      · exact huc
      · exact absurd (hadj_ℓ_eq (huℓ ▸ hvu)) hvc
  refine ⟨hEff, le_antisymm ?_
    (two_le_totalDominationNumber_of_nonempty hEff.hasNoIsolatedVertices)⟩
  have hT : IsTotalDominatingSet G (({c, ℓ} : Finset V) : Set V) := by
    rw [isTotalDominatingSet_iff]
    intro v
    by_cases hvc : v = c
    · exact ⟨ℓ, by simp, hvc ▸ (hadj_c hℓc).symm⟩
    · exact ⟨c, by simp, hadj_c hvc⟩
  exact (totalDominationNumber_le_of_isTotalDominatingSet hT).trans_eq
    (Finset.card_pair hℓc.symm)

/-- Benchmark witness uniting both theories: `cycleGraph 4` admits efficient open domination
and satisfies $\gamma_p(C_4) \le \gamma_t(C_4)$. -/
theorem isEfficientOpenDomination_cycleGraph_four_perfectDomination :
    (cycleGraph 4).IsEfficientOpenDomination ∧
      (cycleGraph 4).perfectDominationNumber ≤ totalDominationNumber (cycleGraph 4) :=
  ⟨isEfficientOpenDomination_cycleGraph_four,
    isEfficientOpenDomination_cycleGraph_four.perfectDominationNumber_le_totalDominationNumber⟩

/-- Benchmark witness on `starGraph (0 : Fin 4)`: $K_{1, 3}$ admits both efficient closed
domination and efficient open domination, with $\gamma_p(K_{1, 3}) = 1 < 2 = \gamma_t(K_{1, 3})$. -/
theorem efficientClosedAndOpenDomination_starGraph_four :
    (starGraph (0 : Fin 4)).IsEfficientClosedDomination ∧
      (starGraph (0 : Fin 4)).IsEfficientOpenDomination ∧
      (starGraph (0 : Fin 4)).perfectDominationNumber = 1 ∧
      totalDominationNumber (starGraph (0 : Fin 4)) = 2 := by
  have hdom : (starGraph (0 : Fin 4)).dominationNumber = 1 := by
    rw [(isPerfectCode_starGraph_singleton (0 : Fin 4)).dominationNumber_eq]
    simp
  have hmin : (starGraph (0 : Fin 4)).minDegree = 1 := by
    refine le_antisymm ?_
      ((hasNoIsolatedVertices_iff_one_le_minDegree _).mp
        (PaperLib.SimpleGraph.HasNoIsolatedVertices.starGraph 0))
    exact ((starGraph (0 : Fin 4)).minDegree_le_degree 1).trans_eq (by decide)
  obtain ⟨hopen, htot⟩ :=
    isEfficientOpenDomination_of_dominationNumber_eq_one_of_minDegree_eq_one
      (starGraph (0 : Fin 4)) hdom hmin
  exact ⟨isEfficientClosedDomination_starGraph_four, hopen,
    perfectDominationNumber_starGraph_four, htot⟩

end EfficientDomination

end SimpleGraph
