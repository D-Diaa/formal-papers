module

public import PaperLib.Combinatorics.SimpleGraph.SecureDomination.VertexDefense
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import Mathlib.Tactic.FinCases

/-!
# Independence Number Bounds for Secure Domination

Upper bounds on the secure domination number $\gamma_s(G)$ of a finite simple graph in terms of its
independence number $\alpha(G)$ across general graphs and hereditary graph classes, formalized on
canonical Mathlib `SimpleGraph` carriers under standard Lean axioms:

1. **General upper bound** (Merouane--Chellali, 2015): for every nonempty finite graph `G`,
   $\gamma_s(G) + 1 \le 2 \alpha(G)$, and for every finite graph `G`,
   $\gamma_s(G) \le 2 \alpha(G) - 1$.
2. **Claw-free upper bound** (Cockayne--Favaron--Mynhardt, 2003): for every finite claw-free graph
   `G`, $2 \gamma_s(G) \le 3 \alpha(G)$.
3. **Ore's domination bound and triangle-free upper bound** (Ore, 1962; Merouane--Chellali, 2015):
   $2 \gamma(G) \le |V(G)|$ for every finite graph without isolated vertices, and consequently
   $2 \gamma_s(G) \le 3 \alpha(G)$ for every finite triangle-free (`CliqueFree 3`) graph `G`.
4. **$C_5$-free, cograph, and split upper bounds** (Degawa--Saito, 2023): in every finite
   $C_5$-free graph (and hence in every finite cograph and every finite split graph), every maximum
   independent set is a secure dominating set, yielding $\gamma_s(G) \le \alpha(G)$.
5. **Sharpness witnesses**: equality on `cycleGraph 5` ($\gamma_s(C_5) = 3$, $\alpha(C_5) = 2$,
   simultaneously attaining $\gamma_s + 1 = 2 \alpha$ and $2 \gamma_s = 3 \alpha$ on a claw-free
   triangle-free graph) and on `starGraph (none : Option (Fin 3))` ($\gamma_s(K_{1,3}) =
   \alpha(K_{1,3}) = 3$ on a $C_5$-free cograph split tree).

## Main declarations

All declarations below are in the `SimpleGraph` namespace:

- **General bound**: `vertexSecureDominationNumber_add_one_le_two_mul_indepNum`,
  `vertexSecureDominationNumber_le_two_mul_indepNum_sub_one`.
- **Claw-free bound**: `IsClawFree.two_mul_vertexSecureDominationNumber_le_three_mul_indepNum`.
- **Ore's theorem and triangle-free bound**:
  `two_mul_dominationNumber_le_card_of_forall_exists_adj`,
  `CliqueFree.two_mul_vertexSecureDominationNumber_le_three_mul_indepNum`.
- **$C_5$-free, cograph, and split bounds**:
  `IsInducedSubgraphFree.isVertexSecureDominatingSet_of_isMaximumIndepSet_of_cycleGraph_five`,
  `IsInducedSubgraphFree.vertexSecureDominationNumber_le_indepNum_of_cycleGraph_five`,
  `IsCograph.isInducedSubgraphFree_cycleGraph_five`,
  `IsCograph.isVertexSecureDominatingSet_of_isMaximumIndepSet`,
  `IsCograph.vertexSecureDominationNumber_le_indepNum`,
  `IsSplit.isInducedSubgraphFree_cycleGraph_five`,
  `IsSplit.isVertexSecureDominatingSet_of_isMaximumIndepSet`,
  `IsSplit.vertexSecureDominationNumber_le_indepNum`.
- **Sharpness witnesses**: `isClawFree_cycleGraph_five`,
  `vertexSecureDominationNumber_add_one_eq_two_mul_indepNum_cycleGraph_five`,
  `vertexSecureDominationNumber_eq_two_mul_indepNum_sub_one_cycleGraph_five`,
  `two_mul_vertexSecureDominationNumber_eq_three_mul_indepNum_cycleGraph_five`,
  `isInducedSubgraphFree_cycleGraph_five_starGraph`, `isSplit_starGraph`,
  `vertexSecureDominationNumber_starGraph_option_fin_three`,
  `indepNum_starGraph_option_fin_three`,
  `vertexSecureDominationNumber_eq_indepNum_starGraph_option_fin_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Private Independence-Augmentation Helpers -/

section Helpers

variable {V : Type*}

/-- If `I` is a maximum independent set, `w ∉ I`, `U` is the neighborhood of `w` in `I`, and one
can select an external private neighbor `x u ∈ G.epn I u` outside `N[w]` for each `u ∈ U` so that
`{x u | u ∈ U}` is pairwise non-adjacent, then `(I \ U) ∪ {x u | u ∈ U} ∪ {w}` is an independent
set of cardinality `|I| + 1`, contradicting the maximality of `I`. -/
private lemma isMaximumIndepSet_false_of_epn_indep [Finite V]
    {G : SimpleGraph V} {I : Finset V} (hI : G.IsMaximumIndepSet I)
    {w : V} (hwI : w ∉ I) (U : Finset V) (hU : ∀ u, u ∈ U ↔ u ∈ I ∧ G.Adj w u)
    (x : V → V) (hx_epn : ∀ u ∈ U, x u ∈ G.epn (I : Set V) u)
    (hx_nw : ∀ u ∈ U, x u ∉ G.closedNeighborSet w)
    (hx_indep : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ G.Adj (x u₁) (x u₂)) : False := by
  classical
  have hU_sub : U ⊆ I := fun u hu ↦ ((hU u).mp hu).1
  have hx_inj : Set.InjOn x (U : Set V) := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (G.epn_disjoint_of_ne (I : Set V) hne)
      (hx_epn u₁ hu₁) (heq ▸ hx_epn u₂ hu₂)
  have hdisj : Disjoint (I \ U) (U.image x) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz₂
    exact ((G.mem_epn (I : Set V) u (x u)).mp (hx_epn u hu)).1 (Finset.sdiff_subset hz₁)
  have hw_notMem : w ∉ (I \ U) ∪ U.image x := by
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, not_or, not_and, not_exists]
    refine ⟨fun h _ ↦ hwI h, fun u hu hxw ↦ ?_⟩
    exact hx_nw u hu ((G.mem_closedNeighborSet w (x u)).mpr (Or.inl hxw))
  let J : Finset V := insert w ((I \ U) ∪ U.image x)
  have hJ_card : J.card = I.card + 1 := by
    rw [Finset.card_insert_of_notMem hw_notMem, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hx_inj, Finset.card_sdiff_add_card_eq_card hU_sub, add_comm]
  have hJ_indep : G.IsIndepSet (J : Set V) := by
    intro a ha b hb hab
    simp only [J, Finset.coe_insert, Finset.coe_union, Finset.coe_sdiff, Finset.coe_image,
      Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Finset.mem_coe, Set.mem_image] at ha hb
    rcases ha with rfl | ⟨haI, haU⟩ | ⟨u₁, hu₁, rfl⟩ <;>
      rcases hb with rfl | ⟨hbI, hbU⟩ | ⟨u₂, hu₂, rfl⟩
    · exact absurd rfl hab
    · exact fun hadj ↦ hbU ((hU b).mpr ⟨hbI, hadj⟩)
    · exact fun hadj ↦ hx_nw u₂ hu₂ ((G.mem_closedNeighborSet a (x u₂)).mpr (Or.inr hadj))
    · exact fun hadj ↦ haU ((hU a).mpr ⟨haI, hadj.symm⟩)
    · exact hI.isIndepSet haI hbI hab
    · intro hadj
      have huniq := ((G.mem_epn_iff_unique_neighbor (I : Set V) u₂ (x u₂)).mp (hx_epn u₂ hu₂)).2.2.2
      exact haU (huniq a haI hadj.symm ▸ hu₂)
    · exact fun hadj ↦ hx_nw u₁ hu₁ ((G.mem_closedNeighborSet b (x u₁)).mpr (Or.inr hadj.symm))
    · intro hadj
      have huniq := ((G.mem_epn_iff_unique_neighbor (I : Set V) u₁ (x u₁)).mp (hx_epn u₁ hu₁)).2.2.2
      exact hbU (huniq b hbI hadj ▸ hu₁)
    · have hne : u₁ ≠ u₂ := fun heq ↦ hab (congrArg x heq)
      exact hx_indep u₁ hu₁ u₂ hu₂ hne
  have hle := hI.maximum J hJ_indep
  omega

/-- Two-vertex specialization of `isMaximumIndepSet_false_of_epn_indep` when `N(w) ∩ I = {u₁, u₂}`.
-/
private lemma isMaximumIndepSet_false_of_pair [Finite V]
    {G : SimpleGraph V} {I : Finset V} (hI : G.IsMaximumIndepSet I)
    {w u₁ u₂ x₁ x₂ : V} (hwI : w ∉ I) (hu₁ : u₁ ∈ I) (hu₂ : u₂ ∈ I) (hne : u₁ ≠ u₂)
    (hvw₁ : G.Adj w u₁) (hvw₂ : G.Adj w u₂)
    (honly : ∀ u ∈ I, G.Adj w u → u = u₁ ∨ u = u₂)
    (hx₁ : x₁ ∈ G.epn (I : Set V) u₁) (hx₂ : x₂ ∈ G.epn (I : Set V) u₂)
    (hnx₁ : x₁ ∉ G.closedNeighborSet w) (hnx₂ : x₂ ∉ G.closedNeighborSet w)
    (hnadj : ¬ G.Adj x₁ x₂) : False := by
  classical
  refine isMaximumIndepSet_false_of_epn_indep hI hwI ({u₁, u₂} : Finset V) (fun u ↦ ?_)
    (fun u ↦ if u = u₁ then x₁ else x₂) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    (fun a ha b hb hab ↦ ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hu₁, h1 ▸ hvw₁⟩) (fun h2 ↦ ⟨h2 ▸ hu₂, h2 ▸ hvw₂⟩),
      fun ⟨huI, hadj⟩ ↦ honly u huI hadj⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · simp [hx₁]
    · simp [hne.symm, hx₂]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · simp [hnx₁]
    · simp [hne.symm, hnx₂]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · simp [hne.symm, hnadj]
    · have hnx₂₁ : ¬ G.Adj x₂ x₁ := fun h ↦ hnadj h.symm
      simp [hne.symm, hnx₂₁]
    · exact absurd rfl hab

private lemma one_le_card_of_isMaximumIndepSet [Finite V] [Nonempty V] {G : SimpleGraph V}
    {I : Finset V} (hI : G.IsMaximumIndepSet I) : 1 ≤ I.card := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h1 : ({v₀} : Finset V).card ≤ I.card := hI.maximum {v₀} (by simp [IsIndepSet])
  simpa using h1

/-- Adding an external private neighbor `x ∈ G.epn I u` into a superset `S` of `I` eliminates all
external private neighbors of `u`. -/
private lemma epn_eq_empty_of_mem_epn_mem {G : SimpleGraph V} {I S : Set V} {u x : V}
    (hI : G.IsClique (G.epn I u)) (hIS : I ⊆ S) (huI : u ∈ I)
    (hx_epn : x ∈ G.epn I u) (hxS : x ∈ S) : G.epn S u = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hyI : y ∈ G.epn I u := G.epn_mono_left hIS huI hy
  have hyx : y ≠ x := fun heq ↦ ((G.mem_epn S u y).mp hy).1 (heq ▸ hxS)
  have hadj : G.Adj y x := hI hyI hx_epn hyx
  have huniq := ((G.mem_epn_iff_unique_neighbor S u y).mp hy).2.2.2
  have hxu : x = u := huniq x hxS hadj
  exact ((G.mem_epn I u x).mp hx_epn).1 (hxu ▸ huI)

end Helpers

/-! ### 2. General Upper Bound (Merouane--Chellali) -/

section GeneralBound

variable {V : Type*}

/-- Merouane--Chellali bound for nonempty finite graphs:
$\gamma_s(G) + 1 \le 2 \alpha(G)$. -/
theorem vertexSecureDominationNumber_add_one_le_two_mul_indepNum [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : G.vertexSecureDominationNumber + 1 ≤ 2 * G.indepNum := by
  classical
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hI_card : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hI
  have hI_pos : 1 ≤ I.card := one_le_card_of_isMaximumIndepSet hI
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hI_pos)
  have hex : ∀ u : V, ∃ y : V, (G.epn (I : Set V) u).Nonempty → y ∈ G.epn (I : Set V) u := by
    intro u
    by_cases h : (G.epn (I : Set V) u).Nonempty
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    · exact ⟨u, fun hc ↦ absurd hc h⟩
  choose pick hpick using hex
  let S : Finset V := I ∪ (I.erase u₀).image pick
  have hIS : (I : Set V) ⊆ (S : Set V) := by
    intro z hz
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ hz)
  have hS_dom : G.IsDominatingSet (S : Set V) := hI.isDominatingSet.mono hIS
  have hepn_empty : ∀ u ∈ I, u ≠ u₀ → G.epn (S : Set V) u = ∅ := by
    intro u huI hne
    by_cases hne_epn : (G.epn (I : Set V) u).Nonempty
    · have hp_epn : pick u ∈ G.epn (I : Set V) u := hpick u hne_epn
      have hp_mem : pick u ∈ (S : Set V) := Finset.mem_coe.mpr <|
        Finset.mem_union_right _ (Finset.mem_image_of_mem pick (Finset.mem_erase.mpr ⟨hne, huI⟩))
      exact epn_eq_empty_of_mem_epn_mem (hI.epn_isClique u) hIS huI hp_epn hp_mem
    · rw [Set.not_nonempty_iff_eq_empty] at hne_epn
      exact Set.eq_empty_of_subset (G.epn_mono_left hIS huI) hne_epn
  have hS_sec : G.IsVertexSecureDominatingSet (S : Set V) := by
    rw [isVertexSecureDominatingSet_iff]
    refine ⟨hS_dom, fun w hwS ↦ ?_⟩
    have hwI : w ∉ (I : Set V) := fun h ↦ hwS (hIS h)
    by_cases hother : ∃ u ∈ I, u ≠ u₀ ∧ G.Adj w u
    · obtain ⟨u, huI, hne, hadj⟩ := hother
      exact hS_dom.isDefended_of_epn_eq_empty hwS (hIS huI) hadj (hepn_empty u huI hne)
    · obtain ⟨u₁, hu₁I, hadj₁⟩ := hI.isDominatingSet w hwI
      have hu₁_eq : u₁ = u₀ := by
        by_contra hne
        exact hother ⟨u₁, hu₁I, hne, hadj₁⟩
      rw [hu₁_eq] at hadj₁
      have hw_epn : w ∈ G.epn (I : Set V) u₀ := by
        rw [mem_epn_iff_unique_neighbor]
        refine ⟨hwI, hu₀, hadj₁, fun u huI hadj ↦ ?_⟩
        by_contra hne
        exact hother ⟨u, huI, hne, hadj⟩
      refine (G.isDefended_iff (S : Set V) w).mpr ⟨u₀,
        (hS_dom.isDefendedBy_iff_epn_subset_closedNeighborSet hwS (hIS hu₀) hadj₁).mpr
          fun z hz ↦ ?_⟩
      have hzI : z ∈ G.epn (I : Set V) u₀ := G.epn_mono_left hIS hu₀ hz
      by_cases hzw : z = w
      · exact (G.mem_closedNeighborSet w z).mpr (Or.inl hzw)
      · exact (G.mem_closedNeighborSet w z).mpr (Or.inr (hI.epn_isClique u₀ hw_epn hzI
          (Ne.symm hzw)))
  have hS_card : S.card + 1 ≤ 2 * I.card := by
    have h1 : S.card ≤ I.card + ((I.erase u₀).image pick).card := Finset.card_union_le _ _
    have h2 : ((I.erase u₀).image pick).card ≤ (I.erase u₀).card := Finset.card_image_le
    have h3 : (I.erase u₀).card = I.card - 1 := Finset.card_erase_of_mem hu₀
    omega
  have hle := G.vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet hS_sec
  omega

/-- Merouane--Chellali general upper bound on the secure domination number:
$\gamma_s(G) \le 2 \alpha(G) - 1$ for every finite graph `G`. -/
theorem vertexSecureDominationNumber_le_two_mul_indepNum_sub_one [Fintype V] (G : SimpleGraph V) :
    G.vertexSecureDominationNumber ≤ 2 * G.indepNum - 1 := by
  by_cases hne : Nonempty V
  · have h := G.vertexSecureDominationNumber_add_one_le_two_mul_indepNum
    omega
  · rw [not_nonempty_iff] at hne
    simp

end GeneralBound

/-! ### 3. Claw-Free Upper Bound (Cockayne--Favaron--Mynhardt) -/

section ClawFreeBound

variable {V : Type*}

private lemma isClawFree_false_of_three {G : SimpleGraph V} (hG : G.IsClawFree)
    {c a b d : V} (ha : G.Adj c a) (hb : G.Adj c b) (hd : G.Adj c d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hnab : ¬ G.Adj a b) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) : False := by
  classical
  let t : Finset V := {a, b, d}
  have ht_sub : (t : Set V) ⊆ G.neighborSet c := by
    intro x hx
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hd
  have ht_card : t.card = 3 := by
    have ha_not : a ∉ ({b, d} : Finset V) := by simp [hab, had]
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hbd]
  have ht_indep : G.IsIndepSet (t : Set V) := by
    intro x hx y hy hxy
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hnab
    · exact hnad
    · exact fun h ↦ hnab h.symm
    · exact absurd rfl hxy
    · exact hnbd
    · exact fun h ↦ hnad h.symm
    · exact fun h ↦ hnbd h.symm
    · exact absurd rfl hxy
  exact (isClawFree_iff G).mp hG c t ht_sub ⟨ht_indep, ht_card⟩

private noncomputable def badDefenders (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact S.filter fun u ↦ ∃ v, v ∉ S ∧ G.Adj v u ∧ ¬ G.IsDefended (S : Set V) v

private lemma mem_badDefenders_iff (G : SimpleGraph V) (S : Finset V) (u : V) :
    u ∈ badDefenders G S ↔ u ∈ S ∧ ∃ v, v ∉ S ∧ G.Adj v u ∧ ¬ G.IsDefended (S : Set V) v := by
  classical
  simp [badDefenders]

private lemma isVertexSecureDominatingSet_of_badDefenders_eq_empty
    {G : SimpleGraph V} {S : Finset V} (hdom : G.IsDominatingSet (S : Set V))
    (hempty : badDefenders G S = ∅) : G.IsVertexSecureDominatingSet (S : Set V) := by
  rw [isVertexSecureDominatingSet_iff]
  refine ⟨hdom, fun v hvS ↦ ?_⟩
  by_contra hndef
  obtain ⟨u, huS, hadj⟩ := hdom v hvS
  have hmem : u ∈ badDefenders G S :=
    (mem_badDefenders_iff G S u).mpr ⟨huS, v, hvS, hadj, hndef⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty u hmem

private lemma clawFree_step [Finite V] {G : SimpleGraph V} (hG : G.IsClawFree)
    {I S : Finset V} (hI : G.IsMaximumIndepSet I) (hIS : I ⊆ S)
    (hbad_sub : badDefenders G S ⊆ I) (hbad_ne : (badDefenders G S).Nonempty) :
    ∃ S' : Finset V, S ⊆ S' ∧ S'.card = S.card + 1 ∧ badDefenders G S' ⊆ I ∧
      (badDefenders G S').card + 2 ≤ (badDefenders G S).card := by
  classical
  have hIS_set : (I : Set V) ⊆ (S : Set V) := Finset.coe_subset.mpr hIS
  have hS_dom : G.IsDominatingSet (S : Set V) := hI.isDominatingSet.mono hIS_set
  obtain ⟨u_init, hu_init⟩ := hbad_ne
  obtain ⟨_, v, hvS, _, hv_ndef⟩ := (mem_badDefenders_iff G S u_init).mp hu_init
  have hvS_set : v ∉ (S : Set V) := hvS
  have hvI : v ∉ I := fun h ↦ hvS (hIS h)
  let U : Finset V := S.filter fun u ↦ G.Adj v u
  have hU_bad : U ⊆ badDefenders G S := fun u hu ↦ by
    obtain ⟨huS, hadj⟩ := Finset.mem_filter.mp hu
    exact (mem_badDefenders_iff G S u).mpr ⟨huS, v, hvS, hadj, hv_ndef⟩
  have hU_sub_I : U ⊆ I := hU_bad.trans hbad_sub
  have hU_mem_I : ∀ u ∈ I, u ∈ U ↔ G.Adj v u := fun u huI ↦ by
    simp only [U, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨hIS huI, hadj⟩⟩
  have hU_ge_two : 2 ≤ U.card := by
    obtain ⟨u₀, hu₀S, hadj₀⟩ := hS_dom v hvS_set
    have hu₀U : u₀ ∈ U := Finset.mem_filter.mpr ⟨hu₀S, hadj₀⟩
    by_contra! hlt
    have hcard1 : U.card = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt)
      (Finset.card_pos.mpr ⟨u₀, hu₀U⟩)
    obtain ⟨u₁, hU_eq⟩ := Finset.card_eq_one.mp hcard1
    have hu₁U : u₁ ∈ U := hU_eq ▸ Finset.mem_singleton_self u₁
    have hu₁I : u₁ ∈ I := hU_sub_I hu₁U
    have hadj₁ : G.Adj v u₁ := (Finset.mem_filter.mp hu₁U).2
    have hv_epn : v ∈ G.epn (I : Set V) u₁ := by
      rw [mem_epn_iff_unique_neighbor]
      refine ⟨hvI, hu₁I, hadj₁, fun w hwI hadj_vw ↦ ?_⟩
      have hwU : w ∈ U := (hU_mem_I w hwI).mpr hadj_vw
      rw [hU_eq, Finset.mem_singleton] at hwU
      exact hwU
    have hdef : G.IsDefendedBy (S : Set V) v u₁ :=
      (hS_dom.isDefendedBy_iff_epn_subset_closedNeighborSet hvS_set (hIS hu₁I) hadj₁).mpr
        fun y hy ↦ by
          have hyI : y ∈ G.epn (I : Set V) u₁ := G.epn_mono_left hIS_set hu₁I hy
          by_cases hyv : y = v
          · exact (G.mem_closedNeighborSet v y).mpr (Or.inl hyv)
          · exact (G.mem_closedNeighborSet v y).mpr
              (Or.inr (hI.epn_isClique u₁ hv_epn hyI (Ne.symm hyv)))
    exact hv_ndef ((G.isDefended_iff (S : Set V) v).mpr ⟨u₁, hdef⟩)
  have hU_le_two : U.card ≤ 2 := by
    by_contra! hgt
    obtain ⟨t, htU, ht3⟩ := Finset.exists_subset_card_eq hgt
    have ht_nb : (t : Set V) ⊆ G.neighborSet v := fun x hx ↦
      (Finset.mem_filter.mp (htU hx)).2
    have ht_indep : G.IsIndepSet (t : Set V) :=
      hI.isIndepSet.mono (Finset.coe_subset.mpr (htU.trans hU_sub_I))
    exact (isClawFree_iff G).mp hG v t ht_nb ⟨ht_indep, ht3⟩
  obtain ⟨u₁, u₂, hu₁₂, hU_eq⟩ := Finset.card_eq_two.mp (Nat.le_antisymm hU_le_two hU_ge_two)
  have hu₁U : u₁ ∈ U := hU_eq ▸ Finset.mem_insert_self u₁ {u₂}
  have hu₂U : u₂ ∈ U := hU_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
  have hu₁_bad : u₁ ∈ badDefenders G S := hU_bad hu₁U
  have hu₂_bad : u₂ ∈ badDefenders G S := hU_bad hu₂U
  have hu₁I : u₁ ∈ I := hbad_sub hu₁_bad
  have hu₂I : u₂ ∈ I := hbad_sub hu₂_bad
  have hvu₁ : G.Adj v u₁ := (Finset.mem_filter.mp hu₁U).2
  have hvu₂ : G.Adj v u₂ := (Finset.mem_filter.mp hu₂U).2
  have honly_v : ∀ u ∈ I, G.Adj v u → u = u₁ ∨ u = u₂ := fun u huI hadj ↦ by
    have huU : u ∈ U := (hU_mem_I u huI).mpr hadj
    simpa [hU_eq] using huU
  have hnot_sub₁ : ¬ G.epn (S : Set V) u₁ ⊆ G.closedNeighborSet v := fun hsub ↦
    hv_ndef ((G.isDefended_iff (S : Set V) v).mpr ⟨u₁,
      (hS_dom.isDefendedBy_iff_epn_subset_closedNeighborSet hvS_set (hIS hu₁I) hvu₁).mpr hsub⟩)
  have hnot_sub₂ : ¬ G.epn (S : Set V) u₂ ⊆ G.closedNeighborSet v := fun hsub ↦
    hv_ndef ((G.isDefended_iff (S : Set V) v).mpr ⟨u₂,
      (hS_dom.isDefendedBy_iff_epn_subset_closedNeighborSet hvS_set (hIS hu₂I) hvu₂).mpr hsub⟩)
  obtain ⟨x₁, hx₁_epnS, hx₁_nv⟩ := Set.not_subset.mp hnot_sub₁
  obtain ⟨x₂, hx₂_epnS, hx₂_nv⟩ := Set.not_subset.mp hnot_sub₂
  have hx₁S : x₁ ∉ S := ((G.mem_epn (S : Set V) u₁ x₁).mp hx₁_epnS).1
  have hx₁_epnI : x₁ ∈ G.epn (I : Set V) u₁ := G.epn_mono_left hIS_set hu₁I hx₁_epnS
  have hx₂_epnI : x₂ ∈ G.epn (I : Set V) u₂ := G.epn_mono_left hIS_set hu₂I hx₂_epnS
  let S' : Finset V := insert x₁ S
  have hSS'_set : (S : Set V) ⊆ (S' : Set V) := Finset.coe_subset.mpr (Finset.subset_insert x₁ S)
  have hIS'_set : (I : Set V) ⊆ (S' : Set V) := hIS_set.trans hSS'_set
  have hS'_dom : G.IsDominatingSet (S' : Set V) := hI.isDominatingSet.mono hIS'_set
  have hepn_u₁ : G.epn (S' : Set V) u₁ = ∅ :=
    epn_eq_empty_of_mem_epn_mem (hI.epn_isClique u₁) hIS'_set hu₁I hx₁_epnI
      (Finset.mem_coe.mpr (Finset.mem_insert_self x₁ S))
  have hepn_x₁ : G.epn (S' : Set V) x₁ = ∅ := by
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    have hyI : y ∉ (I : Set V) := fun h ↦
      ((G.mem_epn (S' : Set V) x₁ y).mp hy).1 (hIS'_set h)
    obtain ⟨w, hwI, hadj_yw⟩ := hI.isDominatingSet y hyI
    have huniq := ((G.mem_epn_iff_unique_neighbor (S' : Set V) x₁ y).mp hy).2.2.2
    have hwx₁ : w = x₁ := huniq w (hIS'_set hwI) hadj_yw
    exact ((G.mem_epn (I : Set V) u₁ x₁).mp hx₁_epnI).1 (hwx₁ ▸ hwI)
  have hbad_sub_step : badDefenders G S' ⊆ (badDefenders G S).erase u₁ := by
    intro u hu
    obtain ⟨huS', z, hzS', hzu, hz_ndef⟩ := (mem_badDefenders_iff G S' u).mp hu
    have hne_u₁ : u ≠ u₁ := fun heq ↦
      hz_ndef (hS'_dom.isDefended_of_epn_eq_empty hzS' (heq ▸ huS') (heq ▸ hzu) (heq ▸ hepn_u₁))
    have hne_x₁ : u ≠ x₁ := fun heq ↦
      hz_ndef (hS'_dom.isDefended_of_epn_eq_empty hzS' (heq ▸ huS') (heq ▸ hzu) (heq ▸ hepn_x₁))
    have huS : u ∈ S := (Finset.mem_insert.mp huS').resolve_left hne_x₁
    have hzS : z ∉ S := fun h ↦ hzS' (Finset.mem_insert_of_mem h)
    have hz_ndef_S : ¬ G.IsDefended (S : Set V) z := fun hdef ↦
      hz_ndef (hdef.mono hSS'_set hzS')
    exact Finset.mem_erase.mpr ⟨hne_u₁,
      (mem_badDefenders_iff G S u).mpr ⟨huS, z, hzS, hzu, hz_ndef_S⟩⟩
  have hu₂_not_bad : u₂ ∉ badDefenders G S' := by
    intro hu₂_bad'
    obtain ⟨_, z, hzS', hzu₂, hz_ndef⟩ := (mem_badDefenders_iff G S' u₂).mp hu₂_bad'
    have hzu₁ : ¬ G.Adj z u₁ := fun hadj ↦
      hz_ndef (hS'_dom.isDefended_of_epn_eq_empty hzS' (hIS'_set hu₁I) hadj hepn_u₁)
    have hzx₁ : ¬ G.Adj z x₁ := fun hadj ↦
      hz_ndef (hS'_dom.isDefended_of_epn_eq_empty hzS'
        (Finset.mem_coe.mpr (Finset.mem_insert_self x₁ S)) hadj hepn_x₁)
    have hnot_sub_z : ¬ G.epn (S' : Set V) u₂ ⊆ G.closedNeighborSet z := fun hsub ↦
      hz_ndef ((G.isDefended_iff (S' : Set V) z).mpr ⟨u₂,
        (hS'_dom.isDefendedBy_iff_epn_subset_closedNeighborSet hzS' (hIS'_set hu₂I)
          hzu₂).mpr hsub⟩)
    obtain ⟨y₂, hy₂_epnS', hy₂_nz⟩ := Set.not_subset.mp hnot_sub_z
    have hy₂_epnI : y₂ ∈ G.epn (I : Set V) u₂ := G.epn_mono_left hIS'_set hu₂I hy₂_epnS'
    have hx₁_ne_u₂ : x₁ ≠ u₂ := fun heq ↦ hx₁S (heq ▸ hIS hu₂I)
    have hnx₁y₂ : ¬ G.Adj x₁ y₂ := fun hadj ↦ by
      have huniq := ((G.mem_epn_iff_unique_neighbor (S' : Set V) u₂ y₂).mp hy₂_epnS').2.2.2
      exact hx₁_ne_u₂ (huniq x₁ (Finset.mem_coe.mpr (Finset.mem_insert_self x₁ S)) hadj.symm)
    have hvy₂_ne : v ≠ y₂ := fun heq ↦ by
      have huniq := ((G.mem_epn_iff_unique_neighbor (S' : Set V) u₂ y₂).mp hy₂_epnS').2.2.2
      exact hu₁₂ (huniq u₁ (hIS'_set hu₁I) (heq ▸ hvu₁))
    have hadj_vy₂ : G.Adj v y₂ := by
      by_contra hnvy₂
      have hy₂_nv : y₂ ∉ G.closedNeighborSet v := by
        rw [mem_closedNeighborSet]
        exact not_or.mpr ⟨hvy₂_ne.symm, hnvy₂⟩
      exact isMaximumIndepSet_false_of_pair hI hvI hu₁I hu₂I hu₁₂ hvu₁ hvu₂ honly_v
        hx₁_epnI hy₂_epnI hx₁_nv hy₂_nv hnx₁y₂
    have hadj_x₁x₂ : G.Adj x₁ x₂ := by
      by_contra hnx₁x₂
      exact isMaximumIndepSet_false_of_pair hI hvI hu₁I hu₂I hu₁₂ hvu₁ hvu₂ honly_v
        hx₁_epnI hx₂_epnI hx₁_nv hx₂_nv hnx₁x₂
    have hz_ne_y₂ : z ≠ y₂ := fun heq ↦
      hy₂_nz ((G.mem_closedNeighborSet z y₂).mpr (Or.inl heq.symm))
    have hnzy₂ : ¬ G.Adj z y₂ := fun hadj ↦
      hy₂_nz ((G.mem_closedNeighborSet z y₂).mpr (Or.inr hadj))
    have hnu₁y₂ : ¬ G.Adj u₁ y₂ := fun hadj ↦ by
      have huniq := ((G.mem_epn_iff_unique_neighbor (I : Set V) u₂ y₂).mp hy₂_epnI).2.2.2
      exact hu₁₂ (huniq u₁ hu₁I hadj.symm)
    have hnvz : ¬ G.Adj v z := fun hadj_vz ↦
      isClawFree_false_of_three hG hvu₁ hadj_vz hadj_vy₂
        (fun heq ↦ hzS' (heq ▸ hIS'_set hu₁I))
        (fun heq ↦ ((G.mem_epn (S' : Set V) u₂ y₂).mp hy₂_epnS').1 (heq ▸ hIS'_set hu₁I))
        hz_ne_y₂
        (fun h ↦ hzu₁ h.symm) hnu₁y₂ hnzy₂
    have hv_ne_z : v ≠ z := fun heq ↦ hzu₁ (heq ▸ hvu₁)
    have hv_ne_x₂ : v ≠ x₂ := fun heq ↦
      hx₂_nv ((G.mem_closedNeighborSet v x₂).mpr (Or.inl heq.symm))
    have hnvx₂ : ¬ G.Adj v x₂ := fun hadj ↦
      hx₂_nv ((G.mem_closedNeighborSet v x₂).mpr (Or.inr hadj))
    have hz_ne_x₂ : z ≠ x₂ := fun heq ↦ hzx₁ (heq ▸ hadj_x₁x₂.symm)
    have hadj_zx₂ : G.Adj z x₂ := by
      by_contra hnzx₂
      exact isClawFree_false_of_three hG hvu₂.symm hzu₂.symm
        (((G.mem_epn_iff_unique_neighbor (I : Set V) u₂ x₂).mp hx₂_epnI).2.2.1.symm)
        hv_ne_z hv_ne_x₂ hz_ne_x₂ hnvz hnvx₂ hnzx₂
    have hx₂_ne_y₂ : x₂ ≠ y₂ := fun heq ↦ hnvx₂ (heq ▸ hadj_vy₂)
    have hadj_x₂y₂ : G.Adj x₂ y₂ := hI.epn_isClique u₂ hx₂_epnI hy₂_epnI hx₂_ne_y₂
    exact isClawFree_false_of_three hG hadj_x₁x₂.symm hadj_zx₂.symm hadj_x₂y₂
      (fun heq ↦ hzS' (heq ▸ Finset.mem_insert_self x₁ S))
      (fun heq ↦ ((G.mem_epn (S' : Set V) u₂ y₂).mp hy₂_epnS').1
        (heq ▸ Finset.mem_insert_self x₁ S))
      hz_ne_y₂
      (fun h ↦ hzx₁ h.symm) hnx₁y₂ hnzy₂
  have hbad_sub₂ : badDefenders G S' ⊆ ((badDefenders G S).erase u₁).erase u₂ := fun u hu ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hu₂_not_bad (heq ▸ hu), hbad_sub_step hu⟩
  refine ⟨S', Finset.subset_insert x₁ S, Finset.card_insert_of_notMem hx₁S,
    (hbad_sub_step.trans (Finset.erase_subset u₁ _)).trans hbad_sub, ?_⟩
  have hle_card := Finset.card_le_card hbad_sub₂
  have hu₂_mem_erase : u₂ ∈ (badDefenders G S).erase u₁ :=
    Finset.mem_erase.mpr ⟨hu₁₂.symm, hu₂_bad⟩
  rw [Finset.card_erase_of_mem hu₂_mem_erase, Finset.card_erase_of_mem hu₁_bad] at hle_card
  have hcard_ge_two : 2 ≤ (badDefenders G S).card :=
    hU_ge_two.trans (Finset.card_le_card hU_bad)
  omega

private lemma clawFree_iter [Finite V] {G : SimpleGraph V} (hG : G.IsClawFree)
    {I : Finset V} (hI : G.IsMaximumIndepSet I) :
    ∀ (k : ℕ) (S : Finset V), I ⊆ S → badDefenders G S ⊆ I →
      (badDefenders G S).card ≤ k →
      2 * (S.card - I.card) + (badDefenders G S).card ≤ I.card →
      ∃ T : Finset V, G.IsVertexSecureDominatingSet (T : Set V) ∧ 2 * T.card ≤ 3 * I.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hIS hbad_sub hbad_k hinv
    by_cases hne : (badDefenders G S).Nonempty
    · obtain ⟨S', hSS', hcard_S', hbad'_sub, hbad'_card⟩ := clawFree_step hG hI hIS hbad_sub hne
      have hIS_card : I.card ≤ S.card := Finset.card_le_card hIS
      have hk_pos : (badDefenders G S').card < k := by omega
      refine ih (badDefenders G S').card hk_pos S' (hIS.trans hSS') hbad'_sub le_rfl ?_
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hdom : G.IsDominatingSet (S : Set V) :=
        hI.isDominatingSet.mono (Finset.coe_subset.mpr hIS)
      have hsec := isVertexSecureDominatingSet_of_badDefenders_eq_empty hdom hne
      have hIS_card : I.card ≤ S.card := Finset.card_le_card hIS
      rw [hne, Finset.card_empty] at hinv
      exact ⟨S, hsec, by omega⟩

/-- Cockayne--Favaron--Mynhardt bound for finite claw-free graphs:
$2 \gamma_s(G) \le 3 \alpha(G)$. -/
theorem IsClawFree.two_mul_vertexSecureDominationNumber_le_three_mul_indepNum [Fintype V]
    {G : SimpleGraph V} (hG : G.IsClawFree) :
    2 * G.vertexSecureDominationNumber ≤ 3 * G.indepNum := by
  classical
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hI_card : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hI
  have hbad_I : badDefenders G I ⊆ I := fun u hu ↦ ((mem_badDefenders_iff G I u).mp hu).1
  obtain ⟨T, hT_sec, hT_card⟩ := clawFree_iter hG hI (badDefenders G I).card I
    Finset.Subset.rfl hbad_I le_rfl (by
      have hle := Finset.card_le_card hbad_I
      omega)
  have hle := G.vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet hT_sec
  omega

end ClawFreeBound

/-! ### 4. Ore's Theorem and the Triangle-Free Upper Bound (Merouane--Chellali) -/

section TriangleFreeBound

variable {V : Type*}

/-- Ore's domination bound: in every finite simple graph `G` without isolated vertices,
$2 \gamma(G) \le |V(G)|$. Indeed, for any minimum dominating set `M`, the complement `V \ M` is
also a dominating set. -/
theorem two_mul_dominationNumber_le_card_of_forall_exists_adj [Fintype V] {G : SimpleGraph V}
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) : 2 * G.dominationNumber ≤ Fintype.card V := by
  classical
  obtain ⟨M, hM_dom, hM_card⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hcompl_dom : G.IsDominatingSet ((Finset.univ \ M : Finset V) : Set V) := by
    intro v hv
    have hvM : v ∈ M := by
      simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
        Finset.mem_coe, not_not] at hv
      exact hv
    by_contra! hno
    obtain ⟨w₀, hw₀_adj⟩ := hno_iso v
    have hw₀M : w₀ ∈ M := by
      by_contra hw₀_not
      exact hno w₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀, hw₀_not⟩) hw₀_adj
    have herase_dom : G.IsDominatingSet ((M.erase v : Finset V) : Set V) := by
      intro x hx
      by_cases hxv : x = v
      · subst hxv
        exact ⟨w₀, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw₀_adj.ne.symm, hw₀M⟩), hw₀_adj⟩
      · have hxM : x ∉ M := fun hmem ↦
          hx (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hmem⟩))
        obtain ⟨u, huM, hadj_xu⟩ := hM_dom x hxM
        have huv : u ≠ v := fun heq ↦
          hno x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxM⟩) (heq ▸ hadj_xu.symm)
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv, huM⟩), hadj_xu⟩
    have hlt : (M.erase v).card < M.card := Finset.card_erase_lt_of_mem hvM
    have hle := G.dominationNumber_le_of_isDominatingSet herase_dom
    omega
  have hle_compl := G.dominationNumber_le_of_isDominatingSet hcompl_dom
  have hsum : M.card + (Finset.univ \ M).card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
      (Finset.subset_univ M), Finset.card_univ]
  omega

private lemma subsingleton_epn_of_cliqueFree_three [Finite V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {I : Finset V} (hI : G.IsMaximumIndepSet I) (u : V) :
    (G.epn (I : Set V) u).Subsingleton := by
  classical
  intro x hx y hy
  by_contra hxy
  have hxu := (G.mem_epn_iff_unique_neighbor (I : Set V) u x).mp hx
  have hyu := (G.mem_epn_iff_unique_neighbor (I : Set V) u y).mp hy
  have hux : u ≠ x := fun heq ↦ hxu.1 (heq ▸ hxu.2.1)
  have huy : u ≠ y := fun heq ↦ hyu.1 (heq ▸ hyu.2.1)
  have hadj_xy : G.Adj x y := hI.epn_isClique u hx hy hxy
  let K : Finset V := {u, x, y}
  have hK_card : K.card = 3 := by
    have hu_not : u ∉ ({x, y} : Finset V) := by simp [hux, huy]
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_pair hxy]
  have hK_clique : G.IsClique (K : Set V) := by
    intro a ha b hb hab
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact hxu.2.2.1.symm
    · exact hyu.2.2.1.symm
    · exact hxu.2.2.1
    · exact absurd rfl hab
    · exact hadj_xy
    · exact hyu.2.2.1
    · exact hadj_xy.symm
    · exact absurd rfl hab
  exact hG K ⟨hK_clique, hK_card⟩

/-- Merouane--Chellali bound for finite triangle-free graphs:
if `G` is `CliqueFree 3`, then $2 \gamma_s(G) \le 3 \alpha(G)$. -/
theorem CliqueFree.two_mul_vertexSecureDominationNumber_le_three_mul_indepNum [Fintype V]
    {G : SimpleGraph V} (hG : G.CliqueFree 3) :
    2 * G.vertexSecureDominationNumber ≤ 3 * G.indepNum := by
  classical
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hI_card : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hI
  have hex : ∀ u : V, ∃ y : V, (G.epn (I : Set V) u).Nonempty → y ∈ G.epn (I : Set V) u := by
    intro u
    by_cases h : (G.epn (I : Set V) u).Nonempty
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    · exact ⟨u, fun hc ↦ absurd hc h⟩
  choose x hx using hex
  let I₁ : Finset V := I.filter fun u ↦ (G.epn (I : Set V) u).Nonempty
  have hx_epn : ∀ u ∈ I₁, G.epn (I : Set V) u = {x u} := by
    intro u hu
    have hne : (G.epn (I : Set V) u).Nonempty := (Finset.mem_filter.mp hu).2
    have hmem : x u ∈ G.epn (I : Set V) u := hx u hne
    exact Set.eq_singleton_iff_unique_mem.mpr
      ⟨hmem, fun y hy ↦ subsingleton_epn_of_cliqueFree_three hG hI u hy hmem⟩
  let E : Finset V := I₁.image x
  have hE_not_I : ∀ e ∈ E, e ∉ I := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    have hmem : x u ∈ G.epn (I : Set V) u := by rw [hx_epn u hu]; exact Set.mem_singleton _
    exact ((G.mem_epn (I : Set V) u (x u)).mp hmem).1
  let E₁ : Finset V := E.filter fun e ↦ ∃ e' ∈ E, G.Adj e e'
  have hE₁_card : E₁.card ≤ I.card :=
    (Finset.card_filter_le E _).trans
      (Finset.card_image_le.trans (Finset.card_filter_le I _))
  have hH_no_iso : ∀ a : (E₁ : Set V), ∃ b : (E₁ : Set V), (G.induce (E₁ : Set V)).Adj a b := by
    rintro ⟨e, he⟩
    obtain ⟨heE, e', he'E, hadj⟩ := Finset.mem_filter.mp he
    have he'E₁ : e' ∈ E₁ := Finset.mem_filter.mpr ⟨he'E, e, heE, hadj.symm⟩
    exact ⟨⟨e', he'E₁⟩, hadj⟩
  have hOre := two_mul_dominationNumber_le_card_of_forall_exists_adj (G := G.induce (E₁ : Set V))
    hH_no_iso
  have hcard_E₁ : Fintype.card (E₁ : Set V) = E₁.card := Fintype.card_coe E₁
  rw [hcard_E₁] at hOre
  obtain ⟨T₀, hT₀_dom, hT₀_card⟩ :=
    (G.induce (E₁ : Set V)).exists_isDominatingSet_card_eq_dominationNumber
  let T : Finset V := T₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hT_sub : T ⊆ E₁ := by
    intro t ht
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ht
    exact a.2
  have hT_card : 2 * T.card ≤ I.card := by
    have hc : T.card = T₀.card := Finset.card_map _
    omega
  let S : Finset V := I ∪ T
  have hIS : (I : Set V) ⊆ (S : Set V) := Finset.coe_subset.mpr Finset.subset_union_left
  have hS_dom : G.IsDominatingSet (S : Set V) := hI.isDominatingSet.mono hIS
  have hepn_empty_of_not_I₁ : ∀ u ∈ I, u ∉ I₁ → G.epn (S : Set V) u = ∅ := by
    intro u huI huI₁
    have hnot : ¬ (G.epn (I : Set V) u).Nonempty := fun hne ↦
      huI₁ (Finset.mem_filter.mpr ⟨huI, hne⟩)
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    exact Set.eq_empty_of_subset (G.epn_mono_left hIS huI) hnot
  have hepn_empty_of_mem_E₁ : ∀ u ∈ I₁, x u ∈ E₁ → G.epn (S : Set V) u = ∅ := by
    intro u huI₁ hxuE₁
    have huI : u ∈ I := (Finset.mem_filter.mp huI₁).1
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    have hyI : y ∈ G.epn (I : Set V) u := G.epn_mono_left hIS huI hy
    rw [hx_epn u huI₁, Set.mem_singleton_iff] at hyI
    subst hyI
    by_cases hmemT₀ : (⟨x u, hxuE₁⟩ : (E₁ : Set V)) ∈ T₀
    · have hmemT : x u ∈ T :=
        Finset.mem_map.mpr ⟨⟨x u, hxuE₁⟩, hmemT₀, rfl⟩
      exact ((G.mem_epn (S : Set V) u (x u)).mp hy).1
        (Finset.mem_coe.mpr (Finset.mem_union_right I hmemT))
    · obtain ⟨⟨t, htE₁⟩, htT₀, hadj_xt⟩ := hT₀_dom ⟨x u, hxuE₁⟩ hmemT₀
      have htT : t ∈ T := Finset.mem_map.mpr ⟨⟨t, htE₁⟩, htT₀, rfl⟩
      have htS : t ∈ (S : Set V) := Finset.mem_coe.mpr (Finset.mem_union_right I htT)
      have huniq := ((G.mem_epn_iff_unique_neighbor (S : Set V) u (x u)).mp hy).2.2.2
      have htu : t = u := huniq t htS hadj_xt
      exact hE_not_I t (Finset.filter_subset _ E htE₁) (htu ▸ huI)
  have hS_sec : G.IsVertexSecureDominatingSet (S : Set V) := by
    rw [isVertexSecureDominatingSet_iff]
    refine ⟨hS_dom, fun w hwS ↦ ?_⟩
    by_contra hw_ndef
    have hwI : w ∉ I := fun h ↦ hwS (hIS h)
    let U : Finset V := I.filter fun u ↦ G.Adj w u
    have hU_iff : ∀ u, u ∈ U ↔ u ∈ I ∧ G.Adj w u := fun u ↦ Finset.mem_filter
    have hU_in_I₁ : ∀ u ∈ U, u ∈ I₁ := by
      intro u huU
      obtain ⟨huI, hadj⟩ := Finset.mem_filter.mp huU
      by_contra hu_not
      exact hw_ndef (hS_dom.isDefended_of_epn_eq_empty hwS (hIS huI) hadj
        (hepn_empty_of_not_I₁ u huI hu_not))
    have hU_not_E₁ : ∀ u ∈ U, x u ∉ E₁ := by
      intro u huU hxuE₁
      obtain ⟨huI, hadj⟩ := Finset.mem_filter.mp huU
      exact hw_ndef (hS_dom.isDefended_of_epn_eq_empty hwS (hIS huI) hadj
        (hepn_empty_of_mem_E₁ u (hU_in_I₁ u huU) hxuE₁))
    have hx_U_epn : ∀ u ∈ U, x u ∈ G.epn (I : Set V) u := fun u huU ↦ by
      rw [hx_epn u (hU_in_I₁ u huU)]
      exact Set.mem_singleton _
    have hx_U_nw : ∀ u ∈ U, x u ∉ G.closedNeighborSet w := by
      intro u huU hmem
      obtain ⟨huI, hadj⟩ := Finset.mem_filter.mp huU
      refine hw_ndef ((G.isDefended_iff (S : Set V) w).mpr ⟨u,
        (hS_dom.isDefendedBy_iff_epn_subset_closedNeighborSet hwS (hIS huI) hadj).mpr
          fun z hz ↦ ?_⟩)
      have hzI : z ∈ G.epn (I : Set V) u := G.epn_mono_left hIS huI hz
      rw [hx_epn u (hU_in_I₁ u huU), Set.mem_singleton_iff] at hzI
      exact hzI ▸ hmem
    have hx_U_indep : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ G.Adj (x u₁) (x u₂) := by
      intro u₁ hu₁ u₂ hu₂ _ hadj
      have hx₁E : x u₁ ∈ E := Finset.mem_image_of_mem x (hU_in_I₁ u₁ hu₁)
      have hx₂E : x u₂ ∈ E := Finset.mem_image_of_mem x (hU_in_I₁ u₂ hu₂)
      exact hU_not_E₁ u₁ hu₁ (Finset.mem_filter.mpr ⟨hx₁E, x u₂, hx₂E, hadj⟩)
    exact isMaximumIndepSet_false_of_epn_indep hI hwI U hU_iff x hx_U_epn hx_U_nw hx_U_indep
  have hS_card : S.card ≤ I.card + T.card := Finset.card_union_le I T
  have hle := G.vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet hS_sec
  omega

end TriangleFreeBound

/-! ### 5. $C_5$-Free, Cograph, and Split Upper Bounds (Degawa--Saito) -/

section C5FreeBound

variable {V : Type*}

/-- Degawa--Saito structural theorem: in every finite $C_5$-free graph, every maximum independent
set is a secure dominating set. -/
theorem IsInducedSubgraphFree.isVertexSecureDominatingSet_of_isMaximumIndepSet_of_cycleGraph_five
    [Finite V] {G : SimpleGraph V} (hG : G.IsInducedSubgraphFree (cycleGraph 5)) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) : G.IsVertexSecureDominatingSet (I : Set V) := by
  cases nonempty_fintype V
  classical
  rw [isVertexSecureDominatingSet_iff]
  refine ⟨hI.isDominatingSet, fun v hvI_set ↦ ?_⟩
  by_contra hv_ndef
  have hvI : v ∉ I := hvI_set
  let U : Finset V := I.filter fun u ↦ G.Adj v u
  have hU_iff : ∀ u, u ∈ U ↔ u ∈ I ∧ G.Adj v u := fun u ↦ Finset.mem_filter
  have hex : ∀ u : V, ∃ y : V,
      u ∈ U → y ∈ G.epn (I : Set V) u ∧ y ∉ G.closedNeighborSet v := by
    intro u
    by_cases hu : u ∈ U
    · obtain ⟨huI, hadj⟩ := Finset.mem_filter.mp hu
      have hnot_sub : ¬ G.epn (I : Set V) u ⊆ G.closedNeighborSet v := fun hsub ↦
        hv_ndef ((G.isDefended_iff (I : Set V) v).mpr ⟨u,
          (hI.isDominatingSet.isDefendedBy_iff_epn_subset_closedNeighborSet hvI_set huI
            hadj).mpr hsub⟩)
      obtain ⟨y, hy_epn, hy_nv⟩ := Set.not_subset.mp hnot_sub
      exact ⟨y, fun _ ↦ ⟨hy_epn, hy_nv⟩⟩
    · exact ⟨u, fun hc ↦ absurd hc hu⟩
  choose x hx using hex
  have hx_indep : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ G.Adj (x u₁) (x u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne hadj_x
    obtain ⟨hu₁I, hvu₁⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨hu₂I, hvu₂⟩ := Finset.mem_filter.mp hu₂
    obtain ⟨hx₁_epn, hx₁_nv⟩ := hx u₁ hu₁
    obtain ⟨hx₂_epn, hx₂_nv⟩ := hx u₂ hu₂
    have hx₁_u := (G.mem_epn_iff_unique_neighbor (I : Set V) u₁ (x u₁)).mp hx₁_epn
    have hx₂_u := (G.mem_epn_iff_unique_neighbor (I : Set V) u₂ (x u₂)).mp hx₂_epn
    have hnu₁u₂ : ¬ G.Adj u₁ u₂ := hI.isIndepSet hu₁I hu₂I hne
    have hnu₁x₂ : ¬ G.Adj u₁ (x u₂) := fun hadj ↦ hne (hx₂_u.2.2.2 u₁ hu₁I hadj.symm)
    have hnvx₂ : ¬ G.Adj v (x u₂) := fun hadj ↦
      hx₂_nv ((G.mem_closedNeighborSet v (x u₂)).mpr (Or.inr hadj))
    have hnvx₁ : ¬ G.Adj v (x u₁) := fun hadj ↦
      hx₁_nv ((G.mem_closedNeighborSet v (x u₁)).mpr (Or.inr hadj))
    have hnu₂x₁ : ¬ G.Adj u₂ (x u₁) := fun hadj ↦ hne.symm (hx₁_u.2.2.2 u₂ hu₂I hadj.symm)
    have hc5 : G.HasInducedCycle 5 := (G.hasInducedCycle_five_iff).mpr
      ⟨u₁, v, u₂, x u₂, x u₁, hvu₁.symm, hvu₂, hx₂_u.2.2.1.symm, hadj_x.symm, hx₁_u.2.2.1,
        hnu₁u₂, hnu₁x₂, hnvx₂, hnvx₁, hnu₂x₁⟩
    obtain ⟨f⟩ := (G.hasInducedCycle_iff 5).mp hc5
    exact ((G.isInducedSubgraphFree_iff (cycleGraph 5)).mp hG).false f
  exact isMaximumIndepSet_false_of_epn_indep hI hvI U hU_iff x
    (fun u hu ↦ (hx u hu).1) (fun u hu ↦ (hx u hu).2) hx_indep

/-- Degawa--Saito bound for finite $C_5$-free graphs:
$\gamma_s(G) \le \alpha(G)$. -/
theorem IsInducedSubgraphFree.vertexSecureDominationNumber_le_indepNum_of_cycleGraph_five
    [Fintype V] {G : SimpleGraph V} (hG : G.IsInducedSubgraphFree (cycleGraph 5)) :
    G.vertexSecureDominationNumber ≤ G.indepNum := by
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  exact (G.vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet
    (hG.isVertexSecureDominatingSet_of_isMaximumIndepSet_of_cycleGraph_five hI)).trans_eq
    (G.maximumIndepSet_card_eq_indepNum I hI)

/-- Every cograph is $C_5$-free. -/
theorem IsCograph.isInducedSubgraphFree_cycleGraph_five {G : SimpleGraph V} (hG : G.IsCograph) :
    G.IsInducedSubgraphFree (cycleGraph 5) :=
  (G.isInducedSubgraphFree_iff (cycleGraph 5)).mpr
    ⟨fun f ↦ not_isCograph_cycleGraph_five (f.isCograph hG)⟩

/-- In every finite cograph, every maximum independent set is a secure dominating set. -/
theorem IsCograph.isVertexSecureDominatingSet_of_isMaximumIndepSet [Finite V] {G : SimpleGraph V}
    (hG : G.IsCograph) {I : Finset V} (hI : G.IsMaximumIndepSet I) :
    G.IsVertexSecureDominatingSet (I : Set V) :=
  hG.isInducedSubgraphFree_cycleGraph_five
    |>.isVertexSecureDominatingSet_of_isMaximumIndepSet_of_cycleGraph_five hI

/-- Every finite cograph satisfies $\gamma_s(G) \le \alpha(G)$. -/
theorem IsCograph.vertexSecureDominationNumber_le_indepNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsCograph) : G.vertexSecureDominationNumber ≤ G.indepNum :=
  hG.isInducedSubgraphFree_cycleGraph_five
    |>.vertexSecureDominationNumber_le_indepNum_of_cycleGraph_five

/-- Every split graph is $C_5$-free. -/
theorem IsSplit.isInducedSubgraphFree_cycleGraph_five {G : SimpleGraph V} (hG : G.IsSplit) :
    G.IsInducedSubgraphFree (cycleGraph 5) :=
  (G.isInducedSubgraphFree_iff (cycleGraph 5)).mpr hG.isEmpty_cycleGraph_five_embedding

/-- In every finite split graph, every maximum independent set is a secure dominating set. -/
theorem IsSplit.isVertexSecureDominatingSet_of_isMaximumIndepSet [Finite V] {G : SimpleGraph V}
    (hG : G.IsSplit) {I : Finset V} (hI : G.IsMaximumIndepSet I) :
    G.IsVertexSecureDominatingSet (I : Set V) :=
  hG.isInducedSubgraphFree_cycleGraph_five
    |>.isVertexSecureDominatingSet_of_isMaximumIndepSet_of_cycleGraph_five hI

/-- Every finite split graph satisfies $\gamma_s(G) \le \alpha(G)$. -/
theorem IsSplit.vertexSecureDominationNumber_le_indepNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsSplit) : G.vertexSecureDominationNumber ≤ G.indepNum :=
  hG.isInducedSubgraphFree_cycleGraph_five
    |>.vertexSecureDominationNumber_le_indepNum_of_cycleGraph_five

end C5FreeBound

/-! ### 6. Sharpness Witnesses on $C_5$ and $K_{1,3}$ -/

section Witnesses

private lemma indepNum_cycleGraph_five_eq_two : (cycleGraph 5).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (cycleGraph 5).maximumIndepSet_exists
    rw [← (cycleGraph 5).maximumIndepSet_card_eq_indepNum I hI]
    by_contra! hgt
    have hnot : ∀ S : Finset (Fin 5), 3 ≤ S.card →
        ¬ (cycleGraph 5).IsIndepSet (S : Set (Fin 5)) := by decide
    exact hnot I hgt hI.isIndepSet
  · have hind : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by decide
    exact le_trans (by decide : 2 ≤ ({0, 2} : Finset (Fin 5)).card) hind.card_le_indepNum

/-- The $5$-cycle `cycleGraph 5` is claw-free (every vertex has degree `2 < 3`). -/
theorem isClawFree_cycleGraph_five : (cycleGraph 5).IsClawFree := by
  rw [isClawFree_iff]
  intro v t ht ⟨_, hcard⟩
  have hsub : t ⊆ ((cycleGraph 5).neighborFinset v) := fun x hx ↦
    ((cycleGraph 5).mem_neighborFinset v x).mpr (ht hx)
  have hle := Finset.card_le_card hsub
  have hdeg : ((cycleGraph 5).neighborFinset v).card = 2 := by
    fin_cases v <;> decide
  omega

/-- Sharpness of `vertexSecureDominationNumber_add_one_le_two_mul_indepNum` on $C_5$:
$\gamma_s(C_5) + 1 = 2 \alpha(C_5) = 4$. -/
theorem vertexSecureDominationNumber_add_one_eq_two_mul_indepNum_cycleGraph_five :
    (cycleGraph 5).vertexSecureDominationNumber + 1 = 2 * (cycleGraph 5).indepNum := by
  rw [vertexSecureDominationNumber_cycleGraph_five, indepNum_cycleGraph_five_eq_two]

/-- Sharpness of `vertexSecureDominationNumber_le_two_mul_indepNum_sub_one` on $C_5$:
$\gamma_s(C_5) = 2 \alpha(C_5) - 1 = 3$. -/
theorem vertexSecureDominationNumber_eq_two_mul_indepNum_sub_one_cycleGraph_five :
    (cycleGraph 5).vertexSecureDominationNumber = 2 * (cycleGraph 5).indepNum - 1 := by
  rw [vertexSecureDominationNumber_cycleGraph_five, indepNum_cycleGraph_five_eq_two]

/-- Simultaneous sharpness of the claw-free and triangle-free bounds on $C_5$:
$2 \gamma_s(C_5) = 3 \alpha(C_5) = 6$. -/
theorem two_mul_vertexSecureDominationNumber_eq_three_mul_indepNum_cycleGraph_five :
    2 * (cycleGraph 5).vertexSecureDominationNumber = 3 * (cycleGraph 5).indepNum := by
  rw [vertexSecureDominationNumber_cycleGraph_five, indepNum_cycleGraph_five_eq_two]

/-- Every star graph `starGraph r` is $C_5$-free. -/
theorem isInducedSubgraphFree_cycleGraph_five_starGraph {V : Type*} (r : V) :
    (starGraph r).IsInducedSubgraphFree (cycleGraph 5) := by
  have hc35 : (starGraph r).IsC3C5Free := (IsBipartite.starGraph (r := r)).isC3C5Free
  rw [isInducedSubgraphFree_iff]
  exact ⟨fun f ↦ ((isC3C5Free_iff (starGraph r)).mp hc35).2
    ((hasInducedCycle_iff (starGraph r) 5).mpr ⟨f⟩)⟩

/-- Every star graph `starGraph r` is a split graph (partitioned into `{r}` and `{r}ᶜ`). -/
theorem isSplit_starGraph {V : Type*} (r : V) : (starGraph r).IsSplit := by
  rw [isSplit_iff_exists_isClique_isIndepSet_compl]
  refine ⟨{r}, fun a ha b hb hab ↦ absurd (ha.trans hb.symm) hab, fun x hx y hy _ hadj ↦ ?_⟩
  rw [starGraph_adj] at hadj
  exact hadj.2.elim hx hy

/-- On the claw $K_{1,3}$ (`starGraph (none : Option (Fin 3))`), the independence number is `3`.
-/
theorem indepNum_starGraph_option_fin_three :
    (starGraph (none : Option (Fin 3))).indepNum = 3 := by
  let G := starGraph (none : Option (Fin 3))
  let L : Finset (Option (Fin 3)) := {some 0, some 1, some 2}
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
    rw [← G.maximumIndepSet_card_eq_indepNum I hI]
    by_contra! hgt
    have huniv : I = Finset.univ := Finset.eq_univ_of_card I (by
      have hle_u := I.card_le_univ
      have hc : Fintype.card (Option (Fin 3)) = 4 := by decide
      omega)
    have hnone : (none : Option (Fin 3)) ∈ I := huniv ▸ Finset.mem_univ _
    have hsome : (some 0 : Option (Fin 3)) ∈ I := huniv ▸ Finset.mem_univ _
    exact hI.isIndepSet hnone hsome (by decide) (by simp [G, starGraph_adj])
  · have hL : G.IsIndepSet (L : Set (Option (Fin 3))) := by
      intro x hx y hy _ hadj
      rw [starGraph_adj] at hadj
      rcases hadj.2 with rfl | rfl <;> simp [L] at hx hy
    exact le_trans (by decide : 3 ≤ L.card) hL.card_le_indepNum

/-- On the claw $K_{1,3}$ (`starGraph (none : Option (Fin 3))`), the secure domination number is
`3`. -/
theorem vertexSecureDominationNumber_starGraph_option_fin_three :
    (starGraph (none : Option (Fin 3))).vertexSecureDominationNumber = 3 := by
  let G := starGraph (none : Option (Fin 3))
  refine le_antisymm ?_ ?_
  · exact ((IsCompleteMultipartite.starGraph (r := (none : Option (Fin 3))))
      |>.vertexSecureDominationNumber_le_indepNum).trans_eq indepNum_starGraph_option_fin_three
  · obtain ⟨S, hS, hcard⟩ :=
    G.exists_isVertexSecureDominatingSet_card_eq_vertexSecureDominationNumber
    rw [← hcard]
    by_contra! hlt
    let L : Finset (Option (Fin 3)) := {some 0, some 1, some 2}
    by_cases hnone : (none : Option (Fin 3)) ∈ S
    · have hS_erase : (S.erase none).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hnone]
        omega
      have hdiff : 2 ≤ (L \ S.erase none).card := by
        have hL_card : L.card = 3 := by decide
        have hle := Finset.le_card_sdiff (S.erase none) L
        omega
      obtain ⟨t, ht_sub, ht2⟩ := Finset.exists_subset_card_eq hdiff
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht2
      have ha : a ∈ L \ S.erase none := ht_sub (Finset.mem_insert_self a {b})
      have hb : b ∈ L \ S.erase none :=
        ht_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      obtain ⟨haL, haS'⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨hbL, hbS'⟩ := Finset.mem_sdiff.mp hb
      have ha_ne_none : a ≠ none := by intro heq; subst heq; simp [L] at haL
      have hb_ne_none : b ≠ none := by intro heq; subst heq; simp [L] at hbL
      have haS : a ∉ S := fun h ↦ haS' (Finset.mem_erase.mpr ⟨ha_ne_none, h⟩)
      have hbS : b ∉ S := fun h ↦ hbS' (Finset.mem_erase.mpr ⟨hb_ne_none, h⟩)
      obtain ⟨u, hu_def⟩ := (G.isDefended_iff (S : Set (Option (Fin 3))) a).mp (hS.isDefended haS)
      obtain ⟨_, huS, hadj_au, hdom_swap⟩ :=
        (G.isDefendedBy_iff (S : Set (Option (Fin 3))) a u).mp hu_def
      rw [starGraph_adj] at hadj_au
      have hu_eq : u = none := hadj_au.2.resolve_left ha_ne_none
      subst hu_eq
      have hb_not_swap : b ∉ insert a ((S : Set (Option (Fin 3))) \ {none}) := by
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
          not_or, not_and]
        exact ⟨hab.symm, fun h _ ↦ hbS h⟩
      obtain ⟨z, hz_swap, hadj_bz⟩ := hdom_swap b hb_not_swap
      rw [starGraph_adj] at hadj_bz
      have hz_eq : z = none := hadj_bz.2.resolve_left hb_ne_none
      subst hz_eq
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false,
        and_false, or_false] at hz_swap
      exact ha_ne_none hz_swap.symm
    · have hdiff : (L \ S).Nonempty := by
        apply Finset.card_pos.mp
        have hle := Finset.le_card_sdiff S L
        have hL_card : L.card = 3 := by decide
        omega
      obtain ⟨a, ha⟩ := hdiff
      obtain ⟨haL, haS⟩ := Finset.mem_sdiff.mp ha
      have ha_ne_none : a ≠ none := by intro heq; subst heq; simp [L] at haL
      obtain ⟨u, huS, hadj_au⟩ := hS.isDominatingSet a haS
      rw [starGraph_adj] at hadj_au
      have hu_eq : u = none := hadj_au.2.resolve_left ha_ne_none
      exact hnone (hu_eq ▸ huS)

/-- Sharpness of the $C_5$-free, cograph, and split upper bounds $\gamma_s(G) \le \alpha(G)$ on
the claw $K_{1,3}$: $\gamma_s(K_{1,3}) = \alpha(K_{1,3}) = 3$. -/
theorem vertexSecureDominationNumber_eq_indepNum_starGraph_option_fin_three :
    (starGraph (none : Option (Fin 3))).vertexSecureDominationNumber =
      (starGraph (none : Option (Fin 3))).indepNum := by
  rw [vertexSecureDominationNumber_starGraph_option_fin_three, indepNum_starGraph_option_fin_three]

end Witnesses

end SimpleGraph
