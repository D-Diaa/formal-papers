module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Pancyclicity

/-!
# Minimum-Degree Pancyclicity and Counterexamples to Unguarded $\mathrm{Ore}(n - 1)$

This module establishes the sharp minimum-degree pancyclicity classification for finite simple
graphs with $\delta(G) \ge \lfloor n / 2 \rfloor$ (`3 ≤ n`) under standard Lean axioms, bridges
the large-independent-set obstruction $\alpha(G) \ge \lceil n / 2 \rceil$ with spanning subgraphs
of $\overline{K}_{\lceil n / 2 \rceil} + K_{\lfloor n / 2 \rfloor}$
(`PaperLib.SimpleGraph.splitIndepCliqueGraph`) and complete bipartite subgraphs
$K_{\lceil n / 2 \rceil, \lfloor n / 2 \rfloor}$, and constructs an explicit five-vertex
counterexample $K_4 \cdot K_2$ (`PaperLib.SimpleGraph.k4PendantFin5`) refuting the unguarded
$\mathrm{Ore}(n - 1)$ pancyclicity statement without a minimum-degree floor.

## Main declarations

* `PaperLib.SimpleGraph.exists_isIndepSet_card_iff_exists_le_splitIndepCliqueGraph`,
  `PaperLib.SimpleGraph.exists_isIndepSet_half_iff_exists_le_splitIndepCliqueGraph`,
  `PaperLib.SimpleGraph.adj_of_mem_of_notMem_of_isIndepSet_of_minDegree_ge_half`: equivalence
  between possessing an independent set of size `a` (in particular `(n + 1) / 2`) and being
  isomorphic to a spanning subgraph of `splitIndepCliqueGraph a b`, plus forced complete
  cross-adjacency under `∀ v, n / 2 ≤ G.degree v`.
* `PaperLib.SimpleGraph.k4PendantFin5`, `PaperLib.SimpleGraph.k4PendantFin5_adj`,
  `PaperLib.SimpleGraph.instDecidableRelK4PendantFin5`,
  `PaperLib.SimpleGraph.degree_k4PendantFin5`,
  `PaperLib.SimpleGraph.ore_sub_one_k4PendantFin5`,
  `PaperLib.SimpleGraph.not_cycleGraph_five_isContained_k4PendantFin5`,
  `PaperLib.SimpleGraph.not_isPancyclic_k4PendantFin5`,
  `PaperLib.SimpleGraph.isEmpty_iso_completeBipartiteGraph_k4PendantFin5`,
  `PaperLib.SimpleGraph.isEmpty_iso_twoCliquesSharingVertex_k4PendantFin5`,
  `PaperLib.SimpleGraph.not_exists_isIndepSet_three_k4PendantFin5`,
  `PaperLib.SimpleGraph.not_exists_le_splitIndepCliqueGraph_k4PendantFin5`,
  `PaperLib.SimpleGraph.isEmpty_iso_cycleGraph_five_k4PendantFin5`,
  `PaperLib.SimpleGraph.exists_counterexample_ore_sub_one_pancyclic_fin5`: explicit `Fin 5`
  counterexample $K_4 \cdot K_2$ (degrees `3, 3, 3, 4, 1`) satisfying `d(u) + d(v) ≥ n - 1` on
  all non-adjacent distinct pairs while failing pancyclicity and all four exceptional families.
* `PaperLib.SimpleGraph.isPancyclic_or_exceptional_of_minDegree_ge_half`,
  `PaperLib.SimpleGraph.isPancyclic_or_exceptional_split_of_minDegree_ge_half`: sharp
  minimum-degree pancyclicity classification (`3 ≤ n` and `∀ v, n / 2 ≤ G.degree v` imply
  `IsPancyclic G`, `Even n` with `G ≃g K_{n/2, n/2}`,
  `Odd n` with `G ≃g K_{(n+1)/2} · K_{(n+1)/2}`, an independent set of size `(n + 1) / 2` /
  spanning subgraph of `splitIndepCliqueGraph ((n + 1) / 2) (n / 2)`, or `n = 5` with
  `G ≃g cycleGraph 5`).

## References

* J. A. Bondy, *Pancyclic graphs I*, Journal of Combinatorial Theory, Series B **11** (1971),
  80–84, doi:10.1016/0095-8956(71)90016-5.
* G. A. Dirac, *Some theorems on abstract graphs*, Proceedings of the London Mathematical Society
  **s3-2** (1952), 69–81, doi:10.1112/plms/s3-2.1.69.
* G. R. T. Hendry, *Extending cycles in graphs*, Discrete Mathematics **85** (1990), 59–72,
  doi:10.1016/0012-365x(90)90163-c.
-/

public section

open Finset Function SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Split independent-clique subgraphs and forced cross-adjacency -/

section SplitIndepCliqueAPI

/-- On a finite vertex type `V` with `a + b = Fintype.card V`, `G` admits an independent set of
cardinality `a` if and only if `G` is isomorphic to a spanning subgraph of
`splitIndepCliqueGraph a b`. -/
theorem exists_isIndepSet_card_iff_exists_le_splitIndepCliqueGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b : ℕ} (hab : a + b = Fintype.card V) :
    (∃ I : Finset V, I.card = a ∧ G.IsIndepSet (I : Set V)) ↔
      ∃ H ≤ splitIndepCliqueGraph a b, Nonempty (G ≃g H) := by
  classical
  constructor
  · rintro ⟨I, hI_card, hI_indep⟩
    let J : Finset V := univ \ I
    have hJ_card : J.card = b := by
      rw [card_sdiff_of_subset (subset_univ I), card_univ, hI_card]; omega
    have eI : {v : V // v ∈ I} ≃ Fin a :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI_card])
    have eJ : {v : V // v ∈ J} ≃ Fin b :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ_card])
    let toSum : V → Fin a ⊕ Fin b := fun v ↦
      if hv : v ∈ I then Sum.inl (eI ⟨v, hv⟩)
      else Sum.inr (eJ ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩)
    let fromSum : Fin a ⊕ Fin b → V
      | Sum.inl x => (eI.symm x).val
      | Sum.inr y => (eJ.symm y).val
    have hleft : LeftInverse fromSum toSum := fun v ↦ by
      simp only [toSum, fromSum]; split_ifs with hv <;> simp
    have hright : RightInverse fromSum toSum := fun s ↦ by
      cases s with
      | inl x => simp [fromSum, toSum, (eI.symm x).property]
      | inr y => simp [fromSum, toSum, (mem_sdiff.mp (eJ.symm y).property).2]
    let e : V ≃ Fin a ⊕ Fin b := Equiv.mk toSum fromSum hleft hright
    let H : SimpleGraph (Fin a ⊕ Fin b) := G.comap e.symm
    refine ⟨H, fun x y hxy ↦ ?_, ⟨⟨e, by intro u w; change G.Adj (e.symm (e u)) _ ↔ _; simp⟩⟩⟩
    rw [splitIndepCliqueGraph_adj]; refine ⟨hxy.ne, ?_⟩
    rcases x with x | x
    · rcases y with y | y
      · exact (hI_indep (eI.symm x).property (eI.symm y).property
          (fun h ↦ hxy.ne (e.symm.injective.eq_iff.mp h)) hxy).elim
      · exact .inr rfl
    · exact .inl rfl
  · rintro ⟨H, hH_le, ⟨e⟩⟩
    let inlEmb : Fin a ↪ V := ⟨fun x ↦ e.symm (Sum.inl x),
      fun x y h ↦ Sum.inl_injective (e.symm.injective h)⟩
    refine ⟨univ.map inlEmb, by simp, fun u hu v hv _ hadj ↦ ?_⟩
    rcases mem_coe.mp hu |> mem_map.mp with ⟨x, _, rfl⟩
    rcases mem_coe.mp hv |> mem_map.mp with ⟨y, _, rfl⟩
    change G.Adj (e.symm (Sum.inl x)) (e.symm (Sum.inl y)) at hadj
    have hsplit := hH_le (by simpa using (e.map_rel_iff).mpr hadj)
    rw [splitIndepCliqueGraph_adj] at hsplit; simp at hsplit

/-- A finite simple graph `G` on `V` possesses an independent set of size `(Fintype.card V + 1) / 2`
if and only if `G` is isomorphic to a spanning subgraph of
`splitIndepCliqueGraph ((Fintype.card V + 1) / 2) (Fintype.card V / 2)`. -/
theorem exists_isIndepSet_half_iff_exists_le_splitIndepCliqueGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} :
    (∃ I : Finset V, I.card = (Fintype.card V + 1) / 2 ∧ G.IsIndepSet (I : Set V)) ↔
      ∃ H ≤ splitIndepCliqueGraph ((Fintype.card V + 1) / 2) (Fintype.card V / 2),
        Nonempty (G ≃g H) :=
  exists_isIndepSet_card_iff_exists_le_splitIndepCliqueGraph (by omega)

/-- If every vertex of `G` has degree at least `Fintype.card V / 2` and `I` is an independent set of
cardinality `(Fintype.card V + 1) / 2`, then every vertex of `I` is adjacent to every vertex outside
`I` (exhibiting a complete bipartite subgraph between `I` and `V \ I`). -/
theorem adj_of_mem_of_notMem_of_isIndepSet_of_minDegree_ge_half {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, Fintype.card V / 2 ≤ G.degree v)
    {I : Finset V} (hI_card : I.card = (Fintype.card V + 1) / 2)
    (hI_indep : G.IsIndepSet (I : Set V)) {u w : V} (hu : u ∈ I) (hw : w ∉ I) :
    G.Adj u w := by
  classical
  have hsub : G.neighborFinset u ⊆ univ \ I := fun z hz ↦ by
    have hadj := (mem_neighborFinset G u z).mp hz
    exact mem_sdiff.mpr ⟨mem_univ z, fun hzI ↦ hI_indep hu hzI hadj.ne hadj⟩
  have hnb_card : (univ \ I).card ≤ (G.neighborFinset u).card := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, hI_card, card_neighborFinset_eq_degree]
    have := hdeg u; omega
  have heq : G.neighborFinset u = univ \ I := eq_of_subset_of_card_le hsub hnb_card
  exact (mem_neighborFinset G u w).mp (heq ▸ mem_sdiff.mpr ⟨mem_univ w, hw⟩)

end SplitIndepCliqueAPI

/-! ### 2. Five-vertex counterexample $K_4 \cdot K_2$ to unguarded $\mathrm{Ore}(n - 1)$ -/

section OreSubOneCounterexample

/-- The five-vertex graph $K_4 \cdot K_2$ on `Fin 5` formed by the $4$-clique `{0, 1, 2, 3}` and
the pendant edge `{3, 4}` sharing vertex `3` (degree sequence `3, 3, 3, 4, 1`). -/
@[expose] def k4PendantFin5 : SimpleGraph (Fin 5) := twoCliquesSharingVertex 3 1

/-- Adjacency characterization of `PaperLib.SimpleGraph.k4PendantFin5`. -/
@[simp, grind =]
theorem k4PendantFin5_adj (u v : Fin 5) :
    k4PendantFin5.Adj u v ↔
      u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)) :=
  twoCliquesSharingVertex_adj (a := 3) (b := 1) u v

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.k4PendantFin5`. -/
instance instDecidableRelK4PendantFin5 : DecidableRel k4PendantFin5.Adj :=
  instDecidableRelTwoCliquesSharingVertex 3 1

/-- Vertex degrees of `k4PendantFin5` are `3, 3, 3, 4, 1`. -/
theorem degree_k4PendantFin5 :
    k4PendantFin5.degree 0 = 3 ∧ k4PendantFin5.degree 1 = 3 ∧
      k4PendantFin5.degree 2 = 3 ∧ k4PendantFin5.degree 3 = 4 ∧
      k4PendantFin5.degree 4 = 1 := by decide

/-- Every pair of distinct non-adjacent vertices in `k4PendantFin5` has degree sum `4 = 5 - 1`. -/
theorem ore_sub_one_k4PendantFin5 :
    ∀ ⦃u v : Fin 5⦄, u ≠ v → ¬ k4PendantFin5.Adj u v →
      Fintype.card (Fin 5) - 1 ≤ k4PendantFin5.degree u + k4PendantFin5.degree v := by decide

/-- `k4PendantFin5` contains no spanning $5$-cycle because vertex `4` has degree `1`. -/
theorem not_cycleGraph_five_isContained_k4PendantFin5 :
    ¬ (cycleGraph 5 ⊑ k4PendantFin5) := by
  intro hcont
  obtain ⟨f, hf⟩ := exists_fin_embedding_of_cycleGraph_isContained (by decide) hcont
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩).2 4
  have hnext : k4PendantFin5.Adj 4 (f (i + 1)) := hi ▸ hf i
  have hprev : k4PendantFin5.Adj 4 (f (i - 1)) := hi ▸ (by simpa using (hf (i - 1)).symm)
  have h1 : f (i + 1) = 3 := by rw [k4PendantFin5_adj] at hnext; have := (f (i + 1)).isLt; omega
  have h2 : f (i - 1) = 3 := by rw [k4PendantFin5_adj] at hprev; have := (f (i - 1)).isLt; omega
  exact (by decide : ∀ j : Fin 5, j + 1 ≠ j - 1) i (f.injective (h1.trans h2.symm))

/-- `k4PendantFin5` is not pancyclic. -/
theorem not_isPancyclic_k4PendantFin5 : ¬ IsPancyclic k4PendantFin5 := fun hpan ↦
  not_cycleGraph_five_isContained_k4PendantFin5 (hpan.2 5 (by decide) (by decide))

/-- `k4PendantFin5` is not isomorphic to any complete bipartite graph `K_{a, b}` because `{0, 1, 2}`
forms a triangle. -/
theorem isEmpty_iso_completeBipartiteGraph_k4PendantFin5 (a b : ℕ) :
    IsEmpty (k4PendantFin5 ≃g completeBipartiteGraph (Fin a) (Fin b)) := ⟨fun e ↦ by
  have h01 := (e.map_rel_iff).mpr (by decide : k4PendantFin5.Adj 0 1)
  have h12 := (e.map_rel_iff).mpr (by decide : k4PendantFin5.Adj 1 2)
  have h02 := (e.map_rel_iff).mpr (by decide : k4PendantFin5.Adj 0 2)
  rw [completeBipartiteGraph_adj] at h01 h12 h02
  cases h0 : e 0 <;> cases h1 : e 1 <;> cases h2 : e 2 <;> simp_all⟩

/-- `k4PendantFin5` is not isomorphic to $K_3 \cdot K_3$ (`twoCliquesSharingVertex 2 2`) because
vertex `4` has degree `1` whereas every vertex of `twoCliquesSharingVertex 2 2` has degree at
least `2`. -/
theorem isEmpty_iso_twoCliquesSharingVertex_k4PendantFin5 :
    IsEmpty (k4PendantFin5 ≃g twoCliquesSharingVertex 2 2) := ⟨fun e ↦ by
  have hdeg := e.degree_eq 4
  have hd4 : k4PendantFin5.degree 4 = 1 := degree_k4PendantFin5.2.2.2.2
  have := (by decide : ∀ w : Fin 5, 2 ≤ (twoCliquesSharingVertex 2 2).degree w) (e 4)
  omega⟩

/-- `k4PendantFin5` has no independent set of size `3 = (5 + 1) / 2` because `{0, 1, 2, 3}` is a
clique of size `4`. -/
theorem not_exists_isIndepSet_three_k4PendantFin5 :
    ¬ ∃ I : Finset (Fin 5), I.card = 3 ∧ k4PendantFin5.IsIndepSet (I : Set (Fin 5)) := by
  rintro ⟨I, hcard, hindep⟩
  let K : Finset (Fin 5) := {0, 1, 2, 3}
  have hunion : (I ∪ K).card ≤ 5 := (card_le_univ _).trans_eq (card_fin 5)
  have hK : K.card = 4 := by decide
  have hsum := card_union_add_card_inter I K
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (I ∩ K).card)
  have huK : u.val ≤ 3 := by
    have := (mem_inter.mp hu).2; simp only [K, mem_insert, mem_singleton] at this; omega
  have hvK : v.val ≤ 3 := by
    have := (mem_inter.mp hv).2; simp only [K, mem_insert, mem_singleton] at this; omega
  exact hindep (mem_inter.mp hu).1 (mem_inter.mp hv).1 huv
    ((k4PendantFin5_adj u v).mpr ⟨huv, .inl ⟨huK, hvK⟩⟩)

/-- `k4PendantFin5` is not isomorphic to any spanning subgraph of `splitIndepCliqueGraph 3 2`
($\overline{K}_3 + K_2$). -/
theorem not_exists_le_splitIndepCliqueGraph_k4PendantFin5 :
    ¬ ∃ H ≤ splitIndepCliqueGraph 3 2, Nonempty (k4PendantFin5 ≃g H) := by
  rw [← exists_isIndepSet_card_iff_exists_le_splitIndepCliqueGraph (by decide : 3 + 2 = 5)]
  exact not_exists_isIndepSet_three_k4PendantFin5

/-- `k4PendantFin5` is not isomorphic to `cycleGraph 5`. -/
theorem isEmpty_iso_cycleGraph_five_k4PendantFin5 :
    IsEmpty (k4PendantFin5 ≃g cycleGraph 5) :=
  ⟨fun e ↦ not_cycleGraph_five_isContained_k4PendantFin5 ⟨e.symm.toCopy⟩⟩

/-- **Counterexample to unguarded $\mathrm{Ore}(n - 1)$ pancyclicity on `Fin 5`**: there exists a
simple graph `G` on `Fin 5` satisfying `d(u) + d(v) ≥ 4 = n - 1` for all distinct non-adjacent
vertices `u, v`, yet `G` is neither pancyclic, nor isomorphic to any `K_{a, b}`, nor isomorphic to
`twoCliquesSharingVertex 2 2` ($K_3 \cdot K_3$), nor isomorphic to a spanning subgraph of
`splitIndepCliqueGraph 3 2` ($\overline{K}_3 + K_2$), nor isomorphic to `cycleGraph 5`. -/
theorem exists_counterexample_ore_sub_one_pancyclic_fin5 :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj),
      (∀ ⦃u v : Fin 5⦄, u ≠ v → ¬ G.Adj u v →
        Fintype.card (Fin 5) - 1 ≤ G.degree u + G.degree v) ∧
      ¬ IsPancyclic G ∧
      (∀ a b : ℕ, IsEmpty (G ≃g completeBipartiteGraph (Fin a) (Fin b))) ∧
      IsEmpty (G ≃g twoCliquesSharingVertex 2 2) ∧
      (¬ ∃ I : Finset (Fin 5), I.card = 3 ∧ G.IsIndepSet (I : Set (Fin 5))) ∧
      (¬ ∃ H ≤ splitIndepCliqueGraph 3 2, Nonempty (G ≃g H)) ∧
      IsEmpty (G ≃g cycleGraph 5) :=
  ⟨k4PendantFin5, inferInstance, ore_sub_one_k4PendantFin5, not_isPancyclic_k4PendantFin5,
    isEmpty_iso_completeBipartiteGraph_k4PendantFin5,
    isEmpty_iso_twoCliquesSharingVertex_k4PendantFin5,
    not_exists_isIndepSet_three_k4PendantFin5,
    not_exists_le_splitIndepCliqueGraph_k4PendantFin5,
    isEmpty_iso_cycleGraph_five_k4PendantFin5⟩

end OreSubOneCounterexample

/-! ### 3. Non-Hamiltonian odd-order classification under $\delta(G) \ge \lfloor n / 2 \rfloor$ -/

section NonHamiltonianOddCase

/-- No graph on `2 * m + 1` vertices (`1 ≤ m`) possessing an independent set of size `m + 1` is
Hamiltonian. -/
private lemma not_isHamiltonian_of_isIndepSet_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = 2 * m + 1)
    {I : Finset V} (hI_card : I.card = m + 1) (hI_indep : G.IsIndepSet (I : Set V)) :
    ∀ [DecidableEq V], ¬ G.IsHamiltonian := by
  intro _ hham
  have hn3 : 3 ≤ Fintype.card V := by omega
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  obtain ⟨v, hcyc⟩ := exists_fin_equiv_of_isHamiltonian (G := G) hn3 hham
  let J : Finset (Fin (Fintype.card V)) := univ.filter fun i ↦ v i ∈ I
  have hJ_card : J.card = m + 1 := by
    rw [← hI_card]
    refine card_bij (fun i _ ↦ v i) (fun i hi ↦ (mem_filter.mp hi).2)
      (fun a _ b _ hab ↦ v.injective hab) fun x hx ↦
      ⟨v.symm x, mem_filter.mpr ⟨mem_univ _, by simpa using hx⟩, v.apply_symm_apply x⟩
  let shift1 : Fin (Fintype.card V) ↪ Fin (Fintype.card V) :=
    ⟨(· + 1), fun a b hab ↦ add_right_cancel hab⟩
  have hsub : J.map shift1 ⊆ univ \ J := by
    intro j hj
    obtain ⟨i, hiJ, rfl⟩ := mem_map.mp hj
    rw [mem_sdiff, mem_filter]
    refine ⟨mem_univ _, fun ⟨_, hi1I⟩ ↦ ?_⟩
    have hadj : G.Adj (v i) (v (i + 1)) := hcyc i
    exact hI_indep (mem_filter.mp hiJ).2 hi1I hadj.ne hadj
  have hle := card_le_card hsub
  rw [card_map, card_sdiff_of_subset (subset_univ J), card_fin, hJ_card, hcard] at hle
  omega

/-- Every finite simple graph `G` on `2 * m + 1` vertices (`1 ≤ m`) with minimum degree at least `m`
admits a bijective Hamiltonian path `w : Fin (2 * m + 1) ≃ V` with `G.Adj (w ⟨i, _⟩) (w ⟨i + 1, _⟩)`
for all `i < 2 * m`. -/
private lemma exists_fin_equiv_hamiltonian_path_of_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hcard : Fintype.card V = 2 * m + 1) (hdeg : ∀ x : V, m ≤ G.degree x) :
    ∃ w : Fin (2 * m + 1) ≃ V, ∀ (i : ℕ) (hi : i < 2 * m),
      G.Adj (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩) := by
  classical
  obtain ⟨u, v, p, hp⟩ := exists_isHamiltonian_walk_of_ore (G := G) (by omega)
    fun a b _ _ ↦ by have := hdeg a; have := hdeg b; omega
  have hlen : p.length = 2 * m := by have := hp.length_eq; omega
  let f : Fin (2 * m + 1) → V := fun k ↦ p.getVert k.val
  have hf_inj : Injective f := fun a b hab ↦ by
    have ha : a.val ≤ p.length := by have := a.isLt; omega
    have hb : b.val ≤ p.length := by have := b.isLt; omega
    exact Fin.ext (hp.isPath.getVert_injOn ha hb hab)
  have hf_bij : Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩
  exact ⟨Equiv.ofBijective f hf_bij, fun i hi ↦ p.adj_getVert_succ (by rw [hlen]; exact hi)⟩

private lemma card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (univ.filter fun j : Fin n ↦ j.val < k).card = k := by
  suffices (univ.filter fun j : Fin n ↦ j.val < k).card = (range k).card by
    rwa [card_range] at this
  exact card_bij (fun j _ ↦ j.val) (fun _ hj ↦ mem_range.mpr (mem_filter.mp hj).2)
    (fun _ _ _ _ ↦ Fin.ext) fun x hx ↦
    ⟨⟨x, (mem_range.mp hx).trans_le hk⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hx⟩, rfl⟩

private lemma card_filter_val_ge {n k : ℕ} (hk : k ≤ n) :
    (univ.filter fun j : Fin n ↦ k ≤ j.val).card = n - k := by
  have heq : (univ.filter fun j : Fin n ↦ k ≤ j.val) =
      univ \ univ.filter fun j : Fin n ↦ j.val < k := by
    ext j; simp
  rw [heq, card_sdiff_of_subset (subset_univ _), card_fin, card_filter_val_lt hk]

/-- Crossing chords `(w 0, w (i + 1))` and `(w i, w (2 * m))` on a Hamiltonian path `w` close a
Hamiltonian cycle. -/
private lemma isHamiltonian_of_path_crossing {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = 2 * m + 1)
    (w : Fin (2 * m + 1) ≃ V)
    (hw : ∀ (k : ℕ) (hk : k < 2 * m), G.Adj (w ⟨k, by omega⟩) (w ⟨k + 1, by omega⟩))
    (i : Fin (2 * m)) (h0 : G.Adj (w 0) (w ⟨i.val + 1, by omega⟩))
    (hlast : G.Adj (w ⟨i.val, by omega⟩) (w ⟨2 * m, by omega⟩)) :
    G.IsHamiltonian := by
  rw [isHamiltonian_iff_cycleGraph_isContained (by omega), hcard]
  have hi_lt := i.isLt
  let gv : ℕ → ℕ := fun x ↦ if x ≤ i.val then i.val - x else x
  let g : Fin (2 * m + 1) → Fin (2 * m + 1) := fun k ↦
    ⟨gv k.val, by have := k.isLt; dsimp only [gv]; split_ifs <;> omega⟩
  have hg_inv : LeftInverse g g := fun k ↦ by
    have := k.isLt; ext; dsimp only [g, gv]; split_ifs <;> omega
  refine cycleGraph_isContained_of_fin_embedding_ge_three (by omega)
    ⟨w ∘ g, w.injective.comp hg_inv.injective⟩ fun k ↦ ?_
  have hk_lt := k.isLt
  let k1 : Fin (2 * m + 1) := ⟨(k.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  change G.Adj (w (g k)) (w (g k1))
  by_cases hk_last : k.val = 2 * m
  · have hk1_val : k1.val = 0 := by
      dsimp only [k1]; rw [show k.val + 1 = 2 * m + 1 by omega, Nat.mod_self]
    rw [show g k = ⟨2 * m, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega,
      show g k1 = ⟨i.val, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega]
    exact hlast.symm
  · have hk1_val : k1.val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hki_lt : k.val < i.val
    · rw [show g k = ⟨i.val - k.val, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega,
        show g k1 = ⟨i.val - k.val - 1, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega]
      convert (hw (i.val - k.val - 1) (by omega)).symm using 2; ext; dsimp only; omega
    · by_cases hki_eq : k.val = i.val
      · rw [show g k = 0 by ext; dsimp only [g, gv]; rw [Fin.val_zero]; split_ifs <;> omega,
          show g k1 = ⟨i.val + 1, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega]
        exact h0
      · rw [show g k = ⟨k.val, hk_lt⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega,
          show g k1 = ⟨k.val + 1, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega]
        exact hw k.val (by omega)

/-- When `w 0` is adjacent to `w 1, ..., w m` and `w (2 * m)` is adjacent to `w m, ..., w (2m - 1)`,
any bridge edge `(w a, w b)` with `a < m < b` closes a Hamiltonian cycle. -/
private lemma isHamiltonian_of_path_bridge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = 2 * m + 1)
    (w : Fin (2 * m + 1) ≃ V)
    (hw : ∀ (k : ℕ) (hk : k < 2 * m), G.Adj (w ⟨k, by omega⟩) (w ⟨k + 1, by omega⟩))
    (hA : ∀ (x : ℕ) (hx : x < m), G.Adj (w 0) (w ⟨x + 1, by omega⟩))
    (hB : ∀ y : ℕ, m ≤ y → ∀ (hy : y < 2 * m),
      G.Adj (w ⟨y, by omega⟩) (w ⟨2 * m, by omega⟩))
    {a b : ℕ} (ha : a < m) (hb_gt : m < b) (hb_le : b ≤ 2 * m)
    (hab : G.Adj (w ⟨a, by omega⟩) (w ⟨b, by omega⟩)) : G.IsHamiltonian := by
  rw [isHamiltonian_iff_cycleGraph_isContained (by omega), hcard]
  let gv : ℕ → ℕ := fun x ↦ if x ≤ a then a - x else if x < b then x else 2 * m + b - x
  let g : Fin (2 * m + 1) → Fin (2 * m + 1) := fun k ↦
    ⟨gv k.val, by have := k.isLt; dsimp only [gv]; split_ifs <;> omega⟩
  have hg_inv : LeftInverse g g := fun k ↦ by
    have := k.isLt; ext; dsimp only [g, gv]; split_ifs <;> omega
  refine cycleGraph_isContained_of_fin_embedding_ge_three (by omega)
    ⟨w ∘ g, w.injective.comp hg_inv.injective⟩ fun k ↦ ?_
  have hk_lt := k.isLt
  let k1 : Fin (2 * m + 1) := ⟨(k.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  change G.Adj (w (g k)) (w (g k1))
  by_cases hk_last : k.val = 2 * m
  · have hk1_val : k1.val = 0 := by
      dsimp only [k1]; rw [show k.val + 1 = 2 * m + 1 by omega, Nat.mod_self]
    rw [show g k = ⟨b, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega,
      show g k1 = ⟨a, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega]
    exact hab.symm
  · have hk1_val : k1.val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hka_lt : k.val < a
    · rw [show g k = ⟨a - k.val, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega,
        show g k1 = ⟨a - k.val - 1, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega]
      convert (hw (a - k.val - 1) (by omega)).symm using 2; ext; dsimp only; omega
    · by_cases hka_eq : k.val = a
      · rw [show g k = 0 by ext; dsimp only [g, gv]; rw [Fin.val_zero]; split_ifs <;> omega,
          show g k1 = ⟨a + 1, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega]
        exact hA a ha
      · by_cases hkb_lt : k.val < b - 1
        · rw [show g k = ⟨k.val, hk_lt⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega,
            show g k1 = ⟨k.val + 1, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega]
          exact hw k.val (by omega)
        · by_cases hkb_eq : k.val = b - 1
          · rw [show g k = ⟨b - 1, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega,
              show g k1 = ⟨2 * m, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega]
            exact hB (b - 1) (by omega) (by omega)
          · rw [show g k = ⟨2 * m + b - k.val, by omega⟩ by
              ext; dsimp only [g, gv]; split_ifs <;> omega,
              show g k1 = ⟨2 * m + b - k.val - 1, by omega⟩ by
              ext; dsimp only [g, gv]; split_ifs <;> omega]
            convert (hw (2 * m + b - k.val - 1) (by omega)).symm using 2; ext; dsimp only; omega

/-- If `z` outside a `2 * m`-cycle `u` were adjacent to consecutive cycle vertices `u i` and
`u (i + 1)`, inserting `z` between them would form a Hamiltonian cycle. -/
private lemma not_adj_external_succ_of_not_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} [NeZero (2 * m)] (hm2 : 2 ≤ m)
    (hcard : Fintype.card V = 2 * m + 1) (hnham : ¬ G.IsHamiltonian) (u : Fin (2 * m) ↪ V)
    (hucyc : ∀ i : Fin (2 * m), G.Adj (u i) (u (i + 1))) (z : V)
    (hz_out : ∀ i : Fin (2 * m), u i ≠ z) {i : Fin (2 * m)}
    (hi : G.Adj z (u i)) (hi1 : G.Adj z (u (i + 1))) : False := by
  apply hnham
  rw [isHamiltonian_iff_cycleGraph_isContained (by omega), hcard]
  have hone : (1 : Fin (2 * m)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  let idx : ℕ → Fin (2 * m) := fun k ↦ i + 1 + ⟨(k - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let f : Fin (2 * m + 1) → V := fun k ↦ if k.val = 0 then z else u (idx k.val)
  have hf_inj : Injective f := fun a b hab ↦ by
    have := a.isLt; have := b.isLt; dsimp only [f] at hab
    split_ifs at hab with ha0 hb0 hb0
    · ext; omega
    · exact (hz_out _ hab.symm).elim
    · exact (hz_out _ hab).elim
    · have hval := congrArg Fin.val (add_left_cancel (u.injective hab)); dsimp only at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; ext; omega
  refine cycleGraph_isContained_of_fin_embedding_ge_three (by omega) ⟨f, hf_inj⟩ fun k ↦ ?_
  have hk_lt := k.isLt
  let k1 : Fin (2 * m + 1) := ⟨(k.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  change G.Adj (f k) (f k1)
  by_cases hk_last : k.val = 2 * m
  · have hk1_val : k1.val = 0 := by
      dsimp only [k1]; rw [show k.val + 1 = 2 * m + 1 by omega, Nat.mod_self]
    have hfk : f k = u i := by
      dsimp only [f]; split_ifs
      · omega
      · congr 1; ext; simp only [idx, Fin.add_def, hone, Nat.add_mod_mod, Nat.mod_add_mod]
        rw [show i.val + 1 + (k.val - 1) = i.val + 2 * m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hfk, show f k1 = z by dsimp only [f]; split_ifs; rfl]; exact hi.symm
  · have hk1_val : k1.val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hk0 : k.val = 0
    · have hf1 : f k1 = u (i + 1) := by
        dsimp only [f]; split_ifs
        · omega
        · congr 1; ext
          simp only [idx, Fin.add_def, hone, hk1_val, hk0, Nat.add_mod_mod, Nat.mod_add_mod]
      rw [show f k = z by dsimp only [f]; split_ifs; rfl, hf1]; exact hi1
    · rw [show f k = u (idx k.val) by dsimp only [f]; split_ifs; rfl,
        show f k1 = u (idx (k.val + 1)) by dsimp only [f]; split_ifs <;> [omega; rw [hk1_val]]]
      convert hucyc (idx k.val) using 2
      ext; simp only [idx, Fin.add_def, hone, Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega

/-- Pósa-rotation obstruction: if `z` is adjacent to `u i` and `u j` (`i ≠ j`), an edge between
`u (i + 1)` and `u (j + 1)` would close a Hamiltonian cycle through `z`. -/
private lemma not_adj_succ_succ_of_external_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} [NeZero (2 * m)] (hm2 : 2 ≤ m)
    (hcard : Fintype.card V = 2 * m + 1) (hnham : ¬ G.IsHamiltonian) (u : Fin (2 * m) ↪ V)
    (hucyc : ∀ i : Fin (2 * m), G.Adj (u i) (u (i + 1))) (z : V)
    (hz_out : ∀ i : Fin (2 * m), u i ≠ z) {i j : Fin (2 * m)} (hij : i ≠ j)
    (hi : G.Adj z (u i)) (hj : G.Adj z (u j)) (hadj : G.Adj (u (i + 1)) (u (j + 1))) : False := by
  apply hnham
  rw [isHamiltonian_iff_cycleGraph_isContained (by omega), hcard]
  have hone : (1 : Fin (2 * m)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  set d := (j - i).val
  have hd_pos : 0 < d := by
    by_contra h0; exact hij (sub_eq_zero.mp (Fin.ext (by rw [Fin.val_zero]; omega))).symm
  have hd_lt : d < 2 * m := (j - i).isLt
  have hj_eq : j = i + ⟨d, hd_lt⟩ := (add_sub_cancel i j).symm
  let step : ℕ → ℕ := fun k ↦
    if k = 1 then 0 else if k ≤ 2 * m - d then 2 * m + 1 - k else k - (2 * m - d)
  have hstep_lt : ∀ k, 1 ≤ k → k ≤ 2 * m → step k < 2 * m := fun k _ _ ↦ by
    dsimp only [step]; split_ifs <;> omega
  let idx : ℕ → Fin (2 * m) := fun k ↦ i + ⟨step k % (2 * m), Nat.mod_lt _ (by omega)⟩
  let f : Fin (2 * m + 1) → V := fun k ↦ if k.val = 0 then z else u (idx k.val)
  have hf_inj : Injective f := fun p q hpq ↦ by
    have := p.isLt; have := q.isLt; dsimp only [f] at hpq
    split_ifs at hpq with hp0 hq0 hq0
    · ext; omega
    · exact (hz_out _ hpq.symm).elim
    · exact (hz_out _ hpq).elim
    · have hval := congrArg Fin.val (add_left_cancel (u.injective hpq)); dsimp only at hval
      rw [Nat.mod_eq_of_lt (hstep_lt p.val (by omega) (by omega)),
        Nat.mod_eq_of_lt (hstep_lt q.val (by omega) (by omega))] at hval
      dsimp only [step] at hval; split_ifs at hval <;> (ext; omega)
  refine cycleGraph_isContained_of_fin_embedding_ge_three (by omega) ⟨f, hf_inj⟩ fun k ↦ ?_
  have hk_lt := k.isLt
  let k1 : Fin (2 * m + 1) := ⟨(k.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  change G.Adj (f k) (f k1)
  by_cases hk_last : k.val = 2 * m
  · have hk1_val : k1.val = 0 := by
      dsimp only [k1]; rw [show k.val + 1 = 2 * m + 1 by omega, Nat.mod_self]
    have hfk : f k = u j := by
      dsimp only [f]; split_ifs
      · omega
      · rw [hj_eq]; congr 1; apply congrArg (i + ·); ext; dsimp only
        rw [Nat.mod_eq_of_lt (hstep_lt k.val (by omega) (by omega))]
        dsimp only [step]; split_ifs <;> omega
    rw [hfk, show f k1 = z by dsimp only [f]; split_ifs; rfl]; exact hj.symm
  · have hk1_val : k1.val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hk0 : k.val = 0
    · have hf1 : f k1 = u i := by
        dsimp only [f]; split_ifs
        · omega
        · congr 1; ext; simp only [idx, step, hk1_val, hk0, zero_add, ↓reduceIte, Nat.zero_mod,
            Fin.add_def, add_zero, Nat.mod_eq_of_lt i.isLt]
      rw [show f k = z by dsimp only [f]; split_ifs; rfl, hf1]; exact hi
    · rw [show f k = u (idx k.val) by dsimp only [f]; split_ifs; rfl,
        show f k1 = u (idx (k.val + 1)) by dsimp only [f]; split_ifs <;> [omega; rw [hk1_val]]]
      have hs1 := Nat.mod_eq_of_lt (hstep_lt k.val (by omega) (by omega))
      have hs2 := Nat.mod_eq_of_lt (hstep_lt (k.val + 1) (by omega) (by omega))
      by_cases hk_mid : k.val < 2 * m - d
      · convert (hucyc (idx (k.val + 1))).symm using 2
        ext; simp only [idx, Fin.add_def, hone, hs1, hs2, Nat.mod_add_mod]
        by_cases hk1 : k.val = 1
        · have hs_k : step k.val = 0 := by dsimp only [step]; split_ifs; omega
          have hs_k1 : step (k.val + 1) = 2 * m - 1 := by dsimp only [step]; split_ifs <;> omega
          rw [hs_k, hs_k1, add_zero, show i.val + (2 * m - 1) + 1 = i.val + 2 * m by omega,
            Nat.add_mod_right]
        · have hs_k : step k.val = 2 * m + 1 - k.val := by dsimp only [step]; split_ifs <;> omega
          have hs_k1 : step (k.val + 1) = 2 * m - k.val := by dsimp only [step]; split_ifs <;> omega
          rw [hs_k, hs_k1]; congr 1; omega
      · by_cases hk_eq : k.val = 2 * m - d
        · have hidx1 : idx k.val = j + 1 := by
            rw [hj_eq]; ext; simp only [idx, Fin.add_def, hone, hs1, Nat.mod_add_mod]
            by_cases hk1 : k.val = 1
            · have hs_k : step k.val = 0 := by dsimp only [step]; split_ifs; omega
              rw [hs_k, add_zero, show i.val + d + 1 = i.val + 2 * m by omega, Nat.add_mod_right]
            · have hs_k : step k.val = d + 1 := by dsimp only [step]; split_ifs <;> omega
              rw [hs_k, ← Nat.add_assoc]
          have hidx2 : idx (k.val + 1) = i + 1 := by
            have hs_k1 : step (k.val + 1) = 1 := by dsimp only [step]; split_ifs <;> omega
            ext; simp only [idx, Fin.add_def, hone]; rw [hs2, hs_k1]
          rw [hidx1, hidx2]; exact hadj.symm
        · convert hucyc (idx k.val) using 2
          have hs_k : step k.val = k.val - (2 * m - d) := by dsimp only [step]; split_ifs <;> omega
          have hs_k1 : step (k.val + 1) = k.val + 1 - (2 * m - d) := by
            dsimp only [step]; split_ifs <;> omega
          ext; simp only [idx, Fin.add_def, hone, Nat.mod_add_mod]
          rw [hs1, hs2, hs_k, hs_k1]; congr 1; omega

/-- Given a `2 * m`-cycle `u` and an external vertex `z` in a non-Hamiltonian graph `G` on
`2 * m + 1` vertices (`2 ≤ m`) with `δ(G) ≥ m`, `z` together with its `m` non-neighbors on `u`
forms an independent set of size `m + 1`. -/
private lemma exists_isIndepSet_of_two_mul_cycle_and_omitted {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} [NeZero (2 * m)]
    (hm2 : 2 ≤ m) (hcard : Fintype.card V = 2 * m + 1) (hdeg : ∀ x : V, m ≤ G.degree x)
    (hnham : ¬ G.IsHamiltonian) (u : Fin (2 * m) ↪ V)
    (hucyc : ∀ i : Fin (2 * m), G.Adj (u i) (u (i + 1))) (z : V)
    (hz_out : ∀ i : Fin (2 * m), u i ≠ z) :
    ∃ I : Finset V, I.card = m + 1 ∧ G.IsIndepSet (I : Set V) := by
  have huniv_eq : univ = insert z (univ.map u) := by
    symm; apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem (fun h ↦ by obtain ⟨i, _, hi⟩ := mem_map.mp h; exact hz_out i hi),
      card_map, card_fin, card_univ, hcard]
  let Nz : Finset (Fin (2 * m)) := univ.filter fun i ↦ G.Adj z (u i)
  have hNz_card_ge : m ≤ Nz.card := by
    have hsub : G.neighborFinset z ⊆ Nz.map u := fun y hy ↦ by
      have hadj := (mem_neighborFinset G z y).mp hy
      obtain ⟨i, _, rfl⟩ := mem_map.mp
        ((mem_insert.mp (huniv_eq ▸ mem_univ y)).resolve_left hadj.ne.symm)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hadj⟩, rfl⟩
    have hle := card_le_card hsub
    rw [card_neighborFinset_eq_degree, card_map] at hle; linarith [hdeg z]
  let shift1 : Fin (2 * m) ↪ Fin (2 * m) := ⟨(· + 1), fun _ _ hab ↦ add_right_cancel hab⟩
  have hsub : Nz.map shift1 ⊆ univ \ Nz := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun hi1 ↦
      not_adj_external_succ_of_not_isHamiltonian hm2 hcard hnham u hucyc z hz_out
        (mem_filter.mp hi).2 (mem_filter.mp hi1).2⟩
  have hNz_card : Nz.card = m := by
    have hle := card_le_card hsub
    rw [card_map, card_sdiff_of_subset (subset_univ _), card_fin] at hle; omega
  have hmap_eq : Nz.map shift1 = univ \ Nz := eq_of_subset_of_card_le hsub
    (by rw [card_map, card_sdiff_of_subset (subset_univ _), card_fin, hNz_card]; omega)
  have hz_notMem : z ∉ (univ \ Nz).map u := fun h ↦ by
    obtain ⟨a, _, ha⟩ := mem_map.mp h; exact hz_out a ha
  refine ⟨insert z ((univ \ Nz).map u), ?_, ?_⟩
  · rw [card_insert_of_notMem hz_notMem, card_map, card_sdiff_of_subset (subset_univ _),
      card_fin, hNz_card]; omega
  · intro x hx y hy hxy hadj
    rcases mem_insert.mp (mem_coe.mp hx) with rfl | hx_map <;>
      rcases mem_insert.mp (mem_coe.mp hy) with rfl | hy_map
    · exact hxy rfl
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp hy_map
      exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ b, hadj⟩)
    · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx_map
      exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ a, hadj.symm⟩)
    · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx_map; obtain ⟨b, hb, rfl⟩ := mem_map.mp hy_map
      obtain ⟨i, hi, rfl⟩ := mem_map.mp (hmap_eq ▸ ha)
      obtain ⟨j, hj, rfl⟩ := mem_map.mp (hmap_eq ▸ hb)
      exact not_adj_succ_succ_of_external_neighbors hm2 hcard hnham u hucyc z hz_out
        (fun h ↦ hxy (congrArg (fun t ↦ u (t + 1)) h))
        (mem_filter.mp hi).2 (mem_filter.mp hj).2 hadj

/-- When `A = {0, ..., m - 1}` and `B = {m, ..., 2 * m - 1}` along a non-Hamiltonian path `w`,
`G` is isomorphic to `twoCliquesSharingVertex m m` ($K_{m + 1} \cdot K_{m + 1}$). -/
private lemma iso_twoCliquesSharingVertex_of_path_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card V = 2 * m + 1) (hdeg : ∀ x : V, m ≤ G.degree x)
    (hnham : ¬ G.IsHamiltonian) (w : Fin (2 * m + 1) ≃ V)
    (hw : ∀ (k : ℕ) (hk : k < 2 * m), G.Adj (w ⟨k, by omega⟩) (w ⟨k + 1, by omega⟩))
    (hA_mem : ∀ (a : ℕ) (ha : a < m), G.Adj (w 0) (w ⟨a + 1, by omega⟩))
    (hB_mem : ∀ b : ℕ, m ≤ b → ∀ (hb : b < 2 * m),
      G.Adj (w ⟨b, by omega⟩) (w ⟨2 * m, by omega⟩)) :
    Nonempty (G ≃g twoCliquesSharingVertex m m) := by
  have hno_cross : ∀ (a b : Fin (2 * m + 1)), a.val < m → m < b.val → ¬ G.Adj (w a) (w b) :=
    fun a b ha hb hadj ↦ hnham (isHamiltonian_of_path_bridge hm hcard w hw hA_mem hB_mem
      ha hb (by have := b.isLt; omega) hadj)
  let leftClique : Finset V :=
    (univ.filter fun j : Fin (2 * m + 1) ↦ j.val < m + 1).map w.toEmbedding
  let rightClique : Finset V :=
    (univ.filter fun j : Fin (2 * m + 1) ↦ m ≤ j.val).map w.toEmbedding
  have hleft_adj : ∀ a b : Fin (2 * m + 1),
      a ≠ b → a.val ≤ m → b.val ≤ m → G.Adj (w a) (w b) := by
    suffices h : ∀ a b : Fin (2 * m + 1), a ≠ b → a.val < m → b.val ≤ m → G.Adj (w a) (w b) by
      intro a b hab ha hb
      rcases ha.lt_or_eq with ha' | ha'
      · exact h a b hab ha' hb
      · exact (h b a hab.symm (by have := Fin.val_ne_of_ne hab; omega) ha).symm
    intro a b hab ha hb
    have hsub : G.neighborFinset (w a) ⊆ leftClique.erase (w a) := fun z hz ↦ by
      have hadj := (mem_neighborFinset G (w a) z).mp hz
      obtain ⟨c, rfl⟩ := w.surjective z
      refine mem_erase.mpr ⟨hadj.ne.symm, mem_map.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, ?_⟩, rfl⟩⟩
      by_contra hgt; exact hno_cross a c ha (by omega) hadj
    have hmem_wa : w a ∈ leftClique :=
      mem_map.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, by omega⟩, rfl⟩
    have hcard_lc : (leftClique.erase (w a)).card = m := by
      rw [card_erase_of_mem hmem_wa, card_map, card_filter_val_lt (by omega)]; omega
    have heq : G.neighborFinset (w a) = leftClique.erase (w a) :=
      eq_of_subset_of_card_le hsub (by rw [hcard_lc, card_neighborFinset_eq_degree]; exact hdeg _)
    have hwb : w b ∈ leftClique.erase (w a) := mem_erase.mpr ⟨fun h ↦ hab (w.injective h.symm),
      mem_map.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, by omega⟩, rfl⟩⟩
    exact (mem_neighborFinset G (w a) (w b)).mp (heq ▸ hwb)
  have hright_adj : ∀ a b : Fin (2 * m + 1),
      a ≠ b → m ≤ a.val → m ≤ b.val → G.Adj (w a) (w b) := by
    suffices h : ∀ a b : Fin (2 * m + 1), a ≠ b → m < a.val → m ≤ b.val → G.Adj (w a) (w b) by
      intro a b hab ha hb
      rcases lt_or_eq_of_le ha with ha' | ha'
      · exact h a b hab ha' hb
      · exact (h b a hab.symm (by have := Fin.val_ne_of_ne hab; omega) ha).symm
    intro a b hab ha hb
    have hsub : G.neighborFinset (w a) ⊆ rightClique.erase (w a) := fun z hz ↦ by
      have hadj := (mem_neighborFinset G (w a) z).mp hz
      obtain ⟨c, rfl⟩ := w.surjective z
      refine mem_erase.mpr ⟨hadj.ne.symm, mem_map.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, ?_⟩, rfl⟩⟩
      by_contra hlt; exact hno_cross c a (by omega) ha hadj.symm
    have hmem_wa : w a ∈ rightClique := mem_map.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, ha.le⟩, rfl⟩
    have hcard_rc : (rightClique.erase (w a)).card = m := by
      rw [card_erase_of_mem hmem_wa, card_map, card_filter_val_ge (by omega)]; omega
    have heq : G.neighborFinset (w a) = rightClique.erase (w a) :=
      eq_of_subset_of_card_le hsub (by rw [hcard_rc, card_neighborFinset_eq_degree]; exact hdeg _)
    have hwb : w b ∈ rightClique.erase (w a) := mem_erase.mpr ⟨fun h ↦ hab (w.injective h.symm),
      mem_map.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩, rfl⟩⟩
    exact (mem_neighborFinset G (w a) (w b)).mp (heq ▸ hwb)
  let e : V ≃ Fin (m + m + 1) := w.symm.trans (finCongr (by omega : 2 * m + 1 = m + m + 1))
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y; obtain ⟨a, rfl⟩ := w.surjective x; obtain ⟨b, rfl⟩ := w.surjective y
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, twoCliquesSharingVertex_adj,
    finCongr_apply, ne_eq, Fin.cast_inj, Fin.val_cast]
  refine ⟨fun ⟨hab, h⟩ ↦ h.elim (fun ⟨ha, hb⟩ ↦ hleft_adj a b hab ha hb)
    (fun ⟨ha, hb⟩ ↦ hright_adj a b hab ha hb), fun hadj ↦ ⟨fun h ↦ G.irrefl (h ▸ hadj), ?_⟩⟩
  by_contra hneither
  rcases (by omega : (a.val < m ∧ m < b.val) ∨ (b.val < m ∧ m < a.val)) with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact hno_cross a b ha hb hadj
  · exact hno_cross b a hb ha hadj.symm

/-- Classification of non-Hamiltonian odd-order graphs with `δ(G) ≥ ⌊n / 2⌋`: either
`G ≃g twoCliquesSharingVertex m m` or `G` has an independent set of size `m + 1`. -/
private lemma iso_twoCliquesSharingVertex_or_exists_isIndepSet_of_not_isHamiltonian
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card V = 2 * m + 1) (hdeg : ∀ x : V, m ≤ G.degree x)
    (hnham : ¬ G.IsHamiltonian) :
    Nonempty (G ≃g twoCliquesSharingVertex m m) ∨
      ∃ I : Finset V, I.card = m + 1 ∧ G.IsIndepSet (I : Set V) := by
  obtain ⟨w, hw⟩ := exists_fin_equiv_hamiltonian_path_of_odd hcard hdeg
  let A : Finset (Fin (2 * m)) := univ.filter fun i ↦ G.Adj (w 0) (w ⟨i.val + 1, by omega⟩)
  let B : Finset (Fin (2 * m)) :=
    univ.filter fun i ↦ G.Adj (w ⟨i.val, by omega⟩) (w ⟨2 * m, by omega⟩)
  have hnot_ends : ¬ G.Adj (w 0) (w ⟨2 * m, by omega⟩) := fun hends ↦ hnham <| by
    rw [isHamiltonian_iff_cycleGraph_isContained (by omega), hcard]
    refine cycleGraph_isContained_of_fin_embedding_ge_three (by omega) w.toEmbedding fun k ↦ ?_
    have hk := k.isLt
    let k1 : Fin (2 * m + 1) := ⟨(k.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
    change G.Adj (w k) (w k1)
    by_cases hlast : k.val = 2 * m
    · rw [show k = ⟨2 * m, by omega⟩ from Fin.ext hlast,
        show k1 = 0 from Fin.ext (by
          dsimp only [k1]; rw [show k.val + 1 = 2 * m + 1 by omega, Nat.mod_self, Fin.val_zero])]
      exact hends.symm
    · rw [show k1 = ⟨k.val + 1, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))]
      exact hw k.val (by omega)
  have hA_card_ge : m ≤ A.card := by
    have hsub : G.neighborFinset (w 0) ⊆ A.map ⟨fun i ↦ w ⟨i.val + 1, by omega⟩,
        fun _ _ hxy ↦ Fin.ext (by have := Fin.mk.inj (w.injective hxy); omega)⟩ := fun z hz ↦ by
      have hadj := (mem_neighborFinset G (w 0) z).mp hz; obtain ⟨j, rfl⟩ := w.surjective z
      have hj0 : j.val ≠ 0 := fun h0 ↦ G.irrefl ((Fin.ext h0 : j = 0) ▸ hadj)
      have hj_lt : j.val < 2 * m := Nat.lt_of_le_of_ne (by have := j.isLt; omega) fun hlast ↦
        hnot_ends ((Fin.ext hlast : j = ⟨2 * m, by omega⟩) ▸ hadj)
      exact mem_map.mpr ⟨⟨j.val - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
        convert hadj using 2; exact Fin.ext (by dsimp only; omega)⟩,
        congrArg w (Fin.ext (by dsimp only; omega))⟩
    have hle := card_le_card hsub
    rw [card_neighborFinset_eq_degree, card_map] at hle; linarith [hdeg (w 0)]
  have hB_card_ge : m ≤ B.card := by
    let jlast : Fin (2 * m + 1) := ⟨2 * m, by omega⟩
    have hsub : G.neighborFinset (w jlast) ⊆ B.map ⟨fun i : Fin (2 * m) ↦ w ⟨i.val, by omega⟩,
        fun _ _ hxy ↦ Fin.ext (Fin.mk.inj (w.injective hxy))⟩ := fun z hz ↦ by
      have hadj := ((mem_neighborFinset G (w jlast) z).mp hz).symm
      obtain ⟨j, rfl⟩ := w.surjective z
      have hj_lt : j.val < 2 * m := Nat.lt_of_le_of_ne (by have := j.isLt; omega) fun hlast ↦
        G.irrefl ((Fin.ext hlast : j = jlast) ▸ hadj)
      exact mem_map.mpr ⟨⟨j.val, hj_lt⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩
    have hle := card_le_card hsub
    rw [card_neighborFinset_eq_degree, card_map] at hle; linarith [hdeg (w jlast)]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦
    hnham (isHamiltonian_of_path_crossing hm hcard w hw i
      (mem_filter.mp hiA).2 (mem_filter.mp hiB).2)
  have hAB_sum : A.card + B.card ≤ 2 * m :=
    (card_union_of_disjoint hdisj).symm.trans_le ((card_le_univ _).trans_eq (card_fin (2 * m)))
  have hA_card : A.card = m := by omega
  have hB_card : B.card = m := by omega
  have hB_eq : B = univ \ A := eq_of_subset_of_card_le
    (fun i hiB ↦ mem_sdiff.mpr ⟨mem_univ i, Finset.disjoint_right.mp hdisj hiB⟩)
    (by rw [card_sdiff_of_subset (subset_univ A), card_fin, hA_card, hB_card]; omega)
  let initSet : Finset (Fin (2 * m)) := univ.filter fun i ↦ i.val < m
  by_cases hinit : A = initSet
  · refine .inl (iso_twoCliquesSharingVertex_of_path_split hm hcard hdeg hnham w hw
      (fun a ha ↦ (mem_filter.mp (by rw [hinit]; exact mem_filter.mpr ⟨mem_univ _, ha⟩ :
        (⟨a, by omega⟩ : Fin (2 * m)) ∈ A)).2)
      (fun b hb1 hb2 ↦ (mem_filter.mp (by rw [hB_eq, hinit]; simp [initSet, hb1] :
        (⟨b, hb2⟩ : Fin (2 * m)) ∈ B)).2))
  · right
    have h0A : (⟨0, by omega⟩ : Fin (2 * m)) ∈ A := mem_filter.mpr ⟨mem_univ _, hw 0 (by omega)⟩
    have hex_step : ∃ (k : ℕ) (hk : k + 1 < 2 * m),
        (⟨k, by omega⟩ : Fin (2 * m)) ∈ B ∧ (⟨k + 1, hk⟩ : Fin (2 * m)) ∈ A := by
      by_contra hno; push Not at hno
      have hup : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < 2 * m),
          (⟨a, by omega⟩ : Fin (2 * m)) ∈ B → (⟨b, hb⟩ : Fin (2 * m)) ∈ B := by
        intro a b hab
        induction hab with
        | refl => intro _ h; exact h
        | @step d _ ih =>
          intro hd1 haB; rw [hB_eq]
          exact mem_sdiff.mpr ⟨mem_univ _, hno d hd1 (ih (by omega) haB)⟩
      have hinit_sub : initSet ⊆ A := fun x hx ↦ by
        have hlt : x.val < m := (mem_filter.mp hx).2
        by_contra hxA
        have hxB : x ∈ B := by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ x, hxA⟩
        have hle := card_le_card (s := univ.filter fun j : Fin (2 * m) ↦ x.val ≤ j.val) (t := B)
          fun j hj ↦ hup x.val j.val (mem_filter.mp hj).2 j.isLt hxB
        rw [card_filter_val_ge (by omega)] at hle; omega
      have hinit_card : initSet.card = m := card_filter_val_lt (by omega)
      exact hinit (eq_of_subset_of_card_le hinit_sub (by omega)).symm
    obtain ⟨k, hk_lt, hkB, hk1A⟩ := hex_step
    have hk_ne0 : k ≠ 0 := fun hk0 ↦ by subst hk0; exact (mem_sdiff.mp (hB_eq ▸ hkB)).2 h0A
    have hm2 : 2 ≤ m := by omega
    have : NeZero (2 * m) := ⟨by omega⟩
    let gv : ℕ → ℕ := fun x ↦ if x ≤ k then x else 2 * m - (x - (k + 1))
    let g : Fin (2 * m) → Fin (2 * m + 1) := fun t ↦
      ⟨gv t.val, by have := t.isLt; dsimp only [gv]; split_ifs <;> omega⟩
    have hg_inj : Injective g := fun x y hxy ↦ by
      have := x.isLt; have := y.isLt; have h := Fin.mk.inj hxy
      dsimp only [gv] at h; split_ifs at h <;> (ext; omega)
    let u : Fin (2 * m) ↪ V := ⟨w ∘ g, w.injective.comp hg_inj⟩
    have hz_out : ∀ t : Fin (2 * m), u t ≠ w ⟨k + 1, by omega⟩ := fun t ht ↦ by
      have h := Fin.mk.inj (w.injective ht); have := t.isLt
      dsimp only [gv] at h; split_ifs at h <;> omega
    have hucyc : ∀ t : Fin (2 * m), G.Adj (u t) (u (t + 1)) := fun t ↦ by
      have ht := t.isLt
      have hone : (1 : Fin (2 * m)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      change G.Adj (w (g t)) (w (g (t + 1)))
      by_cases hlast : t.val = 2 * m - 1
      · have ht1 : (t + 1).val = 0 := by
          rw [Fin.val_add, hone, hlast, show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
        rw [show g t = ⟨k + 2, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega,
          show g (t + 1) = 0 by ext; dsimp only [g, gv]; rw [Fin.val_zero]; split_ifs <;> omega]
        exact ((mem_filter.mp hk1A).2).symm
      · have ht1_val : (t + 1).val = t.val + 1 := by
          rw [Fin.val_add, hone, Nat.mod_eq_of_lt (by omega)]
        by_cases htk_lt : t.val < k
        · rw [show g t = ⟨t.val, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega,
            show g (t + 1) = ⟨t.val + 1, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega]
          exact hw t.val (by omega)
        · by_cases htk_eq : t.val = k
          · rw [show g t = ⟨k, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega,
              show g (t + 1) = ⟨2 * m, by omega⟩ by ext; dsimp only [g, gv]; split_ifs <;> omega]
            exact (mem_filter.mp hkB).2
          · convert (hw (2 * m - (t.val - k)) (by omega)).symm using 2 <;>
              (ext; dsimp only [g, gv]; split_ifs <;> omega)
    exact exists_isIndepSet_of_two_mul_cycle_and_omitted hm2 hcard hdeg hnham u hucyc
      (w ⟨k + 1, by omega⟩) hz_out

end NonHamiltonianOddCase

/-! ### 4. Hamiltonian odd-order classification under $\delta(G) \ge \lfloor n / 2 \rfloor$ -/

section HamiltonianOddCase

private lemma eq_add_one_or_eq_add_one_of_cycleGraph_adj {m : ℕ} [NeZero m] {a b : Fin m}
    (h : (cycleGraph m).Adj a b) : b = a + 1 ∨ a = b + 1 := by
  rcases (cycleGraph_adj' (n := m)).mp h with h1 | h1
  · right
    have hm : 1 < m := by have := (a - b).isLt; omega
    have hsub : a - b = 1 := Fin.ext (by rw [h1, Fin.val_one', Nat.mod_eq_of_lt hm])
    exact (sub_eq_iff_eq_add.mp hsub).trans (add_comm 1 b)
  · left
    have hm : 1 < m := by have := (b - a).isLt; omega
    have hsub : b - a = 1 := Fin.ext (by rw [h1, Fin.val_one', Nat.mod_eq_of_lt hm])
    exact (sub_eq_iff_eq_add.mp hsub).trans (add_comm 1 a)

private lemma cycleGraph_adj_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    (cycleGraph m).Adj i (i + 1) := by
  rw [cycleGraph_adj']
  right
  rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]

private lemma exists_fin_equiv_of_isHamiltonian_of_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} [NeZero k] (hk : 3 ≤ k) (hcard : Fintype.card V = k)
    (hham : G.IsHamiltonian) :
    ∃ v : Fin k ≃ V, ∀ i : Fin k, G.Adj (v i) (v (i + 1)) := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  obtain ⟨v0, hcyc0⟩ := exists_fin_equiv_of_isHamiltonian (G := G) (by omega) hham
  refine ⟨(finCongr hcard).symm.trans v0, fun i ↦ ?_⟩
  have heq : (finCongr hcard).symm (i + 1) = (finCongr hcard).symm i + 1 := by
    ext; simp [Fin.add_def, hcard]
  change G.Adj (v0 ((finCongr hcard).symm i)) (v0 ((finCongr hcard).symm (i + 1)))
  rw [heq]; exact hcyc0 _

/-- Every Hamiltonian simple graph on `5` vertices is either pancyclic or isomorphic to
`cycleGraph 5`. -/
private lemma isPancyclic_or_iso_cycleGraph_five_of_isHamiltonian_fin5 {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hcard : Fintype.card V = 5) (hham : G.IsHamiltonian) :
    IsPancyclic G ∨ Nonempty (G ≃g cycleGraph 5) := by
  classical
  obtain ⟨v, hcyc⟩ := exists_fin_equiv_of_isHamiltonian_of_card (by decide) hcard hham
  by_cases hch : ∃ i : Fin 5, G.Adj (v i) (v (i + 2))
  · obtain ⟨i, hi⟩ := hch
    refine .inl ⟨by omega, fun ℓ h3 h5 ↦ ?_⟩
    rw [hcard] at h5
    rcases (by omega : ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 5) with rfl | rfl | rfl
    · refine cycleGraph_isContained_of_chord (by decide) (by decide) v.toEmbedding hcyc i ?_
      rwa [show (⟨(i.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i + 2 by
        ext; simp [Fin.add_def]]
    · refine cycleGraph_isContained_of_chord (by decide) (by decide) v.toEmbedding hcyc (i + 2) ?_
      rw [show (⟨((i + 2).val + 3) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i by
        ext; simp only [Fin.add_def]; have := i.isLt; omega]
      exact hi.symm
    · rw [← hcard]; exact (isHamiltonian_iff_cycleGraph_isContained (by omega)).mp hham
  · push Not at hch
    refine .inr ⟨{ toEquiv := v.symm, map_rel_iff' := ?_ }⟩
    intro x y
    obtain ⟨a, rfl⟩ := v.surjective x
    obtain ⟨b, rfl⟩ := v.surjective y
    simp only [Equiv.symm_apply_apply]
    refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
    · rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
      · exact hcyc a
      · exact (hcyc b).symm
    · obtain ⟨d, hb⟩ : ∃ d : Fin 5, b = a + d := ⟨b - a, (add_sub_cancel a b).symm⟩
      fin_cases d
      · rw [hb, Fin.zero_eta, add_zero] at hadj; exact (G.irrefl hadj).elim
      · rw [hb]; exact cycleGraph_adj_add_one (by decide) a
      · exact (hch a (hb ▸ hadj)).elim
      · have ha : a = b + 2 := by rw [hb]; ext; simp only [Fin.add_def]; have := a.isLt; omega
        exact (hch b (ha ▸ hadj.symm)).elim
      · have ha : a = b + 1 := by rw [hb]; ext; simp only [Fin.add_def]; have := a.isLt; omega
        rw [ha]; exact (cycleGraph_adj_add_one (by decide) b).symm

/-- Every Hamiltonian simple graph on `2 * m + 1` vertices (`3 ≤ m`) with `∀ x, m ≤ G.degree x`
contains a triangle (`cycleGraph 3 ⊑ G`). -/
private lemma cycleGraph_three_isContained_of_isHamiltonian_odd {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 3 ≤ m)
    (hcard : Fintype.card V = 2 * m + 1) (hdeg : ∀ x : V, m ≤ G.degree x)
    (hham : G.IsHamiltonian) : cycleGraph 3 ⊑ G := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have hmin : m ≤ G.minDegree := G.le_minDegree_of_forall_le_degree m hdeg
  have hnot_tri : ¬ G.CliqueFree 3 := fun htri ↦ by
    obtain ⟨col⟩ := isBipartite_of_cliqueFree_three_of_two_mul_lt_five_mul_minDegree G htri
      (by omega)
    obtain ⟨v, hcyc⟩ := exists_fin_equiv_of_isHamiltonian_of_card (by omega) hcard hham
    let S : Finset (Fin (2 * m + 1)) := univ.filter fun i ↦ col (v i) = 0
    have hmap : S.map ⟨(· + 1), fun _ _ h ↦ add_right_cancel h⟩ = univ \ S := by
      ext j
      simp only [mem_map, mem_sdiff, mem_univ, true_and, S, mem_filter]
      refine ⟨fun ⟨i, hi0, hij⟩ hi1 ↦ ?_, fun hnj ↦ ⟨j - 1, ?_, sub_add_cancel j 1⟩⟩
      · subst hij; exact col.valid (hcyc i) (hi0.trans hi1.symm)
      · have hne := col.valid (hcyc (j - 1))
        rw [sub_add_cancel] at hne
        have hc1 := (col (v (j - 1))).isLt; have hc2 := (col (v j)).isLt
        have hv_ne : (col (v (j - 1))).val ≠ (col (v j)).val := fun h ↦ hne (Fin.ext h)
        have hvj : (col (v j)).val ≠ 0 := fun h ↦ hnj (Fin.ext h)
        exact Fin.ext (by omega)
    have hcard_c := card_sdiff_of_subset (subset_univ S)
    rw [← hmap, card_map, card_fin] at hcard_c; omega
  rw [CliqueFree] at hnot_tri; push Not at hnot_tri
  obtain ⟨s, hs⟩ := hnot_tri
  rw [G.isNClique_iff, card_eq_three] at hs
  obtain ⟨hcl, a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := hs
  have hab : G.Adj a b := hcl (by simp) (by simp) hab_ne
  have hbc : G.Adj b c := hcl (by simp) (by simp) hbc_ne
  have hca : G.Adj c a := hcl (by simp) (by simp) hac_ne.symm
  let f : Fin 3 → V := ![a, b, c]
  have hf_inj : Injective f := fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all [f]
  refine cycleGraph_isContained_of_fin_embedding_ge_three (by decide) ⟨f, hf_inj⟩ fun k ↦ ?_
  fin_cases k
  · exact hab
  · exact hbc
  · exact hca

private def cycOff (m d : ℕ) : Fin (2 * m + 1) :=
  ⟨d % (2 * m + 1), Nat.mod_lt _ (by omega)⟩

private lemma cycOff_add (m a b : ℕ) : cycOff m (a + b) = cycOff m a + cycOff m b :=
  Fin.ext (by simp [cycOff, Fin.add_def])

private lemma cycOff_zero (m : ℕ) : cycOff m 0 = 0 := Fin.ext (by simp [cycOff])

private lemma cycOff_one {m : ℕ} (hm : 1 ≤ m) : cycOff m 1 = 1 := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  exact Fin.ext (by simp [cycOff])

private lemma cycOff_two {m : ℕ} (hm : 1 ≤ m) : cycOff m 2 = 2 := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  exact Fin.ext rfl

private lemma cycOff_self (m : ℕ) : cycOff m (2 * m + 1) = 0 := Fin.ext (by simp [cycOff])

private lemma cycOff_ne {m a b : ℕ} (ha : a < 2 * m + 1) (hb : b < 2 * m + 1) (hab : a ≠ b) :
    cycOff m a ≠ cycOff m b := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp only [cycOff] at hv
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; exact hab hv

private lemma sum_Ico_two_mul_le {f : ℕ → ℕ} {a b k : ℕ}
    (hpair : ∀ r < k, f (2 * r + a) + f (2 * r + a + 1) ≤ b) :
    ∑ d ∈ Ico a (2 * k + a), f d ≤ k * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hico : Ico a (2 * (k + 1) + a) =
        insert (2 * k + a) (insert (2 * k + a + 1) (Ico a (2 * k + a))) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    rw [hico, sum_insert (by simp only [mem_insert, mem_Ico]; omega),
      sum_insert (by simp only [mem_Ico]; omega), Nat.add_one_mul k b]
    have h1 := ih fun r hr ↦ hpair r (by omega)
    have h2 := hpair k (by omega)
    omega

private lemma pair_eq_of_sum_Ico_two_mul_eq {f : ℕ → ℕ} {a b k : ℕ}
    (hpair : ∀ r < k, f (2 * r + a) + f (2 * r + a + 1) ≤ b)
    (heq : ∑ d ∈ Ico a (2 * k + a), f d = k * b) :
    ∀ r < k, f (2 * r + a) + f (2 * r + a + 1) = b := by
  induction k with
  | zero => intro r hr; omega
  | succ k ih =>
    intro r hr
    have hico : Ico a (2 * (k + 1) + a) =
        insert (2 * k + a) (insert (2 * k + a + 1) (Ico a (2 * k + a))) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    rw [hico, sum_insert (by simp only [mem_insert, mem_Ico]; omega),
      sum_insert (by simp only [mem_Ico]; omega), Nat.add_one_mul k b] at heq
    have h1 := sum_Ico_two_mul_le (k := k) fun s hs ↦ hpair s (by omega)
    have h2 := hpair k (by omega)
    rcases (by omega : r = k ∨ r < k) with rfl | hr'
    · omega
    · exact ih (fun s hs ↦ hpair s (by omega)) (by omega) r hr'

private lemma degree_eq_sum_range_cycOff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (w : Fin (2 * m + 1) ≃ V) (i : Fin (2 * m + 1)) :
    G.degree (w i) =
      ∑ d ∈ range (2 * m + 1), if G.Adj (w i) (w (i + cycOff m d)) then 1 else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hbij : (G.neighborFinset (w i)).card =
      (univ.filter fun j : Fin (2 * m + 1) ↦ G.Adj (w i) (w (i + j))).card :=
    card_bij (fun y _ ↦ w.symm y - i)
      (fun y hy ↦ mem_filter.mpr ⟨mem_univ _, by
        rw [add_sub_cancel, w.apply_symm_apply]; exact (mem_neighborFinset G (w i) y).mp hy⟩)
      (fun _ _ _ _ h ↦ w.symm.injective (sub_left_inj.mp h))
      fun j hj ↦ ⟨w (i + j), (mem_neighborFinset G (w i) _).mpr (mem_filter.mp hj).2,
        by rw [w.symm_apply_apply, add_sub_cancel_left]⟩
  rw [hbij, card_filter]
  exact sum_bij (fun j _ ↦ j.val) (fun j _ ↦ mem_range.mpr j.isLt)
    (fun _ _ _ _ ↦ Fin.ext) (fun d hd ↦ ⟨⟨d, mem_range.mp hd⟩, mem_univ _, rfl⟩)
    fun j _ ↦ by rw [show cycOff m j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]

/-- Chord-counting invariants on any Hamiltonian cycle `w : Fin (2 * m + 1) ≃ V` of a
`cycleGraph (2 * m)`-free graph with `∀ x, m ≤ G.degree x` (`3 ≤ m`). -/
private lemma ham_cycle_chord_props_of_free_two_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 3 ≤ m)
    (hdeg : ∀ x : V, m ≤ G.degree x) (hfree : ¬ (cycleGraph (2 * m) ⊑ G))
    (w : Fin (2 * m + 1) ≃ V) (hw : ∀ i : Fin (2 * m + 1), G.Adj (w i) (w (i + 1))) :
    (∀ i : Fin (2 * m + 1), G.degree (w i) = m) ∧
    (∀ i : Fin (2 * m + 1), ¬ G.Adj (w i) (w (i + cycOff m 2))) ∧
    (∀ r < m - 2, ∀ i : Fin (2 * m + 1),
      (if G.Adj (w i) (w (i + cycOff m (2 * r + 3))) then 1 else 0) +
        (if G.Adj (w (i + 1)) (w ((i + 1) + cycOff m (2 * r + 4))) then 1 else 0) = 1) ∧
    (∃ k : Fin (2 * m + 1),
      G.Adj (w k) (w (k + cycOff m 3)) ∧ G.Adj (w (k + 1)) (w ((k + 1) + cycOff m 3))) := by
  classical
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have hno_last : ∀ i : Fin (2 * m + 1), ¬ G.Adj (w i) (w (i + cycOff m (2 * m - 1))) :=
    fun i hadj ↦ hfree <| by
      refine cycleGraph_isContained_of_chord (by omega) (by omega) w.toEmbedding hw i ?_
      rwa [show (⟨(i.val + (2 * m - 1)) % (2 * m + 1),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) = i + cycOff m (2 * m - 1) by
        ext; simp [cycOff, Fin.add_def]]
  have hno_two : ∀ i : Fin (2 * m + 1), ¬ G.Adj (w i) (w (i + cycOff m 2)) := fun i hadj ↦
    hno_last (i + cycOff m 2) <| by
      rw [add_assoc, ← cycOff_add, show 2 + (2 * m - 1) = 2 * m + 1 by omega, cycOff_self,
        add_zero]
      exact hadj.symm
  let ind : ℕ → Fin (2 * m + 1) → ℕ := fun d i ↦
    if G.Adj (w i) (w (i + cycOff m d)) then 1 else 0
  have hdeg_ico : ∀ i : Fin (2 * m + 1),
      G.degree (w i) = 2 + ∑ d ∈ Ico 3 (2 * m - 1), ind d i := fun i ↦ by
    have hsplit : range (2 * m + 1) =
        insert 0 (insert 1 (insert 2 (insert (2 * m - 1) (insert (2 * m) (Ico 3 (2 * m - 1)))))) :=
      by ext d; simp only [mem_range, mem_insert, mem_Ico]; omega
    have hind0 : ind 0 i = 0 := by simp [ind, cycOff_zero]
    have hind1 : ind 1 i = 1 := by dsimp only [ind]; rw [cycOff_one (by omega)]; simp [hw i]
    have hind2 : ind 2 i = 0 := by simp [ind, hno_two i]
    have hind_m1 : ind (2 * m - 1) i = 0 := by simp [ind, hno_last i]
    have hind_m : ind (2 * m) i = 1 := by
      have hprev : (i + cycOff m (2 * m)) + 1 = i := by
        rw [← cycOff_one (by omega), add_assoc, ← cycOff_add, cycOff_self, add_zero]
      have hadj : G.Adj (w i) (w (i + cycOff m (2 * m))) := by
        have h := hw (i + cycOff m (2 * m)); rw [hprev] at h; exact h.symm
      simp [ind, hadj]
    rw [degree_eq_sum_range_cycOff w i]
    change (∑ d ∈ range (2 * m + 1), ind d i) = 2 + ∑ d ∈ Ico 3 (2 * m - 1), ind d i
    rw [hsplit,
      sum_insert (by simp only [mem_insert, mem_Ico]; omega),
      sum_insert (by simp only [mem_insert, mem_Ico]; omega),
      sum_insert (by simp only [mem_insert, mem_Ico]; omega),
      sum_insert (by simp only [mem_insert, mem_Ico]; omega),
      sum_insert (by simp only [mem_Ico]; omega),
      hind0, hind1, hind2, hind_m1, hind_m]
    omega
  have hpair_pt : ∀ d, 3 ≤ d → d ≤ 2 * m - 3 → ∀ i : Fin (2 * m + 1),
      ind d i + ind (d + 1) (i + 1) ≤ 1 := fun d _ _ i ↦ by
    by_contra hgt
    have h1 : G.Adj (w i) (w (i + cycOff m d)) := by
      by_contra hna; simp only [ind, hna, ↓reduceIte, zero_add] at hgt; split_ifs at hgt <;> omega
    have h2 : G.Adj (w (i + 1)) (w ((i + 1) + cycOff m (d + 1))) := by
      by_contra hna; simp only [ind, hna, ↓reduceIte, add_zero] at hgt; split_ifs at hgt; omega
    have hshift : (i + 1) + cycOff m (d + 1) = (i + cycOff m d) + 2 := by
      rw [← cycOff_one (by omega), ← cycOff_two (by omega), add_assoc, add_assoc,
        ← cycOff_add, ← cycOff_add, show 1 + (d + 1) = d + 2 by omega]
    exact not_adj_succ_add_two_of_free_sub_one (n := 2 * m + 1) (by omega) w.toEmbedding hw
      (by simpa using hfree) i (i + cycOff m d) h1 (hshift ▸ h2)
  let S : ℕ → ℕ := fun d ↦ ∑ i : Fin (2 * m + 1), ind d i
  have hS_pair : ∀ d, 3 ≤ d → d ≤ 2 * m - 3 →
      S d + S (d + 1) = ∑ i : Fin (2 * m + 1), (ind d i + ind (d + 1) (i + 1)) := fun d _ _ ↦ by
    dsimp only [S]; rw [sum_add_distrib]; congr 1
    exact (Equiv.sum_comp (Equiv.addRight (1 : Fin (2 * m + 1))) (ind (d + 1))).symm
  have hpair_S : ∀ d, 3 ≤ d → d ≤ 2 * m - 3 → S d + S (d + 1) ≤ 2 * m + 1 := fun d hd1 hd2 ↦ by
    rw [hS_pair d hd1 hd2]
    exact (sum_le_sum fun i _ ↦ hpair_pt d hd1 hd2 i).trans_eq (by simp)
  have hlow_pt : ∀ i : Fin (2 * m + 1), m - 2 ≤ ∑ d ∈ Ico 3 (2 * m - 1), ind d i := fun i ↦ by
    have := hdeg (w i); have := hdeg_ico i; omega
  have hcomm : ∑ d ∈ Ico 3 (2 * m - 1), S d =
      ∑ i : Fin (2 * m + 1), ∑ d ∈ Ico 3 (2 * m - 1), ind d i := Finset.sum_comm
  have hlow_tot : (m - 2) * (2 * m + 1) ≤ ∑ d ∈ Ico 3 (2 * m - 1), S d := by
    rw [hcomm]
    calc (m - 2) * (2 * m + 1) = ∑ _i : Fin (2 * m + 1), (m - 2) := by simp [mul_comm]
      _ ≤ ∑ i : Fin (2 * m + 1), ∑ d ∈ Ico 3 (2 * m - 1), ind d i :=
        sum_le_sum fun i _ ↦ hlow_pt i
  have hhigh_tot : ∑ d ∈ Ico 3 (2 * m - 1), S d ≤ (m - 2) * (2 * m + 1) := by
    simpa only [show 2 * (m - 2) + 3 = 2 * m - 1 by omega] using
      sum_Ico_two_mul_le (f := S) (a := 3) (k := m - 2) fun r hr ↦
        hpair_S (2 * r + 3) (by omega) (by omega)
  have htot : ∑ d ∈ Ico 3 (2 * m - 1), S d = (m - 2) * (2 * m + 1) :=
    le_antisymm hhigh_tot hlow_tot
  have hdeg_eq : ∀ i : Fin (2 * m + 1), G.degree (w i) = m := fun i ↦ by
    by_contra hne
    have hgt : m - 2 < ∑ d ∈ Ico 3 (2 * m - 1), ind d i := by
      have := hdeg (w i); have := hdeg_ico i; omega
    have hlt := sum_lt_sum (fun j _ ↦ hlow_pt j) ⟨i, mem_univ i, hgt⟩
    simp only [sum_const, card_fin, smul_eq_mul, mul_comm (2 * m + 1), ← hcomm, htot] at hlt
    exact lt_irrefl _ hlt
  have hcomp_pt : ∀ r < m - 2, ∀ i : Fin (2 * m + 1),
      ind (2 * r + 3) i + ind (2 * r + 4) (i + 1) = 1 := fun r hr i ↦ by
    have hSr := pair_eq_of_sum_Ico_two_mul_eq (f := S) (a := 3) (k := m - 2)
      (fun s hs ↦ hpair_S (2 * s + 3) (by omega) (by omega))
      (by simpa only [show 2 * (m - 2) + 3 = 2 * m - 1 by omega] using htot) r hr
    rw [hS_pair (2 * r + 3) (by omega) (by omega)] at hSr
    by_contra hne
    have hlt_i : ind (2 * r + 3) i + ind (2 * r + 3 + 1) (i + 1) < 1 := by
      have hle := hpair_pt (2 * r + 3) (by omega) (by omega) i
      exact lt_of_le_of_ne hle hne
    have hlt := sum_lt_sum (fun j _ ↦ hpair_pt (2 * r + 3) (by omega) (by omega) j)
      ⟨i, mem_univ i, hlt_i⟩
    simp only [hSr, sum_const, card_fin, smul_eq_mul, mul_one] at hlt
    exact lt_irrefl _ hlt
  have hS3_symm : S (2 * m - 2) = S 3 := by
    dsimp only [S]
    rw [← Equiv.sum_comp (Equiv.addRight (cycOff m (2 * m - 2))) (ind 3)]
    refine sum_congr rfl fun i _ ↦ ?_
    have hsum : (i + cycOff m (2 * m - 2)) + cycOff m 3 = i := by
      rw [add_assoc, ← cycOff_add, show 2 * m - 2 + 3 = 2 * m + 1 by omega, cycOff_self, add_zero]
    dsimp only [ind, Equiv.coe_addRight]
    simp only [hsum, G.adj_comm]
  have hS3_ge : m + 1 ≤ S 3 := by
    have hico : Ico 3 (2 * m - 1) =
        insert 3 (insert (2 * m - 2) (Ico 4 (2 * (m - 3) + 4))) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have htot' := htot
    rw [hico, sum_insert (by simp only [mem_insert, mem_Ico]; omega),
      sum_insert (by simp only [mem_Ico]; omega), hS3_symm,
      show m - 2 = (m - 3) + 1 by omega, Nat.add_one_mul (m - 3) (2 * m + 1)] at htot'
    have hub2 := sum_Ico_two_mul_le (f := S) (a := 4) (k := m - 3) fun r hr ↦
      hpair_S (2 * r + 4) (by omega) (by omega)
    omega
  have hex_k : ∃ k : Fin (2 * m + 1),
      G.Adj (w k) (w (k + cycOff m 3)) ∧ G.Adj (w (k + 1)) (w ((k + 1) + cycOff m 3)) := by
    by_contra hno
    push Not at hno
    have hle1 : ∀ i : Fin (2 * m + 1), ind 3 i + ind 3 (i + 1) ≤ 1 := fun i ↦ by
      by_cases h1 : G.Adj (w i) (w (i + cycOff m 3))
      · simp [ind, h1, hno i h1]
      · simp only [ind, h1, ↓reduceIte, zero_add]; split_ifs <;> omega
    have hsum_le : ∑ i : Fin (2 * m + 1), (ind 3 i + ind 3 (i + 1)) ≤ 2 * m + 1 :=
      (sum_le_sum fun i _ ↦ hle1 i).trans_eq (by simp)
    have hsum_eq : ∑ i : Fin (2 * m + 1), (ind 3 i + ind 3 (i + 1)) = S 3 + S 3 := by
      dsimp only [S]; rw [sum_add_distrib]; congr 1
      exact Equiv.sum_comp (Equiv.addRight (1 : Fin (2 * m + 1))) (ind 3)
    omega
  exact ⟨hdeg_eq, hno_two, hcomp_pt, hex_k⟩

/-- Every Hamiltonian simple graph on `2 * m + 1` vertices (`3 ≤ m`) with `∀ x, m ≤ G.degree x`
contains a `(2 * m)`-cycle (`cycleGraph (2 * m) ⊑ G`). -/
private lemma cycleGraph_two_mul_isContained_of_isHamiltonian_odd {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 3 ≤ m)
    (hcard : Fintype.card V = 2 * m + 1) (hdeg : ∀ x : V, m ≤ G.degree x)
    (hham : G.IsHamiltonian) : cycleGraph (2 * m) ⊑ G := by
  by_contra hfree
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  obtain ⟨v0, hv0⟩ := exists_fin_equiv_of_isHamiltonian_of_card (by omega) hcard hham
  obtain ⟨_, _, _, k, hk0, hk1⟩ := ham_cycle_chord_props_of_free_two_mul hm hdeg hfree v0 hv0
  let v : Fin (2 * m + 1) ≃ V := (Equiv.addLeft k).trans v0
  have hv : ∀ i : Fin (2 * m + 1), G.Adj (v i) (v (i + 1)) := fun i ↦ by
    change G.Adj (v0 (k + i)) (v0 (k + (i + 1))); rw [← add_assoc]; exact hv0 (k + i)
  have hv03 : G.Adj (v 0) (v (cycOff m 3)) := by
    change G.Adj (v0 (k + 0)) (v0 (k + cycOff m 3)); rwa [add_zero]
  let o1 := cycOff m 1
  let o2 := cycOff m 2
  let o3 := cycOff m 3
  let o4 := cycOff m 4
  have h14 : G.Adj (v o1) (v o4) := by
    change G.Adj (v0 (k + cycOff m 1)) (v0 (k + cycOff m 4))
    rwa [show (4 : ℕ) = 1 + 3 from rfl, cycOff_add, ← add_assoc, cycOff_one (by omega)]
  have hsucc : ∀ a : ℕ, cycOff m a + 1 = cycOff m (a + 1) := fun a ↦ by
    rw [← cycOff_one (by omega), ← cycOff_add]
  let v' : Fin (2 * m + 1) ≃ V := (Equiv.swap o1 o3).trans v
  have hv' : ∀ i : Fin (2 * m + 1), G.Adj (v' i) (v' (i + 1)) := fun i ↦ by
    change G.Adj (v (Equiv.swap o1 o3 i)) (v (Equiv.swap o1 o3 (i + 1)))
    by_cases hi0 : i = 0
    · subst hi0
      rw [← cycOff_zero m, Equiv.swap_apply_of_ne_of_ne
        (cycOff_ne (by omega) (by omega) (by omega)) (cycOff_ne (by omega) (by omega) (by omega)),
        cycOff_zero, zero_add, ← cycOff_one (by omega), Equiv.swap_apply_left]
      exact hv03
    · by_cases hi1 : i = o1
      · subst hi1
        rw [Equiv.swap_apply_left, hsucc 1, Equiv.swap_apply_of_ne_of_ne
          (cycOff_ne (by omega) (by omega) (by omega)) (cycOff_ne (by omega) (by omega) (by omega))]
        have h := hv o2; rw [hsucc 2] at h; exact h.symm
      · by_cases hi2 : i = o2
        · subst hi2
          rw [Equiv.swap_apply_of_ne_of_ne (cycOff_ne (by omega) (by omega) (by omega))
            (cycOff_ne (by omega) (by omega) (by omega)), hsucc 2, Equiv.swap_apply_right]
          have h := hv o1; rw [hsucc 1] at h; exact h.symm
        · by_cases hi3 : i = o3
          · subst hi3
            rw [Equiv.swap_apply_right, hsucc 3, Equiv.swap_apply_of_ne_of_ne
              (cycOff_ne (by omega) (by omega) (by omega))
              (cycOff_ne (by omega) (by omega) (by omega))]
            exact h14
          · have hi1_s : i + 1 ≠ o1 := fun h ↦ hi0 <| add_right_cancel (b := 1) <| by
              rw [h, ← cycOff_one (by omega), zero_add]
            have hi3_s : i + 1 ≠ o3 := fun h ↦ hi2 <| add_right_cancel (b := 1) <| by
              rw [h, hsucc 2]
            rw [Equiv.swap_apply_of_ne_of_ne hi1 hi3, Equiv.swap_apply_of_ne_of_ne hi1_s hi3_s]
            exact hv i
  obtain ⟨hdeg_v, hno2_v, hcomp_v, _⟩ := ham_cycle_chord_props_of_free_two_mul hm hdeg hfree v hv
  obtain ⟨_, _, hcomp_v', _⟩ := ham_cycle_chord_props_of_free_two_mul hm hdeg hfree v' hv'
  let f1 : ℕ → ℕ := fun d ↦ if G.Adj (v o1) (v (cycOff m d)) then 1 else 0
  let f3 : ℕ → ℕ := fun d ↦ if G.Adj (v o3) (v (cycOff m d)) then 1 else 0
  have htail_pair : ∀ s < m - 2,
      (f1 (2 * s + 5) + f3 (2 * s + 5)) + (f1 (2 * s + 5 + 1) + f3 (2 * s + 5 + 1)) = 2 :=
    fun s hs ↦ by
      set r := m - 3 - s
      let t := cycOff m (2 * s + 5)
      have ht1 : t + 1 = cycOff m (2 * s + 6) := hsucc (2 * s + 5)
      have htr : t + cycOff m (2 * r + 3) = o1 := by
        dsimp only [t, o1]
        rw [← cycOff_add, show (2 * s + 5) + (2 * r + 3) = (2 * m + 1) + 1 by omega,
          cycOff_add, cycOff_self, zero_add]
      have ht1r : (t + 1) + cycOff m (2 * r + 4) = o3 := by
        rw [ht1]; dsimp only [o3]
        rw [← cycOff_add, show (2 * s + 6) + (2 * r + 4) = (2 * m + 1) + 3 by omega,
          cycOff_add, cycOff_self, zero_add]
      have eq1 := hcomp_v r (by omega) t
      have eq2 := hcomp_v' r (by omega) t
      rw [htr, ht1r] at eq1 eq2
      have hv't : v' t = v t := by
        change v (Equiv.swap o1 o3 t) = v t
        rw [Equiv.swap_apply_of_ne_of_ne (cycOff_ne (by omega) (by omega) (by omega))
          (cycOff_ne (by omega) (by omega) (by omega))]
      have hv't1 : v' (t + 1) = v (t + 1) := by
        change v (Equiv.swap o1 o3 (t + 1)) = v (t + 1)
        rw [ht1, Equiv.swap_apply_of_ne_of_ne (cycOff_ne (by omega) (by omega) (by omega))
          (cycOff_ne (by omega) (by omega) (by omega))]
      have hv'1 : v' o1 = v o3 := congrArg v (Equiv.swap_apply_left o1 o3)
      have hv'3 : v' o3 = v o1 := congrArg v (Equiv.swap_apply_right o1 o3)
      rw [hv't, hv't1, hv'1, hv'3] at eq2
      rw [ht1] at eq1 eq2
      rw [show 2 * s + 5 + 1 = 2 * s + 6 by omega]
      dsimp only [f1, f3, t] at eq1 eq2 ⊢
      simp only [G.adj_comm (v o1), G.adj_comm (v o3)]
      omega
  have htail : ∀ k ≤ m - 2, ∑ d ∈ Ico 5 (2 * k + 5), (f1 d + f3 d) = 2 * k := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hico : Ico 5 (2 * (k + 1) + 5) =
          insert (2 * k + 5) (insert (2 * k + 5 + 1) (Ico 5 (2 * k + 5))) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hico, sum_insert (by simp only [mem_insert, mem_Ico]; omega),
        sum_insert (by simp only [mem_Ico]; omega), ih (by omega)]
      have hp := htail_pair k (by omega)
      omega
  have hhead : ∑ d ∈ range 5, (f1 d + f3 d) = 6 := by
    have hr5 : range 5 = {0, 1, 2, 3, 4} := by decide
    have h10 : G.Adj (v o1) (v (cycOff m 0)) := by
      rw [cycOff_zero]; have h := hv 0; rw [zero_add, ← cycOff_one (by omega)] at h; exact h.symm
    have h30 : G.Adj (v o3) (v (cycOff m 0)) := by rw [cycOff_zero]; exact hv03.symm
    have h12 : G.Adj (v o1) (v o2) := by have h := hv o1; rwa [hsucc 1] at h
    have h32 : G.Adj (v o3) (v o2) := by have h := hv o2; rw [hsucc 2] at h; exact h.symm
    have h34 : G.Adj (v o3) (v o4) := by have h := hv o3; rwa [hsucc 3] at h
    have hn13 : ¬ G.Adj (v o1) (v o3) := by
      have : o3 = o1 + cycOff m 2 := by dsimp only [o1, o3]; rw [← cycOff_add]
      rw [this]; exact hno2_v o1
    have hn31 : ¬ G.Adj (v o3) (v o1) := fun h ↦ hn13 h.symm
    rw [hr5]
    simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3, 4} : Finset ℕ)),
      sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), sum_singleton,
      f1, f3, h10, h30, G.irrefl, hn13, hn31, h12, h32, h14, h34,
      show cycOff m 1 = o1 from rfl, show cycOff m 2 = o2 from rfl,
      show cycOff m 3 = o3 from rfl, show cycOff m 4 = o4 from rfl, ↓reduceIte]
    rfl
  have hdeg_add : G.degree (v o1) + G.degree (v o3) = 2 * m + 2 := by
    have hrot : ∀ x : Fin (2 * m + 1),
        (∑ d ∈ range (2 * m + 1), if G.Adj (v x) (v (x + cycOff m d)) then 1 else 0) =
          ∑ d ∈ range (2 * m + 1), if G.Adj (v x) (v (cycOff m d)) then 1 else 0 := fun x ↦ by
      have h1 : ∀ y : Fin (2 * m + 1),
          (∑ d ∈ range (2 * m + 1), if G.Adj (v x) (v (y + cycOff m d)) then 1 else 0) =
            ∑ j : Fin (2 * m + 1), if G.Adj (v x) (v (y + j)) then 1 else 0 := fun y ↦
        sum_bij (fun d hd ↦ ⟨d, mem_range.mp hd⟩) (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ Fin.mk.inj h) (fun j _ ↦ ⟨j.val, mem_range.mpr j.isLt, rfl⟩)
          fun d hd ↦ by
            rw [show cycOff m d = ⟨d, mem_range.mp hd⟩ from
              Fin.ext (Nat.mod_eq_of_lt (mem_range.mp hd))]
      have h0 := h1 0; simp only [zero_add] at h0
      rw [h1 x, h0, ← Equiv.sum_comp (Equiv.addLeft x) fun j ↦ if G.Adj (v x) (v j) then 1 else 0]
      rfl
    rw [degree_eq_sum_range_cycOff v o1, degree_eq_sum_range_cycOff v o3,
      hrot o1, hrot o3, ← sum_add_distrib]
    change ∑ d ∈ range (2 * m + 1), (f1 d + f3 d) = 2 * m + 2
    rw [← sum_range_add_sum_Ico _ (by omega : 5 ≤ 2 * m + 1), hhead,
      show 2 * m + 1 = 2 * (m - 2) + 5 by omega, htail (m - 2) le_rfl]
    omega
  have hd1 := hdeg_v o1; have hd3 := hdeg_v o3
  omega

/-- Every Hamiltonian simple graph on `2 * m + 1` vertices (`3 ≤ m`) with `∀ x, m ≤ G.degree x`
is pancyclic. -/
private lemma isPancyclic_of_isHamiltonian_odd_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 3 ≤ m)
    (hcard : Fintype.card V = 2 * m + 1) (hdeg : ∀ x : V, m ≤ G.degree x)
    (hham : G.IsHamiltonian) : IsPancyclic G := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hC3 := cycleGraph_three_isContained_of_isHamiltonian_odd hm hcard hdeg hham
  have hC2m := cycleGraph_two_mul_isContained_of_isHamiltonian_odd hm hcard hdeg hham
  obtain ⟨u, hucyc⟩ := exists_fin_embedding_of_cycleGraph_isContained (by omega) hC2m
  have hcompl : (univ \ univ.map u).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_map, card_fin, hcard]; omega
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp hcompl
  have hx_not : x ∉ univ.map u := (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).2
  have hx_out : ∀ i : Fin (2 * m), u i ≠ x := fun i hux ↦
    hx_not (hux ▸ mem_map_of_mem u (mem_univ i))
  have hno_indep : ¬ ∃ I : Finset V, I.card = m + 1 ∧ G.IsIndepSet (I : Set V) :=
    fun ⟨_, hc, hi⟩ ↦ not_isHamiltonian_of_isIndepSet_half (by omega) hcard hc hi hham
  refine ⟨by omega, fun ℓ h3 hℓ ↦ ?_⟩
  rw [hcard] at hℓ
  by_cases hℓ3 : ℓ = 3
  · exact hℓ3 ▸ hC3
  · by_cases hℓ_le : ℓ ≤ 2 * m - 1
    · exact cycleGraph_isContained_of_two_mul_cycle_and_external_half hm hcard hdeg hno_indep
        u hucyc x hx_out (by omega) hℓ_le
    · rcases (by omega : ℓ = 2 * m ∨ ℓ = 2 * m + 1) with rfl | rfl
      · exact hC2m
      · rw [← hcard]; exact (isHamiltonian_iff_cycleGraph_isContained (by omega)).mp hham

end HamiltonianOddCase

/-! ### 5. Sharp minimum-degree pancyclicity classification -/

section MainClassification

/-- **Sharp minimum-degree pancyclicity classification**: every finite simple graph `G` on `V` with
`3 ≤ Fintype.card V` and `∀ v, Fintype.card V / 2 ≤ G.degree v` (`δ(G) ≥ ⌊n / 2⌋`) satisfies one
of:
1. `IsPancyclic G`,
2. `Even (Fintype.card V)` and
   `Nonempty (G ≃g completeBipartiteGraph (Fin (Fintype.card V / 2)) (Fin (Fintype.card V / 2)))`,
3. `Odd (Fintype.card V)` and
   `Nonempty (G ≃g twoCliquesSharingVertex (Fintype.card V / 2) (Fintype.card V / 2))`
   (i.e. $K_{(n + 1) / 2} \cdot K_{(n + 1) / 2}$, since `twoCliquesSharingVertex m m` joins two
   `(m + 1)`-cliques on `Fin (m + m + 1)`),
4. `∃ I : Finset V, I.card = (Fintype.card V + 1) / 2 ∧ G.IsIndepSet (I : Set V)`, or
5. `Fintype.card V = 5` and `Nonempty (G ≃g cycleGraph 5)`. -/
theorem isPancyclic_or_exceptional_of_minDegree_ge_half {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, Fintype.card V / 2 ≤ G.degree v) :
    IsPancyclic G ∨
      (Even (Fintype.card V) ∧
        Nonempty (G ≃g completeBipartiteGraph
          (Fin (Fintype.card V / 2)) (Fin (Fintype.card V / 2)))) ∨
      (Odd (Fintype.card V) ∧
        Nonempty (G ≃g twoCliquesSharingVertex (Fintype.card V / 2) (Fintype.card V / 2))) ∨
      (∃ I : Finset V, I.card = (Fintype.card V + 1) / 2 ∧ G.IsIndepSet (I : Set V)) ∨
      (Fintype.card V = 5 ∧ Nonempty (G ≃g cycleGraph 5)) := by
  classical
  rcases Nat.even_or_odd' (Fintype.card V) with ⟨m, hcard | hcard⟩
  · have hm_div : Fintype.card V / 2 = m := by omega
    have hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v := fun v ↦ by
      have := hdeg v; omega
    have hham : G.IsHamiltonian := isHamiltonian_of_dirac hn hdirac
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hlow : Fintype.card V * m ≤ ∑ v : V, G.degree v := by
      calc Fintype.card V * m = ∑ _v : V, m := by simp
        _ ≤ ∑ v : V, G.degree v := sum_le_sum fun v _ ↦ by have := hdeg v; omega
    have he : (Fintype.card V) ^ 2 ≤ 4 * G.edgeFinset.card := by
      have hsq : (Fintype.card V) ^ 2 = 2 * (Fintype.card V * m) := by rw [hcard]; ring
      omega
    rcases isPancyclic_or_iso_completeBipartite_of_isHamiltonian_card_edges hn hham he with
      hpan | hbip
    · exact .inl hpan
    · exact .inr (.inl hbip)
  · have hm1 : 1 ≤ m := by omega
    have hm_div : Fintype.card V / 2 = m := by omega
    have hm1_div : (Fintype.card V + 1) / 2 = m + 1 := by omega
    have hodd : Odd (Fintype.card V) := ⟨m, hcard⟩
    have hdeg_m : ∀ v : V, m ≤ G.degree v := fun v ↦ hm_div ▸ hdeg v
    by_cases hham : G.IsHamiltonian
    · by_cases hm_eq1 : m = 1
      · refine .inl ⟨hn, fun ℓ h3 hℓ ↦ ?_⟩
        have hℓ3 : ℓ = Fintype.card V := by omega
        rw [hℓ3]; exact (isHamiltonian_iff_cycleGraph_isContained hn).mp hham
      · by_cases hm_eq2 : m = 2
        · have hc5 : Fintype.card V = 5 := by omega
          rcases isPancyclic_or_iso_cycleGraph_five_of_isHamiltonian_fin5 hc5 hham with
            hpan | hc5_iso
          · exact .inl hpan
          · exact .inr (.inr (.inr (.inr ⟨hc5, hc5_iso⟩)))
        · exact .inl (isPancyclic_of_isHamiltonian_odd_ge_three (by omega) hcard hdeg_m hham)
    · rcases iso_twoCliquesSharingVertex_or_exists_isIndepSet_of_not_isHamiltonian
        hm1 hcard hdeg_m hham with hiso | hind
      · rw [← hm_div] at hiso
        exact .inr (.inr (.inl ⟨hodd, hiso⟩))
      · rw [← hm1_div] at hind
        exact .inr (.inr (.inr (.inl hind)))

/-- Split-graph formulation of
`PaperLib.SimpleGraph.isPancyclic_or_exceptional_of_minDegree_ge_half` expressing the
large-independent-set alternative as isomorphism to a spanning subgraph of
`splitIndepCliqueGraph ((Fintype.card V + 1) / 2) (Fintype.card V / 2)`. -/
theorem isPancyclic_or_exceptional_split_of_minDegree_ge_half {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, Fintype.card V / 2 ≤ G.degree v) :
    IsPancyclic G ∨
      (Even (Fintype.card V) ∧
        Nonempty (G ≃g completeBipartiteGraph
          (Fin (Fintype.card V / 2)) (Fin (Fintype.card V / 2)))) ∨
      (Odd (Fintype.card V) ∧
        Nonempty (G ≃g twoCliquesSharingVertex (Fintype.card V / 2) (Fintype.card V / 2))) ∨
      (∃ H ≤ splitIndepCliqueGraph ((Fintype.card V + 1) / 2) (Fintype.card V / 2),
        Nonempty (G ≃g H)) ∨
      (Fintype.card V = 5 ∧ Nonempty (G ≃g cycleGraph 5)) := by
  rw [← exists_isIndepSet_half_iff_exists_le_splitIndepCliqueGraph]
  exact isPancyclic_or_exceptional_of_minDegree_ge_half hn hdeg

end MainClassification

end PaperLib.SimpleGraph
