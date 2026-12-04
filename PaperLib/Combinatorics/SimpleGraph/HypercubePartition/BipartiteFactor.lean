module

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.Hall.BipartiteMatching
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# König's $1$-Factorization Theorem for Regular Finite Bipartite Graphs

This module proves König's $1$-factor theorem and $1$-factorization theorem for finite regular
bipartite simple graphs (`SimpleGraph V`).

Starting from a proper $2$-coloring `c : G.Coloring (Fin 2)` witnessing `G.IsBipartite`, the color
classes `U` and `W` partition `V` and satisfy `G.IsBipartiteWith (U : Set V) (W : Set V)`. When `G`
is `d`-regular with `1 ≤ d`, bipartite degree summation (`isBipartiteWith_sum_degrees_eq`) forces
`U.card = W.card`. The uniform degree-bounded Hall matching theorem
(`SimpleGraph.IsBipartiteWith.exists_isMatching_of_degree_le`) supplies a matching covering `U`,
which by injectivity and `U.card = W.card` covers `W` as well and therefore yields a perfect
matching and a `1`-factor involution `μ : V → V`. Iteratively deleting `1`-factors
`G \ hμ.toSimpleGraph` preserves bipartiteness and reduces the regularity degree by `1`, producing
both a pairwise disjoint family of `d` `1`-factor involutions and a `1`-factorization
`G.IsKFactorable 1 d`.

## Main results

- `PaperLib.SimpleGraph.IsBipartite.induce`: any induced subgraph `G.induce S` of a bipartite
  graph is bipartite.
- `PaperLib.SimpleGraph.IsOneFactor.sdiff_adj`,
  `PaperLib.SimpleGraph.IsOneFactor.neighborSet_sdiff`,
  `PaperLib.SimpleGraph.IsOneFactor.isBipartite_sdiff`,
  `PaperLib.SimpleGraph.IsOneFactor.degree_sdiff`,
  `PaperLib.SimpleGraph.IsOneFactor.isRegularOfDegree_sdiff`: edge-deletion API for removing a
  `1`-factor `μ` from `G` (`G \ hμ.toSimpleGraph`).
- `PaperLib.SimpleGraph.exists_isPerfectMatching_of_isBipartite_isRegularOfDegree`,
  `PaperLib.SimpleGraph.exists_isOneFactor_of_isBipartite_isRegularOfDegree`: König's $1$-factor
  theorem for finite `d`-regular bipartite graphs with `1 ≤ d`.
- `PaperLib.SimpleGraph.exists_pairwise_disjoint_isOneFactor_of_isBipartite_isRegularOfDegree`,
  `PaperLib.SimpleGraph.exists_isKFactorization_one_of_isBipartite_isRegularOfDegree`,
  `PaperLib.SimpleGraph.isKFactorable_one_of_isBipartite_isRegularOfDegree`,
  `PaperLib.SimpleGraph.isOneFactorable_of_isBipartite_isRegularOfDegree`,
  `PaperLib.SimpleGraph.exists_two_disjoint_isOneFactor_of_isBipartite_isRegularOfDegree`: König's
  $1$-factorization theorem as edge-disjoint `SimpleGraph` factors and as pairwise disjoint
  functional involutions.

## References

- P. Hall, *On representatives of subsets*, J. London Math. Soc. 10 (1935), 26–30,
  DOI: 10.1112/jlms/s1-10.37.26.
- D. G. Fon-Der-Flaass, *Perfect 2-colorings of a hypercube*, Siberian Math. J. 48 (2007), no. 4,
  740–745, DOI: 10.1007/s11202-007-0075-4.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer, Berlin,
  2017, DOI: 10.1007/978-3-662-53622-3.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, vol. 244,
  Springer, London, 2008, DOI: 10.1007/978-1-84628-970-5.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section BipartiteInduce

/-- Any induced subgraph of a bipartite simple graph is bipartite. -/
theorem IsBipartite.induce {V : Type*} {G : SimpleGraph V} (h : G.IsBipartite) (S : Set V) :
    (G.induce S).IsBipartite :=
  h.of_hom (Embedding.induce S).toHom

end BipartiteInduce

section OneFactorDelete

variable {V : Type*}

/-- Adjacency in `G \ hμ.toSimpleGraph` holds if and only if the vertices are adjacent in `G` and
not paired by `μ`. -/
theorem IsOneFactor.sdiff_adj {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ)
    (u v : V) : (G \ hμ.toSimpleGraph).Adj u v ↔ G.Adj u v ∧ μ u ≠ v := by
  rw [_root_.SimpleGraph.sdiff_adj, hμ.toSimpleGraph_adj]

/-- Deleting a `1`-factor `μ` removes `μ v` from the neighbor set of each vertex `v`. -/
theorem IsOneFactor.neighborSet_sdiff {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ)
    (v : V) : (G \ hμ.toSimpleGraph).neighborSet v = G.neighborSet v \ {μ v} := by
  rw [_root_.SimpleGraph.neighborSet_sdiff, hμ.neighborSet_toSimpleGraph]

/-- Deleting the edges of a `1`-factor from a bipartite graph preserves bipartiteness. -/
theorem IsOneFactor.isBipartite_sdiff {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ)
    (hbip : G.IsBipartite) : (G \ hμ.toSimpleGraph).IsBipartite :=
  hbip.mono_left sdiff_le

/-- Deleting a `1`-factor decreases the degree of every vertex by `1`. -/
theorem IsOneFactor.degree_sdiff {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ)
    (v : V) [Fintype (G.neighborSet v)] [Fintype ((G \ hμ.toSimpleGraph).neighborSet v)] :
    (G \ hμ.toSimpleGraph).degree v = G.degree v - 1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet, IsOneFactor.neighborSet_sdiff hμ,
    Set.ncard_sdiff_singleton_of_mem (hμ.adj v)]

/-- Deleting a `1`-factor from a `(d + 1)`-regular graph yields a `d`-regular graph. -/
theorem IsOneFactor.isRegularOfDegree_sdiff {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) [G.LocallyFinite] [(G \ hμ.toSimpleGraph).LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree (d + 1)) :
    (G \ hμ.toSimpleGraph).IsRegularOfDegree d := fun v ↦ by
  rw [IsOneFactor.degree_sdiff hμ v, hreg.degree_eq v, Nat.add_sub_cancel]

end OneFactorDelete

section KoenigFactorization

/-- Every finite `d`-regular bipartite simple graph with `1 ≤ d` admits a perfect matching. -/
theorem exists_isPerfectMatching_of_isBipartite_isRegularOfDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hbip : G.IsBipartite) (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨c⟩ := hbip
  let U : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let W : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have hcov : ∀ v : V, v ∈ U ∨ v ∈ W := fun v ↦ by
    have hv : (c v).val = 0 ∨ (c v).val = 1 := by omega
    rcases hv with h0 | h1
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Fin.ext h0⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Fin.ext h1⟩)
  have hdisj : Disjoint (U : Set V) (W : Set V) := by
    rw [Set.disjoint_left]
    intro v hvU hvW
    have h0 : c v = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hvU)).2
    have h1 : c v = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hvW)).2
    exact absurd (h0.symm.trans h1) (by decide)
  have hUW : G.IsBipartiteWith (U : Set V) (W : Set V) := by
    refine ⟨hdisj, fun {u v} huv ↦ ?_⟩
    have hne : c u ≠ c v := c.valid huv
    rcases hcov u with hu | hu <;> rcases hcov v with hv | hv
    · have h0u : c u = 0 := (Finset.mem_filter.mp hu).2
      have h0v : c v = 0 := (Finset.mem_filter.mp hv).2
      exact absurd (h0u.trans h0v.symm) hne
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · have h1u : c u = 1 := (Finset.mem_filter.mp hu).2
      have h1v : c v = 1 := (Finset.mem_filter.mp hv).2
      exact absurd (h1u.trans h1v.symm) hne
  have hcard : U.card = W.card := by
    have hsum := isBipartiteWith_sum_degrees_eq hUW
    have hsumU : ∑ u ∈ U, G.degree u = U.card * d := by
      calc
        ∑ u ∈ U, G.degree u = ∑ _ ∈ U, d := Finset.sum_congr rfl fun u _ ↦ hreg.degree_eq u
        _ = U.card * d := by simp
    have hsumW : ∑ w ∈ W, G.degree w = W.card * d := by
      calc
        ∑ w ∈ W, G.degree w = ∑ _ ∈ W, d := Finset.sum_congr rfl fun w _ ↦ hreg.degree_eq w
        _ = W.card * d := by simp
    rw [hsumU, hsumW] at hsum
    exact Nat.eq_of_mul_eq_mul_right hd hsum
  obtain ⟨M, hM, hUsub⟩ := hUW.exists_isMatching_of_degree_le hd
    (fun u _ ↦ (hreg.degree_eq u).ge) (fun w _ ↦ (hreg.degree_eq w).le)
  have hpartner : ∀ u ∈ U, ∃ w ∈ W, M.Adj u w := fun u hu ↦ by
    obtain ⟨w, hw, -⟩ := hM (hUsub hu)
    exact ⟨w, hUW.mem_of_mem_adj hu (M.adj_sub hw), hw⟩
  let f : U → W := fun u ↦ ⟨(hpartner u.1 u.2).choose, (hpartner u.1 u.2).choose_spec.1⟩
  have hf_inj : Function.Injective f := fun u₁ u₂ heq ↦ by
    have h1 : M.Adj u₁.1 (f u₁).1 := (hpartner u₁.1 u₁.2).choose_spec.2
    have h2 : M.Adj u₂.1 (f u₂).1 := (hpartner u₂.1 u₂.2).choose_spec.2
    have hval : (f u₁).1 = (f u₂).1 := congrArg Subtype.val heq
    exact Subtype.ext (hM.eq_of_adj_right h1 (hval ▸ h2))
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩
  refine ⟨M, hM, fun v ↦ ?_⟩
  rcases hcov v with hvU | hvW
  · exact hUsub hvU
  · obtain ⟨u, hu⟩ := hf_bij.2 ⟨v, hvW⟩
    have hadj : M.Adj u.1 (f u).1 := (hpartner u.1 u.2).choose_spec.2
    have hv_eq : (f u).1 = v := congrArg Subtype.val hu
    exact M.edge_vert (hv_eq ▸ hadj.symm)

/-- **König's $1$-factor theorem**: every finite `d`-regular bipartite simple graph with `1 ≤ d`
admits a `1`-factor involution `μ : V → V`. -/
theorem exists_isOneFactor_of_isBipartite_isRegularOfDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hbip : G.IsBipartite) (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    ∃ μ : V → V, G.IsOneFactor μ :=
  exists_isOneFactor_iff_exists_isPerfectMatching.mpr
    (exists_isPerfectMatching_of_isBipartite_isRegularOfDegree hbip hreg hd)

private theorem exists_pairwise_disjoint_isOneFactor_aux {V : Type*} [Fintype V] :
    ∀ (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → G.IsRegularOfDegree d →
      ∃ μ : Fin d → (V → V),
        (∀ i, G.IsOneFactor (μ i)) ∧ Pairwise (fun i j ↦ ∀ v, μ i v ≠ μ j v)
  | 0, _, _, _, _ =>
    ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | d + 1, G, _, hbip, hreg => by
    obtain ⟨μ₀, hμ₀⟩ :=
      exists_isOneFactor_of_isBipartite_isRegularOfDegree hbip hreg (Nat.succ_pos d)
    classical
    have hbip' : (G \ hμ₀.toSimpleGraph).IsBipartite := IsOneFactor.isBipartite_sdiff hμ₀ hbip
    have hreg' : (G \ hμ₀.toSimpleGraph).IsRegularOfDegree d :=
      IsOneFactor.isRegularOfDegree_sdiff hμ₀ hreg
    obtain ⟨μ', hμ', hdisj'⟩ :=
      exists_pairwise_disjoint_isOneFactor_aux d (G \ hμ₀.toSimpleGraph) hbip' hreg'
    refine ⟨Fin.cons μ₀ μ', ?_, ?_⟩
    · exact Fin.forall_fin_succ.mpr ⟨hμ₀, fun i ↦ (hμ' i).mono_graph sdiff_le⟩
    · intro i j hij v
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j =>
          have hadj : (G \ hμ₀.toSimpleGraph).Adj v (μ' j v) := (hμ' j).adj v
          exact ((IsOneFactor.sdiff_adj hμ₀ v (μ' j v)).mp hadj).2
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          have hadj : (G \ hμ₀.toSimpleGraph).Adj v (μ' i v) := (hμ' i).adj v
          exact ((IsOneFactor.sdiff_adj hμ₀ v (μ' i v)).mp hadj).2.symm
        | succ j =>
          exact hdisj' (fun h ↦ hij (congrArg Fin.succ h)) v

/-- **König's $1$-factorization theorem** (functional involution form): every finite `d`-regular
bipartite simple graph admits a family `μ : Fin d → (V → V)` of `d` `1`-factors whose partner
involutions are pointwise distinct at every vertex. -/
theorem exists_pairwise_disjoint_isOneFactor_of_isBipartite_isRegularOfDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hbip : G.IsBipartite) (hreg : G.IsRegularOfDegree d) :
    ∃ μ : Fin d → (V → V),
      (∀ i, G.IsOneFactor (μ i)) ∧ Pairwise (fun i j ↦ ∀ v, μ i v ≠ μ j v) :=
  exists_pairwise_disjoint_isOneFactor_aux d G hbip hreg

/-- **König's $1$-factorization theorem**: every finite `d`-regular bipartite simple graph admits
a `1`-factorization into `d` edge-disjoint `1`-factors. -/
theorem exists_isKFactorization_one_of_isBipartite_isRegularOfDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hbip : G.IsBipartite) (hreg : G.IsRegularOfDegree d) :
    ∃ H : Fin d → SimpleGraph V, G.IsKFactorization 1 H := by
  obtain ⟨μ, hμ, hdisj⟩ :=
    exists_pairwise_disjoint_isOneFactor_of_isBipartite_isRegularOfDegree hbip hreg
  refine ⟨fun i ↦ (hμ i).toSimpleGraph, ?_⟩
  rw [isKFactorization_iff]
  refine ⟨fun i ↦ (hμ i).isKFactor_toSimpleGraph, ?_, ?_⟩
  · intro i j hij
    rw [disjoint_left]
    intro u v hiu hjv
    rw [(hμ i).toSimpleGraph_adj] at hiu
    rw [(hμ j).toSimpleGraph_adj] at hjv
    exact hdisj hij u (hiu.trans hjv.symm)
  · refine le_antisymm (iSup_le fun i ↦ (hμ i).isKFactor_toSimpleGraph.le) fun u v huv ↦ ?_
    rw [iSup_adj]
    let f : Fin d → G.neighborFinset u :=
      fun i ↦ ⟨μ i u, (G.mem_neighborFinset u _).mpr ((hμ i).adj u)⟩
    have hf_inj : Function.Injective f := fun i j heq ↦ by
      by_contra hne
      exact hdisj hne u (congrArg Subtype.val heq)
    have hcard : Fintype.card (Fin d) = Fintype.card (G.neighborFinset u) := by
      rw [Fintype.card_fin, Fintype.card_coe, G.card_neighborFinset_eq_degree, hreg.degree_eq u]
    have hf_surj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩).2
    obtain ⟨i, hi⟩ := hf_surj ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    exact ⟨i, ((hμ i).toSimpleGraph_adj u v).mpr (congrArg Subtype.val hi)⟩

/-- Every finite `d`-regular bipartite simple graph is `(1, d)`-factorable. -/
theorem isKFactorable_one_of_isBipartite_isRegularOfDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hbip : G.IsBipartite) (hreg : G.IsRegularOfDegree d) :
    G.IsKFactorable 1 d :=
  isKFactorable_iff.mpr
    (exists_isKFactorization_one_of_isBipartite_isRegularOfDegree hbip hreg)

/-- Every finite regular bipartite simple graph is `1`-factorable. -/
theorem isOneFactorable_of_isBipartite_isRegularOfDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hbip : G.IsBipartite) (hreg : G.IsRegularOfDegree d) :
    G.IsOneFactorable :=
  isOneFactorable_iff.mpr ⟨d, isKFactorable_one_of_isBipartite_isRegularOfDegree hbip hreg⟩

/-- Every finite `d`-regular bipartite simple graph with `2 ≤ d` admits two edge-disjoint
`1`-factors (matching every vertex to distinct neighbors). -/
theorem exists_two_disjoint_isOneFactor_of_isBipartite_isRegularOfDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hbip : G.IsBipartite) (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    ∃ μ₁ μ₂ : V → V, G.IsOneFactor μ₁ ∧ G.IsOneFactor μ₂ ∧ ∀ v, μ₁ v ≠ μ₂ v := by
  obtain ⟨μ, hμ, hdisj⟩ :=
    exists_pairwise_disjoint_isOneFactor_of_isBipartite_isRegularOfDegree hbip hreg
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  exact ⟨μ i₀, μ i₁, hμ i₀, hμ i₁, hdisj hne⟩

end KoenigFactorization

section Witnesses

/-- Positive witness on `Fin 4`: `cycleGraph 4` is a nontrivial `2`-regular bipartite graph, so it
is `(1, 2)`-factorable and admits two disjoint `1`-factors. -/
private theorem witness_cycleGraph_four :
    (cycleGraph 4).IsBipartite ∧ (cycleGraph 4).IsRegularOfDegree 2 ∧
      (cycleGraph 4).IsKFactorable 1 2 ∧
      ∃ μ₁ μ₂ : Fin 4 → Fin 4,
        (cycleGraph 4).IsOneFactor μ₁ ∧ (cycleGraph 4).IsOneFactor μ₂ ∧ ∀ v, μ₁ v ≠ μ₂ v := by
  have hbip : (cycleGraph 4).IsBipartite :=
    _root_.SimpleGraph.IsBipartite.cycleGraph_of_even (by decide)
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 1)
  exact ⟨hbip, hreg, isKFactorable_one_of_isBipartite_isRegularOfDegree hbip hreg,
    exists_two_disjoint_isOneFactor_of_isBipartite_isRegularOfDegree hbip hreg le_rfl⟩

/-- Induced-subgraph witness on `Fin 4`: inducing `cycleGraph 4` on `{0, 1}` yields a bipartite
`1`-regular graph, which therefore admits a `1`-factor. -/
private theorem witness_induce_cycleGraph_four :
    ((cycleGraph 4).induce (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).IsBipartite ∧
      ((cycleGraph 4).induce (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).IsRegularOfDegree 1 ∧
      ∃ μ : (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) →
          (({0, 1} : Finset (Fin 4)) : Set (Fin 4)),
        ((cycleGraph 4).induce (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).IsOneFactor μ := by
  let S : Finset (Fin 4) := {0, 1}
  have hbip : ((cycleGraph 4).induce (S : Set (Fin 4))).IsBipartite :=
    IsBipartite.induce (_root_.SimpleGraph.IsBipartite.cycleGraph_of_even (n := 4) (by decide))
      (S : Set (Fin 4))
  have hreg : ((cycleGraph 4).induce (S : Set (Fin 4))).IsRegularOfDegree 1 := by
    clear hbip
    dsimp only [S]
    intro ⟨v, hv⟩
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree,
      _root_.SimpleGraph.neighborFinset_eq_filter]
    have hv' : v = 0 ∨ v = 1 := by simpa using hv
    rcases hv' with rfl | rfl <;> decide +revert
  exact ⟨hbip, hreg, exists_isOneFactor_of_isBipartite_isRegularOfDegree hbip hreg le_rfl⟩

/-- Negative witness on `Fin 3`: `⊤` is `2`-regular (so `1 ≤ d` holds) yet admits neither a
`1`-factor nor a `(1, 2)`-factorization, showing that `G.IsBipartite` cannot be dropped. -/
private theorem witness_top_fin_three_not_isBipartite :
    (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite ∧
      (¬ ∃ μ : Fin 3 → Fin 3, (⊤ : SimpleGraph (Fin 3)).IsOneFactor μ) ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsKFactorable 1 2 := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa using (IsRegularOfDegree.top (V := Fin 3))
  have hnotbip : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
    intro hbip
    rw [← chromaticNumber_le_two_iff_isBipartite, chromaticNumber_top, Fintype.card_fin] at hbip
    exact absurd hbip (by decide)
  have hodd : ¬ Even (Fintype.card (Fin 3)) := by decide
  refine ⟨hreg, hnotbip, fun ⟨_, hμ⟩ ↦ hodd (even_card_of_isOneFactor hμ),
    fun hfac ↦ hodd (hfac.even_card_of_pos (by decide))⟩

/-- Negative boundary witness on `Fin 2`: `⊥` is bipartite and `0`-regular yet admits no
`1`-factor (while still admitting the empty `(1, 0)`-factorization), showing that `1 ≤ d` is
necessary for `PaperLib.SimpleGraph.exists_isOneFactor_of_isBipartite_isRegularOfDegree`. -/
private theorem witness_bot_fin_two_zero_regular :
    (⊥ : SimpleGraph (Fin 2)).IsBipartite ∧
      (⊥ : SimpleGraph (Fin 2)).IsRegularOfDegree 0 ∧
      (¬ ∃ μ : Fin 2 → Fin 2, (⊥ : SimpleGraph (Fin 2)).IsOneFactor μ) ∧
      (⊥ : SimpleGraph (Fin 2)).IsKFactorable 1 0 := by
  have hbip : (⊥ : SimpleGraph (Fin 2)).IsBipartite := _root_.SimpleGraph.IsBipartite.bot (Fin 2)
  have hreg : (⊥ : SimpleGraph (Fin 2)).IsRegularOfDegree 0 := IsRegularOfDegree.bot
  refine ⟨hbip, hreg, fun ⟨_, hμ⟩ ↦ (hμ.adj 0),
    isKFactorable_one_of_isBipartite_isRegularOfDegree hbip hreg⟩

end Witnesses

end PaperLib.SimpleGraph
