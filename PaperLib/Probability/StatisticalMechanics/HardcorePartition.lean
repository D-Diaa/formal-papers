/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Probability.Distributions.HardCore
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-!
# Multivariate Complex Hardcore Partition Function and Bipartite Rook Graphs

This module defines the multivariate complex-fugacity hardcore partition function (independence
polynomial) of a finite simple graph and develops its connection to matchings of complete
bipartite graphs via the bipartite rook graph.

For a finite simple graph $G = (V, E)$ and a complex vertex-fugacity assignment
$\lambda : V \to \mathbb{C}$, the multivariate hardcore partition function is
$$Z_G(\lambda) = \sum_{I \in \mathcal{I}(G)} \prod_{v \in I} \lambda_v,$$
where $\mathcal{I}(G)$ denotes the family of independent subsets of $V$. When $\lambda$ is
constant and equal to a nonnegative real activity $a \in \mathbb{R}_{\ge 0}$, this specializes to
the normalizing constant `SimpleGraph.hardCorePartition` of the hard-core probability distribution.

The bipartite rook graph on $\alpha \times \beta$ connects distinct pairs sharing either their
first or second coordinate. It is canonically isomorphic to the line graph of the complete
bipartite graph $K_{\alpha,\beta}$; consequently, its independent sets correspond bijectively to
the matchings of $K_{\alpha,\beta}$, and its multivariate hardcore partition function equals the
multivariate matching polynomial of $K_{\alpha,\beta}$.

## Main declarations

* `SimpleGraph.hardcorePartitionFn`: multivariate complex hardcore partition function
  $Z_G(\lambda) = \sum_{I \in \mathcal{I}(G)} \prod_{v \in I} \lambda_v$.
* `SimpleGraph.hardcorePartitionFn_zero`, `SimpleGraph.hardcorePartitionFn_bot`,
  `SimpleGraph.hardcorePartitionFn_top`: evaluations at zero fugacity, empty graphs, and complete
  graphs.
* `SimpleGraph.hardcorePartitionFn_const_ofReal_eq_hardCorePartition`: compatibility with
  `SimpleGraph.hardCorePartition` for constant nonnegative real fugacity.
* `SimpleGraph.Iso.hardcorePartitionFn_eq`: invariance under graph isomorphism.
* `SimpleGraph.analyticOnNhd_hardcorePartitionFn_smul`: entire analyticity of
  $z \mapsto Z_G(z \cdot \lambda)$.
* `SimpleGraph.hardcorePartitionFn_eq_induce`, `SimpleGraph.hardcorePartitionFn_induce_compl`:
  reduction to induced subgraphs when fugacities vanish outside a subset.
* `SimpleGraph.bipartiteRookGraph`: the rook graph on $\alpha \times \beta$.
* `SimpleGraph.isoLineGraphCompleteBipartiteGraph`: canonical graph isomorphism
  $L(K_{\alpha,\beta}) \cong \mathrm{Rook}(\alpha, \beta)$.
* `SimpleGraph.indepFinsetsBipartiteRookEquivMatchingFinsets`: bijection between independent sets
  of the bipartite rook graph and matchings of $K_{\alpha,\beta}$.
* `SimpleGraph.hardcorePartitionFn_bipartiteRookGraph_eq_sum_matchingFinsets`: matching expansion
  of the multivariate hardcore partition function of the bipartite rook graph.
* `SimpleGraph.degree_bipartiteRookGraph`: uniform degree $|\alpha| + |\beta| - 2$.
-/

public section

open scoped NNReal

namespace SimpleGraph

/-! ### 1. Multivariate Complex Hardcore Partition Function -/

section HardcorePartitionFn

variable {V W : Type*}

/-- The multivariate complex-fugacity hardcore partition function of a finite simple graph `G`:
$$Z_G(\lambda) = \sum_{I \in \mathcal{I}(G)} \prod_{v \in I} \lambda_v.$$ -/
noncomputable def hardcorePartitionFn [Fintype V] (G : SimpleGraph V) (lam : V → ℂ) : ℂ :=
  ∑ I ∈ G.indepFinsets, ∏ v ∈ I, lam v

/-- Unfolding identity for `SimpleGraph.hardcorePartitionFn`. -/
theorem hardcorePartitionFn_def [Fintype V] (G : SimpleGraph V) (lam : V → ℂ) :
    G.hardcorePartitionFn lam = ∑ I ∈ G.indepFinsets, ∏ v ∈ I, lam v := by rfl

/-- At identically zero fugacity, only the empty independent set contributes, giving `1`. -/
@[simp]
theorem hardcorePartitionFn_zero [Fintype V] (G : SimpleGraph V) :
    G.hardcorePartitionFn 0 = 1 := by
  rw [hardcorePartitionFn_def, Finset.sum_eq_single (∅ : Finset V)]
  · simp
  · intro I _ hI
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    exact Finset.prod_eq_zero hv rfl
  · intro h
    exact (h G.empty_mem_indepFinsets).elim

/-- On the edgeless graph `⊥`, the multivariate hardcore partition function factors as
$\prod_{v \in V} (1 + \lambda_v)$. -/
theorem hardcorePartitionFn_bot [Fintype V] (lam : V → ℂ) :
    (⊥ : SimpleGraph V).hardcorePartitionFn lam = ∏ v : V, (1 + lam v) := by
  rw [hardcorePartitionFn_def]
  have hind : (⊥ : SimpleGraph V).indepFinsets = Finset.univ := by
    ext I
    simp [IsIndepSet, Set.Pairwise]
  have hpow : (Finset.univ : Finset V).powerset = Finset.univ := by
    ext I
    simp
  rw [hind, Finset.prod_one_add, hpow]

/-- On the complete graph `⊤`, the independent sets are `∅` and the singletons, so
$Z_{K_V}(\lambda) = 1 + \sum_{v \in V} \lambda_v$. -/
theorem hardcorePartitionFn_top [Fintype V] (lam : V → ℂ) :
    (⊤ : SimpleGraph V).hardcorePartitionFn lam = 1 + ∑ v : V, lam v := by
  classical
  rw [hardcorePartitionFn_def]
  have hind : (⊤ : SimpleGraph V).indepFinsets =
      insert ∅ (Finset.univ.image fun v : V ↦ ({v} : Finset V)) := by
    ext I
    simp only [mem_indepFinsets, isIndepSet_iff, Set.Pairwise, Finset.mem_coe, top_adj, ne_eq,
      Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hI
      rcases I.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨v, ?_⟩
        ext w
        simp only [Finset.mem_singleton]
        refine ⟨fun h ↦ h ▸ hv, fun hw ↦ ?_⟩
        by_contra hne
        exact hI hw hv hne hne
    · rintro (rfl | ⟨v, rfl⟩)
      · simp
      · intro x hx y hy hxy
        simp only [Finset.mem_singleton] at hx hy
        exact (hxy (hx.trans hy.symm)).elim
  rw [hind, Finset.sum_insert (by simp)]
  simp only [Finset.prod_empty]
  congr 1
  rw [Finset.sum_image (fun _ _ _ _ hab ↦ Finset.singleton_injective hab)]
  simp

/-- For constant nonnegative real fugacity `a`, `hardcorePartitionFn` agrees with the real-valued
hard-core normalizing constant `SimpleGraph.hardCorePartition`. -/
theorem hardcorePartitionFn_const_ofReal_eq_hardCorePartition [Fintype V] (G : SimpleGraph V)
    (a : ℝ≥0) :
    G.hardcorePartitionFn (fun _ ↦ ((a : ℝ) : ℂ)) =
      (((G.hardCorePartition a : ℝ≥0) : ℝ) : ℂ) := by
  classical
  rw [hardcorePartitionFn_def, hardCorePartition_def]
  push_cast
  rw [← Finset.sum_coe_sort G.indepFinsets]
  let e : G.indepFinsets ≃ {s : Finset V // G.IsIndepSet (s : Set V)} :=
    { toFun := fun I ↦ ⟨I.1, (G.mem_indepFinsets I.1).mp I.2⟩
      invFun := fun I ↦ ⟨I.1, (G.mem_indepFinsets I.1).mpr I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.sum_equiv e _ _ fun I ↦ by simp [e]

private lemma isIndepSet_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Finset V) :
    H.IsIndepSet ((I.map e.toEquiv.toEmbedding : Finset W) : Set W) ↔
      G.IsIndepSet (I : Set V) := by
  simp only [isIndepSet_iff, Set.Pairwise, Finset.mem_coe, Finset.mem_map,
    RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
  constructor
  · intro h x hx y hy hxy
    have hne : e x ≠ e y := fun heq ↦ hxy (e.injective heq)
    exact fun hadj ↦ h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne (e.map_rel_iff.mpr hadj)
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    exact h hx hy (fun hxy ↦ hne (congrArg e hxy)) (e.map_rel_iff.mp hadj)

/-- The multivariate hardcore partition function is invariant under graph isomorphisms. -/
theorem Iso.hardcorePartitionFn_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (lam : W → ℂ) :
    H.hardcorePartitionFn lam = G.hardcorePartitionFn (lam ∘ e) := by
  rw [hardcorePartitionFn_def, hardcorePartitionFn_def,
    ← Finset.sum_coe_sort H.indepFinsets, ← Finset.sum_coe_sort G.indepFinsets]
  let equiv : G.indepFinsets ≃ H.indepFinsets :=
    { toFun := fun I ↦ ⟨I.1.map e.toEquiv.toEmbedding,
        (H.mem_indepFinsets _).mpr ((isIndepSet_map_iff e I.1).mpr ((G.mem_indepFinsets _).mp I.2))⟩
      invFun := fun J ↦ ⟨J.1.map e.symm.toEquiv.toEmbedding,
        (G.mem_indepFinsets _).mpr
          ((isIndepSet_map_iff e.symm J.1).mpr ((H.mem_indepFinsets _).mp J.2))⟩
      left_inv := fun I ↦ Subtype.ext <| by
        dsimp only
        rw [Finset.map_map]
        ext x
        simp
      right_inv := fun J ↦ Subtype.ext <| by
        dsimp only
        rw [Finset.map_map]
        ext y
        simp }
  symm
  exact Fintype.sum_equiv equiv _ _ fun I ↦ by
    simp [equiv, Finset.prod_map]

private lemma analyticOnNhd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Set.univ) :
    AnalyticOnNhd ℂ (fun z ↦ ∏ i ∈ s, f i z) Set.univ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using (analyticOnNhd_const (𝕜 := ℂ) (v := (1 : ℂ)) (s := Set.univ))
  | insert a s ha ih =>
    have hprod : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z := by
      ext z
      exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticOnNhd_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Set.univ) :
    AnalyticOnNhd ℂ (fun z ↦ ∑ i ∈ s, f i z) Set.univ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using (analyticOnNhd_const (𝕜 := ℂ) (v := (0 : ℂ)) (s := Set.univ))
  | insert a s ha ih =>
    have hsum : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Scaling the vertex fugacity vector by a complex parameter `z` yields an entire function
`z ↦ G.hardcorePartitionFn (fun v ↦ z * lam v)`. -/
theorem analyticOnNhd_hardcorePartitionFn_smul [Fintype V] (G : SimpleGraph V) (lam : V → ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ G.hardcorePartitionFn (fun v ↦ z * lam v)) Set.univ := by
  simp_rw [hardcorePartitionFn_def]
  refine analyticOnNhd_finset_sum G.indepFinsets _ fun I _ ↦ ?_
  refine analyticOnNhd_finset_prod I _ fun v _ ↦ ?_
  exact analyticOnNhd_id.mul analyticOnNhd_const

/-- If the fugacity vector vanishes outside a vertex subset `S`, then the multivariate hardcore
partition function of `G` equals that of the induced subgraph on `S`. -/
theorem hardcorePartitionFn_eq_induce [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (lam : V → ℂ) (hlam : ∀ v, v ∉ S → lam v = 0) :
    G.hardcorePartitionFn lam =
      (G.induce (S : Set V)).hardcorePartitionFn (fun v ↦ lam v.1) := by
  classical
  rw [hardcorePartitionFn_def, hardcorePartitionFn_def]
  have hzero :
      ∑ I ∈ G.indepFinsets, ∏ v ∈ I, lam v =
        ∑ I ∈ G.indepFinsets.filter (· ⊆ S), ∏ v ∈ I, lam v := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    split_ifs with hsub
    · rfl
    · rw [Finset.not_subset] at hsub
      obtain ⟨v, hvI, hvS⟩ := hsub
      exact Finset.prod_eq_zero hvI (hlam v hvS)
  rw [hzero]
  symm
  refine Finset.sum_nbij (fun J ↦ J.map (Function.Embedding.subtype (· ∈ (S : Set V)))) ?_ ?_ ?_ ?_
  · intro J hJ
    rw [Finset.mem_filter, mem_indepFinsets]
    rw [mem_indepFinsets] at hJ
    refine ⟨?_, ?_⟩
    · rw [isIndepSet_iff] at hJ ⊢
      intro a ha b hb hne hadj
      simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype] at ha hb
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      exact hJ hx hy (fun h ↦ hne (congrArg Subtype.val h)) hadj
    · intro v hv
      simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hv
      rcases hv with ⟨x, _, rfl⟩
      exact x.2
  · intro J₁ _ J₂ _ h
    exact Finset.map_injective _ h
  · intro I hI
    rw [Finset.mem_coe, Finset.mem_filter, mem_indepFinsets] at hI
    let J : Finset (S : Set V) := I.subtype (· ∈ (S : Set V))
    refine ⟨J, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_indepFinsets, isIndepSet_iff]
      intro x hx y hy hxy hadj
      have hx' : x.1 ∈ I := (Finset.mem_subtype.mp (Finset.mem_coe.mp hx))
      have hy' : y.1 ∈ I := (Finset.mem_subtype.mp (Finset.mem_coe.mp hy))
      exact hI.1 hx' hy' (fun h ↦ hxy (Subtype.ext h)) hadj
    · ext v
      simp only [J, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hI.2 hv, hv⟩⟩
  · intro J _
    rw [Finset.prod_map]
    rfl

/-- Zeroing out the fugacity on a finset `S` reduces the hardcore partition function to the
induced subgraph on the complement `Sᶜ`. -/
theorem hardcorePartitionFn_induce_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (lam : V → ℂ) :
    G.hardcorePartitionFn (fun v ↦ if v ∈ S then 0 else lam v) =
      (G.induce ((Sᶜ : Finset V) : Set V)).hardcorePartitionFn (fun v ↦ lam v.1) := by
  rw [hardcorePartitionFn_eq_induce G Sᶜ _ (fun v hv ↦ by
    have hvS : v ∈ S := by simpa using hv
    simp [hvS])]
  rw [hardcorePartitionFn_def, hardcorePartitionFn_def]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  have hvS : v.1 ∉ S := Finset.mem_compl.mp v.2
  simp [hvS]

end HardcorePartitionFn

/-! ### 2. Bipartite Rook Graph and Line Graph of the Complete Bipartite Graph -/

section BipartiteRookGraph

variable {α β : Type*}

/-- The bipartite rook graph on `α × β`: two distinct pairs are adjacent when they share either
their first coordinate or their second coordinate. -/
def bipartiteRookGraph (α β : Type*) : SimpleGraph (α × β) where
  Adj a b := a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2)
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Unfolding identity for the adjacency relation of `SimpleGraph.bipartiteRookGraph`. -/
theorem bipartiteRookGraph_def (α β : Type*) :
    (bipartiteRookGraph α β).Adj = fun a b ↦ a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2) := by rfl

/-- Adjacency characterization for the bipartite rook graph. -/
@[simp]
theorem bipartiteRookGraph_adj (a b : α × β) :
    (bipartiteRookGraph α β).Adj a b ↔ a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2) := by rfl

/-- Decidability of adjacency in `SimpleGraph.bipartiteRookGraph`. -/
instance instDecidableRelBipartiteRookGraph [DecidableEq α] [DecidableEq β] :
    DecidableRel (bipartiteRookGraph α β).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2)))

private def edgePairOpt {α β : Type*} : Sym2 (α ⊕ β) → Option (α × β) :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl a, Sum.inr b => some (a, b)
    | Sum.inr b, Sum.inl a => some (a, b)
    | _, _ => none, by rintro (a | b) (c | d) <;> rfl⟩

private lemma edgePairOpt_isSome {e : (completeBipartiteGraph α β).edgeSet} :
    (edgePairOpt e.1).isSome := by
  rcases e with ⟨e, he⟩
  induction e with | h x y =>
  rcases x with a | b <;> rcases y with c | d <;> simp [edgePairOpt] at he ⊢

private lemma edge_eq_inl_inr_edgePairOpt (e : (completeBipartiteGraph α β).edgeSet) :
    e = ⟨s(Sum.inl ((edgePairOpt e.1).get edgePairOpt_isSome).1,
      Sum.inr ((edgePairOpt e.1).get edgePairOpt_isSome).2), by simp⟩ := by
  rcases e with ⟨e, he⟩
  induction e with | h x y =>
  rcases x with a | b <;> rcases y with c | d
  · simp at he
  · rfl
  · exact Subtype.ext (by simp [edgePairOpt, Sym2.eq_swap])
  · simp at he

private lemma rook_adj_iff_lineGraph_adj (p q : α × β) :
    (completeBipartiteGraph α β).lineGraph.Adj
        ⟨s(Sum.inl p.1, Sum.inr p.2), by simp⟩
        ⟨s(Sum.inl q.1, Sum.inr q.2), by simp⟩ ↔
      (bipartiteRookGraph α β).Adj p q := by
  rw [lineGraph_adj_iff_exists, bipartiteRookGraph_adj]
  have hne : (⟨s(Sum.inl p.1, Sum.inr p.2), by simp⟩ :
      (completeBipartiteGraph α β).edgeSet) ≠ ⟨s(Sum.inl q.1, Sum.inr q.2), by simp⟩ ↔
      p ≠ q := by
    simp only [ne_eq, Subtype.mk.injEq, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, and_false, or_false, Prod.ext_iff]
  have hinter : (∃ v, v ∈ s(Sum.inl p.1, Sum.inr p.2) ∧ v ∈ s(Sum.inl q.1, Sum.inr q.2)) ↔
      p.1 = q.1 ∨ p.2 = q.2 := by
    constructor
    · rintro ⟨v, hv1, hv2⟩
      simp only [Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨Sum.inl p.1, by simp, by simp [h]⟩
      · exact ⟨Sum.inr p.2, by simp, by simp [h]⟩
  exact and_congr hne hinter

/-- The line graph of the complete bipartite graph $K_{\alpha,\beta}$ is canonically isomorphic
to the bipartite rook graph on $\alpha \times \beta$. -/
def isoLineGraphCompleteBipartiteGraph (α β : Type*) :
    (completeBipartiteGraph α β).lineGraph ≃g bipartiteRookGraph α β where
  toFun e := (edgePairOpt e.1).get edgePairOpt_isSome
  invFun p := ⟨s(Sum.inl p.1, Sum.inr p.2), by simp⟩
  left_inv e := (edge_eq_inl_inr_edgePairOpt e).symm
  right_inv _ := rfl
  map_rel_iff' := by
    intro e₁ e₂
    conv_rhs => rw [edge_eq_inl_inr_edgePairOpt e₁, edge_eq_inl_inr_edgePairOpt e₂]
    exact (rook_adj_iff_lineGraph_adj _ _).symm

/-- Action of `isoLineGraphCompleteBipartiteGraph` on an edge `s(Sum.inl a, Sum.inr b)`. -/
@[simp]
theorem isoLineGraphCompleteBipartiteGraph_apply_inl_inr (a : α) (b : β)
    (h : s(Sum.inl a, Sum.inr b) ∈ (completeBipartiteGraph α β).edgeSet) :
    isoLineGraphCompleteBipartiteGraph α β ⟨s(Sum.inl a, Sum.inr b), h⟩ = (a, b) := by rfl

/-- Action of `isoLineGraphCompleteBipartiteGraph` on a swapped edge `s(Sum.inr b, Sum.inl a)`. -/
@[simp]
theorem isoLineGraphCompleteBipartiteGraph_apply_inr_inl (a : α) (b : β)
    (h : s(Sum.inr b, Sum.inl a) ∈ (completeBipartiteGraph α β).edgeSet) :
    isoLineGraphCompleteBipartiteGraph α β ⟨s(Sum.inr b, Sum.inl a), h⟩ = (a, b) := by rfl

/-- Action of the inverse isomorphism `(isoLineGraphCompleteBipartiteGraph α β).symm`. -/
@[simp]
theorem isoLineGraphCompleteBipartiteGraph_symm_apply (p : α × β) :
    (isoLineGraphCompleteBipartiteGraph α β).symm p =
      ⟨s(Sum.inl p.1, Sum.inr p.2), by simp⟩ := by rfl

/-- A set `S : Set (α × β)` is independent in `bipartiteRookGraph α β` if and only if distinct
pairs in `S` have both distinct first coordinates and distinct second coordinates. -/
theorem isIndepSet_bipartiteRookGraph_iff (S : Set (α × β)) :
    (bipartiteRookGraph α β).IsIndepSet S ↔ S.Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  simp only [isIndepSet_iff, Set.Pairwise, bipartiteRookGraph_adj]
  refine forall₅_congr fun p _ q _ hne ↦ ?_
  simp [hne, not_or]

private lemma bipartitePair_injective :
    Function.Injective (fun p : α × β ↦ s(Sum.inl p.1, Sum.inr p.2)) := by
  intro p q h
  simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h
  exact Prod.ext h.1 h.2

/-- Bijection between independent finsets of the bipartite rook graph `bipartiteRookGraph α β`
and matching finsets of the complete bipartite graph `completeBipartiteGraph α β`. -/
def indepFinsetsBipartiteRookEquivMatchingFinsets [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    (bipartiteRookGraph α β).indepFinsets ≃ (completeBipartiteGraph α β).matchingFinsets where
  toFun I := ⟨I.1.image fun p ↦ s(Sum.inl p.1, Sum.inr p.2), by
    rw [mem_matchingFinsets, isMatchingSet_iff]
    have hI := (isIndepSet_bipartiteRookGraph_iff (I.1 : Set (α × β))).mp
      ((bipartiteRookGraph α β).mem_indepFinsets I.1 |>.mp I.2)
    refine ⟨?_, ?_⟩
    · rintro e he
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨p, _, rfl⟩
      simp
    · rintro _ he₁ _ he₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ hne (congrArg (fun r ↦ s(Sum.inl r.1, Sum.inr r.2)) h)
      obtain ⟨h1, h2⟩ := hI (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) hpq
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
      · exact h1 h
      · exact h2 h⟩
  invFun M := ⟨Finset.univ.filter fun p : α × β ↦ s(Sum.inl p.1, Sum.inr p.2) ∈ M.1, by
    rw [mem_indepFinsets, isIndepSet_bipartiteRookGraph_iff]
    have hM := ((completeBipartiteGraph α β).mem_matchingFinsets M.1 |>.mp M.2).2
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hene : s(Sum.inl p.1, Sum.inr p.2) ≠ s(Sum.inl q.1, Sum.inr q.2) :=
      fun h ↦ hpq (bipartitePair_injective h)
    have hdisj := Set.disjoint_left.mp (hM hp hq hene)
    refine ⟨fun h1 ↦ hdisj (a := Sum.inl p.1) (by simp) (by simp [h1]),
      fun h2 ↦ hdisj (a := Sum.inr p.2) (by simp) (by simp [h2])⟩⟩
  left_inv I := Subtype.ext <| by
    ext p
    simp [bipartitePair_injective.eq_iff]
  right_inv M := Subtype.ext <| by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro he
      have hedge : e ∈ (completeBipartiteGraph α β).edgeSet :=
        ((completeBipartiteGraph α β).mem_matchingFinsets M.1 |>.mp M.2).1 he
      induction e with | h x y =>
      rcases x with a | b <;> rcases y with c | d
      · simp at hedge
      · exact ⟨(a, d), he, rfl⟩
      · exact ⟨(c, b), by rwa [Sym2.eq_swap] at he, Sym2.eq_swap⟩
      · simp at hedge

/-- Underlying finset of edges under `indepFinsetsBipartiteRookEquivMatchingFinsets`. -/
@[simp]
theorem indepFinsetsBipartiteRookEquivMatchingFinsets_apply_val [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (I : (bipartiteRookGraph α β).indepFinsets) :
    (indepFinsetsBipartiteRookEquivMatchingFinsets I : Finset (Sym2 (α ⊕ β))) =
      I.1.image fun p ↦ s(Sum.inl p.1, Sum.inr p.2) := by rfl

/-- Underlying finset of pairs under `indepFinsetsBipartiteRookEquivMatchingFinsets.symm`. -/
@[simp]
theorem indepFinsetsBipartiteRookEquivMatchingFinsets_symm_apply_val [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : (completeBipartiteGraph α β).matchingFinsets) :
    (indepFinsetsBipartiteRookEquivMatchingFinsets.symm M : Finset (α × β)) =
      Finset.univ.filter fun p : α × β ↦ s(Sum.inl p.1, Sum.inr p.2) ∈ M.1 := by rfl

/-- Extension of a bipartite edge-weight function `lam : α × β → ℂ` to unordered pairs
`Sym2 (α ⊕ β)`, assigning `lam (a, b)` to crossing pairs and `0` to same-side pairs. -/
def bipartiteEdgeWeight (lam : α × β → ℂ) : Sym2 (α ⊕ β) → ℂ :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl a, Sum.inr b => lam (a, b)
    | Sum.inr b, Sum.inl a => lam (a, b)
    | _, _ => 0, by rintro (a | b) (c | d) <;> rfl⟩

/-- Unfolding identity for `SimpleGraph.bipartiteEdgeWeight`. -/
theorem bipartiteEdgeWeight_def (lam : α × β → ℂ) :
    bipartiteEdgeWeight lam = Sym2.lift ⟨fun x y ↦ match x, y with
      | Sum.inl a, Sum.inr b => lam (a, b)
      | Sum.inr b, Sum.inl a => lam (a, b)
      | _, _ => 0, by rintro (a | b) (c | d) <;> rfl⟩ := by rfl

/-- Evaluation of `bipartiteEdgeWeight` on `s(Sum.inl a, Sum.inr b)`. -/
@[simp]
theorem bipartiteEdgeWeight_inl_inr (lam : α × β → ℂ) (a : α) (b : β) :
    bipartiteEdgeWeight lam s(Sum.inl a, Sum.inr b) = lam (a, b) := by rfl

/-- Evaluation of `bipartiteEdgeWeight` on `s(Sum.inr b, Sum.inl a)`. -/
@[simp]
theorem bipartiteEdgeWeight_inr_inl (lam : α × β → ℂ) (a : α) (b : β) :
    bipartiteEdgeWeight lam s(Sum.inr b, Sum.inl a) = lam (a, b) := by rfl

/-- The multivariate hardcore partition function of the bipartite rook graph equals the
multivariate matching sum over all matchings of the complete bipartite graph. -/
theorem hardcorePartitionFn_bipartiteRookGraph_eq_sum_matchingFinsets [Fintype α] [Fintype β]
    (lam : α × β → ℂ) :
    (bipartiteRookGraph α β).hardcorePartitionFn lam =
      ∑ M ∈ (completeBipartiteGraph α β).matchingFinsets,
        ∏ e ∈ M, bipartiteEdgeWeight lam e := by
  classical
  rw [hardcorePartitionFn_def, ← Finset.sum_coe_sort (bipartiteRookGraph α β).indepFinsets,
    ← Finset.sum_coe_sort (completeBipartiteGraph α β).matchingFinsets]
  refine Fintype.sum_equiv indepFinsetsBipartiteRookEquivMatchingFinsets _ _ fun I ↦ ?_
  simp only [indepFinsetsBipartiteRookEquivMatchingFinsets_apply_val]
  rw [Finset.prod_image (fun p _ q _ h ↦ bipartitePair_injective h)]
  simp

/-- At constant fugacity `z`, the hardcore partition function of the bipartite rook graph equals
the matching generating polynomial of $K_{\alpha,\beta}$ evaluated at `z`. -/
theorem hardcorePartitionFn_bipartiteRookGraph_const [Fintype α] [Fintype β] (z : ℂ) :
    (bipartiteRookGraph α β).hardcorePartitionFn (fun _ ↦ z) =
      ∑ M ∈ (completeBipartiteGraph α β).matchingFinsets, z ^ M.card := by
  rw [hardcorePartitionFn_bipartiteRookGraph_eq_sum_matchingFinsets]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hsub : (M : Set (Sym2 (α ⊕ β))) ⊆ (completeBipartiteGraph α β).edgeSet :=
    ((completeBipartiteGraph α β).mem_matchingFinsets M |>.mp hM).1
  have hprod : ∏ e ∈ M, bipartiteEdgeWeight (fun _ : α × β ↦ z) e = ∏ _e ∈ M, z := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hedge : e ∈ (completeBipartiteGraph α β).edgeSet := hsub he
    induction e with | h x y =>
    rcases x with a | b <;> rcases y with c | d
    · simp at hedge
    · rfl
    · rfl
    · simp at hedge
  rw [hprod, Finset.prod_const]

/-- Every vertex of the bipartite rook graph `bipartiteRookGraph α β` has degree
`Fintype.card α + Fintype.card β - 2`. -/
theorem degree_bipartiteRookGraph [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : α × β) :
    (bipartiteRookGraph α β).degree p = Fintype.card α + Fintype.card β - 2 := by
  rw [← card_neighborFinset_eq_degree]
  let row : Finset (α × β) := (Finset.univ.erase p.2).image fun b ↦ (p.1, b)
  let col : Finset (α × β) := (Finset.univ.erase p.1).image fun a ↦ (a, p.2)
  have hnbr : (bipartiteRookGraph α β).neighborFinset p = col ∪ row := by
    ext q
    simp only [mem_neighborFinset, bipartiteRookGraph_adj, Finset.mem_union, col, row,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    constructor
    · rintro ⟨hne, h1 | h2⟩
      · refine Or.inr ⟨q.2, ?_, Prod.ext h1 rfl⟩
        intro h2
        exact hne (Prod.ext h1 h2.symm)
      · refine Or.inl ⟨q.1, ?_, Prod.ext rfl h2⟩
        intro h1
        exact hne (Prod.ext h1.symm h2)
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ⟨fun h ↦ ha (congrArg Prod.fst h).symm, Or.inr rfl⟩
      · exact ⟨fun h ↦ hb (congrArg Prod.snd h).symm, Or.inl rfl⟩
  have hdisj : Disjoint col row := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [col, row, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hq1 hq2
    rcases hq1 with ⟨a, ha, rfl⟩
    rcases hq2 with ⟨b, _, h⟩
    exact ha (congrArg Prod.fst h).symm
  have hcol : col.card = Fintype.card α - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
      Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ]
  have hrow : row.card = Fintype.card β - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
      Finset.card_erase_of_mem (Finset.mem_univ p.2), Finset.card_univ]
  have hα : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨p.1⟩
  have hβ : 1 ≤ Fintype.card β := Fintype.card_pos_iff.mpr ⟨p.2⟩
  rw [hnbr, Finset.card_union_of_disjoint hdisj, hcol, hrow]
  omega

end BipartiteRookGraph

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Single-vertex witness: the hardcore partition function of the isolated vertex is `1 + z`. -/
theorem hardcorePartitionFn_bot_fin_one (z : ℂ) :
    (⊥ : SimpleGraph (Fin 1)).hardcorePartitionFn (fun _ ↦ z) = 1 + z := by
  rw [hardcorePartitionFn_bot, Fin.prod_univ_one]

/-- Negative zero-freeness witness: the hardcore partition function of a single vertex vanishes
at fugacity `z = -1`. -/
theorem hardcorePartitionFn_bot_fin_one_neg_one :
    (⊥ : SimpleGraph (Fin 1)).hardcorePartitionFn (fun _ ↦ (-1 : ℂ)) = 0 := by
  rw [hardcorePartitionFn_bot_fin_one]
  norm_num

/-- Complete-graph witness on two vertices: $Z_{K_2}(w_0, w_1) = 1 + w_0 + w_1$. -/
theorem hardcorePartitionFn_top_fin_two (w₀ w₁ : ℂ) :
    (⊤ : SimpleGraph (Fin 2)).hardcorePartitionFn ![w₀, w₁] = 1 + w₀ + w₁ := by
  rw [hardcorePartitionFn_top, Fin.sum_univ_two]
  simp [add_assoc]

/-- Concrete degree witness: the $2 \times 2$ bipartite rook graph has degree `2` at `(0, 0)`. -/
theorem degree_bipartiteRookGraph_fin_two :
    (bipartiteRookGraph (Fin 2) (Fin 2)).degree (0, 0) = 2 := by
  rw [degree_bipartiteRookGraph]
  simp

/-- Concrete evaluation witness: at unit fugacity, the $2 \times 2$ bipartite rook graph has
partition function `7` (1 empty set, 4 singletons, and 2 perfect matchings of $K_{2,2}$). -/
theorem hardcorePartitionFn_bipartiteRookGraph_fin_two_one :
    (bipartiteRookGraph (Fin 2) (Fin 2)).hardcorePartitionFn (fun _ ↦ 1) = 7 := by
  rw [hardcorePartitionFn_def]
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  suffices hcard : (bipartiteRookGraph (Fin 2) (Fin 2)).indepFinsets.card = 7 by
    exact_mod_cast hcard
  have heq : (bipartiteRookGraph (Fin 2) (Fin 2)).indepFinsets =
      Finset.univ.filter fun I : Finset (Fin 2 × Fin 2) ↦
        ∀ p ∈ I, ∀ q ∈ I, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
    ext I
    simp [mem_indepFinsets, isIndepSet_bipartiteRookGraph_iff, Set.Pairwise]
  rw [heq]
  decide

end Witnesses

end SimpleGraph
