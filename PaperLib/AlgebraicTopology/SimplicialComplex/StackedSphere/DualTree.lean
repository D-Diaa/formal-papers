/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.StackedSphere.Basic

/-!
# Dual Trees, Support Convexity, Tree-Growing Reorderings, and Leaf Apices

Dual-tree structure of stacking sequences and stacked balls, vertex-support connectedness and
path-walk intersection convexity, tree-growing permutation invariance, arbitrary root placement via
graph distance, and the one-skeleton / leaf--apex bijection for stacked $d$-spheres in dimensions
$d \ge 2$, across arbitrary ambient vertex types without `[DecidableEq ι]` or finiteness
hypotheses in the statements. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `SimpleGraph.IsTreeGrowing`: predicate asserting that every prefix `{ψ k | k ≤ j}` of a
  bijection `ψ : Fin m ≃ V` induces a connected subgraph of `G`.
- `PreAbstractSimplicialComplex.IsStackingSeq.seqDualGraphIso`: canonical graph isomorphism
  `seqDualGraph d σ ≃g (ofFacets σ).facetDualGraph d`.
- `PreAbstractSimplicialComplex.facetSupport`: the set `{i : Fin m | x ∈ σ i}` of facet indices
  containing `x`.
- `PreAbstractSimplicialComplex.IsStackingSeq.leafApex`: unique apex vertex of a leaf `i` of
  `seqDualGraph (d + 1) σ`.
- `PreAbstractSimplicialComplex.IsStackingSeq.leafApexEquiv`,
  `PreAbstractSimplicialComplex.IsStackingSeq.leafApexDegreeEquiv`: leaf--apex bijections onto
  degree-`(d + 1)` vertices of the boundary `1`-skeleton for `2 ≤ d` and `2 ≤ m`.

## Main results

- **Tree-growing permutations**: `SimpleGraph.isTreeGrowing_iff_exists_lt_adj`,
  `SimpleGraph.IsTree.isTreeGrowing_iff_existsUnique_lt_adj`,
  `SimpleGraph.IsTree.isTreeGrowing_iff_exists_lt_adj`.
- **Dual-graph tree structure**:
  `PreAbstractSimplicialComplex.IsStackingSeq.existsUnique_parent_of_pos`,
  `PreAbstractSimplicialComplex.IsStackingSeq.isTree_seqDualGraph`,
  `PreAbstractSimplicialComplex.IsStackedBall.isTree_facetDualGraph`.
- **Vertex supports and path-walk convexity**:
  `PreAbstractSimplicialComplex.IsStackingSeq.preconnected_induce_facetSupport`,
  `PreAbstractSimplicialComplex.IsStackingSeq.connected_induce_facetSupport`,
  `PreAbstractSimplicialComplex.IsStackingSeq.isTree_induce_facetSupport`,
  `PreAbstractSimplicialComplex.IsStackingSeq.inter_subset_of_mem_support_path`,
  `PreAbstractSimplicialComplex.IsStackingSeq.inter_subset_of_mem_support_path_finset`.
- **Tree-growing reorderings and root placement**:
  `PreAbstractSimplicialComplex.ofFacets_comp_equiv`,
  `PreAbstractSimplicialComplex.IsStackingSeq.isStackingSeq_comp_of_isTreeGrowing`,
  `PreAbstractSimplicialComplex.IsStackingSeq.exists_dist_monotone_equiv`,
  `PreAbstractSimplicialComplex.IsStackingSeq.apply_zero_of_dist_monotone`,
  `PreAbstractSimplicialComplex.IsStackingSeq.isTreeGrowing_of_dist_monotone`,
  `PreAbstractSimplicialComplex.IsStackingSeq.isStackingSeq_comp_of_dist_monotone`,
  `PreAbstractSimplicialComplex.IsStackedBall.exists_stackingSeq_head_eq`,
  `PreAbstractSimplicialComplex.IsStackedSphere.exists_stackingSeq_head_contains`.
- **One-skeleton and leaf--apex bijection (`2 ≤ d`, in `PreAbstractSimplicialComplex`)**:
  `IsStackingSeq.oneSkeleton_pseudomanifoldBoundary_eq`,
  `IsStackingSeq.le_ncard_neighborSet_oneSkeleton`,
  `IsStackingSeq.ncard_neighborSet_oneSkeleton_eq_iff_facetSupport_eq_singleton`,
  `IsStackingSeq.le_degree_oneSkeleton`,
  `IsStackingSeq.degree_oneSkeleton_eq_iff_facetSupport_eq_singleton`.

## References

- G. Kalai, *Rigidity and the lower bound theorem 1*, Inventiones mathematicae (1987),
  `doi:10.1007/bf01405094`, zbMATH `0624.52004`.
- D. W. Walkup, *The lower bound conjecture for 3- and 4-manifolds*, Acta Mathematica (1970),
  `doi:10.1007/bf02392331`, zbMATH `0204.56301`.
- B. Bagchi and B. Datta, *On $k$-stellated and $k$-stacked spheres*, Discrete Mathematics (2013),
  `doi:10.1016/j.disc.2013.06.010`.

## Tags

simplicial complex, stacked ball, stacked sphere, dual tree, tree-growing permutation, leaf apex
-/

public section

namespace SimpleGraph

section TreeGrowing

variable {V : Type*}

/-- A bijection `ψ : Fin m ≃ V` is *tree-growing* for a graph `G : SimpleGraph V` if every prefix
`{ψ k | k ≤ j}` induces a connected subgraph of `G`. -/
def IsTreeGrowing (G : SimpleGraph V) {m : ℕ} (ψ : Fin m ≃ V) : Prop :=
  ∀ j : Fin m, (G.induce {v : V | ∃ k ≤ j, ψ k = v}).Connected

/-- Definitional characterization of `SimpleGraph.IsTreeGrowing`. -/
theorem isTreeGrowing_def (G : SimpleGraph V) {m : ℕ} (ψ : Fin m ≃ V) :
    G.IsTreeGrowing ψ ↔ ∀ j : Fin m, (G.induce {v : V | ∃ k ≤ j, ψ k = v}).Connected := by rfl

/-- Characterization of `G.IsTreeGrowing ψ`. -/
@[simp, grind =]
theorem isTreeGrowing_iff {G : SimpleGraph V} {m : ℕ} {ψ : Fin m ≃ V} :
    G.IsTreeGrowing ψ ↔ ∀ j : Fin m, (G.induce {v : V | ∃ k ≤ j, ψ k = v}).Connected := by rfl

/-- A bijection `ψ : Fin m ≃ V` is tree-growing for `G` if and only if every non-initial vertex
`ψ j` (`0 < j.1`) is adjacent in `G` to `ψ r` for some earlier index `r < j`. -/
theorem isTreeGrowing_iff_exists_lt_adj {G : SimpleGraph V} {m : ℕ} {ψ : Fin m ≃ V} :
    G.IsTreeGrowing ψ ↔ ∀ j : Fin m, 0 < j.1 → ∃ r < j, G.Adj (ψ r) (ψ j) := by
  constructor
  · intro hψ j hj
    let U : Set V := {v : V | ∃ k ≤ j, ψ k = v}
    let j₀ : Fin m := ⟨0, Nat.lt_trans hj j.2⟩
    have hj_mem : ψ j ∈ U := ⟨j, le_rfl, rfl⟩
    have hj₀_mem : ψ j₀ ∈ U := ⟨j₀, Fin.le_def.mpr (Nat.zero_le j.1), rfl⟩
    have hne : (⟨ψ j, hj_mem⟩ : U) ≠ ⟨ψ j₀, hj₀_mem⟩ := fun h ↦
      hj.ne' (Fin.val_eq_of_eq (ψ.injective (congrArg Subtype.val h)))
    obtain ⟨u, hadj⟩ := ((hψ j).preconnected ⟨ψ j, hj_mem⟩ ⟨ψ j₀, hj₀_mem⟩
      |>.nonempty_neighborSet_left hne)
    obtain ⟨r, hrle, hreq⟩ := u.2
    have hne_rj : r ≠ j := fun h ↦
      (G.induce U).ne_of_adj hadj (Subtype.ext ((congrArg ψ h).symm.trans hreq))
    exact ⟨r, lt_of_le_of_ne hrle hne_rj, (hreq ▸ (induce_adj.mp hadj)).symm⟩
  · intro h j
    have hind : ∀ (n : ℕ) (hn : n < m),
        (G.induce {v : V | ∃ k ≤ (⟨n, hn⟩ : Fin m), ψ k = v}).Connected := by
      intro n
      induction n with
      | zero =>
        intro hn
        let j₀ : Fin m := ⟨0, hn⟩
        have : Nonempty {v : V | ∃ k ≤ j₀, ψ k = v} := ⟨⟨ψ j₀, j₀, le_rfl, rfl⟩⟩
        have : Subsingleton {v : V | ∃ k ≤ j₀, ψ k = v} := ⟨fun a b ↦ by
          obtain ⟨k₁, hk₁, h₁⟩ := a.2
          obtain ⟨k₂, hk₂, h₂⟩ := b.2
          have e₁ : k₁ = j₀ := Fin.ext (Nat.le_zero.mp hk₁)
          have e₂ : k₂ = j₀ := Fin.ext (Nat.le_zero.mp hk₂)
          subst e₁ e₂
          exact Subtype.ext (h₁.symm.trans h₂)⟩
        exact Connected.of_subsingleton
      | succ n ih =>
        intro hn
        let j₁ : Fin m := ⟨n + 1, hn⟩
        let j₀ : Fin m := ⟨n, Nat.lt_of_succ_lt hn⟩
        let U₁ : Set V := {v : V | ∃ k ≤ j₁, ψ k = v}
        let U₀ : Set V := {v : V | ∃ k ≤ j₀, ψ k = v}
        have hU₀_sub : U₀ ⊆ U₁ := fun _ ⟨k, hk, hkEq⟩ ↦
          ⟨k, hk.trans (Fin.le_def.mpr (Nat.le_succ n)), hkEq⟩
        obtain ⟨r, hrlt, hadj⟩ := h j₁ (Nat.succ_pos n)
        have hr_le : r ≤ j₀ := Fin.le_def.mpr (Nat.lt_succ_iff.mp hrlt)
        have hrU₀ : ψ r ∈ U₀ := ⟨r, hr_le, rfl⟩
        have hrU₁ : ψ r ∈ U₁ := hU₀_sub hrU₀
        refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨ψ r, hrU₁⟩, fun w ↦ ?_⟩
        obtain ⟨k, hk_le, hk_eq⟩ := w.2
        rcases eq_or_lt_of_le hk_le with rfl | hk_lt
        · have hw_eq : w = ⟨ψ j₁, ⟨j₁, le_rfl, rfl⟩⟩ := Subtype.ext hk_eq.symm
          rw [hw_eq]
          exact Adj.reachable (induce_adj.mpr hadj)
        · have hk_le₀ : k ≤ j₀ := Fin.le_def.mpr (Nat.lt_succ_iff.mp hk_lt)
          have hkU₀ : ψ k ∈ U₀ := ⟨k, hk_le₀, rfl⟩
          have hreach₀ : (G.induce U₀).Reachable ⟨ψ r, hrU₀⟩ ⟨ψ k, hkU₀⟩ :=
            (ih (Nat.lt_of_succ_lt hn)) ⟨ψ r, hrU₀⟩ ⟨ψ k, hkU₀⟩
          have hw_eq : w = ⟨ψ k, hU₀_sub hkU₀⟩ := Subtype.ext hk_eq.symm
          rw [hw_eq]
          exact hreach₀.map (G.induceHomOfLE hU₀_sub).toHom
    exact hind j.1 j.2

private lemma exists_isPath_induce_subset {V : Type*} {G : SimpleGraph V} {U : Set V}
    (hconn : (G.induce U).Connected) {u v : V} (hu : u ∈ U) (hv : v ∈ U) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ w ∈ p.support, w ∈ U := by
  obtain ⟨q, hq⟩ := hconn.exists_isPath ⟨u, hu⟩ ⟨v, hv⟩
  have hmap : (q.map (Embedding.induce U).toHom).support = q.support.map Subtype.val :=
    Walk.support_map _ q
  let q' : G.Walk u v :=
    (q.map (Embedding.induce U).toHom).copy rfl rfl
  have hsupp : q'.support = q.support.map Subtype.val :=
    (Walk.support_copy _ _ _).trans hmap
  refine ⟨q', Walk.IsPath.mk' (hsupp ▸ hq.support_nodup.map Subtype.val_injective), fun w hw ↦ ?_⟩
  rw [hsupp, List.mem_map] at hw
  obtain ⟨⟨w', hw'⟩, -, rfl⟩ := hw
  exact hw'

/-- In a tree `G`, a bijection `ψ : Fin m ≃ V` is tree-growing if and only if every non-initial
vertex `ψ j` (`0 < j.1`) is adjacent in `G` to `ψ r` for a unique earlier index `r < j`. -/
theorem IsTree.isTreeGrowing_iff_existsUnique_lt_adj {G : SimpleGraph V} (hG : G.IsTree)
    {m : ℕ} {ψ : Fin m ≃ V} :
    G.IsTreeGrowing ψ ↔ ∀ j : Fin m, 0 < j.1 → ∃! r : Fin m, r < j ∧ G.Adj (ψ r) (ψ j) := by
  refine ⟨fun hψ j hj ↦ ?_, fun h ↦ isTreeGrowing_iff_exists_lt_adj.mpr
    fun j hj ↦ let ⟨r, hr, _⟩ := h j hj; ⟨r, hr⟩⟩
  obtain ⟨r₀, hr₀, hadj₀⟩ := isTreeGrowing_iff_exists_lt_adj.mp hψ j hj
  refine ⟨r₀, ⟨hr₀, hadj₀⟩, fun r ⟨hr, hadj⟩ ↦ ?_⟩
  by_contra hne
  let j₀ : Fin m := ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj Nat.one_pos) j.2⟩
  have hr_le : r ≤ j₀ := Fin.le_def.mpr (Nat.le_sub_one_of_lt hr)
  have hr₀_le : r₀ ≤ j₀ := Fin.le_def.mpr (Nat.le_sub_one_of_lt hr₀)
  obtain ⟨q', hq', hq'_supp⟩ := exists_isPath_induce_subset (hψ j₀)
    ⟨r, hr_le, rfl⟩ ⟨r₀, hr₀_le, rfl⟩
  have hj_notMem : ψ j ∉ q'.support := fun hmem ↦ by
    obtain ⟨k, hk_le, hkj⟩ := hq'_supp (ψ j) hmem
    have hlt : k.1 < j.1 := Nat.lt_of_le_of_lt hk_le (Nat.sub_lt hj Nat.one_pos)
    exact hlt.ne (congrArg Fin.val (ψ.injective hkj))
  have hp1 : (q'.concat hadj₀).IsPath := hq'.concat hj_notMem hadj₀
  have hp2 : hadj.toWalk.IsPath := hadj.isPath_toWalk
  have hlen := congrArg Walk.length (Subtype.ext_iff.mp
    ((hG.isAcyclic.subsingleton_path (ψ r) (ψ j)).elim ⟨q'.concat hadj₀, hp1⟩
      ⟨hadj.toWalk, hp2⟩))
  simp only [Walk.length_concat, Adj.toWalk, Walk.length_cons, Walk.length_nil] at hlen
  have hq_nil : q'.Nil := Walk.length_eq_zero_iff.mp (Nat.add_right_cancel hlen)
  exact hne (ψ.injective hq_nil.eq)

/-- Tree-specific dot-notation equivalence between `G.IsTreeGrowing ψ` and existence of an
earlier neighbor `r < j` with `G.Adj (ψ r) (ψ j)` for every `0 < j.1`. -/
theorem IsTree.isTreeGrowing_iff_exists_lt_adj {G : SimpleGraph V} (hG : G.IsTree)
    {m : ℕ} {ψ : Fin m ≃ V} :
    G.IsTreeGrowing ψ ↔ ∀ j : Fin m, 0 < j.1 → ∃ r < j, G.Adj (ψ r) (ψ j) :=
  ⟨fun hψ j hj ↦ let ⟨r, hr, _⟩ := (hG.isTreeGrowing_iff_existsUnique_lt_adj.mp hψ) j hj
    ⟨r, hr⟩,
   _root_.SimpleGraph.isTreeGrowing_iff_exists_lt_adj.mpr⟩

end TreeGrowing

end SimpleGraph

namespace PreAbstractSimplicialComplex

/-! ### 1. Canonical Dual-Graph Isomorphism and Tree Structure -/

section DualTree

variable {ι : Type*}

/-- Canonical graph isomorphism `seqDualGraph d σ ≃g (ofFacets σ).facetDualGraph d` sending
index `i : Fin m` to the facet `σ i`. -/
noncomputable def IsStackingSeq.seqDualGraphIso {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) :
    seqDualGraph d σ ≃g (ofFacets σ).facetDualGraph d where
  toFun i := ⟨σ i, hσ.facets_ofFacets.symm ▸ Set.mem_range_self i⟩
  invFun α := (hσ.facets_ofFacets ▸ α.2 : α.1 ∈ Set.range σ).choose
  left_inv i := hσ.injective
    (hσ.facets_ofFacets ▸ (⟨σ i, hσ.facets_ofFacets.symm ▸ Set.mem_range_self i⟩ :
      (ofFacets σ).facets).2 : σ i ∈ Set.range σ).choose_spec
  right_inv α := Subtype.ext (hσ.facets_ofFacets ▸ α.2 : α.1 ∈ Set.range σ).choose_spec
  map_rel_iff' {i j} := by
    change ((ofFacets σ).facetDualGraph d).Adj ⟨σ i, _⟩ ⟨σ j, _⟩ ↔ (seqDualGraph d σ).Adj i j
    rw [facetDualGraph_adj, seqDualGraph_adj, ne_eq, ne_eq, Subtype.mk.injEq, hσ.injective.eq_iff]

/-- Evaluation of `IsStackingSeq.seqDualGraphIso` on an index `i : Fin m`. -/
@[simp, grind =]
theorem IsStackingSeq.seqDualGraphIso_apply {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) (i : Fin m) :
    hσ.seqDualGraphIso i = ⟨σ i, hσ.facets_ofFacets.symm ▸ Set.mem_range_self i⟩ := by rfl

/-- Applying `σ` to the inverse image of a facet `α` under `hσ.seqDualGraphIso` recovers `α.1`. -/
theorem IsStackingSeq.seq_seqDualGraphIso_symm {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) (α : (ofFacets σ).facets) :
    σ (hσ.seqDualGraphIso.symm α) = α.1 :=
  (hσ.facets_ofFacets ▸ α.2 : α.1 ∈ Set.range σ).choose_spec

private lemma isPure_ofFacetsPrefix_seq {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) (j : Fin m) : (ofFacetsPrefix σ j).IsPure d := by
  rw [ofFacetsPrefix_def]
  exact isPure_ofFacets fun k : Fin j.1 ↦ hσ.card_eq ⟨k.1, k.2.trans j.2⟩

private lemma inter_subset_attachment_of_lt {m : ℕ} {σ : Fin m → Finset ι}
    {i j : Fin m} (hij : i < j) {η : Finset ι}
    (hinf : ofFacetsPrefix σ j ⊓ simplex (σ j) = simplex η) :
    (σ i : Set ι) ∩ (σ j : Set ι) ⊆ (η : Set ι) := by
  intro x ⟨hxi, hxj⟩
  have hx_pre : ({x} : Finset ι) ∈ ofFacetsPrefix σ j :=
    mem_ofFacetsPrefix_iff.mpr ⟨Finset.singleton_nonempty x, i, hij,
      Finset.singleton_subset_iff.mpr hxi⟩
  have hx_sim : ({x} : Finset ι) ∈ simplex (σ j) := singleton_mem_simplex.mpr hxj
  exact singleton_mem_simplex.mp (hinf ▸ mem_inf.mpr ⟨hx_pre, hx_sim⟩)

private lemma attachment_subset_of_inf_eq {d m : ℕ} {σ : Fin m → Finset ι}
    (hd : 1 ≤ d) {j : Fin m} {η : Finset ι} (hηc : η.card = d)
    (hinf : ofFacetsPrefix σ j ⊓ simplex (σ j) = simplex η) :
    η ⊆ σ j := by
  have hη_mem : η ∈ ofFacetsPrefix σ j ⊓ simplex (σ j) :=
    hinf ▸ self_mem_simplex.mpr (Finset.card_pos.mp (by omega))
  exact (mem_simplex.mp (mem_inf.mp hη_mem).2).2

/-- For `1 ≤ d`, `0 < j.1`, and `i < j`, adjacency `i ~ j` in `seqDualGraph d σ` holds if and
only if the attachment face `η` at step `j` satisfies `η ⊆ σ i`, in which case `(σ i : Set ι) ∩
(σ j : Set ι) = (η : Set ι)`. -/
theorem adj_of_lt_iff_subset_attachment {d m : ℕ} {σ : Fin m → Finset ι}
    (hd : 1 ≤ d) {i j : Fin m} (hij : i < j) {η : Finset ι}
    (hηc : η.card = d) (hinf : ofFacetsPrefix σ j ⊓ simplex (σ j) = simplex η) :
    (seqDualGraph d σ).Adj i j ↔ η ⊆ σ i := by
  have hsub_inter : (σ i : Set ι) ∩ (σ j : Set ι) ⊆ (η : Set ι) :=
    inter_subset_attachment_of_lt hij hinf
  have hηj : η ⊆ σ j := attachment_subset_of_inf_eq hd hηc hinf
  have hη_ne : (η : Set ι).Nonempty := Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  constructor
  · intro hadj
    obtain ⟨-, -, hncard⟩ := seqDualGraph_adj.mp hadj
    have heq := Set.eq_of_subset_of_ncard_le hsub_inter
      (by rw [hncard, Set.ncard_coe_finset, hηc]) η.finite_toSet
    intro x hx
    have hx' : x ∈ (η : Set ι) := hx
    rw [← heq] at hx'
    exact hx'.1
  · intro hηi
    have heq : (σ i : Set ι) ∩ (σ j : Set ι) = (η : Set ι) :=
      Set.Subset.antisymm hsub_inter fun x hx ↦ ⟨hηi hx, hηj hx⟩
    exact seqDualGraph_adj.mpr ⟨hij.ne, heq ▸ hη_ne, by rw [heq, Set.ncard_coe_finset, hηc]⟩

/-- For `1 ≤ d`, `i < j`, and `(seqDualGraph d σ).Adj i j`, the intersection `(σ i : Set ι) ∩
(σ j : Set ι)` coincides with any attachment face `η` satisfying
`ofFacetsPrefix σ j ⊓ simplex (σ j) = simplex η` and `η.card = d`. -/
theorem inter_eq_attachment_of_lt_adj {d m : ℕ} {σ : Fin m → Finset ι}
    (hd : 1 ≤ d) {i j : Fin m} (hij : i < j)
    (hadj : (seqDualGraph d σ).Adj i j) {η : Finset ι} (hηc : η.card = d)
    (hinf : ofFacetsPrefix σ j ⊓ simplex (σ j) = simplex η) :
    (σ i : Set ι) ∩ (σ j : Set ι) = (η : Set ι) := by
  have hηi : η ⊆ σ i := (adj_of_lt_iff_subset_attachment hd hij hηc hinf).mp hadj
  have hηj : η ⊆ σ j := attachment_subset_of_inf_eq hd hηc hinf
  exact Set.Subset.antisymm (inter_subset_attachment_of_lt hij hinf)
    fun _ hx ↦ ⟨hηi hx, hηj hx⟩

/-- **Unique earlier parent**: for `1 ≤ d` and `0 < j.1`, `j` has a unique neighbor `i < j` in
`seqDualGraph d σ`. -/
theorem IsStackingSeq.existsUnique_parent_of_pos {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) (hd : 1 ≤ d) {j : Fin m} (hj : 0 < j.1) :
    ∃! i : Fin m, i < j ∧ (seqDualGraph d σ).Adj i j := by
  obtain ⟨η, hη, hηc, hinf⟩ := hσ.exists_attachment hj
  obtain ⟨-, τ, ⟨hτ_fac, hητ⟩, hτ_uniq⟩ := isFreeFace_iff.mp hη
  have hpure := isPure_ofFacetsPrefix_seq hσ j
  obtain ⟨hτ_pre, hτc⟩ := (hpure.isFacet_iff).mp (mem_facets_iff.mp hτ_fac)
  obtain ⟨-, i₀, hi₀j, hτi₀⟩ := mem_ofFacetsPrefix_iff.mp hτ_pre
  have hτ_eq : τ = σ i₀ := Finset.eq_of_subset_of_card_le hτi₀ (by rw [hτc, hσ.card_eq i₀])
  subst hτ_eq
  refine ⟨i₀, ⟨hi₀j, (adj_of_lt_iff_subset_attachment hd hi₀j hηc hinf).mpr hητ⟩,
    fun i ⟨hij, hadj⟩ ↦ ?_⟩
  have hηi : η ⊆ σ i := (adj_of_lt_iff_subset_attachment hd hij hηc hinf).mp hadj
  have hσi_fac : σ i ∈ (ofFacetsPrefix σ j).facets := by
    rw [mem_facets_iff, hpure.isFacet_iff]
    exact ⟨mem_ofFacetsPrefix_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hσ.card_eq i]; omega), i, hij, Finset.Subset.rfl⟩,
      hσ.card_eq i⟩
  exact hσ.injective (hτ_uniq (σ i) ⟨hσi_fac, hηi⟩)

private lemma isTree_comap_castLE {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) (hd : 1 ≤ d) :
    ∀ (k : ℕ), 0 < k → ∀ (hk_le : k ≤ m),
      ((seqDualGraph d σ).comap (Fin.castLE hk_le)).IsTree := by
  classical
  intro k
  induction k with
  | zero => intro hk_pos; exact absurd hk_pos (Nat.lt_irrefl 0)
  | succ k ih =>
    intro _ hk1
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have : Subsingleton (Fin (0 + 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      exact SimpleGraph.IsTree.of_subsingleton
    · have hk_le : k ≤ m := Nat.le_of_succ_le hk1
      have hTree_k : ((seqDualGraph d σ).comap (Fin.castLE hk_le)).IsTree := ih hk_pos hk_le
      let G := seqDualGraph d σ
      let Gk := G.comap (Fin.castLE hk_le)
      let Gk1 := G.comap (Fin.castLE hk1)
      let j : Fin m := ⟨k, hk1⟩
      obtain ⟨p, ⟨hp_lt, hp_adj⟩, hp_uniq⟩ := hσ.existsUnique_parent_of_pos hd (j := j) hk_pos
      let p' : Fin k := ⟨p.1, hp_lt⟩
      have hp_cast : Fin.castLE hk1 (Fin.castSucc p') = p := Fin.ext rfl
      have hj_cast : Fin.castLE hk1 (Fin.last k) = j := Fin.ext rfl
      -- Step 1: Connect `Gk1` via the unique parent `p'` of the new last vertex `k`.
      have hadj_last : Gk1.Adj (Fin.castSucc p') (Fin.last k) := by
        change G.Adj (Fin.castLE hk1 (Fin.castSucc p')) (Fin.castLE hk1 (Fin.last k))
        rw [hp_cast, hj_cast]; exact hp_adj
      let hom : Gk →g Gk1 := ⟨Fin.castSucc, fun h ↦ h⟩
      have hconn : Gk1.Connected := by
        refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
          ⟨Fin.castSucc p', fun w ↦ ?_⟩
        by_cases hw : w.1 < k
        · have hw_eq : w = Fin.castSucc ⟨w.1, hw⟩ := Fin.ext rfl
          rw [hw_eq]
          exact (hTree_k.connected p' ⟨w.1, hw⟩).map hom
        · have hw_eq : w = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
          rw [hw_eq]; exact hadj_last.reachable
      -- Step 2: Identify `Gk1.edgeSet` as `Gk.edgeSet` plus the single leaf edge `{p', last k}`.
      have h_to_last : ∀ x : Fin (k + 1), x ≠ Fin.last k → Gk1.Adj x (Fin.last k) →
          x = Fin.castSucc p' := by
        intro x hx hadj_x
        have hxlt : Fin.castLE hk1 x < j :=
          Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.2)
            (fun h ↦ hx (Fin.ext h)))
        have hadj_xj : G.Adj (Fin.castLE hk1 x) j :=
          hj_cast ▸ (SimpleGraph.comap_adj.mp hadj_x)
        have hx_eq : Fin.castLE hk1 x = p := hp_uniq (Fin.castLE hk1 x) ⟨hxlt, hadj_xj⟩
        have hval : x.1 = p.1 := congrArg Fin.val hx_eq
        exact Fin.ext hval
      have hedgeSet : Gk1.edgeSet =
          insert s(Fin.castSucc p', Fin.last k) (Sym2.map Fin.castSucc '' Gk.edgeSet) := by
        ext e
        induction e using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_image]
        constructor
        · intro hadj
          by_cases ha : a = Fin.last k
          · subst ha
            rw [h_to_last b (Gk1.ne_of_adj hadj).symm hadj.symm, Sym2.eq_swap]
            exact Or.inl rfl
          · by_cases hb : b = Fin.last k
            · subst hb
              rw [h_to_last a ha hadj]
              exact Or.inl rfl
            · have halt : a.1 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.2)
                (fun h ↦ ha (Fin.ext h))
              have hblt : b.1 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.2)
                (fun h ↦ hb (Fin.ext h))
              refine Or.inr ⟨s(⟨a.1, halt⟩, ⟨b.1, hblt⟩), hadj, ?_⟩
              rw [Sym2.map_mk]
              rfl
        · rintro (heq | ⟨e', he', heq⟩)
          · exact (Gk1.adj_congr_of_sym2 heq).mpr hadj_last
          · exact (SimpleGraph.mem_edgeSet (G := Gk1)).mp (heq ▸ hom.map_mem_edgeSet he')
      -- Step 3: Count edges (`|E(Gk1)| = |E(Gk)| + 1`) to conclude `Gk1.IsTree`.
      have hnotMem : s(Fin.castSucc p', Fin.last k) ∉ Sym2.map Fin.castSucc '' Gk.edgeSet := by
        rintro ⟨e', -, heq⟩
        have hmem : Fin.last k ∈ Sym2.map Fin.castSucc e' := heq ▸ Sym2.mem_mk_right _ _
        obtain ⟨x, -, hx⟩ := Sym2.mem_map.mp hmem
        exact (Fin.castSucc_lt_last x).ne hx
      have hinj : Function.Injective (Sym2.map (Fin.castSucc : Fin k → Fin (k + 1))) :=
        Sym2.map.injective (@Fin.castSucc_injective k)
      have hcard_edge : Gk1.edgeSet.ncard = Gk.edgeSet.ncard + 1 := by
        rw [hedgeSet, Set.ncard_insert_of_notMem hnotMem
          (Set.toFinite _), Set.ncard_image_of_injective _ hinj]
      have hcard_eq : Nat.card Gk1.edgeSet + 1 = Nat.card (Fin (k + 1)) := by
        have hk_card := hTree_k.ncard_edgeSet_add_one
        rw [Nat.card_coe_set_eq, hcard_edge, hk_card, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
      exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard_eq⟩

/-- **Tree structure of `seqDualGraph`**: for every `d : ℕ` (including `d = 0`) and every
`d`-dimensional stacking sequence `σ`, `seqDualGraph d σ` is a tree. -/
theorem IsStackingSeq.isTree_seqDualGraph {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) : (seqDualGraph d σ).IsTree := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl := hσ.eq_one_of_zero
    exact SimpleGraph.IsTree.of_subsingleton
  · have h := isTree_comap_castLE hσ hd m hσ.pos le_rfl
    have hcast : (Fin.castLE le_rfl : Fin m → Fin m) = id := funext fun _ ↦ rfl
    rwa [hcast, SimpleGraph.comap_id] at h

/-- **Tree structure of `facetDualGraph`**: for every `d : ℕ` (including `d = 0`), the intrinsic
facet dual graph `B.facetDualGraph d` of any stacked `d`-ball `B` is a tree. -/
theorem IsStackedBall.isTree_facetDualGraph {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall d) : (B.facetDualGraph d).IsTree := by
  obtain ⟨_, σ, hσ, rfl⟩ := isStackedBall_iff.mp hB
  exact (hσ.seqDualGraphIso.isTree_iff).mp hσ.isTree_seqDualGraph

end DualTree

/-! ### 2. Vertex Supports and Path-Walk Intersection Convexity -/

section SupportConvexity

variable {ι : Type*}

/-- The *facet support* `facetSupport σ x` of a vertex `x : ι`, consisting of all indices
`i : Fin m` with `x ∈ σ i`. -/
def facetSupport {m : ℕ} (σ : Fin m → Finset ι) (x : ι) : Set (Fin m) :=
  {i : Fin m | x ∈ σ i}

/-- Definitional formula for `PreAbstractSimplicialComplex.facetSupport`. -/
theorem facetSupport_def {m : ℕ} (σ : Fin m → Finset ι) (x : ι) :
    facetSupport σ x = {i : Fin m | x ∈ σ i} := by rfl

/-- Membership characterization for `facetSupport σ x`: `i ∈ facetSupport σ x ↔ x ∈ σ i`. -/
@[simp, grind =]
theorem mem_facetSupport_iff {m : ℕ} {σ : Fin m → Finset ι} {x : ι} {i : Fin m} :
    i ∈ facetSupport σ x ↔ x ∈ σ i := by rfl

/-- `facetSupport σ x` is nonempty if and only if `x` is an active vertex of `ofFacets σ`. -/
@[simp]
theorem nonempty_facetSupport_iff {m : ℕ} {σ : Fin m → Finset ι} {x : ι} :
    (facetSupport σ x).Nonempty ↔ x ∈ (ofFacets σ).vertices := by
  rw [mem_vertices, mem_ofFacets_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨Finset.singleton_nonempty x, i, Finset.singleton_subset_iff.mpr hi⟩, ?_⟩
  rintro ⟨_, i, hi⟩
  exact ⟨i, Finset.singleton_subset_iff.mp hi⟩

/-- For every ambient element `x : ι` (even `x ∉ (ofFacets σ).vertices`), the subgraph of
`seqDualGraph d σ` induced by `facetSupport σ x` is preconnected. -/
theorem IsStackingSeq.preconnected_induce_facetSupport {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) (x : ι) :
    ((seqDualGraph d σ).induce (facetSupport σ x)).Preconnected := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl := hσ.eq_one_of_zero
    exact SimpleGraph.Preconnected.of_subsingleton
  · let S : ℕ → Set (Fin m) := fun k ↦ {i : Fin m | i ∈ facetSupport σ x ∧ i.1 < k}
    have hind : ∀ (k : ℕ), k ≤ m →
        ((seqDualGraph d σ).induce (S k)).Preconnected := by
      intro k
      induction k with
      | zero =>
        intro _
        have : Subsingleton (S 0) := ⟨fun a _ ↦ False.elim (Nat.not_lt_zero a.1.1 a.2.2)⟩
        exact SimpleGraph.Preconnected.of_subsingleton
      | succ k ih =>
        intro hk1
        let j : Fin m := ⟨k, hk1⟩
        by_cases hxj : x ∈ σ j
        · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · have : Subsingleton (S 1) := ⟨fun a b ↦ Subtype.ext (Fin.ext (by
              have ha := a.2.2; have hb := b.2.2; omega))⟩
            exact SimpleGraph.Preconnected.of_subsingleton
          · by_cases hx_pre : x ∈ (ofFacetsPrefix σ j).vertices
            · -- Step 1: `x` already appears in `ofFacetsPrefix σ j`, so `x ∈ η ⊆ σ p` for the
              -- unique parent `p < j`, connecting `j` to `S k`.
              obtain ⟨η, -, hηc, hinf⟩ := hσ.exists_attachment (j := j) hk_pos
              have hx_inf : ({x} : Finset ι) ∈ ofFacetsPrefix σ j ⊓ simplex (σ j) :=
                mem_inf.mpr ⟨mem_vertices.mp hx_pre, singleton_mem_simplex.mpr hxj⟩
              have hxη : x ∈ η := singleton_mem_simplex.mp (hinf ▸ hx_inf)
              obtain ⟨p, ⟨hp_lt, hp_adj⟩, -⟩ := hσ.existsUnique_parent_of_pos hd (j := j) hk_pos
              have hinter := inter_eq_attachment_of_lt_adj hd hp_lt hp_adj hηc hinf
              have hxp : x ∈ σ p := (hinter ▸ Finset.mem_coe.mpr hxη).1
              have hp_Sk : p ∈ S k := ⟨hxp, hp_lt⟩
              have hp_Sk1 : p ∈ S (k + 1) := ⟨hxp, Nat.lt_succ_of_lt hp_lt⟩
              have hsub : S k ⊆ S (k + 1) := fun _ ⟨ha, hb⟩ ↦ ⟨ha, Nat.lt_succ_of_lt hb⟩
              have hto_p : ∀ u : S (k + 1),
                  ((seqDualGraph d σ).induce (S (k + 1))).Reachable ⟨p, hp_Sk1⟩ u := by
                intro u
                by_cases huj : u.1 = j
                · have h_eq : u = ⟨j, hxj, Nat.lt_succ_self k⟩ := Subtype.ext huj
                  rw [h_eq]
                  exact SimpleGraph.Adj.reachable hp_adj
                · have hu_Sk : u.1 ∈ S k := ⟨u.2.1, Nat.lt_of_le_of_ne
                    (Nat.lt_succ_iff.mp u.2.2) (fun h ↦ huj (Fin.ext h))⟩
                  have hr := (ih (Nat.le_of_succ_le hk1)) ⟨p, hp_Sk⟩ ⟨u.1, hu_Sk⟩
                  exact hr.map ((seqDualGraph d σ).induceHomOfLE hsub).toHom
              intro u v
              exact (hto_p u).symm.trans (hto_p v)
            · -- Step 2: `x` is fresh at step `j`, so `S (k + 1)` is a singleton `{j}`.
              have h_eq_j : ∀ a : S (k + 1), a.1 = j := fun a ↦ by
                by_contra hne
                have ha_lt : a.1 < j := Fin.lt_def.mpr
                  (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.2.2) (fun h ↦ hne (Fin.ext h)))
                exact hx_pre (mem_vertices.mpr (mem_ofFacetsPrefix_iff.mpr
                  ⟨Finset.singleton_nonempty x, a.1, ha_lt,
                    Finset.singleton_subset_iff.mpr a.2.1⟩))
              have : Subsingleton (S (k + 1)) :=
                ⟨fun a b ↦ Subtype.ext ((h_eq_j a).trans (h_eq_j b).symm)⟩
              exact SimpleGraph.Preconnected.of_subsingleton
        · have hEq : S (k + 1) = S k := by
            ext i
            refine ⟨fun ⟨hi_sup, hi_lt⟩ ↦ ⟨hi_sup, ?_⟩, fun ⟨hi_sup, hi_lt⟩ ↦
              ⟨hi_sup, Nat.lt_succ_of_lt hi_lt⟩⟩
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi_lt)
              fun h ↦ hxj ((Fin.ext h : i = j) ▸ hi_sup)
          rw [hEq]
          exact ih (Nat.le_of_succ_le hk1)
    have hSm : S m = facetSupport σ x := Set.ext fun i ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, i.2⟩⟩
    rw [← hSm]
    exact hind m le_rfl

/-- For every active vertex `x ∈ (ofFacets σ).vertices`, `facetSupport σ x` induces a connected
subgraph of `seqDualGraph d σ`. -/
theorem IsStackingSeq.connected_induce_facetSupport {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) {x : ι} (hx : x ∈ (ofFacets σ).vertices) :
    ((seqDualGraph d σ).induce (facetSupport σ x)).Connected :=
  { preconnected := hσ.preconnected_induce_facetSupport x
    nonempty := (nonempty_facetSupport_iff.mpr hx).to_subtype }

/-- For every active vertex `x ∈ (ofFacets σ).vertices`, `facetSupport σ x` induces a tree in
`seqDualGraph d σ`. -/
theorem IsStackingSeq.isTree_induce_facetSupport {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) {x : ι} (hx : x ∈ (ofFacets σ).vertices) :
    ((seqDualGraph d σ).induce (facetSupport σ x)).IsTree :=
  ⟨hσ.connected_induce_facetSupport hx, hσ.isTree_seqDualGraph.isAcyclic.induce _⟩

/-- **Path-walk intersection convexity**: if `c` lies on the unique simple path `p` from `a` to
`b` in `seqDualGraph d σ`, then `(σ a : Set ι) ∩ (σ b : Set ι) ⊆ (σ c : Set ι)`. -/
theorem IsStackingSeq.inter_subset_of_mem_support_path {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) {a b c : Fin m} {p : (seqDualGraph d σ).Walk a b}
    (hp : p.IsPath) (hc : c ∈ p.support) :
    (σ a : Set ι) ∩ (σ b : Set ι) ⊆ (σ c : Set ι) := by
  intro x ⟨hxa, hxb⟩
  obtain ⟨q', hq', hq'_supp⟩ := _root_.SimpleGraph.exists_isPath_induce_subset
    (hσ.connected_induce_facetSupport (nonempty_facetSupport_iff.mp ⟨a, hxa⟩))
    (mem_facetSupport_iff.mpr hxa) (mem_facetSupport_iff.mpr hxb)
  have hqp : q' = p := Subtype.ext_iff.mp
    ((hσ.isTree_seqDualGraph.isAcyclic.subsingleton_path a b).elim ⟨q', hq'⟩ ⟨p, hp⟩)
  exact hq'_supp c (hqp ▸ hc)

/-- Under `[DecidableEq ι]`, `σ a ∩ σ b ⊆ σ c` for any vertex `c` on a simple path from `a` to
`b` in `seqDualGraph d σ`. -/
theorem IsStackingSeq.inter_subset_of_mem_support_path_finset [DecidableEq ι] {d m : ℕ}
    {σ : Fin m → Finset ι} (hσ : IsStackingSeq d σ) {a b c : Fin m}
    {p : (seqDualGraph d σ).Walk a b} (hp : p.IsPath) (hc : c ∈ p.support) :
    σ a ∩ σ b ⊆ σ c := by
  intro x hx
  have hx_inter : x ∈ (σ a : Set ι) ∩ (σ b : Set ι) := Finset.mem_inter.mp hx
  exact hσ.inter_subset_of_mem_support_path hp hc hx_inter

end SupportConvexity

/-! ### 3. Tree-Growing Permutations -/

section TreeGrowingReordering

variable {ι : Type*}

/-- Reindexing the facet family `σ` by a permutation `ψ : Fin m ≃ Fin m` preserves the generated
simplicial precomplex `ofFacets σ`. -/
@[simp]
theorem ofFacets_comp_equiv {m : ℕ} (σ : Fin m → Finset ι) (ψ : Fin m ≃ Fin m) :
    ofFacets (σ ∘ ψ) = ofFacets σ := by
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_ofFacets_iff, mem_ofFacets_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨i, hi⟩ ↦ ⟨ψ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨ψ.symm i, by simpa using hi⟩⟩

/-- Every tree-growing permutation `ψ` of `seqDualGraph d σ` yields a stacking sequence `σ ∘ ψ`
of dimension `d`. -/
theorem IsStackingSeq.isStackingSeq_comp_of_isTreeGrowing {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) {ψ : Fin m ≃ Fin m}
    (hψ : SimpleGraph.IsTreeGrowing (seqDualGraph d σ) ψ) :
    IsStackingSeq d (σ ∘ ψ) := by
  classical
  refine isStackingSeq_iff.mpr ⟨hσ.pos, fun i ↦ hσ.card_eq (ψ i), fun j hj ↦ ?_⟩
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have := hσ.eq_one_of_zero
    omega
  -- Step 1: Identify the unique earlier neighbor `r < j` of `ψ j` and set `η = τ r ∩ τ j`.
  let τ : Fin m → Finset ι := σ ∘ ψ
  let G := seqDualGraph d σ
  obtain ⟨r, ⟨hr, hadj⟩, hr_uniq⟩ :=
    (hσ.isTree_seqDualGraph.isTreeGrowing_iff_existsUnique_lt_adj.mp hψ) j hj
  let η : Finset ι := τ r ∩ τ j
  have hηc : η.card = d := (seqDualGraph_adj_finset.mp hadj).2.2
  have hηne : η.Nonempty := Finset.card_pos.mp (by omega)
  -- Step 2: Show `ofFacetsPrefix τ j ⊓ simplex (τ j) = simplex η` via support convexity.
  have hinf : ofFacetsPrefix τ j ⊓ simplex (τ j) = simplex η := by
    refine SetLike.ext fun ω ↦ ?_
    rw [mem_inf, mem_ofFacetsPrefix_iff, mem_simplex, mem_simplex]
    constructor
    · rintro ⟨⟨hωne, i, hij, hωi⟩, -, hωj⟩
      refine ⟨hωne, ?_⟩
      let j' : Fin m := ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj Nat.one_pos) j.2⟩
      have hi_le : i ≤ j' := Fin.le_def.mpr (Nat.le_sub_one_of_lt hij)
      have hr_le : r ≤ j' := Fin.le_def.mpr (Nat.le_sub_one_of_lt hr)
      obtain ⟨q', hq', hq'_supp⟩ := _root_.SimpleGraph.exists_isPath_induce_subset (hψ j')
        ⟨i, hi_le, rfl⟩ ⟨r, hr_le, rfl⟩
      have hj_notMem : ψ j ∉ q'.support := fun hmem ↦ by
        obtain ⟨k, hk_le, hkj⟩ := hq'_supp (ψ j) hmem
        have hlt : k.1 < j.1 := Nat.lt_of_le_of_lt hk_le (Nat.sub_lt hj Nat.one_pos)
        exact hlt.ne (congrArg Fin.val (ψ.injective hkj))
      let p : G.Walk (ψ i) (ψ j) := q'.concat hadj
      have hp : p.IsPath := hq'.concat hj_notMem hadj
      have hr_supp : ψ r ∈ p.support :=
        SimpleGraph.Walk.support_subset_support_concat q' hadj q'.end_mem_support
      have hinter := hσ.inter_subset_of_mem_support_path_finset hp hr_supp
      exact Finset.subset_inter ((Finset.subset_inter hωi hωj).trans hinter) hωj
    · rintro ⟨hωne, hωη⟩
      exact ⟨⟨hωne, r, hr, hωη.trans Finset.inter_subset_left⟩,
        hωne, hωη.trans Finset.inter_subset_right⟩
  -- Step 3: Show `η` is a free face of `ofFacetsPrefix τ j` contained solely in `τ r`.
  have hpure : (ofFacetsPrefix τ j).IsPure d := by
    rw [ofFacetsPrefix_def]
    exact PreAbstractSimplicialComplex.isPure_ofFacets
      fun k : Fin j.1 ↦ hσ.card_eq (ψ ⟨k.1, k.2.trans j.2⟩)
  have hη_free : (ofFacetsPrefix τ j).IsFreeFace η := by
    rw [isFreeFace_iff]
    refine ⟨mem_ofFacetsPrefix_iff.mpr ⟨hηne, r, hr, Finset.inter_subset_left⟩, τ r, ?_, ?_⟩
    · exact ⟨mem_facets_iff.mpr (hpure.isFacet_iff.mpr ⟨mem_ofFacetsPrefix_iff.mpr
        ⟨Finset.card_pos.mp (by rw [show τ r = σ (ψ r) from rfl, hσ.card_eq (ψ r)]; omega),
          r, hr, Finset.Subset.rfl⟩,
        hσ.card_eq (ψ r)⟩), Finset.inter_subset_left⟩
    · intro ω ⟨hω_fac, hηω⟩
      obtain ⟨hω_pre, hωc⟩ := hpure.isFacet_iff.mp (mem_facets_iff.mp hω_fac)
      obtain ⟨-, i, hij, hωi⟩ := mem_ofFacetsPrefix_iff.mp hω_pre
      have hω_eq : ω = τ i := Finset.eq_of_subset_of_card_le hωi
        (by rw [show τ i = σ (ψ i) from rfl, hωc, hσ.card_eq (ψ i)])
      subst hω_eq
      have hne_ij : ψ i ≠ ψ j := ψ.injective.ne hij.ne
      have hne_σ : σ (ψ i) ≠ σ (ψ j) := hσ.injective.ne hne_ij
      have hsub_inter : η ⊆ σ (ψ i) ∩ σ (ψ j) :=
        Finset.subset_inter hηω Finset.inter_subset_right
      have hlt_card : (σ (ψ i) ∩ σ (ψ j)).card < (σ (ψ j)).card := by
        by_contra hge
        have heq_inter : σ (ψ i) ∩ σ (ψ j) = σ (ψ j) :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hne_σ (Finset.eq_of_subset_of_card_le
          (heq_inter ▸ Finset.inter_subset_left)
          (by rw [hσ.card_eq (ψ i), hσ.card_eq (ψ j)])).symm
      have hcard_inter : (σ (ψ i) ∩ σ (ψ j)).card = d := by
        have hle := hlt_card; rw [hσ.card_eq (ψ j)] at hle
        have hge := Finset.card_le_card hsub_inter; rw [hηc] at hge
        omega
      have hadj_i : G.Adj (ψ i) (ψ j) :=
        seqDualGraph_adj_finset.mpr ⟨hne_ij, hηne.mono hsub_inter, hcard_inter⟩
      rw [hr_uniq i ⟨hij, hadj_i⟩]
  exact ⟨η, hη_free, hηc, hinf⟩

end TreeGrowingReordering

/-! ### 4. Arbitrary Root Placement via Graph Distance -/

section RootPlacement

variable {ι : Type*}

/-- **Existence of a distance-monotone bijection**: given any index `i₀ : Fin m`, there exists a
permutation `π : Fin m ≃ Fin m` with `π ⟨0, hσ.pos⟩ = i₀` ordering `Fin m` in nondecreasing order
of graph distance from `i₀` in `seqDualGraph d σ`. -/
theorem IsStackingSeq.exists_dist_monotone_equiv {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) (i₀ : Fin m) :
    ∃ π : Fin m ≃ Fin m, π ⟨0, hσ.pos⟩ = i₀ ∧
      ∀ k j : Fin m, k ≤ j →
        (seqDualGraph d σ).dist i₀ (π k) ≤ (seqDualGraph d σ).dist i₀ (π j) := by
  let G := seqDualGraph d σ
  let f : Fin m ↪ ℕ ×ₗ Fin m :=
    ⟨fun i ↦ toLex (G.dist i₀ i, i), fun a b h ↦ by
      have h' := congrArg (fun x : ℕ ×ₗ Fin m ↦ (ofLex x).2) h
      exact h'⟩
  let s : Finset (ℕ ×ₗ Fin m) := Finset.univ.map f
  have hs_card : s.card = m := by simp only [s, Finset.card_map, Finset.card_fin]
  let ordIso : Fin m ≃o s := s.orderIsoOfFin hs_card
  let sEquiv : s ≃ Fin m :=
    { toFun := fun x ↦ (ofLex x.1).2
      invFun := fun i ↦ ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
        rfl
      right_inv := fun i ↦ rfl }
  let π : Fin m ≃ Fin m := ordIso.toEquiv.trans sEquiv
  have hfπ : ∀ k : Fin m, f (π k) = (ordIso k).1 := fun k ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp (ordIso k).2
    have hπk : π k = i := by
      dsimp only [π, sEquiv, Equiv.trans_apply]
      have hof : (ofLex (ordIso k).1).2 = (ofLex (f i)).2 := congrArg (fun z ↦ (ofLex z).2) hi.symm
      exact hof
    rw [hπk, hi]
  have hmono : ∀ k j : Fin m, k ≤ j → G.dist i₀ (π k) ≤ G.dist i₀ (π j) := fun k j hkj ↦ by
    have hle : (ordIso k).1 ≤ (ordIso j).1 := ordIso.monotone hkj
    rw [← hfπ k, ← hfπ j] at hle
    exact Prod.Lex.monotone_fst _ _ hle
  have hzero : π ⟨0, hσ.pos⟩ = i₀ := by
    obtain ⟨k₀, hk₀⟩ := π.surjective i₀
    have hle := hmono ⟨0, hσ.pos⟩ k₀ (Fin.le_def.mpr (Nat.zero_le k₀.1))
    rw [hk₀, SimpleGraph.dist_self] at hle
    exact ((hσ.isTree_seqDualGraph.connected.dist_eq_zero_iff).mp
      (Nat.eq_zero_of_le_zero hle)).symm
  exact ⟨π, hzero, hmono⟩

/-- Any distance-monotone bijection `π : Fin m ≃ Fin m` from root `i₀` in `seqDualGraph d σ`
places `i₀` at index `0`. -/
theorem IsStackingSeq.apply_zero_of_dist_monotone {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) {i₀ : Fin m} {π : Fin m ≃ Fin m}
    (hπ : ∀ k j : Fin m, k ≤ j →
      (seqDualGraph d σ).dist i₀ (π k) ≤ (seqDualGraph d σ).dist i₀ (π j)) :
    π ⟨0, hσ.pos⟩ = i₀ := by
  obtain ⟨k₀, hk₀⟩ := π.surjective i₀
  have hle := hπ ⟨0, hσ.pos⟩ k₀ (Fin.le_def.mpr (Nat.zero_le k₀.1))
  rw [hk₀, SimpleGraph.dist_self] at hle
  exact ((hσ.isTree_seqDualGraph.connected.dist_eq_zero_iff).mp
    (Nat.eq_zero_of_le_zero hle)).symm

/-- Every distance-monotone bijection `π : Fin m ≃ Fin m` from `i₀` in `seqDualGraph d σ` is
tree-growing. -/
theorem IsStackingSeq.isTreeGrowing_of_dist_monotone {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) {i₀ : Fin m} {π : Fin m ≃ Fin m}
    (hπ : ∀ k j : Fin m, k ≤ j →
      (seqDualGraph d σ).dist i₀ (π k) ≤ (seqDualGraph d σ).dist i₀ (π j)) :
    SimpleGraph.IsTreeGrowing (seqDualGraph d σ) π := by
  let G := seqDualGraph d σ
  have hTree := hσ.isTree_seqDualGraph
  refine (hTree.isTreeGrowing_iff_exists_lt_adj).mpr fun j hj ↦ ?_
  have hzero : π ⟨0, hσ.pos⟩ = i₀ := hσ.apply_zero_of_dist_monotone hπ
  have hne : i₀ ≠ π j := hzero ▸ π.injective.ne (Fin.ne_of_lt hj)
  have hpos : 0 < G.dist i₀ (π j) := hTree.connected.pos_dist_of_ne hne
  obtain ⟨p, -, hp_len⟩ := hTree.connected.exists_path_of_dist i₀ (π j)
  have hlen_pos : 0 < p.length := hp_len ▸ hpos
  let u : Fin m := p.getVert (p.length - 1)
  have hadj : G.Adj u (π j) := by
    have h := p.adj_getVert_succ (Nat.sub_lt hlen_pos Nat.one_pos)
    rwa [Nat.sub_add_cancel hlen_pos, SimpleGraph.Walk.getVert_length] at h
  have hdist_u : G.dist i₀ u < G.dist i₀ (π j) := by
    have hle := SimpleGraph.dist_le (p.take (p.length - 1))
    have htake : (p.take (p.length - 1)).length = p.length - 1 := by
      rw [SimpleGraph.Walk.take_length, min_eq_left (Nat.sub_le p.length 1)]
    rw [htake] at hle
    exact Nat.lt_of_le_of_lt hle (hp_len ▸ Nat.sub_lt hlen_pos Nat.one_pos)
  refine ⟨π.symm u, ?_, by rwa [Equiv.apply_symm_apply]⟩
  by_contra hge
  have hle := hπ j (π.symm u) (not_lt.mp hge)
  rw [Equiv.apply_symm_apply] at hle
  dsimp only [G] at hdist_u
  omega

/-- Reindexing a stacking sequence `σ` by any distance-monotone bijection `π : Fin m ≃ Fin m`
produces a valid stacking sequence `σ ∘ π` of dimension `d`. -/
theorem IsStackingSeq.isStackingSeq_comp_of_dist_monotone {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) {i₀ : Fin m} {π : Fin m ≃ Fin m}
    (hπ : ∀ k j : Fin m, k ≤ j →
      (seqDualGraph d σ).dist i₀ (π k) ≤ (seqDualGraph d σ).dist i₀ (π j)) :
    IsStackingSeq d (σ ∘ π) :=
  hσ.isStackingSeq_comp_of_isTreeGrowing (hσ.isTreeGrowing_of_dist_monotone hπ)

/-- **Arbitrary initial facet of a stacked ball**: for every stacked `d`-ball `B` and every facet
`τ ∈ B.facets`, `B` admits a stacking sequence starting at `τ`. -/
theorem IsStackedBall.exists_stackingSeq_head_eq {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall d) {τ : Finset ι} (hτ : τ ∈ B.facets) :
    ∃ (m : ℕ) (σ : Fin m → Finset ι) (hσ : IsStackingSeq d σ),
      B = ofFacets σ ∧ σ ⟨0, hσ.pos⟩ = τ := by
  obtain ⟨m, σ₀, hσ₀, rfl⟩ := isStackedBall_iff.mp hB
  obtain ⟨i₀, hi₀⟩ := hσ₀.facets_ofFacets ▸ hτ
  obtain ⟨π, hπ0, hπ_mono⟩ := hσ₀.exists_dist_monotone_equiv i₀
  have hσ : IsStackingSeq d (σ₀ ∘ π) := hσ₀.isStackingSeq_comp_of_dist_monotone hπ_mono
  exact ⟨m, σ₀ ∘ π, hσ, (ofFacets_comp_equiv σ₀ π).symm, by simp only [Function.comp_apply, hπ0,
    hi₀]⟩

/-- **Arbitrary initial boundary-adjacent facet of a stacked sphere**: for every stacked
`d`-sphere `S` and every facet `f ∈ S.facets`, `S = (ofFacets σ).pseudomanifoldBoundary (d + 1)`
for some `(d + 1)`-dimensional stacking sequence `σ` whose initial simplex `σ 0` contains `f`. -/
theorem IsStackedSphere.exists_stackingSeq_head_contains {S : PreAbstractSimplicialComplex ι}
    {d : ℕ} (hS : S.IsStackedSphere d) {f : Finset ι} (hf : f ∈ S.facets) :
    ∃ (m : ℕ) (σ : Fin m → Finset ι) (hσ : IsStackingSeq (d + 1) σ),
      S = (ofFacets σ).pseudomanifoldBoundary (d + 1) ∧ f ⊆ σ ⟨0, hσ.pos⟩ := by
  obtain ⟨B, hB, rfl⟩ := isStackedSphere_iff.mp hS
  rw [facets_pseudomanifoldBoundary] at hf
  obtain ⟨τ, hτ_inc, -⟩ := (isBoundaryRidge_iff_existsUnique.mp hf).2
  obtain ⟨hτB, hfτ, hτc⟩ := mem_incidentFacets_iff.mp hτ_inc
  have hτ_fac : τ ∈ B.facets := mem_facets_iff.mpr (hB.isPure.isFacet_iff.mpr ⟨hτB, hτc⟩)
  obtain ⟨m, σ, hσ, rfl, hhead⟩ := hB.exists_stackingSeq_head_eq hτ_fac
  exact ⟨m, σ, hσ, rfl, hhead ▸ hfτ⟩

end RootPlacement

/-! ### 5. One-Skeleton Identity and Leaf--Apex Bijection in Dimensions $d \ge 2$ -/

section SkeletonAndLeafApices

variable {ι : Type*}

/-- **One-skeleton identity (`2 ≤ d`)**: for `2 ≤ d` and any `(d + 1)`-stacking sequence `σ`, the
boundary stacked `d`-sphere `(ofFacets σ).pseudomanifoldBoundary (d + 1)` has the exact same
`1`-skeleton as `ofFacets σ`. -/
theorem IsStackingSeq.oneSkeleton_pseudomanifoldBoundary_eq {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) :
    ((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton = (ofFacets σ).oneSkeleton := by
  have hd1 : 1 ≤ d - 1 := by omega
  rw [← oneSkeleton_skeleton _ hd1, hσ.skeleton_pseudomanifoldBoundary_eq (by omega),
    oneSkeleton_skeleton _ hd1]

private lemma finite_neighborSet_oneSkeleton_ofFacets {m : ℕ} (σ : Fin m → Finset ι) (x : ι) :
    ((ofFacets σ).oneSkeleton.neighborSet x).Finite := by
  classical
  refine (Finset.univ.biUnion σ).finite_toSet.subset fun y hy ↦ ?_
  obtain ⟨-, hpair⟩ := oneSkeleton_adj.mp hy
  obtain ⟨-, i, hsub⟩ := mem_ofFacets_iff.mp hpair
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩)

private lemma sdiff_singleton_subset_neighborSet_oneSkeleton {m : ℕ} {σ : Fin m → Finset ι}
    {x : ι} {i : Fin m} (hx : x ∈ σ i) :
    (σ i : Set ι) \ {x} ⊆ (ofFacets σ).oneSkeleton.neighborSet x := by
  classical
  intro y ⟨hyσ, hyx⟩
  rw [SimpleGraph.mem_neighborSet, oneSkeleton_adj]
  refine ⟨Ne.symm hyx, mem_ofFacets_iff.mpr ⟨Finset.insert_nonempty x {y}, i, ?_⟩⟩
  exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hyσ)

/-- **Minimum-degree bound (`2 ≤ d`)**: every active vertex `x` of the stacked `d`-sphere
`S = (ofFacets σ).pseudomanifoldBoundary (d + 1)` has at least `d + 1` neighbors in
`S.oneSkeleton`. -/
theorem IsStackingSeq.le_ncard_neighborSet_oneSkeleton {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) {x : ι}
    (hx : x ∈ ((ofFacets σ).pseudomanifoldBoundary (d + 1)).vertices) :
    d + 1 ≤ (((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.neighborSet x).ncard := by
  rw [hσ.vertices_pseudomanifoldBoundary_eq (by omega)] at hx
  obtain ⟨i, hi⟩ := nonempty_facetSupport_iff.mpr hx
  rw [mem_facetSupport_iff] at hi
  rw [hσ.oneSkeleton_pseudomanifoldBoundary_eq hd]
  have hsub : (σ i : Set ι) \ {x} ⊆ (ofFacets σ).oneSkeleton.neighborSet x :=
    sdiff_singleton_subset_neighborSet_oneSkeleton hi
  have hle := Set.ncard_le_ncard hsub (finite_neighborSet_oneSkeleton_ofFacets σ x)
  rwa [Set.ncard_sdiff_singleton_of_mem hi, Set.ncard_coe_finset, hσ.card_eq i,
    Nat.add_sub_cancel] at hle

/-- **Minimum-degree characterization (`2 ≤ d`)**: an active vertex `x` of
`S = (ofFacets σ).pseudomanifoldBoundary (d + 1)` has exactly `d + 1` neighbors in
`S.oneSkeleton` if and only if `facetSupport σ x` is a singleton `{i}`. -/
theorem IsStackingSeq.ncard_neighborSet_oneSkeleton_eq_iff_facetSupport_eq_singleton
    {d m : ℕ} {σ : Fin m → Finset ι} (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) {x : ι}
    (hx : x ∈ ((ofFacets σ).pseudomanifoldBoundary (d + 1)).vertices) :
    (((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.neighborSet x).ncard = d + 1 ↔
      ∃ i : Fin m, facetSupport σ x = {i} := by
  classical
  have hxB : x ∈ (ofFacets σ).vertices :=
    (hσ.vertices_pseudomanifoldBoundary_eq (by omega)) ▸ hx
  rw [hσ.oneSkeleton_pseudomanifoldBoundary_eq hd]
  constructor
  · intro hcard
    obtain ⟨i, hi⟩ := nonempty_facetSupport_iff.mpr hxB
    rw [mem_facetSupport_iff] at hi
    have hsub : (σ i : Set ι) \ {x} ⊆ (ofFacets σ).oneSkeleton.neighborSet x :=
      sdiff_singleton_subset_neighborSet_oneSkeleton hi
    have hEq := Set.eq_of_subset_of_ncard_le hsub
      (by rw [hcard, Set.ncard_sdiff_singleton_of_mem hi, Set.ncard_coe_finset,
        hσ.card_eq i]; omega)
      (finite_neighborSet_oneSkeleton_ofFacets σ x)
    refine ⟨i, Set.ext fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ (Set.mem_singleton_iff.mp hk) ▸ hi⟩⟩
    have hsub_ki : σ k ⊆ σ i := fun y hy ↦ by
      by_cases hyx : y = x
      · exact hyx ▸ hi
      · have hy_nb : y ∈ (ofFacets σ).oneSkeleton.neighborSet x := by
          rw [SimpleGraph.mem_neighborSet, oneSkeleton_adj]
          exact ⟨Ne.symm hyx, mem_ofFacets_iff.mpr
            ⟨Finset.insert_nonempty x {y}, k, Finset.insert_subset hk
              (Finset.singleton_subset_iff.mpr hy)⟩⟩
        rw [← hEq] at hy_nb
        exact hy_nb.1
    exact Set.mem_singleton_iff.mpr (hσ.injective (Finset.eq_of_subset_of_card_le hsub_ki
      (by rw [hσ.card_eq k, hσ.card_eq i])))
  · rintro ⟨i, hsupp⟩
    have hi : x ∈ σ i := mem_facetSupport_iff.mp (hsupp.symm ▸ Set.mem_singleton i)
    have hEq : (ofFacets σ).oneSkeleton.neighborSet x = (σ i : Set ι) \ {x} := by
      refine Set.Subset.antisymm (fun y hy ↦ ?_)
        (sdiff_singleton_subset_neighborSet_oneSkeleton hi)
      obtain ⟨hxy, hpair⟩ := oneSkeleton_adj.mp hy
      obtain ⟨-, k, hksub⟩ := mem_ofFacets_iff.mp hpair
      have hxk : k ∈ facetSupport σ x := Finset.insert_subset_iff.mp hksub |>.1
      rw [hsupp, Set.mem_singleton_iff] at hxk
      subst hxk
      exact ⟨(Finset.insert_subset_iff.mp hksub).2 (Finset.mem_singleton_self y), hxy.symm⟩
    rw [hEq, Set.ncard_sdiff_singleton_of_mem hi, Set.ncard_coe_finset, hσ.card_eq i,
      Nat.add_sub_cancel]

/-- Every leaf `i : Fin m` of `seqDualGraph (d + 1) σ` possesses a unique apex vertex `x ∈ σ i`
missing from every neighbor simplex `σ j` (`(seqDualGraph (d + 1) σ).Adj i j`). -/
theorem IsStackingSeq.existsUnique_leafApex {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) {i : Fin m}
    (hi : ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1) :
    ∃! x : ι, x ∈ σ i ∧ ∀ j : Fin m, (seqDualGraph (d + 1) σ).Adj i j → x ∉ σ j := by
  let G := seqDualGraph (d + 1) σ
  obtain ⟨j, hj_eq⟩ := Set.ncard_eq_one.mp hi
  have hadj : G.Adj i j := (G.mem_neighborSet i j).mp (hj_eq.symm ▸ Set.mem_singleton j)
  have hncard := (seqDualGraph_adj.mp hadj).2.2
  have hdiff_ncard : ((σ i : Set ι) \ (σ j : Set ι)).ncard = 1 := by
    have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard (σ i : Set ι) (σ j : Set ι)
      (σ i).finite_toSet
    rw [hncard, Set.ncard_coe_finset, hσ.card_eq i] at hsum
    omega
  obtain ⟨x, hx_eq⟩ := Set.ncard_eq_one.mp hdiff_ncard
  have hx_mem : x ∈ (σ i : Set ι) \ (σ j : Set ι) := hx_eq.symm ▸ Set.mem_singleton x
  refine ⟨x, ⟨hx_mem.1, fun k hik ↦ ?_⟩, fun y ⟨hyi, hynot⟩ ↦ ?_⟩
  · have hkj : k = j := Set.mem_singleton_iff.mp (hj_eq ▸ (G.mem_neighborSet i k).mpr hik)
    exact hkj ▸ hx_mem.2
  · have hy_diff : y ∈ (σ i : Set ι) \ (σ j : Set ι) := ⟨hyi, hynot j hadj⟩
    exact Set.mem_singleton_iff.mp (hx_eq ▸ hy_diff)

/-- The unique apex vertex of a leaf `i : Fin m` of the dual tree `seqDualGraph (d + 1) σ`. -/
noncomputable def IsStackingSeq.leafApex {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) {i : Fin m}
    (hi : ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1) : ι :=
  (hσ.existsUnique_leafApex hi).choose

/-- Definitional formula for `IsStackingSeq.leafApex`. -/
theorem IsStackingSeq.leafApex_def {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) {i : Fin m}
    (hi : ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1) :
    hσ.leafApex hi = (hσ.existsUnique_leafApex hi).choose := by rfl

/-- The leaf apex `hσ.leafApex hi` belongs to the leaf facet `σ i`. -/
theorem IsStackingSeq.leafApex_mem {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) {i : Fin m}
    (hi : ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1) :
    hσ.leafApex hi ∈ σ i :=
  (hσ.existsUnique_leafApex hi).choose_spec.1.1

/-- The leaf apex `hσ.leafApex hi` is absent from every neighbor simplex `σ j` of `i`. -/
theorem IsStackingSeq.leafApex_notMem_of_adj {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) {i : Fin m}
    (hi : ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1)
    {j : Fin m} (hadj : (seqDualGraph (d + 1) σ).Adj i j) :
    hσ.leafApex hi ∉ σ j :=
  (hσ.existsUnique_leafApex hi).choose_spec.1.2 j hadj

/-- Characterization of `hσ.leafApex hi = x`. -/
theorem IsStackingSeq.leafApex_eq_iff {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) {i : Fin m}
    (hi : ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1) {x : ι} :
    hσ.leafApex hi = x ↔ x ∈ σ i ∧ ∀ j : Fin m, (seqDualGraph (d + 1) σ).Adj i j → x ∉ σ j :=
  ⟨fun h ↦ h ▸ ⟨hσ.leafApex_mem hi, fun _ hadj ↦ hσ.leafApex_notMem_of_adj hi hadj⟩,
   fun h ↦ ((hσ.existsUnique_leafApex hi).choose_spec.2 x h).symm⟩

/-- For any leaf `i` of `seqDualGraph (d + 1) σ` with neighbor `j`, `(σ i : Set ι) \ (σ j : Set ι)`
is the singleton `{hσ.leafApex hi}`. -/
theorem IsStackingSeq.coe_sdiff_eq_singleton_leafApex {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) {i j : Fin m}
    (hi : ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1)
    (hadj : (seqDualGraph (d + 1) σ).Adj i j) :
    (σ i : Set ι) \ (σ j : Set ι) = {hσ.leafApex hi} := by
  obtain ⟨j₀, hj₀⟩ := Set.ncard_eq_one.mp hi
  have hjj₀ : j = j₀ := Set.mem_singleton_iff.mp
    (hj₀ ▸ ((seqDualGraph (d + 1) σ).mem_neighborSet i j).mpr hadj)
  subst hjj₀
  refine Set.ext fun x ↦ ⟨fun ⟨hxi, hxj⟩ ↦ Set.mem_singleton_iff.mpr ?_, fun hx ↦ ?_⟩
  · exact ((hσ.leafApex_eq_iff hi).mpr ⟨hxi, fun k hk ↦
      (Set.mem_singleton_iff.mp (hj₀ ▸ ((seqDualGraph (d + 1) σ).mem_neighborSet i k).mpr hk)
        ▸ hxj)⟩).symm
  · rw [Set.mem_singleton_iff.mp hx]
    exact ⟨hσ.leafApex_mem hi, hσ.leafApex_notMem_of_adj hi hadj⟩

/-- Under `[DecidableEq ι]`, `σ i \ σ j = {hσ.leafApex hi}` for any leaf `i` of
`seqDualGraph (d + 1) σ` with neighbor `j`. -/
theorem IsStackingSeq.sdiff_eq_singleton_leafApex [DecidableEq ι] {d m : ℕ}
    {σ : Fin m → Finset ι} (hσ : IsStackingSeq (d + 1) σ) {i j : Fin m}
    (hi : ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1)
    (hadj : (seqDualGraph (d + 1) σ).Adj i j) :
    σ i \ σ j = {hσ.leafApex hi} := by
  rw [← Finset.coe_inj, Finset.coe_sdiff, Finset.coe_singleton]
  exact hσ.coe_sdiff_eq_singleton_leafApex hi hadj

/-- The facet support of any leaf apex `hσ.leafApex hi` is the singleton `{i}`. -/
@[simp]
theorem IsStackingSeq.facetSupport_leafApex {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) {i : Fin m}
    (hi : ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1) :
    facetSupport σ (hσ.leafApex hi) = {i} := by
  refine Set.ext fun k ↦ ⟨fun hk ↦ Set.mem_singleton_iff.mpr ?_,
    fun hk ↦ (Set.mem_singleton_iff.mp hk) ▸ hσ.leafApex_mem hi⟩
  by_contra hki
  obtain ⟨j, hj⟩ := Set.ncard_eq_one.mp hi
  have hadj : (seqDualGraph (d + 1) σ).Adj i j :=
    ((seqDualGraph (d + 1) σ).mem_neighborSet i j).mp (hj.symm ▸ Set.mem_singleton j)
  obtain ⟨p, hp⟩ := hσ.isTree_seqDualGraph.connected.exists_isPath i k
  have hnp : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hki)
  have hp_snd : p.snd = j := Set.mem_singleton_iff.mp
    (hj ▸ ((seqDualGraph (d + 1) σ).mem_neighborSet i p.snd).mpr (p.adj_snd hnp))
  have hj_supp : j ∈ p.support := hp_snd ▸ List.tail_subset p.support (p.snd_mem_tail_support hnp)
  have hmem := hσ.inter_subset_of_mem_support_path hp hj_supp ⟨hσ.leafApex_mem hi, hk⟩
  exact hσ.leafApex_notMem_of_adj hi hadj hmem

/-- For `1 ≤ d`, every leaf apex `hσ.leafApex hi` is an active vertex of the stacked `d`-sphere
`(ofFacets σ).pseudomanifoldBoundary (d + 1)`. -/
theorem IsStackingSeq.leafApex_mem_vertices_pseudomanifoldBoundary {d m : ℕ}
    {σ : Fin m → Finset ι} (hσ : IsStackingSeq (d + 1) σ) (hd : 1 ≤ d) {i : Fin m}
    (hi : ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1) :
    hσ.leafApex hi ∈ ((ofFacets σ).pseudomanifoldBoundary (d + 1)).vertices := by
  rw [hσ.vertices_pseudomanifoldBoundary_eq hd]
  exact nonempty_facetSupport_iff.mp ⟨i, hσ.leafApex_mem hi⟩

/-- For `2 ≤ d`, every leaf apex `hσ.leafApex hi` has `d + 1` neighbors in the `1`-skeleton of
`(ofFacets σ).pseudomanifoldBoundary (d + 1)`. -/
theorem IsStackingSeq.ncard_neighborSet_oneSkeleton_leafApex {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) {i : Fin m}
    (hi : ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1) :
    (((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.neighborSet
      (hσ.leafApex hi)).ncard = d + 1 :=
  (hσ.ncard_neighborSet_oneSkeleton_eq_iff_facetSupport_eq_singleton hd
    (hσ.leafApex_mem_vertices_pseudomanifoldBoundary (by omega) hi)).mpr
    ⟨i, hσ.facetSupport_leafApex hi⟩

/-- Distinct leaves of `seqDualGraph (d + 1) σ` yield distinct leaf apices. -/
theorem IsStackingSeq.leafApex_injective {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) {i₁ i₂ : Fin m}
    (hi₁ : ((seqDualGraph (d + 1) σ).neighborSet i₁).ncard = 1)
    (hi₂ : ((seqDualGraph (d + 1) σ).neighborSet i₂).ncard = 1)
    (hEq : hσ.leafApex hi₁ = hσ.leafApex hi₂) : i₁ = i₂ := by
  have hs := congrArg (facetSupport σ) hEq
  rw [hσ.facetSupport_leafApex hi₁, hσ.facetSupport_leafApex hi₂] at hs
  exact Set.mem_singleton_iff.mp (hs ▸ Set.mem_singleton i₁)

private lemma ncard_neighborSet_eq_one_of_facetSupport_eq_singleton {d m : ℕ}
    {σ : Fin m → Finset ι} (hσ : IsStackingSeq (d + 1) σ) (hm : 2 ≤ m) {x : ι} {i : Fin m}
    (hsupp : facetSupport σ x = {i}) :
    ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1 := by
  classical
  let G := seqDualGraph (d + 1) σ
  let B := ofFacets σ
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hi_supp : i ∈ G.support := by
    rw [hσ.isTree_seqDualGraph.connected.preconnected.support_eq_univ]; trivial
  obtain ⟨j₀, hj₀⟩ := (G.mem_support).mp hi_supp
  have hge : 1 ≤ (G.neighborSet i).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨j₀, hj₀⟩
  have hxi : x ∈ σ i := mem_facetSupport_iff.mp (hsupp.symm ▸ Set.mem_singleton i)
  let ρ : Finset ι := (σ i).erase x
  have hρc : ρ.card = d + 1 := by rw [Finset.card_erase_of_mem hxi, hσ.card_eq i]; omega
  have hρ_rid : B.IsRidge (d + 1) ρ := isRidge_iff.mpr ⟨mem_ofFacets_iff.mpr
    ⟨Finset.card_pos.mp (by omega), i, Finset.erase_subset x (σ i)⟩, hρc⟩
  have hweak := (isWeakPseudomanifold_iff.mp hσ.isStackedBall.isWeakPseudomanifold).2 hρ_rid
  have himg_sub : (fun k : Fin m ↦ σ k) '' insert i (G.neighborSet i) ⊆
      B.incidentFacets (d + 1) ρ := by
    rintro _ ⟨k, hk, rfl⟩
    refine mem_incidentFacets_iff.mpr ⟨mem_ofFacets_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hσ.card_eq k]; omega), k, Finset.Subset.rfl⟩, ?_,
      hσ.card_eq k⟩
    rcases Set.mem_insert_iff.mp hk with rfl | hk_adj
    · exact Finset.erase_subset x (σ k)
    · have hne : i ≠ k := G.ne_of_adj hk_adj
      have hxk : x ∉ σ k := fun h ↦ hne (Set.mem_singleton_iff.mp (hsupp ▸ h)).symm
      have hinter_sub : (σ i : Set ι) ∩ (σ k : Set ι) ⊆ (σ i : Set ι) \ {x} := fun z hz ↦
        ⟨hz.1, fun hzx ↦ hxk (hzx ▸ hz.2)⟩
      have hinter_eq : (σ i : Set ι) ∩ (σ k : Set ι) = (σ i : Set ι) \ {x} :=
        Set.eq_of_subset_of_ncard_le hinter_sub
          (by rw [(seqDualGraph_adj.mp hk_adj).2.2, Set.ncard_sdiff_singleton_of_mem hxi,
            Set.ncard_coe_finset, hσ.card_eq i]; omega)
          ((σ i).finite_toSet.sdiff)
      intro y hy
      have hy' : y ∈ (σ i : Set ι) \ {x} := by
        have hmem := Finset.mem_erase.mp hy
        exact ⟨hmem.2, hmem.1⟩
      rw [← hinter_eq] at hy'
      exact hy'.2
  have hnot : i ∉ G.neighborSet i := G.irrefl
  have hfin : (G.neighborSet i).Finite := Set.toFinite _
  have henc_le : (insert i (G.neighborSet i)).encard ≤ 2 := by
    calc (insert i (G.neighborSet i)).encard
        = ((fun k : Fin m ↦ σ k) '' insert i (G.neighborSet i)).encard :=
          (hσ.injective.encard_image _).symm
      _ ≤ (B.incidentFacets (d + 1) ρ).encard := Set.encard_mono himg_sub
      _ ≤ 2 := hweak
  have hncard_le : (insert i (G.neighborSet i)).ncard ≤ 2 := by
    rw [← (hfin.insert i).cast_ncard_eq] at henc_le
    exact_mod_cast henc_le
  rw [Set.ncard_insert_of_notMem hnot hfin] at hncard_le
  dsimp only [G] at hge hncard_le
  omega

/-- **Leaf--apex bijection (`2 ≤ d`, `2 ≤ m`)**: sending each leaf `i` of `seqDualGraph (d + 1) σ`
to `hσ.leafApex hi` defines a bijection onto the vertices of degree `d + 1` in the `1`-skeleton
of `(ofFacets σ).pseudomanifoldBoundary (d + 1)`. -/
noncomputable def IsStackingSeq.leafApexEquiv {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    {i : Fin m // ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1} ≃
      {x : ι // x ∈ ((ofFacets σ).pseudomanifoldBoundary (d + 1)).vertices ∧
        (((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.neighborSet x).ncard =
          d + 1} :=
  Equiv.ofBijective
    (fun i ↦ ⟨hσ.leafApex i.2, hσ.leafApex_mem_vertices_pseudomanifoldBoundary (by omega) i.2,
      hσ.ncard_neighborSet_oneSkeleton_leafApex hd i.2⟩)
    ⟨fun a b h ↦ Subtype.ext (hσ.leafApex_injective a.2 b.2 (congrArg Subtype.val h)),
     fun ⟨x, hxV, hxdeg⟩ ↦ by
       obtain ⟨i, hsupp⟩ :=
         (hσ.ncard_neighborSet_oneSkeleton_eq_iff_facetSupport_eq_singleton hd hxV).mp hxdeg
       have hi_leaf : ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1 :=
         ncard_neighborSet_eq_one_of_facetSupport_eq_singleton hσ hm hsupp
       refine ⟨⟨i, hi_leaf⟩, Subtype.ext ?_⟩
       have hxi : x ∈ σ i := mem_facetSupport_iff.mp (hsupp.symm ▸ Set.mem_singleton i)
       refine (hσ.leafApex_eq_iff hi_leaf).mpr ⟨hxi, fun j hadj hxσj ↦ ?_⟩
       have hj_supp : j ∈ facetSupport σ x := hxσj
       rw [hsupp, Set.mem_singleton_iff] at hj_supp
       exact (seqDualGraph_adj.mp hadj).1 hj_supp.symm⟩

/-- Definitional formula for `IsStackingSeq.leafApexEquiv`. -/
theorem IsStackingSeq.leafApexEquiv_def {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    ⇑(hσ.leafApexEquiv hd hm) = fun i ↦
      ⟨hσ.leafApex i.2, hσ.leafApex_mem_vertices_pseudomanifoldBoundary (by omega) i.2,
        hσ.ncard_neighborSet_oneSkeleton_leafApex hd i.2⟩ := by rfl

/-- Evaluation of `IsStackingSeq.leafApexEquiv` on a leaf `i`. -/
@[simp, grind =]
theorem IsStackingSeq.leafApexEquiv_apply {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (i : {i : Fin m // ((seqDualGraph (d + 1) σ).neighborSet i).ncard = 1}) :
    (hσ.leafApexEquiv hd hm i).1 = hσ.leafApex i.2 := by rfl

/-- Applying `hσ.leafApex` to the inverse image `(hσ.leafApexEquiv hd hm).symm x` recovers
`x.1`. -/
@[simp, grind =]
theorem IsStackingSeq.leafApex_leafApexEquiv_symm {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (x : {x : ι // x ∈ ((ofFacets σ).pseudomanifoldBoundary (d + 1)).vertices ∧
      (((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.neighborSet x).ncard = d + 1}) :
    hσ.leafApex ((hσ.leafApexEquiv hd hm).symm x).2 = x.1 :=
  congrArg Subtype.val ((hσ.leafApexEquiv hd hm).apply_symm_apply x)

/-- The facet support of a degree-`(d + 1)` vertex `x` is the singleton `{i}` where `i` is its
corresponding dual-tree leaf under `(hσ.leafApexEquiv hd hm).symm`. -/
theorem IsStackingSeq.facetSupport_leafApexEquiv_symm {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (x : {x : ι // x ∈ ((ofFacets σ).pseudomanifoldBoundary (d + 1)).vertices ∧
      (((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.neighborSet x).ncard = d + 1}) :
    facetSupport σ x.1 = {((hσ.leafApexEquiv hd hm).symm x).1} := by
  rw [← hσ.leafApex_leafApexEquiv_symm hd hm x, hσ.facetSupport_leafApex]

/-- Degree bridge (`2 ≤ d`): every active vertex `x` of `(ofFacets σ).pseudomanifoldBoundary
(d + 1)` has `d + 1 ≤ S.oneSkeleton.degree x` whenever `S.oneSkeleton.neighborSet x` is finite. -/
theorem IsStackingSeq.le_degree_oneSkeleton {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) {x : ι}
    (hx : x ∈ ((ofFacets σ).pseudomanifoldBoundary (d + 1)).vertices)
    [Fintype (((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.neighborSet x)] :
    d + 1 ≤ ((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.degree x := by
  simpa only [SimpleGraph.ncard_neighborSet] using hσ.le_ncard_neighborSet_oneSkeleton hd hx

/-- Degree characterization (`2 ≤ d`): an active vertex `x` of `(ofFacets σ).pseudomanifoldBoundary
(d + 1)` has `S.oneSkeleton.degree x = d + 1` if and only if `facetSupport σ x = {i}` for some
`i : Fin m`. -/
theorem IsStackingSeq.degree_oneSkeleton_eq_iff_facetSupport_eq_singleton
    {d m : ℕ} {σ : Fin m → Finset ι} (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) {x : ι}
    (hx : x ∈ ((ofFacets σ).pseudomanifoldBoundary (d + 1)).vertices)
    [Fintype (((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.neighborSet x)] :
    ((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.degree x = d + 1 ↔
      ∃ i : Fin m, facetSupport σ x = {i} := by
  simpa only [SimpleGraph.ncard_neighborSet] using
    hσ.ncard_neighborSet_oneSkeleton_eq_iff_facetSupport_eq_singleton hd hx

/-- Degree-form leaf--apex bijection (`2 ≤ d`, `2 ≤ m`) under local finiteness of
`seqDualGraph (d + 1) σ` and `((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton`. -/
noncomputable def IsStackingSeq.leafApexDegreeEquiv {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) (hm : 2 ≤ m)
    [(seqDualGraph (d + 1) σ).LocallyFinite]
    [((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.LocallyFinite] :
    {i : Fin m // (seqDualGraph (d + 1) σ).degree i = 1} ≃
      {x : ι // x ∈ ((ofFacets σ).pseudomanifoldBoundary (d + 1)).vertices ∧
        ((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.degree x = d + 1} :=
  (Equiv.subtypeEquivRight (fun i ↦ by rw [SimpleGraph.ncard_neighborSet])).trans
    ((hσ.leafApexEquiv hd hm).trans
      (Equiv.subtypeEquivRight (fun x ↦ by rw [SimpleGraph.ncard_neighborSet])))

/-- Definitional formula for `IsStackingSeq.leafApexDegreeEquiv`. -/
theorem IsStackingSeq.leafApexDegreeEquiv_def {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) (hm : 2 ≤ m)
    [(seqDualGraph (d + 1) σ).LocallyFinite]
    [((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.LocallyFinite] :
    hσ.leafApexDegreeEquiv hd hm =
      (Equiv.subtypeEquivRight (fun i ↦ by rw [SimpleGraph.ncard_neighborSet])).trans
        ((hσ.leafApexEquiv hd hm).trans
          (Equiv.subtypeEquivRight (fun x ↦ by rw [SimpleGraph.ncard_neighborSet]))) := by rfl

/-- Evaluation of `IsStackingSeq.leafApexDegreeEquiv` on a degree-`1` leaf `i`. -/
@[simp, grind =]
theorem IsStackingSeq.leafApexDegreeEquiv_apply {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 2 ≤ d) (hm : 2 ≤ m)
    [(seqDualGraph (d + 1) σ).LocallyFinite]
    [((ofFacets σ).pseudomanifoldBoundary (d + 1)).oneSkeleton.LocallyFinite]
    (i : {i : Fin m // (seqDualGraph (d + 1) σ).degree i = 1}) :
    (hσ.leafApexDegreeEquiv hd hm i).1 =
      hσ.leafApex ((SimpleGraph.ncard_neighborSet _ i.1).trans i.2) := by rfl

end SkeletonAndLeafApices

end PreAbstractSimplicialComplex

end
