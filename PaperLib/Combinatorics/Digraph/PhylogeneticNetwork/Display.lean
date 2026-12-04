module

public import PaperLib.Combinatorics.Digraph.PhylogeneticNetwork.Defs

/-!
# Phylogenetic Networks: Tree Display, Switching-and-Pruning, and Tree-Child Characterization

Theory of tree display in rooted phylogenetic networks (`PhylogeneticNetwork V X`), establishing
the equivalence between general subdivision display, switching-and-pruning display, and unpruned
spanning switching display on tree-child networks:

1. **General subdivision display (`Displays`)**: a phylogenetic network `N` displays a tree `T`
   if `N` contains a rooted out-tree subdigraph `D'` on a subset `U ⊆ V` containing the root and
   all taxon leaves such that suppressing all indegree-`1`, outdegree-`1` vertices of `D'` yields
   a network isomorphic to `T`. Basic properties include `Displays.isTree`, `Displays.congr_right`,
   and `Displays.congr_left`.
2. **Switching-and-pruning characterization (`displays_iff_switching_pruned`)**: `N.Displays T`
   holds if and only if there is a switching subdigraph `D_sw ≤ N.digraph` (retaining exactly one
   incoming arc at every reticulate node and all incoming arcs at non-reticulate nodes) whose
   restriction to the set `U` of vertices reaching at least one taxon leaf in `D_sw` suppresses
   to a network isomorphic to `T`.
3. **Tree-child spanning characterization (`IsTreeChild.displays_iff_spanning`)** and **tree
   isomorphism (`IsTree.displays_iff_iso`)**: on any tree-child network `N`, every switching
   subdigraph reaches a taxon leaf from every vertex, so `U = Set.univ` and pruning is never
   needed; in particular, a phylogenetic tree displays `T` if and only if `N ≅ T`.
4. **Concrete witnesses**: `tcNet3` displays `treeCherry12` and does not display `treeCherry01`;
   and a 4-leaf stacked-reticulation non-tree-child network `stackedNet4` displays the caterpillar
   tree `caterpillarTree4` while admitting no unpruned spanning switching displaying
   `caterpillarTree4`, separating general display from unpruned spanning switching.

## Main definitions

- `PaperLib.PhylogeneticNetwork.Displays`, `PaperLib.PhylogeneticNetwork.stackedNet4Adj`,
  `PaperLib.PhylogeneticNetwork.stackedNet4`, `PaperLib.PhylogeneticNetwork.caterpillarTree4Adj`,
  `PaperLib.PhylogeneticNetwork.caterpillarTree4`.

## Main results

- `PaperLib.PhylogeneticNetwork.displays_iff`, `PaperLib.PhylogeneticNetwork.Displays.isTree`,
  `PaperLib.PhylogeneticNetwork.Displays.congr_right`,
  `PaperLib.PhylogeneticNetwork.Displays.congr_left`,
  `PaperLib.PhylogeneticNetwork.displays_iff_switching_pruned`,
  `PaperLib.PhylogeneticNetwork.IsTreeChild.displays_iff_spanning`,
  `PaperLib.PhylogeneticNetwork.IsTree.displays_iff_iso`,
  `PaperLib.PhylogeneticNetwork.tcNet3_displays_treeCherry12`,
  `PaperLib.PhylogeneticNetwork.tcNet3_not_displays_treeCherry01`,
  `PaperLib.PhylogeneticNetwork.stackedNet4_not_isTreeChild`,
  `PaperLib.PhylogeneticNetwork.stackedNet4_displays_caterpillarTree4`,
  `PaperLib.PhylogeneticNetwork.stackedNet4_not_spanning_caterpillarTree4`.

## References

- A. Dress, K. T. Huber, J. Koolen, V. Moulton, and A. Spillner, *Basic Phylogenetic
  Combinatorics*, Cambridge Univ. Press, 2011. DOI: `10.1017/cbo9781139019767`.
- G. Cardona, F. Rossello, and G. Valiente, *Comparison of tree-child phylogenetic networks*,
  IEEE/ACM Trans. Comput. Biol. Bioinform. **6** (2009), 552–569.
  DOI: `10.1109/tcbb.2007.70270`.
- M. Bordewich and C. Semple, *Determining phylogenetic networks from inter-taxa distances*,
  J. Math. Biol. **73** (2015), 283–303. DOI: `10.1007/s00285-015-0950-8`.
- L. van Iersel and V. Moulton, *Trinets encode tree-child and level-2 phylogenetic networks*,
  J. Math. Biol. (2013). DOI: `10.1007/s00285-013-0683-5`.
- P. Gambette, A. D. M. Gunawan, A. Labarre, S. Vialette, and L. Zhang, *Locating a tree in a
  phylogenetic network in quadratic time*, LNCS, Springer, 2015, pp. 96–107.
  DOI: `10.1007/978-3-319-16706-0_12`.
-/

public section

open Finset Function Relation

namespace PaperLib.PhylogeneticNetwork

/-! ### Section 1: Tree Display (`Displays`) and Isomorphism Invariance -/

section Displays
variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- A phylogenetic network `N` displays a phylogenetic network `T` if `T` is a tree and `N`
contains a subdivision of `T`: a subdigraph `D'` on a vertex subset `U ⊆ V` containing `N.root`
and all taxon leaves of `N`, in which every non-root vertex of `U` has indegree `1`, such that
suppressing all indegree-`1`, outdegree-`1` vertices of `D'` yields a phylogenetic network
isomorphic to `T` while preserving the root and all taxon vertices. -/
def Displays (N : PhylogeneticNetwork V X) (T : PhylogeneticNetwork W X) : Prop := by
  classical
  exact T.IsTree ∧
    ∃ (U : Set V) (D' : Digraph U),
      (∀ u v : U, D'.Adj u v → N.digraph.Adj u.1 v.1) ∧
      N.root ∈ U ∧
      (∀ x : X, N.taxonVertex x ∈ U) ∧
      (∀ v : U, v.1 ≠ N.root → D'.inDegree v = 1) ∧
      ∃ (N' : PhylogeneticNetwork {v : U // ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)} X),
        N'.digraph =
          suppressVertices D' {v : U | ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)} ∧
        N'.root.1.1 = N.root ∧
        (∀ x, (N'.taxonVertex x).1.1 = N.taxonVertex x) ∧
        Nonempty (N'.Iso T)

/-- Definitional characterization of `PhylogeneticNetwork.Displays`. -/
theorem displays_iff (N : PhylogeneticNetwork V X) (T : PhylogeneticNetwork W X) :
    N.Displays T ↔ by
      classical
      exact T.IsTree ∧
        ∃ (U : Set V) (D' : Digraph U),
          (∀ u v : U, D'.Adj u v → N.digraph.Adj u.1 v.1) ∧
          N.root ∈ U ∧
          (∀ x : X, N.taxonVertex x ∈ U) ∧
          (∀ v : U, v.1 ≠ N.root → D'.inDegree v = 1) ∧
          ∃ (N' : PhylogeneticNetwork {v : U // ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)} X),
            N'.digraph =
              suppressVertices D' {v : U | ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)} ∧
            N'.root.1.1 = N.root ∧
            (∀ x, (N'.taxonVertex x).1.1 = N.taxonVertex x) ∧
            Nonempty (N'.Iso T) := by rfl

/-- Any network displayed by `N` is a phylogenetic tree. -/
theorem Displays.isTree {N : PhylogeneticNetwork V X} {T : PhylogeneticNetwork W X}
    (h : N.Displays T) : T.IsTree := ((displays_iff N T).mp h).1

private lemma suppressed_transport_of_iso {V₁ V₂ α : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂} (ψ : D₁.Iso D₂)
    {f₁ : V₁ → α} {f₂ : V₂ → α} (hf : ∀ v : V₁, f₂ (ψ v) = f₁ v)
    {r : α} {tax : X → α} {T : PhylogeneticNetwork W X} :
    (by
      classical
      exact ∃ (N' : PhylogeneticNetwork
          {v : V₁ // ¬ (D₁.inDegree v = 1 ∧ D₁.outDegree v = 1)} X),
        N'.digraph = suppressVertices D₁ {v : V₁ | ¬ (D₁.inDegree v = 1 ∧ D₁.outDegree v = 1)} ∧
        f₁ N'.root.1 = r ∧ (∀ x, f₁ (N'.taxonVertex x).1 = tax x) ∧ Nonempty (N'.Iso T)) →
    (by
      classical
      exact ∃ (N' : PhylogeneticNetwork
          {v : V₂ // ¬ (D₂.inDegree v = 1 ∧ D₂.outDegree v = 1)} X),
        N'.digraph = suppressVertices D₂ {v : V₂ | ¬ (D₂.inDegree v = 1 ∧ D₂.outDegree v = 1)} ∧
        f₂ N'.root.1 = r ∧ (∀ x, f₂ (N'.taxonVertex x).1 = tax x) ∧ Nonempty (N'.Iso T)) := by
  classical
  rintro ⟨N', hdig, hroot, htax, ⟨χ⟩⟩
  have hin : ∀ v : V₁, D₂.inDegree (ψ v) = D₁.inDegree v := fun v ↦ ψ.inDegree_eq v
  have hout : ∀ v : V₁, D₂.outDegree (ψ v) = D₁.outDegree v := fun v ↦ ψ.outDegree_eq v
  let S₁ : Set V₁ := {v : V₁ | ¬ (D₁.inDegree v = 1 ∧ D₁.outDegree v = 1)}
  let S₂ : Set V₂ := {v : V₂ | ¬ (D₂.inDegree v = 1 ∧ D₂.outDegree v = 1)}
  let eS : S₁ ≃ S₂ :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨ψ v, by simpa [S₁, S₂, hin v, hout v] using hv⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨ψ.symm w, by
        have h1 := hin (ψ.symm w); have h2 := hout (ψ.symm w)
        simp only [RelIso.apply_symm_apply] at h1 h2
        simpa [S₁, S₂, h1, h2] using hw⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (ψ.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (ψ.apply_symm_apply w) }
  let M' := N'.mapEquiv eS
  have hM'dig : M'.digraph = suppressVertices D₂ S₂ := by
    ext a b
    rw [mapEquiv_digraph_adj, hdig, suppressVertices_adj, suppressVertices_adj]
    constructor
    · rintro ⟨m, hm, hmw⟩
      have hfwd : ∀ {x y : V₁}, ReflTransGen (fun c d ↦ c ∉ S₁ ∧ D₁.Adj c d) x y →
          ReflTransGen (fun c d ↦ c ∉ S₂ ∧ D₂.Adj c d) (ψ x) (ψ y) := fun hxy ↦ by
        induction hxy with
        | refl => exact .refl
        | @tail p q _ hpq ih =>
          exact ih.tail ⟨by simpa [S₁, S₂, hin p, hout p] using hpq.1, ψ.map_rel_iff.mpr hpq.2⟩
      refine ⟨ψ m, ?_, ?_⟩
      · have h1 := ψ.map_rel_iff.mpr hm
        simpa [eS] using h1
      · simpa [eS] using hfwd hmw
    · rintro ⟨m, hm, hmw⟩
      have hbwd : ∀ {x y : V₂}, ReflTransGen (fun c d ↦ c ∉ S₂ ∧ D₂.Adj c d) x y →
          ReflTransGen (fun c d ↦ c ∉ S₁ ∧ D₁.Adj c d) (ψ.symm x) (ψ.symm y) := fun hxy ↦ by
        induction hxy with
        | refl => exact .refl
        | @tail p q _ hpq ih =>
          have h1 := hin (ψ.symm p); have h2 := hout (ψ.symm p)
          simp only [RelIso.apply_symm_apply] at h1 h2
          exact ih.tail ⟨by simpa [S₁, S₂, h1, h2] using hpq.1, ψ.symm.map_rel_iff.mpr hpq.2⟩
      refine ⟨ψ.symm m, ?_, ?_⟩
      · exact ψ.symm.map_rel_iff.mpr hm
      · exact hbwd hmw
  refine ⟨M', hM'dig, ?_, ?_, ⟨(N'.isoMapEquiv eS).symm.trans χ⟩⟩
  · simp only [M', mapEquiv_root]; exact (hf N'.root.1).trans hroot
  · intro x; simp only [M', mapEquiv_taxonVertex]; exact (hf (N'.taxonVertex x).1).trans (htax x)

private lemma displays_map_right {U : Type*} [Fintype U] [DecidableEq U]
    {N : PhylogeneticNetwork V X} {T₁ : PhylogeneticNetwork W X}
    {T₂ : PhylogeneticNetwork U X} (φ : T₁.Iso T₂) (h : N.Displays T₁) : N.Displays T₂ := by
  classical
  rw [displays_iff] at h ⊢
  rcases h with ⟨hT₁, U', D', hle, hrU, htU, hinU, N', hdig, hroot, htax, ⟨χ⟩⟩
  exact ⟨φ.isTree_iff.mp hT₁, U', D', hle, hrU, htU, hinU, N', hdig, hroot, htax, ⟨χ.trans φ⟩⟩

/-- `Displays` is invariant under isomorphism of the displayed tree. -/
theorem Displays.congr_right {U : Type*} [Fintype U] [DecidableEq U]
    {N : PhylogeneticNetwork V X} {T₁ : PhylogeneticNetwork W X}
    {T₂ : PhylogeneticNetwork U X} (φ : T₁.Iso T₂) : N.Displays T₁ ↔ N.Displays T₂ :=
  ⟨displays_map_right φ, displays_map_right φ.symm⟩

private lemma displays_map_left {U : Type*} [Fintype U] [DecidableEq U]
    {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    {T : PhylogeneticNetwork U X} (φ : N₁.Iso N₂) (h : N₁.Displays T) : N₂.Displays T := by
  classical
  rw [displays_iff] at h ⊢
  rcases h with ⟨hT, U₁, D₁, hle, hrU₁, htU₁, hinU₁, hsup⟩
  let U₂ : Set W := {w : W | φ.symm w ∈ U₁}
  let eU : U₁ ≃ U₂ :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨φ v, by simpa [U₂] using hv⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨φ.symm w, hw⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (φ.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (φ.apply_symm_apply w) }
  let D₂ : Digraph U₂ := ⟨fun x y ↦ D₁.Adj (eU.symm x) (eU.symm y)⟩
  let ψD : D₁.Iso D₂ := { toEquiv := eU, map_rel_iff' := fun {a b} ↦ by simp [D₂] }
  have hle₂ : ∀ u v : U₂, D₂.Adj u v → N₂.digraph.Adj u.1 v.1 := fun u v huv ↦ by
    have h1 : N₁.digraph.Adj (φ.symm u.1) (φ.symm v.1) := hle (eU.symm u) (eU.symm v) huv
    simpa using φ.adj_iff.mpr h1
  have hrU₂ : N₂.root ∈ U₂ := by simpa [U₂, φ.symm.map_root] using hrU₁
  have htU₂ : ∀ x : X, N₂.taxonVertex x ∈ U₂ := fun x ↦ by
    simpa [U₂, φ.symm.map_taxonVertex x] using htU₁ x
  have hinU₂ : ∀ w : U₂, w.1 ≠ N₂.root → D₂.inDegree w = 1 := fun w hw ↦ by
    have hne₁ : (eU.symm w).1 ≠ N₁.root := fun heq ↦ hw <| by
      have : φ (φ.symm w.1) = φ N₁.root := congrArg φ heq
      simpa [φ.map_root] using this
    have hdeg : D₂.inDegree (ψD (eU.symm w)) = D₁.inDegree (eU.symm w) := ψD.inDegree_eq _
    simpa [ψD] using hdeg.trans (hinU₁ (eU.symm w) hne₁)
  refine ⟨hT, U₂, D₂, hle₂, hrU₂, htU₂, hinU₂, ?_⟩
  have hsup' : ∃ (N' : PhylogeneticNetwork
      {v : U₁ // ¬ (D₁.inDegree v = 1 ∧ D₁.outDegree v = 1)} X),
      N'.digraph = suppressVertices D₁ {v : U₁ | ¬ (D₁.inDegree v = 1 ∧ D₁.outDegree v = 1)} ∧
      φ N'.root.1.1 = N₂.root ∧ (∀ x, φ (N'.taxonVertex x).1.1 = N₂.taxonVertex x) ∧
      Nonempty (N'.Iso T) := by
    rcases hsup with ⟨N', hdig, hroot, htax, hne⟩
    exact ⟨N', hdig, by rw [hroot, φ.map_root], fun x ↦ by rw [htax x, φ.map_taxonVertex x], hne⟩
  exact suppressed_transport_of_iso ψD (f₁ := fun u : U₁ ↦ φ u.1) (f₂ := fun w : U₂ ↦ w.1)
    (fun _ ↦ rfl) hsup'

/-- `Displays` is invariant under isomorphism of the ambient network. -/
theorem Displays.congr_left {U : Type*} [Fintype U] [DecidableEq U]
    {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    {T : PhylogeneticNetwork U X} (φ : N₁.Iso N₂) : N₁.Displays T ↔ N₂.Displays T :=
  ⟨displays_map_left φ, displays_map_left φ.symm⟩

end Displays

private lemma eq_of_inDegree_eq_one {V : Type*} [Fintype V] {D : Digraph V} {v p₁ p₂ : V}
    (hin : D.inDegree v = 1) (h₁ : D.Adj p₁ v) (h₂ : D.Adj p₂ v) : p₁ = p₂ :=
  (Set.ncard_le_one_iff (Set.toFinite _)).mp (by rw [← Digraph.inDegree_def, hin]) h₁ h₂

/-! ### Section 2: Switching-and-Pruning and Tree-Child Spanning Characterizations -/

section Characterizations
variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private lemma exists_suppressed_congr_set {U₁ U₂ : Set V} (hU : U₁ = U₂)
    {D₁ : Digraph U₁} {D₂ : Digraph U₂}
    (hD : ∀ u v : U₁, D₁.Adj u v ↔ D₂.Adj ⟨u.1, hU ▸ u.2⟩ ⟨v.1, hU ▸ v.2⟩)
    {r : V} {tax : X → V} {T : PhylogeneticNetwork W X} :
    (by
      classical
      exact ∃ (N' : PhylogeneticNetwork
          {v : U₁ // ¬ (D₁.inDegree v = 1 ∧ D₁.outDegree v = 1)} X),
        N'.digraph = suppressVertices D₁ {v : U₁ | ¬ (D₁.inDegree v = 1 ∧ D₁.outDegree v = 1)} ∧
        N'.root.1.1 = r ∧ (∀ x, (N'.taxonVertex x).1.1 = tax x) ∧ Nonempty (N'.Iso T)) →
    (by
      classical
      exact ∃ (N' : PhylogeneticNetwork
          {v : U₂ // ¬ (D₂.inDegree v = 1 ∧ D₂.outDegree v = 1)} X),
        N'.digraph = suppressVertices D₂ {v : U₂ | ¬ (D₂.inDegree v = 1 ∧ D₂.outDegree v = 1)} ∧
        N'.root.1.1 = r ∧ (∀ x, (N'.taxonVertex x).1.1 = tax x) ∧ Nonempty (N'.Iso T)) := by
  subst hU
  have hDeq : D₁ = D₂ := by ext u v; exact hD u v
  subst hDeq
  exact id

private lemma switching_inDegree_eq_one {N : PhylogeneticNetwork V X} {D_sw : Digraph V}
    (hret : ∀ v, N.IsReticulate v → D_sw.inDegree v = 1)
    (hnonret : ∀ u v, ¬ N.IsReticulate v → (D_sw.Adj u v ↔ N.digraph.Adj u v))
    {v : V} (hv : v ≠ N.root) : D_sw.inDegree v = 1 := by
  rcases N.vertex_cases v with rfl | hl | ht | hr
  · exact absurd rfl hv
  · have hset : D_sw.inNeighborSet v = N.digraph.inNeighborSet v := by
      ext u; exact hnonret u v hl.not_isReticulate
    rw [Digraph.inDegree_def, hset, ← Digraph.inDegree_def, hl.inDegree_eq_one]
  · have hset : D_sw.inNeighborSet v = N.digraph.inNeighborSet v := by
      ext u; exact hnonret u v ht.not_isReticulate
    rw [Digraph.inDegree_def, hset, ← Digraph.inDegree_def, ht.inDegree_eq_one]
  · exact hret v hr

/-- **Switching-and-pruning characterization of `Displays`**: `N` displays `T` if and only if
`T` is a tree and there exists a switching subdigraph `D_sw ≤ N.digraph` (retaining exactly one
incoming arc at every reticulate node and all incoming arcs at non-reticulate nodes) whose
restriction to the set `U` of vertices reaching some taxon leaf in `D_sw` suppresses all
indegree-`1`, outdegree-`1` vertices to a network isomorphic to `T`. -/
theorem displays_iff_switching_pruned (N : PhylogeneticNetwork V X) (T : PhylogeneticNetwork W X) :
    N.Displays T ↔ by
      classical
      exact T.IsTree ∧
        ∃ (D_sw : Digraph V), D_sw ≤ N.digraph ∧
          (∀ v, N.IsReticulate v → D_sw.inDegree v = 1) ∧
          (∀ u v, ¬ N.IsReticulate v → (D_sw.Adj u v ↔ N.digraph.Adj u v)) ∧
          let U : Set V := {v : V | ∃ x : X, ReflTransGen D_sw.Adj v (N.taxonVertex x)}
          let D' : Digraph U := D_sw.induce U
          ∃ (N' : PhylogeneticNetwork {v : U // ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)} X),
            N'.digraph =
              suppressVertices D' {v : U | ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)} ∧
            N'.root.1.1 = N.root ∧
            (∀ x, (N'.taxonVertex x).1.1 = N.taxonVertex x) ∧
            Nonempty (N'.Iso T) := by
  classical
  rw [displays_iff]
  constructor
  · rintro ⟨hT, U, D', hle, _hrU, htU, hinU, N', hdig, hroot, htax, ⟨χ⟩⟩
    have hD'acyc : D'.IsAcyclic := fun u huu ↦ by
      have hmap : ∀ {a b : U}, TransGen D'.Adj a b → TransGen N.digraph.Adj a.1 b.1 := fun h ↦ by
        induction h with
        | single hab => exact .single (hle _ _ hab)
        | tail _ hbc ih => exact ih.tail (hle _ _ hbc)
      exact N.isAcyclic u.1 (hmap huu)
    have hD'in_le : ∀ v : U, D'.inDegree v ≤ 1 := fun v ↦ by
      by_cases hvr : v.1 = N.root
      · have h0 : D'.inDegree v = 0 := Digraph.inDegree_eq_zero_iff.mpr fun u huv ↦ by
          have hadj : N.digraph.Adj u.1 N.root := hvr ▸ hle u v huv
          exact Digraph.inDegree_eq_zero_iff.mp N.inDegree_root u.1 hadj
        omega
      · rw [hinU v hvr]
    have hret_parent : ∀ v : V, N.IsReticulate v → ∃ p : V, N.digraph.Adj p v := fun v hv ↦
      Digraph.inDegree_pos_iff.mp (lt_trans Nat.zero_lt_one hv.one_lt_inDegree)
    let D_sw : Digraph V :=
      { Adj := fun x y ↦
          if hret : N.IsReticulate y then
            if hy : y ∈ U then ∃ hx : x ∈ U, D'.Adj ⟨x, hx⟩ ⟨y, hy⟩
            else x = (hret_parent y hret).choose
          else N.digraph.Adj x y }
    have hD_sw_le : D_sw ≤ N.digraph := fun x y hxy ↦ by
      dsimp only [D_sw] at hxy
      split_ifs at hxy with hret hy
      · rcases hxy with ⟨hx, hadj⟩; exact hle ⟨x, hx⟩ ⟨y, hy⟩ hadj
      · subst hxy; exact (hret_parent y hret).choose_spec
      · exact hxy
    have hD_sw_nonret : ∀ u v, ¬ N.IsReticulate v → (D_sw.Adj u v ↔ N.digraph.Adj u v) :=
      fun u v hv ↦ by simp [D_sw, hv]
    have hD_sw_ret : ∀ v, N.IsReticulate v → D_sw.inDegree v = 1 := fun v hv ↦ by
      rw [Digraph.inDegree_def]
      by_cases hvU : v ∈ U
      · have hset : D_sw.inNeighborSet v = Subtype.val '' D'.inNeighborSet ⟨v, hvU⟩ := by
          ext u
          simp only [Digraph.mem_inNeighborSet_iff, Set.mem_image, D_sw, hv, ↓reduceDIte, hvU]
          exact ⟨fun ⟨hu, hadj⟩ ↦ ⟨⟨u, hu⟩, hadj, rfl⟩, fun ⟨⟨u, hu⟩, hadj, hEq⟩ ↦ ⟨hEq ▸ hu,
            by subst hEq; exact hadj⟩⟩
        rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective, ← Digraph.inDegree_def]
        exact hinU ⟨v, hvU⟩ hv.ne_root
      · have hset : D_sw.inNeighborSet v = {(hret_parent v hv).choose} := by
          ext u; simp [Digraph.mem_inNeighborSet_iff, D_sw, hv, hvU]
        rw [hset, Set.ncard_singleton]
    have hD'_to_sw : ∀ u v : U, D'.Adj u v → D_sw.Adj u.1 v.1 := fun u v huv ↦ by
      dsimp only [D_sw]
      split_ifs with hret hv
      · exact ⟨u.2, huv⟩
      · exact absurd v.2 hv
      · exact hle u v huv
    have hsw_to_D' : ∀ {a b : V}, D_sw.Adj a b → (hb : b ∈ U) →
        ∃ ha : a ∈ U, D'.Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun {a b} hab hb ↦ by
      by_cases hbr : b = N.root
      · exfalso
        exact Digraph.inDegree_eq_zero_iff.mp N.inDegree_root a (hbr ▸ hD_sw_le hab)
      · by_cases hret : N.IsReticulate b
        · simpa [D_sw, hret, hb] using hab
        · have hin1 : D'.inDegree ⟨b, hb⟩ = 1 := hinU ⟨b, hb⟩ hbr
          obtain ⟨p, hp⟩ := Digraph.inDegree_pos_iff.mp (by rw [hin1]; decide)
          have hNb : N.digraph.inDegree b = 1 := by
            rcases N.vertex_cases b with rfl | hl | ht | hr
            exacts [absurd rfl hbr, hl.inDegree_eq_one, ht.inDegree_eq_one, absurd hr hret]
          have hap : a = p.1 := eq_of_inDegree_eq_one hNb (hD_sw_le hab) (hle p ⟨b, hb⟩ hp)
          exact ⟨hap ▸ p.2, by simpa [hap] using hp⟩
    let U_sw : Set V := {v : V | ∃ x : X, ReflTransGen D_sw.Adj v (N.taxonVertex x)}
    have hU_eq : U = U_sw := by
      ext v
      constructor
      · intro hvU
        obtain ⟨l, hl_sink, hvl⟩ := Digraph.IsAcyclic.exists_isSink_reflTransGen hD'acyc ⟨v, hvU⟩
        have hl0 : D'.outDegree l = 0 := Digraph.isSink_iff_outDegree_eq_zero.mp hl_sink
        let S : Set U := {u : U | ¬ (D'.inDegree u = 1 ∧ D'.outDegree u = 1)}
        have hlS : l ∈ S := fun h ↦ by rw [hl0] at h; exact absurd h.2 (by decide)
        have hN'out : N'.digraph.outDegree ⟨l, hlS⟩ = 0 := by
          rw [hdig, outDegree_suppressVertices_of_inDegree_le_one hD'acyc
            (fun u hu ↦ by simpa [S] using hu) hD'in_le ⟨l, hlS⟩, hl0]
        obtain ⟨x, hx, -⟩ := (isLeaf_iff.mpr hN'out).existsUnique_taxon
        have hlx : l.1 = N.taxonVertex x := by
          have := congrArg (fun z : {u : U // ¬ (D'.inDegree u = 1 ∧ D'.outDegree u = 1)} ↦ z.1.1)
            hx
          simpa [htax x] using this.symm
        have hreach : ReflTransGen D_sw.Adj v l.1 := by
          have hlift : ∀ {a b : U}, ReflTransGen D'.Adj a b → ReflTransGen D_sw.Adj a.1 b.1 :=
            fun h ↦ by
              induction h with
              | refl => exact .refl
              | tail _ hbc ih => exact ih.tail (hD'_to_sw _ _ hbc)
          exact hlift hvl
        exact ⟨x, hlx ▸ hreach⟩
      · rintro ⟨x, hvx⟩
        have hbwd : ∀ {a b : V}, ReflTransGen D_sw.Adj a b → b ∈ U → a ∈ U := fun hab ↦ by
          induction hab using ReflTransGen.head_induction_on with
          | refl => exact id
          | @head p q hpq _ ih => intro hb; exact (hsw_to_D' hpq (ih hb)).1
        exact hbwd hvx (htU x)
    have hD_eq : ∀ u v : U, D'.Adj u v ↔
        (D_sw.induce U_sw).Adj ⟨u.1, hU_eq ▸ u.2⟩ ⟨v.1, hU_eq ▸ v.2⟩ := fun u v ↦
      ⟨fun huv ↦ Digraph.induce_adj.mpr (hD'_to_sw u v huv), fun huv ↦ by
        obtain ⟨_, hadj⟩ := hsw_to_D' (Digraph.induce_adj.mp huv) v.2
        exact hadj⟩
    refine ⟨hT, D_sw, hD_sw_le, hD_sw_ret, hD_sw_nonret, ?_⟩
    exact exists_suppressed_congr_set hU_eq hD_eq ⟨N', hdig, hroot, htax, ⟨χ⟩⟩
  · rintro ⟨hT, D_sw, hle, hret, hnonret, N', hdig, hroot, htax, ⟨χ⟩⟩
    let U : Set V := {v : V | ∃ x : X, ReflTransGen D_sw.Adj v (N.taxonVertex x)}
    refine ⟨hT, U, D_sw.induce U, fun _ _ h ↦ hle (Digraph.induce_adj.mp h), ?_,
      fun x ↦ ⟨x, .refl⟩, ?_, N', hdig, hroot, htax, ⟨χ⟩⟩
    · exact hroot ▸ N'.root.1.2
    · intro v hv
      have hin1 : D_sw.inDegree v.1 = 1 := switching_inDegree_eq_one hret hnonret hv
      obtain ⟨p, hp⟩ := Digraph.inDegree_pos_iff.mp (by rw [hin1]; decide)
      obtain ⟨x, hvx⟩ := v.2
      have hpU : p ∈ U := ⟨x, .head hp hvx⟩
      rw [Digraph.inDegree_def]
      have hset : (D_sw.induce U).inNeighborSet v = {⟨p, hpU⟩} := by
        ext ⟨u, hu⟩
        simp only [Digraph.mem_inNeighborSet_iff, Digraph.induce_adj, Set.mem_singleton_iff,
          Subtype.mk.injEq]
        exact ⟨fun huv ↦ eq_of_inDegree_eq_one hin1 huv hp, fun hup ↦ hup ▸ hp⟩
      rw [hset, Set.ncard_singleton]

private lemma suppressed_induce_univ_iff {D : Digraph V} {U : Set V} (hU : U = Set.univ)
    {r : V} {tax : X → V} {T : PhylogeneticNetwork W X} :
    (by
      classical
      exact ∃ (N' : PhylogeneticNetwork
          {v : U // ¬ ((D.induce U).inDegree v = 1 ∧ (D.induce U).outDegree v = 1)} X),
        N'.digraph = suppressVertices (D.induce U)
          {v : U | ¬ ((D.induce U).inDegree v = 1 ∧ (D.induce U).outDegree v = 1)} ∧
        N'.root.1.1 = r ∧ (∀ x, (N'.taxonVertex x).1.1 = tax x) ∧ Nonempty (N'.Iso T)) ↔
    (by
      classical
      exact ∃ (N' : PhylogeneticNetwork
          {v : V // ¬ (D.inDegree v = 1 ∧ D.outDegree v = 1)} X),
        N'.digraph = suppressVertices D {v : V | ¬ (D.inDegree v = 1 ∧ D.outDegree v = 1)} ∧
        N'.root.1 = r ∧ (∀ x, (N'.taxonVertex x).1 = tax x) ∧ Nonempty (N'.Iso T)) := by
  classical
  let eU : U ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, hU.symm ▸ Set.mem_univ v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let ψ : (D.induce U).Iso D :=
    { toEquiv := eU
      map_rel_iff' := fun {_ _} ↦ Digraph.induce_adj.symm }
  exact ⟨suppressed_transport_of_iso ψ (f₁ := Subtype.val) (f₂ := id) (fun _ ↦ rfl),
    suppressed_transport_of_iso ψ.symm (f₁ := id) (f₂ := Subtype.val) (fun _ ↦ rfl)⟩

/-- **Tree-child spanning-switching characterization**: in a tree-child phylogenetic network `N`,
every switching subdigraph reaches a taxon leaf from every vertex, so `N.Displays T` holds if and
only if `T` is a tree obtained from an unpruned spanning switching `D' ≤ N.digraph` by suppressing
all indegree-`1`, outdegree-`1` vertices. -/
theorem IsTreeChild.displays_iff_spanning {N : PhylogeneticNetwork V X} (hTC : N.IsTreeChild)
    (T : PhylogeneticNetwork W X) :
    N.Displays T ↔ by
      classical
      exact T.IsTree ∧
        ∃ (D' : Digraph V), D' ≤ N.digraph ∧
          (∀ v, N.IsReticulate v → D'.inDegree v = 1) ∧
          (∀ u v, ¬ N.IsReticulate v → (D'.Adj u v ↔ N.digraph.Adj u v)) ∧
          ∃ (N' : PhylogeneticNetwork {v : V // ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)} X),
            N'.digraph =
              suppressVertices D' {v : V | ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)} ∧
            N'.root.1 = N.root ∧
            (∀ x, (N'.taxonVertex x).1 = N.taxonVertex x) ∧
            Nonempty (N'.Iso T) := by
  classical
  rw [displays_iff_switching_pruned]
  refine and_congr_right fun _ ↦ exists_congr fun D_sw ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hnonret ↦ ?_
  let R : Digraph V := ⟨fun u w ↦ N.digraph.Adj u w ∧ ¬ N.IsReticulate w⟩
  have hR_acyc : R.IsAcyclic := N.isAcyclic.anti fun _ _ h ↦ h.1
  have hU_univ : {v : V | ∃ x : X, ReflTransGen D_sw.Adj v (N.taxonVertex x)} = Set.univ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨l, hl_sink, hvl⟩ := Digraph.IsAcyclic.exists_isSink_reflTransGen hR_acyc v
    have hl_leaf : N.IsLeaf l := by
      by_contra hnl
      obtain ⟨c, hlc, hnret⟩ := isTreeChild_iff_exists_adj_not_isReticulate.mp hTC l hnl
      exact hl_sink c ⟨hlc, hnret⟩
    obtain ⟨x, hx, -⟩ := hl_leaf.existsUnique_taxon
    exact ⟨x, hx.symm ▸ ReflTransGen.mono (fun a b h ↦ (hnonret a b h.2).mpr h.1) v l hvl⟩
  exact suppressed_induce_univ_iff hU_univ

/-- A phylogenetic tree displays `T` if and only if it is isomorphic to `T`. -/
theorem IsTree.displays_iff_iso {N : PhylogeneticNetwork V X} (hN : N.IsTree)
    (T : PhylogeneticNetwork W X) : N.Displays T ↔ Nonempty (N.Iso T) := by
  classical
  let S : Set V := {v : V | ¬ (N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 1)}
  have hS_univ : ∀ v : V, v ∈ S := fun v ⟨hin, hout⟩ ↦ by
    rcases N.vertex_cases v with rfl | hl | ht | hret
    · rw [N.inDegree_root] at hin; omega
    · rw [isLeaf_iff.mp hl] at hout; exact Nat.zero_ne_one hout
    · rw [ht.outDegree_eq_two] at hout; exact absurd hout (by decide)
    · exact isTree_iff.mp hN v hret
  have hsup_eq : ∀ (a b : S), (suppressVertices N.digraph S).Adj a b ↔ N.digraph.Adj a.1 b.1 := by
    intro a b
    rw [suppressVertices_adj]
    refine ⟨fun ⟨m, ham, hmb⟩ ↦ ?_, fun hab ↦ ⟨b.1, hab, .refl⟩⟩
    rcases ReflTransGen.cases_head hmb with heq | ⟨_, ⟨hnot, _⟩, _⟩
    · exact heq ▸ ham
    · exact absurd (hS_univ m) hnot
  let e : V ≃ S := ⟨fun v ↦ ⟨v, hS_univ v⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [hN.isTreeChild.displays_iff_spanning]
  constructor
  · rintro ⟨-, D', _, -, hnonret, N', hdig, hroot, htax, ⟨χ⟩⟩
    have hD' : D' = N.digraph := by ext u v; exact hnonret u v (isTree_iff.mp hN v)
    subst hD'
    let ψ : N.Iso N' :=
      { toIso :=
          { toEquiv := e
            map_rel_iff' := fun {a b} ↦ by
              change N'.digraph.Adj (e a) (e b) ↔ N.digraph.Adj a b
              rw [hdig, hsup_eq]; rfl }
        map_root := Subtype.ext hroot.symm
        map_taxonVertex := fun x ↦ Subtype.ext (htax x).symm }
    exact ⟨ψ.trans χ⟩
  · rintro ⟨φ⟩
    refine ⟨φ.isTree_iff.mp hN, N.digraph, le_rfl, fun v hv ↦ absurd hv (isTree_iff.mp hN v),
      fun _ _ _ ↦ .rfl, N.mapEquiv e, ?_, by rw [mapEquiv_root]; rfl,
      fun x ↦ by rw [mapEquiv_taxonVertex]; rfl, ⟨(N.isoMapEquiv e).symm.trans φ⟩⟩
    ext a b; change (N.mapEquiv e).digraph.Adj a b ↔ (suppressVertices N.digraph S).Adj a b
    rw [mapEquiv_digraph_adj, hsup_eq]; rfl

/-- Every phylogenetic tree displays itself. -/
@[simp] theorem IsTree.displays_self {N : PhylogeneticNetwork V X} (hN : N.IsTree) :
    N.Displays N := (hN.displays_iff_iso N).mpr ⟨Iso.refl N⟩

end Characterizations

/-! ### Section 3: Concrete Positive, Negative, and Non-Tree-Child Separation Witnesses -/

section Witnesses

private lemma tcNet3_isReticulate_iff (v : Fin 8) : tcNet3.IsReticulate v ↔ v = 4 := by
  rw [isReticulate_iff]
  change 1 < (Digraph.mk' tcNet3Adj).inDegree v ↔ v = 4
  rw [Digraph.inDegree_eq_card_filter]; fin_cases v <;> decide

private def tcNet3SubAdj (u v : Fin 8) : Bool := tcNet3Adj u v && !(u == 3 && v == 4)

private lemma tcNet3Sub_tree12_check :
    ∀ u w : Fin 8, (u ≠ 3 ∧ u ≠ 4) → (w ≠ 3 ∧ w ≠ 4) →
      (tcNet3SubAdj u w || (tcNet3SubAdj u 3 && (w == 6)) || (tcNet3SubAdj u 4 && (w == 7))) =
        tree12Adj (if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 2
          else if u = 6 then 3 else if u = 5 then 4 else 5)
          (if w = 0 then 0 else if w = 1 then 1 else if w = 2 then 2
          else if w = 6 then 3 else if w = 5 then 4 else 5) := by decide

/-- `tcNet3` displays the 3-leaf binary tree `treeCherry12`. -/
theorem tcNet3_displays_treeCherry12 : tcNet3.Displays treeCherry12 := by
  classical
  rw [tcNet3_properties.2.1.displays_iff_spanning]
  have hle : Digraph.mk' tcNet3SubAdj ≤ tcNet3.digraph := fun u v h ↦ by
    change (Digraph.mk' tcNet3Adj).Adj u v; revert h; fin_cases u <;> fin_cases v <;> decide
  have hin4 : (Digraph.mk' tcNet3SubAdj).inDegree 4 = 1 := by
    rw [Digraph.inDegree_eq_card_filter]; decide
  have hnonret : ∀ u v : Fin 8, ¬ tcNet3.IsReticulate v →
      ((Digraph.mk' tcNet3SubAdj).Adj u v ↔ tcNet3.digraph.Adj u v) := fun u v hv ↦ by
    have hv4 : v ≠ 4 := fun h ↦ hv ((tcNet3_isReticulate_iff v).mpr h)
    change tcNet3SubAdj u v = true ↔ tcNet3Adj u v = true
    fin_cases v; all_goals first | exact absurd rfl hv4 | (fin_cases u <;> decide)
  have hdeg : ∀ v : Fin 8, ¬ ((Digraph.mk' tcNet3SubAdj).inDegree v = 1 ∧
      (Digraph.mk' tcNet3SubAdj).outDegree v = 1) ↔ v ≠ 3 ∧ v ≠ 4 := fun v ↦ by
    rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]; fin_cases v <;> decide
  let S : Set (Fin 8) := {v : Fin 8 | ¬ ((Digraph.mk' tcNet3SubAdj).inDegree v = 1 ∧
    (Digraph.mk' tcNet3SubAdj).outDegree v = 1)}
  have hmemS : ∀ v : Fin 8, v ∈ S ↔ v ≠ 3 ∧ v ≠ 4 := fun v ↦ by simpa [S] using hdeg v
  let toTree : Fin 8 → Fin 6 := fun v ↦
    if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2
    else if v = 6 then 3 else if v = 5 then 4 else 5
  let e : Fin 6 ≃ S :=
    { toFun := fun i ↦
        if i = 0 then ⟨0, (hmemS 0).mpr (by decide)⟩
        else if i = 1 then ⟨1, (hmemS 1).mpr (by decide)⟩
        else if i = 2 then ⟨2, (hmemS 2).mpr (by decide)⟩
        else if i = 3 then ⟨6, (hmemS 6).mpr (by decide)⟩
        else if i = 4 then ⟨5, (hmemS 5).mpr (by decide)⟩
        else ⟨7, (hmemS 7).mpr (by decide)⟩
      invFun := fun ⟨v, _⟩ ↦ toTree v
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        have h34 := (hmemS v).mp hv; apply Subtype.ext; fin_cases v <;> simp_all [toTree] }
  let N' := treeCherry12.mapEquiv e
  have hreach_iff : ∀ {m w : Fin 8}, w ∈ S →
      (ReflTransGen (fun a b ↦ a ∉ S ∧ (Digraph.mk' tcNet3SubAdj).Adj a b) m w ↔
        m = w ∨ (m = 3 ∧ w = 6) ∨ (m = 4 ∧ w = 7)) := fun {m w} hw ↦ by
    constructor
    · intro h; induction h using ReflTransGen.head_induction_on with
      | refl => exact .inl rfl
      | @head a b hab _ ih =>
        have ha34 : a = 3 ∨ a = 4 := by
          by_contra hnot; push Not at hnot; exact hab.1 ((hmemS a).mpr hnot)
        rcases ha34 with rfl | rfl
        · have hb6 : b = 6 := by have h' := hab.2; revert h'; fin_cases b <;> decide
          subst hb6; rcases ih with rfl | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
        · have hb7 : b = 7 := by have h' := hab.2; revert h'; fin_cases b <;> decide
          subst hb7; rcases ih with rfl | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [.refl, .single ⟨fun h ↦ ((hmemS 3).mp h).1 rfl, by decide⟩,
        .single ⟨fun h ↦ ((hmemS 4).mp h).2 rfl, by decide⟩]
  have hsup_eq : ∀ u w : S,
      (suppressVertices (Digraph.mk' tcNet3SubAdj) S).Adj u w ↔ N'.digraph.Adj u w := by
    intro ⟨u, hu⟩ ⟨w, hw⟩; rw [suppressVertices_adj, mapEquiv_digraph_adj]
    change (∃ m, tcNet3SubAdj u m = true ∧
        ReflTransGen (fun x y ↦ x ∉ S ∧ (Digraph.mk' tcNet3SubAdj).Adj x y) m w) ↔
      tree12Adj (toTree u) (toTree w) = true
    rw [← tcNet3Sub_tree12_check u w ((hmemS u).mp hu) ((hmemS w).mp hw)]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨m, hum, hmw⟩; rcases (hreach_iff hw).mp hmw with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl (.inl hum), .inl (.inr ⟨hum, rfl⟩), .inr ⟨hum, rfl⟩]
    · rintro ((hum | ⟨hum, rfl⟩) | ⟨hum, rfl⟩)
      exacts [⟨w, hum, .refl⟩, ⟨3, hum, (hreach_iff hw).mpr (.inr (.inl ⟨rfl, rfl⟩))⟩,
        ⟨4, hum, (hreach_iff hw).mpr (.inr (.inr ⟨rfl, rfl⟩))⟩]
  refine ⟨treeCherry12_properties.1, Digraph.mk' tcNet3SubAdj, hle,
    fun v hv ↦ (tcNet3_isReticulate_iff v).mp hv ▸ hin4, hnonret, N', ?_, ?_, ?_,
    ⟨(treeCherry12.isoMapEquiv e).symm⟩⟩
  · ext a b; exact (hsup_eq a b).symm
  · rw [mapEquiv_root]; rfl
  · intro x; rw [mapEquiv_taxonVertex]; fin_cases x <;> rfl

private lemma tcNet3_adj_step (a b : Fin 8) :
    tcNet3.digraph.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ (b = 2 ∨ b = 3)) ∨ (a = 2 ∧ (b = 4 ∨ b = 5)) ∨
      (a = 3 ∧ (b = 4 ∨ b = 6)) ∨ (a = 4 ∧ b = 7) := by
  change (Digraph.mk' tcNet3Adj).Adj a b ↔ _; fin_cases a <;> fin_cases b <;> decide

private lemma tree01_adj_step (a b : Fin 6) :
    treeCherry01.digraph.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ (b = 2 ∨ b = 5)) ∨ (a = 2 ∧ (b = 3 ∨ b = 4)) := by
  change (Digraph.mk' tree01Adj).Adj a b ↔ _; fin_cases a <;> fin_cases b <;> decide

/-- `tcNet3` does not display `treeCherry01` (leaves `0` and `1` cannot form a cherry in any
reticulation resolution of `tcNet3`). -/
theorem tcNet3_not_displays_treeCherry01 : ¬ tcNet3.Displays treeCherry01 := by
  classical
  intro h; rw [tcNet3_properties.2.1.displays_iff_spanning] at h
  rcases h with ⟨-, D', hle, hret, hnonret, N', hdig, _, htax, ⟨χ⟩⟩
  have hD' : ∀ {u v : Fin 8}, v ≠ 4 → tcNet3Adj u v = true → D'.Adj u v := fun hv4 huv ↦
    (hnonret _ _ (fun h ↦ hv4 ((tcNet3_isReticulate_iff _).mp h))).mpr huv
  have h01 : D'.Adj 0 1 := hD' (by decide) (by decide)
  have h12 : D'.Adj 1 2 := hD' (by decide) (by decide)
  have h13 : D'.Adj 1 3 := hD' (by decide) (by decide)
  have h47 : D'.Adj 4 7 := hD' (by decide) (by decide)
  let S := {v : Fin 8 | ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)}
  let w : S := χ.symm 2
  have hw_tax : N'.IsBelow (N'.taxonVertex 0) w ∧ N'.IsBelow (N'.taxonVertex 1) w := by
    refine ⟨?_, ?_⟩ <;>
    · rw [← χ.isBelow_iff, χ.map_taxonVertex, χ.apply_symm_apply 2]
      exact isBelow_of_adj ((tree01_adj_step 2 _).mpr (by decide))
  have hw_not2 : ¬ N'.IsBelow (N'.taxonVertex 2) w := fun h2 ↦ by
    rw [← χ.isBelow_iff] at h2; change treeCherry01.IsBelow (χ (N'.taxonVertex 2)) (χ w) at h2
    rw [χ.map_taxonVertex 2, χ.apply_symm_apply 2] at h2
    have hlt : ∀ {a b : Fin 6}, ReflTransGen treeCherry01.digraph.Adj a b → a = 2 →
        b = 2 ∨ b = 3 ∨ b = 4 := fun hab ↦ by
      induction hab with | refl => exact .inl | @tail x y _ hxy ih =>
        intro ha; rw [tree01_adj_step] at hxy; rcases ih ha with rfl | rfl | rfl <;> simp_all
    rw [isBelow_iff, show treeCherry01.taxonVertex 2 = 5 from by decide] at h2
    rcases hlt h2 rfl with h' | h' | h' <;> exact absurd h' (by decide)
  have hD'_6 : ReflTransGen D'.Adj w.1 6 := by
    have h1 : ReflTransGen N'.digraph.Adj w (N'.taxonVertex 0) := isBelow_iff.mp hw_tax.1
    rw [hdig, reflTransGen_suppressVertices_iff, htax 0,
      show tcNet3.taxonVertex 0 = 6 from by decide] at h1; exact h1
  have hD'_5 : ReflTransGen D'.Adj w.1 5 := by
    have h1 : ReflTransGen N'.digraph.Adj w (N'.taxonVertex 1) := isBelow_iff.mp hw_tax.2
    rw [hdig, reflTransGen_suppressVertices_iff, htax 1,
      show tcNet3.taxonVertex 1 = 5 from by decide] at h1; exact h1
  have hD'_not7 : ¬ ReflTransGen D'.Adj w.1 7 := fun h7 ↦ hw_not2 <| isBelow_iff.mpr <| by
    rw [hdig, reflTransGen_suppressVertices_iff, htax 2,
      show tcNet3.taxonVertex 2 = 7 from by decide]; exact h7
  have hanc : ∀ {a b : Fin 8}, ReflTransGen tcNet3.digraph.Adj a b →
      (b = 6 → a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 6) ∧
      (b = 5 → a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 5) := fun hab ↦ by
    induction hab using ReflTransGen.head_induction_on with
    | refl => exact ⟨fun hb ↦ .inr (.inr (.inr hb)), fun hb ↦ .inr (.inr (.inr hb))⟩
    | @head x y hxy _ ih =>
      rw [tcNet3_adj_step] at hxy
      exact ⟨fun hb ↦ by rcases ih.1 hb with rfl | rfl | rfl | rfl <;> simp_all,
        fun hb ↦ by rcases ih.2 hb with rfl | rfl | rfl | rfl <;> simp_all⟩
  have hw01 : w.1 = 0 ∨ w.1 = 1 := by
    rcases (hanc (ReflTransGen.mono (fun _ _ h ↦ hle h) w.1 6 hD'_6)).1 rfl with h | h | h | h <;>
    rcases (hanc (ReflTransGen.mono (fun _ _ h ↦ hle h) w.1 5 hD'_5)).2 rfl with h' | h' | h' | h'
    all_goals first | exact .inl h | exact .inr h | omega
  have h4in : D'.inDegree 4 = 1 := hret 4 ((tcNet3_isReticulate_iff 4).mpr rfl)
  rw [Digraph.inDegree_def] at h4in
  obtain ⟨p, hp⟩ := (Set.ncard_pos (Set.toFinite (D'.inNeighborSet 4))).mp (by rw [h4in]; decide)
  have hp4 := hle hp; rw [tcNet3_adj_step] at hp4
  have hp23 : p = 2 ∨ p = 3 := by rcases hp4 with h' | h' | h' | h' | h' <;> simp_all
  rcases hw01 with hw0 | hw1
  · rw [hw0] at hD'_not7; apply hD'_not7
    rcases hp23 with rfl | rfl
    exacts [.head h01 (.head h12 (.head hp (.single h47))),
      .head h01 (.head h13 (.head hp (.single h47)))]
  · rw [hw1] at hD'_not7; apply hD'_not7
    rcases hp23 with rfl | rfl
    exacts [.head h12 (.head hp (.single h47)), .head h13 (.head hp (.single h47))]

/-- Adjacency predicate for the 4-leaf stacked-reticulation network `stackedNet4`:
`0 → 1`, `1 → {2, 3}`, `2 → {6, 8}`, `3 → {4, 5}`, `4 → {6, 9}`, `5 → {7, 10}`,
`6 → 7`, `7 → 11`. -/
def stackedNet4Adj (u v : Fin 12) : Bool :=
  (u == 0 && v == 1) || (u == 1 && (v == 2 || v == 3)) || (u == 2 && (v == 6 || v == 8)) ||
  (u == 3 && (v == 4 || v == 5)) || (u == 4 && (v == 6 || v == 9)) ||
  (u == 5 && (v == 7 || v == 10)) || (u == 6 && v == 7) || (u == 7 && v == 11)

/-- A concrete 4-leaf, 2-reticulation binary phylogenetic network with stacked reticulations
`6 → 7` (hence not tree-child) and leaves `8 ↦ 0`, `9 ↦ 1`, `10 ↦ 2`, `11 ↦ 3`. -/
def stackedNet4 : PhylogeneticNetwork (Fin 12) (Fin 4) :=
  mkFinNetwork stackedNet4Adj 0
    (fun v ↦ if v = 8 then 0 else if v = 9 then 1 else if v = 10 then 2 else 3)
    (fun x ↦ if x = 0 then 8 else if x = 1 then 9 else if x = 2 then 10 else 11) (by decide)

/-- Adjacency predicate for the 4-leaf caterpillar tree `caterpillarTree4`:
`0 → 1`, `1 → {2, 4}`, `2 → {3, 5}`, `3 → {6, 7}`. -/
def caterpillarTree4Adj (u v : Fin 8) : Bool :=
  (u == 0 && v == 1) || (u == 1 && (v == 2 || v == 4)) ||
  (u == 2 && (v == 3 || v == 5)) || (u == 3 && (v == 6 || v == 7))

/-- A concrete 4-leaf binary caterpillar tree on `Fin 4` with leaves `4 ↦ 0`, `5 ↦ 1`, `6 ↦ 2`,
`7 ↦ 3`. -/
def caterpillarTree4 : PhylogeneticNetwork (Fin 8) (Fin 4) :=
  mkFinNetwork caterpillarTree4Adj 0
    (fun v ↦ if v = 4 then 0 else if v = 5 then 1 else if v = 6 then 2 else 3)
    (fun x ↦ if x = 0 then 4 else if x = 1 then 5 else if x = 2 then 6 else 7) (by decide)

private lemma stackedNet4_isReticulate_iff (v : Fin 12) :
    stackedNet4.IsReticulate v ↔ v = 6 ∨ v = 7 := by
  rw [isReticulate_iff]
  change 1 < (Digraph.mk' stackedNet4Adj).inDegree v ↔ v = 6 ∨ v = 7
  rw [Digraph.inDegree_eq_card_filter]; fin_cases v <;> decide

/-- `stackedNet4` is not tree-child because reticulate node `6` has unique child `7`, which is
also reticulate. -/
theorem stackedNet4_not_isTreeChild : ¬ stackedNet4.IsTreeChild := fun hTC ↦
  hTC.uniqueChild_of_reticulate_not_reticulate ((stackedNet4_isReticulate_iff 6).mpr (.inl rfl))
    (by decide : (Digraph.mk' stackedNet4Adj).Adj 6 7)
    ((stackedNet4_isReticulate_iff 7).mpr (.inr rfl))

private lemma caterpillarTree4_isTree : caterpillarTree4.IsTree := isTree_iff.mpr fun v hv ↦ by
  have hlt : 1 < (Digraph.mk' caterpillarTree4Adj).inDegree v := hv.one_lt_inDegree
  rw [Digraph.inDegree_eq_card_filter] at hlt; fin_cases v <;> revert hlt <;> decide

private lemma stackedNet4_induce_caterpillar_check :
    ∀ u w : Fin 12,
      (u ≠ 2 ∧ u ≠ 4 ∧ u ≠ 6 ∧ u ≠ 7) → (w ≠ 2 ∧ w ≠ 4 ∧ w ≠ 6 ∧ w ≠ 7) →
      (stackedNet4Adj u w || (stackedNet4Adj u 2 && (w == 8)) ||
        (stackedNet4Adj u 4 && (w == 9)) || (stackedNet4Adj u 7 && (w == 11))) =
      caterpillarTree4Adj
        (if u = 0 then 0 else if u = 1 then 1 else if u = 3 then 2 else if u = 5 then 3
          else if u = 8 then 4 else if u = 9 then 5 else if u = 10 then 6 else 7)
        (if w = 0 then 0 else if w = 1 then 1 else if w = 3 then 2 else if w = 5 then 3
          else if w = 8 then 4 else if w = 9 then 5 else if w = 10 then 6 else 7) := by decide

private def stackedNet4InCard (v : Fin 12) : ℕ :=
  #{u : Fin 12 | u ≠ 6 ∧ stackedNet4Adj u v = true}

private def stackedNet4OutCard (v : Fin 12) : ℕ :=
  #{w : Fin 12 | w ≠ 6 ∧ stackedNet4Adj v w = true}

/-- `stackedNet4` displays `caterpillarTree4` (obtained by pruning the stacked reticulation `6`
and suppressing the resulting degree-2 vertices `2`, `4`, `7`). -/
theorem stackedNet4_displays_caterpillarTree4 : stackedNet4.Displays caterpillarTree4 := by
  classical
  rw [displays_iff]
  let U : Set (Fin 12) := {v : Fin 12 | v ≠ 6}
  let D' : Digraph U := stackedNet4.digraph.induce U
  have hD'_in : ∀ [Fintype U] (v : U), D'.inDegree v = stackedNet4InCard v.1 := by
    intro _ ⟨v, hv⟩
    rw [Digraph.inDegree_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, stackedNet4InCard,
      ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨u, hu⟩, huv⟩ ↦
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, Digraph.induce_adj.mp huv⟩⟩
        invFun := fun ⟨u, hu⟩ ↦
          ⟨⟨u, (Finset.mem_filter.mp hu).2.1⟩,
            Digraph.induce_adj.mpr (Finset.mem_filter.mp hu).2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hD'_out : ∀ [Fintype U] (v : U), D'.outDegree v = stackedNet4OutCard v.1 := by
    intro _ ⟨v, hv⟩
    rw [Digraph.outDegree_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, stackedNet4OutCard,
      ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨w, hw⟩, hvw⟩ ↦
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, Digraph.induce_adj.mp hvw⟩⟩
        invFun := fun ⟨w, hw⟩ ↦
          ⟨⟨w, (Finset.mem_filter.mp hw).2.1⟩,
            Digraph.induce_adj.mpr (Finset.mem_filter.mp hw).2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  let instU : Fintype U :=
    @Subtype.fintype (Fin 12) (Membership.mem U) (fun a ↦ Classical.propDecidable (a ∈ U)) _
  refine ⟨caterpillarTree4_isTree, U, D', fun _ _ h ↦ Digraph.induce_adj.mp h, by decide,
    fun x ↦ by fin_cases x <;> decide, ?_, ?_⟩
  · rintro ⟨v, hv⟩ hvr
    rw [@hD'_in instU ⟨v, hv⟩]
    dsimp only at hvr ⊢
    change v ≠ 0 at hvr
    fin_cases v
    all_goals first | exact absurd rfl hvr | exact absurd rfl hv | decide
  · let S : Set U :=
      {v : U | ¬ (@Digraph.inDegree U instU D' v = 1 ∧ @Digraph.outDegree U instU D' v = 1)}
    have hmemS : ∀ v : U, v ∈ S ↔ v.1 ≠ 2 ∧ v.1 ≠ 4 ∧ v.1 ≠ 7 := by
      rintro ⟨v, hv⟩
      simp only [S, Set.mem_ofPred_eq, @hD'_in instU ⟨v, hv⟩, @hD'_out instU ⟨v, hv⟩]
      fin_cases v
      all_goals first | exact absurd rfl hv | decide
    let toTree : Fin 12 → Fin 8 := fun v ↦
      if v = 0 then 0 else if v = 1 then 1 else if v = 3 then 2 else if v = 5 then 3
      else if v = 8 then 4 else if v = 9 then 5 else if v = 10 then 6 else 7
    let mkS (v : Fin 12) (h6 : v ≠ 6) (h247 : v ≠ 2 ∧ v ≠ 4 ∧ v ≠ 7) : S :=
      ⟨⟨v, h6⟩, (hmemS ⟨v, h6⟩).mpr h247⟩
    let e : Fin 8 ≃ S :=
      { toFun := fun i ↦
          if i = 0 then mkS 0 (by decide) (by decide)
          else if i = 1 then mkS 1 (by decide) (by decide)
          else if i = 2 then mkS 3 (by decide) (by decide)
          else if i = 3 then mkS 5 (by decide) (by decide)
          else if i = 4 then mkS 8 (by decide) (by decide)
          else if i = 5 then mkS 9 (by decide) (by decide)
          else if i = 6 then mkS 10 (by decide) (by decide)
          else mkS 11 (by decide) (by decide)
        invFun := fun ⟨⟨v, _⟩, _⟩ ↦ toTree v
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨⟨v, hv6⟩, hvS⟩ ↦ by
          have h247 := (hmemS ⟨v, hv6⟩).mp hvS
          apply Subtype.ext; apply Subtype.ext
          fin_cases v
          · rfl
          · rfl
          · exact absurd rfl h247.1
          · rfl
          · exact absurd rfl h247.2.1
          · rfl
          · exact absurd rfl hv6
          · exact absurd rfl h247.2.2
          · rfl
          · rfl
          · rfl
          · rfl }
    let N' := caterpillarTree4.mapEquiv e
    have hreach_iff : ∀ {m w : U}, w ∈ S →
        (ReflTransGen (fun a b : U ↦ a ∉ S ∧ D'.Adj a b) m w ↔
          m.1 = w.1 ∨ (m.1 = 2 ∧ w.1 = 8) ∨ (m.1 = 4 ∧ w.1 = 9) ∨ (m.1 = 7 ∧ w.1 = 11)) := by
      intro m w _hw
      constructor
      · intro h
        induction h using ReflTransGen.head_induction_on with
        | refl => exact .inl rfl
        | @head a b hab _ ih =>
          have ha247 : a.1 = 2 ∨ a.1 = 4 ∨ a.1 = 7 := by
            by_contra hnot; push Not at hnot
            exact hab.1 ((hmemS a).mpr hnot)
          have hab_adj : stackedNet4Adj a.1 b.1 = true := Digraph.induce_adj.mp hab.2
          rcases ha247 with ha2 | ha4 | ha7
          · have hb8 : b.1 = 8 := by
              have h1 : stackedNet4Adj 2 b.1 = true := ha2 ▸ hab_adj
              have h6 : b.1 ≠ 6 := b.2
              rcases b with ⟨bv, _⟩; dsimp only at h1 h6 ⊢
              revert h1 h6; fin_cases bv <;> decide
            rcases ih with hbw | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact .inr (.inl ⟨ha2, hbw.symm.trans hb8⟩)
            · exact absurd (hb8.symm.trans h) (by decide)
            · exact absurd (hb8.symm.trans h) (by decide)
            · exact absurd (hb8.symm.trans h) (by decide)
          · have hb9 : b.1 = 9 := by
              have h1 : stackedNet4Adj 4 b.1 = true := ha4 ▸ hab_adj
              have h6 : b.1 ≠ 6 := b.2
              rcases b with ⟨bv, _⟩; dsimp only at h1 h6 ⊢
              revert h1 h6; fin_cases bv <;> decide
            rcases ih with hbw | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact .inr (.inr (.inl ⟨ha4, hbw.symm.trans hb9⟩))
            · exact absurd (hb9.symm.trans h) (by decide)
            · exact absurd (hb9.symm.trans h) (by decide)
            · exact absurd (hb9.symm.trans h) (by decide)
          · have hb11 : b.1 = 11 := by
              have h1 : stackedNet4Adj 7 b.1 = true := ha7 ▸ hab_adj
              have h6 : b.1 ≠ 6 := b.2
              rcases b with ⟨bv, _⟩; dsimp only at h1 h6 ⊢
              revert h1 h6; fin_cases bv <;> decide
            rcases ih with hbw | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact .inr (.inr (.inr ⟨ha7, hbw.symm.trans hb11⟩))
            · exact absurd (hb11.symm.trans h) (by decide)
            · exact absurd (hb11.symm.trans h) (by decide)
            · exact absurd (hb11.symm.trans h) (by decide)
      · rintro (hmw | ⟨hm2, hw8⟩ | ⟨hm4, hw9⟩ | ⟨hm7, hw11⟩)
        · exact Subtype.ext hmw ▸ .refl
        · have hne : m ∉ S := fun h ↦ ((hmemS m).mp h).1 hm2
          have hadj : D'.Adj m w := Digraph.induce_adj.mpr (by
            change stackedNet4Adj m.1 w.1 = true; rw [hm2, hw8]; decide)
          exact .single ⟨hne, hadj⟩
        · have hne : m ∉ S := fun h ↦ ((hmemS m).mp h).2.1 hm4
          have hadj : D'.Adj m w := Digraph.induce_adj.mpr (by
            change stackedNet4Adj m.1 w.1 = true; rw [hm4, hw9]; decide)
          exact .single ⟨hne, hadj⟩
        · have hne : m ∉ S := fun h ↦ ((hmemS m).mp h).2.2 hm7
          have hadj : D'.Adj m w := Digraph.induce_adj.mpr (by
            change stackedNet4Adj m.1 w.1 = true; rw [hm7, hw11]; decide)
          exact .single ⟨hne, hadj⟩
    have hsup_eq : ∀ u w : S, (suppressVertices D' S).Adj u w ↔ N'.digraph.Adj u w := by
      rintro ⟨⟨u, hu6⟩, huS⟩ ⟨⟨w, hw6⟩, hwS⟩
      rw [suppressVertices_adj, mapEquiv_digraph_adj]
      have hu_all : u ≠ 2 ∧ u ≠ 4 ∧ u ≠ 6 ∧ u ≠ 7 :=
        let h := (hmemS ⟨u, hu6⟩).mp huS; ⟨h.1, h.2.1, hu6, h.2.2⟩
      have hw_all : w ≠ 2 ∧ w ≠ 4 ∧ w ≠ 6 ∧ w ≠ 7 :=
        let h := (hmemS ⟨w, hw6⟩).mp hwS; ⟨h.1, h.2.1, hw6, h.2.2⟩
      have hstep_adj : ∀ m : U, D'.Adj ⟨u, hu6⟩ m ↔ stackedNet4Adj u m.1 = true := fun m ↦
        Digraph.induce_adj
      simp only [hstep_adj]
      change (∃ m : U, stackedNet4Adj u m.1 = true ∧
          ReflTransGen (fun x y : U ↦ x ∉ S ∧ D'.Adj x y) m ⟨w, hw6⟩) ↔
        caterpillarTree4Adj (toTree u) (toTree w) = true
      rw [← stackedNet4_induce_caterpillar_check u w hu_all hw_all]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨m, hum, hmw⟩
        rcases (hreach_iff hwS).mp hmw with hEq | ⟨hm2, hw8⟩ | ⟨hm4, hw9⟩ | ⟨hm7, hw11⟩
        · dsimp only at hEq; exact .inl (.inl (.inl (hEq ▸ hum)))
        · exact .inl (.inl (.inr ⟨hm2 ▸ hum, hw8⟩))
        · exact .inl (.inr ⟨hm4 ▸ hum, hw9⟩)
        · exact .inr ⟨hm7 ▸ hum, hw11⟩
      · rintro (((huw | ⟨hu2, rfl⟩) | ⟨hu4, rfl⟩) | ⟨hu7, rfl⟩)
        · exact ⟨⟨w, hw6⟩, huw, .refl⟩
        · exact ⟨⟨2, by decide⟩, hu2, (hreach_iff hwS).mpr (.inr (.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨⟨4, by decide⟩, hu4, (hreach_iff hwS).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩
        · exact ⟨⟨7, by decide⟩, hu7, (hreach_iff hwS).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩
    refine ⟨N', ?_, ?_, ?_, ⟨(caterpillarTree4.isoMapEquiv e).symm⟩⟩
    · ext a b; exact (hsup_eq a b).symm
    · rw [mapEquiv_root]; rfl
    · intro x; rw [mapEquiv_taxonVertex]; fin_cases x <;> rfl

private lemma stackedNet4_adj_step (a b : Fin 12) :
    stackedNet4.digraph.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ (b = 2 ∨ b = 3)) ∨ (a = 2 ∧ (b = 6 ∨ b = 8)) ∨
      (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (a = 4 ∧ (b = 6 ∨ b = 9)) ∨
      (a = 5 ∧ (b = 7 ∨ b = 10)) ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 11) := by
  change (Digraph.mk' stackedNet4Adj).Adj a b ↔ _; fin_cases a <;> fin_cases b <;> decide

private lemma caterpillarTree4_adj_step (a b : Fin 8) :
    caterpillarTree4.digraph.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ (b = 2 ∨ b = 4)) ∨
      (a = 2 ∧ (b = 3 ∨ b = 5)) ∨ (a = 3 ∧ (b = 6 ∨ b = 7)) := by
  change (Digraph.mk' caterpillarTree4Adj).Adj a b ↔ _; fin_cases a <;> fin_cases b <;> decide

/-- **Non-tree-child separation witness**: no unpruned spanning switching of `stackedNet4`
suppresses to `caterpillarTree4`, even though `stackedNet4.Displays caterpillarTree4`. Thus
sink pruning (equivalently, subdivision display on a subset `U ⊆ V`) is strictly necessary
outside the tree-child class. -/
theorem stackedNet4_not_spanning_caterpillarTree4 :
    ¬ (by
      classical
      exact ∃ (D' : Digraph (Fin 12)), D' ≤ stackedNet4.digraph ∧
        (∀ v, stackedNet4.IsReticulate v → D'.inDegree v = 1) ∧
        (∀ u v, ¬ stackedNet4.IsReticulate v → (D'.Adj u v ↔ stackedNet4.digraph.Adj u v)) ∧
        ∃ (N' : PhylogeneticNetwork
            {v : Fin 12 // ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)} (Fin 4)),
          N'.digraph =
            suppressVertices D' {v : Fin 12 | ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)} ∧
          N'.root.1 = stackedNet4.root ∧
          (∀ x, (N'.taxonVertex x).1 = stackedNet4.taxonVertex x) ∧
          Nonempty (N'.Iso caterpillarTree4)) := by
  classical
  rintro ⟨D', hle, hret, hnonret, N', hdig, _, htax, ⟨χ⟩⟩
  have hD' : ∀ {u v : Fin 12}, v ≠ 6 → v ≠ 7 → stackedNet4Adj u v = true → D'.Adj u v :=
    fun hv6 hv7 huv ↦
      (hnonret _ _ (fun h ↦ ((stackedNet4_isReticulate_iff _).mp h).elim hv6 hv7)).mpr huv
  have h01 : D'.Adj 0 1 := hD' (by decide) (by decide) (by decide)
  have h13 : D'.Adj 1 3 := hD' (by decide) (by decide) (by decide)
  have h34 : D'.Adj 3 4 := hD' (by decide) (by decide) (by decide)
  have h49 : D'.Adj 4 9 := hD' (by decide) (by decide) (by decide)
  let S : Set (Fin 12) := {v : Fin 12 | ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)}
  let w : S := χ.symm 3
  have hw_tax : N'.IsBelow (N'.taxonVertex 2) w ∧ N'.IsBelow (N'.taxonVertex 3) w := by
    refine ⟨?_, ?_⟩ <;>
    · rw [← χ.isBelow_iff, χ.map_taxonVertex, χ.apply_symm_apply 3]
      exact isBelow_of_adj ((caterpillarTree4_adj_step 3 _).mpr (by decide))
  have hw_not1 : ¬ N'.IsBelow (N'.taxonVertex 1) w := fun h1 ↦ by
    rw [← χ.isBelow_iff] at h1
    change caterpillarTree4.IsBelow (χ (N'.taxonVertex 1)) (χ w) at h1
    rw [χ.map_taxonVertex 1, χ.apply_symm_apply 3] at h1
    have hlt : ∀ {a b : Fin 8}, ReflTransGen caterpillarTree4.digraph.Adj a b → a = 3 →
        b = 3 ∨ b = 6 ∨ b = 7 := fun hab ↦ by
      induction hab with
      | refl => exact .inl
      | @tail x y _ hxy ih =>
        intro ha; rw [caterpillarTree4_adj_step] at hxy
        rcases ih ha with rfl | rfl | rfl <;> simp_all
    rw [isBelow_iff, show caterpillarTree4.taxonVertex 1 = 5 from by decide] at h1
    rcases hlt h1 rfl with h' | h' | h' <;> exact absurd h' (by decide)
  have hD'_10 : ReflTransGen D'.Adj w.1 10 := by
    have h1 : ReflTransGen N'.digraph.Adj w (N'.taxonVertex 2) := isBelow_iff.mp hw_tax.1
    rw [hdig, reflTransGen_suppressVertices_iff, htax 2,
      show stackedNet4.taxonVertex 2 = 10 from by decide] at h1; exact h1
  have hD'_11 : ReflTransGen D'.Adj w.1 11 := by
    have h1 : ReflTransGen N'.digraph.Adj w (N'.taxonVertex 3) := isBelow_iff.mp hw_tax.2
    rw [hdig, reflTransGen_suppressVertices_iff, htax 3,
      show stackedNet4.taxonVertex 3 = 11 from by decide] at h1; exact h1
  have hD'_not9 : ¬ ReflTransGen D'.Adj w.1 9 := fun h9 ↦ hw_not1 <| isBelow_iff.mpr <| by
    rw [hdig, reflTransGen_suppressVertices_iff, htax 1,
      show stackedNet4.taxonVertex 1 = 9 from by decide]; exact h9
  have hanc10 : ∀ {a b : Fin 12}, ReflTransGen stackedNet4.digraph.Adj a b → b = 10 →
      a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 10 := fun hab ↦ by
    induction hab using ReflTransGen.head_induction_on with
    | refl => exact fun hb ↦ .inr (.inr (.inr (.inr hb)))
    | @head x y hxy _ ih =>
      intro hb; rw [stackedNet4_adj_step] at hxy
      rcases ih hb with rfl | rfl | rfl | rfl | rfl <;> simp_all
  have hw5 : w.1 = 5 := by
    rcases hanc10 (ReflTransGen.mono (fun _ _ h ↦ hle h) w.1 10 hD'_10) rfl with
      h | h | h | h | h
    · exact absurd (.head h01 (.head h13 (.head h34 (.single h49)))) (h ▸ hD'_not9)
    · exact absurd (.head h13 (.head h34 (.single h49))) (h ▸ hD'_not9)
    · exact absurd (.head h34 (.single h49)) (h ▸ hD'_not9)
    · exact h
    · exfalso
      rw [h] at hD'_11
      rcases ReflTransGen.cases_head hD'_11 with h10 | ⟨c, h10c, -⟩
      · exact absurd h10 (by decide)
      · have h' := hle h10c; rw [stackedNet4_adj_step] at h'; simp_all
  have h57 : D'.Adj 5 7 := by
    rw [hw5] at hD'_11
    rcases ReflTransGen.cases_head hD'_11 with h5 | ⟨c, h5c, hc11⟩
    · exact absurd h5 (by decide)
    · have h' := hle h5c; rw [stackedNet4_adj_step] at h'
      have hc710 : c = 7 ∨ c = 10 := by simp_all
      rcases hc710 with rfl | rfl
      · exact h5c
      · exfalso
        rcases ReflTransGen.cases_head hc11 with h10 | ⟨d, h10d, -⟩
        · exact absurd h10 (by decide)
        · have h'' := hle h10d; rw [stackedNet4_adj_step] at h''; simp_all
  have hnot67 : ¬ D'.Adj 6 7 := fun h67 ↦ by
    have h7in : D'.inDegree 7 = 1 := hret 7 ((stackedNet4_isReticulate_iff 7).mpr (.inr rfl))
    have h65 : (6 : Fin 12) = 5 := eq_of_inDegree_eq_one h7in h67 h57
    exact absurd h65 (by decide)
  have h6_no_out : ∀ m : Fin 12, ¬ D'.Adj 6 m := fun m h6m ↦ by
    have h' := hle h6m; rw [stackedNet4_adj_step] at h'
    have hm7 : m = 7 := by simp_all
    exact hnot67 (hm7 ▸ h6m)
  have h6_out0 : D'.outDegree 6 = 0 := Digraph.outDegree_eq_zero_iff.mpr h6_no_out
  have h6S : (6 : Fin 12) ∈ S := fun h ↦ by rw [h6_out0] at h; exact absurd h.2 (by decide)
  have h6_leaf : N'.IsLeaf ⟨6, h6S⟩ := by
    rw [isLeaf_iff, hdig, Digraph.outDegree_eq_zero_iff]
    intro z hz; rw [suppressVertices_adj] at hz; rcases hz with ⟨m, h6m, -⟩
    exact h6_no_out m h6m
  obtain ⟨x, hx, -⟩ := h6_leaf.existsUnique_taxon
  have h6x : stackedNet4.taxonVertex x = 6 := by
    rw [← htax x, hx]
  fin_cases x <;> exact absurd h6x (by decide)

end Witnesses

end PaperLib.PhylogeneticNetwork
