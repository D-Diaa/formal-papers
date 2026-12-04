module

public import Mathlib.Algebra.BigOperators.Finprod
public import PaperLib.Combinatorics.SimpleGraph.KTree.Defs
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
import Mathlib.Data.Set.Card.Arithmetic

/-!
# k-Tree Clique Decomposition and Centroid Cliques

Clique-based decomposition theory for $k$-trees on canonical `SimpleGraph` carriers:

1. **Induced sub-$k$-tree closure (`SimpleGraph.top_induce_eq_of_isInduced`,
   `SimpleGraph.inf_eq_top_induce`, `SimpleGraph.isSubKTree_top_induce_clique`,
   `SimpleGraph.subgraph_induce_coe_isSubKTree`,
   `SimpleGraph.isSubKTree_induce_insert_of_clique_nb`,
   `SimpleGraph.isSubKTree_induce_union_of_closed`)**: inducedness, clique bases, single-vertex
   attachments, and closed gluings across shared $k$-cliques.
2. **Centroid $(k + 1)$-cliques (`SimpleGraph.IsInductiveKTree.exists_centroid_clique`)**: every
   $k$-tree on at least $k + 1$ vertices contains a $(k + 1)$-clique $S$ whose deletion leaves
   connected components each of cardinality at most $\lfloor (|V| - k) / 2 \rfloor$.
3. **Clique-star branch decomposition (`SimpleGraph.kCliqueNeighbors`, `SimpleGraph.adjKClique`,
   `SimpleGraph.kCliqueBranch`, `SimpleGraph.kCliqueArm`)**: around any $k$-clique $C$, the
   vertices outside $C$ partition into the common neighbors $v \in N_G(C)$ and the branches attached
   to adjacent $k$-cliques $\{v\} \cup (C \setminus \{c\})$ ($c \in C$). Every sub-$k$-tree
   containing $C$ decomposes canonically across these branches with an exact vertex-count identity,
   while every sub-$k$-tree not containing $C$ lies inside a unique branch.

## Main declarations

- `SimpleGraph.top_induce_eq_of_isInduced`, `SimpleGraph.inf_eq_top_induce`,
  `SimpleGraph.isSubKTree_top_induce_clique`, `SimpleGraph.subgraph_induce_coe_isSubKTree`,
  `SimpleGraph.isSubKTree_induce_insert_of_clique_nb`,
  `SimpleGraph.isSubKTree_induce_union_of_closed`.
- `SimpleGraph.IsInductiveKTree.exists_centroid_clique`: existence of a balanced centroid
  $(k + 1)$-clique.
- `SimpleGraph.kCliqueNeighbors`, `SimpleGraph.kCliqueNeighbors_def`,
  `SimpleGraph.mem_kCliqueNeighbors_iff`, `SimpleGraph.ncard_kCliqueNeighbors_eq_kCliqueDegree`,
  `SimpleGraph.adjKClique`, `SimpleGraph.adjKClique_def`, `SimpleGraph.mem_adjKClique_iff`,
  `SimpleGraph.isClique_adjKClique`, `SimpleGraph.ncard_adjKClique`,
  `SimpleGraph.kCliqueBranch`, `SimpleGraph.kCliqueBranch_def`,
  `SimpleGraph.mem_verts_kCliqueBranch_iff`, `SimpleGraph.adjKClique_subset_verts_kCliqueBranch`,
  `SimpleGraph.kCliqueArm`, `SimpleGraph.kCliqueArm_def`, `SimpleGraph.mem_kCliqueArm_iff`,
  `SimpleGraph.mem_kCliqueArm_self`.
- `SimpleGraph.notMem_insert_of_mem_kCliqueBranch_sdiff`,
  `SimpleGraph.IsInductiveKTree.kCliqueBranch_sdiff_spec`,
  `SimpleGraph.IsInductiveKTree.eq_of_mem_kCliqueBranch_sdiff`,
  `SimpleGraph.IsInductiveKTree.isSubKTree_kCliqueBranch`,
  `SimpleGraph.IsInductiveKTree.isSubKTree_inf_kCliqueBranch`,
  `SimpleGraph.IsInductiveKTree.exists_kCliqueBranch_of_notMem`,
  `SimpleGraph.mem_kCliqueArm_of_mem_sdiff`, `SimpleGraph.notMem_clique_of_mem_kCliqueArm`,
  `SimpleGraph.IsInductiveKTree.kCliqueArm_pairwiseDisjoint`,
  `SimpleGraph.IsInductiveKTree.not_adj_kCliqueArm`,
  `SimpleGraph.IsInductiveKTree.existsUnique_isSubKTree_kCliqueBranch_of_not_subset`,
  `SimpleGraph.IsInductiveKTree.mem_kCliqueNeighbors_of_mem_kCliqueBranch_sdiff`,
  `SimpleGraph.IsInductiveKTree.eq_of_kCliqueBranch_inf`,
  `SimpleGraph.IsInductiveKTree.ncard_verts_eq_of_clique_subset`.
-/

@[expose] public section

namespace SimpleGraph

universe u

section Helpers

private lemma isClique_preimage_val {U : Type*} {G : SimpleGraph U} {S C : Set U}
    (hC : G.IsClique C) : (G.induce S).IsClique (Subtype.val ⁻¹' C) :=
  fun _ ha _ hb hab ↦ hC ha hb (Subtype.val_injective.ne_iff.mpr hab)

private lemma ncard_preimage_val {U : Type*} {S C : Set U} (hCS : C ⊆ S) :
    (Subtype.val ⁻¹' C : Set S).ncard = C.ncard := by
  have h1 := congrArg Set.ncard (Set.image_preimage_eq_of_subset
    (fun a ha ↦ ⟨⟨a, hCS ha⟩, rfl⟩ : C ⊆ Set.range (Subtype.val : S → U)))
  rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at h1

private lemma preimage_val_compl_clique_ncard {U : Type*} {G : SimpleGraph U} {u : U}
    {C : Set U} {m : ℕ} (hC : G.IsClique C) (hCcard : C.ncard = m) (huC : u ∉ C) :
    (G.induce ({u}ᶜ : Set U)).IsClique (Subtype.val ⁻¹' C) ∧
      (Subtype.val ⁻¹' C : Set ↥({u}ᶜ : Set U)).ncard = m :=
  ⟨isClique_preimage_val hC,
    (ncard_preimage_val (S := ({u}ᶜ : Set U))
      (fun _ ha (hau : _ = u) ↦ huC (hau ▸ ha))).trans hCcard⟩

/-- An induced sub-$k$-tree `H` of `G` satisfies `(⊤ : G.Subgraph).induce H.verts = H`. -/
theorem top_induce_eq_of_isInduced {U : Type*} {G : SimpleGraph U} {k : ℕ}
    (hG : G.IsInductiveKTree k) {H : G.Subgraph} (hH : H.IsSubKTree k) :
    (⊤ : G.Subgraph).induce H.verts = H := by
  ext a b; · simp
  · exact ⟨fun h ↦ (hH.isInduced hG) h.1 h.2.1 h.2.2,
      fun h ↦ ⟨H.edge_vert h, H.edge_vert ((H.adj_comm _ _).mp h), H.adj_sub h⟩⟩

/-- The meet of two induced subgraphs equals the subgraph induced on the intersection of their
vertex sets. -/
theorem inf_eq_top_induce {U : Type*} {G : SimpleGraph U} {H₁ H₂ : G.Subgraph}
    (hH₁ : H₁.IsInduced) (hH₂ : H₂.IsInduced) :
    H₁ ⊓ H₂ = (⊤ : G.Subgraph).induce (H₁.verts ∩ H₂.verts) := by
  ext a b; · rfl
  · exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨H₁.edge_vert h₁, H₂.edge_vert h₂⟩,
        ⟨H₁.edge_vert ((H₁.adj_comm _ _).mp h₁), H₂.edge_vert ((H₂.adj_comm _ _).mp h₂)⟩,
        H₁.adj_sub h₁⟩, fun ⟨ha, hb, hadj⟩ ↦ ⟨hH₁ ha.1 hb.1 hadj, hH₂ ha.2 hb.2 hadj⟩⟩

/-- For any $k$-clique `C` (`1 ≤ k`), `(⊤ : G.Subgraph).induce C` is a sub-$k$-tree of `G`. -/
theorem isSubKTree_top_induce_clique {U : Type*} {G : SimpleGraph U} {k : ℕ}
    (hk : 1 ≤ k) {C : Set U} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    ((⊤ : G.Subgraph).induce C).IsSubKTree k := by
  rw [Subgraph.isSubKTree_iff]
  have htop : ((⊤ : G.Subgraph).induce C).coe = ⊤ := by
    ext a b; exact ⟨fun h ↦ Subtype.val_injective.ne_iff.mp h.2.2.ne,
      fun hab ↦ ⟨a.2, b.2, hC a.2 b.2 (Subtype.val_injective.ne_iff.mpr hab)⟩⟩
  have : Finite ((⊤ : G.Subgraph).induce C).verts :=
    (Set.finite_of_ncard_ne_zero (by change C.ncard ≠ 0; rw [hCcard]; omega)).to_subtype
  rw [htop]; exact isKTree_top hk (by rw [Nat.card_coe_set_eq]; exact hCcard)

/-- Subgraph induction on `H.coe` agrees with induction in the ambient graph `G` when `H` is
induced and `S ⊆ H.verts`. -/
theorem subgraph_induce_coe_isSubKTree {U : Type*} {G : SimpleGraph U} {k : ℕ}
    (H : G.Subgraph) (hHind : ∀ ⦃x y : U⦄, x ∈ H.verts → y ∈ H.verts → G.Adj x y → H.Adj x y)
    (S : Set U) (hSH : S ⊆ H.verts) :
    ((⊤ : H.coe.Subgraph).induce (Subtype.val ⁻¹' S : Set H.verts)).IsSubKTree k ↔
      ((⊤ : G.Subgraph).induce S).IsSubKTree k := by
  rw [Subgraph.isSubKTree_iff, Subgraph.isSubKTree_iff]
  let iso : ((⊤ : H.coe.Subgraph).induce (Subtype.val ⁻¹' S : Set H.verts)).coe ≃g
      ((⊤ : G.Subgraph).induce S).coe :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hSH y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ ⟨a.2, b.2, hHind (hSH a.2) (hSH b.2) h.2.2⟩,
        fun h ↦ ⟨a.2, b.2, H.adj_sub h.2.2⟩⟩ }
  exact iso.isInductiveKTree_iff k

private lemma isSubKTree_induce_sdiff_singleton {U : Type*} {G : SimpleGraph U} {k : ℕ}
    (hG : G.IsInductiveKTree k) {H : G.Subgraph} (hH : H.IsSubKTree k) {u : H.verts}
    (hu : H.coe.IsKLeaf k u) : ((⊤ : G.Subgraph).induce (H.verts \ {u.1})).IsSubKTree k := by
  let iso : ((⊤ : G.Subgraph).induce (H.verts \ {u.1})).coe ≃g
      H.coe.induce ({u}ᶜ : Set H.verts) :=
    { toFun := fun x ↦ ⟨⟨(x.1 : U), x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun y ↦ ⟨y.1.1, y.1.2, fun h ↦ y.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ ⟨a.2, b.2, H.adj_sub h⟩,
        fun h ↦ (hH.isInduced hG) a.2.1 b.2.1 h.2.2⟩ }
  exact (iso.isInductiveKTree_iff k).mpr (hH.induce_compl_isKTree_of_isKLeaf hu)

/-- Attaching a vertex `v ∉ A` whose `G`-neighbors in `A` form a $k$-clique `K ⊆ A` preserves
the induced sub-$k$-tree property. -/
theorem isSubKTree_induce_insert_of_clique_nb {U : Type*} {G : SimpleGraph U} {k : ℕ}
    {A K : Set U} {v : U} (hvA : v ∉ A) (hK : G.IsClique K) (hKfin : K.Finite)
    (hKcard : K.ncard = k) (hKA : K ⊆ A) (hnb : ∀ a ∈ A, G.Adj v a ↔ a ∈ K)
    (hA : ((⊤ : G.Subgraph).induce A).IsSubKTree k) :
    ((⊤ : G.Subgraph).induce (insert v A)).IsSubKTree k := by
  let Gf := (⊤ : G.Subgraph).induce (insert v A); have hvm : v ∈ Gf.verts := Or.inl rfl
  have hnb_v : Gf.coe.neighborSet ⟨v, hvm⟩ = Subtype.val ⁻¹' K := by
    ext a; simp only [mem_neighborSet, Subgraph.coe_adj, Set.mem_preimage]
    exact ⟨fun ⟨_, _, h⟩ ↦ (hnb a.1 (a.2.resolve_left fun ha ↦ G.loopless.irrefl v (ha ▸ h))).mp h,
      fun haK ↦ ⟨hvm, a.2, (hnb a.1 (hKA haK)).mpr haK⟩⟩
  let eG : Gf.coe.induce ({⟨v, hvm⟩}ᶜ : Set Gf.verts) ≃g ((⊤ : G.Subgraph).induce A).coe :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.resolve_left fun hx ↦ x.2 (Subtype.ext hx)⟩
      invFun := fun y ↦ ⟨⟨y.1, Or.inr y.2⟩, fun hy ↦
        hvA ((show y.1 = v from congrArg Subtype.val hy) ▸ y.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ ⟨Or.inr h.1, Or.inr h.2.1, h.2.2⟩, fun h ↦
        ⟨a.1.2.resolve_left fun hx ↦ a.2 (Subtype.ext hx),
         b.1.2.resolve_left fun hx ↦ b.2 (Subtype.ext hx), h.2.2⟩⟩ }
  rw [Subgraph.isSubKTree_iff]; exact IsInductiveKTree.addVertex ⟨v, hvm⟩ (Subtype.val ⁻¹' K)
    (fun a ha b hb hab ↦ ⟨a.2, b.2, hK ha hb (Subtype.val_injective.ne_iff.mpr hab)⟩)
    (hKfin.preimage Subtype.val_injective.injOn)
    ((ncard_preimage_val (hKA.trans (Set.subset_insert v A))).trans hKcard) hnb_v
    ((eG.isInductiveKTree_iff k).mpr hA)

private lemma isSubKTree_clique_induction {U : Type*} {G : SimpleGraph U} {k : ℕ}
    (hG : G.IsInductiveKTree k) {K : Set U} (hK : G.IsClique K) (hKcard : K.ncard = k)
    (P : G.Subgraph → Prop) (hbase : ∀ H₀ : G.Subgraph, H₀.IsSubKTree k → H₀.verts = K → P H₀)
    (hstep : ∀ H₀ : G.Subgraph, H₀.IsSubKTree k → K ⊆ H₀.verts →
      ∀ u : H₀.verts, u.1 ∉ K → H₀.coe.IsKLeaf k u →
      P ((⊤ : G.Subgraph).induce (H₀.verts \ {u.1})) → P H₀)
    {H : G.Subgraph} (hH : H.IsSubKTree k) (hKH : K ⊆ H.verts) : P H := by
  have hU : Finite U := hG.finite
  suffices h : ∀ (n : ℕ) (H₀ : G.Subgraph), H₀.IsSubKTree k → K ⊆ H₀.verts →
      (H₀.verts \ K).ncard ≤ n → P H₀ from h (H.verts \ K).ncard H hH hKH le_rfl
  intro n; induction n with
  | zero => intro H₀ hH₀ hKH₀ _; exact hbase H₀ hH₀ (Set.Subset.antisymm (Set.sdiff_eq_empty.mp
      ((Set.ncard_eq_zero (hs := Set.toFinite _)).mp (by omega))) hKH₀)
  | succ n ih =>
    intro H₀ hH₀ hKH₀ hlen; by_cases hHeq : H₀.verts = K; · exact hbase H₀ hH₀ hHeq
    · have hH₀_ge : k + 1 ≤ Nat.card H₀.verts := by
        have := Set.ncard_lt_ncard (ssubset_of_subset_of_ne hKH₀ (Ne.symm hHeq)) (Set.toFinite _)
        rw [Nat.card_coe_set_eq, hKcard] at *; omega
      obtain ⟨u, huK, hu_leaf⟩ := hH₀.exists_isKLeaf_notMem_clique hH₀_ge
        (fun a ha b hb hab ↦ (hH₀.isInduced hG) a.2 b.2
          (hK ha hb (Subtype.val_injective.ne_iff.mpr hab)))
        (by rw [ncard_preimage_val hKH₀, hKcard])
      let H₀' : G.Subgraph := (⊤ : G.Subgraph).induce (H₀.verts \ {u.1})
      have hlen' : (H₀'.verts \ K).ncard ≤ n := by
        rw [show H₀'.verts \ K = (H₀.verts \ K) \ {u.1} by ext x; simp [H₀']; tauto]
        have := Set.ncard_sdiff_singleton_add_one (s := H₀.verts \ K) ⟨u.2, huK⟩ (Set.toFinite _)
        omega
      exact hstep H₀ hH₀ hKH₀ u huK hu_leaf (ih H₀' (isSubKTree_induce_sdiff_singleton hG hH₀
        hu_leaf) (fun x hx ↦ ⟨hKH₀ hx, fun hxu ↦ huK (by subst hxu; exact hx)⟩) hlen')

/-- Gluing two induced sub-$k$-trees `G[A]` and `G[B]` sharing a $k$-clique `K` with no edges
between `B \ K` and `A \ K` yields an induced sub-$k$-tree `G[A ∪ B]`. -/
theorem isSubKTree_induce_union_of_closed {U : Type*} {G : SimpleGraph U} {k : ℕ}
    (hG : G.IsInductiveKTree k) {A B K : Set U} (hK : G.IsClique K) (hKcard : K.ncard = k)
    (hKA : K ⊆ A) (hKB : K ⊆ B) (hA : ((⊤ : G.Subgraph).induce A).IsSubKTree k)
    (hB : ((⊤ : G.Subgraph).induce B).IsSubKTree k)
    (hclosed : ∀ x ∈ B \ K, ∀ y ∈ A, G.Adj x y → y ∈ K) :
    ((⊤ : G.Subgraph).induce (A ∪ B)).IsSubKTree k := by
  classical
  have hV : Finite U := hG.finite
  suffices h : ∀ H₀ : G.Subgraph, H₀.IsSubKTree k → K ⊆ H₀.verts →
      (∀ x ∈ H₀.verts \ K, ∀ y ∈ A, G.Adj x y → y ∈ K) →
      ((⊤ : G.Subgraph).induce (A ∪ H₀.verts)).IsSubKTree k from
    h ((⊤ : G.Subgraph).induce B) hB hKB hclosed
  intro H₀ hH₀ hKH₀; revert hH₀ hKH₀; refine isSubKTree_clique_induction hG hK hKcard
    (fun H₀ ↦ (∀ x ∈ H₀.verts \ K, ∀ y ∈ A, G.Adj x y → y ∈ K) →
      ((⊤ : G.Subgraph).induce (A ∪ H₀.verts)).IsSubKTree k)
    (fun H₀ _ hHeq _ ↦ by rw [hHeq, Set.union_eq_left.mpr hKA]; exact hA)
    (fun H₀ hH₀ hKH₀ u huK hu_leaf ih hcl ↦ ?_)
  have hIH := ih fun x hx y hy hadj ↦ hcl x ⟨hx.1.1, hx.2⟩ y hy hadj
  by_cases huA : u.1 ∈ A
  · rw [show A ∪ H₀.verts = A ∪ (H₀.verts \ {u.1}) by ext x; simp; grind]; exact hIH
  · let K_u : Set U := Subtype.val '' (H₀.coe.neighborSet u)
    rw [show A ∪ H₀.verts = insert u.1 (A ∪ (H₀.verts \ {u.1})) by
      ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have := u.2; grind]
    refine isSubKTree_induce_insert_of_clique_nb
      (fun h ↦ h.elim huA fun h ↦ h.2 rfl)
      (by rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hyz
          exact H₀.adj_sub (hu_leaf.1 hy hz fun h ↦ hyz (congrArg Subtype.val h)))
      (Set.toFinite K_u) ((Set.ncard_image_of_injective _ Subtype.val_injective).trans hu_leaf.2)
      (by rintro _ ⟨w, hw, rfl⟩; exact Or.inr ⟨w.2, fun hwu ↦
        H₀.coe.loopless.irrefl u (Subtype.ext hwu ▸ hw)⟩)
      (fun a ha ↦ ⟨fun hadj ↦ ?_, fun ⟨_, hw, hwa⟩ ↦ hwa ▸ H₀.adj_sub hw⟩) hIH
    have haH : a ∈ H₀.verts := ha.elim (fun h ↦ hKH₀ (hcl u.1 ⟨u.2, huK⟩ a h hadj)) And.left
    exact ⟨⟨a, haH⟩, (hH₀.isInduced hG) u.2 haH hadj, rfl⟩

end Helpers

/-! ### Centroid $(k + 1)$-cliques -/

section CentroidClique

variable {k : ℕ} {V : Type u} {G : SimpleGraph V}

private def liftComplHom {U : Type*} (G : SimpleGraph U) {u : U} {K S : Set U}
    (hKS : ∀ a : ↥({u}ᶜ : Set U), a ∈ (Subtype.val ⁻¹' K)ᶜ → a.1 ∈ Sᶜ) :
    ((G.induce ({u}ᶜ : Set U)).induce (Subtype.val ⁻¹' K)ᶜ) →g G.induce Sᶜ where
  toFun a := ⟨a.1.1, hKS a.1 a.2⟩; map_rel' h := h

private lemma reachable_induce_compl_addVertex {U : Type*} {G : SimpleGraph U} {u : U}
    {C' S : Set U} (hC' : G.IsClique C') (hnb : G.neighborSet u = C')
    {x y : U} (hxU : x ≠ u) (hyU : y ≠ u) (hxS : x ∈ Sᶜ) (hyS : y ∈ Sᶜ) :
    (G.induce Sᶜ).Reachable ⟨x, hxS⟩ ⟨y, hyS⟩ ↔
      ((G.induce ({u}ᶜ : Set U)).induce (Subtype.val ⁻¹' S)ᶜ).Reachable
        ⟨⟨x, hxU⟩, hxS⟩ ⟨⟨y, hyU⟩, hyS⟩ := by
  classical
  let H := (G.induce ({u}ᶜ : Set U)).induce (Subtype.val ⁻¹' S)ᶜ
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨p⟩ ↦ ⟨p.map (liftComplHom G fun _ h ↦ h)⟩⟩
  suffices h : ∀ (n : ℕ) {a b : U} (haU : a ≠ u) (hbU : b ≠ u) (haS : a ∈ Sᶜ) (hbS : b ∈ Sᶜ)
      (q : (G.induce Sᶜ).Walk ⟨a, haS⟩ ⟨b, hbS⟩), q.length ≤ n →
      H.Reachable ⟨⟨a, haU⟩, haS⟩ ⟨⟨b, hbU⟩, hbS⟩ from h p.length hxU hyU hxS hyS p le_rfl
  intro n; induction n with
  | zero => intro a b _ _ _ _ q hlen; cases q with
    | nil => exact Reachable.refl _ | cons _ _ => simp at hlen
  | succ n ih => intro a b haU hbU haS hbS q hlen; cases q with
    | nil => exact Reachable.refl _
    | @cons _ z _ hadj q' =>
      by_cases hzu : z.1 = u
      · cases q' with
        | nil => exact absurd hzu hbU
        | @cons _ w _ hadj₂ q'' =>
          have h1 : G.Adj a z.1 := hadj; have h2 : G.Adj z.1 w.1 := hadj₂
          have hwu : w.1 ≠ u := fun h ↦ G.loopless.irrefl u (by rwa [hzu, h] at h2)
          have haC' : a ∈ C' := by rw [← hnb, mem_neighborSet]; rw [hzu] at h1; exact h1.symm
          have hwC' : w.1 ∈ C' := by rw [← hnb, mem_neighborSet]; rwa [hzu] at h2
          exact (if haw : a = w.1 then by subst haw; exact Reachable.refl _
            else Adj.reachable (G := H) (show H.Adj ⟨⟨a, haU⟩, haS⟩ ⟨⟨w.1, hwu⟩, w.2⟩ from
              hC' haC' hwC' haw)).trans (ih hwu hbU w.2 hbS q'' (by simp at hlen; omega))
      · exact (Adj.reachable (G := H)
          (show H.Adj ⟨⟨a, haU⟩, haS⟩ ⟨⟨z.1, hzu⟩, z.2⟩ from hadj)).trans
          (ih hzu hbU z.2 hbS q' (by simp at hlen; omega))

private lemma exists_kClique_neighbor_in_component_of_kClique (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    (D : (G.induce Cᶜ).ConnectedComponent) :
    ∃ w : V, ∃ hw : w ∈ Cᶜ, (G.induce Cᶜ).connectedComponentMk ⟨w, hw⟩ = D ∧
      ∀ c ∈ C, G.Adj w c := by
  classical
  induction hG with
  | @top U hk hfin hUcard =>
    have := hfin; obtain ⟨⟨x, hx⟩, _⟩ := D.exists_rep
    exact absurd ((Set.eq_of_subset_of_ncard_le (Set.subset_univ C)
      (by rw [hCcard, Set.ncard_univ, hUcard]) Set.finite_univ) ▸ Set.mem_univ x) hx
  | @addVertex U G u C' hC' hfin' hC'card hnb hG' ih =>
    have := hG'.finite; have := (IsInductiveKTree.addVertex u C' hC' hfin' hC'card hnb hG').finite
    have huC' : u ∉ C' := by rw [← hnb]; exact G.loopless.irrefl u
    by_cases huC : u ∈ C
    · have hsub : C \ {u} ⊆ C' := fun x hx ↦ by
        rw [← hnb, mem_neighborSet]; exact hC huC hx.1 (Ne.symm hx.2)
      have hk1 := hG'.one_le
      obtain ⟨z, hzC', hz_not⟩ := Set.not_subset.mp fun (hsub' : C' ⊆ C \ {u}) ↦ by
        have := (Set.ncard_le_ncard hsub' (Set.toFinite (C \ {u}))).trans_eq
          (by rw [Set.ncard_sdiff_singleton_of_mem huC, hCcard]); omega
      have hzC : z ∉ C := fun hzC ↦ hz_not ⟨hzC, fun hzu ↦ huC' (hzu ▸ hzC')⟩
      have hz_all : ∀ c ∈ C, G.Adj z c := fun c hc ↦
        if hcu : c = u then hcu ▸ (by rw [← mem_neighborSet, hnb]; exact hzC' : G.Adj u z).symm
        else hC' hzC' (hsub ⟨hc, hcu⟩) (fun hzc ↦ hzC (hzc ▸ hc))
      by_cases hD_z : (G.induce Cᶜ).connectedComponentMk ⟨z, hzC⟩ = D
      · exact ⟨z, hzC, hD_z, hz_all⟩
      · obtain ⟨⟨x, hx⟩, hDx⟩ := D.exists_rep; have hxu : x ≠ u := fun h ↦ hx (h ▸ huC)
        have hz_nr : ¬ (G.induce Cᶜ).Reachable ⟨x, hx⟩ ⟨z, hzC⟩ := fun hr ↦
          hD_z ((ConnectedComponent.eq.mpr hr).symm.trans hDx)
        have hxC' : x ∉ C' := fun h ↦ hz_nr (Adj.reachable (G := G.induce Cᶜ)
          (hC' h hzC' fun hxz ↦ hD_z (by subst hxz; exact hDx)))
        obtain ⟨hC'p, hC'pc⟩ := preimage_val_compl_clique_ncard hC' hC'card huC'
        obtain ⟨w', hw', hcomp', hw'_all⟩ := ih hC'p hC'pc
          (((G.induce ({u}ᶜ : Set U)).induce (Subtype.val ⁻¹' C')ᶜ).connectedComponentMk
            ⟨⟨x, hxu⟩, hxC'⟩)
        obtain ⟨p'⟩ := ConnectedComponent.eq.mp hcomp'.symm
        exact absurd (hw'_all ⟨z, fun (hzu : z = u) ↦ huC' (hzu ▸ hzC')⟩ hzC') fun hadj ↦
          hz_nr (Reachable.trans (G := G.induce Cᶜ)
            ⟨p'.map (liftComplHom G fun a ha haC ↦ ha (hsub ⟨haC, a.2⟩))⟩
            (Adj.reachable (G := G.induce Cᶜ) hadj))
    · obtain ⟨⟨x, hx⟩, hDx⟩ := D.exists_rep
      by_cases hC'eq : C' = C ∧ (G.induce Cᶜ).connectedComponentMk ⟨u, huC⟩ = D
      · exact ⟨u, huC, hC'eq.2, fun c hc ↦ by rw [← mem_neighborSet, hnb, hC'eq.1]; exact hc⟩
      · obtain ⟨a, haU, haC, hDa⟩ : ∃ a : U, ∃ haU : a ≠ u, ∃ haC : a ∈ Cᶜ,
            (G.induce Cᶜ).connectedComponentMk ⟨a, haC⟩ = D := by
          by_cases hxu : x = u
          · subst hxu; obtain ⟨z, hzC', hzC⟩ := Set.not_subset.mp fun hsub ↦ hC'eq
              ⟨Set.eq_of_subset_of_ncard_le hsub (by rw [hC'card, hCcard]) (Set.toFinite C), hDx⟩
            have hadj : (G.induce Cᶜ).Adj ⟨x, hx⟩ ⟨z, hzC⟩ := by
              rw [comap_adj, Function.Embedding.coe_subtype, ← mem_neighborSet, hnb]; exact hzC'
            exact ⟨z, fun h ↦ huC' (h ▸ hzC'), hzC,
              (ConnectedComponent.eq.mpr hadj.reachable.symm).trans hDx⟩
          · exact ⟨x, hxu, hx, hDx⟩
        obtain ⟨hCp, hCpc⟩ := preimage_val_compl_clique_ncard hC hCcard huC
        obtain ⟨w', hw', hcomp', hw'_all⟩ := ih hCp hCpc
          (((G.induce ({u}ᶜ : Set U)).induce (Subtype.val ⁻¹' C)ᶜ).connectedComponentMk
            ⟨⟨a, haU⟩, haC⟩)
        refine ⟨w'.1, hw', ?_, fun c hc ↦ hw'_all ⟨c, fun (hcu : c = u) ↦ huC (hcu ▸ hc)⟩ hc⟩
        rw [← hDa]; exact ConnectedComponent.eq.mpr ((reachable_induce_compl_addVertex hC' hnb haU
          w'.2 haC hw').mpr (ConnectedComponent.eq.mp hcomp'.symm)).symm

private lemma unique_sdiff_of_witness {U : Type*} {G : SimpleGraph U} {S : Set U}
    {D : (G.induce Sᶜ).ConnectedComponent} {c₀ w : U} (hw : w ∈ Sᶜ)
    (hDw : (G.induce Sᶜ).connectedComponentMk ⟨w, hw⟩ = D)
    (hw_all : ∀ c ∈ S \ {c₀}, G.Adj w c) {c₁ : U} (hc₁S : c₁ ∈ S)
    (hno_adj₁ : ∀ y hy, (G.induce Sᶜ).connectedComponentMk ⟨y, hy⟩ = D → ¬ G.Adj y c₁) :
    c₁ = c₀ := by_contra fun hne ↦ hno_adj₁ w hw hDw (hw_all c₁ ⟨hc₁S, hne⟩)

private lemma exists_unique_sdiff_singleton_of_component (hG : G.IsInductiveKTree k)
    {S : Set V} (hS : G.IsClique S) (hScard : S.ncard = k + 1)
    (D : (G.induce Sᶜ).ConnectedComponent) : ∃! c₀ : V, c₀ ∈ S ∧ (∀ x : V, ∀ hx : x ∈ Sᶜ,
        (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = D → ¬ G.Adj x c₀) ∧
      ∃ w : V, ∃ hw : w ∈ Sᶜ, (G.induce Sᶜ).connectedComponentMk ⟨w, hw⟩ = D ∧
        ∀ c ∈ S \ {c₀}, G.Adj w c := by
  induction hG with
  | @top U hk hfin hUcard =>
    have := hfin; have := (Set.ncard_le_ncard (Set.subset_univ S)).trans_eq
      (by rw [Set.ncard_univ, hUcard]); omega
  | @addVertex U G u C' hC' hfin' hC'card hnb hG' ih =>
    have := hG'.finite; have := (IsInductiveKTree.addVertex u C' hC' hfin' hC'card hnb hG').finite
    have huC' : u ∉ C' := by rw [← hnb]; exact G.loopless.irrefl u
    by_cases huS : u ∈ S
    · have hSdiff_eq : S \ {u} = C' := Set.eq_of_subset_of_ncard_le
        (fun x hx ↦ by rw [← hnb, mem_neighborSet]; exact hS huS hx.1 (Ne.symm hx.2))
        (by rw [Set.ncard_sdiff_singleton_of_mem huS, hScard, hC'card]; omega) hfin'
      obtain ⟨⟨x, hx⟩, hDx⟩ := D.exists_rep; have hxu : x ≠ u := fun h ↦ hx (h ▸ huS)
      obtain ⟨hC'p, hC'pc⟩ := preimage_val_compl_clique_ncard hC' hC'card huC'
      obtain ⟨w', hw', hcomp', hw'_all⟩ := exists_kClique_neighbor_in_component_of_kClique hG'
        hC'p hC'pc (((G.induce ({u}ᶜ : Set U)).induce (Subtype.val ⁻¹' C')ᶜ).connectedComponentMk
          ⟨⟨x, hxu⟩, fun hxC' ↦ hx (hSdiff_eq.symm ▸ hxC').1⟩)
      have hw'_not_S : w'.1 ∈ Sᶜ := fun hwS ↦ hw' (hSdiff_eq ▸ (⟨hwS, w'.2⟩ : w'.1 ∈ S \ {u}))
      obtain ⟨p'⟩ := ConnectedComponent.eq.mp hcomp'.symm
      have hDw : (G.induce Sᶜ).connectedComponentMk ⟨w'.1, hw'_not_S⟩ = D := by
        rw [← hDx]; exact ConnectedComponent.eq.mpr ⟨p'.reverse.map
          (liftComplHom G fun a ha haS ↦ ha (hSdiff_eq ▸ (⟨haS, a.2⟩ : a.1 ∈ S \ {u})))⟩
      have hw_all : ∀ c ∈ S \ {u}, G.Adj w'.1 c := fun c hc ↦
        hw'_all ⟨c, fun (hcu : c = u) ↦ huC' (hcu ▸ (hSdiff_eq ▸ hc))⟩ (hSdiff_eq ▸ hc)
      refine ⟨u, ⟨huS, fun y hy _ hadj ↦ ?_, w'.1, hw'_not_S, hDw, hw_all⟩,
        fun _ ⟨hc₁S, hno_adj₁, _⟩ ↦ unique_sdiff_of_witness hw'_not_S hDw hw_all hc₁S hno_adj₁⟩
      have hadj' : G.Adj u y := hadj.symm; rw [← mem_neighborSet, hnb] at hadj'
      exact hy (hSdiff_eq.symm ▸ hadj').1
    · by_cases hC'S : (G.induce Sᶜ).connectedComponentMk ⟨u, huS⟩ = D ∧ C' ⊆ S
      · obtain ⟨c₀, hc₀_eq⟩ := Set.ncard_eq_one.mp
          (by rw [Set.ncard_sdiff hC'S.2, hScard, hC'card]; omega : (S \ C').ncard = 1)
        have hSdiff_c₀ : S \ {c₀} = C' := by
          ext a; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun ⟨haS, hac₀⟩ ↦ by_contra fun haC' ↦
              hac₀ (Set.mem_singleton_iff.mp (hc₀_eq ▸ (⟨haS, haC'⟩ : a ∈ S \ C'))),
            fun haC' ↦ ⟨hC'S.2 haC', fun hac₀ ↦
              (hc₀_eq ▸ Set.mem_singleton c₀).2 (hac₀ ▸ haC')⟩⟩
        have hw_all : ∀ c ∈ S \ {c₀}, G.Adj u c := fun c hc ↦ by
          rw [← mem_neighborSet, hnb, ← hSdiff_c₀]; exact hc
        refine ⟨c₀, ⟨(hc₀_eq ▸ Set.mem_singleton c₀).1, fun y hy hDy hadj ↦ ?_,
            u, huS, hC'S.1, hw_all⟩,
          fun _ ⟨hc₁S, hno_adj₁, _⟩ ↦ unique_sdiff_of_witness huS hC'S.1 hw_all hc₁S hno_adj₁⟩
        have hyu : y = u := by
          obtain ⟨p⟩ := ConnectedComponent.eq.mp (hC'S.1.trans hDy.symm)
          cases p with | nil => rfl | @cons _ z _ hadj' _ =>
            have h1 : G.Adj u z.1 := hadj'; rw [← mem_neighborSet, hnb] at h1
            exact absurd (hC'S.2 h1) z.2
        rw [hyu, ← mem_neighborSet, hnb] at hadj; exact (hc₀_eq ▸ Set.mem_singleton c₀).2 hadj
      · obtain ⟨⟨x, hx⟩, hDx⟩ := D.exists_rep
        obtain ⟨a, haU, haS, hDa, haC'⟩ : ∃ a : U, ∃ haU : a ≠ u, ∃ haS : a ∈ Sᶜ,
            (G.induce Sᶜ).connectedComponentMk ⟨a, haS⟩ = D ∧
            ((G.induce Sᶜ).connectedComponentMk ⟨u, huS⟩ = D → a ∈ C') := by
          by_cases hD_u : (G.induce Sᶜ).connectedComponentMk ⟨u, huS⟩ = D
          · obtain ⟨z, hzC', hzS⟩ := Set.not_subset.mp fun hsub ↦ hC'S ⟨hD_u, hsub⟩
            exact ⟨z, fun h ↦ huC' (h ▸ hzC'), hzS, (ConnectedComponent.eq.mpr
              (Adj.reachable (G := G.induce Sᶜ) (by rw [comap_adj]; exact (mem_neighborSet _ _ _
                |>.mp (hnb.symm ▸ hzC')))).symm).trans hD_u, fun _ ↦ hzC'⟩
          · exact ⟨x, fun h ↦ hD_u (by subst x; exact hDx), hx, hDx, fun h ↦ False.elim (hD_u h)⟩
        obtain ⟨hSp, hSpc⟩ := preimage_val_compl_clique_ncard hS hScard huS
        obtain ⟨c₀', ⟨hc₀'S, hno_adj', w', hw', hDw', hw'_all⟩, _⟩ := ih hSp hSpc
          (((G.induce ({u}ᶜ : Set U)).induce (Subtype.val ⁻¹' S)ᶜ).connectedComponentMk
            ⟨⟨a, haU⟩, haS⟩)
        have hDw : (G.induce Sᶜ).connectedComponentMk ⟨w'.1, hw'⟩ = D := by
          rw [← hDa]; exact ConnectedComponent.eq.mpr
            ((reachable_induce_compl_addVertex hC' hnb haU w'.2 haS hw').mpr
              (ConnectedComponent.eq.mp hDw'.symm)).symm
        have hw_all : ∀ c ∈ S \ {c₀'.1}, G.Adj w'.1 c := fun c hc ↦ hw'_all
          ⟨c, fun (hcu : c = u) ↦ huS (hcu ▸ hc.1)⟩
          ⟨hc.1, fun heq ↦ hc.2 (congrArg Subtype.val heq)⟩
        refine ⟨c₀'.1, ⟨hc₀'S, fun y hy hDy hadj ↦ ?_, w'.1, hw', hDw, hw_all⟩,
          fun _ ⟨hc₁S, hno_adj₁, _⟩ ↦
            unique_sdiff_of_witness (G := G) hw' hDw hw_all hc₁S hno_adj₁⟩
        by_cases hyu : y = u
        · subst hyu; have hc₀'C' : c₀'.1 ∈ C' := by rwa [← mem_neighborSet, hnb] at hadj
          exact hno_adj' ⟨a, haU⟩ haS rfl (hC' (haC' hDy) hc₀'C' fun hac₀ ↦ haS (hac₀ ▸ hc₀'S))
        · have hr' := (reachable_induce_compl_addVertex hC' hnb haU hyu haS hy).mp
            (ConnectedComponent.eq.mp (hDa.trans hDy.symm))
          exact hno_adj' ⟨y, hyu⟩ hy (ConnectedComponent.eq.mpr hr'.symm) hadj

private noncomputable def maxCompCard {U : Type*} [Finite U] (G : SimpleGraph U) (S : Set U) : ℕ :=
  let := Fintype.ofFinite (G.induce Sᶜ).ConnectedComponent
  Finset.univ.sup fun C : (G.induce Sᶜ).ConnectedComponent ↦ Nat.card C

private lemma reachable_induce_sdiff_eq_comp {U : Type*} {G : SimpleGraph U} {S : Set U}
    {w c₀ : U} {C : (G.induce Sᶜ).ConnectedComponent} (hno_adj : ∀ x : U, ∀ hx : x ∈ Sᶜ,
      (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C → ¬ G.Adj x c₀)
    {a b : ↥(insert w (S \ {c₀}))ᶜ} (hr : (G.induce (insert w (S \ {c₀}))ᶜ).Reachable a b)
    (haS : a.1 ∈ Sᶜ) (hCa : (G.induce Sᶜ).connectedComponentMk ⟨a.1, haS⟩ = C) :
    ∃ hbS : b.1 ∈ Sᶜ, (G.induce Sᶜ).connectedComponentMk ⟨b.1, hbS⟩ = C := by
  obtain ⟨p⟩ := hr; induction p with
  | nil => exact ⟨haS, hCa⟩
  | @cons x y _ hadj _ ih =>
    have hadj' : G.Adj x.1 y.1 := hadj
    have hy_ne : y.1 ≠ c₀ := fun h ↦ by rw [h] at hadj'; exact hno_adj x.1 haS hCa hadj'
    have hyS : y.1 ∈ Sᶜ := fun hyS ↦ y.2 (Or.inr ⟨hyS, hy_ne⟩); refine ih hyS ?_; rw [← hCa]
    exact ConnectedComponent.eq.mpr (Adj.reachable (G := G.induce Sᶜ)
      (show (G.induce Sᶜ).Adj ⟨x.1, haS⟩ ⟨y.1, hyS⟩ from hadj)).symm

/-- **Centroid $(k + 1)$-clique**: every $k$-tree on at least $k + 1$ vertices contains a
$(k + 1)$-clique $S$ whose deletion leaves connected components each of cardinality at most
`(Nat.card V - (k + 1) + 1) / 2`. -/
theorem IsInductiveKTree.exists_centroid_clique (hG : G.IsInductiveKTree k) (hk : k + 1 ≤
    Nat.card V) :
    ∃ S : Set V, G.IsClique S ∧ S.Finite ∧ S.ncard = k + 1 ∧
      ∀ C : (G.induce Sᶜ).ConnectedComponent, Nat.card C ≤ (Nat.card V - (k + 1) + 1) / 2 := by
  classical
  have hV : Finite V := hG.finite; let m : ℕ := (Nat.card V - (k + 1) + 1) / 2
  have hm2 : Nat.card V - (k + 1) ≤ 2 * m := by omega
  let P : Set ℕ := {μ | ∃ S : Set V, G.IsClique S ∧ S.ncard = k + 1 ∧ maxCompCard G S = μ}
  have hPne : P.Nonempty := by
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by have := hG.one_le; omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨p⟩ := hG.connected u v
    cases p with | nil => exact absurd rfl huv | @cons _ _ _ hadj _ =>
      obtain ⟨S₀, hS₀, _, hS₀card, _, _⟩ := hG.exists_clique_of_adj hk hadj
      exact ⟨maxCompCard G S₀, S₀, hS₀, hS₀card, rfl⟩
  let μ₀ := Nat.find hPne; obtain ⟨S, hS, hScard, hSμ⟩ := Nat.find_spec hPne
  refine ⟨S, hS, Set.toFinite S, hScard, fun C ↦ ?_⟩
  by_contra hgt; push Not at hgt; have hCpos : 0 < Nat.card C := by omega
  obtain ⟨c₀, ⟨hc₀S, hno_adj, w, hwS, hDw, hw_all⟩, _⟩ :=
    exists_unique_sdiff_singleton_of_component hG hS hScard C
  let S' : Set V := insert w (S \ {c₀})
  have hS' : G.IsClique S' := (hS.subset Set.sdiff_subset).insert fun c hc _ ↦ hw_all c hc
  have hS'card : S'.ncard = k + 1 := by
    dsimp only [S']; rw [Set.ncard_insert_of_notMem (fun h ↦ hwS (Set.sdiff_subset h))
      (Set.toFinite _), Set.ncard_sdiff_singleton_of_mem hc₀S, hScard]; omega
  let compSet : (T : Set V) → (G.induce Tᶜ).ConnectedComponent → Set V := fun T E ↦
    {y : V | ∃ hyT : y ∈ Tᶜ, (G.induce Tᶜ).connectedComponentMk ⟨y, hyT⟩ = E}
  have comp_card : ∀ (T : Set V) (E : (G.induce Tᶜ).ConnectedComponent),
      (compSet T E).ncard = Nat.card E := fun T E ↦ by
    rw [← Nat.card_coe_set_eq]; exact Nat.card_congr
      ⟨fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun z ↦ ⟨z.1.1, z.1.2, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hlt_all : ∀ D : (G.induce S'ᶜ).ConnectedComponent, Nat.card D < Nat.card C := by
    intro D; obtain ⟨⟨x₀, hx₀⟩, hDx₀⟩ := D.exists_rep
    by_cases hx₀C : x₀ ∈ compSet S C
    · have hsub : compSet S' D ⊆ compSet S C \ {w} := by
        rintro y ⟨hyS', hDy⟩; obtain ⟨hyS, hCy⟩ := reachable_induce_sdiff_eq_comp hno_adj
          (ConnectedComponent.eq.mp (hDx₀.trans hDy.symm)) hx₀C.1 hx₀C.2
        exact ⟨⟨hyS, hCy⟩, fun hyw ↦ hyS' (hyw ▸ Set.mem_insert w _)⟩
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_sdiff_singleton_of_mem (show w ∈ compSet S C from ⟨hwS, hDw⟩),
        comp_card, comp_card] at h1; omega
    · have hsub : compSet S' D ⊆ insert c₀ (Sᶜ \ compSet S C) := by
        rintro y ⟨hyS', hDy⟩; by_cases hyS : y ∈ Sᶜ
        · exact Or.inr ⟨hyS, fun hyC ↦ hx₀C (reachable_induce_sdiff_eq_comp hno_adj
            (ConnectedComponent.eq.mp (hDy.trans hDx₀.symm)) hyS hyC.2)⟩
        · exact Or.inl (by_contra fun hyc₀ ↦ hyS' (Or.inr ⟨Set.notMem_compl_iff.mp hyS, hyc₀⟩))
      have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (Set.ncard_insert_le c₀ (Sᶜ \ compSet S C))
      have h2 := Set.ncard_sdiff (fun y (hy : y ∈ compSet S C) ↦ hy.1) (Set.toFinite _)
      have hle_sc := Set.ncard_le_ncard (fun y (hy : y ∈ compSet S C) ↦ hy.1) (Set.toFinite _)
      have h3 := Set.ncard_add_ncard_compl S; rw [comp_card] at h1 h2 hle_sc; rw [hScard] at h3
      omega
  have hμ'_lt : maxCompCard G S' < μ₀ := by
    dsimp only [μ₀, maxCompCard] at hSμ ⊢
    let : Fintype (G.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
    have hC_le : Nat.card C ≤ Nat.find hPne := hSμ ▸ Finset.le_sup
      (f := fun E : (G.induce Sᶜ).ConnectedComponent ↦ Nat.card E) (Finset.mem_univ C)
    exact (Finset.sup_lt_iff (lt_of_lt_of_le hCpos hC_le)).mpr fun D _ ↦
      lt_of_lt_of_le (hlt_all D) hC_le
  exact Nat.find_min hPne hμ'_lt ⟨S', hS', hS'card, rfl⟩

end CentroidClique

/-! ### Clique-star branch decomposition at a $k$-clique -/

section CliqueBranches

variable {k : ℕ} {V : Type u} {G : SimpleGraph V}

/-- The $k$-clique neighborhood of `C` in `G`: all vertices outside `C` forming a clique with
`C`. -/
def kCliqueNeighbors {V : Type u} (G : SimpleGraph V) (C : Set V) : Set V :=
  {v : V | v ∉ C ∧ G.IsClique (insert v C)}

/-- Definitional expansion of `SimpleGraph.kCliqueNeighbors`. -/
lemma kCliqueNeighbors_def (G : SimpleGraph V) (C : Set V) :
    G.kCliqueNeighbors C = {v : V | v ∉ C ∧ G.IsClique (insert v C)} := rfl

/-- Membership characterization for `SimpleGraph.kCliqueNeighbors`. -/
@[simp, grind =]
theorem mem_kCliqueNeighbors_iff {C : Set V} {v : V} :
    v ∈ G.kCliqueNeighbors C ↔ v ∉ C ∧ G.IsClique (insert v C) := Iff.rfl

/-- The cardinality of `G.kCliqueNeighbors C` equals `G.kCliqueDegree C`. -/
theorem ncard_kCliqueNeighbors_eq_kCliqueDegree (G : SimpleGraph V) (C : Set V) :
    (G.kCliqueNeighbors C).ncard = G.kCliqueDegree C := by
  rw [kCliqueDegree_def, ← Nat.card_coe_set_eq]; rfl

/-- The adjacent $k$-clique `insert v (C \ {c})` obtained from `C` by replacing `c` with `v`. -/
def adjKClique {V : Type u} (C : Set V) (v c : V) : Set V := insert v (C \ {c})

/-- Definitional expansion of `SimpleGraph.adjKClique`. -/
lemma adjKClique_def (C : Set V) (v c : V) : adjKClique C v c = insert v (C \ {c}) := rfl

/-- Membership characterization for `SimpleGraph.adjKClique`. -/
@[simp, grind =]
theorem mem_adjKClique_iff {C : Set V} {v c x : V} :
    x ∈ adjKClique C v c ↔ x = v ∨ (x ∈ C ∧ x ≠ c) := Iff.rfl

/-- For `v ∈ G.kCliqueNeighbors C` and `c ∈ C`, `adjKClique C v c` is a clique of `G`. -/
theorem isClique_adjKClique {C : Set V} {v : V} (hv : v ∈ G.kCliqueNeighbors C) (c : V) :
    G.IsClique (adjKClique C v c) :=
  hv.2.subset (Set.insert_subset_insert Set.sdiff_subset)

/-- For `v ∈ G.kCliqueNeighbors C` and `c ∈ C`, `adjKClique C v c` has cardinality `k`. -/
theorem ncard_adjKClique {C : Set V} (hfin : C.Finite) (hcard : C.ncard = k)
    {v c : V} (hv : v ∈ G.kCliqueNeighbors C) (hc : c ∈ C) : (adjKClique C v c).ncard = k := by
  rw [adjKClique_def,
    Set.ncard_insert_of_notMem (fun h ↦ hv.1 (Set.sdiff_subset h)) (hfin.subset Set.sdiff_subset),
    Set.ncard_sdiff_singleton_of_mem hc, hcard]
  have hk1 : 1 ≤ k := by rw [← hcard]; exact (Set.ncard_pos hfin).mpr ⟨c, hc⟩
  omega

/-- The branch subgraph of `G` at `(v, c)` relative to `C`, induced by `adjKClique C v c` together
with all connected components of `G.induce (insert v C)ᶜ` attaching across `adjKClique C v c`. -/
def kCliqueBranch {V : Type u} (G : SimpleGraph V) (C : Set V) (v c : V) : G.Subgraph :=
  (⊤ : G.Subgraph).induce (adjKClique C v c ∪ {x : V | ∃ (hx : x ∈ (insert v C)ᶜ),
        ∀ z ∈ adjKClique C v c, ∃ y : V, ∃ (hy : y ∈ (insert v C)ᶜ),
          (G.induce (insert v C)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ∧ G.Adj y z})

/-- Definitional expansion of `SimpleGraph.kCliqueBranch`. -/
lemma kCliqueBranch_def (G : SimpleGraph V) (C : Set V) (v c : V) : G.kCliqueBranch C v c =
      (⊤ : G.Subgraph).induce (adjKClique C v c ∪ {x : V | ∃ (hx : x ∈ (insert v C)ᶜ),
            ∀ z ∈ adjKClique C v c, ∃ y : V, ∃ (hy : y ∈ (insert v C)ᶜ),
              (G.induce (insert v C)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ∧ G.Adj y z}) := rfl

/-- Vertex membership characterization for `SimpleGraph.kCliqueBranch`. -/
@[simp, grind =]
theorem mem_verts_kCliqueBranch_iff {C : Set V} {v c x : V} :
    x ∈ (G.kCliqueBranch C v c).verts ↔
      x ∈ adjKClique C v c ∨ ∃ (hx : x ∈ (insert v C)ᶜ),
          ∀ z ∈ adjKClique C v c, ∃ y : V, ∃ (hy : y ∈ (insert v C)ᶜ),
            (G.induce (insert v C)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ∧ G.Adj y z := Iff.rfl

/-- `adjKClique C v c` is contained in the vertex set of `G.kCliqueBranch C v c`. -/
theorem adjKClique_subset_verts_kCliqueBranch (G : SimpleGraph V) (C : Set V) (v c : V) :
    adjKClique C v c ⊆ (G.kCliqueBranch C v c).verts :=
  Set.subset_union_left

/-- Any vertex in the branch tail `(G.kCliqueBranch C v c).verts \ adjKClique C v c` lies
outside `insert v C`. -/
theorem notMem_insert_of_mem_kCliqueBranch_sdiff {C : Set V} {v c x : V}
    (hx : x ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c) : x ∈ (insert v C)ᶜ := by
  rcases hx with ⟨h | ⟨hxS, _⟩, hnot⟩; · exact absurd h hnot
  · exact hxS

private lemma insert_v_isClique_and_ncard {C : Set V} (hfin : C.Finite)
    (hcard : C.ncard = k) {v : V} (hv : v ∈ G.kCliqueNeighbors C) :
    G.IsClique (insert v C) ∧ (insert v C).ncard = k + 1 :=
  ⟨hv.2, by rw [Set.ncard_insert_of_notMem hv.1 hfin, hcard]⟩

private noncomputable def branchAttachVertex (hG : G.IsInductiveKTree k) {C : Set V}
    (hCfin : C.Finite) (hCcard : C.ncard = k) {v : V} (hv : v ∈ G.kCliqueNeighbors C)
    (D : (G.induce (insert v C)ᶜ).ConnectedComponent) : V :=
  (exists_unique_sdiff_singleton_of_component hG (insert_v_isClique_and_ncard hCfin hCcard hv).1
    (insert_v_isClique_and_ncard hCfin hCcard hv).2 D).choose

private lemma branchAttachVertex_spec (hG : G.IsInductiveKTree k) {C : Set V}
    (hCfin : C.Finite) (hCcard : C.ncard = k) {v : V} (hv : v ∈ G.kCliqueNeighbors C)
    (D : (G.induce (insert v C)ᶜ).ConnectedComponent) :
    branchAttachVertex hG hCfin hCcard hv D ∈ insert v C ∧ (∀ x : V, ∀ hx : x ∈ (insert v C)ᶜ,
        (G.induce (insert v C)ᶜ).connectedComponentMk ⟨x, hx⟩ = D →
          ¬ G.Adj x (branchAttachVertex hG hCfin hCcard hv D)) ∧
      ∃ w : V, ∃ hw : w ∈ (insert v C)ᶜ,
        (G.induce (insert v C)ᶜ).connectedComponentMk ⟨w, hw⟩ = D ∧
          ∀ c ∈ (insert v C) \ {branchAttachVertex hG hCfin hCcard hv D}, G.Adj w c :=
  (exists_unique_sdiff_singleton_of_component hG (insert_v_isClique_and_ncard hCfin hCcard hv).1
    (insert_v_isClique_and_ncard hCfin hCcard hv).2 D).choose_spec.1

private lemma not_adj_of_mem_kCliqueNeighbors (hG : G.IsInductiveKTree k) {C : Set V}
    (hCcard : C.ncard = k) {v w : V}
    (hv : v ∈ G.kCliqueNeighbors C) (hw : w ∈ G.kCliqueNeighbors C) : ¬ G.Adj v w := by
  have := hG.finite; intro hadj
  have := hG.ncard_le_of_isClique (hw.2.insert fun x hx hvx ↦ hx.elim (fun hxw ↦ hxw ▸ hadj)
    fun hxC ↦ hv.2 (Set.mem_insert v C) (Set.mem_insert_of_mem _ hxC) hvx)
  rw [Set.ncard_insert_of_notMem (by simp [hadj.ne, hv.1]) (Set.toFinite _),
    Set.ncard_insert_of_notMem hw.1 (Set.toFinite _), hCcard] at this; omega

private lemma mem_branchTail_iff (hG : G.IsInductiveKTree k) {C : Set V}
    (hCfin : C.Finite) (hCcard : C.ncard = k) {v c : V}
    (hv : v ∈ G.kCliqueNeighbors C) (hc : c ∈ C) (x : V) :
    x ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c ↔ ∃ hx : x ∈ (insert v C)ᶜ,
      branchAttachVertex hG hCfin hCcard hv
        ((G.induce (insert v C)ᶜ).connectedComponentMk ⟨x, hx⟩) = c := by
  have hdisj : Disjoint (adjKClique C v c) {y : V | ∃ hy : y ∈ (insert v C)ᶜ,
        ∀ z ∈ adjKClique C v c, ∃ w : V, ∃ hw : w ∈ (insert v C)ᶜ,
          (G.induce (insert v C)ᶜ).Reachable ⟨y, hy⟩ ⟨w, hw⟩ ∧ G.Adj w z} :=
    Set.disjoint_left.mpr fun _ hy ⟨hyS, _⟩ ↦ hyS (Set.insert_subset_insert Set.sdiff_subset hy)
  rw [kCliqueBranch_def, Subgraph.induce_verts, Set.union_sdiff_cancel_left hdisj.inter_eq.subset]
  refine ⟨fun ⟨hx, hall⟩ ↦ ⟨hx, by_contra fun hne ↦ ?_⟩, fun ⟨hx, hch⟩ ↦ ⟨hx, fun z hz ↦ ?_⟩⟩
  · obtain ⟨hc₀S, hno_adj, _⟩ := branchAttachVertex_spec hG hCfin hCcard hv
      ((G.induce (insert v C)ᶜ).connectedComponentMk ⟨x, hx⟩)
    obtain ⟨y, hy, hr, hadj⟩ := hall _ (hc₀S.elim Or.inl fun h ↦ Or.inr ⟨h, hne⟩)
    exact hno_adj y hy (ConnectedComponent.eq.mpr hr.symm) hadj
  · obtain ⟨_, _, w, hw, hDw, hw_all⟩ := branchAttachVertex_spec hG hCfin hCcard hv
      ((G.induce (insert v C)ᶜ).connectedComponentMk ⟨x, hx⟩)
    rw [hch] at hw_all; exact ⟨w, hw, ConnectedComponent.eq.mp hDw.symm, hw_all z (hz.elim
      (fun h ↦ ⟨h ▸ Set.mem_insert v C, fun (hzc : z = c) ↦ hv.1 ((h.symm.trans hzc) ▸ hc)⟩)
      (fun h ↦ ⟨Set.mem_insert_of_mem _ h.1, h.2⟩))⟩

/-- A vertex `x` lying in the tails of two branches `G.kCliqueBranch C v c₁` and
`G.kCliqueBranch C v c₂` forces `c₁ = c₂`. -/
theorem IsInductiveKTree.eq_of_mem_kCliqueBranch_sdiff (hG : G.IsInductiveKTree k) {C : Set V}
    (hCcard : C.ncard = k) {v c₁ c₂ x : V}
    (hv : v ∈ G.kCliqueNeighbors C) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hx₁ : x ∈ (G.kCliqueBranch C v c₁).verts \ adjKClique C v c₁)
    (hx₂ : x ∈ (G.kCliqueBranch C v c₂).verts \ adjKClique C v c₂) : c₁ = c₂ := by
  have := hG.finite
  exact ((mem_branchTail_iff hG (Set.toFinite C) hCcard hv hc₁ x).mp hx₁).2.symm.trans
    ((mem_branchTail_iff hG (Set.toFinite C) hCcard hv hc₂ x).mp hx₂).2

private lemma mem_branchTail_of_all_adj (hG : G.IsInductiveKTree k) {C : Set V}
    (hCfin : C.Finite) (hCcard : C.ncard = k) {v c x : V}
    (hv : v ∈ G.kCliqueNeighbors C) (hc : c ∈ C) (hxS : x ∈ (insert v C)ᶜ)
    (hx_all : ∀ z ∈ adjKClique C v c, G.Adj x z) :
    x ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c := by
  obtain ⟨hc'S, hno_adj, _⟩ := branchAttachVertex_spec hG hCfin hCcard hv
    ((G.induce (insert v C)ᶜ).connectedComponentMk ⟨x, hxS⟩)
  exact (mem_branchTail_iff hG hCfin hCcard hv hc x).mpr ⟨hxS, by_contra fun hc'c ↦
    hno_adj x hxS rfl
      (hx_all _ (hc'S.elim (fun h ↦ h.symm ▸ Or.inl rfl) fun h ↦ Or.inr ⟨h, hc'c⟩))⟩

/-- Branch tail properties: `c ∉ (G.kCliqueBranch C v c).verts`, and every vertex `x` in the
branch tail is non-adjacent to `c` and has all its `G`-neighbors inside
`(G.kCliqueBranch C v c).verts`. -/
theorem IsInductiveKTree.kCliqueBranch_sdiff_spec (hG : G.IsInductiveKTree k) {C : Set V}
    (hCcard : C.ncard = k) {v c : V} (hv : v ∈ G.kCliqueNeighbors C) (hc : c ∈ C) :
    c ∉ (G.kCliqueBranch C v c).verts ∧ ∀ x ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c,
        ¬ G.Adj x c ∧ G.neighborSet x ⊆ (G.kCliqueBranch C v c).verts := by
  have := hG.finite; refine ⟨fun hcB ↦ ?_, fun x hx_tail ↦ ?_⟩
  · rcases hcB with (rfl | ⟨_, hcc⟩) | ⟨hcS, _⟩
    · exact hv.1 hc
    · exact hcc rfl
    · exact hcS (Set.mem_insert_of_mem v hc)
  · obtain ⟨hxS, hch⟩ := (mem_branchTail_iff hG (Set.toFinite C) hCcard hv hc x).mp hx_tail
    obtain ⟨_, hno_adj, _⟩ := branchAttachVertex_spec hG (Set.toFinite C) hCcard hv
      ((G.induce (insert v C)ᶜ).connectedComponentMk ⟨x, hxS⟩)
    rw [hch] at hno_adj; have hno_c : ¬ G.Adj x c := hno_adj x hxS rfl
    refine ⟨hno_c, fun y hy ↦ ?_⟩
    by_cases hyS : y ∈ insert v C
    · exact adjKClique_subset_verts_kCliqueBranch G C v c
        (hyS.elim Or.inl fun hyC ↦ Or.inr ⟨hyC, fun hyc ↦ hno_c (hyc ▸ hy)⟩)
    · have hDy : (G.induce (insert v C)ᶜ).connectedComponentMk ⟨y, hyS⟩ =
          (G.induce (insert v C)ᶜ).connectedComponentMk ⟨x, hxS⟩ :=
        ConnectedComponent.eq.mpr ((show (G.induce (insert v C)ᶜ).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from
          hy).reachable.symm)
      exact ((mem_branchTail_iff hG (Set.toFinite C) hCcard hv hc y).mpr
        ⟨hyS, by simp [hDy, hch]⟩).1

private lemma walk_mem_branchTail_of_disjoint_clique (hG : G.IsInductiveKTree k) {C : Set V}
    (hCcard : C.ncard = k) {v₁ v₂ c₂ : V} (hv₂ : v₂ ∈ G.kCliqueNeighbors C) (hc₂ : c₂ ∈ C)
    {a b : ↥(insert v₁ C)ᶜ} (q : (G.induce (insert v₁ C)ᶜ).Walk a b)
    (ha : a.1 ∈ (G.kCliqueBranch C v₂ c₂).verts \ adjKClique C v₂ c₂)
    (hno_v₂ : ∀ z : ↥(insert v₁ C)ᶜ, (G.induce (insert v₁ C)ᶜ).Reachable a z → z.1 ≠ v₂) :
    b.1 ∈ (G.kCliqueBranch C v₂ c₂).verts \ adjKClique C v₂ c₂ := by
  induction q with
  | nil => exact ha
  | @cons u₁ u₂ _ hadj _ ih =>
    refine ih ⟨((hG.kCliqueBranch_sdiff_spec hCcard hv₂ hc₂).2 _ ha).2 hadj,
      fun hu₂_adjK ↦ ?_⟩ fun z hz ↦ hno_v₂ z ((Adj.reachable hadj).trans hz)
    rcases Set.insert_subset_insert Set.sdiff_subset hu₂_adjK with hu₂v₂ | hu₂C
    · exact hno_v₂ u₂ (Adj.reachable hadj) hu₂v₂
    · exact u₂.2 (Set.mem_insert_of_mem v₁ hu₂C)

private lemma isSubKTree_induce_of_closed_in_subgraph (hG : G.IsInductiveKTree k)
    {H : G.Subgraph} (hH : H.IsSubKTree k) {K B : Set V}
    (hK : G.IsClique K) (hKcard : K.ncard = k) (hKB : K ⊆ B) (hBH : B ⊆ H.verts)
    (hnb : ∀ x ∈ B \ K, ∀ y ∈ H.verts, G.Adj x y → y ∈ B) :
    ((⊤ : G.Subgraph).induce B).IsSubKTree k := by
  have := hG.finite
  suffices h : ∀ H₀ : G.Subgraph, H₀.IsSubKTree k → K ⊆ H₀.verts →
      ∀ B' : Set V, K ⊆ B' → B' ⊆ H₀.verts →
      (∀ x ∈ B' \ K, ∀ y ∈ H₀.verts, G.Adj x y → y ∈ B') →
      ((⊤ : G.Subgraph).induce B').IsSubKTree k from h H hH (hKB.trans hBH) B hKB hBH hnb
  intro H₀ hH₀ hKH₀; revert hH₀ hKH₀; refine isSubKTree_clique_induction hG hK hKcard (fun H₀ ↦
      ∀ B' : Set V, K ⊆ B' → B' ⊆ H₀.verts →
      (∀ x ∈ B' \ K, ∀ y ∈ H₀.verts, G.Adj x y → y ∈ B') →
      ((⊤ : G.Subgraph).induce B').IsSubKTree k) (fun H₀ _ hHeq B' hKB' hB'H _ ↦ by
      have hBeq : B' = K := Set.Subset.antisymm (hHeq ▸ hB'H) hKB'; subst hBeq
      exact isSubKTree_top_induce_clique hG.one_le hK hKcard)
    (fun H₀ hH₀ hKH₀ u huK hu_leaf ih B' hKB' hB'H hnbH ↦ ?_)
  by_cases hB'eq : B' = H₀.verts; · subst hB'eq; rwa [top_induce_eq_of_isInduced hG hH₀]
  · by_cases huB' : u.1 ∈ B'
    · have hB''_tree := ih (B' \ {u.1})
        (fun x hx ↦ ⟨hKB' hx, fun (hxu : x = u.1) ↦ huK (show u.1 ∈ K from hxu ▸ hx)⟩)
        (fun x hx ↦ ⟨hB'H hx.1, hx.2⟩)
        (fun x hx y hy hadj ↦ ⟨hnbH x ⟨hx.1.1, hx.2⟩ y hy.1 hadj, hy.2⟩)
      let K_u : Set V := Subtype.val '' (H₀.coe.neighborSet u)
      rw [(Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem huB')).symm]
      refine isSubKTree_induce_insert_of_clique_nb (fun h ↦ h.2 rfl)
        (by rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hyz
            exact H₀.adj_sub (hu_leaf.1 hy hz (fun h ↦ hyz (congrArg Subtype.val h))))
        (Set.toFinite K_u) ((Set.ncard_image_of_injective _ Subtype.val_injective).trans hu_leaf.2)
        (by rintro _ ⟨y, hy, rfl⟩; exact ⟨hnbH u.1 ⟨huB', huK⟩ y.1 y.2 (H₀.adj_sub hy),
          fun hyu ↦ H₀.coe.loopless.irrefl u (Subtype.ext hyu ▸ hy)⟩)
        (fun a ha ↦ ⟨fun hadj ↦ ⟨⟨a, hB'H ha.1⟩, (hH₀.isInduced hG) u.2 (hB'H ha.1) hadj, rfl⟩,
          fun ⟨_, hw, hwa⟩ ↦ hwa ▸ H₀.adj_sub hw⟩) hB''_tree
    · exact ih B' hKB'
        (fun x hx ↦ ⟨hB'H hx, fun (hxu : x = u.1) ↦ huB' (show u.1 ∈ B' from hxu ▸ hx)⟩)
        (fun x hx y hy hadj ↦ hnbH x hx y hy.1 hadj)

/-- Each `kCliqueBranch G C v c` is a sub-$k$-tree of `G` containing `adjKClique C v c`. -/
theorem IsInductiveKTree.isSubKTree_kCliqueBranch (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    {v c : V} (hv : v ∈ G.kCliqueNeighbors C) (hc : c ∈ C) :
    (G.kCliqueBranch C v c).IsSubKTree k := by
  have := hG.finite; have _ := hC
  exact isSubKTree_induce_of_closed_in_subgraph hG (Subgraph.isSubKTree_top_iff.mpr hG)
    (isClique_adjKClique hv c) (ncard_adjKClique (Set.toFinite C) hCcard hv hc)
    (adjKClique_subset_verts_kCliqueBranch G C v c) (Set.subset_univ _)
    (fun x hx _ _ hadj ↦ ((hG.kCliqueBranch_sdiff_spec hCcard hv hc).2 x hx).2 hadj)

/-- For any sub-$k$-tree `H` of `G` containing `C` and any `v ∈ H.verts ∩ G.kCliqueNeighbors C`
and `c ∈ C`, the intersection `H ⊓ G.kCliqueBranch C v c` is a sub-$k$-tree of `G` containing
`adjKClique C v c`. -/
theorem IsInductiveKTree.isSubKTree_inf_kCliqueBranch (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    {H : G.Subgraph} (hH : H.IsSubKTree k) (hCH : C ⊆ H.verts)
    {v c : V} (hvI : v ∈ H.verts ∩ G.kCliqueNeighbors C) (hc : c ∈ C) :
    (H ⊓ G.kCliqueBranch C v c).IsSubKTree k ∧
      adjKClique C v c ⊆ (H ⊓ G.kCliqueBranch C v c).verts := by
  have := hG.finite
  have hadj_sub : adjKClique C v c ⊆ (H ⊓ G.kCliqueBranch C v c).verts := fun x hx ↦
    ⟨hx.elim (fun h ↦ h ▸ hvI.1) (fun h ↦ hCH h.1),
     adjKClique_subset_verts_kCliqueBranch G C v c hx⟩
  refine ⟨?_, hadj_sub⟩
  rw [inf_eq_top_induce (hH.isInduced hG)
    ((hG.isSubKTree_kCliqueBranch hC hCcard hvI.2 hc).isInduced hG)]
  exact isSubKTree_induce_of_closed_in_subgraph hG hH (isClique_adjKClique hvI.2 c)
    (ncard_adjKClique (Set.toFinite C) hCcard hvI.2 hc) hadj_sub Set.inter_subset_left
    (fun x hx y hy hadj ↦ ⟨hy,
      ((hG.kCliqueBranch_sdiff_spec hCcard hvI.2 hc).2 x ⟨hx.1.2, hx.2⟩).2 hadj⟩)

/-- Every vertex `x ∉ C` either belongs to `G.kCliqueNeighbors C` or lies in the tail of some
branch `G.kCliqueBranch C v c` (`v ∈ G.kCliqueNeighbors C`, `c ∈ C`). -/
theorem IsInductiveKTree.exists_kCliqueBranch_of_notMem (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) {x : V} (hxC : x ∉ C) :
    ∃ v ∈ G.kCliqueNeighbors C, ∃ c ∈ C,
      x = v ∨ x ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c := by
  classical
  have := hG.finite
  obtain ⟨v, hvC, hDv, hv_all⟩ := exists_kClique_neighbor_in_component_of_kClique hG hC hCcard
    ((G.induce Cᶜ).connectedComponentMk ⟨x, hxC⟩)
  have hv_nb : v ∈ G.kCliqueNeighbors C := ⟨hvC, hC.insert fun c hc _ ↦ hv_all c hc⟩
  obtain ⟨c₀, hc₀⟩ := Set.nonempty_of_ncard_ne_zero (by have := hG.one_le; rw [hCcard]; omega)
  by_cases hxv : x = v; · exact ⟨v, hv_nb, c₀, hc₀, Or.inl hxv⟩
  · have hxS : x ∈ (insert v C)ᶜ := fun h ↦ (h.resolve_left hxv) |> hxC
    let D := (G.induce (insert v C)ᶜ).connectedComponentMk ⟨x, hxS⟩
    obtain ⟨hcS, hno_adj, _⟩ := branchAttachVertex_spec hG (Set.toFinite C) hCcard hv_nb D
    set c := branchAttachVertex hG (Set.toFinite C) hCcard hv_nb D
    have hcv : c ≠ v := by
      intro hcv; obtain ⟨p⟩ := ConnectedComponent.eq.mp hDv
      suffices h : ∀ {a b : ↥Cᶜ} (q : (G.induce Cᶜ).Walk a b) (haS : a.1 ∈ (insert v C)ᶜ),
          (G.induce (insert v C)ᶜ).connectedComponentMk ⟨a.1, haS⟩ = D → b.1 = v → False from
        h p.reverse hxS rfl rfl
      intro a b q; induction q with
      | nil => intro haS _ hbv; exact haS (hbv ▸ Set.mem_insert v C)
      | @cons u₁ u₂ _ hadj q' ih =>
        intro hu₁S hDu₁ hbv; by_cases hu₂v : u₂.1 = v
        · exact hno_adj u₁.1 hu₁S hDu₁ (hcv ▸ (hu₂v ▸ hadj))
        · have hu₂S : u₂.1 ∈ (insert v C)ᶜ := fun h ↦ (h.resolve_left hu₂v) |> u₂.2
          exact ih hu₂S ((ConnectedComponent.eq.mpr (Adj.reachable (G := G.induce (insert v C)ᶜ)
            (show (G.induce (insert v C)ᶜ).Adj ⟨u₁.1, hu₁S⟩ ⟨u₂.1, hu₂S⟩ from
              hadj)).symm).trans hDu₁) hbv
    have hcC : c ∈ C := hcS.resolve_left hcv
    exact ⟨v, hv_nb, c, hcC,
      Or.inr ((mem_branchTail_iff hG (Set.toFinite C) hCcard hv_nb hcC x).mpr ⟨hxS, rfl⟩)⟩

private lemma exists_branch_of_isClique_not_subset (hG : G.IsInductiveKTree k)
    {C K : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    (hK : G.IsClique K) (hKcard : K.ncard = k) (hnot : ¬ (C ⊆ K)) :
    ∃ v ∈ G.kCliqueNeighbors C, ∃ c ∈ C, K ⊆ (G.kCliqueBranch C v c).verts := by
  classical
  have := hG.finite; obtain ⟨x, hxK, hxC⟩ : (K \ C).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hnot ((Set.eq_of_subset_of_ncard_le hemp (by rw [hKcard, hCcard])
      (Set.toFinite C)) ▸ Set.Subset.rfl)
  have branch_of_tail : ∀ {v c : V} (z : V), v ∈ G.kCliqueNeighbors C → c ∈ C → z ∈ K →
      z ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c →
      K ⊆ (G.kCliqueBranch C v c).verts :=
    fun z hv hc hzK hz_tail a ha ↦ if haz : a = z then haz ▸ hz_tail.1
      else ((hG.kCliqueBranch_sdiff_spec hCcard hv hc).2 _ hz_tail).2
        (hK hzK ha (Ne.symm haz))
  obtain ⟨v, hv_nb, c₀, hc₀, hcase⟩ := hG.exists_kCliqueBranch_of_notMem hC hCcard hxC
  rcases hcase with rfl | hx_tail
  · by_cases hsub_ins : K ⊆ insert x C
    · have hdiff1 : (C \ K).ncard = 1 := by
        rw [show C \ K = C \ (K \ {x}) by ext a; simp; grind,
          Set.ncard_sdiff (fun a (ha : a ∈ K \ {x}) ↦ (hsub_ins ha.1).resolve_left ha.2)
            (Set.toFinite (K \ {x})), hCcard, Set.ncard_sdiff_singleton_of_mem hxK, hKcard]
        have := hG.one_le; omega
      obtain ⟨c, hc_eq⟩ := Set.ncard_eq_one.mp hdiff1
      refine ⟨x, hv_nb, c, (hc_eq ▸ Set.mem_singleton c).1, fun a ha ↦
        adjKClique_subset_verts_kCliqueBranch G C x c ?_⟩
      by_cases hax : a = x; · exact Or.inl hax
      · refine Or.inr ⟨(hsub_ins ha).resolve_left hax, fun hac ↦ ?_⟩
        have h1 : a ∈ C \ K := ⟨(hsub_ins ha).resolve_left hax, fun haK ↦
          absurd (hac ▸ haK : c ∈ K) (hc_eq ▸ Set.mem_singleton c).2⟩
        rw [hc_eq, Set.mem_singleton_iff] at h1
        exact absurd (h1 ▸ ha : c ∈ K) (hc_eq ▸ Set.mem_singleton c).2
    · obtain ⟨y, hyK, hyS⟩ := Set.not_subset.mp hsub_ins
      set D := (G.induce (insert x C)ᶜ).connectedComponentMk ⟨y, hyS⟩
      obtain ⟨hcS, hno_adj, _⟩ := branchAttachVertex_spec hG (Set.toFinite C) hCcard hv_nb D
      set c := branchAttachVertex hG (Set.toFinite C) hCcard hv_nb D
      have hcC : c ∈ C := hcS.resolve_left fun h ↦ hno_adj y hyS rfl
        (h ▸ hK hyK hxK fun hyx ↦ hyS (hyx ▸ Set.mem_insert x C))
      exact ⟨x, hv_nb, c, hcC, branch_of_tail y hv_nb hcC hyK
        ((mem_branchTail_iff hG (Set.toFinite C) hCcard hv_nb hcC y).mpr ⟨hyS, rfl⟩)⟩
  · exact ⟨v, hv_nb, c₀, hc₀, branch_of_tail x hv_nb hc₀ hxK hx_tail⟩

private lemma leaf_nb_eq_or_exists_notMem_adjKClique {C : Set V}
    (hfin : C.Finite) (hCcard : C.ncard = k) {v c : V}
    (hv : v ∈ G.kCliqueNeighbors C) (hc : c ∈ C) {H₀ : G.Subgraph} {u : H₀.verts}
    (hu_leaf : H₀.coe.IsKLeaf k u)
    (hnb_sub : Subtype.val '' (H₀.coe.neighborSet u) ⊆ (G.kCliqueBranch C v c).verts) :
    Subtype.val '' (H₀.coe.neighborSet u) = adjKClique C v c ∨
      ∃ w ∈ H₀.coe.neighborSet u, w.1 ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c := by
  by_cases hnb_eq : Subtype.val '' (H₀.coe.neighborSet u) = adjKClique C v c
  · exact Or.inl hnb_eq
  · obtain ⟨_, ⟨w, hw, rfl⟩, hy_not⟩ := Set.not_subset.mp fun hsub_adj ↦ hnb_eq
      (Set.eq_of_subset_of_ncard_le hsub_adj (by rw [Set.ncard_image_of_injective _
        Subtype.val_injective, hu_leaf.2, ncard_adjKClique hfin hCcard hv hc])
        ((hfin.subset Set.sdiff_subset).insert v))
    exact Or.inr ⟨w, hw, hnb_sub ⟨w, hw, rfl⟩, hy_not⟩

/-- Branch arm relative to a $k$-clique `C` and neighbor `v`: `v` together with all branch tails
attached at `(v, c)` for `c ∈ C`. -/
def kCliqueArm {V : Type u} (G : SimpleGraph V) (C : Set V) (v : V) : Set V :=
  insert v (⋃ c ∈ C, (G.kCliqueBranch C v c).verts \ adjKClique C v c)

/-- Definitional expansion of `SimpleGraph.kCliqueArm`. -/
lemma kCliqueArm_def (G : SimpleGraph V) (C : Set V) (v : V) :
    G.kCliqueArm C v = insert v (⋃ c ∈ C, (G.kCliqueBranch C v c).verts \ adjKClique C v c) := rfl

/-- Membership characterization for `SimpleGraph.kCliqueArm`. -/
theorem mem_kCliqueArm_iff {C : Set V} {v x : V} :
    x ∈ G.kCliqueArm C v ↔
      x = v ∨ ∃ c ∈ C, x ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c := by
  simp only [kCliqueArm_def, Set.mem_insert_iff, Set.mem_iUnion, exists_prop]

/-- A clique neighbor `v` belongs to its own branch arm `G.kCliqueArm C v`. -/
theorem mem_kCliqueArm_self (G : SimpleGraph V) (C : Set V) (v : V) : v ∈ G.kCliqueArm C v :=
  Or.inl rfl

/-- Any vertex in the tail of `G.kCliqueBranch C v c` (`c ∈ C`) lies in `G.kCliqueArm C v`. -/
theorem mem_kCliqueArm_of_mem_sdiff {C : Set V} {v c x : V} (hc : c ∈ C)
    (hx : x ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c) : x ∈ G.kCliqueArm C v :=
  Or.inr (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, hx⟩⟩)

/-- No vertex of `G.kCliqueArm C v` (for `v ∈ G.kCliqueNeighbors C`) belongs to `C`. -/
theorem notMem_clique_of_mem_kCliqueArm {C : Set V} {v x : V}
    (hv : v ∈ G.kCliqueNeighbors C) (hx : x ∈ G.kCliqueArm C v) : x ∉ C := by
  rcases hx with rfl | hxu; · exact hv.1
  · simp only [Set.mem_iUnion] at hxu; obtain ⟨_, _, hxt⟩ := hxu
    exact fun hxC ↦ notMem_insert_of_mem_kCliqueBranch_sdiff hxt (Set.mem_insert_of_mem v hxC)

/-- The branch arms `{G.kCliqueArm C v : v ∈ G.kCliqueNeighbors C}` are pairwise disjoint. -/
theorem IsInductiveKTree.kCliqueArm_pairwiseDisjoint (hG : G.IsInductiveKTree k) {C : Set V}
    (hCcard : C.ncard = k) :
    (G.kCliqueNeighbors C).PairwiseDisjoint (G.kCliqueArm C) := by
  have := hG.finite; intro v₁ hv₁ v₂ hv₂ hne
  change Disjoint _ _; rw [Set.disjoint_left]; intro x hx₁ hx₂
  have not_adj_tail : ∀ {v c y : V}, v ∈ G.kCliqueNeighbors C → c ∈ C →
      y ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c → ¬ G.Adj y c :=
    fun hv hc hy ↦ (hG.kCliqueBranch_sdiff_spec hCcard hv hc).2 _ hy |>.1
  rcases hx₁ with rfl | hx₁u
  · rcases hx₂ with heq | hx₂u; · exact hne heq
    · simp only [Set.mem_iUnion] at hx₂u; obtain ⟨c₂, hc₂, hx_tail₂⟩ := hx₂u
      exact not_adj_tail hv₂ hc₂ hx_tail₂ (hv₁.2 (Set.mem_insert x C)
        (Set.mem_insert_of_mem _ hc₂) (fun hxc ↦ hv₁.1 (hxc ▸ hc₂)))
  · rcases hx₂ with rfl | hx₂u
    · simp only [Set.mem_iUnion] at hx₁u; obtain ⟨c₁, hc₁, hx_tail₁⟩ := hx₁u
      exact not_adj_tail hv₁ hc₁ hx_tail₁ (hv₂.2 (Set.mem_insert x C)
        (Set.mem_insert_of_mem _ hc₁) (fun hxc ↦ hv₂.1 (hxc ▸ hc₁)))
    · simp only [Set.mem_iUnion] at hx₁u hx₂u
      obtain ⟨c₁, hc₁, hx_tail₁⟩ := hx₁u; obtain ⟨c₂, hc₂, hx_tail₂⟩ := hx₂u
      obtain ⟨hxS₁, hch₁⟩ := (mem_branchTail_iff hG (Set.toFinite C) hCcard hv₁ hc₁ x).mp hx_tail₁
      obtain ⟨_, hno_adj₁, w₁, _, hDw₁, hw₁_all⟩ := branchAttachVertex_spec hG
        (Set.toFinite C) hCcard hv₁ ((G.induce (insert v₁ C)ᶜ).connectedComponentMk ⟨x, hxS₁⟩)
      rw [hch₁] at hno_adj₁ hw₁_all; obtain ⟨q⟩ := ConnectedComponent.eq.mp hDw₁.symm
      have hw₁_tail₂ := walk_mem_branchTail_of_disjoint_clique hG hCcard hv₂ hc₂ q hx_tail₂
        (fun z hz hzv₂ ↦ hno_adj₁ z.1 z.2 (ConnectedComponent.eq.mpr hz.symm)
          (hzv₂ ▸ hv₂.2 (Set.mem_insert v₂ C) (Set.mem_insert_of_mem _ hc₁)
            (fun h ↦ hv₂.1 (h ▸ hc₁))))
      have hv₁_in_B2 := ((hG.kCliqueBranch_sdiff_spec hCcard hv₂ hc₂).2 w₁ hw₁_tail₂).2
        (hw₁_all v₁ ⟨Set.mem_insert v₁ C, fun hv₁c₁ ↦ hv₁.1 (hv₁c₁ ▸ hc₁)⟩)
      by_cases hv₁_adjK2 : v₁ ∈ adjKClique C v₂ c₂
      · exact hv₁_adjK2.elim hne fun hC' ↦ hv₁.1 hC'.1
      · exact not_adj_tail hv₂ hc₂ ⟨hv₁_in_B2, hv₁_adjK2⟩ (hv₁.2 (Set.mem_insert v₁ C)
          (Set.mem_insert_of_mem _ hc₂) (fun h ↦ hv₁.1 (h ▸ hc₂)))

/-- Vertices belonging to distinct branch arms `G.kCliqueArm C w₁` and `G.kCliqueArm C w₂`
(`w₁ ≠ w₂`) are non-adjacent in `G`. -/
theorem IsInductiveKTree.not_adj_kCliqueArm (hG : G.IsInductiveKTree k) {C : Set V}
    (hCcard : C.ncard = k)
    {w₁ w₂ x y : V} (hw₁ : w₁ ∈ G.kCliqueNeighbors C) (hw₂ : w₂ ∈ G.kCliqueNeighbors C)
    (hne : w₁ ≠ w₂) (hx : x ∈ G.kCliqueArm C w₁) (hy : y ∈ G.kCliqueArm C w₂) : ¬ G.Adj x y := by
  classical
  intro hadj
  have hdisj := hG.kCliqueArm_pairwiseDisjoint hCcard hw₁ hw₂ hne
  rw [Function.onFun, Set.disjoint_left] at hdisj
  have hyC := notMem_clique_of_mem_kCliqueArm hw₂ hy
  rcases hx with rfl | hxU
  · rcases hy with rfl | hyU
    · exact not_adj_of_mem_kCliqueNeighbors hG hCcard hw₁ hw₂ hadj
    · simp only [Set.mem_iUnion] at hyU; obtain ⟨c₂, hc₂, hy_tail⟩ := hyU
      have hxB := ((hG.kCliqueBranch_sdiff_spec hCcard hw₂ hc₂).2 y hy_tail).2 hadj.symm
      exact hdisj (Or.inl rfl) (if hxw₂ : x = w₂ then Or.inl hxw₂ else mem_kCliqueArm_of_mem_sdiff
        hc₂ ⟨hxB, fun hxK ↦ hxK.elim hxw₂ fun h ↦ hw₁.1 h.1⟩)
  · simp only [Set.mem_iUnion] at hxU; obtain ⟨c₁, hc₁, hx_tail⟩ := hxU
    have hyB := ((hG.kCliqueBranch_sdiff_spec hCcard hw₁ hc₁).2 x hx_tail).2 hadj
    exact hdisj (if hyw₁ : y = w₁ then Or.inl hyw₁ else mem_kCliqueArm_of_mem_sdiff hc₁
      ⟨hyB, fun hyK ↦ hyK.elim hyw₁ fun h ↦ hyC h.1⟩) hy

/-- **Unique branch for sub-$k$-trees not containing `C`**: every sub-$k$-tree `H` of `G` with
`¬ (C ⊆ H.verts)` is a subgraph of `G.kCliqueBranch C v c` for a unique pair `(v, c)` with
`v ∈ G.kCliqueNeighbors C` and `c ∈ C`. -/
theorem IsInductiveKTree.existsUnique_isSubKTree_kCliqueBranch_of_not_subset
    (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    {H : G.Subgraph} (hH : H.IsSubKTree k) (hnot : ¬ (C ⊆ H.verts)) :
    ∃! p : V × V, p.1 ∈ G.kCliqueNeighbors C ∧ p.2 ∈ C ∧ H ≤ G.kCliqueBranch C p.1 p.2 := by
  classical
  have := hG.finite
  have hex : ∃ p : V × V, p.1 ∈ G.kCliqueNeighbors C ∧ p.2 ∈ C ∧
      H.verts ⊆ (G.kCliqueBranch C p.1 p.2).verts := by
    suffices h : ∀ (n : ℕ) (H₀ : G.Subgraph), H₀.IsSubKTree k → ¬ (C ⊆ H₀.verts) →
        Nat.card H₀.verts - k ≤ n → ∃ p : V × V, p.1 ∈ G.kCliqueNeighbors C ∧ p.2 ∈ C ∧
          H₀.verts ⊆ (G.kCliqueBranch C p.1 p.2).verts from h (Nat.card V - k) H hH hnot
        (Nat.sub_le_sub_right (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) k)
    intro n; induction n with
    | zero =>
      intro H₀ hH₀ hnot₀ hlen
      have hk_le := hH₀.le_card; have hH₀_card : Nat.card H₀.verts = k := by omega
      have htop : H₀.coe = ⊤ := hH₀.eq_top_of_card_eq hH₀_card
      have hcl : G.IsClique H₀.verts := fun a ha b hb hab ↦ by
        have hadj' : (⊤ : SimpleGraph H₀.verts).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
          fun h ↦ hab (congrArg Subtype.val h)
        rw [← htop] at hadj'; exact H₀.adj_sub hadj'
      obtain ⟨v, hv_nb, c, hcC, hsub⟩ := exists_branch_of_isClique_not_subset hG hC hCcard
        hcl (by rw [← Nat.card_coe_set_eq, hH₀_card]) hnot₀
      exact ⟨(v, c), hv_nb, hcC, hsub⟩
    | succ n ih =>
      intro H₀ hH₀ hnot₀ hlen; by_cases hH₀_card : Nat.card H₀.verts = k
      · exact ih H₀ hH₀ hnot₀ (by omega)
      · have hH₀_ge : k + 1 ≤ Nat.card H₀.verts := by have := hH₀.le_card; omega
        obtain ⟨u, _, _, hu_leaf, _⟩ := hH₀.exists_two_isKLeaf hH₀_ge
        let H₀' : G.Subgraph := (⊤ : G.Subgraph).induce (H₀.verts \ {u.1})
        have hlen' : Nat.card H₀'.verts - k ≤ n := by
          rw [Nat.card_coe_set_eq] at hlen ⊢; change (H₀.verts \ {u.1}).ncard - k ≤ n
          have := Set.ncard_sdiff_singleton_add_one u.2 (Set.toFinite _); omega
        obtain ⟨⟨v, c⟩, hv_nb, hcC, hsub'⟩ := ih H₀'
          (isSubKTree_induce_sdiff_singleton hG hH₀ hu_leaf)
          (fun hsub ↦ hnot₀ (hsub.trans Set.sdiff_subset)) hlen'
        refine ⟨(v, c), hv_nb, hcC, fun a ha ↦ ?_⟩; by_cases hau : a = u.1
        · rw [hau]; clear a ha hau
          have hnb_sub : Subtype.val '' (H₀.coe.neighborSet u) ⊆
              (G.kCliqueBranch C v c).verts := by
            rintro _ ⟨w, hw, rfl⟩
            exact hsub' ⟨w.2, fun hwu ↦ H₀.coe.loopless.irrefl u (Subtype.ext hwu ▸ hw)⟩
          rcases leaf_nb_eq_or_exists_notMem_adjKClique (Set.toFinite C) hCcard hv_nb hcC
            hu_leaf hnb_sub with hnb_eq | ⟨w, hw, hw_tail⟩
          · have hadj_all : ∀ z ∈ adjKClique C v c, G.Adj u.1 z := fun z hz ↦ by
              rw [← hnb_eq] at hz; obtain ⟨w, hw, rfl⟩ := hz; exact H₀.adj_sub hw
            have hu_not_nb : ∀ z ∈ adjKClique C v c, z ≠ u.1 := fun z hz hzu ↦ by
              rw [← hnb_eq] at hz; obtain ⟨w, hw, hwz⟩ := hz
              exact H₀.coe.loopless.irrefl u (Subtype.ext (hwz.trans hzu) ▸ hw)
            have huc : u.1 ≠ c := fun huc ↦ hnot₀ fun x hxC ↦
              if hxc : x = c then hxc ▸ huc ▸ u.2 else by
                obtain ⟨w, _, hw⟩ : x ∈ Subtype.val '' (H₀.coe.neighborSet u) :=
                  hnb_eq ▸ Or.inr ⟨hxC, hxc⟩
                exact hw ▸ w.2
            have huS : u.1 ∈ (insert v C)ᶜ := fun h ↦ h.elim
              (fun huv ↦ hu_not_nb v (Or.inl rfl) huv.symm)
              (fun huC ↦ hu_not_nb u.1 (Or.inr ⟨huC, huc⟩) rfl)
            exact (mem_branchTail_of_all_adj hG (Set.toFinite C) hCcard hv_nb hcC huS hadj_all).1
          · exact ((hG.kCliqueBranch_sdiff_spec hCcard hv_nb hcC).2 w.1 hw_tail).2
              (H₀.adj_sub hw).symm
        · exact hsub' ⟨ha, hau⟩
  obtain ⟨p, hp1, hp2, hsub⟩ := hex
  refine ⟨p, ⟨hp1, hp2, ⟨hsub, fun {a b} hadj ↦ ⟨hsub (H.edge_vert hadj),
    hsub (H.edge_vert ((H.adj_comm _ _).mp hadj)), H.adj_sub hadj⟩⟩⟩, ?_⟩
  rintro ⟨v₂, c₂⟩ ⟨hv₂, hc₂, hle₂⟩; by_contra hne
  have hk_le : k ≤ H.verts.ncard := by rw [← Nat.card_coe_set_eq]; exact hH.le_card
  have h1_le := hG.one_le; have hinter_sub := Set.subset_inter hsub hle₂.1
  have mem_arm : ∀ (v c x : V), c ∈ C → x ∈ (G.kCliqueBranch C v c).verts → x ∉ C →
      x ∈ G.kCliqueArm C v := fun v c x hc hxB hxC ↦
    if hxv : x = v then Or.inl hxv
    else mem_kCliqueArm_of_mem_sdiff hc ⟨hxB, fun h ↦ h.elim hxv fun h ↦ hxC h.1⟩
  obtain ⟨x₀, hx₀H, hx₀C⟩ := Set.not_subset.mp fun hsubC ↦ hnot (Set.eq_of_subset_of_ncard_le
    hsubC (by rw [hCcard]; exact hk_le) (Set.toFinite C)).symm.subset
  obtain ⟨hx₀B1, hx₀B2⟩ := hinter_sub hx₀H; have hv_eq : p.1 = v₂ := by_contra fun hne_v ↦ by
    have hdisj := hG.kCliqueArm_pairwiseDisjoint hCcard hp1 hv₂ hne_v
    rw [Function.onFun, Set.disjoint_left] at hdisj
    exact hdisj (mem_arm p.1 p.2 x₀ hp2 hx₀B1 hx₀C) (mem_arm v₂ c₂ x₀ hc₂ hx₀B2 hx₀C)
  subst hv_eq; have hc_ne : p.2 ≠ c₂ := fun h ↦ hne (Prod.ext rfl h.symm)
  have hinter_sub2 : (G.kCliqueBranch C p.1 p.2).verts ∩ (G.kCliqueBranch C p.1 c₂).verts ⊆
      insert p.1 (C \ {p.2, c₂}) := by
    intro x ⟨hx1, hx2⟩
    by_cases hx_adj1 : x ∈ adjKClique C p.1 p.2
    · rcases hx_adj1 with rfl | ⟨hxC, hxc1⟩; · exact Or.inl rfl
      · by_cases hx_adj2 : x ∈ adjKClique C p.1 c₂
        · exact hx_adj2.elim Or.inl fun ⟨_, hxc2⟩ ↦ Or.inr ⟨hxC, fun h ↦ h.elim hxc1 hxc2⟩
        · exact absurd (Set.mem_insert_of_mem _ hxC)
            (notMem_insert_of_mem_kCliqueBranch_sdiff ⟨hx2, hx_adj2⟩)
    · by_cases hx_adj2 : x ∈ adjKClique C p.1 c₂
      · exact hx_adj2.elim Or.inl fun ⟨hxC, _⟩ ↦
          absurd (Set.mem_insert_of_mem _ hxC)
            (notMem_insert_of_mem_kCliqueBranch_sdiff ⟨hx1, hx_adj1⟩)
      · exact absurd (hG.eq_of_mem_kCliqueBranch_sdiff hCcard hp1 hp2 hc₂
          ⟨hx1, hx_adj1⟩ ⟨hx2, hx_adj2⟩) hc_ne
  have h1 := (Set.ncard_le_ncard (hinter_sub.trans hinter_sub2)).trans_eq
    (Set.ncard_insert_of_notMem (fun h ↦ hp1.1 h.1) (Set.toFinite _))
  have hlt_diff : (C \ {p.2, c₂}).ncard < (C \ {p.2}).ncard := Set.ncard_lt_ncard
    (ssubset_of_subset_of_ne (fun x hx ↦ ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩) fun heq ↦ by
      have : c₂ ∈ C \ {p.2} := ⟨hc₂, hc_ne.symm⟩; rw [← heq] at this; exact this.2 (Or.inr rfl))
    (Set.toFinite _)
  rw [Set.ncard_sdiff_singleton_of_mem hp2, hCcard] at hlt_diff; omega

/-- If a sub-$k$-tree `H` containing `C` meets the branch tail of `G.kCliqueBranch C v c` at
some vertex `x`, then `H` must contain the attachment neighbor `v`. -/
theorem IsInductiveKTree.mem_kCliqueNeighbors_of_mem_kCliqueBranch_sdiff (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    {H : G.Subgraph} (hH : H.IsSubKTree k) (hCH : C ⊆ H.verts)
    {v c x : V} (hv : v ∈ G.kCliqueNeighbors C) (hc : c ∈ C)
    (hx_tail : x ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c) (hxH : x ∈ H.verts) :
    v ∈ H.verts := by
  have hV : Finite V := hG.finite
  suffices h : ∀ H₀ : G.Subgraph, H₀.IsSubKTree k → C ⊆ H₀.verts →
      ∀ x₀ ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c, x₀ ∈ H₀.verts → v ∈ H₀.verts from
    h H hH hCH x hx_tail hxH
  intro H₀ hH₀ hCH₀; revert hH₀ hCH₀; refine isSubKTree_clique_induction hG hC hCcard (fun H₀ ↦
      ∀ x₀ ∈ (G.kCliqueBranch C v c).verts \ adjKClique C v c, x₀ ∈ H₀.verts → v ∈ H₀.verts)
    (fun H₀ _ hHeq x₀ hx₀_tail hx₀H₀ ↦ False.elim
      (notMem_insert_of_mem_kCliqueBranch_sdiff hx₀_tail (Set.mem_insert_of_mem _ (hHeq ▸ hx₀H₀))))
    (fun H₀ hH₀ _ u _ hu_leaf ih x₀ hx₀_tail hx₀H₀ ↦ ?_)
  by_cases hx₀u : x₀ = u.1
  · subst hx₀u
    have hnb_sub : Subtype.val '' (H₀.coe.neighborSet u) ⊆ (G.kCliqueBranch C v c).verts := by
      rintro _ ⟨w, hw, rfl⟩
      exact ((hG.kCliqueBranch_sdiff_spec hCcard hv hc).2 u.1 hx₀_tail).2 (H₀.adj_sub hw)
    rcases leaf_nb_eq_or_exists_notMem_adjKClique (Set.toFinite C) hCcard hv hc
      hu_leaf hnb_sub with hnb_eq | ⟨w, hw, hw_tail⟩
    · obtain ⟨w, _, rfl⟩ := (hnb_eq ▸ Or.inl rfl : v ∈ Subtype.val '' (H₀.coe.neighborSet u))
      exact w.2
    · exact (ih w.1 hw_tail ⟨w.2, fun hwu ↦ H₀.coe.loopless.irrefl u (Subtype.ext hwu ▸ hw)⟩).1
  · exact (ih x₀ hx₀_tail ⟨hx₀H₀, hx₀u⟩).1

private lemma verts_eq_biUnion_kCliqueBranch (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    {H : G.Subgraph} (hH : H.IsSubKTree k) (hCH : C ⊆ H.verts) :
    H.verts = C ∪ ⋃ v ∈ H.verts ∩ G.kCliqueNeighbors C,
      insert v (⋃ c ∈ C, (H ⊓ G.kCliqueBranch C v c).verts \ adjKClique C v c) := by
  ext x; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_sdiff]
  refine ⟨fun hxH ↦ ?_, fun h ↦ ?_⟩
  · by_cases hxC : x ∈ C; · exact Or.inl hxC
    · right; obtain ⟨v, hv_nb, c, hcC, rfl | hx_tail⟩ :=
        hG.exists_kCliqueBranch_of_notMem hC hCcard hxC
      · exact ⟨x, ⟨hxH, hv_nb⟩, Or.inl rfl⟩
      · exact ⟨v, ⟨hG.mem_kCliqueNeighbors_of_mem_kCliqueBranch_sdiff
            hC hCcard hH hCH hv_nb hcC hx_tail hxH, hv_nb⟩,
          Or.inr ⟨c, hcC, ⟨hxH, hx_tail.1⟩, hx_tail.2⟩⟩
  · rcases h with hxC | ⟨v, hvI, rfl | ⟨c, _, ⟨hxH, _⟩, _⟩⟩
    · exact hCH hxC
    · exact hvI.1
    · exact hxH

/-- Every sub-$k$-tree `H` of `G` containing `C` is uniquely determined by
`I = H.verts ∩ G.kCliqueNeighbors C` and the family of branch intersections
`H ⊓ G.kCliqueBranch C v c` (`v ∈ I`, `c ∈ C`). -/
theorem IsInductiveKTree.eq_of_kCliqueBranch_inf (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    {H₁ H₂ : G.Subgraph} (hH₁ : H₁.IsSubKTree k) (hH₂ : H₂.IsSubKTree k)
    (hCH₁ : C ⊆ H₁.verts) (hCH₂ : C ⊆ H₂.verts)
    (hI : H₁.verts ∩ G.kCliqueNeighbors C = H₂.verts ∩ G.kCliqueNeighbors C)
    (hB : ∀ v ∈ H₁.verts ∩ G.kCliqueNeighbors C, ∀ c ∈ C,
      H₁ ⊓ G.kCliqueBranch C v c = H₂ ⊓ G.kCliqueBranch C v c) : H₁ = H₂ := by
  refine hH₁.eq_of_verts_eq hG hH₂ ?_
  rw [verts_eq_biUnion_kCliqueBranch hG hC hCcard hH₁ hCH₁,
    verts_eq_biUnion_kCliqueBranch hG hC hCcard hH₂ hCH₂]
  congr 1; ext x; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨v, hv, hx⟩ ↦ ⟨v, hI ▸ hv, hx.elim Or.inl fun hxu ↦ ?_⟩,
    fun ⟨v, hv, hx⟩ ↦ have hv₁ := hI.symm ▸ hv; ⟨v, hv₁, hx.elim Or.inl fun hxu ↦ ?_⟩⟩
  · simp only [Set.mem_iUnion] at hxu; obtain ⟨c, hc, hxc⟩ := hxu
    exact Or.inr (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, hB v hv c hc ▸ hxc⟩⟩)
  · simp only [Set.mem_iUnion] at hxu; obtain ⟨c, hc, hxc⟩ := hxu
    exact Or.inr (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, (hB v hv₁ c hc).symm ▸ hxc⟩⟩)

/-- **Branch vertex-count formula**: for any sub-$k$-tree `H` of `G` containing `C`, the vertex
cardinality of `H` decomposes additively over `I = H.verts ∩ G.kCliqueNeighbors C` and `C`. -/
theorem IsInductiveKTree.ncard_verts_eq_of_clique_subset (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    {H : G.Subgraph} (hH : H.IsSubKTree k) (hCH : C ⊆ H.verts) :
    Nat.card H.verts = k + ∑ᶠ v ∈ H.verts ∩ G.kCliqueNeighbors C,
        (1 + ∑ᶠ c ∈ C, (Nat.card (H ⊓ G.kCliqueBranch C v c).verts - k)) := by
  have hV : Finite V := hG.finite
  classical
  let I := H.verts ∩ G.kCliqueNeighbors C
  let tail : V → V → Set V := fun v c ↦ (H ⊓ G.kCliqueBranch C v c).verts \ adjKClique C v c
  let arm : V → Set V := fun v ↦ insert v (⋃ c ∈ C, tail v c)
  have harm_sub : ∀ v : V, arm v ⊆ G.kCliqueArm C v := by
    rintro v _ (rfl | hxu); · exact Or.inl rfl
    · simp only [Set.mem_iUnion] at hxu; obtain ⟨c, hc, hxc⟩ := hxu
      exact mem_kCliqueArm_of_mem_sdiff hc ⟨hxc.1.2, hxc.2⟩
  have hdisj_C : Disjoint C (⋃ v ∈ I, arm v) := by
    rw [Set.disjoint_left]; intro x hxC hxu; simp only [Set.mem_iUnion] at hxu
    obtain ⟨v, hv, hxv⟩ := hxu; exact notMem_clique_of_mem_kCliqueArm hv.2 (harm_sub v hxv) hxC
  conv_lhs => rw [Nat.card_coe_set_eq, verts_eq_biUnion_kCliqueBranch hG hC hCcard hH hCH,
    Set.ncard_union_eq hdisj_C (Set.toFinite C) (Set.toFinite _), hCcard]
  refine congrArg (k + ·) ?_
  rw [(Set.toFinite I).ncard_biUnion (fun v _ ↦ Set.toFinite (arm v))
    (fun v₁ hv₁ v₂ hv₂ hne ↦ (hG.kCliqueArm_pairwiseDisjoint hCcard hv₁.2 hv₂.2 hne).mono
      (harm_sub v₁) (harm_sub v₂))]
  refine finsum_mem_congr rfl fun v hv ↦ ?_
  have hv_not_union : v ∉ ⋃ c ∈ C, tail v c := by
    simp only [Set.mem_iUnion]; rintro ⟨c, _, hx_tail⟩
    exact notMem_insert_of_mem_kCliqueBranch_sdiff ⟨hx_tail.1.2, hx_tail.2⟩ (Set.mem_insert v C)
  rw [show arm v = insert v (⋃ c ∈ C, tail v c) from rfl,
    Set.ncard_insert_of_notMem hv_not_union (Set.toFinite _),
    (Set.toFinite C).ncard_biUnion (fun c _ ↦ Set.toFinite (tail v c)) fun c₁ hc₁ c₂ hc₂ hne ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne
        (hG.eq_of_mem_kCliqueBranch_sdiff hCcard hv.2 hc₁ hc₂
          ⟨hx₁.1.2, hx₁.2⟩ ⟨hx₂.1.2, hx₂.2⟩),
    Nat.add_comm _ 1]
  refine congrArg (1 + ·) (finsum_mem_congr rfl fun c hc ↦ ?_)
  rw [Nat.card_coe_set_eq,
    Set.ncard_sdiff (hG.isSubKTree_inf_kCliqueBranch hC hCcard hH hCH hv hc).2,
    ncard_adjKClique (Set.toFinite C) hCcard hv.2 hc]

end CliqueBranches

end SimpleGraph
