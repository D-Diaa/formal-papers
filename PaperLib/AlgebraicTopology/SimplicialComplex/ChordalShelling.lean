module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ChordalEdge

/-!
# Vertex Decomposability of Small Shellable Complexes via Chordal Complement Complexes

This module establishes the chordal-shelling bridge from pure shellability to vertex
decomposability for small-support simplicial complexes:

1. **One-dimensional shellable complexes**:
   - `PreAbstractSimplicialComplex.IsShellable.isVertexDecomposable_one`: every `1`-dimensional
     shellable precomplex is vertex decomposable by leaf-peeling along a spanning tree of its
     connected `1`-skeleton.
2. **Shellable `d`-complexes on at most `d + 2` vertices**:
   - `PreAbstractSimplicialComplex.IsShellable.isVertexDecomposable_of_ncard_le`: every
     `d`-dimensional shellable precomplex on at most `d + 2` active vertices is vertex
     decomposable.
3. **Shellable `d`-complexes on at most `d + 3` vertices**:
   - `PreAbstractSimplicialComplex.IsShellable.isVertexDecomposable_of_ncard_le_add_three` and
     `AbstractSimplicialComplex.IsShellable.isVertexDecomposable_of_card_le_add_three`: using
     Dochtermann's lemma (`SimpleGraph.isChordal_iff_isShellable_complementFacetComplex`) and
     Dirac's simplicial-vertex theorem on chordal graphs, every `d`-dimensional shellable complex
     on at most `d + 3` vertices is vertex decomposable.
4. **Concrete `d = 2, n = 5` witness**:
   - `AbstractSimplicialComplex.pathFiveComplementComplex` and
     `AbstractSimplicialComplex.isVertexDecomposable_of_isShellable_fin_five`, witnessing a
     non-simplex `2`-dimensional shellable abstract simplicial complex on `Fin 5` that is vertex
     decomposable.

## Main declarations

- `PreAbstractSimplicialComplex.IsShellable.isVertexDecomposable_one`,
  `PreAbstractSimplicialComplex.IsShellable.isVertexDecomposable_of_ncard_le`,
  `PreAbstractSimplicialComplex.IsShellable.isVertexDecomposable_of_ncard_le_add_three`.
- `AbstractSimplicialComplex.IsShellable.isVertexDecomposable_of_card_le_add_three`.
- `AbstractSimplicialComplex.pathFiveComplementComplex`,
  `AbstractSimplicialComplex.pathFiveComplementComplex_def`,
  `AbstractSimplicialComplex.mem_pathFiveComplementComplex_iff`,
  `AbstractSimplicialComplex.isVertexDecomposable_of_isShellable_fin_five`.
-/

@[expose] public section

namespace PreAbstractSimplicialComplex

/-! ### 1. One-dimensional shellable complexes -/

section SmallVertexDecomposable

private lemma isVertexDecomposable_one_aux {ι : Type*} [DecidableEq ι] :
    ∀ n : ℕ, ∀ K : PreAbstractSimplicialComplex ι, K.faces.Finite → K.IsPure 1 →
      K.vertices.ncard = n → (K = ⊥ ∨ (K.oneSkeleton.induce K.vertices).Connected) →
      K.IsVertexDecomposable := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro K hfin hpure hn hdisj
    rcases hdisj with rfl | hconn
    · exact isVertexDecomposable_bot
    · have hKbot : K ≠ ⊥ := by
        intro hbot
        have := hconn.nonempty
        rw [hbot, vertices_bot] at this
        exact Set.not_nonempty_empty (Set.nonempty_coe_sort.mp this)
      obtain ⟨v₀, hv₀⟩ := vertices_nonempty_iff.mpr hKbot
      obtain ⟨F₀, hF₀K, _, hF₀card⟩ := hpure.exists_coface (mem_vertices.mp hv₀)
      have hF₀sub : (F₀ : Set ι) ⊆ K.vertices := fun _ hx ↦ mem_vertices_of_mem hF₀K hx
      have hVfin : K.vertices.Finite := isFinite_iff_faces_finite.mpr hfin
      have h2le : 2 ≤ n := by
        have hle' := Set.ncard_le_ncard hF₀sub hVfin
        rw [Set.ncard_coe_finset, hF₀card, hn] at hle'
        omega
      rcases eq_or_lt_of_le h2le with rfl | h3le
      · have hFeq : (F₀ : Set ι) = K.vertices :=
          Set.eq_of_subset_of_ncard_le hF₀sub (by rw [Set.ncard_coe_finset, hF₀card, hn]) hVfin
        have hKsim : K = simplex F₀ := SetLike.ext fun σ ↦ by
          rw [mem_simplex]
          refine ⟨fun hσ ↦ ⟨(K.isRelLowerSet_faces hσ).1, fun x hx ↦ ?_⟩,
            fun ⟨hσne, hsub⟩ ↦ (K.isRelLowerSet_faces hF₀K).2 hsub hσne⟩
          have hxV : x ∈ K.vertices := mem_vertices_of_mem hσ hx
          rwa [← hFeq, Finset.mem_coe] at hxV
        rw [hKsim]; exact IsVertexDecomposable.simplex F₀
      · classical
        let _ : Fintype K.vertices := hVfin.fintype
        have hcardV : 3 ≤ Fintype.card K.vertices := by
          simpa [Nat.card_eq_fintype_card] using (hn ▸ h3le)
        have : Nontrivial K.vertices := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        let G := K.oneSkeleton.induce K.vertices
        obtain ⟨T, hTG, hTtree⟩ := hconn.exists_isTree_le
        obtain ⟨v, _, _, hvdeg, _⟩ := hTtree.exists_ne_and_degree_eq_one
        have hT_del_conn : (T.induce ({v}ᶜ : Set K.vertices)).Connected :=
          hTtree.connected.induce_compl_singleton_of_degree_eq_one hvdeg
        have hG_del_conn : (G.induce ({v}ᶜ : Set K.vertices)).Connected :=
          hT_del_conn.mono fun _ _ h ↦ hTG h
        have hcard_compl : 2 ≤ Fintype.card ({v}ᶜ : Set K.vertices) := by
          have := Fintype.card_compl_set ({v} : Set K.vertices)
          simp only [Fintype.card_unique] at this
          omega
        have : Nontrivial ({v}ᶜ : Set K.vertices) :=
          Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have hnbr_compl : ∀ w : K.vertices, w ≠ v →
            ∃ y : K.vertices, y ≠ v ∧ G.Adj w y := by
          intro w hw
          obtain ⟨z, hz⟩ := exists_ne (⟨w, hw⟩ : ({v}ᶜ : Set K.vertices))
          obtain ⟨p⟩ := hG_del_conn ⟨w, hw⟩ z
          have hne_p : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hz.symm
          exact ⟨p.snd.1, p.snd.2, p.adj_snd hne_p⟩
        let M := deletion K {v.1}
        have hM_vert : M.vertices = K.vertices \ {v.1} := by
          ext w; simp [M, mem_vertices, mem_deletion, eq_comm]
        have hM_ncard : M.vertices.ncard = n - 1 := by
          rw [hM_vert, Set.ncard_sdiff_singleton_of_mem v.2, hn]
        have hM_ne : M ≠ ⊥ := by
          rw [← vertices_nonempty_iff]
          exact (Set.ncard_pos (hVfin.subset (by rw [hM_vert]; exact Set.sdiff_subset))).mp
            (by omega)
        have hM_pure : M.IsPure 1 := by
          refine isPure_iff.mpr fun σ hσ ↦ ?_
          obtain ⟨hσK, hvσ⟩ := mem_deletion.mp hσ
          have hle2 := hpure.card_le hσK
          have hpos := Finset.card_pos.mpr (K.isRelLowerSet_faces hσK).1
          rcases (by omega : σ.card = 1 ∨ σ.card = 2) with h1 | h2
          · obtain ⟨w₀, rfl⟩ := Finset.card_eq_one.mp h1
            have hw₀K : w₀ ∈ K.vertices := mem_vertices.mp hσK
            have hw₀ne : w₀ ≠ v.1 := fun h ↦ hvσ (by simp [h])
            obtain ⟨y, hyne, hadj⟩ := hnbr_compl ⟨w₀, hw₀K⟩ (fun h ↦ hw₀ne (congrArg Subtype.val h))
            have hyne' : y.1 ≠ v.1 := fun h ↦ hyne (Subtype.ext h)
            have hmemK : ({w₀, y.1} : Finset ι) ∈ K := (oneSkeleton_adj.mp hadj).2
            have hmemM : ({w₀, y.1} : Finset ι) ∈ M := mem_deletion.mpr ⟨hmemK, fun hsub ↦ by
              rcases Finset.mem_insert.mp (Finset.singleton_subset_iff.mp hsub) with h | h
              · exact hw₀ne h.symm
              · exact hyne' (Finset.mem_singleton.mp h).symm⟩
            refine ⟨{w₀, y.1}, hmemM, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
              Finset.card_pair (oneSkeleton_adj.mp hadj).1⟩
          · exact ⟨σ, hσ, Finset.Subset.rfl, h2⟩
        have hshed : K.IsSheddingVertex v.1 := by
          refine isSheddingVertex_iff.mpr ⟨v.2, hM_ne, fun F hF ↦ ?_⟩
          have hFcard : F.card = 2 := hM_pure.card_eq_of_maximal hF
          exact ⟨deletion_le hF.prop, fun τ hτ hFτ ↦
            (Finset.eq_of_subset_of_card_le hFτ (by rw [hFcard]; exact hpure.card_le hτ)).symm.le⟩
        have hM_conn : (M.oneSkeleton.induce M.vertices).Connected := by
          let iso : G.induce ({v}ᶜ : Set K.vertices) ≃g M.oneSkeleton.induce M.vertices :=
            { toFun := fun x ↦ ⟨x.1.1, by
                rw [hM_vert]; exact ⟨x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩⟩
              invFun := fun y ↦ ⟨⟨y.1, ((Set.ext_iff.mp hM_vert y.1).mp y.2).1⟩,
                fun h ↦ ((Set.ext_iff.mp hM_vert y.1).mp y.2).2 (congrArg Subtype.val h)⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := fun {a b} ↦ by
                simp only [SimpleGraph.induce_adj, G, oneSkeleton_adj, M, mem_deletion,
                  Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun ⟨hne, hmem, ha, hb⟩ ↦ ⟨hne, hmem⟩,
                  fun ⟨hne, hmem⟩ ↦ ⟨hne, hmem, fun h ↦ a.2 (Subtype.ext h.symm),
                    fun h ↦ b.2 (Subtype.ext h.symm)⟩⟩ }
          exact iso.connected_iff.mp hG_del_conn
        have hdel_vd : M.IsVertexDecomposable :=
          ih (n - 1) (by omega) M (hfin.subset deletion_le) hM_pure hM_ncard (Or.inr hM_conn)
        have hlk_vd : (link K {v.1}).IsVertexDecomposable :=
          isVertexDecomposable_of_card_le_one (hfin.subset link_le) fun ρ hρ ↦ by
            obtain ⟨_, hdis, hρv⟩ := mem_link_nonempty.mp hρ
            have hle := hpure.card_le hρv
            rw [Finset.card_union_of_disjoint hdis, Finset.card_singleton] at hle
            omega
        exact IsVertexDecomposable.step K v.1 hshed hdel_vd hlk_vd

/-- Every `1`-dimensional shellable simplicial precomplex is vertex decomposable. -/
theorem IsShellable.isVertexDecomposable_one {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.IsShellable 1) :
    K.IsVertexDecomposable := by
  by_cases hbot : K = ⊥
  · rw [hbot]; exact isVertexDecomposable_bot
  · exact isVertexDecomposable_one_aux K.vertices.ncard K hK.finite_faces hK.isPure rfl
      (Or.inr (hK.connected_induce_oneSkeleton le_rfl hbot))

/-! ### 2. Shellable `d`-complexes on at most `d + 2` vertices -/

/-- Every `d`-dimensional shellable simplicial precomplex on at most `d + 2` active vertices is
vertex decomposable. -/
theorem IsShellable.isVertexDecomposable_of_ncard_le {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) (hle : K.vertices.ncard ≤ d + 2) :
    K.IsVertexDecomposable := by
  induction d generalizing K with
  | zero =>
    exact isVertexDecomposable_of_card_le_one hK.finite_faces fun _ hσ ↦ hK.isPure.card_le hσ
  | succ d ih =>
    by_cases hbot : K = ⊥
    · rw [hbot]; exact isVertexDecomposable_bot
    · obtain ⟨v₀, hv₀⟩ := vertices_nonempty_iff.mpr hbot
      obtain ⟨F₀, hF₀K, _, hF₀card⟩ := hK.isPure.exists_coface (mem_vertices.mp hv₀)
      have hVfin : K.vertices.Finite := isFinite_iff_faces_finite.mpr hK.finite_faces
      have hF₀sub : (F₀ : Set ι) ⊆ K.vertices := fun _ hx ↦ mem_vertices_of_mem hF₀K hx
      have hF₀le : d + 2 ≤ K.vertices.ncard := by
        rw [← hF₀card, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hF₀sub hVfin
      rcases eq_or_lt_of_le hF₀le with hEq | hLt
      · have hFeq : (F₀ : Set ι) = K.vertices :=
          Set.eq_of_subset_of_ncard_le hF₀sub (by rw [Set.ncard_coe_finset, hF₀card, hEq]) hVfin
        have hKsim : K = simplex F₀ := SetLike.ext fun σ ↦ by
          rw [mem_simplex]
          refine ⟨fun hσ ↦ ⟨(K.isRelLowerSet_faces hσ).1, fun x hx ↦ ?_⟩,
            fun ⟨hσne, hsub⟩ ↦ (K.isRelLowerSet_faces hF₀K).2 hsub hσne⟩
          have hxV : x ∈ K.vertices := mem_vertices_of_mem hσ hx
          rwa [← hFeq, Finset.mem_coe] at hxV
        rw [hKsim]; exact IsVertexDecomposable.simplex F₀
      · have hVcard : K.vertices.ncard = d + 3 := by omega
        have hcard_fin : hVfin.toFinset.card = d + 3 := by
          rw [← Set.ncard_coe_finset, hVfin.coe_toFinset, hVcard]
        have hsub_fin : F₀ ⊆ hVfin.toFinset := fun x hx ↦ hVfin.mem_toFinset.mpr (hF₀sub hx)
        have hdiff_ne : (hVfin.toFinset \ F₀).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset hsub_fin, hcard_fin, hF₀card]; omega)
        obtain ⟨v, hv⟩ := hdiff_ne
        obtain ⟨hvV, hvF₀⟩ := Finset.mem_sdiff.mp hv
        have hv_vert : v ∈ K.vertices := hVfin.mem_toFinset.mp hvV
        have hF₀_eq : F₀ = hVfin.toFinset.erase v := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hsub_fin, hvF₀⟩) ?_
          rw [Finset.card_erase_of_mem hvV, hcard_fin, hF₀card]; omega
        have hdel_eq : deletion K {v} = simplex F₀ := SetLike.ext fun σ ↦ by
          rw [mem_deletion, mem_simplex, Finset.singleton_subset_iff]
          constructor
          · rintro ⟨hσK, hvσ⟩
            refine ⟨(K.isRelLowerSet_faces hσK).1, ?_⟩
            rw [hF₀_eq]
            exact Finset.subset_erase.mpr
              ⟨fun x hx ↦ hVfin.mem_toFinset.mpr (mem_vertices_of_mem hσK hx), hvσ⟩
          · rintro ⟨hσne, hσF₀⟩
            exact ⟨(K.isRelLowerSet_faces hF₀K).2 hσF₀ hσne, fun hvσ ↦ hvF₀ (hσF₀ hvσ)⟩
        have hdel_ne : deletion K {v} ≠ ⊥ := by
          rw [hdel_eq]
          intro hbot'
          exact (hbot' ▸ self_mem_simplex.mpr (Finset.card_pos.mp (by omega))).elim
        have hshed : K.IsSheddingVertex v := by
          refine isSheddingVertex_iff.mpr ⟨hv_vert, hdel_ne, fun F hF ↦ ?_⟩
          rw [hdel_eq] at hF
          have hFF₀ : F = F₀ := Finset.Subset.antisymm (mem_simplex.mp hF.prop).2
            (hF.2 (self_mem_simplex.mpr (Finset.card_pos.mp (by omega)))
              (mem_simplex.mp hF.prop).2)
          subst F
          exact ⟨hF₀K, fun τ hτ hsub ↦
            (Finset.eq_of_subset_of_card_le hsub
              (by rw [hF₀card]; exact hK.isPure.card_le hτ)).symm.le⟩
        have hlk_vert :
            (_root_.PreAbstractSimplicialComplex.link K {v}).vertices ⊆
              K.vertices \ {v} := by
          intro w hw
          obtain ⟨_, hdis, hwv⟩ := mem_link_nonempty.mp (mem_vertices.mp hw)
          exact ⟨mem_vertices_of_mem hwv
              (Finset.mem_union_left {v} (Finset.mem_singleton_self w)),
            fun h ↦ Finset.disjoint_singleton_right.mp hdis (h ▸ Finset.mem_singleton_self w)⟩
        have hlk_ncard :
            (_root_.PreAbstractSimplicialComplex.link K {v}).vertices.ncard ≤ d + 2 := by
          have hle1 := Set.ncard_le_ncard hlk_vert (hVfin.subset Set.sdiff_subset)
          rw [Set.ncard_sdiff_singleton_of_mem hv_vert, hVcard] at hle1
          exact hle1
        have hlk_vd :
            (_root_.PreAbstractSimplicialComplex.link K {v}).IsVertexDecomposable :=
          ih (by simpa using hK.link {v}) hlk_ncard
        exact IsVertexDecomposable.step K v hshed
          (hdel_eq ▸ IsVertexDecomposable.simplex F₀) hlk_vd

/-! ### 3. Shellable `d`-complexes on at most `d + 3` vertices -/

private lemma isShellable_of_isPure_subset_card_add_two {V : Type*}
    {K : PreAbstractSimplicialComplex V} {d : ℕ} {W : Finset V}
    (hW : W.card = d + 2) (hsub : ∀ σ ∈ K, σ ⊆ W) (hfin : K.faces.Finite)
    (hpure : K.IsPure d) : K.IsShellable d := by
  classical
  let facets : Finset (Finset V) := hfin.toFinset.filter fun F ↦ F.card = d + 1
  let e : Fin facets.card ≃ facets := (Fintype.equivFinOfCardEq (Fintype.card_coe facets)).symm
  let F : Fin facets.card → Finset V := fun i ↦ (e i).1
  have hF_mem : ∀ i, F i ∈ K := fun i ↦ hfin.mem_toFinset.mp (Finset.mem_filter.mp (e i).2).1
  have hF_card : ∀ i, (F i).card = d + 1 := fun i ↦ (Finset.mem_filter.mp (e i).2).2
  have hF_sub : ∀ i, ∃ w ∈ W, F i = W.erase w := fun i ↦ by
    have hFiW : F i ⊆ W := hsub _ (hF_mem i)
    have hdiff_card : (W \ F i).card = 1 := by
      rw [Finset.card_sdiff_of_subset hFiW, hW, hF_card i]; omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff_card
    have hwW : w ∈ W := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1
    have hwF : w ∉ F i := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2
    refine ⟨w, hwW, Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hFiW, hwF⟩) ?_⟩
    rw [Finset.card_erase_of_mem hwW, hW, hF_card i]; omega
  have hshell : IsShellingOrder d F := by
    refine isShellingOrder_iff_finset.mpr ⟨hF_card, fun i j hij ↦ ?_⟩
    obtain ⟨wi, hwiW, hFi_eq⟩ := hF_sub i
    obtain ⟨wj, hwjW, hFj_eq⟩ := hF_sub j
    have hne_ij : F i ≠ F j := fun h ↦ hij.ne (e.injective (Subtype.ext h))
    have hne_w : wi ≠ wj := fun h ↦ hne_ij (by rw [hFi_eq, hFj_eq, h])
    refine ⟨i, wi, hij, hFj_eq ▸ Finset.mem_erase.mpr ⟨hne_w, hwiW⟩, Finset.Subset.rfl, ?_⟩
    ext y
    simp only [Finset.mem_inter, Finset.mem_erase, hFi_eq, hFj_eq]
    tauto
  refine isShellable_iff.mpr ⟨facets.card, F, hshell, SetLike.ext fun σ ↦ ?_⟩
  rw [mem_ofFacets_iff]
  constructor
  · intro hσ
    obtain ⟨τ, hτK, hστ, hτcard⟩ := hpure.exists_coface hσ
    have hτ_fac : τ ∈ facets := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hτK, hτcard⟩
    exact ⟨(K.isRelLowerSet_faces hσ).1, e.symm ⟨τ, hτ_fac⟩,
      by simpa [F] using hστ⟩
  · rintro ⟨hσne, i, hσi⟩
    exact (K.isRelLowerSet_faces (hF_mem i)).2 hσi hσne

private lemma isVertexDecomposable_of_ncard_le_add_three_aux :
    ∀ d : ℕ, ∀ {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι},
      K.IsShellable d → K.vertices.ncard ≤ d + 3 → K.IsVertexDecomposable := by
  intro d
  induction d with
  | zero =>
    intro ι _ K hK _
    exact isVertexDecomposable_of_card_le_one hK.finite_faces fun _ hσ ↦ hK.isPure.card_le hσ
  | succ d ih =>
    intro ι _ K hK hle
    by_cases hsmall : K.vertices.ncard ≤ (d + 1) + 2
    · exact hK.isVertexDecomposable_of_ncard_le hsmall
    · classical
      have hVcard : K.vertices.ncard = (d + 1) + 3 := by omega
      have hVfin : K.vertices.Finite := isFinite_iff_faces_finite.mpr hK.finite_faces
      let V := K.vertices
      let _ : Fintype V := hVfin.fintype
      let K₀ : PreAbstractSimplicialComplex V := K.comap Subtype.val
      have hK₀_map : K₀.map Subtype.val = K := by
        refine SetLike.ext fun σ ↦ ?_
        rw [mem_map_iff]
        constructor
        · rintro ⟨τ, hτ, rfl⟩; exact hτ
        · intro hσ
          let τ : Finset V := σ.subtype (· ∈ V)
          have hτimg : τ.image Subtype.val = σ := by
            ext x; simp only [τ, Finset.mem_image]
            exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (Finset.mem_subtype.mp hy), fun hx ↦
              ⟨⟨x, mem_vertices_of_mem hσ hx⟩, Finset.mem_subtype.mpr hx, rfl⟩⟩
          exact ⟨τ, by change τ.image Subtype.val ∈ K; rwa [hτimg], hτimg⟩
      have hK₀_shell : K₀.IsShellable (d + 1) :=
        (isShellable_map_iff Subtype.val_injective).mp (hK₀_map ▸ hK)
      have hcardV : Fintype.card V = (d + 1) + 3 := by
        simpa [Nat.card_eq_fintype_card] using hVcard
      obtain ⟨G, -, hK₀G⟩ :=
        exists_complementFacetComplex_of_isPure_of_card_eq_add_three hcardV hK₀_shell.isPure
      have hG_chordal : G.IsChordal :=
        (SimpleGraph.isChordal_iff_isShellable_complementFacetComplex (by omega)).mpr
          (by rw [← hK₀G, hcardV, show (d + 1) + 3 - 3 = d + 1 by omega]; exact hK₀_shell)
      have hG_ne_top : G ≠ ⊤ := by
        intro htop
        rw [htop, SimpleGraph.complementFacetComplex_top] at hK₀G
        have hbot : K = ⊥ := by
          rw [← hK₀_map, hK₀G]
          exact eq_bot_iff.mpr fun _ ⟨_, h, _⟩ ↦ h
        rw [hbot, vertices_bot, Set.ncard_empty] at hVcard
        omega
      obtain ⟨v, _, _, _, hv_simp, _⟩ :=
        hG_chordal.exists_two_not_adj_isSimplicial_of_ne_top hG_ne_top
      have hv_vert : v ∈ K₀.vertices := by
        rw [mem_vertices]
        have : ({v.1} : Finset ι) ∈ K := mem_vertices.mp v.2
        simpa [K₀] using this
      have hshed : K₀.IsSheddingVertex v := by
        refine (hK₀_shell.isPure.isSheddingVertex_iff_forall_isFacetAdjacent hv_vert).mpr
          fun F hF ↦ ?_
        have hvF : v ∈ F := by
          have hFv : F ∪ {v} ∈ K₀ := (mem_closedStar.mp hF.prop).2
          have hFv_star : F ∪ {v} ∈ closedStar K₀ {v} :=
            mem_closedStar.mpr ⟨hFv, by rwa [Finset.union_assoc, Finset.union_self]⟩
          exact (hF.2 hFv_star Finset.subset_union_left)
            (Finset.mem_union_right F (Finset.mem_singleton_self v))
        have hFK₀ : Maximal (· ∈ K₀) F := by
          refine ⟨closedStar_le hF.prop, fun τ hτ hFτ ↦ ?_⟩
          have hτstar : τ ∈ closedStar K₀ {v} :=
            mem_closedStar.mpr ⟨hτ, by
              rwa [Finset.union_singleton, Finset.insert_eq_of_mem (hFτ hvF)]⟩
          exact hF.2 hτstar hFτ
        have hFcard : F.card = (d + 1) + 1 := hK₀_shell.isPure.card_eq_of_maximal hFK₀
        have hFG : F ∈ G.complementFacetComplex := hK₀G ▸ hFK₀.prop
        obtain ⟨_, x, y, hxy_ne, hxy_nadj, hFsub⟩ :=
          SimpleGraph.mem_complementFacetComplex_iff.mp hFG
        have hFeq : F = (Finset.univ.erase x).erase y := by
          refine Finset.eq_of_subset_of_card_le hFsub ?_
          have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy_ne.symm, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, hcardV, hFcard]; omega
        have hvx : v ≠ x := fun h ↦ Finset.notMem_erase x Finset.univ
          (Finset.mem_of_mem_erase (hFeq ▸ (h ▸ hvF)))
        have hvy : v ≠ y := fun h ↦ Finset.notMem_erase y _ (hFeq ▸ (h ▸ hvF))
        have hnadj_or : ¬ G.Adj v x ∨ ¬ G.Adj v y := by
          by_contra! hboth
          exact hxy_nadj (hv_simp hboth.1 hboth.2 hxy_ne)
        have step_facet : ∀ z : V, v ≠ z → ¬ G.Adj v z → z ∈ ({x, y} : Finset V) →
            (Finset.univ.erase v).erase z ∈ deletion K₀ {v} ∧
            Maximal (· ∈ deletion K₀ {v}) ((Finset.univ.erase v).erase z) ∧
            IsFacetAdjacent (d + 1) F ((Finset.univ.erase v).erase z) := by
          intro z hvz hnvz hzxy
          let G' := (Finset.univ.erase v).erase z
          have hz_mem : z ∈ Finset.univ.erase v :=
            Finset.mem_erase.mpr ⟨hvz.symm, Finset.mem_univ _⟩
          have hG'card : G'.card = (d + 1) + 1 := by
            dsimp only [G']
            rw [Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, hcardV]; omega
          have hG'ne : G'.Nonempty := Finset.card_pos.mp (by omega)
          have hG'K₀ : G' ∈ K₀ := hK₀G.symm ▸
            SimpleGraph.mem_complementFacetComplex_iff.mpr
              ⟨hG'ne, v, z, hvz, hnvz, Finset.Subset.rfl⟩
          have hG'del : G' ∈ deletion K₀ {v} := mem_deletion.mpr
            ⟨hG'K₀, fun hsub ↦ Finset.notMem_erase v Finset.univ
              (Finset.mem_of_mem_erase (Finset.singleton_subset_iff.mp hsub))⟩
          have hG'max : Maximal (· ∈ deletion K₀ {v}) G' := ⟨hG'del, fun τ hτ hG'τ ↦
            (Finset.eq_of_subset_of_card_le hG'τ
              (by rw [hG'card]; exact hK₀_shell.isPure.card_le (deletion_le hτ))).symm.le⟩
          have hinter_card : (F ∩ G').card = d + 1 := by
            rcases Finset.mem_insert.mp hzxy with rfl | hzy
            · have hinter : F ∩ G' = F.erase v := by
                ext q
                simp only [G', hFeq, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
                tauto
              rw [hinter, Finset.card_erase_of_mem hvF, hFcard]; omega
            · have hzy' : z = y := Finset.mem_singleton.mp hzy
              subst hzy'
              have hinter : F ∩ G' = F.erase v := by
                ext q
                simp only [G', hFeq, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
                tauto
              rw [hinter, Finset.card_erase_of_mem hvF, hFcard]; omega
          exact ⟨hG'del, hG'max, isFacetAdjacent_iff.mpr ⟨hFcard, hG'card, hinter_card⟩⟩
        rcases hnadj_or with hnvx | hnvy
        · obtain ⟨_, hGmax, hadj⟩ := step_facet x hvx hnvx (Finset.mem_insert_self x {y})
          exact ⟨(Finset.univ.erase v).erase x, hGmax, hadj⟩
        · obtain ⟨_, hGmax, hadj⟩ := step_facet y hvy hnvy
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          exact ⟨(Finset.univ.erase v).erase y, hGmax, hadj⟩
      have hdel_pure : (deletion K₀ {v}).IsPure (d + 1) :=
        hK₀_shell.isPure.deletion_of_isSheddingVertex hshed
      have hdel_sub : ∀ σ ∈ deletion K₀ {v}, σ ⊆ Finset.univ.erase v := fun σ hσ ↦
        Finset.subset_erase.mpr ⟨Finset.subset_univ _, fun h ↦
          (mem_deletion.mp hσ).2 (Finset.singleton_subset_iff.mpr h)⟩
      have hdel_Wcard : (Finset.univ.erase v).card = (d + 1) + 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcardV]; omega
      have hdel_shell : (deletion K₀ {v}).IsShellable (d + 1) :=
        isShellable_of_isPure_subset_card_add_two hdel_Wcard hdel_sub
          (hK₀_shell.finite_faces.subset deletion_le) hdel_pure
      have hdel_vert : (deletion K₀ {v}).vertices ⊆ ({v}ᶜ : Set V) := fun w hw hwv ↦ by
        rw [Set.mem_singleton_iff] at hwv; subst hwv
        exact (mem_deletion.mp (mem_vertices.mp hw)).2 Finset.Subset.rfl
      have hdel_ncard : (deletion K₀ {v}).vertices.ncard ≤ (d + 1) + 2 := by
        have hle1 := Set.ncard_le_ncard hdel_vert (Set.toFinite ({v}ᶜ : Set V))
        have hcomp : ({v}ᶜ : Set V).ncard = (d + 1) + 2 := by
          rw [← Finset.coe_singleton, ← Finset.coe_compl, Set.ncard_coe_finset,
            Finset.card_compl, Finset.card_singleton, hcardV]
          omega
        exact hle1.trans hcomp.le
      have hdel_vd : (deletion K₀ {v}).IsVertexDecomposable :=
        hdel_shell.isVertexDecomposable_of_ncard_le hdel_ncard
      have hlk_vert : (_root_.PreAbstractSimplicialComplex.link K₀ {v}).vertices ⊆
          ({v}ᶜ : Set V) := fun w hw hwv ↦ by
        rw [Set.mem_singleton_iff] at hwv; subst hwv
        have hdis := (mem_link_nonempty.mp (mem_vertices.mp hw)).2.1
        exact Finset.disjoint_singleton_right.mp hdis (Finset.mem_singleton_self w)
      have hlk_ncard :
          (_root_.PreAbstractSimplicialComplex.link K₀ {v}).vertices.ncard ≤ d + 3 := by
        have hle1 := Set.ncard_le_ncard hlk_vert (Set.toFinite ({v}ᶜ : Set V))
        have hcomp : ({v}ᶜ : Set V).ncard = d + 3 := by
          rw [← Finset.coe_singleton, ← Finset.coe_compl, Set.ncard_coe_finset,
            Finset.card_compl, Finset.card_singleton, hcardV]
          omega
        exact hle1.trans hcomp.le
      have hlk_vd : (_root_.PreAbstractSimplicialComplex.link K₀ {v}).IsVertexDecomposable :=
        ih (by simpa using hK₀_shell.link {v}) hlk_ncard
      have hK₀_vd : K₀.IsVertexDecomposable :=
        IsVertexDecomposable.step K₀ v hshed hdel_vd hlk_vd
      rw [← hK₀_map]
      exact hK₀_vd.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Every `d`-dimensional shellable simplicial precomplex on at most `d + 3` active vertices is
vertex decomposable. -/
theorem IsShellable.isVertexDecomposable_of_ncard_le_add_three {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) (hle : K.vertices.ncard ≤ d + 3) :
    K.IsVertexDecomposable :=
  isVertexDecomposable_of_ncard_le_add_three_aux d hK hle

end SmallVertexDecomposable

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- Every `d`-dimensional shellable abstract simplicial complex on a finite vertex type `V` with
`Fintype.card V ≤ d + 3` is vertex decomposable. -/
theorem IsShellable.isVertexDecomposable_of_card_le_add_three {V : Type*} [Fintype V]
    [DecidableEq V] {K : AbstractSimplicialComplex V} {d : ℕ}
    (hK : K.IsShellable d) (hle : Fintype.card V ≤ d + 3) :
    K.IsVertexDecomposable := by
  rw [isVertexDecomposable_def]
  have hncard : K.toPreAbstractSimplicialComplex.vertices.ncard ≤ d + 3 := by
    have hle1 : K.toPreAbstractSimplicialComplex.vertices.ncard ≤ Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard
        (Set.subset_univ K.toPreAbstractSimplicialComplex.vertices) Set.finite_univ
    exact hle1.trans hle
  exact (toPreAbstractSimplicialComplex_isShellable K d |>.mpr hK)
    |>.isVertexDecomposable_of_ncard_le_add_three hncard

/-! ### 4. Concrete `d = 2, n = 5` intended-domain witness -/

/-- The complement-facet complex of the `5`-vertex path graph `pathGraph 5`, packaged as an
`AbstractSimplicialComplex (Fin 5)`. -/
def pathFiveComplementComplex : AbstractSimplicialComplex (Fin 5) where
  toPreAbstractSimplicialComplex := (SimpleGraph.pathGraph 5).complementFacetComplex
  singleton_mem v := by
    fin_cases v
    · exact SimpleGraph.mem_complementFacetComplex_iff.mpr
        ⟨Finset.singleton_nonempty 0, 1, 3, by decide, by decide, by decide⟩
    · exact SimpleGraph.mem_complementFacetComplex_iff.mpr
        ⟨Finset.singleton_nonempty 1, 0, 4, by decide, by decide, by decide⟩
    · exact SimpleGraph.mem_complementFacetComplex_iff.mpr
        ⟨Finset.singleton_nonempty 2, 0, 4, by decide, by decide, by decide⟩
    · exact SimpleGraph.mem_complementFacetComplex_iff.mpr
        ⟨Finset.singleton_nonempty 3, 0, 4, by decide, by decide, by decide⟩
    · exact SimpleGraph.mem_complementFacetComplex_iff.mpr
        ⟨Finset.singleton_nonempty 4, 1, 3, by decide, by decide, by decide⟩

/-- Definitional characterization of `pathFiveComplementComplex`. -/
theorem pathFiveComplementComplex_def :
    pathFiveComplementComplex.toPreAbstractSimplicialComplex =
      (SimpleGraph.pathGraph 5).complementFacetComplex := rfl

/-- Membership characterization for `pathFiveComplementComplex`. -/
@[simp, grind =]
theorem mem_pathFiveComplementComplex_iff {σ : Finset (Fin 5)} :
    σ ∈ pathFiveComplementComplex ↔ σ ∈ (SimpleGraph.pathGraph 5).complementFacetComplex :=
  Iff.rfl

/-- Positive intended-domain witness for `d = 2, n = 5`: `pathFiveComplementComplex` is a
non-simplex `2`-dimensional shellable abstract simplicial complex on `Fin 5`, and is therefore
vertex decomposable. -/
theorem isVertexDecomposable_of_isShellable_fin_five :
    pathFiveComplementComplex.IsShellable 2 ∧
      pathFiveComplementComplex.IsVertexDecomposable ∧
      pathFiveComplementComplex ≠ ⊥ ∧
      ¬ ∃ V : Finset (Fin 5),
        pathFiveComplementComplex.toPreAbstractSimplicialComplex =
          PreAbstractSimplicialComplex.simplex V := by
  have hshell : pathFiveComplementComplex.IsShellable 2 := by
    rw [isShellable_def, pathFiveComplementComplex_def]
    exact (SimpleGraph.isChordal_iff_isShellable_complementFacetComplex (by decide)).mp
      (SimpleGraph.isAcyclic_pathGraph 5).isChordal
  have hvd : pathFiveComplementComplex.IsVertexDecomposable :=
    hshell.isVertexDecomposable_of_card_le_add_three (by decide)
  have h123 : ({1, 2, 3} : Finset (Fin 5)) ∈ pathFiveComplementComplex :=
    mem_pathFiveComplementComplex_iff.mpr
      (SimpleGraph.mem_complementFacetComplex_iff.mpr
        ⟨by decide, 0, 4, by decide, by decide, by decide⟩)
  have hne : pathFiveComplementComplex ≠ ⊥ := fun hbot ↦ by
    have h0 : ({1, 2, 3} : Finset (Fin 5)) ∈ (⊥ : AbstractSimplicialComplex (Fin 5)) :=
      hbot ▸ h123
    obtain ⟨v, hv⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp h0
    have hc := congrArg Finset.card hv
    simp at hc
  refine ⟨hshell, hvd, hne, ?_⟩
  rintro ⟨V, hV⟩
  have h024 : ({0, 2, 4} : Finset (Fin 5)) ∈ pathFiveComplementComplex :=
    mem_pathFiveComplementComplex_iff.mpr
      (SimpleGraph.mem_complementFacetComplex_iff.mpr
        ⟨by decide, 1, 3, by decide, by decide, by decide⟩)
  rw [← mem_toPreAbstractSimplicialComplex, hV,
    PreAbstractSimplicialComplex.mem_simplex] at h123 h024
  have hVsub : Finset.univ ⊆ V := fun x _ ↦ by
    fin_cases x <;> first | exact h123.2 (by decide) | exact h024.2 (by decide)
  have huniv_mem : (Finset.univ : Finset (Fin 5)) ∈ pathFiveComplementComplex := by
    rw [← mem_toPreAbstractSimplicialComplex, hV]
    exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.univ_nonempty, hVsub⟩
  obtain ⟨_, u, v, huv, _, hsub⟩ := SimpleGraph.mem_complementFacetComplex_iff.mp
    (mem_pathFiveComplementComplex_iff.mp huniv_mem)
  exact Finset.notMem_erase v (Finset.univ.erase u) (hsub (Finset.mem_univ v))

end AbstractSimplicialComplex
