module

public import PaperLib.Combinatorics.DistanceSpectrum.BlockGraph

/-!
# Graham–Hoffman–Hosoya Formula and Block-Graph Distance Determinants

This module establishes, under standard Lean axioms, leaf-block induction on finite connected
simple graphs (`SimpleGraph.Connected.block_induction`), the Graham–Hoffman–Hosoya cofactor-sum and
determinant formulas over arbitrary commutative rings
(`SimpleGraph.Connected.distCofactorSum_eq_prod_blocks`,
`SimpleGraph.Connected.distDet_eq_sum_blocks`), and the closed-form cofactor sum, signed distance
determinant, strict zeroth-coefficient positivity, and nonsingularity of nontrivial finite block
graphs (`SimpleGraph.IsBlockGraph.distCofactorSum_eq`,
`SimpleGraph.IsBlockGraph.signed_distDet_eq`, `SimpleGraph.IsBlockGraph.distDet_ne_zero`).

## Main declarations

- **Block induction & Graham–Hoffman–Hosoya (`SimpleGraph`)**: `Connected.block_induction`,
  `Connected.distCofactorSum_eq_prod_blocks`, `Connected.distDet_eq_sum_blocks`,
  `IsBlockGraph.distCofactorSum_eq_prod_blocks`, `IsBlockGraph.distDet_eq_sum_blocks`.
- **Block-graph closed forms & nonvanishing (`SimpleGraph`)**:
  `IsBlockGraph.two_le_card_of_mem_blockFinset`, `IsBlockGraph.sum_card_sub_one_blockFinset`,
  `IsBlockGraph.distCofactorSum_eq`, `IsBlockGraph.signed_distDet_eq`,
  `IsBlockGraph.signedDistCoeff_zero_pos`, `IsBlockGraph.distDet_ne_zero_of_charZero`,
  `IsBlockGraph.distDet_ne_zero`, `IsBlockGraph.distDet_int_ne_zero`.
- **Witnesses & sharpness (`SimpleGraph`)**: `isUniformBlockGraph_pathGraph_three`,
  `distDet_and_distCofactorSum_pathGraph_three`, `distDet_cycleGraph_four_eq_zero`.
-/

public section

open scoped Matrix Polynomial

universe u

namespace SimpleGraph

open PaperLib.SimpleGraph

section GrahamHoffmanHosoya

variable {V : Type u}

private lemma blockCount_pos_of_connected [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    1 ≤ G.blockCount := by
  obtain ⟨B, hB, _⟩ := G.exists_isBlock_mem hG.nonempty.some
  exact Set.Nonempty.ncard_pos (hs := Set.toFinite _) ⟨B, hB⟩

private lemma blockFinset_erase_eq {α : Type*} {d₁ d₂ : DecidableEq α}
    (s : Finset α) (a : α) : @Finset.erase α d₁ s a = @Finset.erase α d₂ s a := by
  rw [Subsingleton.elim d₁ d₂]

private noncomputable def induceFinsetUnivIso [Fintype V] (G : SimpleGraph V) :
    G.induce ((Finset.univ : Finset V) : Set V) ≃g G where
  toFun x := x.1
  invFun u := ⟨u, Finset.mem_coe.mpr (Finset.mem_univ u)⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_rel_iff' := by rfl

private noncomputable def induceMapIso (G : SimpleGraph V) (V₁ : Finset V)
    (C : Finset (V₁ : Set V)) :
    (G.induce (V₁ : Set V)).induce (C : Set (V₁ : Set V)) ≃g
      G.induce ((C.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) where
  toFun x := ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
  invFun y :=
    let hy := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
    ⟨⟨y.1, hy.choose_spec.2 ▸ hy.choose.2⟩,
      by
        have hEq : hy.choose = ⟨y.1, hy.choose_spec.2 ▸ hy.choose.2⟩ :=
          Subtype.ext hy.choose_spec.2
        exact hEq ▸ hy.choose_spec.1⟩
  left_inv x := by rfl
  right_inv y := by rfl
  map_rel_iff' := by simp

/-- **Leaf-Block Induction Principle.** A property `P` of finite connected simple
graphs holds for every finite connected graph `G` if it holds whenever `blockFinset`
is `{Finset.univ}` and is preserved under attaching a leaf block `B₀` along a single
cut vertex `v` with additive shortest-path distances through `v`. -/
theorem Connected.block_induction {P : ∀ {W : Type u} [Fintype W], SimpleGraph W → Prop}
    (hbase : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      H.Connected → H.blockFinset = {Finset.univ} → P H)
    (hstep : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      (B₀ V₁ : Finset W) (v : W),
      H.Connected → B₀ ∈ H.blockFinset → V₁ ∪ B₀ = Finset.univ → V₁ ∩ B₀ = {v} →
      (H.induce (V₁ : Set W)).Connected →
      (∀ x y : (V₁ : Set W), (H.induce (V₁ : Set W)).dist x y = H.dist x.1 y.1) →
      (∀ x ∈ V₁, ∀ y ∈ B₀, H.dist x y = H.dist x v + H.dist v y) →
      (H.induce (V₁ : Set W)).blockFinset.map
        ⟨fun C : Finset (V₁ : Set W) ↦ C.map ⟨Subtype.val, Subtype.val_injective⟩,
          Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩⟩ =
        H.blockFinset.erase B₀ →
      P (H.induce (V₁ : Set W)) → P H)
    [Fintype V] {G : SimpleGraph V} (hG : G.Connected) : P G := by
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W),
      H.Connected → H.blockCount = n → P H from this G.blockCount G hG rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H hH hn; classical
    rcases eq_or_lt_of_le (hn ▸ blockCount_pos_of_connected hH) with rfl | hlt
    · have hcard : H.blockFinset.card = 1 := by rw [H.card_blockFinset_eq_blockCount, hn]
      obtain ⟨B₀, hB₀_eq⟩ := Finset.card_eq_one.mp hcard
      have hB₀_univ : B₀ = Finset.univ := by
        ext u; simp only [Finset.mem_univ, iff_true]
        obtain ⟨B, hB, huB⟩ := H.exists_isBlock_mem u
        have hBmem : B.toFinset ∈ H.blockFinset :=
          mem_blockFinset_iff.mpr ((Set.coe_toFinset B).symm ▸ hB)
        rw [hB₀_eq, Finset.mem_singleton] at hBmem; exact hBmem ▸ Set.mem_toFinset.mpr huB
      exact hbase H hH (hB₀_univ ▸ hB₀_eq)
    · obtain ⟨B₀, v, hB₀, _, _, hUniq, V₁, hUnion, hInter, hH₁_conn, hH₁_dist, hdist_add,
        hBlocks⟩ := hH.exists_leaf_isBlock_decomp (by omega)
      let emb : (V₁ : Set W) ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
      let mapEmb : Finset (V₁ : Set W) ↪ Finset W := ⟨fun C ↦ C.map emb, Finset.map_injective emb⟩
      have hvV₁ : v ∈ V₁ := (Finset.mem_inter.mp (hInter ▸ Finset.mem_singleton_self v)).1
      have hMapEq : (H.induce (V₁ : Set W)).blockFinset.map mapEmb = H.blockFinset.erase B₀ := by
        ext D; simp only [Finset.mem_map, mapEmb, emb, Function.Embedding.coeFn_mk]
        refine ⟨fun ⟨C, hC, hCD⟩ ↦ hCD ▸ (hBlocks C).mp hC, fun hD ↦ ?_⟩
        have hDsub : (D : Set W) ⊆ (V₁ : Set W) := fun x hxD ↦ by
          by_contra hxNotV₁
          have hxB₀ : x ∈ B₀ :=
            (Finset.mem_union.mp (hUnion ▸ Finset.mem_univ x)).resolve_left hxNotV₁
          obtain ⟨hDB₀, hDmem⟩ := Finset.mem_erase.mp hD
          have hxCut : H.IsCutVertex x := (mem_blockFinset_iff.mp hDmem).isCutVertex_of_ne
            (mem_blockFinset_iff.mp hB₀) (fun h ↦ hDB₀ (Finset.coe_injective h)) hxD hxB₀
          exact hxNotV₁ ((by_contra fun hxv ↦ hUniq x hxB₀ hxv hxCut) ▸ hvV₁)
        let C : Finset (V₁ : Set W) := Finset.univ.filter fun y : (V₁ : Set W) ↦ y.1 ∈ D
        have hCmap : C.map ⟨Subtype.val, Subtype.val_injective⟩ = D := by
          ext x; simp only [C, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hDsub hx⟩, hx, rfl⟩⟩
        exact ⟨C, (hBlocks C).mpr (hCmap ▸ hD), hCmap⟩
      have hCount₁ : (H.induce (V₁ : Set W)).blockCount < n := by
        rw [← (H.induce (V₁ : Set W)).card_blockFinset_eq_blockCount, ← Finset.card_map mapEmb,
          hMapEq, Finset.card_erase_of_mem hB₀, H.card_blockFinset_eq_blockCount, hn]; omega
      exact hstep H B₀ V₁ v hH hB₀ hUnion hInter hH₁_conn hH₁_dist hdist_add hMapEq
        (ih _ hCount₁ _ hH₁_conn rfl)

private lemma leaf_decomp_dist_glue [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {B₀ V₁ : Finset V} {v : V} (R : Type*) [CommRing R]
    (hB₀ : B₀ ∈ G.blockFinset) (hUnion : V₁ ∪ B₀ = Finset.univ) (hInter : V₁ ∩ B₀ = {v})
    (hH₁_dist : ∀ x y : (V₁ : Set V), (G.induce (V₁ : Set V)).dist x y = G.dist x.1 y.1)
    (hdist_add : ∀ x ∈ V₁, ∀ y ∈ B₀, G.dist x y = G.dist x v + G.dist v y) :
    G.distCofactorSum R =
      (G.induce (V₁ : Set V)).distCofactorSum R * (G.induce (B₀ : Set V)).distCofactorSum R ∧
    G.distDet R =
      (G.induce (V₁ : Set V)).distDet R * (G.induce (B₀ : Set V)).distCofactorSum R +
      (G.induce (V₁ : Set V)).distCofactorSum R * (G.induce (B₀ : Set V)).distDet R := by
  have hMat₁ : (G.induce (V₁ : Set V)).distanceMatrix R =
      (G.distanceMatrix R).submatrix Subtype.val Subtype.val := by ext x y; simp [hH₁_dist x y]
  have hMat₂ : (G.induce (B₀ : Set V)).distanceMatrix R =
      (G.distanceMatrix R).submatrix Subtype.val Subtype.val := by
    ext x y; simp [(mem_blockFinset_iff.mp hB₀).dist_induce_eq x y]
  have hCutAdd : ∀ u ∈ V₁, u ≠ v → ∀ w ∈ B₀, w ≠ v →
      G.distanceMatrix R u w = G.distanceMatrix R u v + G.distanceMatrix R v w ∧
      G.distanceMatrix R w u = G.distanceMatrix R w v + G.distanceMatrix R v u := by
    intro u hu _ w hw _
    have h1 := hdist_add u hu w hw
    have h2 : G.dist w u = G.dist w v + G.dist v u := by
      rw [G.dist_comm (u := w) (v := u), h1, G.dist_comm (u := w) (v := v),
        G.dist_comm (u := v) (v := u), add_comm]
    exact ⟨by simp [distanceMatrix_apply, h1], by simp [distanceMatrix_apply, h2]⟩
  refine ⟨?_, ?_⟩
  · rw [distCofactorSum_eq_cofactorSum, distCofactorSum_eq_cofactorSum,
      distCofactorSum_eq_cofactorSum, hMat₁, hMat₂]
    exact Matrix.cofactorSum_eq_mul_of_cut_add hUnion hInter (G.distanceMatrix R)
      (G.distanceMatrix_self R v) hCutAdd
  · rw [distDet_eq_det, distDet_eq_det, distDet_eq_det, distCofactorSum_eq_cofactorSum,
      distCofactorSum_eq_cofactorSum, hMat₁, hMat₂]
    exact Matrix.det_eq_add_mul_cofactorSum_of_cut_add hUnion hInter (G.distanceMatrix R)
      (G.distanceMatrix_self R v) hCutAdd

/-- **Graham–Hoffman–Hosoya Cofactor-Sum Formula.** For any finite connected simple graph `G` and
any commutative ring `R`, `G.distCofactorSum R` equals the product of the distance cofactor sums of
the blocks of `G`. -/
theorem Connected.distCofactorSum_eq_prod_blocks [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (R : Type*) [CommRing R] :
    G.distCofactorSum R =
      ∏ B ∈ G.blockFinset, (G.induce (B : Set V)).distCofactorSum R := by
  refine hG.block_induction
    (P := fun {W} _ H ↦ H.distCofactorSum R =
      ∏ B ∈ H.blockFinset, (H.induce (B : Set W)).distCofactorSum R)
    (fun H _ hUniv ↦ ?_) (fun H B₀ V₁ v _ hB₀ hUnion hInter _ hH₁_dist hdist_add hMapEq ih ↦ ?_)
  · rw [hUniv, Finset.prod_singleton]
    exact (H.induceFinsetUnivIso.distCofactorSum_eq R).symm
  · rw [(leaf_decomp_dist_glue R hB₀ hUnion hInter hH₁_dist hdist_add).1, ih]
    have hProdErase :
        (∏ C ∈ (H.induce (V₁ : Set _)).blockFinset,
            ((H.induce (V₁ : Set _)).induce (C : Set _)).distCofactorSum R) =
          ∏ D ∈ H.blockFinset.erase B₀, (H.induce (D : Set _)).distCofactorSum R := by
      rw [← hMapEq, Finset.prod_map]
      exact Finset.prod_congr rfl fun C _ ↦ (H.induceMapIso V₁ C).distCofactorSum_eq R
    have hSwap := Finset.mul_prod_erase H.blockFinset
      (fun D ↦ (H.induce (D : Set _)).distCofactorSum R) hB₀
    rw [hProdErase, mul_comm, hSwap]

/-- **Graham–Hoffman–Hosoya Determinant Formula.** For any finite connected simple graph `G` and
any commutative ring `R`,
`det D(G) = ∑ B ∈ G.blockFinset, det D(G[B]) * ∏ C ∈ G.blockFinset \ {B}, cof D(G[C])`. -/
theorem Connected.distDet_eq_sum_blocks [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (R : Type*) [CommRing R] :
    G.distDet R =
      ∑ B ∈ G.blockFinset, (G.induce (B : Set V)).distDet R *
        ∏ C ∈ (by classical exact G.blockFinset.erase B : Finset (Finset V)),
          (G.induce (C : Set V)).distCofactorSum R := by
  refine hG.block_induction
    (P := fun {W} _ H ↦ H.distDet R =
      ∑ B ∈ H.blockFinset, (H.induce (B : Set W)).distDet R *
        ∏ C ∈ (by classical exact H.blockFinset.erase B : Finset (Finset W)),
          (H.induce (C : Set W)).distCofactorSum R)
    (fun H _ hUniv ↦ ?_)
    (fun {W} _ _ H B₀ V₁ v _ hB₀ hUnion hInter hH₁_conn hH₁_dist hdist_add hMapEq ih ↦ ?_)
  · classical
    rw [hUniv, Finset.sum_singleton, blockFinset_erase_eq {Finset.univ} Finset.univ,
      Finset.erase_singleton, Finset.prod_empty, mul_one]
    exact (H.induceFinsetUnivIso.distDet_eq R).symm
  · have ih' : (H.induce (V₁ : Set W)).distDet R =
        ∑ B ∈ (H.induce (V₁ : Set W)).blockFinset,
          ((H.induce (V₁ : Set W)).induce (B : Set _)).distDet R *
          ∏ C ∈ (H.induce (V₁ : Set W)).blockFinset.erase B,
            ((H.induce (V₁ : Set W)).induce (C : Set _)).distCofactorSum R :=
      ih.trans (Finset.sum_congr rfl fun B _ ↦ congrArg _
        (Finset.prod_congr (blockFinset_erase_eq _ B) fun _ _ ↦ rfl))
    suffices H.distDet R = ∑ B ∈ H.blockFinset, (H.induce (B : Set W)).distDet R *
        ∏ C ∈ H.blockFinset.erase B, (H.induce (C : Set W)).distCofactorSum R from
      this.trans (Finset.sum_congr rfl fun B _ ↦ congrArg _
        (Finset.prod_congr (blockFinset_erase_eq _ B).symm fun _ _ ↦ rfl))
    let mapEmb : Finset (V₁ : Set W) ↪ Finset W :=
      ⟨fun C ↦ C.map ⟨Subtype.val, Subtype.val_injective⟩,
        Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩⟩
    rw [(leaf_decomp_dist_glue R hB₀ hUnion hInter hH₁_dist hdist_add).2, ih',
      hH₁_conn.distCofactorSum_eq_prod_blocks R]
    have hTerm₂ :
        (∏ C ∈ (H.induce (V₁ : Set _)).blockFinset,
            ((H.induce (V₁ : Set _)).induce (C : Set _)).distCofactorSum R) *
            (H.induce (B₀ : Set _)).distDet R =
          (H.induce (B₀ : Set _)).distDet R *
            ∏ D ∈ H.blockFinset.erase B₀, (H.induce (D : Set _)).distCofactorSum R := by
      rw [mul_comm, ← hMapEq, Finset.prod_map]
      exact congrArg _ (Finset.prod_congr rfl fun C _ ↦ (H.induceMapIso V₁ C).distCofactorSum_eq R)
    have hTerm₁ :
        (∑ B ∈ (H.induce (V₁ : Set _)).blockFinset,
            ((H.induce (V₁ : Set _)).induce (B : Set _)).distDet R *
            ∏ C ∈ (H.induce (V₁ : Set _)).blockFinset.erase B,
              ((H.induce (V₁ : Set _)).induce (C : Set _)).distCofactorSum R) *
            (H.induce (B₀ : Set _)).distCofactorSum R =
          ∑ D ∈ H.blockFinset.erase B₀, (H.induce (D : Set _)).distDet R *
            ∏ E ∈ H.blockFinset.erase D, (H.induce (E : Set _)).distCofactorSum R := by
      rw [Finset.sum_mul, ← hMapEq, Finset.sum_map]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hMapB_mem : mapEmb B ∈ H.blockFinset.erase B₀ := hMapEq ▸ Finset.mem_map_of_mem _ hB
      have hB₀_in : B₀ ∈ H.blockFinset.erase (mapEmb B) :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hMapB_mem).1.symm, hB₀⟩
      have hEraseMap : ((H.induce (V₁ : Set _)).blockFinset.erase B).map mapEmb =
          (H.blockFinset.erase (mapEmb B)).erase B₀ := by
        rw [Finset.map_erase, hMapEq, Finset.erase_right_comm]
      have h1 : (∏ C ∈ (H.induce (V₁ : Set _)).blockFinset.erase B,
            ((H.induce (V₁ : Set _)).induce (C : Set _)).distCofactorSum R) =
          ∏ E ∈ (H.blockFinset.erase (mapEmb B)).erase B₀,
            (H.induce (E : Set _)).distCofactorSum R := by
        rw [← hEraseMap, Finset.prod_map]
        exact Finset.prod_congr rfl fun C _ ↦ (H.induceMapIso V₁ C).distCofactorSum_eq R
      rw [(H.induceMapIso V₁ B).distDet_eq R, mul_assoc, h1, mul_comm (∏ E ∈ _, _)]
      exact congrArg ((H.induce ((mapEmb B : Finset _) : Set _)).distDet R * ·)
        (Finset.mul_prod_erase (H.blockFinset.erase (mapEmb B))
          (fun E ↦ (H.induce (E : Set _)).distCofactorSum R) hB₀_in)
    rw [hTerm₁, hTerm₂, add_comm]
    exact Finset.add_sum_erase H.blockFinset
      (fun D ↦ (H.induce (D : Set W)).distDet R *
        ∏ E ∈ H.blockFinset.erase D, (H.induce (E : Set W)).distCofactorSum R) hB₀

/-- For a finite block graph `G`, `G.distCofactorSum R` equals the product of the distance cofactor
sums of its blocks. -/
theorem IsBlockGraph.distCofactorSum_eq_prod_blocks [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (R : Type*) [CommRing R] :
    G.distCofactorSum R = ∏ B ∈ G.blockFinset, (G.induce (B : Set V)).distCofactorSum R :=
  hG.connected.distCofactorSum_eq_prod_blocks R

/-- For a finite block graph `G`, `G.distDet R` satisfies the Graham–Hoffman–Hosoya sum-over-blocks
formula. -/
theorem IsBlockGraph.distDet_eq_sum_blocks [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (R : Type*) [CommRing R] :
    G.distDet R =
      ∑ B ∈ G.blockFinset, (G.induce (B : Set V)).distDet R *
        ∏ C ∈ (by classical exact G.blockFinset.erase B : Finset (Finset V)),
          (G.induce (C : Set V)).distCofactorSum R :=
  hG.connected.distDet_eq_sum_blocks R

end GrahamHoffmanHosoya

section BlockGraphClosedForm

variable {V : Type u}

/-- Every block of a finite block graph on at least two vertices has cardinality at least `2`. -/
theorem IsBlockGraph.two_le_card_of_mem_blockFinset [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) {B : Finset V} (hB : B ∈ G.blockFinset) : 2 ≤ B.card := by
  obtain ⟨u, hu, w, hw, huw⟩ := (mem_blockFinset_iff.mp hB).nontrivial_of_connected hG.connected
  classical
  have hSub : ({u, w} : Finset V) ⊆ B := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hu
    · exact Finset.mem_singleton.mp hz' ▸ hw
  exact Finset.card_pair huw ▸ Finset.card_le_card hSub

private lemma Connected.sum_card_sub_one_blockFinset [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : ∑ B ∈ G.blockFinset, (B.card - 1) = Fintype.card V - 1 := by
  refine hG.block_induction
    (P := fun {W} _ H ↦ ∑ B ∈ H.blockFinset, (B.card - 1) = Fintype.card W - 1)
    (fun _ _ hUniv ↦ by rw [hUniv, Finset.sum_singleton, Finset.card_univ])
    (fun {W} _ _ H B₀ V₁ v _ hB₀ hUnion hInter _ _ _ hMapEq ih ↦ ?_)
  obtain ⟨hvV₁, hvB₀⟩ := Finset.mem_inter.mp (hInter ▸ Finset.mem_singleton_self v)
  have hCardV₁ : 1 ≤ V₁.card := Finset.one_le_card.mpr ⟨v, hvV₁⟩
  have hCardB₀ : 1 ≤ B₀.card := Finset.one_le_card.mpr ⟨v, hvB₀⟩
  have hCards := Finset.card_union_add_card_inter V₁ B₀
  rw [hUnion, hInter, Finset.card_univ, Finset.card_singleton] at hCards
  have hCardCoe : Fintype.card (V₁ : Set W) = V₁.card := by simp
  rw [← Finset.add_sum_erase _ _ hB₀, ← hMapEq, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.card_map]; rw [ih, hCardCoe]; omega

/-- In any finite block graph `G`, summing `(B.card - 1)` over all blocks `B` of `G` yields
`Fintype.card V - 1`. -/
theorem IsBlockGraph.sum_card_sub_one_blockFinset [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) : ∑ B ∈ G.blockFinset, (B.card - 1) = Fintype.card V - 1 :=
  hG.connected.sum_card_sub_one_blockFinset

private lemma IsBlockGraph.induce_eq_top_of_mem_blockFinset [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) {B : Finset V} (hB : B ∈ G.blockFinset) :
    G.induce (B : Set V) = (⊤ : SimpleGraph (B : Set V)) := by
  have hClique := hG.isClique_of_isBlock (mem_blockFinset_iff.mp hB)
  ext x y; simp only [induce_adj, top_adj]
  exact ⟨fun h ↦ Subtype.ext_iff.not.mpr (G.ne_of_adj h),
    fun hxy ↦ hClique x.2 y.2 (Subtype.val_injective.ne hxy)⟩

/-- Closed-form distance cofactor sum of a finite block graph `G` over any commutative ring `R`:
`cof D(G) = (-1) ^ (|V| - 1) * ∏ B ∈ G.blockFinset, |B|`. -/
theorem IsBlockGraph.distCofactorSum_eq [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (R : Type*) [CommRing R] :
    G.distCofactorSum R = (-1 : R) ^ (Fintype.card V - 1) * ∏ B ∈ G.blockFinset, (B.card : R) := by
  rw [IsBlockGraph.distCofactorSum_eq_prod_blocks hG R]
  have hEach : ∀ B ∈ G.blockFinset,
      (G.induce (B : Set V)).distCofactorSum R = (-1 : R) ^ (B.card - 1) * (B.card : R) := by
    intro B hB
    have : Nonempty (B : Set V) := (mem_blockFinset_iff.mp hB).nonempty.to_subtype
    have hcard : Fintype.card (B : Set V) = B.card := by simp
    rw [IsBlockGraph.induce_eq_top_of_mem_blockFinset hG hB, distCofactorSum_top R, hcard]
  rw [Finset.prod_congr rfl hEach, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    IsBlockGraph.sum_card_sub_one_blockFinset hG]

/-- Closed-form signed distance determinant of a finite block graph `G` over any commutative ring
`R`: `(-1) ^ (|V| - 1) * det D(G) = ∑ B ∈ G.blockFinset, (|B| - 1) * ∏ C ≠ B, |C|`. -/
theorem IsBlockGraph.signed_distDet_eq [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (R : Type*) [CommRing R] :
    (-1 : R) ^ (Fintype.card V - 1) * G.distDet R =
      ∑ B ∈ G.blockFinset, ((B.card : R) - 1) *
        ∏ C ∈ (by classical exact G.blockFinset.erase B : Finset (Finset V)), (C.card : R) := by
  classical
  suffices (-1 : R) ^ (Fintype.card V - 1) * G.distDet R =
      ∑ B ∈ G.blockFinset, ((B.card : R) - 1) * ∏ C ∈ G.blockFinset.erase B, (C.card : R) from
    this.trans (Finset.sum_congr rfl fun B _ ↦ congrArg _
      (Finset.prod_congr (blockFinset_erase_eq _ B).symm fun _ _ ↦ rfl))
  have hDet : G.distDet R = ∑ B ∈ G.blockFinset, (G.induce (B : Set V)).distDet R *
      ∏ C ∈ G.blockFinset.erase B, (G.induce (C : Set V)).distCofactorSum R :=
    (IsBlockGraph.distDet_eq_sum_blocks hG R).trans (Finset.sum_congr rfl fun B _ ↦ congrArg _
      (Finset.prod_congr (blockFinset_erase_eq _ B) fun _ _ ↦ rfl))
  rw [hDet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have : Nonempty (B : Set V) := (mem_blockFinset_iff.mp hB).nonempty.to_subtype
  have hcardB : Fintype.card (B : Set V) = B.card := by simp
  rw [IsBlockGraph.induce_eq_top_of_mem_blockFinset hG hB, distDet_top R, hcardB]
  have hProd : (∏ C ∈ G.blockFinset.erase B, (G.induce (C : Set V)).distCofactorSum R) =
      (-1 : R) ^ (∑ C ∈ G.blockFinset.erase B, (C.card - 1)) *
        ∏ C ∈ G.blockFinset.erase B, (C.card : R) := by
    have hEach : ∀ C ∈ G.blockFinset.erase B,
        (G.induce (C : Set V)).distCofactorSum R = (-1 : R) ^ (C.card - 1) * (C.card : R) := by
      intro C hC; have hCmem := Finset.mem_of_mem_erase hC
      have : Nonempty (C : Set V) := (mem_blockFinset_iff.mp hCmem).nonempty.to_subtype
      have hcardC : Fintype.card (C : Set V) = C.card := by simp
      rw [IsBlockGraph.induce_eq_top_of_mem_blockFinset hG hCmem, distCofactorSum_top R, hcardC]
    rw [Finset.prod_congr rfl hEach, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hSumExp : (B.card - 1) + ∑ C ∈ G.blockFinset.erase B, (C.card - 1) = Fintype.card V - 1 := by
    rw [Finset.add_sum_erase G.blockFinset (fun C : Finset V ↦ C.card - 1) hB,
      IsBlockGraph.sum_card_sub_one_blockFinset hG]
  rw [hProd]
  calc
    (-1 : R) ^ (Fintype.card V - 1) * (((-1 : R) ^ (B.card - 1) * ((B.card : R) - 1)) *
        ((-1 : R) ^ (∑ C ∈ G.blockFinset.erase B, (C.card - 1)) *
          ∏ C ∈ G.blockFinset.erase B, (C.card : R)))
      = ((-1 : R) ^ (Fintype.card V - 1) *
          ((-1 : R) ^ ((B.card - 1) + ∑ C ∈ G.blockFinset.erase B, (C.card - 1)))) *
        (((B.card : R) - 1) * ∏ C ∈ G.blockFinset.erase B, (C.card : R)) := by rw [pow_add]; ring
    _ = ((B.card : R) - 1) * ∏ C ∈ G.blockFinset.erase B, (C.card : R) := by
          rw [hSumExp, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Every nontrivial finite block graph has strictly positive zeroth signed distance characteristic
coefficient `0 < G.signedDistCoeff 0`. -/
theorem IsBlockGraph.signedDistCoeff_zero_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) : 0 < G.signedDistCoeff 0 := by
  classical
  rw [signedDistCoeff_zero_eq, IsBlockGraph.signed_distDet_eq hG ℝ]
  have hNonempty : G.blockFinset.Nonempty := Finset.card_pos.mp <| by
    rw [G.card_blockFinset_eq_blockCount]; exact blockCount_pos_of_connected hG.connected
  refine Finset.sum_pos (fun B hB ↦ ?_) hNonempty
  have hEr : (by classical exact G.blockFinset.erase B : Finset (Finset V)) =
      G.blockFinset.erase B := blockFinset_erase_eq _ B
  rw [hEr]
  have hB2 := IsBlockGraph.two_le_card_of_mem_blockFinset hG hB
  have hSubPos : (0 : ℝ) < (B.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (B.card : ℝ) := Nat.ofNat_le_cast.mpr hB2; linarith
  refine mul_pos hSubPos (Finset.prod_pos fun C hC ↦ ?_)
  have hC2 := IsBlockGraph.two_le_card_of_mem_blockFinset hG (Finset.mem_of_mem_erase hC)
  exact_mod_cast (by omega : 0 < C.card)

/-- Over any commutative ring of characteristic zero, the distance matrix of a nontrivial finite
block graph has nonzero determinant. -/
theorem IsBlockGraph.distDet_ne_zero_of_charZero [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (R : Type*) [CommRing R] [CharZero R] : G.distDet R ≠ 0 := by
  classical
  intro hZero
  have hEq : (0 : R) = ∑ B ∈ G.blockFinset, ((B.card : R) - 1) *
      ∏ C ∈ G.blockFinset.erase B, (C.card : R) := by
    have h1 := IsBlockGraph.signed_distDet_eq hG R
    rw [hZero, mul_zero] at h1
    exact h1.trans (Finset.sum_congr rfl fun B _ ↦ congrArg _
      (Finset.prod_congr (blockFinset_erase_eq _ B) fun _ _ ↦ rfl))
  let M : ℕ := ∑ B ∈ G.blockFinset, (B.card - 1) * ∏ C ∈ G.blockFinset.erase B, C.card
  have hCast : (M : R) =
      ∑ B ∈ G.blockFinset, ((B.card : R) - 1) * ∏ C ∈ G.blockFinset.erase B, (C.card : R) := by
    simp only [M, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hB1 : 1 ≤ B.card :=
      le_trans (by decide : 1 ≤ 2) (IsBlockGraph.two_le_card_of_mem_blockFinset hG hB)
    rw [Nat.cast_sub hB1, Nat.cast_one]
  obtain ⟨B₀, hB₀⟩ : G.blockFinset.Nonempty := Finset.card_pos.mp <| by
    rw [G.card_blockFinset_eq_blockCount]; exact blockCount_pos_of_connected hG.connected
  have hTermPos : 0 < (B₀.card - 1) * ∏ C ∈ G.blockFinset.erase B₀, C.card := by
    have hB₀2 := IsBlockGraph.two_le_card_of_mem_blockFinset hG hB₀
    refine Nat.mul_pos (by omega) (Finset.prod_pos fun C hC ↦ ?_)
    have hC2 := IsBlockGraph.two_le_card_of_mem_blockFinset hG (Finset.mem_of_mem_erase hC); omega
  have hMPos : 0 < M := lt_of_lt_of_le hTermPos <|
    Finset.single_le_sum (f := fun B : Finset V ↦
      (B.card - 1) * ∏ C ∈ G.blockFinset.erase B, C.card) (fun _ _ ↦ Nat.zero_le _) hB₀
  exact Nat.cast_ne_zero.mpr hMPos.ne' (hCast.trans hEq.symm)

/-- The real distance matrix of any nontrivial finite block graph is nonsingular
(`G.distDet ℝ ≠ 0`). -/
theorem IsBlockGraph.distDet_ne_zero [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) : G.distDet ℝ ≠ 0 :=
  IsBlockGraph.distDet_ne_zero_of_charZero hG ℝ

/-- The integer distance matrix of any nontrivial finite block graph has nonzero determinant
(`G.distDet ℤ ≠ 0`). -/
theorem IsBlockGraph.distDet_int_ne_zero [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) : G.distDet ℤ ≠ 0 :=
  IsBlockGraph.distDet_ne_zero_of_charZero hG ℤ

end BlockGraphClosedForm

/-! ### 4. Nontrivial Multi-Block and Sharpness Witnesses -/

section Witnesses

/-- `pathGraph 3` (`P_3`) is a nontrivial `2`-uniform block graph with two blocks. -/
theorem isUniformBlockGraph_pathGraph_three : (pathGraph 3).IsUniformBlockGraph 2 :=
  (isTree_pathGraph_add_one 2).isUniformBlockGraph_two

/-- `pathGraph 3` (`P_3`) has real distance determinant `4` and cofactor sum `4`. -/
theorem distDet_and_distCofactorSum_pathGraph_three :
    (pathGraph 3).distDet ℝ = 4 ∧ (pathGraph 3).distCofactorSum ℝ = 4 := by
  have hBG : IsBlockGraph (pathGraph 3) := isUniformBlockGraph_pathGraph_three.isBlockGraph
  have hCard : ∀ B ∈ (pathGraph 3).blockFinset, B.card = 2 := fun B hB ↦ by
    simpa [Set.ncard_coe_finset] using
      isUniformBlockGraph_pathGraph_three.ncard_eq (mem_blockFinset_iff.mp hB)
  have hBlkCard : (pathGraph 3).blockFinset.card = 2 := by
    rw [(pathGraph 3).card_blockFinset_eq_blockCount, blockCount_pathGraph_three]
  constructor
  · have hDet : (-1 : ℝ) ^ (3 - 1) * (pathGraph 3).distDet ℝ =
        ∑ B ∈ (pathGraph 3).blockFinset,
          ((B.card : ℝ) - 1) * ∏ C ∈ (pathGraph 3).blockFinset.erase B, (C.card : ℝ) := by
      have h1 := IsBlockGraph.signed_distDet_eq hBG ℝ
      rw [Fintype.card_fin] at h1
      exact h1.trans (Finset.sum_congr rfl fun B _ ↦ congrArg _
        (Finset.prod_congr (blockFinset_erase_eq _ B) fun _ _ ↦ rfl))
    have hEach : ∀ B ∈ (pathGraph 3).blockFinset,
        ((B.card : ℝ) - 1) * ∏ C ∈ (pathGraph 3).blockFinset.erase B, (C.card : ℝ) = 2 := by
      intro B hB
      have hC : ∀ C ∈ (pathGraph 3).blockFinset.erase B, (C.card : ℝ) = 2 := fun C hC ↦ by
        rw [hCard C (Finset.mem_of_mem_erase hC)]; norm_num
      rw [hCard B hB, Finset.prod_congr rfl hC, Finset.prod_const, Finset.card_erase_of_mem hB,
        hBlkCard]; norm_num
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, hBlkCard] at hDet
    have hPow : (-1 : ℝ) ^ (3 - 1) = 1 := by norm_num
    have hSum : (2 : ℕ) • (2 : ℝ) = 4 := by norm_num
    rwa [hPow, one_mul, hSum] at hDet
  · rw [IsBlockGraph.distCofactorSum_eq hBG ℝ, Fintype.card_fin]
    have hB : ∀ B ∈ (pathGraph 3).blockFinset, (B.card : ℝ) = 2 := fun B hB ↦ by
      rw [hCard B hB]; norm_num
    rw [Finset.prod_congr rfl hB, Finset.prod_const, hBlkCard]; norm_num

/-- Sharpness of `IsBlockGraph` in `IsBlockGraph.distDet_ne_zero`: `cycleGraph 4` (`C_4`) is a
nontrivial `2`-connected cactus graph whose distance matrix is singular (`distDet ℝ = 0`). -/
theorem distDet_cycleGraph_four_eq_zero : (cycleGraph 4).distDet ℝ = 0 := by
  rw [distDet_eq_det]
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  have h30 : (cycleGraph 4).Adj 3 0 := by decide
  have hd02 : (cycleGraph 4).dist 0 2 = 2 :=
    le_antisymm ((cycleGraph 4).dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))) <| by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (cycleGraph 4).dist 0 2 ≤ 1) with h | h
      · exact (by decide : (0 : Fin 4) ≠ 2) ((connected_cycleGraph_four 0 2).dist_eq_zero_iff.mp h)
      · exact (by decide : ¬ (cycleGraph 4).Adj 0 2) (dist_eq_one_iff_adj.mp h)
  have hd20 : (cycleGraph 4).dist 2 0 = 2 := by rw [dist_comm]; exact hd02
  have hd13 : (cycleGraph 4).dist 1 3 = 2 :=
    le_antisymm ((cycleGraph 4).dist_le (Walk.cons h12 (Walk.cons h23 Walk.nil))) <| by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (cycleGraph 4).dist 1 3 ≤ 1) with h | h
      · exact (by decide : (1 : Fin 4) ≠ 3) ((connected_cycleGraph_four 1 3).dist_eq_zero_iff.mp h)
      · exact (by decide : ¬ (cycleGraph 4).Adj 1 3) (dist_eq_one_iff_adj.mp h)
  have hd31 : (cycleGraph 4).dist 3 1 = 2 := by rw [dist_comm]; exact hd13
  let v : Fin 4 → ℝ := ![1, -1, 1, -1]
  have hv : (cycleGraph 4).distanceMatrix ℝ *ᵥ v = 0 := by
    ext i; fin_cases i <;>
      simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, dist_self,
        dist_eq_one_iff_adj.mpr h01, dist_eq_one_iff_adj.mpr h01.symm,
        dist_eq_one_iff_adj.mpr h12, dist_eq_one_iff_adj.mpr h12.symm,
        dist_eq_one_iff_adj.mpr h23, dist_eq_one_iff_adj.mpr h23.symm,
        dist_eq_one_iff_adj.mpr h30, dist_eq_one_iff_adj.mpr h30.symm,
        hd02, hd20, hd13, hd31] <;> norm_num
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv
    (i := 0) (mem_nonZeroDivisors_of_ne_zero (by simp [v]))

end Witnesses
end SimpleGraph
