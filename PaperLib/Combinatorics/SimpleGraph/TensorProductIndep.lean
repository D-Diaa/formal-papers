module

public import PaperLib.Combinatorics.SimpleGraph.TensorPower

/-!
# Independence Numbers of Tensor Products of Vertex-Transitive Graphs (Zhang's Theorem)

This module establishes H. Zhang's theorem on the independence number of direct (tensor) products
of finite vertex-transitive graphs, together with its indexed `SimpleGraph.piTensorProd` and
tensor-power extensions:

1. **Vertex-transitive neighborhood expansion**: in any finite vertex-transitive graph `G`, every
   independent finset `I` satisfies
   `Fintype.card V * I.card ≤ G.indepNum * (I.card + (G.finsetNeighborFinset I).card)`.
2. **Zhang's theorem for binary tensor products**: for finite vertex-transitive graphs `G` and `H`,
   `(G.tensorProd H).indepNum = max (G.indepNum * Fintype.card W) (Fintype.card V * H.indepNum)`,
   along with the real independence-ratio identity on nonempty vertex types.
3. **Vertex-transitivity and splitting isomorphisms for `piTensorProd`**: closure of
   `IsVertexTransitive` under `tensorProd` and `piTensorProd`, congruence, reindexing, singleton,
   and head-tail splitting isomorphisms for `piTensorProd`.
4. **Iterated Zhang's theorem**: exact formulas for `(piTensorProd G).indepNum`, its real
   independence-ratio form, and `(G.tensorPow n).indepNum` over nonempty finite index types.
5. **Concrete non-vacuity and sharpness witnesses**: exact evaluation on
   `(cycleGraph 5).tensorProd (cycleGraph 5)` (showing the integrality gap against the fractional
   bound `25 / 2`) and counterexamples showing that vertex-transitivity cannot be omitted in either
   one or both factors.

## Main declarations

* **Neighborhood expansion in vertex-transitive graphs**:
  `SimpleGraph.IsIndepSet.disjoint_finsetNeighborFinset`,
  `SimpleGraph.IsIndepSet.card_union_finsetNeighborFinset`,
  `SimpleGraph.IsVertexTransitive.card_mul_indepSet_le_indepNum_mul_add_neighbor`.
* **Binary Zhang's theorem**:
  `SimpleGraph.mul_card_le_indepNum_tensorProd_left`,
  `SimpleGraph.card_mul_le_indepNum_tensorProd_right`,
  `SimpleGraph.IsVertexTransitive.indepNum_tensorProd_le`,
  `SimpleGraph.zhang_indepNum_tensorProd`,
  `SimpleGraph.zhang_indepNum_tensorProd_div`.
* **Vertex-transitivity and `piTensorProd` isomorphisms**:
  `SimpleGraph.Iso.piTensorProdReindex`,
  `SimpleGraph.Iso.piTensorProdUnique`, `SimpleGraph.Iso.piTensorProdFinSucc`.
* **Iterated Zhang's theorem and tensor powers**:
  `SimpleGraph.mul_prod_card_le_indepNum_piTensorProd`,
  `SimpleGraph.indepNum_piTensorProd_eq_sup`,
  `SimpleGraph.indepNum_piTensorProd_div_eq_sup`,
  `SimpleGraph.zhang_indepNum_piTensorProd`,
  `SimpleGraph.indepNum_tensorPow_of_isVertexTransitive`.
* **Non-vacuity and sharpness witnesses**:
  `SimpleGraph.cycleGraph_five_isVertexTransitive`,
  `SimpleGraph.indepNum_cycleGraph_five_tensorProd`,
  `SimpleGraph.cycleGraph_five_tensorProd_indepNum_lt_fractional`,
  `SimpleGraph.not_isVertexTransitive_top_fin_three_sum_bot_fin_one`,
  `SimpleGraph.zhang_fails_without_isVertexTransitive_both`,
  `SimpleGraph.zhang_fails_without_isVertexTransitive_right`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Vertex-Transitive Neighborhood Expansion -/

section NeighborExpansion

variable {V : Type*}

/-- Every independent finset `I` of `G` is disjoint from its open neighborhood finset
`G.finsetNeighborFinset I`. -/
theorem IsIndepSet.disjoint_finsetNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    Disjoint I (G.finsetNeighborFinset I) := by
  rw [← Finset.disjoint_coe, G.coe_finsetNeighborFinset]
  exact hI.disjoint_setNeighborSet

/-- For an independent finset `I`, the closed neighborhood `I ∪ G.finsetNeighborFinset I` has
cardinality `I.card + (G.finsetNeighborFinset I).card`. -/
theorem IsIndepSet.card_union_finsetNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (I ∪ G.finsetNeighborFinset I).card = I.card + (G.finsetNeighborFinset I).card :=
  Finset.card_union_of_disjoint hI.disjoint_finsetNeighborFinset

private lemma card_aut_filter_mem_mul_card [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) [Fintype (G ≃g G)] (T : Finset V) (m : V) :
    Fintype.card V * (Finset.univ.filter fun σ : G ≃g G ↦ σ m ∈ T).card =
      Fintype.card (G ≃g G) * T.card := by
  have hind : ∀ u : V, (Finset.univ.filter fun σ : G ≃g G ↦ σ u ∈ T).card =
      (Finset.univ.filter fun σ : G ≃g G ↦ σ m ∈ T).card := fun u ↦ by
    obtain ⟨ψ, hψ⟩ := hvt m u
    refine Finset.card_bij (fun σ _ ↦ ψ.trans σ)
      (fun σ hσ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, RelIso.trans_apply, hψ] at hσ ⊢
        exact hσ)
      (fun σ₁ _ σ₂ _ heq ↦ by
        ext x
        simpa using DFunLike.congr_fun heq (ψ.symm x))
      (fun σ hσ ↦ ⟨ψ.symm.trans σ, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, RelIso.trans_apply] at hσ ⊢
        simpa [← hψ] using hσ, by ext x; simp⟩)
  calc Fintype.card V * (Finset.univ.filter fun σ : G ≃g G ↦ σ m ∈ T).card
      = ∑ _u : V, (Finset.univ.filter fun σ : G ≃g G ↦ σ m ∈ T).card := by simp
    _ = ∑ u : V, (Finset.univ.filter fun σ : G ≃g G ↦ σ u ∈ T).card :=
        Finset.sum_congr rfl fun u _ ↦ (hind u).symm
    _ = ∑ σ : G ≃g G, ∑ u : V, if σ u ∈ T then 1 else 0 := by
        rw [← Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.card_filter _ _
    _ = ∑ σ : G ≃g G, T.card := Finset.sum_congr rfl fun σ _ ↦ by
        rw [← Finset.card_filter]
        exact Finset.card_bij (fun u _ ↦ σ u) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ heq ↦ σ.injective heq)
          (fun y hy ↦ ⟨σ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
            σ.apply_symm_apply y⟩)
    _ = Fintype.card (G ≃g G) * T.card := by simp

private lemma isIndepSet_image_aut [DecidableEq V] {G : SimpleGraph V} {M : Finset V}
    (hM : G.IsIndepSet (M : Set V)) (σ : G ≃g G) :
    G.IsIndepSet ((M.image σ : Finset V) : Set V) := by
  intro x hx y hy hne hadj
  simp only [Finset.mem_coe, Finset.mem_image] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact hM hu hv (fun huv ↦ hne (congrArg σ huv)) (σ.map_rel_iff.mp hadj)

private lemma isIndepSet_union_sdiff_closedNeighbor [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I M : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hM : G.IsIndepSet (M : Set V)) (σ : G ≃g G) :
    G.IsIndepSet ((I ∪ (M.image σ \ (I ∪ G.finsetNeighborFinset I)) : Finset V) : Set V) := by
  have hMσ := isIndepSet_image_aut hM σ
  intro x hx y hy hne hadj
  simp only [Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_sdiff,
    Finset.mem_coe] at hx hy
  rcases hx with hxI | ⟨hxM, hxN⟩ <;> rcases hy with hyI | ⟨hyM, hyN⟩
  · exact hI hxI hyI hne hadj
  · exact hyN (Or.inr ((G.mem_finsetNeighborFinset I y).mpr ⟨x, hxI, hadj⟩))
  · exact hxN (Or.inr ((G.mem_finsetNeighborFinset I x).mpr ⟨y, hyI, hadj.symm⟩))
  · exact hMσ hxM hyM hne hadj

/-- **Vertex-transitive neighborhood expansion**: in a finite vertex-transitive graph `G`, every
independent finset `I` satisfies
`Fintype.card V * I.card ≤ G.indepNum * (I.card + (G.finsetNeighborFinset I).card)`. -/
theorem IsVertexTransitive.card_mul_indepSet_le_indepNum_mul_add_neighbor
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hvt : G.IsVertexTransitive)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    Fintype.card V * I.card ≤ G.indepNum * (I.card + (G.finsetNeighborFinset I).card) := by
  by_cases hem : IsEmpty V
  · simp [Fintype.card_eq_zero]
  · obtain ⟨M, hMmax⟩ := G.maximumIndepSet_exists
    have hMind : G.IsIndepSet (M : Set V) := hMmax.isIndepSet
    have hMcard : M.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum M hMmax
    have hfinAut : Finite (G ≃g G) :=
      Finite.of_injective (fun σ : G ≃g G ↦ σ.toEquiv) RelIso.toEquiv_injective
    let _ : Fintype (G ≃g G) := Fintype.ofFinite (G ≃g G)
    let T : Finset V := I ∪ G.finsetNeighborFinset I
    have hTcard : T.card = I.card + (G.finsetNeighborFinset I).card :=
      hI.card_union_finsetNeighborFinset
    have hstep : ∀ σ : G ≃g G, I.card ≤ (M.image σ ∩ T).card := fun σ ↦ by
      have hS := isIndepSet_union_sdiff_closedNeighbor hI hMind σ
      have hSle : (I ∪ (M.image σ \ T)).card ≤ G.indepNum := hS.card_le_indepNum
      have hdisj : Disjoint I (M.image σ \ T) := Finset.disjoint_left.mpr fun x hxI hxD ↦
        (Finset.mem_sdiff.mp hxD).2 (Finset.mem_union_left _ hxI)
      rw [Finset.card_union_of_disjoint hdisj] at hSle
      have hpart := Finset.card_sdiff_add_card_inter (M.image σ) T
      rw [Finset.card_image_of_injective M σ.injective, hMcard] at hpart
      omega
    have hsum_inter : ∀ σ : G ≃g G,
        (M.image σ ∩ T).card = (M.filter fun m ↦ σ m ∈ T).card := fun σ ↦
      Finset.card_bij (fun y _ ↦ σ.symm y)
        (fun y hy ↦ by
          obtain ⟨hyM, hyT⟩ := Finset.mem_inter.mp hy
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hyM
          exact Finset.mem_filter.mpr ⟨by simpa using hm, by simpa using hyT⟩)
        (fun _ _ _ _ heq ↦ σ.symm.injective heq)
        (fun m hm ↦ by
          obtain ⟨hmM, hmT⟩ := Finset.mem_filter.mp hm
          exact ⟨σ m, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem σ hmM, hmT⟩,
            σ.symm_apply_apply m⟩)
    have hbound : Fintype.card (G ≃g G) * (Fintype.card V * I.card) ≤
        Fintype.card (G ≃g G) * (G.indepNum * T.card) := by
      calc Fintype.card (G ≃g G) * (Fintype.card V * I.card)
          = Fintype.card V * (Fintype.card (G ≃g G) * I.card) := by ring
        _ = Fintype.card V * ∑ _σ : G ≃g G, I.card := by simp
        _ ≤ Fintype.card V * ∑ σ : G ≃g G, (M.image σ ∩ T).card :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun σ _ ↦ hstep σ)
        _ = Fintype.card V * ∑ σ : G ≃g G, (M.filter fun m ↦ σ m ∈ T).card := by
            simp only [hsum_inter]
        _ = Fintype.card V * ∑ σ : G ≃g G, ∑ m ∈ M, (if σ m ∈ T then 1 else 0) := by
            congr 1
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Finset.card_filter]
        _ = ∑ m ∈ M, (Fintype.card V *
              (Finset.univ.filter fun σ : G ≃g G ↦ σ m ∈ T).card) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.card_filter]
        _ = ∑ _m ∈ M, (Fintype.card (G ≃g G) * T.card) :=
            Finset.sum_congr rfl fun m _ ↦ card_aut_filter_mem_mul_card hvt T m
        _ = M.card * (Fintype.card (G ≃g G) * T.card) := by simp
        _ = Fintype.card (G ≃g G) * (G.indepNum * T.card) := by rw [hMcard]; ring
    rw [← hTcard]
    exact Nat.le_of_mul_le_mul_left hbound (Fintype.card_pos_iff.mpr ⟨RelIso.refl G.Adj⟩)

end NeighborExpansion

/-! ### 2. Zhang's Theorem for Binary Tensor Products -/

section BinaryZhang

variable {V W : Type*}

/-- Lower bound for the binary tensor product independence number:
`G.indepNum * Fintype.card W ≤ (G.tensorProd H).indepNum`. -/
theorem mul_card_le_indepNum_tensorProd_left [Finite V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.indepNum * Fintype.card W ≤ (G.tensorProd H).indepNum := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hprod : (G.tensorProd H).IsIndepSet ((I ×ˢ Finset.univ : Finset (V × W)) : Set (V × W)) := by
    rw [Finset.coe_product, Finset.coe_univ]
    exact hI.isIndepSet.prod_left H Set.univ
  have hle := hprod.card_le_indepNum
  simpa [Finset.card_product, hI.card_eq] using hle

/-- Symmetric lower bound for the binary tensor product independence number:
`Fintype.card V * H.indepNum ≤ (G.tensorProd H).indepNum`. -/
theorem card_mul_le_indepNum_tensorProd_right [Fintype V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Fintype.card V * H.indepNum ≤ (G.tensorProd H).indepNum := by
  obtain ⟨J, hJ⟩ := H.exists_isNIndepSet_indepNum
  have hprod : (G.tensorProd H).IsIndepSet ((Finset.univ ×ˢ J : Finset (V × W)) : Set (V × W)) := by
    rw [Finset.coe_product, Finset.coe_univ]
    exact hJ.isIndepSet.prod_right G Set.univ
  have hle := hprod.card_le_indepNum
  simpa [Finset.card_product, hJ.card_eq] using hle

private lemma card_filter_fst_image_snd [DecidableEq V] [DecidableEq W]
    (S : Finset (V × W)) (u : V) :
    ((S.filter fun p : V × W ↦ p.1 = u).image Prod.snd).card =
      (S.filter fun p : V × W ↦ p.1 = u).card :=
  Finset.card_image_of_injOn fun x hx y hy hxy ↦ by
    have hx1 := (Finset.mem_filter.mp hx).2
    have hy1 := (Finset.mem_filter.mp hy).2
    exact Prod.ext (hx1.trans hy1.symm) hxy

private lemma card_filter_snd_image_fst [DecidableEq V] [DecidableEq W]
    (S : Finset (V × W)) (v : W) :
    ((S.filter fun p : V × W ↦ p.2 = v).image Prod.fst).card =
      (S.filter fun p : V × W ↦ p.2 = v).card :=
  Finset.card_image_of_injOn fun x hx y hy hxy ↦ by
    have hx2 := (Finset.mem_filter.mp hx).2
    have hy2 := (Finset.mem_filter.mp hy).2
    exact Prod.ext hxy (hx2.trans hy2.symm)

private lemma sum_card_filter_fst [Fintype V] [DecidableEq V] (S : Finset (V × W)) :
    ∑ u : V, (S.filter fun p : V × W ↦ p.1 = u).card = S.card := by
  classical
  have hbi : (Finset.univ.biUnion fun u : V ↦ S.filter fun p : V × W ↦ p.1 = u).card =
      ∑ u : V, (S.filter fun p : V × W ↦ p.1 = u).card :=
    Finset.card_biUnion fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  rw [← hbi]
  congr 1
  ext ⟨u, v⟩
  simp

private lemma sum_card_filter_snd [Fintype W] [DecidableEq W] (S : Finset (V × W)) :
    ∑ v : W, (S.filter fun p : V × W ↦ p.2 = v).card = S.card := by
  classical
  have hbi : (Finset.univ.biUnion fun v : W ↦ S.filter fun p : V × W ↦ p.2 = v).card =
      ∑ v : W, (S.filter fun p : V × W ↦ p.2 = v).card :=
    Finset.card_biUnion fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  rw [← hbi]
  congr 1
  ext ⟨u, v⟩
  simp

/-- Upper bound in Zhang's theorem: for finite vertex-transitive graphs `G` and `H`, every
independent set in `G.tensorProd H` has size at most
`max (G.indepNum * Fintype.card W) (Fintype.card V * H.indepNum)`. -/
theorem IsVertexTransitive.indepNum_tensorProd_le [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsVertexTransitive) (hH : H.IsVertexTransitive) :
    (G.tensorProd H).indepNum ≤
      max (G.indepNum * Fintype.card W) (Fintype.card V * H.indepNum) := by
  classical
  by_cases hemV : IsEmpty V
  · have : IsEmpty (V × W) := inferInstance
    simp [← cliqueNum_compl]
  by_cases hemW : IsEmpty W
  · have : IsEmpty (V × W) := inferInstance
    simp [← cliqueNum_compl]
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hemV)
  have hWpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hemW)
  obtain ⟨I, hI⟩ := (G.tensorProd H).exists_isNIndepSet_indepNum
  have hIind : (G.tensorProd H).IsIndepSet (I : Set (V × W)) := hI.isIndepSet
  let A₀ : Finset (V × W) := I.filter fun p ↦ ∀ q ∈ I, q.1 = p.1 → ¬ H.Adj p.2 q.2
  let B₀ : Finset (V × W) := I \ A₀
  have hA₀_sub : A₀ ⊆ I := Finset.filter_subset _ _
  have hB₀_sub : B₀ ⊆ I := Finset.sdiff_subset
  have hIcard : I.card = A₀.card + B₀.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hA₀_sub]
  let Au : V → Finset W := fun u ↦ (A₀.filter fun p ↦ p.1 = u).image Prod.snd
  let Bv : W → Finset V := fun v ↦ (B₀.filter fun p ↦ p.2 = v).image Prod.fst
  have hAu_ind : ∀ u : V, H.IsIndepSet (Au u : Set W) := fun u ↦ by
    intro v₁ hv₁ v₂ hv₂ hne hadj
    simp only [Au, Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
      at hv₁ hv₂
    obtain ⟨⟨u₁, v₁'⟩, ⟨hp₁, rfl⟩, rfl⟩ := hv₁
    obtain ⟨⟨u₂, v₂'⟩, ⟨hp₂, hu₂⟩, rfl⟩ := hv₂
    exact (Finset.mem_filter.mp hp₁).2 (u₂, v₂') (hA₀_sub hp₂) hu₂ hadj
  have hBv_ind : ∀ v : W, G.IsIndepSet (Bv v : Set V) := fun v ↦ by
    intro u₁ hu₁ u₂ hu₂ hne hadj
    simp only [Bv, Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
      at hu₁ hu₂
    obtain ⟨⟨u₁', v₁⟩, ⟨hp₁B, rfl⟩, rfl⟩ := hu₁
    obtain ⟨⟨u₂', v₂⟩, ⟨hp₂B, hv₂⟩, rfl⟩ := hu₂
    dsimp only at hv₂
    rw [hv₂] at hp₂B
    have hp₁I : (u₁', v₁) ∈ I := hB₀_sub hp₁B
    have hp₂I : (u₂', v₁) ∈ I := hB₀_sub hp₂B
    have hnotA : (u₁', v₁) ∉ A₀ := (Finset.mem_sdiff.mp hp₁B).2
    simp only [A₀, Finset.mem_filter, hp₁I, true_and, not_forall, not_not] at hnotA
    obtain ⟨q, hqI, hq1, hqadj⟩ := hnotA
    have hadj_prod : (G.tensorProd H).Adj (u₂', v₁) q :=
      tensorProd_adj.mpr ⟨hq1.symm ▸ hadj.symm, hqadj⟩
    exact hIind hp₂I hqI hadj_prod.ne hadj_prod
  let NA : Finset (V × W) :=
    Finset.univ.biUnion fun u : V ↦ (H.finsetNeighborFinset (Au u)).image fun w ↦ (u, w)
  let NB : Finset (V × W) :=
    Finset.univ.biUnion fun v : W ↦ (G.finsetNeighborFinset (Bv v)).image fun u ↦ (u, v)
  have hNA_mem : ∀ u w, (u, w) ∈ NA ↔ w ∈ H.finsetNeighborFinset (Au u) := fun u w ↦ by
    simp only [NA, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and, Prod.ext_iff]
    exact ⟨fun ⟨_, w', hw', heq1, heq2⟩ ↦ heq1 ▸ heq2 ▸ hw',
      fun hw ↦ ⟨u, w, hw, rfl, rfl⟩⟩
  have hNB_mem : ∀ u v, (u, v) ∈ NB ↔ u ∈ G.finsetNeighborFinset (Bv v) := fun u v ↦ by
    simp only [NB, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and, Prod.ext_iff]
    exact ⟨fun ⟨_, u', hu', heq1, heq2⟩ ↦ heq2 ▸ heq1 ▸ hu',
      fun hu ↦ ⟨v, u, hu, rfl, rfl⟩⟩
  have hNA_card : NA.card = ∑ u : V, (H.finsetNeighborFinset (Au u)).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h
    · intro u₁ _ u₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨_, _, hp⟩ := Finset.mem_image.mp hp₂
        exact hne (congrArg Prod.fst hp.symm)
  have hNB_card : NB.card = ∑ v : W, (G.finsetNeighborFinset (Bv v)).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun v _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h
    · intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨_, _, hp⟩ := Finset.mem_image.mp hp₂
        exact hne (congrArg Prod.snd hp.symm)
  have hdisj_AB : Disjoint A₀ B₀ := disjoint_sdiff_self_right
  have hdisj_ANA : Disjoint A₀ NA := Finset.disjoint_left.mpr fun ⟨u, w⟩ hA hN ↦ by
    have hwA : w ∈ Au u := Finset.mem_image.mpr ⟨(u, w), Finset.mem_filter.mpr ⟨hA, rfl⟩, rfl⟩
    exact Finset.disjoint_left.mp (hAu_ind u).disjoint_finsetNeighborFinset hwA
      ((hNA_mem u w).mp hN)
  have hdisj_BNB : Disjoint B₀ NB := Finset.disjoint_left.mpr fun ⟨u, v⟩ hB hN ↦ by
    have huB : u ∈ Bv v := Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨hB, rfl⟩, rfl⟩
    exact Finset.disjoint_left.mp (hBv_ind v).disjoint_finsetNeighborFinset huB
      ((hNB_mem u v).mp hN)
  have hdisj_BNA : Disjoint B₀ NA := Finset.disjoint_left.mpr fun ⟨u, v⟩ hB hN ↦ by
    obtain ⟨v', hv'A, hadj⟩ := (H.mem_finsetNeighborFinset (Au u) v).mp ((hNA_mem u v).mp hN)
    obtain ⟨⟨u', v''⟩, hpA, hv''⟩ := Finset.mem_image.mp hv'A
    obtain ⟨hpA₀, hu'⟩ := Finset.mem_filter.mp hpA
    dsimp only at hu' hv''
    rw [← hv''] at hadj
    exact (Finset.mem_filter.mp hpA₀).2 (u, v) (hB₀_sub hB) hu'.symm hadj
  have hdisj_ANB : Disjoint A₀ NB := Finset.disjoint_left.mpr fun ⟨u, v⟩ hA hN ↦ by
    obtain ⟨u', hu'B, hadjG⟩ := (G.mem_finsetNeighborFinset (Bv v) u).mp ((hNB_mem u v).mp hN)
    obtain ⟨⟨u'', v'⟩, hpB, hu''⟩ := Finset.mem_image.mp hu'B
    obtain ⟨hpB₀, hv'⟩ := Finset.mem_filter.mp hpB
    dsimp only at hv' hu''
    rw [← hu''] at hadjG
    have hpBI : (u'', v') ∈ I := hB₀_sub hpB₀
    have hnotA : (u'', v') ∉ A₀ := (Finset.mem_sdiff.mp hpB₀).2
    simp only [A₀, Finset.mem_filter, hpBI, true_and, not_forall, not_not] at hnotA
    obtain ⟨q, hqI, hq1, hqadj⟩ := hnotA
    have hadj_prod : (G.tensorProd H).Adj (u, v') q :=
      tensorProd_adj.mpr ⟨hq1.symm ▸ hadjG.symm, hqadj⟩
    have hadj_uv : (G.tensorProd H).Adj (u, v) q := hv'.symm ▸ hadj_prod
    exact hIind (hA₀_sub hA) hqI hadj_uv.ne hadj_uv
  have hdisj_NANB : Disjoint NA NB := Finset.disjoint_left.mpr fun ⟨u, v⟩ hNA hNB ↦ by
    obtain ⟨v', hv'A, hadjH⟩ := (H.mem_finsetNeighborFinset (Au u) v).mp ((hNA_mem u v).mp hNA)
    obtain ⟨u', hu'B, hadjG⟩ := (G.mem_finsetNeighborFinset (Bv v) u).mp ((hNB_mem u v).mp hNB)
    obtain ⟨⟨u₁, v₁⟩, hpA, hv₁⟩ := Finset.mem_image.mp hv'A
    obtain ⟨hpA₀, hu₁⟩ := Finset.mem_filter.mp hpA
    dsimp only at hu₁ hv₁
    obtain ⟨⟨u₂, v₂⟩, hpB, hu₂⟩ := Finset.mem_image.mp hu'B
    obtain ⟨hpB₀, hv₂⟩ := Finset.mem_filter.mp hpB
    dsimp only at hv₂ hu₂
    have hadj_prod : (G.tensorProd H).Adj (u₁, v₁) (u₂, v₂) :=
      tensorProd_adj.mpr ⟨hu₁.symm ▸ hu₂.symm ▸ hadjG.symm, hv₁.symm ▸ hv₂.symm ▸ hadjH⟩
    exact hIind (hA₀_sub hpA₀) (hB₀_sub hpB₀) hadj_prod.ne hadj_prod
  have hsum_four : A₀.card + B₀.card + NA.card + NB.card ≤ Fintype.card V * Fintype.card W := by
    have h1 : (A₀ ∪ B₀).card = A₀.card + B₀.card := Finset.card_union_of_disjoint hdisj_AB
    have h2 : (A₀ ∪ B₀ ∪ NA).card = A₀.card + B₀.card + NA.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_ANA, hdisj_BNA⟩), h1]
    have h3 : (A₀ ∪ B₀ ∪ NA ∪ NB).card = A₀.card + B₀.card + NA.card + NB.card := by
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_ANB, hdisj_BNB⟩,
          hdisj_NANB⟩), h2]
    rw [← h3]
    simpa [Fintype.card_prod] using Finset.card_le_univ (A₀ ∪ B₀ ∪ NA ∪ NB)
  have hsum_A : Fintype.card W * A₀.card ≤ H.indepNum * (A₀.card + NA.card) := by
    have hA_eq : ∑ u : V, (Au u).card = A₀.card := by
      trans ∑ u : V, (A₀.filter fun p ↦ p.1 = u).card
      · exact Finset.sum_congr rfl fun u _ ↦ card_filter_fst_image_snd A₀ u
      · exact sum_card_filter_fst A₀
    calc Fintype.card W * A₀.card
        = ∑ u : V, (Fintype.card W * (Au u).card) := by rw [← hA_eq, Finset.mul_sum]
      _ ≤ ∑ u : V, (H.indepNum * ((Au u).card + (H.finsetNeighborFinset (Au u)).card)) :=
          Finset.sum_le_sum fun u _ ↦
            hH.card_mul_indepSet_le_indepNum_mul_add_neighbor (hAu_ind u)
      _ = H.indepNum * (A₀.card + NA.card) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hA_eq, hNA_card]
  have hsum_B : Fintype.card V * B₀.card ≤ G.indepNum * (B₀.card + NB.card) := by
    have hB_eq : ∑ v : W, (Bv v).card = B₀.card := by
      trans ∑ v : W, (B₀.filter fun p ↦ p.2 = v).card
      · exact Finset.sum_congr rfl fun v _ ↦ card_filter_snd_image_fst B₀ v
      · exact sum_card_filter_snd B₀
    calc Fintype.card V * B₀.card
        = ∑ v : W, (Fintype.card V * (Bv v).card) := by rw [← hB_eq, Finset.mul_sum]
      _ ≤ ∑ v : W, (G.indepNum * ((Bv v).card + (G.finsetNeighborFinset (Bv v)).card)) :=
          Finset.sum_le_sum fun v _ ↦
            hG.card_mul_indepSet_le_indepNum_mul_add_neighbor (hBv_ind v)
      _ = G.indepNum * (B₀.card + NB.card) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hB_eq, hNB_card]
  let M : ℕ := max (G.indepNum * Fintype.card W) (Fintype.card V * H.indepNum)
  have hM₁ : G.indepNum * Fintype.card W ≤ M := le_max_left _ _
  have hM₂ : Fintype.card V * H.indepNum ≤ M := le_max_right _ _
  have hVW_mul : (Fintype.card V * Fintype.card W) * (A₀.card + B₀.card) ≤
      (Fintype.card V * Fintype.card W) * M := by
    calc (Fintype.card V * Fintype.card W) * (A₀.card + B₀.card)
        = Fintype.card V * (Fintype.card W * A₀.card) +
            Fintype.card W * (Fintype.card V * B₀.card) := by ring
      _ ≤ Fintype.card V * (H.indepNum * (A₀.card + NA.card)) +
            Fintype.card W * (G.indepNum * (B₀.card + NB.card)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hsum_A) (Nat.mul_le_mul_left _ hsum_B)
      _ = (Fintype.card V * H.indepNum) * (A₀.card + NA.card) +
            (G.indepNum * Fintype.card W) * (B₀.card + NB.card) := by ring
      _ ≤ M * (A₀.card + NA.card) + M * (B₀.card + NB.card) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hM₂) (Nat.mul_le_mul_right _ hM₁)
      _ = M * (A₀.card + B₀.card + NA.card + NB.card) := by ring
      _ ≤ M * (Fintype.card V * Fintype.card W) := Nat.mul_le_mul_left M hsum_four
      _ = (Fintype.card V * Fintype.card W) * M := mul_comm _ _
  rw [← hI.card_eq, hIcard]
  exact Nat.le_of_mul_le_mul_left hVW_mul (Nat.mul_pos hVpos hWpos)

/-- **Zhang's Theorem (2012)**: for any two finite vertex-transitive graphs `G` and `H`,
`(G.tensorProd H).indepNum = max (G.indepNum * Fintype.card W) (Fintype.card V * H.indepNum)`. -/
theorem zhang_indepNum_tensorProd [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsVertexTransitive) (hH : H.IsVertexTransitive) :
    (G.tensorProd H).indepNum =
      max (G.indepNum * Fintype.card W) (Fintype.card V * H.indepNum) :=
  le_antisymm (hG.indepNum_tensorProd_le hH)
    (max_le (G.mul_card_le_indepNum_tensorProd_left H)
      (G.card_mul_le_indepNum_tensorProd_right H))

/-- **Zhang's Theorem (real independence-ratio form)**: for finite nonempty vertex-transitive
graphs `G` and `H`, the independence ratio of `G.tensorProd H` equals the maximum of the
independence ratios of `G` and `H`. -/
theorem zhang_indepNum_tensorProd_div [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsVertexTransitive) (hH : H.IsVertexTransitive) :
    ((G.tensorProd H).indepNum : ℝ) / ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) =
      max ((G.indepNum : ℝ) / (Fintype.card V : ℝ)) ((H.indepNum : ℝ) / (Fintype.card W : ℝ)) := by
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hnat : ((G.tensorProd H).indepNum : ℝ) =
      max ((G.indepNum : ℝ) * Fintype.card W) ((Fintype.card V : ℝ) * H.indepNum) := by
    exact_mod_cast zhang_indepNum_tensorProd hG hH
  rw [hnat]
  simp only [div_eq_mul_inv]
  rw [max_mul_of_nonneg _ _ (inv_nonneg.mpr (mul_pos hVpos hWpos).le)]
  congr 1
  · field_simp [hVpos.ne', hWpos.ne']
  · field_simp [hVpos.ne', hWpos.ne']

end BinaryZhang

/-! ### 3. Vertex-Transitivity and Splitting Isomorphisms for `piTensorProd` -/

section PiTensorProdIsos

variable {ι ι' : Type*} {U W : ι → Type*}

/-- Congruence graph isomorphism for `SimpleGraph.piTensorProd`: coordinatewise isomorphisms
`e i : G i ≃g H i` induce `piTensorProd G ≃g piTensorProd H`. -/
private def Iso.piTensorProdCongr {G : ∀ i, SimpleGraph (U i)} {H : ∀ i, SimpleGraph (W i)}
    (e : ∀ i, G i ≃g H i) : piTensorProd G ≃g piTensorProd H where
  toEquiv := Equiv.piCongrRight fun i ↦ (e i).toEquiv
  map_rel_iff' {x y} := by
    change (piTensorProd H).Adj (fun i ↦ e i (x i)) (fun i ↦ e i (y i)) ↔
      (piTensorProd G).Adj x y
    simp only [piTensorProd_adj, (e _).map_rel_iff]

/-- Reindexing isomorphism for `SimpleGraph.piTensorProd` along an equivalence `e : ι' ≃ ι` of
index types. -/
@[simps!, simps toEquiv]
def Iso.piTensorProdReindex (G : ∀ i, SimpleGraph (U i)) (e : ι' ≃ ι) :
    piTensorProd (fun j ↦ G (e j)) ≃g piTensorProd G where
  toEquiv := Equiv.piCongrLeft U e
  map_rel_iff' {x y} := by
    simp only [piTensorProd_adj]
    refine Iff.and e.symm.nonempty_congr ?_
    refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
    · have hj := h (e j)
      rwa [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply] at hj
    · rw [← e.apply_symm_apply i, Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
      exact h (e.symm i)

/-- Canonical graph isomorphism `piTensorProd G ≃g G default` over a pointed singleton index
type `[Unique ι]`. -/
@[simps!, simps toEquiv]
def Iso.piTensorProdUnique [Unique ι] (G : ∀ i, SimpleGraph (U i)) :
    piTensorProd G ≃g G default where
  toEquiv := Equiv.piUnique U
  map_rel_iff' {x y} := by
    simp only [piTensorProd_adj, Equiv.piUnique_apply, Unique.forall_iff]
    exact ⟨fun h ↦ ⟨⟨default⟩, h⟩, fun h ↦ h.2⟩

/-- Canonical graph isomorphism splitting off coordinate `0` from a `Fin (k + 1)`-indexed tensor
product `piTensorProd G ≃g (G 0).tensorProd (piTensorProd (Fin.tail G))` for positive `k`
(`[NeZero k]`). -/
def Iso.piTensorProdFinSucc (k : ℕ) [NeZero k] {V : Fin (k + 1) → Type*}
    (G : ∀ i : Fin (k + 1), SimpleGraph (V i)) :
    piTensorProd G ≃g (G 0).tensorProd (piTensorProd (Fin.tail G)) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv := Fin.cons_self_tail
  right_inv p := Prod.ext rfl (funext fun j ↦ Fin.cons_succ p.1 p.2 j)
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, tensorProd_adj, piTensorProd_adj, Fin.forall_fin_succ]
    refine ⟨fun ⟨h0, _, htail⟩ ↦ ⟨⟨(0 : Fin (k + 1))⟩, h0, htail⟩,
      fun ⟨_, h0, htail⟩ ↦ ⟨h0, ⟨⟨0, NeZero.pos k⟩⟩, htail⟩⟩

/-- Definitional formula for `SimpleGraph.Iso.piTensorProdFinSucc`. -/
theorem Iso.piTensorProdFinSucc_def (k : ℕ) [NeZero k] {V : Fin (k + 1) → Type*}
    (G : ∀ i : Fin (k + 1), SimpleGraph (V i)) :
    (Iso.piTensorProdFinSucc k G : (∀ i, V i) → V 0 × (∀ j : Fin k, V j.succ)) =
      fun x ↦ (x 0, Fin.tail x) := rfl

@[simp, grind =]
theorem Iso.piTensorProdFinSucc_apply (k : ℕ) [NeZero k] {V : Fin (k + 1) → Type*}
    (G : ∀ i : Fin (k + 1), SimpleGraph (V i)) (x : ∀ i : Fin (k + 1), V i) :
    Iso.piTensorProdFinSucc k G x = (x 0, Fin.tail x) := rfl

@[simp, grind =]
theorem Iso.piTensorProdFinSucc_symm_apply (k : ℕ) [NeZero k] {V : Fin (k + 1) → Type*}
    (G : ∀ i : Fin (k + 1), SimpleGraph (V i)) (p : V 0 × (∀ j : Fin k, V j.succ)) :
    (Iso.piTensorProdFinSucc k G).symm p = Fin.cons p.1 p.2 := rfl

/-- The binary tensor product `G.tensorProd H` of two vertex-transitive graphs is
vertex-transitive. -/
private theorem IsVertexTransitive.tensorProd {V₁ V₂ : Type*}
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.IsVertexTransitive) (hH : H.IsVertexTransitive) :
    (G.tensorProd H).IsVertexTransitive := fun p q ↦ by
  obtain ⟨φ, hφ⟩ := hG p.1 q.1
  obtain ⟨ψ, hψ⟩ := hH p.2 q.2
  exact ⟨Iso.tensorProdCongr φ ψ, Prod.ext hφ hψ⟩

/-- The indexed tensor product `piTensorProd G` of a family of vertex-transitive graphs is
vertex-transitive. -/
private theorem IsVertexTransitive.piTensorProd {G : ∀ i, SimpleGraph (U i)}
    (hG : ∀ i, (G i).IsVertexTransitive) : (piTensorProd G).IsVertexTransitive := fun x y ↦ by
  classical
  choose φ hφ using fun i ↦ hG i (x i) (y i)
  exact ⟨Iso.piTensorProdCongr φ, funext hφ⟩

end PiTensorProdIsos

/-! ### 4. Iterated Zhang's Theorem and Tensor Powers -/

section IteratedZhang

variable {ι : Type*}

private lemma nat_mul_sup' {α : Type*} (a : ℕ) (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    a * s.sup' hs f = s.sup' hs (fun x ↦ a * f x) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun x hx ↦ Nat.mul_le_mul_left a (Finset.le_sup' f hx))
  obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hfx]
  exact Finset.le_sup' (fun y ↦ a * f y) hx

private lemma natCast_sup' {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    ((s.sup' hs f : ℕ) : ℝ) = s.sup' hs (fun x ↦ (f x : ℝ)) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun x hx ↦ Nat.cast_le.mpr (Finset.le_sup' f hx))
  obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hfx]
  exact Finset.le_sup' (fun y ↦ (f y : ℝ)) hx

private lemma real_sup'_div {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) {c : ℝ}
    (hc : 0 < c) : (s.sup' hs f) / c = s.sup' hs (fun x ↦ f x / c) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun x hx ↦
    div_le_div_of_nonneg_right (Finset.le_sup' f hx) hc.le)
  obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hfx]
  exact Finset.le_sup' (fun y ↦ f y / c) hx

/-- Unconditional lower bound for the independence number of an indexed tensor product:
for every coordinate `i`, `(G i).indepNum * ∏ j ∈ Finset.univ.erase i, Fintype.card (U j) ≤
(piTensorProd G).indepNum`. -/
theorem mul_prod_card_le_indepNum_piTensorProd [Fintype ι] [DecidableEq ι]
    {U : ι → Type*} [∀ i, Fintype (U i)] (G : ∀ i, SimpleGraph (U i)) (i : ι) :
    (G i).indepNum * ∏ j ∈ Finset.univ.erase i, Fintype.card (U j) ≤
      (piTensorProd G).indepNum := by
  classical
  obtain ⟨I, hI⟩ := (G i).exists_isNIndepSet_indepNum
  let S : Finset (∀ j, U j) := Finset.univ.filter fun x ↦ x i ∈ I
  have hSind : (piTensorProd G).IsIndepSet (S : Set (∀ j, U j)) := by
    have hpre : (piTensorProd G).IsIndepSet ((piTensorProdProj G i) ⁻¹' (I : Set (U i))) :=
      hI.isIndepSet.preimage (piTensorProdProj G i)
    refine hpre.mono fun x hx ↦ ?_
    simpa [S] using hx
  have hS_card : S.card = I.card * ∏ j ∈ Finset.univ.erase i, Fintype.card (U j) := by
    let e : {x : ∀ j, U j // x ∈ S} ≃
        {u : U i // u ∈ I} × (∀ j : {j : ι // j ≠ i}, U j.1) :=
      { toFun := fun x ↦ (⟨x.1 i, (Finset.mem_filter.mp x.2).2⟩, fun j ↦ x.1 j.1)
        invFun := fun p ↦ ⟨fun j ↦ if hj : j = i then hj ▸ p.1.1 else p.2 ⟨j, hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        left_inv := fun x ↦ Subtype.ext <| funext fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        right_inv := fun ⟨⟨u, hu⟩, f⟩ ↦ Prod.ext (Subtype.ext (by simp))
          (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
    have hcoe : S.card = Fintype.card {x : ∀ j, U j // x ∈ S} := (Fintype.card_coe S).symm
    rw [hcoe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_pi]
    congr 1
    refine Finset.prod_bij (fun j _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  simpa [hS_card, hI.card_eq] using hSind.card_le_indepNum

private lemma indepNum_piTensorProd_fin_succ :
    ∀ (m : ℕ) {U : Fin (m + 1) → Type*} [∀ i, Fintype (U i)]
      {G : ∀ i : Fin (m + 1), SimpleGraph (U i)},
      (∀ i, (G i).IsVertexTransitive) →
      (piTensorProd G).indepNum =
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦
          (G i).indepNum * ∏ j ∈ Finset.univ.erase i, Fintype.card (U j)
  | 0, U, _, G, _ => by
      let _ : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun i ↦ Fin.ext (Nat.lt_one_iff.mp i.isLt)⟩
      have hcongr := indepNum_congr (Iso.piTensorProdUnique G)
      rw [hcongr]
      have hsub : ∀ i : Fin (0 + 1),
          (G i).indepNum * ∏ j ∈ Finset.univ.erase i, Fintype.card (U j) = (G 0).indepNum :=
        fun i ↦ by
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          simp [Finset.univ_unique]
      simp_rw [hsub]
      exact (Finset.sup'_const Finset.univ_nonempty (G 0).indepNum).symm
  | m + 1, U, _, G, hG => by
      have hnz : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
      have hcongr := indepNum_congr (Iso.piTensorProdFinSucc (m + 1) G)
      have htail_vt : (piTensorProd (Fin.tail G)).IsVertexTransitive :=
        IsVertexTransitive.piTensorProd fun j ↦ hG j.succ
      have hzhang := zhang_indepNum_tensorProd (hG 0) htail_vt
      have hIH := indepNum_piTensorProd_fin_succ m (U := fun j : Fin (m + 1) ↦ U j.succ)
        (G := Fin.tail G) fun j ↦ hG j.succ
      rw [hcongr, hzhang, hIH]
      have hcard_tail : Fintype.card (∀ j : Fin (m + 1), U j.succ) =
          ∏ j ∈ Finset.univ.erase (0 : Fin (m + 2)), Fintype.card (U j) := by
        rw [Fintype.card_pi]
        refine Finset.prod_bij (fun j _ ↦ j.succ)
          (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
          (fun i hi ↦ by
            obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hi).1
            exact ⟨j, Finset.mem_univ _, rfl⟩)
          fun _ _ ↦ rfl
      have hprod_succ : ∀ j : Fin (m + 1),
          Fintype.card (U 0) * ((G j.succ).indepNum *
            ∏ k ∈ Finset.univ.erase j, Fintype.card (U k.succ)) =
          (G j.succ).indepNum * ∏ i ∈ Finset.univ.erase j.succ, Fintype.card (U i) := fun j ↦ by
        have hpeq : Fintype.card (U 0) *
            ∏ k ∈ Finset.univ.erase j, Fintype.card (U k.succ) =
            ∏ i ∈ Finset.univ.erase j.succ, Fintype.card (U i) := by
          have h0mem : (0 : Fin (m + 2)) ∈ Finset.univ.erase j.succ :=
            Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase j.succ) (fun i ↦ Fintype.card (U i))
            h0mem]
          congr 1
          refine Finset.prod_bij (fun k _ ↦ k.succ)
            (fun k hk ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.succ_injective _ h), Finset.mem_univ _⟩⟩)
            (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
            (fun i hi ↦ by
              obtain ⟨hi0, hij⟩ := Finset.mem_erase.mp hi
              obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi0
              exact ⟨k, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hij).1 (congrArg _ h),
                Finset.mem_univ _⟩, rfl⟩)
            fun _ _ ↦ rfl
        rw [← hpeq]
        ring
      have hmul_sup : Fintype.card (U 0) *
          (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (m + 1) ↦
            (Fin.tail G j).indepNum * ∏ k ∈ Finset.univ.erase j, Fintype.card (U k.succ)) =
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin (m + 1) ↦
            (G j.succ).indepNum * ∏ i ∈ Finset.univ.erase j.succ, Fintype.card (U i) := by
        rw [nat_mul_sup']
        refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ hprod_succ j
      rw [hcard_tail, hmul_sup]
      let f : Fin (m + 2) → ℕ := fun i ↦
        (G i).indepNum * ∏ j ∈ Finset.univ.erase i, Fintype.card (U j)
      change max (f 0) (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (m + 1) ↦ f j.succ) =
        Finset.univ.sup' Finset.univ_nonempty f
      refine le_antisymm (max_le (Finset.le_sup' f (Finset.mem_univ 0))
        (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
          Finset.le_sup' f (Finset.mem_univ j.succ)))
        (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      exact Fin.cases (le_max_left _ _)
        (fun j ↦ (Finset.le_sup' (fun k : Fin (m + 1) ↦ f k.succ) (Finset.mem_univ j)).trans
          (le_max_right _ _)) i

/-- **Iterated Zhang's Theorem**: for any nonempty finite family of finite vertex-transitive graphs
`G i`, `(piTensorProd G).indepNum` equals the maximum of
`(G i).indepNum * ∏ j ∈ Finset.univ.erase i, Fintype.card (U j)` over `i : ι`. -/
theorem indepNum_piTensorProd_eq_sup [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : ι → Type*} [∀ i, Fintype (U i)] {G : ∀ i, SimpleGraph (U i)}
    (hG : ∀ i, (G i).IsVertexTransitive) :
    (piTensorProd G).indepNum =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (G i).indepNum * ∏ j ∈ Finset.univ.erase i, Fintype.card (U j) := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  let m : ℕ := Fintype.card ι - 1
  have hm : m + 1 = Fintype.card ι := Nat.sub_add_cancel hpos
  let e : Fin (m + 1) ≃ ι := (finCongr hm).trans (Fintype.equivFin ι).symm
  have hcongr := indepNum_congr (Iso.piTensorProdReindex G e)
  have hvt' : ∀ k : Fin (m + 1), (G (e k)).IsVertexTransitive := fun k ↦ hG (e k)
  have hfin := indepNum_piTensorProd_fin_succ m hvt'
  rw [← hcongr, hfin]
  have heq : ∀ k : Fin (m + 1),
      (G (e k)).indepNum * ∏ j ∈ Finset.univ.erase k, Fintype.card (U (e j)) =
      (G (e k)).indepNum * ∏ j ∈ Finset.univ.erase (e k), Fintype.card (U j) := fun k ↦ by
    congr 1
    exact Finset.prod_bij (fun j _ ↦ e j)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (e.injective h),
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun i hi ↦ ⟨e.symm i, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (by rw [← h, e.apply_symm_apply]),
          Finset.mem_univ _⟩, e.apply_symm_apply i⟩)
      fun _ _ ↦ rfl
  let g : ι → ℕ := fun i ↦ (G i).indepNum * ∏ j ∈ Finset.univ.erase i, Fintype.card (U j)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    rw [heq k]
    exact Finset.le_sup' g (Finset.mem_univ (e k))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hk := Finset.le_sup' (fun k : Fin (m + 1) ↦
      (G (e k)).indepNum * ∏ j ∈ Finset.univ.erase k, Fintype.card (U (e j)))
      (Finset.mem_univ (e.symm i))
    rw [heq (e.symm i), e.apply_symm_apply] at hk
    exact hk

/-- **Iterated Zhang's Theorem (real independence-ratio form)**: for a nonempty finite family of
finite nonempty vertex-transitive graphs `G i`, the independence ratio of `piTensorProd G` equals
the maximum of the coordinate independence ratios `(G i).indepNum / Fintype.card (U i)`. -/
theorem indepNum_piTensorProd_div_eq_sup [Fintype ι] [Nonempty ι]
    {U : ι → Type*} [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
    {G : ∀ i, SimpleGraph (U i)} (hG : ∀ i, (G i).IsVertexTransitive) :
    ((piTensorProd G).indepNum : ℝ) / (∏ i : ι, (Fintype.card (U i) : ℝ)) =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        ((G i).indepNum : ℝ) / (Fintype.card (U i) : ℝ) := by
  classical
  have hpos_i : ∀ i : ι, (0 : ℝ) < Fintype.card (U i) := fun i ↦
    Nat.cast_pos.mpr Fintype.card_pos
  have hprod_pos : (0 : ℝ) < ∏ i : ι, (Fintype.card (U i) : ℝ) :=
    Finset.prod_pos fun i _ ↦ hpos_i i
  have hnat := indepNum_piTensorProd_eq_sup hG
  have hreal_sup : ((piTensorProd G).indepNum : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦
        ((G i).indepNum : ℝ) * ∏ j ∈ Finset.univ.erase i, (Fintype.card (U j) : ℝ) := by
    rw [hnat, natCast_sup']
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    push_cast
    rfl
  rw [hreal_sup, real_sup'_div _ _ _ hprod_pos]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase (Finset.univ : Finset ι) (fun j ↦ (Fintype.card (U j) : ℝ))
    (Finset.mem_univ i)]
  have hne_erase : (∏ j ∈ Finset.univ.erase i, (Fintype.card (U j) : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ hpos_i j).ne'
  field_simp [(hpos_i i).ne', hne_erase]

/-- **Iterated Zhang's Theorem (attainment form)**: for any nonempty finite family of finite
vertex-transitive graphs `G i`, there exists a coordinate `i : ι` attaining
`(piTensorProd G).indepNum`. -/
theorem zhang_indepNum_piTensorProd [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : ι → Type*} [∀ i, Fintype (U i)] {G : ∀ i, SimpleGraph (U i)}
    (hG : ∀ i, (G i).IsVertexTransitive) :
    ∃ i : ι, (piTensorProd G).indepNum =
      (G i).indepNum * ∏ j ∈ Finset.univ.erase i, Fintype.card (U j) := by
  rw [indepNum_piTensorProd_eq_sup hG]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦
    (G i).indepNum * ∏ j ∈ Finset.univ.erase i, Fintype.card (U j)
  exact ⟨i, hi⟩

/-- Specialization of iterated Zhang's theorem to tensor powers `G.tensorPow n` (`0 < n`) of a
finite vertex-transitive graph `G`:
`(G.tensorPow n).indepNum = G.indepNum * Fintype.card V ^ (n - 1)`. -/
theorem indepNum_tensorPow_of_isVertexTransitive {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) {n : ℕ} (hn : 0 < n) :
    (G.tensorPow n).indepNum = G.indepNum * Fintype.card V ^ (n - 1) := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [tensorPow_def, indepNum_piTensorProd_eq_sup fun _ : Fin n ↦ hvt]
  have hconst : ∀ i : Fin n,
      G.indepNum * ∏ _j ∈ Finset.univ.erase i, Fintype.card V =
        G.indepNum * Fintype.card V ^ (n - 1) := fun i ↦ by
    congr 1
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  simp_rw [hconst]
  exact Finset.sup'_const _ _

end IteratedZhang

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every cycle graph `cycleGraph n` (`n : ℕ`) is vertex-transitive. -/
private theorem cycleGraph_isVertexTransitive (n : ℕ) : (cycleGraph n).IsVertexTransitive := by
  cases n with
  | zero => exact fun u ↦ Fin.elim0 u
  | succ k =>
      rw [cycleGraph_eq_circulantGraph k]
      exact circulantGraph_isVertexTransitive {1}

/-- The five-cycle `cycleGraph 5` is vertex-transitive. -/
theorem cycleGraph_five_isVertexTransitive : (cycleGraph 5).IsVertexTransitive :=
  cycleGraph_isVertexTransitive 5

/-- The five-cycle `cycleGraph 5` has independence number `2`. -/
private theorem indepNum_cycleGraph_five : (cycleGraph 5).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (cycleGraph 5).exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    have hle : ∀ S : Finset (Fin 5), (cycleGraph 5).IsIndepSet (S : Set (Fin 5)) → S.card ≤ 2 := by
      decide
    exact hle I hI.isIndepSet
  · have hind : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by decide
    simpa [Finset.card_pair (by decide : (0 : Fin 5) ≠ 2)] using hind.card_le_indepNum

/-- Exact evaluation on the five-cycle tensor square:
`((cycleGraph 5).tensorProd (cycleGraph 5)).indepNum = 10`. -/
theorem indepNum_cycleGraph_five_tensorProd :
    ((cycleGraph 5).tensorProd (cycleGraph 5)).indepNum = 10 := by
  rw [zhang_indepNum_tensorProd cycleGraph_five_isVertexTransitive
    cycleGraph_five_isVertexTransitive, indepNum_cycleGraph_five, Fintype.card_fin, max_self]

/-- Strict integrality gap for `(cycleGraph 5).tensorProd (cycleGraph 5)`:
its independence number `10` is strictly smaller than the fractional bound `25 / 2`. -/
theorem cycleGraph_five_tensorProd_indepNum_lt_fractional :
    (((cycleGraph 5).tensorProd (cycleGraph 5)).indepNum : ℝ) <
      (Fintype.card (Fin 5 × Fin 5) : ℝ) / 2 := by
  rw [indepNum_cycleGraph_five_tensorProd]
  norm_num

private lemma indepNum_top_fin_three_sum_bot_fin_one :
    (((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)))).indepNum = 2 := by
  rw [indepNum_sum, ← cliqueNum_compl, compl_top, cliqueNum_bot,
    ← cliqueNum_compl, compl_bot, cliqueNum_top, Nat.card_fin]

/-- The disjoint union `K₃ ⊔ K₁` is not vertex-transitive (its isolated vertex has degree `0`,
whereas vertices of `K₃` have neighbors). -/
theorem not_isVertexTransitive_top_fin_three_sum_bot_fin_one :
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))).IsVertexTransitive := by
  intro hvt
  obtain ⟨σ, hσ⟩ := hvt (Sum.inl 0) (Sum.inr 0)
  have hadj : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))).Adj
      (Sum.inl 0) (Sum.inl 1) := by simp
  have hadj' := σ.map_rel_iff.mpr hadj
  rw [hσ] at hadj'
  cases h1 : σ (Sum.inl 1) with
  | inl u =>
      rw [h1] at hadj'
      simp at hadj'
  | inr v =>
      rw [h1] at hadj'
      simp at hadj'

private lemma not_adj_sum_inr {V₁ V₂ : Type*} {G : SimpleGraph V₁} (v : V₂) (z : V₁ ⊕ V₂) :
    ¬ (G ⊕g (⊥ : SimpleGraph V₂)).Adj (Sum.inr v) z := by
  cases z with
  | inl u => simp
  | inr w => simp

/-- Sharpness witness for Zhang's theorem (both factors non-vertex-transitive):
`(K₃ ⊔ K₁).tensorProd (K₃ ⊔ K₁)` has independence number at least `10 > max (2 * 4) (4 * 2) = 8`. -/
theorem zhang_fails_without_isVertexTransitive_both :
    let K := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))
    max (K.indepNum * Fintype.card (Fin 3 ⊕ Fin 1))
        (Fintype.card (Fin 3 ⊕ Fin 1) * K.indepNum) <
      (K.tensorProd K).indepNum := by
  intro K
  have hmax : max (K.indepNum * Fintype.card (Fin 3 ⊕ Fin 1))
      (Fintype.card (Fin 3 ⊕ Fin 1) * K.indepNum) = 8 := by
    rw [indepNum_top_fin_three_sum_bot_fin_one, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    decide
  rw [hmax]
  let S : Finset ((Fin 3 ⊕ Fin 1) × (Fin 3 ⊕ Fin 1)) :=
    Finset.univ.filter fun p ↦ p.1 = Sum.inr 0 ∨ p.2 = Sum.inr 0 ∨ p.1 = Sum.inl 0
  have hSind : (K.tensorProd K).IsIndepSet
      (S : Set ((Fin 3 ⊕ Fin 1) × (Fin 3 ⊕ Fin 1))) := by
    intro x hx y hy hne hadj
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    obtain ⟨h1, h2⟩ := tensorProd_adj.mp hadj
    rcases hx with hx1 | hx2 | hx0
    · exact absurd (hx1 ▸ h1) (not_adj_sum_inr 0 y.1)
    · exact absurd (hx2 ▸ h2) (not_adj_sum_inr 0 y.2)
    · rcases hy with hy1 | hy2 | hy0
      · exact absurd (hy1 ▸ h1.symm) (not_adj_sum_inr 0 x.1)
      · exact absurd (hy2 ▸ h2.symm) (not_adj_sum_inr 0 x.2)
      · rw [hx0, hy0] at h1; exact K.loopless.irrefl _ h1
  have hScard : S.card = 10 := by decide
  exact lt_of_lt_of_le (by omega : 8 < S.card) hSind.card_le_indepNum

/-- Sharpness witness for Zhang's theorem (one vertex-transitive factor `K₂`, one
non-vertex-transitive factor `K₃ ⊔ K₁`):
`(K₂).tensorProd (K₃ ⊔ K₁)` has independence number at least `5 > max (1 * 4) (2 * 2) = 4`. -/
theorem zhang_fails_without_isVertexTransitive_right :
    let K := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))
    max ((⊤ : SimpleGraph (Fin 2)).indepNum * Fintype.card (Fin 3 ⊕ Fin 1))
        (Fintype.card (Fin 2) * K.indepNum) <
      ((⊤ : SimpleGraph (Fin 2)).tensorProd K).indepNum := by
  intro K
  have hK2 : (⊤ : SimpleGraph (Fin 2)).indepNum = 1 := by
    rw [← cliqueNum_compl, compl_top, cliqueNum_bot]
  have hmax : max ((⊤ : SimpleGraph (Fin 2)).indepNum * Fintype.card (Fin 3 ⊕ Fin 1))
      (Fintype.card (Fin 2) * K.indepNum) = 4 := by
    rw [hK2, indepNum_top_fin_three_sum_bot_fin_one, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    decide
  rw [hmax]
  let S : Finset (Fin 2 × (Fin 3 ⊕ Fin 1)) :=
    Finset.univ.filter fun p ↦ p.2 = Sum.inr 0 ∨ p.1 = 0
  have hSind : ((⊤ : SimpleGraph (Fin 2)).tensorProd K).IsIndepSet
      (S : Set (Fin 2 × (Fin 3 ⊕ Fin 1))) := by
    intro x hx y hy hne hadj
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    obtain ⟨h1, h2⟩ := tensorProd_adj.mp hadj
    rcases hx with hx2 | hx1
    · exact absurd (hx2 ▸ h2) (not_adj_sum_inr 0 y.2)
    · rcases hy with hy2 | hy1
      · exact absurd (hy2 ▸ h2.symm) (not_adj_sum_inr 0 x.2)
      · rw [hx1, hy1] at h1; exact (⊤ : SimpleGraph (Fin 2)).loopless.irrefl _ h1
  have hScard : S.card = 5 := by decide
  exact lt_of_lt_of_le (by omega : 4 < S.card) hSind.card_le_indepNum

end Witnesses

end SimpleGraph
