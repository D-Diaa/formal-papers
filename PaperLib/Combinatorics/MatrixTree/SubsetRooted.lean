/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.DirectedForest

/-!
# Subset-Rooted Directed Matrix-Tree Theorem

Develops weight sums of spanning in-forests (converging forests) of a finite directed multigraph
whose root set equals a prescribed vertex subset `U` (`subsetInForestWeightSum`), proves basic
decomposition and specialization identities (`subsetInForestWeightSum_singleton`,
`subsetInForestWeightSum_univ`, `subsetInForestWeightSum_empty`,
`inForestWeightSum_eq_sum_subsetInForestWeightSum`), and establishes the Chaiken–Kleitman
subset-rooted Directed Matrix-Tree Theorem
(`det_submatrix_outLaplacianMatrix_eq_subsetInForestWeightSum`) identifying
`det ((G.outLaplacianMatrix w).submatrix compl compl)` with `G.subsetInForestWeightSum w U` over
any commutative ring `R`.

## Main declarations

- `DirectedMultigraph.subsetInForestWeightSum`,
  `DirectedMultigraph.subsetInForestWeightSum_def`,
  `DirectedMultigraph.subsetInForestWeightSum_map`,
  `DirectedMultigraph.subsetInForestWeightSum_singleton`,
  `DirectedMultigraph.subsetInForestWeightSum_univ`,
  `DirectedMultigraph.subsetInForestWeightSum_empty`,
  `DirectedMultigraph.inForestWeightSum_eq_sum_subsetInForestWeightSum`
- `DirectedMultigraph.det_submatrix_outLaplacianMatrix_eq_subsetInForestWeightSum`
- `DirectedMultigraph.witness_subsetInForestWeightSum_fin_three`
-/

public section

open scoped BigOperators Matrix

namespace DirectedMultigraph

section SubsetWeight

variable {V E R : Type*}

/-- Sum of edge-weight products over all spanning in-forests of `G` whose root set equals
`U`. -/
noncomputable def subsetInForestWeightSum [Fintype V] [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (U : Finset V) : R :=
  ∑ F ∈ @Finset.filter _ (fun F : Finset E ↦ G.IsInForest F ∧ G.inForestRoots F = U)
    (Classical.decPred _) Finset.univ, ∏ e ∈ F, w e

/-- Definitional expansion of `DirectedMultigraph.subsetInForestWeightSum`. -/
theorem subsetInForestWeightSum_def [Fintype V] [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (U : Finset V) :
    G.subsetInForestWeightSum w U =
      ∑ F ∈ @Finset.filter _ (fun F : Finset E ↦ G.IsInForest F ∧ G.inForestRoots F = U)
        (Classical.decPred _) Finset.univ, ∏ e ∈ F, w e := by
  rfl

/-- `subsetInForestWeightSum` commutes with ring homomorphisms applied to edge weights. -/
theorem subsetInForestWeightSum_map [Fintype V] [Fintype E] [CommRing R] {S : Type*} [CommRing S]
    (G : DirectedMultigraph V E) (w : E → R) (U : Finset V) (φ : R →+* S) :
    φ (G.subsetInForestWeightSum w U) = G.subsetInForestWeightSum (φ ∘ w) U := by
  simp only [subsetInForestWeightSum, map_sum, map_prod, Function.comp_apply]

/-- When `U = {r}` is a singleton, `G.subsetInForestWeightSum w {r}` equals
`G.arborescenceWeightSum w r`. -/
theorem subsetInForestWeightSum_singleton [Fintype V] [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (r : V) :
    G.subsetInForestWeightSum w {r} = G.arborescenceWeightSum w r := by
  rw [subsetInForestWeightSum_def, arborescenceWeightSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (G.isInArborescence_iff_isInForest_and_inForestRoots_eq_singleton r F).symm

/-- When `U = Finset.univ`, only the empty forest has root set `Finset.univ`, so
`G.subsetInForestWeightSum w Finset.univ = 1`. -/
@[simp]
theorem subsetInForestWeightSum_univ [Fintype V] [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) :
    G.subsetInForestWeightSum w Finset.univ = 1 := by
  classical
  have hfilt :
      @Finset.filter _ (fun F : Finset E ↦ G.IsInForest F ∧ G.inForestRoots F = Finset.univ)
        (Classical.decPred _) Finset.univ = {∅} := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hF, hroots⟩ ↦ ?_, fun h ↦ h ▸ ⟨G.isInForest_empty, G.inForestRoots_empty⟩⟩
    have hsum := hF.card_add_card_inForestRoots
    rw [hroots, Finset.card_univ] at hsum
    exact Finset.card_eq_zero.mp (by omega)
  rw [subsetInForestWeightSum_def, hfilt, Finset.sum_singleton, Finset.prod_empty]

/-- On a nonempty vertex type, no spanning in-forest has an empty root set, so
`G.subsetInForestWeightSum w ∅ = 0`. -/
@[simp]
theorem subsetInForestWeightSum_empty [Fintype V] [Fintype E] [Nonempty V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) :
    G.subsetInForestWeightSum w ∅ = 0 := by
  rw [subsetInForestWeightSum_def]
  refine Finset.sum_eq_zero fun F hF ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
  have hne := hF.1.inForestRoots_nonempty
  rw [hF.2] at hne
  exact absurd hne Finset.not_nonempty_empty

/-- For `m ≤ |V|`, the `m`-edge spanning in-forest weight sum decomposes by root subset `U` of
cardinality `|V| - m`. -/
theorem inForestWeightSum_eq_sum_subsetInForestWeightSum [Fintype V] [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) {m : ℕ} (hm : m ≤ Fintype.card V) :
    G.inForestWeightSum w m =
      ∑ U ∈ Finset.univ.powersetCard (Fintype.card V - m), G.subsetInForestWeightSum w U := by
  classical
  rw [inForestWeightSum_def]
  simp_rw [subsetInForestWeightSum_def]
  have hfilt_eq : @Finset.filter _ (fun F : Finset E ↦ G.IsInForest F ∧ F.card = m)
      (Classical.decPred _) Finset.univ =
      Finset.univ.filter fun F : Finset E ↦ G.IsInForest F ∧ F.card = m := by ext; simp
  rw [hfilt_eq, ← Finset.sum_fiberwise_of_maps_to (g := G.inForestRoots)
    (t := Finset.univ.powersetCard (Fintype.card V - m)) (fun F hF ↦ ?_)]
  · refine Finset.sum_congr rfl fun U hU ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    have hUcard : U.card = Fintype.card V - m := (Finset.mem_powersetCard.mp hU).2
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨hF, _⟩, hr⟩ ↦ ⟨hF, hr⟩, fun ⟨hF, hr⟩ ↦ ⟨⟨hF, ?_⟩, hr⟩⟩
    have hsum := hF.card_add_card_inForestRoots
    rw [hr, hUcard] at hsum
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    have hsum := hF.1.card_add_card_inForestRoots
    rw [hF.2] at hsum
    omega

end SubsetWeight

section SubsetMatrixTree

variable {V E R : Type*}

private def contractSubsetGraph [DecidableEq V] (G : DirectedMultigraph V E) (U : Finset V) :
    DirectedMultigraph (Option {v : V // v ∉ U}) {e : E // G.src e ∉ U} where
  src e := some ⟨G.src e.1, e.2⟩
  tgt e := if h : G.tgt e.1 ∈ U then none else some ⟨G.tgt e.1, h⟩

private def complEquivNeNone (U : Finset V) :
    {v : V // v ∉ U} ≃ {z : Option {v : V // v ∉ U} // z ≠ none} where
  toFun v := ⟨some v, Option.some_ne_none v⟩
  invFun z := z.1.get (Option.isSome_iff_ne_none.mpr z.2)
  left_inv _ := rfl
  right_inv z := Subtype.ext (Option.some_get (Option.isSome_iff_ne_none.mpr z.2))

private theorem outLaplacianMatrix_contractSubsetGraph_some [Fintype E] [DecidableEq V]
    [CommRing R] (G : DirectedMultigraph V E) (w : E → R) (U : Finset V)
    (u v : {x : V // x ∉ U}) :
    (contractSubsetGraph G U).outLaplacianMatrix (fun e ↦ w e.1) (some u) (some v) =
      G.outLaplacianMatrix w u.1 v.1 := by
  classical
  simp only [outLaplacianMatrix_apply]
  have hout : (∑ e ∈ (contractSubsetGraph G U).outEdges (some u), w e.1) =
      ∑ e ∈ G.outEdges u.1, w e := by
    refine Finset.sum_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_outEdges] at he ⊢
      exact congrArg Subtype.val (Option.some.inj he)
    · rw [mem_outEdges] at he
      exact ⟨⟨e, he ▸ u.2⟩, (mem_outEdges _ _ _).mpr (congrArg some (Subtype.ext he)), rfl⟩
  have hfilt : (∑ e ∈ ((contractSubsetGraph G U).outEdges (some u)).filter
        (fun e ↦ (contractSubsetGraph G U).tgt e = some v), w e.1) =
      ∑ e ∈ (G.outEdges u.1).filter (fun e ↦ G.tgt e = v.1), w e := by
    refine Finset.sum_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter, mem_outEdges] at he ⊢
      refine ⟨congrArg Subtype.val (Option.some.inj he.1), ?_⟩
      dsimp only [contractSubsetGraph] at he
      split_ifs at he with ht
      · exact False.elim he.2
      · exact congrArg Subtype.val (Option.some.inj he.2)
    · rw [Finset.mem_filter, mem_outEdges] at he
      refine ⟨⟨e, he.1 ▸ u.2⟩, ?_, rfl⟩
      rw [Finset.mem_filter, mem_outEdges]
      refine ⟨congrArg some (Subtype.ext he.1), ?_⟩
      dsimp only [contractSubsetGraph]
      simp [he.2, v.2]
  have hu : (some u = some v) ↔ (u.1 = v.1) := by
    rw [Option.some.injEq, Subtype.ext_iff]
  simp_rw [hout, hfilt, hu]

private theorem contractSubsetGraph_transGen [DecidableEq V] {G : DirectedMultigraph V E}
    {U : Finset V} {T : Finset {e : E // G.src e ∉ U}} {F : Finset E}
    (hFT : ∀ e ∈ F, ∃ e' ∈ T, e'.1 = e) {a b : V}
    (h : Relation.TransGen (fun x y ↦ ∃ e ∈ F, G.src e = x ∧ G.tgt e = y) a b)
    (hb : ∃ e ∈ F, G.src e = b) :
    ∃ (haU : a ∉ U) (hbU : b ∉ U),
      Relation.TransGen (fun x y ↦ ∃ e ∈ T,
        (contractSubsetGraph G U).src e = x ∧ (contractSubsetGraph G U).tgt e = y)
        (some ⟨a, haU⟩) (some ⟨b, hbU⟩) := by
  revert hb
  induction h with
  | @single b' hstep =>
    intro hb
    rcases hstep with ⟨e, he, hs, ht⟩
    obtain ⟨e', heT, rfl⟩ := hFT e he
    obtain ⟨f, hf, hfs⟩ := hb
    obtain ⟨f', _, rfl⟩ := hFT f hf
    have haU : a ∉ U := hs ▸ e'.2
    have hbU : b' ∉ U := hfs ▸ f'.2
    refine ⟨haU, hbU, Relation.TransGen.single ⟨e', heT, ?_, ?_⟩⟩
    · simp [contractSubsetGraph, hs]
    · simp [contractSubsetGraph, ht, hbU]
  | @tail x y _ hxy ih =>
    intro hb
    rcases hxy with ⟨e, he, hs, ht⟩
    obtain ⟨e', heT, rfl⟩ := hFT e he
    have hxmem : ∃ f ∈ F, G.src f = x := ⟨e'.1, he, hs⟩
    obtain ⟨haU, hxU, hax⟩ := ih hxmem
    obtain ⟨f, hf, hfs⟩ := hb
    obtain ⟨f', _, rfl⟩ := hFT f hf
    have hyU : y ∉ U := hfs ▸ f'.2
    refine ⟨haU, hyU, hax.tail ⟨e', heT, ?_, ?_⟩⟩
    · simp [contractSubsetGraph, hs]
    · simp [contractSubsetGraph, ht, hyU]

/-- **Chaiken–Kleitman Subset-Rooted Directed Matrix-Tree Theorem**: for any finite directed
multigraph `G`, edge weights `w : E → R` over a commutative ring `R`, and vertex subset
`U : Finset V`, the determinant of the principal submatrix of `G.outLaplacianMatrix w` obtained
by deleting rows and columns in `U` equals `G.subsetInForestWeightSum w U`. -/
theorem det_submatrix_outLaplacianMatrix_eq_subsetInForestWeightSum [Fintype V] [Fintype E]
    [DecidableEq V] [CommRing R] (G : DirectedMultigraph V E) (w : E → R) (U : Finset V) :
    ((G.outLaplacianMatrix w).submatrix (Subtype.val : {v : V // v ∉ U} → V)
      (Subtype.val : {v : V // v ∉ U} → V)).det = G.subsetInForestWeightSum w U := by
  classical
  let G' := contractSubsetGraph G U
  let w' : {e : E // G.src e ∉ U} → R := fun e ↦ w e.1
  let eEquiv := complEquivNeNone U
  have hmat : (G.outLaplacianMatrix w).submatrix (Subtype.val : {v : V // v ∉ U} → V)
      (Subtype.val : {v : V // v ∉ U} → V) =
      ((G'.outLaplacianMatrix w').submatrix
        (Subtype.val : {z : Option {v : V // v ∉ U} // z ≠ none} → Option {v : V // v ∉ U})
        (Subtype.val : {z : Option {v : V // v ∉ U} // z ≠ none} → Option {v : V // v ∉ U})
      ).submatrix eEquiv eEquiv := by
    ext u v
    exact (outLaplacianMatrix_contractSubsetGraph_some G w U u v).symm
  rw [hmat, Matrix.det_submatrix_equiv_self eEquiv,
    det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum G' w' none,
    arborescenceWeightSum_def, subsetInForestWeightSum_def]
  refine Finset.sum_bij (fun T _ ↦ T.image Subtype.val) (fun T hT ↦ ?_)
    (fun T₁ _ T₂ _ h ↦ ?_) (fun F hF ↦ ?_) (fun T _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    have hnc := (G'.isInArborescence_iff_no_cycle none T).mp hT
    have hFor : G.IsInForest (T.image Subtype.val) := by
      rw [G.isInForest_def]
      refine ⟨fun v e₁ he₁ e₂ he₂ hs₁ hs₂ ↦ ?_, fun v hcyc ↦ ?_⟩
      · obtain ⟨e₁', he₁T, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨e₂', he₂T, rfl⟩ := Finset.mem_image.mp he₂
        have hvU : v ∉ U := hs₁ ▸ e₁'.2
        obtain ⟨_, -, huniq⟩ := hnc.2.1 (some ⟨v, hvU⟩) (Option.some_ne_none _)
        have heq := (huniq e₁' ⟨he₁T, by simp [G', contractSubsetGraph, hs₁]⟩).trans
          (huniq e₂' ⟨he₂T, by simp [G', contractSubsetGraph, hs₂]⟩).symm
        exact congrArg Subtype.val heq
      · obtain ⟨_, ⟨e, he, hs, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hcyc
        obtain ⟨_, hvU, hcyc'⟩ := contractSubsetGraph_transGen
          (fun _ hmem ↦ Finset.mem_image.mp hmem) hcyc ⟨e, he, hs⟩
        exact hnc.2.2 (some ⟨v, hvU⟩) hcyc'
    refine ⟨hFor, ?_⟩
    ext r
    simp only [mem_inForestRoots, isInForestRoot_def, Finset.mem_image]
    constructor
    · intro hr
      by_contra hrU
      obtain ⟨e', he'T, hs'⟩ := (hnc.2.1 (some ⟨r, hrU⟩) (Option.some_ne_none _)).exists
      simp only [G', contractSubsetGraph, Option.some.injEq, Subtype.ext_iff] at hs'
      exact hr e'.1 ⟨e', he'T, rfl⟩ hs'
    · rintro hrU e ⟨e', _, heq⟩ hs
      subst heq
      exact e'.2 (hs ▸ hrU)
  · exact Finset.image_injective Subtype.val_injective h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    obtain ⟨hFor, hroots⟩ := hF
    let T : Finset {e : E // G.src e ∉ U} := Finset.univ.filter fun e ↦ e.1 ∈ F
    have hTimg : T.image Subtype.val = F := by
      ext e
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, exists_and_right, exists_eq_right]
      refine ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨fun hsU ↦ ?_, he⟩⟩
      have hroot : G.IsInForestRoot F (G.src e) :=
        (G.mem_inForestRoots F (G.src e)).mp (hroots ▸ hsU)
      exact (G.isInForestRoot_def F (G.src e)).mp hroot e he rfl
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hTimg⟩
    rw [G'.isInArborescence_iff_no_cycle none T]
    have hForUnp := (G.isInForest_def F).mp hFor
    refine ⟨fun e _ h ↦ Option.some_ne_none _ h, fun z hz ↦ ?_, fun z hcyc ↦ ?_⟩
    · cases z with
      | none => exact absurd rfl hz
      | some v =>
        have hnot : ¬ G.IsInForestRoot F v.1 := by
          rw [← G.mem_inForestRoots, hroots]
          exact v.2
        rw [isInForestRoot_def] at hnot
        push Not at hnot
        obtain ⟨e, heF, hs⟩ := hnot
        refine ⟨⟨e, hs ▸ v.2⟩, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heF⟩,
          by simp [G', contractSubsetGraph, hs]⟩, fun e' ⟨he'T, hs'⟩ ↦ ?_⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at he'T
        simp only [G', contractSubsetGraph, Option.some.injEq, Subtype.ext_iff] at hs'
        exact Subtype.ext (hForUnp.1 v.1 e'.1 he'T e heF hs' hs)
    · cases z with
      | none =>
        obtain ⟨w, ⟨e, _, hs, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hcyc
        exact Option.some_ne_none _ hs
      | some v =>
        have hcycG : Relation.TransGen
            (fun x y ↦ ∃ e ∈ F, G.src e = x ∧ G.tgt e = y) v.1 v.1 := by
          have hmap : ∀ {a b : Option {v : V // v ∉ U}},
              Relation.TransGen (fun x y ↦ ∃ e ∈ T, G'.src e = x ∧ G'.tgt e = y) a b →
              ∀ a' b', a = some a' → b = some b' →
              Relation.TransGen (fun x y ↦ ∃ e ∈ F, G.src e = x ∧ G.tgt e = y) a'.1 b'.1 := by
            intro a b hab
            induction hab with
            | single hstep =>
              intro a' b' ha hb
              rcases hstep with ⟨e, heT, hs, ht⟩
              rw [ha] at hs
              rw [hb] at ht
              simp only [G', contractSubsetGraph, Option.some.injEq, Subtype.ext_iff] at hs
              by_cases hte : G.tgt e.1 ∈ U
              · simp [G', contractSubsetGraph, hte] at ht
              · simp only [G', contractSubsetGraph, hte, ↓reduceDIte, Option.some.injEq,
                  Subtype.ext_iff] at ht
                exact Relation.TransGen.single
                  ⟨e.1, (Finset.mem_filter.mp heT).2, hs, ht⟩
            | @tail y c _ hyc ih =>
              intro a' b' ha hc
              cases y with
              | none =>
                rcases hyc with ⟨e, _, hs, -⟩
                exact absurd hs (Option.some_ne_none _)
              | some y' =>
                rcases hyc with ⟨e, heT, hs, ht⟩
                rw [hc] at ht
                simp only [G', contractSubsetGraph, Option.some.injEq, Subtype.ext_iff] at hs
                by_cases hte : G.tgt e.1 ∈ U
                · simp [G', contractSubsetGraph, hte] at ht
                · simp only [G', contractSubsetGraph, hte, ↓reduceDIte, Option.some.injEq,
                    Subtype.ext_iff] at ht
                  exact (ih a' y' ha rfl).tail
                    ⟨e.1, (Finset.mem_filter.mp heT).2, hs, ht⟩
          exact hmap hcyc v v rfl rfl
        exact hForUnp.2 v.1 hcycG
  · exact (Finset.prod_image (fun e₁ _ e₂ _ h ↦ Subtype.val_injective h)).symm

end SubsetMatrixTree

section Witness

/-- Concrete `Fin 3` witness on the directed path-plus-loop graph (`0 → 1`, `1 → 2`, `2 → 2`):
verifies `subsetInForestWeightSum` for `U = {0, 2}`, `U = {2}`, and `U = ∅`, and checks the
deleted-minor determinant identity at `U = {0, 2}`. -/
theorem witness_subsetInForestWeightSum_fin_three (R : Type*) [CommRing R] (w : Fin 3 → R) :
    let G : DirectedMultigraph (Fin 3) (Fin 3) := ⟨![0, 1, 2], ![1, 2, 2]⟩
    G.subsetInForestWeightSum w {0, 2} = w 1 ∧
      G.subsetInForestWeightSum w {2} = w 0 * w 1 ∧
      G.subsetInForestWeightSum w ∅ = 0 ∧
      ((G.outLaplacianMatrix w).submatrix
        (Subtype.val : {v : Fin 3 // v ∉ ({0, 2} : Finset _)} → _)
        (Subtype.val : {v : Fin 3 // v ∉ ({0, 2} : Finset _)} → _)).det = w 1 := by
  intro G
  have hf1 : G.IsInForest ({1} : Finset (Fin 3)) := by
    rw [G.isInForest_def]
    refine ⟨fun v e₁ he₁ e₂ he₂ _ _ ↦ by
        rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂],
      fun v hcyc ↦ ?_⟩
    obtain ⟨w', ⟨e, he, hs, ht⟩, hrest⟩ := Relation.TransGen.head'_iff.mp hcyc
    rw [Finset.mem_singleton.mp he] at hs ht
    have hv1 : v = 1 := hs.symm
    have hw2 : w' = 2 := ht.symm
    subst hv1 hw2
    rcases Relation.ReflTransGen.cases_head hrest with heq | ⟨_, ⟨e', he', hs', _⟩, _⟩
    · exact absurd heq (by decide)
    · rw [Finset.mem_singleton.mp he'] at hs'
      exact absurd hs' (by decide)
  have hroots1 : G.inForestRoots ({1} : Finset (Fin 3)) = {0, 2} := by
    ext v; fin_cases v <;> simp [G, isInForestRoot_def]
  have hf01 : G.IsInForest ({0, 1} : Finset (Fin 3)) := by
    rw [G.isInForest_def]
    refine ⟨fun v e₁ he₁ e₂ he₂ hs₁ hs₂ ↦ ?_, fun v hcyc ↦ ?_⟩
    · rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp he₂ with rfl | h2
      · rfl
      · rw [Finset.mem_singleton.mp h2] at hs₂
        simp [G] at hs₁ hs₂
        exact absurd (hs₁.trans hs₂.symm) (by decide)
      · rw [Finset.mem_singleton.mp h1] at hs₁
        simp [G] at hs₁ hs₂
        exact absurd (hs₁.trans hs₂.symm) (by decide)
      · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
    · have hmono : ∀ a b, Relation.TransGen
          (fun x y ↦ ∃ e ∈ ({0, 1} : Finset (Fin 3)), G.src e = x ∧ G.tgt e = y) a b →
          (a : ℕ) < (b : ℕ) := by
        intro a b hab
        induction hab with
        | single h =>
          rcases h with ⟨e, he, hs, ht⟩
          rcases Finset.mem_insert.mp he with rfl | he1
          · subst hs ht; decide
          · rw [Finset.mem_singleton.mp he1] at hs ht; subst hs ht; decide
        | tail _ h ih =>
          rcases h with ⟨e, he, hs, ht⟩
          rcases Finset.mem_insert.mp he with rfl | he1
          · subst hs ht
            have : ((G.src 0 : Fin 3) : ℕ) < (G.tgt 0 : ℕ) := by decide
            omega
          · rw [Finset.mem_singleton.mp he1] at hs ht
            subst hs ht
            have : ((G.src 1 : Fin 3) : ℕ) < (G.tgt 1 : ℕ) := by decide
            omega
      exact Nat.lt_irrefl _ (hmono v v hcyc)
  have hroots01 : G.inForestRoots ({0, 1} : Finset (Fin 3)) = {2} := by
    ext v; fin_cases v <;> simp [G, isInForestRoot_def]
  have hw02 : G.subsetInForestWeightSum w {0, 2} = w 1 := by
    classical
    rw [subsetInForestWeightSum_def]
    have hfilt :
        @Finset.filter _ (fun F : Finset (Fin 3) ↦ G.IsInForest F ∧ G.inForestRoots F = {0, 2})
          (Classical.decPred _) Finset.univ = {({1} : Finset (Fin 3))} := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨_, hr⟩ ↦ ?_, fun h ↦ h ▸ ⟨hf1, hroots1⟩⟩
      ext e; fin_cases e
      · refine iff_of_false (fun h0 ↦ ?_) (by decide)
        have : (0 : Fin 3) ∉ G.inForestRoots F := by
          rw [mem_inForestRoots, isInForestRoot_def]; push Not; exact ⟨0, h0, rfl⟩
        rw [hr] at this; exact this (by decide)
      · refine iff_of_true ?_ (by decide)
        by_contra h1
        have : (1 : Fin 3) ∈ G.inForestRoots F := by
          rw [mem_inForestRoots, isInForestRoot_def]
          intro e he hs; fin_cases e
          · simp [G] at hs
          · exact h1 he
          · simp [G] at hs
        rw [hr] at this; exact absurd this (by decide)
      · refine iff_of_false (fun h2 ↦ ?_) (by decide)
        have : (2 : Fin 3) ∉ G.inForestRoots F := by
          rw [mem_inForestRoots, isInForestRoot_def]; push Not; exact ⟨2, h2, rfl⟩
        rw [hr] at this; exact this (by decide)
    rw [hfilt, Finset.sum_singleton, Finset.prod_singleton]
  have hw2 : G.subsetInForestWeightSum w {2} = w 0 * w 1 := by
    classical
    rw [subsetInForestWeightSum_def]
    have hfilt :
        @Finset.filter _ (fun F : Finset (Fin 3) ↦ G.IsInForest F ∧ G.inForestRoots F = {2})
          (Classical.decPred _) Finset.univ = {({0, 1} : Finset (Fin 3))} := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨_, hr⟩ ↦ ?_, fun h ↦ h ▸ ⟨hf01, hroots01⟩⟩
      ext e; fin_cases e
      · refine iff_of_true ?_ (by decide)
        by_contra h0
        have : (0 : Fin 3) ∈ G.inForestRoots F := by
          rw [mem_inForestRoots, isInForestRoot_def]
          intro e he hs; fin_cases e
          · exact h0 he
          · simp [G] at hs
          · simp [G] at hs
        rw [hr] at this; exact absurd this (by decide)
      · refine iff_of_true ?_ (by decide)
        by_contra h1
        have : (1 : Fin 3) ∈ G.inForestRoots F := by
          rw [mem_inForestRoots, isInForestRoot_def]
          intro e he hs; fin_cases e
          · simp [G] at hs
          · exact h1 he
          · simp [G] at hs
        rw [hr] at this; exact absurd this (by decide)
      · refine iff_of_false (fun h2 ↦ ?_) (by decide)
        have : (2 : Fin 3) ∉ G.inForestRoots F := by
          rw [mem_inForestRoots, isInForestRoot_def]; push Not; exact ⟨2, h2, rfl⟩
        rw [hr] at this; exact this (by decide)
    rw [hfilt, Finset.sum_singleton, Finset.prod_pair (by decide)]
  exact ⟨hw02, hw2, G.subsetInForestWeightSum_empty w,
    (G.det_submatrix_outLaplacianMatrix_eq_subsetInForestWeightSum w {0, 2}).trans hw02⟩

end Witness

end DirectedMultigraph
