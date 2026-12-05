/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.TrigraphTwinWidth

/-!
# Structural Laws of Twin-Width, Twins, Sums, Joins, and Cographs

This module develops structural and hereditary laws of `SimpleGraph.HasTwinWidthLe` and
`SimpleGraph.twinWidth` on `SimpleGraph` and `Trigraph`, culminating in the cograph
characterization of twin-width `0`.

## Main definitions

* `SimpleGraph.contractIsoInduceOfNeighborSetEq`: canonical trigraph isomorphism
  `G.toTrigraph.contract hne.symm ≃ₜ (G.induce ({u}ᶜ : Set V)).toTrigraph` for a false-twin pair
  `u ≠ v` with `G.neighborSet u = G.neighborSet v`.

## Main results

* `SimpleGraph.hasTwinWidthLe_compl_iff`, `SimpleGraph.twinWidth_compl`: complementation invariance
  of `HasTwinWidthLe` and `twinWidth`.
* `SimpleGraph.isRedDegBounded_quotientTrigraph_tracePartition`,
  `SimpleGraph.Embedding.hasTwinWidthLe`, `SimpleGraph.Embedding.twinWidth_le`: trace-partition
  quotient red-degree monotonicity and induced-embedding pullback bounds (with `[Finite W]` for
  `Embedding.twinWidth_le`).
* `SimpleGraph.hasTwinWidthLe_induce_compl_singleton_iff_of_neighborSet_eq`,
  `SimpleGraph.twinWidth_eq_induce_compl_singleton_of_neighborSet_eq`,
  `SimpleGraph.hasTwinWidthLe_induce_compl_singleton_iff_of_adj_of_sdiff_eq`,
  `SimpleGraph.twinWidth_eq_induce_compl_singleton_of_adj_of_sdiff_eq`,
  `SimpleGraph.hasTwinWidthLe_iff_induce_of_forall_notMem_exists_falseTwin`,
  `SimpleGraph.twinWidth_induce_eq_of_forall_notMem_exists_falseTwin`: false-twin, true-twin, and
  (on finite vertex types) batch false-twin deletion invariance.
* `SimpleGraph.hasTwinWidthLe_sum_iff`, `SimpleGraph.hasTwinWidthLe_join_iff`,
  `SimpleGraph.twinWidth_sum`, `SimpleGraph.twinWidth_join`: disjoint-sum and complete-join
  twin-width characterizations (with finite vertex types for the `twinWidth` formulas).
* `SimpleGraph.IsCotree.hasTwinWidthLe_zero`, `SimpleGraph.HasTwinWidthLe.isCograph`,
  `SimpleGraph.hasTwinWidthLe_zero_iff_isCotree`, `SimpleGraph.hasTwinWidthLe_zero_iff_isCograph`,
  `SimpleGraph.twinWidth_eq_zero_iff_isCograph`,
  `SimpleGraph.twinWidth_eq_zero_of_natCard_le_three`, `SimpleGraph.twinWidth_cycleGraph_four`,
  `SimpleGraph.twinWidth_cycleGraph_five_ne_zero`: cotree and (for finite graphs) cograph
  characterizations of twin-width `0`, with concrete evaluations on finite graphs of order `≤ 3`,
  `cycleGraph 4`, and `cycleGraph 5`.

## References

* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, *Twin-width I: tractable FO model
  checking*, 2020 IEEE 61st Annual Symposium on Foundations of Computer Science (FOCS), IEEE,
  2020, pp. 601–612, `doi:10.1109/focs46700.2020.00062`.
* É. Bonnet, E. J. Kim, A. Reinald, S. Thomassé, and R. Watrigant, *Twin-width and polynomial
  kernels*, Algorithmica **84** (2022), no. 11, 3300–3337, `doi:10.1007/s00453-022-00965-5`.
* D. G. Corneil, H. Lerchs, and L. Stewart Burlingham, *Complement reducible graphs*, Discrete
  Applied Mathematics **3** (1981), no. 3, 163–174, `doi:10.1016/0166-218x(81)90013-5`.
* A. Brandstädt, V. B. Le, and J. P. Spinrad, *Graph Classes: A Survey*, SIAM Monographs on
  Discrete Mathematics and Applications, Society for Industrial and Applied Mathematics, 1999,
  `doi:10.1137/1.9780898719796`.

## Tags

twin-width, cograph, cotree, false twin, true twin, simple graph, trigraph
-/

public section

universe u v

namespace SimpleGraph

open scoped Trigraph

/-! ### 1. Complementation and induced embeddings -/
section ComplAndEmbedding

variable {V : Type u} {W : Type v}

/-- A simple graph's complement has twin-width at most `d` if and only if `G` does. -/
@[simp] theorem hasTwinWidthLe_compl_iff {G : SimpleGraph V} {d : ℕ} :
    Gᶜ.HasTwinWidthLe d ↔ G.HasTwinWidthLe d := by
  simp only [hasTwinWidthLe_iff_isEmpty_or_hasTrigraphTwwLe, hasTrigraphTwwLe_compl_iff]

/-- Complementation invariance of twin-width: `Gᶜ.twinWidth = G.twinWidth`. -/
@[simp] theorem twinWidth_compl (G : SimpleGraph V) : Gᶜ.twinWidth = G.twinWidth := by
  rw [twinWidth_def, twinWidth_def]; simp_rw [hasTwinWidthLe_compl_iff]

/-- Trace restriction of `parts` to `S : Set V` does not increase quotient red degree. -/
theorem isRedDegBounded_quotientTrigraph_tracePartition {G : SimpleGraph V} {parts : Set (Set V)}
    (S : Set V) {d : ℕ} (hred : (G.quotientTrigraph parts).IsRedDegBounded d) :
    ((G.induce S).quotientTrigraph (Trigraph.tracePartition S parts)).IsRedDegBounded d := by
  classical
  have hmem : ∀ R : Trigraph.tracePartition S parts, ∃ A ∈ parts, R.1 = Subtype.val ⁻¹' A :=
    fun R ↦ (Trigraph.mem_tracePartition_iff.mp R.2).2
  let lift : Trigraph.tracePartition S parts → parts := fun R ↦
    ⟨(hmem R).choose, (hmem R).choose_spec.1⟩
  have hlift_spec : ∀ R : Trigraph.tracePartition S parts,
      R.1 = Subtype.val ⁻¹' (lift R).1 := fun R ↦ (hmem R).choose_spec.2
  have hlift_inj : Function.Injective lift := fun R₁ R₂ h ↦
    Subtype.ext ((hlift_spec R₁).trans (by rw [h, ← hlift_spec R₂]))
  intro Q
  let P₀ := lift Q
  have hsub : lift '' ((G.induce S).quotientTrigraph
        (Trigraph.tracePartition S parts)).redNeighborSet Q ⊆
      (G.quotientTrigraph parts).redNeighborSet P₀ := by
    rintro _ ⟨R, hQR, rfl⟩
    rw [Trigraph.mem_redNeighborSet, quotientTrigraph_red_iff] at hQR ⊢
    obtain ⟨hne, ⟨x, hxQ, y, hyR, hadj⟩, ⟨x', hxQ', y', hyR', hnadj⟩⟩ := hQR
    rw [hlift_spec Q] at hxQ hxQ'; rw [hlift_spec R] at hyR hyR'
    exact ⟨hlift_inj.ne hne, ⟨x.1, hxQ, y.1, hyR, hadj⟩, ⟨x'.1, hxQ', y'.1, hyR', hnadj⟩⟩
  refine ⟨(Set.finite_image_iff hlift_inj.injOn).mp ((hred P₀).1.subset hsub), ?_⟩
  rw [← Set.ncard_image_of_injective _ hlift_inj]
  exact (Set.ncard_le_ncard hsub (hred P₀).1).trans (hred P₀).2

/-- Pulling back along an induced graph embedding `f : G ↪g H` preserves `HasTwinWidthLe d`. -/
theorem Embedding.hasTwinWidthLe {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {d : ℕ}
    (h : H.HasTwinWidthLe d) : G.HasTwinWidthLe d :=
  (f.isoInduceRange.hasTwinWidthLe_iff d).mpr (h.induce (Set.range f))

/-- Any induced graph embedding `f : G ↪g H` into a finite graph `H` satisfies
`G.twinWidth ≤ H.twinWidth`. -/
theorem Embedding.twinWidth_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.twinWidth ≤ H.twinWidth := by
  have : Finite V := Finite.of_injective f f.injective
  exact twinWidth_le_iff_of_finite.mpr (f.hasTwinWidthLe H.hasTwinWidthLe_twinWidth)

end ComplAndEmbedding

/-! ### 2. False twins, true twins, and batch false-twin extension -/
section Twins

variable {V : Type u}

/-- Contracting distinct vertices `u ≠ v` with identical open neighborhoods
`G.neighborSet u = G.neighborSet v` in `G.toTrigraph` yields a red-free trigraph canonically
isomorphic to `(G.induce {u}ᶜ).toTrigraph` (`v ↦ v`, `x ↦ x`). -/
@[expose] def contractIsoInduceOfNeighborSetEq {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnb : G.neighborSet u = G.neighborSet v) :
    G.toTrigraph.contract hne.symm ≃ₜ (G.induce ({u}ᶜ : Set V)).toTrigraph := by
  have hadj_uv : ∀ x : V, G.Adj u x ↔ G.Adj v x := fun x ↦ by
    simpa only [mem_neighborSet] using Set.ext_iff.mp hnb x
  let e : {x : V // x ≠ u} ≃ ({u}ᶜ : Set V) :=
    Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff.symm
  refine ⟨e, fun {a b} ↦ ?_, fun {a b} ↦ ?_⟩
  · by_cases ha : a.1 = v <;> by_cases hb : b.1 = v
    · have hab : a = b := Subtype.ext (ha.trans hb.symm); subst hab; simp
    · rw [Trigraph.contract_adj_left hne.symm ha hb]
      simp only [e, Equiv.subtypeEquivRight_apply_coe, toTrigraph_adj,
        induce_adj, ha, hadj_uv b.1, and_self]
    · rw [Trigraph.contract_adj_right hne.symm ha hb]
      simp only [e, Equiv.subtypeEquivRight_apply_coe, toTrigraph_adj,
        induce_adj, hb, hadj_uv a.1, and_self, adj_comm]
    · rw [Trigraph.contract_adj_other hne.symm ha hb]; rfl
  · by_cases ha : a.1 = v <;> by_cases hb : b.1 = v
    · have hab : a = b := Subtype.ext (ha.trans hb.symm); subst hab; simp
    · rw [Trigraph.contract_red_left hne.symm ha hb]
      simp only [toTrigraph_red, Trigraph.union_iff, toTrigraph_adj, or_false, hadj_uv b.1]; tauto
    · rw [Trigraph.contract_red_right hne.symm ha hb]
      simp only [toTrigraph_red, Trigraph.union_iff, toTrigraph_adj, or_false, hadj_uv a.1]; tauto
    · rw [Trigraph.contract_red_other hne.symm ha hb]; simp

/-- Deleting one vertex of a false-twin pair (`u ≠ v` with `G.neighborSet u = G.neighborSet v`)
preserves and reflects `HasTwinWidthLe d`. -/
theorem hasTwinWidthLe_induce_compl_singleton_iff_of_neighborSet_eq {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnb : G.neighborSet u = G.neighborSet v) {d : ℕ} :
    G.HasTwinWidthLe d ↔ (G.induce {u}ᶜ).HasTwinWidthLe d := by
  have : Nonempty V := ⟨u⟩
  have : Nonempty ↥({u}ᶜ : Set V) := ⟨⟨v, hne.symm⟩⟩
  refine ⟨fun hG ↦ hG.induce {u}ᶜ, fun hind ↦ ?_⟩
  rw [hasTwinWidthLe_iff_hasTrigraphTwwLe] at hind ⊢
  exact .step (Trigraph.isRedDegBounded_toTrigraph G d) hne.symm
    ((contractIsoInduceOfNeighborSetEq hne hnb).hasContractionSeq_iff.mpr hind)

/-- Deleting one vertex of a false-twin pair (`u ≠ v` with `G.neighborSet u = G.neighborSet v`)
preserves `SimpleGraph.twinWidth`. -/
theorem twinWidth_eq_induce_compl_singleton_of_neighborSet_eq {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnb : G.neighborSet u = G.neighborSet v) :
    G.twinWidth = (G.induce {u}ᶜ).twinWidth := by
  rw [twinWidth_def, twinWidth_def]
  simp_rw [hasTwinWidthLe_induce_compl_singleton_iff_of_neighborSet_eq hne hnb]

private lemma compl_neighborSet_eq_of_adj_of_sdiff_eq {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (hnb : G.neighborSet u \ {v} = G.neighborSet v \ {u}) :
    Gᶜ.neighborSet u = Gᶜ.neighborSet v := by
  simp only [Set.ext_iff, Set.mem_sdiff, Set.mem_singleton_iff, mem_neighborSet] at hnb
  ext w; simp only [mem_neighborSet, compl_adj]
  by_cases hwu : w = u
  · subst hwu; exact iff_of_false (fun hc ↦ hc.1 rfl) (fun hc ↦ hc.2 hadj.symm)
  · by_cases hwv : w = v
    · subst hwv; exact iff_of_false (fun hc ↦ hc.2 hadj) (fun hc ↦ hc.1 rfl)
    · exact ⟨fun ⟨_, hn⟩ ↦ ⟨Ne.symm hwv, fun hv ↦ hn ((hnb w).mpr ⟨hv, hwu⟩).1⟩,
        fun ⟨_, hn⟩ ↦ ⟨Ne.symm hwu, fun hu ↦ hn ((hnb w).mp ⟨hu, hwv⟩).1⟩⟩

/-- Deleting one vertex of a true-twin pair (`u ≠ v`, `G.Adj u v`, and
`G.neighborSet u \ {v} = G.neighborSet v \ {u}`) preserves and reflects `HasTwinWidthLe d`. -/
theorem hasTwinWidthLe_induce_compl_singleton_iff_of_adj_of_sdiff_eq {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hadj : G.Adj u v) (hnb : G.neighborSet u \ {v} = G.neighborSet v \ {u})
    {d : ℕ} : G.HasTwinWidthLe d ↔ (G.induce {u}ᶜ).HasTwinWidthLe d := by
  have hc := compl_neighborSet_eq_of_adj_of_sdiff_eq hadj hnb
  have hiso : Gᶜ.induce ({u}ᶜ : Set V) ≃g (G.induce ({u}ᶜ : Set V))ᶜ :=
    ⟨Equiv.refl _, fun {x y} ↦ by simp [compl_adj, Subtype.ext_iff]⟩
  rw [← hasTwinWidthLe_compl_iff,
    hasTwinWidthLe_induce_compl_singleton_iff_of_neighborSet_eq hne hc, hiso.hasTwinWidthLe_iff d,
    hasTwinWidthLe_compl_iff]

/-- Deleting one vertex of a true-twin pair (`u ≠ v`, `G.Adj u v`, and
`G.neighborSet u \ {v} = G.neighborSet v \ {u}`) preserves `SimpleGraph.twinWidth`. -/
theorem twinWidth_eq_induce_compl_singleton_of_adj_of_sdiff_eq {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hadj : G.Adj u v) (hnb : G.neighborSet u \ {v} = G.neighborSet v \ {u}) :
    G.twinWidth = (G.induce {u}ᶜ).twinWidth := by
  rw [twinWidth_def, twinWidth_def]
  simp_rw [hasTwinWidthLe_induce_compl_singleton_iff_of_adj_of_sdiff_eq hne hadj hnb]

private lemma hasTwinWidthLe_iff_induce_of_falseTwin_aux {d : ℕ} :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (S : Set V),
      Sᶜ.ncard = n →
      (∀ x ∉ S, ∃ y ∈ S, ¬ G.Adj x y ∧ G.neighborSet x = G.neighborSet y) →
      (G.HasTwinWidthLe d ↔ (G.induce S).HasTwinWidthLe d)
  | 0, V, _, G, S, hn, _ => by
    have hS : S = Set.univ := Set.compl_empty_iff.mp ((Set.ncard_eq_zero (Set.toFinite Sᶜ)).mp hn)
    subst hS
    let isoUniv : G.induce (Set.univ : Set V) ≃g G := ⟨Equiv.Set.univ V, Iff.rfl⟩
    exact isoUniv.symm.hasTwinWidthLe_iff d
  | n + 1, V, _, G, S, hn, htwin => by
    obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite Sᶜ)).mp (by omega)
    obtain ⟨y, hyS, _, hnb_xy⟩ := htwin x hx
    have hne_xy : x ≠ y := fun h ↦ hx (h ▸ hyS)
    let G' := G.induce ({x}ᶜ : Set V)
    let S' : Set ({x}ᶜ : Set V) := {z | z.1 ∈ S}
    have himg : Subtype.val '' (S'ᶜ : Set ({x}ᶜ : Set V)) = Sᶜ \ {x} := by
      ext w
      exact ⟨fun ⟨z, hz, hw⟩ ↦ ⟨hw ▸ hz, hw ▸ z.2⟩, fun ⟨hwS, hwx⟩ ↦ ⟨⟨w, hwx⟩, hwS, rfl⟩⟩
    have hn' : S'ᶜ.ncard = n := by
      have hcard_img :=
        Set.ncard_image_of_injective (S'ᶜ : Set ({x}ᶜ : Set V)) Subtype.coe_injective
      have hsdiff := Set.ncard_sdiff_singleton_add_one hx (Set.toFinite Sᶜ)
      rw [himg] at hcard_img; omega
    have htwin' : ∀ z ∉ S', ∃ w ∈ S', ¬ G'.Adj z w ∧ G'.neighborSet z = G'.neighborSet w := by
      intro z hz
      obtain ⟨w, hwS, hnadj_zw, hnb_zw⟩ := htwin z.1 hz
      refine ⟨⟨w, fun h ↦ hx (h ▸ hwS)⟩, hwS, hnadj_zw, ?_⟩
      ext u; simpa [G', mem_neighborSet] using Set.ext_iff.mp hnb_zw u.1
    let isoS : G'.induce S' ≃g G.induce S :=
      { toFun := fun a ↦ ⟨a.1.1, a.2⟩
        invFun := fun b ↦ ⟨⟨b.1, fun h ↦ hx (h ▸ b.2)⟩, b.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (hasTwinWidthLe_induce_compl_singleton_iff_of_neighborSet_eq hne_xy hnb_xy).trans
      ((hasTwinWidthLe_iff_induce_of_falseTwin_aux n G' S' hn' htwin').trans
        (isoS.hasTwinWidthLe_iff d))

/-- Batch false-twin extension for `HasTwinWidthLe`: on a finite vertex type `V`, if every vertex
`x ∉ S` is non-adjacent to and shares its neighborhood with some vertex `y ∈ S`, then
`G.HasTwinWidthLe d ↔ (G.induce S).HasTwinWidthLe d`. -/
theorem hasTwinWidthLe_iff_induce_of_forall_notMem_exists_falseTwin [Finite V]
    {G : SimpleGraph V} {S : Set V} {d : ℕ}
    (htwin : ∀ x ∉ S, ∃ y ∈ S, ¬ G.Adj x y ∧ G.neighborSet x = G.neighborSet y) :
    G.HasTwinWidthLe d ↔ (G.induce S).HasTwinWidthLe d :=
  hasTwinWidthLe_iff_induce_of_falseTwin_aux Sᶜ.ncard G S rfl htwin

/-- Batch false-twin extension for `twinWidth`: on a finite vertex type `V`, if every vertex
`x ∉ S` is non-adjacent to and shares its neighborhood with some vertex `y ∈ S`, then
`G.twinWidth = (G.induce S).twinWidth`. -/
theorem twinWidth_induce_eq_of_forall_notMem_exists_falseTwin [Finite V]
    {G : SimpleGraph V} {S : Set V}
    (htwin : ∀ x ∉ S, ∃ y ∈ S, ¬ G.Adj x y ∧ G.neighborSet x = G.neighborSet y) :
    G.twinWidth = (G.induce S).twinWidth := by
  rw [twinWidth_def, twinWidth_def]
  simp_rw [hasTwinWidthLe_iff_induce_of_forall_notMem_exists_falseTwin htwin]

end Twins

/-! ### 3. Disjoint sums and complete joins -/
section SumAndJoin

variable {V : Type u} {W : Type v}

/-- Disjoint sum characterization: `(G ⊕g H).HasTwinWidthLe d` holds if and only if
`G.HasTwinWidthLe d` and `H.HasTwinWidthLe d`. -/
@[simp] theorem hasTwinWidthLe_sum_iff {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ} :
    (G ⊕g H).HasTwinWidthLe d ↔ G.HasTwinWidthLe d ∧ H.HasTwinWidthLe d := by
  refine ⟨fun h ↦ ⟨Embedding.sumInl.hasTwinWidthLe h, Embedding.sumInr.hasTwinWidthLe h⟩,
    fun ⟨hG, hH⟩ ↦ ?_⟩
  rcases isEmpty_or_nonempty V with hEV | hNEV
  · let isoR : H ≃g G ⊕g H := ⟨(Equiv.emptySum V W).symm, sum_adj_inr⟩
    exact (isoR.hasTwinWidthLe_iff d).mp hH
  · rcases isEmpty_or_nonempty W with hEW | hNEW
    · let isoL : G ≃g G ⊕g H := ⟨(Equiv.sumEmpty V W).symm, sum_adj_inl⟩
      exact (isoL.hasTwinWidthLe_iff d).mp hG
    · rw [hasTwinWidthLe_iff_hasTrigraphTwwLe] at hG hH ⊢
      exact HasTrigraphTwwLe.sum hG hH

/-- Complete join characterization: `(G.join H).HasTwinWidthLe d` holds if and only if
`G.HasTwinWidthLe d` and `H.HasTwinWidthLe d`. -/
@[simp] theorem hasTwinWidthLe_join_iff {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ} :
    (G.join H).HasTwinWidthLe d ↔ G.HasTwinWidthLe d ∧ H.HasTwinWidthLe d := by
  rw [← hasTwinWidthLe_compl_iff, compl_join_eq_sum_compl, hasTwinWidthLe_sum_iff,
    hasTwinWidthLe_compl_iff, hasTwinWidthLe_compl_iff]

/-- Exact twin-width of a disjoint sum of finite simple graphs:
`(G ⊕g H).twinWidth = max G.twinWidth H.twinWidth`. -/
@[simp] theorem twinWidth_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).twinWidth = max G.twinWidth H.twinWidth := by
  apply le_antisymm
  · rw [twinWidth_le_iff_of_finite, hasTwinWidthLe_sum_iff]
    exact ⟨G.hasTwinWidthLe_twinWidth.mono (le_max_left _ _),
      H.hasTwinWidthLe_twinWidth.mono (le_max_right _ _)⟩
  · rw [max_le_iff, twinWidth_le_iff_of_finite, twinWidth_le_iff_of_finite,
      ← hasTwinWidthLe_sum_iff]
    exact (G ⊕g H).hasTwinWidthLe_twinWidth

/-- Exact twin-width of a complete join of finite simple graphs:
`(G.join H).twinWidth = max G.twinWidth H.twinWidth`. -/
@[simp] theorem twinWidth_join [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).twinWidth = max G.twinWidth H.twinWidth := by
  rw [← twinWidth_compl, compl_join_eq_sum_compl, twinWidth_sum, twinWidth_compl, twinWidth_compl]

end SumAndJoin

/-! ### 4. Cograph characterization of `twinWidth = 0` -/
section CographsAndZeroTwinWidth

variable {V : Type u}

/-- Every cotree-generated simple graph has twin-width at most `0`. -/
theorem IsCotree.hasTwinWidthLe_zero {G : SimpleGraph V} (h : G.IsCotree) :
    G.HasTwinWidthLe 0 := by
  induction h with
  | of_subsingleton G => exact hasTwinWidthLe_of_subsingleton G 0
  | sum _ _ ihG ihH => exact hasTwinWidthLe_sum_iff.mpr ⟨ihG, ihH⟩
  | join _ _ ihG ihH => exact hasTwinWidthLe_join_iff.mpr ⟨ihG, ihH⟩
  | of_iso e _ ih => exact (e.hasTwinWidthLe_iff 0).mp ih

/-- Every simple graph admitting a contraction `0`-sequence is a cograph (`P₄`-free). -/
theorem HasTwinWidthLe.isCograph {G : SimpleGraph V} (h : G.HasTwinWidthLe 0) : G.IsCograph :=
  isCograph_iff.mpr ⟨fun f ↦ not_hasTwinWidthLe_zero_pathGraph_four (f.hasTwinWidthLe h)⟩

/-- Over an arbitrary vertex type `V`, `G.HasTwinWidthLe 0` holds iff `G.IsCotree`. -/
theorem hasTwinWidthLe_zero_iff_isCotree {G : SimpleGraph V} :
    G.HasTwinWidthLe 0 ↔ G.IsCotree :=
  ⟨fun h ↦ by have : Finite V := h.finite; exact h.isCograph.isCotree,
    IsCotree.hasTwinWidthLe_zero⟩

/-- On a finite vertex type `V`, `G.HasTwinWidthLe 0` holds iff `G` is a cograph (`P₄`-free). -/
theorem hasTwinWidthLe_zero_iff_isCograph [Finite V] {G : SimpleGraph V} :
    G.HasTwinWidthLe 0 ↔ G.IsCograph :=
  ⟨HasTwinWidthLe.isCograph, IsCograph.hasTwinWidthLe_zero⟩

/-- A finite simple graph has twin-width `0` if and only if it is a cograph (`P₄`-free). -/
theorem twinWidth_eq_zero_iff_isCograph [Finite V] {G : SimpleGraph V} :
    G.twinWidth = 0 ↔ G.IsCograph := by
  rw [← Nat.le_zero, twinWidth_le_iff_of_finite, hasTwinWidthLe_zero_iff_isCograph]

/-- Every simple graph on at most `3` vertices has twin-width `0`. -/
theorem twinWidth_eq_zero_of_natCard_le_three [Finite V] (G : SimpleGraph V)
    (h : Nat.card V ≤ 3) : G.twinWidth = 0 :=
  twinWidth_eq_zero_iff_isCograph.mpr (isCograph_of_ncard_le_three h)

/-- The `4`-cycle `cycleGraph 4` has twin-width `0`. -/
@[simp] theorem twinWidth_cycleGraph_four : (cycleGraph 4).twinWidth = 0 :=
  twinWidth_eq_zero_iff_isCograph.mpr isCograph_cycleGraph_four

/-- The `5`-cycle `cycleGraph 5` has strictly positive twin-width (`≠ 0`). -/
theorem twinWidth_cycleGraph_five_ne_zero : (cycleGraph 5).twinWidth ≠ 0 :=
  mt twinWidth_eq_zero_iff_isCograph.mp not_isCograph_cycleGraph_five

end CographsAndZeroTwinWidth

end SimpleGraph
