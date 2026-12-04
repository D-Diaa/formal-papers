/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Shotgun

/-!
# Shotgun Fingerprint Subgraphs and `r = 1, 2` Reconstruction

Theory of edge-identifying local subgraphs (fingerprints) for shotgun graph reconstruction at radii
`r = 1` and `r = 2`: the common-neighbor subgraph `SimpleGraph.commonNeighborGraph` and the common
distance-two subgraph `SimpleGraph.commonDistTwoGraph`, their transport under rooted ball
isomorphisms, structural exact reconstructability theorems, and the constructive reconstructors
`SimpleGraph.fingerprintReconstructOne` and `SimpleGraph.fingerprintReconstructTwo`.

## Main definitions

* `SimpleGraph.commonNeighborGraph`, `SimpleGraph.commonNeighborGraphSymm`: induced subgraph on
  common neighbors of two vertices and its coordinate-swap isomorphism.
* `SimpleGraph.commonDistTwoGraph`, `SimpleGraph.commonDistTwoGraphSymm`: induced subgraph on
  vertices at extended distance `2` from two vertices and its coordinate-swap isomorphism.
* `SimpleGraph.fingerprintReconstructOne`, `SimpleGraph.fingerprintReconstructTwo`: constructive
  `r = 1` and `r = 2` fingerprint graph reconstructors from rooted `r`-ball data.

## Main results

* `SimpleGraph.RootedBallIso.commonNeighborGraph_iso`,
  `SimpleGraph.RootedBallIso.commonDistTwoGraph_iso`: rooted `1`-ball and `2`-ball isomorphisms
  transport the corresponding edge fingerprint subgraphs.
* `SimpleGraph.isExactShotgunReconstructable_one_of_commonNeighborGraph_unique`,
  `SimpleGraph.isExactShotgunReconstructable_two_of_commonDistTwoGraph_unique`: locally finite
  graphs whose `r = 1` or `r = 2` edge fingerprints uniquely identify edges are exactly shotgun
  `r`-reconstructable.
* `SimpleGraph.fingerprintReconstructOne_eq_of_forall_isIso`,
  `SimpleGraph.fingerprintReconstructTwo_eq_of_forall_isIso`: correctness of the constructive
  `r = 1` and `r = 2` fingerprint reconstructors on finite graphs under edge-fingerprint
  uniqueness.

## References

* Elchanan Mossel and Nathan Ross (2019), *Shotgun assembly of labeled graphs*.
* `PaperLib.Combinatorics.SimpleGraph.Shotgun`: rooted ball isomorphisms and general shotgun
  reconstruction foundations.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph (FiniteGraph RootedGraph RootedIso)

section Fingerprints

variable {V W : Type*}

/-- The subgraph of `G` induced on the common neighbors of `u` and `v`. -/
@[expose] def commonNeighborGraph (G : SimpleGraph V) (u v : V) :
    SimpleGraph {w : V // G.Adj u w ∧ G.Adj v w} :=
  G.induce {w : V | G.Adj u w ∧ G.Adj v w}

/-- Adjacency characterization in `SimpleGraph.commonNeighborGraph`. -/
@[simp]
lemma commonNeighborGraph_adj (G : SimpleGraph V) (u v : V)
    (a b : {w : V // G.Adj u w ∧ G.Adj v w}) :
    (G.commonNeighborGraph u v).Adj a b ↔ G.Adj a.1 b.1 :=
  Iff.rfl

/-- Symmetry isomorphism `G.commonNeighborGraph u v ≃g G.commonNeighborGraph v u`. -/
@[expose] def commonNeighborGraphSymm (G : SimpleGraph V) (u v : V) :
    G.commonNeighborGraph u v ≃g G.commonNeighborGraph v u where
  toFun w := ⟨w.1, w.2.2, w.2.1⟩
  invFun w := ⟨w.1, w.2.2, w.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The subgraph of `G` induced on the vertices at extended distance `2` from both `u` and `v`. -/
@[expose] def commonDistTwoGraph (G : SimpleGraph V) (u v : V) :
    SimpleGraph {w : V // G.edist u w = 2 ∧ G.edist v w = 2} :=
  G.induce {w : V | G.edist u w = 2 ∧ G.edist v w = 2}

/-- Adjacency characterization in `SimpleGraph.commonDistTwoGraph`. -/
@[simp]
lemma commonDistTwoGraph_adj (G : SimpleGraph V) (u v : V)
    (a b : {w : V // G.edist u w = 2 ∧ G.edist v w = 2}) :
    (G.commonDistTwoGraph u v).Adj a b ↔ G.Adj a.1 b.1 :=
  Iff.rfl

/-- Symmetry isomorphism `G.commonDistTwoGraph u v ≃g G.commonDistTwoGraph v u`. -/
@[expose] def commonDistTwoGraphSymm (G : SimpleGraph V) (u v : V) :
    G.commonDistTwoGraph u v ≃g G.commonDistTwoGraph v u where
  toFun w := ⟨w.1, w.2.2, w.2.1⟩
  invFun w := ⟨w.1, w.2.2, w.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def induceSubsetIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {S₁ : Set V} {S₂ : Set W} {P₁ : V → Prop} {P₂ : W → Prop}
    (e : G₁.induce S₁ ≃g G₂.induce S₂)
    (h₁ : ∀ {w}, P₁ w → w ∈ S₁) (h₂ : ∀ {z}, P₂ z → z ∈ S₂)
    (hfwd : ∀ {w} (hw : P₁ w), P₂ (e ⟨w, h₁ hw⟩ : W))
    (hbwd : ∀ {z} (hz : P₂ z), P₁ (e.symm ⟨z, h₂ hz⟩ : V)) :
    G₁.induce {w | P₁ w} ≃g G₂.induce {z | P₂ z} where
  toFun w := ⟨(e ⟨w.1, h₁ w.2⟩ : W), hfwd w.2⟩
  invFun z := ⟨(e.symm ⟨z.1, h₂ z.2⟩ : V), hbwd z.2⟩
  left_inv w := Subtype.ext <| by
    simpa only [Subtype.coe_eta] using congrArg Subtype.val (e.symm_apply_apply ⟨w.1, h₁ w.2⟩)
  right_inv z := Subtype.ext <| by
    simpa only [Subtype.coe_eta] using congrArg Subtype.val (e.apply_symm_apply ⟨z.1, h₂ z.2⟩)
  map_rel_iff' := fun {a b} ↦ e.map_rel_iff (a := ⟨a.1, h₁ a.2⟩) (b := ⟨b.1, h₁ b.2⟩)

/-- Any rooted `1`-ball isomorphism carries `G₁.commonNeighborGraph u₁ v₁` isomorphically onto
`G₂.commonNeighborGraph u₂ v₂`, where `v₂` is the image of `v₁`. -/
theorem RootedBallIso.commonNeighborGraph_iso {G₁ : SimpleGraph V} {u₁ : V}
    {G₂ : SimpleGraph W} {u₂ : W}
    (e : G₁.induce (G₁.metricBall u₁ 1) ≃g G₂.induce (G₂.metricBall u₂ 1))
    (he : (e ⟨u₁, G₁.self_mem_metricBall u₁ 1⟩ : W) = u₂)
    {v₁ : V} (hv₁ : G₁.Adj u₁ v₁) :
    Nonempty (G₁.commonNeighborGraph u₁ v₁ ≃g
      G₂.commonNeighborGraph u₂ (e ⟨v₁, mem_metricBall_of_adj le_rfl hv₁⟩ : W)) := by
  let v₁' : G₁.metricBall u₁ 1 := ⟨v₁, mem_metricBall_of_adj le_rfl hv₁⟩
  let v₂' : G₂.metricBall u₂ 1 := e v₁'
  have hsub : e ⟨u₁, G₁.self_mem_metricBall u₁ 1⟩ = ⟨u₂, G₂.self_mem_metricBall u₂ 1⟩ :=
    Subtype.ext he
  refine ⟨induceSubsetIso e (fun h ↦ mem_metricBall_of_adj le_rfl h.1)
    (fun h ↦ mem_metricBall_of_adj le_rfl h.1) ?_ ?_⟩
  · intro w hw
    have h1 : (G₂.induce (G₂.metricBall u₂ 1)).Adj (e ⟨u₁, G₁.self_mem_metricBall u₁ 1⟩)
        (e ⟨w, mem_metricBall_of_adj le_rfl hw.1⟩) := e.map_rel_iff.mpr hw.1
    rw [hsub] at h1
    exact ⟨h1, e.map_rel_iff.mpr hw.2⟩
  · intro z hz
    have h1 : (G₁.induce (G₁.metricBall u₁ 1)).Adj (e.symm ⟨u₂, G₂.self_mem_metricBall u₂ 1⟩)
        (e.symm ⟨z, mem_metricBall_of_adj le_rfl hz.1⟩) := e.symm.map_rel_iff.mpr hz.1
    have hsub' : e.symm ⟨u₂, G₂.self_mem_metricBall u₂ 1⟩ = ⟨u₁, G₁.self_mem_metricBall u₁ 1⟩ := by
      rw [← hsub, e.symm_apply_apply]
    rw [hsub'] at h1
    have h2 : (G₁.induce (G₁.metricBall u₁ 1)).Adj v₁'
        (e.symm ⟨z, mem_metricBall_of_adj le_rfl hz.1⟩) := by
      have hadj : (G₂.induce (G₂.metricBall u₂ 1)).Adj v₂'
          ⟨z, mem_metricBall_of_adj le_rfl hz.1⟩ := hz.2
      simpa only [v₂', e.symm_apply_apply] using e.symm.map_rel_iff.mpr hadj
    exact ⟨h1, h2⟩

private lemma edist_eq_two_of_le_two_of_ne_of_not_adj {G : SimpleGraph V} {a b : V}
    (hle : G.edist a b ≤ 2) (hne : a ≠ b) (hnadj : ¬ G.Adj a b) : G.edist a b = 2 := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    rw [← hk] at hlt
    have hk2 : k < 2 := Nat.cast_lt.mp hlt
    have hle1 : G.edist a b ≤ 1 := by rw [← hk]; exact Nat.cast_le.mpr (by omega)
    rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | rfl
    · exact absurd hadj hnadj
    · exact absurd rfl hne
  · exact heq

private lemma induce_metricBall_two_edist_eq_two_iff {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (w : G.metricBall u 2) :
    (G.induce (G.metricBall u 2)).edist ⟨v, mem_metricBall_of_adj (by decide) huv⟩ w = 2 ↔
      G.edist v w.1 = 2 := by
  let v' : G.metricBall u 2 := ⟨v, mem_metricBall_of_adj (by decide) huv⟩
  constructor
  · intro hed
    refine edist_eq_two_of_le_two_of_ne_of_not_adj
      (hed ▸ edist_val_le_induce_metricBall v' w) ?_ ?_
    · intro h
      have hvw : (⟨v, mem_metricBall_of_adj (by decide) huv⟩ : G.metricBall u 2) = w :=
        Subtype.ext h
      rw [hvw, SimpleGraph.edist_self] at hed
      exact absurd hed (by decide)
    · intro hadj
      have hadj' : (G.induce (G.metricBall u 2)).Adj
          ⟨v, mem_metricBall_of_adj (by decide) huv⟩ w := hadj
      rw [edist_eq_one_iff_adj.mpr hadj'] at hed
      exact absurd hed (by decide)
  · intro hed
    obtain ⟨hne, hnadj, z, hz⟩ := edist_eq_two_iff.mp hed
    rw [mem_commonNeighbors] at hz
    have hz_ball : z ∈ G.metricBall u 2 := by
      rw [mem_metricBall_iff]
      calc G.edist u z ≤ G.edist u v + G.edist v z := G.edist_triangle
        _ = 1 + 1 := by rw [edist_eq_one_iff_adj.mpr huv, edist_eq_one_iff_adj.mpr hz.1]
        _ = 2 := by decide
    let z' : G.metricBall u 2 := ⟨z, hz_ball⟩
    have hle : (G.induce (G.metricBall u 2)).edist v' w ≤ 2 :=
      (Walk.cons (show (G.induce (G.metricBall u 2)).Adj v' z' from hz.1)
        (Walk.cons (show (G.induce (G.metricBall u 2)).Adj z' w from hz.2.symm) .nil)).edist_le
    exact edist_eq_two_of_le_two_of_ne_of_not_adj hle
      (fun h ↦ hne (congrArg Subtype.val h)) (fun h ↦ hnadj h)

/-- Any rooted `2`-ball isomorphism carries `G₁.commonDistTwoGraph u₁ v₁` isomorphically onto
`G₂.commonDistTwoGraph u₂ v₂`, where `v₂` is the image of `v₁`. -/
theorem RootedBallIso.commonDistTwoGraph_iso {G₁ : SimpleGraph V} {u₁ : V}
    {G₂ : SimpleGraph W} {u₂ : W}
    (e : G₁.induce (G₁.metricBall u₁ 2) ≃g G₂.induce (G₂.metricBall u₂ 2))
    (he : (e ⟨u₁, G₁.self_mem_metricBall u₁ 2⟩ : W) = u₂)
    {v₁ : V} (hv₁ : G₁.Adj u₁ v₁) :
    Nonempty (G₁.commonDistTwoGraph u₁ v₁ ≃g
      G₂.commonDistTwoGraph u₂ (e ⟨v₁, mem_metricBall_of_adj (by decide) hv₁⟩ : W)) := by
  have heu : e ⟨u₁, G₁.self_mem_metricBall u₁ 2⟩ = ⟨u₂, G₂.self_mem_metricBall u₂ 2⟩ :=
    Subtype.ext he
  have hv₂ : G₂.Adj u₂ (e ⟨v₁, mem_metricBall_of_adj (by decide) hv₁⟩ : W) :=
    RootedBallIso.adj_of_iso (by decide) e he hv₁
  refine ⟨induceSubsetIso e (fun h ↦ mem_metricBall_iff.mpr h.1.le)
    (fun h ↦ mem_metricBall_iff.mpr h.1.le) ?_ ?_⟩
  · intro w hw
    let w' : G₁.metricBall u₁ 2 := ⟨w, mem_metricBall_iff.mpr hw.1.le⟩
    have h1 : G₂.edist u₂ (e w' : W) = 2 := by
      rw [← edist_induce_metricBall_root (e w'), ← heu, e.edist_eq,
        edist_induce_metricBall_root w']
      exact hw.1
    have h2 : G₂.edist (e ⟨v₁, mem_metricBall_of_adj (by decide) hv₁⟩ : W) (e w' : W) = 2 := by
      rw [← induce_metricBall_two_edist_eq_two_iff hv₂ (e w')]
      have hsub : (⟨(e ⟨v₁, mem_metricBall_of_adj (by decide) hv₁⟩ : W),
          mem_metricBall_of_adj (by decide) hv₂⟩ : G₂.metricBall u₂ 2) =
          e ⟨v₁, mem_metricBall_of_adj (by decide) hv₁⟩ := rfl
      rw [hsub, e.edist_eq, induce_metricBall_two_edist_eq_two_iff hv₁ w']
      exact hw.2
    exact ⟨h1, h2⟩
  · intro z hz
    let z' : G₂.metricBall u₂ 2 := ⟨z, mem_metricBall_iff.mpr hz.1.le⟩
    have heu' : e.symm ⟨u₂, G₂.self_mem_metricBall u₂ 2⟩ = ⟨u₁, G₁.self_mem_metricBall u₁ 2⟩ := by
      rw [← heu, e.symm_apply_apply]
    have h1 : G₁.edist u₁ (e.symm z' : V) = 2 := by
      rw [← edist_induce_metricBall_root (e.symm z'), ← heu', e.symm.edist_eq,
        edist_induce_metricBall_root z']
      exact hz.1
    have h2 : G₁.edist v₁ (e.symm z' : V) = 2 := by
      have hsub2 : e ⟨v₁, mem_metricBall_of_adj (by decide) hv₁⟩ =
          ⟨(e ⟨v₁, mem_metricBall_of_adj (by decide) hv₁⟩ : W),
            mem_metricBall_of_adj (by decide) hv₂⟩ := rfl
      rw [← induce_metricBall_two_edist_eq_two_iff hv₁ (e.symm z'),
        ← e.symm_apply_apply ⟨v₁, mem_metricBall_of_adj (by decide) hv₁⟩,
        e.symm.edist_eq, hsub2, induce_metricBall_two_edist_eq_two_iff hv₂ z']
      exact hz.2
    exact ⟨h1, h2⟩

private lemma symm_eq_from_pair_eq {u v w x : V} (h : s(u, v) = s(w, x)) (hne : u ≠ w) :
    v = w := by
  rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left w x) with rfl | rfl
  · exact absurd rfl hne
  · rfl

private lemma eq_of_neighborSet_subset_and_equiv {G H : SimpleGraph V} [G.LocallyFinite]
    (hsub : ∀ u v : V, G.Adj u v → H.Adj u v)
    (heqv : ∀ u : V, Nonempty (G.neighborSet u ≃ H.neighborSet u)) : G = H := by
  classical
  ext u v
  refine ⟨hsub u v, fun huv ↦ ?_⟩
  obtain ⟨eqv⟩ := heqv u
  have hfinG : (G.neighborSet u).Finite := (G.neighborSet u).toFinite
  have hfinH : (H.neighborSet u).Finite := eqv.set_finite_iff.mp hfinG
  let _ : Fintype (G.neighborSet u) := hfinG.fintype
  let _ : Fintype (H.neighborSet u) := hfinH.fintype
  have hcard : (G.neighborSet u).toFinset.card = (H.neighborSet u).toFinset.card := by
    simp only [Set.toFinset_card]; exact Fintype.card_congr eqv
  have hfinEq : (G.neighborSet u).toFinset = (H.neighborSet u).toFinset :=
    Finset.eq_of_subset_of_card_le
      (Set.toFinset_subset_toFinset.mpr fun w hw ↦ hsub u w hw) hcard.ge
  have hvH : v ∈ (H.neighborSet u).toFinset := Set.mem_toFinset.mpr huv
  rw [← hfinEq, Set.mem_toFinset] at hvH; exact hvH

private lemma isExactShotgunReconstructable_of_fingerprint {G : SimpleGraph V} [G.LocallyFinite]
    {r : ℕ} (hr : 1 ≤ r)
    (R : SimpleGraph V → V → V → SimpleGraph V → V → V → Prop)
    (hsymm : ∀ (H : SimpleGraph V) (u w : V), R H u w H w u)
    (htrans : ∀ {G₁ G₂ G₃ : SimpleGraph V} {u₁ v₁ u₂ v₂ u₃ v₃ : V},
      R G₁ u₁ v₁ G₂ u₂ v₂ → R G₂ u₂ v₂ G₃ u₃ v₃ → R G₁ u₁ v₁ G₃ u₃ v₃)
    (hloc : ∀ {G₁ G₂ : SimpleGraph V} {u : V}
      (e : G₁.induce (G₁.metricBall u r) ≃g G₂.induce (G₂.metricBall u r)),
      (e ⟨u, G₁.self_mem_metricBall u r⟩ : V) = u → ∀ {v : V} (hv : G₁.Adj u v),
      R G₁ u v G₂ u (e ⟨v, mem_metricBall_of_adj hr hv⟩ : V))
    (huniq : ∀ ⦃u v x y : V⦄, G.Adj u v → G.Adj x y → R G u v G x y → s(u, v) = s(x, y)) :
    G.IsExactShotgunReconstructable r := by
  rw [isExactShotgunReconstructable_iff]
  intro H hNH
  rw [sameNeighborhoods_iff] at hNH
  refine eq_of_neighborSet_subset_and_equiv ?_ (fun u ↦ ?_)
  · intro u v huv
    obtain ⟨eu, heu⟩ := (rootedBallIso_iff _ _ _ _ _).mp (hNH u)
    let w : V := (eu ⟨v, mem_metricBall_of_adj hr huv⟩ : V)
    have hHw : H.Adj u w := RootedBallIso.adj_of_iso hr eu heu huv
    obtain ⟨ew, hew⟩ := (rootedBallIso_iff _ _ _ _ _).mp (hNH w).symm
    let x : V := (ew ⟨u, mem_metricBall_of_adj hr hHw.symm⟩ : V)
    have hGx : G.Adj w x := RootedBallIso.adj_of_iso hr ew hew hHw.symm
    have hcomp : R G u v G w x :=
      htrans (hloc eu heu huv) (htrans (hsymm H u w) (hloc ew hew hHw.symm))
    have hvw : v = w := symm_eq_from_pair_eq (huniq huv hGx hcomp) hHw.ne
    rwa [hvw]
  · obtain ⟨eu, heu⟩ := (rootedBallIso_iff _ _ _ _ _).mp ((hNH u).mono_radius hr)
    exact ⟨RootedBallIso.neighborSetEquiv le_rfl eu heu⟩

/-- **Fingerprint Lemma for `r = 1`**: if `G` is locally finite and the isomorphism type of the
common-neighbor subgraph `G.commonNeighborGraph u v` uniquely identifies every edge `s(u, v)` of
`G`, then `G` is exactly shotgun `1`-reconstructable. -/
theorem isExactShotgunReconstructable_one_of_commonNeighborGraph_unique {G : SimpleGraph V}
    [G.LocallyFinite]
    (huniq : ∀ ⦃u v x y : V⦄, G.Adj u v → G.Adj x y →
      Nonempty (G.commonNeighborGraph u v ≃g G.commonNeighborGraph x y) → s(u, v) = s(x, y)) :
    G.IsExactShotgunReconstructable 1 :=
  isExactShotgunReconstructable_of_fingerprint le_rfl
    (fun G₁ u₁ v₁ G₂ u₂ v₂ ↦
      Nonempty (G₁.commonNeighborGraph u₁ v₁ ≃g G₂.commonNeighborGraph u₂ v₂))
    (fun H u w ↦ ⟨commonNeighborGraphSymm H u w⟩)
    (fun ⟨φ₁⟩ ⟨φ₂⟩ ↦ ⟨φ₁.trans φ₂⟩)
    (fun {_ _ _} e he {_} hv ↦ RootedBallIso.commonNeighborGraph_iso e he hv)
    huniq

/-- **Fingerprint Lemma for `r = 2`**: if `G` is locally finite and the isomorphism type of
`G.commonDistTwoGraph u v` uniquely identifies every edge `s(u, v)` of `G`, then `G` is exactly
shotgun `2`-reconstructable. -/
theorem isExactShotgunReconstructable_two_of_commonDistTwoGraph_unique {G : SimpleGraph V}
    [G.LocallyFinite]
    (huniq : ∀ ⦃u v x y : V⦄, G.Adj u v → G.Adj x y →
      Nonempty (G.commonDistTwoGraph u v ≃g G.commonDistTwoGraph x y) → s(u, v) = s(x, y)) :
    G.IsExactShotgunReconstructable 2 :=
  isExactShotgunReconstructable_of_fingerprint (by decide : 1 ≤ 2)
    (fun G₁ u₁ v₁ G₂ u₂ v₂ ↦
      Nonempty (G₁.commonDistTwoGraph u₁ v₁ ≃g G₂.commonDistTwoGraph u₂ v₂))
    (fun H u w ↦ ⟨commonDistTwoGraphSymm H u w⟩)
    (fun ⟨φ₁⟩ ⟨φ₂⟩ ↦ ⟨φ₁.trans φ₂⟩)
    (fun {_ _ _} e he {_} hv ↦ RootedBallIso.commonDistTwoGraph_iso e he hv)
    huniq

/-- Constructive `r = 1` fingerprint reconstructor from `N : V → RootedGraph`. -/
@[expose] def fingerprintReconstructOne (N : V → RootedGraph) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ (x : (N u).base.V) (y : (N v).base.V),
    (N u).base.graph.Adj (N u).root x ∧ (N v).base.graph.Adj (N v).root y ∧
    Nonempty ((N u).base.graph.commonNeighborGraph (N u).root x ≃g
      (N v).base.graph.commonNeighborGraph (N v).root y)
  symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, ⟨φ⟩⟩ ↦ ⟨hne.symm, y, x, hy, hx, ⟨φ.symm⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization of `SimpleGraph.fingerprintReconstructOne`. -/
lemma fingerprintReconstructOne_adj (N : V → RootedGraph) (u v : V) :
    (fingerprintReconstructOne N).Adj u v ↔
      u ≠ v ∧ ∃ (x : (N u).base.V) (y : (N v).base.V),
        (N u).base.graph.Adj (N u).root x ∧ (N v).base.graph.Adj (N v).root y ∧
        Nonempty ((N u).base.graph.commonNeighborGraph (N u).root x ≃g
          (N v).base.graph.commonNeighborGraph (N v).root y) :=
  Iff.rfl

/-- Constructive `r = 2` fingerprint reconstructor from `N : V → RootedGraph`. -/
@[expose] def fingerprintReconstructTwo (N : V → RootedGraph) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ (x : (N u).base.V) (y : (N v).base.V),
    (N u).base.graph.Adj (N u).root x ∧ (N v).base.graph.Adj (N v).root y ∧
    Nonempty ((N u).base.graph.commonDistTwoGraph (N u).root x ≃g
      (N v).base.graph.commonDistTwoGraph (N v).root y)
  symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, ⟨φ⟩⟩ ↦ ⟨hne.symm, y, x, hy, hx, ⟨φ.symm⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization of `SimpleGraph.fingerprintReconstructTwo`. -/
lemma fingerprintReconstructTwo_adj (N : V → RootedGraph) (u v : V) :
    (fingerprintReconstructTwo N).Adj u v ↔
      u ≠ v ∧ ∃ (x : (N u).base.V) (y : (N v).base.V),
        (N u).base.graph.Adj (N u).root x ∧ (N v).base.graph.Adj (N v).root y ∧
        Nonempty ((N u).base.graph.commonDistTwoGraph (N u).root x ≃g
          (N v).base.graph.commonDistTwoGraph (N v).root y) :=
  Iff.rfl

private lemma fingerprintReconstruct_eq_of_forall_isIso {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) {N : V → RootedGraph}
    (R : ∀ {A B : Type}, SimpleGraph A → A → A → SimpleGraph B → B → B → Prop)
    (hsymmG : ∀ u v : V, R G u v G v u)
    (hsymm : ∀ {A B : Type} {GA : SimpleGraph A} {GB : SimpleGraph B} {ua va : A} {ub vb : B},
      R GA ua va GB ub vb → R GB ub vb GA ua va)
    (htrans : ∀ {A B C : Type} {GA : SimpleGraph A} {GB : SimpleGraph B} {GC : SimpleGraph C}
      {ua va : A} {ub vb : B} {uc vc : C},
      R GA ua va GB ub vb → R GB ub vb GC uc vc → R GA ua va GC uc vc)
    (hloc : ∀ (v : V) (e : (N v).base.graph.induce ((N v).base.graph.metricBall (N v).root r) ≃g
        G.induce (G.metricBall v r)),
      (e ⟨(N v).root, (N v).base.graph.self_mem_metricBall (N v).root r⟩ : V) = v →
      ∀ (x : (N v).base.V) (hx : (N v).base.graph.Adj (N v).root x),
      R (N v).base.graph (N v).root x G v (e ⟨x, mem_metricBall_of_adj hr hx⟩ : V))
    (huniq : ∀ ⦃u v x y : V⦄, G.Adj u v → G.Adj x y → R G u v G x y → s(u, v) = s(x, y))
    (hN : ∀ v : V, (N v).IsIso ((FiniteGraph.ofSimpleGraph G).rootedBall r v))
    (F : SimpleGraph V)
    (hF : ∀ u v : V, F.Adj u v ↔ u ≠ v ∧ ∃ (x : (N u).base.V) (y : (N v).base.V),
      (N u).base.graph.Adj (N u).root x ∧ (N v).base.graph.Adj (N v).root y ∧
      R (N u).base.graph (N u).root x (N v).base.graph (N v).root y) :
    F = G := by
  have φ : ∀ v : V, RootedIso (N v) ((FiniteGraph.ofSimpleGraph G).rootedBall r v) :=
    fun v ↦ Classical.choice (RootedGraph.isIso_iff.mp (hN v))
  have hmap : ∀ (v : V) (x : (N v).base.V), (N v).base.graph.Adj (N v).root x →
      G.Adj v (φ v x).1 ∧ R (N v).base.graph (N v).root x G v (φ v x).1 := fun v x hx ↦ by
    obtain ⟨e, he, hval⟩ := rootedBallIso_of_rootedIso (φ v)
    have hvalx := hval x (mem_metricBall_of_adj hr hx)
    have hadj : G.Adj v (φ v x).1 := by
      simpa only [hvalx] using RootedBallIso.adj_of_iso hr e he hx
    refine ⟨hadj, ?_⟩
    simpa only [hvalx] using hloc v e he x hx
  ext u v
  rw [hF]
  constructor
  · rintro ⟨hne, x, y, hx, hy, hR⟩
    obtain ⟨hu, hRu⟩ := hmap u x hx
    obtain ⟨hv, hRv⟩ := hmap v y hy
    have hux : (φ u x).1 = v :=
      symm_eq_from_pair_eq (huniq hu hv (htrans (hsymm hRu) (htrans hR hRv))) hne
    rwa [← hux]
  · intro huv
    have hvu_mem : v ∈ G.closedBallFinset u r :=
      mem_closedBallFinset.mpr ((edist_eq_one_iff_adj.mpr huv).le.trans (Nat.cast_le.mpr hr))
    have huv_mem : u ∈ G.closedBallFinset v r :=
      mem_closedBallFinset.mpr ((edist_eq_one_iff_adj.mpr huv.symm).le.trans (Nat.cast_le.mpr hr))
    let x := (φ u).symm ⟨v, hvu_mem⟩
    let y := (φ v).symm ⟨u, huv_mem⟩
    have hx := rootedIso_ball_adj_of_adj (φ u) hvu_mem huv
    have hy := rootedIso_ball_adj_of_adj (φ v) huv_mem huv.symm
    have hRu := (hmap u x hx).2
    have hRv := (hmap v y hy).2
    have hxval : (φ u x).1 = v := congrArg Subtype.val ((φ u).apply_symm_apply _)
    have hyval : (φ v y).1 = u := congrArg Subtype.val ((φ v).apply_symm_apply _)
    rw [hxval] at hRu; rw [hyval] at hRv
    exact ⟨huv.ne, x, y, hx, hy, htrans hRu (htrans (hsymmG u v) (hsymm hRv))⟩

/-- Correctness of `SimpleGraph.fingerprintReconstructOne` under uniqueness of common-neighbor
subgraphs on edges of `G`. -/
theorem fingerprintReconstructOne_eq_of_forall_isIso {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {N : V → RootedGraph}
    (huniq : ∀ ⦃u v x y : V⦄, G.Adj u v → G.Adj x y →
      Nonempty (G.commonNeighborGraph u v ≃g G.commonNeighborGraph x y) → s(u, v) = s(x, y))
    (hN : ∀ v : V, (N v).IsIso ((FiniteGraph.ofSimpleGraph G).rootedBall 1 v)) :
    fingerprintReconstructOne N = G :=
  fingerprintReconstruct_eq_of_forall_isIso le_rfl
    (fun G₁ u₁ v₁ G₂ u₂ v₂ ↦
      Nonempty (G₁.commonNeighborGraph u₁ v₁ ≃g G₂.commonNeighborGraph u₂ v₂))
    (fun u v ↦ ⟨commonNeighborGraphSymm G u v⟩) (fun ⟨φ⟩ ↦ ⟨φ.symm⟩)
    (fun ⟨φ₁⟩ ⟨φ₂⟩ ↦ ⟨φ₁.trans φ₂⟩)
    (fun _ e he _ hx ↦ RootedBallIso.commonNeighborGraph_iso e he hx)
    huniq hN (fingerprintReconstructOne N) (fingerprintReconstructOne_adj N)

/-- Correctness of `SimpleGraph.fingerprintReconstructTwo` under uniqueness of common distance-two
subgraphs on edges of `G`. -/
theorem fingerprintReconstructTwo_eq_of_forall_isIso {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {N : V → RootedGraph}
    (huniq : ∀ ⦃u v x y : V⦄, G.Adj u v → G.Adj x y →
      Nonempty (G.commonDistTwoGraph u v ≃g G.commonDistTwoGraph x y) → s(u, v) = s(x, y))
    (hN : ∀ v : V, (N v).IsIso ((FiniteGraph.ofSimpleGraph G).rootedBall 2 v)) :
    fingerprintReconstructTwo N = G :=
  fingerprintReconstruct_eq_of_forall_isIso (by decide : 1 ≤ 2)
    (fun G₁ u₁ v₁ G₂ u₂ v₂ ↦
      Nonempty (G₁.commonDistTwoGraph u₁ v₁ ≃g G₂.commonDistTwoGraph u₂ v₂))
    (fun u v ↦ ⟨commonDistTwoGraphSymm G u v⟩) (fun ⟨φ⟩ ↦ ⟨φ.symm⟩)
    (fun ⟨φ₁⟩ ⟨φ₂⟩ ↦ ⟨φ₁.trans φ₂⟩)
    (fun _ e he _ hx ↦ RootedBallIso.commonDistTwoGraph_iso e he hx)
    huniq hN (fingerprintReconstructTwo N) (fingerprintReconstructTwo_adj N)

end Fingerprints

end SimpleGraph
