/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SubmodularHypergraph.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Connectivity, Effective Primal Graphs, and Indecomposable Hyperedge Reduction

This module develops cut-volume connectivity, hyperedge inseparability equivalence classes, the
effective primal graph, canonical indecomposable hyperedge reduction, and non-homogeneous
separation witnesses for `SubmodularHypergraph V`:

1. **Cut-volume connectivity and Cheeger positivity**: `AreVertConnected`, `IsConnected`, and
   equivalence with `0 < G.cheegerConstant 2` on `[Nontrivial V]`.
2. **Hyperedge inseparability and `effectiveGraph`**: zero-cut uncrossing
   (`edgeCut_eq_add_of_edgeCut_eq_zero`), `EdgeInseparable`, `eComp`, additive block decomposition
   (`edgeCut_eq_sum_eComp`), `effectiveGraph`, and equivalence between `effectiveGraph.Reachable` /
   `effectiveGraph.Connected` and `AreVertConnected` / `IsConnected`.
3. **Canonical indecomposable reduction**: `IsIndecomposable`, one-shot canonical reduction
   `reduced`, and `exists_indecomposable_reduction` preserving `mu`, `cutVol`, and `effectiveGraph`
   while ensuring all active hyperedges are indecomposable.
4. **Non-vacuity and inhomogeneity witness**: `cardSymmCutFinFour`, `inhomogeneousFinFour`, and
   `exists_connected_not_isHomogeneous_fin_four` on `Fin 4`.

## Main declarations

* `SubmodularHypergraph.AreVertConnected`, `SubmodularHypergraph.IsConnected`,
  `SubmodularHypergraph.isConnected_iff_cheegerConstant_two_pos`.
* `SubmodularHypergraph.edgeCut_eq_add_of_edgeCut_eq_zero`,
  `SubmodularHypergraph.EdgeInseparable`, `SubmodularHypergraph.eComp`,
  `SubmodularHypergraph.edgeCut_eq_sum_eComp`, `SubmodularHypergraph.effectiveGraph`,
  `SubmodularHypergraph.effectiveGraph_reachable_iff_areVertConnected`,
  `SubmodularHypergraph.isConnected_iff_effectiveGraph_connected`.
* `SubmodularHypergraph.IsIndecomposable`, `SubmodularHypergraph.reduced`,
  `SubmodularHypergraph.exists_indecomposable_reduction`.
* `SubmodularHypergraph.cardSymmCutFinFour`, `SubmodularHypergraph.inhomogeneousFinFour`,
  `SubmodularHypergraph.exists_connected_not_isHomogeneous_fin_four`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Finset

namespace SubmodularHypergraph

section ConnectivityAndReduction

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Two vertices `u, v : V` are *connected* in `G` if every cut `S` separating `u ∈ S` from `v ∉ S`
has strictly positive boundary volume `0 < G.cutVol S`. -/
def AreVertConnected (u v : V) : Prop :=
  ∀ S : Finset V, u ∈ S → v ∉ S → 0 < G.cutVol S

/-- Definitional formula for `SubmodularHypergraph.AreVertConnected`. -/
theorem areVertConnected_def (u v : V) :
    G.AreVertConnected u v = (∀ S : Finset V, u ∈ S → v ∉ S → 0 < G.cutVol S) := rfl

/-- `AreVertConnected` is reflexive. -/
theorem areVertConnected_refl (u : V) : G.AreVertConnected u u :=
  fun _ hu hnu ↦ absurd hu hnu

/-- `AreVertConnected` is symmetric. -/
theorem AreVertConnected.symm {G : SubmodularHypergraph V} {u v : V}
    (h : G.AreVertConnected u v) : G.AreVertConnected v u := fun S hv hu ↦ by
  rw [← G.cutVol_compl]
  exact h Sᶜ (Finset.mem_compl.mpr hu) (by simpa using hv)

/-- `AreVertConnected` is transitive. -/
theorem AreVertConnected.trans {G : SubmodularHypergraph V} {u v w : V}
    (huv : G.AreVertConnected u v) (hvw : G.AreVertConnected v w) :
    G.AreVertConnected u w := fun S hu hw ↦ by
  by_cases hv : v ∈ S
  · exact hvw S hv hw
  · exact huv S hu hv

/-- A submodular hypergraph `G` is *connected* if every nonempty proper subset `S` has strictly
positive cut volume `0 < G.cutVol S`. -/
def IsConnected : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 0 < G.cutVol S

/-- Definitional formula for `SubmodularHypergraph.IsConnected`. -/
theorem isConnected_def :
    G.IsConnected = (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 0 < G.cutVol S) := rfl

/-- `G` is connected if and only if all pairs of vertices are connected. -/
theorem isConnected_iff_forall_areVertConnected :
    G.IsConnected ↔ ∀ u v : V, G.AreVertConnected u v := by
  refine ⟨fun h u v S hu hv ↦ h S ⟨u, hu⟩ (fun hU ↦ hv (hU ▸ Finset.mem_univ v)),
    fun h S ⟨u, hu⟩ hSuniv ↦ ?_⟩
  have hSc : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; exact hSuniv (by rw [← compl_compl S, hemp, Finset.compl_empty])
  obtain ⟨v, hv⟩ := hSc
  exact h u v S hu (Finset.mem_compl.mp hv)

/-- On `[Nontrivial V]`, `G` is connected if and only if `0 < G.cheegerConstant 2`. -/
theorem isConnected_iff_cheegerConstant_two_pos [Nontrivial V] :
    G.IsConnected ↔ 0 < G.cheegerConstant 2 := by
  constructor
  · intro hconn
    obtain ⟨P, ⟨hPne, hPdisj⟩, hPeq⟩ :=
      G.exists_mem_kWayPartitions_eq_cheegerConstant Fintype.one_lt_card
    rw [← hPeq]
    have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
    have h0ne : P 0 ≠ Finset.univ := by
      intro hu; obtain ⟨x, hx⟩ := hPne 1
      exact Finset.disjoint_left.mp (hPdisj h01) (hu ▸ Finset.mem_univ x) hx
    have hSc : (P 0)ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; exact h0ne (by rw [← compl_compl (P 0), hemp, Finset.compl_empty])
    have hpos : 0 < G.conductance (P 0) :=
      div_pos (hconn (P 0) (hPne 0) h0ne)
        (lt_min (G.vol_pos_of_nonempty (hPne 0)) (G.vol_pos_of_nonempty hSc))
    exact hpos.trans_le (G.conductance_le_maxBlockConductance P 0)
  · intro hpos S hSne hSuniv
    have hle : G.cheegerConstant 2 ≤ G.conductance S := by
      rw [G.cheegerConstant_two_eq_sInf]
      exact csInf_le ⟨0, by rintro _ ⟨T, _, rfl⟩; exact G.conductance_nonneg T⟩
        ⟨S, ⟨hSne, hSuniv⟩, rfl⟩
    have hc_pos : 0 < G.conductance S := hpos.trans_le hle
    by_contra hcut
    have h0 : G.cutVol S = 0 := le_antisymm (not_lt.mp hcut) (G.cutVol_nonneg S)
    rw [conductance_def, h0, zero_div] at hc_pos
    exact lt_irrefl 0 hc_pos

/-- **Zero-cut uncrossing identity**: if `G.edgeCut e S₁ = 0`, then `G.edgeCut e` splits
additively as `G.edgeCut e S = G.edgeCut e (S ∩ S₁) + G.edgeCut e (S ∩ (e \ S₁))` for every
subset `S : Finset V`. -/
theorem edgeCut_eq_add_of_edgeCut_eq_zero {e S₁ : Finset V}
    (h0 : G.edgeCut e S₁ = 0) (S : Finset V) :
    G.edgeCut e S = G.edgeCut e (S ∩ S₁) + G.edgeCut e (S ∩ (e \ S₁)) := by
  have hsub := G.isSubmodular_edgeCut e
  have h1 : G.edgeCut e (S ∪ S₁) + G.edgeCut e (S ∩ S₁) ≤ G.edgeCut e S := by
    have h := hsub.apply S S₁
    change G.edgeCut e (S ∪ S₁) + G.edgeCut e (S ∩ S₁) ≤ G.edgeCut e S + G.edgeCut e S₁ at h
    linarith [h0]
  have h2 : G.edgeCut e (S \ S₁) + G.edgeCut e (S₁ \ S) ≤ G.edgeCut e S := by
    have h := hsub.apply S₁ Sᶜ
    change G.edgeCut e (S₁ ∪ Sᶜ) + G.edgeCut e (S₁ ∩ Sᶜ) ≤ G.edgeCut e S₁ + G.edgeCut e Sᶜ at h
    have hu : (S₁ ∪ Sᶜ)ᶜ = S \ S₁ := by ext x; simp [and_comm]
    have hi : S₁ ∩ Sᶜ = S₁ \ S := by ext x; simp
    rw [← G.edgeCut_compl e (S₁ ∪ Sᶜ), hu, hi, G.edgeCut_compl e S, h0, zero_add] at h
    exact h
  have h3 : G.edgeCut e S ≤ G.edgeCut e (S ∩ S₁) + G.edgeCut e (S \ S₁) := by
    have hu : (S ∩ S₁) ∪ (S \ S₁) = S := by
      ext x; by_cases hxS : x ∈ S <;> simp [hxS]
    simpa [hu] using G.edgeCut_union_le_add e (S ∩ S₁) (S \ S₁)
  have h4 : G.edgeCut e S ≤ G.edgeCut e (S ∪ S₁) + G.edgeCut e (S₁ \ S) := by
    have h := G.edgeCut_union_le_add e (Sᶜ \ S₁) (S₁ \ S)
    have hu : (Sᶜ \ S₁) ∪ (S₁ \ S) = Sᶜ := by
      ext x; by_cases hxS : x ∈ S <;> by_cases hx1 : x ∈ S₁ <;> simp [hxS, hx1]
    have hc : (Sᶜ \ S₁)ᶜ = S ∪ S₁ := by
      ext x; by_cases hxS : x ∈ S <;> by_cases hx1 : x ∈ S₁ <;> simp [hxS, hx1]
    rw [hu, G.edgeCut_compl e S, ← G.edgeCut_compl e (Sᶜ \ S₁), hc] at h
    exact h
  have heq : G.edgeCut e S = G.edgeCut e (S ∩ S₁) + G.edgeCut e (S \ S₁) := by linarith
  have hsdiff : G.edgeCut e (S \ S₁) = G.edgeCut e (S ∩ (e \ S₁)) := by
    rw [← G.edgeCut_inter e (S \ S₁)]
    congr 1; ext x
    by_cases hxS : x ∈ S <;> by_cases hx1 : x ∈ S₁ <;> by_cases hxe : x ∈ e <;>
      simp [hxS, hx1, hxe]
  rw [heq, hsdiff]

/-- Binary intersection closure of zero-cut subsets of `e`. -/
theorem edgeCut_inter_eq_zero_of_eq_zero {e A B : Finset V}
    (hA : G.edgeCut e A = 0) (hB : G.edgeCut e B = 0) :
    G.edgeCut e (A ∩ B) = 0 := by
  have h := (G.isSubmodular_edgeCut e).apply A B
  change G.edgeCut e (A ∪ B) + G.edgeCut e (A ∩ B) ≤ G.edgeCut e A + G.edgeCut e B at h
  linarith [G.edgeCut_nonneg e (A ∪ B), G.edgeCut_nonneg e (A ∩ B)]

/-- Two vertices `u, v` are *inseparable in hyperedge `e`* if `u ∈ e`, `v ∈ e`, and every subset
`T ⊆ e` with `u ∈ T` and `v ∉ T` has `0 < G.edgeCut e T`. -/
def EdgeInseparable (e : Finset V) (u v : V) : Prop :=
  u ∈ e ∧ v ∈ e ∧ ∀ T ⊆ e, u ∈ T → v ∉ T → 0 < G.edgeCut e T

/-- Definitional formula for `SubmodularHypergraph.EdgeInseparable`. -/
theorem edgeInseparable_def (e : Finset V) (u v : V) :
    G.EdgeInseparable e u v =
      (u ∈ e ∧ v ∈ e ∧ ∀ T ⊆ e, u ∈ T → v ∉ T → 0 < G.edgeCut e T) := rfl

/-- Symmetry of `EdgeInseparable`. -/
theorem EdgeInseparable.symm {G : SubmodularHypergraph V} {e : Finset V} {u v : V}
    (h : G.EdgeInseparable e u v) : G.EdgeInseparable e v u := by
  refine ⟨h.2.1, h.1, fun T hTe hv hu ↦ ?_⟩
  rw [← G.edgeCut_sdiff_self e T]
  exact h.2.2 (e \ T) Finset.sdiff_subset (Finset.mem_sdiff.mpr ⟨h.1, hu⟩) (by simp [hv])

/-- Transitivity of `EdgeInseparable`. -/
theorem EdgeInseparable.trans {G : SubmodularHypergraph V} {e : Finset V} {u v w : V}
    (huv : G.EdgeInseparable e u v) (hvw : G.EdgeInseparable e v w) : G.EdgeInseparable e u w := by
  refine ⟨huv.1, hvw.2.1, fun T hTe hu hw ↦ ?_⟩
  by_cases hv : v ∈ T
  · exact hvw.2.2 T hTe hv hw
  · exact huv.2.2 T hTe hu hv

/-- The hyperedge inseparability component `{v ∈ e | G.EdgeInseparable e u v}` of `u` inside `e`. -/
def eComp (e : Finset V) (u : V) : Finset V :=
  {v ∈ e | ∀ T ⊆ e, u ∈ T → v ∉ T → 0 < G.edgeCut e T}

/-- Definitional formula for `SubmodularHypergraph.eComp`. -/
theorem eComp_def (e : Finset V) (u : V) :
    G.eComp e u = {v ∈ e | ∀ T ⊆ e, u ∈ T → v ∉ T → 0 < G.edgeCut e T} := rfl

/-- Every `G.eComp e u` is a subset of `e`. -/
theorem eComp_subset (e : Finset V) (u : V) : G.eComp e u ⊆ e :=
  Finset.filter_subset _ e

/-- Membership in `G.eComp e u` when `u ∈ e` is equivalent to `G.EdgeInseparable e u v`. -/
theorem mem_eComp_iff {e : Finset V} {u v : V} (hu : u ∈ e) :
    v ∈ G.eComp e u ↔ G.EdgeInseparable e u v := by
  simp [eComp_def, edgeInseparable_def, hu]

/-- Reflexivity: `u ∈ G.eComp e u` whenever `u ∈ e`. -/
theorem self_mem_eComp {e : Finset V} {u : V} (hu : u ∈ e) : u ∈ G.eComp e u := by
  rw [G.mem_eComp_iff hu]
  exact ⟨hu, hu, fun _ _ h1 h2 ↦ absurd h1 h2⟩

/-- Every inseparability block `G.eComp e u` (`u ∈ e`) has zero cut weight `G.edgeCut e C = 0`. -/
theorem edgeCut_eComp_eq_zero {e : Finset V} {u : V} (hu : u ∈ e) :
    G.edgeCut e (G.eComp e u) = 0 := by
  let C := G.eComp e u
  have hsep : ∀ v ∈ e \ C, ∃ T ⊆ e, u ∈ T ∧ v ∉ T ∧ G.edgeCut e T = 0 := by
    intro v hv
    obtain ⟨hve, hnot⟩ := Finset.mem_sdiff.mp hv
    simp only [C, eComp_def, Finset.mem_filter, hve, true_and, not_forall, not_lt] at hnot
    obtain ⟨T, hTe, huT, hvT, hle⟩ := hnot
    exact ⟨T, hTe, huT, hvT, le_antisymm hle (G.edgeCut_nonneg e T)⟩
  have hex : ∀ S ⊆ e \ C, ∃ I ⊆ e, u ∈ I ∧ Disjoint I S ∧ G.edgeCut e I = 0 := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      exact fun _ ↦ ⟨e, Finset.Subset.rfl, hu, Finset.disjoint_empty_right e, G.edgeCut_self e⟩
    | cons v S hvnot ih =>
      intro hsub
      have hv : v ∈ e \ C := hsub (Finset.mem_cons_self v S)
      obtain ⟨I₀, hI₀e, huI₀, hdisj₀, h0₀⟩ := ih ((Finset.subset_cons hvnot).trans hsub)
      obtain ⟨T, hTe, huT, hvT, h0T⟩ := hsep v hv
      refine ⟨I₀ ∩ T, Finset.inter_subset_left.trans hI₀e, Finset.mem_inter.mpr ⟨huI₀, huT⟩, ?_,
        G.edgeCut_inter_eq_zero_of_eq_zero h0₀ h0T⟩
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_cons.mp hz2 with rfl | hzS
      · exact hvT (Finset.mem_inter.mp hz1).2
      · exact Finset.disjoint_left.mp hdisj₀ (Finset.mem_inter.mp hz1).1 hzS
  obtain ⟨I, hIe, huI, hdisj, h0I⟩ := hex (e \ C) Finset.Subset.rfl
  have hIC : I = C := by
    apply Finset.Subset.antisymm
    · intro x hx
      by_contra hxC
      exact Finset.disjoint_left.mp hdisj hx (Finset.mem_sdiff.mpr ⟨hIe hx, hxC⟩)
    · intro x hxC
      by_contra hxI
      have hpos := (Finset.mem_filter.mp hxC).2 I hIe huI hxI
      linarith
  change G.edgeCut e C = 0
  rw [← hIC]
  exact h0I

/-- Two `eComp` blocks of `e` are either equal or disjoint. -/
theorem eComp_eq_or_disjoint {e : Finset V} {u v : V} (hu : u ∈ e) (hv : v ∈ e) :
    G.eComp e u = G.eComp e v ∨ Disjoint (G.eComp e u) (G.eComp e v) := by
  by_cases h : G.EdgeInseparable e u v
  · left; ext x
    rw [G.mem_eComp_iff hu, G.mem_eComp_iff hv]
    exact ⟨fun hux ↦ h.symm.trans hux, fun hvx ↦ h.trans hvx⟩
  · right
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact h (((G.mem_eComp_iff hu).mp hxu).trans ((G.mem_eComp_iff hv).mp hxv).symm)

/-- Every hyperedge cut decomposes additively across its `eComp` partition blocks. -/
theorem edgeCut_eq_sum_eComp (e S : Finset V) :
    G.edgeCut e S = ∑ C ∈ e.image (G.eComp e), G.edgeCut e (S ∩ C) := by
  have hpart : ∀ B : Finset (Finset V),
      (∀ C ∈ B, C ⊆ e ∧ G.edgeCut e C = 0) →
      (B : Set (Finset V)).PairwiseDisjoint id →
      G.edgeCut e (S ∩ B.biUnion id) = ∑ C ∈ B, G.edgeCut e (S ∩ C) := by
    intro B
    induction B using Finset.cons_induction with
    | empty => simp [G.edgeCut_empty]
    | cons C₀ B hC₀ ih =>
      intro hB hpd
      have hC₀_prop := hB C₀ (Finset.mem_cons_self C₀ B)
      have hB_prop : ∀ C ∈ B, C ⊆ e ∧ G.edgeCut e C = 0 :=
        fun C hC ↦ hB C (Finset.mem_cons_of_mem hC)
      have hpd' : (B : Set (Finset V)).PairwiseDisjoint id :=
        hpd.subset (Finset.coe_subset.mpr (Finset.subset_cons hC₀))
      have hdisj : Disjoint C₀ (B.biUnion id) := by
        rw [Finset.disjoint_biUnion_right]
        intro C hC
        exact hpd (Finset.mem_cons_self C₀ B) (Finset.mem_cons_of_mem hC)
          (fun heq ↦ hC₀ (heq ▸ hC))
      have hsplit := G.edgeCut_eq_add_of_edgeCut_eq_zero hC₀_prop.2
        (S ∩ (C₀ ∪ B.biUnion id))
      have hL : (S ∩ (C₀ ∪ B.biUnion id)) ∩ C₀ = S ∩ C₀ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨⟨hS, _⟩, h0⟩ ↦ ⟨hS, h0⟩, fun ⟨hS, h0⟩ ↦ ⟨⟨hS, Or.inl h0⟩, h0⟩⟩
      have hR : (S ∩ (C₀ ∪ B.biUnion id)) ∩ (e \ C₀) = S ∩ B.biUnion id := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hxS, hxC₀ | hxU⟩, _, hnxC₀⟩
          · exact absurd hxC₀ hnxC₀
          · exact ⟨hxS, hxU⟩
        · rintro ⟨hxS, hxU⟩
          obtain ⟨C, hCB, hxC⟩ := Finset.mem_biUnion.mp hxU
          exact ⟨⟨hxS, Or.inr hxU⟩, (hB_prop C hCB).1 hxC,
            Finset.disjoint_right.mp hdisj hxU⟩
      have hbcons : (Finset.cons C₀ B hC₀).biUnion id = C₀ ∪ B.biUnion id := by
        ext x; simp [Finset.mem_biUnion]
      rw [hbcons, hsplit, hL, hR, Finset.sum_cons, ih hB_prop hpd']
  let B := e.image (G.eComp e)
  have hbu : B.biUnion id = e := by
    ext x; simp only [B, Finset.mem_biUnion, Finset.mem_image, id_eq]
    refine ⟨?_, fun hxe ↦ ⟨G.eComp e x, ⟨x, hxe, rfl⟩, G.self_mem_eComp hxe⟩⟩
    rintro ⟨_, ⟨u, _, rfl⟩, hxu⟩
    exact G.eComp_subset e u hxu
  have hB : ∀ C ∈ B, C ⊆ e ∧ G.edgeCut e C = 0 := by
    intro C hC; obtain ⟨u, hue, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨G.eComp_subset e u, G.edgeCut_eComp_eq_zero hue⟩
  have hpd : (B : Set (Finset V)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨u, hue, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨v, hve, rfl⟩ := Finset.mem_image.mp hC₂
    exact (G.eComp_eq_or_disjoint hue hve).resolve_left hne
  calc
    G.edgeCut e S = G.edgeCut e (S ∩ e) := (G.edgeCut_inter e S).symm
    _ = G.edgeCut e (S ∩ B.biUnion id) := by rw [hbu]
    _ = ∑ C ∈ B, G.edgeCut e (S ∩ C) := hpart B hB hpd

/-- The *effective primal graph* of `G`: two distinct vertices `u ≠ v` are adjacent if and only if
they are inseparable in at least one active hyperedge `e ∈ G.edges`. -/
def effectiveGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ G.edges, G.EdgeInseparable e u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨e, he, hins⟩ := h.2; ⟨e, he, hins.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency formula for `SubmodularHypergraph.effectiveGraph`. -/
theorem effectiveGraph_adj {u v : V} :
    G.effectiveGraph.Adj u v ↔ u ≠ v ∧ ∃ e ∈ G.edges, G.EdgeInseparable e u v := Iff.rfl

/-- Reachability in `G.effectiveGraph` coincides with `G.AreVertConnected`. -/
theorem effectiveGraph_reachable_iff_areVertConnected {u v : V} :
    G.effectiveGraph.Reachable u v ↔ G.AreVertConnected u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact G.areVertConnected_refl _
    | @cons a b c hab _ ih =>
      refine AreVertConnected.trans ?_ ih
      intro S ha hb
      obtain ⟨_, e, he, hins⟩ := hab
      have hpos : 0 < G.edgeCut e (S ∩ e) :=
        hins.2.2 (S ∩ e) Finset.inter_subset_right
          (Finset.mem_inter.mpr ⟨ha, hins.1⟩) (fun h ↦ hb (Finset.mem_inter.mp h).1)
      rw [G.edgeCut_inter] at hpos
      have hterm : 0 < G.edgeScale e * G.edgeCut e S := mul_pos (G.edgeScale_pos e he) hpos
      rw [cutVol_def]
      exact hterm.trans_le (Finset.single_le_sum
        (fun e' _ ↦ mul_nonneg (G.edgeScale_nonneg e') (G.edgeCut_nonneg e' S)) he)
  · intro hconn
    by_contra hnr
    let Rset : Set V := {w : V | G.effectiveGraph.Reachable u w}
    let S : Finset V := Rset.toFinite.toFinset
    have hmemS : ∀ w : V, w ∈ S ↔ G.effectiveGraph.Reachable u w :=
      fun w ↦ Set.Finite.mem_toFinset _
    have huS : u ∈ S := (hmemS u).mpr SimpleGraph.Reachable.rfl
    have hvS : v ∉ S := fun hv ↦ hnr ((hmemS v).mp hv)
    have hpos := hconn S huS hvS
    have hzero : G.cutVol S = 0 := by
      rw [cutVol_def]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [G.edgeCut_eq_sum_eComp e S]
      suffices ∑ C ∈ e.image (G.eComp e), G.edgeCut e (S ∩ C) = 0 by rw [this, mul_zero]
      refine Finset.sum_eq_zero fun C hC ↦ ?_
      obtain ⟨w, hwe, rfl⟩ := Finset.mem_image.mp hC
      by_cases hwS : w ∈ S
      · have hsub : G.eComp e w ⊆ S := by
          intro z hz
          have hins : G.EdgeInseparable e w z := (G.mem_eComp_iff hwe).mp hz
          have hurw : G.effectiveGraph.Reachable u w := (hmemS w).mp hwS
          by_cases hwz : w = z
          · subst hwz; exact hwS
          · have hadj : G.effectiveGraph.Adj w z := ⟨hwz, e, he, hins⟩
            exact (hmemS z).mpr (hurw.trans hadj.reachable)
        rw [Finset.inter_eq_right.mpr hsub, G.edgeCut_eComp_eq_zero hwe]
      · have hdisj : S ∩ G.eComp e w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          obtain ⟨hzS, hzw⟩ := Finset.mem_inter.mp hz
          have hins : G.EdgeInseparable e z w := ((G.mem_eComp_iff hwe).mp hzw).symm
          have hurz : G.effectiveGraph.Reachable u z := (hmemS z).mp hzS
          by_cases hzw_eq : z = w
          · subst hzw_eq; exact hwS hzS
          · have hadj : G.effectiveGraph.Adj z w := ⟨hzw_eq, e, he, hins⟩
            exact hwS ((hmemS w).mpr (hurz.trans hadj.reachable))
        rw [hdisj, G.edgeCut_empty]
    linarith

/-- On `[Nonempty V]`, `G.IsConnected` is equivalent to `G.effectiveGraph.Connected`. -/
theorem isConnected_iff_effectiveGraph_connected [Nonempty V] :
    G.IsConnected ↔ G.effectiveGraph.Connected := by
  rw [G.isConnected_iff_forall_areVertConnected, SimpleGraph.connected_iff_exists_forall_reachable]
  constructor
  · intro h
    obtain ⟨u₀⟩ := ‹Nonempty V›
    exact ⟨u₀, fun v ↦ G.effectiveGraph_reachable_iff_areVertConnected.mpr (h u₀ v)⟩
  · rintro ⟨u₀, hu₀⟩ u v
    exact G.effectiveGraph_reachable_iff_areVertConnected.mp ((hu₀ u).symm.trans (hu₀ v))

/-- A submodular hypergraph `G` is *indecomposable* if every nontrivial cut of every active
hyperedge `e ∈ G.edges` has strictly positive hyperedge cut weight `0 < G.edgeCut e S`. -/
def IsIndecomposable : Prop :=
  ∀ e ∈ G.edges, ∀ S ⊆ e, S.Nonempty → S ≠ e → 0 < G.edgeCut e S

/-- Definitional formula for `SubmodularHypergraph.IsIndecomposable`. -/
theorem isIndecomposable_def :
    G.IsIndecomposable = (∀ e ∈ G.edges, ∀ S ⊆ e, S.Nonempty → S ≠ e → 0 < G.edgeCut e S) := rfl

/-- In an indecomposable submodular hypergraph, all vertices of any active hyperedge `e ∈ G.edges`
are connected in `G`. -/
theorem areVertConnected_of_isIndecomposable (hG : G.IsIndecomposable) {e : Finset V}
    (he : e ∈ G.edges) {u v : V} (hu : u ∈ e) (hv : v ∈ e) :
    G.AreVertConnected u v := by
  by_cases huv : u = v
  · subst huv; exact G.areVertConnected_refl u
  · refine G.effectiveGraph_reachable_iff_areVertConnected.mp (SimpleGraph.Adj.reachable ?_)
    exact ⟨huv, e, he, hu, hv, fun T hTe huT hvT ↦
      hG e he T hTe ⟨u, huT⟩ (fun hTeq ↦ hvT (hTeq ▸ hv))⟩

/-- Unnormalized aggregate cut weight contributed to an inseparability block `C` across all active
hyperedges `e ∈ G.edges` realizing `C` as an `eComp` block. -/
def blockRawCut (C S : Finset V) : ℝ :=
  ∑ e ∈ G.edges with C ∈ e.image (G.eComp e), G.edgeScale e * G.edgeCut e (S ∩ C)

/-- Definitional formula for `SubmodularHypergraph.blockRawCut`. -/
theorem blockRawCut_def (C S : Finset V) :
    G.blockRawCut C S =
      ∑ e ∈ G.edges with C ∈ e.image (G.eComp e), G.edgeScale e * G.edgeCut e (S ∩ C) := rfl

/-- Normalization constant `max_{S ⊆ C} G.blockRawCut C S` for block `C`. -/
def blockMaxScale (C : Finset V) : ℝ :=
  C.powerset.sup' ⟨∅, Finset.empty_mem_powerset C⟩ (fun S ↦ G.blockRawCut C S)

/-- Definitional formula for `SubmodularHypergraph.blockMaxScale`. -/
theorem blockMaxScale_def (C : Finset V) :
    G.blockMaxScale C =
      C.powerset.sup' ⟨∅, Finset.empty_mem_powerset C⟩ (fun S ↦ G.blockRawCut C S) := rfl

private theorem blockRawCut_nonneg (C S : Finset V) : 0 ≤ blockRawCut G C S :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (G.edgeScale_nonneg e) (G.edgeCut_nonneg e (S ∩ C))

private theorem blockRawCut_le_blockMaxScale (C S : Finset V) :
    blockRawCut G C S ≤ blockMaxScale G C := by
  have heq : blockRawCut G C S = blockRawCut G C (S ∩ C) := by
    simp only [blockRawCut]; congr 1; ext e; rw [Finset.inter_assoc, Finset.inter_self]
  rw [heq]
  exact Finset.le_sup' (fun T ↦ blockRawCut G C T)
    (Finset.mem_powerset.mpr Finset.inter_subset_right)

private theorem blockMaxScale_pos_iff (C : Finset V) :
    0 < blockMaxScale G C ↔
      2 ≤ C.card ∧ ∃ e ∈ G.edges, C ∈ e.image (G.eComp e) := by
  constructor
  · intro hpos
    obtain ⟨S, _, hSpos⟩ := (Finset.lt_sup'_iff _).mp hpos
    have hex : ∃ e ∈ G.edges, C ∈ e.image (G.eComp e) ∧
        0 < G.edgeScale e * G.edgeCut e (S ∩ C) := by
      by_contra! hle
      have h0 : blockRawCut G C S ≤ 0 := Finset.sum_nonpos fun e he ↦
        hle e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
      linarith
    obtain ⟨e, he, hCe, hmul⟩ := hex
    refine ⟨?_, e, he, hCe⟩
    obtain ⟨u, hue, rfl⟩ := Finset.mem_image.mp hCe
    have hSne : (S ∩ G.eComp e u).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      rw [hemp, G.edgeCut_empty, mul_zero] at hmul; linarith
    have hSneq : S ∩ G.eComp e u ≠ G.eComp e u := by
      intro heq; rw [heq, G.edgeCut_eComp_eq_zero hue, mul_zero] at hmul; linarith
    obtain ⟨x, hx⟩ := hSne
    have hdiff : (G.eComp e u \ (S ∩ G.eComp e u)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      exact hSneq (Finset.Subset.antisymm Finset.inter_subset_right
        (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    obtain ⟨y, hy⟩ := hdiff
    have hxy : x ≠ y := by rintro rfl; exact (Finset.mem_sdiff.mp hy).2 hx
    exact Finset.one_lt_card.mpr
      ⟨x, (Finset.mem_inter.mp hx).2, y, (Finset.mem_sdiff.mp hy).1, hxy⟩
  · rintro ⟨hcard, e, he, hCe⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨u, hue, hCu⟩ := Finset.mem_image.mp hCe
    have hx' : x ∈ G.eComp e u := hCu ▸ hx
    have hy' : y ∈ G.eComp e u := hCu ▸ hy
    have hins : G.EdgeInseparable e x y :=
      ((G.mem_eComp_iff hue).mp hx').symm.trans ((G.mem_eComp_iff hue).mp hy')
    have hcut : 0 < G.edgeCut e ({x} ∩ C) := by
      rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hx)]
      exact hins.2.2 {x} (Finset.singleton_subset_iff.mpr hins.1) (Finset.mem_singleton_self x)
        (Finset.notMem_singleton.mpr hxy.symm)
    have hraw : 0 < blockRawCut G C {x} :=
      lt_of_lt_of_le (mul_pos (G.edgeScale_pos e he) hcut) <| Finset.single_le_sum
        (fun e' _ ↦ mul_nonneg (G.edgeScale_nonneg e') (G.edgeCut_nonneg e' ({x} ∩ C)))
        (Finset.mem_filter.mpr ⟨he, hCe⟩)
    exact hraw.trans_le (blockRawCut_le_blockMaxScale G C {x})

private theorem blockRawCut_compl_eq (C S : Finset V) :
    blockRawCut G C Sᶜ = blockRawCut G C S := by
  simp only [blockRawCut]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨u, hue, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).2
  have h1 := G.edgeCut_eq_add_of_edgeCut_eq_zero (G.edgeCut_eComp_eq_zero hue) (G.eComp e u \ S)
  have ha : (G.eComp e u \ S) ∩ G.eComp e u = Sᶜ ∩ G.eComp e u := by ext x; simp [and_comm]
  have hb : (G.eComp e u \ S) ∩ (e \ G.eComp e u) = ∅ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    exact fun ⟨⟨h, _⟩, _, hn⟩ ↦ hn h
  rw [ha, hb, G.edgeCut_empty, add_zero] at h1
  have h2 := G.edgeCut_eq_add_of_edgeCut_eq_zero (G.edgeCut_eComp_eq_zero hue) (S ∩ G.eComp e u)ᶜ
  have hc : (S ∩ G.eComp e u)ᶜ ∩ G.eComp e u = G.eComp e u \ S := by
    ext x; by_cases hxS : x ∈ S <;> by_cases hxC : x ∈ G.eComp e u <;> simp [hxS, hxC]
  have hd : (S ∩ G.eComp e u)ᶜ ∩ (e \ G.eComp e u) = e \ G.eComp e u := by
    ext x; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨he', hn⟩ ↦ ⟨fun ⟨_, h⟩ ↦ hn h, he', hn⟩⟩
  have h0rest : G.edgeCut e (e \ G.eComp e u) = 0 := by
    rw [G.edgeCut_sdiff_self, G.edgeCut_eComp_eq_zero hue]
  rw [G.edgeCut_compl, hc, hd, h0rest, add_zero] at h2
  rw [h1.symm.trans h2.symm]

/-- **Canonical indecomposable hypergraph reduction**: splits every active hyperedge `e ∈ G.edges`
into its `eComp` blocks of size `≥ 2` and merges identical blocks additively. -/
def reduced : SubmodularHypergraph V where
  edges := {C ∈ (Finset.univ : Finset (Finset V)) | 0 < blockMaxScale G C}
  mu := G.mu
  mu_pos := G.mu_pos
  edgeScale := fun C ↦ if 0 < blockMaxScale G C then blockMaxScale G C else 0
  edgeScale_pos := fun C hC ↦ by simp [(Finset.mem_filter.mp hC).2]
  edgeScale_eq_zero := fun C hC ↦ by
    have hnp : ¬ 0 < blockMaxScale G C :=
      fun hp ↦ hC (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hp⟩)
    simp [hnp]
  edgeCut := fun C S ↦
    if 0 < blockMaxScale G C then blockRawCut G C S / blockMaxScale G C else 0
  edgeCut_empty := fun C ↦ by
    have h0 : blockRawCut G C ∅ = 0 := by simp [blockRawCut, G.edgeCut_empty]
    simp [h0]
  edgeCut_inter := fun C S ↦ by
    have h : blockRawCut G C (S ∩ C) = blockRawCut G C S := by
      simp only [blockRawCut]; congr 1; ext e; rw [Finset.inter_assoc, Finset.inter_self]
    simp [h]
  edgeCut_symmSubmodular := fun C hC ↦ by
    have hp : 0 < blockMaxScale G C := (Finset.mem_filter.mp hC).2
    have hfn : (fun S ↦
        if 0 < blockMaxScale G C then blockRawCut G C S / blockMaxScale G C else 0) =
        fun S ↦ blockRawCut G C S / blockMaxScale G C := funext fun S ↦ by simp [hp]
    rw [hfn]
    refine ⟨fun S ↦ by rw [blockRawCut_compl_eq G],
      (TauCeti.isSubmodular_def _).mpr fun A B ↦ ?_⟩
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hp]
    simp only [blockRawCut, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hu : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
    have hi : (A ∩ B) ∩ C = (A ∩ C) ∩ (B ∩ C) := by
      ext x; simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨⟨a, c⟩, ⟨b, c⟩⟩, fun ⟨⟨a, c⟩, ⟨b, _⟩⟩ ↦ ⟨⟨a, b⟩, c⟩⟩
    rw [hu, hi]
    have hsub := (G.isSubmodular_edgeCut e).apply (A ∩ C) (B ∩ C)
    change G.edgeCut e ((A ∩ C) ∪ (B ∩ C)) + G.edgeCut e ((A ∩ C) ∩ (B ∩ C)) ≤
      G.edgeCut e (A ∩ C) + G.edgeCut e (B ∩ C) at hsub
    nlinarith [G.edgeScale_nonneg e]
  edgeCut_nonneg := fun C S ↦ by
    by_cases hp : 0 < blockMaxScale G C
    · simp only [hp, ↓reduceIte]; exact div_nonneg (blockRawCut_nonneg G C S) hp.le
    · simp [hp]
  edgeCut_le_one := fun C S ↦ by
    by_cases hp : 0 < blockMaxScale G C
    · simp only [hp, ↓reduceIte]; exact (div_le_one hp).mpr (blockRawCut_le_blockMaxScale G C S)
    · simp [hp]
  exists_edgeCut_eq_one := fun C hC ↦ by
    have hp : 0 < blockMaxScale G C := (Finset.mem_filter.mp hC).2
    obtain ⟨S, hSC, hSeq⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.empty_mem_powerset C⟩
      (fun T ↦ blockRawCut G C T)
    refine ⟨S, Finset.mem_powerset.mp hSC, ?_⟩
    simp only [hp, ↓reduceIte]
    rw [← hSeq]; exact div_self hp.ne'
  edgeCut_eq_zero := fun C hC _ ↦ by
    have hnp : ¬ 0 < blockMaxScale G C :=
      fun hp ↦ hC (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hp⟩)
    simp [hnp]

/-- `G.reduced` preserves the vertex weight vector `G.mu`. -/
@[simp]
theorem reduced_mu : G.reduced.mu = G.mu := rfl

/-- `G.reduced` preserves the cut volume `G.cutVol S` of every vertex subset `S : Finset V`. -/
theorem reduced_cutVol (S : Finset V) : G.reduced.cutVol S = G.cutVol S := by
  have hlhs : G.reduced.cutVol S = ∑ C : Finset V, G.blockRawCut C S := by
    rw [cutVol_def]
    change ∑ C ∈ {C ∈ Finset.univ | 0 < G.blockMaxScale C},
      (if 0 < G.blockMaxScale C then G.blockMaxScale C else 0) *
      (if 0 < G.blockMaxScale C then G.blockRawCut C S / G.blockMaxScale C else 0) = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hp : 0 < G.blockMaxScale C
    · simp [hp, mul_div_cancel₀ _ hp.ne']
    · have h0 : G.blockRawCut C S = 0 :=
        le_antisymm ((blockRawCut_le_blockMaxScale G C S).trans (not_lt.mp hp))
          (blockRawCut_nonneg G C S)
      simp [hp, h0]
  rw [hlhs]
  simp only [blockRawCut_def, Finset.sum_filter]
  rw [Finset.sum_comm, cutVol_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hinner : (∑ x : Finset V,
      if x ∈ e.image (G.eComp e) then G.edgeScale e * G.edgeCut e (S ∩ x) else 0) =
      ∑ x ∈ e.image (G.eComp e), G.edgeScale e * G.edgeCut e (S ∩ x) := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  rw [hinner, ← Finset.mul_sum, ← G.edgeCut_eq_sum_eComp e S]

/-- `G.reduced` is indecomposable: every proper nonempty subset of every active hyperedge in
`G.reduced.edges` has strictly positive hyperedge cut weight. -/
theorem isIndecomposable_reduced : G.reduced.IsIndecomposable := by
  intro C hC S hSC hSne hSneq
  have hp : 0 < blockMaxScale G C := (Finset.mem_filter.mp hC).2
  obtain ⟨_, e, he, hCe⟩ := (blockMaxScale_pos_iff G C).mp hp
  obtain ⟨u, hue, hCu⟩ := Finset.mem_image.mp hCe
  obtain ⟨x, hxS⟩ := hSne
  have hdiff : (C \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    exact hSneq (Finset.Subset.antisymm hSC (Finset.sdiff_eq_empty_iff_subset.mp hemp))
  obtain ⟨y, hy⟩ := hdiff
  obtain ⟨hyC, hyS⟩ := Finset.mem_sdiff.mp hy
  have hx' : x ∈ G.eComp e u := hCu ▸ hSC hxS
  have hy' : y ∈ G.eComp e u := hCu ▸ hyC
  have hins : G.EdgeInseparable e x y :=
    ((G.mem_eComp_iff hue).mp hx').symm.trans ((G.mem_eComp_iff hue).mp hy')
  have hSe : S ⊆ e := hSC.trans (hCu ▸ G.eComp_subset e u)
  have hcut : 0 < G.edgeCut e (S ∩ C) := by
    rw [Finset.inter_eq_left.mpr hSC]
    exact hins.2.2 S hSe hxS hyS
  have hraw : 0 < blockRawCut G C S :=
    lt_of_lt_of_le (mul_pos (G.edgeScale_pos e he) hcut) <| Finset.single_le_sum
      (fun e' _ ↦ mul_nonneg (G.edgeScale_nonneg e') (G.edgeCut_nonneg e' (S ∩ C)))
      (Finset.mem_filter.mpr ⟨he, hCe⟩)
  simp only [reduced, hp, ↓reduceIte]
  exact div_pos hraw hp

/-- `G.reduced` has the exact same `effectiveGraph` as `G`. -/
theorem reduced_effectiveGraph : G.reduced.effectiveGraph = G.effectiveGraph := by
  ext u v
  rw [effectiveGraph_adj, effectiveGraph_adj]
  refine and_congr_right fun huv ↦ ⟨?_, ?_⟩
  · rintro ⟨C, hC, huC, hvC, _⟩
    have hp : 0 < blockMaxScale G C := (Finset.mem_filter.mp hC).2
    obtain ⟨_, e, he, hCe⟩ := (blockMaxScale_pos_iff G C).mp hp
    obtain ⟨w, hwe, hCw⟩ := Finset.mem_image.mp hCe
    have hu' : u ∈ G.eComp e w := hCw ▸ huC
    have hv' : v ∈ G.eComp e w := hCw ▸ hvC
    exact ⟨e, he, ((G.mem_eComp_iff hwe).mp hu').symm.trans ((G.mem_eComp_iff hwe).mp hv')⟩
  · rintro ⟨e, he, hins⟩
    let C := G.eComp e u
    have hCe : C ∈ e.image (G.eComp e) := Finset.mem_image.mpr ⟨u, hins.1, rfl⟩
    have hvC : v ∈ C := (G.mem_eComp_iff hins.1).mpr hins
    have hcard : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨u, G.self_mem_eComp hins.1, v, hvC, huv⟩
    have hp : 0 < blockMaxScale G C := (blockMaxScale_pos_iff G C).mpr ⟨hcard, e, he, hCe⟩
    have hCmem : C ∈ G.reduced.edges := Finset.mem_filter.mpr ⟨Finset.mem_univ C, hp⟩
    refine ⟨C, hCmem, G.self_mem_eComp hins.1, hvC, fun T hTC huT hvT ↦ ?_⟩
    exact isIndecomposable_reduced G C hCmem T hTC ⟨u, huT⟩ (fun hTeq ↦ hvT (hTeq ▸ hvC))

/-- **Indecomposable reduction theorem**: every submodular hypergraph `G` admits a submodular
hypergraph `G'` on the same vertex weights `G.mu` that preserves `cutVol S` for all `S : Finset V`,
preserves `effectiveGraph`, is indecomposable, and satisfies `G'.AreVertConnected u v` for all
`e ∈ G'.edges` and `u, v ∈ e`. -/
theorem exists_indecomposable_reduction :
    ∃ G' : SubmodularHypergraph V,
      G'.mu = G.mu ∧
      (∀ S : Finset V, G'.cutVol S = G.cutVol S) ∧
      G'.effectiveGraph = G.effectiveGraph ∧
      G'.IsIndecomposable ∧
      (∀ e ∈ G'.edges, ∀ u ∈ e, ∀ v ∈ e, G'.AreVertConnected u v) :=
  ⟨G.reduced, rfl, G.reduced_cutVol, G.reduced_effectiveGraph, G.isIndecomposable_reduced,
    fun _ he _ hu _ hv ↦ G.reduced.areVertConnected_of_isIndecomposable
      G.isIndecomposable_reduced he hu hv⟩

end ConnectivityAndReduction

/-! ### Non-vacuity witness: connected genuinely inhomogeneous submodular hypergraph on `Fin 4` -/

section Witnesses

/-- Cut weight of the cardinality-sensitive inhomogeneous `4`-hyperedge on `Fin 4`:
`w(S) = (1 / 2) * min(|S|, 4 - |S|)` (taking value `1 / 2` on singletons and `3`-sets, and `1` on
`2`-sets). -/
def cardSymmCutFinFour (S : Finset (Fin 4)) : ℝ :=
  (1 / 2 : ℝ) * (min S.card (4 - S.card) : ℕ)

/-- Definitional formula for `SubmodularHypergraph.cardSymmCutFinFour`. -/
theorem cardSymmCutFinFour_def (S : Finset (Fin 4)) :
    cardSymmCutFinFour S = (1 / 2 : ℝ) * (min S.card (4 - S.card) : ℕ) := rfl

/-- `cardSymmCutFinFour` is symmetric and submodular on `Finset (Fin 4)`. -/
theorem isSymmSubmodular_cardSymmCutFinFour :
    TauCeti.IsSymmSubmodular cardSymmCutFinFour := by
  refine ⟨fun S ↦ ?_, (TauCeti.isSubmodular_def _).mpr fun A B ↦ ?_⟩
  · have hc : Sᶜ.card = 4 - S.card := Finset.card_compl S
    have hle : S.card ≤ 4 := S.card_le_univ
    have h4 : 4 - (4 - S.card) = S.card := by omega
    rw [cardSymmCutFinFour_def, cardSymmCutFinFour_def, hc, h4, min_comm]
  · have hcard := Finset.card_union_add_card_inter A B
    have hA : A.card ≤ 4 := A.card_le_univ
    have hB : B.card ≤ 4 := B.card_le_univ
    have hU : (A ∪ B).card ≤ 4 := (A ∪ B).card_le_univ
    have hI : (A ∩ B).card ≤ 4 := (A ∩ B).card_le_univ
    have hAU : A.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_left
    have hBU : B.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_right
    have hnat : min (A ∪ B).card (4 - (A ∪ B).card) + min (A ∩ B).card (4 - (A ∩ B).card) ≤
        min A.card (4 - A.card) + min B.card (4 - B.card) := by omega
    have hreal : ((min (A ∪ B).card (4 - (A ∪ B).card) : ℕ) : ℝ) +
        ((min (A ∩ B).card (4 - (A ∩ B).card) : ℕ) : ℝ) ≤
        ((min A.card (4 - A.card) : ℕ) : ℝ) + ((min B.card (4 - B.card) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simp only [cardSymmCutFinFour_def]
    linarith

/-- Explicit connected inhomogeneous submodular hypergraph on `Fin 4` with a single spanning
`4`-hyperedge equipped with `cardSymmCutFinFour`. -/
def inhomogeneousFinFour : SubmodularHypergraph (Fin 4) where
  edges := {Finset.univ}
  mu := fun _ ↦ 1
  mu_pos := fun _ ↦ one_pos
  edgeScale := fun e ↦ if e = Finset.univ then 2 else 0
  edgeScale_pos := fun e he ↦ by simp [Finset.mem_singleton.mp he]
  edgeScale_eq_zero := fun e he ↦ by simp [Finset.mem_singleton.not.mp he]
  edgeCut := fun e S ↦ if e = Finset.univ then cardSymmCutFinFour S else 0
  edgeCut_empty := fun e ↦ by simp [cardSymmCutFinFour_def]
  edgeCut_inter := fun e S ↦ by by_cases he : e = Finset.univ <;> simp [he]
  edgeCut_symmSubmodular := fun e he ↦ by
    rw [Finset.mem_singleton.mp he]; simpa using isSymmSubmodular_cardSymmCutFinFour
  edgeCut_nonneg := fun e S ↦ by
    by_cases he : e = Finset.univ
    · simp only [he, ↓reduceIte, cardSymmCutFinFour_def]; positivity
    · simp [he]
  edgeCut_le_one := fun e S ↦ by
    by_cases he : e = Finset.univ
    · simp only [he, ↓reduceIte, cardSymmCutFinFour_def]
      have hcard : S.card ≤ 4 := S.card_le_univ
      have hmin : min S.card (4 - S.card) ≤ 2 := by omega
      have hcast : ((min S.card (4 - S.card) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hmin
      linarith
    · simp [he]
  exists_edgeCut_eq_one := fun e he ↦ by
    rw [Finset.mem_singleton.mp he]
    refine ⟨{0, 1}, Finset.subset_univ _, ?_⟩
    have hc : ({0, 1} : Finset (Fin 4)).card = 2 := Finset.card_pair (by norm_num)
    simp [cardSymmCutFinFour_def, hc]
  edgeCut_eq_zero := fun e he _ ↦ by simp [Finset.mem_singleton.not.mp he]

/-- Non-vacuity and separation witness: `inhomogeneousFinFour` is a connected, indecomposable
submodular hypergraph on `[Nontrivial]` `Fin 4` that is strictly inhomogeneous with `h_2 = 1`. -/
theorem exists_connected_not_isHomogeneous_fin_four :
    ∃ G : SubmodularHypergraph (Fin 4),
      G.IsConnected ∧ G.IsIndecomposable ∧ ¬ G.IsHomogeneous ∧ G.cheegerConstant 2 = 1 := by
  refine ⟨inhomogeneousFinFour, ?_, ?_, ?_, ?_⟩
  · intro S hSne hSuniv
    have hc1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hc3 : S.card ≤ 3 := by
      have hle : S.card ≤ 4 := S.card_le_univ
      have hne : S.card ≠ 4 := fun h4 ↦ hSuniv (Finset.eq_univ_of_card S h4)
      omega
    have hmin : 1 ≤ min S.card (4 - S.card) := by omega
    have hcast : (1 : ℝ) ≤ (min S.card (4 - S.card) : ℕ) := by exact_mod_cast hmin
    rw [cutVol_def]
    simp only [inhomogeneousFinFour, Finset.sum_singleton, ↓reduceIte, cardSymmCutFinFour_def]
    linarith
  · intro e he S _ hSne hSneq
    rw [Finset.mem_singleton.mp he] at hSneq ⊢
    have hc1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hc3 : S.card ≤ 3 := by
      have hle : S.card ≤ 4 := S.card_le_univ
      have hne : S.card ≠ 4 := fun h4 ↦ hSneq (Finset.eq_univ_of_card S h4)
      omega
    have hmin : 1 ≤ min S.card (4 - S.card) := by omega
    have hcast : (1 : ℝ) ≤ (min S.card (4 - S.card) : ℕ) := by exact_mod_cast hmin
    simp only [inhomogeneousFinFour, ↓reduceIte, cardSymmCutFinFour_def]
    linarith
  · intro hhom
    have h1 := hhom Finset.univ (Finset.mem_singleton_self _) {0}
      ⟨0, by simp⟩ ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ 1, by simp⟩⟩
    have hc : ({0} : Finset (Fin 4)).card = 1 := Finset.card_singleton 0
    simp [inhomogeneousFinFour, cardSymmCutFinFour_def, hc] at h1
  · rw [inhomogeneousFinFour.cheegerConstant_two_eq_sInf]
    have h0univ : ({0} : Finset (Fin 4)) ≠ Finset.univ := fun h ↦ by
      have : (1 : Fin 4) ∈ ({0} : Finset (Fin 4)) := h ▸ Finset.mem_univ 1
      simp at this
    apply le_antisymm
    · refine csInf_le ⟨0, by rintro _ ⟨S, _, rfl⟩; exact inhomogeneousFinFour.conductance_nonneg S⟩
        ⟨{0}, ⟨Finset.singleton_nonempty 0, h0univ⟩, ?_⟩
      have hc : ({0} : Finset (Fin 4)).card = 1 := Finset.card_singleton 0
      have hcc : ({0}ᶜ : Finset (Fin 4)).card = 3 := by rw [Finset.card_compl, hc]; rfl
      rw [conductance_def, cutVol_def, vol_def, vol_def]
      simp [inhomogeneousFinFour, cardSymmCutFinFour_def, hc, hcc]
    · refine le_csInf ⟨inhomogeneousFinFour.conductance {0}, {0},
        ⟨Finset.singleton_nonempty 0, h0univ⟩, rfl⟩ ?_
      rintro _ ⟨S, ⟨hSne, hSuniv⟩, rfl⟩
      have hc1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
      have hc3 : S.card ≤ 3 := by
        have hle : S.card ≤ 4 := S.card_le_univ
        have hne : S.card ≠ 4 := fun h4 ↦ hSuniv (Finset.eq_univ_of_card S h4)
        omega
      have hcc : Sᶜ.card = 4 - S.card := Finset.card_compl S
      rw [conductance_def, cutVol_def, vol_def, vol_def]
      simp only [inhomogeneousFinFour, Finset.sum_singleton, ↓reduceIte, cardSymmCutFinFour_def,
        Finset.sum_const, nsmul_eq_mul, mul_one, hcc, ← Nat.cast_min]
      have hpos : (0 : ℝ) < (min S.card (4 - S.card) : ℕ) := by
        have hm : 1 ≤ min S.card (4 - S.card) := by omega
        exact_mod_cast hm
      rw [le_div_iff₀ hpos]
      linarith

end Witnesses

end SubmodularHypergraph

end
