module

public import PaperLib.Combinatorics.GraphFactor.PetersenTwoFactor

import PaperLib.Combinatorics.GraphFactor.KanoLeafBlock
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Kano's Component-Regular `{k - 1, k}`-Factor Theorem on Odd-Regular Graphs

This module proves Mikio Kano's component-regular `{k - 1, k}`-factor theorem (1986): every finite
`(2 * r + 1)`-regular simple graph (`0 < r`) admits a component-regular `{k - 1, k}`-factor for
every integer `k` satisfying `0 < k` and `3 * k ≤ 2 * (2 * r + 1)`.

The proof combines two stages:
1. **Middle-band pending-bridge induction**
   (`SimpleGraph.exists_pendingBridge_subgraph_middle_band`,
   `SimpleGraph.exists_isComponentRegularFactor_kano_middle_band`): when `R = 2 * r + 1` and the
   odd member `d ∈ {k - 1, k}` satisfies `R ≤ 3 * d ≤ 2 * R`, strong induction on vertex count
   peels off minimal bridgeless leaf blocks (`PaperLib.Combinatorics.GraphFactor.KanoLeafBlock`),
   recurses on the complement with incremented pending capacity at the bridge attachment vertex,
   and extends the factor across the leaf block according to whether the boundary bridge is needed.
2. **High-degree reduction** (`SimpleGraph.exists_isComponentRegularFactor_kano`): when
   `3 * d < R`, one first extracts a middle-band component-regular `{R' - 1, R'}`-factor for an
   odd integer `R' = 2 * r' + 1 < R` satisfying `R ≤ 3 * R' ≤ 2 * R` and `3 * k ≤ 2 * R'`, applies
   Petersen's even-factor theorem on the `(R' - 1)`-regular union of components, and applies the
   strong induction hypothesis on `r'` to the `R'`-regular union of components.

## Main declarations

- `SimpleGraph.exists_pendingBridge_subgraph_middle_band`: pending-bridge spanning-subgraph
  decomposition for finite graphs with `H.degree x + p x = R` in the middle band
  `R ≤ 3 * d ≤ 2 * R`.
- `SimpleGraph.exists_isComponentRegularFactor_kano_middle_band`: middle-band case of Kano's
  theorem (`R ≤ 3 * d ≤ 2 * R`).
- `SimpleGraph.exists_isComponentRegularFactor_kano`: Kano's full component-regular
  `{k - 1, k}`-factor theorem on finite `(2 * r + 1)`-regular graphs for `0 < r`, `0 < k`, and
  `3 * k ≤ 2 * (2 * r + 1)`.
- `SimpleGraph.exists_isComponentRegularFactor_two_three_of_isRegularOfDegree_odd`: specialization
  to component-regular `{2, 3}`-factors of `(2 * r + 1)`-regular graphs for `2 ≤ r`.
- `SimpleGraph.exists_isComponentRegularFactor_two_three_top_fin_six`,
  `SimpleGraph.exists_isComponentRegularFactor_two_three_top_fin_twelve`,
  `SimpleGraph.exists_isComponentRegularFactor_one_two_cubic_fin_sixteen`,
  `SimpleGraph.not_exists_isComponentRegularFactor_four_five_top_fin_four`: concrete examples on
  `K₆`, `K₁₂`, the `16`-vertex Petersen–Sylvester cubic graph with three bridges, and `K₄`.
-/

public section

namespace SimpleGraph

section MiddleBandInduction

universe u

private theorem ncard_univ_coe {W : Type u} (A : Set W) :
    (Set.univ : Set A).ncard = A.ncard :=
  (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans
    (congrArg Set.ncard (Set.image_univ.trans Subtype.range_coe))

private theorem ncard_add_ncard_compl_eq {W : Type u} [Finite W] (A : Set W) :
    A.ncard + Aᶜ.ncard = (Set.univ : Set W).ncard := by
  rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
    Set.union_compl_self]

private theorem ncard_neighborSet_induce_of_closed {W : Type u} {F : SimpleGraph W} {U : Set W}
    (hcl : ∀ ⦃x y⦄, x ∈ U → F.Adj x y → y ∈ U) (z : U) :
    ((F.induce U).neighborSet z).ncard = (F.neighborSet z.1).ncard := by
  have himg : Subtype.val '' ((F.induce U).neighborSet z) = F.neighborSet z.1 := by
    ext w
    simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨hcl z.2 hadj, hadj⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private theorem ncard_neighborSet_sup_edge_left {W : Type u} [Finite W] {G : SimpleGraph W}
    {u v : W} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ((G ⊔ SimpleGraph.edge u v).neighborSet u).ncard = (G.neighborSet u).ncard + 1 := by
  have hset : (G ⊔ SimpleGraph.edge u v).neighborSet u = insert v (G.neighborSet u) := by
    ext w
    simp only [neighborSet_sup, Set.mem_union, mem_neighborSet, edge_adj, Set.mem_insert_iff]
    constructor
    · rintro (hg | ⟨⟨_, rfl⟩ | ⟨rfl, _⟩, _⟩)
      · exact Or.inr hg
      · exact Or.inl rfl
      · exact (hne rfl).elim
    · rintro (rfl | hg)
      · simp [hne]
      · exact Or.inl hg
  rw [hset, Set.ncard_insert_of_notMem hnadj (Set.toFinite _)]

private theorem neighborSet_sup_edge_of_ne {W : Type u} {G : SimpleGraph W} {u v x : W}
    (hxu : x ≠ u) (hxv : x ≠ v) :
    (G ⊔ SimpleGraph.edge u v).neighborSet x = G.neighborSet x := by
  ext w
  simp only [neighborSet_sup, Set.mem_union, mem_neighborSet, edge_adj]
  exact ⟨fun h ↦ h.elim id (fun ⟨h1, _⟩ ↦ h1.elim (fun ⟨h, _⟩ ↦ (hxu h).elim)
    (fun ⟨h, _⟩ ↦ (hxv h).elim)), Or.inl⟩

/-- **Pending-bridge spanning-subgraph theorem in Kano's middle band**: let `R` and `d` be odd
integers with `3 ≤ d`, `0 < m`, `3 * m ≤ R`, and `R ≤ 3 * d ≤ 2 * R`. For every finite simple
graph `H` and pending capacity `p : V → ℕ` satisfying `H.degree x + p x = R` for all `x`, there
exist a spanning subgraph `F ≤ H` and an `F`-closed vertex set `E` such that every `x ∈ E` has
`p x = 0` and `(F.neighborSet x).ncard = 2 * m`, while every `x ∉ E` satisfies
`d - p x ≤ (F.neighborSet x).ncard ∧ (F.neighborSet x).ncard ≤ d`. -/
theorem exists_pendingBridge_subgraph_middle_band {V : Type u} [Finite V]
    {H : SimpleGraph V} [H.LocallyFinite] {R d m : ℕ} {p : V → ℕ}
    (hR_odd : Odd R) (hd_odd : Odd d) (hd3 : 3 ≤ d) (hm_pos : 0 < m) (hmR : 3 * m ≤ R)
    (hRd : R ≤ 3 * d) (hdR : 3 * d ≤ 2 * R) (hdeg : ∀ x, H.degree x + p x = R) :
    ∃ (F : SimpleGraph V) (E : Set V), F ≤ H ∧
      (∀ ⦃x y : V⦄, x ∈ E → F.Adj x y → y ∈ E) ∧
      (∀ x ∈ E, p x = 0 ∧ (F.neighborSet x).ncard = 2 * m) ∧
      (∀ x, x ∉ E → d - p x ≤ (F.neighborSet x).ncard ∧ (F.neighborSet x).ncard ≤ d) := by
  suffices ∀ n : ℕ, ∀ (W : Type u) [Finite W] (K : SimpleGraph W) [K.LocallyFinite]
      (q : W → ℕ), (Set.univ : Set W).ncard = n → (∀ x, K.degree x + q x = R) →
      ∃ (F : SimpleGraph W) (E : Set W), F ≤ K ∧
        (∀ ⦃x y : W⦄, x ∈ E → F.Adj x y → y ∈ E) ∧
        (∀ x ∈ E, q x = 0 ∧ (F.neighborSet x).ncard = 2 * m) ∧
        (∀ x, x ∉ E → d - q x ≤ (F.neighborSet x).ncard ∧ (F.neighborSet x).ncard ≤ d) from
    this (Set.univ : Set V).ncard V H p rfl hdeg
  intro n
  refine Nat.strongRecOn n fun n ih W _ K _ q hcard hqdeg ↦ ?_
  classical
  by_cases hemptyW : IsEmpty W
  · refine ⟨⊥, ∅, bot_le, fun x _ _ _ ↦ isEmptyElim x, fun x _ ↦ isEmptyElim x,
      fun x _ ↦ isEmptyElim x⟩
  · have hneW : Nonempty W := not_isEmpty_iff.mp hemptyW
    by_cases hconn : K.Connected
    · by_cases hex_br : ∃ x₀ y₀ : W, K.Adj x₀ y₀ ∧ K.IsBridge s(x₀, y₀)
      · obtain ⟨x₀, y₀, hxy₀, hbr₀⟩ := hex_br
        obtain ⟨B, hB_ne, hBc_ne, hB_conn, hB_br, u, hu, v, hv, huv, huniq⟩ :=
          exists_bridgeless_leafBlock_of_isBridge hconn hxy₀ hbr₀
        let KB : SimpleGraph B := K.induce B
        let K' : SimpleGraph ↑Bᶜ := K.induce Bᶜ
        let _ : KB.LocallyFinite := fun z ↦ Fintype.ofFinite _
        let _ : K'.LocallyFinite := fun w ↦ Fintype.ofFinite _
        have hB_pos : 1 ≤ B.ncard := Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hB_ne)
        have hsum_card := ncard_add_ncard_compl_eq B
        have hK'_lt : (Set.univ : Set ↑Bᶜ).ncard < n := by rw [ncard_univ_coe]; omega
        have huniq_symm : ∀ w ∈ Bᶜ, ∀ z ∈ Bᶜᶜ, K.Adj w z → w = v ∧ z = u := fun w hw z hz hwz ↦
          ((huniq z (not_not.mp hz) w hw hwz.symm).symm)
        have hKB_deg : ∀ z : B, KB.degree z + (if z.1 = u then 1 else 0) = K.degree z.1 :=
          fun z ↦ by
            rw [← KB.ncard_neighborSet, ← K.ncard_neighborSet]
            exact ncard_neighborSet_induce_of_unique_cross_edge hu hv huv huniq z
        have hK'_deg : ∀ w : ↑Bᶜ, K'.degree w + (if w.1 = v then 1 else 0) = K.degree w.1 :=
          fun w ↦ by
            rw [← K'.ncard_neighborSet, ← K.ncard_neighborSet]
            exact ncard_neighborSet_induce_of_unique_cross_edge hv (not_not.mpr hu) huv.symm
              huniq_symm w
        let q' : ↑Bᶜ → ℕ := fun w ↦ q w.1 + if w.1 = v then 1 else 0
        have hq'deg : ∀ w : ↑Bᶜ, K'.degree w + q' w = R := fun w ↦ by
          have h1 := hK'_deg w; have h2 := hqdeg w.1; dsimp [q']; omega
        obtain ⟨F', E', hF'_le, hE'_cl, hE'_mem, hE'_nmem⟩ :=
          ih (Set.univ : Set ↑Bᶜ).ncard hK'_lt (↑Bᶜ) K' q' rfl hq'deg
        let v' : ↑Bᶜ := ⟨v, hv⟩
        have hv'_nmem : v' ∉ E' := fun hvE ↦ by
          have hp0 := (hE'_mem v' hvE).1
          simp [q', v'] at hp0
        have hv'_bounds := hE'_nmem v' hv'_nmem
        have hqv' : q' v' = q v + 1 := by simp [q', v']
        let u' : B := ⟨u, hu⟩
        have hKB_u : KB.degree u' + q u + 1 = R := by
          have h1 := hKB_deg u'; have h2 := hqdeg u; simp [u'] at h1 ⊢; omega
        have hKB_ne : ∀ z : B, z ≠ u' → KB.degree z + q z.1 = R := fun z hzu ↦ by
          have hzu' : z.1 ≠ u := fun h ↦ hzu (Subtype.ext h)
          have h1 := hKB_deg z; have h2 := hqdeg z.1
          rw [ite_eq_right_iff.mpr fun h ↦ (hzu' h).elim] at h1; omega
        by_cases hv_ok : d - q v ≤ (F'.neighborSet v').ncard
        · by_cases hqB0 : ∀ z : B, q z.1 = 0
          · obtain ⟨FB, hFB⟩ := exists_isKFactor_pendingBridge_leaf_zero hB_conn hB_br hm_pos hmR
              (u := u') (by change KB.degree u' = R - 1; have h0 : q u = 0 := hqB0 u'; omega)
              (fun z hzu ↦ by change KB.degree z = R; have := hKB_ne z hzu; have := hqB0 z; omega)
            let F := partitionUnion B FB F'
            let E : Set W := B ∪ Subtype.val '' E'
            refine ⟨F, E, partitionUnion_le_iff.mpr ⟨hFB.le, hF'_le⟩, ?_, ?_, ?_⟩
            · intro x y hxE hadj
              rcases partitionUnion_adj.mp hadj with ⟨hxB, hyB, _⟩ | ⟨hxBc, hyBc, hadj'⟩
              · exact Or.inl hyB
              · rcases hxE with hxB | ⟨w, hwE, rfl⟩
                · exact (hxBc hxB).elim
                · exact Or.inr ⟨⟨y, hyBc⟩, hE'_cl hwE hadj', rfl⟩
            · rintro x (hxB | ⟨w, hwE, rfl⟩)
              · refine ⟨hqB0 ⟨x, hxB⟩, ?_⟩
                rw [show x = (⟨x, hxB⟩ : B).1 from rfl,
                  ncard_neighborSet_partitionUnion_of_mem FB F', hFB.ncard_neighborSet]
              · have hwv : w ≠ v' := fun h ↦ hv'_nmem (h ▸ hwE)
                have hwv1 : w.1 ≠ v := fun h ↦ hwv (Subtype.ext h)
                obtain ⟨hq0, hnc⟩ := hE'_mem w hwE
                have hqw : q w.1 = 0 := by
                  dsimp [q'] at hq0
                  rw [ite_eq_right_iff.mpr fun h ↦ (hwv1 h).elim] at hq0; omega
                exact ⟨hqw, (ncard_neighborSet_partitionUnion_of_mem_compl FB F' w).trans hnc⟩
            · intro x hxE
              have hxBc : x ∈ Bᶜ := fun hxB ↦ hxE (Or.inl hxB)
              let w : ↑Bᶜ := ⟨x, hxBc⟩
              have hwE : w ∉ E' := fun hw ↦ hxE (Or.inr ⟨w, hw, rfl⟩)
              have hnc : (F.neighborSet x).ncard = (F'.neighborSet w).ncard :=
                ncard_neighborSet_partitionUnion_of_mem_compl FB F' w
              rw [hnc]
              by_cases hxv : x = v
              · subst hxv
                have hwv : w = v' := Subtype.ext rfl
                rw [hwv]; exact ⟨hv_ok, hv'_bounds.2⟩
              · have hqw : q' w = q x := by
                  dsimp [q', w]; rw [ite_eq_right_iff.mpr fun h ↦ (hxv h).elim, add_zero]
                simpa [hqw] using hE'_nmem w hwE
          · push Not at hqB0
            obtain ⟨z₀, hz₀⟩ := hqB0
            obtain ⟨FB, hFB⟩ := hasGFFactor_pendingBridge_leaf_unused_pos hB_conn hB_br hR_odd
              hd_odd hd3 hRd hdR hKB_u hKB_ne ⟨z₀, Nat.pos_of_ne_zero hz₀⟩
            let F := partitionUnion B FB F'
            let E : Set W := Subtype.val '' E'
            refine ⟨F, E, partitionUnion_le_iff.mpr ⟨hFB.le, hF'_le⟩, ?_, ?_, ?_⟩
            · rintro x y ⟨w, hwE, rfl⟩ hadj
              rcases partitionUnion_adj.mp hadj with ⟨hxB, _, _⟩ | ⟨_, hyBc, hadj'⟩
              · exact (w.2 hxB).elim
              · exact ⟨⟨y, hyBc⟩, hE'_cl hwE hadj', rfl⟩
            · rintro x ⟨w, hwE, rfl⟩
              have hwv : w ≠ v' := fun h ↦ hv'_nmem (h ▸ hwE)
              have hwv1 : w.1 ≠ v := fun h ↦ hwv (Subtype.ext h)
              obtain ⟨hq0, hnc⟩ := hE'_mem w hwE
              have hqw : q w.1 = 0 := by
                dsimp [q'] at hq0
                rw [ite_eq_right_iff.mpr fun h ↦ (hwv1 h).elim] at hq0; omega
              exact ⟨hqw, (ncard_neighborSet_partitionUnion_of_mem_compl FB F' w).trans hnc⟩
            · intro x hxE
              by_cases hxB : x ∈ B
              · let z : B := ⟨x, hxB⟩
                have hnc : (F.neighborSet x).ncard = (FB.neighborSet z).ncard :=
                  ncard_neighborSet_partitionUnion_of_mem FB F' z
                rw [hnc]
                exact ⟨hFB.le_ncard_neighborSet z, hFB.ncard_neighborSet_le z⟩
              · let w : ↑Bᶜ := ⟨x, hxB⟩
                have hwE : w ∉ E' := fun hw ↦ hxE ⟨w, hw, rfl⟩
                have hnc : (F.neighborSet x).ncard = (F'.neighborSet w).ncard :=
                  ncard_neighborSet_partitionUnion_of_mem_compl FB F' w
                rw [hnc]
                by_cases hxv : x = v
                · subst hxv
                  have hwv : w = v' := Subtype.ext rfl
                  rw [hwv]; exact ⟨hv_ok, hv'_bounds.2⟩
                · have hqw : q' w = q x := by
                    dsimp [q', w]; rw [ite_eq_right_iff.mpr fun h ↦ (hxv h).elim, add_zero]
                  simpa [hqw] using hE'_nmem w hwE
        · obtain ⟨FB, hFB⟩ := hasGFFactor_pendingBridge_leaf_used hB_conn hB_br hR_odd hd_odd hd3
            hRd hdR hKB_u hKB_ne
          let F₀ := partitionUnion B FB F'
          let F := F₀ ⊔ SimpleGraph.edge u v
          let E : Set W := Subtype.val '' E'
          have huv_ne : u ≠ v := huv.ne
          have hnadj₀ : ¬ F₀.Adj u v := not_partitionUnion_adj_of_mem_of_mem_compl hu hv
          have hedge_le : SimpleGraph.edge u v ≤ K := fun a b hab ↦ by
            rw [edge_adj] at hab
            rcases hab with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
            exacts [huv, huv.symm]
          have hF_le : F ≤ K :=
            sup_le (partitionUnion_le_iff.mpr ⟨hFB.le, hF'_le⟩) hedge_le
          refine ⟨F, E, hF_le, ?_, ?_, ?_⟩
          · rintro x y ⟨w, hwE, rfl⟩ hadj
            have hwv : w ≠ v' := fun h ↦ hv'_nmem (h ▸ hwE)
            have hxv : w.1 ≠ v := fun h ↦ hwv (Subtype.ext h)
            have hxu : w.1 ≠ u := fun h ↦ w.2 (h ▸ hu)
            have hadj₀ : F₀.Adj w.1 y := by
              have hns := neighborSet_sup_edge_of_ne (G := F₀) hxu hxv
              exact (Set.ext_iff.mp hns y).mp hadj
            rcases partitionUnion_adj.mp hadj₀ with ⟨hxB, _, _⟩ | ⟨_, hyBc, hadj'⟩
            · exact (w.2 hxB).elim
            · exact ⟨⟨y, hyBc⟩, hE'_cl hwE hadj', rfl⟩
          · rintro x ⟨w, hwE, rfl⟩
            have hwv : w ≠ v' := fun h ↦ hv'_nmem (h ▸ hwE)
            have hxv : w.1 ≠ v := fun h ↦ hwv (Subtype.ext h)
            have hxu : w.1 ≠ u := fun h ↦ w.2 (h ▸ hu)
            obtain ⟨hq0, hnc⟩ := hE'_mem w hwE
            have hqw : q w.1 = 0 := by
              dsimp [q'] at hq0
              rw [ite_eq_right_iff.mpr fun h ↦ (hxv h).elim] at hq0; omega
            have hns : F.neighborSet w.1 = F₀.neighborSet w.1 :=
              neighborSet_sup_edge_of_ne hxu hxv
            refine ⟨hqw, ?_⟩
            rw [hns, ncard_neighborSet_partitionUnion_of_mem_compl FB F' w, hnc]
          · intro x hxE
            by_cases hxu : x = u
            · subst x
              have hnc_u : (F.neighborSet u).ncard = (FB.neighborSet u').ncard + 1 := by
                rw [ncard_neighborSet_sup_edge_left huv_ne hnadj₀]
                exact congrArg (· + 1) (ncard_neighborSet_partitionUnion_of_mem FB F' u')
              have hlo := hFB.le_ncard_neighborSet u'
              have hhi := hFB.ncard_neighborSet_le u'
              simp only [pendingBridgeUsedCap_self] at hlo hhi
              change d - 1 - q u ≤ (FB.neighborSet u').ncard at hlo
              rw [hnc_u]; omega
            · by_cases hxv : x = v
              · subst x
                have hnc_v : (F.neighborSet v).ncard = (F'.neighborSet v').ncard + 1 := by
                  have hF_comm : F = F₀ ⊔ SimpleGraph.edge v u := by
                    dsimp [F]; rw [edge_comm]
                  rw [hF_comm, ncard_neighborSet_sup_edge_left huv_ne.symm
                    (fun h ↦ hnadj₀ h.symm)]
                  exact congrArg (· + 1) (ncard_neighborSet_partitionUnion_of_mem_compl FB F' v')
                have hv_lo := hv'_bounds.1
                rw [hqv'] at hv_lo
                rw [hnc_v]; omega
              · have hns : F.neighborSet x = F₀.neighborSet x :=
                  neighborSet_sup_edge_of_ne hxu hxv
                rw [hns]
                by_cases hxB : x ∈ B
                · let z : B := ⟨x, hxB⟩
                  have hzu : z ≠ u' := fun h ↦ hxu (congrArg Subtype.val h)
                  have hlo := hFB.le_ncard_neighborSet z
                  have hhi := hFB.ncard_neighborSet_le z
                  simp only [pendingBridgeUsedCap_of_ne d hzu] at hlo hhi
                  rw [ncard_neighborSet_partitionUnion_of_mem FB F' z]
                  exact ⟨hlo, hhi⟩
                · let w : ↑Bᶜ := ⟨x, hxB⟩
                  have hwE : w ∉ E' := fun hw ↦ hxE ⟨w, hw, rfl⟩
                  have hqw : q' w = q x := by
                    dsimp [q', w]; rw [ite_eq_right_iff.mpr fun h ↦ (hxv h).elim, add_zero]
                  rw [ncard_neighborSet_partitionUnion_of_mem_compl FB F' w]
                  simpa [hqw] using hE'_nmem w hwE
      · push Not at hex_br
        obtain ⟨F, hF⟩ := hasGFFactor_pendingBridge_closed hconn hex_br hR_odd hd_odd hd3
          hRd hdR hqdeg
        exact ⟨F, ∅, hF.le, fun _ _ hx _ ↦ hx.elim, fun _ hx ↦ hx.elim,
          fun x _ ↦ ⟨hF.le_ncard_neighborSet x, hF.ncard_neighborSet_le x⟩⟩
    · obtain ⟨x₀⟩ := hneW
      let U : Set W := {w | K.Reachable x₀ w}
      have hU_ne : U.Nonempty := ⟨x₀, Reachable.refl x₀⟩
      have hUc_ne : Uᶜ.Nonempty := by
        by_contra hUc_empty
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc_empty
        refine hconn { preconnected := fun a b ↦ ?_, nonempty := ⟨x₀⟩ }
        have ha : a ∈ U := hUc_empty ▸ Set.mem_univ a
        have hb : b ∈ U := hUc_empty ▸ Set.mem_univ b
        exact ha.symm.trans hb
      have hU_cl : ∀ ⦃a b⦄, a ∈ U → K.Adj a b → b ∈ U := fun _ _ ha hab ↦
        ha.trans hab.reachable
      have hUc_cl : ∀ ⦃a b⦄, a ∈ Uᶜ → K.Adj a b → b ∈ Uᶜ := fun _ _ ha hab hbU ↦
        ha (hU_cl hbU hab.symm)
      let K₁ : SimpleGraph U := K.induce U
      let K₂ : SimpleGraph ↑Uᶜ := K.induce Uᶜ
      let _ : K₁.LocallyFinite := fun z ↦ Fintype.ofFinite _
      let _ : K₂.LocallyFinite := fun w ↦ Fintype.ofFinite _
      have hU_pos : 1 ≤ U.ncard := Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hU_ne)
      have hUc_pos : 1 ≤ Uᶜ.ncard :=
        Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hUc_ne)
      have hsum_card := ncard_add_ncard_compl_eq U
      have hK1_lt : (Set.univ : Set U).ncard < n := by rw [ncard_univ_coe]; omega
      have hK2_lt : (Set.univ : Set ↑Uᶜ).ncard < n := by rw [ncard_univ_coe]; omega
      have hK1_deg : ∀ z : U, K₁.degree z + q z.1 = R := fun z ↦ by
        rw [← K₁.ncard_neighborSet, ncard_neighborSet_induce_of_closed hU_cl z,
          K.ncard_neighborSet]
        exact hqdeg z.1
      have hK2_deg : ∀ w : ↑Uᶜ, K₂.degree w + q w.1 = R := fun w ↦ by
        rw [← K₂.ncard_neighborSet, ncard_neighborSet_induce_of_closed hUc_cl w,
          K.ncard_neighborSet]
        exact hqdeg w.1
      obtain ⟨F₁, E₁, hF1_le, hE1_cl, hE1_mem, hE1_nmem⟩ :=
        ih (Set.univ : Set U).ncard hK1_lt U K₁ (fun z ↦ q z.1) rfl hK1_deg
      obtain ⟨F₂, E₂, hF2_le, hE2_cl, hE2_mem, hE2_nmem⟩ :=
        ih (Set.univ : Set ↑Uᶜ).ncard hK2_lt (↑Uᶜ) K₂ (fun w ↦ q w.1) rfl hK2_deg
      let F := partitionUnion U F₁ F₂
      let E : Set W := Subtype.val '' E₁ ∪ Subtype.val '' E₂
      refine ⟨F, E, partitionUnion_le_iff.mpr ⟨hF1_le, hF2_le⟩, ?_, ?_, ?_⟩
      · intro x y hxE hadj
        rcases partitionUnion_adj.mp hadj with ⟨hxU, hyU, hadj1⟩ | ⟨hxUc, hyUc, hadj2⟩
        · rcases hxE with ⟨z, hzE, rfl⟩ | ⟨w, _, rfl⟩
          · exact Or.inl ⟨⟨y, hyU⟩, hE1_cl hzE hadj1, rfl⟩
          · exact (w.2 hxU).elim
        · rcases hxE with ⟨z, _, rfl⟩ | ⟨w, hwE, rfl⟩
          · exact (hxUc z.2).elim
          · exact Or.inr ⟨⟨y, hyUc⟩, hE2_cl hwE hadj2, rfl⟩
      · rintro x (⟨z, hzE, rfl⟩ | ⟨w, hwE, rfl⟩)
        · obtain ⟨hq0, hnc⟩ := hE1_mem z hzE
          exact ⟨hq0, (ncard_neighborSet_partitionUnion_of_mem F₁ F₂ z).trans hnc⟩
        · obtain ⟨hq0, hnc⟩ := hE2_mem w hwE
          exact ⟨hq0, (ncard_neighborSet_partitionUnion_of_mem_compl F₁ F₂ w).trans hnc⟩
      · intro x hxE
        by_cases hxU : x ∈ U
        · let z : U := ⟨x, hxU⟩
          have hzE : z ∉ E₁ := fun hz ↦ hxE (Or.inl ⟨z, hz, rfl⟩)
          rw [show x = z.1 from rfl, ncard_neighborSet_partitionUnion_of_mem F₁ F₂ z]
          exact hE1_nmem z hzE
        · let w : ↑Uᶜ := ⟨x, hxU⟩
          have hwE : w ∉ E₂ := fun hw ↦ hxE (Or.inr ⟨w, hw, rfl⟩)
          rw [show x = w.1 from rfl, ncard_neighborSet_partitionUnion_of_mem_compl F₁ F₂ w]
          exact hE2_nmem w hwE

/-- **Middle-band case of Kano's component-regular `{k - 1, k}`-factor theorem**: if `G` is a
finite `(2 * r + 1)`-regular simple graph, `3 ≤ k`, `3 * k ≤ 2 * (2 * r + 1)`, and `2 * r + 1` is
at most `3 * d` where `d` is the odd integer in `{k - 1, k}`, then `G` admits a component-regular
`{k - 1, k}`-factor. -/
theorem exists_isComponentRegularFactor_kano_middle_band {V : Type u} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {r k : ℕ}
    (hk3 : 3 ≤ k) (hbound : 3 * k ≤ 2 * (2 * r + 1))
    (hmid : 2 * r + 1 ≤ 3 * (if k % 2 = 1 then k else k - 1))
    (hreg : G.IsRegularOfDegree (2 * r + 1)) :
    ∃ F : SimpleGraph V, G.IsComponentRegularFactor F (k - 1) k := by
  let R := 2 * r + 1
  let d := if k % 2 = 1 then k else k - 1
  let m := if k % 2 = 1 then (k - 1) / 2 else k / 2
  have hd_odd : Odd d := by
    dsimp [d]; split_ifs with hk_mod
    · exact Nat.odd_iff.mpr hk_mod
    · exact Nat.odd_iff.mpr (by omega)
  have hd3 : 3 ≤ d := by dsimp [d]; split_ifs <;> omega
  have hm_pos : 0 < m := by dsimp [m]; split_ifs <;> omega
  have hmR : 3 * m ≤ R := by dsimp [m, R]; split_ifs <;> omega
  have hdR : 3 * d ≤ 2 * R := by dsimp [d, R]; split_ifs <;> omega
  have hde_bounds : (k - 1 ≤ d ∧ d ≤ k) ∧ (k - 1 ≤ 2 * m ∧ 2 * m ≤ k) := by
    dsimp [d, m]; split_ifs <;> omega
  obtain ⟨F, E, hFG, hE_cl, hE_mem, hE_nmem⟩ :=
    exists_pendingBridge_subgraph_middle_band (H := G) (p := fun _ ↦ 0) ⟨r, rfl⟩ hd_odd hd3
      hm_pos hmR hmid hdR (fun x ↦ hreg x)
  refine ⟨F, ⟨isGFFactor_iff.mpr ⟨hFG, fun v ↦ ?_⟩,
    isComponentRegularNcard_of_adj fun u v huv ↦ ?_⟩⟩
  · by_cases hvE : v ∈ E
    · rw [(hE_mem v hvE).2]; exact hde_bounds.2
    · have hv_d := hE_nmem v hvE
      have heq : (F.neighborSet v).ncard = d := by omega
      rw [heq]; exact hde_bounds.1
  · by_cases huE : u ∈ E
    · have hvE : v ∈ E := hE_cl huE huv
      rw [(hE_mem u huE).2, (hE_mem v hvE).2]
    · have hvE : v ∉ E := fun hv ↦ huE (hE_cl hv huv.symm)
      have hu_d := hE_nmem u huE
      have hv_d := hE_nmem v hvE
      omega

end MiddleBandInduction

section KanoTheorem

universe u

/-- **Kano's component-regular `{k - 1, k}`-factor theorem** (Kano, 1986): every finite
`(2 * r + 1)`-regular simple graph (`0 < r`) contains a component-regular `{k - 1, k}`-factor for
every integer `k` satisfying `0 < k` and `3 * k ≤ 2 * (2 * r + 1)`. -/
theorem exists_isComponentRegularFactor_kano {V : Type u} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {r k : ℕ}
    (hr : 0 < r) (hk : 0 < k) (hbound : 3 * k ≤ 2 * (2 * r + 1))
    (hreg : G.IsRegularOfDegree (2 * r + 1)) :
    ∃ F : SimpleGraph V, G.IsComponentRegularFactor F (k - 1) k := by
  by_cases hk1 : k = 1
  · subst hk1
    have hbot : G.IsKFactor ⊥ 0 := isKFactor_iff.mpr ⟨bot_le, fun _ ↦ by simp⟩
    exact ⟨⊥, hbot.isComponentRegularFactor le_rfl (by decide)⟩
  · by_cases hk2 : k = 2
    · subst hk2
      exact exists_isComponentRegularFactor_one_two_of_isRegularOfDegree (by omega) hreg
    · have hk3 : 3 ≤ k := by omega
      suffices ∀ r₀ : ℕ, 0 < r₀ → 3 * k ≤ 2 * (2 * r₀ + 1) →
          ∀ {W : Type u} [Finite W] {H : SimpleGraph W} [H.LocallyFinite],
            H.IsRegularOfDegree (2 * r₀ + 1) →
            ∃ F : SimpleGraph W, H.IsComponentRegularFactor F (k - 1) k from
        this r hr hbound hreg
      intro r₀
      refine Nat.strongRecOn r₀ fun r₀ ih hr₀ hbound₀ {W} _ {H} _ hreg₀ ↦ ?_
      classical
      let R := 2 * r₀ + 1
      let d := if k % 2 = 1 then k else k - 1
      by_cases hmid : R ≤ 3 * d
      · exact exists_isComponentRegularFactor_kano_middle_band hk3 hbound₀ hmid hreg₀
      · push Not at hmid
        let m := if k % 2 = 1 then (k - 1) / 2 else k / 2
        have hd3 : 3 ≤ d := by dsimp [d]; split_ifs <;> omega
        have hd_odd : d % 2 = 1 := by dsimp [d]; split_ifs <;> omega
        have hR11 : 11 ≤ R := by dsimp [R] at hmid ⊢; omega
        let R' := if (2 * R / 3) % 2 = 1 then 2 * R / 3 else 2 * R / 3 - 1
        let r' := (R' - 1) / 2
        have hR'_eq : R' = 2 * r' + 1 := by dsimp [r', R', R]; split_ifs <;> omega
        have hr'_pos : 0 < r' := by dsimp [r', R']; split_ifs <;> omega
        have hr'_lt : r' < r₀ := by dsimp [r', R', R]; split_ifs <;> omega
        have hR'3 : 3 ≤ R' := by omega
        have hmid' : R ≤ 3 * (if R' % 2 = 1 then R' else R' - 1) := by
          have hmod : R' % 2 = 1 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ (h hmod).elim]
          dsimp [R', R]; split_ifs <;> omega
        have hdR' : 3 * R' ≤ 2 * R := by dsimp [R', R]; split_ifs <;> omega
        have hbound_kR' : 3 * k ≤ 2 * (2 * r' + 1) := by
          rw [← hR'_eq]
          dsimp [R', R, d] at hmid ⊢
          split_ifs at hmid ⊢ <;> omega
        have hm_le_r' : m ≤ r' := by
          dsimp [m, r', R', R, d] at hmid ⊢
          split_ifs at hmid ⊢ <;> omega
        have hm_bounds : k - 1 ≤ 2 * m ∧ 2 * m ≤ k := by dsimp [m]; split_ifs <;> omega
        obtain ⟨F₀, hF₀⟩ := exists_isComponentRegularFactor_kano_middle_band hR'3 hdR' hmid' hreg₀
        let U : Set W := {w | (F₀.neighborSet w).ncard = R' - 1}
        have hU_cl : ∀ ⦃a b⦄, a ∈ U → F₀.Adj a b → b ∈ U := fun _ _ ha hab ↦
          (hF₀.isComponentRegularNcard.ncard_neighborSet_eq_of_adj hab).symm.trans ha
        have hUc_cl : ∀ ⦃a b⦄, a ∈ Uᶜ → F₀.Adj a b → b ∈ Uᶜ := fun _ _ ha hab hbU ↦
          ha (hU_cl hbU hab.symm)
        let K₁ : SimpleGraph U := F₀.induce U
        let K₂ : SimpleGraph ↑Uᶜ := F₀.induce Uᶜ
        let _ : K₁.LocallyFinite := fun z ↦ Fintype.ofFinite _
        let _ : K₂.LocallyFinite := fun w ↦ Fintype.ofFinite _
        have hK₁_reg : K₁.IsRegularOfDegree (2 * r') := fun z ↦ by
          rw [← K₁.ncard_neighborSet, ncard_neighborSet_induce_of_closed hU_cl z]
          have hzU : (F₀.neighborSet z.1).ncard = R' - 1 := z.2
          omega
        have hK₂_reg : K₂.IsRegularOfDegree (2 * r' + 1) := fun w ↦ by
          rw [← K₂.ncard_neighborSet, ncard_neighborSet_induce_of_closed hUc_cl w]
          have hw_lo := hF₀.le_ncard_neighborSet w.1
          have hw_hi := hF₀.ncard_neighborSet_le w.1
          have hw_ne : (F₀.neighborSet w.1).ncard ≠ R' - 1 := w.2
          omega
        obtain ⟨F₁, hF₁⟩ := exists_isKFactor_two_mul_of_isRegularOfDegree_two_mul hm_le_r' hK₁_reg
        have hF₁_comp : (H.induce U).IsComponentRegularFactor F₁ (k - 1) k :=
          (hF₁.isComponentRegularFactor hm_bounds.1 hm_bounds.2).mono
            (fun a b hab ↦ hF₀.le hab)
        obtain ⟨F₂, hF₂⟩ := ih r' hr'_lt hr'_pos hbound_kR' hK₂_reg
        have hF₂_comp : (H.induce Uᶜ).IsComponentRegularFactor F₂ (k - 1) k :=
          hF₂.mono (fun a b hab ↦ hF₀.le hab)
        exact ⟨partitionUnion U F₁ F₂, isComponentRegularFactor_partitionUnion hF₁_comp hF₂_comp⟩

/-- Every finite `(2 * r + 1)`-regular simple graph with `2 ≤ r` contains a component-regular
`{2, 3}`-factor. -/
theorem exists_isComponentRegularFactor_two_three_of_isRegularOfDegree_odd {V : Type u}
    [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hr : 2 ≤ r)
    (hreg : G.IsRegularOfDegree (2 * r + 1)) :
    ∃ F : SimpleGraph V, G.IsComponentRegularFactor F 2 3 :=
  exists_isComponentRegularFactor_kano (k := 3) (by omega) (by decide) (by omega) hreg

end KanoTheorem

section Examples

/-- The `5`-regular complete graph `K₆` (`r = 2`, `k = 3`, `3 * 3 ≤ 2 * 5`) admits a
component-regular `{2, 3}`-factor. -/
theorem exists_isComponentRegularFactor_two_three_top_fin_six :
    ∃ F : SimpleGraph (Fin 6), (⊤ : SimpleGraph (Fin 6)).IsComponentRegularFactor F 2 3 := by
  have hreg : (⊤ : SimpleGraph (Fin 6)).IsRegularOfDegree (2 * 2 + 1) := fun v ↦ by
    simp [IsRegularOfDegree.top v]
  exact exists_isComponentRegularFactor_two_three_of_isRegularOfDegree_odd (by decide) hreg

/-- The `11`-regular complete graph `K₁₂` (`r = 5`, `k = 3`, where `3 * 3 < 11`) admits a
component-regular `{2, 3}`-factor. -/
theorem exists_isComponentRegularFactor_two_three_top_fin_twelve :
    ∃ F : SimpleGraph (Fin 12), (⊤ : SimpleGraph (Fin 12)).IsComponentRegularFactor F 2 3 := by
  have hreg : (⊤ : SimpleGraph (Fin 12)).IsRegularOfDegree (2 * 5 + 1) := fun v ↦ by
    simp [IsRegularOfDegree.top v]
  exact exists_isComponentRegularFactor_two_three_of_isRegularOfDegree_odd (by decide) hreg

private def petalAdj (a b : Nat) : Bool :=
  (a == 0 && (b == 3 || b == 4)) ||
  (a == 3 && (b == 0 || b == 1 || b == 2)) ||
  (a == 4 && (b == 0 || b == 1 || b == 2)) ||
  (a == 1 && (b == 2 || b == 3 || b == 4)) ||
  (a == 2 && (b == 1 || b == 3 || b == 4))

private def cubicBridgeAdj (u v : Fin 16) : Bool :=
  let a := u.1
  let b := v.1
  (a == 0 && (b == 1 || b == 6 || b == 11)) ||
  (b == 0 && (a == 1 || a == 6 || a == 11)) ||
  (1 ≤ a && a ≤ 5 && 1 ≤ b && b ≤ 5 && petalAdj (a - 1) (b - 1)) ||
  (6 ≤ a && a ≤ 10 && 6 ≤ b && b ≤ 10 && petalAdj (a - 6) (b - 6)) ||
  (11 ≤ a && a ≤ 15 && 11 ≤ b && b ≤ 15 && petalAdj (a - 11) (b - 11))

/-- Petersen–Sylvester cubic graph on `16` vertices with three bridges: a `3`-regular graph
(`r = 1`) that admits neither a `1`-factor nor a `2`-factor, yet admits a component-regular
`{1, 2}`-factor by Kano's theorem. -/
theorem exists_isComponentRegularFactor_one_two_cubic_fin_sixteen :
    ∃ G : SimpleGraph (Fin 16), (∀ v, (G.neighborSet v).ncard = 3) ∧
      (¬ ∃ F, G.IsKFactor F 1) ∧ (¬ ∃ F, G.IsKFactor F 2) ∧
      ∃ F, G.IsComponentRegularFactor F 1 2 := by
  classical
  have hsymm : ∀ u v : Fin 16, cubicBridgeAdj u v = cubicBridgeAdj v u := by decide
  have hloopless : ∀ u : Fin 16, cubicBridgeAdj u u = false := by decide
  let G : SimpleGraph (Fin 16) :=
    { Adj := fun u v ↦ cubicBridgeAdj u v = true
      symm := ⟨fun u v h ↦ by rw [hsymm v u]; exact h⟩
      loopless := ⟨fun u h ↦ by rw [hloopless u] at h; exact Bool.false_ne_true h⟩ }
  let _ : DecidableRel G.Adj := fun u v ↦ inferInstanceAs (Decidable (cubicBridgeAdj u v = true))
  have hdeg_decide : ∀ v : Fin 16, (Finset.univ.filter (cubicBridgeAdj v · = true)).card = 3 := by
    decide
  have hreg : G.IsRegularOfDegree 3 := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have heq : G.neighborFinset v = Finset.univ.filter (cubicBridgeAdj v · = true) := by
      ext w; simp [mem_neighborFinset, G]
    rw [heq, hdeg_decide v]
  have hncard3 : ∀ v : Fin 16, (G.neighborSet v).ncard = 3 := fun v ↦
    (G.ncard_neighborSet v).trans (hreg v)
  have petal_cut : ∀ (P : Finset (Fin 16)) (u₀ : Fin 16),
      P.card = 5 → u₀ ∈ P → (0 : Fin 16) ∉ P →
      (∀ z : Fin 16, ∀ w : Fin 16, z ∈ P → w ∉ P → cubicBridgeAdj z w = true → z = u₀ ∧ w = 0) →
      ∀ {F : SimpleGraph (Fin 16)} {k : ℕ}, G.IsKFactor F k →
        (k = 1 → F.Adj 0 u₀) ∧ (k = 2 → ¬ F.Adj 0 u₀) := by
    intro P u₀ hPcard hu₀P h0P hPuniq F k hFk
    let _ : F.LocallyFinite := fun _ ↦ Fintype.ofFinite _
    have hsum_F : ∑ z ∈ P, F.degree z = 5 * k := by
      have hdegk : ∀ z ∈ P, F.degree z = k := fun z _ ↦ by
        rw [← F.ncard_neighborSet, hFk.ncard_neighborSet]
      rw [Finset.sum_congr rfl hdegk, Finset.sum_const, hPcard, smul_eq_mul]
    have hsplit : ∑ z ∈ P, F.degree z =
        F.orderedEdgeCount' (P : Set (Fin 16)) (P : Set (Fin 16)) +
          F.orderedEdgeCount' (P : Set (Fin 16)) (P : Set (Fin 16))ᶜ := by
      rw [← F.orderedEdgeCount_univ_right P, ← Set.union_compl_self (P : Set (Fin 16)),
        F.orderedEdgeCount_union_right (P : Set (Fin 16)) disjoint_compl_right]
    obtain ⟨m_ev, hm_ev⟩ := F.even_orderedEdgeCount_self (P : Set (Fin 16))
    have hcross : F.orderedEdgeCount' (P : Set (Fin 16)) (P : Set (Fin 16))ᶜ =
        if F.Adj 0 u₀ then 1 else 0 := by
      split_ifs with hadj0
      · have hset : {q : Fin 16 × Fin 16 | q.1 ∈ (P : Set (Fin 16)) ∧
            q.2 ∈ (P : Set (Fin 16))ᶜ ∧ F.Adj q.1 q.2} = {(u₀, 0)} := by
          ext ⟨z, w⟩
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_compl_iff, Set.mem_singleton_iff,
            Prod.mk.injEq]
          exact ⟨fun ⟨hz, hw, hzw⟩ ↦ hPuniq z w hz hw (hFk.le hzw),
            fun ⟨hz, hw⟩ ↦ by subst hz hw; exact ⟨hu₀P, h0P, hadj0.symm⟩⟩
        rw [orderedEdgeCount_def', hset, Set.ncard_singleton]
      · have hset : {q : Fin 16 × Fin 16 | q.1 ∈ (P : Set (Fin 16)) ∧
            q.2 ∈ (P : Set (Fin 16))ᶜ ∧ F.Adj q.1 q.2} = ∅ := by
          ext ⟨z, w⟩
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_compl_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hz hw hzw
          obtain ⟨rfl, rfl⟩ := hPuniq z w hz hw (hFk.le hzw)
          exact hadj0 hzw.symm
        rw [orderedEdgeCount_def', hset, Set.ncard_empty]
    refine ⟨fun hk1 ↦ ?_, fun hk2 ↦ ?_⟩
    · by_contra hnadj
      rw [ite_eq_right_iff.mpr fun h ↦ (hnadj h).elim] at hcross
      omega
    · intro hadj
      rw [ite_eq_left_iff.mpr fun h ↦ (h hadj).elim] at hcross
      omega
  let P₁ : Finset (Fin 16) := {1, 2, 3, 4, 5}
  let P₂ : Finset (Fin 16) := {6, 7, 8, 9, 10}
  let P₃ : Finset (Fin 16) := {11, 12, 13, 14, 15}
  have hP₁_u : ∀ z : Fin 16, ∀ w : Fin 16, z ∈ P₁ → w ∉ P₁ →
      cubicBridgeAdj z w = true → z = 1 ∧ w = 0 := by decide
  have hP₂_u : ∀ z : Fin 16, ∀ w : Fin 16, z ∈ P₂ → w ∉ P₂ →
      cubicBridgeAdj z w = true → z = 6 ∧ w = 0 := by decide
  have hP₃_u : ∀ z : Fin 16, ∀ w : Fin 16, z ∈ P₃ → w ∉ P₃ →
      cubicBridgeAdj z w = true → z = 11 ∧ w = 0 := by decide
  have h0_nbrs : ∀ w : Fin 16, cubicBridgeAdj 0 w = true → w = 1 ∨ w = 6 ∨ w = 11 := by decide
  refine ⟨G, hncard3, ?_, ?_,
    exists_isComponentRegularFactor_kano (r := 1) (k := 2) (by decide) (by decide) (by decide)
      hreg⟩
  · rintro ⟨F, hF1⟩
    have ha1 := (petal_cut P₁ 1 (by decide) (by decide) (by decide) hP₁_u hF1).1 rfl
    have ha6 := (petal_cut P₂ 6 (by decide) (by decide) (by decide) hP₂_u hF1).1 rfl
    have ha11 := (petal_cut P₃ 11 (by decide) (by decide) (by decide) hP₃_u hF1).1 rfl
    let T3 : Finset (Fin 16) := {1, 6, 11}
    have hsub : (T3 : Set (Fin 16)) ⊆ F.neighborSet 0 := by
      intro w hw
      simp only [T3, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hle : 3 ≤ (F.neighborSet 0).ncard := by
      have hc : (T3 : Set (Fin 16)).ncard = 3 := by
        rw [Set.ncard_coe_finset]; decide
      rw [← hc]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hnc1 := hF1.ncard_neighborSet 0
    omega
  · rintro ⟨F, hF2⟩
    have hn1 := (petal_cut P₁ 1 (by decide) (by decide) (by decide) hP₁_u hF2).2 rfl
    have hn6 := (petal_cut P₂ 6 (by decide) (by decide) (by decide) hP₂_u hF2).2 rfl
    have hn11 := (petal_cut P₃ 11 (by decide) (by decide) (by decide) hP₃_u hF2).2 rfl
    have hempty : F.neighborSet 0 = ∅ := by
      ext w; simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      rcases h0_nbrs w (hF2.le hadj) with rfl | rfl | rfl
      exacts [hn1 hadj, hn6 hadj, hn11 hadj]
    have hnc2 := hF2.ncard_neighborSet 0
    rw [hempty, Set.ncard_empty] at hnc2
    omega

/-- The `3`-regular complete graph `K₄` admits no component-regular `{4, 5}`-factor, since every
vertex has degree `3 < 4`. -/
theorem not_exists_isComponentRegularFactor_four_five_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree (2 * 1 + 1) ∧
      ¬ ∃ F : SimpleGraph (Fin 4),
          (⊤ : SimpleGraph (Fin 4)).IsComponentRegularFactor F 4 5 := by
  refine ⟨fun v ↦ by simp [IsRegularOfDegree.top v], ?_⟩
  rintro ⟨F, hF⟩
  have h4 : 4 ≤ (F.neighborSet 0).ncard := hF.le_ncard_neighborSet 0
  have hle : (F.neighborSet 0).ncard ≤ ((⊤ : SimpleGraph (Fin 4)).neighborSet 0).ncard :=
    Set.ncard_le_ncard (neighborSet_mono hF.le 0) (Set.toFinite _)
  rw [(⊤ : SimpleGraph (Fin 4)).ncard_neighborSet 0, IsRegularOfDegree.top 0] at hle
  simp at hle
  omega

end Examples

end SimpleGraph
