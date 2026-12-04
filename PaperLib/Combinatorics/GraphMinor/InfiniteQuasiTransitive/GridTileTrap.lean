/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.OneEndedSeparators
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TileWings

import PaperLib.Combinatorics.SimpleGraph.InfiniteGraph.Ends

/-!
# Isolated Tile Pigeonhole, Trapped Disk Geometry, and Four-Spoke Barrier

Under standard Lean axioms, this module develops the isolation pigeonhole, trapped-disk geometry,
four-spoke barrier, and exterior wing separation for concentric rings `tileRing R L r hr` built
from `(2 * S + 3)`-tuples of comb layers on a grid of `(2 * m + 1) * (2 * S + 3)` pairwise
vertex-disjoint rays in a locally finite, one-ended simple graph:

1. **Separated blocks and isolation pigeonhole**:
   - `PaperLib.SimpleGraph.tileRing_disjoint_of_block_lt` and
     `PaperLib.SimpleGraph.tileRing_subset_U_otherBlock`: outer tile rings from separated layer
     blocks are disjoint and mutually exterior in `uniqueInfiniteComp`.
   - `PaperLib.SimpleGraph.exists_isolated_tile`: constructs a `(2 * S + 3)`-layer tile avoiding a
     finite set `F` whose trapped interior inside `uniqueInfiniteComp G h1 F hF` has no vertex
     adjacent to `F`.
2. **Concentric ring separation and trapped-disk distance bounds**:
   - `PaperLib.SimpleGraph.tileRing_subset_U_of_lt`, `PaperLib.SimpleGraph.center_notMem_tileRing`,
     `PaperLib.SimpleGraph.walk_length_ge_of_trapped`, and
     `PaperLib.SimpleGraph.inner_ring_subset_trappedDisk`: nested separation of concentric rings,
     walk-length lower bounds from the tile center to any concentric ring, and containment of inner
     rings in the trapped disk.
   - `PaperLib.SimpleGraph.graphBall_subset_trappedDisk` and
     `PaperLib.SimpleGraph.graphBall_notMem_U_of_le`: containment of closed combinatorial balls
     around the tile center inside the isolated trapped disk and exclusion from outer infinite
     components.
3. **Four-spoke barrier and exterior separation**:
   - `PaperLib.SimpleGraph.exists_four_spokes`: builds four pairwise vertex-disjoint connected
     spokes inside the union of the trapped disk and outer ring, connecting an inner ring to the
     four cardinal outer terminals.
   - `PaperLib.SimpleGraph.wings_subset_U_outer` and
     `PaperLib.SimpleGraph.otherCol_disj_trappedDisk_union`: exteriority of all four external tile
     wings in `uniqueInfiniteComp` and disjointness of all rays in columns other than `m` from the
     trapped disk union.

## Main results

* `PaperLib.SimpleGraph.tileRing_disjoint_of_block_lt`
* `PaperLib.SimpleGraph.tileRing_subset_U_otherBlock`
* `PaperLib.SimpleGraph.exists_isolated_tile`
* `PaperLib.SimpleGraph.tileRing_subset_U_of_lt`
* `PaperLib.SimpleGraph.center_notMem_tileRing`
* `PaperLib.SimpleGraph.walk_length_ge_of_trapped`
* `PaperLib.SimpleGraph.inner_ring_subset_trappedDisk`
* `PaperLib.SimpleGraph.exists_four_spokes`
* `PaperLib.SimpleGraph.graphBall_subset_trappedDisk`
* `PaperLib.SimpleGraph.graphBall_notMem_U_of_le`
* `PaperLib.SimpleGraph.wings_subset_U_outer`
* `PaperLib.SimpleGraph.otherCol_disj_trappedDisk_union`

## References

* R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics **173**, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`, Chapter 8 (Infinite Graphs).
* R. Halin, *Über die Maximalzahl fremder unendlicher Wege in Graphen*, Math. Nachr. **30**
  (1965), 63–85, `doi:10.1002/mana.19650300106`.
* C. Thomassen, *Planarity and duality of finite and infinite graphs*, J. Combin. Theory Ser. B
  **29** (1980), 244–271, `doi:10.1016/0095-8956(80)90083-0`.
* P. D. Seymour, *Disjoint paths in graphs*, Discrete Math. **29** (1980), 293–309,
  `doi:10.1016/0012-365x(80)90158-2`.

## Tags

one-ended graph, comb layer, tile ring, isolation pigeonhole, graph ball, disjoint spokes
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

/-! ### 1. Separated Layer Blocks and Isolation Pigeonhole -/

section IsolationAndPigeonhole

variable {V : Type u}

/-- Two consecutive blocks of `2 * S + 3` strictly ordered, pairwise disjoint comb layers have
disjoint outer rings `tileRing R L₁ S le_rfl` and `tileRing R L₂ S le_rfl`. -/
lemma tileRing_disjoint_of_block_lt {G : SimpleGraph V} {m S : ℕ} (hS : 1 ≤ S)
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L₁ L₂ : Fin (2 * S + 3) → CombLayer G R}
    (hord₁ : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L₁ t₁).hi + 1 < (L₁ t₂).lo)
    (hord₂ : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L₂ t₁).hi + 1 < (L₂ t₂).lo)
    (hgap : (L₁ ⟨2 * S + 2, by omega⟩).hi + 1 < (L₂ ⟨0, by omega⟩).lo)
    (hdisj : ∀ t₁ t₂, Disjoint (L₁ t₁).verts (L₂ t₂).verts) :
    Disjoint (tileRing R L₁ S le_rfl) (tileRing R L₂ S le_rfl) := by
  have h1a := hord₁ ⟨S + 1 - S, by omega⟩ ⟨2 * S + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h1b := hord₁ ⟨S + 1 + S, by omega⟩ ⟨2 * S + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2a := hord₂ ⟨0, by omega⟩ ⟨S + 1 - S, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2b := hord₂ ⟨0, by omega⟩ ⟨S + 1 + S, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h0lo := (L₂ ⟨0, by omega⟩).lo_le_hi
  have hlast := (L₁ ⟨2 * S + 2, by omega⟩).lo_le_hi
  have hseg_disj : ∀ (i j : Fin ((2 * m + 1) * (2 * S + 3))),
      Disjoint (raySeg (R i) (L₁ ⟨S + 1 - S, by omega⟩).lo (L₁ ⟨S + 1 + S, by omega⟩).hi)
        (raySeg (R j) (L₂ ⟨S + 1 - S, by omega⟩).lo (L₂ ⟨S + 1 + S, by omega⟩).hi) := by
    intro i j
    rw [Set.disjoint_left]
    rintro _ ⟨n₁, -, hhi₁, rfl⟩ ⟨n₂, hlo₂, -, heq⟩
    by_cases hij : i = j
    · subst hij; have := (R i).injective heq; omega
    · exact Set.disjoint_left.mp (hR hij) ⟨n₁, rfl⟩ ⟨n₂, heq⟩
  have hL1_seg2 : ∀ (t : Fin (2 * S + 3)) (j : Fin ((2 * m + 1) * (2 * S + 3))),
      (L₁ t).hi < (L₂ ⟨S + 1 - S, by omega⟩).lo →
      Disjoint (L₁ t).verts
        (raySeg (R j) (L₂ ⟨S + 1 - S, by omega⟩).lo (L₂ ⟨S + 1 + S, by omega⟩).hi) := by
    intro t j hlt
    rw [Set.disjoint_left]
    rintro _ hv ⟨n, hlo, -, rfl⟩
    have := ((L₁ t).verts_inter_ray hv).2
    omega
  have hseg1_L2 : ∀ (i : Fin ((2 * m + 1) * (2 * S + 3))) (t : Fin (2 * S + 3)),
      (L₁ ⟨S + 1 + S, by omega⟩).hi < (L₂ t).lo →
      Disjoint (raySeg (R i) (L₁ ⟨S + 1 - S, by omega⟩).lo (L₁ ⟨S + 1 + S, by omega⟩).hi)
        (L₂ t).verts := by
    intro i t hlt
    rw [Set.disjoint_left]
    rintro _ ⟨n, -, hhi, rfl⟩ hv
    have := ((L₂ t).verts_inter_ray hv).1
    omega
  refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
    ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨(hdisj _ _).mono ((L₁ _).horizInterval_subset_verts _ _)
          ((L₂ _).horizInterval_subset_verts _ _),
        (hdisj _ _).mono ((L₁ _).horizInterval_subset_verts _ _)
          ((L₂ _).horizInterval_subset_verts _ _)⟩,
      (hL1_seg2 _ _ (by omega)).mono_left ((L₁ _).horizInterval_subset_verts _ _)⟩,
      (hL1_seg2 _ _ (by omega)).mono_left ((L₁ _).horizInterval_subset_verts _ _)⟩
  · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨(hdisj _ _).mono ((L₁ _).horizInterval_subset_verts _ _)
          ((L₂ _).horizInterval_subset_verts _ _),
        (hdisj _ _).mono ((L₁ _).horizInterval_subset_verts _ _)
          ((L₂ _).horizInterval_subset_verts _ _)⟩,
      (hL1_seg2 _ _ (by omega)).mono_left ((L₁ _).horizInterval_subset_verts _ _)⟩,
      (hL1_seg2 _ _ (by omega)).mono_left ((L₁ _).horizInterval_subset_verts _ _)⟩
  · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨(hseg1_L2 _ _ (by omega)).mono_right ((L₂ _).horizInterval_subset_verts _ _),
        (hseg1_L2 _ _ (by omega)).mono_right ((L₂ _).horizInterval_subset_verts _ _)⟩,
      hseg_disj _ _⟩, hseg_disj _ _⟩
  · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨(hseg1_L2 _ _ (by omega)).mono_right ((L₂ _).horizInterval_subset_verts _ _),
        (hseg1_L2 _ _ (by omega)).mono_right ((L₂ _).horizInterval_subset_verts _ _)⟩,
      hseg_disj _ _⟩, hseg_disj _ _⟩

/-- For two vertex-disjoint outer tile rings from separated layer blocks, each outer ring lies
inside the unique infinite component of the complement of the other outer ring plus `F`. -/
lemma tileRing_subset_U_otherBlock {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {m S : ℕ} (hS : 1 ≤ S)
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    {L₁ L₂ : Fin (2 * S + 3) → CombLayer G R}
    (hlo₁ : ∀ t, n₀ + 1 < (L₁ t).lo)
    (hord₁ : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L₁ t₁).hi + 1 < (L₁ t₂).lo)
    (hdisjF₁ : ∀ t, Disjoint (L₁ t).verts F)
    (hdisjC : Disjoint (tileRing R L₁ S le_rfl) (tileRing R L₂ S le_rfl))
    (hdisjL : ∀ t₁ t₂, Disjoint (L₁ t₁).verts (L₂ t₂).verts)
    (hmid_gap : (L₁ ⟨S + 1, by omega⟩).hi < (L₂ ⟨S + 1 - S, by omega⟩).lo ∨
      (L₂ ⟨S + 1 + S, by omega⟩).hi < (L₁ ⟨S + 1, by omega⟩).lo) :
    tileRing R L₁ S le_rfl ⊆
      uniqueInfiniteComp G h1 (tileRing R L₂ S le_rfl ∪ F)
        ((tileRing_finite R L₂ S le_rfl).union hF) := by
  let oW := colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega)
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - S) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + S) (by omega)
  let tTop : Fin (2 * S + 3) := ⟨S + 1 - S, by omega⟩
  let tMid : Fin (2 * S + 3) := ⟨S + 1, by omega⟩
  let tBot : Fin (2 * S + 3) := ⟨S + 1 + S, by omega⟩
  let tailW : Set V := {v : V | ∃ n, (L₁ tMid).lo - 1 < n ∧ (R oW).1 n = v}
  let A : Set V := tileRing R L₁ S le_rfl ∪ (L₁ tMid).horizInterval oW oL ∪ tailW
  have h1' := hord₁ ⟨S + 1 - S, by omega⟩ ⟨S + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2' := hord₁ ⟨S + 1, by omega⟩ ⟨S + 1 + S, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h3' := (L₁ ⟨S + 1 - S, by omega⟩).lo_le_hi
  have h4' := (L₁ ⟨S + 1, by omega⟩).lo_le_hi
  have h5' := (L₁ ⟨S + 1 + S, by omega⟩).lo_le_hi
  have h6' := hlo₁ ⟨S + 1, by omega⟩
  have hWL : oW.1 ≤ oL.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hconnA : (G.induce A).Connected := by
    have hc1 := tileRing_connected R L₁ (fun a b h ↦ Nat.lt_of_succ_lt (hord₁ a b h)) S hS le_rfl
    have hc2 := (L₁ tMid).horizInterval_connected hWL
    have hu1 := connected_induce_union_of_inter hc1 hc2
      ⟨(R oL).1 (L₁ tMid).lo,
        .inl (.inr ⟨(L₁ tMid).lo, by dsimp [tMid]; omega, by dsimp [tMid]; omega, rfl⟩),
        .inl (Set.mem_iUnion.mpr ⟨⟨oL, hWL, le_rfl⟩,
          (L₁ tMid).raySeg_sub_node oL ⟨_, le_rfl, h4', rfl⟩⟩)⟩
    exact connected_induce_union_of_inter hu1 (rayTail_connected (R oW) ((L₁ tMid).lo - 1))
      ⟨(R oW).1 (L₁ tMid).lo,
        .inr (.inl (Set.mem_iUnion.mpr ⟨⟨oW, le_rfl, hWL⟩,
          (L₁ tMid).raySeg_sub_node oW ⟨_, le_rfl, h4', rfl⟩⟩)),
        ⟨(L₁ tMid).lo, by dsimp [tMid]; omega, rfl⟩⟩
  have hinfA : A.Infinite :=
    (rayTail_infinite (R oW) ((L₁ tMid).lo - 1)).mono Set.subset_union_right
  have hdisjA : Disjoint A (tileRing R L₂ S le_rfl ∪ F) := by
    rw [Set.disjoint_union_left, Set.disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Set.disjoint_union_right.mpr ⟨hdisjC, tileRing_disj_F hlo₁ hdisjF₁ hF_tail S le_rfl⟩
    · refine Set.disjoint_union_right.mpr ⟨?_,
        (hdisjF₁ tMid).mono_left ((L₁ tMid).horizInterval_subset_verts oW oL)⟩
      refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
        ⟨Set.disjoint_union_right.mpr
          ⟨(hdisjL tMid tTop).mono ((L₁ tMid).horizInterval_subset_verts _ _)
              ((L₂ tTop).horizInterval_subset_verts _ _),
            (hdisjL tMid tBot).mono ((L₁ tMid).horizInterval_subset_verts _ _)
              ((L₂ tBot).horizInterval_subset_verts _ _)⟩,
          ?_⟩, ?_⟩
      · rw [Set.disjoint_left]
        rintro _ hv ⟨n, hnlo, hnhi, rfl⟩
        have hn := (L₁ tMid).horizInterval_inter_ray hv
        dsimp only [tMid] at hn
        rcases hmid_gap with hlt | hgt <;> omega
      · exact ((L₁ tMid).horizInterval_disj_ray (i := oW) (j := oL) (k := oR)
          (.inr (colRay_lt_of_offset_lt _ _ _ (by omega)))).mono_right
          (raySeg_subset_range _ _ _)
    · refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact (tileRing_disjoint_ray hR L₂ le_rfl (k := oW)
          (.inl (colRay_lt_of_offset_lt _ _ _ (by omega)))).symm.mono_left
          (rayTail_subset_range _ _)
      · rw [Set.disjoint_left]
        rintro _ ⟨n, hn, rfl⟩ hf
        dsimp only [tMid] at hn
        exact hF_tail oW n (by omega) hf
  have hsub := subset_uniqueInfiniteComp_of_infinite_connected h1
    ((tileRing_finite R L₂ S le_rfl).union hF) hdisjA hconnA hinfA
  exact fun v hv ↦ hsub (.inl (.inl hv))

/-- **Isolation Pigeonhole**: builds a `(2 * S + 3)`-layer tile avoiding finite `F` whose outer
ring trapped interior intersected with `uniqueInfiniteComp G h1 F hF` has no vertex adjacent to
`F`. -/
theorem exists_isolated_tile {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {m S : ℕ} (hS : 1 ≤ S)
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    (hcofinal : ∀ (K : Set V), K.Finite → ∀ n : ℕ,
      ∃ L : CombLayer G R, n ≤ L.lo ∧ Disjoint L.verts K)
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F) :
    ∃ L : Fin (2 * S + 3) → CombLayer G R,
      (∀ t, n₀ + 1 < (L t).lo) ∧
      (∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo) ∧
      Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts) ∧
      (∀ t, Disjoint (L t).verts F) ∧
      (∀ x ∈ ((tileRing R L S le_rfl ∪ F) ∪
          uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F)
            ((tileRing_finite R L S le_rfl).union hF))ᶜ ∩
          uniqueInfiniteComp G h1 F hF,
        ∀ f ∈ F, ¬ G.Adj x f) := by
  classical
  have hN₀_fin := finite_uniqueInfiniteComp_adj h1 hF
  let N : ℕ := hN₀_fin.toFinset.card + 1
  have hN_gt :
      {x : V | x ∈ uniqueInfiniteComp G h1 F hF ∧ ∃ f ∈ F, G.Adj x f}.encard < N := by
    rw [hN₀_fin.encard_eq_coe_toFinset_card]
    exact_mod_cast Nat.lt_succ_self _
  obtain ⟨M, hM_lo, hM_F, hM_ord, hM_pw⟩ :=
    exists_combLayer_chain hcofinal F hF n₀ (N * (2 * S + 3))
  let Lblk : Fin N → Fin (2 * S + 3) → CombLayer G R := fun a t ↦
    M ⟨a.1 * (2 * S + 3) + t.1, by
      have ha : a.1 + 1 ≤ N := a.2
      have hmul : (a.1 + 1) * (2 * S + 3) ≤ N * (2 * S + 3) := Nat.mul_le_mul_right _ ha
      have hadd : (a.1 + 1) * (2 * S + 3) = a.1 * (2 * S + 3) + (2 * S + 3) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega⟩
  have hL_lo : ∀ a t, n₀ + 1 < (Lblk a t).lo := fun a t ↦ hM_lo _
  have hL_F : ∀ a t, Disjoint (Lblk a t).verts F := fun a t ↦ hM_F _
  have hL_ord : ∀ a (t₁ t₂ : Fin (2 * S + 3)), t₁ < t₂ → (Lblk a t₁).hi + 1 < (Lblk a t₂).lo :=
    fun a t₁ t₂ h ↦ hM_ord _ _ (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp h; omega))
  have hL_pw : ∀ a, Pairwise (fun t₁ t₂ ↦ Disjoint (Lblk a t₁).verts (Lblk a t₂).verts) :=
    fun a t₁ t₂ hne ↦ hM_pw fun heq ↦ hne (Fin.ext (by
      have := congrArg Fin.val heq; dsimp at this; omega))
  have hgap : ∀ a b : Fin N, a < b →
      (Lblk a ⟨2 * S + 2, by omega⟩).hi + 1 < (Lblk b ⟨0, by omega⟩).lo := by
    intro a b hab
    refine hM_ord _ _ (Fin.lt_def.mpr (by
      dsimp
      have hlt : a.1 + 1 ≤ b.1 := Fin.lt_def.mp hab
      have hmul : (a.1 + 1) * (2 * S + 3) ≤ b.1 * (2 * S + 3) := Nat.mul_le_mul_right _ hlt
      have hadd : (a.1 + 1) * (2 * S + 3) = a.1 * (2 * S + 3) + (2 * S + 3) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega))
  have hblk_disj : ∀ a b : Fin N, a ≠ b →
      ∀ t₁ t₂, Disjoint (Lblk a t₁).verts (Lblk b t₂).verts := by
    intro a b hab t₁ t₂
    refine hM_pw fun heq ↦ hab (Fin.ext ?_)
    have hval := congrArg Fin.val heq
    dsimp at hval
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have hmul : (a.1 + 1) * (2 * S + 3) ≤ b.1 * (2 * S + 3) := Nat.mul_le_mul_right _ hlt
      have hadd : (a.1 + 1) * (2 * S + 3) = a.1 * (2 * S + 3) + (2 * S + 3) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · have hmul : (b.1 + 1) * (2 * S + 3) ≤ a.1 * (2 * S + 3) := Nat.mul_le_mul_right _ hgt
      have hadd : (b.1 + 1) * (2 * S + 3) = b.1 * (2 * S + 3) + (2 * S + 3) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  have hring_disj : ∀ a b : Fin N, a ≠ b →
      Disjoint (tileRing R (Lblk a) S le_rfl) (tileRing R (Lblk b) S le_rfl) := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact tileRing_disjoint_of_block_lt hS hR (hL_ord a) (hL_ord b) (hgap a b hlt)
        (hblk_disj a b hab)
    · exact (tileRing_disjoint_of_block_lt hS hR (hL_ord b) (hL_ord a) (hgap b a hgt)
        (hblk_disj b a hab.symm)).symm
  have hring_in_U : ∀ ⦃a b : Fin N⦄, a ≠ b →
      tileRing R (Lblk a) S le_rfl ⊆
        uniqueInfiniteComp G h1 (tileRing R (Lblk b) S le_rfl ∪ F)
          ((tileRing_finite R (Lblk b) S le_rfl).union hF) := by
    intro a b hab
    refine tileRing_subset_U_otherBlock h1 hS hR hF hF_tail (hL_lo a) (hL_ord a) (hL_F a)
      (hring_disj a b hab) (hblk_disj a b hab) ?_
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · left
      have h1' := hL_ord a ⟨S + 1, by omega⟩ ⟨2 * S + 2, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega))
      have h2' := hgap a b hlt
      have h3' := hL_ord b ⟨0, by omega⟩ ⟨S + 1 - S, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      have h4' := (Lblk a ⟨2 * S + 2, by omega⟩).lo_le_hi
      have h5' := (Lblk b ⟨0, by omega⟩).lo_le_hi
      omega
    · right
      have h1' := hL_ord b ⟨S + 1 + S, by omega⟩ ⟨2 * S + 2, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega))
      have h2' := hgap b a hgt
      have h3' := hL_ord a ⟨0, by omega⟩ ⟨S + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      have h4' := (Lblk b ⟨2 * S + 2, by omega⟩).lo_le_hi
      have h5' := (Lblk a ⟨0, by omega⟩).lo_le_hi
      omega
  obtain ⟨a, ha_iso⟩ := exists_isolated_separator_of_mutual_inf h1 hF hN_gt
    (fun a ↦ tileRing_finite R (Lblk a) S le_rfl) hring_in_U
  exact ⟨Lblk a, hL_lo a, hL_ord a, hL_pw a, hL_F a, ha_iso⟩

end IsolationAndPigeonhole

/-! ### 2. Trapped Disk Properties, Inner Rings, and Four-Spoke Barrier -/

section TrappedDiskAndSpokes

variable {V : Type u}

/-- For `1 ≤ r₁ < r₂ ≤ S`, the outer concentric ring `tileRing R L r₂ hr2` lies inside
`uniqueInfiniteComp G h1 (tileRing R L r₁ _ ∪ F) _`. -/
lemma tileRing_subset_U_of_lt {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    {r₁ r₂ : ℕ} (hr1 : 1 ≤ r₁) (hlt : r₁ < r₂) (hr2 : r₂ ≤ S) :
    tileRing R L r₂ hr2 ⊆
      uniqueInfiniteComp G h1 (tileRing R L r₁ (by omega) ∪ F)
        ((tileRing_finite R L r₁ (by omega)).union hF) := by
  let oR₂ := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r₂) (by omega)
  let tBot₂ : Fin (2 * S + 3) := ⟨S + 1 + r₂, by omega⟩
  let tail : Set V := {v : V | ∃ n, (L tBot₂).hi - 1 < n ∧ (R oR₂).1 n = v}
  have h1' := hord ⟨S + 1 - r₂, by omega⟩ ⟨S + 1 + r₂, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2' := (L ⟨S + 1 - r₂, by omega⟩).lo_le_hi
  have h3' := (L ⟨S + 1 + r₂, by omega⟩).lo_le_hi
  have h4' := hlo ⟨S + 1 + r₂, by omega⟩
  have hconn : (G.induce (tileRing R L r₂ hr2 ∪ tail)).Connected :=
    connected_induce_union_of_inter
      (tileRing_connected R L (fun a b h ↦ Nat.lt_of_succ_lt (hord a b h)) r₂ (by omega) hr2)
      (rayTail_connected (R oR₂) ((L tBot₂).hi - 1))
      ⟨(R oR₂).1 (L tBot₂).hi, .inr ⟨(L tBot₂).hi, by dsimp [tBot₂]; omega, le_rfl, rfl⟩,
        ⟨(L tBot₂).hi, by dsimp [tBot₂]; omega, rfl⟩⟩
  have hinf : (tileRing R L r₂ hr2 ∪ tail).Infinite :=
    (rayTail_infinite (R oR₂) ((L tBot₂).hi - 1)).mono Set.subset_union_right
  have hdisj : Disjoint (tileRing R L r₂ hr2 ∪ tail) (tileRing R L r₁ (by omega) ∪ F) := by
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨(tileRing_disjoint_of_lt hR (fun a b h ↦ Nat.lt_of_succ_lt (hord a b h)) hpw
        hr1 hlt hr2).symm, tileRing_disj_F hlo hdisjF hF_tail r₂ hr2⟩,
      (tileRing_disjoint_ray hR L (by omega) (k := oR₂)
        (.inr (colRay_lt_of_offset_lt _ _ _ (by omega)))).symm.mono_left (rayTail_subset_range _ _),
      ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨n, hn, rfl⟩ hf
    dsimp only [tBot₂] at hn
    exact hF_tail oR₂ n (by omega) hf
  exact fun v hv ↦ subset_uniqueInfiniteComp_of_infinite_connected h1
    ((tileRing_finite R L r₁ (by omega)).union hF) hdisj hconn hinf (.inl hv)

/-- The tile center vertex `(R (colRay m (S + 1))).1 (L ⟨S + 1, _⟩).lo` does not belong to any
concentric ring `tileRing R L r hr` (`1 ≤ r ≤ S`). -/
lemma center_notMem_tileRing {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ S) :
    (R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1
      (L ⟨S + 1, by omega⟩).lo ∉ tileRing R L r hr := by
  have h1 := hord ⟨S + 1 - r, by omega⟩ ⟨S + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2 := hord ⟨S + 1, by omega⟩ ⟨S + 1 + r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h3 := (L ⟨S + 1, by omega⟩).lo_le_hi
  rintro (((hT | hB) | hL) | hR')
  · have := ((L ⟨S + 1 - r, by omega⟩).horizInterval_inter_ray hT).2.2.2; omega
  · have := ((L ⟨S + 1 + r, by omega⟩).horizInterval_inter_ray hB).2.2.1; omega
  · exact Set.disjoint_left.mp
      (hR (Fin.ne_of_gt (colRay_lt_of_offset_lt (m := m) (W := 2 * S + 3) (c := m)
        (o₁ := S + 1 - r) (o₂ := S + 1) _ _ _ (by omega))))
      ⟨_, rfl⟩ (raySeg_subset_range _ _ _ hL)
  · exact Set.disjoint_left.mp
      (hR (Fin.ne_of_lt (colRay_lt_of_offset_lt (m := m) (W := 2 * S + 3) (c := m)
        (o₁ := S + 1) (o₂ := S + 1 + r) _ _ _ (by omega))))
      ⟨_, rfl⟩ (raySeg_subset_range _ _ _ hR')

/-- Under the trapped hypothesis `htrap`, any walk from the tile center avoiding `F` that reaches
`tileRing R L r hr` has length at least `r`. -/
lemma walk_length_ge_of_trapped {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    (htrap : ∀ (j : ℕ), 1 ≤ j → (hj : j ≤ S) →
      (R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1
        (L ⟨S + 1, by omega⟩).lo ∉
      uniqueInfiniteComp G h1 (tileRing R L j hj ∪ F) ((tileRing_finite R L j hj).union hF))
    {r : ℕ} (hr : r ≤ S) {b : V}
    (p : G.Walk ((R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1
      (L ⟨S + 1, by omega⟩).lo) b)
    (hpF : ∀ z ∈ p.support, z ∉ F) (hb : b ∈ tileRing R L r hr) :
    r ≤ p.length := by
  let C : ℕ → Set V := fun j ↦ if hj : j ≤ S then tileRing R L j hj else ∅
  have hC_fin : ∀ j, 1 ≤ j → j ≤ r → (C j).Finite := fun j _ hjr ↦ by
    simp only [C, dite_eq_left (hjr.trans hr)]
    exact tileRing_finite R L j (hjr.trans hr)
  refine walk_length_ge_of_nested_separators h1 hF hC_fin ?_ ?_ ?_ ?_ ?_ p hpF
  · intro j₁ j₂ hj1 hlt hj2
    simp only [C, dite_eq_left (by omega : j₁ ≤ S), dite_eq_left (by omega : j₂ ≤ S)]
    exact tileRing_disjoint_of_lt hR (fun a b h ↦ Nat.lt_of_succ_lt (hord a b h)) hpw
      hj1 hlt (by omega)
  · intro j hj1 hjr
    simp only [C, dite_eq_left (hjr.trans hr)]
    exact center_notMem_tileRing hR hord hj1 (hjr.trans hr)
  · intro j hj1 hjr
    simp only [C, dite_eq_left (hjr.trans hr)]
    exact htrap j hj1 (hjr.trans hr)
  · intro _
    simp only [C, dite_eq_left hr]
    exact hb
  · intro j hj1 hjr
    simp only [C, dite_eq_left (by omega : j ≤ S)]
    exact tileRing_subset_U_of_lt h1 hR hF hF_tail hlo hord hpw hdisjF hj1 hjr hr hb

/-- Every inner concentric ring `tileRing R L r _` (`1 ≤ r < S`) lies inside the trapped disk of
the outer ring `tileRing R L S le_rfl`. -/
lemma inner_ring_subset_trappedDisk {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    (hvQ_notU : (R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1
      (L ⟨S + 1, by omega⟩).lo ∉
      uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F)
        ((tileRing_finite R L S le_rfl).union hF))
    {r : ℕ} (hr1 : 1 ≤ r) (hrS : r < S) :
    tileRing R L r (le_of_lt hrS) ⊆
      ((tileRing R L S le_rfl ∪ F) ∪
        uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F)
          ((tileRing_finite R L S le_rfl).union hF))ᶜ ∩
      uniqueInfiniteComp G h1 F hF := by
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  let tTop : Fin (2 * S + 3) := ⟨S + 1 - r, by omega⟩
  let tMid : Fin (2 * S + 3) := ⟨S + 1, by omega⟩
  let seg : Set V := raySeg (R oM) (L tTop).lo (L tMid).lo
  have h1' := hord ⟨S + 1 - S, by omega⟩ tTop (Fin.lt_def.mpr (by dsimp [tTop]; omega))
  have h2' := hord tTop tMid (Fin.lt_def.mpr (by dsimp [tTop, tMid]; omega))
  have h3' := hord tMid ⟨S + 1 + S, by omega⟩ (Fin.lt_def.mpr (by dsimp [tMid]; omega))
  have h4' := (L tTop).lo_le_hi
  have h5' := (L tMid).lo_le_hi
  have h6' := hlo tTop
  have h7' := hlo tMid
  have hseg_disj_CS : Disjoint seg (tileRing R L S le_rfl) := by
    refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨n, hnlo, -, rfl⟩ hv
      have := ((L ⟨S + 1 - S, by omega⟩).horizInterval_inter_ray hv).2.2.2; omega
    · rw [Set.disjoint_left]; rintro _ ⟨n, -, hnhi, rfl⟩ hv
      have := ((L ⟨S + 1 + S, by omega⟩).horizInterval_inter_ray hv).2.2.1; omega
    · exact (hR (Fin.ne_of_gt (colRay_lt_of_offset_lt (m := m) (W := 2 * S + 3) (c := m)
        (o₁ := S + 1 - S) (o₂ := S + 1) _ _ _ (by omega)))).mono
        (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
    · exact (hR (Fin.ne_of_lt (colRay_lt_of_offset_lt (m := m) (W := 2 * S + 3) (c := m)
        (o₁ := S + 1) (o₂ := S + 1 + S) _ _ _ (by omega)))).mono
        (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
  have hseg_disj_F : Disjoint seg F := by
    rw [Set.disjoint_left]; rintro _ ⟨n, hnlo, -, rfl⟩ hf; exact hF_tail oM n (by omega) hf
  have hU_conn : (G.induce (tileRing R L r (le_of_lt hrS) ∪ seg)).Connected := by
    have hLMr : (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)).1 ≤ oM.1 :=
      le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
    have hMRr : oM.1 ≤ (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)).1 :=
      le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
    exact connected_induce_union_of_inter
      (tileRing_connected R L (fun a b h ↦ Nat.lt_of_succ_lt (hord a b h)) r hr1 (le_of_lt hrS))
      (connected_induce_raySeg (R oM) (lo := (L tTop).lo) (hi := (L tMid).lo) (by omega))
      ⟨(R oM).1 (L tTop).lo,
        .inl (.inl (.inl (.inl (Set.mem_iUnion.mpr ⟨⟨oM, hLMr, hMRr⟩,
          (L tTop).raySeg_sub_node oM ⟨_, le_rfl, h4', rfl⟩⟩)))),
        ⟨_, le_rfl, by omega, rfl⟩⟩
  have hU_disj : Disjoint (tileRing R L r (le_of_lt hrS) ∪ seg) (tileRing R L S le_rfl ∪ F) := by
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨tileRing_disjoint_of_lt hR (fun a b h ↦ Nat.lt_of_succ_lt (hord a b h)) hpw
        hr1 hrS le_rfl, tileRing_disj_F hlo hdisjF hF_tail r (le_of_lt hrS)⟩,
      hseg_disj_CS, hseg_disj_F⟩
  have hvQ_in_U₀ : (R oM).1 (L tMid).lo ∈ uniqueInfiniteComp G h1 F hF := by
    have htail_disj : Disjoint {v : V | ∃ n, (L tMid).lo - 1 < n ∧ (R oM).1 n = v} F := by
      rw [Set.disjoint_left]; rintro _ ⟨n, hn, rfl⟩ hf; exact hF_tail oM n (by omega) hf
    exact subset_uniqueInfiniteComp_of_infinite_connected h1 hF htail_disj
      (rayTail_connected (R oM) ((L tMid).lo - 1)) (rayTail_infinite (R oM) ((L tMid).lo - 1))
      ⟨(L tMid).lo, by omega, rfl⟩
  have hsub_U₀ := subset_uniqueInfiniteComp_of_connected h1 hF
    (hU_disj.mono_right Set.subset_union_right) hU_conn (.inr ⟨(L tMid).lo, by omega, le_rfl, rfl⟩)
    hvQ_in_U₀
  intro x hx
  refine ⟨fun hbad ↦ ?_, hsub_U₀ (.inl hx)⟩
  rcases hbad with hCF | hxU
  · exact Set.disjoint_left.mp hU_disj (.inl hx) hCF
  · have hsubU := subset_uniqueInfiniteComp_of_connected h1
      ((tileRing_finite R L S le_rfl).union hF) hU_disj hU_conn (.inl hx) hxU
    exact hvQ_notU (hsubU (.inr ⟨(L tMid).lo, by omega, le_rfl, rfl⟩))

/-- Builds four pairwise disjoint connected spokes inside the union of the isolated trapped disk
and outer ring `tileRing R L S le_rfl`, connecting an inner ring `tileRing R L r _` (`1 ≤ r < S`)
to the four cardinal outer terminals. -/
lemma exists_four_spokes {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    (W : TileWings G R L S le_rfl F n₀)
    (hiso : ∀ x ∈ ((tileRing R L S le_rfl ∪ F) ∪
        uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F)
          ((tileRing_finite R L S le_rfl).union hF))ᶜ ∩
        uniqueInfiniteComp G h1 F hF,
      ∀ f ∈ F, ¬ G.Adj x f)
    (hvQ_notU : (R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1
      (L ⟨S + 1, by omega⟩).lo ∉
      uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F)
        ((tileRing_finite R L S le_rfl).union hF))
    {r : ℕ} (hr1 : 1 ≤ r) (hrS : r < S) :
    let D_S := ((tileRing R L S le_rfl ∪ F) ∪
      uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F)
        ((tileRing_finite R L S le_rfl).union hF))ᶜ ∩ uniqueInfiniteComp G h1 F hF
    let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
    ∃ PN PS PW PE : Set V,
      PN ⊆ D_S ∪ tileRing R L S le_rfl ∧ PS ⊆ D_S ∪ tileRing R L S le_rfl ∧
      PW ⊆ D_S ∪ tileRing R L S le_rfl ∧ PE ⊆ D_S ∪ tileRing R L S le_rfl ∧
      (G.induce PN).Connected ∧ (G.induce PS).Connected ∧
      (G.induce PW).Connected ∧ (G.induce PE).Connected ∧
      (PN ∩ tileRing R L r (le_of_lt hrS)).Nonempty ∧
      (PS ∩ tileRing R L r (le_of_lt hrS)).Nonempty ∧
      (PW ∩ tileRing R L r (le_of_lt hrS)).Nonempty ∧
      (PE ∩ tileRing R L r (le_of_lt hrS)).Nonempty ∧
      (R oM).1 (L ⟨S + 1 - S, by omega⟩).lo ∈ PN ∧
      (R oM).1 (L ⟨S + 1 + S, by omega⟩).hi ∈ PS ∧
      W.vW ∈ PW ∧ W.vE ∈ PE ∧
      Disjoint PN PS ∧ Disjoint PN PW ∧ Disjoint PN PE ∧
      Disjoint PS PW ∧ Disjoint PS PE ∧ Disjoint PW PE := by
  intro D_S oM
  let oLS := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - S) (by omega)
  let oLr := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oRr := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  let oRS := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + S) (by omega)
  let tTopS : Fin (2 * S + 3) := ⟨S + 1 - S, by omega⟩
  let tTopR : Fin (2 * S + 3) := ⟨S + 1 - r, by omega⟩
  let tMid : Fin (2 * S + 3) := ⟨S + 1, by omega⟩
  let tBotR : Fin (2 * S + 3) := ⟨S + 1 + r, by omega⟩
  let tBotS : Fin (2 * S + 3) := ⟨S + 1 + S, by omega⟩
  have h1' := hord tTopS tTopR (Fin.lt_def.mpr (by dsimp [tTopS, tTopR]; omega))
  have h2' := hord tTopR tMid (Fin.lt_def.mpr (by dsimp [tTopR, tMid]; omega))
  have h3' := hord tMid tBotR (Fin.lt_def.mpr (by dsimp [tMid, tBotR]; omega))
  have h4' := hord tBotR tBotS (Fin.lt_def.mpr (by dsimp [tBotR, tBotS]; omega))
  have hl1 := (L tTopS).lo_le_hi
  have hl2 := (L tTopR).lo_le_hi
  have hl3 := (L tMid).lo_le_hi
  have hl4 := (L tBotR).lo_le_hi
  have hl5 := (L tBotS).lo_le_hi
  have hlo1 := hlo tTopS
  have hCr_sub : tileRing R L r (le_of_lt hrS) ⊆ D_S :=
    inner_ring_subset_trappedDisk h1 hR hF hF_tail hlo hord hpw hdisjF hvQ_notU hr1 hrS
  have hclosed : ∀ ⦃x y : V⦄, x ∈ D_S → G.Adj x y → y ∈ D_S ∪ tileRing R L S le_rfl :=
    fun _ _ hx hxy ↦
      trappedInterior_closed_under_adj h1 hF (tileRing_finite R L S le_rfl) hiso hx hxy
  have hLS_M : oLS.1 ≤ oM.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hM_RS : oM.1 ≤ oRS.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hLr_M : oLr.1 ≤ oM.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hM_Rr : oM.1 ≤ oRr.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hLS_Lr : oLS.1 ≤ oLr.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hRr_RS : oRr.1 ≤ oRS.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  -- North spoke: `raySeg (R oM) (L tTopS).lo (L tTopR).lo`.
  let PN : Set V := raySeg (R oM) (L tTopS).lo (L tTopR).lo
  have hPN_sub : PN ⊆ D_S ∪ tileRing R L S le_rfl := by
    have hint_sub : raySeg (R oM) ((L tTopS).hi + 1) (L tTopR).lo ⊆ D_S := by
      have hdisj : Disjoint (raySeg (R oM) ((L tTopS).hi + 1) (L tTopR).lo)
          (tileRing R L S le_rfl ∪ F) := by
        refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
        · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
            ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [Set.disjoint_left]; rintro _ ⟨n, hnlo, -, rfl⟩ hv
            have := ((L tTopS).horizInterval_inter_ray hv).2.2.2; omega
          · rw [Set.disjoint_left]; rintro _ ⟨n, -, hnhi, rfl⟩ hv
            have := ((L tBotS).horizInterval_inter_ray hv).2.2.1; omega
          · exact (hR (Fin.ne_of_gt (colRay_lt_of_offset_lt (m := m) (W := 2 * S + 3) (c := m)
              (o₁ := S + 1 - S) (o₂ := S + 1) _ _ _ (by omega)))).mono
              (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
          · exact (hR (Fin.ne_of_lt (colRay_lt_of_offset_lt (m := m) (W := 2 * S + 3) (c := m)
              (o₁ := S + 1) (o₂ := S + 1 + S) _ _ _ (by omega)))).mono
              (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
        · rw [Set.disjoint_left]; rintro _ ⟨n, hnlo, -, rfl⟩ hf; exact hF_tail oM n (by omega) hf
      have hstart_D : (R oM).1 (L tTopR).lo ∈ D_S :=
        hCr_sub (.inl (.inl (.inl (.inl (Set.mem_iUnion.mpr ⟨⟨oM, hLr_M, hM_Rr⟩,
          (L tTopR).raySeg_sub_node oM ⟨_, le_rfl, hl2, rfl⟩⟩)))))
      have hc := connected_induce_raySeg (R oM) (lo := (L tTopS).hi + 1) (hi := (L tTopR).lo)
        (by omega)
      have hsub_U₀ := subset_uniqueInfiniteComp_of_connected h1 hF
        (hdisj.mono_right Set.subset_union_right) hc ⟨_, by omega, le_rfl, rfl⟩ hstart_D.2
      intro z hz
      refine ⟨fun hbad ↦ ?_, hsub_U₀ hz⟩
      rcases hbad with hCF | hzU
      · exact Set.disjoint_left.mp hdisj hz hCF
      · have hsubU := subset_uniqueInfiniteComp_of_connected h1
          ((tileRing_finite R L S le_rfl).union hF) hdisj hc hz hzU
        exact hstart_D.1 (.inr (hsubU ⟨_, by omega, le_rfl, rfl⟩))
    rintro _ ⟨n, hnlo, hnhi, rfl⟩
    by_cases hle : n ≤ (L tTopS).hi
    · exact .inr (.inl (.inl (.inl (.inl (Set.mem_iUnion.mpr ⟨⟨oM, hLS_M, hM_RS⟩,
        (L tTopS).raySeg_sub_node oM ⟨n, hnlo, hle, rfl⟩⟩)))))
    · exact .inl (hint_sub ⟨n, by omega, hnhi, rfl⟩)
  -- South spoke: `raySeg (R oM) (L tBotR).hi (L tBotS).hi`.
  let PS : Set V := raySeg (R oM) (L tBotR).hi (L tBotS).hi
  have hPS_sub : PS ⊆ D_S ∪ tileRing R L S le_rfl := by
    have hint_sub : raySeg (R oM) (L tBotR).hi ((L tBotS).lo - 1) ⊆ D_S := by
      have hdisj : Disjoint (raySeg (R oM) (L tBotR).hi ((L tBotS).lo - 1))
          (tileRing R L S le_rfl ∪ F) := by
        refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
        · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
            ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [Set.disjoint_left]; rintro _ ⟨n, hnlo, -, rfl⟩ hv
            have := ((L tTopS).horizInterval_inter_ray hv).2.2.2; omega
          · rw [Set.disjoint_left]; rintro _ ⟨n, -, hnhi, rfl⟩ hv
            have := ((L tBotS).horizInterval_inter_ray hv).2.2.1; omega
          · exact (hR (Fin.ne_of_gt (colRay_lt_of_offset_lt (m := m) (W := 2 * S + 3) (c := m)
              (o₁ := S + 1 - S) (o₂ := S + 1) _ _ _ (by omega)))).mono
              (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
          · exact (hR (Fin.ne_of_lt (colRay_lt_of_offset_lt (m := m) (W := 2 * S + 3) (c := m)
              (o₁ := S + 1) (o₂ := S + 1 + S) _ _ _ (by omega)))).mono
              (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
        · rw [Set.disjoint_left]; rintro _ ⟨n, hnlo, -, rfl⟩ hf; exact hF_tail oM n (by omega) hf
      have hstart_D : (R oM).1 (L tBotR).hi ∈ D_S :=
        hCr_sub (.inl (.inl (.inr (.inl (Set.mem_iUnion.mpr ⟨⟨oM, hLr_M, hM_Rr⟩,
          (L tBotR).raySeg_sub_node oM ⟨_, hl4, le_rfl, rfl⟩⟩)))))
      have hc := connected_induce_raySeg (R oM) (lo := (L tBotR).hi) (hi := (L tBotS).lo - 1)
        (by omega)
      have hsub_U₀ := subset_uniqueInfiniteComp_of_connected h1 hF
        (hdisj.mono_right Set.subset_union_right) hc ⟨_, le_rfl, by omega, rfl⟩ hstart_D.2
      intro z hz
      refine ⟨fun hbad ↦ ?_, hsub_U₀ hz⟩
      rcases hbad with hCF | hzU
      · exact Set.disjoint_left.mp hdisj hz hCF
      · have hsubU := subset_uniqueInfiniteComp_of_connected h1
          ((tileRing_finite R L S le_rfl).union hF) hdisj hc hz hzU
        exact hstart_D.1 (.inr (hsubU ⟨_, le_rfl, by omega, rfl⟩))
    rintro _ ⟨n, hnlo, hnhi, rfl⟩
    by_cases hge : (L tBotS).lo ≤ n
    · exact .inr (.inl (.inl (.inr (.inl (Set.mem_iUnion.mpr ⟨⟨oM, hLS_M, hM_RS⟩,
        (L tBotS).raySeg_sub_node oM ⟨n, hge, hnhi, rfl⟩⟩)))))
    · exact .inl (hint_sub ⟨n, hnlo, by omega, rfl⟩)
  -- West spoke: walk exit in `(L tMid).horizInterval oLS oLr` + `raySeg (R oLS) lo hi`.
  obtain ⟨pW0, -, hpW0⟩ := (L tMid).exists_horizPath hLS_Lr
    ((L tMid).raySeg_sub_node oLS ⟨_, W.nW_lo, W.nW_hi, W.vW_eq.symm⟩)
    ((L tMid).raySeg_sub_node oLr ⟨_, le_rfl, hl3, rfl⟩)
  have hvW_notD : W.vW ∉ D_S := fun h ↦ h.1 (.inl (.inl W.vW_mem_ring))
  have haW_D : (R oLr).1 (L tMid).lo ∈ D_S :=
    hCr_sub (.inl (.inr ⟨(L tMid).lo, by dsimp [tMid, tTopR] at *; omega,
      by dsimp [tMid, tBotR] at *; omega, rfl⟩))
  obtain ⟨cW, qW, hcW_CS, -, hqW_DC, hqW_supp⟩ :=
    walk_exit_subset_of_closed hclosed pW0.reverse haW_D hvW_notD
  have hqW_hi : ∀ z ∈ qW.support, z ∈ (L tMid).horizInterval oLS oLr := fun z hz ↦ by
    have hz' := hqW_supp z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz'
    exact hpW0 z hz'
  have hcW_seg : cW ∈ raySeg (R oLS) (L tMid).lo (L tMid).hi := by
    have hcW_h := hqW_hi cW qW.end_mem_support
    have hne_top : tMid ≠ tTopS :=
      Fin.ne_of_gt (Fin.lt_def.mpr (show tTopS.1 < tMid.1 by dsimp [tTopS, tMid]; omega))
    have hne_bot : tMid ≠ tBotS :=
      Fin.ne_of_lt (Fin.lt_def.mpr (show tMid.1 < tBotS.1 by dsimp [tMid, tBotS]; omega))
    rcases hcW_CS with ((hT | hB) | hL) | hR'
    · exfalso
      exact Set.disjoint_left.mp
        (Disjoint.mono ((L tMid).horizInterval_subset_verts _ _)
          ((L tTopS).horizInterval_subset_verts _ _) (hpw hne_top)) hcW_h hT
    · exfalso
      exact Set.disjoint_left.mp
        (Disjoint.mono ((L tMid).horizInterval_subset_verts _ _)
          ((L tBotS).horizInterval_subset_verts _ _) (hpw hne_bot)) hcW_h hB
    · obtain ⟨n, -, -, rfl⟩ := hL
      have hn := (L tMid).horizInterval_inter_ray hcW_h
      exact ⟨n, hn.2.2.1, hn.2.2.2, rfl⟩
    · exfalso
      exact Set.disjoint_left.mp
        (((L tMid).horizInterval_disj_ray (i := oLS) (j := oLr) (k := oRS)
          (.inr (colRay_lt_of_offset_lt _ _ _ (by omega)))).mono_right (raySeg_subset_range _ _ _))
        hcW_h hR'
  let PW : Set V := {v : V | v ∈ qW.support} ∪ raySeg (R oLS) (L tMid).lo (L tMid).hi
  have hPW_sub : PW ⊆ D_S ∪ tileRing R L S le_rfl := by
    rintro v (hv | ⟨n, hn1, hn2, rfl⟩)
    · exact hqW_DC v hv
    · exact .inr (.inl (.inr ⟨n, by dsimp [tMid, tTopS] at *; omega,
        by dsimp [tMid, tBotS] at *; omega, rfl⟩))
  have hPW_hi : PW ⊆ (L tMid).horizInterval oLS oLr := by
    rintro v (hv | hv)
    · exact hqW_hi v hv
    · exact .inl (Set.mem_iUnion.mpr ⟨⟨oLS, le_rfl, hLS_Lr⟩, (L tMid).raySeg_sub_node oLS hv⟩)
  -- East spoke: symmetric walk exit in `(L tMid).horizInterval oRr oRS` + `raySeg (R oRS) lo hi`.
  obtain ⟨pE0, -, hpE0⟩ := (L tMid).exists_horizPath hRr_RS
    ((L tMid).raySeg_sub_node oRr ⟨_, le_rfl, hl3, rfl⟩)
    ((L tMid).raySeg_sub_node oRS ⟨_, W.nE_lo, W.nE_hi, W.vE_eq.symm⟩)
  have hvE_notD : W.vE ∉ D_S := fun h ↦ h.1 (.inl (.inl W.vE_mem_ring))
  have haE_D : (R oRr).1 (L tMid).lo ∈ D_S :=
    hCr_sub (.inr ⟨(L tMid).lo, by dsimp [tMid, tTopR] at *; omega,
      by dsimp [tMid, tBotR] at *; omega, rfl⟩)
  obtain ⟨cE, qE, hcE_CS, -, hqE_DC, hqE_supp⟩ :=
    walk_exit_subset_of_closed hclosed pE0 haE_D hvE_notD
  have hqE_hi : ∀ z ∈ qE.support, z ∈ (L tMid).horizInterval oRr oRS := fun z hz ↦
    hpE0 z (hqE_supp z hz)
  have hcE_seg : cE ∈ raySeg (R oRS) (L tMid).lo (L tMid).hi := by
    have hcE_h := hqE_hi cE qE.end_mem_support
    have hne_top : tMid ≠ tTopS :=
      Fin.ne_of_gt (Fin.lt_def.mpr (show tTopS.1 < tMid.1 by dsimp [tTopS, tMid]; omega))
    have hne_bot : tMid ≠ tBotS :=
      Fin.ne_of_lt (Fin.lt_def.mpr (show tMid.1 < tBotS.1 by dsimp [tMid, tBotS]; omega))
    rcases hcE_CS with ((hT | hB) | hL) | hR'
    · exfalso
      exact Set.disjoint_left.mp
        (Disjoint.mono ((L tMid).horizInterval_subset_verts _ _)
          ((L tTopS).horizInterval_subset_verts _ _) (hpw hne_top)) hcE_h hT
    · exfalso
      exact Set.disjoint_left.mp
        (Disjoint.mono ((L tMid).horizInterval_subset_verts _ _)
          ((L tBotS).horizInterval_subset_verts _ _) (hpw hne_bot)) hcE_h hB
    · exfalso
      exact Set.disjoint_left.mp
        (((L tMid).horizInterval_disj_ray (i := oRr) (j := oRS) (k := oLS)
          (.inl (colRay_lt_of_offset_lt _ _ _ (by omega)))).mono_right (raySeg_subset_range _ _ _))
        hcE_h hL
    · obtain ⟨n, -, -, rfl⟩ := hR'
      have hn := (L tMid).horizInterval_inter_ray hcE_h
      exact ⟨n, hn.2.2.1, hn.2.2.2, rfl⟩
  let PE : Set V := {v : V | v ∈ qE.support} ∪ raySeg (R oRS) (L tMid).lo (L tMid).hi
  have hPE_sub : PE ⊆ D_S ∪ tileRing R L S le_rfl := by
    rintro v (hv | ⟨n, hn1, hn2, rfl⟩)
    · exact hqE_DC v hv
    · exact .inr (.inr ⟨n, by dsimp [tMid, tTopS] at *; omega,
        by dsimp [tMid, tBotS] at *; omega, rfl⟩)
  have hPE_hi : PE ⊆ (L tMid).horizInterval oRr oRS := by
    rintro v (hv | hv)
    · exact hqE_hi v hv
    · exact .inl (Set.mem_iUnion.mpr ⟨⟨oRS, hRr_RS, le_rfl⟩, (L tMid).raySeg_sub_node oRS hv⟩)
  -- Package all 4 spokes and verify connectivity, hits, terminals, and 6 pairwise disjointnesses.
  refine ⟨PN, PS, PW, PE, hPN_sub, hPS_sub, hPW_sub, hPE_sub, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact connected_induce_raySeg (R oM) (lo := (L tTopS).lo) (hi := (L tTopR).lo) (by omega)
  · exact connected_induce_raySeg (R oM) (lo := (L tBotR).hi) (hi := (L tBotS).hi) (by omega)
  · exact connected_induce_union_of_inter (connected_induce_walk_support qW)
      (connected_induce_raySeg (R oLS) (lo := (L tMid).lo) (hi := (L tMid).hi) hl3)
      ⟨cW, qW.end_mem_support, hcW_seg⟩
  · exact connected_induce_union_of_inter (connected_induce_walk_support qE)
      (connected_induce_raySeg (R oRS) (lo := (L tMid).lo) (hi := (L tMid).hi) hl3)
      ⟨cE, qE.end_mem_support, hcE_seg⟩
  · exact ⟨(R oM).1 (L tTopR).lo, ⟨_, by omega, le_rfl, rfl⟩,
      .inl (.inl (.inl (.inl (Set.mem_iUnion.mpr ⟨⟨oM, hLr_M, hM_Rr⟩,
        (L tTopR).raySeg_sub_node oM ⟨_, le_rfl, hl2, rfl⟩⟩))))⟩
  · exact ⟨(R oM).1 (L tBotR).hi, ⟨_, le_rfl, by omega, rfl⟩,
      .inl (.inl (.inr (.inl (Set.mem_iUnion.mpr ⟨⟨oM, hLr_M, hM_Rr⟩,
        (L tBotR).raySeg_sub_node oM ⟨_, hl4, le_rfl, rfl⟩⟩))))⟩
  · exact ⟨(R oLr).1 (L tMid).lo, .inl qW.start_mem_support,
      .inl (.inr ⟨(L tMid).lo, by dsimp [tMid, tTopR] at *; omega,
        by dsimp [tMid, tBotR] at *; omega, rfl⟩)⟩
  · exact ⟨(R oRr).1 (L tMid).lo, .inl qE.start_mem_support,
      .inr ⟨(L tMid).lo, by dsimp [tMid, tTopR] at *; omega,
        by dsimp [tMid, tBotR] at *; omega, rfl⟩⟩
  · exact ⟨(L tTopS).lo, le_rfl, by omega, rfl⟩
  · exact ⟨(L tBotS).hi, by omega, le_rfl, rfl⟩
  · exact .inr ⟨W.nW, W.nW_lo, W.nW_hi, W.vW_eq.symm⟩
  · exact .inr ⟨W.nE, W.nE_lo, W.nE_hi, W.vE_eq.symm⟩
  · rw [Set.disjoint_left]; rintro _ ⟨n₁, -, hhi₁, rfl⟩ ⟨n₂, hlo₂, -, heq⟩
    have := (R oM).injective heq; omega
  · exact ((L tMid).horizInterval_disj_ray (i := oLS) (j := oLr) (k := oM)
      (.inr (colRay_lt_of_offset_lt _ _ _ (by omega)))).symm.mono
      (raySeg_subset_range _ _ _) hPW_hi
  · exact ((L tMid).horizInterval_disj_ray (i := oRr) (j := oRS) (k := oM)
      (.inl (colRay_lt_of_offset_lt _ _ _ (by omega)))).symm.mono
      (raySeg_subset_range _ _ _) hPE_hi
  · exact ((L tMid).horizInterval_disj_ray (i := oLS) (j := oLr) (k := oM)
      (.inr (colRay_lt_of_offset_lt _ _ _ (by omega)))).symm.mono
      (raySeg_subset_range _ _ _) hPW_hi
  · exact ((L tMid).horizInterval_disj_ray (i := oRr) (j := oRS) (k := oM)
      (.inl (colRay_lt_of_offset_lt _ _ _ (by omega)))).symm.mono
      (raySeg_subset_range _ _ _) hPE_hi
  · exact ((L tMid).disjoint_horiz_intervals hLS_Lr
      (colRay_lt_of_offset_lt _ _ _ (by omega)) hRr_RS).mono hPW_hi hPE_hi

/-- Under the trapped hypothesis `htrap` and `R₀ < S`, the closed combinatorial ball of radius `R₀`
around the tile center lies inside the isolated trapped disk of `tileRing R L S le_rfl`. -/
lemma graphBall_subset_trappedDisk {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {m S R₀ : ℕ} (hR₀S : R₀ < S)
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    (hiso : ∀ x ∈ ((tileRing R L S le_rfl ∪ F) ∪
        uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F)
          ((tileRing_finite R L S le_rfl).union hF))ᶜ ∩
        uniqueInfiniteComp G h1 F hF,
      ∀ f ∈ F, ¬ G.Adj x f)
    (htrap : ∀ (j : ℕ), 1 ≤ j → (hj : j ≤ S) →
      (R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1
        (L ⟨S + 1, by omega⟩).lo ∉
      uniqueInfiniteComp G h1 (tileRing R L j hj ∪ F) ((tileRing_finite R L j hj).union hF)) :
    G.graphBall
      ((R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1
        (L ⟨S + 1, by omega⟩).lo) R₀ ⊆
    ((tileRing R L S le_rfl ∪ F) ∪
      uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F)
        ((tileRing_finite R L S le_rfl).union hF))ᶜ ∩
    uniqueInfiniteComp G h1 F hF := by
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  let tMid : Fin (2 * S + 3) := ⟨S + 1, by omega⟩
  have hloM := hlo tMid
  have hvQ_U₀ : (R oM).1 (L tMid).lo ∈ uniqueInfiniteComp G h1 F hF := by
    have hdisj : Disjoint {v : V | ∃ n, (L tMid).lo - 1 < n ∧ (R oM).1 n = v} F := by
      rw [Set.disjoint_left]; rintro _ ⟨n, hn, rfl⟩ hf; exact hF_tail oM n (by omega) hf
    exact subset_uniqueInfiniteComp_of_infinite_connected h1 hF hdisj
      (rayTail_connected (R oM) ((L tMid).lo - 1)) (rayTail_infinite (R oM) ((L tMid).lo - 1))
      ⟨(L tMid).lo, by omega, rfl⟩
  have hvQ_D : (R oM).1 (L tMid).lo ∈
      ((tileRing R L S le_rfl ∪ F) ∪
        uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F)
          ((tileRing_finite R L S le_rfl).union hF))ᶜ ∩
      uniqueInfiniteComp G h1 F hF := by
    refine ⟨?_, hvQ_U₀⟩
    rintro ((hC | hFm) | hU)
    · exact center_notMem_tileRing hR hord (by omega) le_rfl hC
    · exact hF_tail oM (L tMid).lo (by omega) hFm
    · exact htrap S (by omega) le_rfl hU
  exact graphBall_subset_trappedInterior h1 hF (tileRing_finite R L S le_rfl)
    (tileRing_disj_F hlo hdisjF hF_tail S le_rfl) hiso hvQ_D hR₀S
    (fun _ q hqF hc ↦
      walk_length_ge_of_trapped h1 hR hF hF_tail hlo hord hpw hdisjF htrap le_rfl q hqF hc)

/-- Under the trapped hypothesis `htrap`, for any ring `tileRing R L r hrS` with `R₀ + 1 ≤ r ≤ S`,
no vertex of the closed ball of radius `R₀` around the tile center belongs to
`uniqueInfiniteComp G h1 (tileRing R L r hrS ∪ F) _`. -/
lemma graphBall_notMem_U_of_le {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {m S R₀ r : ℕ} (hr : R₀ + 1 ≤ r) (hrS : r ≤ S)
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    (hiso : ∀ x ∈ ((tileRing R L S le_rfl ∪ F) ∪
        uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F)
          ((tileRing_finite R L S le_rfl).union hF))ᶜ ∩
        uniqueInfiniteComp G h1 F hF,
      ∀ f ∈ F, ¬ G.Adj x f)
    (htrap : ∀ (j : ℕ), 1 ≤ j → (hj : j ≤ S) →
      (R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1
        (L ⟨S + 1, by omega⟩).lo ∉
      uniqueInfiniteComp G h1 (tileRing R L j hj ∪ F) ((tileRing_finite R L j hj).union hF))
    {a : V}
    (ha : a ∈ G.graphBall
      ((R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1
        (L ⟨S + 1, by omega⟩).lo) R₀) :
    a ∉ uniqueInfiniteComp G h1 (tileRing R L r hrS ∪ F)
      ((tileRing_finite R L r hrS).union hF) := by
  have hball_sub := graphBall_subset_trappedDisk h1 (by omega : R₀ < S) hR hF hF_tail hlo hord
    hpw hdisjF hiso htrap
  have hball_disj : Disjoint (G.graphBall
      ((R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1
        (L ⟨S + 1, by omega⟩).lo) R₀) F :=
    Set.disjoint_left.mpr fun z hz hf ↦ (hball_sub hz).1 (.inl (.inr hf))
  exact graphBall_notMem_uniqueInfiniteComp h1 hF (tileRing_finite R L r hrS) hr hball_disj
    (htrap r (by omega) hrS)
    (fun _ q hqF hc ↦
      walk_length_ge_of_trapped h1 hR hF hF_tail hlo hord hpw hdisjF htrap hrS q hqF hc)
    ha

/-- All four external wings around the outer ring `tileRing R L S le_rfl` lie inside
`uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F) _`. -/
lemma wings_subset_U_outer {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {m S : ℕ} (hS : 1 ≤ S)
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    (W : TileWings G R L S le_rfl F n₀) :
    let U := uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F)
      ((tileRing_finite R L S le_rfl).union hF)
    wingN R L S le_rfl n₀ ⊆ U ∧ wingSInf R L S le_rfl ⊆ U ∧
      W.wingW ⊆ U ∧ W.wingEInf ⊆ U := by
  intro U
  let K := tileRing R L S le_rfl ∪ F
  have hK : K.Finite := (tileRing_finite R L S le_rfl).union hF
  have hS_sub : wingSInf R L S le_rfl ⊆ U := by
    have hdisj : Disjoint (wingSInf R L S le_rfl) K :=
      Set.disjoint_union_right.mpr
        ⟨wingSInf_disj_tileRing hR hord S hS le_rfl, wingSInf_disj_F hlo hF_tail S le_rfl⟩
    exact subset_uniqueInfiniteComp_of_infinite_connected h1 hK hdisj
      (rayTail_connected _ _) (rayTail_infinite _ _)
  have hE_conn : (G.induce W.wingEInf).Connected := by
    let oE := colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)
    have h0 := hlo ⟨0, by omega⟩
    have hm' := hlo ⟨S + 1, by omega⟩
    have hu1 := connected_induce_union_of_inter (rayTail_connected (R oE) n₀)
      (connected_induce_walk_support W.pTouchR)
      ⟨(R oE).1 (L ⟨0, by omega⟩).lo, ⟨_, by omega, rfl⟩, W.pTouchR.start_mem_support⟩
    exact connected_induce_union_of_inter hu1 (connected_induce_walk_support W.pArmE)
      ⟨(R oE).1 (L ⟨S + 1, by omega⟩).lo, .inl ⟨_, by omega, rfl⟩, W.pArmE.start_mem_support⟩
  have hE_inf : W.wingEInf.Infinite :=
    (rayTail_infinite _ n₀).mono (Set.subset_union_left.trans Set.subset_union_left)
  have hE_disj : Disjoint W.wingEInf K :=
    Set.disjoint_union_right.mpr
      ⟨W.wingEInf_disj_tileRing hR hord hpw hS, W.wingEInf_disj_F hdisjF hF_tail⟩
  have hE_sub : W.wingEInf ⊆ U :=
    subset_uniqueInfiniteComp_of_infinite_connected h1 hK hE_disj hE_conn hE_inf
  have hN_disj : Disjoint (wingN R L S le_rfl n₀) K :=
    Set.disjoint_union_right.mpr
      ⟨wingN_disj_tileRing hR hord hpw S hS le_rfl n₀, wingN_disj_F hdisjF hF_tail S le_rfl⟩
  have hwR_U : W.wR ∈ U := by
    by_contra hnot
    have hxR_U : W.xR ∈ U := hE_sub (.inl (.inr W.pTouchR.end_mem_support))
    have hwR_notK : W.wR ∉ K := Set.disjoint_left.mp hN_disj (.inr W.wR_mem)
    exact not_adj_uniqueInfiniteComp_compl h1 hK hxR_U
      (fun h ↦ h.elim hwR_notK hnot) W.adj_xR_wR
  have hN_sub : wingN R L S le_rfl n₀ ⊆ U :=
    subset_uniqueInfiniteComp_of_connected h1 hK hN_disj
      (wingN_connected R L hlo hord S le_rfl) (.inr W.wR_mem) hwR_U
  have hW_disj : Disjoint W.wingW K :=
    Set.disjoint_union_right.mpr
      ⟨W.wingW_disj_tileRing hR hord hpw hS, W.wingW_disj_F hdisjF hF_tail⟩
  have hxL_U : W.xL ∈ U := by
    by_contra hnot
    have hwL_U : W.wL ∈ U := hN_sub (.inr W.wL_mem)
    have hxL_notK : W.xL ∉ K := Set.disjoint_left.mp hW_disj (.inl (.inr W.pTouchL.end_mem_support))
    exact not_adj_uniqueInfiniteComp_compl h1 hK hwL_U
      (fun h ↦ h.elim hxL_notK hnot) W.adj_xL_wL.symm
  have hW_sub : W.wingW ⊆ U :=
    subset_uniqueInfiniteComp_of_connected h1 hK hW_disj
      (W.wingW_connected hlo hord) (.inl (.inr W.pTouchL.end_mem_support)) hxL_U
  exact ⟨hN_sub, hS_sub, hW_sub, hE_sub⟩

/-- Every ray in any column `c ≠ m` is disjoint from the union of the trapped disk and outer ring
`tileRing R L S le_rfl`. -/
lemma otherCol_disj_trappedDisk_union {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_init : ∀ i, raySeg (R i) 0 n₀ ⊆ F)
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)) (hc : c.1 ≠ m) :
    Disjoint
      ((((tileRing R L S le_rfl ∪ F) ∪
          uniqueInfiniteComp G h1 (tileRing R L S le_rfl ∪ F)
            ((tileRing_finite R L S le_rfl).union hF))ᶜ ∩
          uniqueInfiniteComp G h1 F hF) ∪ tileRing R L S le_rfl)
      (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1) := by
  let k := colRay (m := m) c.1 c.2 o.1 o.2
  rw [Set.disjoint_left]
  rintro v hv ⟨n, rfl⟩
  by_cases hn : n ≤ n₀
  · have hmemF : (R k).1 n ∈ F := hF_init k ⟨n, Nat.zero_le n, hn, rfl⟩
    rcases hv with hvD | hvC
    · exact hvD.1 (.inl (.inr hmemF))
    · exact Set.disjoint_left.mp (tileRing_disj_F hlo hdisjF hF_tail S le_rfl) hvC hmemF
  · let tail : Set V := {w : V | ∃ j, n₀ < j ∧ (R k).1 j = w}
    have hdisj_ring : Disjoint tail (tileRing R L S le_rfl) := by
      rcases lt_or_gt_of_ne hc with hlt | hgt
      · exact (tileRing_disjoint_ray hR L le_rfl (k := k)
          (.inl (colRay_lt_of_col_lt _ _ _ _ hlt))).symm.mono_left (rayTail_subset_range _ _)
      · exact (tileRing_disjoint_ray hR L le_rfl (k := k)
          (.inr (colRay_lt_of_col_lt _ _ _ _ hgt))).symm.mono_left (rayTail_subset_range _ _)
    have hdisj_F : Disjoint tail F := by
      rw [Set.disjoint_left]; rintro _ ⟨j, hj, rfl⟩ hf; exact hF_tail k j hj hf
    have htail_U := subset_uniqueInfiniteComp_of_infinite_connected h1
      ((tileRing_finite R L S le_rfl).union hF) (Set.disjoint_union_right.mpr ⟨hdisj_ring, hdisj_F⟩)
      (rayTail_connected (R k) n₀) (rayTail_infinite (R k) n₀)
    have hvU := htail_U ⟨n, by omega, rfl⟩
    rcases hv with hvD | hvC
    · exact hvD.1 (.inr hvU)
    · exact Set.disjoint_left.mp
        (uniqueInfiniteComp_disjoint h1 ((tileRing_finite R L S le_rfl).union hF)) (.inl hvC) hvU

end TrappedDiskAndSpokes

end PaperLib.SimpleGraph
