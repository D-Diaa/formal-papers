module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TileFrame
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.CycleCrossPlanar
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.GridTileJump
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.GridTileTrap
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.RingBarrier

import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.RingBarrier

/-!
# Ring-Barrier Crossing Paths, Trapped-Case Tile Stage, and Two-Case Tile Dispatcher

This module combines the finite ring-barrier reduction dichotomy with the unconditional finite
four-terminal planarity theorem (`SimpleGraph.isWagnerPlanar_of_no_twoDisjointPaths`) and completes
the tile-stage construction in the middle column `m` of a `(2 * m + 1) * (2 * S + 3)`-ray comb
system (with `2 * m + 1` columns symmetric about `m`, width `2 * S + 3` centered at offset `S + 1`,
and outer boundary offsets `0` and `2 * S + 2`):

1. `PaperLib.SimpleGraph.exists_twoDisjointPaths_of_ringBarrier`: combines
   `SimpleGraph.exists_twoDisjointPaths_or_reduced_nonPlanar` with
   `SimpleGraph.isWagnerPlanar_of_no_twoDisjointPaths` to extract two vertex-disjoint crossing
   paths `(v₁ -- v₃, v₂ -- v₄)` inside any finite ring-barrier interior `H` with a
   non-Wagner-planar core `B₀`.
2. `PaperLib.SimpleGraph.tileStage_of_trapped`: when the tile center `v_Q` is trapped inside every
   concentric ring `C_r ∪ F` (`1 ≤ r ≤ S`) with `R₀ + 5 ≤ S` (providing four pairwise disjoint
   inner rings `R₀ + 1 .. R₀ + 4` strictly inside `C_S` to avoid separators of order `≤ 3` by
   pigeonhole) and the outer trapped disk `D_S` has no vertex adjacent to `F`, constructs the finite
   graph `H := G.induce (D_S ∪ C_S)`, verifies interior quasi-$4$-connectedness and the 4-spoke
   ring barrier, extracts two disjoint crossing paths inside `D_S ∪ C_S` via
   `PaperLib.SimpleGraph.exists_twoDisjointPaths_of_ringBarrier`, and glues the four external wings
   into a local-cross `TileStage`.
3. `PaperLib.SimpleGraph.exists_tileStage`: extracts an isolated `(2 * S + 3)`-layer tile via
   `SimpleGraph.exists_isolated_tile`, splits on whether `v_Q` escapes any concentric ring
   `C_r ∪ F`, and dispatches to `SimpleGraph.tileStage_of_jump` (Case A) or
   `PaperLib.SimpleGraph.tileStage_of_trapped` (Case B).

## Main declarations

* `PaperLib.SimpleGraph.exists_twoDisjointPaths_of_ringBarrier`
* `PaperLib.SimpleGraph.tileStage_of_trapped`
* `PaperLib.SimpleGraph.exists_tileStage`

## References

* Carsten Thomassen, *The Hadwiger number of infinite vertex-transitive graphs*,
  *Combinatorica* **12** (1992), no. 4, 481–491, doi:10.1007/bf01305240.
* Carsten Thomassen, *Planarity and duality of finite and infinite graphs*,
  *J. Combin. Theory Ser. B* **29** (1980), no. 2, 244–271, doi:10.1016/0095-8956(80)90083-0.
* P. D. Seymour, *Disjoint paths in graphs*, *Discrete Math.* **29** (1980), no. 3, 293–309,
  doi:10.1016/0012-365x(80)90158-2.
* Reinhard Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

section GridTileSection

open PaperLib.SimpleGraph

variable {V : Type u}

/-- Transfer induced-subgraph connectivity from `G.induce A` to `(G.induce B).induce {x | x.1 ∈ A}`
whenever `A ⊆ B`. -/
private lemma induce_connected_of_subset {G : SimpleGraph V} {A B : Set V}
    (hAB : A ⊆ B) (hconn : (G.induce A).Connected) :
    ((G.induce B).induce {x : B | x.1 ∈ A}).Connected := by
  let f : G.induce A →g (G.induce B).induce {x : B | x.1 ∈ A} :=
    ⟨fun a ↦ ⟨⟨a.1, hAB a.2⟩, a.2⟩, fun hadj ↦ hadj⟩
  obtain ⟨a₀⟩ := hconn.nonempty
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨f a₀⟩⟩
  have hx : f ⟨x.1.1, x.2⟩ = x := Subtype.ext (Subtype.ext rfl)
  have hy : f ⟨y.1.1, y.2⟩ = y := Subtype.ext (Subtype.ext rfl)
  rw [← hx, ← hy]
  exact (hconn.preconnected ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩).map f

/-- **Ring-Barrier Two-Disjoint-Paths Theorem**: in any finite simple graph `H` with four
pairwise distinct terminals `v₁, v₂, v₃, v₄ ∈ C_out`, a non-Wagner-planar core `B₀` disjoint from
`C_out`, interior quasi-$4$-connectedness relative to `C_out`, and a 4-spoke ring barrier, there
exist two vertex-disjoint simple paths in `H` joining `v₁` to `v₃` and `v₂` to `v₄`. -/
theorem exists_twoDisjointPaths_of_ringBarrier
    {U : Type u} [Finite U]
    (H : SimpleGraph U) (v₁ v₂ v₃ v₄ : U)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (B₀ C_out : Set U)
    (hB₀_np : ¬ (H.induce B₀).IsWagnerPlanar)
    (hT_sub : ({v₁, v₂, v₃, v₄} : Set U) ⊆ C_out)
    (hdisj_B₀ : Disjoint B₀ C_out)
    (hint_q4 : ∀ A B : Set U, H.IsSeparation A B →
      C_out ⊆ A → (A ∩ B).encard ≤ 3 → (B \ A).Subsingleton)
    (hbarrier : ∀ S_sep : Set U, S_sep.encard ≤ 3 →
      ∃ R_bar : Set U, Disjoint R_bar S_sep ∧ (H.induce R_bar).Connected ∧
        (R_bar ∩ ({v₁, v₂, v₃, v₄} : Set U)).Nonempty ∧
        ∀ ⦃a b : U⦄ (p : H.Walk a b), a ∈ B₀ → b ∈ C_out →
          ∃ z ∈ p.support, z ∈ R_bar) :
    ∃ (p₁ : H.Walk v₁ v₃) (p₂ : H.Walk v₂ v₄),
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support := by
  rcases exists_twoDisjointPaths_or_reduced_nonPlanar H v₁ v₂ v₃ v₄ B₀ C_out
      hB₀_np hT_sub hdisj_B₀ hint_q4 hbarrier with
    ⟨p₁, p₂, hp₁, hp₂, hdisj⟩ |
      ⟨U', H', w₁, w₂, w₃, w₄, hw₁, hw₂, hw₃, hw₄, hnp', hnocross', hno3'⟩
  · exact ⟨p₁, p₂, hp₁, hp₂, hdisj⟩
  · have hw12 : w₁ ≠ w₂ := fun h ↦ h12 (hw₁.symm.trans ((congrArg Subtype.val h).trans hw₂))
    have hw13 : w₁ ≠ w₃ := fun h ↦ h13 (hw₁.symm.trans ((congrArg Subtype.val h).trans hw₃))
    have hw14 : w₁ ≠ w₄ := fun h ↦ h14 (hw₁.symm.trans ((congrArg Subtype.val h).trans hw₄))
    have hw23 : w₂ ≠ w₃ := fun h ↦ h23 (hw₂.symm.trans ((congrArg Subtype.val h).trans hw₃))
    have hw24 : w₂ ≠ w₄ := fun h ↦ h24 (hw₂.symm.trans ((congrArg Subtype.val h).trans hw₄))
    have hw34 : w₃ ≠ w₄ := fun h ↦ h34 (hw₃.symm.trans ((congrArg Subtype.val h).trans hw₄))
    exact (hnp' (isWagnerPlanar_of_no_twoDisjointPaths H' w₁ w₂ w₃ w₄
      hw12 hw13 hw14 hw23 hw24 hw34 hnocross' hno3')).elim

/-- **Trapped-Case Tile Stage**: if the center `v_Q` of an isolated `(2 * S + 3)`-layer tile with
`R₀ + 5 ≤ S` is trapped by every concentric ring `C_r ∪ F` (`1 ≤ r ≤ S`), then the finite trapped
disk `D_S ∪ C_S` contains two disjoint crossing paths between its four outer ring terminals,
yielding a local-cross `TileStage`. -/
theorem tileStage_of_trapped
    {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) (hq4 : G.IsQuasiFourConnected)
    {R₀ : ℕ} (hR₀ : ∀ v : V, ¬ (G.induce (G.graphBall v R₀)).IsWagnerPlanar)
    {m S : ℕ} (hS : R₀ + 5 ≤ S)
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_init : ∀ i, raySeg (R i) 0 n₀ ⊆ F)
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    (L : Fin (2 * S + 3) → CombLayer G R)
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
    Nonempty (TileStage G R ⟨0, by omega⟩ ⟨S + 1, by omega⟩
      ⟨2 * S + 2, by omega⟩ F n₀) := by
  classical
  have hS1 : 1 ≤ S := by omega
  let C_S : Set V := tileRing R L S le_rfl
  let hK_S : (C_S ∪ F).Finite := (tileRing_finite R L S le_rfl).union hF
  let U_S : Set V := uniqueInfiniteComp G h1 (C_S ∪ F) hK_S
  let D_S : Set V := ((C_S ∪ F) ∪ U_S)ᶜ ∩ uniqueInfiniteComp G h1 F hF
  let oW := colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega)
  let oLS := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - S) (by omega)
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  let oRS := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + S) (by omega)
  let oE := colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)
  let W := buildTileWings hR hord hpw S hS1 le_rfl F n₀
  let vQ : V := (R oM).1 (L ⟨S + 1, by omega⟩).lo
  let vN : V := (R oM).1 (L ⟨S + 1 - S, by omega⟩).lo
  let vS : V := (R oM).1 (L ⟨S + 1 + S, by omega⟩).hi
  -- Verify membership and pairwise distinctness of the four outer terminals on `C_S`.
  have hLS_M : oLS.1 ≤ oM.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hM_RS : oM.1 ≤ oRS.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hvN_CS : vN ∈ C_S :=
    .inl (.inl (.inl (.inl (Set.mem_iUnion.mpr ⟨⟨oM, hLS_M, hM_RS⟩,
      (L ⟨S + 1 - S, by omega⟩).raySeg_sub_node oM ⟨_, le_rfl, (L _).lo_le_hi, rfl⟩⟩))))
  have hvS_CS : vS ∈ C_S :=
    .inl (.inl (.inr (.inl (Set.mem_iUnion.mpr ⟨⟨oM, hLS_M, hM_RS⟩,
      (L ⟨S + 1 + S, by omega⟩).raySeg_sub_node oM ⟨_, (L _).lo_le_hi, le_rfl, rfl⟩⟩))))
  have hM_ne_RS : oM ≠ oRS := Fin.ne_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hM_ne_LS : oM ≠ oLS := Fin.ne_of_gt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hRS_ne_LS : oRS ≠ oLS := Fin.ne_of_gt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hv12 : vN ≠ W.vE := fun h ↦ Set.disjoint_left.mp (hR hM_ne_RS) ⟨_, rfl⟩
    ⟨W.nE, W.vE_eq.symm.trans h.symm⟩
  have hv13 : vN ≠ vS := fun h ↦ by
    have heq := (R oM).injective h
    have h1' := hord ⟨S + 1 - S, by omega⟩ ⟨S + 1 + S, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
    have h2' := (L ⟨S + 1 - S, by omega⟩).lo_le_hi
    have h3' := (L ⟨S + 1 + S, by omega⟩).lo_le_hi
    omega
  have hv14 : vN ≠ W.vW := fun h ↦ Set.disjoint_left.mp (hR hM_ne_LS) ⟨_, rfl⟩
    ⟨W.nW, W.vW_eq.symm.trans h.symm⟩
  have hv23 : W.vE ≠ vS := fun h ↦ Set.disjoint_left.mp (hR hM_ne_RS.symm)
    ⟨W.nE, W.vE_eq.symm⟩ ⟨_, h.symm⟩
  have hv24 : W.vE ≠ W.vW := fun h ↦ Set.disjoint_left.mp (hR hRS_ne_LS)
    ⟨W.nE, W.vE_eq.symm⟩ ⟨W.nW, W.vW_eq.symm.trans h.symm⟩
  have hv34 : vS ≠ W.vW := fun h ↦ Set.disjoint_left.mp (hR hM_ne_LS) ⟨_, rfl⟩
    ⟨W.nW, W.vW_eq.symm.trans h.symm⟩
  -- Finiteness of `D_S ∪ C_S` and setup of the finite induced subgraph `H`.
  let DC : Set V := D_S ∪ C_S
  have hDC_fin : DC.Finite :=
    ((finite_compl_union_uniqueInfiniteComp hq4.connected h1 hK_S).subset
      Set.inter_subset_left).union (tileRing_finite R L S le_rfl)
  let _ : Finite ↥DC := hDC_fin.to_subtype
  let H : SimpleGraph ↥DC := G.induce DC
  let v₁ : ↥DC := ⟨vN, .inr hvN_CS⟩
  let v₂ : ↥DC := ⟨W.vE, .inr W.vE_mem_ring⟩
  let v₃ : ↥DC := ⟨vS, .inr hvS_CS⟩
  let v₄ : ↥DC := ⟨W.vW, .inr W.vW_mem_ring⟩
  let B₀ : Set ↥DC := {x | x.1 ∈ G.graphBall vQ R₀}
  let C_out : Set ↥DC := {x | x.1 ∈ C_S}
  have hball_sub : G.graphBall vQ R₀ ⊆ D_S :=
    graphBall_subset_trappedDisk h1 (by omega : R₀ < S) hR hF hF_tail hlo hord hpw hdisjF
      hiso htrap
  -- Hypothesis 1: `H.induce B₀` is not Wagner-planar (it contains `G.induce (graphBall vQ R₀)`).
  have hB₀_np : ¬ (H.induce B₀).IsWagnerPlanar := by
    have hmin : IsMinor (G.induce (G.graphBall vQ R₀)) (H.induce B₀) := by
      refine ⟨fun a ↦ {⟨⟨a.1, .inl (hball_sub a.2)⟩, a.2⟩}, fun a ↦ ⟨_, rfl⟩, fun a ↦ ?_,
        fun a b hne ↦ ?_, fun a b hadj ↦ ?_⟩
      · refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨⟨⟨a.1, .inl (hball_sub a.2)⟩, a.2⟩, rfl⟩⟩⟩
        have hxy : x = y := Subtype.ext (x.2.trans y.2.symm)
        subst hxy; rfl
      · exact Set.disjoint_singleton.mpr fun heq ↦
          hne (Subtype.ext (congrArg (fun z : B₀ ↦ z.1.1) heq))
      · exact ⟨_, rfl, _, rfl, hadj⟩
    intro hwp
    exact hR₀ vQ ⟨fun hk5 ↦ hwp.1 (hk5.trans hmin), fun hk33 ↦ hwp.2 (hk33.trans hmin)⟩
  -- Hypothesis 2 & 3: terminals lie in `C_out` and `B₀` is disjoint from `C_out`.
  have hT_sub : ({v₁, v₂, v₃, v₄} : Set ↥DC) ⊆ C_out := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact hvN_CS
    · exact W.vE_mem_ring
    · exact hvS_CS
    · exact W.vW_mem_ring
  have hdisj_B₀ : Disjoint B₀ C_out :=
    Set.disjoint_left.mpr fun x hxB hxC ↦ (hball_sub hxB).1 (.inl (.inl hxC))
  -- Hypothesis 4: interior quasi-4-connectedness of `H` relative to `C_out`.
  have hint_q4 : ∀ A B : Set ↥DC, H.IsSeparation A B →
      C_out ⊆ A → (A ∩ B).encard ≤ 3 → (B \ A).Subsingleton := by
    intro A B hsep hCA hcard3
    let A_G : Set V := (Subtype.val '' A) ∪ DCᶜ
    let B_G : Set V := Subtype.val '' B
    have hsep_G : G.IsSeparation A_G B_G := by
      refine ⟨?_, ?_⟩
      · ext z
        simp only [Set.mem_union, Set.mem_univ, iff_true]
        by_cases hz : z ∈ DC
        · have hmem : (⟨z, hz⟩ : ↥DC) ∈ A ∪ B := hsep.1 ▸ Set.mem_univ _
          rcases hmem with hA | hB
          · exact .inl (.inl ⟨⟨z, hz⟩, hA, rfl⟩)
          · exact .inr ⟨⟨z, hz⟩, hB, rfl⟩
        · exact .inl (.inr hz)
      · rintro x ⟨hxAG, hxNotBG⟩ y ⟨⟨y', hy'B, rfl⟩, hyNotAG⟩ hxy
        have hy'notA : y' ∉ A := fun h ↦ hyNotAG (.inl ⟨y', h, rfl⟩)
        have hy_notCS : y'.1 ∉ C_S := fun h ↦ hy'notA (hCA h)
        have hy_DS : y'.1 ∈ D_S := y'.2.resolve_right hy_notCS
        have hx_DC : x ∈ DC :=
          trappedInterior_closed_under_adj h1 hF (tileRing_finite R L S le_rfl) hiso hy_DS hxy.symm
        let x' : ↥DC := ⟨x, hx_DC⟩
        have hx'A : x' ∈ A := by
          rcases hxAG with ⟨u, huA, hux⟩ | hxNotDC
          · exact (Subtype.ext hux : u = x') ▸ huA
          · exact (hxNotDC hx_DC).elim
        have hx'notB : x' ∉ B := fun h ↦ hxNotBG ⟨x', h, rfl⟩
        exact hsep.2 ⟨hx'A, hx'notB⟩ ⟨hy'B, hy'notA⟩ hxy
    have hAB_eq : A_G ∩ B_G = Subtype.val '' (A ∩ B) := by
      ext z
      constructor
      · rintro ⟨hzA | hzNotDC, ⟨y', hy'B, rfl⟩⟩
        · obtain ⟨x', hx'A, hxy⟩ := hzA
          exact ⟨y', ⟨Subtype.ext hxy ▸ hx'A, hy'B⟩, rfl⟩
        · exact (hzNotDC y'.2).elim
      · rintro ⟨x', ⟨hx'A, hx'B⟩, rfl⟩
        exact ⟨.inl ⟨x', hx'A, rfl⟩, ⟨x', hx'B, rfl⟩⟩
    have hcard3_G : (A_G ∩ B_G).encard ≤ 3 := by
      rw [hAB_eq]; exact (Set.encard_image_le _ _).trans hcard3
    have hdisj_U_DC : Disjoint U_S DC :=
      Set.disjoint_union_right.mpr
        ⟨Set.disjoint_left.mpr fun _ hu hd ↦ hd.1 (.inr hu),
          (uniqueInfiniteComp_disjoint h1 hK_S).symm.mono_right Set.subset_union_left⟩
    have hU_sub_AB : U_S ⊆ A_G \ B_G := fun z hzU ↦
      ⟨.inr (Set.disjoint_left.mp hdisj_U_DC hzU),
        fun ⟨y', _, hyz⟩ ↦ Set.disjoint_left.mp hdisj_U_DC hzU (hyz ▸ y'.2)⟩
    have hnot_sub_A : ¬ (A_G \ B_G).Subsingleton := by
      intro hsub
      exact (uniqueInfiniteComp_infinite h1 hK_S).not_finite
        (Set.Subsingleton.finite (hsub.anti hU_sub_AB))
    have hsub_B : (B_G \ A_G).Subsingleton := (hq4.2 hsep_G hcard3_G).resolve_left hnot_sub_A
    intro x hx y hy
    have hxG : x.1 ∈ B_G \ A_G := ⟨⟨x, hx.1, rfl⟩, fun h ↦ by
      rcases h with ⟨u, huA, hux⟩ | hnot
      · exact hx.2 (Subtype.ext hux ▸ huA)
      · exact hnot x.2⟩
    have hyG : y.1 ∈ B_G \ A_G := ⟨⟨y, hy.1, rfl⟩, fun h ↦ by
      rcases h with ⟨u, huA, huy⟩ | hnot
      · exact hy.2 (Subtype.ext huy ▸ huA)
      · exact hnot y.2⟩
    exact Subtype.ext (hsub_B hxG hyG)
  -- Hypothesis 5: 4-spoke ring barrier using the four rings `R₀ + 1, R₀ + 2, R₀ + 3, R₀ + 4`.
  have hbarrier : ∀ S_sep : Set ↥DC, S_sep.encard ≤ 3 →
      ∃ R_bar : Set ↥DC, Disjoint R_bar S_sep ∧ (H.induce R_bar).Connected ∧
        (R_bar ∩ ({v₁, v₂, v₃, v₄} : Set ↥DC)).Nonempty ∧
        ∀ ⦃a b : ↥DC⦄ (p : H.Walk a b), a ∈ B₀ → b ∈ C_out →
          ∃ z ∈ p.support, z ∈ R_bar := by
    intro S_sep hS_sep
    let CrH : ∀ (r : ℕ), r ≤ S → Set ↥DC := fun r hr ↦ {x | x.1 ∈ tileRing R L r hr}
    have hCr_disj : ∀ {r₁ r₂ : ℕ} (h1' : 1 ≤ r₁) (hlt : r₁ < r₂) (h2' : r₂ ≤ S),
        Disjoint (CrH r₁ (by omega)) (CrH r₂ h2') := fun h1' hlt h2' ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        Set.disjoint_left.mp
          (tileRing_disjoint_of_lt hR (fun a b h ↦ Nat.lt_of_succ_lt (hord a b h)) hpw
            h1' hlt h2') hx₁ hx₂
    have hex_r : ∃ r : ℕ, R₀ + 1 ≤ r ∧ ∃ hr : r < S, Disjoint (CrH r (le_of_lt hr)) S_sep := by
      rcases exists_disjoint_of_four_pairwise_disjoint
          (hCr_disj (r₁ := R₀ + 1) (r₂ := R₀ + 2) (by omega) (by omega) (by omega))
          (hCr_disj (r₁ := R₀ + 1) (r₂ := R₀ + 3) (by omega) (by omega) (by omega))
          (hCr_disj (r₁ := R₀ + 1) (r₂ := R₀ + 4) (by omega) (by omega) (by omega))
          (hCr_disj (r₁ := R₀ + 2) (r₂ := R₀ + 3) (by omega) (by omega) (by omega))
          (hCr_disj (r₁ := R₀ + 2) (r₂ := R₀ + 4) (by omega) (by omega) (by omega))
          (hCr_disj (r₁ := R₀ + 3) (r₂ := R₀ + 4) (by omega) (by omega) (by omega)) hS_sep with
        h | h | h | h
      · exact ⟨R₀ + 1, le_rfl, by omega, h⟩
      · exact ⟨R₀ + 2, by omega, by omega, h⟩
      · exact ⟨R₀ + 3, by omega, by omega, h⟩
      · exact ⟨R₀ + 4, by omega, by omega, h⟩
    obtain ⟨r, hr_lo, hrS, hCr_S⟩ := hex_r
    obtain ⟨PN, PS, PW, PE, hPN_sub, hPS_sub, hPW_sub, hPE_sub,
      hPN_c, hPS_c, hPW_c, hPE_c, hPN_r, hPS_r, hPW_r, hPE_r,
      hvN_PN, hvS_PS, hvW_PW, hvE_PE, hNS, hNW, hNE, hSW, hSE, hWE⟩ :=
      exists_four_spokes h1 hR hF hF_tail hlo hord hpw hdisjF W hiso
        (htrap S hS1 le_rfl) (by omega : 1 ≤ r) hrS
    let liftP : Set V → Set ↥DC := fun P ↦ {x | x.1 ∈ P}
    have hdisj_lift : ∀ {P₁ P₂ : Set V}, Disjoint P₁ P₂ → Disjoint (liftP P₁) (liftP P₂) :=
      fun h ↦ Set.disjoint_left.mpr fun x h1' h2' ↦ Set.disjoint_left.mp h h1' h2'
    have hbuild : ∀ (P : Set V) (t : ↥DC),
        P ⊆ DC → (G.induce P).Connected → (P ∩ tileRing R L r (le_of_lt hrS)).Nonempty →
        t.1 ∈ P → t ∈ ({v₁, v₂, v₃, v₄} : Set ↥DC) → Disjoint (liftP P) S_sep →
        ∃ R_bar : Set ↥DC, Disjoint R_bar S_sep ∧ (H.induce R_bar).Connected ∧
          (R_bar ∩ ({v₁, v₂, v₃, v₄} : Set ↥DC)).Nonempty ∧
          ∀ ⦃a b : ↥DC⦄ (p : H.Walk a b), a ∈ B₀ → b ∈ C_out →
            ∃ z ∈ p.support, z ∈ R_bar := by
      intro P t hP_sub hP_c hP_r htP htT hP_S
      let R_bar : Set ↥DC := CrH r (le_of_lt hrS) ∪ liftP P
      have hCr_sub_DC : tileRing R L r (le_of_lt hrS) ⊆ DC :=
        (inner_ring_subset_trappedDisk h1 hR hF hF_tail hlo hord hpw hdisjF
          (htrap S hS1 le_rfl) (by omega) hrS).trans Set.subset_union_left
      refine ⟨R_bar, Set.disjoint_union_left.mpr ⟨hCr_S, hP_S⟩, ?_,
        ⟨t, .inr htP, htT⟩, fun a b p haB hbC ↦ ?_⟩
      · obtain ⟨u, huP, huCr⟩ := hP_r
        exact connected_induce_union_of_inter
          (induce_connected_of_subset hCr_sub_DC
            (tileRing_connected R L (fun x y h ↦ Nat.lt_of_succ_lt (hord x y h))
              r (by omega) (le_of_lt hrS)))
          (induce_connected_of_subset hP_sub hP_c)
          ⟨⟨u, hCr_sub_DC huCr⟩, huCr, huP⟩
      · have ha_notU : a.1 ∉ uniqueInfiniteComp G h1 (tileRing R L r (le_of_lt hrS) ∪ F)
            ((tileRing_finite R L r (le_of_lt hrS)).union hF) :=
          graphBall_notMem_U_of_le h1 hr_lo (le_of_lt hrS) hR hF hF_tail hlo hord hpw hdisjF
            hiso htrap haB
        have hb_U : b.1 ∈ uniqueInfiniteComp G h1 (tileRing R L r (le_of_lt hrS) ∪ F)
            ((tileRing_finite R L r (le_of_lt hrS)).union hF) :=
          tileRing_subset_U_of_lt h1 hR hF hF_tail hlo hord hpw hdisjF (by omega) hrS le_rfl hbC
        let pG := p.map (Embedding.induce DC).toHom
        obtain ⟨z, hzpG, hzCF⟩ := walk_hits_sep_of_notMem_mem_uniqueInfiniteComp h1
          ((tileRing_finite R L r (le_of_lt hrS)).union hF) pG ha_notU hb_U
        rw [Walk.support_map, List.mem_map] at hzpG
        obtain ⟨z', hz'p, rfl⟩ := hzpG
        have hz_notF : z'.1 ∉ F := fun hf ↦ by
          rcases z'.2 with hzD | hzC
          · exact hzD.1 (.inl (.inr hf))
          · exact Set.disjoint_left.mp (tileRing_disj_F hlo hdisjF hF_tail S le_rfl) hzC hf
        exact ⟨z', hz'p, .inl (hzCF.resolve_right hz_notF)⟩
    rcases exists_disjoint_of_four_pairwise_disjoint
        (hdisj_lift hNS) (hdisj_lift hNW) (hdisj_lift hNE)
        (hdisj_lift hSW) (hdisj_lift hSE) (hdisj_lift hWE) hS_sep with
      h | h | h | h
    · exact hbuild PN v₁ hPN_sub hPN_c hPN_r hvN_PN (by simp) h
    · exact hbuild PS v₃ hPS_sub hPS_c hPS_r hvS_PS (by simp) h
    · exact hbuild PW v₄ hPW_sub hPW_c hPW_r hvW_PW (by simp) h
    · exact hbuild PE v₂ hPE_sub hPE_c hPE_r hvE_PE (by simp) h
  -- Apply `exists_twoDisjointPaths_of_ringBarrier` to extract two disjoint crossing paths in `H`.
  obtain ⟨p₁, p₂, -, -, hdisj_p⟩ :=
    exists_twoDisjointPaths_of_ringBarrier H v₁ v₂ v₃ v₄
      (ne_of_apply_ne Subtype.val hv12) (ne_of_apply_ne Subtype.val hv13)
      (ne_of_apply_ne Subtype.val hv14) (ne_of_apply_ne Subtype.val hv23)
      (ne_of_apply_ne Subtype.val hv24) (ne_of_apply_ne Subtype.val hv34)
      B₀ C_out hB₀_np hT_sub hdisj_B₀ hint_q4 hbarrier
  -- Lift the two disjoint paths `(v₁ -- v₃, v₂ -- v₄)` back into `G` inside `DC`.
  let qNS := p₁.map (Embedding.induce DC).toHom
  let qWE := p₂.map (Embedding.induce DC).toHom
  have hqNS_DC : ∀ z ∈ qNS.support, z ∈ DC := fun z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz; obtain ⟨u, -, rfl⟩ := hz; exact u.2
  have hqWE_DC : ∀ z ∈ qWE.support, z ∈ DC := fun z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz; obtain ⟨u, -, rfl⟩ := hz; exact u.2
  have hq_disj : Disjoint {v : V | v ∈ qWE.support} {v : V | v ∈ qNS.support} := by
    rw [Set.disjoint_left]
    intro z hz₂ hz₁
    rw [Set.mem_ofPred_eq, Walk.support_map, List.mem_map] at hz₁ hz₂
    obtain ⟨u₁, hu₁, rfl⟩ := hz₁
    obtain ⟨u₂, hu₂, hu_eq⟩ := hz₂
    exact hdisj_p hu₁ (Subtype.ext hu_eq.symm ▸ hu₂)
  obtain ⟨hN_U, hS_U, hW_U, hE_U⟩ :=
    wings_subset_U_outer h1 hS1 hR hF hF_tail hlo hord hpw hdisjF W
  have hU_disj_DC : Disjoint U_S DC :=
    Set.disjoint_union_right.mpr
      ⟨Set.disjoint_left.mpr fun _ hu hd ↦ hd.1 (.inr hu),
        (uniqueInfiniteComp_disjoint h1 hK_S).symm.mono_right Set.subset_union_left⟩
  obtain ⟨M_DC, hM_DC⟩ := exists_ray_index_bound R hDC_fin
  let hi : ℕ := max (L ⟨2 * S + 2, by omega⟩).hi M_DC + 1
  have hlo_last := hlo ⟨2 * S + 2, by omega⟩
  have hl_last := (L ⟨2 * S + 2, by omega⟩).lo_le_hi
  have hord_mid := hord ⟨S + 1, by omega⟩ ⟨2 * S + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have hord_top := hord ⟨0, by omega⟩ ⟨S + 1 - S, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have hord_bot := hord ⟨S + 1 + S, by omega⟩ ⟨2 * S + 2, by omega⟩
    (Fin.lt_def.mpr (by dsimp; omega))
  have hlo0 := hlo ⟨0, by omega⟩
  have hloTop := hlo ⟨S + 1 - S, by omega⟩
  have hloMid := hlo ⟨S + 1, by omega⟩
  have hl0 := (L ⟨0, by omega⟩).lo_le_hi
  have hlMid := (L ⟨S + 1, by omega⟩).lo_le_hi
  have hlBot := (L ⟨S + 1 + S, by omega⟩).lo_le_hi
  have hDC_disj_F : Disjoint DC F :=
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_left.mpr fun _ hd hf ↦ hd.1 (.inl (.inr hf)),
        tileRing_disj_F hlo hdisjF hF_tail S le_rfl⟩
  let trackA : Set V := W.wingW ∪ {v | v ∈ qWE.support} ∪ W.wingEFin hi
  let trackB : Set V := wingN R L S le_rfl n₀ ∪ {v | v ∈ qNS.support} ∪ wingSFin R L S le_rfl hi
  refine ⟨{
    hi := hi
    n₀_lt_hi := by dsimp [hi]; omega
    exitSpec := none
    exitCol_ne := fun _ _ h ↦ nomatch h
    trackA := trackA
    trackB := trackB
    trackA_fin := (W.wingW_finite.union qWE.support.finite_toSet).union (W.wingEFin_finite hi)
    trackB_fin := ((wingN_finite R L S le_rfl n₀).union qNS.support.finite_toSet).union
      (raySeg_finite _ _ _)
    trackA_conn := by
      have h1' := connected_induce_union_of_adj' (W.wingW_connected hlo hord)
        (connected_induce_walk_support qWE)
        (.inr W.pArmW.end_mem_support) qWE.end_mem_support W.adj_xW_vW
      exact connected_induce_union_of_adj' h1'
        (W.wingEFin_connected hlo hord (by dsimp [hi]; omega))
        (.inr qWE.start_mem_support) (.inr W.pArmE.end_mem_support) W.adj_xE_vE.symm
    trackB_conn := by
      have hadjN : G.Adj ((R oM).1 ((L ⟨S + 1 - S, by omega⟩).lo - 1)) vN := by
        have := (R oM).adj ((L ⟨S + 1 - S, by omega⟩).lo - 1)
        rwa [Nat.sub_add_cancel (by omega)] at this
      have h1' := connected_induce_union_of_adj' (wingN_connected R L hlo hord S le_rfl)
        (connected_induce_walk_support qNS)
        (.inl ⟨(L ⟨S + 1 - S, by omega⟩).lo - 1, by omega, le_rfl, rfl⟩)
        qNS.start_mem_support hadjN
      have hadjS : G.Adj vS ((R oM).1 ((L ⟨S + 1 + S, by omega⟩).hi + 1)) :=
        (R oM).adj (L ⟨S + 1 + S, by omega⟩).hi
      exact connected_induce_union_of_adj' h1'
        (connected_induce_raySeg (R oM) (lo := (L ⟨S + 1 + S, by omega⟩).hi + 1) (hi := hi)
          (by dsimp [hi]; omega))
        (.inr qNS.end_mem_support) ⟨_, le_rfl, by dsimp [hi]; omega, rfl⟩ hadjS
    disjoint_AB := by
      have hW_S : Disjoint W.wingW (wingSFin R L S le_rfl hi) :=
        ((W.wingW_disj_ray_ge_oM hR hS1 le_rfl).mono_right (rayTail_subset_range _ _)).mono_right
          (wingSFin_subset_wingSInf hi)
      have hE_S : Disjoint (W.wingEFin hi) (wingSFin R L S le_rfl hi) :=
        ((W.wingEInf_disj_ray_le_oM hR hS1 le_rfl).mono_right (rayTail_subset_range _ _)).mono
          (W.wingEFin_subset_wingEInf hi) (wingSFin_subset_wingSInf hi)
      refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
          ⟨W.wingW_disj_wingN hR hpw hS1, hU_disj_DC.mono hW_U hqNS_DC⟩, hW_S⟩
      · exact Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
          ⟨hU_disj_DC.symm.mono hqWE_DC hN_U, hq_disj⟩,
          hU_disj_DC.symm.mono hqWE_DC ((wingSFin_subset_wingSInf hi).trans hS_U)⟩
      · exact Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
          ⟨(W.wingEInf_disj_wingN hR hpw hS1).mono_left (W.wingEFin_subset_wingEInf hi),
            hU_disj_DC.mono ((W.wingEFin_subset_wingEInf hi).trans hE_U) hqNS_DC⟩, hE_S⟩
    adj_AB := ⟨W.xL, .inl (.inl (.inl (.inr W.pTouchL.end_mem_support))),
      W.wL, .inl (.inl (.inr W.wL_mem)), W.adj_xL_wL⟩
    startA_mem := .inl (.inl (.inl (.inl ⟨n₀ + 1, le_rfl, by omega, rfl⟩)))
    startB_mem := .inl (.inl (.inl ⟨n₀ + 1, le_rfl, by omega, rfl⟩))
    endA_mem := .inr (.inl (.inl ⟨hi, by dsimp [hi]; omega, le_rfl, rfl⟩))
    endB_mem := .inr ⟨hi, by dsimp [hi]; omega, le_rfl, rfl⟩
    trackA_disj_F := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨W.wingW_disj_F hdisjF hF_tail, hDC_disj_F.mono_left hqWE_DC⟩,
      (W.wingEInf_disj_F hdisjF hF_tail).mono_left (W.wingEFin_subset_wingEInf hi)⟩
    trackB_disj_F := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨wingN_disj_F hdisjF hF_tail S le_rfl, hDC_disj_F.mono_left hqNS_DC⟩,
      (wingSInf_disj_F hlo hF_tail S le_rfl).mono_left (wingSFin_subset_wingSInf hi)⟩
    trackA_disj_otherCol := fun c o hc _ ↦
      Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨W.wingW_disj_otherCol hR hS1 c o hc,
          (otherCol_disj_trappedDisk_union h1 hR hF hF_init hF_tail hlo hdisjF c o hc).mono_left
            hqWE_DC⟩,
        (W.wingEInf_disj_otherCol hR hS1 c o hc).mono_left (W.wingEFin_subset_wingEInf hi)⟩
    trackB_disj_otherCol := fun c o hc ↦
      Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨wingN_disj_otherCol hR L S le_rfl n₀ c o hc,
          (otherCol_disj_trappedDisk_union h1 hR hF hF_init hF_tail hlo hdisjF c o hc).mono_left
            hqNS_DC⟩,
        (wingSInf_disj_otherCol hR L S le_rfl c o hc).mono_left (wingSFin_subset_wingSInf hi)⟩
    ray_le_hi := fun i n hv ↦ by
      rcases hv with ((h | h) | h) | ((h | h) | h)
      · exact (W.wingW_ray_le_last hR hord i n h).trans (by dsimp [hi]; omega)
      · exact (hM_DC i n (hqWE_DC _ h)).trans (by dsimp [hi]; omega)
      · exact W.wingEFin_ray_le_hi hR hord (by dsimp [hi]; omega) i n h
      · exact (wingN_ray_le_last hR hord le_rfl i n h).trans (by dsimp [hi]; omega)
      · exact (hM_DC i n (hqNS_DC _ h)).trans (by dsimp [hi]; omega)
      · exact wingSFin_ray_le_hi hR L le_rfl i n h }⟩

/-- **Complete Two-Case Tile-Stage Builder**: for any quasi-$4$-connected one-ended locally finite
graph `G` whose `R₀`-balls are non-Wagner-planar, given any cofinal comb-ray system of width
`2 * S + 3` (`R₀ + 5 ≤ S`) and finite barrier `F` beyond `n₀`, produces a `TileStage` in middle
column `m` by dispatching between the jump case (`SimpleGraph.tileStage_of_jump`) and the trapped
case (`PaperLib.SimpleGraph.tileStage_of_trapped`). -/
theorem exists_tileStage
    {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) (hq4 : G.IsQuasiFourConnected)
    {R₀ : ℕ} (hR₀ : ∀ v : V, ¬ (G.induce (G.graphBall v R₀)).IsWagnerPlanar)
    {m S : ℕ} (hm : 2 ≤ m) (hS : R₀ + 5 ≤ S)
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    (hcofinal : ∀ (K : Set V), K.Finite → ∀ n : ℕ,
      ∃ L : CombLayer G R, n ≤ L.lo ∧ Disjoint L.verts K)
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_init : ∀ i, raySeg (R i) 0 n₀ ⊆ F)
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F) :
    Nonempty (TileStage G R ⟨0, by omega⟩ ⟨S + 1, by omega⟩
      ⟨2 * S + 2, by omega⟩ F n₀) := by
  obtain ⟨L, hlo, hord, hpw, hdisjF, hiso⟩ :=
    exists_isolated_tile h1 (by omega) hR hcofinal hF hF_tail
  by_cases hjump : ∃ r : ℕ, 1 ≤ r ∧ ∃ hr : r ≤ S,
      (R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1
        (L ⟨S + 1, by omega⟩).lo ∈
      uniqueInfiniteComp G h1 (tileRing R L r hr ∪ F) ((tileRing_finite R L r hr).union hF)
  · obtain ⟨r, hr1, hrS, hvQ_inf⟩ := hjump
    exact tileStage_of_jump h1 hm (by omega) hR hF hF_init hF_tail L hlo hord hpw hdisjF
      r hr1 hrS hvQ_inf
  · push Not at hjump
    exact tileStage_of_trapped h1 hq4 hR₀ hS hR hF hF_init hF_tail L hlo hord hpw hdisjF
      hiso hjump

end GridTileSection

end PaperLib.SimpleGraph
