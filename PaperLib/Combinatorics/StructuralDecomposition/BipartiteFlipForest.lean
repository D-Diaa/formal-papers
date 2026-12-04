module

public import PaperLib.Combinatorics.StructuralDecomposition.BipartiteFlipQuotient
import Mathlib.Data.Finset.Sort

/-!
# Quotient Flip-and-Star-Forest Decomposition of Stable Ordered Bipartite Graphs

This module proves the Gajarský–Pilipczuk–Toruńczyk quotient flip-and-star-forest decomposition
theorem under standard Lean axioms (`PaperLib.SimpleGraph.bipartite_flip_starForest_decomposition`):
combining the top-down `k`-freeze division (`BipartiteFreezeDivision`), the seven-block flip
construction (`BipartiteFlipQuotient`), a `2d² + d + 1` weak `2`-reachability bound on the body
quotient under birth-time order, and `(2d + 1)`-bucket star leaf-splitting (`BipartiteFlipCore`).

## Main results

* `PaperLib.SimpleGraph.bipartite_flip_starForest_decomposition`: full unconditional proof of the
  Gajarský–Pilipczuk–Toruńczyk main decomposition lemma under standard Lean axioms.

## References

* J. Gajarský, M. Pilipczuk, and S. Toruńczyk, "Stable Graphs of Bounded Twin-Width",
  in *Proc. 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, Article 29,
  2022, pp. 1–12, Main Lemma, `doi:10.1145/3531130.3533345`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

namespace ColoredBipartiteGraph

section StarForestAssembly

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [LinearOrder X] [LinearOrder Y]

/-- Core theorem for `3 ≤ k` when threshold step `t₀` satisfies `(S.div t₀).2.card = 2 * d + 1`. -/
private lemma decompose_core_right_threshold {G : ColoredBipartiteGraph X Y} {d k : ℕ}
    (hk : 3 ≤ k) (hqchG : G.quasiChainNumber ≤ k) (S : BipartiteUncontractionSeq G d)
    (t₀ : Fin (S.len + 1)) (hcardX₀ : 2 * d < (S.div t₀).1.card)
    (hcardY₀ : (S.div t₀).2.card = 2 * d + 1) :
    ∃ (D : Finset (Finset X) × Finset (Finset Y))
      (UX : Fin (flipDecompositionRBound d) → Set D.1)
      (UY : Fin (flipDecompositionRBound d) → Set D.2)
      (G' : ColoredBipartiteGraph X Y),
      IsConvexDivision D ∧
      IsBipartiteQFlip (flipDecompositionQBound k d) G G' ∧
      let H := G'.quotientGraph D.1 D.2
      (∀ (A : D.1) (B : D.2), H.Adj A B →
        ∃ i : Fin (flipDecompositionRBound d), A ∈ UX i ∧ B ∈ UY i) ∧
      (∀ i : Fin (flipDecompositionRBound d), (H.induce (UX i) (UY i)).IsBipartiteStarForest) ∧
      (∀ (i : Fin (flipDecompositionRBound d))
          (C : (H.induce (UX i) (UY i)).toSimpleGraph.ConnectedComponent),
        (G.induce
          {x : X | ∃ A : UX i, Sum.inl A ∈ C.supp ∧ x ∈ A.1.1}
          {y : Y | ∃ B : UY i, Sum.inr B ∈ C.supp ∧ y ∈ B.1.1}).quasiChainNumber ≤ k - 1) := by
  classical
  obtain ⟨F⟩ := exists_freezeDivision hk hqchG S t₀ hcardX₀ (by omega)
  obtain ⟨Q⟩ := exists_flipQuotientDecomp hqchG hcardY₀ F
  let G' := Q.G'
  have hqflip := Q.qflip
  let H := G'.quotientGraph F.DX F.DY
  let DX_top_pure := Q.dXTopPure
  let DX_top_act := Q.dXTopAct
  let DX_body := Q.dXBody
  let DY_top := Q.dYTop
  let DY_body := Q.dYBody
  have hDY_top_card := Q.DY_top_card_le
  have hDX_act_card := Q.DX_act_card_le
  have hpure_isolated := Q.pure_isolated
  have hact_mixed := Q.act_mixed
  have htopY_mixed := Q.topY_mixed
  have hbody_adj_not_pure := Q.body_adj_not_pure
  -- Build `H_body` and prove `|WReach_2| < 2 * d * d + d + 2`!
  let UX_body : Set F.DX := {A : F.DX | A.1 ∈ DX_body}
  let UY_body : Set F.DY := {B : F.DY | B.1 ∈ DY_body}
  let Hbody := H.induce UX_body UY_body
  let bTime : UX_body ⊕ UY_body → ℕ := fun v ↦
    match v with
    | Sum.inl A => (F.birthX A.1.1).map (fun p ↦ p.1.1) |>.getD 0
    | Sum.inr B => (F.birthY B.1.1).map (fun p ↦ p.1.1) |>.getD 0
  let cardV : ℕ := Fintype.card (UX_body ⊕ UY_body) + 1
  let eqvV := Fintype.equivFin (UX_body ⊕ UY_body)
  let pos (v : UX_body ⊕ UY_body) : ℕ := cardV * bTime v + (eqvV v).1
  have hpos_inj : Function.Injective pos := fun u v heq ↦ by
    have h1 := (eqvV u).2
    have h2 := (eqvV v).2
    have hmod : (eqvV u).1 = (eqvV v).1 := by
      have hdiv : cardV * bTime u + (eqvV u).1 = cardV * bTime v + (eqvV v).1 := heq
      have h1' : (eqvV u).1 < cardV := by dsimp [cardV]; omega
      have h2' : (eqvV v).1 < cardV := by dsimp [cardV]; omega
      have hq : bTime u = bTime v := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : cardV * (bTime u + 1) ≤ cardV * bTime v := Nat.mul_le_mul_left cardV hlt
          rw [mul_add, mul_one] at this; omega
        · have : cardV * (bTime v + 1) ≤ cardV * bTime u := Nat.mul_le_mul_left cardV hgt
          rw [mul_add, mul_one] at this; omega
      rw [hq] at hdiv; omega
    exact eqvV.injective (Fin.ext hmod)
  have hpos_le_bTime : ∀ u v, pos u < pos v → bTime u ≤ bTime v := fun u v hlt ↦ by
    by_contra hgt
    have h1 : bTime v + 1 ≤ bTime u := by omega
    have h2 : cardV * (bTime v + 1) ≤ cardV * bTime u := Nat.mul_le_mul_left cardV h1
    have h3 : (eqvV v).1 < cardV := by dsimp [cardV]; have := (eqvV v).2; omega
    rw [mul_add, mul_one] at h2
    dsimp only [pos] at hlt; omega
  have hbTime_lt_pos : ∀ u v, bTime u < bTime v → pos u < pos v := fun u v hlt ↦ by
    have h1 : cardV * (bTime u + 1) ≤ cardV * bTime v := Nat.mul_le_mul_left cardV hlt
    have h2 : (eqvV u).1 < cardV := by dsimp [cardV]; have := (eqvV u).2; omega
    rw [mul_add, mul_one] at h1
    dsimp only [pos]; omega
  -- Helper: extract birth pair for elements of `UX_body` and `UY_body`.
  have hbirthX_ex : ∀ A : UX_body, ∃ tA cA, F.birthX A.1.1 = some (tA, cA) := fun A ↦ by
    have hs := ((Q.mem_DX_body A.1.1).mp A.2).2
    cases h : F.birthX A.1.1 with
    | none => simp [h] at hs
    | some p => exact ⟨p.1, p.2, rfl⟩
  have hbirthY_ex : ∀ B : UY_body, ∃ tB cB, F.birthY B.1.1 = some (tB, cB) := fun B ↦ by
    have hs := ((Q.mem_DY_body B.1.1).mp B.2).2
    cases h : F.birthY B.1.1 with
    | none => simp [h] at hs
    | some p => exact ⟨p.1, p.2, rfl⟩
  -- Backward 1-reachability bound (`≤ d`) on both sides!
  have hwreach1_X : ∀ A : UX_body,
      (Finset.univ.filter fun B : UY_body ↦ bTime (Sum.inr B) < bTime (Sum.inl A) ∧
        Hbody.Adj A B).card ≤ d := by
    intro A
    obtain ⟨tA, cA, hbA⟩ := hbirthX_ex A
    have hspecA := F.bornX_spec A.1.1 A.1.2 tA cA hbA
    let S1 := Finset.univ.filter fun B : UY_body ↦
      bTime (Sum.inr B) < bTime (Sum.inl A) ∧ Hbody.Adj A B
    have hpick : ∀ B ∈ S1, ∃ W ∈ (S.div tA.castSucc).2, W ⊆ B.1.1 ∧
        G.IsMixedBip (F.parentX A.1.1 : Set X) (W : Set Y) := by
      intro B hB
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hB
      obtain ⟨tB, cB, hbB⟩ := hbirthY_ex B
      have hlt_t : tB.1 < tA.1 := by simpa [bTime, hbA, hbB] using hlt
      have hnp := (hbody_adj_not_pure A.1 B.1 tA tB cA cB hbA hbB hadj).2 hlt_t
      exact exists_mixed_subpart_right_of_not_pureCol F A.1.2 B.1.2 hbA hbB hlt_t hnp
    choose fW hfW using hpick
    let Mset := (S.div tA.castSucc).2.filter fun W : Finset Y ↦
      G.IsMixedBip (F.parentX A.1.1 : Set X) (W : Set Y)
    have hle_M : S1.card ≤ Mset.card := by
      refine Finset.card_le_card_of_injOn (fun B ↦ if hB : B ∈ S1 then fW B hB else ∅) ?_ ?_
      · intro B hB
        have hB' : B ∈ S1 := Finset.mem_coe.mp hB
        rw [Finset.mem_coe]; dsimp only; rw [dite_eq_left hB']
        exact Finset.mem_filter.mpr ⟨(hfW B hB').1, (hfW B hB').2.2⟩
      · intro B₁ hB₁ B₂ hB₂ heq
        have hB₁' : B₁ ∈ S1 := Finset.mem_coe.mp hB₁
        have hB₂' : B₂ ∈ S1 := Finset.mem_coe.mp hB₂
        dsimp only at heq
        rw [dite_eq_left hB₁', dite_eq_left hB₂'] at heq
        by_contra hne
        obtain ⟨y, hy⟩ := (S.convex tA.castSucc).2.1.1 (fW B₁ hB₁') (hfW B₁ hB₁').1
        exact Finset.disjoint_left.mp
          (F.convex.2.1.2.1 B₁.1.2 B₂.1.2 (fun h ↦ hne (Subtype.ext (Subtype.ext h))))
          ((hfW B₁ hB₁').2.1 hy) ((hfW B₂ hB₂').2.1 (heq ▸ hy))
    exact hle_M.trans (card_mixedY_le_of_divisionWidth_le (S.width_le tA.castSucc)
      hspecA.2.2.1 ((S.convex tA.castSucc).1.1 _ hspecA.2.2.1))
  have hwreach1_Y : ∀ B : UY_body,
      (Finset.univ.filter fun A : UX_body ↦ bTime (Sum.inl A) < bTime (Sum.inr B) ∧
        Hbody.Adj A B).card ≤ d := by
    intro B
    obtain ⟨tB, cB, hbB⟩ := hbirthY_ex B
    have hspecB := F.bornY_spec B.1.1 B.1.2 tB cB hbB
    let S1 := Finset.univ.filter fun A : UX_body ↦
      bTime (Sum.inl A) < bTime (Sum.inr B) ∧ Hbody.Adj A B
    have hpick : ∀ A ∈ S1, ∃ U ∈ (S.div tB.castSucc).1, U ⊆ A.1.1 ∧
        G.IsMixedBip (U : Set X) (F.parentY B.1.1 : Set Y) := by
      intro A hA
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hA
      obtain ⟨tA, cA, hbA⟩ := hbirthX_ex A
      have hlt_t : tA.1 < tB.1 := by simpa [bTime, hbA, hbB] using hlt
      have hnp := (hbody_adj_not_pure A.1 B.1 tA tB cA cB hbA hbB hadj).1 hlt_t
      exact exists_mixed_subpart_left_of_not_pureCol F A.1.2 B.1.2 hbA hbB hlt_t hnp
    choose fU hfU using hpick
    let Mset := (S.div tB.castSucc).1.filter fun U : Finset X ↦
      G.IsMixedBip (U : Set X) (F.parentY B.1.1 : Set Y)
    have hle_M : S1.card ≤ Mset.card := by
      refine Finset.card_le_card_of_injOn (fun A ↦ if hA : A ∈ S1 then fU A hA else ∅) ?_ ?_
      · intro A hA
        have hA' : A ∈ S1 := Finset.mem_coe.mp hA
        rw [Finset.mem_coe]; dsimp only; rw [dite_eq_left hA']
        exact Finset.mem_filter.mpr ⟨(hfU A hA').1, (hfU A hA').2.2⟩
      · intro A₁ hA₁ A₂ hA₂ heq
        have hA₁' : A₁ ∈ S1 := Finset.mem_coe.mp hA₁
        have hA₂' : A₂ ∈ S1 := Finset.mem_coe.mp hA₂
        dsimp only at heq
        rw [dite_eq_left hA₁', dite_eq_left hA₂'] at heq
        by_contra hne
        obtain ⟨x, hx⟩ := (S.convex tB.castSucc).1.1 (fU A₁ hA₁') (hfU A₁ hA₁').1
        exact Finset.disjoint_left.mp
          (F.convex.1.2.1 A₁.1.2 A₂.1.2 (fun h ↦ hne (Subtype.ext (Subtype.ext h))))
          ((hfU A₁ hA₁').2.1 hx) ((hfU A₂ hA₂').2.1 (heq ▸ hx))
    exact hle_M.trans (card_mixedX_le_of_divisionWidth_le (S.width_le tB.castSucc)
      hspecB.2.2.1 ((S.convex tB.castSucc).2.1.1 _ hspecB.2.2.1))
  -- Case 2b helper: `t_{B'} < t_B < t_A` with `Hbody.Adj A B` and `Hbody.Adj A B'` → `≤ d * d`!
  have hcase2b_Y : ∀ B : UY_body,
      (Finset.univ.filter fun B' : UY_body ↦
        bTime (Sum.inr B') < bTime (Sum.inr B) ∧
        ∃ A : UX_body, bTime (Sum.inr B) < bTime (Sum.inl A) ∧
          Hbody.Adj A B ∧ Hbody.Adj A B').card ≤ d * d := by
    intro B
    obtain ⟨tB, cB, hbB⟩ := hbirthY_ex B
    have hspecB := F.bornY_spec B.1.1 B.1.2 tB cB hbB
    let S2b := Finset.univ.filter fun B' : UY_body ↦
      bTime (Sum.inr B') < bTime (Sum.inr B) ∧
      ∃ A : UX_body, bTime (Sum.inr B) < bTime (Sum.inl A) ∧ Hbody.Adj A B ∧ Hbody.Adj A B'
    let M1 := (S.div tB.castSucc).1.filter fun U : Finset X ↦
      G.IsMixedBip (U : Set X) (F.parentY B.1.1 : Set Y)
    have hM1_le : M1.card ≤ d := card_mixedX_le_of_divisionWidth_le (S.width_le tB.castSucc)
      hspecB.2.2.1 ((S.convex tB.castSucc).2.1.1 _ hspecB.2.2.1)
    have hpick : ∀ B' ∈ S2b, ∃ U ∈ M1, ∃ W ∈ (S.div tB.castSucc).2,
        W ⊆ B'.1.1 ∧ G.IsMixedBip (U : Set X) (W : Set Y) := by
      intro B' hB'
      obtain ⟨_, hltBB', A, hltBA, hAB, hAB'⟩ := Finset.mem_filter.mp hB'
      obtain ⟨tB', cB', hbB'⟩ := hbirthY_ex B'
      obtain ⟨tA, cA, hbA⟩ := hbirthX_ex A
      have hspecA := F.bornX_spec A.1.1 A.1.2 tA cA hbA
      have hspecB' := F.bornY_spec B'.1.1 B'.1.2 tB' cB' hbB'
      have htB'B : tB'.1 < tB.1 := by simpa [bTime, hbB', hbB] using hltBB'
      have htBA : tB.1 < tA.1 := by simpa [bTime, hbB, hbA] using hltBA
      have hle_tBA : tB.castSucc ≤ tA.castSucc := by
        simp only [Fin.le_def, Fin.val_castSucc]; omega
      obtain ⟨Astar, ⟨hAstar, hsubAstar⟩, _⟩ := S.exists_unique_superset_left hle_tBA hspecA.2.2.1
      -- Claim 1: `(Astar, parentY B)` is mixed!
      have hAstar_mix : G.IsMixedBip (Astar : Set X) (F.parentY B.1.1 : Set Y) := by
        rw [isMixedBip_iff_not_isPureBip]
        intro hpure
        have hnpAB := (hbody_adj_not_pure A.1 B.1 tA tB cA cB hbA hbB hAB).2 htBA
        obtain ⟨y₀, hy₀⟩ := F.convex.2.1.1 B.1.1 B.1.2
        have hle_B_tA : tB.succ ≤ tA.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
        obtain ⟨W₀, hW₀, hW₀B, _⟩ := S.exists_subpart_mem_right hle_B_tA hspecB.2.1 hy₀
        rcases hpure with h0 | h1
        · cases cA with
          | false =>
            exact hnpAB fun x hx y hy ↦
              h0 x ((hspecA.2.2.2.1.trans hsubAstar) hx) y (hspecB.2.2.2.1 hy)
          | true =>
            exact hspecA.2.2.2.2.1 W₀ hW₀ fun x hx y hy ↦
              h0 x (hsubAstar hx) y ((hW₀B.trans hspecB.2.2.2.1) hy)
        · cases cA with
          | true =>
            exact hnpAB fun x hx y hy ↦
              h1 x ((hspecA.2.2.2.1.trans hsubAstar) hx) y (hspecB.2.2.2.1 hy)
          | false =>
            exact hspecA.2.2.2.2.1 W₀ hW₀ fun x hx y hy ↦
              h1 x (hsubAstar hx) y ((hW₀B.trans hspecB.2.2.2.1) hy)
      -- Claim 2: `B'` contains some `W ∈ (S.div tB.castSucc).2` mixed with `Astar`!
      have hW_ex : ∃ W ∈ (S.div tB.castSucc).2, W ⊆ B'.1.1 ∧
          G.IsMixedBip (Astar : Set X) (W : Set Y) := by
        by_contra hnone
        push Not at hnone
        have hle_B'B : tB'.succ ≤ tB.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
        have hnpAB' := (hbody_adj_not_pure A.1 B'.1 tA tB' cA cB' hbA hbB' hAB').2
          (lt_trans htB'B htBA)
        apply hnpAB'
        have hall : G.IsPureCol cA (Astar : Set X) (B'.1.1 : Set Y) := by
          have hsub_each : ∀ W ∈ (S.div tB.castSucc).2, W ⊆ B'.1.1 →
              G.IsPureCol cA (Astar : Set X) (W : Set Y) := by
            intro W hW hWB'
            have hpure := not_not.mp (isMixedBip_iff_not_isPureBip.not.mp (hnone W hW hWB'))
            obtain ⟨y, hy⟩ := (S.convex tB.castSucc).2.1.1 W hW
            obtain ⟨W', hW', hW'W, _⟩ := S.exists_subpart_mem_right hle_tBA hW hy
            rcases hpure with h0 | h1
            · cases cA with
              | false => exact h0
              | true =>
                exact False.elim (hspecA.2.2.2.2.1 W' hW' fun x hx y hy ↦
                  h0 x (hsubAstar hx) y (hW'W hy))
            · cases cA with
              | true => exact h1
              | false =>
                exact False.elim (hspecA.2.2.2.2.1 W' hW' fun x hx y hy ↦
                  h1 x (hsubAstar hx) y (hW'W hy))
          cases cA with
          | false =>
            intro x hx y hy
            obtain ⟨W, hW, hWB', hyW⟩ := S.exists_subpart_mem_right hle_B'B hspecB'.2.1 hy
            exact hsub_each W hW hWB' x hx y hyW
          | true =>
            intro x hx y hy
            obtain ⟨W, hW, hWB', hyW⟩ := S.exists_subpart_mem_right hle_B'B hspecB'.2.1 hy
            exact hsub_each W hW hWB' x hx y hyW
        exact hall.mono (Finset.coe_subset.mpr (hspecA.2.2.2.1.trans hsubAstar)) Subset.rfl
      obtain ⟨W, hW, hWB', hUW⟩ := hW_ex
      exact ⟨Astar, Finset.mem_filter.mpr ⟨hAstar, hAstar_mix⟩, W, hW, hWB', hUW⟩
    choose fU hfU_mem fW hfW using hpick
    let Pset := M1.biUnion fun U ↦
      ((S.div tB.castSucc).2.filter fun W : Finset Y ↦
        G.IsMixedBip (U : Set X) (W : Set Y)).image fun W ↦ (U, W)
    have hle_P : S2b.card ≤ Pset.card := by
      refine Finset.card_le_card_of_injOn
        (fun B' ↦ if hB' : B' ∈ S2b then (fU B' hB', fW B' hB') else (∅, ∅)) ?_ ?_
      · intro B' hB'
        have hB'' : B' ∈ S2b := Finset.mem_coe.mp hB'
        rw [Finset.mem_coe]; dsimp only; rw [dite_eq_left hB'']
        exact Finset.mem_biUnion.mpr ⟨fU B' hB'', hfU_mem B' hB'',
          Finset.mem_image.mpr ⟨fW B' hB'',
            Finset.mem_filter.mpr ⟨(hfW B' hB'').1, (hfW B' hB'').2.2⟩, rfl⟩⟩
      · intro B₁ hB₁ B₂ hB₂ heq
        have hB₁' : B₁ ∈ S2b := Finset.mem_coe.mp hB₁
        have hB₂' : B₂ ∈ S2b := Finset.mem_coe.mp hB₂
        dsimp only at heq
        rw [dite_eq_left hB₁', dite_eq_left hB₂'] at heq
        have hW_eq : fW B₁ hB₁' = fW B₂ hB₂' := congrArg Prod.snd heq
        by_contra hne
        obtain ⟨y, hy⟩ := (S.convex tB.castSucc).2.1.1 (fW B₁ hB₁') (hfW B₁ hB₁').1
        exact Finset.disjoint_left.mp
          (F.convex.2.1.2.1 B₁.1.2 B₂.1.2 (fun h ↦ hne (Subtype.ext (Subtype.ext h))))
          ((hfW B₁ hB₁').2.1 hy) ((hfW B₂ hB₂').2.1 (hW_eq ▸ hy))
    have hP_le : Pset.card ≤ d * d := by
      calc Pset.card
          ≤ ∑ U ∈ M1, (((S.div tB.castSucc).2.filter fun W : Finset Y ↦
              G.IsMixedBip (U : Set X) (W : Set Y)).image fun W ↦ (U, W)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ U ∈ M1, ((S.div tB.castSucc).2.filter fun W : Finset Y ↦
              G.IsMixedBip (U : Set X) (W : Set Y)).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ ≤ ∑ _U ∈ M1, d := Finset.sum_le_sum fun U hU ↦
            card_mixedY_le_of_divisionWidth_le (S.width_le tB.castSucc)
              (Finset.mem_filter.mp hU).1 ((S.convex tB.castSucc).1.1 U (Finset.mem_filter.mp hU).1)
        _ = M1.card * d := by simp
        _ ≤ d * d := Nat.mul_le_mul_right d hM1_le
    exact hle_P.trans hP_le
  -- Symmetric Case 2b on the `X` side (`t_{A'} < t_A < t_B`)!
  have hcase2b_X : ∀ A : UX_body,
      (Finset.univ.filter fun A' : UX_body ↦
        bTime (Sum.inl A') < bTime (Sum.inl A) ∧
        ∃ B : UY_body, bTime (Sum.inl A) < bTime (Sum.inr B) ∧
          Hbody.Adj A B ∧ Hbody.Adj A' B).card ≤ d * d := by
    intro A
    obtain ⟨tA, cA, hbA⟩ := hbirthX_ex A
    have hspecA := F.bornX_spec A.1.1 A.1.2 tA cA hbA
    let S2b := Finset.univ.filter fun A' : UX_body ↦
      bTime (Sum.inl A') < bTime (Sum.inl A) ∧
      ∃ B : UY_body, bTime (Sum.inl A) < bTime (Sum.inr B) ∧ Hbody.Adj A B ∧ Hbody.Adj A' B
    let M1 := (S.div tA.castSucc).2.filter fun W : Finset Y ↦
      G.IsMixedBip (F.parentX A.1.1 : Set X) (W : Set Y)
    have hM1_le : M1.card ≤ d := card_mixedY_le_of_divisionWidth_le (S.width_le tA.castSucc)
      hspecA.2.2.1 ((S.convex tA.castSucc).1.1 _ hspecA.2.2.1)
    have hpick : ∀ A' ∈ S2b, ∃ W ∈ M1, ∃ U ∈ (S.div tA.castSucc).1,
        U ⊆ A'.1.1 ∧ G.IsMixedBip (U : Set X) (W : Set Y) := by
      intro A' hA'
      obtain ⟨_, hltAA', B, hltAB, hAB, hA'B⟩ := Finset.mem_filter.mp hA'
      obtain ⟨tA', cA', hbA'⟩ := hbirthX_ex A'
      obtain ⟨tB, cB, hbB⟩ := hbirthY_ex B
      have hspecB := F.bornY_spec B.1.1 B.1.2 tB cB hbB
      have hspecA' := F.bornX_spec A'.1.1 A'.1.2 tA' cA' hbA'
      have htA'A : tA'.1 < tA.1 := by simpa [bTime, hbA', hbA] using hltAA'
      have htAB : tA.1 < tB.1 := by simpa [bTime, hbA, hbB] using hltAB
      have hle_tAB : tA.castSucc ≤ tB.castSucc := by
        simp only [Fin.le_def, Fin.val_castSucc]; omega
      obtain ⟨Bstar, ⟨hBstar, hsubBstar⟩, _⟩ := S.exists_unique_superset_right hle_tAB hspecB.2.2.1
      have hBstar_mix : G.IsMixedBip (F.parentX A.1.1 : Set X) (Bstar : Set Y) := by
        rw [isMixedBip_iff_not_isPureBip]
        intro hpure
        have hnpAB := (hbody_adj_not_pure A.1 B.1 tA tB cA cB hbA hbB hAB).1 htAB
        obtain ⟨x₀, hx₀⟩ := F.convex.1.1 A.1.1 A.1.2
        have hle_A_tB : tA.succ ≤ tB.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
        obtain ⟨U₀, hU₀, hU₀A, _⟩ := S.exists_subpart_mem_left hle_A_tB hspecA.2.1 hx₀
        rcases hpure with h0 | h1
        · cases cB with
          | false =>
            exact hnpAB fun x hx y hy ↦
              h0 x (hspecA.2.2.2.1 hx) y ((hspecB.2.2.2.1.trans hsubBstar) hy)
          | true =>
            exact hspecB.2.2.2.2.1 U₀ hU₀ fun x hx y hy ↦
              h0 x ((hU₀A.trans hspecA.2.2.2.1) hx) y (hsubBstar hy)
        · cases cB with
          | true =>
            exact hnpAB fun x hx y hy ↦
              h1 x (hspecA.2.2.2.1 hx) y ((hspecB.2.2.2.1.trans hsubBstar) hy)
          | false =>
            exact hspecB.2.2.2.2.1 U₀ hU₀ fun x hx y hy ↦
              h1 x ((hU₀A.trans hspecA.2.2.2.1) hx) y (hsubBstar hy)
      have hU_ex : ∃ U ∈ (S.div tA.castSucc).1, U ⊆ A'.1.1 ∧
          G.IsMixedBip (U : Set X) (Bstar : Set Y) := by
        by_contra hnone
        push Not at hnone
        have hle_A'A : tA'.succ ≤ tA.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
        have hnpA'B := (hbody_adj_not_pure A'.1 B.1 tA' tB cA' cB hbA' hbB hA'B).1
          (lt_trans htA'A htAB)
        apply hnpA'B
        have hall : G.IsPureCol cB (A'.1.1 : Set X) (Bstar : Set Y) := by
          have hsub_each : ∀ U ∈ (S.div tA.castSucc).1, U ⊆ A'.1.1 →
              G.IsPureCol cB (U : Set X) (Bstar : Set Y) := by
            intro U hU hUA'
            have hpure := not_not.mp (isMixedBip_iff_not_isPureBip.not.mp (hnone U hU hUA'))
            obtain ⟨x, hx⟩ := (S.convex tA.castSucc).1.1 U hU
            obtain ⟨U', hU', hU'U, _⟩ := S.exists_subpart_mem_left hle_tAB hU hx
            rcases hpure with h0 | h1
            · cases cB with
              | false => exact h0
              | true =>
                exact False.elim (hspecB.2.2.2.2.1 U' hU' fun x hx y hy ↦
                  h0 x (hU'U hx) y (hsubBstar hy))
            · cases cB with
              | true => exact h1
              | false =>
                exact False.elim (hspecB.2.2.2.2.1 U' hU' fun x hx y hy ↦
                  h1 x (hU'U hx) y (hsubBstar hy))
          cases cB with
          | false =>
            intro x hx y hy
            obtain ⟨U, hU, hUA', hxU⟩ := S.exists_subpart_mem_left hle_A'A hspecA'.2.1 hx
            exact hsub_each U hU hUA' x hxU y hy
          | true =>
            intro x hx y hy
            obtain ⟨U, hU, hUA', hxU⟩ := S.exists_subpart_mem_left hle_A'A hspecA'.2.1 hx
            exact hsub_each U hU hUA' x hxU y hy
        exact hall.mono Subset.rfl (Finset.coe_subset.mpr (hspecB.2.2.2.1.trans hsubBstar))
      obtain ⟨U, hU, hUA', hUW⟩ := hU_ex
      exact ⟨Bstar, Finset.mem_filter.mpr ⟨hBstar, hBstar_mix⟩, U, hU, hUA', hUW⟩
    choose fW hfW_mem fU hfU using hpick
    let Pset := M1.biUnion fun W ↦
      ((S.div tA.castSucc).1.filter fun U : Finset X ↦
        G.IsMixedBip (U : Set X) (W : Set Y)).image fun U ↦ (W, U)
    have hle_P : S2b.card ≤ Pset.card := by
      refine Finset.card_le_card_of_injOn
        (fun A' ↦ if hA' : A' ∈ S2b then (fW A' hA', fU A' hA') else (∅, ∅)) ?_ ?_
      · intro A' hA'
        have hA'' : A' ∈ S2b := Finset.mem_coe.mp hA'
        rw [Finset.mem_coe]; dsimp only; rw [dite_eq_left hA'']
        exact Finset.mem_biUnion.mpr ⟨fW A' hA'', hfW_mem A' hA'',
          Finset.mem_image.mpr ⟨fU A' hA'',
            Finset.mem_filter.mpr ⟨(hfU A' hA'').1, (hfU A' hA'').2.2⟩, rfl⟩⟩
      · intro A₁ hA₁ A₂ hA₂ heq
        have hA₁' : A₁ ∈ S2b := Finset.mem_coe.mp hA₁
        have hA₂' : A₂ ∈ S2b := Finset.mem_coe.mp hA₂
        dsimp only at heq
        rw [dite_eq_left hA₁', dite_eq_left hA₂'] at heq
        have hU_eq : fU A₁ hA₁' = fU A₂ hA₂' := congrArg Prod.snd heq
        by_contra hne
        obtain ⟨x, hx⟩ := (S.convex tA.castSucc).1.1 (fU A₁ hA₁') (hfU A₁ hA₁').1
        exact Finset.disjoint_left.mp
          (F.convex.1.2.1 A₁.1.2 A₂.1.2 (fun h ↦ hne (Subtype.ext (Subtype.ext h))))
          ((hfU A₁ hA₁').2.1 hx) ((hfU A₂ hA₂').2.1 (hU_eq ▸ hx))
    have hP_le : Pset.card ≤ d * d := by
      calc Pset.card
          ≤ ∑ W ∈ M1, (((S.div tA.castSucc).1.filter fun U : Finset X ↦
              G.IsMixedBip (U : Set X) (W : Set Y)).image fun U ↦ (W, U)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ W ∈ M1, ((S.div tA.castSucc).1.filter fun U : Finset X ↦
              G.IsMixedBip (U : Set X) (W : Set Y)).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ ≤ ∑ _W ∈ M1, d := Finset.sum_le_sum fun W hW ↦
            card_mixedX_le_of_divisionWidth_le (S.width_le tA.castSucc)
              (Finset.mem_filter.mp hW).1
              ((S.convex tA.castSucc).2.1.1 W (Finset.mem_filter.mp hW).1)
        _ = M1.card * d := by simp
        _ ≤ d * d := Nat.mul_le_mul_right d hM1_le
    exact hle_P.trans hP_le
  -- Sibling bound: at most 1 other part has the exact same `bTime` on the same side!
  have hsib_X : ∀ A : UX_body,
      (Finset.univ.filter fun A' : UX_body ↦ A' ≠ A ∧ bTime (Sum.inl A') = bTime (Sum.inl A)).card
        ≤ 1 := by
    intro A
    obtain ⟨tA, cA, hbA⟩ := hbirthX_ex A
    have hspecA := F.bornX_spec A.1.1 A.1.2 tA cA hbA
    rcases S.step tA with ⟨⟨Z₁, hZ₁, Z₂, hZ₂, _, hmemX⟩, _⟩ | ⟨hXeq, _⟩
    · refine Finset.card_le_one.mpr fun A₁ hA₁ A₂ hA₂ ↦ ?_
      obtain ⟨_, hne1, ht1⟩ := Finset.mem_filter.mp hA₁
      obtain ⟨_, hne2, ht2⟩ := Finset.mem_filter.mp hA₂
      have hinZ : ∀ A' : UX_body, bTime (Sum.inl A') = tA.1 → A'.1.1 = Z₁ ∨ A'.1.1 = Z₂ := by
        intro A' ht'
        obtain ⟨t', c', hb'⟩ := hbirthX_ex A'
        have htEq : t' = tA := Fin.ext (by simpa [bTime, hb'] using ht')
        subst htEq
        have hsp' := F.bornX_spec A'.1.1 A'.1.2 t' c' hb'
        have hp_not := F.bornX_parent_not_succ A'.1.1 A'.1.2 t' c' hb'
        have hp_eq : F.parentX A'.1.1 = Z₁ ∪ Z₂ := by
          rcases (hmemX (F.parentX A'.1.1)).mp hsp'.2.2.1 with h | ⟨hsucc, _, _⟩
          · exact h
          · exact False.elim (hp_not hsucc)
        obtain ⟨x, hx⟩ := F.convex.1.1 A'.1.1 A'.1.2
        rcases Finset.mem_union.mp (hp_eq ▸ hsp'.2.2.2.1 hx) with hx1 | hx2
        · left; by_contra hne
          exact Finset.disjoint_left.mp ((S.convex t'.succ).1.2.1 hsp'.2.1 hZ₁ hne) hx hx1
        · right; by_contra hne
          exact Finset.disjoint_left.mp ((S.convex t'.succ).1.2.1 hsp'.2.1 hZ₂ hne) hx hx2
      have hA_in := hinZ A (by simp [bTime, hbA])
      have h1_in := hinZ A₁ (by simpa [bTime, hbA] using ht1)
      have h2_in := hinZ A₂ (by simpa [bTime, hbA] using ht2)
      rcases hA_in with hA12 | hA12 <;> rcases h1_in with h1 | h1 <;> rcases h2_in with h2 | h2
      · exact False.elim (hne1 (Subtype.ext (Subtype.ext (h1.trans hA12.symm))))
      · exact False.elim (hne1 (Subtype.ext (Subtype.ext (h1.trans hA12.symm))))
      · exact False.elim (hne2 (Subtype.ext (Subtype.ext (h2.trans hA12.symm))))
      · exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
      · exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
      · exact False.elim (hne2 (Subtype.ext (Subtype.ext (h2.trans hA12.symm))))
      · exact False.elim (hne1 (Subtype.ext (Subtype.ext (h1.trans hA12.symm))))
      · exact False.elim (hne1 (Subtype.ext (Subtype.ext (h1.trans hA12.symm))))
    · exfalso
      rcases S.step_card_left tA with ⟨hc, _⟩ | ⟨_, hc⟩
      · rw [hXeq] at hc; omega
      · rw [hspecA.2.2.2.2.2] at hc; omega
  have hsib_Y : ∀ B : UY_body,
      (Finset.univ.filter fun B' : UY_body ↦ B' ≠ B ∧ bTime (Sum.inr B') = bTime (Sum.inr B)).card
        ≤ 1 := by
    intro B
    obtain ⟨tB, cB, hbB⟩ := hbirthY_ex B
    have hspecB := F.bornY_spec B.1.1 B.1.2 tB cB hbB
    rcases S.step tB with ⟨_, hYeq⟩ | ⟨_, ⟨W₁, hW₁, W₂, hW₂, _, hmemY⟩⟩
    · exfalso
      rcases S.step_card_left tB with ⟨hc, _⟩ | ⟨_, hc⟩
      · rw [hspecB.2.2.2.2.2] at hc; omega
      · rw [hYeq] at hc; omega
    · refine Finset.card_le_one.mpr fun B₁ hB₁ B₂ hB₂ ↦ ?_
      obtain ⟨_, hne1, ht1⟩ := Finset.mem_filter.mp hB₁
      obtain ⟨_, hne2, ht2⟩ := Finset.mem_filter.mp hB₂
      have hinW : ∀ B' : UY_body, bTime (Sum.inr B') = tB.1 → B'.1.1 = W₁ ∨ B'.1.1 = W₂ := by
        intro B' ht'
        obtain ⟨t', c', hb'⟩ := hbirthY_ex B'
        have htEq : t' = tB := Fin.ext (by simpa [bTime, hb'] using ht')
        subst htEq
        have hsp' := F.bornY_spec B'.1.1 B'.1.2 t' c' hb'
        have hp_not := F.bornY_parent_not_succ B'.1.1 B'.1.2 t' c' hb'
        have hp_eq : F.parentY B'.1.1 = W₁ ∪ W₂ := by
          rcases (hmemY (F.parentY B'.1.1)).mp hsp'.2.2.1 with h | ⟨hsucc, _, _⟩
          · exact h
          · exact False.elim (hp_not hsucc)
        obtain ⟨y, hy⟩ := F.convex.2.1.1 B'.1.1 B'.1.2
        rcases Finset.mem_union.mp (hp_eq ▸ hsp'.2.2.2.1 hy) with hy1 | hy2
        · left; by_contra hne
          exact Finset.disjoint_left.mp ((S.convex t'.succ).2.1.2.1 hsp'.2.1 hW₁ hne) hy hy1
        · right; by_contra hne
          exact Finset.disjoint_left.mp ((S.convex t'.succ).2.1.2.1 hsp'.2.1 hW₂ hne) hy hy2
      have hB_in := hinW B (by simp [bTime, hbB])
      have h1_in := hinW B₁ (by simpa [bTime, hbB] using ht1)
      have h2_in := hinW B₂ (by simpa [bTime, hbB] using ht2)
      rcases hB_in with hB12 | hB12 <;> rcases h1_in with h1 | h1 <;> rcases h2_in with h2 | h2
      · exact False.elim (hne1 (Subtype.ext (Subtype.ext (h1.trans hB12.symm))))
      · exact False.elim (hne1 (Subtype.ext (Subtype.ext (h1.trans hB12.symm))))
      · exact False.elim (hne2 (Subtype.ext (Subtype.ext (h2.trans hB12.symm))))
      · exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
      · exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
      · exact False.elim (hne2 (Subtype.ext (Subtype.ext (h2.trans hB12.symm))))
      · exact False.elim (hne1 (Subtype.ext (Subtype.ext (h1.trans hB12.symm))))
      · exact False.elim (hne1 (Subtype.ext (Subtype.ext (h1.trans hB12.symm))))
  -- Opposite-side `bTime` values are always distinct.
  have hbTime_ne : ∀ (A : UX_body) (B : UY_body), bTime (Sum.inl A) ≠ bTime (Sum.inr B) := by
    intro A B heq
    obtain ⟨tA, cA, hbA⟩ := hbirthX_ex A
    obtain ⟨tB, cB, hbB⟩ := hbirthY_ex B
    exact F.birth_ne A.1.1 A.1.2 B.1.1 B.1.2 tA cA tB cB hbA hbB
      (Fin.ext (by simpa [bTime, hbA, hbB] using heq))
  -- Total weak `2`-reachability bound `< C_col = 2 * d * d + d + 2`!
  let C_col : ℕ := 2 * d * d + d + 2
  have hwreach : ∀ v : UX_body ⊕ UY_body,
      (Finset.univ.filter fun u : UX_body ⊕ UY_body ↦
        pos u < pos v ∧
          (Hbody.toSimpleGraph.Adj u v ∨
            ∃ w : UX_body ⊕ UY_body, Hbody.toSimpleGraph.Adj u w ∧
              Hbody.toSimpleGraph.Adj w v ∧ pos u < pos w)).card < C_col := by
    intro v
    rcases v with A | B
    · let W1 : Finset (UX_body ⊕ UY_body) := (Finset.univ.filter fun B : UY_body ↦
        bTime (Sum.inr B) < bTime (Sum.inl A) ∧ Hbody.Adj A B).image Sum.inr
      let Wsib : Finset (UX_body ⊕ UY_body) := (Finset.univ.filter fun A' : UX_body ↦
        A' ≠ A ∧ bTime (Sum.inl A') = bTime (Sum.inl A)).image Sum.inl
      let W2a : Finset (UX_body ⊕ UY_body) := ((Finset.univ.filter fun B : UY_body ↦
        bTime (Sum.inr B) < bTime (Sum.inl A) ∧ Hbody.Adj A B).biUnion fun B ↦
        Finset.univ.filter fun A' : UX_body ↦
          bTime (Sum.inl A') < bTime (Sum.inr B) ∧ Hbody.Adj A' B).image Sum.inl
      let W2b : Finset (UX_body ⊕ UY_body) := (Finset.univ.filter fun A' : UX_body ↦
        bTime (Sum.inl A') < bTime (Sum.inl A) ∧
        ∃ B : UY_body, bTime (Sum.inl A) < bTime (Sum.inr B) ∧
          Hbody.Adj A B ∧ Hbody.Adj A' B).image Sum.inl
      have hsub : (Finset.univ.filter fun u : UX_body ⊕ UY_body ↦
          pos u < pos (Sum.inl A) ∧
            (Hbody.toSimpleGraph.Adj u (Sum.inl A) ∨
              ∃ w, Hbody.toSimpleGraph.Adj u w ∧ Hbody.toSimpleGraph.Adj w (Sum.inl A) ∧
                pos u < pos w)) ⊆ (W1 ∪ Wsib) ∪ (W2a ∪ W2b) := by
        intro u hu
        obtain ⟨_, hpos_uA, hadj | ⟨w, huw, hwA, hpos_uw⟩⟩ := Finset.mem_filter.mp hu
        · rcases u with A' | B
          · cases hadj
          · have hlt : bTime (Sum.inr B) < bTime (Sum.inl A) :=
              lt_of_le_of_ne (hpos_le_bTime (Sum.inr B) (Sum.inl A) hpos_uA) (hbTime_ne A B).symm
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩))
        · rcases u with A' | B'
          · rcases w with A'' | B
            · cases hwA
            · have hneA' : A' ≠ A := fun h ↦ ne_of_lt hpos_uA (h ▸ rfl)
              have hle_b := hpos_le_bTime (Sum.inl A') (Sum.inl A) hpos_uA
              by_cases heq_b : bTime (Sum.inl A') = bTime (Sum.inl A)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨A',
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneA', heq_b⟩, rfl⟩))
              · have hlt_A'A : bTime (Sum.inl A') < bTime (Sum.inl A) := by omega
                have hlt_A'B : bTime (Sum.inl A') < bTime (Sum.inr B) :=
                  lt_of_le_of_ne (hpos_le_bTime (Sum.inl A') (Sum.inr B) hpos_uw) (hbTime_ne A' B)
                rcases lt_or_gt_of_ne (hbTime_ne A B) with hAB | hBA
                · exact Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨A', Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, hlt_A'A, B, hAB, hwA, huw⟩, rfl⟩))
                · exact Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨A', Finset.mem_biUnion.mpr
                      ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBA, hwA⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_A'B, huw⟩⟩, rfl⟩))
          · rcases w with A'' | B''
            · cases hwA
            · cases huw
      have hW1 : W1.card ≤ d := Finset.card_image_le.trans (hwreach1_X A)
      have hWsib : Wsib.card ≤ 1 := Finset.card_image_le.trans (hsib_X A)
      have hW2a : W2a.card ≤ d * d := by
        refine Finset.card_image_le.trans (Finset.card_biUnion_le.trans ?_)
        calc ∑ B ∈ Finset.univ.filter (fun B : UY_body ↦
              bTime (Sum.inr B) < bTime (Sum.inl A) ∧ Hbody.Adj A B),
              (Finset.univ.filter fun A' : UX_body ↦
                bTime (Sum.inl A') < bTime (Sum.inr B) ∧ Hbody.Adj A' B).card
            ≤ ∑ _B ∈ Finset.univ.filter (fun B : UY_body ↦
                bTime (Sum.inr B) < bTime (Sum.inl A) ∧ Hbody.Adj A B), d :=
              Finset.sum_le_sum fun B _ ↦ hwreach1_Y B
          _ = (Finset.univ.filter fun B : UY_body ↦
                bTime (Sum.inr B) < bTime (Sum.inl A) ∧ Hbody.Adj A B).card * d := by simp
          _ ≤ d * d := Nat.mul_le_mul_right d (hwreach1_X A)
      have hW2b : W2b.card ≤ d * d := Finset.card_image_le.trans (hcase2b_X A)
      have htot := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _)
          (Finset.card_union_le _ _)))
      dsimp only [C_col]; rw [show 2 * d * d = d * d + d * d by ring]; omega
    · let W1 : Finset (UX_body ⊕ UY_body) := (Finset.univ.filter fun A : UX_body ↦
        bTime (Sum.inl A) < bTime (Sum.inr B) ∧ Hbody.Adj A B).image Sum.inl
      let Wsib : Finset (UX_body ⊕ UY_body) := (Finset.univ.filter fun B' : UY_body ↦
        B' ≠ B ∧ bTime (Sum.inr B') = bTime (Sum.inr B)).image Sum.inr
      let W2a : Finset (UX_body ⊕ UY_body) := ((Finset.univ.filter fun A : UX_body ↦
        bTime (Sum.inl A) < bTime (Sum.inr B) ∧ Hbody.Adj A B).biUnion fun A ↦
        Finset.univ.filter fun B' : UY_body ↦
          bTime (Sum.inr B') < bTime (Sum.inl A) ∧ Hbody.Adj A B').image Sum.inr
      let W2b : Finset (UX_body ⊕ UY_body) := (Finset.univ.filter fun B' : UY_body ↦
        bTime (Sum.inr B') < bTime (Sum.inr B) ∧
        ∃ A : UX_body, bTime (Sum.inr B) < bTime (Sum.inl A) ∧
          Hbody.Adj A B ∧ Hbody.Adj A B').image Sum.inr
      have hsub : (Finset.univ.filter fun u : UX_body ⊕ UY_body ↦
          pos u < pos (Sum.inr B) ∧
            (Hbody.toSimpleGraph.Adj u (Sum.inr B) ∨
              ∃ w, Hbody.toSimpleGraph.Adj u w ∧ Hbody.toSimpleGraph.Adj w (Sum.inr B) ∧
                pos u < pos w)) ⊆ (W1 ∪ Wsib) ∪ (W2a ∪ W2b) := by
        intro u hu
        obtain ⟨_, hpos_uB, hadj | ⟨w, huw, hwB, hpos_uw⟩⟩ := Finset.mem_filter.mp hu
        · rcases u with A | B'
          · have hlt : bTime (Sum.inl A) < bTime (Sum.inr B) :=
              lt_of_le_of_ne (hpos_le_bTime (Sum.inl A) (Sum.inr B) hpos_uB) (hbTime_ne A B)
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩))
          · cases hadj
        · rcases u with A' | B'
          · rcases w with A'' | B''
            · cases huw
            · cases hwB
          · rcases w with A | B''
            · have hneB' : B' ≠ B := fun h ↦ ne_of_lt hpos_uB (h ▸ rfl)
              have hle_b := hpos_le_bTime (Sum.inr B') (Sum.inr B) hpos_uB
              by_cases heq_b : bTime (Sum.inr B') = bTime (Sum.inr B)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨B',
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneB', heq_b⟩, rfl⟩))
              · have hlt_B'B : bTime (Sum.inr B') < bTime (Sum.inr B) := by omega
                have hlt_B'A : bTime (Sum.inr B') < bTime (Sum.inl A) :=
                  lt_of_le_of_ne (hpos_le_bTime (Sum.inr B') (Sum.inl A) hpos_uw)
                    (hbTime_ne A B').symm
                rcases lt_or_gt_of_ne (hbTime_ne A B) with hAB | hBA
                · exact Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨B', Finset.mem_biUnion.mpr
                      ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB, hwB⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_B'A, huw⟩⟩, rfl⟩))
                · exact Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨B', Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, hlt_B'B, A, hBA, hwB, huw⟩, rfl⟩))
            · cases hwB
      have hW1 : W1.card ≤ d := Finset.card_image_le.trans (hwreach1_Y B)
      have hWsib : Wsib.card ≤ 1 := Finset.card_image_le.trans (hsib_Y B)
      have hW2a : W2a.card ≤ d * d := by
        refine Finset.card_image_le.trans (Finset.card_biUnion_le.trans ?_)
        calc ∑ A ∈ Finset.univ.filter (fun A : UX_body ↦
              bTime (Sum.inl A) < bTime (Sum.inr B) ∧ Hbody.Adj A B),
              (Finset.univ.filter fun B' : UY_body ↦
                bTime (Sum.inr B') < bTime (Sum.inl A) ∧ Hbody.Adj A B').card
            ≤ ∑ _A ∈ Finset.univ.filter (fun A : UX_body ↦
                bTime (Sum.inl A) < bTime (Sum.inr B) ∧ Hbody.Adj A B), d :=
              Finset.sum_le_sum fun A _ ↦ hwreach1_X A
          _ = (Finset.univ.filter fun A : UX_body ↦
                bTime (Sum.inl A) < bTime (Sum.inr B) ∧ Hbody.Adj A B).card * d := by simp
          _ ≤ d * d := Nat.mul_le_mul_right d (hwreach1_Y B)
      have hW2b : W2b.card ≤ d * d := Finset.card_image_le.trans (hcase2b_Y B)
      have htot := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _)
          (Finset.card_union_le _ _)))
      dsimp only [C_col]; rw [show 2 * d * d = d * d + d * d by ring]; omega
  obtain ⟨colU, colV, hcol_sf, hcol_Ucent, hcol_Vcent⟩ :=
    exists_wcol2_starForest_coloring Hbody pos hpos_inj C_col hwreach
  -- Helper: if `A ∈ UX_body`, `B ∈ UY_body`, `H.Adj A B`, `tA < tB`, `(F.freezeX A).1 < tB.1`,
  -- then `(A, W)` is mixed for the unique `W ∈ (S.div (F.freezeX A)).2` containing `B`!
  have hbody_after_X : ∀ (A : UX_body) (B : UY_body) (tA tB : Fin S.len) (cA cB : Bool),
      F.birthX A.1.1 = some (tA, cA) → F.birthY B.1.1 = some (tB, cB) →
      H.Adj A.1 B.1 → tA.1 < tB.1 → (F.freezeX A.1.1).1 < tB.1 →
      ∀ W ∈ (S.div (F.freezeX A.1.1)).2, B.1.1 ⊆ W →
        G.IsMixedBip (A.1.1 : Set X) (W : Set Y) := by
    intro A B tA tB cA cB hbA hbB hAB htAB hfrz_lt W hW hBW
    have hspecB := F.bornY_spec B.1.1 B.1.2 tB cB hbB
    obtain ⟨_, hA_in_s, _, _⟩ := F.freezeX_spec A.1.1 A.1.2
    have hle_stB : F.freezeX A.1.1 ≤ tB.castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc]; omega
    obtain ⟨W', ⟨hW', hpBW'⟩, _⟩ := S.exists_unique_superset_right hle_stB hspecB.2.2.1
    have hWW' : W = W' := by
      by_contra hne
      obtain ⟨y, hy⟩ := F.convex.2.1.1 B.1.1 B.1.2
      exact Finset.disjoint_left.mp ((S.convex (F.freezeX A.1.1)).2.1.2.1 hW hW' hne)
        (hBW hy) (hpBW' (hspecB.2.2.2.1 hy))
    subst hWW'
    rw [isMixedBip_iff_not_isPureBip]
    intro hpure
    have hnp := (hbody_adj_not_pure A.1 B.1 tA tB cA cB hbA hbB hAB).1 htAB
    obtain ⟨x₀, hx₀⟩ := F.convex.1.1 A.1.1 A.1.2
    obtain ⟨U₀, hU₀, hU₀A, _⟩ := S.exists_subpart_mem_left hle_stB hA_in_s hx₀
    rcases hpure with h0 | h1
    · cases cB with
      | false => exact hnp fun x hx y hy ↦ h0 x hx y (hBW hy)
      | true => exact hspecB.2.2.2.2.1 U₀ hU₀ fun x hx y hy ↦ h0 x (hU₀A hx) y (hpBW' hy)
    · cases cB with
      | true => exact hnp fun x hx y hy ↦ h1 x hx y (hBW hy)
      | false => exact hspecB.2.2.2.2.1 U₀ hU₀ fun x hx y hy ↦ h1 x (hU₀A hx) y (hpBW' hy)
  have hbody_after_Y : ∀ (B : UY_body) (A : UX_body) (tB tA : Fin S.len) (cB cA : Bool),
      F.birthY B.1.1 = some (tB, cB) → F.birthX A.1.1 = some (tA, cA) →
      H.Adj A.1 B.1 → tB.1 < tA.1 → (F.freezeY B.1.1).1 < tA.1 →
      ∀ U ∈ (S.div (F.freezeY B.1.1)).1, A.1.1 ⊆ U →
        G.IsMixedBip (U : Set X) (B.1.1 : Set Y) := by
    intro B A tB tA cB cA hbB hbA hAB htBA hfrz_lt U hU hAU
    have hspecA := F.bornX_spec A.1.1 A.1.2 tA cA hbA
    obtain ⟨_, hB_in_s, _, _⟩ := F.freezeY_spec B.1.1 B.1.2
    have hle_stA : F.freezeY B.1.1 ≤ tA.castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc]; omega
    obtain ⟨U', ⟨hU', hpAU'⟩, _⟩ := S.exists_unique_superset_left hle_stA hspecA.2.2.1
    have hUU' : U = U' := by
      by_contra hne
      obtain ⟨x, hx⟩ := F.convex.1.1 A.1.1 A.1.2
      exact Finset.disjoint_left.mp ((S.convex (F.freezeY B.1.1)).1.2.1 hU hU' hne)
        (hAU hx) (hpAU' (hspecA.2.2.2.1 hx))
    subst hUU'
    rw [isMixedBip_iff_not_isPureBip]
    intro hpure
    have hnp := (hbody_adj_not_pure A.1 B.1 tA tB cA cB hbA hbB hAB).2 htBA
    obtain ⟨y₀, hy₀⟩ := F.convex.2.1.1 B.1.1 B.1.2
    obtain ⟨W₀, hW₀, hW₀B, _⟩ := S.exists_subpart_mem_right hle_stA hB_in_s hy₀
    rcases hpure with h0 | h1
    · cases cA with
      | false => exact hnp fun x hx y hy ↦ h0 x (hAU hx) y hy
      | true => exact hspecA.2.2.2.2.1 W₀ hW₀ fun x hx y hy ↦ h0 x (hpAU' hx) y (hW₀B hy)
    · cases cA with
      | true => exact hnp fun x hx y hy ↦ h1 x (hAU hx) y hy
      | false => exact hspecA.2.2.2.2.1 W₀ hW₀ fun x hx y hy ↦ h1 x (hpAU' hx) y (hW₀B hy)
  -- Build the list of star forests `(UX, UY)`!
  -- Part (a): for each `(c₁, c₂) : Fin C_col × Fin C_col`, split `H[UX0, UY0]` into `4 * d + 3`
  -- star forests!
  have hcolor_forests : ∀ c₁ c₂ : Fin C_col,
      ∃ Lc : List (Set F.DX × Set F.DY), Lc.length = 4 * d + 3 ∧
        (∀ (A : UX_body) (B : UY_body), colU A = c₁ → colV B = c₂ → H.Adj A.1 B.1 →
          ∃ p ∈ Lc, A.1 ∈ p.1 ∧ B.1 ∈ p.2) ∧
        (∀ p ∈ Lc, (H.induce p.1 p.2).IsBipartiteStarForest) ∧
        (∀ p ∈ Lc, ∀ C : (H.induce p.1 p.2).toSimpleGraph.ConnectedComponent,
          (G.induce
            {x : X | ∃ A : p.1, Sum.inl A ∈ C.supp ∧ x ∈ A.1.1}
            {y : Y | ∃ B : p.2, Sum.inr B ∈ C.supp ∧ y ∈ B.1.1}).quasiChainNumber ≤ k - 1) := by
    intro c₁ c₂
    let UX0 : Set F.DX := {A : F.DX | ∃ h : A ∈ UX_body, colU ⟨A, h⟩ = c₁}
    let UY0 : Set F.DY := {B : F.DY | ∃ h : B ∈ UY_body, colV ⟨B, h⟩ = c₂}
    have hsf0 : (H.induce UX0 UY0).IsBipartiteStarForest := by
      rw [isBipartiteStarForest_iff_forall_adj_unique]
      intro A B hadj
      obtain ⟨hAb, hc1⟩ := A.2
      obtain ⟨hBb, hc2⟩ := B.2
      have hsf' := isBipartiteStarForest_iff_forall_adj_unique.mp (hcol_sf c₁ c₂)
        ⟨⟨A.1, hAb⟩, hc1⟩ ⟨⟨B.1, hBb⟩, hc2⟩ hadj
      rcases hsf' with hYuniq | hXuniq
      · left; intro B' hAB'
        obtain ⟨hB'b, hc2'⟩ := B'.2
        exact Subtype.ext (congrArg (fun z : {v : UY_body | colV v = c₂} ↦ z.1.1)
          (hYuniq ⟨⟨B'.1, hB'b⟩, hc2'⟩ hAB'))
      · right; intro A' hA'B
        obtain ⟨hA'b, hc1'⟩ := A'.2
        exact Subtype.ext (congrArg (fun z : {u : UX_body | colU u = c₁} ↦ z.1.1)
          (hXuniq ⟨⟨A'.1, hA'b⟩, hc1'⟩ hA'B))
    let isXCenter (A : F.DX) : Prop :=
      A ∈ UX0 ∧ ∃ B₁ ∈ UY0, ∃ B₂ ∈ UY0, B₁ ≠ B₂ ∧ H.Adj A B₁ ∧ H.Adj A B₂
    let isYCenter (B : F.DY) : Prop :=
      B ∈ UY0 ∧ ∃ A₁ ∈ UX0, ∃ A₂ ∈ UX0, A₁ ≠ A₂ ∧ H.Adj A₁ B ∧ H.Adj A₂ B
    -- Leaf buckets for each `X`-center `A` and each `Y`-center `B`!
    have hex_bktX : ∀ A : F.DX, ∃ bkt : F.DY → Fin (2 * d + 1),
        isXCenter A → ∀ j : Fin (2 * d + 1),
          (G.induce (A.1 : Set X)
            {y : Y | ∃ B : F.DY, (B ∈ UY0 ∧ H.Adj A B) ∧ bkt B = j ∧ y ∈ B.1}).quasiChainNumber
              ≤ k - 1 := by
      intro A
      by_cases hXc : isXCenter A
      · obtain ⟨⟨hAb, hc1⟩, B₁, ⟨hB1b, hc21⟩, B₂, ⟨hB2b, hc22⟩, hne12, hAB1, hAB2⟩ := hXc
        obtain ⟨tA, cA, hbA⟩ := hbirthX_ex ⟨A, hAb⟩
        obtain ⟨bkt, hbkt⟩ := exists_leaf_buckets_left hk F A.2 {B : F.DY | B ∈ UY0 ∧ H.Adj A B}
          (fun B ⟨⟨hBb, _⟩, _⟩ ↦ hbirthY_ex ⟨B, hBb⟩)
          (fun B ⟨⟨hBb, hc2B⟩, hAB⟩ tB cB hbB hfrz_lt W hW hBW ↦ by
            have hpos_lt : pos (Sum.inl ⟨A, hAb⟩) < pos (Sum.inr ⟨B, hBb⟩) := by
              by_cases hB1 : B = B₁
              · subst hB1
                exact (hcol_Vcent ⟨A, hAb⟩ ⟨B, hBb⟩ ⟨B₂, hB2b⟩
                  (fun h ↦ hne12 (congrArg Subtype.val h)) (hc21.trans hc22.symm) hAB1 hAB2).1
              · exact (hcol_Vcent ⟨A, hAb⟩ ⟨B, hBb⟩ ⟨B₁, hB1b⟩
                  (fun h ↦ hB1 (congrArg Subtype.val h)) (hc2B.trans hc21.symm) hAB hAB1).1
            have htAB : tA.1 < tB.1 := by
              have hle := hpos_le_bTime (Sum.inl ⟨A, hAb⟩) (Sum.inr ⟨B, hBb⟩) hpos_lt
              have hne := hbTime_ne ⟨A, hAb⟩ ⟨B, hBb⟩
              simpa [bTime, hbA, hbB] using lt_of_le_of_ne hle hne
            exact hbody_after_X ⟨A, hAb⟩ ⟨B, hBb⟩ tA tB cA cB hbA hbB hAB htAB hfrz_lt W hW hBW)
        exact ⟨bkt, fun _ ↦ hbkt⟩
      · exact ⟨fun _ ↦ ⟨0, by omega⟩, fun h ↦ False.elim (hXc h)⟩
    choose bktX hbktX using hex_bktX
    have hex_bktY : ∀ B : F.DY, ∃ bkt : F.DX → Fin (2 * d + 1),
        isYCenter B → ∀ j : Fin (2 * d + 1),
          (G.induce
            {x : X | ∃ A : F.DX, (A ∈ UX0 ∧ H.Adj A B) ∧ bkt A = j ∧ x ∈ A.1}
            (B.1 : Set Y)).quasiChainNumber ≤ k - 1 := by
      intro B
      by_cases hYc : isYCenter B
      · obtain ⟨⟨hBb, hc2⟩, A₁, ⟨hA1b, hc11⟩, A₂, ⟨hA2b, hc12⟩, hne12, hA1B, hA2B⟩ := hYc
        obtain ⟨tB, cB, hbB⟩ := hbirthY_ex ⟨B, hBb⟩
        obtain ⟨bkt, hbkt⟩ := exists_leaf_buckets_right hk F B.2 {A : F.DX | A ∈ UX0 ∧ H.Adj A B}
          (fun A ⟨⟨hAb, _⟩, _⟩ ↦ hbirthX_ex ⟨A, hAb⟩)
          (fun A ⟨⟨hAb, hc1A⟩, hAB⟩ tA cA hbA hfrz_lt U hU hAU ↦ by
            have hpos_lt : pos (Sum.inr ⟨B, hBb⟩) < pos (Sum.inl ⟨A, hAb⟩) := by
              by_cases hA1 : A = A₁
              · subst hA1
                exact (hcol_Ucent ⟨A, hAb⟩ ⟨A₂, hA2b⟩ ⟨B, hBb⟩
                  (fun h ↦ hne12 (congrArg Subtype.val h)) (hc11.trans hc12.symm) hA1B hA2B).1
              · exact (hcol_Ucent ⟨A, hAb⟩ ⟨A₁, hA1b⟩ ⟨B, hBb⟩
                  (fun h ↦ hA1 (congrArg Subtype.val h)) (hc1A.trans hc11.symm) hAB hA1B).1
            have htBA : tB.1 < tA.1 := by
              have hle := hpos_le_bTime (Sum.inr ⟨B, hBb⟩) (Sum.inl ⟨A, hAb⟩) hpos_lt
              have hne := (hbTime_ne ⟨A, hAb⟩ ⟨B, hBb⟩).symm
              simpa [bTime, hbA, hbB] using lt_of_le_of_ne hle hne
            exact hbody_after_Y ⟨B, hBb⟩ ⟨A, hAb⟩ tB tA cB cA hbB hbA hAB htBA hfrz_lt U hU hAU)
        exact ⟨bkt, fun _ ↦ hbkt⟩
      · exact ⟨fun _ ↦ ⟨0, by omega⟩, fun h ↦ False.elim (hYc h)⟩
    choose bktY hbktY using hex_bktY
    -- Single-edge forest + `2 * d + 1` X-star forests + `2 * d + 1` Y-star forests!
    let pSing : Set F.DX × Set F.DY :=
      ({A : F.DX | A ∈ UX0 ∧ ¬isXCenter A}, {B : F.DY | B ∈ UY0 ∧ ¬isYCenter B})
    let pX (j : Fin (2 * d + 1)) : Set F.DX × Set F.DY :=
      ({A : F.DX | isXCenter A},
        {B : F.DY | B ∈ UY0 ∧ ∃ A : F.DX, isXCenter A ∧ H.Adj A B ∧ bktX A B = j})
    let pY (j : Fin (2 * d + 1)) : Set F.DX × Set F.DY :=
      ({A : F.DX | A ∈ UX0 ∧ ∃ B : F.DY, isYCenter B ∧ H.Adj A B ∧ bktY B A = j},
        {B : F.DY | isYCenter B})
    let Lc : List (Set F.DX × Set F.DY) :=
      pSing :: (List.finRange (2 * d + 1)).map pX ++ (List.finRange (2 * d + 1)).map pY
    -- Helper: every pair in `Lc` is a subset of `(UX0, UY0)`, hence automatically a star forest!
    have hsub0 : ∀ p ∈ Lc, p.1 ⊆ UX0 ∧ p.2 ⊆ UY0 := by
      intro p hp
      simp only [Lc, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_finRange, true_and] at hp
      rcases hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨fun _ h ↦ h.1, fun _ h ↦ h.1⟩
      · exact ⟨fun _ h ↦ h.1, fun _ h ↦ h.1⟩
      · exact ⟨fun _ h ↦ h.1, fun _ h ↦ h.1⟩
    have hsf_sub : ∀ (P1 : Set F.DX) (P2 : Set F.DY), P1 ⊆ UX0 → P2 ⊆ UY0 →
        (H.induce P1 P2).IsBipartiteStarForest := by
      intro P1 P2 h1 h2
      rw [isBipartiteStarForest_iff_forall_adj_unique]
      intro A B hadj
      rcases isBipartiteStarForest_iff_forall_adj_unique.mp hsf0
          ⟨A.1, h1 A.2⟩ ⟨B.1, h2 B.2⟩ hadj with hY | hX
      · left; intro B' hAB'
        exact Subtype.ext (congrArg (Subtype.val : UY0 → F.DY) (hY ⟨B'.1, h2 B'.2⟩ hAB'))
      · right; intro A' hA'B
        exact Subtype.ext (congrArg (Subtype.val : UX0 → F.DX) (hX ⟨A'.1, h1 A'.2⟩ hA'B))
    refine ⟨Lc, by simp [Lc]; omega, ?_, fun p hp ↦ hsf_sub p.1 p.2 (hsub0 p hp).1 (hsub0 p hp).2,
      fun p hp C ↦ ?_⟩
    · intro A B hc1 hc2 hAB
      have hA0 : A.1 ∈ UX0 := ⟨A.2, hc1⟩
      have hB0 : B.1 ∈ UY0 := ⟨B.2, hc2⟩
      by_cases hXc : isXCenter A.1
      · refine ⟨pX (bktX A.1 B.1), ?_, hXc, hB0, A.1, hXc, hAB, rfl⟩
        simp [Lc]
      · by_cases hYc : isYCenter B.1
        · refine ⟨pY (bktY B.1 A.1), ?_, ⟨hA0, B.1, hYc, hAB, rfl⟩, hYc⟩
          simp [Lc]
        · exact ⟨pSing, List.mem_cons_self, ⟨hA0, hXc⟩, ⟨hB0, hYc⟩⟩
    · -- Prove `qch ≤ k - 1` for every connected component `C` of `H.induce p.1 p.2`!
      simp only [Lc, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_finRange, true_and] at hp
      by_cases hexX : ∃ A : p.1, Sum.inl A ∈ C.supp
      · by_cases hexY : ∃ B : p.2, Sum.inr B ∈ C.supp
        · obtain ⟨A₀, hA₀C⟩ := hexX
          obtain ⟨B₀, hB₀C⟩ := hexY
          have hsf_p := hsf_sub p.1 p.2 (hsub0 p (by
            simp only [Lc, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
              List.mem_finRange, true_and]; exact hp)).1 (hsub0 p (by
            simp only [Lc, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
              List.mem_finRange, true_and]; exact hp)).2
          rcases hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
          · -- `pSing`: every component has at most 1 `X`-part AND at most 1 `Y`-part!
            have hA_uniq : ∀ A : pSing.1, Sum.inl A ∈ C.supp → A = A₀ := fun A hAC ↦ by
              by_contra hne
              have hB_same : ∀ B : pSing.2, Sum.inr B ∈ C.supp → B = B₀ := by
                rcases star_component_sides hsf_p C with hU | hV
                · exact False.elim (hne (hU A A₀ hAC hA₀C))
                · exact fun B hBC ↦ hV B B₀ hBC hB₀C
              obtain ⟨z, hzC, hstar⟩ := hsf_p C
              rcases z with Az | Bz
              · exact hne ((by_contra fun h ↦
                  (hstar (Sum.inl A) hAC (Sum.inl Az) hzC).mpr
                    (Or.inr ⟨rfl, fun he ↦ h (Sum.inl.inj he)⟩) : A = Az).trans
                  (by_contra fun h ↦
                    (hstar (Sum.inl A₀) hA₀C (Sum.inl Az) hzC).mpr
                      (Or.inr ⟨rfl, fun he ↦ h (Sum.inl.inj he)⟩) : A₀ = Az).symm)
              · have h1 : H.Adj A.1 Bz.1 :=
                  (hstar (Sum.inl A) hAC (Sum.inr Bz) hzC).mpr (Or.inr ⟨rfl, by simp⟩)
                have h2 : H.Adj A₀.1 Bz.1 :=
                  (hstar (Sum.inl A₀) hA₀C (Sum.inr Bz) hzC).mpr (Or.inr ⟨rfl, by simp⟩)
                exact Bz.2.2 ⟨Bz.2.1, A.1, A.2.1, A₀.1, A₀.2.1,
                  fun h ↦ hne (Subtype.ext h), h1, h2⟩
            have hB_uniq : ∀ B : pSing.2, Sum.inr B ∈ C.supp → B = B₀ := fun B hBC ↦ by
              by_contra hne
              obtain ⟨z, hzC, hstar⟩ := hsf_p C
              rcases z with Az | Bz
              · have h1 : H.Adj Az.1 B.1 :=
                  (hstar (Sum.inl Az) hzC (Sum.inr B) hBC).mpr (Or.inl ⟨rfl, by simp⟩)
                have h2 : H.Adj Az.1 B₀.1 :=
                  (hstar (Sum.inl Az) hzC (Sum.inr B₀) hB₀C).mpr (Or.inl ⟨rfl, by simp⟩)
                exact Az.2.2 ⟨Az.2.1, B.1, B.2.1, B₀.1, B₀.2.1,
                  fun h ↦ hne (Subtype.ext h), h1, h2⟩
              · exact hne ((by_contra fun h ↦
                  (hstar (Sum.inr B) hBC (Sum.inr Bz) hzC).mpr
                    (Or.inr ⟨rfl, fun he ↦ h (Sum.inr.inj he)⟩) : B = Bz).trans
                  (by_contra fun h ↦
                    (hstar (Sum.inr B₀) hB₀C (Sum.inr Bz) hzC).mpr
                      (Or.inr ⟨rfl, fun he ↦ h (Sum.inr.inj he)⟩) : B₀ = Bz).symm)
            refine (quasiChainNumber_induce_mono G ?_ ?_).trans
              (F.pair_qch_le A₀.1.1 A₀.1.2 B₀.1.1 B₀.1.2)
            · rintro x ⟨A, hAC, hxA⟩; exact Finset.mem_coe.mpr (hA_uniq A hAC ▸ hxA)
            · rintro y ⟨B, hBC, hyB⟩; exact Finset.mem_coe.mpr (hB_uniq B hBC ▸ hyB)
          · -- `pX j`: every `A : (pX j).1` is an `X`-center, so `A₀` is the unique `X`-part!
            have hA_uniq : ∀ A : (pX j).1, Sum.inl A ∈ C.supp → A = A₀ := fun A hAC ↦ by
              by_contra hne
              obtain ⟨z, hzC, hstar⟩ := hsf_p C
              rcases z with Az | Bz
              · exact hne ((by_contra fun h ↦
                  (hstar (Sum.inl A) hAC (Sum.inl Az) hzC).mpr
                    (Or.inr ⟨rfl, fun he ↦ h (Sum.inl.inj he)⟩) : A = Az).trans
                  (by_contra fun h ↦
                    (hstar (Sum.inl A₀) hA₀C (Sum.inl Az) hzC).mpr
                      (Or.inr ⟨rfl, fun he ↦ h (Sum.inl.inj he)⟩) : A₀ = Az).symm)
              · have h1 : H.Adj A.1 Bz.1 :=
                  (hstar (Sum.inl A) hAC (Sum.inr Bz) hzC).mpr (Or.inr ⟨rfl, by simp⟩)
                have h2 : H.Adj A₀.1 Bz.1 :=
                  (hstar (Sum.inl A₀) hA₀C (Sum.inr Bz) hzC).mpr (Or.inr ⟨rfl, by simp⟩)
                obtain ⟨_, B₁, hB₁, B₂, hB₂, hneB, hAB1, hAB2⟩ := A.2
                rcases isBipartiteStarForest_iff_forall_adj_unique.mp hsf0
                    ⟨A.1, A.2.1⟩ ⟨Bz.1, Bz.2.1⟩ h1 with hY | hX
                · exact hneB ((congrArg Subtype.val (hY ⟨B₁, hB₁⟩ hAB1)).trans
                    (congrArg Subtype.val (hY ⟨B₂, hB₂⟩ hAB2)).symm)
                · exact hne (Subtype.ext (congrArg Subtype.val (hX ⟨A₀.1, A₀.2.1⟩ h2)).symm)
            have hB_bkt : ∀ B : (pX j).2, Sum.inr B ∈ C.supp →
                B.1 ∈ UY0 ∧ H.Adj A₀.1 B.1 ∧ bktX A₀.1 B.1 = j := by
              intro B hBC
              have hA0B : H.Adj A₀.1 B.1 := by
                obtain ⟨z, hzC, hstar⟩ := hsf_p C
                rcases z with Az | Bz
                · have hAe : Az = A₀ := hA_uniq Az hzC
                  exact hAe ▸ (hstar (Sum.inl Az) hzC (Sum.inr B) hBC).mpr (Or.inl ⟨rfl, by simp⟩)
                · have hA0Bz : H.Adj A₀.1 Bz.1 :=
                    (hstar (Sum.inl A₀) hA₀C (Sum.inr Bz) hzC).mpr (Or.inr ⟨rfl, by simp⟩)
                  have hBe : B = Bz := by
                    by_contra hne
                    exact (hstar (Sum.inr B) hBC (Sum.inr Bz) hzC).mpr
                      (Or.inr ⟨rfl, fun h ↦ hne (Sum.inr.inj h)⟩)
                  exact hBe ▸ hA0Bz
              obtain ⟨hB0, A', hA'c, hA'B, hbkt'⟩ := B.2
              have hA'eq : A' = A₀.1 := by
                obtain ⟨_, B₁, hB₁, B₂, hB₂, hneB, hAB1, hAB2⟩ := A₀.2
                rcases isBipartiteStarForest_iff_forall_adj_unique.mp hsf0
                    ⟨A₀.1, A₀.2.1⟩ ⟨B.1, hB0⟩ hA0B with hY | hX
                · exact False.elim (hneB ((congrArg Subtype.val (hY ⟨B₁, hB₁⟩ hAB1)).trans
                    (congrArg Subtype.val (hY ⟨B₂, hB₂⟩ hAB2)).symm))
                · exact congrArg Subtype.val (hX ⟨A', hA'c.1⟩ hA'B)
              exact ⟨hB0, hA0B, hA'eq ▸ hbkt'⟩
            refine (quasiChainNumber_induce_mono G ?_ ?_).trans (hbktX A₀.1 A₀.2 j)
            · rintro x ⟨A, hAC, hxA⟩; exact Finset.mem_coe.mpr (hA_uniq A hAC ▸ hxA)
            · rintro y ⟨B, hBC, hyB⟩
              obtain ⟨hB0, hA0B, hbj⟩ := hB_bkt B hBC
              exact ⟨B.1, ⟨hB0, hA0B⟩, hbj, hyB⟩
          · -- `pY j`: symmetric!
            have hB_uniq : ∀ B : (pY j).2, Sum.inr B ∈ C.supp → B = B₀ := fun B hBC ↦ by
              by_contra hne
              obtain ⟨z, hzC, hstar⟩ := hsf_p C
              rcases z with Az | Bz
              · have h1 : H.Adj Az.1 B.1 :=
                  (hstar (Sum.inl Az) hzC (Sum.inr B) hBC).mpr (Or.inl ⟨rfl, by simp⟩)
                have h2 : H.Adj Az.1 B₀.1 :=
                  (hstar (Sum.inl Az) hzC (Sum.inr B₀) hB₀C).mpr (Or.inl ⟨rfl, by simp⟩)
                obtain ⟨_, A₁, hA₁, A₂, hA₂, hneA, hA1B, hA2B⟩ := B.2
                rcases isBipartiteStarForest_iff_forall_adj_unique.mp hsf0
                    ⟨Az.1, Az.2.1⟩ ⟨B.1, B.2.1⟩ h1 with hY | hX
                · exact hne (Subtype.ext (congrArg Subtype.val (hY ⟨B₀.1, B₀.2.1⟩ h2)).symm)
                · exact hneA ((congrArg Subtype.val (hX ⟨A₁, hA₁⟩ hA1B)).trans
                    (congrArg Subtype.val (hX ⟨A₂, hA₂⟩ hA2B)).symm)
              · exact hne ((by_contra fun h ↦
                  (hstar (Sum.inr B) hBC (Sum.inr Bz) hzC).mpr
                    (Or.inr ⟨rfl, fun he ↦ h (Sum.inr.inj he)⟩) : B = Bz).trans
                  (by_contra fun h ↦
                    (hstar (Sum.inr B₀) hB₀C (Sum.inr Bz) hzC).mpr
                      (Or.inr ⟨rfl, fun he ↦ h (Sum.inr.inj he)⟩) : B₀ = Bz).symm)
            have hA_bkt : ∀ A : (pY j).1, Sum.inl A ∈ C.supp →
                A.1 ∈ UX0 ∧ H.Adj A.1 B₀.1 ∧ bktY B₀.1 A.1 = j := by
              intro A hAC
              have hAB0 : H.Adj A.1 B₀.1 := by
                obtain ⟨z, hzC, hstar⟩ := hsf_p C
                rcases z with Az | Bz
                · have hAzB0 : H.Adj Az.1 B₀.1 :=
                    (hstar (Sum.inl Az) hzC (Sum.inr B₀) hB₀C).mpr (Or.inl ⟨rfl, by simp⟩)
                  have hAe : A = Az := by
                    by_contra hne
                    exact (hstar (Sum.inl A) hAC (Sum.inl Az) hzC).mpr
                      (Or.inr ⟨rfl, fun h ↦ hne (Sum.inl.inj h)⟩)
                  exact hAe ▸ hAzB0
                · have hBe : Bz = B₀ := hB_uniq Bz hzC
                  exact hBe ▸ (hstar (Sum.inl A) hAC (Sum.inr Bz) hzC).mpr (Or.inr ⟨rfl, by simp⟩)
              obtain ⟨hA0, B', hB'c, hAB', hbkt'⟩ := A.2
              have hB'eq : B' = B₀.1 := by
                obtain ⟨_, A₁, hA₁, A₂, hA₂, hneA, hA1B, hA2B⟩ := B₀.2
                rcases isBipartiteStarForest_iff_forall_adj_unique.mp hsf0
                    ⟨A.1, hA0⟩ ⟨B₀.1, B₀.2.1⟩ hAB0 with hY | hX
                · exact congrArg Subtype.val (hY ⟨B', hB'c.1⟩ hAB')
                · exact False.elim (hneA ((congrArg Subtype.val (hX ⟨A₁, hA₁⟩ hA1B)).trans
                    (congrArg Subtype.val (hX ⟨A₂, hA₂⟩ hA2B)).symm))
              exact ⟨hA0, hAB0, hB'eq ▸ hbkt'⟩
            refine (quasiChainNumber_induce_mono G ?_ ?_).trans (hbktY B₀.1 B₀.2 j)
            · rintro x ⟨A, hAC, hxA⟩
              obtain ⟨hA0, hAB0, hbj⟩ := hA_bkt A hAC
              exact ⟨A.1, ⟨hA0, hAB0⟩, hbj, hxA⟩
            · rintro y ⟨B, hBC, hyB⟩; exact Finset.mem_coe.mpr (hB_uniq B hBC ▸ hyB)
        · have hSY : {y : Y | ∃ B : p.2, Sum.inr B ∈ C.supp ∧ y ∈ B.1.1} = ∅ := by
            ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
            intro B hBC; exact hexY ⟨B, hBC.1⟩
          rw [hSY, quasiChainNumber_le_iff]
          intro l hl; cases l with
          | zero => exact Nat.zero_le _
          | succ l => obtain ⟨_, b, _⟩ := hl; exact False.elim (b 0).2
      · have hSX : {x : X | ∃ A : p.1, Sum.inl A ∈ C.supp ∧ x ∈ A.1.1} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
          intro A hAC; exact hexX ⟨A, hAC.1⟩
        rw [hSX, quasiChainNumber_le_iff]
        intro l hl; cases l with
        | zero => exact Nat.zero_le _
        | succ l => obtain ⟨a, _, _⟩ := hl; exact False.elim (a 0).2
  choose Lc hLc using hcolor_forests
  let Lbody : List (Set F.DX × Set F.DY) :=
    ((Finset.univ : Finset (Fin C_col)) ×ˢ (Finset.univ : Finset (Fin C_col))).toList.flatMap
      fun p ↦ Lc p.1 p.2
  -- Part (b): `DX_top_act × DY_body` (`≤ d * (2 * d + 1) * (2 * d + 1)` single-center forests).
  have hact_bkt : ∀ A : F.DX, ∃ bkt : F.DY → Fin (2 * d + 1),
      A.1 ∈ DX_top_act → ∀ j : Fin (2 * d + 1),
        (G.induce (A.1 : Set X)
          {y : Y | ∃ B : F.DY, (B ∈ UY_body ∧ H.Adj A B) ∧ bkt B = j ∧ y ∈ B.1}).quasiChainNumber
            ≤ k - 1 := by
    intro A
    by_cases hAa : A.1 ∈ DX_top_act
    · obtain ⟨bkt, hbkt⟩ := exists_leaf_buckets_left hk F A.2 {B : F.DY | B ∈ UY_body ∧ H.Adj A B}
        (fun B ⟨hBb, _⟩ ↦ hbirthY_ex ⟨B, hBb⟩)
        (fun B ⟨_, hAB⟩ _ _ _ _ W _ hBW ↦
          (hact_mixed A B hAa hAB).mono Subset.rfl (Finset.coe_subset.mpr hBW))
      exact ⟨bkt, fun _ ↦ hbkt⟩
    · exact ⟨fun _ ↦ ⟨0, by omega⟩, fun h ↦ False.elim (hAa h)⟩
  choose bktAct hbktAct using hact_bkt
  let Lact : List (Set F.DX × Set F.DY) :=
    (DX_top_act.attach ×ˢ (Finset.univ : Finset (Fin (2 * d + 1)))).toList.map fun p ↦
      let A : F.DX := ⟨p.1.1, ((Q.mem_DX_top_act p.1.1).mp p.1.2).1⟩
      ({A}, {B : F.DY | B ∈ UY_body ∧ H.Adj A B ∧ bktAct A B = p.2})
  -- Part (c): `DX_body × DY_top` (`≤ (2 * d + 1) * (2 * d + 1)` single-center forests).
  have htopY_bkt : ∀ B : F.DY, ∃ bkt : F.DX → Fin (2 * d + 1),
      B.1 ∈ DY_top → ∀ j : Fin (2 * d + 1),
        (G.induce
          {x : X | ∃ A : F.DX, (A ∈ UX_body ∧ H.Adj A B) ∧ bkt A = j ∧ x ∈ A.1}
          (B.1 : Set Y)).quasiChainNumber ≤ k - 1 := by
    intro B
    by_cases hBt : B.1 ∈ DY_top
    · obtain ⟨bkt, hbkt⟩ := exists_leaf_buckets_right hk F B.2 {A : F.DX | A ∈ UX_body ∧ H.Adj A B}
        (fun A ⟨hAb, _⟩ ↦ hbirthX_ex ⟨A, hAb⟩)
        (fun A ⟨hAb, hAB⟩ _ _ _ _ U _ hAU ↦
          (htopY_mixed A B hAb hBt hAB).mono (Finset.coe_subset.mpr hAU) Subset.rfl)
      exact ⟨bkt, fun _ ↦ hbkt⟩
    · exact ⟨fun _ ↦ ⟨0, by omega⟩, fun h ↦ False.elim (hBt h)⟩
  choose bktTopY hbktTopY using htopY_bkt
  let LtopY : List (Set F.DX × Set F.DY) :=
    (DY_top.attach ×ˢ (Finset.univ : Finset (Fin (2 * d + 1)))).toList.map fun p ↦
      let B : F.DY := ⟨p.1.1, ((Q.mem_DY_top p.1.1).mp p.1.2).1⟩
      ({A : F.DX | A ∈ UX_body ∧ H.Adj A B ∧ bktTopY B A = p.2}, {B})
  -- Part (d): `DX_top_act × DY_top` (`≤ d * (2 * d + 1) * (2 * d + 1)` 1-edge forests).
  let Ltop2 : List (Set F.DX × Set F.DY) :=
    (DX_top_act.attach ×ˢ DY_top.attach).toList.map fun p ↦
      ({⟨p.1.1, ((Q.mem_DX_top_act p.1.1).mp p.1.2).1⟩},
        {⟨p.2.1, ((Q.mem_DY_top p.2.1).mp p.2.2).1⟩})
  let Lall : List (Set F.DX × Set F.DY) := Lbody ++ Lact ++ LtopY ++ Ltop2
  have hLall_len : Lall.length ≤ flipDecompositionRBound d := by
    have h1 : Lbody.length = C_col * C_col * (4 * d + 3) := by
      dsimp only [Lbody]
      rw [List.length_flatMap]
      have hmap : ∀ l : List (Fin C_col × Fin C_col),
          (l.map fun p ↦ (Lc p.1 p.2).length).sum = l.length * (4 * d + 3) := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, (hLc x.1 x.2).1, ih, List.length_cons]
          ring
      rw [hmap]
      simp
    have h2 : Lact.length ≤ d * (2 * d + 1) * (2 * d + 1) := by
      simp only [Lact, List.length_map, Finset.length_toList, Finset.card_product,
        Finset.card_attach, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hDX_act_card
    have h3 : LtopY.length ≤ (2 * d + 1) * (2 * d + 1) := by
      simp only [LtopY, List.length_map, Finset.length_toList, Finset.card_product,
        Finset.card_attach, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hDY_top_card
    have h4 : Ltop2.length ≤ d * (2 * d + 1) * (2 * d + 1) := by
      simp only [Ltop2, List.length_map, Finset.length_toList, Finset.card_product,
        Finset.card_attach]
      exact Nat.mul_le_mul hDX_act_card hDY_top_card
    have hsum : Lall.length ≤
        (2 * d * d + d + 2) * (2 * d * d + d + 2) * (4 * d + 3) +
          d * (2 * d + 1) * (2 * d + 1) + (2 * d + 1) * (2 * d + 1) +
          d * (2 * d + 1) * (2 * d + 1) := by
      simp only [Lall, List.length_append, C_col] at h1 h2 h3 h4 ⊢
      omega
    exact hsum.trans (four_blocks_le_flipDecompositionRBound d)
  suffices hfin : ∃ (UX : Fin (flipDecompositionRBound d) → Set F.DX)
      (UY : Fin (flipDecompositionRBound d) → Set F.DY),
      (∀ (A : F.DX) (B : F.DY), H.Adj A B →
        ∃ i : Fin (flipDecompositionRBound d), A ∈ UX i ∧ B ∈ UY i) ∧
      (∀ i : Fin (flipDecompositionRBound d), (H.induce (UX i) (UY i)).IsBipartiteStarForest) ∧
      (∀ (i : Fin (flipDecompositionRBound d))
          (C : (H.induce (UX i) (UY i)).toSimpleGraph.ConnectedComponent),
        (G.induce
          {x : X | ∃ A : UX i, Sum.inl A ∈ C.supp ∧ x ∈ A.1.1}
          {y : Y | ∃ B : UY i, Sum.inr B ∈ C.supp ∧ y ∈ B.1.1}).quasiChainNumber ≤ k - 1) by
    obtain ⟨UX, UY, hcov_f, hsf_f, hdrop_f⟩ := hfin
    exact ⟨(F.DX, F.DY), UX, UY, G', F.convex, hqflip, hcov_f, hsf_f, hdrop_f⟩
  refine exists_fin_forests_of_list (G := G) (G' := G')
    (k := k) (r := flipDecompositionRBound d) Lall hLall_len ?_ ?_ ?_
  · -- Edge coverage of `Lall`
    intro A B hAB
    cases hbx : F.birthX A.1 with
    | none =>
      have hAa : A.1 ∈ DX_top_act := by
        by_contra hna
        have hAp : A.1 ∈ DX_top_pure := by
          rw [Q.mem_DX_top_pure]
          refine ⟨A.2, hbx, fun B₀ hB₀ hmix ↦ hna ?_⟩
          exact (Q.mem_DX_top_act A.1).mpr ⟨A.2, hbx, B₀, hB₀, hmix⟩
        exact hpure_isolated A B hAp hAB
      cases hby : F.birthY B.1 with
      | none =>
        have hBt : B.1 ∈ DY_top := (Q.mem_DY_top B.1).mpr ⟨B.2, hby⟩
        refine ⟨({A}, {B}), ?_, rfl, rfl⟩
        simp only [Lall, List.mem_append]
        right
        exact List.mem_map.mpr ⟨(⟨A.1, hAa⟩, ⟨B.1, hBt⟩),
          Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
            Finset.mem_attach _ _⟩), rfl⟩
      | some pB =>
        have hBb : B ∈ UY_body := (Q.mem_DY_body B.1).mpr ⟨B.2, by simp [hby]⟩
        refine ⟨({A}, {B' : F.DY | B' ∈ UY_body ∧ H.Adj A B' ∧ bktAct A B' = bktAct A B}),
          ?_, rfl, ⟨hBb, hAB, rfl⟩⟩
        simp only [Lall, List.mem_append]
        left; left; right
        exact List.mem_map.mpr ⟨(⟨A.1, hAa⟩, bktAct A B),
          Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
            Finset.mem_univ _⟩), rfl⟩
    | some pA =>
      have hAb : A ∈ UX_body := (Q.mem_DX_body A.1).mpr ⟨A.2, by simp [hbx]⟩
      cases hby : F.birthY B.1 with
      | none =>
        have hBt : B.1 ∈ DY_top := (Q.mem_DY_top B.1).mpr ⟨B.2, hby⟩
        refine ⟨({A' : F.DX | A' ∈ UX_body ∧ H.Adj A' B ∧ bktTopY B A' = bktTopY B A}, {B}),
          ?_, ⟨hAb, hAB, rfl⟩, rfl⟩
        simp only [Lall, List.mem_append]
        left; right
        exact List.mem_map.mpr ⟨(⟨B.1, hBt⟩, bktTopY B A),
          Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
            Finset.mem_univ _⟩), rfl⟩
      | some pB =>
        have hBb : B ∈ UY_body := (Q.mem_DY_body B.1).mpr ⟨B.2, by simp [hby]⟩
        obtain ⟨p, hp, hAp, hBp⟩ := (hLc (colU ⟨A, hAb⟩) (colV ⟨B, hBb⟩)).2.1
          ⟨A, hAb⟩ ⟨B, hBb⟩ rfl rfl hAB
        refine ⟨p, ?_, hAp, hBp⟩
        simp only [Lall, List.mem_append]
        left; left; left
        exact List.mem_flatMap.mpr ⟨(colU ⟨A, hAb⟩, colV ⟨B, hBb⟩),
          Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩), hp⟩
  · -- Every pair in `Lall` induces a bipartite star forest
    intro p hp
    simp only [Lall, List.mem_append] at hp
    rcases hp with ((h1 | h2) | h3) | h4
    · obtain ⟨cc, _, hpcc⟩ := List.mem_flatMap.mp h1
      exact (hLc cc.1 cc.2).2.2.1 p hpcc
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h2
      rw [isBipartiteStarForest_iff_forall_adj_unique]
      intro A B _; right; intro A' _; exact Subtype.ext (A'.2.trans A.2.symm)
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h3
      rw [isBipartiteStarForest_iff_forall_adj_unique]
      intro A B _; left; intro B' _; exact Subtype.ext (B'.2.trans B.2.symm)
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h4
      rw [isBipartiteStarForest_iff_forall_adj_unique]
      intro A B _; left; intro B' _; exact Subtype.ext (B'.2.trans B.2.symm)
  · -- Every component of every forest in `Lall` induces `qch ≤ k - 1` in `G`!
    intro p hp C
    simp only [Lall, List.mem_append] at hp
    rcases hp with ((h1 | h2) | h3) | h4
    · obtain ⟨cc, _, hpcc⟩ := List.mem_flatMap.mp h1
      exact (hLc cc.1 cc.2).2.2.2 p hpcc C
    · obtain ⟨⟨⟨A, hAa⟩, j⟩, _, rfl⟩ := List.mem_map.mp h2
      let A' : F.DX := ⟨A, ((Q.mem_DX_top_act A).mp hAa).1⟩
      refine (quasiChainNumber_induce_mono G ?_ ?_).trans (hbktAct A' hAa j)
      · rintro x ⟨U, _, hxU⟩
        have hUeq : U.1 = A' := U.2
        exact Finset.mem_coe.mpr (hUeq ▸ hxU)
      · rintro y ⟨B, _, hyB⟩
        obtain ⟨hBb, hAB, hbj⟩ := B.2
        exact ⟨B.1, ⟨hBb, hAB⟩, hbj, hyB⟩
    · obtain ⟨⟨⟨B, hBt⟩, j⟩, _, rfl⟩ := List.mem_map.mp h3
      let B' : F.DY := ⟨B, ((Q.mem_DY_top B).mp hBt).1⟩
      refine (quasiChainNumber_induce_mono G ?_ ?_).trans (hbktTopY B' hBt j)
      · rintro x ⟨A, _, hxA⟩
        obtain ⟨hAb, hAB, hbj⟩ := A.2
        exact ⟨A.1, ⟨hAb, hAB⟩, hbj, hxA⟩
      · rintro y ⟨V, _, hyV⟩
        have hVeq : V.1 = B' := V.2
        exact Finset.mem_coe.mpr (hVeq ▸ hyV)
    · obtain ⟨⟨⟨A, hAa⟩, ⟨B, hBt⟩⟩, _, rfl⟩ := List.mem_map.mp h4
      let A' : F.DX := ⟨A, ((Q.mem_DX_top_act A).mp hAa).1⟩
      let B' : F.DY := ⟨B, ((Q.mem_DY_top B).mp hBt).1⟩
      refine (quasiChainNumber_induce_mono G ?_ ?_).trans (F.pair_qch_le A' A'.2 B' B'.2)
      · rintro x ⟨U, _, hxU⟩
        have hUeq : U.1 = A' := U.2
        exact Finset.mem_coe.mpr (hUeq ▸ hxU)
      · rintro y ⟨V, _, hyV⟩
        have hVeq : V.1 = B' := V.2
        exact Finset.mem_coe.mpr (hVeq ▸ hyV)

end StarForestAssembly

end ColoredBipartiteGraph

/-! ### 5. Main Quotient Flip-and-Star-Forest Decomposition Theorem -/

/-- **Gajarský–Pilipczuk–Toruńczyk quotient flip-and-star-forest decomposition** (proved under
standard Lean axioms): for all `k, d : ℕ` with `2 ≤ k`, there exist `r, q : ℕ` such that every
finite ordered bipartite graph `G : ColoredBipartiteGraph X Y` with `G.quasiChainNumber ≤ k` and
`G.HasConvexTwinWidthLe d` admits a convex division `D = (DX, DY)`, sets `UX : Fin r → Set DX` and
`UY : Fin r → Set DY`, and a `q`-flip `G'` of `G` such that in `H := G'.quotientGraph DX DY`:
1. Every edge `(A, B)` of `H` belongs to `(UX i, UY i)` for some `i : Fin r`;
2. Each `H.induce (UX i) (UY i)` is a bipartite star forest; and
3. Every connected component (star) of `(H.induce (UX i) (UY i)).toSimpleGraph` induces a subgraph
   of `G` of quasi-chain number at most `k - 1`. -/
theorem bipartite_flip_starForest_decomposition {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    ∃ r q : ℕ, ∀ {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [LinearOrder X] [LinearOrder Y] (G : ColoredBipartiteGraph X Y),
      G.quasiChainNumber ≤ k → G.HasConvexTwinWidthLe d →
      ∃ (D : Finset (Finset X) × Finset (Finset Y))
        (UX : Fin r → Set D.1) (UY : Fin r → Set D.2)
        (G' : ColoredBipartiteGraph X Y),
        ColoredBipartiteGraph.IsConvexDivision D ∧
        ColoredBipartiteGraph.IsBipartiteQFlip q G G' ∧
        let H := G'.quotientGraph D.1 D.2
        (∀ (A : D.1) (B : D.2), H.Adj A B → ∃ i : Fin r, A ∈ UX i ∧ B ∈ UY i) ∧
        (∀ i : Fin r, (H.induce (UX i) (UY i)).IsBipartiteStarForest) ∧
        (∀ (i : Fin r) (S : (H.induce (UX i) (UY i)).toSimpleGraph.ConnectedComponent),
          (G.induce
            {x : X | ∃ A : UX i, Sum.inl A ∈ S.supp ∧ x ∈ A.1.1}
            {y : Y | ∃ B : UY i, Sum.inr B ∈ S.supp ∧ y ∈ B.1.1}).quasiChainNumber ≤ k - 1) := by
  refine ⟨ColoredBipartiteGraph.flipDecompositionRBound d,
    ColoredBipartiteGraph.flipDecompositionQBound k d,
    fun {X Y} _ _ _ _ _ _ G hqch hctww ↦ ?_⟩
  classical
  -- Helper for the trivial edgeless-quotient cases (`G' = ⟨∅⟩`).
  have htriv : ColoredBipartiteGraph.IsBipartiteQFlip
      (ColoredBipartiteGraph.flipDecompositionQBound k d) G ⟨∅⟩ →
      ∃ (D : Finset (Finset X) × Finset (Finset Y))
        (UX : Fin (ColoredBipartiteGraph.flipDecompositionRBound d) → Set D.1)
        (UY : Fin (ColoredBipartiteGraph.flipDecompositionRBound d) → Set D.2)
        (G' : ColoredBipartiteGraph X Y),
        ColoredBipartiteGraph.IsConvexDivision D ∧
        ColoredBipartiteGraph.IsBipartiteQFlip
          (ColoredBipartiteGraph.flipDecompositionQBound k d) G G' ∧
        let H := G'.quotientGraph D.1 D.2
        (∀ (A : D.1) (B : D.2), H.Adj A B →
          ∃ i : Fin (ColoredBipartiteGraph.flipDecompositionRBound d), A ∈ UX i ∧ B ∈ UY i) ∧
        (∀ i : Fin (ColoredBipartiteGraph.flipDecompositionRBound d),
          (H.induce (UX i) (UY i)).IsBipartiteStarForest) ∧
        (∀ (i : Fin (ColoredBipartiteGraph.flipDecompositionRBound d))
            (S : (H.induce (UX i) (UY i)).toSimpleGraph.ConnectedComponent),
          (G.induce
            {x : X | ∃ A : UX i, Sum.inl A ∈ S.supp ∧ x ∈ A.1.1}
            {y : Y | ∃ B : UY i, Sum.inr B ∈ S.supp ∧ y ∈ B.1.1}).quasiChainNumber ≤ k - 1) := by
    intro hfl
    let Dsing : Finset (Finset X) × Finset (Finset Y) :=
      (Finset.univ.image (fun x : X ↦ ({x} : Finset X)),
        Finset.univ.image (fun y : Y ↦ ({y} : Finset Y)))
    have hconv : ColoredBipartiteGraph.IsConvexDivision Dsing :=
      ⟨_root_.SimpleGraph.isFinsetPartition_singletons X,
       _root_.SimpleGraph.isFinsetPartition_singletons Y,
       fun A hA ↦ by
         obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
         rw [Finset.coe_singleton]; exact Set.ordConnected_singleton,
       fun B hB ↦ by
         obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hB
         rw [Finset.coe_singleton]; exact Set.ordConnected_singleton⟩
    refine ⟨Dsing, fun _ ↦ ∅, fun _ ↦ ∅, ⟨∅⟩, hconv, hfl,
      fun _ _ ⟨_, _, _, _, h⟩ ↦ False.elim h,
      fun _ ↦ ColoredBipartiteGraph.isBipartiteStarForest_iff_forall_adj_unique.mpr
        fun u ↦ False.elim u.2,
      fun _ S ↦ ?_⟩
    have hSX : {x : X | ∃ A : (∅ : Set Dsing.1), Sum.inl A ∈ S.supp ∧ x ∈ A.1.1} = ∅ := by
      ext x; simp
    rw [hSX, ColoredBipartiteGraph.quasiChainNumber_le_iff]
    intro l hl; cases l with
    | zero => exact Nat.zero_le _
    | succ l => obtain ⟨a, _, _⟩ := hl; exact False.elim (a 0).2
  by_cases hk2 : k = 2
  · subst hk2
    have h2 : ColoredBipartiteGraph.IsBipartiteQFlip 2 G ⟨∅⟩ :=
      ColoredBipartiteGraph.exists_two_flip_empty_of_quasiChainNumber_le_two G hqch
    exact htriv (h2.mono (ColoredBipartiteGraph.two_le_flipDecompositionQBound 2 d))
  · have hk3 : 3 ≤ k := by omega
    by_cases hsmallX : Fintype.card X ≤ 2 * d
    · let Lx : List (Set X × Set Y) :=
        (Finset.univ : Finset X).toList.map fun x ↦ ({x}, {y : Y | G.Adj x y})
      have hpw : Lx.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 := by
        rw [List.pairwise_map]
        exact (Finset.nodup_toList _).imp fun {x₁ x₂} hne ↦ Or.inl (Set.disjoint_singleton.mpr hne)
      have hfl := ColoredBipartiteGraph.isBipartiteQFlip_of_pairwise_disjoint_list G Lx hpw ⟨∅⟩
        fun x y ↦ by
          change False ↔ (G.Adj x y ↔ ¬∃ R ∈ Lx, x ∈ R.1 ∧ y ∈ R.2)
          have hex : (∃ R ∈ Lx, x ∈ R.1 ∧ y ∈ R.2) ↔ G.Adj x y := by
            constructor
            · rintro ⟨_, hR, hx, hy⟩
              obtain ⟨x', _, rfl⟩ := List.mem_map.mp hR
              exact (Set.mem_singleton_iff.mp hx) ▸ hy
            · intro hxy
              exact ⟨({x}, {y' : Y | G.Adj x y'}),
                List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), rfl⟩,
                Set.mem_singleton x, hxy⟩
          rw [hex]; tauto
      have hlen : Lx.length ≤ ColoredBipartiteGraph.flipDecompositionQBound k d := by
        have h1 : Lx.length = Fintype.card X := by
          simp [Lx]
        exact (h1.trans_le hsmallX).trans
          (ColoredBipartiteGraph.two_mul_le_flipDecompositionQBound k d)
      exact htriv (hfl.mono hlen)
    · by_cases hsmallY : Fintype.card Y ≤ 2 * d
      · let Ly : List (Set X × Set Y) :=
          (Finset.univ : Finset Y).toList.map fun y ↦ ({x : X | G.Adj x y}, {y})
        have hpw : Ly.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 := by
          rw [List.pairwise_map]
          exact (Finset.nodup_toList _).imp fun {y₁ y₂} hne ↦
            Or.inr (Set.disjoint_singleton.mpr hne)
        have hfl := ColoredBipartiteGraph.isBipartiteQFlip_of_pairwise_disjoint_list G Ly hpw ⟨∅⟩
          fun x y ↦ by
            change False ↔ (G.Adj x y ↔ ¬∃ R ∈ Ly, x ∈ R.1 ∧ y ∈ R.2)
            have hex : (∃ R ∈ Ly, x ∈ R.1 ∧ y ∈ R.2) ↔ G.Adj x y := by
              constructor
              · rintro ⟨_, hR, hx, hy⟩
                obtain ⟨y', _, rfl⟩ := List.mem_map.mp hR
                exact (Set.mem_singleton_iff.mp hy) ▸ hx
              · intro hxy
                exact ⟨({x' : X | G.Adj x' y}, {y}),
                  List.mem_map.mpr ⟨y, Finset.mem_toList.mpr (Finset.mem_univ y), rfl⟩,
                  hxy, Set.mem_singleton y⟩
            rw [hex]; tauto
        have hlen : Ly.length ≤ ColoredBipartiteGraph.flipDecompositionQBound k d := by
          have h1 : Ly.length = Fintype.card Y := by
            simp [Ly]
          exact (h1.trans_le hsmallY).trans
            (ColoredBipartiteGraph.two_mul_le_flipDecompositionQBound k d)
        exact htriv (hfl.mono hlen)
      · obtain ⟨S⟩ := ColoredBipartiteGraph.BipartiteUncontractionSeq.of_hasConvexTwinWidthLe hctww
        obtain ⟨t₀, hX₀, hY₀, h2d1⟩ := S.exists_threshold_step (by omega) (by omega)
        rcases h2d1 with hXeq | hYeq
        · -- Swap sides and invoke `decompose_core_right_threshold` on `G.swap`, `S.swap`!
          have hqch_sw : G.swap.quasiChainNumber ≤ k := by
            rwa [ColoredBipartiteGraph.quasiChainNumber_swap]
          obtain ⟨Dsw, UXsw, UYsw, G'sw, hconv_sw, hqflip_sw, hcov_sw, hsf_sw, hdrop_sw⟩ :=
            ColoredBipartiteGraph.decompose_core_right_threshold hk3 hqch_sw S.swap t₀ hY₀ hXeq
          have hss : G.swap.swap = G := by cases G; rfl
          refine ⟨(Dsw.2, Dsw.1), UYsw, UXsw, G'sw.swap,
            ⟨hconv_sw.2.1, hconv_sw.1, hconv_sw.2.2.2, hconv_sw.2.2.1⟩,
            hss ▸ hqflip_sw.swap, ?_, ?_, ?_⟩
          · intro A B ⟨x, hx, y, hy, hadj⟩
            obtain ⟨i, hB, hA⟩ := hcov_sw B A ⟨y, hy, x, hx, hadj⟩
            exact ⟨i, hA, hB⟩
          · intro i
            rw [ColoredBipartiteGraph.isBipartiteStarForest_iff_forall_adj_unique]
            intro A B ⟨x, hx, y, hy, hadj⟩
            rcases ColoredBipartiteGraph.isBipartiteStarForest_iff_forall_adj_unique.mp (hsf_sw i)
                B A ⟨y, hy, x, hx, hadj⟩ with hX | hY
            · right; intro A' ⟨x', hx', y', hy', hadj'⟩
              exact hX A' ⟨y', hy', x', hx', hadj'⟩
            · left; intro B' ⟨x', hx', y', hy', hadj'⟩
              exact hY B' ⟨y', hy', x', hx', hadj'⟩
          · intro i C
            let H := G'sw.swap.quotientGraph Dsw.2 Dsw.1
            let Hsw := G'sw.quotientGraph Dsw.1 Dsw.2
            let eIso : (H.induce (UYsw i) (UXsw i)).toSimpleGraph ≃g
                (Hsw.induce (UXsw i) (UYsw i)).toSimpleGraph :=
              { toEquiv := Equiv.sumComm _ _
                map_rel_iff' := by
                  rintro (A | B) (A' | B')
                  · rfl
                  · exact ⟨fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, h⟩,
                      fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h⟩⟩
                  · exact ⟨fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, h⟩,
                      fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h⟩⟩
                  · rfl }
            let Csw : (Hsw.induce (UXsw i) (UYsw i)).toSimpleGraph.ConnectedComponent :=
              C.map eIso.toHom
            have hmemX : ∀ A : UYsw i, Sum.inl A ∈ C.supp ↔ Sum.inr A ∈ Csw.supp := by
              intro A
              obtain ⟨w, hw⟩ := C.nonempty_supp
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw ⊢
              dsimp only [Csw]
              rw [← hw, SimpleGraph.ConnectedComponent.map_mk,
                SimpleGraph.ConnectedComponent.mem_supp_iff,
                SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
              exact ⟨fun hr ↦ hr.map eIso.toHom, fun hr ↦ by
                have h2 := hr.map eIso.symm.toHom
                simpa [eIso] using h2⟩
            have hmemY : ∀ B : UXsw i, Sum.inr B ∈ C.supp ↔ Sum.inl B ∈ Csw.supp := by
              intro B
              obtain ⟨w, hw⟩ := C.nonempty_supp
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw ⊢
              dsimp only [Csw]
              rw [← hw, SimpleGraph.ConnectedComponent.map_mk,
                SimpleGraph.ConnectedComponent.mem_supp_iff,
                SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
              exact ⟨fun hr ↦ hr.map eIso.toHom, fun hr ↦ by
                have h2 := hr.map eIso.symm.toHom
                simpa [eIso] using h2⟩
            have hSX_eq : {x : X | ∃ A : UYsw i, Sum.inl A ∈ C.supp ∧ x ∈ A.1.1} =
                {x : X | ∃ A : UYsw i, Sum.inr A ∈ Csw.supp ∧ x ∈ A.1.1} := by
              ext x; simp [hmemX]
            have hSY_eq : {y : Y | ∃ B : UXsw i, Sum.inr B ∈ C.supp ∧ y ∈ B.1.1} =
                {y : Y | ∃ B : UXsw i, Sum.inl B ∈ Csw.supp ∧ y ∈ B.1.1} := by
              ext y; simp [hmemY]
            rw [hSX_eq, hSY_eq, ← ColoredBipartiteGraph.quasiChainNumber_swap]
            exact hdrop_sw i Csw
        · exact ColoredBipartiteGraph.decompose_core_right_threshold hk3 hqch S t₀ hX₀ hYeq

end PaperLib.SimpleGraph

