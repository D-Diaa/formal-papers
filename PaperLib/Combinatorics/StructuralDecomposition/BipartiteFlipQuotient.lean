module

public import PaperLib.Combinatorics.StructuralDecomposition.BipartiteFlipCore
import Mathlib.Data.Finset.Sort

/-!
# Seven-Block Bipartite Flip Construction for Freeze Divisions

Given a top-down `k`-freeze division `F : FreezeDivision S t₀ k` at a threshold step `t₀` with
`(S.div t₀).2.card = 2 * d + 1`, this module constructs seven pairwise disjoint families of
bipartite flip rectangles yielding a `q`-flip `G'` (`q = flipDecompositionQBound k d`) whose
quotient `H := G'.quotientGraph F.DX F.DY` isolates pure top-level left parts, leaves only
`G`-mixed edges incident to active top-level left parts or between body left and top-level right
parts, and ensures every body edge violates the newer endpoint's polarity.

## Main definitions

* `PaperLib.SimpleGraph.ColoredBipartiteGraph.FlipQuotientDecomp`: record packaging the `q`-flip
  `G'` and the exact quotient-edge properties across top-level and body parts.

## Main results

* `PaperLib.SimpleGraph.ColoredBipartiteGraph.exists_flipQuotientDecomp`: unconditional
  construction of `FlipQuotientDecomp` via seven pairwise disjoint rectangle blocks.

## References

* J. Gajarský, M. Pilipczuk, and S. Toruńczyk, "Stable Graphs of Bounded Twin-Width",
  in *Proc. 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, Article 29,
  2022, pp. 1–12, Main Lemma, `doi:10.1145/3531130.3533345`.
-/

public section

namespace PaperLib.SimpleGraph.ColoredBipartiteGraph

open Finset

section FlipQuotient

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [LinearOrder X] [LinearOrder Y]

/-- Output of the seven-block bipartite flip construction on a top-down freeze division `F`. -/
structure FlipQuotientDecomp {G : ColoredBipartiteGraph X Y} {d k : ℕ}
    {S : BipartiteUncontractionSeq G d} {t₀ : Fin (S.len + 1)} (F : FreezeDivision S t₀ k) where
  /-- The flipped bipartite graph `G'`. -/
  G' : ColoredBipartiteGraph X Y
  /-- `G'` is obtained from `G` by at most `flipDecompositionQBound k d` flips. -/
  qflip : IsBipartiteQFlip (flipDecompositionQBound k d) G G'
  /-- Top-level left parts pure to all parts of `(S.div t₀).2`. -/
  dXTopPure : Finset (Finset X)
  /-- Active top-level left parts (mixed with some part of `(S.div t₀).2`). -/
  dXTopAct : Finset (Finset X)
  /-- Non-top left parts. -/
  dXBody : Finset (Finset X)
  /-- Top-level right parts. -/
  dYTop : Finset (Finset Y)
  /-- Non-top right parts. -/
  dYBody : Finset (Finset Y)
  /-- Exact characterization of `dXTopPure`. -/
  mem_DX_top_pure : ∀ A, A ∈ dXTopPure ↔ A ∈ F.DX ∧ F.birthX A = none ∧
    ∀ B₀ ∈ (S.div t₀).2, ¬G.IsMixedBip (A : Set X) (B₀ : Set Y)
  /-- Exact characterization of `dXTopAct`. -/
  mem_DX_top_act : ∀ A, A ∈ dXTopAct ↔ A ∈ F.DX ∧ F.birthX A = none ∧
    ∃ B₀ ∈ (S.div t₀).2, G.IsMixedBip (A : Set X) (B₀ : Set Y)
  /-- Exact characterization of `dXBody`. -/
  mem_DX_body : ∀ A, A ∈ dXBody ↔ A ∈ F.DX ∧ (F.birthX A).isSome
  /-- Exact characterization of `dYTop`. -/
  mem_DY_top : ∀ B, B ∈ dYTop ↔ B ∈ F.DY ∧ F.birthY B = none
  /-- Exact characterization of `dYBody`. -/
  mem_DY_body : ∀ B, B ∈ dYBody ↔ B ∈ F.DY ∧ (F.birthY B).isSome
  /-- Cardinality bound on `dYTop`. -/
  DY_top_card_le : dYTop.card ≤ 2 * d + 1
  /-- Cardinality bound on `dXTopAct`. -/
  DX_act_card_le : dXTopAct.card ≤ d * (2 * d + 1)
  /-- Pure top-level left parts have no incident edges in `G' / F`. -/
  pure_isolated : ∀ (A : F.DX) (B : F.DY), A.1 ∈ dXTopPure →
    ¬(G'.quotientGraph F.DX F.DY).Adj A B
  /-- Edges incident to `dXTopAct` come from `G`-mixed pairs. -/
  act_mixed : ∀ (A : F.DX) (B : F.DY), A.1 ∈ dXTopAct →
    (G'.quotientGraph F.DX F.DY).Adj A B → G.IsMixedBip (A.1 : Set X) (B.1 : Set Y)
  /-- Edges between `dXBody` and `dYTop` come from `G`-mixed pairs. -/
  topY_mixed : ∀ (A : F.DX) (B : F.DY), A.1 ∈ dXBody → B.1 ∈ dYTop →
    (G'.quotientGraph F.DX F.DY).Adj A B → G.IsMixedBip (A.1 : Set X) (B.1 : Set Y)
  /-- Edges between non-top body parts violate the newer endpoint's polarity. -/
  body_adj_not_pure : ∀ (A : F.DX) (B : F.DY) (tA tB : Fin S.len) (cA cB : Bool),
    F.birthX A.1 = some (tA, cA) → F.birthY B.1 = some (tB, cB) →
    (G'.quotientGraph F.DX F.DY).Adj A B →
    (tA.1 < tB.1 → ¬G.IsPureCol cB (A.1 : Set X) (B.1 : Set Y)) ∧
    (tB.1 < tA.1 → ¬G.IsPureCol cA (A.1 : Set X) (B.1 : Set Y))

/-- Construction of `FlipQuotientDecomp` on a freeze division with
`(S.div t₀).2.card = 2 * d + 1`. -/
theorem exists_flipQuotientDecomp {G : ColoredBipartiteGraph X Y} {d k : ℕ}
    (hqchG : G.quasiChainNumber ≤ k) {S : BipartiteUncontractionSeq G d}
    {t₀ : Fin (S.len + 1)} (hcardY₀ : (S.div t₀).2.card = 2 * d + 1) (F : FreezeDivision S t₀ k) :
    Nonempty (FlipQuotientDecomp F) := by
  classical
  -- Classify parts of `F.DX` and `F.DY`.
  let DX_top := F.DX.filter fun A ↦ F.birthX A = none
  let DX_top_pure := DX_top.filter fun A : Finset X ↦
    ∀ B₀ ∈ (S.div t₀).2, ¬G.IsMixedBip (A : Set X) (B₀ : Set Y)
  let DX_top_act := DX_top.filter fun A : Finset X ↦
    ∃ B₀ ∈ (S.div t₀).2, G.IsMixedBip (A : Set X) (B₀ : Set Y)
  let DX_0 := F.DX.filter fun A ↦ ∃ t : Fin S.len, F.birthX A = some (t, false)
  let DX_1 := F.DX.filter fun A ↦ ∃ t : Fin S.len, F.birthX A = some (t, true)
  let DX_body := F.DX.filter fun A ↦ (F.birthX A).isSome
  let DY_top := F.DY.filter fun B ↦ F.birthY B = none
  let DY_0 := F.DY.filter fun B ↦ ∃ t : Fin S.len, F.birthY B = some (t, false)
  let DY_1 := F.DY.filter fun B ↦ ∃ t : Fin S.len, F.birthY B = some (t, true)
  let DY_body := F.DY.filter fun B ↦ (F.birthY B).isSome
  have hDY_top_card : DY_top.card ≤ 2 * d + 1 := by
    rw [← hcardY₀]
    exact Finset.card_le_card fun B hB ↦
      F.topY_mem B (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2
  have hDX_act_card : DX_top_act.card ≤ d * (2 * d + 1) := by
    have hsub : DX_top_act ⊆ (S.div t₀).2.biUnion fun B₀ ↦
        (S.div t₀).1.filter fun A : Finset X ↦ G.IsMixedBip (A : Set X) (B₀ : Set Y) := by
      intro A hA
      obtain ⟨hAtop, B₀, hB₀, hmix⟩ := Finset.mem_filter.mp hA
      obtain ⟨hADX, hbn⟩ := Finset.mem_filter.mp hAtop
      exact Finset.mem_biUnion.mpr ⟨B₀, hB₀, Finset.mem_filter.mpr ⟨F.topX_mem A hADX hbn, hmix⟩⟩
    calc DX_top_act.card
        ≤ ((S.div t₀).2.biUnion fun B₀ ↦
            (S.div t₀).1.filter fun A : Finset X ↦ G.IsMixedBip (A : Set X) (B₀ : Set Y)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ B₀ ∈ (S.div t₀).2,
            ((S.div t₀).1.filter fun A : Finset X ↦ G.IsMixedBip (A : Set X) (B₀ : Set Y)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _B₀ ∈ (S.div t₀).2, d := Finset.sum_le_sum fun B₀ hB₀ ↦
          card_mixedX_le_of_divisionWidth_le (S.width_le t₀) hB₀ ((S.convex t₀).2.1.1 B₀ hB₀)
      _ = (S.div t₀).2.card * d := by simp
      _ = d * (2 * d + 1) := by rw [hcardY₀, mul_comm]
  -- Obtain time-alternation ranks for `(DX_0, DY_1)` and `(DX_1, DY_0)`.
  let M : ℕ := (2 * d + 1) * k + 1
  obtain ⟨rA0, rB1, hr01⟩ := exists_alternating_time_ranks hqchG F false
  obtain ⟨rA1, rB0, hr10⟩ := exists_alternating_time_ranks hqchG F true
  -- Build the 7 pairwise disjoint lists of flip rectangles!
  let unionX (S' : Finset (Finset X)) : Set X := {x : X | ∃ A ∈ S', x ∈ A}
  let unionY (S' : Finset (Finset Y)) : Set Y := {y : Y | ∃ B ∈ S', y ∈ B}
  have hdisj_unionX : ∀ {S₁ S₂ : Finset (Finset X)}, S₁ ⊆ F.DX → S₂ ⊆ F.DX →
      Disjoint S₁ S₂ → Disjoint (unionX S₁) (unionX S₂) := by
    intro S₁ S₂ h1 h2 hd
    rw [Set.disjoint_left]
    rintro x ⟨A₁, hA₁, hx₁⟩ ⟨A₂, hA₂, hx₂⟩
    have hne : A₁ ≠ A₂ := fun h ↦ Finset.disjoint_left.mp hd hA₁ (h ▸ hA₂)
    exact Finset.disjoint_left.mp (F.convex.1.2.1 (h1 hA₁) (h2 hA₂) hne) hx₁ hx₂
  have hdisj_unionY : ∀ {S₁ S₂ : Finset (Finset Y)}, S₁ ⊆ F.DY → S₂ ⊆ F.DY →
      Disjoint S₁ S₂ → Disjoint (unionY S₁) (unionY S₂) := by
    intro S₁ S₂ h1 h2 hd
    rw [Set.disjoint_left]
    rintro y ⟨B₁, hB₁, hy₁⟩ ⟨B₂, hB₂, hy₂⟩
    have hne : B₁ ≠ B₂ := fun h ↦ Finset.disjoint_left.mp hd hB₁ (h ▸ hB₂)
    exact Finset.disjoint_left.mp (F.convex.2.1.2.1 (h1 hB₁) (h2 hB₂) hne) hy₁ hy₂
  -- Block 1: `DX_top_pure × B₀` (for `B₀ ∈ (S.div t₀).2`).
  let L1 : List (Set X × Set Y) :=
    (S.div t₀).2.toList.map fun B₀ : Finset Y ↦
      (unionX (DX_top_pure.filter fun A : Finset X ↦ G.IsOnePure (A : Set X) (B₀ : Set Y)),
        (B₀ : Set Y))
  -- Block 2: `DX_top_act × DY_top` (individual `1`-pure pairs).
  let L2 : List (Set X × Set Y) :=
    (DX_top_act ×ˢ DY_top).toList.map fun p : Finset X × Finset Y ↦
      if G.IsOnePure (p.1 : Set X) (p.2 : Set Y) then ((p.1 : Set X), (p.2 : Set Y)) else (∅, ∅)
  -- Block 3: `DX_top_act × DY_body` (one per `A ∈ DX_top_act`).
  let L3 : List (Set X × Set Y) :=
    DX_top_act.toList.map fun A : Finset X ↦
      ((A : Set X), unionY (DY_body.filter fun B : Finset Y ↦ G.IsOnePure (A : Set X) (B : Set Y)))
  -- Block 4: `DX_body × DY_top` (one per `B ∈ DY_top`).
  let L4 : List (Set X × Set Y) :=
    DY_top.toList.map fun B : Finset Y ↦
      (unionX (DX_body.filter fun A : Finset X ↦ G.IsOnePure (A : Set X) (B : Set Y)), (B : Set Y))
  -- Block 5: `DX_1 × DY_1` (single rectangle).
  let L5 : List (Set X × Set Y) := [(unionX DX_1, unionY DY_1)]
  -- Block 6: `DX_0 × DY_1` (rank pairs `i < j`).
  let L6 : List (Set X × Set Y) :=
    ((Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin (M + 1)))).toList.map
      fun ij ↦ if ij.1.1 < ij.2.1 then
        (unionX (DX_0.filter fun A ↦ rA0 A = ij.1), unionY (DY_1.filter fun B ↦ rB1 B = ij.2))
      else (∅, ∅)
  -- Block 7: `DX_1 × DY_0` (rank pairs `j ≤ i`).
  let L7 : List (Set X × Set Y) :=
    ((Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin (M + 1)))).toList.map
      fun ij ↦ if ij.2.1 ≤ ij.1.1 then
        (unionX (DX_1.filter fun A ↦ rA1 A = ij.1), unionY (DY_0.filter fun B ↦ rB0 B = ij.2))
      else (∅, ∅)
  let L : List (Set X × Set Y) := L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ L7
  have hL_len : L.length ≤ flipDecompositionQBound k d := by
    have h1 : L1.length = 2 * d + 1 := by simp [L1, hcardY₀]
    have h2 : L2.length ≤ d * (2 * d + 1) * (2 * d + 1) := by
      simp only [L2, List.length_map, Finset.length_toList, Finset.card_product]
      exact Nat.mul_le_mul hDX_act_card hDY_top_card
    have h3 : L3.length ≤ d * (2 * d + 1) := by
      simp only [L3, List.length_map, Finset.length_toList]; exact hDX_act_card
    have h4 : L4.length ≤ 2 * d + 1 := by
      simp only [L4, List.length_map, Finset.length_toList]; exact hDY_top_card
    have h5 : L5.length = 1 := rfl
    have h6 : L6.length = M * (M + 1) := by simp [L6]
    have h7 : L7.length = M * (M + 1) := by simp [L7]
    have h67 : L6.length + L7.length = 2 * ((2 * d + 1) * k + 1) * ((2 * d + 1) * k + 2) := by
      rw [h6, h7]; dsimp only [M]; ring
    have hsum : L.length ≤
        (2 * d + 1) + d * (2 * d + 1) * (2 * d + 1) + d * (2 * d + 1) + (2 * d + 1) + 1 +
          2 * ((2 * d + 1) * k + 1) * ((2 * d + 1) * k + 2) := by
      simp only [L, List.length_append] at h1 h2 h3 h4 h5 h67 ⊢
      omega
    exact hsum.trans (seven_blocks_le_flipDecompositionQBound k d)
  -- Pairwise disjointness helper for `List.Pairwise` across `++`.
  have hdisj_append : ∀ {l₁ l₂ : List (Set X × Set Y)},
      (l₁.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2) →
      (l₂.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2) →
      (∀ R₁ ∈ l₁, ∀ R₂ ∈ l₂, Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2) →
      (l₁ ++ l₂).Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 := by
    intro l₁ l₂ h1 h2 h12
    exact List.pairwise_append.mpr ⟨h1, h2, h12⟩
  -- Left/right containment of each block inside its disjoint region!
  have hdisj_X_regions :
      Disjoint (unionX DX_top_pure) (unionX DX_top_act) ∧
      Disjoint (unionX DX_top_pure) (unionX DX_body) ∧
      Disjoint (unionX DX_top_act) (unionX DX_body) ∧
      Disjoint (unionX DX_0) (unionX DX_1) := by
    refine ⟨hdisj_unionX (fun A hA ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1)
        (fun A hA ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1)
        (Finset.disjoint_left.mpr fun A h1 h2 ↦ by
          obtain ⟨_, h2m⟩ := Finset.mem_filter.mp h2
          obtain ⟨B₀, hB₀, hmix⟩ := h2m
          exact (Finset.mem_filter.mp h1).2 B₀ hB₀ hmix),
      hdisj_unionX (fun A hA ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1)
        (fun A hA ↦ (Finset.mem_filter.mp hA).1)
        (Finset.disjoint_left.mpr fun A h1 h2 ↦ by
          have hnone := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hsome := (Finset.mem_filter.mp h2).2
          simp [hnone] at hsome),
      hdisj_unionX (fun A hA ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1)
        (fun A hA ↦ (Finset.mem_filter.mp hA).1)
        (Finset.disjoint_left.mpr fun A h1 h2 ↦ by
          have hnone := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hsome := (Finset.mem_filter.mp h2).2
          simp [hnone] at hsome),
      hdisj_unionX (fun A hA ↦ (Finset.mem_filter.mp hA).1)
        (fun A hA ↦ (Finset.mem_filter.mp hA).1)
        (Finset.disjoint_left.mpr fun A h1 h2 ↦ by
          obtain ⟨_, t1, hb1⟩ := Finset.mem_filter.mp h1
          obtain ⟨_, t2, hb2⟩ := Finset.mem_filter.mp h2
          rw [hb1] at hb2; cases hb2)⟩
  have hdisj_Y_regions :
      Disjoint (unionY DY_top) (unionY DY_body) ∧
      Disjoint (unionY DY_0) (unionY DY_1) := by
    refine ⟨hdisj_unionY (fun B hB ↦ (Finset.mem_filter.mp hB).1)
        (fun B hB ↦ (Finset.mem_filter.mp hB).1)
        (Finset.disjoint_left.mpr fun B h1 h2 ↦ by
          have hnone := (Finset.mem_filter.mp h1).2
          have hsome := (Finset.mem_filter.mp h2).2
          simp [hnone] at hsome),
      hdisj_unionY (fun B hB ↦ (Finset.mem_filter.mp hB).1)
        (fun B hB ↦ (Finset.mem_filter.mp hB).1)
        (Finset.disjoint_left.mpr fun B h1 h2 ↦ by
          obtain ⟨_, t1, hb1⟩ := Finset.mem_filter.mp h1
          obtain ⟨_, t2, hb2⟩ := Finset.mem_filter.mp h2
          rw [hb1] at hb2; cases hb2)⟩
  have hsub_X0 : unionX DX_0 ⊆ unionX DX_body := fun x ⟨A, hA, hx⟩ ↦ by
    obtain ⟨hADX, t, hb⟩ := Finset.mem_filter.mp hA
    exact ⟨A, Finset.mem_filter.mpr ⟨hADX, by simp [hb]⟩, hx⟩
  have hsub_X1 : unionX DX_1 ⊆ unionX DX_body := fun x ⟨A, hA, hx⟩ ↦ by
    obtain ⟨hADX, t, hb⟩ := Finset.mem_filter.mp hA
    exact ⟨A, Finset.mem_filter.mpr ⟨hADX, by simp [hb]⟩, hx⟩
  have hsub_Y0 : unionY DY_0 ⊆ unionY DY_body := fun y ⟨B, hB, hy⟩ ↦ by
    obtain ⟨hBDY, t, hb⟩ := Finset.mem_filter.mp hB
    exact ⟨B, Finset.mem_filter.mpr ⟨hBDY, by simp [hb]⟩, hy⟩
  have hsub_Y1 : unionY DY_1 ⊆ unionY DY_body := fun y ⟨B, hB, hy⟩ ↦ by
    obtain ⟨hBDY, t, hb⟩ := Finset.mem_filter.mp hB
    exact ⟨B, Finset.mem_filter.mpr ⟨hBDY, by simp [hb]⟩, hy⟩
  have hR1_sub : ∀ R ∈ L1, R.1 ⊆ unionX DX_top_pure := by
    intro R hR
    obtain ⟨B₀, _, rfl⟩ := List.mem_map.mp hR
    exact fun x ⟨A, hA, hx⟩ ↦ ⟨A, (Finset.mem_filter.mp hA).1, hx⟩
  have hR2_sub : ∀ R ∈ L2, R.1 ⊆ unionX DX_top_act ∧ R.2 ⊆ unionY DY_top := by
    intro R hR
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hR
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_toList.mp hp)
    split_ifs
    · exact ⟨fun x hx ↦ ⟨p.1, h1, hx⟩, fun y hy ↦ ⟨p.2, h2, hy⟩⟩
    · exact ⟨Set.empty_subset _, Set.empty_subset _⟩
  have hR3_sub : ∀ R ∈ L3, R.1 ⊆ unionX DX_top_act ∧ R.2 ⊆ unionY DY_body := by
    intro R hR
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hR
    exact ⟨fun x hx ↦ ⟨A, Finset.mem_toList.mp hA, hx⟩,
      fun y ⟨B, hB, hy⟩ ↦ ⟨B, (Finset.mem_filter.mp hB).1, hy⟩⟩
  have hR4_sub : ∀ R ∈ L4, R.1 ⊆ unionX DX_body ∧ R.2 ⊆ unionY DY_top := by
    intro R hR
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hR
    exact ⟨fun x ⟨A, hA, hx⟩ ↦ ⟨A, (Finset.mem_filter.mp hA).1, hx⟩,
      fun y hy ↦ ⟨B, Finset.mem_toList.mp hB, hy⟩⟩
  have hR5_sub : ∀ R ∈ L5, R.1 ⊆ unionX DX_1 ∧ R.2 ⊆ unionY DY_1 := by
    intro R hR; simp only [L5, List.mem_singleton] at hR; subst hR
    exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  have hR6_sub : ∀ R ∈ L6, R.1 ⊆ unionX DX_0 ∧ R.2 ⊆ unionY DY_1 := by
    intro R hR
    obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hR
    split_ifs
    · exact ⟨fun x ⟨A, hA, hx⟩ ↦ ⟨A, (Finset.mem_filter.mp hA).1, hx⟩,
        fun y ⟨B, hB, hy⟩ ↦ ⟨B, (Finset.mem_filter.mp hB).1, hy⟩⟩
    · exact ⟨Set.empty_subset _, Set.empty_subset _⟩
  have hR7_sub : ∀ R ∈ L7, R.1 ⊆ unionX DX_1 ∧ R.2 ⊆ unionY DY_0 := by
    intro R hR
    obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hR
    split_ifs
    · exact ⟨fun x ⟨A, hA, hx⟩ ↦ ⟨A, (Finset.mem_filter.mp hA).1, hx⟩,
        fun y ⟨B, hB, hy⟩ ↦ ⟨B, (Finset.mem_filter.mp hB).1, hy⟩⟩
    · exact ⟨Set.empty_subset _, Set.empty_subset _⟩
  have hpw1 : L1.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 := by
    rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp_of_mem fun {B₁ B₂} hB₁ hB₂ hne ↦ Or.inr ?_
    exact Finset.disjoint_coe.mpr
      ((S.convex t₀).2.1.2.1 (Finset.mem_toList.mp hB₁) (Finset.mem_toList.mp hB₂) hne)
  have hpw2 : L2.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 := by
    rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne ↦ ?_
    obtain ⟨h1A, h1B⟩ := Finset.mem_product.mp (Finset.mem_toList.mp hp₁)
    obtain ⟨h2A, h2B⟩ := Finset.mem_product.mp (Finset.mem_toList.mp hp₂)
    split_ifs
    · by_cases hAeq : p₁.1 = p₂.1
      · right
        have hBne : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext hAeq h)
        exact Finset.disjoint_coe.mpr (F.convex.2.1.2.1
          (Finset.mem_filter.mp h1B).1 (Finset.mem_filter.mp h2B).1 hBne)
      · left
        exact Finset.disjoint_coe.mpr (F.convex.1.2.1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1A).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2A).1).1 hAeq)
    · exact Or.inl (Disjoint.symm (Set.empty_disjoint _))
    · exact Or.inl (Set.empty_disjoint _)
    · exact Or.inl (Set.empty_disjoint _)
  have hpw3 : L3.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 := by
    rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp_of_mem fun {A₁ A₂} hA₁ hA₂ hne ↦ Or.inl ?_
    exact Finset.disjoint_coe.mpr (F.convex.1.2.1
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hA₁)).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hA₂)).1).1 hne)
  have hpw4 : L4.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 := by
    rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp_of_mem fun {B₁ B₂} hB₁ hB₂ hne ↦ Or.inr ?_
    exact Finset.disjoint_coe.mpr (F.convex.2.1.2.1
      (Finset.mem_filter.mp (Finset.mem_toList.mp hB₁)).1
      (Finset.mem_filter.mp (Finset.mem_toList.mp hB₂)).1 hne)
  have hpw5 : L5.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 := by simp [L5]
  have hpw6 : L6.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 := by
    rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp_of_mem fun {p₁ p₂} _ _ hne ↦ ?_
    split_ifs
    · by_cases h1 : p₁.1 = p₂.1
      · right
        have h2 : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext h1 h)
        exact hdisj_unionY
          (fun B hB ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1)
          (fun B hB ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1)
          (Finset.disjoint_left.mpr fun B hB1 hB2 ↦
            h2 ((Finset.mem_filter.mp hB1).2.symm.trans (Finset.mem_filter.mp hB2).2))
      · left
        exact hdisj_unionX
          (fun A hA ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1)
          (fun A hA ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1)
          (Finset.disjoint_left.mpr fun A hA1 hA2 ↦
            h1 ((Finset.mem_filter.mp hA1).2.symm.trans (Finset.mem_filter.mp hA2).2))
    · exact Or.inl (Disjoint.symm (Set.empty_disjoint _))
    · exact Or.inl (Set.empty_disjoint _)
    · exact Or.inl (Set.empty_disjoint _)
  have hpw7 : L7.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 := by
    rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp_of_mem fun {p₁ p₂} _ _ hne ↦ ?_
    split_ifs
    · by_cases h1 : p₁.1 = p₂.1
      · right
        have h2 : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext h1 h)
        exact hdisj_unionY
          (fun B hB ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1)
          (fun B hB ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1)
          (Finset.disjoint_left.mpr fun B hB1 hB2 ↦
            h2 ((Finset.mem_filter.mp hB1).2.symm.trans (Finset.mem_filter.mp hB2).2))
      · left
        exact hdisj_unionX
          (fun A hA ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1)
          (fun A hA ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1)
          (Finset.disjoint_left.mpr fun A hA1 hA2 ↦
            h1 ((Finset.mem_filter.mp hA1).2.symm.trans (Finset.mem_filter.mp hA2).2))
    · exact Or.inl (Disjoint.symm (Set.empty_disjoint _))
    · exact Or.inl (Set.empty_disjoint _)
    · exact Or.inl (Set.empty_disjoint _)
  have hpwL : L.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 := by
    have h67 : (L6 ++ L7).Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 :=
      hdisj_append hpw6 hpw7 fun R₁ h₁ R₂ h₂ ↦
        Or.inl (hdisj_X_regions.2.2.2.mono (hR6_sub R₁ h₁).1 (hR7_sub R₂ h₂).1)
    have h567 : (L5 ++ (L6 ++ L7)).Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 :=
      hdisj_append hpw5 h67 fun R₁ h₁ R₂ h₂ ↦ by
        rcases List.mem_append.mp h₂ with h26 | h27
        · exact Or.inl (hdisj_X_regions.2.2.2.symm.mono (hR5_sub R₁ h₁).1 (hR6_sub R₂ h26).1)
        · exact Or.inr (hdisj_Y_regions.2.symm.mono (hR5_sub R₁ h₁).2 (hR7_sub R₂ h27).2)
    have h4567 : (L4 ++ (L5 ++ (L6 ++ L7))).Pairwise
        fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 :=
      hdisj_append hpw4 h567 fun R₁ h₁ R₂ h₂ ↦ by
        rcases List.mem_append.mp h₂ with h25 | h267
        · exact Or.inr (hdisj_Y_regions.1.mono (hR4_sub R₁ h₁).2 ((hR5_sub R₂ h25).2.trans hsub_Y1))
        · rcases List.mem_append.mp h267 with h26 | h27
          · exact Or.inr (hdisj_Y_regions.1.mono (hR4_sub R₁ h₁).2
              ((hR6_sub R₂ h26).2.trans hsub_Y1))
          · exact Or.inr (hdisj_Y_regions.1.mono (hR4_sub R₁ h₁).2
              ((hR7_sub R₂ h27).2.trans hsub_Y0))
    have h34567 : (L3 ++ (L4 ++ (L5 ++ (L6 ++ L7)))).Pairwise
        fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 :=
      hdisj_append hpw3 h4567 fun R₁ h₁ R₂ h₂ ↦ by
        rcases List.mem_append.mp h₂ with h24 | h2567
        · exact Or.inl (hdisj_X_regions.2.2.1.mono (hR3_sub R₁ h₁).1 (hR4_sub R₂ h24).1)
        · rcases List.mem_append.mp h2567 with h25 | h267
          · exact Or.inl (hdisj_X_regions.2.2.1.mono (hR3_sub R₁ h₁).1
              ((hR5_sub R₂ h25).1.trans hsub_X1))
          · rcases List.mem_append.mp h267 with h26 | h27
            · exact Or.inl (hdisj_X_regions.2.2.1.mono (hR3_sub R₁ h₁).1
                ((hR6_sub R₂ h26).1.trans hsub_X0))
            · exact Or.inl (hdisj_X_regions.2.2.1.mono (hR3_sub R₁ h₁).1
                ((hR7_sub R₂ h27).1.trans hsub_X1))
    have h234567 : (L2 ++ (L3 ++ (L4 ++ (L5 ++ (L6 ++ L7))))).Pairwise
        fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 :=
      hdisj_append hpw2 h34567 fun R₁ h₁ R₂ h₂ ↦ by
        rcases List.mem_append.mp h₂ with h23 | h24567
        · exact Or.inr (hdisj_Y_regions.1.mono (hR2_sub R₁ h₁).2 (hR3_sub R₂ h23).2)
        · rcases List.mem_append.mp h24567 with h24 | h2567
          · exact Or.inl (hdisj_X_regions.2.2.1.mono (hR2_sub R₁ h₁).1 (hR4_sub R₂ h24).1)
          · rcases List.mem_append.mp h2567 with h25 | h267
            · exact Or.inl (hdisj_X_regions.2.2.1.mono (hR2_sub R₁ h₁).1
                ((hR5_sub R₂ h25).1.trans hsub_X1))
            · rcases List.mem_append.mp h267 with h26 | h27
              · exact Or.inl (hdisj_X_regions.2.2.1.mono (hR2_sub R₁ h₁).1
                  ((hR6_sub R₂ h26).1.trans hsub_X0))
              · exact Or.inl (hdisj_X_regions.2.2.1.mono (hR2_sub R₁ h₁).1
                  ((hR7_sub R₂ h27).1.trans hsub_X1))
    have h1all : (L1 ++ (L2 ++ (L3 ++ (L4 ++ (L5 ++ (L6 ++ L7)))))).Pairwise
        fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2 :=
      hdisj_append hpw1 h234567 fun R₁ h₁ R₂ h₂ ↦ by
        rcases List.mem_append.mp h₂ with h22 | h234567'
        · exact Or.inl (hdisj_X_regions.1.mono (hR1_sub R₁ h₁) (hR2_sub R₂ h22).1)
        · rcases List.mem_append.mp h234567' with h23 | h24567'
          · exact Or.inl (hdisj_X_regions.1.mono (hR1_sub R₁ h₁) (hR3_sub R₂ h23).1)
          · rcases List.mem_append.mp h24567' with h24 | h2567'
            · exact Or.inl (hdisj_X_regions.2.1.mono (hR1_sub R₁ h₁) (hR4_sub R₂ h24).1)
            · rcases List.mem_append.mp h2567' with h25 | h267'
              · exact Or.inl (hdisj_X_regions.2.1.mono (hR1_sub R₁ h₁)
                  ((hR5_sub R₂ h25).1.trans hsub_X1))
              · rcases List.mem_append.mp h267' with h26 | h27
                · exact Or.inl (hdisj_X_regions.2.1.mono (hR1_sub R₁ h₁)
                    ((hR6_sub R₂ h26).1.trans hsub_X0))
                · exact Or.inl (hdisj_X_regions.2.1.mono (hR1_sub R₁ h₁)
                    ((hR7_sub R₂ h27).1.trans hsub_X1))
    simpa only [L, List.append_assoc] using h1all
  -- Define `G'` via `L` and obtain `IsBipartiteQFlip (flipDecompositionQBound k d) G G'`.
  let G' : ColoredBipartiteGraph X Y :=
    ⟨{p | G.Adj p.1 p.2 ↔ ¬∃ R ∈ L, p.1 ∈ R.1 ∧ p.2 ∈ R.2}⟩
  have hqflip : IsBipartiteQFlip (flipDecompositionQBound k d) G G' :=
    (isBipartiteQFlip_of_pairwise_disjoint_list G L hpwL G' fun _ _ ↦ Iff.rfl).mono hL_len
  let H := G'.quotientGraph F.DX F.DY
  -- Characterize `∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2` on each region!
  have hflip_iff_mem : ∀ {A : Finset X} (hA : A ∈ F.DX) {B : Finset Y} (hB : B ∈ F.DY)
      {x : X} (hx : x ∈ A) {y : Y} (hy : y ∈ B),
      (∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2) ↔
        (A ∈ DX_top_pure ∧ G.IsOnePure (A : Set X) (B : Set Y)) ∨
        (A ∈ DX_top_act ∧ G.IsOnePure (A : Set X) (B : Set Y)) ∨
        (A ∈ DX_body ∧ B ∈ DY_top ∧ G.IsOnePure (A : Set X) (B : Set Y)) ∨
        (A ∈ DX_1 ∧ B ∈ DY_1) ∨
        (∃ tA tB, F.birthX A = some (tA, false) ∧ F.birthY B = some (tB, true) ∧ tA.1 < tB.1) ∨
        (∃ tA tB, F.birthX A = some (tA, true) ∧ F.birthY B = some (tB, false) ∧ tB.1 < tA.1) := by
    intro A hA B hB x hx y hy
    have huniqX : ∀ {A' : Finset X}, A' ∈ F.DX → x ∈ A' → A' = A := fun {A'} hA' hx' ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (F.convex.1.2.1 hA' hA hne) hx' hx
    have huniqY : ∀ {B' : Finset Y}, B' ∈ F.DY → y ∈ B' → B' = B := fun {B'} hB' hy' ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (F.convex.2.1.2.1 hB' hB hne) hy' hy
    have hB_t0 : ∃ B₀ ∈ (S.div t₀).2, B ⊆ B₀ := by
      obtain ⟨hle0, hB_in_f, _, _⟩ := F.freezeY_spec B hB
      obtain ⟨B₀, ⟨hB₀, hsub⟩, _⟩ := S.exists_unique_superset_right hle0 hB_in_f
      exact ⟨B₀, hB₀, hsub⟩
    constructor
    · rintro ⟨R, hRL, hxR, hyR⟩
      simp only [L, List.mem_append] at hRL
      rcases hRL with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp h1
        obtain ⟨A', hA', hxA'⟩ := hxR
        obtain ⟨hA'p, hA'1⟩ := Finset.mem_filter.mp hA'
        have hEqA : A' = A := huniqX (Finset.mem_filter.mp (Finset.mem_filter.mp hA'p).1).1 hxA'
        subst hEqA
        obtain ⟨B₁, hB₁, hBB₁⟩ := hB_t0
        have hB0_eq : B₀ = B₁ := by
          by_contra hne
          exact Finset.disjoint_left.mp
            ((S.convex t₀).2.1.2.1 (Finset.mem_toList.mp hB₀) hB₁ hne) hyR (hBB₁ hy)
        subst hB0_eq
        exact Or.inl ⟨hA'p, fun x hx y hy ↦ hA'1 x hx y (hBB₁ hy)⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_toList.mp hp)
        split_ifs at hxR hyR with h1p
        · have hEqA : p.1 = A :=
            huniqX (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1 hxR
          have hEqB : p.2 = B := huniqY (Finset.mem_filter.mp hp2).1 hyR
          exact Or.inr (Or.inl ⟨hEqA ▸ hp1, hEqA ▸ hEqB ▸ h1p⟩)
        · exact False.elim hxR
      · obtain ⟨A', hA', rfl⟩ := List.mem_map.mp h3
        have hA'act : A' ∈ DX_top_act := Finset.mem_toList.mp hA'
        have hEqA : A' = A := huniqX (Finset.mem_filter.mp (Finset.mem_filter.mp hA'act).1).1 hxR
        subst hEqA
        obtain ⟨B', hB', hyB'⟩ := hyR
        obtain ⟨hB'b, h1p⟩ := Finset.mem_filter.mp hB'
        have hEqB : B' = B := huniqY (Finset.mem_filter.mp hB'b).1 hyB'
        subst hEqB
        exact Or.inr (Or.inl ⟨hA'act, h1p⟩)
      · obtain ⟨B', hB', rfl⟩ := List.mem_map.mp h4
        have hB'top : B' ∈ DY_top := Finset.mem_toList.mp hB'
        have hEqB : B' = B := huniqY (Finset.mem_filter.mp hB'top).1 hyR
        subst hEqB
        obtain ⟨A', hA', hxA'⟩ := hxR
        obtain ⟨hA'b, h1p⟩ := Finset.mem_filter.mp hA'
        have hEqA : A' = A := huniqX (Finset.mem_filter.mp hA'b).1 hxA'
        subst hEqA
        exact Or.inr (Or.inr (Or.inl ⟨hA'b, hB'top, h1p⟩))
      · simp only [L5, List.mem_singleton] at h5; subst h5
        obtain ⟨A', hA', hxA'⟩ := hxR
        obtain ⟨B', hB', hyB'⟩ := hyR
        have hEqA : A' = A := huniqX (Finset.mem_filter.mp hA').1 hxA'
        have hEqB : B' = B := huniqY (Finset.mem_filter.mp hB').1 hyB'
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hEqA ▸ hA', hEqB ▸ hB'⟩)))
      · obtain ⟨ij, _, rfl⟩ := List.mem_map.mp h6
        split_ifs at hxR hyR with hij
        · obtain ⟨A', hA', hxA'⟩ := hxR
          obtain ⟨B', hB', hyB'⟩ := hyR
          obtain ⟨hA'0, hrA'⟩ := Finset.mem_filter.mp hA'
          obtain ⟨hB'1, hrB'⟩ := Finset.mem_filter.mp hB'
          have hEqA : A' = A := huniqX (Finset.mem_filter.mp hA'0).1 hxA'
          have hEqB : B' = B := huniqY (Finset.mem_filter.mp hB'1).1 hyB'
          rcases hEqA with rfl; rcases hEqB with rfl
          obtain ⟨_, tA, hbA⟩ := Finset.mem_filter.mp hA'0
          obtain ⟨_, tB, hbB⟩ := Finset.mem_filter.mp hB'1
          have hlt := (hr01 A' hA B' hB tA tB hbA hbB).mpr (by rw [hrA', hrB']; exact hij)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tA, tB, hbA, hbB, hlt⟩))))
        · exact False.elim hxR
      · obtain ⟨ij, _, rfl⟩ := List.mem_map.mp h7
        split_ifs at hxR hyR with hij
        · obtain ⟨A', hA', hxA'⟩ := hxR
          obtain ⟨B', hB', hyB'⟩ := hyR
          obtain ⟨hA'1, hrA'⟩ := Finset.mem_filter.mp hA'
          obtain ⟨hB'0, hrB'⟩ := Finset.mem_filter.mp hB'
          have hEqA : A' = A := huniqX (Finset.mem_filter.mp hA'1).1 hxA'
          have hEqB : B' = B := huniqY (Finset.mem_filter.mp hB'0).1 hyB'
          rcases hEqA with rfl; rcases hEqB with rfl
          obtain ⟨_, tA, hbA⟩ := Finset.mem_filter.mp hA'1
          obtain ⟨_, tB, hbB⟩ := Finset.mem_filter.mp hB'0
          have hnotlt : ¬(tA.1 < tB.1) := fun hlt ↦ by
            have := (hr10 A' hA B' hB tA tB hbA hbB).mp hlt
            rw [hrA', hrB'] at this; omega
          have hne_t : tA.1 ≠ tB.1 := fun h ↦
            F.birth_ne A' hA B' hB tA true tB false hbA hbB (Fin.ext h)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨tA, tB, hbA, hbB, by omega⟩))))
        · exact False.elim hxR
    · rintro (⟨hAp, h1p⟩ | ⟨hAa, h1p⟩ | ⟨hAb, hBt, h1p⟩ | ⟨hA1, hB1⟩ |
        ⟨tA, tB, hbA, hbB, hlt⟩ | ⟨tA, tB, hbA, hbB, hlt⟩)
      · obtain ⟨B₀, hB₀, hBB₀⟩ := hB_t0
        have hpure_B₀ := not_not.mp (isMixedBip_iff_not_isPureBip.not.mp
          ((Finset.mem_filter.mp hAp).2 B₀ hB₀))
        have h1B₀ : G.IsOnePure (A : Set X) (B₀ : Set Y) := by
          rcases hpure_B₀ with h0 | h1
          · exact False.elim (h0 x hx y (hBB₀ hy) (h1p x hx y hy))
          · exact h1
        refine ⟨(unionX (DX_top_pure.filter fun A' ↦ G.IsOnePure (A' : Set X) (B₀ : Set Y)),
            (B₀ : Set Y)), ?_, ⟨A, Finset.mem_filter.mpr ⟨hAp, h1B₀⟩, hx⟩, hBB₀ hy⟩
        simp only [L, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (List.mem_map.mpr ⟨B₀, Finset.mem_toList.mpr hB₀, rfl⟩))))))
      · cases hby : F.birthY B with
        | none =>
          have hBt : B ∈ DY_top := Finset.mem_filter.mpr ⟨hB, hby⟩
          refine ⟨((A : Set X), (B : Set Y)), ?_, hx, hy⟩
          simp only [L, List.mem_append]
          refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
          exact List.mem_map.mpr ⟨(A, B), Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨hAa, hBt⟩),
            by simp [h1p]⟩
        | some p =>
          have hBb : B ∈ DY_body := Finset.mem_filter.mpr ⟨hB, by simp [hby]⟩
          refine ⟨((A : Set X), unionY (DY_body.filter fun B' ↦
            G.IsOnePure (A : Set X) (B' : Set Y))), ?_, hx,
            ⟨B, Finset.mem_filter.mpr ⟨hBb, h1p⟩, hy⟩⟩
          simp only [L, List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (List.mem_map.mpr ⟨A, Finset.mem_toList.mpr hAa, rfl⟩)))))
      · refine ⟨(unionX (DX_body.filter fun A' ↦ G.IsOnePure (A' : Set X) (B : Set Y)),
            (B : Set Y)), ?_, ⟨A, Finset.mem_filter.mpr ⟨hAb, h1p⟩, hx⟩, hy⟩
        simp only [L, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr
          (List.mem_map.mpr ⟨B, Finset.mem_toList.mpr hBt, rfl⟩))))
      · refine ⟨(unionX DX_1, unionY DY_1), ?_, ⟨A, hA1, hx⟩, ⟨B, hB1, hy⟩⟩
        simp only [L, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (by simp [L5])))
      · have hA0 : A ∈ DX_0 := Finset.mem_filter.mpr ⟨hA, tA, hbA⟩
        have hB1 : B ∈ DY_1 := Finset.mem_filter.mpr ⟨hB, tB, hbB⟩
        have hrlt : (rA0 A).1 < (rB1 B).1 := (hr01 A hA B hB tA tB hbA hbB).mp hlt
        refine ⟨(unionX (DX_0.filter fun A' ↦ rA0 A' = rA0 A),
            unionY (DY_1.filter fun B' ↦ rB1 B' = rB1 B)), ?_,
            ⟨A, Finset.mem_filter.mpr ⟨hA0, rfl⟩, hx⟩,
            ⟨B, Finset.mem_filter.mpr ⟨hB1, rfl⟩, hy⟩⟩
        simp only [L, List.mem_append]
        refine Or.inl (Or.inr (List.mem_map.mpr ⟨(rA0 A, rB1 B),
          Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩),
          by simp [hrlt]⟩))
      · have hA1 : A ∈ DX_1 := Finset.mem_filter.mpr ⟨hA, tA, hbA⟩
        have hB0 : B ∈ DY_0 := Finset.mem_filter.mpr ⟨hB, tB, hbB⟩
        have hrle : (rB0 B).1 ≤ (rA1 A).1 := by
          by_contra hgt
          have hlt' := (hr10 A hA B hB tA tB hbA hbB).mpr (by omega)
          omega
        refine ⟨(unionX (DX_1.filter fun A' ↦ rA1 A' = rA1 A),
            unionY (DY_0.filter fun B' ↦ rB0 B' = rB0 B)), ?_,
            ⟨A, Finset.mem_filter.mpr ⟨hA1, rfl⟩, hx⟩,
            ⟨B, Finset.mem_filter.mpr ⟨hB0, rfl⟩, hy⟩⟩
        simp only [L, List.mem_append]
        refine Or.inr (List.mem_map.mpr ⟨(rA1 A, rB0 B),
          Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩),
          by simp [hrle]⟩)
  -- Quotient edge consequences!
  have hpure_isolated : ∀ (A : F.DX) (B : F.DY), A.1 ∈ DX_top_pure → ¬H.Adj A B := by
    intro A B hAp ⟨x, hx, y, hy, hadj'⟩
    obtain ⟨hle0, hBf, _, _⟩ := F.freezeY_spec B.1 B.2
    obtain ⟨B₀, ⟨hB₀, hBB₀⟩, _⟩ := S.exists_unique_superset_right hle0 hBf
    have hpure := not_not.mp (isMixedBip_iff_not_isPureBip.not.mp
      ((Finset.mem_filter.mp hAp).2 B₀ hB₀))
    have hfl := hflip_iff_mem A.2 B.2 hx hy
    change G.Adj x y ↔ ¬∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2 at hadj'
    rcases hpure with h0 | h1
    · have hnot1 : ¬G.IsOnePure (A.1 : Set X) (B.1 : Set Y) := fun h1' ↦
        h0 x hx y (hBB₀ hy) (h1' x hx y hy)
      have hnot_fl : ¬∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2 := by
        rw [hfl]
        have hbn := (Finset.mem_filter.mp (Finset.mem_filter.mp hAp).1).2
        rintro (⟨_, h1'⟩ | ⟨_, h1'⟩ | ⟨hAb, _, _⟩ | ⟨hA1, _⟩ |
          ⟨tA, _, hbA, _, _⟩ | ⟨tA, _, hbA, _, _⟩)
        · exact hnot1 h1'
        · exact hnot1 h1'
        · exact absurd (Finset.mem_filter.mp hAb).2 (by simp [hbn])
        · obtain ⟨_, t, hb⟩ := Finset.mem_filter.mp hA1; rw [hbn] at hb; cases hb
        · rw [hbn] at hbA; cases hbA
        · rw [hbn] at hbA; cases hbA
      exact h0 x hx y (hBB₀ hy) (hadj'.mpr hnot_fl)
    · have h1B : G.IsOnePure (A.1 : Set X) (B.1 : Set Y) :=
        fun x hx y hy ↦ h1 x hx y (hBB₀ hy)
      exact (hadj'.mp (h1B x hx y hy)) (hfl.mpr (Or.inl ⟨hAp, h1B⟩))
  have hact_mixed : ∀ (A : F.DX) (B : F.DY), A.1 ∈ DX_top_act → H.Adj A B →
      G.IsMixedBip (A.1 : Set X) (B.1 : Set Y) := by
    intro A B hAa ⟨x, hx, y, hy, hadj'⟩
    have hfl := hflip_iff_mem A.2 B.2 hx hy
    change G.Adj x y ↔ ¬∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2 at hadj'
    rw [isMixedBip_iff_not_isPureBip]
    rintro (h0 | h1)
    · have hnot1 : ¬G.IsOnePure (A.1 : Set X) (B.1 : Set Y) :=
        fun h1' ↦ h0 x hx y hy (h1' x hx y hy)
      have hbn := (Finset.mem_filter.mp (Finset.mem_filter.mp hAa).1).2
      have hnot_fl : ¬∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2 := by
        rw [hfl]
        rintro (⟨_, h1'⟩ | ⟨_, h1'⟩ | ⟨hAb, _, _⟩ | ⟨hA1, _⟩ |
          ⟨tA, _, hbA, _, _⟩ | ⟨tA, _, hbA, _, _⟩)
        · exact hnot1 h1'
        · exact hnot1 h1'
        · exact absurd (Finset.mem_filter.mp hAb).2 (by simp [hbn])
        · obtain ⟨_, t, hb⟩ := Finset.mem_filter.mp hA1; rw [hbn] at hb; cases hb
        · rw [hbn] at hbA; cases hbA
        · rw [hbn] at hbA; cases hbA
      exact h0 x hx y hy (hadj'.mpr hnot_fl)
    · exact (hadj'.mp (h1 x hx y hy)) (hfl.mpr (Or.inr (Or.inl ⟨hAa, h1⟩)))
  have htopY_mixed : ∀ (A : F.DX) (B : F.DY), A.1 ∈ DX_body → B.1 ∈ DY_top → H.Adj A B →
      G.IsMixedBip (A.1 : Set X) (B.1 : Set Y) := by
    intro A B hAb hBt ⟨x, hx, y, hy, hadj'⟩
    have hfl := hflip_iff_mem A.2 B.2 hx hy
    change G.Adj x y ↔ ¬∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2 at hadj'
    rw [isMixedBip_iff_not_isPureBip]
    rintro (h0 | h1)
    · have hnot1 : ¬G.IsOnePure (A.1 : Set X) (B.1 : Set Y) :=
        fun h1' ↦ h0 x hx y hy (h1' x hx y hy)
      have hbn := (Finset.mem_filter.mp hBt).2
      have hnot_fl : ¬∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2 := by
        rw [hfl]
        rintro (⟨_, h1'⟩ | ⟨_, h1'⟩ | ⟨_, _, h1'⟩ | ⟨_, hB1⟩ |
          ⟨_, tB, _, hbB, _⟩ | ⟨_, tB, _, hbB, _⟩)
        · exact hnot1 h1'
        · exact hnot1 h1'
        · exact hnot1 h1'
        · obtain ⟨_, t, hb⟩ := Finset.mem_filter.mp hB1; rw [hbn] at hb; cases hb
        · rw [hbn] at hbB; cases hbB
        · rw [hbn] at hbB; cases hbB
      exact h0 x hx y hy (hadj'.mpr hnot_fl)
    · exact (hadj'.mp (h1 x hx y hy)) (hfl.mpr (Or.inr (Or.inr (Or.inl ⟨hAb, hBt, h1⟩))))
  have hbody_adj_not_pure : ∀ (A : F.DX) (B : F.DY) (tA tB : Fin S.len) (cA cB : Bool),
      F.birthX A.1 = some (tA, cA) → F.birthY B.1 = some (tB, cB) → H.Adj A B →
      (tA.1 < tB.1 → ¬G.IsPureCol cB (A.1 : Set X) (B.1 : Set Y)) ∧
      (tB.1 < tA.1 → ¬G.IsPureCol cA (A.1 : Set X) (B.1 : Set Y)) := by
    intro A B tA tB cA cB hbA hbB ⟨x, hx, y, hy, hadj'⟩
    have hfl := hflip_iff_mem A.2 B.2 hx hy
    change G.Adj x y ↔ ¬∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2 at hadj'
    have hnot_topA : A.1 ∉ DX_top_pure ∧ A.1 ∉ DX_top_act := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
        rw [hbA] at this; cases this
      · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
        rw [hbA] at this; cases this
    have hnot_topB : B.1 ∉ DY_top := fun h ↦ by
      have := (Finset.mem_filter.mp h).2; rw [hbB] at this; cases this
    have hfl_body : (∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2) ↔
        (tA.1 < tB.1 ∧ cB = true) ∨ (tB.1 < tA.1 ∧ cA = true) := by
      rw [hfl]
      have hne_t : tA.1 ≠ tB.1 := fun h ↦ F.birth_ne A.1 A.2 B.1 B.2 tA cA tB cB hbA hbB (Fin.ext h)
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨hA1, hB1⟩ |
          ⟨tA', tB', hbA', hbB', hlt⟩ | ⟨tA', tB', hbA', hbB', hlt⟩)
        · exact False.elim (hnot_topA.1 h)
        · exact False.elim (hnot_topA.2 h)
        · exact False.elim (hnot_topB h)
        · obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hA1
          obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hB1
          rw [hbA, Option.some.injEq, Prod.mk.injEq] at h1
          rw [hbB, Option.some.injEq, Prod.mk.injEq] at h2
          rcases lt_or_gt_of_ne hne_t with hlt | hgt
          · exact Or.inl ⟨hlt, h2.2⟩
          · exact Or.inr ⟨hgt, h1.2⟩
        · rw [hbA, Option.some.injEq, Prod.mk.injEq] at hbA'
          rw [hbB, Option.some.injEq, Prod.mk.injEq] at hbB'
          exact Or.inl ⟨hbA'.1 ▸ hbB'.1 ▸ hlt, hbB'.2⟩
        · rw [hbA, Option.some.injEq, Prod.mk.injEq] at hbA'
          rw [hbB, Option.some.injEq, Prod.mk.injEq] at hbB'
          exact Or.inr ⟨hbA'.1 ▸ hbB'.1 ▸ hlt, hbA'.2⟩
      · rintro (⟨hlt, rfl⟩ | ⟨hlt, rfl⟩)
        · cases cA with
          | true =>
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨A.2, tA, hbA⟩,
              Finset.mem_filter.mpr ⟨B.2, tB, hbB⟩⟩)))
          | false =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tA, tB, hbA, hbB, hlt⟩))))
        · cases cB with
          | true =>
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨A.2, tA, hbA⟩,
              Finset.mem_filter.mpr ⟨B.2, tB, hbB⟩⟩)))
          | false =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨tA, tB, hbA, hbB, hlt⟩))))
    constructor
    · intro hlt hp
      cases cB with
      | false =>
        have hnotfl : ¬∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2 := by rw [hfl_body]; simp; omega
        exact hp x hx y hy (hadj'.mpr hnotfl)
      | true =>
        exact (hadj'.mp (hp x hx y hy)) (hfl_body.mpr (Or.inl ⟨hlt, rfl⟩))
    · intro hlt hp
      cases cA with
      | false =>
        have hnotfl : ¬∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2 := by rw [hfl_body]; simp; omega
        exact hp x hx y hy (hadj'.mpr hnotfl)
      | true =>
        exact (hadj'.mp (hp x hx y hy)) (hfl_body.mpr (Or.inr ⟨hlt, rfl⟩))
  refine ⟨{
    G' := G'
    qflip := hqflip
    dXTopPure := DX_top_pure
    dXTopAct := DX_top_act
    dXBody := DX_body
    dYTop := DY_top
    dYBody := DY_body
    mem_DX_top_pure := fun A ↦ by simp [DX_top_pure, DX_top, and_assoc]
    mem_DX_top_act := fun A ↦ by simp [DX_top_act, DX_top, and_assoc]
    mem_DX_body := fun A ↦ by simp [DX_body]
    mem_DY_top := fun B ↦ by simp [DY_top]
    mem_DY_body := fun B ↦ by simp [DY_body]
    DY_top_card_le := hDY_top_card
    DX_act_card_le := hDX_act_card
    pure_isolated := hpure_isolated
    act_mixed := hact_mixed
    topY_mixed := htopY_mixed
    body_adj_not_pure := hbody_adj_not_pure
  }⟩

end FlipQuotient

end PaperLib.SimpleGraph.ColoredBipartiteGraph
