module

public import PaperLib.Combinatorics.SimpleGraph.S123FreeModule
import PaperLib.Combinatorics.SimpleGraph.P7FreeDecomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Exclusion of $P_7$-Free $S_{1,2,3}$-Free Bipartite-Prime Graphs

This module proves under standard Lean axioms that no finite bipartite-prime colored bipartite
graph with nonempty parts can simultaneously avoid $P_7$ (`bipartitePath7`) and $S_{1,2,3}$
(`subdividedClawS123`), combining the Lozin--Zamaraev $k$-chain decomposition with the
no-proper-$2K_2$-module theorem.

## Main results

* `PaperLib.SimpleGraph.not_isBipPrime_of_p7_free_s123_free`: no finite bipartite-prime colored
  bipartite graph with nonempty parts is simultaneously $P_7$-free and $S_{1,2,3}$-free.

## References

* V. V. Lozin, "Bipartite Graphs Without a Skew Star", *Discrete Math.* **257**:1 (2002), 83–100,
  `doi:10.1016/S0012-365X(02)00399-0`.
* V. V. Lozin and V. Zamaraev, "The Structure and the Number of $P_7$-Free Bipartite Graphs",
  *European J. Combin.* **65** (2017), 143–153, `doi:10.1016/j.ejc.2017.05.008`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

/-! ### 4. Exclusion of $P_7$-Free $S_{1,2,3}$-Free Bipartite-Prime Graphs -/

private lemma not_hasSideChainDecomposition_of_prime {X Y : Type*} [Finite X] [Finite Y]
    {G : ColoredBipartiteGraph X Y}
    (hfreeP7 : ¬HasInducedBipartiteSubgraph bipartitePath7 G)
    (hfreeS : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    (hprime : G.IsBipPrime) {k : ℕ} (hk : 2 ≤ k) (hdec : G.HasSideChainDecomposition k) :
    False := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  obtain ⟨A, C, B, D, hcovX, hdisjA, hdisjC, hdisjAC, hcovY, hdisjB, hdisjD, hdisjBD,
    hne, hneL, hb2B, hb2D, hb3, hb4lt, hb4gt, hb5gt, hb5le⟩ := hdec
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  obtain ⟨hA0ne, hB0ne, hC0ne, hD0ne⟩ := hne i0 (by dsimp [i0]; omega)
  have hXne : Nonempty X := ⟨hA0ne.some⟩
  have hYne : Nonempty Y := ⟨hB0ne.some⟩
  have hH0card : 2 ≤ (A i0).ncard + (B i0).ncard := by
    have h1 : 1 ≤ (A i0).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hA0ne
    have h2 : 1 ≤ (B i0).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hB0ne
    omega
  -- Case 1: `k ≥ 3`
  by_cases hk3 : 3 ≤ k
  · let i2 : Fin k := ⟨2, by omega⟩
    obtain ⟨hA1ne, hB1ne, hC1ne, hD1ne⟩ := hne i1 (by dsimp [i1]; omega)
    -- Every `a2 ∈ A i2` is complete to `B i1`
    have hA2_B1 : ∀ a2 ∈ A i2, ∀ b1 ∈ B i1, G.Adj a2 b1 := by
      intro a2 ha2 b1 hb1
      by_contra hna2b1
      obtain ⟨a1, ha1, ha1b1⟩ := hb2B i1 b1 hb1
      obtain ⟨b0, hb0, hna1b0⟩ := (hb3 i1 i0 (by dsimp [i0, i1]) (by dsimp [i1]; omega)).1 a1 ha1
      obtain ⟨a0, ha0, ha0b0⟩ := hb2B i0 b0 hb0
      obtain ⟨d0, hd0⟩ := hD0ne
      obtain ⟨d1, hd1⟩ := hD1ne
      exact hfreeS (hasS123_left (x0 := a2) (x1 := a0) (x2 := a1)
        (y0 := d1) (y1 := b0) (y2 := d0) (y3 := b1)
        ((hb5gt i2 i1 (by change 1 < 2; omega)).1 a2 ha2 d1 hd1)
        ((hb4gt i2 i0 (by change 0 + 1 < 2; omega)).1 a2 ha2 b0 hb0)
        ((hb5gt i2 i0 (by change 0 < 2; omega)).1 a2 ha2 d0 hd0)
        hna2b1
        ((hb5le i0 i1 (by change 0 ≤ 1; omega)).1 a0 ha0 d1 hd1)
        ha0b0
        ((hb5le i0 i0 le_rfl).1 a0 ha0 d0 hd0)
        ((hb4lt i0 i1 (by change 0 < 1; omega)).1 a0 ha0 b1 hb1)
        ((hb5le i1 i1 le_rfl).1 a1 ha1 d1 hd1)
        hna1b0
        ((hb5gt i1 i0 (by change 0 < 1; omega)).1 a1 ha1 d0 hd0)
        ha1b1)
    have hC2_D1 : ∀ c2 ∈ C i2, ∀ d1 ∈ D i1, G.Adj c2 d1 := by
      intro c2 hc2 d1 hd1
      by_contra hnc2d1
      obtain ⟨c1, hc1, hc1d1⟩ := hb2D i1 d1 hd1
      obtain ⟨d0, hd0, hnc1d0⟩ := (hb3 i1 i0 (by dsimp [i0, i1]) (by dsimp [i1]; omega)).2 c1 hc1
      obtain ⟨c0, hc0, hc0d0⟩ := hb2D i0 d0 hd0
      obtain ⟨b0, hb0⟩ := hB0ne
      obtain ⟨b1, hb1⟩ := hB1ne
      exact hfreeS (hasS123_left (x0 := c2) (x1 := c0) (x2 := c1)
        (y0 := b1) (y1 := d0) (y2 := b0) (y3 := d1)
        ((hb5gt i2 i1 (by change 1 < 2; omega)).2 c2 hc2 b1 hb1)
        ((hb4gt i2 i0 (by change 0 + 1 < 2; omega)).2 c2 hc2 d0 hd0)
        ((hb5gt i2 i0 (by change 0 < 2; omega)).2 c2 hc2 b0 hb0)
        hnc2d1
        ((hb5le i0 i1 (by change 0 ≤ 1; omega)).2 c0 hc0 b1 hb1)
        hc0d0
        ((hb5le i0 i0 le_rfl).2 c0 hc0 b0 hb0)
        ((hb4lt i0 i1 (by change 0 < 1; omega)).2 c0 hc0 d1 hd1)
        ((hb5le i1 i1 le_rfl).2 c1 hc1 b1 hb1)
        hnc1d0
        ((hb5gt i1 i0 (by change 0 < 1; omega)).2 c1 hc1 b0 hb0)
        hc1d1)
    by_cases hk4 : 4 ≤ k
    · obtain ⟨hA2ne, _, _, _⟩ := hne i2 (by dsimp [i2]; omega)
      obtain ⟨a2, ha2⟩ := hA2ne
      obtain ⟨b1, hb1, hnab⟩ := (hb3 i2 i1 (by dsimp [i1, i2]) (by dsimp [i2]; omega)).1 a2 ha2
      exact hnab (hA2_B1 a2 ha2 b1 hb1)
    · have hk_eq : k = 3 := by omega
      -- `X₁ = A i2 ∪ C i2`, `Y₁ = B i2 ∪ D i2` gives a 1-join or isolated vertex
      let X₁ : Set X := A i2 ∪ C i2
      let Y₁ : Set Y := B i2 ∪ D i2
      have hfin : ∀ j : Fin k, j = i0 ∨ j = i1 ∨ j = i2 := fun j ↦ by
        have := j.2
        by_cases h0 : j.1 = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases h1 : j.1 = 1
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (Fin.ext (by dsimp [i2]; omega)))
      have heq0 := eq_empty_of_oneJoin_half hprime (X₁ := X₁) (Y₁ := Y₁) (by
          have h1 : 1 ≤ X₁ᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨hA0ne.some, by
            rintro (h | h)
            · exact Set.disjoint_left.mp (hdisjA (show i0 ≠ i2 by intro he; simp [i0, i2] at he))
                hA0ne.some_mem h
            · exact Set.disjoint_left.mp (hdisjAC i0 i2) hA0ne.some_mem h⟩
          have h2 : 1 ≤ Y₁ᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨hB0ne.some, by
            rintro (h | h)
            · exact Set.disjoint_left.mp (hdisjB (show i0 ≠ i2 by intro he; simp [i0, i2] at he))
                hB0ne.some_mem h
            · exact Set.disjoint_left.mp (hdisjBD i0 i2) hB0ne.some_mem h⟩
          omega)
        (fun x hx y hy ↦ by
          rcases hcovY y with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases hfin j with rfl | rfl | rfl
          · rcases hx with hxA | hxC
            · exact (hb4gt i2 i0 (by change 0 + 1 < 2; omega)).1 x hxA y hj
            · exact (hb5gt i2 i0 (by change 0 < 2; omega)).2 x hxC y hj
          · rcases hx with hxA | hxC
            · exact hA2_B1 x hxA y hj
            · exact (hb5gt i2 i1 (by change 1 < 2; omega)).2 x hxC y hj
          · exact (hy (Or.inl hj)).elim
          · rcases hx with hxA | hxC
            · exact (hb5gt i2 i0 (by change 0 < 2; omega)).1 x hxA y hj
            · exact (hb4gt i2 i0 (by change 0 + 1 < 2; omega)).2 x hxC y hj
          · rcases hx with hxA | hxC
            · exact (hb5gt i2 i1 (by change 1 < 2; omega)).1 x hxA y hj
            · exact hC2_D1 x hxC y hj
          · exact (hy (Or.inr hj)).elim)
        (fun x hx y hy ↦ by
          rcases hcovX x with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases hfin j with rfl | rfl | rfl
          · rcases hy with hyB | hyD
            · exact (hb4lt i0 i2 (by change 0 < 2; omega)).1 x hj y hyB
            · exact (hb5le i0 i2 (by change 0 ≤ 2; omega)).1 x hj y hyD
          · rcases hy with hyB | hyD
            · exact (hb4lt i1 i2 (by change 1 < 2; omega)).1 x hj y hyB
            · exact (hb5le i1 i2 (by change 1 ≤ 2; omega)).1 x hj y hyD
          · exact (hx (Or.inl hj)).elim
          · rcases hy with hyB | hyD
            · exact (hb5le i0 i2 (by change 0 ≤ 2; omega)).2 x hj y hyB
            · exact (hb4lt i0 i2 (by change 0 < 2; omega)).2 x hj y hyD
          · rcases hy with hyB | hyD
            · exact (hb5le i1 i2 (by change 1 ≤ 2; omega)).2 x hj y hyB
            · exact (hb4lt i1 i2 (by change 1 < 2; omega)).2 x hj y hyD
          · exact (hx (Or.inr hj)).elim)
      rcases hneL i2 (by dsimp [i2]; omega) with ⟨x, hx⟩ | ⟨y, hy⟩ | ⟨x, hx⟩ | ⟨y, hy⟩
      · have : x ∈ X₁ := Or.inl hx; rw [heq0.1] at this; exact this
      · have : y ∈ Y₁ := Or.inl hy; rw [heq0.2] at this; exact this
      · have : x ∈ X₁ := Or.inr hx; rw [heq0.1] at this; exact this
      · have : y ∈ Y₁ := Or.inr hy; rw [heq0.2] at this; exact this
  · -- Case 2: `k = 2`
    have hk_eq : k = 2 := by omega
    have hfin : ∀ j : Fin k, j = i0 ∨ j = i1 := fun j ↦ by
      have := j.2
      by_cases h0 : j.1 = 0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (by dsimp [i1]; omega))
    have h01lt : i0 < i1 := by change 0 < 1; omega
    -- Helper: kill `B i1 ≠ ∅` (symmetry covers `D i1 ≠ ∅`)
    have hkill_B1 : ∀ (A0 C0 A1 C1 : Set X) (B0 D0 B1 D1 : Set Y),
        A0.Nonempty → B0.Nonempty → C0.Nonempty → D0.Nonempty → B1.Nonempty →
        (∀ x, x ∈ A0 ∨ x ∈ C0 ∨ x ∈ A1 ∨ x ∈ C1) →
        (∀ y, y ∈ B0 ∨ y ∈ D0 ∨ y ∈ B1 ∨ y ∈ D1) →
        Disjoint A0 C0 → Disjoint A0 A1 → Disjoint A0 C1 → Disjoint C0 A1 → Disjoint C0 C1 →
        Disjoint A1 C1 → Disjoint B0 D0 → Disjoint B0 B1 → Disjoint B0 D1 → Disjoint D0 B1 →
        Disjoint D0 D1 → Disjoint B1 D1 →
        (∀ y ∈ B0, ∃ x ∈ A0, G.Adj x y) → (∀ y ∈ D0, ∃ x ∈ C0, G.Adj x y) →
        (∀ y ∈ B1, ∃ x ∈ A1, G.Adj x y) → (∀ y ∈ D1, ∃ x ∈ C1, G.Adj x y) →
        (∀ x ∈ A0, ∀ y ∈ D0 ∪ B1 ∪ D1, ¬G.Adj x y) →
        (∀ x ∈ C0, ∀ y ∈ B0 ∪ B1 ∪ D1, ¬G.Adj x y) →
        (∀ x ∈ A1, ∀ y ∈ D0, G.Adj x y) → (∀ x ∈ A1, ∀ y ∈ D1, ¬G.Adj x y) →
        (∀ x ∈ C1, ∀ y ∈ B0, G.Adj x y) → (∀ x ∈ C1, ∀ y ∈ B1, ¬G.Adj x y) →
        False := by
      intro A0 C0 A1 C1 B0 D0 B1 D1 hA0 hB0 hC0 hD0 hB1 hX hY
        hdAC0 hdAA1 hdAC1 hdCA1 hdCC1 hdAC11 hdBD0 hdBB1 hdBD1 hdDB1 hdDD1 hdBD11
        h2B0 h2D0 h2B1 h2D1 hA0n hC0n hA1D0 hA1D1 hC1B0 hC1B1
      let A1p : Set X := {a ∈ A1 | ∃ b ∈ B1, G.Adj a b}
      have hA1p_ne : A1p.Nonempty := by
        obtain ⟨b1, hb1⟩ := hB1; obtain ⟨a1, ha1, h⟩ := h2B1 b1 hb1; exact ⟨a1, ha1, b1, hb1, h⟩
      -- Subcase (i): `D1.Nonempty`
      by_cases hD1 : D1.Nonempty
      · let C1p : Set X := {c ∈ C1 | ∃ d ∈ D1, G.Adj c d}
        have hC1p_ne : C1p.Nonempty := by
          obtain ⟨d1, hd1⟩ := hD1; obtain ⟨c1, hc1, h⟩ := h2D1 d1 hd1; exact ⟨c1, hc1, d1, hd1, h⟩
        -- If some `a1 ∈ A1p` misses `b0 ∈ B0`, then `C1 × D0` is empty
        have hA1p_B0_or : (∀ a ∈ A1p, ∀ b ∈ B0, G.Adj a b) ∨ (∀ c ∈ C1, ∀ d ∈ D0, ¬G.Adj c d) := by
          by_cases hall : ∀ a ∈ A1p, ∀ b ∈ B0, G.Adj a b
          · exact Or.inl hall
          · right; push Not at hall; obtain ⟨a1, ⟨ha1, b1, hb1, ha1b1⟩, b0, hb0, hna1b0⟩ := hall
            intro c1 hc1 d0 hd0 hc1d0
            obtain ⟨a0, ha0, ha0b0⟩ := h2B0 b0 hb0
            obtain ⟨c0, hc0, hc0d0⟩ := h2D0 d0 hd0
            exact hfreeS (hasS123_right (y0 := d0) (y1 := b1) (y2 := b0)
              (x0 := c0) (x1 := a1) (x2 := c1) (x3 := a0)
              hc0d0 (hA1D0 a1 ha1 d0 hd0) hc1d0 (hA0n a0 ha0 _ (Or.inl (Or.inl hd0)))
              (hC0n c0 hc0 _ (Or.inl (Or.inr hb1))) ha1b1 (hC1B1 c1 hc1 b1 hb1)
                (hA0n a0 ha0 _ (Or.inl (Or.inr hb1)))
              (hC0n c0 hc0 _ (Or.inl (Or.inl hb0))) hna1b0 (hC1B0 c1 hc1 b0 hb0) ha0b0)
        have hC1p_D0_or : (∀ c ∈ C1p, ∀ d ∈ D0, G.Adj c d) ∨ (∀ a ∈ A1, ∀ b ∈ B0, ¬G.Adj a b) := by
          by_cases hall : ∀ c ∈ C1p, ∀ d ∈ D0, G.Adj c d
          · exact Or.inl hall
          · right; push Not at hall; obtain ⟨c1, ⟨hc1, d1, hd1, hc1d1⟩, d0, hd0, hnc1d0⟩ := hall
            intro a1 ha1 b0 hb0 ha1b0
            obtain ⟨a0, ha0, ha0b0⟩ := h2B0 b0 hb0
            obtain ⟨c0, hc0, hc0d0⟩ := h2D0 d0 hd0
            exact hfreeS (hasS123_right (y0 := b0) (y1 := d1) (y2 := d0)
              (x0 := a0) (x1 := c1) (x2 := a1) (x3 := c0)
              ha0b0 (hC1B0 c1 hc1 b0 hb0) ha1b0 (hC0n c0 hc0 _ (Or.inl (Or.inl hb0)))
              (hA0n a0 ha0 _ (Or.inr hd1)) hc1d1 (hA1D1 a1 ha1 d1 hd1) (hC0n c0 hc0 _ (Or.inr hd1))
              (hA0n a0 ha0 _ (Or.inl (Or.inl hd0))) hnc1d0 (hA1D0 a1 ha1 d0 hd0) hc0d0)
        rcases hA1p_B0_or with hAB | hCD0 <;> rcases hC1p_D0_or with hCD | hAB0
        · -- `A1p ∪ C1p` complete to `B0 ∪ D0`, `B1 ∪ D1` empty to complement → 1-join!
          refine hprime.2.2.2 ⟨A1p ∪ C1p, B1 ∪ D1, ?_, ?_, ?_, ?_⟩
          · have h1 : 1 ≤ (A1p ∪ C1p).ncard :=
              (Set.ncard_pos (Set.toFinite _)).mpr (hA1p_ne.mono Set.subset_union_left)
            have h2 : 1 ≤ (B1 ∪ D1).ncard :=
              (Set.ncard_pos (Set.toFinite _)).mpr (hB1.mono Set.subset_union_left)
            omega
          · have h1 : 1 ≤ (A1p ∪ C1p)ᶜ.ncard :=
              (Set.ncard_pos (Set.toFinite _)).mpr ⟨hA0.some, by
                rintro (h | h)
                · exact Set.disjoint_left.mp hdAA1 hA0.some_mem h.1
                · exact Set.disjoint_left.mp hdAC1 hA0.some_mem h.1⟩
            have h2 : 1 ≤ (B1 ∪ D1)ᶜ.ncard :=
              (Set.ncard_pos (Set.toFinite _)).mpr ⟨hB0.some, by
                rintro (h | h)
                · exact Set.disjoint_left.mp hdBB1 hB0.some_mem h
                · exact Set.disjoint_left.mp hdBD1 hB0.some_mem h⟩
            omega
          · intro x hx y hy
            rcases hY y with hyB0 | hyD0 | hyB1 | hyD1
            · rcases hx with hxA | hxC
              · exact hAB x hxA y hyB0
              · exact hC1B0 x hxC.1 y hyB0
            · rcases hx with hxA | hxC
              · exact hA1D0 x hxA.1 y hyD0
              · exact hCD x hxC y hyD0
            · exact (hy (Or.inl hyB1)).elim
            · exact (hy (Or.inr hyD1)).elim
          · intro x hx y hy hxy
            rcases hX x with hxA0 | hxC0 | hxA1 | hxC1
            · rcases hy with hyB1 | hyD1
              · exact hA0n x hxA0 _ (Or.inl (Or.inr hyB1)) hxy
              · exact hA0n x hxA0 _ (Or.inr hyD1) hxy
            · rcases hy with hyB1 | hyD1
              · exact hC0n x hxC0 _ (Or.inl (Or.inr hyB1)) hxy
              · exact hC0n x hxC0 _ (Or.inr hyD1) hxy
            · rcases hy with hyB1 | hyD1
              · exact hx (Or.inl ⟨hxA1, y, hyB1, hxy⟩)
              · exact hA1D1 x hxA1 y hyD1 hxy
            · rcases hy with hyB1 | hyD1
              · exact hC1B1 x hxC1 y hyB1 hxy
              · exact hx (Or.inr ⟨hxC1, y, hyD1, hxy⟩)
        · obtain ⟨a1, ha1⟩ := hA1p_ne
          exact hAB0 a1 ha1.1 hB0.some hB0.some_mem (hAB a1 ha1 hB0.some hB0.some_mem)
        · obtain ⟨c1, hc1⟩ := hC1p_ne
          exact hCD0 c1 hc1.1 hD0.some hD0.some_mem (hCD c1 hc1 hD0.some hD0.some_mem)
        · -- Both `A1 × B0` and `C1 × D0` empty → `(A0 ∪ C1, B0 ∪ D1)` vs `(C0 ∪ A1, D0 ∪ B1)`!
          refine not_connected_of_split (A := A0 ∪ C1) (B := B0 ∪ D1)
            (Or.inl (hA0.mono Set.subset_union_left))
            (Or.inl ⟨hC0.some, by
              rintro (h | h)
              · exact Set.disjoint_left.mp hdAC0 h hC0.some_mem
              · exact Set.disjoint_left.mp hdCC1 hC0.some_mem h⟩) ?_ ?_ hprime.1
          · rintro x (hxA0 | hxC1) y hy hxy
            · rcases hY y with hyB0 | hyD0 | hyB1 | hyD1
              · exact hy (Or.inl hyB0)
              · exact hA0n x hxA0 _ (Or.inl (Or.inl hyD0)) hxy
              · exact hA0n x hxA0 _ (Or.inl (Or.inr hyB1)) hxy
              · exact hy (Or.inr hyD1)
            · rcases hY y with hyB0 | hyD0 | hyB1 | hyD1
              · exact hy (Or.inl hyB0)
              · exact hCD0 x hxC1 y hyD0 hxy
              · exact hC1B1 x hxC1 y hyB1 hxy
              · exact hy (Or.inr hyD1)
          · rintro x hx y (hyB0 | hyD1) hxy
            · rcases hX x with hxA0 | hxC0 | hxA1 | hxC1
              · exact hx (Or.inl hxA0)
              · exact hC0n x hxC0 _ (Or.inl (Or.inl hyB0)) hxy
              · exact hAB0 x hxA1 y hyB0 hxy
              · exact hx (Or.inr hxC1)
            · rcases hX x with hxA0 | hxC0 | hxA1 | hxC1
              · exact hx (Or.inl hxA0)
              · exact hC0n x hxC0 _ (Or.inr hyD1) hxy
              · exact hA1D1 x hxA1 y hyD1 hxy
              · exact hx (Or.inr hxC1)
      · -- Subcase (ii): `D1 = ∅`
        have hD1e : D1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hD1
        by_cases hallAB : ∀ a ∈ A1p, ∀ b ∈ B0, G.Adj a b
        · -- `(A1p, B1)` is a 1-join!
          refine hprime.2.2.2 ⟨A1p, B1, ?_, ?_, ?_, ?_⟩
          · have h1 : 1 ≤ A1p.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hA1p_ne
            have h2 : 1 ≤ B1.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hB1
            omega
          · have h1 : 1 ≤ A1pᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr
              ⟨hA0.some, fun h ↦ Set.disjoint_left.mp hdAA1 hA0.some_mem h.1⟩
            have h2 : 1 ≤ B1ᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr
              ⟨hB0.some, fun h ↦ Set.disjoint_left.mp hdBB1 hB0.some_mem h⟩
            omega
          · intro a ha y hy
            rcases hY y with hyB0 | hyD0 | hyB1 | hyD1
            · exact hallAB a ha y hyB0
            · exact hA1D0 a ha.1 y hyD0
            · exact (hy hyB1).elim
            · rw [hD1e] at hyD1; exact hyD1.elim
          · intro x hx y hy hxy
            rcases hX x with hxA0 | hxC0 | hxA1 | hxC1
            · exact hA0n x hxA0 _ (Or.inl (Or.inr hy)) hxy
            · exact hC0n x hxC0 _ (Or.inl (Or.inr hy)) hxy
            · exact hx ⟨hxA1, y, hy, hxy⟩
            · exact hC1B1 x hxC1 y hy hxy
        · push Not at hallAB
          obtain ⟨a1_w, ⟨ha1_w, b1_w, hb1_w, ha1b1_w⟩, b0_w, hb0_w, hna1b0_w⟩ := hallAB
          -- First: `C1 × D0` is empty!
          have hC1D0 : ∀ c ∈ C1, ∀ d ∈ D0, ¬G.Adj c d := by
            intro c1 hc1 d0 hd0 hc1d0
            obtain ⟨a0, ha0, ha0b0⟩ := h2B0 b0_w hb0_w
            obtain ⟨c0, hc0, hc0d0⟩ := h2D0 d0 hd0
            exact hfreeS (hasS123_right (y0 := d0) (y1 := b1_w) (y2 := b0_w)
              (x0 := c0) (x1 := a1_w) (x2 := c1) (x3 := a0)
              hc0d0 (hA1D0 a1_w ha1_w d0 hd0) hc1d0 (hA0n a0 ha0 _ (Or.inl (Or.inl hd0)))
              (hC0n c0 hc0 _ (Or.inl (Or.inr hb1_w))) ha1b1_w (hC1B1 c1 hc1 b1_w hb1_w)
                (hA0n a0 ha0 _ (Or.inl (Or.inr hb1_w)))
              (hC0n c0 hc0 _ (Or.inl (Or.inl hb0_w))) hna1b0_w (hC1B0 c1 hc1 b0_w hb0_w) ha0b0)
          -- Every `a ∈ A1p` is complete or empty to each component of `G[A0 ∪ C1, B0]`
          have hA1p_comp : ∀ a ∈ A1p, ∀ {b₁ b₂ : Y} (hb₁ : b₁ ∈ B0) (hb₂ : b₂ ∈ B0),
              (G.induce (A0 ∪ C1) B0).toSimpleGraph.Reachable
                (Sum.inr ⟨b₁, hb₁⟩) (Sum.inr ⟨b₂, hb₂⟩) →
              (G.Adj a b₁ ↔ G.Adj a b₂) := by
            intro a ⟨ha1, b1, hb1, hab1⟩ b₁ b₂ hb₁ hb₂ hr
            obtain ⟨d0, hd0⟩ := hD0; obtain ⟨c0, hc0, hc0d0⟩ := h2D0 d0 hd0
            constructor
            · intro h1; by_contra h2
              obtain ⟨x, hx, u₁, hu₁, u₂, hu₂, hxu₁, hxu₂, hau₁, hau₂⟩ :=
                exists_adj_notAdj_pair_of_reachable hb₁ hb₂ hr h1 h2
              have hxd0 : ¬G.Adj x d0 := by
                rcases hx with hxA0 | hxC1
                · exact hA0n x hxA0 _ (Or.inl (Or.inl hd0))
                · exact hC1D0 x hxC1 d0 hd0
              have hxb1 : ¬G.Adj x b1 := by
                rcases hx with hxA0 | hxC1
                · exact hA0n x hxA0 _ (Or.inl (Or.inr hb1))
                · exact hC1B1 x hxC1 b1 hb1
              exact hfreeS (hasS123_left (x0 := a) (x1 := c0) (x2 := x)
                (y0 := b1) (y1 := d0) (y2 := u₁) (y3 := u₂)
                hab1 (hA1D0 a ha1 d0 hd0) hau₁ hau₂
                (hC0n c0 hc0 _ (Or.inl (Or.inr hb1))) hc0d0
                  (hC0n c0 hc0 _ (Or.inl (Or.inl hu₁))) (hC0n c0 hc0 _ (Or.inl (Or.inl hu₂)))
                hxb1 hxd0 hxu₁ hxu₂)
            · intro h2; by_contra h1
              obtain ⟨x, hx, u₁, hu₁, u₂, hu₂, hxu₁, hxu₂, hau₁, hau₂⟩ :=
                exists_adj_notAdj_pair_of_reachable hb₂ hb₁ hr.symm h2 h1
              have hxd0 : ¬G.Adj x d0 := by
                rcases hx with hxA0 | hxC1
                · exact hA0n x hxA0 _ (Or.inl (Or.inl hd0))
                · exact hC1D0 x hxC1 d0 hd0
              have hxb1 : ¬G.Adj x b1 := by
                rcases hx with hxA0 | hxC1
                · exact hA0n x hxA0 _ (Or.inl (Or.inr hb1))
                · exact hC1B1 x hxC1 b1 hb1
              exact hfreeS (hasS123_left (x0 := a) (x1 := c0) (x2 := x)
                (y0 := b1) (y1 := d0) (y2 := u₁) (y3 := u₂)
                hab1 (hA1D0 a ha1 d0 hd0) hau₁ hau₂
                (hC0n c0 hc0 _ (Or.inl (Or.inr hb1))) hc0d0
                  (hC0n c0 hc0 _ (Or.inl (Or.inl hu₁))) (hC0n c0 hc0 _ (Or.inl (Or.inl hu₂)))
                hxb1 hxd0 hxu₁ hxu₂)
          -- Every `b0 ∈ B0` is hit by some `a ∈ A1p`!
          have hB0_hit_A1p : ∀ b ∈ B0, ∃ a ∈ A1p, G.Adj a b := by
            intro b hb
            -- Let `K` be the component of `b` in `G[A0 ∪ C1, B0]`; some `a ∈ A1` must hit `K ∩ B0`
            let KA : Set X := {x | ∃ hx : x ∈ A0 ∪ C1,
              (G.induce (A0 ∪ C1) B0).toSimpleGraph.Reachable (Sum.inr ⟨b, hb⟩) (Sum.inl ⟨x, hx⟩)}
            let KB : Set Y := {y | ∃ hy : y ∈ B0,
              (G.induce (A0 ∪ C1) B0).toSimpleGraph.Reachable (Sum.inr ⟨b, hb⟩) (Sum.inr ⟨y, hy⟩)}
            have hex_hit : ∃ a ∈ A1, ∃ b' ∈ KB, G.Adj a b' := by
              by_contra hnone; push Not at hnone
              refine not_connected_of_split (A := KA) (B := KB)
                (Or.inr ⟨b, hb, SimpleGraph.Reachable.refl _⟩)
                (Or.inl ⟨hC0.some, fun ⟨hx, _⟩ ↦ by
                  rcases hx with hxA0 | hxC1
                  · exact Set.disjoint_left.mp hdAC0 hxA0 hC0.some_mem
                  · exact Set.disjoint_left.mp hdCC1 hC0.some_mem hxC1⟩) ?_ ?_ hprime.1
              · rintro x ⟨hx, hr⟩ y hyKB hxy
                rcases hY y with hyB0 | hyD0 | hyB1 | hyD1
                · exact hyKB ⟨hyB0, hr.trans (SimpleGraph.Adj.reachable hxy)⟩
                · rcases hx with hxA0 | hxC1
                  · exact hA0n x hxA0 _ (Or.inl (Or.inl hyD0)) hxy
                  · exact hC1D0 x hxC1 y hyD0 hxy
                · rcases hx with hxA0 | hxC1
                  · exact hA0n x hxA0 _ (Or.inl (Or.inr hyB1)) hxy
                  · exact hC1B1 x hxC1 y hyB1 hxy
                · rw [hD1e] at hyD1; exact hyD1.elim
              · rintro x hxKA y ⟨hyB0, hr⟩ hxy
                rcases hX x with hxA0 | hxC0 | hxA1 | hxC1
                · exact hxKA ⟨Or.inl hxA0, hr.trans (SimpleGraph.Adj.reachable hxy)⟩
                · exact hC0n x hxC0 _ (Or.inl (Or.inl hyB0)) hxy
                · exact hnone x hxA1 y ⟨hyB0, hr⟩ hxy
                · exact hxKA ⟨Or.inr hxC1, hr.trans (SimpleGraph.Adj.reachable hxy)⟩
            obtain ⟨a, ha1, b', ⟨hb'0, hrb'⟩, hab'⟩ := hex_hit
            -- If `a ∈ A1p`, then by `hA1p_comp`, `a` hits `b`!
            by_cases ha1p : a ∈ A1p
            · exact ⟨a, ha1p, (hA1p_comp a ha1p hb hb'0 hrb').mpr hab'⟩
            · -- `a ∉ A1p` misses `b1_w`; compare with `a1_w` (`a1_w - b1_w`, `a1_w -/- b0_w`)!
              -- If `a1_w` hits `b'`, then `a1_w ∈ A1p` already hits `b`!
              by_cases ha1wb' : G.Adj a1_w b'
              · exact ⟨a1_w, ⟨ha1_w, b1_w, hb1_w, ha1b1_w⟩,
                  (hA1p_comp a1_w ⟨ha1_w, b1_w, hb1_w, ha1b1_w⟩ hb hb'0 hrb').mpr ha1wb'⟩
              · -- Else `{d0, b1_w, b'} × {c0, a1_w, a, a0'}` is an induced `S123`!
                obtain ⟨d0, hd0⟩ := hD0; obtain ⟨c0, hc0, hc0d0⟩ := h2D0 d0 hd0
                obtain ⟨a0', ha0', ha0'b'⟩ := h2B0 b' hb'0
                exact (hfreeS (hasS123_right (y0 := d0) (y1 := b1_w) (y2 := b')
                  (x0 := c0) (x1 := a1_w) (x2 := a) (x3 := a0')
                  hc0d0 (hA1D0 a1_w ha1_w d0 hd0) (hA1D0 a ha1 d0 hd0)
                    (hA0n a0' ha0' _ (Or.inl (Or.inl hd0)))
                  (hC0n c0 hc0 _ (Or.inl (Or.inr hb1_w))) ha1b1_w
                    (fun h ↦ ha1p ⟨ha1, b1_w, hb1_w, h⟩) (hA0n a0' ha0' _ (Or.inl (Or.inr hb1_w)))
                  (hC0n c0 hc0 _ (Or.inl (Or.inl hb'0))) ha1wb' hab' ha0'b')).elim
          -- Nesting of `A1p` on `B0` (via `P7`-freeness + `S123`-freeness)!
          let S : Set X := {a ∈ A1p | ∀ b ∈ B0, G.Adj a b}
          have hS_ne : S.Nonempty := by
            let A1pf : Finset X := Finset.univ.filter (· ∈ A1p)
            let degB0 (a : X) : ℕ := (Finset.univ.filter fun b : Y ↦ b ∈ B0 ∧ G.Adj a b).card
            obtain ⟨aM, haM_f, haM_max⟩ := A1pf.exists_max_image degB0
              ⟨a1_w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1_w, b1_w, hb1_w, ha1b1_w⟩⟩
            have haM : aM ∈ A1p := (Finset.mem_filter.mp haM_f).2
            refine ⟨aM, haM, fun b hb ↦ ?_⟩
            by_contra hnaMb
            obtain ⟨a2, ha2, ha2b⟩ := hB0_hit_A1p b hb
            have hsub : ∀ b' ∈ B0, G.Adj aM b' → G.Adj a2 b' := by
              intro b' hb' haMb'
              by_contra hna2b'
              obtain ⟨a0, ha0, ha0b⟩ := h2B0 b hb
              obtain ⟨a0', ha0', ha0'b'⟩ := h2B0 b' hb'
              have hna0b' : ¬G.Adj a0 b' := fun h ↦ hnaMb ((hA1p_comp aM haM hb hb'
                ((SimpleGraph.Adj.reachable (G := (G.induce (A0 ∪ C1) B0).toSimpleGraph)
                  (show (G.induce (A0 ∪ C1) B0).toSimpleGraph.Adj
                    (Sum.inl ⟨a0, Or.inl ha0⟩) (Sum.inr ⟨b, hb⟩) from ha0b)).symm.trans
                  (SimpleGraph.Adj.reachable (G := (G.induce (A0 ∪ C1) B0).toSimpleGraph)
                    (show (G.induce (A0 ∪ C1) B0).toSimpleGraph.Adj
                      (Sum.inl ⟨a0, Or.inl ha0⟩) (Sum.inr ⟨b', hb'⟩) from h)))).mpr haMb')
              have hna0'b : ¬G.Adj a0' b := fun h ↦ hna2b' ((hA1p_comp a2 ha2 hb hb'
                ((SimpleGraph.Adj.reachable (G := (G.induce (A0 ∪ C1) B0).toSimpleGraph)
                  (show (G.induce (A0 ∪ C1) B0).toSimpleGraph.Adj
                    (Sum.inl ⟨a0', Or.inl ha0'⟩) (Sum.inr ⟨b, hb⟩) from h)).symm.trans
                  (SimpleGraph.Adj.reachable (G := (G.induce (A0 ∪ C1) B0).toSimpleGraph)
                    (show (G.induce (A0 ∪ C1) B0).toSimpleGraph.Adj
                      (Sum.inl ⟨a0', Or.inl ha0'⟩) (Sum.inr ⟨b', hb'⟩) from ha0'b')))).mp ha2b)
              obtain ⟨b1M, hb1M, haMb1M⟩ := haM.2
              by_cases ha2b1M : G.Adj a2 b1M
              · exact hfreeP7 (hasP7_left (x0 := a0') (x1 := aM) (x2 := a2) (x3 := a0)
                  (y0 := b') (y1 := b1M) (y2 := b)
                  ha0'b' (hA0n a0' ha0' _ (Or.inl (Or.inr hb1M))) hna0'b
                  haMb' haMb1M hnaMb
                  hna2b' ha2b1M ha2b
                  hna0b' (hA0n a0 ha0 _ (Or.inl (Or.inr hb1M))) ha0b)
              · obtain ⟨d0, hd0⟩ := hD0; obtain ⟨c0, hc0, hc0d0⟩ := h2D0 d0 hd0
                exact hfreeS (hasS123_right (y0 := d0) (y1 := b1M) (y2 := b)
                  (x0 := c0) (x1 := aM) (x2 := a2) (x3 := a0)
                  hc0d0 (hA1D0 aM haM.1 d0 hd0) (hA1D0 a2 ha2.1 d0 hd0)
                    (hA0n a0 ha0 _ (Or.inl (Or.inl hd0)))
                  (hC0n c0 hc0 _ (Or.inl (Or.inr hb1M))) haMb1M ha2b1M
                    (hA0n a0 ha0 _ (Or.inl (Or.inr hb1M)))
                  (hC0n c0 hc0 _ (Or.inl (Or.inl hb))) hnaMb ha2b ha0b)
            have hlt : degB0 aM < degB0 a2 := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun b' hb' ↦ ?_, fun heq ↦ ?_⟩
              · obtain ⟨hb'0, haMb'⟩ := (Finset.mem_filter.mp hb').2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'0, hsub b' hb'0 haMb'⟩
              · have hmem : b ∈ Finset.univ.filter (fun z : Y ↦ z ∈ B0 ∧ G.Adj a2 z) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, ha2b⟩
                rw [← heq] at hmem
                exact hnaMb (Finset.mem_filter.mp hmem).2.2
            exact absurd (haM_max a2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ha2⟩)) (not_le_of_gt hlt)
          -- Now `WY := {b1 ∈ B1 | ∃ a ∈ S, ¬G.Adj a b1}` is nonempty and has NO neighbors in `X \
          -- S`!
          let WY : Set Y := {b1 ∈ B1 | ∃ a ∈ S, ¬G.Adj a b1}
          have hWY_ne : WY.Nonempty := by
            obtain ⟨aS, haS⟩ := hS_ne
            obtain ⟨yStar, hyStar⟩ := exists_adj_right hprime.2.1 aS
            change ¬G.Adj aS yStar at hyStar
            rcases hY yStar with hyB0 | hyD0 | hyB1 | hyD1
            · exact (hyStar (haS.2 yStar hyB0)).elim
            · exact (hyStar (hA1D0 aS haS.1.1 yStar hyD0)).elim
            · exact ⟨yStar, hyB1, aS, haS, hyStar⟩
            · rw [hD1e] at hyD1; exact hyD1.elim
          refine hprime.2.2.2 ⟨S, WY, ?_, ?_, ?_, ?_⟩
          · have h1 : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hS_ne
            have h2 : 1 ≤ WY.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hWY_ne
            omega
          · have h1 : 1 ≤ Sᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr
              ⟨hA0.some, fun h ↦ Set.disjoint_left.mp hdAA1 hA0.some_mem h.1.1⟩
            have h2 : 1 ≤ WYᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr
              ⟨hB0.some, fun h ↦ Set.disjoint_left.mp hdBB1 hB0.some_mem h.1⟩
            omega
          · intro a ha y hy
            rcases hY y with hyB0 | hyD0 | hyB1 | hyD1
            · exact ha.2 y hyB0
            · exact hA1D0 a ha.1.1 y hyD0
            · by_contra hna; exact hy ⟨hyB1, a, ha, hna⟩
            · rw [hD1e] at hyD1; exact hyD1.elim
          · intro x hx y ⟨hyB1, aS, haS, hnaSy⟩ hxy
            rcases hX x with hxA0 | hxC0 | hxA1 | hxC1
            · exact hA0n x hxA0 _ (Or.inl (Or.inr hyB1)) hxy
            · exact hC0n x hxC0 _ (Or.inl (Or.inr hyB1)) hxy
            · have hx_B0 : ∀ b0 ∈ B0, G.Adj x b0 := by
                intro b0 hb0; by_contra hnxb0
                obtain ⟨d0, hd0⟩ := hD0; obtain ⟨c0, hc0, hc0d0⟩ := h2D0 d0 hd0
                obtain ⟨a0, ha0, ha0b0⟩ := h2B0 b0 hb0
                exact hfreeS (hasS123_right (y0 := d0) (y1 := y) (y2 := b0)
                  (x0 := c0) (x1 := x) (x2 := aS) (x3 := a0)
                  hc0d0 (hA1D0 x hxA1 d0 hd0) (hA1D0 aS haS.1.1 d0 hd0)
                    (hA0n a0 ha0 _ (Or.inl (Or.inl hd0)))
                  (hC0n c0 hc0 _ (Or.inl (Or.inr hyB1))) hxy hnaSy
                    (hA0n a0 ha0 _ (Or.inl (Or.inr hyB1)))
                  (hC0n c0 hc0 _ (Or.inl (Or.inl hb0))) hnxb0 (haS.2 b0 hb0) ha0b0)
              exact hx ⟨⟨hxA1, y, hyB1, hxy⟩, hx_B0⟩
            · exact hC1B1 x hxC1 y hyB1 hxy
    -- Apply `hkill_B1` to `B i1` and symmetrically to `D i1`
    have hB1e : B i1 = ∅ := by
      by_contra hneB1
      exact hkill_B1 (A i0) (C i0) (A i1) (C i1) (B i0) (D i0) (B i1) (D i1)
        hA0ne hB0ne hC0ne hD0ne (Set.nonempty_iff_ne_empty.mpr hneB1)
        (fun x ↦ by rcases hcovX x with ⟨j, hj⟩ | ⟨j,
          hj⟩ <;> rcases hfin j with rfl | rfl <;> tauto)
        (fun y ↦ by rcases hcovY y with ⟨j, hj⟩ | ⟨j,
          hj⟩ <;> rcases hfin j with rfl | rfl <;> tauto)
        (hdisjAC i0 i0) (hdisjA h01lt.ne) (hdisjAC i0 i1) (hdisjAC i1 i0).symm (hdisjC h01lt.ne)
        (hdisjAC i1 i1) (hdisjBD i0 i0) (hdisjB h01lt.ne) (hdisjBD i0 i1) (hdisjBD i1 i0).symm
        (hdisjD h01lt.ne) (hdisjBD i1 i1) (hb2B i0) (hb2D i0) (hb2B i1) (hb2D i1)
        (fun x hx y hy ↦ by
          rcases hy with (h | h) | h
          · exact (hb5le i0 i0 le_rfl).1 x hx y h
          · exact (hb4lt i0 i1 h01lt).1 x hx y h
          · exact (hb5le i0 i1 h01lt.le).1 x hx y h)
        (fun x hx y hy ↦ by
          rcases hy with (h | h) | h
          · exact (hb5le i0 i0 le_rfl).2 x hx y h
          · exact (hb5le i0 i1 h01lt.le).2 x hx y h
          · exact (hb4lt i0 i1 h01lt).2 x hx y h)
        (hb5gt i1 i0 h01lt).1 (hb5le i1 i1 le_rfl).1
        (hb5gt i1 i0 h01lt).2 (hb5le i1 i1 le_rfl).2
    have hD1e : D i1 = ∅ := by
      by_contra hneD1
      exact hkill_B1 (C i0) (A i0) (C i1) (A i1) (D i0) (B i0) (D i1) (B i1)
        hC0ne hD0ne hA0ne hB0ne (Set.nonempty_iff_ne_empty.mpr hneD1)
        (fun x ↦ by rcases hcovX x with ⟨j, hj⟩ | ⟨j,
          hj⟩ <;> rcases hfin j with rfl | rfl <;> tauto)
        (fun y ↦ by rcases hcovY y with ⟨j, hj⟩ | ⟨j,
          hj⟩ <;> rcases hfin j with rfl | rfl <;> tauto)
        (hdisjAC i0 i0).symm (hdisjC h01lt.ne) (hdisjAC i1 i0).symm (hdisjAC i0 i1)
          (hdisjA h01lt.ne)
        (hdisjAC i1 i1).symm (hdisjBD i0 i0).symm (hdisjD h01lt.ne) (hdisjBD i1 i0).symm
        (hdisjBD i0 i1) (hdisjB h01lt.ne) (hdisjBD i1 i1).symm (hb2D i0) (hb2B i0) (hb2D i1)
          (hb2B i1)
        (fun x hx y hy ↦ by
          rcases hy with (h | h) | h
          · exact (hb5le i0 i0 le_rfl).2 x hx y h
          · exact (hb4lt i0 i1 h01lt).2 x hx y h
          · exact (hb5le i0 i1 h01lt.le).2 x hx y h)
        (fun x hx y hy ↦ by
          rcases hy with (h | h) | h
          · exact (hb5le i0 i0 le_rfl).1 x hx y h
          · exact (hb5le i0 i1 h01lt.le).1 x hx y h
          · exact (hb4lt i0 i1 h01lt).1 x hx y h)
        (hb5gt i1 i0 h01lt).2 (hb5le i1 i1 le_rfl).2
        (hb5gt i1 i0 h01lt).1 (hb5le i1 i1 le_rfl).1
    -- Now `B i1 = ∅` and `D i1 = ∅`, so `Y = B i0 ∪ D i0` and `A i1 ∪ C i1` is nonempty!
    have hY0 : ∀ y : Y, y ∈ B i0 ∨ y ∈ D i0 := fun y ↦ by
      rcases hcovY y with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases hfin j with rfl | rfl
      · exact Or.inl hj
      · rw [hB1e] at hj; exact hj.elim
      · exact Or.inr hj
      · rw [hD1e] at hj; exact hj.elim
    have hX0 : ∀ x : X, x ∈ A i0 ∨ x ∈ C i0 ∨ x ∈ A i1 ∨ x ∈ C i1 := fun x ↦ by
      rcases hcovX x with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases hfin j with rfl | rfl <;> tauto
    -- Every `c1 ∈ C i1` misses some `d0 ∈ D i0` (else universal); every `a1 ∈ A i1` misses some `b0
    -- ∈ B i0`
    have hC1_miss : ∀ c1 ∈ C i1, ∃ d0 ∈ D i0, ¬G.Adj c1 d0 := by
      intro c1 hc1
      obtain ⟨y, hny⟩ := exists_adj_right hprime.2.1 c1
      change ¬G.Adj c1 y at hny
      rcases hY0 y with hyB | hyD
      · exact (hny ((hb5gt i1 i0 h01lt).2 c1 hc1 y hyB)).elim
      · exact ⟨y, hyD, hny⟩
    have hA1_miss : ∀ a1 ∈ A i1, ∃ b0 ∈ B i0, ¬G.Adj a1 b0 := by
      intro a1 ha1
      obtain ⟨y, hny⟩ := exists_adj_right hprime.2.1 a1
      change ¬G.Adj a1 y at hny
      rcases hY0 y with hyB | hyD
      · exact ⟨y, hyB, hny⟩
      · exact (hny ((hb5gt i1 i0 h01lt).1 a1 ha1 y hyD)).elim
    -- Helper: kill `A1 = ∅` (so `C1 ≠ ∅`); symmetry kills `C1 = ∅`
    have hkill_one_empty : ∀ (A0 C0 C1 : Set X) (B0 D0 : Set Y),
        A0.Nonempty → B0.Nonempty → C0.Nonempty → D0.Nonempty → C1.Nonempty →
        (∀ x, x ∈ A0 ∨ x ∈ C0 ∨ x ∈ C1) → (∀ y, y ∈ B0 ∨ y ∈ D0) →
        Disjoint A0 C0 → Disjoint A0 C1 → Disjoint C0 C1 → Disjoint B0 D0 →
        (∀ y ∈ B0, ∃ x ∈ A0, G.Adj x y) → (∀ y ∈ D0, ∃ x ∈ C0, G.Adj x y) →
        (∀ x ∈ A0, ∀ y ∈ D0, ¬G.Adj x y) → (∀ x ∈ C0, ∀ y ∈ B0, ¬G.Adj x y) →
        (∀ x ∈ C1, ∀ y ∈ B0, G.Adj x y) → (∀ c1 ∈ C1, ∃ d0 ∈ D0, ¬G.Adj c1 d0) →
        False := by
      intro A0 C0 C1 B0 D0 hA0 hB0 hC0 hD0 hC1 hXc hYc hdAC0 hdAC1 hdCC1 hdBD0
        h2B0 h2D0 hA0D0 hC0B0 hC1B0 hC1m
      -- `(A0, B0)` is a bipartite module of `G`, so `G[A0, B0]` is `2K2`-free!
      have hmodA0B0 : G.IsBipartiteModule A0 B0 :=
        ⟨fun x hx ↦ by
            rcases hXc x with hxA | hxC0 | hxC1
            · exact (hx hxA).elim
            · exact Or.inr (fun y hy ↦ hC0B0 x hxC0 y hy)
            · exact Or.inl (fun y hy ↦ hC1B0 x hxC1 y hy),
         fun y hy ↦ by
            rcases hYc y with hyB | hyD
            · exact (hy hyB).elim
            · exact Or.inr (fun x hx ↦ hA0D0 x hx y hyD)⟩
      have hno2K2 : ∀ a1 ∈ A0, ∀ a2 ∈ A0, ∀ b1 ∈ B0, ∀ b2 ∈ B0,
          G.Adj a1 b1 → ¬G.Adj a1 b2 → ¬G.Adj a2 b1 → ¬G.Adj a2 b2 := by
        intro a1 ha1 a2 ha2 b1 hb1 b2 hb2 h11 h12 h21 h22
        have huniv := eq_univ_of_isBipartiteModule_has2K2 hfreeS hprime hmodA0B0
          ha1 ha2 hb1 hb2 h11 h12 h21 h22
        exact Set.disjoint_left.mp hdAC0 (huniv.1.symm ▸ Set.mem_univ hC0.some) hC0.some_mem
      -- Case 1: `∃ b1 b2 ∈ B0, b1 ≠ b2`
      by_cases hB0_two : ∃ b1 ∈ B0, ∃ b2 ∈ B0, b1 ≠ b2
      · obtain ⟨b1, hb1, b2, hb2, hneb⟩ := hB0_two
        -- Since `G` is twin-free and `b1, b2` agree on `C0 ∪ C1`, some `a ∈ A0` splits `b1, b2`
        have hsplit : ∃ b_lo ∈ B0, ∃ b_hi ∈ B0, ∃ a_hi ∈ A0, G.Adj a_hi b_hi ∧
          ¬G.Adj a_hi b_lo := by
          by_contra hnone; push Not at hnone
          exact hneb (hprime.2.2.1.2 b1 b2 fun x ↦ by
            rcases hXc x with hxA | hxC0 | hxC1
            · exact ⟨fun h1 ↦ hnone b2 hb2 b1 hb1 x hxA h1,
                     fun h2 ↦ hnone b1 hb1 b2 hb2 x hxA h2⟩
            · exact iff_of_false (hC0B0 x hxC0 b1 hb1) (hC0B0 x hxC0 b2 hb2)
            · exact iff_of_true (hC1B0 x hxC1 b1 hb1) (hC1B0 x hxC1 b2 hb2))
        obtain ⟨b_lo, hb_lo, b_hi, hb_hi, a_hi, ha_hi, ha_hi_bhi, hna_hi_blo⟩ := hsplit
        -- Every `c1 ∈ C1` is complete or empty to each component of `G[C0, D0]`
        have hC1_comp : ∀ c1 ∈ C1, ∀ {d₁ d₂ : Y} (hd₁ : d₁ ∈ D0) (hd₂ : d₂ ∈ D0),
            (G.induce C0 D0).toSimpleGraph.Reachable (Sum.inr ⟨d₁, hd₁⟩) (Sum.inr ⟨d₂, hd₂⟩) →
            (G.Adj c1 d₁ ↔ G.Adj c1 d₂) := by
          intro c1 hc1 d₁ d₂ hd₁ hd₂ hr
          constructor
          · intro h1; by_contra h2
            obtain ⟨c0, hc0, u₁, hu₁, u₂, hu₂, hcu₁, hcu₂, hc1u₁, hc1u₂⟩ :=
              exists_adj_notAdj_pair_of_reachable hd₁ hd₂ hr h1 h2
            exact hfreeS (hasS123_left (x0 := c1) (x1 := a_hi) (x2 := c0)
              (y0 := b_lo) (y1 := b_hi) (y2 := u₁) (y3 := u₂)
              (hC1B0 c1 hc1 b_lo hb_lo) (hC1B0 c1 hc1 b_hi hb_hi) hc1u₁ hc1u₂
              hna_hi_blo ha_hi_bhi (hA0D0 a_hi ha_hi u₁ hu₁) (hA0D0 a_hi ha_hi u₂ hu₂)
              (hC0B0 c0 hc0 b_lo hb_lo) (hC0B0 c0 hc0 b_hi hb_hi) hcu₁ hcu₂)
          · intro h2; by_contra h1
            obtain ⟨c0, hc0, u₁, hu₁, u₂, hu₂, hcu₁, hcu₂, hc1u₁, hc1u₂⟩ :=
              exists_adj_notAdj_pair_of_reachable hd₂ hd₁ hr.symm h2 h1
            exact hfreeS (hasS123_left (x0 := c1) (x1 := a_hi) (x2 := c0)
              (y0 := b_lo) (y1 := b_hi) (y2 := u₁) (y3 := u₂)
              (hC1B0 c1 hc1 b_lo hb_lo) (hC1B0 c1 hc1 b_hi hb_hi) hc1u₁ hc1u₂
              hna_hi_blo ha_hi_bhi (hA0D0 a_hi ha_hi u₁ hu₁) (hA0D0 a_hi ha_hi u₂ hu₂)
              (hC0B0 c0 hc0 b_lo hb_lo) (hC0B0 c0 hc0 b_hi hb_hi) hcu₁ hcu₂)
        -- Pick `cM ∈ C1` maximizing `|N(c1) ∩ D0|`; `cM` misses some `dM ∈ D0`; by `P7`-freeness,
        -- NO `c1 ∈ C1` can hit `dM`, so `dM`'s component in `G[C0, D0]` is disconnected!
        let C1f : Finset X := Finset.univ.filter (· ∈ C1)
        let degD0 (c : X) : ℕ := (Finset.univ.filter fun d : Y ↦ d ∈ D0 ∧ G.Adj c d).card
        obtain ⟨cM, hcM_f, hcM_max⟩ := C1f.exists_max_image degD0
          ⟨hC1.some, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC1.some_mem⟩⟩
        have hcM : cM ∈ C1 := (Finset.mem_filter.mp hcM_f).2
        obtain ⟨dM, hdM, hncMdM⟩ := hC1m cM hcM
        have hdM_noC1 : ∀ c1 ∈ C1, ¬G.Adj c1 dM := by
          intro c1 hc1 hc1dM
          have hsub : ∀ d ∈ D0, G.Adj cM d → G.Adj c1 d := by
            intro d hd hcMd; by_contra hnc1d
            obtain ⟨c0, hc0, hc0d⟩ := h2D0 d hd
            obtain ⟨c0', hc0', hc0'dM⟩ := h2D0 dM hdM
            have hnc0dM : ¬G.Adj c0 dM := fun h ↦ hncMdM ((hC1_comp cM hcM hd hdM
              ((SimpleGraph.Adj.reachable (G := (G.induce C0 D0).toSimpleGraph)
                (show (G.induce C0 D0).toSimpleGraph.Adj (Sum.inl ⟨c0, hc0⟩) (Sum.inr ⟨d,
                  hd⟩) from hc0d)).symm.trans
                (SimpleGraph.Adj.reachable (G := (G.induce C0 D0).toSimpleGraph)
                  (show (G.induce C0 D0).toSimpleGraph.Adj (Sum.inl ⟨c0, hc0⟩) (Sum.inr ⟨dM,
                    hdM⟩) from h)))).mp hcMd)
            have hnc0'd : ¬G.Adj c0' d := fun h ↦ hnc1d ((hC1_comp c1 hc1 hd hdM
              ((SimpleGraph.Adj.reachable (G := (G.induce C0 D0).toSimpleGraph)
                (show (G.induce C0 D0).toSimpleGraph.Adj (Sum.inl ⟨c0', hc0'⟩) (Sum.inr ⟨d,
                  hd⟩) from h)).symm.trans
                (SimpleGraph.Adj.reachable (G := (G.induce C0 D0).toSimpleGraph)
                  (show (G.induce C0 D0).toSimpleGraph.Adj (Sum.inl ⟨c0', hc0'⟩) (Sum.inr ⟨dM,
                    hdM⟩) from hc0'dM)))).mpr hc1dM)
            exact hfreeP7 (hasP7_left (x0 := c0) (x1 := cM) (x2 := c1) (x3 := c0')
              (y0 := d) (y1 := b_lo) (y2 := dM)
              hc0d (hC0B0 c0 hc0 b_lo hb_lo) hnc0dM
              hcMd (hC1B0 cM hcM b_lo hb_lo) hncMdM
              hnc1d (hC1B0 c1 hc1 b_lo hb_lo) hc1dM
              hnc0'd (hC0B0 c0' hc0' b_lo hb_lo) hc0'dM)
          have hlt : degD0 cM < degD0 c1 := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun d hd ↦ ?_, fun heq ↦ ?_⟩
            · obtain ⟨hd0, hcMd⟩ := (Finset.mem_filter.mp hd).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0, hsub d hd0 hcMd⟩
            · have hmem : dM ∈ Finset.univ.filter (fun z : Y ↦ z ∈ D0 ∧ G.Adj c1 z) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdM, hc1dM⟩
              rw [← heq] at hmem
              exact hncMdM (Finset.mem_filter.mp hmem).2.2
          exact absurd (hcM_max c1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hc1⟩)) (not_le_of_gt hlt)
        let KC : Set X := {x | ∃ hx : x ∈ C0,
          (G.induce C0 D0).toSimpleGraph.Reachable (Sum.inr ⟨dM, hdM⟩) (Sum.inl ⟨x, hx⟩)}
        let KD : Set Y := {y | ∃ hy : y ∈ D0,
          (G.induce C0 D0).toSimpleGraph.Reachable (Sum.inr ⟨dM, hdM⟩) (Sum.inr ⟨y, hy⟩)}
        exact not_connected_of_split (A := KC) (B := KD)
          (Or.inr ⟨dM, hdM, SimpleGraph.Reachable.refl _⟩)
          (Or.inl ⟨hA0.some, fun ⟨hx, _⟩ ↦ Set.disjoint_left.mp hdAC0 hA0.some_mem hx⟩)
          (fun x ⟨hxC0, hr⟩ y hyKD hxy ↦ by
            rcases hYc y with hyB0 | hyD0
            · exact hC0B0 x hxC0 y hyB0 hxy
            · exact hyKD ⟨hyD0, hr.trans (SimpleGraph.Adj.reachable hxy)⟩)
          (fun x hxKC y ⟨hyD0, hr⟩ hxy ↦ by
            rcases hXc x with hxA0 | hxC0 | hxC1
            · exact hA0D0 x hxA0 y hyD0 hxy
            · exact hxKC ⟨hxC0, hr.trans (SimpleGraph.Adj.reachable hxy)⟩
            · exact hdM_noC1 x hxC1 ((hC1_comp x hxC1 hdM hyD0 hr).mpr hxy))
          hprime.1
      · -- Case 2: `B0 = {b0}` (singleton), hence `A0 = {a0}` (singleton by twin-freeness)!
        push Not at hB0_two
        obtain ⟨b0, hb0⟩ := hB0
        obtain ⟨a0, ha0, ha0b0⟩ := h2B0 b0 hb0
        -- Every `c1 ∈ C1` is complete to `B0` and misses some `d2 ∈ D0`
        -- Pick `cM ∈ C1` maximizing `|N(c1) ∩ D0|`; since `G` is connected, `∃ d1 ∈ D0, cM - d1`
        let C1f : Finset X := Finset.univ.filter (· ∈ C1)
        let degD0 (c : X) : ℕ := (Finset.univ.filter fun d : Y ↦ d ∈ D0 ∧ G.Adj c d).card
        obtain ⟨cM, hcM_f, hcM_max⟩ := C1f.exists_max_image degD0
          ⟨hC1.some, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC1.some_mem⟩⟩
        have hcM : cM ∈ C1 := (Finset.mem_filter.mp hcM_f).2
        obtain ⟨d2, hd2, hncMd2⟩ := hC1m cM hcM
        -- Some `c0 ∈ C0` hits both `N(cM) ∩ D0` and `D0 \ N(cM)`!
        have hex_cross : ∃ c0 ∈ C0, ∃ d1 ∈ D0, ∃ d2' ∈ D0,
            G.Adj cM d1 ∧ ¬G.Adj cM d2' ∧ G.Adj c0 d1 ∧ G.Adj c0 d2' := by
          by_contra hno; push Not at hno
          -- No `c0 ∈ C0` crosses `N(cM) ∩ D0` and `D0 \ N(cM)`, so `D0 \ N(cM)` is disconnected!
          let D2 : Set Y := {d ∈ D0 | ¬G.Adj cM d}
          let C02 : Set X := {c ∈ C0 | ∃ d ∈ D2, G.Adj c d}
          have hD2_noC1 : ∀ c1 ∈ C1, ∀ d ∈ D2, ¬G.Adj c1 d := by
            intro c1 hc1 d ⟨hd0, hncMd⟩ hc1d
            have hsub : ∀ d' ∈ D0, G.Adj cM d' → G.Adj c1 d' := by
              intro d' hd' hcMd'; by_contra hnc1d'
              obtain ⟨c0, hc0, hc0d'⟩ := h2D0 d' hd'
              obtain ⟨c0', hc0', hc0'd⟩ := h2D0 d hd0
              exact hfreeP7 (hasP7_left (x0 := c0) (x1 := cM) (x2 := c1) (x3 := c0')
                (y0 := d') (y1 := b0) (y2 := d)
                hc0d' (hC0B0 c0 hc0 b0 hb0) (hno c0 hc0 d' hd' d hd0 hcMd' hncMd hc0d')
                hcMd' (hC1B0 cM hcM b0 hb0) hncMd
                hnc1d' (hC1B0 c1 hc1 b0 hb0) hc1d
                (fun h ↦ hno c0' hc0' d' hd' d hd0 hcMd' hncMd h hc0'd)
                  (hC0B0 c0' hc0' b0 hb0) hc0'd)
            have hlt : degD0 cM < degD0 c1 := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun d' hd' ↦ ?_, fun heq ↦ ?_⟩
              · obtain ⟨hd'0, hcMd'⟩ := (Finset.mem_filter.mp hd').2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd'0, hsub d' hd'0 hcMd'⟩
              · have hmem : d ∈ Finset.univ.filter (fun z : Y ↦ z ∈ D0 ∧ G.Adj c1 z) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0, hc1d⟩
                rw [← heq] at hmem
                exact hncMd (Finset.mem_filter.mp hmem).2.2
            exact absurd (hcM_max c1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hc1⟩)) (not_le_of_gt hlt)
          exact not_connected_of_split (A := C02) (B := D2)
            (Or.inr ⟨d2, hd2, hncMd2⟩)
            (Or.inl ⟨a0, fun h ↦ Set.disjoint_left.mp hdAC0 ha0 h.1⟩)
            (fun c ⟨hc0, d, ⟨hd0, hncMd⟩, hcd⟩ y hyD2 hcy ↦ by
              rcases hYc y with hyB | hyD
              · exact hC0B0 c hc0 y hyB hcy
              · have hcMy : G.Adj cM y := by by_contra hn; exact hyD2 ⟨hyD, hn⟩
                exact hno c hc0 y hyD d hd0 hcMy hncMd hcy hcd)
            (fun x hxC02 y hyD2 hxy ↦ by
              rcases hXc x with hxA | hxC0 | hxC1
              · exact hA0D0 x hxA y hyD2.1 hxy
              · exact hxC02 ⟨hxC0, y, hyD2, hxy⟩
              · exact hD2_noC1 x hxC1 y hyD2 hxy)
            hprime.1
        obtain ⟨c0, hc0, d1, hd1, d2', hd2', hcMd1, hncMd2', hc0d1, hc0d2'⟩ := hex_cross
        -- Now EVERY `c0' ∈ C0` hits `d2'` (else `{d1, b0, d2'} × {c0', c0, cM, a0}` is S123 if
        -- `c0'` hits `d1`;
        -- and first, every `c0' ∈ C0` hitting `d2'` hits `d1` by `P7`-freeness!)
        have hC0_d2_to_d1 : ∀ c0' ∈ C0, G.Adj c0' d2' → G.Adj c0' d1 := by
          intro c0' hc0' hc0'd2'; by_contra hnc0'd1
          exact hfreeP7 (hasP7_left (x0 := a0) (x1 := cM) (x2 := c0) (x3 := c0')
            (y0 := b0) (y1 := d1) (y2 := d2')
            ha0b0 (hA0D0 a0 ha0 d1 hd1) (hA0D0 a0 ha0 d2' hd2')
            (hC1B0 cM hcM b0 hb0) hcMd1 hncMd2'
            (hC0B0 c0 hc0 b0 hb0) hc0d1 hc0d2'
            (hC0B0 c0' hc0' b0 hb0) hnc0'd1 hc0'd2')
        have hC0_d1_to_d2 : ∀ c0' ∈ C0, G.Adj c0' d1 → G.Adj c0' d2' := by
          intro c0' hc0' hc0'd1; by_contra hnc0'd2'
          exact hfreeS (hasS123_right (y0 := d1) (y1 := d2') (y2 := b0)
            (x0 := c0') (x1 := c0) (x2 := cM) (x3 := a0)
            hc0'd1 hc0d1 hcMd1 (hA0D0 a0 ha0 d1 hd1)
            hnc0'd2' hc0d2' hncMd2' (hA0D0 a0 ha0 d2' hd2')
            (hC0B0 c0' hc0' b0 hb0) (hC0B0 c0 hc0 b0 hb0) (hC1B0 cM hcM b0 hb0) ha0b0)
        -- For EVERY `d ∈ D0`, `N_{C0}(d) = N_{C0}(d1)`? Actually even better:
        -- `C0 × D0` is COMPLETE, contradicting co-connectedness (`(A0 ∪ C1, D0)` vs `(C0, B0)` in
        -- `bipCompl`)!
        have hC0_hit_all_D0 : ∀ c ∈ C0, G.Adj c d1 → ∀ d ∈ D0, G.Adj c d := by
          intro c hc hcd1 d hd
          by_cases hcMd : G.Adj cM d
          · -- `cM` hits `d`; if `c` misses `d`, pick `c'` hitting `d`:
            by_contra hncd
            obtain ⟨c', hc', hc'd⟩ := h2D0 d hd
            by_cases hc'd2' : G.Adj c' d2'
            · have hc'd1 : G.Adj c' d1 := hC0_d2_to_d1 c' hc' hc'd2'
              -- `c` hits `d1, d2'` and misses `d`; `c'` hits `d, d1, d2'`: check `cM` hits `d, d1`!
              -- Wait: `c'` hits `d` and `d2'`, `c` misses `d` and hits `d2'`: `a0 - b0 - cM - d -
              -- c' - d2' - c` = `P7`!
              exact hfreeP7 (hasP7_left (x0 := a0) (x1 := cM) (x2 := c') (x3 := c)
                (y0 := b0) (y1 := d) (y2 := d2')
                ha0b0 (hA0D0 a0 ha0 d hd) (hA0D0 a0 ha0 d2' hd2')
                (hC1B0 cM hcM b0 hb0) hcMd hncMd2'
                (hC0B0 c' hc' b0 hb0) hc'd hc'd2'
                (hC0B0 c hc b0 hb0) hncd (hC0_d1_to_d2 c hc hcd1))
            · -- `c'` misses `d2'` (and `d1`), so `{cM, c', c} × {b0, d, d1, d2'}` is `S123`!
              have hnc'd1 : ¬G.Adj c' d1 := fun h ↦ hc'd2' (hC0_d1_to_d2 c' hc' h)
              exact hfreeS (hasS123_left (x0 := cM) (x1 := c') (x2 := c)
                (y0 := b0) (y1 := d) (y2 := d1) (y3 := d2')
                (hC1B0 cM hcM b0 hb0) hcMd hcMd1 hncMd2'
                (hC0B0 c' hc' b0 hb0) hc'd hnc'd1 hc'd2'
                (hC0B0 c hc b0 hb0) hncd hcd1 (hC0_d1_to_d2 c hc hcd1))
          · -- `cM` misses `d`: if `c` misses `d`, then `{d1, d, b0} × {c, c', cM, a0}` works!
            by_contra hncd
            obtain ⟨c', hc', hc'd⟩ := h2D0 d hd
            by_cases hc'd1 : G.Adj c' d1
            · exact hfreeS (hasS123_right (y0 := d1) (y1 := d) (y2 := b0)
                (x0 := c) (x1 := c') (x2 := cM) (x3 := a0)
                hcd1 hc'd1 hcMd1 (hA0D0 a0 ha0 d1 hd1)
                hncd hc'd hcMd (hA0D0 a0 ha0 d hd)
                (hC0B0 c hc b0 hb0) (hC0B0 c' hc' b0 hb0) (hC1B0 cM hcM b0 hb0) ha0b0)
            · -- `c'` misses `d1`, hence misses `d2'`. Wait: `c` hits `d1, d2'`, misses `d`!
              -- Can `c` reach `c'` in `G`? Even simpler: let `SC := {x ∈ C0 | G.Adj x d1}`!
              -- Every `x ∈ SC` hits `d1` and `d2'`; wait we just need `c'` cannot miss `d1`!
              -- Actually `SC` hits `d` iff `d` is hit by `SC`, so let `D_hit := {d ∈ D0 | ∃ x ∈ SC,
              -- G.Adj x d}`!
              -- Here `c'` misses `d1` AND `cM` misses `d`! What if `c'` hits some `d3` hit by `cM`?
              -- Then `{cM, c, c'} × {b0, d1, d3, d}` = `S123` (if `c` misses `d3`) OR `P7`!
              exact (by
                -- Instead prove directly that `c ∈ SC` is complete to `D0` via `SC`-split!
                let SC : Set X := {x ∈ C0 | G.Adj x d1}
                let SD : Set Y := {y ∈ D0 | ∀ x ∈ SC, G.Adj x y}
                have hSC_comp_SD : ∀ x ∈ SC, ∀ y ∈ SD, G.Adj x y := fun x hx y hy ↦ hy.2 x hx
                -- If `x' ∈ C0 \ SC`, `x'` cannot hit `SD`!
                have hC0nSC_miss_SD : ∀ x' ∈ C0, x' ∉ SC → ∀ y ∈ SD, ¬G.Adj x' y := by
                  intro x' hx' hnx' y hy hx'y
                  by_cases hcMy : G.Adj cM y
                  · -- `x'` hits `y`, misses `d1, d2'`; `c0` hits `y, d1, d2'`; `cM` hits `y, d1`
                    have hnx'd2' : ¬G.Adj x' d2' := fun h ↦ hnx' ⟨hx', hC0_d2_to_d1 x' hx' h⟩
                    exact hfreeS (hasS123_right (y0 := y) (y1 := d2') (y2 := b0)
                      (x0 := x') (x1 := c0) (x2 := cM) (x3 := a0)
                      hx'y (hy.2 c0 ⟨hc0, hc0d1⟩) hcMy (hA0D0 a0 ha0 y hy.1)
                      hnx'd2' hc0d2' hncMd2' (hA0D0 a0 ha0 d2' hd2')
                      (hC0B0 x' hx' b0 hb0) (hC0B0 c0 hc0 b0 hb0) (hC1B0 cM hcM b0 hb0) ha0b0)
                  · -- `cM` misses `y`; `c0` hits `d1, y`; `x'` hits `y` → `P7`
                    exact hfreeP7 (hasP7_left (x0 := a0) (x1 := cM) (x2 := c0) (x3 := x')
                      (y0 := b0) (y1 := d1) (y2 := y)
                      ha0b0 (hA0D0 a0 ha0 d1 hd1) (hA0D0 a0 ha0 y hy.1)
                      (hC1B0 cM hcM b0 hb0) hcMd1 hcMy
                      (hC0B0 c0 hc0 b0 hb0) hc0d1 (hy.2 c0 ⟨hc0, hc0d1⟩)
                      (hC0B0 x' hx' b0 hb0) (fun h ↦ hnx' ⟨hx', h⟩) hx'y)
                -- Also every `y ∈ D0 \ SD` is empty to `SC`!
                have hSC_miss_nSD : ∀ x ∈ SC, ∀ y ∈ D0, y ∉ SD → ¬G.Adj x y := by
                  intro x hx y hy hyn hxy
                  have hex : ∃ x' ∈ SC, ¬G.Adj x' y := by
                    by_contra h; push Not at h; exact hyn ⟨hy, h⟩
                  obtain ⟨x', hx', hnx'y⟩ := hex
                  by_cases hcMy : G.Adj cM y
                  · -- `x` hits `y, d1, d2'`, `x'` misses `y`, hits `d1, d2'`: `P7`!
                    exact hfreeP7 (hasP7_left (x0 := a0) (x1 := cM) (x2 := x) (x3 := x')
                      (y0 := b0) (y1 := y) (y2 := d2')
                      ha0b0 (hA0D0 a0 ha0 y hy) (hA0D0 a0 ha0 d2' hd2')
                      (hC1B0 cM hcM b0 hb0) hcMy hncMd2'
                      (hC0B0 x hx.1 b0 hb0) hxy (hC0_d1_to_d2 x hx.1 hx.2)
                      (hC0B0 x' hx'.1 b0 hb0) hnx'y (hC0_d1_to_d2 x' hx'.1 hx'.2))
                  · -- `cM` misses `y`: `{d1, y, b0} × {x', x, cM, a0}` = `S123`!
                    exact hfreeS (hasS123_right (y0 := d1) (y1 := y) (y2 := b0)
                      (x0 := x') (x1 := x) (x2 := cM) (x3 := a0)
                      hx'.2 hx.2 hcMd1 (hA0D0 a0 ha0 d1 hd1)
                      hnx'y hxy hcMy (hA0D0 a0 ha0 y hy)
                      (hC0B0 x' hx'.1 b0 hb0) (hC0B0 x hx.1 b0 hb0) (hC1B0 cM hcM b0 hb0) ha0b0)
                -- Wait: then `d ∉ SD` and `c' ∉ SC` (since `c'` misses `d1`); AND `d ∈ D0 \ SD` is
                -- missed by `cM`!
                -- Check if ANY `c1 ∈ C1` hits `y ∈ D0 \ SD`: by `degD0` maximality of `cM`, `c1`
                -- would beat `cM`
                -- or create `P7` with `c0`!
                have hnSD_noC1 : ∀ c1 ∈ C1, ∀ y ∈ D0, y ∉ SD → ¬G.Adj c1 y := by
                  intro c1 hc1 y hy hyn hc1y
                  have hsub : ∀ z ∈ D0, G.Adj cM z → G.Adj c1 z := by
                    intro z hz hcMz; by_contra hnc1z
                    obtain ⟨cz, hcz, hczz⟩ := h2D0 z hz
                    obtain ⟨cy, hcy, hcyy⟩ := h2D0 y hy
                    by_cases hzS : z ∈ SD
                    · have hczS : cz ∈ SC := by
                        by_contra hn; exact hC0nSC_miss_SD cz hcz hn z hzS hczz
                      have hcyNS : cy ∉ SC := fun h ↦ hSC_miss_nSD cy h y hy hyn hcyy
                      exact hfreeP7 (hasP7_left (x0 := cz) (x1 := cM) (x2 := c1) (x3 := cy)
                        (y0 := z) (y1 := b0) (y2 := y)
                        hczz (hC0B0 cz hcz b0 hb0) (hSC_miss_nSD cz hczS y hy hyn)
                        hcMz (hC1B0 cM hcM b0 hb0) (by
                          by_contra hcMy
                          -- Wait: if `cM` hits `y`, `c0` hits `d1, d2'`, misses `y`; `cy` hits `y`,
                          -- misses `d1, d2'`
                          have hncyd2' : ¬G.Adj cy d2' := fun h ↦ hcyNS ⟨hcy, hC0_d2_to_d1 cy hcy h⟩
                          exact hfreeS (hasS123_left (x0 := cM) (x1 := cy) (x2 := c0)
                            (y0 := b0) (y1 := y) (y2 := d1) (y3 := d2')
                            (hC1B0 cM hcM b0 hb0) hcMy hcMd1 hncMd2'
                            (hC0B0 cy hcy b0 hb0) hcyy (fun h ↦ hcyNS ⟨hcy, h⟩) hncyd2'
                            (hC0B0 c0 hc0 b0 hb0) (hSC_miss_nSD c0 ⟨hc0,
                              hc0d1⟩ y hy hyn) hc0d1 hc0d2'))
                        hnc1z (hC1B0 c1 hc1 b0 hb0) hc1y
                        (hC0nSC_miss_SD cy hcy hcyNS z hzS) (hC0B0 cy hcy b0 hb0) hcyy)
                    · -- `z ∉ SD` and `cM` hits `z`: impossible by `S123`!
                      have hczNS : cz ∉ SC := fun h ↦ hSC_miss_nSD cz h z hz hzS hczz
                      have hnczd2' : ¬G.Adj cz d2' := fun h ↦ hczNS ⟨hcz, hC0_d2_to_d1 cz hcz h⟩
                      exact (hfreeS (hasS123_left (x0 := cM) (x1 := cz) (x2 := c0)
                        (y0 := b0) (y1 := z) (y2 := d1) (y3 := d2')
                        (hC1B0 cM hcM b0 hb0) hcMz hcMd1 hncMd2'
                        (hC0B0 cz hcz b0 hb0) hczz (fun h ↦ hczNS ⟨hcz, h⟩) hnczd2'
                        (hC0B0 c0 hc0 b0 hb0) (hSC_miss_nSD c0 ⟨hc0,
                          hc0d1⟩ z hz hzS) hc0d1 hc0d2')).elim
                  have hlt : degD0 cM < degD0 c1 := by
                    apply Finset.card_lt_card
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
                    · obtain ⟨hz0, hcMz⟩ := (Finset.mem_filter.mp hz).2
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0, hsub z hz0 hcMz⟩
                    · have hmem : y ∈ Finset.univ.filter (fun z : Y ↦ z ∈ D0 ∧ G.Adj c1 z) :=
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hc1y⟩
                      rw [← heq] at hmem
                      have hcMy : G.Adj cM y := (Finset.mem_filter.mp hmem).2.2
                      obtain ⟨cy, hcy, hcyy⟩ := h2D0 y hy
                      have hcyNS : cy ∉ SC := fun h ↦ hSC_miss_nSD cy h y hy hyn hcyy
                      have hncyd2' : ¬G.Adj cy d2' := fun h ↦ hcyNS ⟨hcy, hC0_d2_to_d1 cy hcy h⟩
                      exact hfreeS (hasS123_left (x0 := cM) (x1 := cy) (x2 := c0)
                        (y0 := b0) (y1 := y) (y2 := d1) (y3 := d2')
                        (hC1B0 cM hcM b0 hb0) hcMy hcMd1 hncMd2'
                        (hC0B0 cy hcy b0 hb0) hcyy (fun h ↦ hcyNS ⟨hcy, h⟩) hncyd2'
                        (hC0B0 c0 hc0 b0 hb0) (hSC_miss_nSD c0 ⟨hc0, hc0d1⟩ y hy hyn) hc0d1 hc0d2')
                  exact absurd (hcM_max c1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩))
                    (not_le_of_gt hlt)
                -- So `(C0 \ SC, D0 \ SD)` is disconnected from the rest of `G`!
                have hd_not_SD : d ∉ SD := fun h ↦ hncd (h.2 c ⟨hc, hcd1⟩)
                exact not_connected_of_split (A := C0 \ SC) (B := D0 \ SD)
                  (Or.inr ⟨d, hd, hd_not_SD⟩)
                  (Or.inl ⟨a0, fun h ↦ Set.disjoint_left.mp hdAC0 ha0 h.1⟩)
                  (fun x ⟨hxC0, hnxSC⟩ y hy hxy ↦ by
                    rcases hYc y with hyB | hyD
                    · exact hC0B0 x hxC0 y hyB hxy
                    · by_cases hySD : y ∈ SD
                      · exact hC0nSC_miss_SD x hxC0 hnxSC y hySD hxy
                      · exact hy ⟨hyD, hySD⟩)
                  (fun x hx y ⟨hyD0, hnySD⟩ hxy ↦ by
                    rcases hXc x with hxA | hxC0 | hxC1
                    · exact hA0D0 x hxA y hyD0 hxy
                    · by_cases hxSC : x ∈ SC
                      · exact hSC_miss_nSD x hxSC y hyD0 hnySD hxy
                      · exact hx ⟨hxC0, hxSC⟩
                    · exact hnSD_noC1 x hxC1 y hyD0 hnySD hxy)
                  hprime.1 : False).elim
        -- Therefore `C0` hits ALL of `D0` (every `c ∈ C0` hits `d1` since `c0` hits all of `D0`,
        -- wait: if some `c' ∈ C0` misses `d1`, `c'` misses `d2'`, and `c'` misses every `d ∈ D0`?
        -- Wait: we only need `C0 × D0` is COMPLETE, so check `∀ c ∈ C0, G.Adj c d1`!)
        have hC0_all_d1 : ∀ c ∈ C0, G.Adj c d1 := by
          intro c hc; by_contra hncd1
          -- `c` has a neighbor `y` in `G` (`y ∈ D0`); `c0` hits `y`, `d1`, `d2'`; `c` misses `d1,
          -- d2'`
          obtain ⟨y, hcy⟩ := exists_adj_right hprime.1 c
          rcases hYc y with hyB | hyD
          · exact hC0B0 c hc y hyB hcy
          · have hc0y : G.Adj c0 y := hC0_hit_all_D0 c0 hc0 hc0d1 y hyD
            have hncd2' : ¬G.Adj c d2' := fun h ↦ hncd1 (hC0_d2_to_d1 c hc h)
            by_cases hcMy : G.Adj cM y
            · exact hfreeS (hasS123_right (y0 := y) (y1 := d2') (y2 := b0)
                (x0 := c) (x1 := c0) (x2 := cM) (x3 := a0)
                hcy hc0y hcMy (hA0D0 a0 ha0 y hyD)
                hncd2' hc0d2' hncMd2' (hA0D0 a0 ha0 d2' hd2')
                (hC0B0 c hc b0 hb0) (hC0B0 c0 hc0 b0 hb0) (hC1B0 cM hcM b0 hb0) ha0b0)
            · exact hfreeP7 (hasP7_left (x0 := a0) (x1 := cM) (x2 := c0) (x3 := c)
                (y0 := b0) (y1 := d1) (y2 := y)
                ha0b0 (hA0D0 a0 ha0 d1 hd1) (hA0D0 a0 ha0 y hyD)
                (hC1B0 cM hcM b0 hb0) hcMd1 hcMy
                (hC0B0 c0 hc0 b0 hb0) hc0d1 hc0y
                (hC0B0 c hc b0 hb0) hncd1 hcy)
        -- Now `C0 × D0` is COMPLETE and `(A0 ∪ C1) × B0` is COMPLETE → `G.bipCompl` is
        -- disconnected!
        exact not_connected_of_split (G := G.bipCompl) (A := C0) (B := B0)
          (Or.inl hC0) (Or.inl hA0 |> fun h ↦ h.imp (fun ⟨x, hx⟩ ↦ ⟨x,
            fun hC ↦ Set.disjoint_left.mp hdAC0 hx hC⟩) id)
          (fun x hx y hy hnxy ↦ by
            rcases hYc y with hyB | hyD
            · exact hy hyB
            · exact hnxy (hC0_hit_all_D0 x hx (hC0_all_d1 x hx) y hyD))
          (fun x hx y hy hnxy ↦ by
            have hy_eq : y = b0 := hB0_two y hy b0 hb0
            rw [hy_eq] at hnxy
            rcases hXc x with hxA | hxC0 | hxC1
            · obtain ⟨b', hxb'⟩ := exists_adj_right hprime.1 x
              rcases hYc b' with hb'B | hb'D
              · rw [hB0_two b' hb'B b0 hb0] at hxb'; exact hnxy hxb'
              · exact hA0D0 x hxA b' hb'D hxb'
            · exact hx hxC0
            · exact hnxy (hC1B0 x hxC1 b0 hb0))
          hprime.2.1
    -- Finally handle `A i1 = ∅`, `C i1 = ∅`, or BOTH nonempty!
    by_cases hA1e : A i1 = ∅
    · have hC1ne : (C i1).Nonempty := by
        rcases hneL i1 (by dsimp [i1]; omega) with h | h | h | h
        · rw [hA1e] at h; exact (Set.not_nonempty_empty h).elim
        · rw [hB1e] at h; exact (Set.not_nonempty_empty h).elim
        · exact h
        · rw [hD1e] at h; exact (Set.not_nonempty_empty h).elim
      exact hkill_one_empty (A i0) (C i0) (C i1) (B i0) (D i0) hA0ne hB0ne hC0ne hD0ne hC1ne
        (fun x ↦ by
          rcases hX0 x with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · rw [hA1e] at h; exact h.elim
          · exact Or.inr (Or.inr h))
        hY0 (hdisjAC i0 i0) (hdisjAC i0 i1) (hdisjC h01lt.ne) (hdisjBD i0 i0)
        (hb2B i0) (hb2D i0) (hb5le i0 i0 le_rfl).1 (hb5le i0 i0 le_rfl).2
        (hb5gt i1 i0 h01lt).2 hC1_miss
    · by_cases hC1e : C i1 = ∅
      · have hA1ne : (A i1).Nonempty := Set.nonempty_iff_ne_empty.mpr hA1e
        exact hkill_one_empty (C i0) (A i0) (A i1) (D i0) (B i0) hC0ne hD0ne hA0ne hB0ne hA1ne
          (fun x ↦ by
            rcases hX0 x with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · rw [hC1e] at h; exact h.elim)
          (fun y ↦ (hY0 y).symm) (hdisjAC i0 i0).symm (hdisjAC i1 i0).symm (hdisjA h01lt.ne)
          (hdisjBD i0 i0).symm (hb2D i0) (hb2B i0) (hb5le i0 i0 le_rfl).2 (hb5le i0 i0 le_rfl).1
          (hb5gt i1 i0 h01lt).1 hA1_miss
      · -- Both `A i1` and `C i1` are nonempty!
        have hA1ne : (A i1).Nonempty := Set.nonempty_iff_ne_empty.mpr hA1e
        have hC1ne : (C i1).Nonempty := Set.nonempty_iff_ne_empty.mpr hC1e
        -- Helper: if some `c1 ∈ C i1` hits `D i0`, then `C i0 × D i0` is complete!
        have hcomp_of_cross : ∀ (A0 C0 A1 C1 : Set X) (B0 D0 : Set Y),
            A1.Nonempty → (∀ y : Y, y ∈ B0 ∨ y ∈ D0) →
            (∀ y ∈ B0, ∃ x ∈ A0, G.Adj x y) → (∀ y ∈ D0, ∃ x ∈ C0, G.Adj x y) →
            (∀ x ∈ A0, ∀ y ∈ D0, ¬G.Adj x y) → (∀ x ∈ C0, ∀ y ∈ B0, ¬G.Adj x y) →
            (∀ x ∈ A1, ∀ y ∈ D0, G.Adj x y) → (∀ x ∈ C1, ∀ y ∈ B0, G.Adj x y) →
            (∀ a1 ∈ A1, ∃ b0 ∈ B0, ¬G.Adj a1 b0) → (∀ c1 ∈ C1, ∃ d0 ∈ D0, ¬G.Adj c1 d0) →
            (∃ c1 ∈ C1, ∃ d1 ∈ D0, G.Adj c1 d1) →
            ∀ c0 ∈ C0, ∀ d0 ∈ D0, G.Adj c0 d0 := by
          intro A0 C0 A1 C1 B0 D0 hA1 hYcov h2B0 h2D0 hA0D0 hC0B0 hA1D0 hC1B0 hA1m hC1m
            ⟨c1, hc1, d1, hd1, hc1d1⟩
          obtain ⟨a1, ha1⟩ := hA1
          obtain ⟨b0, hb0, hna1b0⟩ := hA1m a1 ha1
          obtain ⟨a0, ha0, ha0b0⟩ := h2B0 b0 hb0
          obtain ⟨d2, hd2, hnc1d2⟩ := hC1m c1 hc1
          have hC0_d1_to_d2 : ∀ c0 ∈ C0, G.Adj c0 d1 → ∀ d' ∈ D0, ¬G.Adj c1 d' → G.Adj c0 d' := by
            intro c0 hc0 hc0d1 d' hd' hnc1d'; by_contra hnc0d'
            exact hfreeS (hasS123_right (y0 := d1) (y1 := d') (y2 := b0)
              (x0 := c0) (x1 := a1) (x2 := c1) (x3 := a0)
              hc0d1 (hA1D0 a1 ha1 d1 hd1) hc1d1 (hA0D0 a0 ha0 d1 hd1)
              hnc0d' (hA1D0 a1 ha1 d' hd') hnc1d' (hA0D0 a0 ha0 d' hd')
              (hC0B0 c0 hc0 b0 hb0) hna1b0 (hC1B0 c1 hc1 b0 hb0) ha0b0)
          obtain ⟨c0_w, hc0_w, hc0_wd1⟩ := h2D0 d1 hd1
          have hC0_d2_to_d1 : ∀ d' ∈ D0, ¬G.Adj c1 d' → ∀ c0' ∈ C0, G.Adj c0' d' →
            G.Adj c0' d1 := by
            intro d' hd' hnc1d' c0' hc0' hc0'd'; by_contra hnc0'd1
            exact hfreeP7 (hasP7_left (x0 := a0) (x1 := c1) (x2 := c0_w) (x3 := c0')
              (y0 := b0) (y1 := d1) (y2 := d')
              ha0b0 (hA0D0 a0 ha0 d1 hd1) (hA0D0 a0 ha0 d' hd')
              (hC1B0 c1 hc1 b0 hb0) hc1d1 hnc1d'
              (hC0B0 c0_w hc0_w b0 hb0) hc0_wd1 (hC0_d1_to_d2 c0_w hc0_w hc0_wd1 d' hd' hnc1d')
              (hC0B0 c0' hc0' b0 hb0) hnc0'd1 hc0'd')
          have hC0_same : ∀ d ∈ D0, ∀ c0 ∈ C0, G.Adj c0 d → G.Adj c0 d1 := by
            intro d hd c0 hc0 hc0d
            by_cases hc1d : G.Adj c1 d
            · by_contra hnc0d1
              have hnc0d2 : ¬G.Adj c0 d2 := fun h ↦ hnc0d1 (hC0_d2_to_d1 d2 hd2 hnc1d2 c0 hc0 h)
              exact hfreeS (hasS123_right (y0 := d) (y1 := d2) (y2 := b0)
                (x0 := c0) (x1 := a1) (x2 := c1) (x3 := a0)
                hc0d (hA1D0 a1 ha1 d hd) hc1d (hA0D0 a0 ha0 d hd)
                hnc0d2 (hA1D0 a1 ha1 d2 hd2) hnc1d2 (hA0D0 a0 ha0 d2 hd2)
                (hC0B0 c0 hc0 b0 hb0) hna1b0 (hC1B0 c1 hc1 b0 hb0) ha0b0)
            · exact hC0_d2_to_d1 d hd hc1d c0 hc0 hc0d
          have hC0_all_d1 : ∀ c0 ∈ C0, G.Adj c0 d1 := by
            intro c0 hc0
            obtain ⟨y, hcy⟩ := exists_adj_right hprime.1 c0
            rcases hYcov y with hyB | hyD
            · exact (hC0B0 c0 hc0 y hyB hcy).elim
            · exact hC0_same y hyD c0 hc0 hcy
          intro c0 hc0 d0 hd0
          by_cases hc1d0 : G.Adj c1 d0
          · by_contra hnc0d0
            obtain ⟨c0', hc0', hc0'd0⟩ := h2D0 d0 hd0
            exact hfreeP7 (hasP7_left (x0 := a0) (x1 := c1) (x2 := c0') (x3 := c0)
              (y0 := b0) (y1 := d0) (y2 := d2)
              ha0b0 (hA0D0 a0 ha0 d0 hd0) (hA0D0 a0 ha0 d2 hd2)
              (hC1B0 c1 hc1 b0 hb0) hc1d0 hnc1d2
              (hC0B0 c0' hc0' b0 hb0) hc0'd0
                (hC0_d1_to_d2 c0' hc0' (hC0_all_d1 c0' hc0') d2 hd2 hnc1d2)
              (hC0B0 c0 hc0 b0 hb0) hnc0d0
                (hC0_d1_to_d2 c0 hc0 (hC0_all_d1 c0 hc0) d2 hd2 hnc1d2))
          · exact hC0_d1_to_d2 c0 hc0 (hC0_all_d1 c0 hc0) d0 hd0 hc1d0
        -- Check whether `C1 × D0` has an edge and whether `A1 × B0` has an edge
        by_cases hC1D0_e : ∃ c1 ∈ C i1, ∃ d1 ∈ D i0, G.Adj c1 d1
        · have hC0D0_all : ∀ c0 ∈ C i0, ∀ d0 ∈ D i0, G.Adj c0 d0 :=
            hcomp_of_cross (A i0) (C i0) (A i1) (C i1) (B i0) (D i0) hA1ne hY0
              (hb2B i0) (hb2D i0) (hb5le i0 i0 le_rfl).1 (hb5le i0 i0 le_rfl).2
              (hb5gt i1 i0 h01lt).1 (hb5gt i1 i0 h01lt).2 hA1_miss hC1_miss hC1D0_e
          by_cases hA1B0_e : ∃ a1 ∈ A i1, ∃ b1 ∈ B i0, G.Adj a1 b1
          · have hA0B0_all : ∀ a0 ∈ A i0, ∀ b0 ∈ B i0, G.Adj a0 b0 :=
              hcomp_of_cross (C i0) (A i0) (C i1) (A i1) (D i0) (B i0) hC1ne
                (fun y ↦ (hY0 y).symm)
                (hb2D i0) (hb2B i0) (hb5le i0 i0 le_rfl).2 (hb5le i0 i0 le_rfl).1
                (hb5gt i1 i0 h01lt).2 (hb5gt i1 i0 h01lt).1 hC1_miss hA1_miss hA1B0_e
            -- Both `A0 ∪ C1` complete to `B0` AND `C0 ∪ A1` complete to `D0` → `bipCompl`
            -- disconnected!
            exact not_connected_of_split (G := G.bipCompl) (A := A i0 ∪ C i1) (B := D i0)
              (Or.inl (hA0ne.mono Set.subset_union_left))
              (Or.inl ⟨hC0ne.some, by
                rintro (h | h)
                · exact Set.disjoint_left.mp (hdisjAC i0 i0) h hC0ne.some_mem
                · exact Set.disjoint_left.mp (hdisjC h01lt.ne) hC0ne.some_mem h⟩)
              (fun x hx y hy hnxy ↦ by
                rcases hY0 y with hyB | hyD
                · rcases hx with hxA0 | hxC1
                  · exact hnxy (hA0B0_all x hxA0 y hyB)
                  · exact hnxy ((hb5gt i1 i0 h01lt).2 x hxC1 y hyB)
                · exact hy hyD)
              (fun x hx y hy hnxy ↦ by
                rcases hX0 x with hxA0 | hxC0 | hxA1 | hxC1
                · exact hx (Or.inl hxA0)
                · exact hnxy (hC0D0_all x hxC0 y hy)
                · exact hnxy ((hb5gt i1 i0 h01lt).1 x hxA1 y hy)
                · exact hx (Or.inr hxC1))
              hprime.2.1
          · -- `A1 × B0` empty: every `a1 ∈ A i1` is a twin of `c0 ∈ C i0` (nbhd `D i0`)!
            push Not at hA1B0_e
            obtain ⟨a1, ha1⟩ := hA1ne
            obtain ⟨c0, hc0⟩ := hC0ne
            have heq : a1 = c0 := hprime.2.2.1.1 a1 c0 fun y ↦ by
              rcases hY0 y with hyB | hyD
              · exact iff_of_false (hA1B0_e a1 ha1 y hyB) ((hb5le i0 i0 le_rfl).2 c0 hc0 y hyB)
              · exact iff_of_true ((hb5gt i1 i0 h01lt).1 a1 ha1 y hyD) (hC0D0_all c0 hc0 y hyD)
            exact Set.disjoint_left.mp (hdisjAC i1 i0) ha1 (heq ▸ hc0)
        · -- `C1 × D0` empty
          push Not at hC1D0_e
          by_cases hA1B0_e : ∃ a1 ∈ A i1, ∃ b1 ∈ B i0, G.Adj a1 b1
          · have hA0B0_all : ∀ a0 ∈ A i0, ∀ b0 ∈ B i0, G.Adj a0 b0 :=
              hcomp_of_cross (C i0) (A i0) (C i1) (A i1) (D i0) (B i0) hC1ne
                (fun y ↦ (hY0 y).symm)
                (hb2D i0) (hb2B i0) (hb5le i0 i0 le_rfl).2 (hb5le i0 i0 le_rfl).1
                (hb5gt i1 i0 h01lt).2 (hb5gt i1 i0 h01lt).1 hC1_miss hA1_miss hA1B0_e
            obtain ⟨c1, hc1⟩ := hC1ne
            obtain ⟨a0, ha0⟩ := hA0ne
            have heq : c1 = a0 := hprime.2.2.1.1 c1 a0 fun y ↦ by
              rcases hY0 y with hyB | hyD
              · exact iff_of_true ((hb5gt i1 i0 h01lt).2 c1 hc1 y hyB) (hA0B0_all a0 ha0 y hyB)
              · exact iff_of_false (hC1D0_e c1 hc1 y hyD) ((hb5le i0 i0 le_rfl).1 a0 ha0 y hyD)
            exact Set.disjoint_left.mp (hdisjAC i0 i1) ha0 (heq ▸ hc1)
          · -- Both `C1 × D0` and `A1 × B0` empty → `(A0 ∪ C1, B0)` disconnected!
            push Not at hA1B0_e
            exact not_connected_of_split (A := A i0 ∪ C i1) (B := B i0)
              (Or.inl (hA0ne.mono Set.subset_union_left))
              (Or.inl ⟨hC0ne.some, by
                rintro (h | h)
                · exact Set.disjoint_left.mp (hdisjAC i0 i0) h hC0ne.some_mem
                · exact Set.disjoint_left.mp (hdisjC h01lt.ne) hC0ne.some_mem h⟩)
              (fun x hx y hy hxy ↦ by
                rcases hY0 y with hyB | hyD
                · exact hy hyB
                · rcases hx with hxA0 | hxC1
                  · exact (hb5le i0 i0 le_rfl).1 x hxA0 y hyD hxy
                  · exact hC1D0_e x hxC1 y hyD hxy)
              (fun x hx y hy hxy ↦ by
                rcases hX0 x with hxA0 | hxC0 | hxA1 | hxC1
                · exact hx (Or.inl hxA0)
                · exact (hb5le i0 i0 le_rfl).2 x hxC0 y hy hxy
                · exact hA1B0_e x hxA1 y hy hxy
                · exact hx (Or.inr hxC1))
              hprime.1

/-- No finite bipartite-prime colored bipartite graph with nonempty parts is simultaneously
$P_7$-free and $S_{1,2,3}$-free. -/
theorem not_isBipPrime_of_p7_free_s123_free {X Y : Type*} [Finite X] [Finite Y]
    [Nonempty X] [Nonempty Y] {G : ColoredBipartiteGraph X Y}
    (hfreeP7 : ¬HasInducedBipartiteSubgraph bipartitePath7 G)
    (hfreeS : ¬HasInducedBipartiteSubgraph subdividedClawS123 G) :
    ¬G.IsBipPrime := by
  intro hprime
  obtain ⟨k, hk, hdec⟩ :=
    lozin_zamaraev_p7_free_chain_decomposition_proof G hfreeP7 hprime.1 hprime.2.1
  rcases hdec with (hL | hR) | (hbL | hbR)
  · exact not_hasSideChainDecomposition_of_prime hfreeP7 hfreeS hprime hk hL
  · exact not_hasSideChainDecomposition_of_prime (not_hasP7_swap hfreeP7)
      (not_hasS123_swap hfreeS) hprime.swap hk hR
  · exact not_hasSideChainDecomposition_of_prime (not_hasP7_bipCompl hfreeP7)
      (not_hasS123_bipCompl hfreeS) hprime.bipCompl hk hbL
  · exact not_hasSideChainDecomposition_of_prime (not_hasP7_swap (not_hasP7_bipCompl hfreeP7))
      (not_hasS123_swap (not_hasS123_bipCompl hfreeS)) hprime.bipCompl.swap hk hbR

end PaperLib.SimpleGraph
