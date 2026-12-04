module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteSwitch

/-!
# Alternating Cycle Transformers and Bipartite Equal-Degree Transformers

Builds alternating `2L`-cycle transformers (`2 ≤ L`) and bipartite equal-degree transformers on top
of `SimpleGraph.exists_switch_transformer`.

## Main declarations

* `SimpleGraph.cycleE1`, `SimpleGraph.cycleE2`: the two matchings of an alternating `2L`-cycle.
* `SimpleGraph.exists_cycle_transformer`: alternating `2L`-cycle transformer (`2 ≤ L`).
* `SimpleGraph.exists_bipartite_transformer`: bipartite transformer matching any two edge-disjoint
  subgraphs between `P i` and `P j` with identical vertex cross-degrees.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Graph Helpers, Alternating Cycles, and Cycle Transformers -/

section CycleAndBipartite

/-- Two single-edge graphs are disjoint whenever their unordered endpoints differ. -/
private lemma disjoint_edgeGraph {V : Type*} {a b c d : V}
    (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) :
    Disjoint (edgeGraph a b) (edgeGraph c d) :=
  disjoint_iff_not_adj.mpr fun _ _ ⟨hp, hq⟩ ↦ by
    rcases hp.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hq.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- First matching of a `2L`-cycle: edges `(x t, y t)`. -/
def cycleE1 {V : Type*} {L : ℕ} (x y : Fin L → V) : SimpleGraph V :=
  (Finset.univ : Finset (Fin L)).sup fun t ↦ edgeGraph (x t) (y t)

/-- Second matching of a `2L`-cycle: edges `(x ((t + 1) % L), y t)`. -/
def cycleE2 {V : Type*} {L : ℕ} (hL : 0 < L) (x y : Fin L → V) : SimpleGraph V :=
  (Finset.univ : Finset (Fin L)).sup fun t ↦
    edgeGraph (x ⟨(t.1 + 1) % L, Nat.mod_lt _ hL⟩) (y t)

/-- Size of `(F ∪ W) ∩ Pk` is bounded by `#(F ∩ Pk) + #(W ∩ Pk)`. -/
private lemma card_union_inter_le {V : Type*} [DecidableEq V] (F W P : Finset V) :
    ((F ∪ W) ∩ P).card ≤ (F ∩ P).card + (W ∩ P).card := by
  rw [Finset.union_inter_distrib_right]
  exact Finset.card_union_le _ _

/-- Size of `(insert q F) ∩ Pk` is bounded by `#(F ∩ Pk) + 1`. -/
private lemma card_insert_inter_le {V : Type*} [DecidableEq V] (q : V) (F P : Finset V) :
    ((insert q F) ∩ P).card ≤ (F ∩ P).card + 1 := by
  have hsub : (insert q F) ∩ P ⊆ insert q (F ∩ P) := fun x hx ↦ by
    rcases Finset.mem_inter.mp hx with ⟨hx1, hxP⟩
    rcases Finset.mem_insert.mp hx1 with rfl | hxF
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxF, hxP⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Helper: `6`-cycle transformer (`L = 3`) using one fresh common neighbor `q` and three
`K_{2, 2}` switch transformers. -/
private lemma exists_six_cycle_transformer {r n : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η)
    {G : SimpleGraph (Fin r × Fin n)} [DecidableRel G.Adj]
    (hmin : (1 - 1 / ((r : ℝ) + 1) + η) * (n : ℝ) ≤
      (G.multipartiteMinDegree (multipartitePart r n) : ℝ))
    (hsw : ∀ (F : Finset (Fin r × Fin n)),
      (∀ k : Fin r, ((F ∩ multipartitePart r n k).card : ℝ) ≤ (η / 2) * (n : ℝ)) →
      ∀ {i j : Fin r}, i ≠ j →
      ∀ {u₁ u₂ v₁ v₂ : Fin r × Fin n},
        u₁ ∈ multipartitePart r n i → u₂ ∈ multipartitePart r n i → u₁ ≠ u₂ →
        v₁ ∈ multipartitePart r n j → v₂ ∈ multipartitePart r n j → v₁ ≠ v₂ →
        G.Adj u₁ v₁ → G.Adj u₁ v₂ → G.Adj u₂ v₁ → G.Adj u₂ v₂ →
      ∃ (S : SimpleGraph (Fin r × Fin n)) (W : Finset (Fin r × Fin n)),
        S ≤ G ∧ Disjoint W F ∧
        (∀ k : Fin r, (W ∩ multipartitePart r n k).card ≤ 2 * r) ∧
        (∀ a b, S.Adj a b → (a ∈ W ∨ b ∈ W) ∧
          (a ∈ W ∨ a = u₁ ∨ a = u₂ ∨ a = v₁ ∨ a = v₂) ∧
          (b ∈ W ∨ b = u₁ ∨ b = u₂ ∨ b = v₁ ∨ b = v₂)) ∧
        Disjoint S (edgeGraph u₁ v₁ ⊔ edgeGraph u₂ v₂) ∧
        Disjoint S (edgeGraph u₁ v₂ ⊔ edgeGraph u₂ v₁) ∧
        (edgeGraph u₁ v₁ ⊔ edgeGraph u₂ v₂ ⊔ S).HasPureCliqueDecomp r ∧
        (edgeGraph u₁ v₂ ⊔ edgeGraph u₂ v₁ ⊔ S).HasPureCliqueDecomp r)
    {F : Finset (Fin r × Fin n)}
    (hF : ∀ k : Fin r, ((F ∩ multipartitePart r n k).card : ℝ) + ((6 * r + 1 : ℕ) : ℝ) ≤
      (η / 2) * (n : ℝ))
    {i j : Fin r} (hij : i ≠ j)
    {x₀ x₁ x₂ y₀ y₁ y₂ : Fin r × Fin n}
    (hx0 : x₀ ∈ multipartitePart r n i) (hx1 : x₁ ∈ multipartitePart r n i)
    (hx2 : x₂ ∈ multipartitePart r n i)
    (hx01 : x₀ ≠ x₁) (hx12 : x₁ ≠ x₂) (hx20 : x₂ ≠ x₀)
    (hy0 : y₀ ∈ multipartitePart r n j) (hy1 : y₁ ∈ multipartitePart r n j)
    (hy2 : y₂ ∈ multipartitePart r n j)
    (hxF : x₀ ∈ F ∧ x₁ ∈ F ∧ x₂ ∈ F) (hyF : y₀ ∈ F ∧ y₁ ∈ F ∧ y₂ ∈ F)
    (he00 : G.Adj x₀ y₀) (he11 : G.Adj x₁ y₁) (he22 : G.Adj x₂ y₂)
    (he10 : G.Adj x₁ y₀) (he21 : G.Adj x₂ y₁) (he02 : G.Adj x₀ y₂) :
    ∃ (S : SimpleGraph (Fin r × Fin n)) (W : Finset (Fin r × Fin n)),
      S ≤ G ∧ Disjoint W F ∧
      (∀ k : Fin r, (W ∩ multipartitePart r n k).card ≤ 6 * r + 1) ∧
      (∀ a b, S.Adj a b → (a ∈ W ∨ b ∈ W) ∧ a ∈ W ∪ F ∧ b ∈ W ∪ F) ∧
      (edgeGraph x₀ y₀ ⊔ edgeGraph x₁ y₁ ⊔ edgeGraph x₂ y₂ ⊔ S).HasPureCliqueDecomp r ∧
      (edgeGraph x₁ y₀ ⊔ edgeGraph x₂ y₁ ⊔ edgeGraph x₀ y₂ ⊔ S).HasPureCliqueDecomp r := by
  have hn1 : 1 ≤ (η / 2) * (n : ℝ) := by
    have h0 := hF ⟨0, by omega⟩
    have h6r : (1 : ℝ) ≤ ((6 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 6 * r + 1 by omega)
    have hnn : (0 : ℝ) ≤ ((F ∩ multipartitePart r n ⟨0, by omega⟩).card : ℝ) := Nat.cast_nonneg _
    linarith
  have hF_le : ∀ k, ((F ∩ multipartitePart r n k).card : ℝ) ≤ (η / 2) * (n : ℝ) := fun k ↦ by
    have h1 := hF k; have h2 : (0 : ℝ) ≤ ((6 * r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  let Sx : Finset (Fin r × Fin n) := {x₀, x₁, x₂}
  have hSx_card : Sx.card ≤ r + 1 := by
    have h1 : Sx.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (by simp)) 1)
    omega
  have hSx_out : ∀ u ∈ Sx, u.1 ≠ j := fun u hu ↦ by
    simp only [Sx, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact (mem_multipartitePart_iff.mp hx0).symm ▸ hij
    · exact (mem_multipartitePart_iff.mp hx1).symm ▸ hij
    · exact (mem_multipartitePart_iff.mp hx2).symm ▸ hij
  obtain ⟨q, hq_mem, hq_adj⟩ :=
    exists_commonNeighbor_outside hr hη hn1 hmin j F Sx (hF_le j) hSx_card hSx_out
  rcases Finset.mem_sdiff.mp hq_mem with ⟨hqP, hqF⟩
  have hq0 : G.Adj x₀ q := hq_adj x₀ (by simp [Sx])
  have hq1 : G.Adj x₁ q := hq_adj x₁ (by simp [Sx])
  have hq2 : G.Adj x₂ q := hq_adj x₂ (by simp [Sx])
  have hqy0 : y₀ ≠ q := fun h ↦ hqF (h ▸ hyF.1)
  have hqy1 : y₁ ≠ q := fun h ↦ hqF (h ▸ hyF.2.1)
  have hqy2 : y₂ ≠ q := fun h ↦ hqF (h ▸ hyF.2.2)
  let F₀ := insert q F
  have hF₀_card : ∀ k, ((F₀ ∩ multipartitePart r n k).card : ℝ) ≤ (η / 2) * (n : ℝ) := fun k ↦ by
    have h1 : ((F₀ ∩ multipartitePart r n k).card : ℝ) ≤
        ((F ∩ multipartitePart r n k).card : ℝ) + 1 := by
      exact_mod_cast card_insert_inter_le q F (multipartitePart r n k)
    have h2 := hF k; push_cast at h2; linarith
  obtain ⟨S₀, W₀, hS₀_le, hW₀_d, hW₀_c, hS₀_s, _, _, hS₀_l, hS₀_r⟩ :=
    hsw F₀ hF₀_card hij hx0 hx1 hx01 hy0 hqP hqy0 he00 hq0 he10 hq1
  let F₁ := F₀ ∪ W₀
  have hF₁_card : ∀ k, ((F₁ ∩ multipartitePart r n k).card : ℝ) ≤ (η / 2) * (n : ℝ) := fun k ↦ by
    have h1 : ((F₁ ∩ multipartitePart r n k).card : ℝ) ≤
        ((F ∩ multipartitePart r n k).card : ℝ) + 1 + 2 * (r : ℝ) := by
      have := (card_union_inter_le F₀ W₀ (multipartitePart r n k)).trans
        (Nat.add_le_add (card_insert_inter_le q F _) (hW₀_c k))
      exact_mod_cast this
    have h2 := hF k; push_cast at h2; linarith
  obtain ⟨S₁, W₁, hS₁_le, hW₁_d, hW₁_c, hS₁_s, _, _, hS₁_l, hS₁_r⟩ :=
    hsw F₁ hF₁_card hij hx1 hx2 hx12 hy1 hqP hqy1 he11 hq1 he21 hq2
  let F₂ := F₁ ∪ W₁
  have hF₂_card : ∀ k, ((F₂ ∩ multipartitePart r n k).card : ℝ) ≤ (η / 2) * (n : ℝ) := fun k ↦ by
    have h1 : ((F₂ ∩ multipartitePart r n k).card : ℝ) ≤
        ((F ∩ multipartitePart r n k).card : ℝ) + 1 + 4 * (r : ℝ) := by
      have ha := (card_union_inter_le F₁ W₁ (multipartitePart r n k)).trans
        (Nat.add_le_add ((card_union_inter_le F₀ W₀ _).trans
          (Nat.add_le_add (card_insert_inter_le q F _) (hW₀_c k))) (hW₁_c k))
      have hb : (F ∩ multipartitePart r n k).card + 1 + 2 * r + 2 * r =
          (F ∩ multipartitePart r n k).card + 1 + 4 * r := by omega
      rw [hb] at ha; exact_mod_cast ha
    have h2 := hF k; push_cast at h2; linarith
  obtain ⟨S₂, W₂, hS₂_le, hW₂_d, hW₂_c, hS₂_s, _, _, hS₂_l, hS₂_r⟩ :=
    hsw F₂ hF₂_card hij hx2 hx0 hx20 hy2 hqP hqy2 he22 hq2 he02 hq0
  let W := insert q (W₀ ∪ W₁ ∪ W₂)
  let S := S₀ ⊔ S₁ ⊔ S₂ ⊔ edgeGraph x₀ q ⊔ edgeGraph x₁ q ⊔ edgeGraph x₂ q
  have hW_d : Disjoint W F := by
    refine Finset.disjoint_left.mpr fun w hw hwF ↦ ?_
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hqF hwF
    · rcases Finset.mem_union.mp hw' with hw01 | hw2
      · rcases Finset.mem_union.mp hw01 with hw0 | hw1
        · exact Finset.disjoint_left.mp hW₀_d hw0 (Finset.mem_insert_of_mem hwF)
        · exact Finset.disjoint_left.mp hW₁_d hw1
            (Finset.mem_union_left _ (Finset.mem_insert_of_mem hwF))
      · exact Finset.disjoint_left.mp hW₂_d hw2
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hwF)))
  have hW_c : ∀ k, (W ∩ multipartitePart r n k).card ≤ 6 * r + 1 := fun k ↦ by
    have h1 := card_insert_inter_le q (W₀ ∪ W₁ ∪ W₂) (multipartitePart r n k)
    have h2 := card_union_inter_le (W₀ ∪ W₁) W₂ (multipartitePart r n k)
    have h3 := card_union_inter_le W₀ W₁ (multipartitePart r n k)
    have c0 := hW₀_c k; have c1 := hW₁_c k; have c2 := hW₂_c k
    dsimp only [W]; omega
  have hW0_W : ∀ w ∈ W₀, w ∈ W := fun w hw ↦
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hw))
  have hW1_W : ∀ w ∈ W₁, w ∈ W := fun w hw ↦
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hw))
  have hW2_W : ∀ w ∈ W₂, w ∈ W := fun w hw ↦
    Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)
  have hq_W : q ∈ W := Finset.mem_insert_self _ _
  have hS_le : S ≤ G :=
    sup_le (sup_le (sup_le (sup_le (sup_le hS₀_le hS₁_le) hS₂_le)
      (edgeGraph_le_of_adj hq0)) (edgeGraph_le_of_adj hq1)) (edgeGraph_le_of_adj hq2)
  have hS_s : ∀ a b, S.Adj a b → (a ∈ W ∨ b ∈ W) ∧ a ∈ W ∪ F ∧ b ∈ W ∪ F := by
    intro a b h
    simp only [S, sup_adj] at h
    rcases h with (((((h0 | h1) | h2) | h3) | h4) | h5)
    · have hs := hS₀_s a b h0
      refine ⟨hs.1.elim (fun ha ↦ Or.inl (hW0_W a ha)) (fun hb ↦ Or.inr (hW0_W b hb)), ?_, ?_⟩
      · rcases hs.2.1 with h | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (hW0_W _ h)
        · exact Finset.mem_union_right _ hxF.1
        · exact Finset.mem_union_right _ hxF.2.1
        · exact Finset.mem_union_right _ hyF.1
        · exact Finset.mem_union_left _ hq_W
      · rcases hs.2.2 with h | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (hW0_W _ h)
        · exact Finset.mem_union_right _ hxF.1
        · exact Finset.mem_union_right _ hxF.2.1
        · exact Finset.mem_union_right _ hyF.1
        · exact Finset.mem_union_left _ hq_W
    · have hs := hS₁_s a b h1
      refine ⟨hs.1.elim (fun ha ↦ Or.inl (hW1_W a ha)) (fun hb ↦ Or.inr (hW1_W b hb)), ?_, ?_⟩
      · rcases hs.2.1 with h | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (hW1_W _ h)
        · exact Finset.mem_union_right _ hxF.2.1
        · exact Finset.mem_union_right _ hxF.2.2
        · exact Finset.mem_union_right _ hyF.2.1
        · exact Finset.mem_union_left _ hq_W
      · rcases hs.2.2 with h | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (hW1_W _ h)
        · exact Finset.mem_union_right _ hxF.2.1
        · exact Finset.mem_union_right _ hxF.2.2
        · exact Finset.mem_union_right _ hyF.2.1
        · exact Finset.mem_union_left _ hq_W
    · have hs := hS₂_s a b h2
      refine ⟨hs.1.elim (fun ha ↦ Or.inl (hW2_W a ha)) (fun hb ↦ Or.inr (hW2_W b hb)), ?_, ?_⟩
      · rcases hs.2.1 with h | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (hW2_W _ h)
        · exact Finset.mem_union_right _ hxF.2.2
        · exact Finset.mem_union_right _ hxF.1
        · exact Finset.mem_union_right _ hyF.2.2
        · exact Finset.mem_union_left _ hq_W
      · rcases hs.2.2 with h | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (hW2_W _ h)
        · exact Finset.mem_union_right _ hxF.2.2
        · exact Finset.mem_union_right _ hxF.1
        · exact Finset.mem_union_right _ hyF.2.2
        · exact Finset.mem_union_left _ hq_W
    · rcases h3.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inr hq_W, Finset.mem_union_right _ hxF.1, Finset.mem_union_left _ hq_W⟩
      · exact ⟨Or.inl hq_W, Finset.mem_union_left _ hq_W, Finset.mem_union_right _ hxF.1⟩
    · rcases h4.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inr hq_W, Finset.mem_union_right _ hxF.2.1, Finset.mem_union_left _ hq_W⟩
      · exact ⟨Or.inl hq_W, Finset.mem_union_left _ hq_W, Finset.mem_union_right _ hxF.2.1⟩
    · rcases h5.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inr hq_W, Finset.mem_union_right _ hxF.2.2, Finset.mem_union_left _ hq_W⟩
      · exact ⟨Or.inl hq_W, Finset.mem_union_left _ hq_W, Finset.mem_union_right _ hxF.2.2⟩
  have hne_ij : ∀ u v, u ∈ multipartitePart r n i → v ∈ multipartitePart r n j → u ≠ v :=
    fun u v hu hv h ↦ hij ((mem_multipartitePart_iff.mp hu).symm.trans
      ((congrArg Prod.fst h).trans (mem_multipartitePart_iff.mp hv)))
  have hS0_F1 : ∀ a b, S₀.Adj a b → a ∈ F₁ ∧ b ∈ F₁ := fun a b h ↦ by
    have hs := hS₀_s a b h
    have aux : ∀ z, (z ∈ W₀ ∨ z = x₀ ∨ z = x₁ ∨ z = y₀ ∨ z = q) → z ∈ F₁ := fun z hz ↦ by
      rcases hz with h | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxF.1)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxF.2.1)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hyF.1)
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    exact ⟨aux a hs.2.1, aux b hs.2.2⟩
  have hS1_F2 : ∀ a b, S₁.Adj a b → a ∈ F₂ ∧ b ∈ F₂ := fun a b h ↦ by
    have hs := hS₁_s a b h
    have aux : ∀ z, (z ∈ W₁ ∨ z = x₁ ∨ z = x₂ ∨ z = y₁ ∨ z = q) → z ∈ F₂ := fun z hz ↦ by
      rcases hz with h | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hxF.2.1))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hxF.2.2))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hyF.2.1))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    exact ⟨aux a hs.2.1, aux b hs.2.2⟩
  have hdisj_W_F : ∀ {H₁ H₂ : SimpleGraph (Fin r × Fin n)} {W' F' : Finset (Fin r × Fin n)},
      Disjoint W' F' → (∀ a b, H₁.Adj a b → a ∈ W' ∨ b ∈ W') →
      (∀ a b, H₂.Adj a b → a ∈ F' ∧ b ∈ F') → Disjoint H₁ H₂ :=
    fun hd h1 h2 ↦ disjoint_of_edge_touch_disjoint h1 fun a b hab ↦
      ⟨fun ha ↦ Finset.disjoint_left.mp hd ha (h2 a b hab).1,
       fun hb ↦ Finset.disjoint_left.mp hd hb (h2 a b hab).2⟩
  have hedge_in_F0 : ∀ {u v : Fin r × Fin n}, u ∈ F₀ → v ∈ F₀ →
      ∀ a b, (edgeGraph u v).Adj a b → a ∈ F₀ ∧ b ∈ F₀ := fun hu hv a b hab ↦ by
    rcases hab.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩
  have hedge_in_F1 : ∀ {u v : Fin r × Fin n}, u ∈ F₀ → v ∈ F₀ →
      ∀ a b, (edgeGraph u v).Adj a b → a ∈ F₁ ∧ b ∈ F₁ := fun hu hv a b hab ↦
    let ⟨ha, hb⟩ := hedge_in_F0 hu hv a b hab
    ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb⟩
  have hedge_in_F2 : ∀ {u v : Fin r × Fin n}, u ∈ F₀ → v ∈ F₀ →
      ∀ a b, (edgeGraph u v).Adj a b → a ∈ F₂ ∧ b ∈ F₂ := fun hu hv a b hab ↦
    let ⟨ha, hb⟩ := hedge_in_F1 hu hv a b hab
    ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb⟩
  have hx0F0 : x₀ ∈ F₀ := Finset.mem_insert_of_mem hxF.1
  have hx1F0 : x₁ ∈ F₀ := Finset.mem_insert_of_mem hxF.2.1
  have hx2F0 : x₂ ∈ F₀ := Finset.mem_insert_of_mem hxF.2.2
  have hy0F0 : y₀ ∈ F₀ := Finset.mem_insert_of_mem hyF.1
  have hy1F0 : y₁ ∈ F₀ := Finset.mem_insert_of_mem hyF.2.1
  have hy2F0 : y₂ ∈ F₀ := Finset.mem_insert_of_mem hyF.2.2
  have hqF0 : q ∈ F₀ := Finset.mem_insert_self _ _
  have hS0_disj_edge : ∀ {u v}, u ∈ F₀ → v ∈ F₀ → Disjoint S₀ (edgeGraph u v) := fun hu hv ↦
    hdisj_W_F hW₀_d (fun a b h ↦ (hS₀_s a b h).1) (hedge_in_F0 hu hv)
  have hS1_disj_edge : ∀ {u v}, u ∈ F₀ → v ∈ F₀ → Disjoint S₁ (edgeGraph u v) := fun hu hv ↦
    hdisj_W_F hW₁_d (fun a b h ↦ (hS₁_s a b h).1) (hedge_in_F1 hu hv)
  have hS2_disj_edge : ∀ {u v}, u ∈ F₀ → v ∈ F₀ → Disjoint S₂ (edgeGraph u v) := fun hu hv ↦
    hdisj_W_F hW₂_d (fun a b h ↦ (hS₂_s a b h).1) (hedge_in_F2 hu hv)
  have hS1_S0 : Disjoint S₁ S₀ := hdisj_W_F hW₁_d (fun a b h ↦ (hS₁_s a b h).1) hS0_F1
  have hS2_S0 : Disjoint S₂ S₀ :=
    hdisj_W_F hW₂_d (fun a b h ↦ (hS₂_s a b h).1) fun a b h ↦
      ⟨Finset.mem_union_left _ (hS0_F1 a b h).1, Finset.mem_union_left _ (hS0_F1 a b h).2⟩
  have hS2_S1 : Disjoint S₂ S₁ := hdisj_W_F hW₂_d (fun a b h ↦ (hS₂_s a b h).1) hS1_F2
  have hleft_eq : edgeGraph x₀ y₀ ⊔ edgeGraph x₁ y₁ ⊔ edgeGraph x₂ y₂ ⊔ S =
      (edgeGraph x₀ y₀ ⊔ edgeGraph x₁ q ⊔ S₀) ⊔
      (edgeGraph x₁ y₁ ⊔ edgeGraph x₂ q ⊔ S₁) ⊔
      (edgeGraph x₂ y₂ ⊔ edgeGraph x₀ q ⊔ S₂) := by dsimp only [S]; ac_rfl
  have hright_eq : edgeGraph x₁ y₀ ⊔ edgeGraph x₂ y₁ ⊔ edgeGraph x₀ y₂ ⊔ S =
      (edgeGraph x₀ q ⊔ edgeGraph x₁ y₀ ⊔ S₀) ⊔
      (edgeGraph x₁ q ⊔ edgeGraph x₂ y₁ ⊔ S₁) ⊔
      (edgeGraph x₂ q ⊔ edgeGraph x₀ y₂ ⊔ S₂) := by dsimp only [S]; ac_rfl
  refine ⟨S, W, hS_le, hW_d, hW_c, hS_s, ?_, ?_⟩
  · rw [hleft_eq]
    refine hasPureCliqueDecomp_sup_of_disjoint
      (hasPureCliqueDecomp_sup_of_disjoint hS₀_l hS₁_l ?_) hS₂_l ?_
    · refine disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨disjoint_edgeGraph (Or.inl hx01) (Or.inl (hne_ij x₀ y₁ hx0 hy1)),
           disjoint_edgeGraph (Or.inl hx20.symm) (Or.inl (hne_ij x₀ q hx0 hqP))⟩,
          (hS1_disj_edge hx0F0 hy0F0).symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨disjoint_edgeGraph (Or.inr hqy1.symm) (Or.inl (hne_ij x₁ y₁ hx1 hy1)),
           disjoint_edgeGraph (Or.inl hx12) (Or.inl (hne_ij x₁ q hx1 hqP))⟩,
          (hS1_disj_edge hx1F0 hqF0).symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨hS0_disj_edge hx1F0 hy1F0, hS0_disj_edge hx2F0 hqF0⟩, hS1_S0.symm⟩
    · refine disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨?_, ?_⟩, ?_⟩,
        disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨disjoint_edgeGraph (Or.inl hx20.symm) (Or.inl (hne_ij x₀ y₂ hx0 hy2)),
           disjoint_edgeGraph (Or.inr hqy0) (Or.inl (hne_ij x₀ q hx0 hqP))⟩,
          (hS2_disj_edge hx0F0 hy0F0).symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨disjoint_edgeGraph (Or.inl hx12) (Or.inl (hne_ij x₁ y₂ hx1 hy2)),
           disjoint_edgeGraph (Or.inl hx01.symm) (Or.inl (hne_ij x₁ q hx1 hqP))⟩,
          (hS2_disj_edge hx1F0 hqF0).symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨hS0_disj_edge hx2F0 hy2F0, hS0_disj_edge hx0F0 hqF0⟩, hS2_S0.symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨disjoint_edgeGraph (Or.inl hx12) (Or.inl (hne_ij x₁ y₂ hx1 hy2)),
           disjoint_edgeGraph (Or.inl hx01.symm) (Or.inl (hne_ij x₁ q hx1 hqP))⟩,
          (hS2_disj_edge hx1F0 hy1F0).symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨disjoint_edgeGraph (Or.inr hqy2.symm) (Or.inl (hne_ij x₂ y₂ hx2 hy2)),
           disjoint_edgeGraph (Or.inl hx20) (Or.inl (hne_ij x₂ q hx2 hqP))⟩,
          (hS2_disj_edge hx2F0 hqF0).symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨hS1_disj_edge hx2F0 hy2F0, hS1_disj_edge hx0F0 hqF0⟩, hS2_S1.symm⟩
  · rw [hright_eq]
    have hS0_r' : (edgeGraph x₀ q ⊔ edgeGraph x₁ y₀ ⊔ S₀).HasPureCliqueDecomp r := hS₀_r
    have hS1_r' : (edgeGraph x₁ q ⊔ edgeGraph x₂ y₁ ⊔ S₁).HasPureCliqueDecomp r := hS₁_r
    have hS2_r' : (edgeGraph x₂ q ⊔ edgeGraph x₀ y₂ ⊔ S₂).HasPureCliqueDecomp r := hS₂_r
    refine hasPureCliqueDecomp_sup_of_disjoint
      (hasPureCliqueDecomp_sup_of_disjoint hS0_r' hS1_r' ?_) hS2_r' ?_
    · refine disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨disjoint_edgeGraph (Or.inl hx01) (Or.inl (hne_ij x₀ q hx0 hqP)),
           disjoint_edgeGraph (Or.inl hx20.symm) (Or.inl (hne_ij x₀ y₁ hx0 hy1))⟩,
          (hS1_disj_edge hx0F0 hqF0).symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨disjoint_edgeGraph (Or.inr hqy0) (Or.inl (hne_ij x₁ q hx1 hqP)),
           disjoint_edgeGraph (Or.inl hx12) (Or.inl (hne_ij x₁ y₁ hx1 hy1))⟩,
          (hS1_disj_edge hx1F0 hy0F0).symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨hS0_disj_edge hx1F0 hqF0, hS0_disj_edge hx2F0 hy1F0⟩, hS1_S0.symm⟩
    · refine disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨?_, ?_⟩, ?_⟩,
        disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨disjoint_edgeGraph (Or.inl hx20.symm) (Or.inl (hne_ij x₀ q hx0 hqP)),
           disjoint_edgeGraph (Or.inr hqy2.symm) (Or.inl (hne_ij x₀ y₂ hx0 hy2))⟩,
          (hS2_disj_edge hx0F0 hqF0).symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨disjoint_edgeGraph (Or.inl hx12) (Or.inl (hne_ij x₁ q hx1 hqP)),
           disjoint_edgeGraph (Or.inl hx01.symm) (Or.inl (hne_ij x₁ y₂ hx1 hy2))⟩,
          (hS2_disj_edge hx1F0 hy0F0).symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨hS0_disj_edge hx2F0 hqF0, hS0_disj_edge hx0F0 hy2F0⟩, hS2_S0.symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨disjoint_edgeGraph (Or.inl hx12) (Or.inl (hne_ij x₁ q hx1 hqP)),
           disjoint_edgeGraph (Or.inl hx01.symm) (Or.inl (hne_ij x₁ y₂ hx1 hy2))⟩,
          (hS2_disj_edge hx1F0 hqF0).symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨disjoint_edgeGraph (Or.inr hqy1) (Or.inl (hne_ij x₂ q hx2 hqP)),
           disjoint_edgeGraph (Or.inl hx20) (Or.inl (hne_ij x₂ y₂ hx2 hy2))⟩,
          (hS2_disj_edge hx2F0 hy1F0).symm⟩
      · exact disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
          ⟨hS1_disj_edge hx2F0 hqF0, hS1_disj_edge hx0F0 hy2F0⟩, hS2_S1.symm⟩

/-- **Alternating `2L`-cycle transformer** (`2 ≤ L`): transforms the matching `{(x t, y t)}` into
`{(x ((t + 1) % L), y t)}` using at most `(6 * r + 2) * L` fresh vertices per part outside `F`. -/
theorem exists_cycle_transformer {r : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
        (1 - 1 / ((r : ℝ) + 1) + η) * (n : ℝ) ≤
          (G.multipartiteMinDegree (multipartitePart r n) : ℝ) →
        ∀ {L : ℕ} (hL : 2 ≤ L) (F : Finset (Fin r × Fin n)),
          (∀ k : Fin r, ((F ∩ multipartitePart r n k).card : ℝ) +
            (((6 * r + 2) * L : ℕ) : ℝ) ≤ (η / 2) * (n : ℝ)) →
        ∀ {i j : Fin r}, i ≠ j →
        ∀ (x y : Fin L → Fin r × Fin n),
          Function.Injective x → Function.Injective y →
          (∀ t, x t ∈ multipartitePart r n i) → (∀ t, y t ∈ multipartitePart r n j) →
          (∀ t, x t ∈ F) → (∀ t, y t ∈ F) →
          (∀ t, G.Adj (x t) (y t)) →
          (∀ t, G.Adj (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) (y t)) →
        ∃ (S : SimpleGraph (Fin r × Fin n)) (W : Finset (Fin r × Fin n)),
          S ≤ G ∧ Disjoint W F ∧
          (∀ k : Fin r, (W ∩ multipartitePart r n k).card ≤ (6 * r + 2) * L) ∧
          (∀ a b, S.Adj a b → (a ∈ W ∨ b ∈ W) ∧ a ∈ W ∪ F ∧ b ∈ W ∪ F) ∧
          (cycleE1 x y ⊔ S).HasPureCliqueDecomp r ∧
          (cycleE2 (by omega) x y ⊔ S).HasPureCliqueDecomp r := by
  obtain ⟨N₀, hN₀⟩ := exists_switch_transformer hr hη
  refine ⟨N₀, fun {n} hn G _ hmin {L} ↦ ?_⟩
  have hsw := hN₀ hn G hmin
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro hL F hF i j hij x y hx_inj hy_inj hxP hyP hxF hyF he1 he2
    by_cases hL2 : L = 2
    · subst hL2
      let u₁ := x ⟨0, by omega⟩; let u₂ := x ⟨1, by omega⟩
      let v₁ := y ⟨0, by omega⟩; let v₂ := y ⟨1, by omega⟩
      have hF_le : ∀ k, ((F ∩ multipartitePart r n k).card : ℝ) ≤ (η / 2) * (n : ℝ) := fun k ↦ by
        have h1 := hF k; have h2 : (0 : ℝ) ≤ (((6 * r + 2) * 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      obtain ⟨S, W, hS_le, hW_d, hW_c, hS_s, _, _, hSl, hSr⟩ :=
        hsw F hF_le hij (hxP ⟨0, by omega⟩) (hxP ⟨1, by omega⟩)
          (fun h ↦ by have := congrArg Fin.val (hx_inj h); dsimp at this; omega)
          (hyP ⟨0, by omega⟩) (hyP ⟨1, by omega⟩)
          (fun h ↦ by have := congrArg Fin.val (hy_inj h); dsimp at this; omega)
          (he1 ⟨0, by omega⟩) (by simpa using he2 ⟨1, by omega⟩)
          (by simpa using he2 ⟨0, by omega⟩) (he1 ⟨1, by omega⟩)
      have hE1 : cycleE1 x y = edgeGraph u₁ v₁ ⊔ edgeGraph u₂ v₂ := by
        ext a b; simp only [cycleE1, finsetSup_adj, sup_adj, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, ht⟩
          have : t = ⟨0, by omega⟩ ∨ t = ⟨1, by omega⟩ := by
            rcases t with ⟨v, hv⟩
            match v, hv with
            | 0, _ => exact Or.inl rfl
            | 1, _ => exact Or.inr rfl
          rcases this with rfl | rfl
          · exact Or.inl ht
          · exact Or.inr ht
        · rintro (h | h)
          · exact ⟨⟨0, by omega⟩, h⟩
          · exact ⟨⟨1, by omega⟩, h⟩
      have hE2 : cycleE2 (by omega) x y = edgeGraph u₁ v₂ ⊔ edgeGraph u₂ v₁ := by
        ext a b; simp only [cycleE2, finsetSup_adj, sup_adj, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, ht⟩
          have : t = ⟨0, by omega⟩ ∨ t = ⟨1, by omega⟩ := by
            rcases t with ⟨v, hv⟩
            match v, hv with
            | 0, _ => exact Or.inl rfl
            | 1, _ => exact Or.inr rfl
          rcases this with rfl | rfl
          · exact Or.inr (by simpa [u₂, v₁] using ht)
          · exact Or.inl (by simpa [u₁, v₂] using ht)
        · rintro (h | h)
          · exact ⟨⟨1, by omega⟩, by simpa [u₁, v₂] using h⟩
          · exact ⟨⟨0, by omega⟩, by simpa [u₂, v₁] using h⟩
      refine ⟨S, W, hS_le, hW_d, fun k ↦ (hW_c k).trans (by omega), fun a b hab ↦ ?_,
        hE1.symm ▸ hSl, hE2.symm ▸ hSr⟩
      have hs := hS_s a b hab
      have aux : ∀ z, (z ∈ W ∨ z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂) → z ∈ W ∪ F := fun z hz ↦ by
        rcases hz with h | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (hxF _)
        · exact Finset.mem_union_right _ (hxF _)
        · exact Finset.mem_union_right _ (hyF _)
        · exact Finset.mem_union_right _ (hyF _)
      exact ⟨hs.1, aux a hs.2.1, aux b hs.2.2⟩
    · by_cases hL3 : L = 3
      · subst hL3
        have hF6 : ∀ k, ((F ∩ multipartitePart r n k).card : ℝ) + ((6 * r + 1 : ℕ) : ℝ) ≤
            (η / 2) * (n : ℝ) := fun k ↦ by
          have h1 := hF k
          have h2 : ((6 * r + 1 : ℕ) : ℝ) ≤ (((6 * r + 2) * 3 : ℕ) : ℝ) := by
            exact_mod_cast (show 6 * r + 1 ≤ (6 * r + 2) * 3 by omega)
          linarith
        obtain ⟨S, W, hS_le, hW_d, hW_c, hS_s, hSl, hSr⟩ :=
          exists_six_cycle_transformer hr hη hmin hsw hF6 hij
            (hxP ⟨0, by omega⟩) (hxP ⟨1, by omega⟩) (hxP ⟨2, by omega⟩)
            (fun h ↦ by have := congrArg Fin.val (hx_inj h); dsimp at this; omega)
            (fun h ↦ by have := congrArg Fin.val (hx_inj h); dsimp at this; omega)
            (fun h ↦ by have := congrArg Fin.val (hx_inj h); dsimp at this; omega)
            (hyP ⟨0, by omega⟩) (hyP ⟨1, by omega⟩) (hyP ⟨2, by omega⟩)
            ⟨hxF _, hxF _, hxF _⟩ ⟨hyF _, hyF _, hyF _⟩
            (he1 ⟨0, by omega⟩) (he1 ⟨1, by omega⟩) (he1 ⟨2, by omega⟩)
            (by simpa using he2 ⟨0, by omega⟩) (by simpa using he2 ⟨1, by omega⟩)
            (by simpa using he2 ⟨2, by omega⟩)
        have hE1 : cycleE1 x y =
            edgeGraph (x ⟨0, by omega⟩) (y ⟨0, by omega⟩) ⊔
            edgeGraph (x ⟨1, by omega⟩) (y ⟨1, by omega⟩) ⊔
            edgeGraph (x ⟨2, by omega⟩) (y ⟨2, by omega⟩) := by
          ext a b; simp only [cycleE1, finsetSup_adj, sup_adj, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, ht⟩
            rcases t with ⟨v, hv⟩
            match v, hv with
            | 0, _ => exact Or.inl (Or.inl ht)
            | 1, _ => exact Or.inl (Or.inr ht)
            | 2, _ => exact Or.inr ht
          · rintro ((h | h) | h)
            · exact ⟨⟨0, by omega⟩, h⟩
            · exact ⟨⟨1, by omega⟩, h⟩
            · exact ⟨⟨2, by omega⟩, h⟩
        have hE2 : cycleE2 (by omega) x y =
            edgeGraph (x ⟨1, by omega⟩) (y ⟨0, by omega⟩) ⊔
            edgeGraph (x ⟨2, by omega⟩) (y ⟨1, by omega⟩) ⊔
            edgeGraph (x ⟨0, by omega⟩) (y ⟨2, by omega⟩) := by
          ext a b; simp only [cycleE2, finsetSup_adj, sup_adj, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, ht⟩
            rcases t with ⟨v, hv⟩
            match v, hv with
            | 0, _ => exact Or.inl (Or.inl (by simpa using ht))
            | 1, _ => exact Or.inl (Or.inr (by simpa using ht))
            | 2, _ => exact Or.inr (by simpa using ht)
          · rintro ((h | h) | h)
            · exact ⟨⟨0, by omega⟩, by simpa using h⟩
            · exact ⟨⟨1, by omega⟩, by simpa using h⟩
            · exact ⟨⟨2, by omega⟩, by simpa using h⟩
        exact ⟨S, W, hS_le, hW_d, fun k ↦ (hW_c k).trans (by omega), hS_s,
          hE1.symm ▸ hSl, hE2.symm ▸ hSr⟩
      · have hL4 : 4 ≤ L := by omega
        have hn1 : 1 ≤ (η / 2) * (n : ℝ) := by
          have h0 := hF ⟨0, by omega⟩
          have hge : (1 : ℝ) ≤ (((6 * r + 2) * L : ℕ) : ℝ) := by
            exact_mod_cast (show 1 ≤ (6 * r + 2) * L by nlinarith)
          have hnn : (0 : ℝ) ≤ ((F ∩ multipartitePart r n ⟨0, by omega⟩).card : ℝ) :=
            Nat.cast_nonneg _
          linarith
        have hF_le : ∀ k, ((F ∩ multipartitePart r n k).card : ℝ) ≤ (η / 2) * (n : ℝ) := fun k ↦ by
          have h1 := hF k; have h2 : (0 : ℝ) ≤ (((6 * r + 2) * L : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩; let x2 := x ⟨2, by omega⟩
        let y0 := y ⟨0, by omega⟩; let y1 := y ⟨1, by omega⟩
        let S2 : Finset (Fin r × Fin n) := {x0, x2}
        have hS2_c : S2.card ≤ r + 1 := by
          have : S2.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          omega
        have hS2_o : ∀ u ∈ S2, u.1 ≠ j := fun u hu ↦ by
          rcases Finset.mem_insert.mp hu with rfl | hu2
          · exact (mem_multipartitePart_iff.mp (hxP _)).symm ▸ hij
          · rcases Finset.mem_singleton.mp hu2 with rfl
            exact (mem_multipartitePart_iff.mp (hxP _)).symm ▸ hij
        obtain ⟨q, hq_mem, hq_adj⟩ :=
          exists_commonNeighbor_outside hr hη hn1 hmin j F S2 (hF_le j) hS2_c hS2_o
        rcases Finset.mem_sdiff.mp hq_mem with ⟨hqP, hqF⟩
        have hqx0 : G.Adj x0 q := hq_adj x0 (by simp [S2])
        have hqx2 : G.Adj x2 q := hq_adj x2 (by simp [S2])
        let F₁ := insert q F
        have hF₁_6 : ∀ k, ((F₁ ∩ multipartitePart r n k).card : ℝ) + ((6 * r + 1 : ℕ) : ℝ) ≤
            (η / 2) * (n : ℝ) := fun k ↦ by
          have hc : ((F₁ ∩ multipartitePart r n k).card : ℝ) ≤
              ((F ∩ multipartitePart r n k).card : ℝ) + 1 := by
            exact_mod_cast card_insert_inter_le q F _
          have h1 := hF k
          have h2 : (1 : ℝ) + ((6 * r + 1 : ℕ) : ℝ) ≤ (((6 * r + 2) * L : ℕ) : ℝ) := by
            exact_mod_cast (show 1 + (6 * r + 1) ≤ (6 * r + 2) * L by nlinarith)
          linarith
        have hx01 : x0 ≠ x1 := fun h ↦ by
          have := congrArg Fin.val (hx_inj h); dsimp at this; omega
        have hx12 : x1 ≠ x2 := fun h ↦ by
          have := congrArg Fin.val (hx_inj h); dsimp at this; omega
        have hx20 : x2 ≠ x0 := fun h ↦ by
          have := congrArg Fin.val (hx_inj h); dsimp at this; omega
        have he10 : G.Adj x1 y0 := by
          have := he2 ⟨0, by omega⟩; rwa [show (⟨(0 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨1, by omega⟩ from Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])] at this
        have he21 : G.Adj x2 y1 := by
          have := he2 ⟨1, by omega⟩; rwa [show (⟨(1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨2, by omega⟩ from Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])] at this
        obtain ⟨SA, WA, hSA_le, hWA_d, hWA_c, hSA_s, hSA_l, hSA_r⟩ :=
          exists_six_cycle_transformer hr hη hmin hsw hF₁_6 hij
            (hxP _) (hxP _) (hxP _) hx01 hx12 hx20
            (hyP _) (hyP _) hqP
            ⟨Finset.mem_insert_of_mem (hxF _), Finset.mem_insert_of_mem (hxF _),
              Finset.mem_insert_of_mem (hxF _)⟩
            ⟨Finset.mem_insert_of_mem (hyF _), Finset.mem_insert_of_mem (hyF _),
              Finset.mem_insert_self _ _⟩
            (he1 _) (he1 _) hqx2 he10 he21 hqx0
        let F₂ := F₁ ∪ WA
        have hF₂_c : ∀ k, ((F₂ ∩ multipartitePart r n k).card : ℝ) +
            (((6 * r + 2) * (L - 1) : ℕ) : ℝ) ≤ (η / 2) * (n : ℝ) := fun k ↦ by
          have hc : (F₂ ∩ multipartitePart r n k).card ≤
              (F ∩ multipartitePart r n k).card + (6 * r + 2) := by
            have h1 := card_union_inter_le F₁ WA (multipartitePart r n k)
            have h2 := card_insert_inter_le q F (multipartitePart r n k)
            have h3 := hWA_c k
            dsimp only [F₂, F₁] at h1 ⊢; omega
          have hsum : (6 * r + 2) + (6 * r + 2) * (L - 1) = (6 * r + 2) * L := by
            have : 1 + (L - 1) = L := by omega
            calc (6 * r + 2) + (6 * r + 2) * (L - 1)
                = (6 * r + 2) * (1 + (L - 1)) := by ring
              _ = (6 * r + 2) * L := by rw [this]
          have h1 := hF k
          have hcR : ((F₂ ∩ multipartitePart r n k).card : ℝ) ≤
              ((F ∩ multipartitePart r n k).card : ℝ) + ((6 * r + 2 : ℕ) : ℝ) := by
            exact_mod_cast hc
          have hsumR : ((6 * r + 2 : ℕ) : ℝ) + (((6 * r + 2) * (L - 1) : ℕ) : ℝ) =
              (((6 * r + 2) * L : ℕ) : ℝ) := by exact_mod_cast hsum
          linarith
        let xB : Fin (L - 1) → Fin r × Fin n := fun t ↦
          if t.1 = 0 then x0 else x ⟨t.1 + 1, by omega⟩
        let yB : Fin (L - 1) → Fin r × Fin n := fun t ↦
          if t.1 = 0 then q else y ⟨t.1 + 1, by omega⟩
        have hxB_inj : Function.Injective xB := fun t₁ t₂ h ↦ by
          dsimp only [xB] at h; split_ifs at h with h1 h2 h2'
          · exact Fin.ext (h1.trans h2.symm)
          · have := congrArg Fin.val (hx_inj h); dsimp at this; omega
          · have := congrArg Fin.val (hx_inj h); dsimp at this; omega
          · have := congrArg Fin.val (hx_inj h); dsimp at this; exact Fin.ext (by omega)
        have hyB_inj : Function.Injective yB := fun t₁ t₂ h ↦ by
          dsimp only [yB] at h; split_ifs at h with h1 h2 h2'
          · exact Fin.ext (h1.trans h2.symm)
          · exact (hqF (h ▸ hyF _)).elim
          · exact (hqF (h.symm ▸ hyF _)).elim
          · have := congrArg Fin.val (hy_inj h); dsimp at this; exact Fin.ext (by omega)
        have hxB_P : ∀ t, xB t ∈ multipartitePart r n i := fun t ↦ by
          dsimp only [xB]; split_ifs <;> exact hxP _
        have hyB_P : ∀ t, yB t ∈ multipartitePart r n j := fun t ↦ by
          dsimp only [yB]; split_ifs
          · exact hqP
          · exact hyP _
        have hxB_F : ∀ t, xB t ∈ F₂ := fun t ↦ Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (by dsimp only [xB]; split_ifs <;> exact hxF _))
        have hyB_F : ∀ t, yB t ∈ F₂ := fun t ↦ Finset.mem_union_left _ (by
          dsimp only [yB]; split_ifs
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hyF _))
        have heB1 : ∀ t, G.Adj (xB t) (yB t) := fun t ↦ by
          dsimp only [xB, yB]; split_ifs
          · exact hqx0
          · exact he1 _
        have heB2 : ∀ t : Fin (L - 1),
            G.Adj (xB ⟨(t.1 + 1) % (L - 1), Nat.mod_lt _ (by omega)⟩) (yB t) := fun t ↦ by
          have ht := t.2
          by_cases h0 : t.1 = 0
          · have hmod : (t.1 + 1) % (L - 1) = 1 := by rw [h0, Nat.mod_eq_of_lt (by omega)]
            have h1 : xB ⟨(t.1 + 1) % (L - 1), Nat.mod_lt _ (by omega)⟩ = x2 := by
              simp [xB, hmod, x2]
            have h2 : yB t = q := by dsimp only [yB]; simp [h0]
            rw [h1, h2]; exact hqx2
          · by_cases hlast : t.1 + 1 = L - 1
            · have hmod : (t.1 + 1) % (L - 1) = 0 := by rw [hlast, Nat.mod_self]
              have h1 : xB ⟨(t.1 + 1) % (L - 1), Nat.mod_lt _ (by omega)⟩ = x0 := by
                simp [xB, hmod, x0]
              have h2 : yB t = y ⟨t.1 + 1, by omega⟩ := by dsimp only [yB]; simp [h0]
              rw [h1, h2]
              have := he2 ⟨t.1 + 1, by omega⟩
              have hmL : ((t.1 + 1) + 1) % L = 0 := by
                rw [show t.1 + 1 + 1 = L by omega, Nat.mod_self]
              simpa [x0, hmL] using this
            · have hmod : (t.1 + 1) % (L - 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              have h1 : xB ⟨(t.1 + 1) % (L - 1), Nat.mod_lt _ (by omega)⟩ =
                  x ⟨t.1 + 2, by omega⟩ := by
                simp [xB, hmod]
              have h2 : yB t = y ⟨t.1 + 1, by omega⟩ := by dsimp only [yB]; simp [h0]
              rw [h1, h2]
              have := he2 ⟨t.1 + 1, by omega⟩
              have hmL : ((t.1 + 1) + 1) % L = t.1 + 2 := Nat.mod_eq_of_lt (by omega)
              simpa [hmL] using this
        obtain ⟨SB, WB, hSB_le, hWB_d, hWB_c, hSB_s, hSB_l, hSB_r⟩ :=
          ih (L - 1) (by omega) (by omega) F₂ hF₂_c hij xB yB hxB_inj hyB_inj
            hxB_P hyB_P hxB_F hyB_F heB1 heB2
        let W := insert q (WA ∪ WB)
        let S := SA ⊔ SB ⊔ edgeGraph x0 q ⊔ edgeGraph x2 q
        have hW_d : Disjoint W F := Finset.disjoint_left.mpr fun w hw hwF ↦ by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hqF hwF
          · rcases Finset.mem_union.mp hw' with hwa | hwb
            · exact Finset.disjoint_left.mp hWA_d hwa (Finset.mem_insert_of_mem hwF)
            · exact Finset.disjoint_left.mp hWB_d hwb
                (Finset.mem_union_left _ (Finset.mem_insert_of_mem hwF))
        have hW_c : ∀ k, (W ∩ multipartitePart r n k).card ≤ (6 * r + 2) * L := fun k ↦ by
          have h1 := card_insert_inter_le q (WA ∪ WB) (multipartitePart r n k)
          have h2 := card_union_inter_le WA WB (multipartitePart r n k)
          have h3 := hWA_c k; have h4 := hWB_c k
          have hmul : (6 * r + 2) + (6 * r + 2) * (L - 1) = (6 * r + 2) * L := by
            have : 1 + (L - 1) = L := by omega
            calc (6 * r + 2) + (6 * r + 2) * (L - 1)
                = (6 * r + 2) * (1 + (L - 1)) := by ring
              _ = (6 * r + 2) * L := by rw [this]
          dsimp only [W]; omega
        have hS_le : S ≤ G :=
          sup_le (sup_le (sup_le hSA_le hSB_le) (edgeGraph_le_of_adj hqx0))
            (edgeGraph_le_of_adj hqx2)
        have hS_s : ∀ a b, S.Adj a b → (a ∈ W ∨ b ∈ W) ∧ a ∈ W ∪ F ∧ b ∈ W ∪ F := by
          intro a b h; simp only [S, sup_adj] at h
          have hWA_W : ∀ z ∈ WA, z ∈ W := fun z hz ↦
            Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)
          have hWB_W : ∀ z ∈ WB, z ∈ W := fun z hz ↦
            Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)
          have hF1_WF : ∀ z ∈ F₁, z ∈ W ∪ F := fun z hz ↦
            (Finset.mem_insert.mp hz).elim
              (fun h ↦ h ▸ Finset.mem_union_left _ (Finset.mem_insert_self _ _))
              (fun h ↦ Finset.mem_union_right _ h)
          have hF2_WF : ∀ z ∈ F₂, z ∈ W ∪ F := fun z hz ↦
            (Finset.mem_union.mp hz).elim (hF1_WF z) (fun h ↦ Finset.mem_union_left _ (hWA_W z h))
          rcases h with ((hA | hB) | hq0') | hq2'
          · have hs := hSA_s a b hA
            exact ⟨hs.1.elim (fun h ↦ Or.inl (hWA_W a h)) (fun h ↦ Or.inr (hWA_W b h)),
              (Finset.mem_union.mp hs.2.1).elim (fun h ↦ Finset.mem_union_left _ (hWA_W a h))
                (hF1_WF a),
              (Finset.mem_union.mp hs.2.2).elim (fun h ↦ Finset.mem_union_left _ (hWA_W b h))
                (hF1_WF b)⟩
          · have hs := hSB_s a b hB
            exact ⟨hs.1.elim (fun h ↦ Or.inl (hWB_W a h)) (fun h ↦ Or.inr (hWB_W b h)),
              (Finset.mem_union.mp hs.2.1).elim (fun h ↦ Finset.mem_union_left _ (hWB_W a h))
                (hF2_WF a),
              (Finset.mem_union.mp hs.2.2).elim (fun h ↦ Finset.mem_union_left _ (hWB_W b h))
                (hF2_WF b)⟩
          · rcases hq0'.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inr (Finset.mem_insert_self _ _), Finset.mem_union_right _ (hxF _),
                Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
            · exact ⟨Or.inl (Finset.mem_insert_self _ _),
                Finset.mem_union_left _ (Finset.mem_insert_self _ _),
                Finset.mem_union_right _ (hxF _)⟩
          · rcases hq2'.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inr (Finset.mem_insert_self _ _), Finset.mem_union_right _ (hxF _),
                Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
            · exact ⟨Or.inl (Finset.mem_insert_self _ _),
                Finset.mem_union_left _ (Finset.mem_insert_self _ _),
                Finset.mem_union_right _ (hxF _)⟩
        let A1 := edgeGraph x0 y0 ⊔ edgeGraph x1 y1 ⊔ edgeGraph x2 q
        let A2 := edgeGraph x1 y0 ⊔ edgeGraph x2 y1 ⊔ edgeGraph x0 q
        have hE1_split : cycleE1 x y ⊔ S = (A1 ⊔ SA) ⊔ (cycleE1 xB yB ⊔ SB) := by
          ext a b
          simp only [cycleE1, S, A1, finsetSup_adj, sup_adj, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨t, ht⟩ | (((hA | hB) | hq0') | hq2'))
            · by_cases ht0 : t.1 = 0
              · have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0; rw [ht_eq] at ht
                exact Or.inl (Or.inl (Or.inl (Or.inl ht)))
              · by_cases ht1 : t.1 = 1
                · have ht_eq : t = ⟨1, by omega⟩ := Fin.ext ht1; rw [ht_eq] at ht
                  exact Or.inl (Or.inl (Or.inl (Or.inr ht)))
                · refine Or.inr (Or.inl ⟨⟨t.1 - 1, by omega⟩, ?_⟩)
                  have hnz : t.1 - 1 ≠ 0 := by omega
                  simp only [xB, yB, hnz, ite_false]
                  have heqt : (⟨t.1 - 1 + 1, by omega⟩ : Fin L) = t := Fin.ext (by dsimp; omega)
                  rwa [heqt]
            · exact Or.inl (Or.inr hA)
            · exact Or.inr (Or.inr hB)
            · exact Or.inr (Or.inl ⟨⟨0, by omega⟩, by simpa [xB, yB] using hq0'⟩)
            · exact Or.inl (Or.inl (Or.inr hq2'))
          · rintro ((((h0 | h1) | hq2') | hA) | (⟨t, ht⟩ | hB))
            · exact Or.inl ⟨⟨0, by omega⟩, h0⟩
            · exact Or.inl ⟨⟨1, by omega⟩, h1⟩
            · exact Or.inr (Or.inr hq2')
            · exact Or.inr (Or.inl (Or.inl (Or.inl hA)))
            · by_cases ht0 : t.1 = 0
              · simp only [xB, yB, ht0, ite_true] at ht
                exact Or.inr (Or.inl (Or.inr ht))
              · simp only [xB, yB, ht0, ite_false] at ht
                exact Or.inl ⟨⟨t.1 + 1, by omega⟩, ht⟩
            · exact Or.inr (Or.inl (Or.inl (Or.inr hB)))
        have hE2_split : cycleE2 (by omega) x y ⊔ S =
            (A2 ⊔ SA) ⊔ (cycleE2 (by omega) xB yB ⊔ SB) := by
          ext a b
          simp only [cycleE2, S, A2, finsetSup_adj, sup_adj, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨t, ht⟩ | (((hA | hB) | hq0') | hq2'))
            · by_cases ht0 : t.1 = 0
              · have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0; rw [ht_eq] at ht
                have hm : (0 + 1) % L = 1 := Nat.mod_eq_of_lt (by omega)
                exact Or.inl (Or.inl (Or.inl (Or.inl (by simpa [hm] using ht))))
              · by_cases ht1 : t.1 = 1
                · have ht_eq : t = ⟨1, by omega⟩ := Fin.ext ht1; rw [ht_eq] at ht
                  have hm : (1 + 1) % L = 2 := Nat.mod_eq_of_lt (by omega)
                  exact Or.inl (Or.inl (Or.inl (Or.inr (by simpa [hm] using ht))))
                · refine Or.inr (Or.inl ⟨⟨t.1 - 1, by omega⟩, ?_⟩)
                  have hnz : t.1 - 1 ≠ 0 := by omega
                  simp only [yB, hnz, ite_false]
                  have heqt : (⟨t.1 - 1 + 1, by omega⟩ : Fin L) = t := Fin.ext (by dsimp; omega)
                  rw [heqt]
                  by_cases hlast : t.1 + 1 = L
                  · have hmB : (t.1 - 1 + 1) % (L - 1) = 0 := by
                      rw [show t.1 - 1 + 1 = L - 1 by omega, Nat.mod_self]
                    have hmL : (t.1 + 1) % L = 0 := by rw [hlast, Nat.mod_self]
                    simpa [xB, hmB, hmL] using ht
                  · have hmB : (t.1 - 1 + 1) % (L - 1) = t.1 := by
                      rw [show t.1 - 1 + 1 = t.1 by omega, Nat.mod_eq_of_lt (by omega)]
                    have hmL : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                    simpa [xB, hmB, ht0, hmL] using ht
            · exact Or.inl (Or.inr hA)
            · exact Or.inr (Or.inr hB)
            · exact Or.inl (Or.inl (Or.inr hq0'))
            · refine Or.inr (Or.inl ⟨⟨0, by omega⟩, ?_⟩)
              have hm : (0 + 1) % (L - 1) = 1 := Nat.mod_eq_of_lt (by omega)
              simpa [xB, yB, hm] using hq2'
          · rintro ((((h0 | h1) | hq0') | hA) | (⟨t, ht⟩ | hB))
            · refine Or.inl ⟨⟨0, by omega⟩, ?_⟩
              have hm : (0 + 1) % L = 1 := Nat.mod_eq_of_lt (by omega)
              simpa [hm] using h0
            · refine Or.inl ⟨⟨1, by omega⟩, ?_⟩
              have hm : (1 + 1) % L = 2 := Nat.mod_eq_of_lt (by omega)
              simpa [hm] using h1
            · exact Or.inr (Or.inl (Or.inr hq0'))
            · exact Or.inr (Or.inl (Or.inl (Or.inl hA)))
            · by_cases ht0 : t.1 = 0
              · have hm : (t.1 + 1) % (L - 1) = 1 := by rw [ht0, Nat.mod_eq_of_lt (by omega)]
                have hx1' : xB ⟨(t.1 + 1) % (L - 1), Nat.mod_lt _ (by omega)⟩ = x2 := by
                  simp [xB, hm, x2]
                have hy1' : yB t = q := by dsimp only [yB]; simp [ht0]
                rw [hx1', hy1'] at ht
                exact Or.inr (Or.inr ht)
              · refine Or.inl ⟨⟨t.1 + 1, by omega⟩, ?_⟩
                simp only [yB, ht0, ite_false] at ht
                by_cases hlast : t.1 + 1 = L - 1
                · have hmB : (t.1 + 1) % (L - 1) = 0 := by rw [hlast, Nat.mod_self]
                  have hmL : (t.1 + 1 + 1) % L = 0 := by
                    rw [show t.1 + 1 + 1 = L by omega, Nat.mod_self]
                  simpa [xB, hmB, hmL] using ht
                · have hmB : (t.1 + 1) % (L - 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                  have hmL : (t.1 + 1 + 1) % L = t.1 + 1 + 1 := Nat.mod_eq_of_lt (by omega)
                  have hnz : t.1 + 1 ≠ 0 := by omega
                  simpa [xB, hmB, hnz, hmL] using ht
            · exact Or.inr (Or.inl (Or.inl (Or.inr hB)))
        have hdisj_SB : ∀ H : SimpleGraph (Fin r × Fin n),
            (∀ a b, H.Adj a b → a ∈ F₂ ∧ b ∈ F₂) → Disjoint H SB := fun H hH ↦
          (disjoint_of_edge_touch_disjoint (fun a b h ↦ (hSB_s a b h).1) fun a b hab ↦
            ⟨fun h ↦ Finset.disjoint_left.mp hWB_d h (hH a b hab).1,
             fun h ↦ Finset.disjoint_left.mp hWB_d h (hH a b hab).2⟩).symm
        have hdisj_SA : ∀ H : SimpleGraph (Fin r × Fin n),
            (∀ a b, H.Adj a b → a ∈ F₁ ∧ b ∈ F₁) → Disjoint SA H := fun H hH ↦
          disjoint_of_edge_touch_disjoint (fun a b h ↦ (hSA_s a b h).1) fun a b hab ↦
            ⟨fun h ↦ Finset.disjoint_left.mp hWA_d h (hH a b hab).1,
             fun h ↦ Finset.disjoint_left.mp hWA_d h (hH a b hab).2⟩
        have hA1_F1 : ∀ a b, A1.Adj a b → a ∈ F₁ ∧ b ∈ F₁ := fun a b h ↦ by
          simp only [A1, sup_adj] at h
          rcases h with (h0 | h1) | h2
          · rcases h0.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              exact ⟨Finset.mem_insert_of_mem (by first | exact hxF _ | exact hyF _),
                Finset.mem_insert_of_mem (by first | exact hxF _ | exact hyF _)⟩
          · rcases h1.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              exact ⟨Finset.mem_insert_of_mem (by first | exact hxF _ | exact hyF _),
                Finset.mem_insert_of_mem (by first | exact hxF _ | exact hyF _)⟩
          · rcases h2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Finset.mem_insert_of_mem (hxF _), Finset.mem_insert_self _ _⟩
            · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (hxF _)⟩
        have hA2_F1 : ∀ a b, A2.Adj a b → a ∈ F₁ ∧ b ∈ F₁ := fun a b h ↦ by
          simp only [A2, sup_adj] at h
          rcases h with (h0 | h1) | h2
          · rcases h0.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              exact ⟨Finset.mem_insert_of_mem (by first | exact hxF _ | exact hyF _),
                Finset.mem_insert_of_mem (by first | exact hxF _ | exact hyF _)⟩
          · rcases h1.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              exact ⟨Finset.mem_insert_of_mem (by first | exact hxF _ | exact hyF _),
                Finset.mem_insert_of_mem (by first | exact hxF _ | exact hyF _)⟩
          · rcases h2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Finset.mem_insert_of_mem (hxF _), Finset.mem_insert_self _ _⟩
            · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (hxF _)⟩
        have hB1_F1 : ∀ a b, (cycleE1 xB yB).Adj a b → a ∈ F₁ ∧ b ∈ F₁ := fun a b h ↦ by
          rcases (finsetSup_adj _ _ _ _).mp h with ⟨t, _, ht⟩
          have hx1' : xB t ∈ F₁ :=
            Finset.mem_insert_of_mem (by dsimp [xB]; split_ifs <;> exact hxF _)
          have hy1' : yB t ∈ F₁ := by
            dsimp [yB]; split_ifs
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hyF _)
          rcases ht.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩
        have hB2_F1 : ∀ a b, (cycleE2 (by omega) xB yB).Adj a b → a ∈ F₁ ∧ b ∈ F₁ := fun a b h ↦ by
          rcases (finsetSup_adj _ _ _ _).mp h with ⟨t, _, ht⟩
          have hx1' : xB ⟨(t.1 + 1) % (L - 1), Nat.mod_lt _ (by omega)⟩ ∈ F₁ :=
            Finset.mem_insert_of_mem (by dsimp [xB]; split_ifs <;> exact hxF _)
          have hy1' : yB t ∈ F₁ := by
            dsimp [yB]; split_ifs
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hyF _)
          rcases ht.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩
        have hSA_F2 : ∀ a b, SA.Adj a b → a ∈ F₂ ∧ b ∈ F₂ := fun a b h ↦ by
          have hs := hSA_s a b h
          exact ⟨(Finset.mem_union.mp hs.2.1).elim (Finset.mem_union_right _)
              (Finset.mem_union_left _),
            (Finset.mem_union.mp hs.2.2).elim (Finset.mem_union_right _)
              (Finset.mem_union_left _)⟩
        have hne_ij : ∀ u v, u ∈ multipartitePart r n i → v ∈ multipartitePart r n j → u ≠ v :=
          fun u v hu hv h ↦ hij ((mem_multipartitePart_iff.mp hu).symm.trans
            ((congrArg Prod.fst h).trans (mem_multipartitePart_iff.mp hv)))
        have hA1_B1 : Disjoint A1 (cycleE1 xB yB) := by
          refine Finset.disjoint_sup_right.mpr fun t _ ↦ disjoint_sup_left.mpr
            ⟨disjoint_sup_left.mpr ⟨?_, ?_⟩, ?_⟩
          · refine disjoint_edgeGraph ?_ (Or.inl (hne_ij _ _ (hxP _) (hyB_P t)))
            dsimp only [xB, yB]; split_ifs with ht0
            · exact Or.inr (fun h ↦ hqF (h ▸ hyF _))
            · exact Or.inl (fun h ↦ by have := congrArg Fin.val (hx_inj h); dsimp at this; omega)
          · refine disjoint_edgeGraph ?_ (Or.inl (hne_ij _ _ (hxP _) (hyB_P t)))
            dsimp only [xB, yB]; split_ifs with ht0
            · exact Or.inl hx01.symm
            · exact Or.inl (fun h ↦ by have := congrArg Fin.val (hx_inj h); dsimp at this; omega)
          · refine disjoint_edgeGraph ?_ (Or.inl (hne_ij _ _ (hxP _) (hyB_P t)))
            dsimp only [xB, yB]; split_ifs with ht0
            · exact Or.inl hx20
            · exact Or.inr (fun h ↦ hqF (h.symm ▸ hyF _))
        have hA2_B2 : Disjoint A2 (cycleE2 (by omega) xB yB) := by
          refine Finset.disjoint_sup_right.mpr fun t _ ↦ disjoint_sup_left.mpr
            ⟨disjoint_sup_left.mpr ⟨?_, ?_⟩, ?_⟩
          · refine disjoint_edgeGraph ?_ (Or.inl (hne_ij _ _ (hxP _) (hyB_P t)))
            dsimp only [yB]; split_ifs with ht0
            · exact Or.inr (fun h ↦ hqF (h ▸ hyF _))
            · exact Or.inr (fun h ↦ by have := congrArg Fin.val (hy_inj h); dsimp at this; omega)
          · refine disjoint_edgeGraph ?_ (Or.inl (hne_ij _ _ (hxP _) (hyB_P t)))
            dsimp only [yB]; split_ifs with ht0
            · exact Or.inr (fun h ↦ hqF (h ▸ hyF _))
            · exact Or.inr (fun h ↦ by have := congrArg Fin.val (hy_inj h); dsimp at this; omega)
          · refine disjoint_edgeGraph ?_ (Or.inl (hne_ij _ _ (hxP _) (hyB_P t)))
            by_cases ht0 : t.1 = 0
            · refine Or.inl ?_
              have hm : (t.1 + 1) % (L - 1) = 1 := by rw [ht0, Nat.mod_eq_of_lt (by omega)]
              have hx1' : xB ⟨(t.1 + 1) % (L - 1), Nat.mod_lt _ (by omega)⟩ = x2 := by
                simp [xB, hm, x2]
              rw [hx1']; exact hx20.symm
            · refine Or.inr ?_
              have hy1' : yB t = y ⟨t.1 + 1, by omega⟩ := by dsimp only [yB]; simp [ht0]
              rw [hy1']; exact fun h ↦ hqF (h.symm ▸ hyF _)
        refine ⟨S, W, hS_le, hW_d, hW_c, hS_s, ?_, ?_⟩
        · rw [hE1_split]
          exact hasPureCliqueDecomp_sup_of_disjoint hSA_l hSB_l
            (disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨hA1_B1,
              hdisj_SB A1 fun a b h ↦ ⟨Finset.mem_union_left _ (hA1_F1 a b h).1,
                Finset.mem_union_left _ (hA1_F1 a b h).2⟩⟩,
              disjoint_sup_right.mpr ⟨hdisj_SA _ hB1_F1, hdisj_SB SA hSA_F2⟩⟩)
        · rw [hE2_split]
          exact hasPureCliqueDecomp_sup_of_disjoint hSA_r hSB_r
            (disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨hA2_B2,
              hdisj_SB A2 fun a b h ↦ ⟨Finset.mem_union_left _ (hA2_F1 a b h).1,
                Finset.mem_union_left _ (hA2_F1 a b h).2⟩⟩,
              disjoint_sup_right.mpr ⟨hdisj_SA _ hB2_F1, hdisj_SB SA hSA_F2⟩⟩)

/-- Given two edge-disjoint nonempty bipartite graphs `E₁, E₂` between disjoint vertex sets `A, B`
with equal vertex cross-degrees on every vertex, there exists a simple alternating even cycle
`x 0 - y 0 - x 1 - y 1 - ... - x 0` of length `2L ≥ 4` alternating between `E₁` and `E₂`. -/
private lemma exists_alternating_cycle {V : Type*}
    {E₁ E₂ : SimpleGraph V} [DecidableRel E₁.Adj] [DecidableRel E₂.Adj]
    {A B : Finset V} (hdisjE : Disjoint E₁ E₂)
    (hdegA : ∀ u ∈ A, E₁.crossDegree B u = E₂.crossDegree B u)
    (hdegB : ∀ v ∈ B, E₁.crossDegree A v = E₂.crossDegree A v)
    (hne : ∃ u ∈ A, ∃ v ∈ B, E₁.Adj u v) :
    ∃ (L : ℕ) (hL : 2 ≤ L) (x y : Fin L → V),
      Function.Injective x ∧ Function.Injective y ∧
      (∀ t, x t ∈ A) ∧ (∀ t, y t ∈ B) ∧
      (∀ t, E₁.Adj (x t) (y t)) ∧
      (∀ t, E₂.Adj (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) (y t)) := by
  classical
  have hstepB : ∀ v ∈ B, (∃ u ∈ A, E₁.Adj u v) → ∃ u' ∈ A, E₂.Adj u' v := by
    intro v hv ⟨u, huA, huv⟩
    have hpos : 0 < E₁.crossDegree A v := by
      rw [crossDegree_def]; exact Finset.card_pos.mpr
        ⟨u, (E₁.mem_crossNeighbors_iff A v u).mpr ⟨huA, huv.symm⟩⟩
    rw [hdegB v hv, crossDegree_def] at hpos
    rcases Finset.card_pos.mp hpos with ⟨u', hu'⟩
    have hmem := (E₂.mem_crossNeighbors_iff A v u').mp hu'
    exact ⟨u', hmem.1, hmem.2.symm⟩
  have hstepA : ∀ u ∈ A, (∃ v ∈ B, E₂.Adj u v) → ∃ v' ∈ B, E₁.Adj u v' := by
    intro u hu ⟨v, hvB, huv⟩
    have hpos : 0 < E₂.crossDegree B u := by
      rw [crossDegree_def]; exact Finset.card_pos.mpr
        ⟨v, (E₂.mem_crossNeighbors_iff B u v).mpr ⟨hvB, huv⟩⟩
    rw [← hdegA u hu, crossDegree_def] at hpos
    rcases Finset.card_pos.mp hpos with ⟨v', hv'⟩
    have hmem := (E₁.mem_crossNeighbors_iff B u v').mp hv'
    exact ⟨v', hmem.1, hmem.2⟩
  rcases hne with ⟨u₀, hu₀, v₀, hv₀, he₀⟩
  let nextPair : {p : V × V // p.1 ∈ A ∧ p.2 ∈ B ∧ E₁.Adj p.1 p.2} →
      {p : V × V // p.1 ∈ A ∧ p.2 ∈ B ∧ E₁.Adj p.1 p.2} := fun ⟨⟨u, v⟩, hu, hv, huv⟩ ↦
    let hu' := hstepB v hv ⟨u, hu, huv⟩
    let u' := hu'.choose
    let hv' := hstepA u' hu'.choose_spec.1 ⟨v, hv, hu'.choose_spec.2⟩
    ⟨(u', hv'.choose), hu'.choose_spec.1, hv'.choose_spec.1, hv'.choose_spec.2⟩
  let walk : ℕ → {p : V × V // p.1 ∈ A ∧ p.2 ∈ B ∧ E₁.Adj p.1 p.2} :=
    Nat.rec ⟨(u₀, v₀), hu₀, hv₀, he₀⟩ (fun _ p ↦ nextPair p)
  have hwalk_E2 : ∀ k : ℕ, E₂.Adj (walk (k + 1)).1.1 (walk k).1.2 := fun k ↦ by
    change E₂.Adj (nextPair (walk k)).1.1 (walk k).1.2
    rcases walk k with ⟨⟨u, v⟩, hu, hv, huv⟩
    exact (hstepB v hv ⟨u, hu, huv⟩).choose_spec.2
  let GoodLen (L : ℕ) : Prop :=
    1 ≤ L ∧ ∃ (x y : Fin L → V), (∀ t, x t ∈ A) ∧ (∀ t, y t ∈ B) ∧
      (∀ t, E₁.Adj (x t) (y t)) ∧
      (∀ t, E₂.Adj (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt t.2)⟩) (y t))
  have hex : ∃ L, GoodLen L := by
    have hnot_inj : ¬ Function.Injective (fun k : Fin (A.card + 1) ↦
        (⟨(walk k.1).1.1, (walk k.1).2.1⟩ : {u // u ∈ A})) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega
    simp only [Function.Injective, not_forall, exists_prop] at hnot_inj
    rcases hnot_inj with ⟨k₁, k₂, heq, hne_k⟩
    have hval : (walk k₁.1).1.1 = (walk k₂.1).1.1 := congrArg Subtype.val heq
    have hne_val : k₁.1 ≠ k₂.1 := fun h ↦ hne_k (Fin.ext h)
    have hord : ∃ a b : ℕ, a < b ∧ (walk a).1.1 = (walk b).1.1 := by
      rcases Nat.lt_or_gt_of_ne hne_val with h | h
      · exact ⟨k₁.1, k₂.1, h, hval⟩
      · exact ⟨k₂.1, k₁.1, h, hval.symm⟩
    rcases hord with ⟨a, b, hab, hwb⟩
    refine ⟨b - a, by omega, fun t ↦ (walk (a + t.1)).1.1, fun t ↦ (walk (a + t.1)).1.2,
      fun t ↦ (walk (a + t.1)).2.1, fun t ↦ (walk (a + t.1)).2.2.1,
      fun t ↦ (walk (a + t.1)).2.2.2, fun t ↦ ?_⟩
    by_cases hlast : t.1 + 1 = b - a
    · have hm : (t.1 + 1) % (b - a) = 0 := by rw [hlast, Nat.mod_self]
      have hab_eq : a + t.1 + 1 = b := by omega
      have hw := hwalk_E2 (a + t.1)
      rw [hab_eq] at hw
      dsimp only
      rwa [hm, add_zero, hwb]
    · have hm : (t.1 + 1) % (b - a) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hm, Nat.add_assoc] using hwalk_E2 (a + t.1)
  let L₀ := Nat.find hex
  have hG0 : GoodLen L₀ := Nat.find_spec hex
  have hminL : ∀ L' < L₀, ¬ GoodLen L' := fun L' hlt ↦ Nat.find_min hex hlt
  rcases hG0 with ⟨hL1, x, y, hxA, hyB, hE1, hE2⟩
  have hL2 : 2 ≤ L₀ := by
    by_contra hlt; have hEq : L₀ = 1 := by omega
    have h1 := hE1 ⟨0, by omega⟩
    have h2 := hE2 ⟨0, by omega⟩
    have hm : (0 + 1) % L₀ = 0 := by rw [hEq]
    have h2' : E₂.Adj (x ⟨0, by omega⟩) (y ⟨0, by omega⟩) := by
      convert h2 using 2; exact Fin.ext hm.symm
    exact disjoint_iff_not_adj.mp hdisjE _ _ ⟨h1, h2'⟩
  have hx_inj : Function.Injective x := by
    intro t₁ t₂ heq; by_contra hne_t
    have hord : ∃ a b : Fin L₀, a.1 < b.1 ∧ x a = x b := by
      rcases Nat.lt_or_gt_of_ne (fun h ↦ hne_t (Fin.ext h)) with h | h
      · exact ⟨t₁, t₂, h, heq⟩
      · exact ⟨t₂, t₁, h, heq.symm⟩
    rcases hord with ⟨a, b, hab, hxab⟩
    refine hminL (b.1 - a.1) (by omega) ⟨by omega,
      fun s ↦ x ⟨a.1 + s.1, by omega⟩, fun s ↦ y ⟨a.1 + s.1, by omega⟩,
      fun _ ↦ hxA _, fun _ ↦ hyB _, fun _ ↦ hE1 _, fun s ↦ ?_⟩
    by_cases hlast : s.1 + 1 = b.1 - a.1
    · have hm : (s.1 + 1) % (b.1 - a.1) = 0 := by rw [hlast, Nat.mod_self]
      have h1 : (a.1 + s.1 + 1) % L₀ = b.1 := by
        rw [show a.1 + s.1 + 1 = b.1 by omega, Nat.mod_eq_of_lt b.2]
      have he := hE2 ⟨a.1 + s.1, by omega⟩
      have hxe : x ⟨(a.1 + s.1 + 1) % L₀, Nat.mod_lt _ (by omega)⟩ = x a := by
        rw [hxab]; congr 1; exact Fin.ext h1
      simpa [hm, ← hxe] using he
    · have hm : (s.1 + 1) % (b.1 - a.1) = s.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : (a.1 + s.1 + 1) % L₀ = a.1 + (s.1 + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have he := hE2 ⟨a.1 + s.1, by omega⟩
      convert he using 2; exact Fin.ext (by dsimp; rw [hm, h1])
  have hy_inj : Function.Injective y := by
    intro t₁ t₂ heq; by_contra hne_t
    have hord : ∃ a b : Fin L₀, a.1 < b.1 ∧ y a = y b := by
      rcases Nat.lt_or_gt_of_ne (fun h ↦ hne_t (Fin.ext h)) with h | h
      · exact ⟨t₁, t₂, h, heq⟩
      · exact ⟨t₂, t₁, h, heq.symm⟩
    rcases hord with ⟨a, b, hab, hyab⟩
    refine hminL (b.1 - a.1) (by omega) ⟨by omega,
      fun s ↦ x ⟨a.1 + 1 + s.1, by omega⟩, fun s ↦ y ⟨a.1 + 1 + s.1, by omega⟩,
      fun _ ↦ hxA _, fun _ ↦ hyB _, fun _ ↦ hE1 _, fun s ↦ ?_⟩
    by_cases hlast : s.1 + 1 = b.1 - a.1
    · have hm : (s.1 + 1) % (b.1 - a.1) = 0 := by rw [hlast, Nat.mod_self]
      have h1 : (a.1 + 1) % L₀ = a.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have he := hE2 a
      have hyb : y ⟨a.1 + 1 + s.1, by omega⟩ = y a := by
        rw [hyab]; congr 1; exact Fin.ext (by dsimp; omega)
      have hxa : x ⟨a.1 + 1 + (s.1 + 1) % (b.1 - a.1), by omega⟩ =
          x ⟨(a.1 + 1) % L₀, Nat.mod_lt _ (by omega)⟩ := by
        congr 1; exact Fin.ext (by dsimp; omega)
      dsimp only; rwa [hyb, hxa]
    · have hm : (s.1 + 1) % (b.1 - a.1) = s.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : (a.1 + 1 + s.1 + 1) % L₀ = a.1 + 1 + (s.1 + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have he := hE2 ⟨a.1 + 1 + s.1, by omega⟩
      convert he using 2; exact Fin.ext (by dsimp; rw [hm, h1])
  exact ⟨L₀, hL2, x, y, hx_inj, hy_inj, hxA, hyB, hE1, hE2⟩

/-- **Bipartite transformer**: for any two edge-disjoint bipartite subgraphs `E₁, E₂ ≤ G` between
`P i` and `P j` (`i ≠ j`) supported inside `F` with equal vertex cross-degrees and `m` edges, builds
`T ≤ G` on at most `(6 * r + 2) * m` fresh vertices per part outside `F` such that both `E₁ ⊔ T`
and `E₂ ⊔ T` admit pure `K_r`-decompositions. -/
theorem exists_bipartite_transformer {r : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
        (1 - 1 / ((r : ℝ) + 1) + η) * (n : ℝ) ≤
          (G.multipartiteMinDegree (multipartitePart r n) : ℝ) →
        ∀ {i j : Fin r}, i ≠ j →
        ∀ (E₁ E₂ : SimpleGraph (Fin r × Fin n)) [DecidableRel E₁.Adj] [DecidableRel E₂.Adj]
          (F : Finset (Fin r × Fin n)),
          E₁ ≤ G → E₂ ≤ G → Disjoint E₁ E₂ →
          (∀ a b, E₁.Adj a b → ((a ∈ multipartitePart r n i ∧ b ∈ multipartitePart r n j) ∨
            (a ∈ multipartitePart r n j ∧ b ∈ multipartitePart r n i)) ∧ a ∈ F ∧ b ∈ F) →
          (∀ a b, E₂.Adj a b → ((a ∈ multipartitePart r n i ∧ b ∈ multipartitePart r n j) ∨
            (a ∈ multipartitePart r n j ∧ b ∈ multipartitePart r n i)) ∧ a ∈ F ∧ b ∈ F) →
          (∀ u ∈ multipartitePart r n i,
            E₁.crossDegree (multipartitePart r n j) u =
            E₂.crossDegree (multipartitePart r n j) u) →
          (∀ v ∈ multipartitePart r n j,
            E₁.crossDegree (multipartitePart r n i) v =
            E₂.crossDegree (multipartitePart r n i) v) →
          (∀ k : Fin r, ((F ∩ multipartitePart r n k).card : ℝ) +
            (((6 * r + 2) * ∑ u ∈ multipartitePart r n i,
              E₁.crossDegree (multipartitePart r n j) u : ℕ) : ℝ) ≤ (η / 2) * (n : ℝ)) →
        ∃ (T : SimpleGraph (Fin r × Fin n)) (W : Finset (Fin r × Fin n)),
          T ≤ G ∧ Disjoint W F ∧
          (∀ k : Fin r, (W ∩ multipartitePart r n k).card ≤
            (6 * r + 2) * ∑ u ∈ multipartitePart r n i,
              E₁.crossDegree (multipartitePart r n j) u) ∧
          (∀ a b, T.Adj a b → (a ∈ W ∨ b ∈ W) ∧ a ∈ W ∪ F ∧ b ∈ W ∪ F) ∧
          Disjoint T E₁ ∧ Disjoint T E₂ ∧
          (E₁ ⊔ T).HasPureCliqueDecomp r ∧ (E₂ ⊔ T).HasPureCliqueDecomp r := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_cycle_transformer hr hη
  refine ⟨N₀, fun {n} hn G _ hmin {i j} hij E₁ E₂ _ _ F hE1_le hE2_le hdisjE
      hE1_bip hE2_bip hdegA hdegB hF ↦ ?_⟩
  have hcyc := @hN₀ n hn G _ hmin
  let Pi := multipartitePart r n i
  let Pj := multipartitePart r n j
  have hmain : ∀ (m : ℕ) (E₁ E₂ : SimpleGraph (Fin r × Fin n))
      [DecidableRel E₁.Adj] [DecidableRel E₂.Adj] (F : Finset (Fin r × Fin n)),
      ∑ u ∈ Pi, E₁.crossDegree Pj u = m →
      E₁ ≤ G → E₂ ≤ G → Disjoint E₁ E₂ →
      (∀ a b, E₁.Adj a b → ((a ∈ Pi ∧ b ∈ Pj) ∨ (a ∈ Pj ∧ b ∈ Pi)) ∧ a ∈ F ∧ b ∈ F) →
      (∀ a b, E₂.Adj a b → ((a ∈ Pi ∧ b ∈ Pj) ∨ (a ∈ Pj ∧ b ∈ Pi)) ∧ a ∈ F ∧ b ∈ F) →
      (∀ u ∈ Pi, E₁.crossDegree Pj u = E₂.crossDegree Pj u) →
      (∀ v ∈ Pj, E₁.crossDegree Pi v = E₂.crossDegree Pi v) →
      (∀ k : Fin r, ((F ∩ multipartitePart r n k).card : ℝ) +
        (((6 * r + 2) * m : ℕ) : ℝ) ≤ (η / 2) * (n : ℝ)) →
      ∃ (T : SimpleGraph (Fin r × Fin n)) (W : Finset (Fin r × Fin n)),
        T ≤ G ∧ Disjoint W F ∧
        (∀ k : Fin r, (W ∩ multipartitePart r n k).card ≤ (6 * r + 2) * m) ∧
        (∀ a b, T.Adj a b → (a ∈ W ∨ b ∈ W) ∧ a ∈ W ∪ F ∧ b ∈ W ∪ F) ∧
        Disjoint T E₁ ∧ Disjoint T E₂ ∧
        (E₁ ⊔ T).HasPureCliqueDecomp r ∧ (E₂ ⊔ T).HasPureCliqueDecomp r := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro E₁ E₂ _ _ F hm hE1_le hE2_le hdisjE hE1_bip hE2_bip hdegA hdegB hF
      by_cases hm0 : m = 0
      · subst hm0
        have hE1_bot : E₁ = ⊥ := by
          ext a b; simp only [bot_adj, iff_false]; intro hab
          have h0 : ∀ u ∈ Pi, E₁.crossDegree Pj u = 0 :=
            fun u hu ↦ Finset.sum_eq_zero_iff.mp hm u hu
          rcases (hE1_bip a b hab).1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hpos : 0 < E₁.crossDegree Pj a := by
              rw [crossDegree_def]; exact Finset.card_pos.mpr
                ⟨b, (E₁.mem_crossNeighbors_iff Pj a b).mpr ⟨hb, hab⟩⟩
            have := h0 a ha; omega
          · have hpos : 0 < E₁.crossDegree Pj b := by
              rw [crossDegree_def]; exact Finset.card_pos.mpr
                ⟨a, (E₁.mem_crossNeighbors_iff Pj b a).mpr ⟨ha, hab.symm⟩⟩
            have := h0 b hb; omega
        have hE2_bot : E₂ = ⊥ := by
          ext a b; simp only [bot_adj, iff_false]; intro hab
          have h0 : ∀ u ∈ Pi, E₂.crossDegree Pj u = 0 := fun u hu ↦ by
            rw [← hdegA u hu]; exact Finset.sum_eq_zero_iff.mp hm u hu
          rcases (hE2_bip a b hab).1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hpos : 0 < E₂.crossDegree Pj a := by
              rw [crossDegree_def]; exact Finset.card_pos.mpr
                ⟨b, (E₂.mem_crossNeighbors_iff Pj a b).mpr ⟨hb, hab⟩⟩
            have := h0 a ha; omega
          · have hpos : 0 < E₂.crossDegree Pj b := by
              rw [crossDegree_def]; exact Finset.card_pos.mpr
                ⟨a, (E₂.mem_crossNeighbors_iff Pj b a).mpr ⟨ha, hab.symm⟩⟩
            have := h0 b hb; omega
        refine ⟨⊥, ∅, bot_le, Finset.disjoint_empty_left _, fun _ ↦ by simp,
          fun _ _ h ↦ h.elim, disjoint_bot_left, disjoint_bot_left, ?_, ?_⟩
        · rw [hE1_bot, sup_bot_eq]; exact hasPureCliqueDecomp_bot r
        · rw [hE2_bot, sup_bot_eq]; exact hasPureCliqueDecomp_bot r
      · have hne : ∃ u ∈ Pi, ∃ v ∈ Pj, E₁.Adj u v := by
          have hpos : 0 < ∑ u ∈ Pi, E₁.crossDegree Pj u := by omega
          rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos) with ⟨u, hu, hdeg⟩
          rw [crossDegree_def] at hdeg
          rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hdeg) with ⟨v, hv⟩
          have hm' := (E₁.mem_crossNeighbors_iff Pj u v).mp hv
          exact ⟨u, hu, v, hm'.1, hm'.2⟩
        obtain ⟨L, hL, x, y, hx_inj, hy_inj, hxP, hyP, hEx1, hEx2⟩ :=
          exists_alternating_cycle hdisjE hdegA hdegB hne
        let C₁ := cycleE1 x y
        let C₂ := cycleE2 (by omega) x y
        have hC1_le : C₁ ≤ E₁ := Finset.sup_le fun t _ ↦ edgeGraph_le_of_adj (hEx1 t)
        have hC2_le : C₂ ≤ E₂ := Finset.sup_le fun t _ ↦ edgeGraph_le_of_adj (hEx2 t)
        have hne_ij : ∀ u ∈ Pi, ∀ v ∈ Pj, u ≠ v := fun u hu v hv h ↦
          hij ((mem_multipartitePart_iff.mp hu).symm.trans
            ((congrArg Prod.fst h).trans (mem_multipartitePart_iff.mp hv)))
        have hC1_degA : ∀ u ∈ Pi, C₁.crossDegree Pj u =
            if ∃ t : Fin L, x t = u then 1 else 0 := fun u hu ↦ by
          rw [crossDegree_def]; split_ifs with hex
          · rcases hex with ⟨t₀, rfl⟩
            have heq : C₁.crossNeighbors Pj (x t₀) = {y t₀} := by
              ext w; simp only [mem_crossNeighbors_iff, Finset.mem_singleton, C₁, cycleE1,
                finsetSup_adj, edgeGraph_adj, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hwP, t, _, ⟨htx, hty⟩ | ⟨htx, _⟩⟩
                · have ht := hx_inj htx.symm; subst ht; exact hty
                · exact (hne_ij _ (hxP t₀) _ (hyP t) htx).elim
              · rintro rfl; exact ⟨hyP t₀, t₀, hne_ij _ (hxP t₀) _ (hyP t₀), Or.inl ⟨rfl, rfl⟩⟩
            rw [heq, Finset.card_singleton]
          · have heq : C₁.crossNeighbors Pj u = ∅ := by
              ext w; simp only [mem_crossNeighbors_iff, Finset.notMem_empty, iff_false, C₁,
                cycleE1, finsetSup_adj, edgeGraph_adj, Finset.mem_univ, true_and]
              rintro ⟨_, t, _, ⟨htx, _⟩ | ⟨htx, _⟩⟩
              · exact hex ⟨t, htx.symm⟩
              · exact hne_ij u hu (y t) (hyP t) htx
            rw [heq, Finset.card_empty]
        have hC2_degA : ∀ u ∈ Pi, C₂.crossDegree Pj u =
            if ∃ t : Fin L, x t = u then 1 else 0 := fun u hu ↦ by
          rw [crossDegree_def]; split_ifs with hex
          · rcases hex with ⟨t₀, rfl⟩
            let tprev : Fin L := ⟨(t₀.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
            have htprev : (tprev.1 + 1) % L = t₀.1 := by
              dsimp only [tprev]; rw [Nat.mod_add_mod, show t₀.1 + L - 1 + 1 = t₀.1 + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt t₀.2]
            have heq : C₂.crossNeighbors Pj (x t₀) = {y tprev} := by
              ext w; simp only [mem_crossNeighbors_iff, Finset.mem_singleton, C₂, cycleE2,
                finsetSup_adj, edgeGraph_adj, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, t, _, ⟨htx, hty⟩ | ⟨htx, _⟩⟩
                · have hmod := congrArg Fin.val (hx_inj htx)
                  dsimp at hmod
                  have ht_eq : t = tprev := by
                    apply Fin.ext; dsimp [tprev]
                    have ht2 := t.2; have ht02 := t₀.2
                    by_cases hlast : t.1 + 1 = L
                    · have h0 : t₀.1 = 0 := by rw [hlast, Nat.mod_self] at hmod; omega
                      rw [h0, Nat.mod_eq_of_lt (by omega)]; omega
                    · have h1 : t.1 + 1 = t₀.1 := by
                        rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
                      have hsub : t₀.1 + L - 1 = t.1 + L := by omega
                      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
                  subst ht_eq; exact hty
                · exact (hne_ij _ (hxP t₀) _ (hyP t) htx).elim
              · rintro rfl
                refine ⟨hyP tprev, tprev, hne_ij _ (hxP t₀) _ (hyP tprev), Or.inl ⟨?_, rfl⟩⟩
                congr 1; exact Fin.ext htprev.symm
            rw [heq, Finset.card_singleton]
          · have heq : C₂.crossNeighbors Pj u = ∅ := by
              ext w; simp only [mem_crossNeighbors_iff, Finset.notMem_empty, iff_false, C₂,
                cycleE2, finsetSup_adj, edgeGraph_adj, Finset.mem_univ, true_and]
              rintro ⟨_, t, _, ⟨htx, _⟩ | ⟨htx, _⟩⟩
              · exact hex ⟨⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩, htx.symm⟩
              · exact hne_ij u hu (y t) (hyP t) htx
            rw [heq, Finset.card_empty]
        have hC1_degB : ∀ v ∈ Pj, C₁.crossDegree Pi v =
            if ∃ t : Fin L, y t = v then 1 else 0 := fun v hv ↦ by
          rw [crossDegree_def]; split_ifs with hex
          · rcases hex with ⟨t₀, rfl⟩
            have heq : C₁.crossNeighbors Pi (y t₀) = {x t₀} := by
              ext w; simp only [mem_crossNeighbors_iff, Finset.mem_singleton, C₁, cycleE1,
                finsetSup_adj, edgeGraph_adj, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hwP, t, _, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                · exact (hne_ij _ (hxP t) _ (hyP t₀) h1.symm).elim
                · have ht := hy_inj h1.symm; subst ht; exact h2
              · rintro rfl
                exact ⟨hxP t₀, t₀, (hne_ij _ (hxP t₀) _ (hyP t₀)).symm, Or.inr ⟨rfl, rfl⟩⟩
            rw [heq, Finset.card_singleton]
          · have heq : C₁.crossNeighbors Pi v = ∅ := by
              ext w; simp only [mem_crossNeighbors_iff, Finset.notMem_empty, iff_false, C₁,
                cycleE1, finsetSup_adj, edgeGraph_adj, Finset.mem_univ, true_and]
              rintro ⟨_, t, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
              · exact hne_ij (x t) (hxP t) v hv h1.symm
              · exact hex ⟨t, h1.symm⟩
            rw [heq, Finset.card_empty]
        have hC2_degB : ∀ v ∈ Pj, C₂.crossDegree Pi v =
            if ∃ t : Fin L, y t = v then 1 else 0 := fun v hv ↦ by
          rw [crossDegree_def]; split_ifs with hex
          · rcases hex with ⟨t₀, rfl⟩
            have heq : C₂.crossNeighbors Pi (y t₀) =
                {x ⟨(t₀.1 + 1) % L, Nat.mod_lt _ (by omega)⟩} := by
              ext w; simp only [mem_crossNeighbors_iff, Finset.mem_singleton, C₂, cycleE2,
                finsetSup_adj, edgeGraph_adj, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, t, _, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                · exact (hne_ij _ (hxP _) _ (hyP t₀) h1.symm).elim
                · have ht := hy_inj h1.symm; subst ht; exact h2
              · rintro rfl
                exact ⟨hxP _, t₀, (hne_ij _ (hxP _) _ (hyP t₀)).symm, Or.inr ⟨rfl, rfl⟩⟩
            rw [heq, Finset.card_singleton]
          · have heq : C₂.crossNeighbors Pi v = ∅ := by
              ext w; simp only [mem_crossNeighbors_iff, Finset.notMem_empty, iff_false, C₂,
                cycleE2, finsetSup_adj, edgeGraph_adj, Finset.mem_univ, true_and]
              rintro ⟨_, t, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
              · exact hne_ij (x _) (hxP _) v hv h1.symm
              · exact hex ⟨t, h1.symm⟩
            rw [heq, Finset.card_empty]
        have hC1_sum : ∑ u ∈ Pi, C₁.crossDegree Pj u = L := by
          rw [Finset.sum_congr rfl hC1_degA, Finset.sum_boole]
          have heq : Pi.filter (fun u ↦ ∃ t : Fin L, x t = u) = Finset.univ.image x := by
            ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ h.2, fun ⟨t, ht⟩ ↦ ⟨ht ▸ hxP t, t, ht⟩⟩
          rw [heq, Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin,
            Nat.cast_id]
        have hL_le_m : L ≤ m := by
          rw [← hC1_sum, ← hm]
          exact Finset.sum_le_sum fun u _ ↦ by
            rw [crossDegree_def, crossDegree_def]
            exact Finset.card_le_card fun w hw ↦
              (E₁.mem_crossNeighbors_iff Pj u w).mpr
                ⟨((C₁.mem_crossNeighbors_iff Pj u w).mp hw).1,
                 hC1_le ((C₁.mem_crossNeighbors_iff Pj u w).mp hw).2⟩
        have hF_L : ∀ k, ((F ∩ multipartitePart r n k).card : ℝ) +
            (((6 * r + 2) * L : ℕ) : ℝ) ≤ (η / 2) * (n : ℝ) := fun k ↦ by
          have h1 := hF k
          have h2 : (((6 * r + 2) * L : ℕ) : ℝ) ≤ (((6 * r + 2) * m : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_left (6 * r + 2) hL_le_m
          linarith
        obtain ⟨Sc, Wc, hSc_le, hWc_d, hWc_c, hSc_s, hSc_l, hSc_r⟩ :=
          hcyc hL F hF_L hij x y hx_inj hy_inj hxP hyP
            (fun t ↦ (hE1_bip _ _ (hEx1 t)).2.1) (fun t ↦ (hE1_bip _ _ (hEx1 t)).2.2)
            (fun t ↦ hE1_le (hEx1 t)) (fun t ↦ hE2_le (hEx2 t))
        let E₁' := E₁ \ C₁
        let E₂' := E₂ \ C₂
        let F' := F ∪ Wc
        have hm' : ∑ u ∈ Pi, E₁'.crossDegree Pj u = m - L := by
          have hle_u : ∀ u ∈ Pi, C₁.crossDegree Pj u ≤ E₁.crossDegree Pj u := fun u _ ↦ by
            rw [crossDegree_def, crossDegree_def]
            exact Finset.card_le_card fun w hw ↦
              (E₁.mem_crossNeighbors_iff Pj u w).mpr
                ⟨((C₁.mem_crossNeighbors_iff Pj u w).mp hw).1,
                 hC1_le ((C₁.mem_crossNeighbors_iff Pj u w).mp hw).2⟩
          have hadd : (∑ u ∈ Pi, E₁'.crossDegree Pj u) + ∑ u ∈ Pi, C₁.crossDegree Pj u =
              ∑ u ∈ Pi, E₁.crossDegree Pj u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [crossDegree_sdiff_of_le hC1_le, Nat.sub_add_cancel (hle_u u hu)]
          rw [hC1_sum, hm] at hadd; omega
        have hF'_c : ∀ k, ((F' ∩ multipartitePart r n k).card : ℝ) +
            (((6 * r + 2) * (m - L) : ℕ) : ℝ) ≤ (η / 2) * (n : ℝ) := fun k ↦ by
          have h1 : (F' ∩ multipartitePart r n k).card ≤
              (F ∩ multipartitePart r n k).card + (6 * r + 2) * L :=
            (card_union_inter_le F Wc _).trans (Nat.add_le_add_left (hWc_c k) _)
          have h2 : (6 * r + 2) * L + (6 * r + 2) * (m - L) = (6 * r + 2) * m := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hL_le_m]
          have h1R : ((F' ∩ multipartitePart r n k).card : ℝ) ≤
              ((F ∩ multipartitePart r n k).card : ℝ) + (((6 * r + 2) * L : ℕ) : ℝ) := by
            exact_mod_cast h1
          have h2R : (((6 * r + 2) * L : ℕ) : ℝ) + (((6 * r + 2) * (m - L) : ℕ) : ℝ) =
              (((6 * r + 2) * m : ℕ) : ℝ) := by exact_mod_cast h2
          linarith [hF k]
        obtain ⟨T', W', hT'_le, hW'_d, hW'_c, hT'_s, hT'_d1, hT'_d2, hT'_l, hT'_r⟩ :=
          ih (m - L) (by omega) E₁' E₂' F' hm'
            (sdiff_le.trans hE1_le) (sdiff_le.trans hE2_le)
            (hdisjE.mono sdiff_le sdiff_le)
            (fun a b h ↦ ⟨(hE1_bip a b h.1).1, Finset.mem_union_left _ (hE1_bip a b h.1).2.1,
              Finset.mem_union_left _ (hE1_bip a b h.1).2.2⟩)
            (fun a b h ↦ ⟨(hE2_bip a b h.1).1, Finset.mem_union_left _ (hE2_bip a b h.1).2.1,
              Finset.mem_union_left _ (hE2_bip a b h.1).2.2⟩)
            (fun u hu ↦ by
              rw [crossDegree_sdiff_of_le hC1_le, crossDegree_sdiff_of_le hC2_le,
                hdegA u hu, hC1_degA u hu, hC2_degA u hu])
            (fun v hv ↦ by
              rw [crossDegree_sdiff_of_le hC1_le, crossDegree_sdiff_of_le hC2_le,
                hdegB v hv, hC1_degB v hv, hC2_degB v hv])
            hF'_c
        let T := Sc ⊔ T'
        let W := Wc ∪ W'
        have hW_d : Disjoint W F := Finset.disjoint_union_left.mpr
          ⟨hWc_d, hW'_d.mono_right Finset.subset_union_left⟩
        have hW_c : ∀ k, (W ∩ multipartitePart r n k).card ≤ (6 * r + 2) * m := fun k ↦ by
          have h1 := card_union_inter_le Wc W' (multipartitePart r n k)
          have h2 := hWc_c k; have h3 := hW'_c k
          have h4 : (6 * r + 2) * L + (6 * r + 2) * (m - L) = (6 * r + 2) * m := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hL_le_m]
          dsimp only [W]; omega
        have hT_s : ∀ a b, T.Adj a b → (a ∈ W ∨ b ∈ W) ∧ a ∈ W ∪ F ∧ b ∈ W ∪ F := by
          intro a b hab
          rcases hab with h1 | h2
          · have hs := hSc_s a b h1
            exact ⟨hs.1.elim (fun h ↦ Or.inl (Finset.mem_union_left _ h))
                (fun h ↦ Or.inr (Finset.mem_union_left _ h)),
              (Finset.mem_union.mp hs.2.1).elim (fun h ↦ Finset.mem_union_left _
                (Finset.mem_union_left _ h)) (fun h ↦ Finset.mem_union_right _ h),
              (Finset.mem_union.mp hs.2.2).elim (fun h ↦ Finset.mem_union_left _
                (Finset.mem_union_left _ h)) (fun h ↦ Finset.mem_union_right _ h)⟩
          · have hs := hT'_s a b h2
            have hF'_WF : ∀ z ∈ F', z ∈ W ∪ F := fun z hz ↦
              (Finset.mem_union.mp hz).elim (fun h ↦ Finset.mem_union_right _ h)
                (fun h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h))
            exact ⟨hs.1.elim (fun h ↦ Or.inl (Finset.mem_union_right _ h))
                (fun h ↦ Or.inr (Finset.mem_union_right _ h)),
              (Finset.mem_union.mp hs.2.1).elim (fun h ↦ Finset.mem_union_left _
                (Finset.mem_union_right _ h)) (hF'_WF a),
              (Finset.mem_union.mp hs.2.2).elim (fun h ↦ Finset.mem_union_left _
                (Finset.mem_union_right _ h)) (hF'_WF b)⟩
        have hT_dE : ∀ H : SimpleGraph (Fin r × Fin n),
            (∀ a b, H.Adj a b → a ∈ F ∧ b ∈ F) → Disjoint T H := fun H hH ↦
          disjoint_of_edge_touch_disjoint (fun a b h ↦ (hT_s a b h).1) fun a b hab ↦
            ⟨fun h ↦ Finset.disjoint_left.mp hW_d h (hH a b hab).1,
             fun h ↦ Finset.disjoint_left.mp hW_d h (hH a b hab).2⟩
        have hSc_dE' : ∀ H : SimpleGraph (Fin r × Fin n),
            (∀ a b, H.Adj a b → a ∈ F ∧ b ∈ F) → Disjoint Sc H := fun H hH ↦
          disjoint_of_edge_touch_disjoint (fun a b h ↦ (hSc_s a b h).1) fun a b hab ↦
            ⟨fun h ↦ Finset.disjoint_left.mp hWc_d h (hH a b hab).1,
             fun h ↦ Finset.disjoint_left.mp hWc_d h (hH a b hab).2⟩
        have hT'_dF' : ∀ H : SimpleGraph (Fin r × Fin n),
            (∀ a b, H.Adj a b → a ∈ F' ∧ b ∈ F') → Disjoint H T' := fun H hH ↦
          (disjoint_of_edge_touch_disjoint (fun a b h ↦ (hT'_s a b h).1) fun a b hab ↦
            ⟨fun h ↦ Finset.disjoint_left.mp hW'_d h (hH a b hab).1,
             fun h ↦ Finset.disjoint_left.mp hW'_d h (hH a b hab).2⟩).symm
        have hE1_eq : E₁ ⊔ T = (C₁ ⊔ Sc) ⊔ (E₁' ⊔ T') := by
          have hsp : E₁ = C₁ ⊔ E₁' := by
            ext a b; simp only [sup_adj, sdiff_adj, E₁']
            exact ⟨fun h ↦ if hc : C₁.Adj a b then Or.inl hc else Or.inr ⟨h, hc⟩,
              fun h ↦ h.elim (fun hc ↦ hC1_le hc) (fun h ↦ h.1)⟩
          conv_lhs => rw [hsp]
          dsimp only [T]; ac_rfl
        have hE2_eq : E₂ ⊔ T = (C₂ ⊔ Sc) ⊔ (E₂' ⊔ T') := by
          have hsp : E₂ = C₂ ⊔ E₂' := by
            ext a b; simp only [sup_adj, sdiff_adj, E₂']
            exact ⟨fun h ↦ if hc : C₂.Adj a b then Or.inl hc else Or.inr ⟨h, hc⟩,
              fun h ↦ h.elim (fun hc ↦ hC2_le hc) (fun h ↦ h.1)⟩
          conv_lhs => rw [hsp]
          dsimp only [T]; ac_rfl
        have hSc_F' : ∀ a b, Sc.Adj a b → a ∈ F' ∧ b ∈ F' := fun a b h ↦ by
          have hs := hSc_s a b h
          exact ⟨(Finset.mem_union.mp hs.2.1).elim (Finset.mem_union_right _)
              (Finset.mem_union_left _),
            (Finset.mem_union.mp hs.2.2).elim (Finset.mem_union_right _)
              (Finset.mem_union_left _)⟩
        refine ⟨T, W, sup_le hSc_le hT'_le, hW_d, hW_c, hT_s,
          hT_dE E₁ fun a b h ↦ (hE1_bip a b h).2, hT_dE E₂ fun a b h ↦ (hE2_bip a b h).2, ?_, ?_⟩
        · rw [hE1_eq]
          exact hasPureCliqueDecomp_sup_of_disjoint hSc_l hT'_l
            (disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr
              ⟨disjoint_sdiff_self_right, hT'_dF' C₁ fun a b h ↦
                ⟨Finset.mem_union_left _ (hE1_bip a b (hC1_le h)).2.1,
                 Finset.mem_union_left _ (hE1_bip a b (hC1_le h)).2.2⟩⟩,
              disjoint_sup_right.mpr ⟨hSc_dE' E₁' fun a b h ↦ (hE1_bip a b h.1).2,
                hT'_dF' Sc hSc_F'⟩⟩)
        · rw [hE2_eq]
          exact hasPureCliqueDecomp_sup_of_disjoint hSc_r hT'_r
            (disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr
              ⟨disjoint_sdiff_self_right, hT'_dF' C₂ fun a b h ↦
                ⟨Finset.mem_union_left _ (hE2_bip a b (hC2_le h)).2.1,
                 Finset.mem_union_left _ (hE2_bip a b (hC2_le h)).2.2⟩⟩,
              disjoint_sup_right.mpr ⟨hSc_dE' E₂' fun a b h ↦ (hE2_bip a b h.1).2,
                hT'_dF' Sc hSc_F'⟩⟩)
  exact hmain _ E₁ E₂ F rfl hE1_le hE2_le hdisjE hE1_bip hE2_bip hdegA hdegB hF

end CycleAndBipartite


end SimpleGraph
