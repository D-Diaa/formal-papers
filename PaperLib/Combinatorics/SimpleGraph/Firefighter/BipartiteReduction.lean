/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Firefighter.BipartiteGadget

import Mathlib.Tactic.Linarith

/-!
# Soundness and Completeness of the Bipartite Firefighter Reduction

Establishes exact membership equivalences between `Computability.independentSetLanguage` and the
four firefighting decision languages (`bFirefighterLanguage`, `bFirefighterBipartiteLanguage`,
`bFirefighterConnectedLanguage`, and `bFirefighterConnectedBipartiteSingletonLanguage`) under the
layered bipartite reduction `Computability.independentSetToFirefighterBipartite` for every `1 ≤ b`.

## Main declarations

- `Computability.independentSetToFirefighterBipartite_mem_general_iff`: equivalence with
  `bFirefighterLanguage b` for every `1 ≤ b`.
- `Computability.independentSetToFirefighterBipartite_mem_bipartite_iff`: equivalence with
  `bFirefighterBipartiteLanguage b`.
- `Computability.independentSetToFirefighterBipartite_mem_connected_iff`: equivalence with
  `bFirefighterConnectedLanguage b`.
- `Computability.independentSetToFirefighterBipartite_mem_iff`: equivalence with
  `bFirefighterConnectedBipartiteSingletonLanguage b`.
-/

public section

namespace Computability

open BipartiteGadget

/-! ### 1. Disjointness, Canonical Saved Block, and Pair Counting -/

section Correctness

private lemma disjoint_of_lt_le {N a : ℕ} {A B : Finset (Fin N)}
    (hA : ∀ x ∈ A, x.1 < a) (hB : ∀ x ∈ B, a ≤ x.1) : Disjoint A B :=
  Finset.disjoint_left.mpr fun x hxA hxB ↦ Nat.not_le_of_lt (hA x hxA) (hB x hxB)

private noncomputable def savedBlock (b n k : ℕ) (S : Finset (Fin n))
    (P : Finset (Fin n × Fin n)) : Finset (Fin (ffVerts b n k)) :=
  ((Finset.univ : Finset (Fin k × Fin (b - 1))).image (fun p ↦ vDStar b n k p.1 p.2)) ∪
  (((Finset.univ : Finset (Fin k × Fin (b - 1) × Fin (ffWD b n k))).image
    (fun p ↦ vDLeaf b n k p.1 p.2.1 p.2.2)) ∪
  (((Finset.univ : Finset (Fin b)).image (vDFinal b n k)) ∪
  (((Finset.univ : Finset (Fin b × Fin (ffWD b n k))).image
    (fun p ↦ vDFinalLeaf b n k p.1 p.2)) ∪
  ((S.image (vOrig b n k)) ∪
  (((S ×ˢ (Finset.univ : Finset (Fin (ffWV b n k)))).image (fun p ↦ vOrigLeaf b n k p.1 p.2)) ∪
  (P.image (fun p ↦ vPair b n k p.1 p.2)))))))

private lemma mem_savedBlock_dStar {b n k : ℕ} {S : Finset (Fin n)} {P : Finset (Fin n × Fin n)}
    (t : Fin k) (r : Fin (b - 1)) : vDStar b n k t r ∈ savedBlock b n k S P := by
  simp only [savedBlock, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl ⟨(t, r), rfl⟩

private lemma mem_savedBlock_dLeaf {b n k : ℕ} {S : Finset (Fin n)} {P : Finset (Fin n × Fin n)}
    (t : Fin k) (r : Fin (b - 1)) (l : Fin (ffWD b n k)) :
    vDLeaf b n k t r l ∈ savedBlock b n k S P := by
  simp only [savedBlock, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr (Or.inl ⟨(t, r, l), rfl⟩)

private lemma mem_savedBlock_dFinal {b n k : ℕ} {S : Finset (Fin n)} {P : Finset (Fin n × Fin n)}
    (r : Fin b) : vDFinal b n k r ∈ savedBlock b n k S P := by
  simp only [savedBlock, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))

private lemma mem_savedBlock_dFinalLeaf {b n k : ℕ} {S : Finset (Fin n)}
    {P : Finset (Fin n × Fin n)} (r : Fin b) (l : Fin (ffWD b n k)) :
    vDFinalLeaf b n k r l ∈ savedBlock b n k S P := by
  simp only [savedBlock, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(r, l), rfl⟩)))

private lemma mem_savedBlock_orig {b n k : ℕ} {S : Finset (Fin n)} {P : Finset (Fin n × Fin n)}
    {v : Fin n} (hv : v ∈ S) : vOrig b n k v ∈ savedBlock b n k S P := by
  simp only [savedBlock, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩))))

private lemma mem_savedBlock_origLeaf {b n k : ℕ} {S : Finset (Fin n)}
    {P : Finset (Fin n × Fin n)} {v : Fin n} (hv : v ∈ S) (l : Fin (ffWV b n k)) :
    vOrigLeaf b n k v l ∈ savedBlock b n k S P := by
  simp only [savedBlock, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(v, l), ⟨hv, trivial⟩, rfl⟩)))))

private lemma mem_savedBlock_pair {b n k : ℕ} {S : Finset (Fin n)} {P : Finset (Fin n × Fin n)}
    {u v : Fin n} (hp : (u, v) ∈ P) : vPair b n k u v ∈ savedBlock b n k S P := by
  simp only [savedBlock, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(u, v), hp, rfl⟩)))))

private lemma savedBlock_card (b n k : ℕ) (S : Finset (Fin n)) (P : Finset (Fin n × Fin n)) :
    (savedBlock b n k S P).card =
      ((b - 1) * k + b) * (1 + ffWD b n k) + S.card * (1 + ffWV b n k) + P.card := by
  rcases off_mono b n k with ⟨_, _, h₃₄, h₄₅, h₅₆, h₆₇, h₇₈, _⟩
  let A₁ := (Finset.univ : Finset (Fin k × Fin (b - 1))).image (fun p ↦ vDStar b n k p.1 p.2)
  let A₂ := (Finset.univ : Finset (Fin k × Fin (b - 1) × Fin (ffWD b n k))).image
    (fun p ↦ vDLeaf b n k p.1 p.2.1 p.2.2)
  let A₃ := (Finset.univ : Finset (Fin b)).image (vDFinal b n k)
  let A₄ := (Finset.univ : Finset (Fin b × Fin (ffWD b n k))).image
    (fun p ↦ vDFinalLeaf b n k p.1 p.2)
  let A₅ := S.image (vOrig b n k)
  let A₆ := (S ×ˢ (Finset.univ : Finset (Fin (ffWV b n k)))).image
    (fun p ↦ vOrigLeaf b n k p.1 p.2)
  let A₇ := P.image (fun p ↦ vPair b n k p.1 p.2)
  have hb1 : ∀ x ∈ A₁, x.1 < off₃ b k := by
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩; exact (vDStar_bounds p.1 p.2).2
  have hb2 : ∀ x ∈ A₂, off₃ b k ≤ x.1 ∧ x.1 < off₄ b n k := by
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩; exact vDLeaf_bounds p.1 p.2.1 p.2.2
  have hb3 : ∀ x ∈ A₃, off₄ b n k ≤ x.1 ∧ x.1 < off₅ b n k := by
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩; exact vDFinal_bounds p
  have hb4 : ∀ x ∈ A₄, off₅ b n k ≤ x.1 ∧ x.1 < off₆ b n k := by
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩; exact vDFinalLeaf_bounds p.1 p.2
  have hb5 : ∀ x ∈ A₅, off₆ b n k ≤ x.1 ∧ x.1 < off₇ b n k := by
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩; exact vOrig_bounds p
  have hb6 : ∀ x ∈ A₆, off₇ b n k ≤ x.1 ∧ x.1 < off₈ b n k := by
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩; exact vOrigLeaf_bounds p.1 p.2
  have hb7 : ∀ x ∈ A₇, off₈ b n k ≤ x.1 := by
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩; exact (vPair_bounds p.1 p.2).1
  have hu67 : ∀ x ∈ A₆ ∪ A₇, off₇ b n k ≤ x.1 := fun x hx ↦
    (Finset.mem_union.mp hx).elim (fun h ↦ (hb6 x h).1) (fun h ↦ h₇₈.trans (hb7 x h))
  have hu57 : ∀ x ∈ A₅ ∪ (A₆ ∪ A₇), off₆ b n k ≤ x.1 := fun x hx ↦
    (Finset.mem_union.mp hx).elim (fun h ↦ (hb5 x h).1) (fun h ↦ h₆₇.trans (hu67 x h))
  have hu47 : ∀ x ∈ A₄ ∪ (A₅ ∪ (A₆ ∪ A₇)), off₅ b n k ≤ x.1 := fun x hx ↦
    (Finset.mem_union.mp hx).elim (fun h ↦ (hb4 x h).1) (fun h ↦ h₅₆.trans (hu57 x h))
  have hu37 : ∀ x ∈ A₃ ∪ (A₄ ∪ (A₅ ∪ (A₆ ∪ A₇))), off₄ b n k ≤ x.1 := fun x hx ↦
    (Finset.mem_union.mp hx).elim (fun h ↦ (hb3 x h).1) (fun h ↦ h₄₅.trans (hu47 x h))
  have hu27 : ∀ x ∈ A₂ ∪ (A₃ ∪ (A₄ ∪ (A₅ ∪ (A₆ ∪ A₇)))), off₃ b k ≤ x.1 := fun x hx ↦
    (Finset.mem_union.mp hx).elim (fun h ↦ (hb2 x h).1) (fun h ↦ h₃₄.trans (hu37 x h))
  change (A₁ ∪ (A₂ ∪ (A₃ ∪ (A₄ ∪ (A₅ ∪ (A₆ ∪ A₇)))))).card = _
  rw [Finset.card_union_of_disjoint (disjoint_of_lt_le hb1 hu27),
    Finset.card_union_of_disjoint (disjoint_of_lt_le (fun x h ↦ (hb2 x h).2) hu37),
    Finset.card_union_of_disjoint (disjoint_of_lt_le (fun x h ↦ (hb3 x h).2) hu47),
    Finset.card_union_of_disjoint (disjoint_of_lt_le (fun x h ↦ (hb4 x h).2) hu57),
    Finset.card_union_of_disjoint (disjoint_of_lt_le (fun x h ↦ (hb5 x h).2) hu67),
    Finset.card_union_of_disjoint (disjoint_of_lt_le (fun x h ↦ (hb6 x h).2) hb7),
    Finset.card_image_of_injective _ vDStar_inj, Finset.card_image_of_injective _ vDLeaf_inj,
    Finset.card_image_of_injective _ vDFinal_inj, Finset.card_image_of_injective _ vDFinalLeaf_inj,
    Finset.card_image_of_injective _ vOrig_inj, Finset.card_image_of_injective _ vOrigLeaf_inj,
    Finset.card_image_of_injective _ vPair_inj, Finset.card_product]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring

private noncomputable def pairFinset {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (S ×ˢ S).filter fun p ↦ p.1.1 < p.2.1

private lemma pairFinset_card {n : ℕ} (S : Finset (Fin n)) :
    (pairFinset S).card = S.card.choose 2 := by
  induction S using Finset.induction with
  | empty => simp [pairFinset]
  | @insert a S ha ih =>
    have hsplit : pairFinset (insert a S) =
        pairFinset S ∪ ((S.filter fun x ↦ a.1 < x.1).image (a, ·) ∪
          (S.filter fun x ↦ x.1 < a.1).image (·, a)) := by
      ext ⟨u, v⟩
      simp only [pairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_union, Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨rfl | hu, rfl | hv⟩, huv⟩
        · omega
        · exact Or.inr (Or.inl ⟨v, ⟨hv, huv⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨u, ⟨hu, huv⟩, rfl⟩)
        · exact Or.inl ⟨⟨hu, hv⟩, huv⟩
      · rintro (⟨⟨hu, hv⟩, huv⟩ | (⟨v, ⟨hv, hav⟩, h⟩ | ⟨u, ⟨hu, hua⟩, h⟩))
        · exact ⟨⟨Or.inr hu, Or.inr hv⟩, huv⟩
        · cases h; exact ⟨⟨Or.inl rfl, Or.inr hv⟩, hav⟩
        · cases h; exact ⟨⟨Or.inr hu, Or.inl rfl⟩, hua⟩
    have hd1 : Disjoint (pairFinset S) ((S.filter fun x ↦ a.1 < x.1).image (a, ·) ∪
        (S.filter fun x ↦ x.1 < a.1).image (·, a)) := Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦ by
      simp only [pairFinset, Finset.mem_filter, Finset.mem_product] at h1
      simp only [Finset.mem_union, Finset.mem_image] at h2
      rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h <;> exact ha (by tauto)
    have hd2 : Disjoint ((S.filter fun x ↦ a.1 < x.1).image (a, ·))
        ((S.filter fun x ↦ x.1 < a.1).image (·, a)) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, hx, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, hy, h⟩; cases h
      simp only [Finset.mem_filter] at hx hy; omega
    have hU : S.filter (fun x ↦ a.1 < x.1) ∪ S.filter (fun x ↦ x.1 < a.1) = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
      by_cases h1 : a.1 < x.1
      · exact Or.inl ⟨hx, h1⟩
      · by_cases h2 : x.1 < a.1
        · exact Or.inr ⟨hx, h2⟩
        · have he : x = a := Fin.ext (by omega)
          exact absurd (he ▸ hx) ha
    have hD : Disjoint (S.filter fun x ↦ a.1 < x.1) (S.filter fun x ↦ x.1 < a.1) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hsum := hU ▸ Finset.card_union_of_disjoint hD
    have hch : (S.card + 1).choose 2 = S.card.choose 2 + S.card := by
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ S.card 1
    rw [hsplit, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1), ih,
      Finset.card_insert_of_notMem ha, hch]; omega

/-! ### 2. Completeness and Soundness on the Main Gadget Branch -/

private lemma mem_of_mem_independentSet {b : ℕ} (hb : 1 ≤ b) {I : IndependentSetInstance}
    (hk : 1 ≤ I.2) (hkn : I.2 ≤ I.1.1) (hI : I ∈ independentSetLanguage) :
    ffTarget b I.1.1 I.2 ≤ SimpleGraph.maxVerticesSaved
      (gadgetGraph b I hk)
      (fireSet (fun v : Fin (ffVerts b I.1.1 I.2) ↦ decide (v.1 = 0))) b := by
  let H := gadgetGraph b I hk
  let F : Set (Fin (ffVerts b I.1.1 I.2)) := fireSet fun v ↦ decide (v.1 = 0)
  rw [mem_independentSetLanguage_iff] at hI; rcases hI with ⟨S, hS⟩
  have henum : Fin I.2 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS.card_eq])).symm
  let pos₀ : Fin (I.2 + 1) → Fin b → Fin (ffVerts b I.1.1 I.2) := fun t i ↦
    if ht : t.1 < I.2 then
      if hi : i.1 < b - 1 then vDStar b I.1.1 I.2 ⟨t.1, ht⟩ ⟨i.1, hi⟩
      else vOrig b I.1.1 I.2 (henum ⟨t.1, ht⟩).1
    else vDFinal b I.1.1 I.2 i
  let pos := SimpleGraph.freezeSchedule I.2 pos₀
  rcases off_mono b I.1.1 I.2 with ⟨h12, h23, h34, h45, h56, h67, h78, h8V⟩
  have h0 : ∀ i, pos₀ 0 i ∉ F := fun i hmem ↦ by
    rw [mem_fireSet_iff, decide_eq_true_eq] at hmem
    dsimp only [pos₀] at hmem
    split_ifs at hmem with ht hi
    · have := (vDStar_bounds (n := I.1.1) ⟨(0 : Fin (I.2 + 1)).1, ht⟩ ⟨i.1, hi⟩).1; omega
    · have := (vOrig_bounds (b := b) (k := I.2) (henum ⟨(0 : Fin (I.2 + 1)).1, ht⟩).1).1; omega
    · simp at ht; omega
  have hstep : ∀ t (ht : t < I.2) i,
      pos₀ ⟨t + 1, by omega⟩ i ∉ SimpleGraph.burntSeq H F pos (t + 1) ∧
        SimpleGraph.CanStepMove H (SimpleGraph.burntSeq H F pos (t + 1)) .unrestricted
          (pos₀ ⟨t, by omega⟩ i) (pos₀ ⟨t + 1, by omega⟩ i) := fun t ht i ↦ by
    refine ⟨fun hburn ↦ ?_, trivial⟩
    have hl := mem_burntSeq_vLevelNat_le hk pos hburn; dsimp only [pos₀] at hl
    split_ifs at hl with ht1 hi
    · have hbd := vDStar_bounds (n := I.1.1) ⟨t + 1, ht1⟩ ⟨i.1, hi⟩
      rw [vLevelNat_dStar hbd.1 hbd.2, vDStar_div] at hl; dsimp only at hl; omega
    · have hbd := vOrig_bounds (b := b) (k := I.2) (henum ⟨t + 1, ht1⟩).1
      rw [vLevelNat_orig hbd.1 hbd.2] at hl; omega
    · have hbd := vDFinal_bounds (n := I.1.1) (k := I.2) i
      rw [vLevelNat_dFinal hbd.1 hbd.2] at hl; omega
  have hstrat : SimpleGraph.IsFirefighterStrategy H F b .unrestricted pos :=
    SimpleGraph.isFirefighterStrategy_freeze h0 hstep
  let blk := savedBlock b I.1.1 I.2 S (pairFinset S)
  have hburn : ∀ s, SimpleGraph.burntSeq H F pos s ⊆ (blk : Set _)ᶜ := fun s ↦ by
    induction s with
    | zero =>
      intro y hy hblk; rw [SimpleGraph.burntSeq_zero, mem_fireSet_iff, decide_eq_true_eq] at hy
      simp only [blk, savedBlock, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hblk
      rcases hblk with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨r, _, rfl⟩ | ⟨p, _, rfl⟩ |
          ⟨v, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
      · have := (vDStar_bounds (n := I.1.1) p.1 p.2).1; omega
      · have := (vDLeaf_bounds p.1 p.2.1 p.2.2).1; omega
      · have := (vDFinal_bounds (n := I.1.1) (k := I.2) r).1; omega
      · have := (vDFinalLeaf_bounds p.1 p.2).1; omega
      · have := (vOrig_bounds (b := b) (k := I.2) v).1; omega
      · have := (vOrigLeaf_bounds p.1 p.2).1; omega
      · have := (vPair_bounds (b := b) (k := I.2) p.1 p.2).1; omega
    | succ s ih =>
      intro y hy hblk; have hl := mem_burntSeq_vLevelNat_le hk pos hy
      rw [SimpleGraph.burntSeq_succ] at hy
      rcases hy with hy' | ⟨⟨x, hx, hadj⟩, hndef⟩
      · exact ih hy' hblk
      · simp only [blk, savedBlock, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hblk
        rcases hblk with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨r, _, rfl⟩ | ⟨p, _, rfl⟩ |
            ⟨v, hv, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
        · have hb := vDStar_bounds (n := I.1.1) p.1 p.2
          rw [vLevelNat_dStar hb.1 hb.2, vDStar_div] at hl
          refine hndef (SimpleGraph.range_pos_subset_defendSeq pos (by omega : p.1.1 ≤ s)
            ⟨⟨p.2.1, by omega⟩, ?_⟩)
          dsimp only [pos]; rw [SimpleGraph.freezeSchedule_of_le I.2 pos₀ (Nat.le_of_lt p.1.isLt)]
          dsimp only [pos₀]; simp [p.1.isLt, p.2.isLt]
        · exact ih (adj_dLeaf_eq hadj ▸ hx) (Finset.mem_coe.mpr (mem_savedBlock_dStar _ _))
        · have hb := vDFinal_bounds (n := I.1.1) (k := I.2) r; rw [vLevelNat_dFinal hb.1 hb.2] at hl
          refine hndef (SimpleGraph.range_pos_subset_defendSeq pos (by omega : I.2 ≤ s) ⟨r, ?_⟩)
          dsimp only [pos]; rw [SimpleGraph.freezeSchedule_of_le I.2 pos₀ le_rfl]; simp [pos₀]
        · exact ih (adj_dFinalLeaf_eq hadj ▸ hx) (Finset.mem_coe.mpr (mem_savedBlock_dFinal _))
        · have hb := vOrig_bounds (b := b) (k := I.2) v; rw [vLevelNat_orig hb.1 hb.2] at hl
          let t₀ := henum.symm ⟨v, hv⟩
          refine hndef (SimpleGraph.range_pos_subset_defendSeq pos (by omega : t₀.1 ≤ s)
            ⟨⟨b - 1, by omega⟩, ?_⟩)
          dsimp only [pos]; rw [SimpleGraph.freezeSchedule_of_le I.2 pos₀ (Nat.le_of_lt t₀.isLt)]
          have hveq : (henum t₀).1 = v := congrArg Subtype.val (henum.apply_symm_apply ⟨v, hv⟩)
          dsimp only [pos₀]; simp [t₀.isLt, hveq]
        · exact ih (adj_origLeaf_eq hadj ▸ hx)
            (Finset.mem_coe.mpr (mem_savedBlock_orig (Finset.mem_product.mp hp).1))
        · simp only [pairFinset, Finset.mem_filter, Finset.mem_product] at hp
          have hnadj : ¬ I.1.2.Adj p.1 p.2 := hS.isIndepSet (Finset.mem_coe.mpr hp.1.1)
            (Finset.mem_coe.mpr hp.1.2) (fun heq ↦ by omega)
          rcases adj_pair_eq_of_nadj hp.2 hnadj hadj with rfl | rfl
          · exact ih hx (Finset.mem_coe.mpr (mem_savedBlock_orig hp.1.1))
          · exact ih hx (Finset.mem_coe.mpr (mem_savedBlock_orig hp.1.2))
  have hsub : (blk : Set _) ⊆ SimpleGraph.finalSavedSet H F pos := fun y hy hf ↦ by
    rw [SimpleGraph.finalBurntSet_def, Set.mem_iUnion] at hf
    rcases hf with ⟨s, hs⟩; exact hburn s hs hy
  have hcard : ffTarget b I.1.1 I.2 ≤ SimpleGraph.finalSavedCount H F pos := by
    rw [SimpleGraph.finalSavedCount_def]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, savedBlock_card, hS.card_eq, pairFinset_card, hS.card_eq,
      ← ffTarget_def] at hle
    exact hle
  refine (SimpleGraph.le_maxVerticesSavedMode_iff
    (Or.inr (Or.inr ⟨vOrig b I.1.1 I.2 ⟨0, by omega⟩, ?_⟩))).mpr ⟨pos, hstrat, hcard⟩
  rw [Set.mem_compl_iff, mem_fireSet_iff, decide_eq_true_eq]
  have := (vOrig_bounds (b := b) (k := I.2) (⟨0, by omega⟩ : Fin I.1.1)).1; omega

private lemma ffTarget_le_ffVerts {b n k : ℕ} (hkn : k ≤ n) :
    ffTarget b n k ≤ ffVerts b n k ∧
      ffVerts b n k - ffTarget b n k =
        1 + k * ffM b k + (n - k) * (1 + ffWV b n k) + (n * n - k.choose 2) := by
  have hch : k.choose 2 ≤ k * k := by
    rw [Nat.choose_two_right]; exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k (by omega))
  have hkk : k * k ≤ n * n := Nat.mul_le_mul hkn hkn
  have hmul : n * (1 + ffWV b n k) = k * (1 + ffWV b n k) + (n - k) * (1 + ffWV b n k) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hkn]
  have hfv : ffVerts b n k = 1 + k * ffM b k + ((b - 1) * k + b) * (1 + ffWD b n k) +
      k * (1 + ffWV b n k) + (n - k) * (1 + ffWV b n k) + n * n := by
    rw [add_assoc _ (k * (1 + ffWV b n k)) ((n - k) * (1 + ffWV b n k)), ← hmul]
    simp only [ffVerts_def, off₈_def, off₇_def, off₆_def, off₅_def, off₄_def, off₃_def, off₂_def]
    ring
  rw [hfv, ffTarget_def]
  constructor <;> omega

private lemma card_le_finalBurnt_ncard {V : Type*} [Finite V] {G : SimpleGraph V} {F : Set V}
    {b : ℕ} {pos : ℕ → Fin b → V} {L : Finset V}
    (hL : ∀ x ∈ L, x ∈ SimpleGraph.finalBurntSet G F pos) :
    L.card ≤ (SimpleGraph.finalBurntSet G F pos).ncard := by
  simpa using Set.ncard_le_ncard (show (L : Set V) ⊆ _ from hL) (Set.toFinite _)

private lemma mem_independentSet_of_mem {b : ℕ} (hb : 1 ≤ b) {I : IndependentSetInstance}
    (hk : 1 ≤ I.2) (hkn : I.2 ≤ I.1.1)
    (hmax : ffTarget b I.1.1 I.2 ≤ SimpleGraph.maxVerticesSaved
      (gadgetGraph b I hk)
      (fireSet (fun v : Fin (ffVerts b I.1.1 I.2) ↦ decide (v.1 = 0))) b) :
    I ∈ independentSetLanguage := by
  classical
  let H := gadgetGraph b I hk
  let F : Set (Fin (ffVerts b I.1.1 I.2)) := fireSet fun v ↦ decide (v.1 = 0)
  rcases off_mono b I.1.1 I.2 with ⟨_, _, h₃₄, h₄₅, h₅₆, _, _, _⟩
  have hneF : (Fᶜ : Set (Fin (ffVerts b I.1.1 I.2))).Nonempty := by
    refine ⟨vOrig b I.1.1 I.2 ⟨0, by omega⟩, ?_⟩
    rw [Set.mem_compl_iff, mem_fireSet_iff, decide_eq_true_eq]
    have := (vOrig_bounds (b := b) (k := I.2) (⟨0, by omega⟩ : Fin I.1.1)).1; omega
  obtain ⟨pos, _, hsaved⟩ :=
    (SimpleGraph.le_maxVerticesSavedMode_iff (Or.inr (Or.inr hneF))).mp hmax
  have hsaved' : ffTarget b I.1.1 I.2 ≤ H.finalSavedCount F pos := hsaved
  have hleV : (SimpleGraph.finalBurntSet H F pos).ncard ≤ ffVerts b I.1.1 I.2 := by
    simpa using Set.ncard_le_ncard (Set.subset_univ (SimpleGraph.finalBurntSet H F pos))
      (Set.toFinite (Set.univ : Set (Fin (ffVerts b I.1.1 I.2))))
  obtain ⟨_, hdiff⟩ := ffTarget_le_ffVerts (b := b) hkn
  have hburnt_le : (SimpleGraph.finalBurntSet H F pos).ncard ≤
      1 + I.2 * ffM b I.2 + (I.1.1 - I.2) * (1 + ffWV b I.1.1 I.2) +
        (I.1.1 * I.1.1 - I.2.choose 2) := by
    rw [SimpleGraph.finalSavedCount_eq_card_sub, Fintype.card_fin] at hsaved'; omega
  let defFin : ℕ → Finset (Fin (ffVerts b I.1.1 I.2)) := fun s ↦
    (Finset.range (s + 1)).biUnion fun t ↦ Finset.univ.image (pos t)
  have mem_defFin : ∀ s x, x ∈ defFin s ↔ x ∈ SimpleGraph.defendSeq pos s := fun s x ↦ by
    simp only [defFin, SimpleGraph.mem_defendSeq_iff, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, Finset.mem_univ, true_and, Nat.lt_succ_iff]
  have card_defFin : ∀ s, (defFin s).card ≤ (s + 1) * b := fun s ↦
    (Finset.card_biUnion_le).trans <| (Finset.sum_le_sum fun t _ ↦
      show ((Finset.univ : Finset (Fin b)).image (pos t)).card ≤ b from
        (Finset.card_image_le (s := Finset.univ) (f := pos t)).trans_eq (by simp)).trans <|
      by simp [Finset.sum_const, smul_eq_mul]
  let jFn : Fin (ffVerts b I.1.1 I.2) → Fin (ffM b I.2) := fun x ↦
    ⟨(x.1 - 1) % ffM b I.2, Nat.mod_lt _ (by rw [ffM_def]; omega)⟩
  have hMlt :
      ((defFin (I.2 - 1)).image jFn).card < (Finset.univ : Finset (Fin (ffM b I.2))).card :=
    calc ((defFin (I.2 - 1)).image jFn).card
      _ ≤ (defFin (I.2 - 1)).card := Finset.card_image_le
      _ ≤ (I.2 - 1 + 1) * b := card_defFin (I.2 - 1)
      _ = b * I.2 := by rw [Nat.sub_add_cancel hk, mul_comm]
      _ < b * I.2 + 2 := by omega
      _ = (Finset.univ : Finset (Fin (ffM b I.2))).card := by
        rw [Finset.card_univ, Fintype.card_fin, ffM_def]
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hMlt
  have hclk_ndef : ∀ t : Fin I.2, vClk b I.1.1 I.2 t j₀ ∉ SimpleGraph.defendSeq pos (I.2 - 1) :=
    fun t hmem ↦ hj₀ (Finset.mem_image.mpr
      ⟨vClk b I.1.1 I.2 t j₀, (mem_defFin (I.2 - 1) _).mpr hmem,
        Fin.ext (by dsimp only [jFn]; exact vClk_mod t j₀)⟩)
  have hu0_burn : vU0 b I.1.1 I.2 ∈ SimpleGraph.burntSeq H F pos 0 := by
    rw [SimpleGraph.burntSeq_zero, mem_fireSet_iff, decide_eq_true_eq, vU0_val]
  have hclk_burn : ∀ (t : ℕ) (ht : t < I.2),
      vClk b I.1.1 I.2 ⟨t, ht⟩ j₀ ∈ SimpleGraph.burntSeq H F pos (t + 1) := fun t ↦ by
    induction t with
    | zero =>
      intro ht; rw [SimpleGraph.burntSeq_succ]
      exact Or.inr ⟨⟨vU0 b I.1.1 I.2, hu0_burn, adj_u0_clk j₀⟩,
        fun hd ↦ hclk_ndef ⟨0, ht⟩ (SimpleGraph.defendSeq_mono pos (Nat.zero_le _) hd)⟩
    | succ t ih =>
      intro ht; rw [SimpleGraph.burntSeq_succ]
      exact Or.inr ⟨⟨vClk b I.1.1 I.2 ⟨t, by omega⟩ j₀, ih (by omega), adj_clk_succ ht j₀⟩,
        fun hd ↦ hclk_ndef ⟨t + 1, ht⟩ (SimpleGraph.defendSeq_mono pos (by omega) hd)⟩
  have hmono_n : (I.1.1 - I.2) * (1 + ffWV b I.1.1 I.2) ≤ I.1.1 * (1 + ffWV b I.1.1 I.2) :=
    Nat.mul_le_mul_right _ (Nat.sub_le I.1.1 I.2)
  have hforce : ∀ (w : Fin (ffVerts b I.1.1 I.2)) (T : ℕ), T ≤ I.2 →
      (w ∉ SimpleGraph.defendSeq pos T → w ∈ SimpleGraph.burntSeq H F pos (T + 1)) →
      ∀ (lFn : Fin (ffWD b I.1.1 I.2) → Fin (ffVerts b I.1.1 I.2)), Function.Injective lFn →
      (∀ l, H.Adj w (lFn l)) → w ∈ SimpleGraph.defendSeq pos T := by
    intro w T hTk hw_burn lFn hinj hadj; by_contra hndef
    let sL := (Finset.univ : Finset (Fin (ffWD b I.1.1 I.2))).image lFn
    let L := sL \ defFin (T + 1)
    have hLburn : ∀ x ∈ L, x ∈ SimpleGraph.finalBurntSet H F pos := fun x hx ↦ by
      rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_image.mp hx1 with ⟨l, _, rfl⟩
      refine SimpleGraph.burntSeq_subset_finalBurntSet H F pos (T + 2) ?_
      rw [SimpleGraph.burntSeq_succ]
      exact Or.inr ⟨⟨w, hw_burn hndef, hadj l⟩, fun hd ↦ hx2 ((mem_defFin (T + 1) _).mpr hd)⟩
    have hsub : ffWD b I.1.1 I.2 ≤ L.card + (defFin (T + 1)).card := by
      have h0 := Finset.card_le_card_sdiff_add_card (s := sL) (t := defFin (T + 1))
      have hcard : sL.card = ffWD b I.1.1 I.2 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      change sL.card ≤ L.card + (defFin (T + 1)).card at h0; omega
    have hcd : (defFin (T + 1)).card ≤ (T + 2) * b := by
      simpa [Nat.add_assoc] using card_defFin (T + 1)
    have hLcard : ffWD b I.1.1 I.2 - (T + 2) * b ≤ L.card := by omega
    have hle := (hLcard.trans (card_le_finalBurnt_ncard hLburn)).trans hburnt_le
    have htb : (T + 2) * b ≤ (I.2 + 2) * b := Nat.mul_le_mul_right b (by omega)
    have hbk : (I.2 + 2) * b = b * (I.2 + 2) := mul_comm _ _
    rw [ffWD_def] at hle; omega
  have hdStar_def : ∀ (t : Fin I.2) (r : Fin (b - 1)),
      vDStar b I.1.1 I.2 t r ∈ SimpleGraph.defendSeq pos t.1 := fun t r ↦
    hforce (vDStar b I.1.1 I.2 t r) t.1 (Nat.le_of_lt t.isLt)
      (fun hnd ↦ by
        rw [SimpleGraph.burntSeq_succ]
        match t with
        | ⟨0, _⟩ => exact Or.inr ⟨⟨vU0 b I.1.1 I.2, hu0_burn, adj_u0_dStar r⟩, hnd⟩
        | ⟨t' + 1, ht'⟩ => exact Or.inr ⟨⟨vClk b I.1.1 I.2 ⟨t', by omega⟩ j₀,
            hclk_burn t' (by omega), adj_clk_dStar ht' j₀ r⟩, hnd⟩)
      (vDLeaf b I.1.1 I.2 t r) vDLeaf_inj_l (adj_dStar_dLeaf t r)
  have hdFinal_def : ∀ r : Fin b, vDFinal b I.1.1 I.2 r ∈ SimpleGraph.defendSeq pos I.2 := fun r ↦
    hforce (vDFinal b I.1.1 I.2 r) I.2 le_rfl
      (fun hnd ↦ by
        rw [SimpleGraph.burntSeq_succ]
        refine Or.inr ⟨⟨vClk b I.1.1 I.2 ⟨I.2 - 1, by omega⟩ j₀, ?_, adj_clk_dFinal j₀ r⟩, hnd⟩
        have hb' := hclk_burn (I.2 - 1) (by omega)
        rwa [show H.burntSeq F pos ((I.2 - 1) + 1) = H.burntSeq F pos I.2 from
          congrArg (H.burntSeq F pos) (by omega)] at hb')
      (vDFinalLeaf b I.1.1 I.2 r) vDFinalLeaf_inj_l (adj_dFinal_dFinalLeaf r)
  let S : Finset (Fin I.1.1) :=
    Finset.univ.filter fun v ↦ vOrig b I.1.1 I.2 v ∈ defFin (I.2 - 1)
  have horig_burn : ∀ v ∉ S, vOrig b I.1.1 I.2 v ∈ SimpleGraph.burntSeq H F pos I.2 :=
    fun v hvS ↦ by
    have hndef : vOrig b I.1.1 I.2 v ∉ SimpleGraph.defendSeq pos (I.2 - 1) := fun hdef ↦
      hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, (mem_defFin (I.2 - 1) _).mpr hdef⟩)
    rcases Nat.eq_or_lt_of_le hk with hk1 | hk2
    · rw [show SimpleGraph.defendSeq pos (I.2 - 1) = SimpleGraph.defendSeq pos 0 from
        congrArg _ (by omega)] at hndef
      rw [show H.burntSeq F pos I.2 = H.burntSeq F pos (0 + 1) from
        congrArg (H.burntSeq F pos) hk1.symm, SimpleGraph.burntSeq_succ]
      exact Or.inr ⟨⟨vU0 b I.1.1 I.2, hu0_burn, adj_u0_orig_of_eq_one hk1.symm v⟩, hndef⟩
    · rw [show H.burntSeq F pos I.2 = H.burntSeq F pos ((I.2 - 1) + 1) from
        congrArg (H.burntSeq F pos) (by omega), SimpleGraph.burntSeq_succ]
      refine Or.inr ⟨⟨vClk b I.1.1 I.2 ⟨I.2 - 2, by omega⟩ j₀, ?_,
        adj_clk_orig_of_two_le hk2 j₀ v⟩, hndef⟩
      have hb' := hclk_burn (I.2 - 2) (by omega)
      rwa [show H.burntSeq F pos ((I.2 - 2) + 1) = H.burntSeq F pos (I.2 - 1) from
        congrArg (H.burntSeq F pos) (by omega)] at hb'
  have hSk : I.2 ≤ S.card := by
    by_contra hlt; have hSk_lt : S.card < I.2 := Nat.lt_of_not_ge hlt
    let sL := ((Finset.univ \ S) ×ˢ (Finset.univ : Finset (Fin (ffWV b I.1.1 I.2)))).image
      (fun p ↦ vOrigLeaf b I.1.1 I.2 p.1 p.2)
    let L := sL \ defFin I.2
    have hLburn : ∀ x ∈ L, x ∈ SimpleGraph.finalBurntSet H F pos := fun x hx ↦ by
      rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_image.mp hx1 with ⟨⟨v, l⟩, hp, rfl⟩
      have hv : v ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).2
      refine SimpleGraph.burntSeq_subset_finalBurntSet H F pos (I.2 + 1) ?_
      rw [SimpleGraph.burntSeq_succ]
      exact Or.inr ⟨⟨vOrig b I.1.1 I.2 v, horig_burn v hv, adj_orig_origLeaf v l⟩,
        fun hd ↦ hx2 ((mem_defFin I.2 _).mpr hd)⟩
    have hsub : (I.1.1 - S.card) * ffWV b I.1.1 I.2 ≤ L.card + (defFin I.2).card := by
      have h0 := Finset.card_le_card_sdiff_add_card (s := sL) (t := defFin I.2)
      have hcard : sL.card = (I.1.1 - S.card) * ffWV b I.1.1 I.2 := by
        rw [Finset.card_image_of_injective _ vOrigLeaf_inj, Finset.card_product,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]
      change sL.card ≤ L.card + (defFin I.2).card at h0; omega
    have hcd := card_defFin I.2
    have hLcard : (I.1.1 - S.card) * ffWV b I.1.1 I.2 - (I.2 + 1) * b ≤ L.card := by omega
    have hle := (hLcard.trans (card_le_finalBurnt_ncard hLburn)).trans hburnt_le
    have hm1 : (I.1.1 - I.2 + 1) * ffWV b I.1.1 I.2 ≤ (I.1.1 - S.card) * ffWV b I.1.1 I.2 :=
      Nat.mul_le_mul_right _ (by omega)
    have hm2 : (I.1.1 - I.2 + 1) * ffWV b I.1.1 I.2 =
        (I.1.1 - I.2) * ffWV b I.1.1 I.2 + ffWV b I.1.1 I.2 := Nat.add_one_mul _ _
    have hm3 : (I.1.1 - I.2) * (1 + ffWV b I.1.1 I.2) =
        (I.1.1 - I.2) + (I.1.1 - I.2) * ffWV b I.1.1 I.2 := by rw [Nat.mul_add, mul_one]
    have hbk : (I.2 + 1) * b = b * (I.2 + 1) := mul_comm _ _
    have hnk : I.1.1 - I.2 ≤ I.1.1 := Nat.sub_le I.1.1 I.2
    have hle' := (Nat.sub_le_sub_right (hm2 ▸ hm1) ((I.2 + 1) * b)).trans hle
    rw [hbk, hm3] at hle'
    rw [ffWV_def] at hle'
    omega
  let A₁ := (Finset.univ : Finset (Fin I.2 × Fin (b - 1))).image
    (fun p ↦ vDStar b I.1.1 I.2 p.1 p.2)
  let A₂ := (Finset.univ : Finset (Fin b)).image (vDFinal b I.1.1 I.2)
  let A₃ := S.image (vOrig b I.1.1 I.2)
  have hA123_sub : A₁ ∪ A₂ ∪ A₃ ⊆ defFin I.2 := fun x hx ↦ by
    simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with (⟨p, _, rfl⟩ | ⟨r, _, rfl⟩) | ⟨v, hv, rfl⟩
    · exact (mem_defFin I.2 _).mpr
        (SimpleGraph.defendSeq_mono pos (by omega : p.1.1 ≤ I.2) (hdStar_def p.1 p.2))
    · exact (mem_defFin I.2 _).mpr (hdFinal_def r)
    · exact (mem_defFin I.2 _).mpr (SimpleGraph.defendSeq_mono pos (by omega : I.2 - 1 ≤ I.2)
        ((mem_defFin (I.2 - 1) _).mp (Finset.mem_filter.mp hv).2))
  have h12 : Disjoint A₁ A₂ := disjoint_of_lt_le
    (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩; exact (vDStar_bounds p.1 p.2).2)
    (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact h₃₄.trans ((vDFinal_bounds (n := I.1.1) (k := I.2) r).1))
  have h123 : Disjoint (A₁ ∪ A₂) A₃ := disjoint_of_lt_le
    (fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        exact (vDStar_bounds p.1 p.2).2.trans_le (h₃₄.trans (h₄₅.trans h₅₆))
      · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        exact (vDFinal_bounds (n := I.1.1) (k := I.2) r).2.trans_le h₅₆)
    (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
      exact (vOrig_bounds (b := b) (k := I.2) v).1)
  have hAcard : (A₁ ∪ A₂ ∪ A₃).card = I.2 * (b - 1) + b + S.card := by
    rw [Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12,
      Finset.card_image_of_injective _ vDStar_inj, Finset.card_image_of_injective _ vDFinal_inj,
      Finset.card_image_of_injective _ vOrig_inj]; simp
  have hmulb : (I.2 + 1) * b = I.2 * (b - 1) + b + I.2 := by
    calc (I.2 + 1) * b
        = (I.2 + 1) * ((b - 1) + 1) := by congr 1; omega
      _ = I.2 * (b - 1) + ((b - 1) + 1) + I.2 := by ring
      _ = I.2 * (b - 1) + b + I.2 := by rw [Nat.sub_add_cancel hb]
  have hdef_le := (Finset.card_le_card hA123_sub).trans (card_defFin I.2)
  have hScard : S.card = I.2 := by omega
  have hdef_card : (defFin I.2).card ≤ (A₁ ∪ A₂ ∪ A₃).card := by
    linarith [card_defFin I.2, hAcard, hmulb, hScard]
  have hdef_eq : A₁ ∪ A₂ ∪ A₃ = defFin I.2 := Finset.eq_of_subset_of_card_le hA123_sub hdef_card
  have hclk_nA : ∀ (t : Fin I.2) (j : Fin (ffM b I.2)), vClk b I.1.1 I.2 t j ∉ A₁ ∪ A₂ ∪ A₃ := by
    intro t j hmem; have h1 := (vClk_bounds (n := I.1.1) t j).2
    simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_image] at hmem
    rcases hmem with (⟨p, _, heq⟩ | ⟨r, _, heq⟩) | ⟨v, _, heq⟩
    · have := (vDStar_bounds (n := I.1.1) p.1 p.2).1
      have hveq := congrArg Fin.val heq; omega
    · have := (vDFinal_bounds (n := I.1.1) (k := I.2) r).1
      have hveq := congrArg Fin.val heq; omega
    · have := (vOrig_bounds (b := b) (k := I.2) v).1
      have hveq := congrArg Fin.val heq; omega
  have hclk_all_burn : ∀ (t : ℕ) (ht : t < I.2) (j : Fin (ffM b I.2)),
      vClk b I.1.1 I.2 ⟨t, ht⟩ j ∈ SimpleGraph.burntSeq H F pos (t + 1) := fun t ↦ by
    induction t with
    | zero =>
      intro ht j; rw [SimpleGraph.burntSeq_succ]
      refine Or.inr ⟨⟨vU0 b I.1.1 I.2, hu0_burn, adj_u0_clk j⟩, fun hd ↦ hclk_nA ⟨0, ht⟩ j
        (hdef_eq ▸ (mem_defFin I.2 _).mpr (SimpleGraph.defendSeq_mono pos (Nat.zero_le I.2) hd))⟩
    | succ t ih =>
      intro ht j; rw [SimpleGraph.burntSeq_succ]
      refine Or.inr ⟨⟨vClk b I.1.1 I.2 ⟨t, by omega⟩ j, ih (by omega) j, adj_clk_succ ht j⟩,
        fun hd ↦ hclk_nA ⟨t + 1, ht⟩ j
          (hdef_eq ▸ (mem_defFin I.2 _).mpr (SimpleGraph.defendSeq_mono pos (by omega) hd))⟩
  let goodPairs := (S ×ˢ S).filter fun p ↦ p.1.1 < p.2.1 ∧ ¬ I.1.2.Adj p.1 p.2
  have hnot_blk : ∀ x : Fin (ffVerts b I.1.1 I.2), x ∉ savedBlock b I.1.1 I.2 S goodPairs →
      x ∈ SimpleGraph.burntSeq H F pos (I.2 + 1) := fun x hx ↦ by
    have hndef_k : x ∉ SimpleGraph.defendSeq pos I.2 := fun hdef ↦ by
      have hmem : x ∈ A₁ ∪ A₂ ∪ A₃ := hdef_eq ▸ (mem_defFin I.2 _).mpr hdef
      apply hx; simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_image] at hmem
      rcases hmem with (⟨p, _, rfl⟩ | ⟨r, _, rfl⟩) | ⟨v, hv, rfl⟩
      · exact mem_savedBlock_dStar p.1 p.2
      · exact mem_savedBlock_dFinal r
      · exact mem_savedBlock_orig hv
    rcases vertex_cases x with rfl | ⟨t, j, rfl⟩ | ⟨t, r, rfl⟩ | ⟨t, r, l, rfl⟩ |
        ⟨r, rfl⟩ | ⟨r, l, rfl⟩ | ⟨v, rfl⟩ | ⟨v, l, rfl⟩ | ⟨u, v, rfl⟩
    · exact SimpleGraph.burntSeq_mono H F pos (Nat.zero_le _) hu0_burn
    · exact SimpleGraph.burntSeq_mono H F pos (by omega : t.1 + 1 ≤ I.2 + 1)
        (hclk_all_burn t.1 t.isLt j)
    · exact absurd (mem_savedBlock_dStar t r) hx
    · exact absurd (mem_savedBlock_dLeaf t r l) hx
    · exact absurd (mem_savedBlock_dFinal r) hx
    · exact absurd (mem_savedBlock_dFinalLeaf r l) hx
    · exact SimpleGraph.burntSeq_mono H F pos (Nat.le_succ I.2)
        (horig_burn v fun hv ↦ hx (mem_savedBlock_orig hv))
    · rw [SimpleGraph.burntSeq_succ]
      exact Or.inr ⟨⟨vOrig b I.1.1 I.2 v,
        horig_burn v fun hv ↦ hx (mem_savedBlock_origLeaf hv l), adj_orig_origLeaf v l⟩, hndef_k⟩
    · have hnot : ¬ (u ∈ S ∧ v ∈ S ∧ u.1 < v.1 ∧ ¬ I.1.2.Adj u v) := fun h ↦ hx
        (mem_savedBlock_pair (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩))
      by_cases hp : u.1 < v.1 ∧ ¬ I.1.2.Adj u v
      · have huv : u ∉ S ∨ v ∉ S := by
          by_contra hboth; push Not at hboth; exact hnot ⟨hboth.1, hboth.2, hp⟩
        rw [SimpleGraph.burntSeq_succ]
        rcases huv with hu | hv
        · exact Or.inr ⟨⟨vOrig b I.1.1 I.2 u, horig_burn u hu,
            adj_orig_pair hp.1 hp.2 u (Or.inl rfl)⟩, hndef_k⟩
        · exact Or.inr ⟨⟨vOrig b I.1.1 I.2 v, horig_burn v hv,
            adj_orig_pair hp.1 hp.2 v (Or.inr rfl)⟩, hndef_k⟩
      · let jz : Fin (ffM b I.2) := ⟨0, by rw [ffM_def]; omega⟩
        rw [SimpleGraph.burntSeq_succ]
        exact Or.inr ⟨⟨vClk b I.1.1 I.2 ⟨I.2 - 1, by omega⟩ jz,
          SimpleGraph.burntSeq_mono H F pos (by omega : (I.2 - 1) + 1 ≤ I.2)
            (hclk_all_burn (I.2 - 1) (by omega) jz), adj_clk_pair jz hp⟩, hndef_k⟩
  have hsaved_sub :
      SimpleGraph.finalSavedSet H F pos ⊆ (savedBlock b I.1.1 I.2 S goodPairs : Set _) :=
    fun x hx ↦ by
      by_contra hnx
      exact hx (SimpleGraph.burntSeq_subset_finalBurntSet H F pos (I.2 + 1) (hnot_blk x hnx))
  have hcard_le : SimpleGraph.finalSavedCount H F pos ≤ (savedBlock b I.1.1 I.2 S goodPairs).card :=
    by
    rw [SimpleGraph.finalSavedCount_def]
    simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsaved_sub (Set.toFinite _)
  have hgood_ge : I.2.choose 2 ≤ goodPairs.card := by
    have := hsaved'.trans hcard_le; rw [savedBlock_card, hScard, ffTarget_def] at this; omega
  have hgood_eq : goodPairs = pairFinset S := Finset.eq_of_subset_of_card_le
    (fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
    (by rw [pairFinset_card, hScard]; exact hgood_ge)
  have hmem_pair : ∀ {x y : Fin I.1.1}, x ∈ S → y ∈ S → x.1 < y.1 → (x, y) ∈ goodPairs := by
    intro x y hx hy hlt
    rw [hgood_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩
  rw [mem_independentSetLanguage_iff]
  refine ⟨S, ⟨fun u hu v hv huv ↦ ?_, hScard⟩⟩
  rcases lt_or_gt_of_ne (fun heq ↦ huv (Fin.ext heq)) with hlt | hlt
  · exact (Finset.mem_filter.mp (hmem_pair (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv) hlt)).2.2
  · exact fun hadj ↦
      (Finset.mem_filter.mp (hmem_pair (Finset.mem_coe.mp hv) (Finset.mem_coe.mp hu) hlt)).2.2
        hadj.symm

/-! ### 3. Public Language Equivalences -/

/-- Exact soundness and completeness of `independentSetToFirefighterBipartite b` into
`bFirefighterLanguage b` for every `1 ≤ b`. -/
theorem independentSetToFirefighterBipartite_mem_general_iff {b : ℕ} (hb : 1 ≤ b)
    (I : IndependentSetInstance) :
    independentSetToFirefighterBipartite b I ∈ bFirefighterLanguage b ↔
      I ∈ independentSetLanguage := by
  rw [mem_bFirefighterLanguage_iff]
  by_cases h0 : I.2 = 0
  · rw [independentSetToFirefighterBipartite_of_zero b h0]
    have hI0 : I = (I.1, 0) := Prod.ext rfl h0
    have hmem : I ∈ independentSetLanguage := hI0 ▸ zero_mem_independentSetLanguage I.1
    refine ⟨fun _ ↦ hmem, fun _ ↦ ⟨le_rfl, ?_⟩⟩
    let F : Set (Fin 2) := fireSet fun v ↦ decide (v.1 = 0)
    let pos : ℕ → Fin b → Fin 2 := fun _ _ ↦ ⟨1, by omega⟩
    have hpos : SimpleGraph.IsFirefighterStrategy (SimpleGraph.pathGraph 2) F b .unrestricted pos :=
      by
      refine ⟨fun i hmem ↦ ?_, fun t i ↦ ⟨?_, trivial⟩⟩
      · rw [mem_fireSet_iff, decide_eq_true_eq] at hmem; simp [pos] at hmem
      · induction t with
        | zero =>
          rw [SimpleGraph.burntSeq_succ]
          rintro (hF | ⟨_, hndef⟩)
          · rw [SimpleGraph.burntSeq_zero, mem_fireSet_iff, decide_eq_true_eq] at hF
            simp [pos] at hF
          · exact hndef ⟨i, rfl⟩
        | succ t ih =>
          rw [SimpleGraph.burntSeq_succ]
          rintro (hprev | ⟨_, hndef⟩)
          · exact ih hprev
          · exact hndef ((SimpleGraph.mem_defendSeq_iff pos).mpr ⟨0, Nat.zero_le _, i, rfl⟩)
    have hcard : 1 ≤ SimpleGraph.finalSavedCount (SimpleGraph.pathGraph 2) F pos := by
      rw [SimpleGraph.finalSavedCount_def]
      simpa using Set.ncard_le_ncard
        (Set.singleton_subset_iff.mpr (hpos.defendSeq_subset_finalSavedSet 0 ⟨⟨0, hb⟩, rfl⟩))
        (Set.toFinite _)
    exact (SimpleGraph.le_maxVerticesSavedMode_iff (k := 1) (Or.inl Nat.one_pos)).mpr
      ⟨pos, hpos, hcard⟩
  · by_cases hlt : I.1.1 < I.2
    · rw [independentSetToFirefighterBipartite_of_lt b h0 hlt]
      have hnot : I ∉ independentSetLanguage := by
        rw [mem_independentSetLanguage_iff]; rintro ⟨S, hS⟩
        have := hS.card_eq ▸ Finset.card_le_univ S; simp at this; omega
      refine ⟨fun ⟨_, hmax⟩ ↦ False.elim ?_, fun h ↦ absurd h hnot⟩
      dsimp only at hmax
      have hneF : ((fireSet (fun v : Fin 2 ↦ decide (v.1 = 0)))ᶜ).Nonempty :=
        ⟨⟨1, by omega⟩, by simp [mem_fireSet_iff]⟩
      obtain ⟨pos, _, hsaved⟩ :=
        (SimpleGraph.le_maxVerticesSavedMode_iff (Or.inr (Or.inr hneF))).mp hmax
      rw [SimpleGraph.finalSavedCount_eq_card_sub, Fintype.card_fin] at hsaved
      have h0burn : (⟨0, by omega⟩ : Fin 2) ∈
          SimpleGraph.finalBurntSet (SimpleGraph.pathGraph 2) (fireSet fun v ↦ decide (v.1 = 0))
            pos :=
        SimpleGraph.burntSeq_subset_finalBurntSet _ _ _ 0 (by simp [mem_fireSet_iff])
      have h1le : 1 ≤ (SimpleGraph.finalBurntSet (SimpleGraph.pathGraph 2)
          (fireSet fun v ↦ decide (v.1 = 0)) pos).ncard := by
        simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr h0burn) (Set.toFinite _)
      omega
    · rw [independentSetToFirefighterBipartite_eq_gadget b h0 hlt]
      have hk : 1 ≤ I.2 := Nat.pos_of_ne_zero h0
      have hkn : I.2 ≤ I.1.1 := Nat.le_of_not_lt hlt
      have ht_pos : 1 ≤ ffTarget b I.1.1 I.2 := by
        have hch : 1 ≤ I.2 * (1 + ffWV b I.1.1 I.2) := Nat.mul_pos hk (by omega)
        rw [ffTarget_def]; omega
      exact ⟨fun ⟨_, hmax⟩ ↦ mem_independentSet_of_mem hb hk hkn hmax,
        fun hI ↦ ⟨ht_pos, mem_of_mem_independentSet hb hk hkn hI⟩⟩

/-- Exact soundness and completeness of `independentSetToFirefighterBipartite b` into
`bFirefighterBipartiteLanguage b` for every `1 ≤ b`. -/
theorem independentSetToFirefighterBipartite_mem_bipartite_iff {b : ℕ} (hb : 1 ≤ b)
    (I : IndependentSetInstance) :
    independentSetToFirefighterBipartite b I ∈ bFirefighterBipartiteLanguage b ↔
      I ∈ independentSetLanguage := by
  rw [mem_bFirefighterBipartiteLanguage_iff,
    independentSetToFirefighterBipartite_mem_general_iff hb]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, independentSetToFirefighterBipartite_isBipartite b I⟩⟩

/-- Exact soundness and completeness of `independentSetToFirefighterBipartite b` into
`bFirefighterConnectedLanguage b` for every `1 ≤ b`. -/
theorem independentSetToFirefighterBipartite_mem_connected_iff {b : ℕ} (hb : 1 ≤ b)
    (I : IndependentSetInstance) :
    independentSetToFirefighterBipartite b I ∈ bFirefighterConnectedLanguage b ↔
      I ∈ independentSetLanguage := by
  rw [mem_bFirefighterConnectedLanguage_iff,
    independentSetToFirefighterBipartite_mem_general_iff hb]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, independentSetToFirefighterBipartite_connected b I⟩⟩

/-- Exact soundness and completeness of `independentSetToFirefighterBipartite b` into
`bFirefighterConnectedBipartiteSingletonLanguage b` for every `1 ≤ b`. -/
theorem independentSetToFirefighterBipartite_mem_iff {b : ℕ} (hb : 1 ≤ b)
    (I : IndependentSetInstance) :
    independentSetToFirefighterBipartite b I ∈
        bFirefighterConnectedBipartiteSingletonLanguage b ↔
      I ∈ independentSetLanguage := by
  rw [mem_bFirefighterConnectedBipartiteSingletonLanguage_iff,
    independentSetToFirefighterBipartite_mem_bipartite_iff hb]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, independentSetToFirefighterBipartite_connected b I,
    independentSetToFirefighterBipartite_ncard_fireSet b I⟩⟩

end Correctness

end Computability
