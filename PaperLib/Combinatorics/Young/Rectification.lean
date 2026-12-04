module

public import PaperLib.Combinatorics.Young.JeuDeTaquin
public import PaperLib.Combinatorics.Young.Greene
public import PaperLib.Combinatorics.Young.TableauReading

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Jeu de Taquin Rectification of Skew Standard Young Tableaux

This module defines jeu de taquin rectification (`Young.rectifyInner`, `Young.rectifyShape`,
`Young.rectify`) of a skew standard Young tableau by iterating inward jeu de taquin slides until
the inner shape is empty, and proves its fundamental structural properties:

1. **Robinson--Schensted identification (`Young.rectify_knuthEquiv`,
   `Young.toRows_rectify_eq_robinsonSchensted`, `Young.rectifyShape_eq_tableauShape`,
   `Young.rowLen_rectifyShape`)**: the rectified tableau agrees row-by-row with the
   Robinson--Schensted insertion tableau of the numeric bottom-up reading word.
2. **Slide-order independence (`Young.rectifyShape_jdtSlide`, `Young.toRows_rectify_jdtSlide`)**:
   performing any inward jeu de taquin slide before rectifying leaves the rectified shape and
   tableau unchanged.
3. **Greene's theorem for skew tableaux (`Young.maxIncUnion_bottomUpReadingWord_eq_sum_rowLen`)**:
   the maximum cardinality of a union of `k` increasing subsequences of the bottom-up reading word
   equals the sum of the first `k` row lengths of the rectified shape.
4. **Cell movement, prefix restrictions, and row preservation (`Young.rectify_row_le`,
   `Young.rectify_col_le`, `Young.rectify_restrictLt`,
   `Young.rectify_row_eq_of_rowLen_diff`)**: entries move weakly upward and leftward under
   rectification, rectification commutes with prefix restrictions to entries below `M`, and when
   the row-length differences above `M` are unchanged by rectification, every entry `≥ M` stays in
   its original row.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 1.2 and 2.1.
* M.-P. Schützenberger, *La correspondance de Robinson*, Lecture Notes in Math. 579 (1977),
  59–113.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.11 and Appendix A1.2.
-/

public section

namespace Young

open List TauCeti

/-! ### Definition of Rectification -/

section RectifyDef

private theorem eq_bot_of_card_eq_zero {inner : YoungDiagram} (h : inner.card = 0) :
    inner = ⊥ := by
  apply YoungDiagram.ext
  rw [YoungDiagram.cells_bot, ← Finset.card_eq_zero]
  exact h

/-- Rectify a skew standard Young tableau `S` into a skew tableau of empty inner shape `⊥` by
iteratively performing inward jeu de taquin slides at inner corners until the inner shape vanishes.
-/
noncomputable def rectifyInner {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) :
    Σ μ : YoungDiagram, SkewStandardYoungTableau ⊥ μ :=
  if h : inner.card = 0 then
    ⟨outer, eq_bot_of_card_eq_zero h ▸ S⟩
  else
    let hne : inner ≠ ⊥ := fun hb => h (by simp [hb, YoungDiagram.card])
    let c := Classical.choose (exists_isInnerCorner_of_ne_bot hne)
    let hc : IsInnerCorner inner c := Classical.choose_spec (exists_isInnerCorner_of_ne_bot hne)
    have hdec : (eraseInnerCorner inner c hc).card < inner.card := by
      have := card_eraseInnerCorner_add_one inner c hc; omega
    rectifyInner (jdtSlide S c hc).2
termination_by inner.card
decreasing_by exact hdec

/-- Rectifying a skew tableau whose inner shape is already `⊥` leaves it unchanged. -/
@[simp] theorem rectifyInner_bot {outer : YoungDiagram} (S : SkewStandardYoungTableau ⊥ outer) :
    rectifyInner S = ⟨outer, S⟩ := by
  rw [rectifyInner]
  simp [YoungDiagram.card]

private theorem rectifyInner_ne_bot {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (h : inner ≠ ⊥) :
    rectifyInner S = rectifyInner (jdtSlide S
      (Classical.choose (exists_isInnerCorner_of_ne_bot h))
      (Classical.choose_spec (exists_isInnerCorner_of_ne_bot h))).2 := by
  have hcard : inner.card ≠ 0 := fun hc => h (eq_bot_of_card_eq_zero hc)
  conv_lhs => rw [rectifyInner]
  simp [hcard]

/-- The straight Young diagram obtained by rectifying a skew standard Young tableau `S`. -/
@[expose] noncomputable def rectifyShape {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) : YoungDiagram :=
  (rectifyInner S).1

/-- Defining characterization of `Young.rectifyShape`. -/
theorem rectifyShape_def {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer) :
    rectifyShape S = (rectifyInner S).1 := by rfl

/-- The rectified shape of a skew tableau of shape `outer / ⊥` is `outer`. -/
@[simp] theorem rectifyShape_bot {outer : YoungDiagram} (S : SkewStandardYoungTableau ⊥ outer) :
    rectifyShape S = outer := by
  rw [rectifyShape_def, rectifyInner_bot]

/-- The straight standard Young tableau obtained by rectifying a skew standard Young tableau `S`.
-/
noncomputable def rectify {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) : StandardYoungTableau (rectifyShape S) :=
  SkewStandardYoungTableau.botEquiv (rectifyShape S) (rectifyInner S).2

/-- Defining characterization of `Young.rectify`. -/
theorem rectify_def {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer) :
    rectify S = SkewStandardYoungTableau.botEquiv (rectifyShape S) (rectifyInner S).2 := by rfl

/-- Rectification preserves the number of cells: `(rectifyShape S).card = outer.card - inner.card`.
-/
theorem rectify_card {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer) :
    (rectifyShape S).card = outer.card - inner.card := by
  suffices ∀ n (inner outer : YoungDiagram) (S : SkewStandardYoungTableau inner outer),
      inner.card = n → (rectifyShape S).card = outer.card - inner.card from
    this inner.card inner outer S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro inner outer S hn
    by_cases hbot : inner = ⊥
    · subst hbot; simp [YoungDiagram.card]
    · let c := Classical.choose (exists_isInnerCorner_of_ne_bot hbot)
      let hc := Classical.choose_spec (exists_isInnerCorner_of_ne_bot hbot)
      have hlt : (eraseInnerCorner inner c hc).card < n := by
        have := card_eraseInnerCorner_add_one inner c hc; omega
      have hrec := ih _ hlt _ _ (jdtSlide S c hc).2 rfl
      rw [rectifyShape_def, rectifyInner_ne_bot S hbot, ← rectifyShape_def, hrec,
        card_sdiff_jdtSlide_outer]

end RectifyDef

/-! ### Robinson--Schensted Identification, Slide-Order Independence, and Greene's Theorem -/

section RobinsonSchensted

private theorem isKnuthStep_to_knuthCon {α : Type*} [LinearOrder α] {u v : List α}
    (h : List.IsKnuthStep u v) :
    FreeMonoid.knuthCon α (FreeMonoid.ofList u) (FreeMonoid.ofList v) := by
  cases h with
  | swap₁ p s hab hbc =>
    have hrel : FreeMonoid.knuthCon α
        (FreeMonoid.of _ * FreeMonoid.of _ * FreeMonoid.of _)
        (FreeMonoid.of _ * FreeMonoid.of _ * FreeMonoid.of _) :=
      FreeMonoid.KnuthRel.to_knuthCon (FreeMonoid.KnuthRel.xzy hab.le hbc)
    simpa [FreeMonoid.ofList_append, mul_assoc] using
      ((FreeMonoid.knuthCon α).mul ((FreeMonoid.knuthCon α).refl (FreeMonoid.ofList p))
        ((FreeMonoid.knuthCon α).mul hrel ((FreeMonoid.knuthCon α).refl (FreeMonoid.ofList s))))
  | swap₂ p s hab hbc =>
    have hrel : FreeMonoid.knuthCon α
        (FreeMonoid.of _ * FreeMonoid.of _ * FreeMonoid.of _)
        (FreeMonoid.of _ * FreeMonoid.of _ * FreeMonoid.of _) :=
      FreeMonoid.KnuthRel.to_knuthCon (FreeMonoid.KnuthRel.yxz hab hbc.le)
    simpa [FreeMonoid.ofList_append, mul_assoc] using
      ((FreeMonoid.knuthCon α).mul ((FreeMonoid.knuthCon α).refl (FreeMonoid.ofList p))
        ((FreeMonoid.knuthCon α).mul hrel ((FreeMonoid.knuthCon α).refl (FreeMonoid.ofList s))))

private theorem knuthEquiv_to_knuthCon {α : Type*} [LinearOrder α] {u v : List α}
    (h : List.KnuthEquiv u v) :
    FreeMonoid.knuthCon α (FreeMonoid.ofList u) (FreeMonoid.ofList v) := by
  rw [List.knuthEquiv_def] at h
  induction h with
  | rel _ _ hr =>
    rcases (List.isKnuthRel_def _ _).mp hr with hs | hs
    · exact isKnuthStep_to_knuthCon hs
    · exact (FreeMonoid.knuthCon α).symm (isKnuthStep_to_knuthCon hs)
  | refl _ => exact (FreeMonoid.knuthCon α).refl _
  | symm _ _ _ ih => exact (FreeMonoid.knuthCon α).symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact (FreeMonoid.knuthCon α).trans ih1 ih2

private theorem rectifyInner_knuthEquiv {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) :
    List.KnuthEquiv ((bottomUpReadingWord (rectifyInner S).2).map Fin.val)
      ((bottomUpReadingWord S).map Fin.val) := by
  suffices ∀ n (inner outer : YoungDiagram) (S : SkewStandardYoungTableau inner outer),
      inner.card = n →
      List.KnuthEquiv ((bottomUpReadingWord (rectifyInner S).2).map Fin.val)
        ((bottomUpReadingWord S).map Fin.val) from
    this inner.card inner outer S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro inner outer S hn
    by_cases hbot : inner = ⊥
    · subst hbot; rw [rectifyInner_bot]
    · let c := Classical.choose (exists_isInnerCorner_of_ne_bot hbot)
      let hc := Classical.choose_spec (exists_isInnerCorner_of_ne_bot hbot)
      have hlt : (eraseInnerCorner inner c hc).card < n := by
        have := card_eraseInnerCorner_add_one inner c hc; omega
      have hrec := ih _ hlt _ _ (jdtSlide S c hc).2 rfl
      rw [rectifyInner_ne_bot S hbot]
      exact hrec.trans (jdtSlide_knuthEquiv S c hc)

/-- The numeric bottom-up reading word of `Young.rectify S` is Knuth-equivalent to the numeric
bottom-up reading word of `S`. -/
theorem rectify_knuthEquiv {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) :
    List.KnuthEquiv ((straightBottomUpReadingWord (rectify S)).map Fin.val)
      ((bottomUpReadingWord S).map Fin.val) := by
  have h : (straightBottomUpReadingWord (rectify S)).map Fin.val =
      (bottomUpReadingWord (rectifyInner S).2).map Fin.val :=
    straightBottomUpReadingWord_botEquiv (rectifyInner S).2
  rw [h]
  exact rectifyInner_knuthEquiv S

private theorem isRowAbove_map_strictMono {α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (hf : StrictMono f) {r₁ r₂ : List α} (h : r₁.IsRowAbove r₂) :
    (r₁.map f).IsRowAbove (r₂.map f) where
  length_le := by simpa using h.length_le
  getElem_lt j hu hl := by
    simp only [List.length_map] at hu hl
    simp only [List.getElem_map]
    exact hf (h.getElem_lt j hu hl)

private theorem isTableauRows_map_strictMono {α β : Type*} [PartialOrder α] [PartialOrder β]
    {f : α → β} (hf : StrictMono f) {rows : List (List α)} (h : rows.IsTableauRows) :
    (rows.map (List.map f)).IsTableauRows where
  nil_notMem hnil := by
    rw [List.mem_map] at hnil
    obtain ⟨r, hr, hrm⟩ := hnil
    exact h.nil_notMem ((List.map_eq_nil_iff.mp hrm) ▸ hr)
  sortedLE row hrow := by
    rw [List.mem_map] at hrow
    obtain ⟨r, hr, rfl⟩ := hrow
    rw [List.sortedLE_iff_pairwise, List.pairwise_map]
    exact (List.sortedLE_iff_pairwise.mp (h.sortedLE r hr)).imp fun hab => hf.monotone hab
  isChain := by
    rw [List.isChain_map]
    exact h.isChain.imp fun _ _ hrel => isRowAbove_map_strictMono hf hrel

private theorem straightBottomUpReadingWord_map_val_eq_rowReading {μ : YoungDiagram}
    (R : StandardYoungTableau μ) :
    (straightBottomUpReadingWord R).map Fin.val =
      (R.toRows.map (List.map Fin.val)).rowReading := by
  rw [straightBottomUpReadingWord_def, List.rowReading_def, List.map_flatten, List.map_reverse]

/-- The numeric row list of `Young.rectify S` equals the Robinson--Schensted insertion tableau of
the numeric bottom-up reading word of `S`. -/
theorem toRows_rectify_eq_robinsonSchensted {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) :
    (rectify S).toRows.map (List.map Fin.val) =
      (TauCeti.robinsonSchensted ((bottomUpReadingWord S).map Fin.val)).1 := by
  have htab : ((rectify S).toRows.map (List.map Fin.val)).IsTableauRows :=
    isTableauRows_map_strictMono Fin.val_strictMono (rectify S).isTableauRows_toRows
  have hcon := knuthEquiv_to_knuthCon (rectify_knuthEquiv S)
  have hrs := FreeMonoid.KnuthRel.robinsonSchensted_fst_eq_of_knuthCon hcon
  change (TauCeti.robinsonSchensted ((straightBottomUpReadingWord (rectify S)).map Fin.val)).1 =
    (TauCeti.robinsonSchensted ((bottomUpReadingWord S).map Fin.val)).1 at hrs
  rw [straightBottomUpReadingWord_map_val_eq_rowReading, htab.robinsonSchensted_rowReading] at hrs
  exact hrs

/-- Row `i` of `Young.rectifyShape S` has length equal to row `i` of the Robinson--Schensted
insertion tableau of `(bottomUpReadingWord S).map Fin.val`. -/
theorem rowLen_rectifyShape {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (i : ℕ) :
    (rectifyShape S).rowLen i =
      ((TauCeti.robinsonSchensted ((bottomUpReadingWord S).map Fin.val)).1.getD i []).length := by
  rw [← toRows_rectify_eq_robinsonSchensted S]
  have hlen : ((rectify S).toRows.map (List.map Fin.val)).getD i [] =
      ((rectify S).toRows.getD i []).map Fin.val := by
    by_cases hi : i < (rectify S).toRows.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
        List.getElem_map]
    · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hi),
        List.getD_eq_default _ _ (Nat.le_of_not_lt hi), List.map_nil]
  rw [hlen, List.length_map, List.getD_eq_getElem?_getD,
    StandardYoungTableau.length_getD_getElem?_toRows]

/-- The rectified shape `Young.rectifyShape S` equals `List.tableauShape` of the
Robinson--Schensted insertion tableau of `(bottomUpReadingWord S).map Fin.val`. -/
theorem rectifyShape_eq_tableauShape {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) :
    rectifyShape S =
      List.tableauShape (TauCeti.robinsonSchensted ((bottomUpReadingWord S).map Fin.val)).1
        (TauCeti.isTableauRows_robinsonSchensted_fst _) := by
  apply YoungDiagram.rowLen_injective
  funext i
  rw [rowLen_rectifyShape S i, ← YoungDiagram.getD_rowLens, List.rowLens_tableauShape]
  let P := (TauCeti.robinsonSchensted ((bottomUpReadingWord S).map Fin.val)).1
  change (P.getD i []).length = (P.map List.length).getD i 0
  by_cases hi : i < P.length
  · rw [List.getD_eq_getElem P _ hi, List.getD_eq_getElem (P.map List.length) _ (by simpa using hi),
      List.getElem_map]
  · rw [List.getD_eq_default P _ (Nat.le_of_not_lt hi),
      List.getD_eq_default (P.map List.length) _ (by simpa using Nat.le_of_not_lt hi),
      List.length_nil]

/-- Slide-order independence of the rectified tableau: performing any inward jeu de taquin slide
before rectifying yields the same numeric row tableau. -/
theorem toRows_rectify_jdtSlide {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner c) :
    (rectify (jdtSlide S c hc).2).toRows.map (List.map Fin.val) =
      (rectify S).toRows.map (List.map Fin.val) := by
  rw [toRows_rectify_eq_robinsonSchensted, toRows_rectify_eq_robinsonSchensted]
  have hcon := knuthEquiv_to_knuthCon (jdtSlide_knuthEquiv S c hc)
  exact FreeMonoid.KnuthRel.robinsonSchensted_fst_eq_of_knuthCon hcon

/-- Slide-order independence of the rectified shape: performing any inward jeu de taquin slide
before rectifying yields the same rectified Young diagram. -/
theorem rectifyShape_jdtSlide {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner c) :
    rectifyShape (jdtSlide S c hc).2 = rectifyShape S := by
  apply YoungDiagram.rowLen_injective
  funext i
  have hrs : (TauCeti.robinsonSchensted ((bottomUpReadingWord (jdtSlide S c hc).2).map Fin.val)).1 =
      (TauCeti.robinsonSchensted ((bottomUpReadingWord S).map Fin.val)).1 :=
    FreeMonoid.KnuthRel.robinsonSchensted_fst_eq_of_knuthCon
      (knuthEquiv_to_knuthCon (jdtSlide_knuthEquiv S c hc))
  rw [rowLen_rectifyShape, rowLen_rectifyShape, hrs]

/-- Greene's theorem for skew standard Young tableaux: the maximum cardinality of a union of `k`
increasing subsequences in `(bottomUpReadingWord S).map Fin.val` equals the sum of the first `k`
row lengths of `Young.rectifyShape S`. -/
theorem maxIncUnion_bottomUpReadingWord_eq_sum_rowLen {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (k : ℕ) :
    List.maxIncUnion k ((bottomUpReadingWord S).map Fin.val) =
      ∑ i ∈ Finset.range k, (rectifyShape S).rowLen i := by
  have hnodup : ((bottomUpReadingWord S).map Fin.val).Nodup :=
    (bottomUpReadingWord_nodup S).map Fin.val_injective
  rw [List.maxIncUnion_robinsonSchensted k hnodup]
  exact Finset.sum_congr rfl fun i _ => (rowLen_rectifyShape S i).symm

end RobinsonSchensted

/-! ### Cell Movement, Prefix Restrictions, and Row Preservation -/

section CellMovementAndPrefix

private theorem rectifyInner_cell_le {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (u : ↥(outer.cells \ inner.cells))
    (v : ↥((rectifyInner S).1.cells \ (⊥ : YoungDiagram).cells))
    (hval : ((rectifyInner S).2 v).val = (S u).val) :
    v.1.1 ≤ u.1.1 ∧ v.1.2 ≤ u.1.2 := by
  suffices ∀ n (inner outer : YoungDiagram) (S : SkewStandardYoungTableau inner outer)
      (u : ↥(outer.cells \ inner.cells))
      (v : ↥((rectifyInner S).1.cells \ (⊥ : YoungDiagram).cells)),
      inner.card = n → ((rectifyInner S).2 v).val = (S u).val →
      v.1.1 ≤ u.1.1 ∧ v.1.2 ≤ u.1.2 from
    this inner.card inner outer S u v rfl hval
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro inner outer S u v hn hval
    by_cases hbot : inner = ⊥
    · subst hbot
      have hv : ((rectifyInner S).2 v).val =
          (S ⟨v.1, by simpa [rectifyInner_bot] using v.2⟩).val := by
        generalize_proofs hv'
        have hrec := rectifyInner_bot S
        revert v hval hv'
        rw [hrec]
        intro v _ _
        rfl
      have hsu : (⟨v.1, by simpa [rectifyInner_bot] using v.2⟩ :
          ↥(outer.cells \ (⊥ : YoungDiagram).cells)) = u :=
        S.bijective.injective (Fin.ext (hv.symm.trans hval))
      have hfst : v.1 = u.1 := congrArg Subtype.val hsu
      rw [hfst]; exact ⟨le_rfl, le_rfl⟩
    · let c := Classical.choose (exists_isInnerCorner_of_ne_bot hbot)
      let hc := Classical.choose_spec (exists_isInnerCorner_of_ne_bot hbot)
      have hlt : (eraseInnerCorner inner c hc).card < n := by
        have := card_eraseInnerCorner_add_one inner c hc; omega
      let S' := (jdtSlide S c hc).2
      let k : Fin ((jdtSlide S c hc).1.card - (eraseInnerCorner inner c hc).card) :=
        ⟨(S u).val, by rw [card_sdiff_jdtSlide_outer S c hc]; exact (S u).isLt⟩
      let w : ↥((jdtSlide S c hc).1.cells \ (eraseInnerCorner inner c hc).cells) :=
        S'.labeling.symm k
      have hwval : (S' w).val = (S u).val := by
        change (S'.labeling (S'.labeling.symm k)).val = (S u).val
        rw [Equiv.apply_symm_apply]
      have hstep : w.1.1 ≤ u.1.1 ∧ w.1.2 ≤ u.1.2 :=
        ⟨jdtSlide_row_le S c hc u w hwval, jdtSlide_col_le S c hc u w hwval⟩
      have hrec_eq := rectifyInner_ne_bot S hbot
      have hv' : v.1 ∈ (rectifyInner S').1.cells \ (⊥ : YoungDiagram).cells := by
        simpa [S', c, hc, hrec_eq] using v.2
      have hval' : ((rectifyInner S').2 ⟨v.1, hv'⟩).val = (S' w).val := by
        rw [hwval, ← hval]
        revert v hval hv'
        change ∀ (v : ↥((rectifyInner S).1.cells \ (⊥ : YoungDiagram).cells))
          (_ : ((rectifyInner S).2 v).val = (S u).val)
          (hv' : v.1 ∈ (rectifyInner S').1.cells \ (⊥ : YoungDiagram).cells),
          ((rectifyInner S').2 ⟨v.1, hv'⟩).val = ((rectifyInner S).2 v).val
        rw [hrec_eq]
        intro v _ _
        rfl
      have hih := ih _ hlt _ _ S' w ⟨v.1, hv'⟩ rfl hval'
      exact ⟨hih.1.trans hstep.1, hih.2.trans hstep.2⟩

private theorem rectify_apply_val {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (c : ↥(rectifyShape S).cells)
    (hc : c.1 ∈ (rectifyInner S).1.cells \ (⊥ : YoungDiagram).cells) :
    (rectify S c).val = ((rectifyInner S).2 ⟨c.1, hc⟩).val :=
  SkewStandardYoungTableau.botEquiv_apply_val (rectifyInner S).2 c

/-- Under rectification, every entry moves weakly upward (`v.1.1 ≤ u.1.1`). -/
theorem rectify_row_le {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (u : ↥(outer.cells \ inner.cells)) (v : ↥(rectifyShape S).cells)
    (hval : (S u).val = (rectify S v).val) : v.1.1 ≤ u.1.1 := by
  have hv : v.1 ∈ (rectifyInner S).1.cells \ (⊥ : YoungDiagram).cells := by
    simpa [rectifyShape_def] using v.2
  have hval' : ((rectifyInner S).2 ⟨v.1, hv⟩).val = (S u).val :=
    (rectify_apply_val S v hv).symm.trans hval.symm
  exact (rectifyInner_cell_le S u ⟨v.1, hv⟩ hval').1

/-- Under rectification, every entry moves weakly leftward (`v.1.2 ≤ u.1.2`). -/
theorem rectify_col_le {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (u : ↥(outer.cells \ inner.cells)) (v : ↥(rectifyShape S).cells)
    (hval : (S u).val = (rectify S v).val) : v.1.2 ≤ u.1.2 := by
  have hv : v.1 ∈ (rectifyInner S).1.cells \ (⊥ : YoungDiagram).cells := by
    simpa [rectifyShape_def] using v.2
  have hval' : ((rectifyInner S).2 ⟨v.1, hv⟩).val = (S u).val :=
    (rectify_apply_val S v hv).symm.trans hval.symm
  exact (rectifyInner_cell_le S u ⟨v.1, hv⟩ hval').2

private theorem rectifyInner_restrictLt {inner outerM outer : YoungDiagram} {M : ℕ}
    {S_M : SkewStandardYoungTableau inner outerM} {S : SkewStandardYoungTableau inner outer}
    (h : IsPrefixRestriction M S_M S) :
    IsPrefixRestriction M (rectifyInner S_M).2 (rectifyInner S).2 := by
  suffices ∀ n (inner outerM outer : YoungDiagram)
      (S_M : SkewStandardYoungTableau inner outerM) (S : SkewStandardYoungTableau inner outer),
      inner.card = n → IsPrefixRestriction M S_M S →
      IsPrefixRestriction M (rectifyInner S_M).2 (rectifyInner S).2 from
    this inner.card inner outerM outer S_M S rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro inner outerM outer S_M S hn h
    by_cases hbot : inner = ⊥
    · subst hbot
      have h1 := rectifyInner_bot S_M
      have h2 := rectifyInner_bot S
      generalize hR1 : rectifyInner S_M = R1 at h1 ⊢
      generalize hR2 : rectifyInner S = R2 at h2 ⊢
      subst h1; subst h2
      exact h
    · let c := Classical.choose (exists_isInnerCorner_of_ne_bot hbot)
      let hc := Classical.choose_spec (exists_isInnerCorner_of_ne_bot hbot)
      have hlt : (eraseInnerCorner inner c hc).card < n := by
        have := card_eraseInnerCorner_add_one inner c hc; omega
      have hstep : IsPrefixRestriction M (jdtSlide S_M c hc).2 (jdtSlide S c hc).2 :=
        jdtSlide_restrictLt h hc
      have hrec := ih _ hlt _ _ _ _ _ rfl hstep
      have h1 := rectifyInner_ne_bot S_M hbot
      have h2 := rectifyInner_ne_bot S hbot
      generalize hR1 : rectifyInner S_M = R1 at h1 ⊢
      generalize hR2 : rectifyInner S = R2 at h2 ⊢
      subst h1; subst h2
      exact hrec

/-- Rectification commutes with restricting a skew standard Young tableau to entries strictly
smaller than `M`. -/
theorem rectify_restrictLt {inner outerM outer : YoungDiagram} {M : ℕ}
    {S_M : SkewStandardYoungTableau inner outerM} {S : SkewStandardYoungTableau inner outer}
    (h : IsPrefixRestriction M S_M S) :
    rectifyShape S_M ≤ rectifyShape S ∧
      (∀ c (hc : c ∈ (rectifyShape S).cells),
        c ∈ rectifyShape S_M ↔ (rectify S ⟨c, hc⟩).val < M) ∧
      (∀ (cM : ↥(rectifyShape S_M).cells) (c : ↥(rectifyShape S).cells),
        cM.1 = c.1 → (rectify S_M cM).val = (rectify S c).val) := by
  have hinner := rectifyInner_restrictLt h
  refine ⟨hinner.outer_le, fun c hc => ?_, fun cM c hce => ?_⟩
  · have hc' : c ∈ (rectifyInner S).1.cells \ (⊥ : YoungDiagram).cells := by
      simpa [rectifyShape_def] using hc
    rw [rectify_apply_val S ⟨c, hc⟩ hc', ← YoungDiagram.mem_cells]
    exact hinner.mem_outer_iff ⟨c, hc'⟩
  · have hcM' : cM.1 ∈ (rectifyInner S_M).1.cells \ (⊥ : YoungDiagram).cells := by
      simpa [rectifyShape_def] using cM.2
    have hc' : c.1 ∈ (rectifyInner S).1.cells \ (⊥ : YoungDiagram).cells := by
      simpa [rectifyShape_def] using c.2
    rw [rectify_apply_val S_M cM hcM', rectify_apply_val S c hc']
    exact hinner.apply_val_eq ⟨cM.1, hcM'⟩ ⟨c.1, hc'⟩ hce

private theorem sum_fst_sdiff_eq_sum_rowLen_sub {μ₁ μ₂ : YoungDiagram} (hle : μ₁ ≤ μ₂)
    {N : ℕ} (hN : μ₂.colLen 0 ≤ N) :
    ∑ c ∈ μ₂.cells \ μ₁.cells, c.1 = ∑ i ∈ Finset.range N, (μ₂.rowLen i - μ₁.rowLen i) * i := by
  have hmaps : ∀ c ∈ μ₂.cells \ μ₁.cells, c.1 ∈ Finset.range N := fun c hc =>
    Finset.mem_range.mpr ((YoungDiagram.lt_colLen_zero_of_mem
      ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hc).1)).trans_le hN)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilt : (μ₂.cells \ μ₁.cells).filter (fun c => c.1 = i) = μ₂.row i \ μ₁.row i := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_row_iff,
      YoungDiagram.mem_cells]
    tauto
  have hsub : μ₁.row i ⊆ μ₂.row i := fun c hc => by
    rw [YoungDiagram.mem_row_iff] at hc ⊢
    exact ⟨hle hc.1, hc.2⟩
  rw [hfilt, Finset.sum_congr rfl (fun c hc => (YoungDiagram.mem_row_iff.mp
      (Finset.mem_sdiff.mp hc).1).2), Finset.sum_const, smul_eq_mul,
    Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, μ₂.rowLen_eq_card, μ₁.rowLen_eq_card]

/-- Row-preservation theorem for rectification: if `S_M` is the prefix restriction of `S` to
entries `< M` and the row-length differences between `S` and `S_M` are unchanged by rectification,
then every entry `≥ M` stays in its original row under rectification. -/
theorem rectify_row_eq_of_rowLen_diff {inner outerM outer : YoungDiagram} {M : ℕ}
    {S_M : SkewStandardYoungTableau inner outerM} {S : SkewStandardYoungTableau inner outer}
    (h : IsPrefixRestriction M S_M S)
    (hrow : ∀ i, (rectifyShape S).rowLen i - (rectifyShape S_M).rowLen i =
      outer.rowLen i - outerM.rowLen i)
    (u : ↥(outer.cells \ inner.cells)) (huM : M ≤ (S u).val)
    (v : ↥(rectifyShape S).cells) (hval : (S u).val = (rectify S v).val) :
    v.1.1 = u.1.1 := by
  obtain ⟨hshape_le, hmem_rect, _⟩ := rectify_restrictLt h
  let A : Finset (ℕ × ℕ) := outer.cells \ outerM.cells
  let B : Finset (ℕ × ℕ) := (rectifyShape S).cells \ (rectifyShape S_M).cells
  have hA_sub : A ⊆ outer.cells \ inner.cells := fun x hx => by
    obtain ⟨ho, hnoM⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨ho, fun hin => hnoM ((YoungDiagram.mem_cells _).mpr
      (S_M.le ((YoungDiagram.mem_cells _).mp hin)))⟩
  have hge_of_A : ∀ x (hx : x ∈ A), M ≤ (S ⟨x, hA_sub hx⟩).val := fun x hx =>
    not_lt.mp ((h.mem_outer_iff ⟨x, hA_sub hx⟩).not.mp (Finset.mem_sdiff.mp hx).2)
  let eqvRect : ↥(rectifyShape S).cells ≃ Fin (rectifyShape S).card :=
    Equiv.ofBijective (rectify S) (rectify S).bijective
  let f : ∀ x ∈ A, ℕ × ℕ := fun x hx =>
    (eqvRect.symm ⟨(S ⟨x, hA_sub hx⟩).val, by rw [rectify_card S]; exact (S ⟨x, hA_sub hx⟩).isLt⟩).1
  have hf_val : ∀ x (hx : x ∈ A),
      ∃ hmem : f x hx ∈ (rectifyShape S).cells,
        (rectify S ⟨f x hx, hmem⟩).val = (S ⟨x, hA_sub hx⟩).val := fun x hx => by
    let p := eqvRect.symm
      ⟨(S ⟨x, hA_sub hx⟩).val, by rw [rectify_card S]; exact (S ⟨x, hA_sub hx⟩).isLt⟩
    refine ⟨p.2, ?_⟩
    have hp : eqvRect p = ⟨(S ⟨x, hA_sub hx⟩).val, _⟩ := eqvRect.apply_symm_apply _
    exact congrArg Fin.val hp
  have hf_mem : ∀ x (hx : x ∈ A), f x hx ∈ B := fun x hx => by
    obtain ⟨hm, hv⟩ := hf_val x hx
    refine Finset.mem_sdiff.mpr ⟨hm, fun hM => ?_⟩
    have hlt := (hmem_rect (f x hx) hm).mp ((YoungDiagram.mem_cells _).mp hM)
    have hge := hge_of_A x hx
    omega
  have hf_inj : ∀ x₁ (hx₁ : x₁ ∈ A) x₂ (hx₂ : x₂ ∈ A), f x₁ hx₁ = f x₂ hx₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨hm₁, hv₁⟩ := hf_val x₁ hx₁
    obtain ⟨hm₂, hv₂⟩ := hf_val x₂ hx₂
    have hsub : (⟨f x₁ hx₁, hm₁⟩ : ↥(rectifyShape S).cells) = ⟨f x₂ hx₂, hm₂⟩ := Subtype.ext heq
    have hS : S ⟨x₁, hA_sub hx₁⟩ = S ⟨x₂, hA_sub hx₂⟩ := Fin.ext (by rw [← hv₁, ← hv₂, hsub])
    exact congrArg Subtype.val (S.bijective.injective hS)
  have hf_surj : ∀ y ∈ B, ∃ x, ∃ hx : x ∈ A, f x hx = y := by
    intro y hy
    obtain ⟨hyS, hnyM⟩ := Finset.mem_sdiff.mp hy
    have hge : M ≤ (rectify S ⟨y, hyS⟩).val :=
      not_lt.mp ((hmem_rect y hyS).not.mp fun hm => hnyM ((YoungDiagram.mem_cells _).mpr hm))
    let k : Fin (outer.card - inner.card) :=
      ⟨(rectify S ⟨y, hyS⟩).val, by rw [← rectify_card S]; exact (rectify S ⟨y, hyS⟩).isLt⟩
    let x := S.labeling.symm k
    have hxval : (S x).val = (rectify S ⟨y, hyS⟩).val := by
      change (S.labeling (S.labeling.symm k)).val = _
      rw [Equiv.apply_symm_apply]
    have hxA : x.1 ∈ A := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp x.2).1, fun hm => by
      have hlt := (h.mem_outer_iff x).mp hm; omega⟩
    refine ⟨x.1, hxA, ?_⟩
    obtain ⟨hm, hv⟩ := hf_val x.1 hxA
    have heqv : (⟨f x.1 hxA, hm⟩ : ↥(rectifyShape S).cells) = ⟨y, hyS⟩ :=
      (rectify S).injective (Fin.ext (hv.trans hxval))
    exact congrArg Subtype.val heqv
  have hf_le : ∀ x (hx : x ∈ A), (f x hx).1 ≤ x.1 := fun x hx => by
    obtain ⟨hm, hv⟩ := hf_val x hx
    exact rectify_row_le S ⟨x, hA_sub hx⟩ ⟨f x hx, hm⟩ hv.symm
  let N := max (outer.colLen 0) ((rectifyShape S).colLen 0)
  have hsum_AB : ∑ y ∈ B, y.1 = ∑ x ∈ A, x.1 := by
    rw [sum_fst_sdiff_eq_sum_rowLen_sub hshape_le (le_max_right _ _),
      sum_fst_sdiff_eq_sum_rowLen_sub h.outer_le (le_max_left _ _)]
    exact Finset.sum_congr rfl fun i _ => by rw [hrow i]
  have hsum_f : ∑ x ∈ A.attach, (f x.1 x.2).1 = ∑ x ∈ A.attach, x.1.1 := by
    have hbij : ∑ x ∈ A.attach, (f x.1 x.2).1 = ∑ y ∈ B, y.1 :=
      Finset.sum_nbij (fun x => f x.1 x.2) (fun x _ => hf_mem x.1 x.2)
        (fun x₁ _ x₂ _ he => Subtype.ext (hf_inj x₁.1 x₁.2 x₂.1 x₂.2 he))
        (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := hf_surj y hy
          exact ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, hsum_AB]
    exact (Finset.sum_attach A (fun x => x.1)).symm
  have hall_eq : ∀ x ∈ A.attach, (f x.1 x.2).1 = x.1.1 :=
    (Finset.sum_eq_sum_iff_of_le (fun x _ => hf_le x.1 x.2)).mp hsum_f
  have huA : u.1 ∈ A := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp u.2).1, fun hm => by
    have hlt := (h.mem_outer_iff u).mp hm; omega⟩
  obtain ⟨hm, hv⟩ := hf_val u.1 huA
  have hfv : (⟨f u.1 huA, hm⟩ : ↥(rectifyShape S).cells) = v :=
    (rectify S).injective (Fin.ext (hv.trans hval))
  have hfst : v.1.1 = (f u.1 huA).1 := congrArg (fun p : ↥(rectifyShape S).cells => p.1.1) hfv.symm
  rw [hfst]
  exact hall_eq ⟨u.1, huA⟩ (Finset.mem_attach _ _)

end CellMovementAndPrefix

end Young
