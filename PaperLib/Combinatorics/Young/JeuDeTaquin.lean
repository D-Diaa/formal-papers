module

public import PaperLib.Combinatorics.Young.Greene
public import PaperLib.Combinatorics.Young.SkewReading
public import TauCeti.Combinatorics.Young.StandardTableau.Skew
public import TauCeti.Combinatorics.Young.StandardTableau.Rows
public import TauCeti.Combinatorics.Young.Diagram

import Mathlib.Data.List.Forall2

/-!
# Jeu de Taquin Slides on Skew Standard Young Tableaux

This module develops inward jeu de taquin slides (`Young.jdtSlide`), Knuth invariance of jeu de
taquin (`Young.jdtSlide_knuthEquiv`), and compatibility with prefix restrictions
(`Young.IsPrefixRestriction`, `Young.jdtSlide_restrictLt`), building on bottom-up reading words
and inner/outer corners from `PaperLib.Combinatorics.Young.SkewReading`.

1. **Jeu de taquin slides (`Young.jdtSlide`)**: inward slide from an inner corner `c` out to an
   outer corner, proving `card_jdtSlide_outer`, `card_sdiff_jdtSlide_outer`, `jdtSlide_outer_le`,
   `jdtSlide_row_le`, and `jdtSlide_col_le`.
2. **Knuth invariance (`Young.jdtSlide_knuthEquiv`)**: preservation of the Knuth equivalence class
   of the numeric bottom-up reading word under every inward slide.
3. **Prefix restrictions (`Young.IsPrefixRestriction`, `Young.jdtSlide_restrictLt`)**: projection
   lemmas for prefix restrictions to entries strictly below `M` and commutation with inward slides.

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

/-! ### Jeu de Taquin Slide -/

section JdtSlide

private structure HoleTableau (inner' outer : YoungDiagram) where
  le : inner' ≤ outer
  hole : ℕ × ℕ
  hole_mem : hole ∈ outer.cells \ inner'.cells
  labeling : ↥((outer.cells \ inner'.cells).erase hole) ≃ Fin (outer.card - inner'.card - 1)
  row_strict : ∀ a b : ↥((outer.cells \ inner'.cells).erase hole),
    a.1.1 = b.1.1 → a.1.2 < b.1.2 → labeling a < labeling b
  col_strict : ∀ a b : ↥((outer.cells \ inner'.cells).erase hole),
    a.1.2 = b.1.2 → a.1.1 < b.1.1 → labeling a < labeling b

private def moveCellEquiv {α : Type*} [DecidableEq α] (s : Finset α) {h u : α}
    (hh : h ∈ s) (hu : u ∈ s.erase h) : ↥(s.erase u) ≃ ↥(s.erase h) where
  toFun x := if hx : x.1 = h then ⟨u, hu⟩
    else ⟨x.1, Finset.mem_erase.mpr ⟨hx, (Finset.mem_erase.mp x.2).2⟩⟩
  invFun y := if hy : y.1 = u then ⟨h, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1.symm, hh⟩⟩
    else ⟨y.1, Finset.mem_erase.mpr ⟨hy, (Finset.mem_erase.mp y.2).2⟩⟩
  left_inv x := by
    ext; dsimp only; split_ifs with hx h1 h2
    exacts [hx.symm, absurd rfl h1, absurd h2 (Finset.mem_erase.mp x.2).1, rfl]
  right_inv y := by
    ext; dsimp only; split_ifs with hy h1 h2
    exacts [hy.symm, absurd rfl h1, absurd h2 (Finset.mem_erase.mp y.2).1, rfl]

private theorem mem_erase_between {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    {a : ℕ × ℕ} (p q : ℕ × ℕ) (ha : a ∉ inner'.cells) (hap : a.1 ≤ p.1 ∧ a.2 ≤ p.2)
    (hpq : p.1 ≤ q.1 ∧ p.2 ≤ q.2) (hq : q ∈ outer.cells) (hne : p ≠ H.hole) :
    p ∈ (outer.cells \ inner'.cells).erase H.hole :=
  Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr
    (outer.up_left_mem hpq.1 hpq.2 ((YoungDiagram.mem_cells _).mp hq)), fun hin => ha
    ((YoungDiagram.mem_cells _).mpr (inner'.up_left_mem hap.1 hap.2
      ((YoungDiagram.mem_cells _).mp hin)))⟩⟩

private theorem right_mem_erase {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    (hr : (H.hole.1, H.hole.2 + 1) ∈ outer.cells) :
    (H.hole.1, H.hole.2 + 1) ∈ (outer.cells \ inner'.cells).erase H.hole :=
  mem_erase_between H _ _ (Finset.mem_sdiff.mp H.hole_mem).2 ⟨le_rfl, Nat.le_succ _⟩
    ⟨le_rfl, le_rfl⟩ hr (by simp [Prod.ext_iff])

private theorem below_mem_erase {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    (hd : (H.hole.1 + 1, H.hole.2) ∈ outer.cells) :
    (H.hole.1 + 1, H.hole.2) ∈ (outer.cells \ inner'.cells).erase H.hole :=
  mem_erase_between H _ _ (Finset.mem_sdiff.mp H.hole_mem).2 ⟨Nat.le_succ _, le_rfl⟩
    ⟨le_rfl, le_rfl⟩ hd (by simp [Prod.ext_iff])

private def moveHoleBase {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    (u : ℕ × ℕ) (hu : u ∈ (outer.cells \ inner'.cells).erase H.hole)
    (hrow : ∀ a b : ↥((outer.cells \ inner'.cells).erase u), a.1.1 = b.1.1 → a.1.2 < b.1.2 →
      ((moveCellEquiv (outer.cells \ inner'.cells) H.hole_mem hu).trans H.labeling) a <
      ((moveCellEquiv (outer.cells \ inner'.cells) H.hole_mem hu).trans H.labeling) b)
    (hcol : ∀ a b : ↥((outer.cells \ inner'.cells).erase u), a.1.2 = b.1.2 → a.1.1 < b.1.1 →
      ((moveCellEquiv (outer.cells \ inner'.cells) H.hole_mem hu).trans H.labeling) a <
      ((moveCellEquiv (outer.cells \ inner'.cells) H.hole_mem hu).trans H.labeling) b) :
    HoleTableau inner' outer where
  le := H.le; hole := u; hole_mem := (Finset.mem_erase.mp hu).2
  labeling := (moveCellEquiv (outer.cells \ inner'.cells) H.hole_mem hu).trans H.labeling
  row_strict := hrow; col_strict := hcol

private theorem moveHoleBase_labeling_hole {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) (u : ℕ × ℕ)
    (hu : u ∈ (outer.cells \ inner'.cells).erase H.hole) {hrow hcol}
    (a : ↥((outer.cells \ inner'.cells).erase u)) (ha : a.1 = H.hole) :
    (moveHoleBase H u hu hrow hcol).labeling a = H.labeling ⟨u, hu⟩ :=
  congrArg H.labeling (Subtype.ext (by simp [moveCellEquiv, ha]))

private theorem moveHoleBase_labeling_ne {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) (u : ℕ × ℕ)
    (hu : u ∈ (outer.cells \ inner'.cells).erase H.hole) {hrow hcol}
    (a : ↥((outer.cells \ inner'.cells).erase u)) (ha : a.1 ≠ H.hole) :
    (moveHoleBase H u hu hrow hcol).labeling a =
      H.labeling ⟨a.1, Finset.mem_erase.mpr ⟨ha, (Finset.mem_erase.mp a.2).2⟩⟩ :=
  congrArg H.labeling (Subtype.ext (by simp [moveCellEquiv, ha]))

private theorem moveHoleBase_symm {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    (u : ℕ × ℕ) (hu : u ∈ (outer.cells \ inner'.cells).erase H.hole) {hrow hcol}
    (hle1 : H.hole.1 ≤ u.1) (hle2 : H.hole.2 ≤ u.2) (k : Fin (outer.card - inner'.card - 1)) :
    (((moveHoleBase H u hu hrow hcol).labeling.symm k).1.1 ≤ (H.labeling.symm k).1.1) ∧
      (((moveHoleBase H u hu hrow hcol).labeling.symm k).1.2 ≤ (H.labeling.symm k).1.2) := by
  let H' := moveHoleBase H u hu hrow hcol
  by_cases hk : H.labeling.symm k = ⟨u, hu⟩
  · have hm := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1.symm, H.hole_mem⟩
    have hl : H'.labeling ⟨H.hole, hm⟩ = k := (moveHoleBase_labeling_hole H u hu ⟨H.hole, hm⟩
      rfl).trans ((Equiv.symm_apply_eq _).mp hk).symm
    rw [((Equiv.eq_symm_apply _).mpr hl).symm, hk]; exact ⟨hle1, hle2⟩
  · have hm := Finset.mem_erase.mpr
      ⟨fun he => hk (Subtype.ext he), (Finset.mem_erase.mp (H.labeling.symm k).2).2⟩
    have hl : H'.labeling ⟨_, hm⟩ = k := (moveHoleBase_labeling_ne H u hu ⟨_, hm⟩
      (Finset.mem_erase.mp (H.labeling.symm k).2).1).trans (H.labeling.apply_symm_apply k)
    rw [((Equiv.eq_symm_apply _).mpr hl).symm]; exact ⟨le_rfl, le_rfl⟩

private theorem moveHoleBase_strict {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    (u : ℕ × ℕ) (hu : u ∈ (outer.cells \ inner'.cells).erase H.hole) (p q : ℕ × ℕ → ℕ)
    (hS : ∀ a b : ↥((outer.cells \ inner'.cells).erase H.hole),
      p a.1 = p b.1 → q a.1 < q b.1 → H.labeling a < H.labeling b)
    (hlt : ∀ a : ↥((outer.cells \ inner'.cells).erase H.hole),
      p a.1 = p H.hole → q a.1 < q H.hole → H.labeling a < H.labeling ⟨u, hu⟩)
    (hgt : ∀ b : ↥((outer.cells \ inner'.cells).erase H.hole),
      p H.hole = p b.1 → q H.hole < q b.1 → b.1 ≠ u → H.labeling ⟨u, hu⟩ < H.labeling b)
    (a b : ↥((outer.cells \ inner'.cells).erase u)) (hp : p a.1 = p b.1) (hq : q a.1 < q b.1) :
    ((moveCellEquiv (outer.cells \ inner'.cells) H.hole_mem hu).trans H.labeling) a <
      ((moveCellEquiv (outer.cells \ inner'.cells) H.hole_mem hu).trans H.labeling) b := by
  simp only [Equiv.trans_apply, moveCellEquiv, Equiv.coe_fn_mk]
  split_ifs with ha hb hb
  · exfalso; rw [ha, hb] at hq; exact Nat.lt_irrefl _ hq
  · rw [ha] at hq; exact hgt _ ((congrArg p ha).symm.trans hp) hq (Finset.mem_erase.mp b.2).1
  · rw [hb] at hq; exact hlt _ (hp.trans (congrArg p hb)) hq
  · exact hS _ _ hp hq

private def moveHoriz {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    (hr : (H.hole.1, H.hole.2 + 1) ∈ outer.cells)
    (hcmp : ∀ hd : (H.hole.1 + 1, H.hole.2) ∈ outer.cells,
      H.labeling ⟨(H.hole.1, H.hole.2 + 1), right_mem_erase H hr⟩ <
      H.labeling ⟨(H.hole.1 + 1, H.hole.2), below_mem_erase H hd⟩) :
    HoleTableau inner' outer :=
  let r := (H.hole.1, H.hole.2 + 1); have hm := right_mem_erase H hr
  moveHoleBase H r hm (moveHoleBase_strict H r hm Prod.fst Prod.snd H.row_strict
    (fun a ha _ => H.row_strict a ⟨r, hm⟩ ha (by dsimp [r]; omega))
    (fun b hb _ hne => H.row_strict ⟨r, hm⟩ b hb
      (by have : b.1.2 ≠ H.hole.2 + 1 := fun h => hne (Prod.ext hb.symm h); dsimp [r]; omega)))
    (moveHoleBase_strict H r hm Prod.snd Prod.fst H.col_strict
      (fun a ha2 ha1 =>
        let ar : ↥((outer.cells \ inner'.cells).erase H.hole) := ⟨(a.1.1, a.1.2 + 1),
          mem_erase_between H (a.1.1, a.1.2 + 1) r
            (Finset.mem_sdiff.mp (Finset.mem_erase.mp a.2).2).2 ⟨le_rfl, Nat.le_succ _⟩
            ⟨ha1.le, by dsimp [r]; omega⟩ hr (fun he => by have := congrArg Prod.fst he; omega)⟩
        (H.row_strict a ar rfl (Nat.lt_succ_self _)).trans
          (H.col_strict ar ⟨r, hm⟩ (by dsimp [ar, r]; omega) ha1))
      (fun b hb2 hb1 _ => by
        have hd : (H.hole.1 + 1, H.hole.2) ∈ outer.cells := (YoungDiagram.mem_cells _).mpr
          (outer.up_left_mem hb1 hb2.le ((YoungDiagram.mem_cells _).mp
            (Finset.mem_sdiff.mp (Finset.mem_erase.mp b.2).2).1))
        let d : ↥((outer.cells \ inner'.cells).erase H.hole) := ⟨_, below_mem_erase H hd⟩
        by_cases hbd : b = d
        exacts [hbd ▸ hcmp hd, (hcmp hd).trans (H.col_strict d b hb2
          (by have : b.1.1 ≠ H.hole.1 + 1 := fun h => hbd (Subtype.ext (Prod.ext h hb2.symm))
              dsimp [d]; omega))]))

private def moveVert {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    (hd : (H.hole.1 + 1, H.hole.2) ∈ outer.cells)
    (hcmp : ∀ hr : (H.hole.1, H.hole.2 + 1) ∈ outer.cells,
      H.labeling ⟨(H.hole.1 + 1, H.hole.2), below_mem_erase H hd⟩ <
      H.labeling ⟨(H.hole.1, H.hole.2 + 1), right_mem_erase H hr⟩) :
    HoleTableau inner' outer :=
  let d := (H.hole.1 + 1, H.hole.2); have hm := below_mem_erase H hd
  moveHoleBase H d hm (moveHoleBase_strict H d hm Prod.fst Prod.snd H.row_strict
    (fun a ha1 ha2 =>
      let ad : ↥((outer.cells \ inner'.cells).erase H.hole) := ⟨(a.1.1 + 1, a.1.2),
        mem_erase_between H (a.1.1 + 1, a.1.2) d
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp a.2).2).2 ⟨Nat.le_succ _, le_rfl⟩
          ⟨by dsimp [d]; omega, ha2.le⟩ hd (fun he => by have := congrArg Prod.snd he; omega)⟩
      (H.col_strict a ad rfl (Nat.lt_succ_self _)).trans
        (H.row_strict ad ⟨d, hm⟩ (by dsimp [ad, d]; omega) ha2))
    (fun b hb1 hb2 _ => by
      have hr : (H.hole.1, H.hole.2 + 1) ∈ outer.cells := (YoungDiagram.mem_cells _).mpr
        (outer.up_left_mem hb1.le hb2 ((YoungDiagram.mem_cells _).mp
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp b.2).2).1))
      let r : ↥((outer.cells \ inner'.cells).erase H.hole) := ⟨_, right_mem_erase H hr⟩
      by_cases hbr : b = r
      exacts [hbr ▸ hcmp hr, (hcmp hr).trans (H.row_strict r b hb1
        (by have : b.1.2 ≠ H.hole.2 + 1 := fun h => hbr (Subtype.ext (Prod.ext hb1.symm h))
            dsimp [r]; omega))]))
    (moveHoleBase_strict H d hm Prod.snd Prod.fst H.col_strict
      (fun a ha _ => H.col_strict a ⟨d, hm⟩ ha (by dsimp [d]; omega))
      (fun b hb _ hne => H.col_strict ⟨d, hm⟩ b hb
        (by have : b.1.1 ≠ H.hole.1 + 1 := fun h => hne (Prod.ext h hb.symm); dsimp [d]; omega)))

private def slideStep? {inner' outer : YoungDiagram} (H : HoleTableau inner' outer) :
    Option (HoleTableau inner' outer) :=
  let r := (H.hole.1, H.hole.2 + 1); let d := (H.hole.1 + 1, H.hole.2)
  if hr : r ∈ outer.cells then
    if hd : d ∈ outer.cells then
      let rC : ↥((outer.cells \ inner'.cells).erase H.hole) := ⟨r, right_mem_erase H hr⟩
      let dC : ↥((outer.cells \ inner'.cells).erase H.hole) := ⟨d, below_mem_erase H hd⟩
      if hcmp : H.labeling rC < H.labeling dC then some (moveHoriz H hr fun _ => hcmp)
      else some (moveVert H hd fun _ => lt_of_le_of_ne (not_lt.mp hcmp) fun heq => absurd
        (congrArg (fun x : ↥((outer.cells \ inner'.cells).erase H.hole) => x.1.1)
          (H.labeling.injective heq)) (by dsimp [dC, rC, d, r]; omega))
    else some (moveHoriz H hr fun hd' => absurd hd' hd)
  else if hd : d ∈ outer.cells then some (moveVert H hd fun hr' => absurd hr' hr) else none

private theorem slideStep?_eq_some_cases {inner' outer : YoungDiagram}
    {H H' : HoleTableau inner' outer} (h : slideStep? H = some H')
    {P : HoleTableau inner' outer → Prop} (hH : ∀ hr hcmp, P (moveHoriz H hr hcmp))
    (hV : ∀ hd hcmp, P (moveVert H hd hcmp)) : P H' := by
  dsimp only [slideStep?] at h; split_ifs at h <;> simp only [Option.some.injEq] at h
  exacts [h ▸ hH _ _, h ▸ hV _ _, h ▸ hH _ _, h ▸ hV _ _]

private theorem slideStep?_eq_horiz {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    (hr : (H.hole.1, H.hole.2 + 1) ∈ outer.cells)
    (hcmp : ∀ hd : (H.hole.1 + 1, H.hole.2) ∈ outer.cells,
      H.labeling ⟨(H.hole.1, H.hole.2 + 1), right_mem_erase H hr⟩ <
      H.labeling ⟨(H.hole.1 + 1, H.hole.2), below_mem_erase H hd⟩) :
    slideStep? H = some (moveHoriz H hr hcmp) := by
  dsimp only [slideStep?]; by_cases hd : (H.hole.1 +
    1, H.hole.2) ∈ outer.cells <;> simp [hr, hd, hcmp]

private theorem slideStep?_eq_vert {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    (hd : (H.hole.1 + 1, H.hole.2) ∈ outer.cells)
    (hcmp : ∀ hr : (H.hole.1, H.hole.2 + 1) ∈ outer.cells,
      H.labeling ⟨(H.hole.1 + 1, H.hole.2), below_mem_erase H hd⟩ <
      H.labeling ⟨(H.hole.1, H.hole.2 + 1), right_mem_erase H hr⟩) :
    slideStep? H = some (moveVert H hd hcmp) := by
  dsimp only [slideStep?]; by_cases hr : (H.hole.1, H.hole.2 + 1) ∈ outer.cells
  exacts [by simp [hr, hd, not_lt.mpr (hcmp hr).le], by simp [hr, hd]]

private theorem isOuterCorner_of_slideStep?_eq_none {inner' outer : YoungDiagram}
    {H : HoleTableau inner' outer} (h : slideStep? H = none) : IsOuterCorner outer H.hole := by
  refine (isOuterCorner_def outer H.hole).mpr
    ⟨(Finset.mem_sdiff.mp H.hole_mem).1, fun hd => ?_, fun hr => ?_⟩ <;>
    dsimp only [slideStep?] at h <;> split_ifs at h

private theorem measure_slideStep?_lt {inner' outer : YoungDiagram}
    {H H' : HoleTableau inner' outer} (h : slideStep? H = some H') :
    outer.colLen 0 + outer.rowLen 0 - (H'.hole.1 + H'.hole.2) <
      outer.colLen 0 + outer.rowLen 0 - (H.hole.1 + H.hole.2) := by
  have hm := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp H'.hole_mem).1
  have h1 : H'.hole.1 < outer.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hm
  have h2 : H'.hole.2 < outer.rowLen 0 :=
    (YoungDiagram.mem_iff_lt_rowLen.mp hm).trans_le (outer.rowLen_anti 0 H'.hole.1 (Nat.zero_le _))
  have hsum : H'.hole.1 + H'.hole.2 = H.hole.1 + H.hole.2 + 1 :=
    slideStep?_eq_some_cases (P := fun X => X.hole.1 + X.hole.2 = H.hole.1 + H.hole.2 + 1) h
      (fun _ _ => by dsimp only [moveHoriz, moveHoleBase]; omega)
      (fun _ _ => by dsimp only [moveVert, moveHoleBase]; omega)
  omega

private theorem mem_sdiff_eraseInnerCorner_erase (inner outer : YoungDiagram)
    (c : ℕ × ℕ) (hc : IsInnerCorner inner c) :
    (outer.cells \ (eraseInnerCorner inner c hc).cells).erase c = outer.cells \ inner.cells := by
  ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, cells_eraseInnerCorner, ne_eq]
  exact ⟨fun ⟨hne, ho, hni⟩ => ⟨ho, fun hin => hni ⟨hne, hin⟩⟩,
    fun ⟨ho, hni⟩ => ⟨fun heq => hni (heq ▸ (YoungDiagram.mem_cells _).mpr hc.mem),
      ho, fun hin => hni hin.2⟩⟩

private theorem card_erase_sub_one {inner outer : YoungDiagram} (hle : inner ≤ outer)
    {c : ℕ × ℕ} (hc : IsInnerCorner inner c) :
    outer.card - (eraseInnerCorner inner c hc).card - 1 = outer.card - inner.card := by
  have h1 : 0 < inner.card := Finset.card_pos.mpr ⟨c, (YoungDiagram.mem_cells _).mpr hc.mem⟩
  have h2 : inner.card ≤ outer.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
  rw [card_eraseInnerCorner]; omega

private def startHole {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (c : ℕ × ℕ) (hc : IsInnerCorner inner c) : HoleTableau (eraseInnerCorner inner c hc) outer :=
  let eqv := Equiv.subtypeEquivRight fun x => by
    rw [mem_sdiff_eraseInnerCorner_erase inner outer c hc]
  { le := (eraseInnerCorner_le inner c hc).trans S.le, hole := c
    hole_mem := Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (S.le hc.mem), by simp⟩
    labeling := eqv.trans (S.labeling.trans (finCongr (card_erase_sub_one S.le hc).symm))
    row_strict := fun a b hi hj =>
      Fin.lt_def.mpr (Fin.lt_def.mp (S.row_strict (eqv a) (eqv b) hi hj))
    col_strict := fun a b hj hi =>
      Fin.lt_def.mpr (Fin.lt_def.mp (S.col_strict (eqv a) (eqv b) hj hi)) }

private theorem startHole_labeling_apply {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner c)
    (x : ↥((outer.cells \ (eraseInnerCorner inner c hc).cells).erase c))
    (hx : x.1 ∈ outer.cells \ inner.cells) :
    ((startHole S c hc).labeling x).val = (S ⟨x.1, hx⟩).val := rfl

private def finishHole {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    (hc : IsOuterCorner outer H.hole) :
    Σ outer' : YoungDiagram, SkewStandardYoungTableau inner' outer' :=
  let outer' := eraseOuterCorner outer H.hole hc
  have hle' : inner' ≤ outer' := fun x hx => (mem_eraseOuterCorner_iff outer H.hole x hc).mpr
    ⟨H.le hx, fun he => (Finset.mem_sdiff.mp H.hole_mem).2 (he ▸ (YoungDiagram.mem_cells _).mpr hx)⟩
  have hsdiff : outer'.cells \ inner'.cells = (outer.cells \ inner'.cells).erase H.hole := by
    ext x; simp only [outer', Finset.mem_sdiff, Finset.mem_erase, cells_eraseOuterCorner]; tauto
  have hle_c : inner'.card ≤ outer'.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle')
  have hpos : 0 < outer.card := Finset.card_pos.mpr ⟨H.hole, (Finset.mem_sdiff.mp H.hole_mem).1⟩
  let eqv := Equiv.subtypeEquivRight fun x => by rw [hsdiff]
  ⟨outer',
    { le := hle'
      labeling := eqv.trans (H.labeling.trans (finCongr (by
        dsimp [outer'] at hle_c ⊢; rw [card_eraseOuterCorner] at hle_c ⊢; omega)))
      row_strict' := fun a b hi hj =>
        Fin.lt_def.mpr (Fin.lt_def.mp (H.row_strict (eqv a) (eqv b) hi hj))
      col_strict' := fun a b hj hi =>
        Fin.lt_def.mpr (Fin.lt_def.mp (H.col_strict (eqv a) (eqv b) hj hi)) }⟩

private theorem finishHole_labeling_apply {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) (hc : IsOuterCorner outer H.hole)
    (x : ↥((finishHole H hc).1.cells \ inner'.cells))
    (hx : x.1 ∈ (outer.cells \ inner'.cells).erase H.hole) :
    ((finishHole H hc).2 x).val = (H.labeling ⟨x.1, hx⟩).val := rfl

private theorem mem_finishHole_erase {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) (hc : IsOuterCorner outer H.hole)
    {x : ℕ × ℕ} (hx : x ∈ (finishHole H hc).1.cells \ inner'.cells) :
    x ∈ (outer.cells \ inner'.cells).erase H.hole := by
  simp only [finishHole, cells_eraseOuterCorner, Finset.mem_sdiff, Finset.mem_erase] at hx ⊢
  exact ⟨hx.1.1, hx.1.2, hx.2⟩

private def slideLoop {inner' outer : YoungDiagram} (H : HoleTableau inner' outer) :
    Σ outer' : YoungDiagram, SkewStandardYoungTableau inner' outer' :=
  match h : slideStep? H with
  | none => finishHole H (isOuterCorner_of_slideStep?_eq_none h)
  | some H' =>
    have _ : outer.colLen 0 + outer.rowLen 0 - (H'.hole.1 + H'.hole.2) <
        outer.colLen 0 + outer.rowLen 0 - (H.hole.1 + H.hole.2) := measure_slideStep?_lt h
    slideLoop H'
termination_by outer.colLen 0 + outer.rowLen 0 - (H.hole.1 + H.hole.2)

/-- Perform one inward jeu de taquin slide on a skew standard Young tableau `S` starting from the
inner corner `c`, returning the resulting outer diagram `outer'` and slid skew standard Young
tableau of shape `outer' / eraseInnerCorner inner c hc`. -/
def jdtSlide {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (c : ℕ × ℕ) (hc : IsInnerCorner inner c) :
    Σ outer' : YoungDiagram, SkewStandardYoungTableau (eraseInnerCorner inner c hc) outer' :=
  slideLoop (startHole S c hc)

private theorem slideLoop_card_and_le {inner' outer : YoungDiagram} (H : HoleTableau inner' outer) :
    (slideLoop H).1.card = outer.card - 1 ∧ (slideLoop H).1 ≤ outer := by
  fun_induction slideLoop H with
  | case1 H h =>
    have hc := isOuterCorner_of_slideStep?_eq_none h
    exact ⟨card_eraseOuterCorner outer H.hole hc, eraseOuterCorner_le outer H.hole hc⟩
  | case2 _ _ _ _ ih => exact ih

/-- An inward jeu de taquin slide decreases the cardinality of the outer diagram by one. -/
theorem card_jdtSlide_outer {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner c) :
    (jdtSlide S c hc).1.card = outer.card - 1 := (slideLoop_card_and_le (startHole S c hc)).1

/-- An inward jeu de taquin slide preserves the number of skew cells `outer.card - inner.card`. -/
theorem card_sdiff_jdtSlide_outer {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner c) :
    (jdtSlide S c hc).1.card - (eraseInnerCorner inner c hc).card = outer.card - inner.card := by
  have h1 : 0 < inner.card := Finset.card_pos.mpr ⟨c, (YoungDiagram.mem_cells _).mpr hc.mem⟩
  have h2 : inner.card ≤ outer.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr S.le)
  rw [card_jdtSlide_outer, card_eraseInnerCorner]; omega

/-- The outer diagram after an inward jeu de taquin slide is contained in the original outer
diagram. -/
theorem jdtSlide_outer_le {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (c : ℕ × ℕ) (hc : IsInnerCorner inner c) :
    (jdtSlide S c hc).1 ≤ outer := (slideLoop_card_and_le (startHole S c hc)).2

private theorem slideLoop_cell_le {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    (k : Fin (outer.card - inner'.card - 1)) (v : ↥((slideLoop H).1.cells \ inner'.cells))
    (hval : ((slideLoop H).2 v).val = k.val) :
    v.1.1 ≤ (H.labeling.symm k).1.1 ∧ v.1.2 ≤ (H.labeling.symm k).1.2 := by
  fun_induction slideLoop H with
  | case1 H h =>
    have hv := mem_finishHole_erase H (isOuterCorner_of_slideStep?_eq_none h) v.2
    have hs : (⟨v.1, hv⟩ : ↥((outer.cells \ inner'.cells).erase H.hole)) = H.labeling.symm k :=
      (Equiv.eq_symm_apply _).mpr (Fin.ext ((finishHole_labeling_apply H _ v hv).symm.trans hval))
    rw [← hs]; exact ⟨le_rfl, le_rfl⟩
  | case2 H H' h _ ih =>
    have hs := slideStep?_eq_some_cases
      (P := fun X => (X.labeling.symm k).1.1 ≤ (H.labeling.symm k).1.1 ∧
        (X.labeling.symm k).1.2 ≤ (H.labeling.symm k).1.2) h
      (fun hr _ => moveHoleBase_symm H _ (right_mem_erase H hr) le_rfl (Nat.le_succ _) k)
      (fun hd _ => moveHoleBase_symm H _ (below_mem_erase H hd) (Nat.le_succ _) le_rfl k)
    have hr := ih v hval; exact ⟨hr.1.trans hs.1, hr.2.trans hs.2⟩

private theorem startHole_cell_le {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner c)
    (u : ↥(outer.cells \ inner.cells))
    (v : ↥((jdtSlide S c hc).1.cells \ (eraseInnerCorner inner c hc).cells))
    (hval : ((jdtSlide S c hc).2 v).val = (S u).val) : v.1.1 ≤ u.1.1 ∧ v.1.2 ≤ u.1.2 := by
  let k : Fin (outer.card - (eraseInnerCorner inner c hc).card - 1) :=
    ⟨(S u).val, by rw [card_erase_sub_one S.le hc]; exact (S u).isLt⟩
  have hu : u.1 ∈ (outer.cells \ (eraseInnerCorner inner c hc).cells).erase c := by
    rw [mem_sdiff_eraseInnerCorner_erase inner outer c hc]; exact u.2
  have hlab : (startHole S c hc).labeling ⟨u.1, hu⟩ = k :=
    Fin.ext (startHole_labeling_apply S c hc ⟨u.1, hu⟩ u.2)
  have hk : ((startHole S c hc).labeling.symm k).1 = u.1 :=
    congrArg Subtype.val ((Equiv.eq_symm_apply _).mpr hlab).symm
  exact hk ▸ slideLoop_cell_le (startHole S c hc) k v hval

/-- Under an inward jeu de taquin slide, each label moves to a cell in the same or an earlier
row (`v.1.1 ≤ u.1.1`). -/
theorem jdtSlide_row_le {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (c : ℕ × ℕ) (hc : IsInnerCorner inner c) (u : ↥(outer.cells \ inner.cells))
    (v : ↥((jdtSlide S c hc).1.cells \ (eraseInnerCorner inner c hc).cells))
    (hval : ((jdtSlide S c hc).2 v).val = (S u).val) : v.1.1 ≤ u.1.1 :=
  (startHole_cell_le S c hc u v hval).1

/-- Under an inward jeu de taquin slide, each label moves to a cell in the same or an earlier
column (`v.1.2 ≤ u.1.2`). -/
theorem jdtSlide_col_le {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (c : ℕ × ℕ) (hc : IsInnerCorner inner c) (u : ↥(outer.cells \ inner.cells))
    (v : ↥((jdtSlide S c hc).1.cells \ (eraseInnerCorner inner c hc).cells))
    (hval : ((jdtSlide S c hc).2 v).val = (S u).val) : v.1.2 ≤ u.1.2 :=
  (startHole_cell_le S c hc u v hval).2

end JdtSlide

/-! ### Knuth Equivalence of Jeu de Taquin Slides -/

section KnuthInvariance

private theorem mem_foldl_rowInsert_of_lt {x : ℕ} (w : List ℕ) (T : List (List ℕ))
    (hw : ∀ a ∈ w, a < x) (hT : ∀ z ∈ T.flatten, z < x) :
    ∀ z ∈ (w.foldl (fun t a => rowInsert a t) T).flatten, z < x := by
  induction w generalizing T with
  | nil => exact hT
  | cons a w ih =>
    refine ih (rowInsert a T) (fun b hb => hw b (List.mem_cons_of_mem _ hb)) fun z hz => ?_
    rcases List.mem_cons.mp ((flatten_rowInsert_perm a T).mem_iff.mp hz) with rfl | hz'
    exacts [hw z List.mem_cons_self, hT z hz']

private theorem robinsonSchensted_fst_append_list (u v : List ℕ) :
    (TauCeti.robinsonSchensted (u ++ v)).1 =
      v.foldl (fun T x => rowInsert x T) (TauCeti.robinsonSchensted u).1 := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v x ih =>
    rw [← List.append_assoc, TauCeti.robinsonSchensted_append_singleton, ih]; simp

private theorem robinsonSchensted_fst_of_sortedLE {r : List ℕ} (hr : r.SortedLE) (hne : r ≠ []) :
    (TauCeti.robinsonSchensted r).1 = [r] := by
  induction r using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton p x ih =>
    rw [TauCeti.robinsonSchensted_append_singleton]; have hpx := List.sortedLE_append.mp hr
    rcases eq_or_ne p [] with rfl | hp
    · simp
    · have hle : ∀ z ∈ p, z ≤ x := fun z hz => hpx.2.2 z hz x List.mem_cons_self
      rw [ih hpx.1 hp, TauCeti.rowInsert_cons_of_eq_none []
        ((TauCeti.rowBump_snd_eq_none_iff x p).mpr hle), TauCeti.rowBump_of_forall_le x p hle]

private theorem foldl_rowInsert_prefix_append {L Q : List ℕ} (hLQ : List.Forall₂ (· < ·) L Q)
    (pref tail : List ℕ) (rows : List (List ℕ)) :
    L.foldl (fun T a => rowInsert a T) ((pref ++ Q ++ tail) :: rows) =
      ((L.foldl (fun T a => rowInsert a T) ((pref ++ Q) :: rows)).headD [] ++ tail) ::
        (L.foldl (fun T a => rowInsert a T) ((pref ++ Q) :: rows)).tail := by
  induction hLQ generalizing pref rows with
  | nil => simp
  | @cons a q L' Q' haq _ ih =>
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp fun h =>
      absurd ((TauCeti.rowBump_snd_eq_none_iff a (pref ++ [q])).mp h q (by simp)) (not_le.mpr haq)
    have ht := TauCeti.rowBump_append_of_snd_eq_some hb (Q' ++ tail)
    have hn := TauCeti.rowBump_append_of_snd_eq_some hb Q'
    rw [List.foldl_cons, List.foldl_cons,
      show pref ++ (q :: Q') ++ tail = (pref ++ [q]) ++ (Q' ++ tail) by simp [List.append_assoc],
      TauCeti.rowInsert_cons_of_eq_some rows (by rw [ht]), ht,
      show pref ++ (q :: Q') = (pref ++ [q]) ++ Q' by simp [List.append_assoc],
      TauCeti.rowInsert_cons_of_eq_some rows (by rw [hn]), hn, ← List.append_assoc]
    exact ih (rowBump a (pref ++ [q])).1 (rowInsert b rows)

private theorem foldl_rowInsert_suffix_append (P C R : List ℕ) (rows : List (List ℕ))
    (hPC : ∀ p ∈ P, ∀ c ∈ C, p ≤ c) (hC : C.SortedLE) (hRC : R.length ≤ C.length)
    (hlt : ∀ m (hm : m < R.length), C[m]'(hm.trans_le hRC) < R[m]'hm) :
    C.foldl (fun T a => rowInsert a T) ((P ++ R) :: rows) =
      (P ++ C) :: (R.foldl (fun T a => rowInsert a T) rows) := by
  have step {P' : List ℕ} {c : ℕ} {C' : List ℕ} (h : ∀ p ∈ P', ∀ d ∈ c :: C', p ≤ d)
      (hcs : (c :: C').SortedLE) : ∀ p ∈ P' ++ [c], ∀ d ∈ C', p ≤ d := fun p hp d hd => by
    rcases List.mem_append.mp hp with hp | hp
    exacts [h p hp d (List.mem_cons_of_mem _ hd),
      (List.mem_singleton.mp hp) ▸ (List.sortedLE_cons.mp hcs).1 d hd]
  induction R generalizing P C rows with
  | nil =>
    simp only [List.append_nil, List.foldl_nil]; clear hRC hlt
    induction C generalizing P with
    | nil => simp
    | cons c C ih =>
      have hPc : ∀ p ∈ P, p ≤ c := fun p hp => hPC p hp c List.mem_cons_self
      rw [List.foldl_cons, TauCeti.rowInsert_cons_of_eq_none rows
        ((TauCeti.rowBump_snd_eq_none_iff c P).mpr hPc), TauCeti.rowBump_of_forall_le c P hPc]
      simpa [List.append_assoc] using ih (P ++ [c]) (step hPC hC) (List.sortedLE_cons.mp hC).2
  | cons r R ih =>
    cases C with
    | nil => simp at hRC
    | cons c C =>
      have hPc : ∀ p ∈ P, p ≤ c := fun p hp => hPC p hp c List.mem_cons_self
      have hb : rowBump c (P ++ r :: R) = (P ++ c :: R, some r) := by
        rw [TauCeti.rowBump_append c P (r :: R) hPc,
          TauCeti.rowBump_cons_of_lt R (by simpa using hlt 0 (Nat.zero_lt_succ _))]
      rw [List.foldl_cons, TauCeti.rowInsert_cons_of_eq_some rows (by rw [hb]), hb,
        show P ++ c :: R = (P ++ [c]) ++ R by simp [List.append_assoc], List.foldl_cons]
      simpa [List.append_assoc] using ih (P ++ [c]) C (rowInsert r rows) (step hPC hC)
        (List.sortedLE_cons.mp hC).2 (by simpa using hRC)
        (fun m hm => hlt (m + 1) (Nat.succ_lt_succ hm))

private theorem two_row_vertical_slide_perm (P₁ Q₁ R₁ L₀ R₀ : List ℕ) (x : ℕ) :
    (P₁ ++ Q₁ ++ R₁ ++ L₀ ++ [x] ++ R₀).Perm (P₁ ++ Q₁ ++ [x] ++ R₁ ++ L₀ ++ R₀) := by
  have h1 : P₁ ++ Q₁ ++ R₁ ++ L₀ ++ [x] ++ R₀ = (P₁ ++ Q₁) ++ ((R₁ ++ L₀) ++ [x]) ++ R₀ := by
    simp [List.append_assoc]
  have h2 : P₁ ++ Q₁ ++ [x] ++ R₁ ++ L₀ ++ R₀ = (P₁ ++ Q₁) ++ ([x] ++ (R₁ ++ L₀)) ++ R₀ := by
    simp [List.append_assoc]
  rw [h1, h2]
  exact ((List.perm_append_comm.append_left (P₁ ++ Q₁)).append_right R₀)

private theorem two_row_vertical_slide_knuthEquiv
    (P₁ Q₁ R₁ L₀ R₀ : List ℕ) (x : ℕ)
    (hu : (P₁ ++ Q₁ ++ R₁ ++ L₀ ++ [x] ++ R₀).Nodup)
    (hLQ : List.Forall₂ (· < ·) L₀ Q₁)
    (hrow1 : (P₁ ++ Q₁ ++ [x] ++ R₁).SortedLT) (hxR0 : (x :: R₀).SortedLT)
    (hRR : R₁.length ≤ R₀.length)
    (hcolR : ∀ m (hm : m < R₁.length), R₀[m]'(hm.trans_le hRR) < R₁[m]'hm) :
    KnuthEquiv (P₁ ++ Q₁ ++ R₁ ++ L₀ ++ [x] ++ R₀) (P₁ ++ Q₁ ++ [x] ++ R₁ ++ L₀ ++ R₀) := by
  by_cases hPQ1 : P₁ ++ Q₁ ++ R₁ = []
  · simp only [List.append_eq_nil_iff] at hPQ1; rcases hPQ1 with ⟨⟨rfl, rfl⟩, rfl⟩
    obtain rfl : L₀ = [] := List.eq_nil_of_length_eq_zero (by simpa using hLQ.length_eq)
    exact List.knuthEquiv_refl _
  · let u := P₁ ++ Q₁ ++ R₁ ++ L₀ ++ [x] ++ R₀; let v := P₁ ++ Q₁ ++ [x] ++ R₁ ++ L₀ ++ R₀
    have hv : v.Nodup := (two_row_vertical_slide_perm P₁ Q₁ R₁ L₀ R₀ x).nodup_iff.mp hu
    have hpw1 := List.sortedLT_iff_pairwise.mp hrow1
    have hrow1' : (P₁ ++ Q₁ ++ R₁).SortedLT :=
      List.sortedLT_iff_pairwise.mpr (hpw1.sublist (by simp))
    let Tmid := L₀.foldl (fun T a => rowInsert a T) [P₁ ++ Q₁]
    let P₀ := Tmid.headD []; let T₁ := Tmid.tail
    have hx_PQ : ∀ z ∈ P₁ ++ Q₁, z < x := fun z hz => (List.pairwise_append.mp
      (by simpa [List.append_assoc] using hpw1)).2.2 z hz x List.mem_cons_self
    have hx_L0 : ∀ z ∈ L₀, z < x := fun z hz => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
      exact ((List.forall₂_iff_get.mp hLQ).2 k hk (hk.trans_eq hLQ.length_eq)).trans
        (hx_PQ _ (List.mem_append_right P₁ (List.getElem_mem _)))
    have hx_P0 : ∀ z ∈ P₀, z < x := fun z hz => mem_foldl_rowInsert_of_lt L₀ [P₁ ++ Q₁] hx_L0
      (fun w hw => hx_PQ w (by simpa using hw)) z (List.mem_flatten.mpr ⟨P₀, by
        cases hT : Tmid <;> simp_all [P₀, Tmid]⟩)
    have h_R1_x : ∀ m (hm : m < R₁.length), (x :: R₀)[m]'(by simp; omega) < R₁[m]'hm := by
      have hpw1r : ((P₁ ++ Q₁ ++ [x]) ++ R₁).Pairwise (· < ·) := by
        simpa [List.append_assoc] using hpw1
      rintro (_ | m) hm
      · exact (List.pairwise_append.mp hpw1r).2.2 x (by simp) R₁[0] (List.getElem_mem _)
      · exact (hcolR m (by omega)).trans ((List.pairwise_iff_getElem.mp
          (List.pairwise_append.mp hpw1r).2.1) m (m + 1) (by omega) hm (Nat.lt_succ_self m))
    have hrs_eq : (TauCeti.robinsonSchensted u).1 = (TauCeti.robinsonSchensted v).1 := by
      rw [show u = (P₁ ++ Q₁ ++ R₁) ++ (L₀ ++ (x :: R₀)) by simp [u, List.append_assoc],
        robinsonSchensted_fst_append_list, robinsonSchensted_fst_of_sortedLE hrow1'.sortedLE hPQ1,
        show v = (P₁ ++ Q₁ ++ [x] ++ R₁) ++ (L₀ ++ R₀) by simp [v, List.append_assoc],
        robinsonSchensted_fst_append_list,
        robinsonSchensted_fst_of_sortedLE hrow1.sortedLE (by simp),
        List.foldl_append, List.foldl_append,
        show L₀.foldl (fun T a => rowInsert a T) [P₁ ++ Q₁ ++ R₁] = (P₀ ++ R₁) :: T₁ from by
          simpa [P₀, T₁, Tmid] using foldl_rowInsert_prefix_append hLQ P₁ R₁ [],
        show P₁ ++ Q₁ ++ [x] ++ R₁ = P₁ ++ Q₁ ++ ([x] ++ R₁) by simp [List.append_assoc],
        show L₀.foldl (fun T a => rowInsert a T) [P₁ ++ Q₁ ++ ([x] ++ R₁)] =
          (P₀ ++ ([x] ++ R₁)) :: T₁ from by
          simpa [P₀, T₁, Tmid, List.append_assoc] using
            foldl_rowInsert_prefix_append hLQ P₁ ([x] ++ R₁) []]
      have hxc := (List.pairwise_cons.mp (List.sortedLT_iff_pairwise.mp hxR0)).1
      have hres_u := foldl_rowInsert_suffix_append P₀ (x :: R₀) R₁ T₁ (fun p hp c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        exacts [(hx_P0 p hp).le, ((hx_P0 p hp).trans (hxc c hc)).le])
        hxR0.sortedLE (by simp; omega) h_R1_x
      have hres_v := foldl_rowInsert_suffix_append (P₀ ++ [x]) R₀ R₁ T₁ (fun p hp c hc => by
        rcases List.mem_append.mp hp with hp | hp
        exacts [((hx_P0 p hp).trans (hxc c hc)).le, (List.mem_singleton.mp hp) ▸ (hxc c hc).le])
        (List.sortedLT_cons.mp hxR0).2.sortedLE hRR hcolR
      rw [show P₀ ++ ([x] ++ R₁) = (P₀ ++ [x]) ++ R₁ by simp [List.append_assoc], hres_u, hres_v,
        show P₀ ++ (x :: R₀) = (P₀ ++ [x]) ++ R₀ by simp [List.append_assoc]]
    have hku := List.knuthEquiv_rowWordOfRows_robinsonSchensted hu
    rw [hrs_eq] at hku
    exact hku.trans (List.knuthEquiv_rowWordOfRows_robinsonSchensted hv).symm

private def cellVal {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    (p : ℕ × ℕ) : ℕ :=
  if hp : p ∈ (outer.cells \ inner'.cells).erase H.hole then (H.labeling ⟨p, hp⟩).val else 0

private theorem cellVal_eq {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    {p : ℕ × ℕ} (hp : p ∈ (outer.cells \ inner'.cells).erase H.hole) :
    cellVal H p = (H.labeling ⟨p, hp⟩).val := by simp [cellVal, hp]

private theorem cellVal_moveHoleBase_ne {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) (u : ℕ × ℕ)
    (hu : u ∈ (outer.cells \ inner'.cells).erase H.hole) {hrow hcol} {p : ℕ × ℕ}
    (hp1 : p ≠ H.hole) (hp2 : p ≠ u) : cellVal (moveHoleBase H u hu hrow hcol) p = cellVal H p := by
  by_cases hm : p ∈ outer.cells \ inner'.cells
  · have h1 := Finset.mem_erase.mpr ⟨hp1, hm⟩; have h2 := Finset.mem_erase.mpr ⟨hp2, hm⟩
    rw [cellVal_eq _ h2, cellVal_eq _ h1]
    exact congrArg Fin.val (moveHoleBase_labeling_ne H u hu ⟨p, h2⟩ hp1)
  · simp [cellVal, hm]

private theorem cellVal_moveHoleBase_hole {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) (u : ℕ × ℕ)
    (hu : u ∈ (outer.cells \ inner'.cells).erase H.hole) {hrow hcol} :
    cellVal (moveHoleBase H u hu hrow hcol) H.hole = cellVal H u := by
  have hh := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1.symm, H.hole_mem⟩
  rw [cellVal_eq _ hh, cellVal_eq H hu]
  exact congrArg Fin.val (moveHoleBase_labeling_hole H u hu ⟨H.hole, hh⟩ rfl)

private theorem map_range'_cellVal_congr {inner' outer : YoungDiagram}
    (H H' : HoleTableau inner' outer) (r lo n : ℕ)
    (h : ∀ c, lo ≤ c → c < lo + n → cellVal H' (r, c) = cellVal H (r, c)) :
    (List.range' lo n).map (fun c => cellVal H' (r, c)) =
      (List.range' lo n).map (fun c => cellVal H (r, c)) :=
  List.map_congr_left fun c hc => h c (List.mem_range'_1.mp hc).1 (List.mem_range'_1.mp hc).2

private theorem mem_hole_of_rowLen {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    {r c : ℕ} (hc1 : inner'.rowLen r ≤ c) (hc2 : c < outer.rowLen r) (hne : (r, c) ≠ H.hole) :
    (r, c) ∈ (outer.cells \ inner'.cells).erase H.hole :=
  Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr
    ⟨(YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hc2), fun hin =>
      absurd (YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp hin)) (by omega)⟩⟩

private theorem hole_col_lt {inner' outer : YoungDiagram} (H : HoleTableau inner' outer)
    {i c : ℕ} (hc1 : inner'.rowLen i ≤ c) (hc2 : c < outer.rowLen (i + 1))
    (hh : H.hole.1 = i) (hnc : c ≠ H.hole.2) : cellVal H (i, c) < cellVal H (i + 1, c) := by
  have hi1 := (inner'.rowLen_anti i (i + 1) (Nat.le_succ i)).trans hc1
  have hi0 := hc2.trans_le (outer.rowLen_anti i (i + 1) (Nat.le_succ i))
  rw [cellVal_eq H (mem_hole_of_rowLen H hc1 hi0 fun h => hnc (congrArg Prod.snd h)),
    cellVal_eq H (mem_hole_of_rowLen H hi1 hc2 fun h => by have := congrArg Prod.fst h; omega)]
  exact H.col_strict _ _ rfl (Nat.lt_succ_self i)

private def holeSkewRow {inner' outer : YoungDiagram} (H : HoleTableau inner' outer) (r : ℕ) :
    List ℕ :=
  ((List.range' (inner'.rowLen r) (outer.rowLen r - inner'.rowLen r)).filter
    fun j => decide ((r, j) ≠ H.hole)).map fun j => cellVal H (r, j)

private def holeReadingWord {inner' outer : YoungDiagram} (H : HoleTableau inner' outer) :
    List ℕ := ((List.range (outer.colLen 0)).map (holeSkewRow H)).reverse.flatten

private theorem range'_split_at (a b c : ℕ) (hab : a ≤ b) (hbc : b < c) :
    List.range' a (c - a) =
      List.range' a (b - a) ++ [b] ++ List.range' (b + 1) (c - (b + 1)) := by
  rw [show c - a = (b - a) + (1 + (c - (b + 1))) by omega, ← List.range'_append_1,
    show a + (b - a) = b by omega, ← List.range'_append_1, List.range'_succ, List.range'_zero]
  simp [List.append_assoc]

private theorem holeSkewRow_eq_of_row_ne {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) {r : ℕ} (hr : r ≠ H.hole.1) :
    holeSkewRow H r = (List.range' (inner'.rowLen r) (outer.rowLen r - inner'.rowLen r)).map
      fun j => cellVal H (r, j) := by
  simp only [holeSkewRow]; congr 1; rw [List.filter_eq_self]
  exact fun j _ => by simp [show (r, j) ≠ H.hole from fun h => hr (congrArg Prod.fst h)]

private theorem holeSkewRow_eq_of_row_eq {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) {r : ℕ} (hhr : H.hole.1 = r) :
    holeSkewRow H r =
      (List.range' (inner'.rowLen r) (H.hole.2 - inner'.rowLen r)).map (fun j => cellVal H (r, j))
        ++ (List.range' (H.hole.2 + 1) (outer.rowLen r - (H.hole.2 + 1))).map
          fun j => cellVal H (r, j) := by
  have h_in : inner'.rowLen r ≤ H.hole.2 := not_lt.mp fun h => (Finset.mem_sdiff.mp H.hole_mem).2
    ((YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr (hhr.symm ▸ h)))
  have h_out : H.hole.2 < outer.rowLen r := hhr ▸ YoungDiagram.mem_iff_lt_rowLen.mp
    ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp H.hole_mem).1)
  have hflt : ∀ lo n, (∀ j, lo ≤ j → j < lo + n → j ≠ H.hole.2) → (List.range' lo n).filter
      (fun j => decide ((r, j) ≠ H.hole)) = List.range' lo n := fun lo n hj =>
    List.filter_eq_self.mpr fun j hm => by
      have := List.mem_range'_1.mp hm; simp only [decide_eq_true_eq, ne_eq]
      exact fun h => hj j this.1 this.2 (congrArg Prod.snd h)
  rw [holeSkewRow, range'_split_at (inner'.rowLen r) H.hole.2 (outer.rowLen r) h_in h_out,
    List.filter_append, List.filter_append, hflt _ _ (fun j _ _ => by omega),
    List.filter_cons_of_neg (by simp [Prod.ext_iff, hhr]), List.filter_nil, List.append_nil,
    hflt _ _ (fun j _ _ => by omega), List.map_append]

private theorem holeReadingWord_eq_bottomUp {inner_s outer_s inner_h outer_h : YoungDiagram}
    (S : SkewStandardYoungTableau inner_s outer_s) (H : HoleTableau inner_h outer_h)
    (hcol : outer_s.colLen 0 ≤ outer_h.colLen 0)
    (hnil : ∀ r, outer_s.colLen 0 ≤ r → holeSkewRow H r = [])
    (hrow : ∀ r < outer_s.colLen 0, holeSkewRow H r = (skewRow S r).map Fin.val) :
    (bottomUpReadingWord S).map Fin.val = holeReadingWord H := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcol
  have hcut : ((List.range (outer_h.colLen 0)).map (holeSkewRow H)).reverse.flatten =
      ((List.range (outer_s.colLen 0)).map (holeSkewRow H)).reverse.flatten := by
    rw [hd, List.range_add, List.map_append, List.reverse_append, List.flatten_append,
      List.flatten_eq_nil_iff.mpr fun xs hxs => by
        obtain ⟨k, _, rfl⟩ := by simpa [List.mem_reverse, List.mem_map] using hxs
        exact hnil _ (Nat.le_add_right _ _), List.nil_append]
  rw [holeReadingWord, hcut, bottomUpReadingWord_def, skewRows_def, List.map_flatten,
    List.map_reverse, List.map_map]; congr 2
  exact List.ext_getElem (by simp) fun i hi _ => by simpa using (hrow i (by simpa using hi)).symm

private theorem skewRow_map_val_eq {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (r : ℕ) (f : ℕ → ℕ)
    (hf : ∀ j, inner.rowLen r ≤ j → j < outer.rowLen r →
      ∀ hj : (r, j) ∈ outer.cells \ inner.cells, f j = (S ⟨(r, j), hj⟩).val) :
    (List.range' (inner.rowLen r) (outer.rowLen r - inner.rowLen r)).map f =
      (skewRow S r).map Fin.val := by
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hk' : k < outer.rowLen r - inner.rowLen r := by simpa using hk
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul,
    getElem_skewRow S r k (by simpa using hk')]
  exact hf _ (Nat.le_add_right _ _) (by have := YoungDiagram.rowLen_le_of_le S.le r; omega) _

private theorem holeReadingWord_startHole {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner c) :
    holeReadingWord (startHole S c hc) = (bottomUpReadingWord S).map Fin.val := by
  let H := startHole S c hc
  refine (holeReadingWord_eq_bottomUp S H le_rfl (fun r hr => by
    simp [holeSkewRow, YoungDiagram.rowLen_eq_zero_of_colLen_le hr]) fun r _ => ?_).symm
  have hval : ∀ j (hj : (r, j) ∈ outer.cells \ inner.cells),
      cellVal H (r, j) = (S ⟨(r, j), hj⟩).val := fun j hj => by
    have hp : (r, j) ∈ (outer.cells \ (eraseInnerCorner inner c hc).cells).erase H.hole := by
      dsimp only [H, startHole]; rw [mem_sdiff_eraseInnerCorner_erase inner outer c hc]; exact hj
    rw [cellVal_eq H hp]; exact startHole_labeling_apply S c hc ⟨(r, j), hp⟩ hj
  by_cases hci : c.1 = r
  · subst hci; have hrow := hc.rowLen_eq
    rw [holeSkewRow_eq_of_row_eq H (show H.hole.1 = c.1 from rfl), show H.hole = c from rfl,
      show (eraseInnerCorner inner c hc).rowLen c.1 = c.2 from by simp [hrow],
      Nat.sub_self, List.range'_zero, List.map_nil, List.nil_append, ← hrow]
    exact skewRow_map_val_eq S c.1 _ fun j _ _ hj => hval j hj
  · rw [holeSkewRow_eq_of_row_ne H (Ne.symm hci),
      show (eraseInnerCorner inner c hc).rowLen r = inner.rowLen r from by simp [hci]]
    exact skewRow_map_val_eq S r _ fun j _ _ hj => hval j hj

private theorem holeReadingWord_finishHole {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) (hc : IsOuterCorner outer H.hole) :
    (bottomUpReadingWord (finishHole H hc).2).map Fin.val = holeReadingWord H := by
  refine holeReadingWord_eq_bottomUp (finishHole H hc).2 H
    (YoungDiagram.colLen_le_of_le (eraseOuterCorner_le outer H.hole hc) 0) (fun r hr => by
      rw [holeSkewRow, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro j hj; simp only [List.mem_range'_1, decide_eq_true_eq, not_not] at hj ⊢
      have ho : (r, j) ∈ outer := YoungDiagram.mem_iff_lt_rowLen.mpr
        (by have := YoungDiagram.rowLen_le_of_le H.le r; omega)
      by_contra hne; exact absurd (YoungDiagram.lt_colLen_zero_of_mem
        ((mem_eraseOuterCorner_iff outer H.hole (r, j) hc).mpr ⟨ho, hne⟩)) (not_lt.mpr hr))
    fun r _ => by
      by_cases hhr : H.hole.1 = r
      · have ho : outer.rowLen r = H.hole.2 + 1 := hhr ▸ hc.rowLen_eq
        have ho' : (finishHole H hc).1.rowLen r = H.hole.2 := by simp [finishHole, hhr, ho]
        rw [holeSkewRow_eq_of_row_eq H hhr, ho, Nat.sub_self, List.range'_zero, List.map_nil,
          List.append_nil, ← ho']
        exact skewRow_map_val_eq (finishHole H hc).2 r _ fun j h1 h2 _ => by
          have hp := mem_hole_of_rowLen H h1 (by omega) fun he => by
            have := congrArg Prod.snd he; omega
          rw [cellVal_eq H hp, finishHole_labeling_apply H hc _ hp]
      · have ho' : (finishHole H hc).1.rowLen r = outer.rowLen r := by simp [finishHole, hhr]
        rw [holeSkewRow_eq_of_row_ne H (Ne.symm hhr), ← ho']
        exact skewRow_map_val_eq (finishHole H hc).2 r _ fun j h1 h2 _ => by
          have hp := mem_hole_of_rowLen H h1 (by omega) fun he => hhr (congrArg Prod.fst he).symm
          rw [cellVal_eq H hp, finishHole_labeling_apply H hc _ hp]

private theorem holeSkewRow_moveHoriz_eq {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) (hr : (H.hole.1, H.hole.2 + 1) ∈ outer.cells)
    (hcmp : ∀ hd : (H.hole.1 + 1, H.hole.2) ∈ outer.cells,
      H.labeling ⟨(H.hole.1, H.hole.2 + 1), right_mem_erase H hr⟩ <
      H.labeling ⟨(H.hole.1 + 1, H.hole.2), below_mem_erase H hd⟩) (k : ℕ) :
    holeSkewRow (moveHoriz H hr hcmp) k = holeSkewRow H k := by
  let H' := moveHoriz H hr hcmp
  have hne : ∀ p, p ≠ H.hole → p ≠ (H.hole.1, H.hole.2 + 1) → cellVal H' p = cellVal H p :=
    fun p h1 h2 => cellVal_moveHoleBase_ne H _ _ h1 h2
  by_cases hki : H.hole.1 = k
  · subst hki; set i := H.hole.1; set j := H.hole.2
    have h_in : inner'.rowLen i ≤ j := not_lt.mp fun h => (Finset.mem_sdiff.mp H.hole_mem).2
      ((YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr h))
    have h_out : j + 1 < outer.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp hr)
    have hm : cellVal H' (i, j) = cellVal H (i, j + 1) :=
      cellVal_moveHoleBase_hole H (i, j + 1) (right_mem_erase H hr)
    rw [holeSkewRow_eq_of_row_eq H' (show H'.hole.1 = i from rfl), holeSkewRow_eq_of_row_eq H rfl,
      show H'.hole = (i, j + 1) from rfl,
      show List.range' (inner'.rowLen i) (j + 1 - inner'.rowLen i) =
        List.range' (inner'.rowLen i) (j - inner'.rowLen i) ++ [j] by
        simpa using range'_split_at (inner'.rowLen i) j (j + 1) h_in (Nat.lt_succ_self j),
      show List.range' (j + 1) (outer.rowLen i - (j + 1)) =
        [j + 1] ++ List.range' (j + 2) (outer.rowLen i - (j + 2)) by
        simpa using range'_split_at (j + 1) (j + 1) (outer.rowLen i) le_rfl h_out,
      List.map_append, List.map_append, List.map_singleton, List.map_singleton, List.append_assoc,
      map_range'_cellVal_congr H H' i _ _ (fun c _ hc => hne _ (fun he => by
        have := congrArg Prod.snd he; omega) (fun he => by have := congrArg Prod.snd he; omega)),
      map_range'_cellVal_congr H H' i _ _ (fun c hc _ => hne _
        (fun he => by have := congrArg Prod.snd he; omega)
        (fun he => by have := congrArg Prod.snd he; omega)), hm]
  · rw [holeSkewRow_eq_of_row_ne H' (Ne.symm hki), holeSkewRow_eq_of_row_ne H (Ne.symm hki)]
    exact map_range'_cellVal_congr H H' k _ _ fun c _ _ => hne (k, c)
      (fun he => hki (congrArg Prod.fst he).symm) (fun he => hki (congrArg Prod.fst he).symm)

private theorem range'_cellVal_sortedLT {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) (r lo hi : ℕ) (hle : lo ≤ hi)
    (hmem : ∀ c, lo ≤ c → c < hi → (r, c) ∈ (outer.cells \ inner'.cells).erase H.hole) :
    ((List.range' lo (hi - lo)).map fun c => cellVal H (r, c)).SortedLT := by
  rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]; intro a b ha hb hab
  simp only [List.length_map, List.length_range', List.getElem_map, List.getElem_range',
    Nat.one_mul] at ha hb ⊢
  rw [cellVal_eq H (hmem _ (by omega) (by omega)), cellVal_eq H (hmem _ (by omega) (by omega))]
  exact H.row_strict _ _ rfl (by dsimp only; omega)

private theorem holeReadingWord_split_row {inner' outer : YoungDiagram}
    (H H' : HoleTableau inner' outer) (i : ℕ) (hi : i + 2 ≤ outer.colLen 0)
    (hother : ∀ r, r ≠ i → r ≠ i + 1 → holeSkewRow H' r = holeSkewRow H r)
    (h2 : KnuthEquiv (holeSkewRow H' (i + 1) ++ holeSkewRow H' i)
      (holeSkewRow H (i + 1) ++ holeSkewRow H i)) :
    KnuthEquiv (holeReadingWord H') (holeReadingWord H) := by
  have hrange : List.range (outer.colLen 0) =
      List.range i ++ [i, i + 1] ++ List.range' (i + 2) (outer.colLen 0 - (i + 2)) := by
    rw [List.range_eq_range', ← Nat.sub_zero (outer.colLen 0),
      range'_split_at 0 i (outer.colLen 0) (Nat.zero_le _) (by omega), Nat.sub_zero,
      show outer.colLen 0 - (i + 1) = 1 + (outer.colLen 0 - (i + 2)) by omega,
      ← List.range'_append_1, List.range'_succ, List.range'_zero, List.range_eq_range']
    simp [List.append_assoc]
  have hmap : ∀ s : List ℕ, (∀ r ∈ s, r ≠ i ∧ r ≠ i + 1) →
      (s.map (holeSkewRow H')).reverse.flatten = (s.map (holeSkewRow H)).reverse.flatten :=
    fun s hs => by congr 2; exact List.map_congr_left fun r hr => hother r (hs r hr).1 (hs r hr).2
  rw [holeReadingWord, holeReadingWord, hrange]
  simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]
  rw [hmap (List.range i) (fun r hr => by have := List.mem_range.mp hr; omega),
    hmap (List.range' (i + 2) _) (fun r hr => by have := (List.mem_range'_1.mp hr).1; omega)]
  refine KnuthEquiv.append_left _ ?_
  rw [← List.append_assoc (holeSkewRow H' (i + 1)), ← List.append_assoc (holeSkewRow H (i + 1))]
  exact KnuthEquiv.append_right h2 _

private theorem holeReadingWord_moveVert_knuthEquiv {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) (hd : (H.hole.1 + 1, H.hole.2) ∈ outer.cells)
    (hcmp : ∀ hr : (H.hole.1, H.hole.2 + 1) ∈ outer.cells,
      H.labeling ⟨(H.hole.1 + 1, H.hole.2), below_mem_erase H hd⟩ <
      H.labeling ⟨(H.hole.1, H.hole.2 + 1), right_mem_erase H hr⟩) :
    KnuthEquiv (holeReadingWord (moveVert H hd hcmp)) (holeReadingWord H) := by
  let H' := moveVert H hd hcmp; let i := H.hole.1; let j := H.hole.2
  have map_row : ∀ r a b, (r = i ∨ r = i + 1 → ∀ c, a ≤ c → c < a + b → c ≠ j) →
      (List.range' a b).map (fun c => cellVal H' (r, c)) =
      (List.range' a b).map (fun c => cellVal H (r, c)) := fun r a b hr =>
    map_range'_cellVal_congr H H' r a b fun c h1 h2 => cellVal_moveHoleBase_ne H _ _
      (fun he => hr (Or.inl (congrArg Prod.fst he)) c h1 h2 (congrArg Prod.snd he))
      (fun he => hr (Or.inr (congrArg Prod.fst he)) c h1 h2 (congrArg Prod.snd he))
  refine holeReadingWord_split_row H H' i
    (YoungDiagram.lt_colLen_zero_of_mem ((YoungDiagram.mem_cells _).mp hd)) (fun r h1 h2 => by
      rw [holeSkewRow_eq_of_row_ne H' h2, holeSkewRow_eq_of_row_ne H h1]
      exact map_row r _ _ (by rintro (rfl | rfl) <;> contradiction)) ?_
  let j0 := inner'.rowLen i; let j1 := inner'.rowLen (i + 1)
  have hj1_j0 : j1 ≤ j0 := inner'.rowLen_anti i (i + 1) (Nat.le_succ i)
  have hj0_j : j0 ≤ j := not_lt.mp fun h => (Finset.mem_sdiff.mp H.hole_mem).2
    ((YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr h))
  have hj_out1 : j + 1 ≤ outer.rowLen (i + 1) :=
    YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp hd)
  have hj_out0 : j + 1 ≤ outer.rowLen i :=
    hj_out1.trans (outer.rowLen_anti i (i + 1) (Nat.le_succ i))
  let P₁ := (List.range' j1 (j0 - j1)).map fun c => cellVal H (i + 1, c)
  let Q₁ := (List.range' j0 (j - j0)).map fun c => cellVal H (i + 1, c)
  let x := cellVal H (i + 1, j)
  let R₁ := (List.range' (j + 1) (outer.rowLen (i + 1) - (j + 1))).map fun c => cellVal H (i + 1, c)
  let L₀ := (List.range' j0 (j - j0)).map fun c => cellVal H (i, c)
  let R₀ := (List.range' (j + 1) (outer.rowLen i - (j + 1))).map fun c => cellVal H (i, c)
  have hsplit : List.range' j1 (j - j1) = List.range' j1 (j0 - j1) ++ List.range' j0 (j - j0) := by
    rw [show j - j1 = (j0 - j1) + (j - j0) by omega, ← List.range'_append_1, show j1 + (j0 - j1) =
      j0 by omega]
  have hrng1 : List.range' j1 (outer.rowLen (i + 1) - j1) = List.range' j1 (j0 - j1) ++
      List.range' j0 (j - j0) ++ [j] ++ List.range' (j + 1) (outer.rowLen (i + 1) - (j + 1)) := by
    rw [range'_split_at j1 j (outer.rowLen (i + 1)) (hj1_j0.trans hj0_j) hj_out1, hsplit]
  have hmem1 : ∀ c, j1 ≤ c → c < outer.rowLen (i + 1) →
      (i + 1, c) ∈ (outer.cells \ inner'.cells).erase H.hole := fun c hc1 hc2 =>
    mem_hole_of_rowLen H hc1 hc2 fun he => by have := congrArg Prod.fst he; omega
  have hmem0 : ∀ c, j0 ≤ c → c < outer.rowLen i → c ≠ j →
      (i, c) ∈ (outer.cells \ inner'.cells).erase H.hole := fun c hc1 hc2 hne =>
    mem_hole_of_rowLen H hc1 hc2 fun he => hne (congrArg Prod.snd he)
  have hLQ : List.Forall₂ (· < ·) L₀ Q₁ := by
    rw [List.forall₂_iff_get]; refine ⟨by simp [L₀, Q₁], fun k hk₁ _ => ?_⟩
    have hk : k < j - j0 := by simpa [L₀] using hk₁
    simp only [L₀, Q₁, List.get_eq_getElem, List.getElem_map, List.getElem_range', Nat.one_mul]
    exact hole_col_lt H (by omega) (by omega) rfl (by omega)
  have hrow1_lt : (P₁ ++ Q₁ ++ [x] ++ R₁).SortedLT := by
    rw [show P₁ ++ Q₁ ++ [x] ++ R₁ = (List.range' j1 (outer.rowLen (i + 1) - j1)).map
        fun c => cellVal H (i + 1, c) from by rw [hrng1]; simp [P₁, Q₁, x, R₁, List.map_append]]
    exact range'_cellVal_sortedLT H (i + 1) j1 _ (by omega) hmem1
  have hxR0_lt : (x :: R₀).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_cons]; refine ⟨fun y hy => ?_, ?_⟩
    · simp only [R₀, List.mem_map, List.mem_range'_1] at hy; obtain ⟨c, hc, rfl⟩ := hy
      have hr_out : (i, j + 1) ∈ outer.cells :=
        (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
      dsimp only [x]
      rw [cellVal_eq H (hmem1 j (by omega) (by omega)),
        cellVal_eq H (hmem0 c (by omega) (by omega) (by omega))]
      refine lt_of_lt_of_le (hcmp hr_out) ?_
      rcases eq_or_lt_of_le hc.1 with rfl | hlt
      exacts [le_rfl, (H.row_strict ⟨(i, j + 1), right_mem_erase H hr_out⟩
        ⟨(i, c), hmem0 c (by omega) (by omega) (by omega)⟩ rfl hlt).le]
    · exact List.sortedLT_iff_pairwise.mp
        (range'_cellVal_sortedLT H i (j + 1) _ hj_out0 fun c h1 h2 =>
          hmem0 c (by omega) h2 (by omega))
  have hRR : R₁.length ≤ R₀.length := by
    simp only [R₁, R₀, List.length_map, List.length_range']
    have := outer.rowLen_anti i (i + 1) (Nat.le_succ i); omega
  have hcolR : ∀ m (hm : m < R₁.length), R₀[m]'(hm.trans_le hRR) < R₁[m]'hm := fun m hm => by
    have hm' : m < outer.rowLen (i + 1) - (j + 1) := by simpa [R₁] using hm
    simp only [R₁, R₀, List.getElem_map, List.getElem_range', Nat.one_mul]
    exact hole_col_lt H (by omega) (by omega) rfl (by omega)
  have hm : [cellVal H' (i, j)] = [x] :=
    congrArg (fun z => [z]) (cellVal_moveHoleBase_hole H (i + 1, j) (below_mem_erase H hd))
  rw [show holeSkewRow H' (i + 1) = P₁ ++ Q₁ ++ R₁ from by
      rw [holeSkewRow_eq_of_row_eq H' (show H'.hole.1 = i + 1 from rfl),
        show H'.hole = (i + 1, j) from rfl, hsplit, List.map_append]; dsimp only
      rw [map_row (i + 1) j1 (j0 - j1) (by omega), map_row (i + 1) j0 (j - j0) (by omega),
        map_row (i + 1) (j + 1) _ (by omega)],
    show holeSkewRow H' i = L₀ ++ [x] ++ R₀ from by
      rw [holeSkewRow_eq_of_row_ne H' (Nat.ne_of_lt (Nat.lt_succ_self i)),
        range'_split_at j0 j (outer.rowLen i) hj0_j hj_out0]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [map_row i j0 (j - j0) (by omega), map_row i (j + 1) _ (by omega), hm],
    show holeSkewRow H (i + 1) = P₁ ++ Q₁ ++ [x] ++ R₁ from by
      rw [holeSkewRow_eq_of_row_ne H (show i + 1 ≠ H.hole.1 from Nat.succ_ne_self H.hole.1), hrng1]
      simp [P₁, Q₁, x, R₁, List.map_append], holeSkewRow_eq_of_row_eq H rfl]
  have hv_nodup : (P₁ ++ Q₁ ++ [x] ++ R₁ ++ L₀ ++ R₀).Nodup := by
    have hrow1_eq : P₁ ++ Q₁ ++ [x] ++ R₁ =
        (List.range' j1 (outer.rowLen (i + 1) - j1)).map fun c => cellVal H (i + 1, c) := by
      rw [hrng1]; simp [P₁, Q₁, x, R₁, List.map_append]
    have hL0_nodup : L₀.Nodup := (range'_cellVal_sortedLT H i j0 j hj0_j fun c h1 h2 =>
      hmem0 c h1 (by omega) (by omega)).nodup
    have hR0_nodup : R₀.Nodup := (List.sortedLT_cons.mp hxR0_lt).2.nodup
    have hL0R0_disj : L₀.Disjoint R₀ := by
      intro z hz1 hz2
      simp only [L₀, R₀, List.mem_map, List.mem_range'_1] at hz1 hz2
      obtain ⟨c₁, hc₁, rfl⟩ := hz1; obtain ⟨c₂, hc₂, heq⟩ := hz2
      rw [cellVal_eq H (hmem0 c₁ hc₁.1 (by omega) (by omega)),
        cellVal_eq H (hmem0 c₂ (by omega) (by omega) (by omega))] at heq
      have hcell := congrArg (fun p : ↥((outer.cells \ inner'.cells).erase H.hole) => p.1.2)
        (H.labeling.injective (Fin.ext heq))
      dsimp only at hcell; omega
    have h01_disj : (P₁ ++ Q₁ ++ [x] ++ R₁).Disjoint (L₀ ++ R₀) := by
      intro z hz1 hz2; rw [hrow1_eq, List.mem_map] at hz1
      obtain ⟨c₁, hc₁, rfl⟩ := hz1; rw [List.mem_range'_1] at hc₁
      rw [cellVal_eq H (hmem1 c₁ hc₁.1 (by omega))] at hz2
      rcases List.mem_append.mp hz2 with hz2 | hz2 <;>
        simp only [L₀, R₀, List.mem_map, List.mem_range'_1] at hz2 <;>
        obtain ⟨c₂, hc₂, heq⟩ := hz2 <;>
        rw [cellVal_eq H (hmem0 c₂ (by omega) (by omega) (by omega))] at heq <;>
        have hrow := congrArg (fun p : ↥((outer.cells \ inner'.cells).erase H.hole) => p.1.1)
          (H.labeling.injective (Fin.ext heq)) <;>
        dsimp only at hrow <;> omega
    have hL0R0_nodup : (L₀ ++ R₀).Nodup :=
      List.nodup_append.mpr ⟨hL0_nodup, hR0_nodup, List.disjoint_iff_ne.mp hL0R0_disj⟩
    simpa [List.append_assoc] using
      List.nodup_append.mpr ⟨hrow1_lt.nodup, hL0R0_nodup, List.disjoint_iff_ne.mp h01_disj⟩
  have hu_nodup : (P₁ ++ Q₁ ++ R₁ ++ L₀ ++ [x] ++ R₀).Nodup :=
    (two_row_vertical_slide_perm P₁ Q₁ R₁ L₀ R₀ x).nodup_iff.mpr hv_nodup
  simpa [List.append_assoc] using
    two_row_vertical_slide_knuthEquiv P₁ Q₁ R₁ L₀ R₀ x hu_nodup hLQ hrow1_lt hxR0_lt hRR hcolR

private theorem holeReadingWord_slideLoop_knuthEquiv {inner' outer : YoungDiagram}
    (H : HoleTableau inner' outer) :
    KnuthEquiv ((bottomUpReadingWord (slideLoop H).2).map Fin.val) (holeReadingWord H) := by
  fun_induction slideLoop H with
  | case1 H h =>
    rw [holeReadingWord_finishHole H (isOuterCorner_of_slideStep?_eq_none h)]
  | case2 H H' h _ ih =>
    refine ih.trans (slideStep?_eq_some_cases
      (P := fun X => KnuthEquiv (holeReadingWord X) (holeReadingWord H)) h
      (fun hr hcmp => ?_) (fun hd hcmp => holeReadingWord_moveVert_knuthEquiv H hd hcmp))
    rw [show holeReadingWord (moveHoriz H hr hcmp) = holeReadingWord H from by
      simp only [holeReadingWord]; congr 2
      exact List.map_congr_left fun k _ => holeSkewRow_moveHoriz_eq H hr hcmp k]

/-- An inward jeu de taquin slide preserves the Knuth equivalence class of the numeric bottom-up
reading word. -/
theorem jdtSlide_knuthEquiv {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner c) :
    KnuthEquiv ((bottomUpReadingWord (jdtSlide S c hc).2).map Fin.val)
      ((bottomUpReadingWord S).map Fin.val) := by
  rw [jdtSlide, ← holeReadingWord_startHole S c hc]
  exact holeReadingWord_slideLoop_knuthEquiv (startHole S c hc)

end KnuthInvariance

/-! ### Prefix Restrictions and Compatibility with Jeu de Taquin -/

section PrefixRestriction

/-- `S_M` is the prefix restriction of `S` to entries strictly below `M` if `outerM ≤ outer`,
a skew cell of `S` belongs to `outerM` exactly when its entry in `S` is strictly less than `M`,
and `S_M` agrees with `S` on all skew cells of `outerM / inner`. -/
def IsPrefixRestriction {inner outerM outer : YoungDiagram} (M : ℕ)
    (S_M : SkewStandardYoungTableau inner outerM)
    (S : SkewStandardYoungTableau inner outer) : Prop :=
  outerM ≤ outer ∧
    (∀ c : ↥(outer.cells \ inner.cells), c.1 ∈ outerM.cells ↔ (S c).val < M) ∧
    (∀ (cM : ↥(outerM.cells \ inner.cells)) (c : ↥(outer.cells \ inner.cells)),
      cM.1 = c.1 → (S_M cM).val = (S c).val)

/-- Defining characterization of `Young.IsPrefixRestriction`. -/
theorem isPrefixRestriction_def {inner outerM outer : YoungDiagram} (M : ℕ)
    (S_M : SkewStandardYoungTableau inner outerM) (S : SkewStandardYoungTableau inner outer) :
    IsPrefixRestriction M S_M S ↔ outerM ≤ outer ∧
      (∀ c : ↥(outer.cells \ inner.cells), c.1 ∈ outerM.cells ↔ (S c).val < M) ∧
      (∀ (cM : ↥(outerM.cells \ inner.cells)) (c : ↥(outer.cells \ inner.cells)),
        cM.1 = c.1 → (S_M cM).val = (S c).val) := by rfl

/-- Containment of outer diagrams in `Young.IsPrefixRestriction`. -/
theorem IsPrefixRestriction.outer_le {inner outerM outer : YoungDiagram} {M : ℕ}
    {S_M : SkewStandardYoungTableau inner outerM} {S : SkewStandardYoungTableau inner outer}
    (h : IsPrefixRestriction M S_M S) : outerM ≤ outer := h.1

/-- Membership in `outerM` characterizes skew cells of `S` with label strictly below `M`. -/
theorem IsPrefixRestriction.mem_outer_iff {inner outerM outer : YoungDiagram} {M : ℕ}
    {S_M : SkewStandardYoungTableau inner outerM} {S : SkewStandardYoungTableau inner outer}
    (h : IsPrefixRestriction M S_M S) (c : ↥(outer.cells \ inner.cells)) :
    c.1 ∈ outerM.cells ↔ (S c).val < M := h.2.1 c

/-- `S_M` agrees numerically with `S` on shared skew cells. -/
theorem IsPrefixRestriction.apply_val_eq {inner outerM outer : YoungDiagram} {M : ℕ}
    {S_M : SkewStandardYoungTableau inner outerM} {S : SkewStandardYoungTableau inner outer}
    (h : IsPrefixRestriction M S_M S) (cM : ↥(outerM.cells \ inner.cells))
    (c : ↥(outer.cells \ inner.cells)) (hce : cM.1 = c.1) : (S_M cM).val = (S c).val :=
  h.2.2 cM c hce

private def HolePrefix {inner' outerM outer : YoungDiagram} (M : ℕ)
    (HM : HoleTableau inner' outerM) (H : HoleTableau inner' outer) : Prop :=
  outerM ≤ outer ∧ HM.hole = H.hole ∧
    (∀ c : ↥((outer.cells \ inner'.cells).erase H.hole),
      c.1 ∈ outerM.cells ↔ (H.labeling c).val < M) ∧
    (∀ (cM : ↥((outerM.cells \ inner'.cells).erase HM.hole))
       (c : ↥((outer.cells \ inner'.cells).erase H.hole)),
      cM.1 = c.1 → (HM.labeling cM).val = (H.labeling c).val)

private def HoleSuffix {inner' outerM' outer : YoungDiagram} (M : ℕ)
    (S_M' : SkewStandardYoungTableau inner' outerM') (H : HoleTableau inner' outer) : Prop :=
  outerM' ≤ outer ∧ H.hole ∉ outerM'.cells ∧
    (∀ c : ↥((outer.cells \ inner'.cells).erase H.hole),
      c.1 ∈ outerM'.cells ↔ (H.labeling c).val < M) ∧
    (∀ (cM : ↥(outerM'.cells \ inner'.cells))
       (c : ↥((outer.cells \ inner'.cells).erase H.hole)),
      cM.1 = c.1 → (S_M' cM).val = (H.labeling c).val)

private theorem holePrefix_startHole {inner outerM outer : YoungDiagram} {M : ℕ}
    {S_M : SkewStandardYoungTableau inner outerM} {S : SkewStandardYoungTableau inner outer}
    (h : IsPrefixRestriction M S_M S) (c : ℕ × ℕ) (hc : IsInnerCorner inner c) :
    HolePrefix M (startHole S_M c hc) (startHole S c hc) := by
  refine ⟨h.outer_le, rfl, fun x => ?_, fun xM x hx => ?_⟩
  · have hx' : x.1 ∈ outer.cells \ inner.cells :=
      (mem_sdiff_eraseInnerCorner_erase inner outer c hc) ▸ x.2
    rw [startHole_labeling_apply S c hc x hx']; exact h.mem_outer_iff ⟨x.1, hx'⟩
  · have hxM' : xM.1 ∈ outerM.cells \ inner.cells :=
      (mem_sdiff_eraseInnerCorner_erase inner outerM c hc) ▸ xM.2
    have hx' : x.1 ∈ outer.cells \ inner.cells :=
      (mem_sdiff_eraseInnerCorner_erase inner outer c hc) ▸ x.2
    rw [startHole_labeling_apply S_M c hc xM hxM', startHole_labeling_apply S c hc x hx']
    exact h.apply_val_eq ⟨xM.1, hxM'⟩ ⟨x.1, hx'⟩ hx

private theorem holeSuffix_of_finishHole {inner' outerM outer : YoungDiagram} {M : ℕ}
    {HM : HoleTableau inner' outerM} {H : HoleTableau inner' outer}
    (hp : HolePrefix M HM H) (hnone : slideStep? HM = none) :
    HoleSuffix M (finishHole HM (isOuterCorner_of_slideStep?_eq_none hnone)).2 H := by
  rcases hp with ⟨hle, hh, hm, heq⟩; have hco := isOuterCorner_of_slideStep?_eq_none hnone
  refine ⟨(eraseOuterCorner_le outerM HM.hole hco).trans hle,
    by rw [← hh]; simp [finishHole, cells_eraseOuterCorner], fun x => ?_, fun xM x hx => ?_⟩
  · have hiff := mem_eraseOuterCorner_iff outerM HM.hole x.1 hco
    rw [← YoungDiagram.mem_cells] at hiff; dsimp only [finishHole]
    rw [hiff, and_iff_left fun h => (Finset.mem_erase.mp x.2).1 (h.trans hh)]; exact hm x
  · have hxM' := mem_finishHole_erase HM hco xM.2
    rw [finishHole_labeling_apply HM hco xM hxM']; exact heq ⟨xM.1, hxM'⟩ x hx

private theorem holeSuffix_move_step {inner' outerM' outer : YoungDiagram} {M : ℕ}
    {S_M' : SkewStandardYoungTableau inner' outerM'} {H : HoleTableau inner' outer}
    (hs : HoleSuffix M S_M' H) (u : ℕ × ℕ) (hu : u ∈ (outer.cells \ inner'.cells).erase H.hole)
    (hle1 : H.hole.1 ≤ u.1) (hle2 : H.hole.2 ≤ u.2) {hrow hcol} :
    HoleSuffix M S_M' (moveHoleBase H u hu hrow hcol) := by
  rcases hs with ⟨hle, hnot, hm, heq⟩
  have hu_not : u ∉ outerM'.cells := fun hin => hnot ((YoungDiagram.mem_cells _).mpr
    (outerM'.up_left_mem hle1 hle2 ((YoungDiagram.mem_cells _).mp hin)))
  refine ⟨hle, hu_not, fun x => ?_, fun xM x hx => ?_⟩
  · by_cases xh : x.1 = H.hole
    · rw [congrArg Fin.val (moveHoleBase_labeling_hole H u hu x xh)]
      exact ⟨fun hxM => absurd (xh ▸ hxM) hnot, fun hlt => absurd ((hm ⟨u, hu⟩).mpr hlt) hu_not⟩
    · rw [congrArg Fin.val (moveHoleBase_labeling_ne H u hu x xh)]
      exact hm ⟨x.1, Finset.mem_erase.mpr ⟨xh, (Finset.mem_erase.mp x.2).2⟩⟩
  · have hx_ne : x.1 ≠ H.hole := fun he => hnot (he ▸ hx ▸ (Finset.mem_sdiff.mp xM.2).1)
    rw [congrArg Fin.val (moveHoleBase_labeling_ne H u hu x hx_ne)]
    exact heq xM ⟨x.1, Finset.mem_erase.mpr ⟨hx_ne, (Finset.mem_erase.mp x.2).2⟩⟩ hx

private theorem slideLoop_suffix_invariant {inner' outerM' outer : YoungDiagram} {M : ℕ}
    {S_M' : SkewStandardYoungTableau inner' outerM'} {H : HoleTableau inner' outer}
    (hs : HoleSuffix M S_M' H) : IsPrefixRestriction M S_M' (slideLoop H).2 := by
  fun_induction slideLoop H with
  | case1 H h =>
    rcases hs with ⟨hle, hnot, hm, heq⟩; have hco := isOuterCorner_of_slideStep?_eq_none h
    refine ⟨fun x hx => (mem_eraseOuterCorner_iff outer H.hole x hco).mpr
      ⟨hle hx, fun he => hnot (he ▸ (YoungDiagram.mem_cells _).mpr hx)⟩, fun c => ?_,
      fun cM c hce => ?_⟩
    · have hc' := mem_finishHole_erase H hco c.2
      rw [finishHole_labeling_apply H hco c hc']; exact hm ⟨c.1, hc'⟩
    · have hc' := mem_finishHole_erase H hco c.2
      rw [finishHole_labeling_apply H hco c hc']; exact heq cM ⟨c.1, hc'⟩ hce
  | case2 H H' h _ ih =>
    exact ih (slideStep?_eq_some_cases (P := fun X => HoleSuffix M S_M' X) h
      (fun hr _ => holeSuffix_move_step hs _ (right_mem_erase H hr) le_rfl (Nat.le_succ _))
      (fun hd _ => holeSuffix_move_step hs _ (below_mem_erase H hd) (Nat.le_succ _) le_rfl))

private theorem holePrefix_move_same {inner' outerM outer : YoungDiagram} {M : ℕ}
    {HM : HoleTableau inner' outerM} {H : HoleTableau inner' outer}
    (hp : HolePrefix M HM H) (uM u : ℕ × ℕ) (hu_eq : uM = u)
    (huM : uM ∈ (outerM.cells \ inner'.cells).erase HM.hole)
    (hu : u ∈ (outer.cells \ inner'.cells).erase H.hole) {hrowM hcolM hrow hcol} :
    HolePrefix M (moveHoleBase HM uM huM hrowM hcolM) (moveHoleBase H u hu hrow hcol) := by
  subst hu_eq; rcases hp with ⟨hle, hh, hm, heq⟩
  refine ⟨hle, rfl, fun x => ?_, fun xM x hx => ?_⟩
  · by_cases xh : x.1 = H.hole
    · rw [congrArg Fin.val (moveHoleBase_labeling_hole H uM hu x xh)]
      simpa [xh, hh ▸ (Finset.mem_sdiff.mp HM.hole_mem).1] using
        (hm ⟨uM, hu⟩).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp huM).2).1
    · rw [congrArg Fin.val (moveHoleBase_labeling_ne H uM hu x xh)]
      exact hm ⟨x.1, Finset.mem_erase.mpr ⟨xh, (Finset.mem_erase.mp x.2).2⟩⟩
  · by_cases xMh : xM.1 = HM.hole
    · rw [congrArg Fin.val (moveHoleBase_labeling_hole HM uM huM xM xMh),
        congrArg Fin.val (moveHoleBase_labeling_hole H uM hu x (hx.symm.trans (xMh.trans hh)))]
      exact heq ⟨uM, huM⟩ ⟨uM, hu⟩ rfl
    · have xh : x.1 ≠ H.hole := fun h => xMh (hx.trans (h.trans hh.symm))
      rw [congrArg Fin.val (moveHoleBase_labeling_ne HM uM huM xM xMh),
        congrArg Fin.val (moveHoleBase_labeling_ne H uM hu x xh)]
      exact heq ⟨xM.1, Finset.mem_erase.mpr ⟨xMh, (Finset.mem_erase.mp xM.2).2⟩⟩
        ⟨x.1, Finset.mem_erase.mpr ⟨xh, (Finset.mem_erase.mp x.2).2⟩⟩ hx

private theorem holePrefix_slideStep? {inner' outerM outer : YoungDiagram} {M : ℕ}
    {HM : HoleTableau inner' outerM} {H : HoleTableau inner' outer}
    (hp : HolePrefix M HM H) {HM' : HoleTableau inner' outerM} (hM : slideStep? HM = some HM') :
    ∃ H' : HoleTableau inner' outer, slideStep? H = some H' ∧ HolePrefix M HM' H' := by
  have hp0 := hp; rcases hp with ⟨hle, hh, hm, heq⟩
  have hle_c := YoungDiagram.cells_subset_iff.mpr hle
  have hr_eq : (H.hole.1, H.hole.2 + 1) = (HM.hole.1, HM.hole.2 + 1) := by rw [hh]
  have hd_eq : (H.hole.1 + 1, H.hole.2) = (HM.hole.1 + 1, HM.hole.2) := by rw [hh]
  have sH (hrM : (HM.hole.1, HM.hole.2 + 1) ∈ outerM.cells) {hc}
      (hlt : ∀ hd : (H.hole.1 + 1, H.hole.2) ∈ outer.cells,
        H.labeling ⟨_, right_mem_erase H (hr_eq ▸ hle_c hrM)⟩ <
        H.labeling ⟨_, below_mem_erase H hd⟩) :
      ∃ H', slideStep? H = some H' ∧ HolePrefix M (moveHoriz HM hrM hc) H' :=
    ⟨moveHoriz H (hr_eq ▸ hle_c hrM) hlt, slideStep?_eq_horiz H _ hlt,
      holePrefix_move_same hp0 _ _ hr_eq.symm (right_mem_erase HM hrM)
        (right_mem_erase H (hr_eq ▸ hle_c hrM))⟩
  have sV (hdM : (HM.hole.1 + 1, HM.hole.2) ∈ outerM.cells) {hc}
      (hlt : ∀ hr : (H.hole.1, H.hole.2 + 1) ∈ outer.cells,
        H.labeling ⟨_, below_mem_erase H (hd_eq ▸ hle_c hdM)⟩ <
        H.labeling ⟨_, right_mem_erase H hr⟩) :
      ∃ H', slideStep? H = some H' ∧ HolePrefix M (moveVert HM hdM hc) H' :=
    ⟨moveVert H (hd_eq ▸ hle_c hdM) hlt, slideStep?_eq_vert H _ hlt,
      holePrefix_move_same hp0 _ _ hd_eq.symm (below_mem_erase HM hdM)
        (below_mem_erase H (hd_eq ▸ hle_c hdM))⟩
  dsimp only [slideStep?] at hM
  by_cases hrM : (HM.hole.1, HM.hole.2 + 1) ∈ outerM.cells <;>
    by_cases hdM : (HM.hole.1 + 1, HM.hole.2) ∈ outerM.cells
  · simp only [hrM, hdM, ↓reduceDIte] at hM
    have hre := heq ⟨_, right_mem_erase HM hrM⟩
      ⟨_, right_mem_erase H (hr_eq ▸ hle_c hrM)⟩ hr_eq.symm
    have hde := heq ⟨_, below_mem_erase HM hdM⟩
      ⟨_, below_mem_erase H (hd_eq ▸ hle_c hdM)⟩ hd_eq.symm
    by_cases hcM : HM.labeling ⟨_, right_mem_erase HM hrM⟩ <
        HM.labeling ⟨_, below_mem_erase HM hdM⟩
    · simp only [hcM, ↓reduceDIte, Option.some.injEq] at hM; rw [← hM]
      exact sH hrM fun _ => Fin.lt_def.mpr (by rw [← hre, ← hde]; exact Fin.lt_def.mp hcM)
    · simp only [hcM, ↓reduceDIte, Option.some.injEq] at hM; rw [← hM]
      have hlt_M := lt_of_le_of_ne (not_lt.mp hcM) fun he => absurd
        (congrArg (fun z : ↥((outerM.cells \ inner'.cells).erase HM.hole) => z.1.1)
          (HM.labeling.injective he)) (by simp)
      exact sV hdM fun _ => Fin.lt_def.mpr (by rw [← hre, ← hde]; exact Fin.lt_def.mp hlt_M)
  · simp only [hrM, hdM, ↓reduceDIte, Option.some.injEq] at hM; rw [← hM]
    exact sH hrM fun hd_out => Fin.lt_def.mpr
      (((hm ⟨_, right_mem_erase H (hr_eq ▸ hle_c hrM)⟩).mp
          (hr_eq ▸ hrM : (H.hole.1, H.hole.2 + 1) ∈ outerM.cells)).trans_le
        (not_lt.mp ((hm ⟨_, below_mem_erase H hd_out⟩).not.mp
          (hd_eq ▸ hdM : (H.hole.1 + 1, H.hole.2) ∉ outerM.cells))))
  · simp only [hrM, hdM, ↓reduceDIte, Option.some.injEq] at hM; rw [← hM]
    exact sV hdM fun hr_out => Fin.lt_def.mpr
      (((hm ⟨_, below_mem_erase H (hd_eq ▸ hle_c hdM)⟩).mp
          (hd_eq ▸ hdM : (H.hole.1 + 1, H.hole.2) ∈ outerM.cells)).trans_le
        (not_lt.mp ((hm ⟨_, right_mem_erase H hr_out⟩).not.mp
          (hr_eq ▸ hrM : (H.hole.1, H.hole.2 + 1) ∉ outerM.cells))))
  · simp [hrM, hdM] at hM

private theorem slideLoop_prefix_invariant {inner' outerM outer : YoungDiagram} {M : ℕ}
    {HM : HoleTableau inner' outerM} {H : HoleTableau inner' outer} (hp : HolePrefix M HM H) :
    IsPrefixRestriction M (slideLoop HM).2 (slideLoop H).2 := by
  fun_induction slideLoop HM generalizing H with
  | case1 HM hnone => exact slideLoop_suffix_invariant (holeSuffix_of_finishHole hp hnone)
  | case2 HM HM' hM _ ih =>
    obtain ⟨H', _, hp'⟩ := holePrefix_slideStep? hp hM
    rw [show slideLoop H = slideLoop H' from by fun_cases slideLoop H <;> simp_all]; exact ih hp'

/-- Jeu de taquin slides commute with restricting a skew standard Young tableau to entries
strictly smaller than `M`. -/
theorem jdtSlide_restrictLt {inner outerM outer : YoungDiagram} {M : ℕ}
    {S_M : SkewStandardYoungTableau inner outerM} {S : SkewStandardYoungTableau inner outer}
    (h : IsPrefixRestriction M S_M S) {c : ℕ × ℕ} (hc : IsInnerCorner inner c) :
    IsPrefixRestriction M (jdtSlide S_M c hc).2 (jdtSlide S c hc).2 :=
  slideLoop_prefix_invariant (holePrefix_startHole h c hc)

end PrefixRestriction

end Young
