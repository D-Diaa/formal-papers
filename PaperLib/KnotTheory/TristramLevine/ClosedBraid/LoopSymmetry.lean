module

public import PaperLib.KnotTheory.BraidWord.StrandPerm
public import PaperLib.KnotTheory.JonesPolynomial.ConnectedSum
public import TauCeti.KnotTheory.BraidWord.SeifertMatrix.ConnectedSum

/-!
# Word-Level Seifert Loop Equivalences and Matrix Symmetries

This module establishes word-level bijections on Seifert loops and exact Seifert matrix identities
for Artin braid words under strand inclusion (`BraidWord.strandIncl`), disjoint union
(`BraidWord.disjointUnion`), reversed strand flip (`BraidWord.flip w.reverse`), and reversed
mirror reflection (`BraidWord.mirror w.reverse`).

## Main declarations

* `TauCeti.BraidWord.isSeifertLoop_strandIncl_iff`,
  `TauCeti.BraidWord.seifertLoopsStrandInclEquiv`: invariance of Seifert loops under `strandIncl`.
* `TauCeti.BraidWord.seifertLoopsDisjointUnionEquiv`,
  `TauCeti.BraidWord.submatrix_seifertMatrix_disjointUnion`: loop-basis bijection and block-diagonal
  Seifert matrix identity for `w₁.disjointUnion w₂`.
* `TauCeti.BraidWord.isSeifertLoop_flip_reverse_iff`,
  `TauCeti.BraidWord.seifertLoopsReverseFlipEquiv`,
  `TauCeti.BraidWord.submatrix_seifertMatrix_reverse_flip`: loop-basis bijection and transpose
  identity `V(flip w.reverse) ≅ V(w)ᵀ`.
* `TauCeti.BraidWord.isSeifertLoop_mirror_reverse_iff`,
  `TauCeti.BraidWord.seifertLoopsReverseMirrorEquiv`,
  `TauCeti.BraidWord.submatrix_seifertMatrix_reverse_mirror`: loop-basis bijection and negation
  identity `V(mirror w.reverse) ≅ -V(w)`.
-/

@[expose] public section

open scoped Matrix
namespace TauCeti

namespace BraidWord

private lemma levelAt_strandIncl_eq {n : ℕ} (w : BraidWord (n + 1)) (k : ℕ) :
    w.strandIncl.levelAt k = w.levelAt k := by
  simp [levelAt_def, strandIncl_def, Function.comp_def]

private lemma signAt_strandIncl_eq {n : ℕ} (w : BraidWord (n + 1)) (k : ℕ) :
    w.strandIncl.signAt k = w.signAt k := by
  simp [signAt_def, strandIncl_def, Function.comp_def]

/-- Loop predicate invariance under `strandIncl`. -/
@[simp] theorem isSeifertLoop_strandIncl_iff {n : ℕ} (w : BraidWord (n + 1)) (p : ℕ × ℕ) :
    w.strandIncl.IsSeifertLoop p ↔ w.IsSeifertLoop p := by
  simp [isSeifertLoop_iff, length_strandIncl, levelAt_strandIncl_eq]

/-- Basis loops of `w.strandIncl` are identical to those of `w`. -/
def seifertLoopsStrandInclEquiv {n : ℕ} (w : BraidWord (n + 1)) :
    w.seifertLoops ≃ w.strandIncl.seifertLoops where
  toFun a := ⟨a.1, (mem_seifertLoops _).2 ((isSeifertLoop_strandIncl_iff w a.1).2
    ((mem_seifertLoops _).1 a.2))⟩
  invFun a := ⟨a.1, (mem_seifertLoops _).2 ((isSeifertLoop_strandIncl_iff w a.1).1
    ((mem_seifertLoops _).1 a.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `seifertLoopsStrandInclEquiv w` acts as the identity on underlying loop index pairs. -/
@[simp] theorem seifertLoopsStrandInclEquiv_apply {n : ℕ} (w : BraidWord (n + 1))
    (a : w.seifertLoops) : (seifertLoopsStrandInclEquiv w a : ℕ × ℕ) = a := rfl

private lemma submatrix_seifertMatrix_strandIncl {n : ℕ} (w : BraidWord (n + 1)) :
    w.strandIncl.seifertMatrix.submatrix (seifertLoopsStrandInclEquiv w)
      (seifertLoopsStrandInclEquiv w) = w.seifertMatrix := by
  ext a b
  have heq : (seifertLoopsStrandInclEquiv w a = seifertLoopsStrandInclEquiv w b) ↔ a = b :=
    (seifertLoopsStrandInclEquiv w).injective.eq_iff
  simp only [Matrix.submatrix_apply, seifertMatrix_apply, heq, seifertLoopsStrandInclEquiv_apply,
    levelAt_strandIncl_eq, signAt_strandIncl_eq]
  congr!

/-- **Basis loops of a disjoint union of braid words.** -/
def seifertLoopsDisjointUnionEquiv {n m : ℕ} (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1)) :
    w₁.seifertLoops ⊕ w₂.seifertLoops ≃ (w₁.disjointUnion w₂).seifertLoops :=
  ((Equiv.sumCongr (seifertLoopsStrandInclEquiv w₁) (Equiv.refl _)).trans
    (seifertLoopsConnectedSumEquiv w₁.strandIncl w₂)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [disjointUnion_def])

/-- On left-summand loops, `seifertLoopsDisjointUnionEquiv w₁ w₂` preserves the index pair. -/
@[simp] theorem seifertLoopsDisjointUnionEquiv_inl {n m : ℕ} (w₁ : BraidWord (n + 1))
    (w₂ : BraidWord (m + 1)) (a : w₁.seifertLoops) :
    (seifertLoopsDisjointUnionEquiv w₁ w₂ (.inl a) : ℕ × ℕ) = a := by
  simp [seifertLoopsDisjointUnionEquiv]

/-- On right-summand loops, `seifertLoopsDisjointUnionEquiv w₁ w₂` shifts both indices by
`w₁.length`. -/
@[simp] theorem seifertLoopsDisjointUnionEquiv_inr {n m : ℕ} (w₁ : BraidWord (n + 1))
    (w₂ : BraidWord (m + 1)) (b : w₂.seifertLoops) :
    (seifertLoopsDisjointUnionEquiv w₁ w₂ (.inr b) : ℕ × ℕ) =
      (w₁.length + b.1.1, w₁.length + b.1.2) := by
  simp [seifertLoopsDisjointUnionEquiv, length_strandIncl]

private lemma seifertMatrix_congr_word {s : ℕ} {u v : BraidWord s} (h : u = v)
    (a b : u.seifertLoops) :
    v.seifertMatrix ((Equiv.subtypeEquivRight fun _ ↦ by rw [h]) a)
      ((Equiv.subtypeEquivRight fun _ ↦ by rw [h]) b) = u.seifertMatrix a b := by
  subst h; rfl

/-- **The Seifert matrix of a disjoint union of braid words is block diagonal.** -/
theorem submatrix_seifertMatrix_disjointUnion {n m : ℕ} (w₁ : BraidWord (n + 1))
    (w₂ : BraidWord (m + 1)) :
    (w₁.disjointUnion w₂).seifertMatrix.submatrix (seifertLoopsDisjointUnionEquiv w₁ w₂)
      (seifertLoopsDisjointUnionEquiv w₁ w₂) =
      Matrix.fromBlocks w₁.seifertMatrix 0 0 w₂.seifertMatrix := by
  ext (a | a) (b | b)
  · simp only [seifertLoopsDisjointUnionEquiv, Equiv.trans_apply, Matrix.submatrix_apply,
      seifertMatrix_congr_word (disjointUnion_def w₁ w₂).symm, Equiv.sumCongr_apply,
      Sum.map_inl, Matrix.fromBlocks_apply₁₁]
    exact (congrFun (congrFun (submatrix_seifertMatrix_connectedSum w₁.strandIncl w₂)
      (.inl (seifertLoopsStrandInclEquiv w₁ a)))
      (.inl (seifertLoopsStrandInclEquiv w₁ b))).trans
      (congrFun (congrFun (submatrix_seifertMatrix_strandIncl w₁) a) b)
  · simp only [seifertLoopsDisjointUnionEquiv, Equiv.trans_apply, Matrix.submatrix_apply,
      seifertMatrix_congr_word (disjointUnion_def w₁ w₂).symm, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, Equiv.refl_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact congrFun (congrFun (submatrix_seifertMatrix_connectedSum w₁.strandIncl w₂)
      (.inl (seifertLoopsStrandInclEquiv w₁ a))) (.inr b)
  · simp only [seifertLoopsDisjointUnionEquiv, Equiv.trans_apply, Matrix.submatrix_apply,
      seifertMatrix_congr_word (disjointUnion_def w₁ w₂).symm, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, Equiv.refl_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact congrFun (congrFun (submatrix_seifertMatrix_connectedSum w₁.strandIncl w₂)
      (.inr a)) (.inl (seifertLoopsStrandInclEquiv w₁ b))
  · simp only [seifertLoopsDisjointUnionEquiv, Equiv.trans_apply, Matrix.submatrix_apply,
      seifertMatrix_congr_word (disjointUnion_def w₁ w₂).symm, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.refl_apply, Matrix.fromBlocks_apply₂₂]
    exact congrFun (congrFun (submatrix_seifertMatrix_connectedSum w₁.strandIncl w₂)
      (.inr a)) (.inr b)

private lemma length_flip_reverse {n : ℕ} (w : BraidWord (n + 1)) :
    List.length (α := Fin (n + 1 - 1) × ℤˣ) (flip w.reverse) = w.length := by
  rw [length_flip, List.length_reverse]

private lemma getElem?_flip_reverse {n : ℕ} (w : BraidWord (n + 1)) {k : ℕ} (hk : k < w.length) :
    (flip w.reverse)[k]? = some (w[w.length - 1 - k].1.rev, w[w.length - 1 - k].2) := by
  have hk2 : k < w.reverse.length := by simpa using hk
  rw [flip_def, List.getElem?_map, List.getElem?_eq_getElem hk2,
    List.getElem_reverse hk2]; rfl

private lemma levelAt_flip_reverse_of_lt {n : ℕ} (w : BraidWord (n + 1)) {k m : ℕ}
    (hk : k < w.length) (hm : w.length - 1 - k = m) (hm_lt : m < w.length) :
    (flip w.reverse).levelAt k = some (n - 1 - (w[m].1 : ℕ)) := by
  subst hm; rw [levelAt_def, getElem?_flip_reverse w hk]
  simp only [Option.map_some, Option.some_inj, Fin.val_rev]; omega

private lemma signAt_flip_reverse_of_lt {n : ℕ} (w : BraidWord (n + 1)) {k m : ℕ}
    (hk : k < w.length) (hm : w.length - 1 - k = m) :
    (flip w.reverse).signAt k = w.signAt m := by
  subst hm; rw [signAt_def, getElem?_flip_reverse w hk, w.signAt_of_lt (by omega)]; rfl

private lemma levelAt_flip_reverse_eq_iff {n : ℕ} (w : BraidWord (n + 1)) {j k : ℕ}
    (hj : j < w.length) (hk : k < w.length) :
    (flip w.reverse).levelAt j = (flip w.reverse).levelAt k ↔
      w.levelAt (w.length - 1 - j) = w.levelAt (w.length - 1 - k) := by
  rw [levelAt_flip_reverse_of_lt w hj rfl (by omega),
    levelAt_flip_reverse_of_lt w hk rfl (by omega),
    w.levelAt_of_lt (by omega), w.levelAt_of_lt (by omega), Option.some_inj, Option.some_inj]
  have := w[w.length - 1 - j].1.isLt; have := w[w.length - 1 - k].1.isLt; omega

/-- Loop predicate correspondence under reversed strand flip. -/
theorem isSeifertLoop_flip_reverse_iff {n : ℕ} (w : BraidWord (n + 1)) {p : ℕ × ℕ}
    (hp2 : p.2 < w.length) (hp12 : p.1 < p.2) :
    (flip w.reverse).IsSeifertLoop (w.length - 1 - p.2, w.length - 1 - p.1) ↔
      w.IsSeifertLoop p := by
  rw [isSeifertLoop_iff, isSeifertLoop_iff, length_flip_reverse]
  dsimp only
  have h1 : w.length - 1 - p.2 < w.length - 1 - p.1 := by omega
  have h2 : w.length - 1 - p.1 < w.length := by omega
  have hsub1 : w.length - 1 - (w.length - 1 - p.1) = p.1 := by omega
  have hsub2 : w.length - 1 - (w.length - 1 - p.2) = p.2 := by omega
  rw [levelAt_flip_reverse_eq_iff w h2 (by omega), hsub1, hsub2, eq_comm (a := w.levelAt p.1)]
  refine ⟨fun ⟨_, _, hl, hb⟩ ↦ ⟨hp12, hp2, hl, fun k hk2 hk1 ↦ ?_⟩,
    fun ⟨_, _, hl, hb⟩ ↦ ⟨h1, h2, hl, fun k hk2 hk1 ↦ ?_⟩⟩
  · have h := hb (w.length - 1 - k) (by omega) (by omega)
    rwa [ne_eq, levelAt_flip_reverse_eq_iff w (by omega) (by omega),
      show w.length - 1 - (w.length - 1 - k) = k by omega, hsub2, hl] at h
  · rw [ne_eq, levelAt_flip_reverse_eq_iff w (hk2.trans h2) (by omega), hsub2, hl]
    exact hb (w.length - 1 - k) (by omega) (by omega)

/-- **Loop bijection for reversed-and-flipped braid words.** -/
def seifertLoopsReverseFlipEquiv {n : ℕ} (w : BraidWord (n + 1)) :
    w.seifertLoops ≃ (flip w.reverse).seifertLoops where
  toFun a := ⟨(w.length - 1 - a.1.2, w.length - 1 - a.1.1), (mem_seifertLoops _).2 <|
    (isSeifertLoop_flip_reverse_iff w ((mem_seifertLoops _).1 a.2).snd_lt_length
      ((mem_seifertLoops _).1 a.2).fst_lt_snd).2 ((mem_seifertLoops _).1 a.2)⟩
  invFun a := ⟨(w.length - 1 - a.1.2, w.length - 1 - a.1.1), (mem_seifertLoops _).2 <| by
    have ha := (mem_seifertLoops _).1 a.2
    have ha2 : a.1.2 < w.length := length_flip_reverse w ▸ ha.snd_lt_length
    have ha12 : a.1.1 < a.1.2 := ha.fst_lt_snd
    have heq : (w.length - 1 - (w.length - 1 - a.1.1), w.length - 1 - (w.length - 1 - a.1.2)) =
        a.1 := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    exact (isSeifertLoop_flip_reverse_iff w (p := (w.length - 1 - a.1.2, w.length - 1 - a.1.1))
      (by dsimp only; omega) (by dsimp only; omega)).1 (by dsimp only at heq ⊢; rwa [heq])⟩
  left_inv a := by
    have ha := (mem_seifertLoops _).1 a.2
    have := ha.fst_lt_snd; have := ha.snd_lt_length
    ext <;> dsimp only <;> omega
  right_inv a := by
    have ha := (mem_seifertLoops _).1 a.2
    have := ha.fst_lt_snd; have : a.1.2 < w.length := length_flip_reverse w ▸ ha.snd_lt_length
    ext <;> dsimp only <;> omega

/-- `seifertLoopsReverseFlipEquiv w` maps a loop `(t₁, t₂)` to
`(w.length - 1 - t₂, w.length - 1 - t₁)`. -/
@[simp] theorem seifertLoopsReverseFlipEquiv_apply {n : ℕ} (w : BraidWord (n + 1))
    (a : w.seifertLoops) :
    (seifertLoopsReverseFlipEquiv w a : ℕ × ℕ) =
      (w.length - 1 - a.1.2, w.length - 1 - a.1.1) := rfl

/-- **Seifert matrix of a reversed-and-flipped braid word**: `V(flip w.reverse) ≅ V(w)ᵀ`. -/
theorem submatrix_seifertMatrix_reverse_flip {n : ℕ} (w : BraidWord (n + 1)) :
    (flip w.reverse).seifertMatrix.submatrix (seifertLoopsReverseFlipEquiv w)
      (seifertLoopsReverseFlipEquiv w) = w.seifertMatrixᵀ := by
  ext a b
  obtain ⟨ha12, ha2, hal, -⟩ := (isSeifertLoop_iff w).1 ((mem_seifertLoops _).1 a.2)
  obtain ⟨hb12, hb2, hbl, -⟩ := (isSeifertLoop_iff w).1 ((mem_seifertLoops _).1 b.2)
  have ha1 : a.1.1 < w.length := ha12.trans ha2
  have hb1 : b.1.1 < w.length := hb12.trans hb2
  rw [w.levelAt_of_lt ha2, w.levelAt_of_lt ha1, Option.some_inj] at hal
  rw [w.levelAt_of_lt hb2, w.levelAt_of_lt hb1, Option.some_inj] at hbl
  have heq_ab : (seifertLoopsReverseFlipEquiv w a = seifertLoopsReverseFlipEquiv w b) ↔ b = a :=
    ⟨fun h ↦ ((seifertLoopsReverseFlipEquiv w).injective h).symm, fun h ↦ h ▸ rfl⟩
  have hl_a :
      (flip w.reverse).levelAt (w.length - 1 - a.1.2) = some (n - 1 - (w[a.1.1].1 : ℕ)) := by
    rw [levelAt_flip_reverse_of_lt w (by omega)
      (show w.length - 1 - (w.length - 1 - a.1.2) = a.1.2 by omega) ha2, hal]
  have hl_b :
      (flip w.reverse).levelAt (w.length - 1 - b.1.2) = some (n - 1 - (w[b.1.1].1 : ℕ)) := by
    rw [levelAt_flip_reverse_of_lt w (by omega)
      (show w.length - 1 - (w.length - 1 - b.1.2) = b.1.2 by omega) hb2, hbl]
  have hs_a1 : (flip w.reverse).signAt (w.length - 1 - a.1.2) = w.signAt a.1.2 :=
    signAt_flip_reverse_of_lt w (by omega) (by omega)
  have hs_a2 : (flip w.reverse).signAt (w.length - 1 - a.1.1) = w.signAt a.1.1 :=
    signAt_flip_reverse_of_lt w (by omega) (by omega)
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, seifertMatrix_apply, heq_ab,
    seifertLoopsReverseFlipEquiv_apply, hl_a, hl_b, hs_a1, hs_a2, w.levelAt_of_lt ha1,
    w.levelAt_of_lt hb1]
  have hal_lt := w[a.1.1].1.isLt; have hbl_lt := w[b.1.1].1.isLt
  by_cases hba : b = a
  · subst hba; simp only [↓reduceIte]; split_ifs with hs1 hs2 hs2 <;> [rw [hs1]; omega; omega; rfl]
  · simp only [hba, ↓reduceIte, Option.map_some, Option.some_inj]
    have hlev_eq : (n - 1 - (w[a.1.1].1 : ℕ) = n - 1 - (w[b.1.1].1 : ℕ)) ↔
        (w[b.1.1].1 : ℕ) = (w[a.1.1].1 : ℕ) := by omega
    have hlev_adj : (n - 1 - (w[a.1.1].1 : ℕ) = n - 1 - (w[b.1.1].1 : ℕ) + 1) ↔
        (w[b.1.1].1 : ℕ) = (w[a.1.1].1 : ℕ) + 1 := by omega
    simp only [hlev_eq, hlev_adj]
    by_cases hl1 : (w[b.1.1].1 : ℕ) = (w[a.1.1].1 : ℕ)
    · simp only [hl1, ↓reduceIte]
      have hshare1 : (w.length - 1 - a.1.1 = w.length - 1 - b.1.2) ↔ b.1.2 = a.1.1 := by omega
      have hshare2 : (w.length - 1 - b.1.1 = w.length - 1 - a.1.2) ↔ a.1.2 = b.1.1 := by omega
      simp only [hshare1, hshare2]
      by_cases hs1 : b.1.2 = a.1.1
      · simp only [hs1, ↓reduceIte]
      · simp only [hs1, ↓reduceIte]
        by_cases hs2 : a.1.2 = b.1.1
        · simp only [hs2, ↓reduceIte]
        · simp only [hs2, ↓reduceIte]
    · simp only [hl1, ↓reduceIte]
      by_cases hl2 : (w[b.1.1].1 : ℕ) = (w[a.1.1].1 : ℕ) + 1
      · simp only [hl2, ↓reduceIte]
        have hi1 : (w.length - 1 - b.1.2 < w.length - 1 - a.1.2 ∧
            w.length - 1 - a.1.2 < w.length - 1 - b.1.1 ∧
            w.length - 1 - b.1.1 < w.length - 1 - a.1.1) ↔
            (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2) := by omega
        have hi2 : (w.length - 1 - a.1.2 < w.length - 1 - b.1.2 ∧
            w.length - 1 - b.1.2 < w.length - 1 - a.1.1 ∧
            w.length - 1 - a.1.1 < w.length - 1 - b.1.1) ↔
            (b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) := by omega
        simp only [hi1, hi2]
      · simp only [hl2, ↓reduceIte]

private lemma length_mirror_reverse {s : ℕ} (w : BraidWord s) :
    List.length (α := Fin (s - 1) × ℤˣ) (mirror w.reverse) = w.length := by
  rw [length_mirror, List.length_reverse]

private lemma getElem?_mirror_reverse {s : ℕ} (w : BraidWord s) {k : ℕ} (hk : k < w.length) :
    (mirror w.reverse)[k]? = some (w[w.length - 1 - k].1, -w[w.length - 1 - k].2) := by
  have hk2 : k < w.reverse.length := by simpa using hk
  rw [mirror_def, List.getElem?_map, List.getElem?_eq_getElem hk2,
    List.getElem_reverse hk2]; rfl

private lemma levelAt_mirror_reverse_of_lt {s : ℕ} (w : BraidWord s) {k m : ℕ}
    (hk : k < w.length) (hm : w.length - 1 - k = m) (hm_lt : m < w.length) :
    (mirror w.reverse).levelAt k = w.levelAt m := by
  subst hm; rw [levelAt_def, getElem?_mirror_reverse w hk, w.levelAt_of_lt hm_lt]; rfl

private lemma signAt_mirror_reverse_of_lt {s : ℕ} (w : BraidWord s) {k m : ℕ}
    (hk : k < w.length) (hm : w.length - 1 - k = m) :
    (mirror w.reverse).signAt k = -w.signAt m := by
  subst hm; rw [signAt_def, getElem?_mirror_reverse w hk, w.signAt_of_lt (by omega)]
  simp

/-- Loop predicate correspondence under reversed mirror reflection. -/
theorem isSeifertLoop_mirror_reverse_iff {s : ℕ} (w : BraidWord s) {p : ℕ × ℕ}
    (hp2 : p.2 < w.length) (hp12 : p.1 < p.2) :
    (mirror w.reverse).IsSeifertLoop (w.length - 1 - p.2, w.length - 1 - p.1) ↔
      w.IsSeifertLoop p := by
  rw [isSeifertLoop_iff, isSeifertLoop_iff, length_mirror_reverse]
  dsimp only
  have h1 : w.length - 1 - p.2 < w.length - 1 - p.1 := by omega
  have h2 : w.length - 1 - p.1 < w.length := by omega
  rw [levelAt_mirror_reverse_of_lt w h2 (show w.length - 1 - (w.length - 1 - p.1) = p.1 by omega)
      (by omega),
    levelAt_mirror_reverse_of_lt w (by omega)
      (show w.length - 1 - (w.length - 1 - p.2) = p.2 by omega) hp2,
    eq_comm (a := w.levelAt p.1)]
  refine ⟨fun ⟨_, _, hl, hb⟩ ↦ ⟨hp12, hp2, hl, fun k hk2 hk1 ↦ ?_⟩,
    fun ⟨_, _, hl, hb⟩ ↦ ⟨h1, h2, hl, fun k hk2 hk1 ↦ ?_⟩⟩
  · have h := hb (w.length - 1 - k) (by omega) (by omega)
    rwa [levelAt_mirror_reverse_of_lt w (by omega)
        (show w.length - 1 - (w.length - 1 - k) = k by omega) (by omega), hl] at h
  · rw [levelAt_mirror_reverse_of_lt w (hk2.trans h2) rfl (by omega), hl]
    exact hb (w.length - 1 - k) (by omega) (by omega)

/-- **Loop bijection for reversed-and-mirrored braid words.** -/
def seifertLoopsReverseMirrorEquiv {s : ℕ} (w : BraidWord s) :
    w.seifertLoops ≃ (mirror w.reverse).seifertLoops where
  toFun a := ⟨(w.length - 1 - a.1.2, w.length - 1 - a.1.1), (mem_seifertLoops _).2 <|
    (isSeifertLoop_mirror_reverse_iff w ((mem_seifertLoops _).1 a.2).snd_lt_length
      ((mem_seifertLoops _).1 a.2).fst_lt_snd).2 ((mem_seifertLoops _).1 a.2)⟩
  invFun a := ⟨(w.length - 1 - a.1.2, w.length - 1 - a.1.1), (mem_seifertLoops _).2 <| by
    have ha := (mem_seifertLoops _).1 a.2
    have ha2 : a.1.2 < w.length := length_mirror_reverse w ▸ ha.snd_lt_length
    have ha12 : a.1.1 < a.1.2 := ha.fst_lt_snd
    have heq : (w.length - 1 - (w.length - 1 - a.1.1), w.length - 1 - (w.length - 1 - a.1.2)) =
        a.1 := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    exact (isSeifertLoop_mirror_reverse_iff w (p := (w.length - 1 - a.1.2, w.length - 1 - a.1.1))
      (by dsimp only; omega) (by dsimp only; omega)).1 (by dsimp only at heq ⊢; rwa [heq])⟩
  left_inv a := by
    have ha := (mem_seifertLoops _).1 a.2
    have := ha.fst_lt_snd; have := ha.snd_lt_length
    ext <;> dsimp only <;> omega
  right_inv a := by
    have ha := (mem_seifertLoops _).1 a.2
    have := ha.fst_lt_snd; have : a.1.2 < w.length := length_mirror_reverse w ▸ ha.snd_lt_length
    ext <;> dsimp only <;> omega

/-- `seifertLoopsReverseMirrorEquiv w` maps a loop `(t₁, t₂)` to
`(w.length - 1 - t₂, w.length - 1 - t₁)`. -/
@[simp] theorem seifertLoopsReverseMirrorEquiv_apply {s : ℕ} (w : BraidWord s)
    (a : w.seifertLoops) :
    (seifertLoopsReverseMirrorEquiv w a : ℕ × ℕ) =
      (w.length - 1 - a.1.2, w.length - 1 - a.1.1) := rfl

/-- **Seifert matrix of a reversed-and-mirrored braid word**: `V(mirror w.reverse) ≅ -V(w)`. -/
theorem submatrix_seifertMatrix_reverse_mirror {s : ℕ} (w : BraidWord s) :
    (mirror w.reverse).seifertMatrix.submatrix (seifertLoopsReverseMirrorEquiv w)
      (seifertLoopsReverseMirrorEquiv w) = -w.seifertMatrix := by
  ext a b
  obtain ⟨ha12, ha2, hal, -⟩ := (isSeifertLoop_iff w).1 ((mem_seifertLoops _).1 a.2)
  obtain ⟨hb12, hb2, hbl, -⟩ := (isSeifertLoop_iff w).1 ((mem_seifertLoops _).1 b.2)
  have ha1 : a.1.1 < w.length := ha12.trans ha2
  have hb1 : b.1.1 < w.length := hb12.trans hb2
  have heq_ab : (seifertLoopsReverseMirrorEquiv w a = seifertLoopsReverseMirrorEquiv w b) ↔ a = b :=
    (seifertLoopsReverseMirrorEquiv w).injective.eq_iff
  have hl_a : (mirror w.reverse).levelAt (w.length - 1 - a.1.2) = w.levelAt a.1.1 :=
    (levelAt_mirror_reverse_of_lt w (by omega) (by omega) ha2).trans hal
  have hl_b : (mirror w.reverse).levelAt (w.length - 1 - b.1.2) = w.levelAt b.1.1 :=
    (levelAt_mirror_reverse_of_lt w (by omega) (by omega) hb2).trans hbl
  have hs_a1 : (mirror w.reverse).signAt (w.length - 1 - a.1.2) = -w.signAt a.1.2 :=
    signAt_mirror_reverse_of_lt w (by omega) (by omega)
  have hs_a2 : (mirror w.reverse).signAt (w.length - 1 - a.1.1) = -w.signAt a.1.1 :=
    signAt_mirror_reverse_of_lt w (by omega) (by omega)
  simp only [Matrix.submatrix_apply, Matrix.neg_apply, seifertMatrix_apply, heq_ab,
    seifertLoopsReverseMirrorEquiv_apply, hl_a, hl_b, hs_a1, hs_a2]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, neg_inj, neg_neg]
    split_ifs with h1 h2 h2 <;> [omega; exact absurd h1.symm h2; exact absurd h2.symm h1; rfl]
  · simp only [hab, ↓reduceIte]
    by_cases hl1 : w.levelAt a.1.1 = w.levelAt b.1.1
    · simp only [hl1, ↓reduceIte]
      have hshare1 : (w.length - 1 - a.1.1 = w.length - 1 - b.1.2) ↔ b.1.2 = a.1.1 := by omega
      have hshare2 : (w.length - 1 - b.1.1 = w.length - 1 - a.1.2) ↔ a.1.2 = b.1.1 := by omega
      simp only [hshare1, hshare2]
      by_cases hs1 : b.1.2 = a.1.1
      · have hne2 : ¬ a.1.2 = b.1.1 := by omega
        simp only [hs1, hne2, ↓reduceIte]
        rcases w.signAt_eq_one_or_eq_neg_one ha1 with h1 | h1 <;> simp [h1]
      · simp only [hs1, ↓reduceIte]
        by_cases hs2 : a.1.2 = b.1.1
        · simp only [hs2, ↓reduceIte]
          rcases w.signAt_eq_one_or_eq_neg_one (hs2 ▸ ha2) with h2 | h2 <;> simp [h2]
        · simp only [hs2, ↓reduceIte, neg_zero]
    · simp only [hl1, ↓reduceIte]
      by_cases hl2 : w.levelAt a.1.1 = (w.levelAt b.1.1).map (· + 1)
      · simp only [hl2, ↓reduceIte]
        have hi1 : (w.length - 1 - b.1.2 < w.length - 1 - a.1.2 ∧
            w.length - 1 - a.1.2 < w.length - 1 - b.1.1 ∧
            w.length - 1 - b.1.1 < w.length - 1 - a.1.1) ↔
            (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2) := by omega
        have hi2 : (w.length - 1 - a.1.2 < w.length - 1 - b.1.2 ∧
            w.length - 1 - b.1.2 < w.length - 1 - a.1.1 ∧
            w.length - 1 - a.1.1 < w.length - 1 - b.1.1) ↔
            (b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) := by omega
        simp only [hi1, hi2]
        split_ifs with c1 c2 c2 <;> [omega; norm_num; norm_num; norm_num]
      · simp only [hl2, ↓reduceIte, neg_zero]

end BraidWord
end TauCeti
