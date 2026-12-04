/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.LegendrianNormalRulings

import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local Legendrian Reidemeister Moves LR1 and LR2 on Normal Rulings

This module proves slice-indexing formulas for `stepFrontSlice` and the exact local bijections on
Chekanov–Pushkar normal rulings under Legendrian Reidemeister moves LR1 (kink insertion/removal)
and LR2 (moving a left or right cusp past a strand above or below), under standard Lean axioms:

* Element-wise slice-transition formulas: `stepFrontSlice_getElem?_leftCusp`,
  `stepFrontSlice_getElem?_rightCusp`, and `stepFrontSlice_getElem?_crossing`.
* Exact LR1 local ruling bijection (`normalRulingsAux_lr1_eq`): every normal ruling after an LR1
  kink insertion must switch at the kink crossing, prepending `true`.
* Exact LR2 local ruling bijection (`normalRulingsAux_lr2_eq`): every normal ruling on the
  two-crossing side of an LR2 move passes through both crossings without switching, prepending
  `[false, false]`.
-/

public section

namespace KnotTheory.LegendrianHyperbolicRandom

/-! ### Section 1: Element-Wise Slice-Transition Formulas -/

private theorem getElem?_insert2_mv {α : Type*} (L : List α) {pos : ℕ} (x y : α)
    (hp : pos ≤ L.length) (k : ℕ) :
    (L.take pos ++ [x, y] ++ L.drop pos)[k]? =
      if k < pos then L[k]? else if k = pos then some x else if k = pos + 1 then some y
      else L[k - 2]? := by
  have ht : (L.take pos).length = pos := List.length_take_of_le hp
  rw [List.append_assoc]
  split_ifs with h1 h2 h3
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
  · subst h2; rw [List.getElem?_append_right (by omega), ht, Nat.sub_self]; rfl
  · subst h3; rw [List.getElem?_append_right (by omega), ht, show pos + 1 - pos = 1 by omega]; rfl
  · rw [List.getElem?_append_right (by omega), ht,
      List.getElem?_append_right (by simp; omega), List.length_cons, List.length_cons,
      List.length_nil, List.getElem?_drop]; congr 1; omega

private theorem getElem?_remove2_mv {α : Type*} (L : List α) {pos : ℕ} (hp : pos + 1 < L.length)
    (k : ℕ) :
    (L.take pos ++ L.drop (pos + 2))[k]? = if k < pos then L[k]? else L[k + 2]? := by
  have ht : (L.take pos).length = pos := List.length_take_of_le (by omega)
  split_ifs with h1
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
  · rw [List.getElem?_append_right (by omega), ht, List.getElem?_drop]; congr 1; omega

private theorem getElem?_swap2_mv {α : Type*} (L : List α) {pos : ℕ} {a b : α}
    (ha : L[pos]? = some a) (hb : L[pos + 1]? = some b) (k : ℕ) :
    (L.take pos ++ [b, a] ++ L.drop (pos + 2))[k]? = L[swapAdj pos k]? := by
  have hp : pos + 1 < L.length := (List.getElem?_eq_some_iff.mp hb).1
  have ht : (L.take pos).length = pos := List.length_take_of_le (by omega)
  rw [List.append_assoc, swapAdj_def]; split_ifs with h1 h2
  · subst h1; rw [List.getElem?_append_right (by omega), ht, Nat.sub_self]; simpa using hb.symm
  · subst h2; rw [List.getElem?_append_right (by omega), ht, show pos + 1 - pos = 1 by omega]
    simpa using ha.symm
  · by_cases hlt : k < pos
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
    · rw [List.getElem?_append_right (by omega), ht,
        List.getElem?_append_right (by simp; omega), List.length_cons, List.length_cons,
        List.length_nil, List.getElem?_drop]; congr 1; omega

/-- Element-wise lookup formula for a left-cusp transition `stepFrontSlice s (.leftCusp pos u)`. -/
theorem stepFrontSlice_getElem?_leftCusp {s s' : List FrontStrandDir} {pos : ℕ} {u : Bool}
    (h : stepFrontSlice s (.leftCusp pos u) = some s') (k : ℕ) :
    s'[k]? = if k < pos then s[k]? else if k = pos then some (if u then .left else .right)
      else if k = pos + 1 then some (if u then .right else .left) else s[k - 2]? := by
  have hp := step_leftCusp_le h; rw [stepFrontSlice_leftCusp] at h
  simp only [hp, ↓reduceIte, Option.some.injEq] at h; subst h
  cases u <;> simp only [frontLeftPair_true, frontLeftPair_false, ↓reduceIte,
    Bool.false_eq_true] <;> exact getElem?_insert2_mv s _ _ hp k

/-- Element-wise lookup formula for a right-cusp transition
`stepFrontSlice s (.rightCusp pos u)`. -/
theorem stepFrontSlice_getElem?_rightCusp {s s' : List FrontStrandDir} {pos : ℕ} {u : Bool}
    (h : stepFrontSlice s (.rightCusp pos u) = some s') (k : ℕ) :
    s'[k]? = if k < pos then s[k]? else s[k + 2]? := by
  have hp := step_rightCusp_lt h; rw [stepFrontSlice_rightCusp] at h
  cases g0 : s[pos]? <;> cases g1 : s[pos + 1]? <;> simp only [g0, g1] at h <;> try cases h
  split_ifs at h; rw [← Option.some.inj h]; exact getElem?_remove2_mv s hp k

/-- Element-wise lookup formula for a crossing transition `stepFrontSlice s (.crossing pos)`. -/
theorem stepFrontSlice_getElem?_crossing {s s' : List FrontStrandDir} {pos : ℕ}
    (h : stepFrontSlice s (.crossing pos) = some s') (k : ℕ) :
    s'[k]? = s[swapAdj pos k]? := by
  rw [stepFrontSlice_crossing] at h
  cases g0 : s[pos]? <;> cases g1 : s[pos + 1]? <;> simp only [g0, g1] at h
  · cases h
  · cases h
  · cases h
  · rw [← Option.some.inj h]; exact getElem?_swap2_mv s g0 g1 k

private theorem pairingRightCusp_pairingLeftCusp (pos : ℕ) (p : List ℕ) (hp : pos ≤ p.length) :
    pairingRightCusp pos (pairingLeftCusp pos p) = some p := by
  have g0 : (pairingLeftCusp pos p)[pos]? = some (pos + 1) := by
    rw [getElem?_pairingLeftCusp pos p hp]; simp
  have g1 : (pairingLeftCusp pos p)[pos + 1]? = some pos := by
    rw [getElem?_pairingLeftCusp pos p hp]; simp
  simp only [pairingRightCusp_def, g0, g1, and_self, ↓reduceIte, Option.some.injEq]
  apply List.ext_getElem?; intro k
  rw [List.getElem?_map, getElem?_remove2_mv _ (by simp [pairingLeftCusp_def]; omega)]
  split_ifs with hlt
  · rw [getElem?_pairingLeftCusp pos p hp]; simp [hlt, Option.map_map, Function.comp_def]
  · rw [getElem?_pairingLeftCusp pos p hp]
    split_ifs <;> try omega
    simp [show k + 2 - 2 = k by omega, Option.map_map, Function.comp_def]

/-! ### Section 2: Local LR1 Bijection -/

/-- Exact local LR1 bijection on normal rulings: inserting an LR1 kink forces a switch (`true`)
at the kink crossing and preserves all downstream normal rulings. -/
theorem normalRulingsAux_lr1_eq (oriented above : Bool) (i : ℕ) (u : Bool)
    (s s_mid : List FrontStrandDir) (p : List ℕ) (post : List FrontEvent)
    (hP : SlicePairing s.length p) (hrun : runFrontEvents s (lr1Block above i u) = some s_mid) :
    normalRulingsAux oriented s p (lr1Block above i u ++ post) =
      (normalRulingsAux oriented s p post).map (true :: ·) := by
  rcases (slicePairing_def s.length p).mp hP with ⟨hlen, hinv⟩
  cases above with
  | true =>
      simp only [lr1Block_def, ↓reduceIte, List.cons_append, List.nil_append] at hrun ⊢
      rcases run_split_one_step hrun with ⟨s₁, hs₁, hr1⟩
      rcases run_split_one_step hr1 with ⟨s₂, hs₂, hr2⟩
      rcases run_split_one_step hr2 with ⟨s₃, hs₃, hr3⟩
      simp only [runFrontEvents_nil, Option.some.injEq] at hr3; subst hr3
      have hi1 := step_leftCusp_le hs₁
      have hd : s[i]? = some (s[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
      set d := s[i]'(by omega)
      have g10 : s₁[i]? = some d := by rw [stepFrontSlice_getElem?_leftCusp hs₁]; simp [hd]
      have g11 : s₁[i + 1]? = some (if u then .left else .right) := by
        rw [stepFrontSlice_getElem?_leftCusp hs₁]; simp
      have g12 : s₁[i + 2]? = some (if u then .right else .left) := by
        rw [stepFrontSlice_getElem?_leftCusp hs₁]; simp
      have g21 : s₂[i + 1]? = some d := by
        rw [stepFrontSlice_getElem?_crossing hs₂, swapAdj_right, g10]
      have g22 : s₂[i + 2]? = some (if u then .right else .left) := by
        rw [stepFrontSlice_getElem?_crossing hs₂, swapAdj_def,
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), g12]
      have hdeq : d = if u then .left else .right := by
        rw [stepFrontSlice_rightCusp, g21, g22] at hs₃
        cases u <;> simp only [Bool.not_true, Bool.not_false, frontRightPair_true,
          frontRightPair_false, ↓reduceIte, Bool.false_eq_true] at hs₃ ⊢ <;>
          (split_ifs at hs₃ with hp; exact (List.cons.inj hp).1)
      have hs₃_eq : s₃ = s := by
        apply List.ext_getElem?; intro k
        rw [stepFrontSlice_getElem?_rightCusp hs₃]; split_ifs with hlt
        · rw [stepFrontSlice_getElem?_crossing hs₂, swapAdj_def]; split_ifs with hk0 hk1
          · subst hk0; rw [g11, ← hdeq, hd]
          · omega
          · rw [stepFrontSlice_getElem?_leftCusp hs₁]; simp [show k < i + 1 by omega]
        · rw [stepFrontSlice_getElem?_crossing hs₂, swapAdj_def, ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), stepFrontSlice_getElem?_leftCusp hs₁]
          simp [show ¬ k + 2 < i + 1 by omega, show k + 2 ≠ i + 1 by omega,
            show k + 2 - 2 = k by omega, show k ≠ i by omega]
      rcases hinv i (by omega) with ⟨a, ha, _, hne, _⟩
      set p₁ := pairingLeftCusp (i + 1) p
      have gp0 : p₁[i]? = some (shiftUp2 (i + 1) a) := by
        rw [getElem?_pairingLeftCusp _ _ (by omega)]; simp [ha]
      have gp1 : p₁[i + 1]? = some (i + 2) := by
        rw [getElem?_pairingLeftCusp _ _ (by omega)]; simp
      have hne1 : shiftUp2 (i + 1) a ≠ i + 1 := by rw [shiftUp2_def]; split_ifs <;> omega
      have hnorm : isNormalSwitch i (shiftUp2 (i + 1) a) (i + 2) = true := by
        rw [isNormalSwitch_def, shiftUp2_def]; split_ifs <;> simp <;> omega
      have hsw : stepCrossingPairing oriented s₁ p₁ i true = some p₁ := by
        simp [stepCrossingPairing_def, g10, g11, gp0, gp1, hne1, hdeq, hnorm]
      have hrc1 : pairingRightCusp (i + 1) p₁ = some p :=
        pairingRightCusp_pairingLeftCusp (i + 1) p (by omega)
      simp only [normalRulingsAux_leftCusp, normalRulingsAux_crossing,
        normalRulingsAux_rightCusp, hs₁, hs₂, hs₃, hs₃_eq]
      change (match stepCrossingPairing oriented s₁ p₁ i false with
        | some p' => (match some s, pairingRightCusp (i + 1) p' with
            | some s', some p' => normalRulingsAux oriented s' p' post
            | _, _ => []).map (false :: ·)
        | none => []) ++
        (match stepCrossingPairing oriented s₁ p₁ i true with
        | some p' => (match some s, pairingRightCusp (i + 1) p' with
            | some s', some p' => normalRulingsAux oriented s' p' post
            | _, _ => []).map (true :: ·)
        | none => []) = _
      rw [hsw]; dsimp only; rw [hrc1]
      cases hp₂ : stepCrossingPairing oriented s₁ p₁ i false with
      | none => simp
      | some p₂ =>
          have hpp : pairingPass i p₁ = some p₂ := by
            simpa [stepCrossingPairing_def, g10, g11, gp0, gp1, hne1] using hp₂
          have hq : p₂[i + 1]? = some (swapAdj i (shiftUp2 (i + 1) a)) := by
            rw [getElem?_pairingPass hpp, swapAdj_right, gp0]; rfl
          have hnq : swapAdj i (shiftUp2 (i + 1) a) ≠ i + 2 := by
            rw [swapAdj_def, shiftUp2_def]; split_ifs <;> omega
          simp [pairingRightCusp_def, hq, hnq]
  | false =>
      simp only [lr1Block_def, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.nil_append] at hrun ⊢
      rcases run_split_one_step hrun with ⟨s₁, hs₁, hr1⟩
      rcases run_split_one_step hr1 with ⟨s₂, hs₂, hr2⟩
      rcases run_split_one_step hr2 with ⟨s₃, hs₃, hr3⟩
      simp only [runFrontEvents_nil, Option.some.injEq] at hr3; subst hr3
      have hi0 := step_leftCusp_le hs₁; have hltc := step_crossing_lt hs₂
      have hlen1 := stepFrontSlice_length hs₁; dsimp at hlen1
      have hi : i < s.length := by omega
      have hd : s[i]? = some (s[i]'hi) := List.getElem?_eq_getElem hi
      set d := s[i]'hi
      have g10 : s₁[i]? = some (if u then .left else .right) := by
        rw [stepFrontSlice_getElem?_leftCusp hs₁]; simp
      have g11 : s₁[i + 1]? = some (if u then .right else .left) := by
        rw [stepFrontSlice_getElem?_leftCusp hs₁]; simp
      have g12 : s₁[i + 2]? = some d := by
        rw [stepFrontSlice_getElem?_leftCusp hs₁]
        simp [show ¬ i + 2 < i by omega, show i + 2 - 2 = i by omega, hd]
      have g20 : s₂[i]? = some (if u then .left else .right) := by
        rw [stepFrontSlice_getElem?_crossing hs₂, swapAdj_def,
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), g10]
      have g21 : s₂[i + 1]? = some d := by
        rw [stepFrontSlice_getElem?_crossing hs₂, swapAdj_left, g12]
      have hdeq : d = if u then .right else .left := by
        rw [stepFrontSlice_rightCusp, g20, g21] at hs₃
        cases u <;> simp only [Bool.not_true, Bool.not_false, frontRightPair_true,
          frontRightPair_false, ↓reduceIte, Bool.false_eq_true] at hs₃ ⊢ <;>
          (split_ifs at hs₃ with hp; exact (List.cons.inj (List.cons.inj hp).2).1)
      have hs₃_eq : s₃ = s := by
        apply List.ext_getElem?; intro k
        rw [stepFrontSlice_getElem?_rightCusp hs₃]; split_ifs with hlt
        · rw [stepFrontSlice_getElem?_crossing hs₂, swapAdj_def, ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), stepFrontSlice_getElem?_leftCusp hs₁]
          simp [hlt]
        · rw [stepFrontSlice_getElem?_crossing hs₂, swapAdj_def]; split_ifs with hk1 hk2
          · omega
          · have hki : k = i := by omega
            subst hki; rw [g11, ← hdeq, hd]
          · rw [stepFrontSlice_getElem?_leftCusp hs₁]
            simp [show ¬ k + 2 < i by omega, show k + 2 ≠ i by omega,
              show k + 2 ≠ i + 1 by omega, show k + 2 - 2 = k by omega]
      rcases hinv i hi with ⟨a, ha, _, hne, _⟩
      set p₁ := pairingLeftCusp i p
      have gp1 : p₁[i + 1]? = some i := by rw [getElem?_pairingLeftCusp _ _ (by omega)]; simp
      have gp2 : p₁[i + 2]? = some (shiftUp2 i a) := by
        rw [getElem?_pairingLeftCusp _ _ (by omega)]
        simp [show ¬ i + 2 < i by omega, show i + 2 - 2 = i by omega, ha]
      have hnorm : isNormalSwitch (i + 1) i (shiftUp2 i a) = true := by
        rw [isNormalSwitch_def, shiftUp2_def]; split_ifs <;> simp <;> omega
      have hsw : stepCrossingPairing oriented s₁ p₁ (i + 1) true = some p₁ := by
        simp [stepCrossingPairing_def, g11, g12, gp1, gp2, hdeq, hnorm, show i ≠ i + 1 + 1 by omega]
      have hrc1 : pairingRightCusp i p₁ = some p :=
        pairingRightCusp_pairingLeftCusp i p (by omega)
      simp only [normalRulingsAux_leftCusp, normalRulingsAux_crossing,
        normalRulingsAux_rightCusp, hs₁, hs₂, hs₃, hs₃_eq]
      change (match stepCrossingPairing oriented s₁ p₁ (i + 1) false with
        | some p' => (match some s, pairingRightCusp i p' with
            | some s', some p' => normalRulingsAux oriented s' p' post
            | _, _ => []).map (false :: ·)
        | none => []) ++
        (match stepCrossingPairing oriented s₁ p₁ (i + 1) true with
        | some p' => (match some s, pairingRightCusp i p' with
            | some s', some p' => normalRulingsAux oriented s' p' post
            | _, _ => []).map (true :: ·)
        | none => []) = _
      rw [hsw]; dsimp only; rw [hrc1]
      cases hp₂ : stepCrossingPairing oriented s₁ p₁ (i + 1) false with
      | none => simp
      | some p₂ =>
          have hpp : pairingPass (i + 1) p₁ = some p₂ := by
            simpa [stepCrossingPairing_def, g11, g12, gp1, gp2,
              show i ≠ i + 1 + 1 by omega] using hp₂
          have hq : p₂[i + 1]? = some (swapAdj (i + 1) (shiftUp2 i a)) := by
            rw [getElem?_pairingPass hpp, swapAdj_left, gp2]; rfl
          have hnq : swapAdj (i + 1) (shiftUp2 i a) ≠ i := by
            rw [swapAdj_def, shiftUp2_def]; split_ifs <;> omega
          simp [pairingRightCusp_def, hq, hnq]

/-! ### Section 3: Local LR2 Bijection -/

private theorem stepCrossing_true_info {ori : Bool} {s : List FrontStrandDir} {p p' : List ℕ}
    {pos : ℕ} (h : stepCrossingPairing ori s p pos true = some p') :
    p' = p ∧ ∃ a b, p[pos]? = some a ∧ p[pos + 1]? = some b ∧ a ≠ pos + 1 ∧
      isNormalSwitch pos a b = true := by
  simp only [stepCrossingPairing_def, ↓reduceIte] at h
  cases h1 : s[pos]? <;> cases h2 : s[pos + 1]? <;> cases h3 : p[pos]? <;>
    cases h4 : p[pos + 1]? <;> simp only [h1, h2, h3, h4] at h <;> try cases h
  split_ifs at h with ha hc
  exact ⟨(Option.some.inj h).symm, _, _, rfl, rfl, ha, ((Bool.and_eq_true _ _).mp hc).2⟩

private theorem stepCrossing_false_info {ori : Bool} {s : List FrontStrandDir} {p p' : List ℕ}
    {pos : ℕ} (h : stepCrossingPairing ori s p pos false = some p') :
    pairingPass pos p = some p' ∧ ∃ a, p[pos]? = some a ∧ a ≠ pos + 1 := by
  simp only [stepCrossingPairing_def, Bool.false_eq_true, ↓reduceIte] at h
  cases h1 : s[pos]? <;> cases h2 : s[pos + 1]? <;> cases h3 : p[pos]? <;>
    cases h4 : p[pos + 1]? <;> simp only [h1, h2, h3, h4] at h <;> try cases h
  split_ifs at h with ha
  exact ⟨h, _, rfl, ha⟩

private theorem pairingPass_exists {p : List ℕ} {pos a b : ℕ}
    (ha : p[pos]? = some a) (hb : p[pos + 1]? = some b) : ∃ q, pairingPass pos p = some q :=
  ⟨_, by rw [pairingPass_def, ha, hb]⟩

private theorem stepCrossing_false_of_lt {ori : Bool} {s : List FrontStrandDir} {p : List ℕ}
    {pos a b : ℕ} (hs : pos + 1 < s.length) (ha : p[pos]? = some a) (hb : p[pos + 1]? = some b)
    (hne : a ≠ pos + 1) :
    ∃ p', stepCrossingPairing ori s p pos false = some p' ∧ pairingPass pos p = some p' := by
  have h1 := List.getElem?_eq_getElem (show pos < s.length by omega)
  have h2 := List.getElem?_eq_getElem hs
  rcases pairingPass_exists ha hb with ⟨q, hq⟩
  exact ⟨q, by simp [stepCrossingPairing_def, h1, h2, ha, hb, hne, hq], hq⟩

private theorem normalRulingsAux_two_cross {ori : Bool} {s s₁ s₂ : List FrontStrandDir}
    {p : List ℕ} {pos₁ pos₂ : ℕ} {es : List FrontEvent}
    (hs₁ : stepFrontSlice s (.crossing pos₁) = some s₁)
    (hs₂ : stepFrontSlice s₁ (.crossing pos₂) = some s₂)
    (hk1 : ∀ p₁, stepCrossingPairing ori s p pos₁ true = some p₁ →
      (∀ p₂, stepCrossingPairing ori s₁ p₁ pos₂ false = some p₂ →
        normalRulingsAux ori s₂ p₂ es = []) ∧
      (∀ p₂, stepCrossingPairing ori s₁ p₁ pos₂ true = some p₂ →
        normalRulingsAux ori s₂ p₂ es = []))
    (hk2 : ∀ p₁, stepCrossingPairing ori s p pos₁ false = some p₁ →
      ∀ p₂, stepCrossingPairing ori s₁ p₁ pos₂ true = some p₂ →
        normalRulingsAux ori s₂ p₂ es = []) :
    normalRulingsAux ori s p (.crossing pos₁ :: .crossing pos₂ :: es) =
      match (stepCrossingPairing ori s p pos₁ false).bind
          (fun p₁ => stepCrossingPairing ori s₁ p₁ pos₂ false) with
      | some p₂ => (normalRulingsAux ori s₂ p₂ es).map (fun sw => false :: false :: sw)
      | none => [] := by
  simp only [normalRulingsAux_crossing, hs₁, hs₂]
  cases h1t : stepCrossingPairing ori s p pos₁ true <;>
    cases h1f : stepCrossingPairing ori s p pos₁ false
  · rfl
  · rename_i p₁
    cases h2t : stepCrossingPairing ori s₁ p₁ pos₂ true <;>
      cases h2f : stepCrossingPairing ori s₁ p₁ pos₂ false <;>
      simp_all [List.map_map, Function.comp_def]
  · rename_i p₁
    rcases hk1 p₁ h1t with ⟨hf, ht'⟩
    cases h2f : stepCrossingPairing ori s₁ p₁ pos₂ false <;>
      cases h2t : stepCrossingPairing ori s₁ p₁ pos₂ true <;> simp_all
  · rename_i p₁ p₁'
    rcases hk1 p₁ h1t with ⟨hf, ht'⟩
    cases h2f : stepCrossingPairing ori s₁ p₁ pos₂ false <;>
      cases h2t : stepCrossingPairing ori s₁ p₁ pos₂ true <;>
      cases h3t : stepCrossingPairing ori s₁ p₁' pos₂ true <;>
      cases h3f : stepCrossingPairing ori s₁ p₁' pos₂ false <;>
      simp_all [List.map_map, Function.comp_def]

private theorem lr2_pass2_ext {p p₁ p₂ q : List ℕ} {a b : ℕ}
    (hp1 : pairingPass a p = some p₁) (hp2 : pairingPass b p₁ = some p₂)
    (h : ∀ k, (p[swapAdj a (swapAdj b k)]?).map (fun x => swapAdj b (swapAdj a x)) = q[k]?) :
    p₂ = q := by
  apply List.ext_getElem?; intro k
  rw [getElem?_pairingPass hp2, getElem?_pairingPass hp1, Option.map_map]; exact h k

private theorem lr2_left_passes {n i : ℕ} {p : List ℕ} (hP : SlicePairing n p) (hi : i < n) :
    (∃ p₂, pairingPass (i + 1) (pairingLeftCusp i p) = some p₂ ∧
        pairingPass i p₂ = some (pairingLeftCusp (i + 1) p)) ∧
    (∃ p₂, pairingPass i (pairingLeftCusp (i + 1) p) = some p₂ ∧
        pairingPass (i + 1) p₂ = some (pairingLeftCusp i p)) := by
  rcases (slicePairing_def n p).mp hP with ⟨hlen, hinv⟩
  rcases hinv i hi with ⟨a, ha, _, _, _⟩
  have hsh1 : ∀ x, swapAdj i (swapAdj (i + 1) (shiftUp2 i x)) = shiftUp2 (i + 1) x := fun x => by
    rw [shiftUp2_def, shiftUp2_def, swapAdj_def, swapAdj_def]; split_ifs <;> omega
  have hsh2 : ∀ x, swapAdj (i + 1) (swapAdj i (shiftUp2 (i + 1) x)) = shiftUp2 i x := fun x => by
    rw [shiftUp2_def, shiftUp2_def, swapAdj_def, swapAdj_def]; split_ifs <;> omega
  constructor
  · set p₁ := pairingLeftCusp i p
    have g1 : p₁[i + 1]? = some i := by rw [getElem?_pairingLeftCusp _ _ (by omega)]; simp
    have g2 : p₁[i + 2]? = some (shiftUp2 i a) := by
      rw [getElem?_pairingLeftCusp _ _ (by omega)]
      simp [show ¬ i + 2 < i by omega, show i + 2 - 2 = i by omega, ha]
    rcases pairingPass_exists g1 g2 with ⟨p₂, hpp1⟩
    have q0 : p₂[i]? = some (i + 2) := by
      rw [getElem?_pairingPass hpp1, swapAdj_def, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), getElem?_pairingLeftCusp _ _ (by omega)]; simp
    have q1 : p₂[i + 1]? = some (swapAdj (i + 1) (shiftUp2 i a)) := by
      rw [getElem?_pairingPass hpp1, swapAdj_left, g2]; rfl
    rcases pairingPass_exists q0 q1 with ⟨p₃, hpp2⟩
    refine ⟨p₂, hpp1, hpp2.trans (congrArg some (lr2_pass2_ext hpp1 hpp2 fun k => ?_))⟩
    rw [getElem?_pairingLeftCusp (i + 1) p (by omega), getElem?_pairingLeftCusp i p (by omega)]
    rw [swapAdj_def, swapAdj_def]; split_ifs <;> try omega
    all_goals
      simp only [Option.map_map, Option.map_some, Function.comp_def, hsh1, Option.some.injEq]
    all_goals first
      | (congr 2; omega)
      | (rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega)
  · set p₁ := pairingLeftCusp (i + 1) p
    have g0 : p₁[i]? = some (shiftUp2 (i + 1) a) := by
      rw [getElem?_pairingLeftCusp _ _ (by omega)]; simp [ha]
    have g1 : p₁[i + 1]? = some (i + 2) := by rw [getElem?_pairingLeftCusp _ _ (by omega)]; simp
    rcases pairingPass_exists g0 g1 with ⟨p₂, hpp1⟩
    have q1 : p₂[i + 1]? = some (swapAdj i (shiftUp2 (i + 1) a)) := by
      rw [getElem?_pairingPass hpp1, swapAdj_right, g0]; rfl
    have q2 : p₂[i + 2]? = some i := by
      rw [getElem?_pairingPass hpp1, swapAdj_def, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), getElem?_pairingLeftCusp _ _ (by omega)]; simp
    rcases pairingPass_exists q1 q2 with ⟨p₃, hpp2⟩
    refine ⟨p₂, hpp1, hpp2.trans (congrArg some (lr2_pass2_ext hpp1 hpp2 fun k => ?_))⟩
    rw [getElem?_pairingLeftCusp (i + 1) p (by omega), getElem?_pairingLeftCusp i p (by omega)]
    rw [swapAdj_def, swapAdj_def]; split_ifs <;> try omega
    all_goals
      simp only [Option.map_map, Option.map_some, Function.comp_def, hsh2, Option.some.injEq]
    all_goals first
      | (congr 2; omega)
      | (rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega)

private theorem lr2_right_passes {n i : ℕ} {p : List ℕ} (hP : SlicePairing n p) (hi2 : i + 2 < n)
    {p₁ p₂ : List ℕ} :
    (pairingPass i p = some p₁ → pairingPass (i + 1) p₁ = some p₂ →
      pairingRightCusp i p₂ = pairingRightCusp (i + 1) p) ∧
    (pairingPass (i + 1) p = some p₁ → pairingPass i p₁ = some p₂ →
      pairingRightCusp (i + 1) p₂ = pairingRightCusp i p) := by
  rcases (slicePairing_def n p).mp hP with ⟨_, hinv⟩
  rcases hinv i (by omega) with ⟨a, ha, _, _, _⟩
  rcases hinv (i + 1) (by omega) with ⟨b, hb, _, _, _⟩
  rcases hinv (i + 2) hi2 with ⟨c, hc, _, _, _⟩
  constructor
  · intro hp1 hp2
    have q0 : p₂[i]? = some (swapAdj (i + 1) (swapAdj i b)) := by
      rw [getElem?_pairingPass hp2, swapAdj_def, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), getElem?_pairingPass hp1, swapAdj_left, hb]; rfl
    have q1 : p₂[i + 1]? = some (swapAdj (i + 1) (swapAdj i c)) := by
      rw [getElem?_pairingPass hp2, swapAdj_left, getElem?_pairingPass hp1, swapAdj_def,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), hc]; rfl
    by_cases hbc : b = i + 2 ∧ c = i + 1
    · rcases hbc with ⟨hb_eq, hc_eq⟩; rw [hb_eq] at hb q0; rw [hc_eq] at hc q1
      have q0' : p₂[i]? = some (i + 1) := by rw [q0]; simp [swapAdj_def]
      have q1' : p₂[i + 1]? = some i := by
        rw [q1]; simp [swapAdj_def, show i ≠ i + 1 + 1 by omega]
      have hr1 : pairingRightCusp i p₂ =
          some ((p₂.take i ++ p₂.drop (i + 2)).map (unshift2 i)) := by
        simp [pairingRightCusp_def, q0', q1']
      have hr2 : pairingRightCusp (i + 1) p =
          some ((p.take (i + 1) ++ p.drop (i + 3)).map (unshift2 (i + 1))) := by
        simp [pairingRightCusp_def, hb, hc]
      rw [hr1, hr2]; congr 1; apply List.ext_getElem?; intro k
      rw [getElem?_pairingRightCusp hr1, getElem?_pairingRightCusp hr2]
      split_ifs with hk1 hk2 <;> try omega
      all_goals
        rw [getElem?_pairingPass hp2, getElem?_pairingPass hp1, Option.map_map, Option.map_map]
        have hpos : ∀ m, m < i ∨ i + 2 < m → swapAdj i (swapAdj (i + 1) m) = m := fun m hm => by
          rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega
      · rw [hpos k (.inl hk1)]
        cases hx : p[k]? with | none => rfl | some x =>
          have h1 : x ≠ i + 1 := fun e => by have := hP.inj hx (e ▸ hc); omega
          have h2 : x ≠ i + 2 := fun e => by have := hP.inj hx (e ▸ hb); omega
          simp only [Option.map_some, Function.comp_def, Option.some.injEq]
          rw [unshift2_def, unshift2_def, swapAdj_def, swapAdj_def]; split_ifs <;> omega
      · have hki : k = i := by omega
        subst k; rw [swapAdj_right, swapAdj_right, ha]
        have h1 : a ≠ i + 1 := fun e => by have := hP.inj ha (e ▸ hc); omega
        have h2 : a ≠ i + 2 := fun e => by have := hP.inj ha (e ▸ hb); omega
        simp only [Option.map_some, Function.comp_def, Option.some.injEq]
        rw [unshift2_def, unshift2_def, swapAdj_def, swapAdj_def]; split_ifs <;> omega
      · rw [hpos (k + 2) (.inr (by omega))]
        cases hx : p[k + 2]? with | none => rfl | some x =>
          have h1 : x ≠ i + 1 := fun e => by have := hP.inj hx (e ▸ hc); omega
          have h2 : x ≠ i + 2 := fun e => by have := hP.inj hx (e ▸ hb); omega
          simp only [Option.map_some, Function.comp_def, Option.some.injEq]
          rw [unshift2_def, unshift2_def, swapAdj_def, swapAdj_def]; split_ifs <;> omega
    · have hne : ¬ (swapAdj (i + 1) (swapAdj i b) = i + 1 ∧ swapAdj (i + 1) (swapAdj i c) = i) :=
        fun ⟨e1, e2⟩ => hbc ⟨by rw [swapAdj_def, swapAdj_def] at e1; split_ifs at e1 <;> omega,
          by rw [swapAdj_def, swapAdj_def] at e2; split_ifs at e2 <;> omega⟩
      simp [pairingRightCusp_def, q0, q1, hb, hc, hbc, hne]
  · intro hp1 hp2
    have q1 : p₂[i + 1]? = some (swapAdj i (swapAdj (i + 1) a)) := by
      rw [getElem?_pairingPass hp2, swapAdj_right, getElem?_pairingPass hp1, swapAdj_def,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ha]; rfl
    have q2 : p₂[i + 2]? = some (swapAdj i (swapAdj (i + 1) b)) := by
      rw [getElem?_pairingPass hp2, swapAdj_def, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), getElem?_pairingPass hp1, swapAdj_right, hb]; rfl
    by_cases hab : a = i + 1 ∧ b = i
    · rcases hab with ⟨ha_eq, hb_eq⟩; rw [ha_eq] at ha q1; rw [hb_eq] at hb q2
      have q1' : p₂[i + 1]? = some (i + 2) := by
        rw [q1]; simp [swapAdj_def, show i + 2 ≠ i by omega]
      have q2' : p₂[i + 2]? = some (i + 1) := by
        rw [q2]; simp [swapAdj_def, show i ≠ i + 1 + 1 by omega]
      have hr1 : pairingRightCusp (i + 1) p₂ =
          some ((p₂.take (i + 1) ++ p₂.drop (i + 3)).map (unshift2 (i + 1))) := by
        simp [pairingRightCusp_def, q1', q2']
      have hr2 : pairingRightCusp i p = some ((p.take i ++ p.drop (i + 2)).map (unshift2 i)) := by
        simp [pairingRightCusp_def, ha, hb]
      rw [hr1, hr2]; congr 1; apply List.ext_getElem?; intro k
      rw [getElem?_pairingRightCusp hr1, getElem?_pairingRightCusp hr2]
      split_ifs with hk1 hk2 <;> try omega
      all_goals
        rw [getElem?_pairingPass hp2, getElem?_pairingPass hp1, Option.map_map, Option.map_map]
        have hpos : ∀ m, m < i ∨ i + 2 < m → swapAdj (i + 1) (swapAdj i m) = m := fun m hm => by
          rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega
      · rw [hpos k (.inl hk2)]
        cases hx : p[k]? with | none => rfl | some x =>
          have h0 : x ≠ i := fun e => by have := hP.inj hx (e ▸ hb); omega
          have h1 : x ≠ i + 1 := fun e => by have := hP.inj hx (e ▸ ha); omega
          simp only [Option.map_some, Function.comp_def, Option.some.injEq]
          rw [unshift2_def, unshift2_def, swapAdj_def, swapAdj_def]; split_ifs <;> omega
      · have hki : k = i := by omega
        subst k; rw [swapAdj_left, swapAdj_left, hc]
        have h0 : c ≠ i := fun e => by have := hP.inj hc (e ▸ hb); omega
        have h1 : c ≠ i + 1 := fun e => by have := hP.inj hc (e ▸ ha); omega
        simp only [Option.map_some, Function.comp_def, Option.some.injEq]
        rw [unshift2_def, unshift2_def, swapAdj_def, swapAdj_def]; split_ifs <;> omega
      · rw [hpos (k + 2) (.inr (by omega))]
        cases hx : p[k + 2]? with | none => rfl | some x =>
          have h0 : x ≠ i := fun e => by have := hP.inj hx (e ▸ hb); omega
          have h1 : x ≠ i + 1 := fun e => by have := hP.inj hx (e ▸ ha); omega
          simp only [Option.map_some, Function.comp_def, Option.some.injEq]
          rw [unshift2_def, unshift2_def, swapAdj_def, swapAdj_def]; split_ifs <;> omega
    · have hne : ¬ (swapAdj i (swapAdj (i + 1) a) = i + 2 ∧
          swapAdj i (swapAdj (i + 1) b) = i + 1) :=
        fun ⟨e1, e2⟩ => hab ⟨by rw [swapAdj_def, swapAdj_def] at e1; split_ifs at e1 <;> omega,
          by rw [swapAdj_def, swapAdj_def] at e2; split_ifs at e2 <;> omega⟩
      simp [pairingRightCusp_def, q1, q2, ha, hb, hab, hne]

/-- Exact local LR2 bijection on normal rulings: passing a left or right cusp across a strand
forces both crossings to pass without switching (`false`, `false`) and preserves all downstream
normal rulings. -/
theorem normalRulingsAux_lr2_eq (oriented isLeft above : Bool) (i : ℕ) (u : Bool)
    (s s₁ : List FrontStrandDir) (p : List ℕ) (post : List FrontEvent)
    (hP : SlicePairing s.length p)
    (hr1 : runFrontEvents s (lr2Blocks isLeft above i u).1 = some s₁)
    (hr2 : runFrontEvents s (lr2Blocks isLeft above i u).2 = some s₁) :
    normalRulingsAux oriented s p ((lr2Blocks isLeft above i u).2 ++ post) =
      (normalRulingsAux oriented s p ((lr2Blocks isLeft above i u).1 ++ post)).map
        (fun sw => false :: false :: sw) := by
  rcases (slicePairing_def s.length p).mp hP with ⟨hlen, hinv⟩
  have hno : ∀ k a b, isNormalSwitch k (k + 2) b = false ∧ isNormalSwitch (k + 1) a k = false :=
    fun k a b => ⟨by rw [isNormalSwitch_def]; simp; omega, by rw [isNormalSwitch_def]; simp; omega⟩
  cases isLeft <;> cases above <;>
    simp only [lr2Blocks_def, List.cons_append, List.nil_append] at hr1 hr2 ⊢
  · rcases run_split_one_step hr1 with ⟨s1a, hR, hr1'⟩
    rcases run_split_one_step hr2 with ⟨sa, hsa, hr2a⟩
    rcases run_split_one_step hr2a with ⟨sb, hsb, hr2b⟩
    rcases run_split_one_step hr2b with ⟨sc, hsc, hr2c⟩
    simp only [runFrontEvents_nil, Option.some.injEq] at hr1' hr2c; subst hr1' hr2c
    have hi2 := step_rightCusp_lt hR
    have hsa_l : sa.length = s.length := by
      have := stepFrontSlice_length hsa; dsimp at this; omega
    rcases hinv i (by omega) with ⟨a, ha, _, _, hai⟩
    rcases hinv (i + 1) (by omega) with ⟨b, hb, _, _, hbi⟩
    rcases hinv (i + 2) hi2 with ⟨c, hc, _, _, hci⟩
    rw [normalRulingsAux_two_cross hsa hsb]
    · simp only [normalRulingsAux_rightCusp, hR, hsc]
      by_cases ha1 : a = i + 1
      · have h1 : stepCrossingPairing oriented s p i false = none := by
          cases h : stepCrossingPairing oriented s p i false with | none => rfl | some q =>
            rcases stepCrossing_false_info h with ⟨_, a', ha', hne⟩
            rw [ha] at ha'; cases ha'; exact absurd ha1 hne
        have hrc : pairingRightCusp (i + 1) p = none := by
          subst ha1; rw [hb] at hai; simp at hai
          simp [pairingRightCusp_def, hb, hai, show i ≠ i + 1 + 1 by omega]
        simp [h1, hrc]
      · rcases stepCrossing_false_of_lt (ori := oriented) (show i + 1 < s.length by omega)
          ha hb ha1 with ⟨p₁, hcp1, hpp1⟩
        have g1 : p₁[i + 1]? = some (swapAdj i a) := by
          rw [getElem?_pairingPass hpp1, swapAdj_right, ha]; rfl
        have g2 : p₁[i + 2]? = some (swapAdj i c) := by
          rw [getElem?_pairingPass hpp1, swapAdj_def, ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), hc]; rfl
        by_cases ha2 : a = i + 2
        · have h2 : stepCrossingPairing oriented sa p₁ (i + 1) false = none := by
            cases h : stepCrossingPairing oriented sa p₁ (i + 1) false with
            | none => rfl
            | some q =>
                rcases stepCrossing_false_info h with ⟨_, a', ha', hne⟩
                rw [g1, ha2, swapAdj_def] at ha'; simp only [show i + 2 ≠ i by omega,
                  show i + 2 ≠ i + 1 by omega, ↓reduceIte, Option.some.injEq] at ha'
                exact absurd ha'.symm hne
          have hrc : pairingRightCusp (i + 1) p = none := by
            subst ha2; rw [hc] at hai; simp at hai; simp [pairingRightCusp_def, hc, hai]
          simp [hcp1, h2, hrc]
        · have hsw : swapAdj i a ≠ i + 2 := by rw [swapAdj_def]; split_ifs <;> omega
          rcases stepCrossing_false_of_lt (ori := oriented) (show i + 1 + 1 < sa.length by omega)
            g1 g2 hsw with ⟨p₂, hcp2, hpp2⟩
          simp only [hcp1, Option.bind_some, hcp2, (lr2_right_passes hP hi2).1 hpp1 hpp2]
    · intro p₁ h1; rcases stepCrossing_true_info h1 with ⟨rfl, a', b', ha', hb', hne, hnm⟩
      rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'
      refine ⟨fun p₂ h2 => ?_, fun p₂ h2 => ?_⟩
      · rcases stepCrossing_false_info h2 with ⟨hpp, _⟩
        have g0 : p₂[i]? = some (swapAdj (i + 1) a) := by
          rw [getElem?_pairingPass hpp, swapAdj_def, ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), ha]; rfl
        have hn : swapAdj (i + 1) a ≠ i + 1 := fun e => by
          have ha2 : a = i + 2 := by rw [swapAdj_def] at e; split_ifs at e <;> omega
          rw [ha2, (hno i 0 b).1] at hnm; cases hnm
        simp [normalRulingsAux_rightCusp, hsc, pairingRightCusp_def, g0, hn]
      · rcases stepCrossing_true_info h2 with ⟨rfl, _⟩
        simp [normalRulingsAux_rightCusp, hsc, pairingRightCusp_def, ha, hne]
    · intro p₁ h1 p₂ h2; rcases stepCrossing_false_info h1 with ⟨hpp, a', ha', hne⟩
      rw [ha] at ha'; cases ha'; rcases stepCrossing_true_info h2 with ⟨hp2, _⟩
      have g0 : p₂[i]? = some (swapAdj i b) := by
        rw [hp2, getElem?_pairingPass hpp, swapAdj_left, hb]; rfl
      have hn : swapAdj i b ≠ i + 1 := fun e => by
        have hbi0 : b = i := by rw [swapAdj_def] at e; split_ifs at e <;> omega
        subst hbi0; rw [ha] at hbi; simp only [Option.some.injEq] at hbi; exact hne hbi
      simp [normalRulingsAux_rightCusp, hsc, pairingRightCusp_def, g0, hn]
  · rcases run_split_one_step hr1 with ⟨s1a, hR, hr1'⟩
    rcases run_split_one_step hr2 with ⟨sa, hsa, hr2a⟩
    rcases run_split_one_step hr2a with ⟨sb, hsb, hr2b⟩
    rcases run_split_one_step hr2b with ⟨sc, hsc, hr2c⟩
    simp only [runFrontEvents_nil, Option.some.injEq] at hr1' hr2c; subst hr1' hr2c
    have hi2 := step_crossing_lt hsa
    have hsa_l : sa.length = s.length := by
      have := stepFrontSlice_length hsa; dsimp at this; omega
    rcases hinv i (by omega) with ⟨a, ha, _, _, hai⟩
    rcases hinv (i + 1) (by omega) with ⟨b, hb, _, _, hbi⟩
    rcases hinv (i + 2) hi2 with ⟨c, hc, _, _, hci⟩
    rw [normalRulingsAux_two_cross hsa hsb]
    · simp only [normalRulingsAux_rightCusp, hR, hsc]
      by_cases hb2 : b = i + 2
      · have h1 : stepCrossingPairing oriented s p (i + 1) false = none := by
          cases h : stepCrossingPairing oriented s p (i + 1) false with | none => rfl | some q =>
            rcases stepCrossing_false_info h with ⟨_, b', hb', hne⟩
            rw [hb] at hb'; cases hb'; exact absurd hb2 hne
        have hrc : pairingRightCusp i p = none := by subst hb2; simp [pairingRightCusp_def, hb]
        simp [h1, hrc]
      · rcases stepCrossing_false_of_lt (ori := oriented) hi2 hb hc hb2 with ⟨p₁, hcp1, hpp1⟩
        have g0 : p₁[i]? = some (swapAdj (i + 1) a) := by
          rw [getElem?_pairingPass hpp1, swapAdj_def, ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), ha]; rfl
        have g1 : p₁[i + 1]? = some (swapAdj (i + 1) c) := by
          rw [getElem?_pairingPass hpp1, swapAdj_left, hc]; rfl
        by_cases ha2 : a = i + 2
        · have h2 : stepCrossingPairing oriented sa p₁ i false = none := by
            cases h : stepCrossingPairing oriented sa p₁ i false with | none => rfl | some q =>
              rcases stepCrossing_false_info h with ⟨_, a', ha', hne⟩
              rw [g0, ha2, swapAdj_right] at ha'; cases ha'; exact absurd rfl hne
          have hrc : pairingRightCusp i p = none := by simp [pairingRightCusp_def, ha, ha2]
          simp [hcp1, h2, hrc]
        · have hsw : swapAdj (i + 1) a ≠ i + 1 := by rw [swapAdj_def]; split_ifs <;> omega
          rcases stepCrossing_false_of_lt (ori := oriented) (show i + 1 < sa.length by omega)
            g0 g1 hsw with ⟨p₂, hcp2, hpp2⟩
          simp only [hcp1, Option.bind_some, hcp2, (lr2_right_passes hP hi2).2 hpp1 hpp2]
    · intro p₁ h1; rcases stepCrossing_true_info h1 with ⟨rfl, b', c', hb', hc', hne, hnm⟩
      rw [hb] at hb'; rw [hc] at hc'; cases hb'; cases hc'
      refine ⟨fun p₂ h2 => ?_, fun p₂ h2 => ?_⟩
      · rcases stepCrossing_false_info h2 with ⟨hpp, _⟩
        have g2 : p₂[i + 2]? = some (swapAdj i c) := by
          rw [getElem?_pairingPass hpp, swapAdj_def, ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), hc]; rfl
        have hn : swapAdj i c ≠ i + 1 := fun e => by
          have hc0 : c = i := by rw [swapAdj_def] at e; split_ifs at e <;> omega
          rw [hc0, (hno i b 0).2] at hnm; cases hnm
        simp [normalRulingsAux_rightCusp, hsc, pairingRightCusp_def, g2, hn]
      · rcases stepCrossing_true_info h2 with ⟨rfl, _⟩
        simp [normalRulingsAux_rightCusp, hsc, pairingRightCusp_def, hb, hne]
    · intro p₁ h1 p₂ h2; rcases stepCrossing_false_info h1 with ⟨hpp, b', hb', hne⟩
      rw [hb] at hb'; cases hb'; rcases stepCrossing_true_info h2 with ⟨hp2, _⟩
      have g1 : p₂[i + 1]? = some (swapAdj (i + 1) c) := by
        rw [hp2, getElem?_pairingPass hpp, swapAdj_left, hc]; rfl
      have hn : swapAdj (i + 1) c ≠ i + 2 := fun e => by
        have hci1 : c = i + 1 := by rw [swapAdj_def] at e; split_ifs at e <;> omega
        subst hci1; rw [hb] at hci; simp only [Option.some.injEq] at hci; exact hne hci
      simp [normalRulingsAux_rightCusp, hsc, pairingRightCusp_def, g1, hn]
  · rcases run_split_one_step hr1 with ⟨s1a, hL, hr1'⟩
    rcases run_split_one_step hr2 with ⟨sa, hsa, hr2a⟩
    rcases run_split_one_step hr2a with ⟨sb, hsb, hr2b⟩
    rcases run_split_one_step hr2b with ⟨sc, hsc, hr2c⟩
    simp only [runFrontEvents_nil, Option.some.injEq] at hr1' hr2c; subst hr1' hr2c
    have hi : i < s.length := step_leftCusp_le hL
    have hsa_l : sa.length = s.length + 2 := by
      have := stepFrontSlice_length hsa; dsimp at this; omega
    have hsb_l : sb.length = s.length + 2 := by
      have := stepFrontSlice_length hsb; dsimp at this; omega
    rcases (lr2_left_passes hP hi).1 with ⟨p₂, hpp1, hpp2⟩
    rcases hinv i hi with ⟨a, ha, _, _, _⟩
    set p₁ := pairingLeftCusp i p
    have g0 : p₁[i]? = some (i + 1) := by rw [getElem?_pairingLeftCusp _ _ (by omega)]; simp
    have g1 : p₁[i + 1]? = some i := by rw [getElem?_pairingLeftCusp _ _ (by omega)]; simp
    have g2 : p₁[i + 2]? = some (shiftUp2 i a) := by
      rw [getElem?_pairingLeftCusp _ _ (by omega)]
      simp [show ¬ i + 2 < i by omega, show i + 2 - 2 = i by omega, ha]
    have q0 : p₂[i]? = some (i + 2) := by
      rw [getElem?_pairingPass hpp1, swapAdj_def, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), g0]; simp
    have q1 : p₂[i + 1]? = some (swapAdj (i + 1) (shiftUp2 i a)) := by
      rw [getElem?_pairingPass hpp1, swapAdj_left, g2]; rfl
    have hcp1 : stepCrossingPairing oriented sa p₁ (i + 1) false = some p₂ := by
      rcases stepCrossing_false_of_lt (ori := oriented) (show i + 1 + 1 < sa.length by omega)
        g1 g2 (by omega) with ⟨q, hq, hq'⟩; rw [hpp1] at hq'; cases hq'; exact hq
    have hcp2 : stepCrossingPairing oriented sb p₂ i false = some (pairingLeftCusp (i + 1) p) := by
      rcases stepCrossing_false_of_lt (ori := oriented) (show i + 1 < sb.length by omega)
        q0 q1 (by omega) with ⟨q, hq, hq'⟩; rw [hpp2] at hq'; cases hq'; exact hq
    change (match stepFrontSlice s (.leftCusp i u) with
        | some s' => normalRulingsAux oriented s' p₁ (.crossing (i + 1) :: .crossing i :: post)
        | none => []) =
      (match stepFrontSlice s (.leftCusp (i + 1) u) with
        | some s' => normalRulingsAux oriented s' (pairingLeftCusp (i + 1) p) post
        | none => []).map (fun sw => false :: false :: sw)
    rw [hsa, hL]; dsimp only
    rw [normalRulingsAux_two_cross hsb hsc]
    · simp [hcp1, hcp2]
    · intro r hr; rcases stepCrossing_true_info hr with ⟨rfl, _⟩
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rcases stepCrossing_false_info hq with ⟨_, x, hx, hn⟩
        rw [g0] at hx; cases hx; exact absurd rfl hn
      · rcases stepCrossing_true_info hq with ⟨_, x, _, hx, _, hn, _⟩
        rw [g0] at hx; cases hx; exact absurd rfl hn
    · intro r hr q hq; rw [hcp1] at hr; cases hr
      rcases stepCrossing_true_info hq with ⟨_, x, y, hx, _, _, hnm⟩
      rw [q0] at hx; cases hx; rw [(hno i 0 y).1] at hnm; cases hnm
  · rcases run_split_one_step hr1 with ⟨s1a, hL, hr1'⟩
    rcases run_split_one_step hr2 with ⟨sa, hsa, hr2a⟩
    rcases run_split_one_step hr2a with ⟨sb, hsb, hr2b⟩
    rcases run_split_one_step hr2b with ⟨sc, hsc, hr2c⟩
    simp only [runFrontEvents_nil, Option.some.injEq] at hr1' hr2c; subst hr1' hr2c
    have hi : i < s.length := step_leftCusp_le hsa
    have hsa_l : sa.length = s.length + 2 := by
      have := stepFrontSlice_length hsa; dsimp at this; omega
    have hsb_l : sb.length = s.length + 2 := by
      have := stepFrontSlice_length hsb; dsimp at this; omega
    rcases (lr2_left_passes hP hi).2 with ⟨p₂, hpp1, hpp2⟩
    rcases hinv i hi with ⟨a, ha, _, _, _⟩
    set p₁ := pairingLeftCusp (i + 1) p
    have g0 : p₁[i]? = some (shiftUp2 (i + 1) a) := by
      rw [getElem?_pairingLeftCusp _ _ (by omega)]; simp [ha]
    have g1 : p₁[i + 1]? = some (i + 2) := by rw [getElem?_pairingLeftCusp _ _ (by omega)]; simp
    have g2 : p₁[i + 2]? = some (i + 1) := by rw [getElem?_pairingLeftCusp _ _ (by omega)]; simp
    have q1 : p₂[i + 1]? = some (swapAdj i (shiftUp2 (i + 1) a)) := by
      rw [getElem?_pairingPass hpp1, swapAdj_right, g0]; rfl
    have q2 : p₂[i + 2]? = some i := by
      rw [getElem?_pairingPass hpp1, swapAdj_def, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), g2]; simp
    have hcp1 : stepCrossingPairing oriented sa p₁ i false = some p₂ := by
      rcases stepCrossing_false_of_lt (ori := oriented) (show i + 1 < sa.length by omega)
        g0 g1 (by rw [shiftUp2_def]; split_ifs <;> omega) with ⟨q, hq, hq'⟩
      rw [hpp1] at hq'; cases hq'; exact hq
    have hcp2 : stepCrossingPairing oriented sb p₂ (i + 1) false = some (pairingLeftCusp i p) := by
      rcases stepCrossing_false_of_lt (ori := oriented) (show i + 1 + 1 < sb.length by omega)
        q1 q2 (by rw [swapAdj_def, shiftUp2_def]; split_ifs <;> omega) with ⟨q, hq, hq'⟩
      rw [hpp2] at hq'; cases hq'; exact hq
    change (match stepFrontSlice s (.leftCusp (i + 1) u) with
        | some s' => normalRulingsAux oriented s' p₁ (.crossing i :: .crossing (i + 1) :: post)
        | none => []) =
      (match stepFrontSlice s (.leftCusp i u) with
        | some s' => normalRulingsAux oriented s' (pairingLeftCusp i p) post
        | none => []).map (fun sw => false :: false :: sw)
    rw [hsa, hL]; dsimp only
    rw [normalRulingsAux_two_cross hsb hsc]
    · simp [hcp1, hcp2]
    · intro r hr; rcases stepCrossing_true_info hr with ⟨rfl, _⟩
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rcases stepCrossing_false_info hq with ⟨_, x, hx, hn⟩
        rw [g1] at hx; cases hx; exact absurd rfl hn
      · rcases stepCrossing_true_info hq with ⟨_, x, _, hx, _, hn, _⟩
        rw [g1] at hx; cases hx; exact absurd rfl hn
    · intro r hr q hq; rw [hcp1] at hr; cases hr
      rcases stepCrossing_true_info hq with ⟨_, x, y, _, hy, _, hnm⟩
      rw [q2] at hy; cases hy; rw [(hno i x 0).2] at hnm; cases hnm

end KnotTheory.LegendrianHyperbolicRandom
