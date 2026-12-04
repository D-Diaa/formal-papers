/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.LegendrianNormalRulings
public import Mathlib.Data.Nat.ModEq

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rotation Vanishing, Switch-Count Parity, and Normal-Ruling Bennequin Bounds

This module proves the structural consequences of Chekanov–Pushkar / Fuchs–Rutherford normal
rulings on oriented Legendrian front diagrams under standard Lean axioms, building on
`LegendrianNormalRulings`:

* Vanishing of the rotation number for every oriented (2-graded) normal ruling
  (`IsOrientedNormalRuling.rotationNumber_eq_zero`), proved via an exact signed pair-orientation
  invariant across left cusps, right cusps, and crossings.
* Modulo-2 congruence between the ruling switch count and the total crossing count
  (`IsNormalRuling.switchCount_modEq_crossingCount`), proved via a `ZMod 2` slice-pairing
  interlacing invariant.
* Positive-crossing switch bound (`IsOrientedNormalRuling.rulingSwitchCount_le_posCrossings`),
  exact knot ruling-genus identity (`IsOrientedNormalRuling.two_mul_rulingGenus_sub_one`), and
  the normal-ruling Bennequin theorem (`chekanovNormalRuling_implies_bennequin`).
-/

public section

namespace KnotTheory.LegendrianHyperbolicRandom

private theorem getElem?_insert2_ben {α : Type*} (L : List α) {pos : ℕ} (x y : α)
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

private theorem getElem?_swap2_ben {α : Type*} (L : List α) {pos : ℕ} {a b : α}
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

private def hasPartnerGt (p : List ℕ) (i : ℕ) : Bool :=
  match p[i]? with | some j => decide (i < j) | none => false

private def dirPairSet (dir : FrontStrandDir) (s : List FrontStrandDir) (p : List ℕ) :
    Finset ℕ :=
  (Finset.range s.length).filter fun i => s[i]? = some dir ∧ hasPartnerGt p i = true

private theorem mem_dirPairSet {dir : FrontStrandDir} {s : List FrontStrandDir}
    {p : List ℕ} {i : ℕ} :
    i ∈ dirPairSet dir s p ↔ i < s.length ∧ s[i]? = some dir ∧ hasPartnerGt p i = true := by
  simp [dirPairSet]

private def dirPairDiff (s : List FrontStrandDir) (p : List ℕ) : ℤ :=
  ((dirPairSet .right s p).card : ℤ) - ((dirPairSet .left s p).card : ℤ)

private theorem shiftUp2_lt_iff (pos a b : ℕ) : shiftUp2 pos a < shiftUp2 pos b ↔ a < b := by
  rw [shiftUp2_def, shiftUp2_def]; split_ifs <;> omega

private theorem pairingLeftCusp_of_rightCusp {n pos : ℕ} {p p' : List ℕ}
    (hP : SlicePairing n p) (hp : pairingRightCusp pos p = some p') :
    pairingLeftCusp pos p' = p := by
  have hlen := ((slicePairing_def n p).mp hP).1
  have hc : p[pos]? = some (pos + 1) ∧ p[pos + 1]? = some pos := by
    simp only [pairingRightCusp_def] at hp; split_ifs at hp with hc; exact hc
  have hlt : pos + 1 < n := hlen ▸ (List.getElem?_eq_some_iff.mp hc.2).1
  have hP' := slicePairing_rightCusp hP hp
  have hlen' := ((slicePairing_def (n - 2) p').mp hP').1
  apply List.ext_getElem?; intro k
  rw [getElem?_pairingLeftCusp pos p' (by rw [hlen']; omega)]
  split_ifs with h1 h2 h3
  · rw [getElem?_pairingRightCusp hp]; simp only [h1, ↓reduceIte, Option.map_map]
    cases hpk : p[k]? with
    | none => rfl
    | some j =>
        have hj0 : j ≠ pos := fun e => by have := hP.inj hpk (e ▸ hc.2); omega
        have hj1 : j ≠ pos + 1 := fun e => by have := hP.inj hpk (e ▸ hc.1); omega
        simp only [Option.map_some, Function.comp_def, Option.some.injEq]
        rw [shiftUp2_def, unshift2_def]; split_ifs <;> omega
  · subst h2; exact hc.1.symm
  · subst h3; exact hc.2.symm
  · rw [getElem?_pairingRightCusp hp, Option.map_map]
    have hnk : ¬ k - 2 < pos := by omega
    simp only [hnk, ↓reduceIte, show k - 2 + 2 = k by omega]
    cases hpk : p[k]? with
    | none => rfl
    | some j =>
        have hj0 : j ≠ pos := fun e => by have := hP.inj hpk (e ▸ hc.2); omega
        have hj1 : j ≠ pos + 1 := fun e => by have := hP.inj hpk (e ▸ hc.1); omega
        simp only [Option.map_some, Function.comp_def, Option.some.injEq]
        rw [shiftUp2_def, unshift2_def]; split_ifs <;> omega

private theorem dirPairSet_leftCusp (dir : FrontStrandDir) {s s' : List FrontStrandDir}
    {p : List ℕ} {pos : ℕ} {u : Bool} (hP : SlicePairing s.length p)
    (hs : stepFrontSlice s (.leftCusp pos u) = some s') :
    (dirPairSet dir s' (pairingLeftCusp pos p)).card =
      (dirPairSet dir s p).card + if (if u then .left else .right) = dir then 1 else 0 := by
  have hp := step_leftCusp_le hs
  have hlen := ((slicePairing_def s.length p).mp hP).1
  have hs' : s' = s.take pos ++ frontLeftPair u ++ s.drop pos := by
    rw [stepFrontSlice_leftCusp] at hs
    simp only [hp, ↓reduceIte, Option.some.injEq] at hs; exact hs.symm
  subst hs'
  have hslen : (s.take pos ++ frontLeftPair u ++ s.drop pos).length = s.length + 2 := by
    simp [frontLeftPair_length]; omega
  have hget : ∀ k, (s.take pos ++ frontLeftPair u ++ s.drop pos)[k]? =
      if k < pos then s[k]? else if k = pos then some (if u then .left else .right)
      else if k = pos + 1 then some (if u then .right else .left) else s[k - 2]? := by
    intro k; cases u <;> simp only [frontLeftPair_true, frontLeftPair_false, ↓reduceIte,
      Bool.false_eq_true] <;> exact getElem?_insert2_ben s _ _ hp k
  have hbij : ((dirPairSet dir (s.take pos ++ frontLeftPair u ++ s.drop pos)
      (pairingLeftCusp pos p)).erase pos).card = (dirPairSet dir s p).card := by
    refine (Finset.card_bij (fun i _ => shiftUp2 pos i) ?_ ?_ ?_).symm
    · intro i hi
      simp only [Finset.mem_erase, mem_dirPairSet, hasPartnerGt] at hi ⊢
      rcases hi with ⟨hlt, hd, hltj⟩
      refine ⟨by rw [shiftUp2_def]; split_ifs <;> omega,
        by rw [hslen, shiftUp2_def]; split_ifs <;> omega, ?_, ?_⟩
      · rw [hget, shiftUp2_def]; split_ifs <;> first | omega | exact hd
      · rw [getElem?_pairingLeftCusp pos p (by omega), shiftUp2_def]
        cases hpi : p[i]? with
        | none => simp [hpi] at hltj
        | some j =>
            simp only [hpi, decide_eq_true_eq] at hltj
            split_ifs <;> try omega
            · simp only [hpi, Option.map_some, decide_eq_true_eq]
              rw [show i = shiftUp2 pos i by rw [shiftUp2_of_lt (by omega)]]
              exact (shiftUp2_lt_iff pos i j).mpr hltj
            · simp only [show i + 2 - 2 = i by omega, hpi, Option.map_some, decide_eq_true_eq]
              rw [show i + 2 = shiftUp2 pos i by rw [shiftUp2_of_le (by omega)]]
              exact (shiftUp2_lt_iff pos i j).mpr hltj
    · intro a _ b _ hab; rw [shiftUp2_def, shiftUp2_def] at hab; split_ifs at hab <;> omega
    · intro k hk
      simp only [Finset.mem_erase, mem_dirPairSet, hslen, hget,
        hasPartnerGt, getElem?_pairingLeftCusp pos p (by omega)] at hk
      rcases hk with ⟨hk0, hklt, hkd, hkp⟩
      have hk1 : k ≠ pos + 1 := by intro e; subst e; simp at hkp
      refine ⟨unshift2 pos k, ?_, by rw [shiftUp2_def, unshift2_def]; split_ifs <;> omega⟩
      simp only [mem_dirPairSet, hasPartnerGt]
      rw [unshift2_def]; split_ifs at hkd hkp ⊢ with h1 <;> try omega
      · refine ⟨by omega, hkd, ?_⟩
        cases hpk : p[k]? with
        | none => simp [hpk] at hkp
        | some j =>
            simp only [hpk, Option.map_some, decide_eq_true_eq] at hkp ⊢
            rw [show k = shiftUp2 pos k by rw [shiftUp2_of_lt h1]] at hkp
            exact (shiftUp2_lt_iff pos k j).mp hkp
      · refine ⟨by omega, hkd, ?_⟩
        cases hpk : p[k - 2]? with
        | none => simp [hpk] at hkp
        | some j =>
            simp only [hpk, Option.map_some, decide_eq_true_eq] at hkp ⊢
            rw [show k = shiftUp2 pos (k - 2) by rw [shiftUp2_of_le (by omega)]; omega] at hkp
            exact (shiftUp2_lt_iff pos (k - 2) j).mp hkp
  have hpos_mem : pos ∈ dirPairSet dir (s.take pos ++ frontLeftPair u ++ s.drop pos)
      (pairingLeftCusp pos p) ↔ (if u then .left else .right) = dir := by
    simp only [mem_dirPairSet, hslen, hget, hasPartnerGt,
      getElem?_pairingLeftCusp pos p (by omega)]
    simp [show pos < s.length + 2 by omega]
  by_cases heq : (if u then .left else .right) = dir <;> simp only [heq, ↓reduceIte]
  · rw [← hbij, Finset.card_erase_add_one (hpos_mem.mpr heq)]
  · rw [← hbij, Finset.erase_eq_of_notMem (mt hpos_mem.mp heq), Nat.add_zero]

private theorem dirPairDiff_leftCusp {s s' : List FrontStrandDir} {p : List ℕ} {pos : ℕ}
    {u : Bool} (hP : SlicePairing s.length p)
    (hs : stepFrontSlice s (.leftCusp pos u) = some s') :
    dirPairDiff s' (pairingLeftCusp pos p) = dirPairDiff s p + if u then -1 else 1 := by
  have hr := dirPairSet_leftCusp .right hP hs
  have hl := dirPairSet_leftCusp .left hP hs
  cases u <;> simp only [dirPairDiff, ↓reduceIte, Bool.false_eq_true, reduceCtorEq,
    Nat.add_zero] at hr hl ⊢ <;> omega

private theorem dirPairDiff_rightCusp {s s' : List FrontStrandDir} {p p' : List ℕ} {pos : ℕ}
    {u : Bool} (hP : SlicePairing s.length p)
    (hs : stepFrontSlice s (.rightCusp pos u) = some s')
    (hp : pairingRightCusp pos p = some p') :
    dirPairDiff s' p' = dirPairDiff s p + if u then -1 else 1 := by
  have hlt := step_rightCusp_lt hs
  have hlen := stepFrontSlice_length hs; dsimp at hlen
  have hP' : SlicePairing s'.length p' := by
    have := slicePairing_rightCusp hP hp; rwa [show s.length - 2 = s'.length by omega] at this
  have hback_s : stepFrontSlice s' (.leftCusp pos (!u)) = some s := by
    rw [stepFrontSlice_rightCusp] at hs
    cases g0 : s[pos]? <;> cases g1 : s[pos + 1]? <;> simp only [g0, g1] at hs <;> try cases hs
    rename_i d0 d1; split_ifs at hs with heq; cases hs
    have hfl : frontLeftPair (!u) = [d0, d1] := by
      cases u <;> simp only [Bool.not_true, Bool.not_false, frontRightPair_true,
        frontRightPair_false, frontLeftPair_true, frontLeftPair_false] at heq ⊢ <;>
        exact heq.symm
    rw [stepFrontSlice_leftCusp]; simp only [show pos ≤ (s.take pos ++ s.drop (pos + 2)).length by
      simp; omega, ↓reduceIte, Option.some.injEq]
    apply List.ext_getElem?; intro k
    have h1 : (s.take pos ++ s.drop (pos + 2)).take pos = s.take pos := by
      rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
    have h2 : (s.take pos ++ s.drop (pos + 2)).drop pos = s.drop (pos + 2) := by
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_take, Nat.sub_self,
        List.take_zero, List.nil_append]
    rw [h1, h2, hfl]
    have htake : (s.take pos).length = pos := List.length_take_of_le (by omega)
    by_cases hk1 : k < pos
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega),
        List.getElem?_take_of_lt hk1]
    · by_cases hk2 : k = pos
      · subst hk2; rw [List.getElem?_append_left (by simp; omega),
          List.getElem?_append_right (by omega), htake, Nat.sub_self]; exact g0.symm
      · by_cases hk3 : k = pos + 1
        · subst hk3; rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by omega), htake, show pos + 1 - pos = 1 by omega]
          exact g1.symm
        · rw [List.getElem?_append_right (by simp; omega), List.length_append, htake,
            List.length_cons, List.length_cons, List.length_nil, List.getElem?_drop]
          congr 1; omega
  have hdiff := dirPairDiff_leftCusp hP' hback_s
  rw [pairingLeftCusp_of_rightCusp hP hp] at hdiff
  cases u <;>
    simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hdiff ⊢ <;> omega

private theorem dirPairDiff_crossing {s s' : List FrontStrandDir} {p p' : List ℕ} {pos : ℕ}
    {sw : Bool} (hP : SlicePairing s.length p)
    (hs : stepFrontSlice s (.crossing pos) = some s')
    (hp : stepCrossingPairing true s p pos sw = some p') :
    dirPairDiff s' p' = dirPairDiff s p := by
  have hlt := step_crossing_lt hs
  have hs' := hs; rw [stepFrontSlice_crossing] at hs'
  cases hd1 : s[pos]? <;> cases hd2 : s[pos + 1]? <;>
    simp only [hd1, hd2] at hs' <;> cases hs'
  rename_i d1 d2
  have hget_s : ∀ k, (s.take pos ++ [d2, d1] ++ s.drop (pos + 2))[k]? = s[swapAdj pos k]? :=
    getElem?_swap2_ben s hd1 hd2
  have hslen : (s.take pos ++ [d2, d1] ++ s.drop (pos + 2)).length = s.length := by
    simp; omega
  cases sw with
  | true =>
      simp only [stepCrossingPairing_def, hd1, hd2, ↓reduceIte] at hp
      cases ha : p[pos]? <;> cases hb : p[pos + 1]? <;> simp only [ha, hb] at hp <;> try cases hp
      split_ifs at hp with hne hcond
      cases hp
      have hdeq : d1 = d2 := by
        have := (Bool.and_eq_true _ _).mp hcond; simpa using this.1
      subst hdeq
      have hseq : s.take pos ++ [d1, d1] ++ s.drop (pos + 2) = s := by
        apply List.ext_getElem?; intro k; rw [hget_s, swapAdj_def]; split_ifs with hk1 hk2
        · subst hk1; exact hd2.trans hd1.symm
        · subst hk2; exact hd1.trans hd2.symm
        · rfl
      rw [hseq]
  | false =>
      simp only [stepCrossingPairing_def, hd1, hd2, Bool.false_eq_true, ↓reduceIte] at hp
      cases ha : p[pos]? <;> cases hb : p[pos + 1]? <;> simp only [ha, hb] at hp <;> try cases hp
      rename_i a b
      split_ifs at hp with hne
      have hcard : ∀ dir, (dirPairSet dir (s.take pos ++ [d2, d1] ++ s.drop (pos + 2)) p').card =
          (dirPairSet dir s p).card := fun dir => by
        refine Finset.card_bij (fun i _ => swapAdj pos i) ?_ ?_ ?_
        · intro i hi
          simp only [mem_dirPairSet, hslen, hget_s, hasPartnerGt,
            getElem?_pairingPass hp] at hi ⊢
          rcases hi with ⟨hilt, hid, hip⟩
          refine ⟨by rw [swapAdj_def]; split_ifs <;> omega, hid, ?_⟩
          cases hpi : p[swapAdj pos i]? with
          | none => simp [hpi] at hip
          | some j =>
              simp only [hpi, Option.map_some, decide_eq_true_eq] at hip ⊢
              have hne1 : ¬ (swapAdj pos i = pos ∧ j = pos + 1) := by
                rintro ⟨e1, e2⟩; rw [e1, ha] at hpi; cases hpi; exact hne e2
              have hne2 : ¬ (swapAdj pos i = pos + 1 ∧ j = pos) := by
                rintro ⟨e1, e2⟩; rw [e1, hb] at hpi; cases hpi
                rcases ((slicePairing_def s.length p).mp hP).2 pos (by omega) with
                  ⟨a', ha', _, _, hai⟩
                rw [ha] at ha'; cases ha'
                exact hne (hP.inj (e2 ▸ hb) hai).symm
              rw [swapAdj_def] at hip hne1 hne2; rw [swapAdj_def]
              split_ifs at hip hne1 hne2 ⊢ <;> omega
        · intro i₁ _ i₂ _ h; simpa using congrArg (swapAdj pos) h
        · intro j hj
          refine ⟨swapAdj pos j, ?_, swapAdj_swapAdj pos j⟩
          simp only [mem_dirPairSet, hslen, hget_s, hasPartnerGt,
            getElem?_pairingPass hp, swapAdj_swapAdj] at hj ⊢
          rcases hj with ⟨hjlt, hjd, hjp⟩
          refine ⟨by rw [swapAdj_def]; split_ifs <;> omega, hjd, ?_⟩
          cases hpj : p[j]? with
          | none => simp [hpj] at hjp
          | some k =>
              simp only [hpj, Option.map_some, decide_eq_true_eq] at hjp ⊢
              have hne1 : ¬ (j = pos ∧ k = pos + 1) := by
                rintro ⟨e1, e2⟩; rw [e1, ha] at hpj; cases hpj; exact hne e2
              have hne2 : ¬ (j = pos + 1 ∧ k = pos) := by
                rintro ⟨e1, e2⟩; rw [e1, hb] at hpj; cases hpj
                rcases ((slicePairing_def s.length p).mp hP).2 pos (by omega) with
                  ⟨a', ha', _, _, hai⟩
                rw [ha] at ha'; cases ha'
                exact hne (hP.inj (e2 ▸ hb) hai).symm
              rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega
      simp only [dirPairDiff, hcard .right, hcard .left]

private theorem runNormalRuling_true_dirPairDiff {s : List FrontStrandDir} {p p' : List ℕ}
    {es : List FrontEvent} {sws : List Bool} (hP : SlicePairing s.length p)
    (h : runNormalRuling true s p es sws = some p') :
    ∃ s', runFrontEvents s es = some s' ∧
      dirPairDiff s' p' - dirPairDiff s p =
        (frontDownCuspCountList es : ℤ) - (frontUpCuspCountList es : ℤ) := by
  induction es generalizing s p sws with
  | nil =>
      cases sws with
      | nil =>
          simp only [runNormalRuling_nil_nil, Option.some.injEq] at h
          subst h; exact ⟨s, rfl, by simp⟩
      | cons _ _ => simp at h
  | cons e es ih =>
      cases e with
      | leftCusp pos u =>
          simp only [runNormalRuling_leftCusp] at h
          cases hs : stepFrontSlice s (.leftCusp pos u) with
          | none => rw [hs] at h; cases h
          | some s₁ =>
              rw [hs] at h
              have hlen := stepFrontSlice_length hs; dsimp at hlen
              have hP1 : SlicePairing s₁.length (pairingLeftCusp pos p) := by
                have := slicePairing_leftCusp hP (step_leftCusp_le hs)
                rwa [show s.length + 2 = s₁.length by omega] at this
              rcases ih hP1 h with ⟨s', hrun, hdiff⟩
              refine ⟨s', by rw [runFrontEvents_cons, hs]; exact hrun, ?_⟩
              have hd := dirPairDiff_leftCusp hP hs
              cases u <;> simp only [frontDownCuspCountList_cons_leftCusp,
                frontUpCuspCountList_cons_leftCusp, ↓reduceIte, Bool.false_eq_true,
                Nat.add_zero] at hd ⊢ <;> omega
      | rightCusp pos u =>
          simp only [runNormalRuling_rightCusp] at h
          cases hs : stepFrontSlice s (.rightCusp pos u) with
          | none => rw [hs] at h; cases h
          | some s₁ =>
              cases hp : pairingRightCusp pos p with
              | none => rw [hs, hp] at h; cases h
              | some p₁ =>
                  rw [hs, hp] at h
                  have hlen := stepFrontSlice_length hs; dsimp at hlen
                  have hP1 : SlicePairing s₁.length p₁ := by
                    have := slicePairing_rightCusp hP hp
                    rwa [show s.length - 2 = s₁.length by omega] at this
                  rcases ih hP1 h with ⟨s', hrun, hdiff⟩
                  refine ⟨s', by rw [runFrontEvents_cons, hs]; exact hrun, ?_⟩
                  have hd := dirPairDiff_rightCusp hP hs hp
                  cases u <;> simp only [frontDownCuspCountList_cons_rightCusp,
                    frontUpCuspCountList_cons_rightCusp, ↓reduceIte, Bool.false_eq_true,
                    Nat.add_zero] at hd ⊢ <;> omega
      | crossing pos =>
          cases sws with
          | nil => simp at h
          | cons sw rest =>
              simp only [runNormalRuling_crossing_cons] at h
              cases hs : stepFrontSlice s (.crossing pos) with
              | none => rw [hs] at h; cases h
              | some s₁ =>
                  cases hp : stepCrossingPairing true s p pos sw with
                  | none => rw [hs, hp] at h; cases h
                  | some p₁ =>
                      rw [hs, hp] at h
                      have hlen := stepFrontSlice_length hs; dsimp at hlen
                      have hP1 : SlicePairing s₁.length p₁ := by
                        have := slicePairing_stepCrossing hP hp
                        rwa [show s.length = s₁.length by omega] at this
                      rcases ih hP1 h with ⟨s', hrun, hdiff⟩
                      refine ⟨s', by rw [runFrontEvents_cons, hs]; exact hrun, ?_⟩
                      have hd := dirPairDiff_crossing hP hs hp
                      simp only [frontDownCuspCountList_cons_crossing,
                        frontUpCuspCountList_cons_crossing]; omega

/-- Every oriented (2-graded) normal ruling forces the rotation number of `D` to vanish. -/
theorem IsOrientedNormalRuling.rotationNumber_eq_zero {D : LegendrianFrontDiagram}
    {switches : List Bool} (h : IsOrientedNormalRuling D switches) :
    rotationNumber D = 0 := by
  rw [isOrientedNormalRuling_def] at h
  rcases runNormalRuling_true_dirPairDiff (s := []) slicePairing_nil h with ⟨s', hrun, hdiff⟩
  have hs' : s' = [] := Option.some.inj (hrun.symm.trans D.valid)
  subst hs'
  have h0 : dirPairDiff [] [] = 0 := by simp [dirPairDiff, dirPairSet]
  rw [h0, sub_self] at hdiff
  rw [rotationNumber_def, frontDownCuspCount_def, frontUpCuspCount_def, ← hdiff]; rfl

private def interlaceTerm (p : List ℕ) (i j : ℕ) : ZMod 2 :=
  match p[i]?, p[j]? with
  | some a, some b => if i < j ∧ j < a ∧ a < b then 1 else 0
  | _, _ => 0

private def interlaceMod2 (n : ℕ) (p : List ℕ) : ZMod 2 :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, interlaceTerm p i j

private theorem interlaceMod2_leftCusp {n pos : ℕ} {p : List ℕ}
    (hP : SlicePairing n p) (hp : pos ≤ n) :
    interlaceMod2 (n + 2) (pairingLeftCusp pos p) = interlaceMod2 n p := by
  have hlen := ((slicePairing_def n p).mp hP).1
  let q := pairingLeftCusp pos p
  have hzero : ∀ u v, (u = pos ∨ u = pos + 1 ∨ v = pos ∨ v = pos + 1) →
      interlaceTerm q u v = 0 := by
    intro u v h
    have g0 : q[pos]? = some (pos + 1) := by rw [getElem?_pairingLeftCusp pos p (by omega)]; simp
    have g1 : q[pos + 1]? = some pos := by rw [getElem?_pairingLeftCusp pos p (by omega)]; simp
    rcases h with rfl | rfl | rfl | rfl
    · simp only [interlaceTerm, g0]; cases q[v]? with | none => rfl | some _ => simp; omega
    · simp only [interlaceTerm, g1]; cases q[v]? with | none => rfl | some _ => simp; omega
    · simp only [interlaceTerm, g0]; cases q[u]? with | none => rfl | some _ => simp
    · simp only [interlaceTerm, g1]; cases q[u]? with | none => rfl | some _ => simp; omega
  have himg : (Finset.range n).image (shiftUp2 pos) =
      ((Finset.range (n + 2)).erase pos).erase (pos + 1) := by
    ext k; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; rw [shiftUp2_def]; split_ifs <;> omega
    · rintro ⟨hk1, hk0, hklt⟩
      refine ⟨unshift2 pos k, by rw [unshift2_def]; split_ifs <;> omega,
        by rw [shiftUp2_def, unshift2_def]; split_ifs <;> omega⟩
  have hinj : Function.Injective (shiftUp2 pos) := fun a b hab => by
    rw [shiftUp2_def, shiftUp2_def] at hab; split_ifs at hab <;> omega
  have hsum_drop : ∀ f : ℕ → ZMod 2, f pos = 0 → f (pos + 1) = 0 →
      ∑ k ∈ Finset.range (n + 2), f k = ∑ i ∈ Finset.range n, f (shiftUp2 pos i) := by
    intro f h0 h1
    rw [← Finset.sum_image (f := f) (fun _ _ _ _ h => hinj h), himg]
    have hm1 : pos + 1 ∈ (Finset.range (n + 2)).erase pos :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hm0 : pos ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ f hm0, h0, zero_add, ← Finset.add_sum_erase _ f hm1, h1, zero_add]
  simp only [interlaceMod2]
  rw [hsum_drop _ (Finset.sum_eq_zero fun v _ => hzero pos v (.inl rfl))
    (Finset.sum_eq_zero fun v _ => hzero (pos + 1) v (.inr (.inl rfl)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsum_drop _ (hzero _ pos (.inr (.inr (.inl rfl))))
    (hzero _ (pos + 1) (.inr (.inr (.inr rfl))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have gq : ∀ k, q[shiftUp2 pos k]? = (p[k]?).map (shiftUp2 pos) := fun k => by
    rw [getElem?_pairingLeftCusp pos p (by omega), shiftUp2_def]; split_ifs <;> try omega
    · rfl
    · simp [show k + 2 - 2 = k by omega]
  simp only [interlaceTerm, gq]
  cases p[i]? <;> cases p[j]? <;> simp [shiftUp2_lt_iff]

private theorem interlaceMod2_rightCusp {n pos : ℕ} {p p' : List ℕ}
    (hP : SlicePairing n p) (hp : pairingRightCusp pos p = some p') :
    interlaceMod2 (n - 2) p' = interlaceMod2 n p := by
  have hlen := ((slicePairing_def n p).mp hP).1
  have hc : p[pos]? = some (pos + 1) ∧ p[pos + 1]? = some pos := by
    simp only [pairingRightCusp_def] at hp; split_ifs at hp with hc; exact hc
  have hlt : pos + 1 < n := hlen ▸ (List.getElem?_eq_some_iff.mp hc.2).1
  have h := interlaceMod2_leftCusp (slicePairing_rightCusp hP hp) (show pos ≤ n - 2 by omega)
  rw [show n - 2 + 2 = n by omega, pairingLeftCusp_of_rightCusp hP hp] at h; exact h.symm

private def fin4Tuple {α : Type*} (x0 x1 x2 x3 : α) : Fin 4 → α
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x3

private theorem four_pt_zmod2_fin4 :
    ∀ (p0 p1 a b : Fin 4), p1.1 = p0.1 + 1 → a ≠ p0 → a ≠ p1 → b ≠ p0 → b ≠ p1 → a ≠ b →
      let v := fin4Tuple p0 p1 a b
      let w := fin4Tuple a b p0 p1
      let sw : Fin 4 → Fin 4 := fun x => if x = p0 then p1 else if x = p1 then p0 else x
      (∑ i : Fin 4, ∑ j : Fin 4,
        ((if sw (v i) < sw (v j) ∧ sw (v j) < sw (w i) ∧ sw (w i) < sw (w j)
          then (1 : ZMod 2) else 0) -
         (if v i < v j ∧ v j < w i ∧ w i < w j then (1 : ZMod 2) else 0))) = 1 := by
  decide

private theorem four_pt_zmod2_nat (pos a b : ℕ)
    (ha0 : a ≠ pos) (ha1 : a ≠ pos + 1) (hb0 : b ≠ pos) (hb1 : b ≠ pos + 1) (hab : a ≠ b) :
    let v := fin4Tuple pos (pos + 1) a b
    let w := fin4Tuple a b pos (pos + 1)
    (∑ i : Fin 4, ∑ j : Fin 4,
      ((if swapAdj pos (v i) < swapAdj pos (v j) ∧ swapAdj pos (v j) < swapAdj pos (w i) ∧
          swapAdj pos (w i) < swapAdj pos (w j) then (1 : ZMod 2) else 0) -
       (if v i < v j ∧ v j < w i ∧ w i < w j then (1 : ZMod 2) else 0))) = 1 := by
  have hred : ∀ (p0 p1 ra rb : Fin 4), p1.1 = p0.1 + 1 → ra ≠ p0 → ra ≠ p1 → rb ≠ p0 → rb ≠ p1 →
      ra ≠ rb →
      (∀ i j : Fin 4, (fin4Tuple pos (pos + 1) a b i < fin4Tuple pos (pos + 1) a b j ↔
        fin4Tuple p0 p1 ra rb i < fin4Tuple p0 p1 ra rb j)) →
      (let v := fin4Tuple pos (pos + 1) a b
       let w := fin4Tuple a b pos (pos + 1)
       (∑ i : Fin 4, ∑ j : Fin 4,
         ((if swapAdj pos (v i) < swapAdj pos (v j) ∧ swapAdj pos (v j) < swapAdj pos (w i) ∧
             swapAdj pos (w i) < swapAdj pos (w j) then (1 : ZMod 2) else 0) -
          (if v i < v j ∧ v j < w i ∧ w i < w j then (1 : ZMod 2) else 0))) = 1) := by
    intro p0 p1 ra rb hp1 hra0 hra1 hrb0 hrb1 hrab hord
    let π : Fin 4 → Fin 4 := fin4Tuple 2 3 0 1
    let σ : Fin 4 → Fin 4 := fin4Tuple 1 0 2 3
    have hv_w : ∀ k : Fin 4, fin4Tuple a b pos (pos + 1) k =
        fin4Tuple pos (pos + 1) a b (π k) := fun k => by fin_cases k <;> rfl
    have hvf_w : ∀ k : Fin 4, fin4Tuple ra rb p0 p1 k =
        fin4Tuple p0 p1 ra rb (π k) := fun k => by fin_cases k <;> rfl
    have hsw_v : ∀ k : Fin 4, swapAdj pos (fin4Tuple pos (pos + 1) a b k) =
        fin4Tuple pos (pos + 1) a b (σ k) := fun k => by
      fin_cases k
      · exact swapAdj_left pos
      · exact swapAdj_right pos
      · simp only [fin4Tuple, σ]; rw [swapAdj_def]; split_ifs <;> omega
      · simp only [fin4Tuple, σ]; rw [swapAdj_def]; split_ifs <;> omega
    have hswf_v : ∀ k : Fin 4,
        (fun x => if x = p0 then p1 else if x = p1 then p0 else x)
          (fin4Tuple p0 p1 ra rb k) = fin4Tuple p0 p1 ra rb (σ k) := fun k => by
      fin_cases k <;> simp [fin4Tuple, σ, hra0, hra1, hrb0, hrb1]
    have hsum_eq :
        (∑ i : Fin 4, ∑ j : Fin 4,
          ((if swapAdj pos (fin4Tuple pos (pos + 1) a b i) <
              swapAdj pos (fin4Tuple pos (pos + 1) a b j) ∧
            swapAdj pos (fin4Tuple pos (pos + 1) a b j) <
              swapAdj pos (fin4Tuple a b pos (pos + 1) i) ∧
            swapAdj pos (fin4Tuple a b pos (pos + 1) i) <
              swapAdj pos (fin4Tuple a b pos (pos + 1) j) then (1 : ZMod 2) else 0) -
          (if fin4Tuple pos (pos + 1) a b i < fin4Tuple pos (pos + 1) a b j ∧
            fin4Tuple pos (pos + 1) a b j < fin4Tuple a b pos (pos + 1) i ∧
            fin4Tuple a b pos (pos + 1) i < fin4Tuple a b pos (pos + 1) j
            then (1 : ZMod 2) else 0))) =
        (∑ i : Fin 4, ∑ j : Fin 4,
          let v := fin4Tuple p0 p1 ra rb
          let w := fin4Tuple ra rb p0 p1
          let sw : Fin 4 → Fin 4 := fun x => if x = p0 then p1 else if x = p1 then p0 else x
          ((if sw (v i) < sw (v j) ∧ sw (v j) < sw (w i) ∧ sw (w i) < sw (w j)
            then (1 : ZMod 2) else 0) -
          (if v i < v j ∧ v j < w i ∧ w i < w j then (1 : ZMod 2) else 0))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [hv_w, hvf_w, hsw_v, hswf_v, hord]
    exact hsum_eq.trans (four_pt_zmod2_fin4 p0 p1 ra rb hp1 hra0 hra1 hrb0 hrb1 hrab)
  by_cases ha : a < pos <;> by_cases hb : b < pos
  · by_cases hlt : a < b
    · exact hred 2 3 0 1 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        fun i j => by fin_cases i <;> fin_cases j <;> simp [fin4Tuple] <;> omega
    · exact hred 2 3 1 0 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        fun i j => by fin_cases i <;> fin_cases j <;> simp [fin4Tuple] <;> omega
  · exact hred 1 2 0 3 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      fun i j => by fin_cases i <;> fin_cases j <;> simp [fin4Tuple] <;> omega
  · exact hred 1 2 3 0 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      fun i j => by fin_cases i <;> fin_cases j <;> simp [fin4Tuple] <;> omega
  · by_cases hlt : a < b
    · exact hred 0 1 2 3 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        fun i j => by fin_cases i <;> fin_cases j <;> simp [fin4Tuple] <;> omega
    · exact hred 0 1 3 2 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        fun i j => by fin_cases i <;> fin_cases j <;> simp [fin4Tuple] <;> omega

private theorem interlaceMod2_pass {n pos a b : ℕ} {p p' : List ℕ}
    (hP : SlicePairing n p) (hp : pairingPass pos p = some p')
    (ha : p[pos]? = some a) (hb : p[pos + 1]? = some b) (hne : a ≠ pos + 1) :
    interlaceMod2 n p' = interlaceMod2 n p + 1 := by
  rcases (slicePairing_def n p).mp hP with ⟨hlen, hinv⟩
  have hlt : pos + 1 < n := hlen ▸ (List.getElem?_eq_some_iff.mp hb).1
  rcases hinv pos (by omega) with ⟨a', ha', ha_lt, ha_ne, ha_inv⟩
  rcases hinv (pos + 1) hlt with ⟨b', hb', hb_lt, hb_ne, hb_inv⟩
  rw [ha] at ha'; cases ha'; rw [hb] at hb'; cases hb'
  have hbn0 : b ≠ pos := fun e => hne (hP.inj hb (e ▸ ha_inv)).symm
  have hab : a ≠ b := fun e => by have := hP.inj ha (e ▸ hb); omega
  have hswap_range : ∀ k ∈ Finset.range n, swapAdj pos k ∈ Finset.range n := fun k hk => by
    simp only [Finset.mem_range] at hk ⊢; rw [swapAdj_def]; split_ifs <;> omega
  have hreidx : interlaceMod2 n p' =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        interlaceTerm p' (swapAdj pos i) (swapAdj pos j) := by
    simp only [interlaceMod2]
    refine Finset.sum_bij (fun i _ => swapAdj pos i) hswap_range
      (fun i₁ _ i₂ _ h => by simpa using congrArg (swapAdj pos) h)
      (fun j hj => ⟨swapAdj pos j, hswap_range j hj, swapAdj_swapAdj pos j⟩) fun i _ => ?_
    exact Finset.sum_bij (fun j _ => swapAdj pos j) hswap_range
      (fun j₁ _ j₂ _ h => by simpa using congrArg (swapAdj pos) h)
      (fun k hk => ⟨swapAdj pos k, hswap_range k hk, swapAdj_swapAdj pos k⟩)
      fun _ _ => by simp [swapAdj_swapAdj]
  have hsub : interlaceMod2 n p' - interlaceMod2 n p =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (interlaceTerm p' (swapAdj pos i) (swapAdj pos j) - interlaceTerm p i j) := by
    rw [hreidx, interlaceMod2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm
  let v : Fin 4 → ℕ := fin4Tuple pos (pos + 1) a b
  let w : Fin 4 → ℕ := fin4Tuple a b pos (pos + 1)
  let S : Finset ℕ := Finset.univ.image v
  have hS_sub : S ⊆ Finset.range n := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    fin_cases k <;> simp [v, fin4Tuple] <;> omega
  have hdiff_zero : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, (i ∉ S ∨ j ∉ S) →
      interlaceTerm p' (swapAdj pos i) (swapAdj pos j) - interlaceTerm p i j = 0 := by
    intro i hi j hj hout
    have hterm : interlaceTerm p' (swapAdj pos i) (swapAdj pos j) = interlaceTerm p i j := by
      simp only [interlaceTerm, getElem?_pairingPass hp, swapAdj_swapAdj]
      cases hx : p[i]? with
      | none => rfl
      | some x =>
          cases hy : p[j]? with
          | none => rfl
          | some y =>
              simp only [Option.map_some]
              have hnotS : ∀ k z, k ∉ S → p[k]? = some z →
                  k ≠ pos ∧ k ≠ pos + 1 ∧ z ≠ pos ∧ z ≠ pos + 1 := by
                intro k z hk hkz
                have h0 : k ≠ pos := fun e =>
                  hk (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, e.symm⟩)
                have h1 : k ≠ pos + 1 := fun e =>
                  hk (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, e.symm⟩)
                have h2 : z ≠ pos := fun e => hk (Finset.mem_image.mpr
                  ⟨2, Finset.mem_univ _, (hP.inj hkz (e ▸ ha_inv)).symm⟩)
                have h3 : z ≠ pos + 1 := fun e => hk (Finset.mem_image.mpr
                  ⟨3, Finset.mem_univ _, (hP.inj hkz (e ▸ hb_inv)).symm⟩)
                exact ⟨h0, h1, h2, h3⟩
              rcases hout with hiout | hjout
              · rcases hnotS i x hiout hx with ⟨hi0, hi1, hx0, hx1⟩
                have hiff : (swapAdj pos i < swapAdj pos j ∧ swapAdj pos j < swapAdj pos x ∧
                    swapAdj pos x < swapAdj pos y) ↔ (i < j ∧ j < x ∧ x < y) := by
                  rw [swapAdj_def, swapAdj_def, swapAdj_def, swapAdj_def]; split_ifs <;> omega
                simp [hiff]
              · rcases hnotS j y hjout hy with ⟨hj0, hj1, hy0, hy1⟩
                have hiff : (swapAdj pos i < swapAdj pos j ∧ swapAdj pos j < swapAdj pos x ∧
                    swapAdj pos x < swapAdj pos y) ↔ (i < j ∧ j < x ∧ x < y) := by
                  rw [swapAdj_def, swapAdj_def, swapAdj_def, swapAdj_def]; split_ifs <;> omega
                simp [hiff]
    rw [hterm, sub_self]
  have hS_eq : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (interlaceTerm p' (swapAdj pos i) (swapAdj pos j) - interlaceTerm p i j) =
      ∑ i ∈ S, ∑ j ∈ S,
        (interlaceTerm p' (swapAdj pos i) (swapAdj pos j) - interlaceTerm p i j) := by
    rw [← Finset.sum_subset hS_sub (fun i hi hiS => Finset.sum_eq_zero fun j hj =>
      hdiff_zero i hi j hj (.inl hiS))]
    exact Finset.sum_congr rfl fun i hi =>
      (Finset.sum_subset hS_sub (fun j hj hjS => hdiff_zero i (hS_sub hi) j hj (.inr hjS))).symm
  have hvinj : Function.Injective v := fun k₁ k₂ hk => by
    fin_cases k₁ <;> fin_cases k₂ <;> simp [v, fin4Tuple] at hk <;> omega
  have hpv : ∀ k : Fin 4, p[v k]? = some (w k) := fun k => by
    fin_cases k <;> simp [v, w, fin4Tuple, ha, hb, ha_inv, hb_inv]
  have h1 : interlaceMod2 n p' - interlaceMod2 n p = 1 := by
    rw [hsub, hS_eq, Finset.sum_image (fun _ _ _ _ h => hvinj h)]
    have hinner : ∀ i : Fin 4,
        ∑ j ∈ S, (interlaceTerm p' (swapAdj pos (v i)) (swapAdj pos j) - interlaceTerm p (v i) j) =
        ∑ j : Fin 4, ((if swapAdj pos (v i) < swapAdj pos (v j) ∧
            swapAdj pos (v j) < swapAdj pos (w i) ∧ swapAdj pos (w i) < swapAdj pos (w j)
            then (1 : ZMod 2) else 0) -
          (if v i < v j ∧ v j < w i ∧ w i < w j then (1 : ZMod 2) else 0)) := fun i => by
      rw [Finset.sum_image (fun _ _ _ _ h => hvinj h)]
      exact Finset.sum_congr rfl fun j _ => by
        simp [interlaceTerm, getElem?_pairingPass hp, swapAdj_swapAdj, hpv]
    simp_rw [hinner]
    exact four_pt_zmod2_nat pos a b ha_ne hne hbn0 hb_ne hab
  exact eq_add_of_sub_eq' h1

private theorem runNormalRuling_parity_and_pos {oriented : Bool} {s : List FrontStrandDir}
    {p p' : List ℕ} {es : List FrontEvent} {sws : List Bool} (hP : SlicePairing s.length p)
    (h : runNormalRuling oriented s p es sws = some p') :
    ∃ s', runFrontEvents s es = some s' ∧
      (interlaceMod2 s'.length p' + (rulingSwitchCount sws : ZMod 2) =
        interlaceMod2 s.length p + (frontCrossingCountList es : ZMod 2)) ∧
      (oriented = true →
        2 * (rulingSwitchCount sws : ℤ) ≤
          (frontCrossingCountList es : ℤ) + frontWritheAux s es) := by
  induction es generalizing s p sws with
  | nil =>
      cases sws with
      | nil =>
          simp only [runNormalRuling_nil_nil, Option.some.injEq] at h; subst h
          exact ⟨s, rfl, by simp, fun _ => by simp⟩
      | cons _ _ => simp at h
  | cons e es ih =>
      cases e with
      | leftCusp pos u =>
          simp only [runNormalRuling_leftCusp] at h
          cases hs : stepFrontSlice s (.leftCusp pos u) with
          | none => rw [hs] at h; cases h
          | some s₁ =>
              rw [hs] at h
              have hlen := stepFrontSlice_length hs; dsimp at hlen
              have hP1 : SlicePairing s₁.length (pairingLeftCusp pos p) := by
                have := slicePairing_leftCusp hP (step_leftCusp_le hs)
                rwa [show s.length + 2 = s₁.length by omega] at this
              rcases ih hP1 h with ⟨s', hrun, hpar, hpos⟩
              have hint := interlaceMod2_leftCusp hP (step_leftCusp_le hs)
              rw [show s.length + 2 = s₁.length by omega] at hint
              refine ⟨s', by rw [runFrontEvents_cons, hs]; exact hrun, ?_, fun hori => ?_⟩
              · simp only [frontCrossingCountList_cons_leftCusp]; rw [hpar, hint]
              · simp only [frontCrossingCountList_cons_leftCusp, frontWritheAux_cons_leftCusp, hs]
                exact hpos hori
      | rightCusp pos u =>
          simp only [runNormalRuling_rightCusp] at h
          cases hs : stepFrontSlice s (.rightCusp pos u) with
          | none => rw [hs] at h; cases h
          | some s₁ =>
              cases hp : pairingRightCusp pos p with
              | none => rw [hs, hp] at h; cases h
              | some p₁ =>
                  rw [hs, hp] at h
                  have hlen := stepFrontSlice_length hs; dsimp at hlen
                  have hP1 : SlicePairing s₁.length p₁ := by
                    have := slicePairing_rightCusp hP hp
                    rwa [show s.length - 2 = s₁.length by omega] at this
                  rcases ih hP1 h with ⟨s', hrun, hpar, hpos⟩
                  have hint := interlaceMod2_rightCusp hP hp
                  rw [show s.length - 2 = s₁.length by omega] at hint
                  refine ⟨s', by rw [runFrontEvents_cons, hs]; exact hrun, ?_, fun hori => ?_⟩
                  · simp only [frontCrossingCountList_cons_rightCusp]; rw [hpar, hint]
                  · simp only [frontCrossingCountList_cons_rightCusp,
                      frontWritheAux_cons_rightCusp, hs]
                    exact hpos hori
      | crossing pos =>
          cases sws with
          | nil => simp at h
          | cons sw rest =>
              simp only [runNormalRuling_crossing_cons] at h
              cases hs : stepFrontSlice s (.crossing pos) with
              | none => rw [hs] at h; cases h
              | some s₁ =>
                  cases hp : stepCrossingPairing oriented s p pos sw with
                  | none => rw [hs, hp] at h; cases h
                  | some p₁ =>
                      rw [hs, hp] at h
                      have hlen := stepFrontSlice_length hs; dsimp at hlen
                      have hP1 : SlicePairing s₁.length p₁ := by
                        have := slicePairing_stepCrossing hP hp
                        rwa [show s.length = s₁.length by omega] at this
                      rcases ih hP1 h with ⟨s', hrun, hpar, hpos⟩
                      refine ⟨s', by rw [runFrontEvents_cons, hs]; exact hrun, ?_, fun hori => ?_⟩
                      · cases sw with
                        | true =>
                            have hp1 : p₁ = p := by
                              simp only [stepCrossingPairing_def, ↓reduceIte] at hp
                              cases g1 : s[pos]? <;> cases g2 : s[pos + 1]? <;>
                                cases g3 : p[pos]? <;> cases g4 : p[pos + 1]? <;>
                                simp only [g1, g2, g3, g4] at hp <;> try cases hp
                              split_ifs at hp; cases hp; rfl
                            subst hp1
                            simp only [rulingSwitchCount_cons, ↓reduceIte,
                              frontCrossingCountList_cons_crossing, Nat.cast_add, Nat.cast_one]
                            rw [← add_assoc, hpar, show s₁.length = s.length by omega]; ring
                        | false =>
                            have hpass : pairingPass pos p = some p₁ ∧
                                ∃ a b, p[pos]? = some a ∧ p[pos + 1]? = some b ∧ a ≠ pos + 1 := by
                              simp only [stepCrossingPairing_def, Bool.false_eq_true,
                                ↓reduceIte] at hp
                              cases g1 : s[pos]? <;> cases g2 : s[pos + 1]? <;>
                                cases g3 : p[pos]? <;> cases g4 : p[pos + 1]? <;>
                                simp only [g1, g2, g3, g4] at hp <;> try cases hp
                              split_ifs at hp with hne
                              exact ⟨hp, _, _, rfl, rfl, hne⟩
                            rcases hpass with ⟨hpp, a, b, ha, hb, hne⟩
                            have hint := interlaceMod2_pass hP hpp ha hb hne
                            rw [show s₁.length = s.length by omega] at hpar
                            simp only [rulingSwitchCount_cons, Bool.false_eq_true, ↓reduceIte,
                              Nat.add_zero, frontCrossingCountList_cons_crossing, Nat.cast_add,
                              Nat.cast_one]
                            rw [hpar, hint]; ring
                      · subst hori
                        have hpos_tail := hpos rfl
                        simp only [stepCrossingPairing_def] at hp
                        cases g1 : s[pos]? <;> cases g2 : s[pos + 1]? <;>
                          cases g3 : p[pos]? <;> cases g4 : p[pos + 1]? <;>
                          simp only [g1, g2, g3, g4] at hp <;> try cases hp
                        rename_i d1 d2 a b
                        simp only [rulingSwitchCount_cons, frontCrossingCountList_cons_crossing,
                          frontWritheAux_cons_crossing, hs, g1, g2]
                        cases sw with
                        | false =>
                            have hcs : -1 ≤ frontCrossingSign d1 d2 := by
                              cases d1 <;> cases d2 <;> decide
                            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                            push_cast; linarith
                        | true =>
                            simp only [↓reduceIte] at hp
                            split_ifs at hp with hne hcond
                            have hdeq : d1 = d2 := by
                              have := (Bool.and_eq_true _ _).mp hcond; simpa using this.1
                            subst hdeq
                            have hcs : frontCrossingSign d1 d1 = 1 := by cases d1 <;> rfl
                            simp only [↓reduceIte, hcs]; push_cast; linarith

/-- In every normal ruling (graded or ungraded), the switch count has the same parity as the
total crossing count of `D`. -/
theorem IsNormalRuling.switchCount_modEq_crossingCount {D : LegendrianFrontDiagram}
    {switches : List Bool} (h : IsNormalRuling D switches) :
    rulingSwitchCount switches ≡ frontCrossingCount D [MOD 2] := by
  rw [isNormalRuling_def] at h
  rcases runNormalRuling_parity_and_pos (s := []) slicePairing_nil h with ⟨s', hrun, hpar, _⟩
  have hs' : s' = [] := Option.some.inj (hrun.symm.trans D.valid)
  subst hs'
  have h0 : interlaceMod2 0 [] = 0 := by simp [interlaceMod2]
  simp only [List.length_nil, h0, zero_add] at hpar
  rw [frontCrossingCount_def]
  exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp hpar

/-- Every switch in an oriented normal ruling occurs at a positive crossing, so
`2 * s(R) ≤ #crossings(D) + writhe(D)`. -/
theorem IsOrientedNormalRuling.rulingSwitchCount_le_posCrossings {D : LegendrianFrontDiagram}
    {switches : List Bool} (h : IsOrientedNormalRuling D switches) :
    2 * (rulingSwitchCount switches : ℤ) ≤ (frontCrossingCount D : ℤ) + frontWrithe D := by
  rw [isOrientedNormalRuling_def] at h
  rcases runNormalRuling_parity_and_pos (s := []) slicePairing_nil h with ⟨_, _, _, hpos⟩
  exact hpos rfl

/-- Exact genus identity for an oriented normal ruling of a Legendrian knot (`comp(D) = 1`):
`2 * rulingGenus D switches - 1 = rulingEulerDiff D switches`. -/
theorem IsOrientedNormalRuling.two_mul_rulingGenus_sub_one {D : LegendrianFrontDiagram}
    {switches : List Bool} (h : IsOrientedNormalRuling D switches)
    (hknot : frontComponentCount D = 1) :
    2 * rulingGenus D switches - 1 = rulingEulerDiff D switches := by
  have hpar := h.isNormalRuling.switchCount_modEq_crossingCount
  have hodd := tb_add_rot_odd_parity D hknot
  have hrot := h.rotationNumber_eq_zero
  rw [hrot, add_zero] at hodd
  have htb_par : frontWrithe D ≡ (frontCrossingCount D : ℤ) [ZMOD 2] := by
    have haux : ∀ s es, runFrontEvents s es ≠ none →
        frontWritheAux s es ≡ (frontCrossingCountList es : ℤ) [ZMOD 2] := by
      intro s es; induction es generalizing s with
      | nil => intro _; simp [Int.ModEq]
      | cons e es ih =>
          intro hrun
          cases e with
          | leftCusp pos u =>
              simp only [runFrontEvents_cons, frontWritheAux_cons_leftCusp,
                frontCrossingCountList_cons_leftCusp] at hrun ⊢
              cases hs : stepFrontSlice s (.leftCusp pos u) <;> simp only [hs] at hrun ⊢
              · exact absurd rfl hrun
              · exact ih _ hrun
          | rightCusp pos u =>
              simp only [runFrontEvents_cons, frontWritheAux_cons_rightCusp,
                frontCrossingCountList_cons_rightCusp] at hrun ⊢
              cases hs : stepFrontSlice s (.rightCusp pos u) <;> simp only [hs] at hrun ⊢
              · exact absurd rfl hrun
              · exact ih _ hrun
          | crossing pos =>
              simp only [runFrontEvents_cons, frontWritheAux_cons_crossing,
                frontCrossingCountList_cons_crossing] at hrun ⊢
              cases hs : stepFrontSlice s (.crossing pos) <;> simp only [hs] at hrun ⊢
              · exact absurd rfl hrun
              · rename_i s'
                have htail := ih s' hrun
                have hlt := step_crossing_lt hs
                have g1 : s[pos]? = some (s[pos]'(by omega)) := List.getElem?_eq_getElem (by omega)
                have g2 : s[pos + 1]? = some (s[pos + 1]'hlt) := List.getElem?_eq_getElem hlt
                rw [g1, g2]
                have hcs : frontCrossingSign (s[pos]'(by omega)) (s[pos + 1]'hlt) ≡
                    (1 : ℤ) [ZMOD 2] := by
                  cases s[pos]'(by omega) <;> cases s[pos + 1]'hlt <;> decide
                push_cast; rw [add_comm (frontCrossingCountList es : ℤ) 1]; exact hcs.add htail
    exact haux [] D.events (by rw [D.valid]; simp)
  have hsw_z : (rulingSwitchCount switches : ℤ) ≡ (frontCrossingCount D : ℤ) [ZMOD 2] :=
    Int.natCast_modEq_iff.mpr hpar
  have heq : rulingEulerDiff D switches ≡ thurstonBennequinNumber D [ZMOD 2] := by
    rw [rulingEulerDiff_def, thurstonBennequinNumber_def]
    exact (hsw_z.trans htb_par.symm).sub_right _
  rcases hodd with ⟨k, hk⟩
  have hmod1 : (rulingEulerDiff D switches) % 2 = 1 := by
    rw [heq, hk]; omega
  rw [rulingGenus_def, hknot]; omega

/-- Chekanov–Pushkar / Fuchs–Rutherford normal-ruling Bennequin theorem: whenever a Legendrian
knot front diagram `D` (`comp(D) = 1`) admits an oriented (2-graded) normal ruling `switches`,
its rotation number vanishes, it satisfies the Bennequin inequality
`tb(D) + |rot(D)| ≤ 2 * seifertFrontGenus(D) - 1`, its ruling Euler difference is odd
(`rulingEulerDiff D switches = 2 * rulingGenus D switches - 1`), and its ruling genus is bounded
above by the Seifert front genus (`rulingGenus D switches ≤ seifertFrontGenus D`). -/
theorem chekanovNormalRuling_implies_bennequin {D : LegendrianFrontDiagram} {switches : List Bool}
    (h : IsOrientedNormalRuling D switches) (hknot : frontComponentCount D = 1) :
    rotationNumber D = 0 ∧
      thurstonBennequinNumber D + |rotationNumber D| ≤ 2 * seifertFrontGenus D - 1 ∧
      rulingEulerDiff D switches = 2 * rulingGenus D switches - 1 ∧
      rulingGenus D switches ≤ seifertFrontGenus D := by
  have hrot := h.rotationNumber_eq_zero
  have hben := tb_add_abs_rot_le_two_mul_seifertFrontGenus_sub_one D hknot
  have hrg := h.two_mul_rulingGenus_sub_one hknot
  have hpos := h.rulingSwitchCount_le_posCrossings
  have hseif := two_mul_seifertCircleCount_le D
  have hsg := two_mul_seifertFrontGenus_sub_one D hknot
  refine ⟨hrot, hben, hrg.symm, ?_⟩
  rw [rulingEulerDiff_def] at hrg; omega

end KnotTheory.LegendrianHyperbolicRandom
