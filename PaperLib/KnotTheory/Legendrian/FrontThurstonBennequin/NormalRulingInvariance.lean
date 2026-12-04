/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.LegendrianNormalRulings

import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.NormalRulingMoves
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Legendrian Reidemeister Invariance of Chekanov–Pushkar Normal Rulings

This module proves the exact Chekanov–Pushkar / Fuchs–Rutherford Legendrian Reidemeister
invariance (LR1, LR2, LR3) and Legendrian front-isotopy invariance of normal ruling counts and
ruling polynomials (both ungraded and oriented / 2-graded) under standard Lean axioms, building
on `LegendrianNormalRulings` and `NormalRulingMoves`:

* Local ruling-polynomial prefix congruence (`rulingPolyAux_prefix_congr`) and exact local LR3
  invariance via order-preserving 9-strand compression and finite `S₃` case verification.
* Public invariance theorems under `LegendrianReidemeisterMove` and `LegendrianFrontIsotopic`:
  `ungradedRulingPolyCoeff_legendrianReidemeister_inv`,
  `orientedRulingPolyCoeff_legendrianReidemeister_inv`,
  `normalRulingCount_legendrianReidemeister_inv`,
  `orientedNormalRulingCount_legendrianReidemeister_inv`, and their front-isotopy counterparts.
* Concrete LR1 witness: `kinkedUnknotFront`, proved isotopic to `standardUnknotFront` with
  identical ruling polynomial and ruling count `1`.
-/

public section

namespace KnotTheory.LegendrianHyperbolicRandom

/-! ### Section 1: Ruling-Polynomial Prefix Congruence -/

private def rulingPolyAux (oriented : Bool) (s : List FrontStrandDir) (p : List ℕ)
    (es : List FrontEvent) (k : ℤ) : ℕ :=
  (normalRulingsAux oriented s p es).countP fun sw => decide ((rulingSwitchCount sw : ℤ) = k)

private theorem rulingPolyAux_prefix_congr (oriented : Bool) (pre es₁ es₂ : List FrontEvent)
    (δ : ℤ) (s : List FrontStrandDir) (p : List ℕ) (hP : SlicePairing s.length p)
    (hloc : ∀ s' p', SlicePairing s'.length p' → runFrontEvents s pre = some s' →
      ∀ k : ℤ, rulingPolyAux oriented s' p' es₁ k = rulingPolyAux oriented s' p' es₂ (k + δ)) :
    ∀ k : ℤ, rulingPolyAux oriented s p (pre ++ es₁) k =
      rulingPolyAux oriented s p (pre ++ es₂) (k + δ) := by
  induction pre generalizing s p with
  | nil => intro k; exact hloc s p hP (runFrontEvents_nil s) k
  | cons e pre ih =>
      intro k
      have hloc' : ∀ s₁, stepFrontSlice s e = some s₁ → ∀ s' p', SlicePairing s'.length p' →
          runFrontEvents s₁ pre = some s' → ∀ k' : ℤ, rulingPolyAux oriented s' p' es₁ k' =
            rulingPolyAux oriented s' p' es₂ (k' + δ) := fun s₁ hs s' p' hP' hr =>
        hloc s' p' hP' (by rw [runFrontEvents_cons, hs]; exact hr)
      cases e with
      | leftCusp pos u =>
          simp only [rulingPolyAux, List.cons_append, normalRulingsAux_leftCusp]
          cases hs : stepFrontSlice s (.leftCusp pos u) with
          | none => simp
          | some s₁ =>
              have hlen := stepFrontSlice_length hs; dsimp at hlen
              have hP1 : SlicePairing s₁.length (pairingLeftCusp pos p) := by
                have := slicePairing_leftCusp hP (step_leftCusp_le hs)
                rwa [show s.length + 2 = s₁.length by omega] at this
              exact ih s₁ _ hP1 (hloc' s₁ hs) k
      | rightCusp pos u =>
          simp only [rulingPolyAux, List.cons_append, normalRulingsAux_rightCusp]
          cases hs : stepFrontSlice s (.rightCusp pos u) with
          | none => simp
          | some s₁ =>
              cases hp : pairingRightCusp pos p with
              | none => simp
              | some p₁ =>
                  have hlen := stepFrontSlice_length hs; dsimp at hlen
                  have hP1 : SlicePairing s₁.length p₁ := by
                    have := slicePairing_rightCusp hP hp
                    rwa [show s.length - 2 = s₁.length by omega] at this
                  exact ih s₁ p₁ hP1 (hloc' s₁ hs) k
      | crossing pos =>
          simp only [rulingPolyAux, List.cons_append, normalRulingsAux_crossing]
          cases hs : stepFrontSlice s (.crossing pos) with
          | none => simp
          | some s₁ =>
              have hlen := stepFrontSlice_length hs; dsimp at hlen
              have hse : s₁.length = s.length := by omega
              simp only [List.countP_append]; congr 1
              · cases hp : stepCrossingPairing oriented s p pos false with
                | none => simp
                | some p₁ =>
                    simp only [List.countP_map]
                    have hc : ∀ (L : List (List Bool)) (m : ℤ),
                        L.countP ((fun sw => decide ((rulingSwitchCount sw : ℤ) = m)) ∘
                          (false :: ·)) =
                        L.countP (fun sw => decide ((rulingSwitchCount sw : ℤ) = m)) :=
                      fun L m => List.countP_congr fun sw _ => by simp
                    rw [hc _ k, hc _ (k + δ)]
                    exact ih s₁ p₁ (hse ▸ slicePairing_stepCrossing hP hp) (hloc' s₁ hs) k
              · cases hp : stepCrossingPairing oriented s p pos true with
                | none => simp
                | some p₁ =>
                    simp only [List.countP_map]
                    have hc : ∀ (L : List (List Bool)) (m : ℤ),
                        L.countP ((fun sw => decide ((rulingSwitchCount sw : ℤ) = m)) ∘
                          (true :: ·)) =
                        L.countP (fun sw => decide ((rulingSwitchCount sw : ℤ) = m - 1)) :=
                      fun L m => List.countP_congr fun sw _ => by
                        simp only [Function.comp_apply, rulingSwitchCount_cons, ↓reduceIte,
                          Nat.cast_add, Nat.cast_one, decide_eq_true_eq]; omega
                    rw [hc _ k, hc _ (k + δ), show k + δ - 1 = (k - 1) + δ by omega]
                    exact ih s₁ p₁ (hse ▸ slicePairing_stepCrossing hP hp) (hloc' s₁ hs) (k - 1)

/-! ### Section 2: Local LR3 Invariance via Order-Preserving 9-Strand Compression -/

private theorem pairingPass_exists_inv {p : List ℕ} {pos a b : ℕ}
    (ha : p[pos]? = some a) (hb : p[pos + 1]? = some b) : ∃ q, pairingPass pos p = some q :=
  ⟨_, by rw [pairingPass_def, ha, hb]⟩

private theorem swapAdj_braid (i k : ℕ) :
    swapAdj i (swapAdj (i + 1) (swapAdj i k)) =
      swapAdj (i + 1) (swapAdj i (swapAdj (i + 1) k)) := by
  have h10 : swapAdj (i + 1) i = i := by rw [swapAdj_def]; split_ifs <;> omega
  have h02 : swapAdj i (i + 2) = i + 2 := by rw [swapAdj_def]; split_ifs <;> omega
  by_cases h0 : k = i
  · subst k; rw [swapAdj_left, swapAdj_left, h02, h10, swapAdj_left, swapAdj_left]
  · by_cases h1 : k = i + 1
    · subst k; rw [swapAdj_right, h10, swapAdj_left, swapAdj_left, h02, swapAdj_right]
    · by_cases h2 : k = i + 2
      · subst k; rw [h02, swapAdj_right, swapAdj_right, h10]
      · have hfix : ∀ m, m = i ∨ m = i + 1 → swapAdj m k = k := fun m hm => by
          rw [swapAdj_def]; split_ifs <;> omega
        rw [hfix i (.inl rfl), hfix (i + 1) (.inr rfl), hfix i (.inl rfl), hfix (i + 1) (.inr rfl)]

/-- Six elements of `S₃` acting on `{i, i + 1, i + 2}`:
`0 = id`, `1 = s₀`, `2 = s₁`, `3 = s₀ s₁`, `4 = s₁ s₀`, `5 = s₀ s₁ s₀`. -/
private def s3MulSwap (j : Bool) : Fin 6 → Fin 6
  | ⟨0, _⟩ => if j then 2 else 1
  | ⟨1, _⟩ => if j then 4 else 0
  | ⟨2, _⟩ => if j then 0 else 3
  | ⟨3, _⟩ => if j then 5 else 2
  | ⟨4, _⟩ => if j then 1 else 5
  | ⟨5, _⟩ => if j then 3 else 4

private def s3Apply (i : ℕ) (π : Fin 6) (x : ℕ) : ℕ :=
  match π with
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => swapAdj i x
  | ⟨2, _⟩ => swapAdj (i + 1) x
  | ⟨3, _⟩ => swapAdj i (swapAdj (i + 1) x)
  | ⟨4, _⟩ => swapAdj (i + 1) (swapAdj i x)
  | ⟨5, _⟩ => swapAdj i (swapAdj (i + 1) (swapAdj i x))

private def s3Inv : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 5

private theorem s3Apply_swap (i : ℕ) (j : Bool) (π : Fin 6) (x : ℕ) :
    swapAdj (if j then i + 1 else i) (s3Apply i π x) = s3Apply i (s3MulSwap j π) x := by
  fin_cases π <;> cases j <;> simp only [s3Apply, s3MulSwap, ↓reduceIte, Bool.false_eq_true]
  all_goals first
    | exact swapAdj_swapAdj _ _
    | exact (swapAdj_braid i x).symm
    | (rw [swapAdj_braid i x, swapAdj_swapAdj])

private def conjS3 (i : ℕ) (π : Fin 6) (p : List ℕ) : List ℕ :=
  (List.range p.length).map fun k =>
    match p[s3Apply i (s3Inv π) k]? with
    | some v => s3Apply i π v
    | none => 0

private theorem getElem?_conjS3 {i : ℕ} {π : Fin 6} {p : List ℕ} (hi2 : i + 2 < p.length)
    (k : ℕ) : (conjS3 i π p)[k]? = (p[s3Apply i (s3Inv π) k]?).map (s3Apply i π) := by
  have hsw_lt : ∀ m x, m + 1 < p.length → (swapAdj m x < p.length ↔ x < p.length) :=
    fun m x hm => by rw [swapAdj_def]; split_ifs <;> omega
  have hlt_iff : ∀ x, s3Apply i (s3Inv π) x < p.length ↔ x < p.length := fun x => by
    fin_cases π <;> simp only [s3Apply, s3Inv, hsw_lt i _ (by omega), hsw_lt (i + 1) _ (by omega)]
  by_cases hk : k < p.length
  · have hlt' : s3Apply i (s3Inv π) k < p.length := (hlt_iff k).mpr hk
    simp only [conjS3, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      List.getElem?_eq_getElem hlt']
  · have hlt' : ¬ s3Apply i (s3Inv π) k < p.length := fun h => hk ((hlt_iff k).mp h)
    rw [List.getElem?_eq_none (by simp [conjS3]; omega),
      List.getElem?_eq_none (by omega)]; rfl

private theorem conjS3_zero (i : ℕ) (p : List ℕ) (hi2 : i + 2 < p.length) :
    conjS3 i 0 p = p := by
  have h0 : s3Apply i 0 = id := funext fun _ => rfl
  apply List.ext_getElem?; intro k
  rw [getElem?_conjS3 hi2]; simp only [s3Inv, h0, id_eq, Option.map_id]

private theorem pairingPass_conjS3 {i : ℕ} {j : Bool} {π : Fin 6} {p : List ℕ}
    (hi2 : i + 2 < p.length) :
    pairingPass (if j then i + 1 else i) (conjS3 i π p) =
      some (conjS3 i (s3MulSwap j π) p) := by
  have hlen : (conjS3 i π p).length = p.length := by simp [conjS3]
  have hpos : (if j then i + 1 else i) + 1 < (conjS3 i π p).length := by
    rw [hlen]; cases j <;> simp <;> omega
  have ha := List.getElem?_eq_getElem (show (if j then i + 1 else i) < (conjS3 i π p).length by
    omega)
  have hb := List.getElem?_eq_getElem hpos
  rcases pairingPass_exists_inv ha hb with ⟨q, hq⟩
  rw [hq]; congr 1; apply List.ext_getElem?; intro k
  rw [getElem?_pairingPass hq, getElem?_conjS3 hi2, getElem?_conjS3 hi2, Option.map_map]
  have h1 : s3Apply i (s3Inv π) (swapAdj (if j then i + 1 else i) k) =
      s3Apply i (s3Inv (s3MulSwap j π)) k := by
    fin_cases π <;> cases j <;> simp only [s3Apply, s3Inv, s3MulSwap, ↓reduceIte,
      Bool.false_eq_true]
    all_goals first
      | exact swapAdj_swapAdj _ _
      | (rw [swapAdj_swapAdj])
      | exact (swapAdj_braid i k).symm
      | (rw [← swapAdj_braid i k, swapAdj_swapAdj])
  rw [h1]; cases p[s3Apply i (s3Inv (s3MulSwap j π)) k]? with
  | none => rfl
  | some v => simp only [Option.map_some, Function.comp_def, s3Apply_swap]

private def swap9 (j : Bool) (x : Fin 9) : Fin 9 :=
  if j then
    if x = 4 then 5 else if x = 5 then 4 else x
  else
    if x = 3 then 4 else if x = 4 then 3 else x

private def simStep (oriented : Bool) (j w : Bool)
    (st : (FrontStrandDir × FrontStrandDir × FrontStrandDir) × (Fin 9 × Fin 9 × Fin 9) × Fin 6) :
    Option ((FrontStrandDir × FrontStrandDir × FrontStrandDir) ×
      (Fin 9 × Fin 9 × Fin 9) × Fin 6) :=
  let ((d0, d1, d2), (c0, c1, c2), π) := st
  if j then
    if c1.1 = 5 then none
    else if w then
      if (!oriented || decide (d1 = d2)) && isNormalSwitch 4 c1.1 c2.1 then
        some ((d0, d2, d1), (c0, c1, c2), π)
      else none
    else
      some ((d0, d2, d1), (swap9 true c0, swap9 true c2, swap9 true c1), s3MulSwap true π)
  else
    if c0.1 = 4 then none
    else if w then
      if (!oriented || decide (d0 = d1)) && isNormalSwitch 3 c0.1 c1.1 then
        some ((d1, d0, d2), (c0, c1, c2), π)
      else none
    else
      some ((d1, d0, d2), (swap9 false c1, swap9 false c0, swap9 false c2), s3MulSwap false π)

private def sim3 (oriented : Bool) (d0 d1 d2 : FrontStrandDir) (c0 c1 c2 : Fin 9)
    (startJ : Bool) (w1 w2 w3 : Bool) : Option (Fin 6) :=
  match simStep oriented startJ w1 ((d0, d1, d2), (c0, c1, c2), 0) with
  | none => none
  | some st1 =>
      match simStep oriented (!startJ) w2 st1 with
      | none => none
      | some st2 =>
          match simStep oriented startJ w3 st2 with
          | none => none
          | some st3 => some st3.2.2

private def boolCount3 (w1 w2 w3 : Bool) : Fin 4 :=
  ⟨(if w1 then 1 else 0) + (if w2 then 1 else 0) + (if w3 then 1 else 0), by
    cases w1 <;> cases w2 <;> cases w3 <;> decide⟩

private def sim3Count (oriented : Bool) (d0 d1 d2 : FrontStrandDir) (c0 c1 c2 : Fin 9)
    (startJ : Bool) (π : Fin 6) (m : Fin 4) : ℕ :=
  let ws : List (Bool × Bool × Bool) :=
    [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
     (true, false, false), (true, false, true), (true, true, false), (true, true, true)]
  ws.countP fun w =>
    decide (sim3 oriented d0 d1 d2 c0 c1 c2 startJ w.1 w.2.1 w.2.2 = some π ∧
      boolCount3 w.1 w.2.1 w.2.2 = m)

private def validLocal3 (c0 c1 c2 : Fin 9) : Bool :=
  c0 != 3 && c1 != 4 && c2 != 5 && c0 != c1 && c0 != c2 && c1 != c2 &&
  (decide (c0 = 4) == decide (c1 = 3)) &&
  (decide (c0 = 5) == decide (c2 = 3)) &&
  (decide (c1 = 5) == decide (c2 = 4))

private def sim3Profile (oriented : Bool) (d0 d1 d2 : FrontStrandDir) (c0 c1 c2 : Fin 9)
    (startJ : Bool) : List (Option (Fin 6) × Fin 4) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)].map
    fun w => (sim3 oriented d0 d1 d2 c0 c1 c2 startJ w.1 w.2.1 w.2.2, boolCount3 w.1 w.2.1 w.2.2)

private def sim3ProfileMatch (oriented : Bool) (d0 d1 d2 : FrontStrandDir)
    (c0 c1 c2 : Fin 9) : Bool :=
  let L1 := sim3Profile oriented d0 d1 d2 c0 c1 c2 false
  let L2 := sim3Profile oriented d0 d1 d2 c0 c1 c2 true
  L1.all (fun x => match x.1 with | some _ => L1.count x == L2.count x | none => true) &&
  L2.all (fun x => match x.1 with | some _ => L1.count x == L2.count x | none => true)

private theorem simStep_false_dir_indep (j w : Bool) (d0 d1 d2 e0 e1 e2 : FrontStrandDir)
    (c : Fin 9 × Fin 9 × Fin 9) (π : Fin 6) :
    (simStep false j w ((d0, d1, d2), c, π)).map Prod.snd =
      (simStep false j w ((e0, e1, e2), c, π)).map Prod.snd := by
  rcases c with ⟨c0, c1, c2⟩
  cases j <;> cases w <;> simp [simStep] <;> split_ifs <;> rfl

private theorem sim3_false_dir_indep (d0 d1 d2 : FrontStrandDir) (c0 c1 c2 : Fin 9)
    (startJ w1 w2 w3 : Bool) :
    sim3 false d0 d1 d2 c0 c1 c2 startJ w1 w2 w3 =
      sim3 false .right .right .right c0 c1 c2 startJ w1 w2 w3 := by
  simp only [sim3]
  have h1 := simStep_false_dir_indep startJ w1 d0 d1 d2 .right .right .right (c0, c1, c2) 0
  cases s1a : simStep false startJ w1 ((d0, d1, d2), (c0, c1, c2), 0) <;>
    cases s1b : simStep false startJ w1 ((.right, .right, .right), (c0, c1, c2), 0) <;>
    simp only [s1a, s1b, Option.map_none, Option.map_some] at h1
  · rfl
  · cases h1
  · cases h1
  · rename_i a1 b1
    rcases a1 with ⟨⟨da0, da1, da2⟩, ca, πa⟩; rcases b1 with ⟨⟨db0, db1, db2⟩, cb, πb⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
    dsimp only
    have h2 := simStep_false_dir_indep (!startJ) w2 da0 da1 da2 db0 db1 db2 ca πa
    cases s2a : simStep false (!startJ) w2 ((da0, da1, da2), ca, πa) <;>
      cases s2b : simStep false (!startJ) w2 ((db0, db1, db2), ca, πa) <;>
      simp only [s2a, s2b, Option.map_none, Option.map_some] at h2
    · rfl
    · cases h2
    · cases h2
    · rename_i a2 b2; rcases a2 with ⟨⟨da0', da1', da2'⟩, ca', πa'⟩
      rcases b2 with ⟨⟨db0', db1', db2'⟩, cb', πb'⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
      dsimp only
      have h3 := simStep_false_dir_indep startJ w3 da0' da1' da2' db0' db1' db2' ca' πa'
      cases s3a : simStep false startJ w3 ((da0', da1', da2'), ca', πa') <;>
        cases s3b : simStep false startJ w3 ((db0', db1', db2'), ca', πa') <;>
        simp only [s3a, s3b, Option.map_none, Option.map_some] at h3
      · rfl
      · cases h3
      · cases h3
      · rename_i a3 b3; simp only [Option.some.injEq] at h3
        dsimp only; exact congrArg (some ∘ Prod.snd) h3

private theorem simStep_flip (j w : Bool) (d0 d1 d2 : FrontStrandDir)
    (c : Fin 9 × Fin 9 × Fin 9) (π : Fin 6) :
    (simStep true j w ((d0.flip, d1.flip, d2.flip), c, π)) =
      (simStep true j w ((d0, d1, d2), c, π)).map
        fun ⟨⟨e0, e1, e2⟩, c', π'⟩ => ((e0.flip, e1.flip, e2.flip), c', π') := by
  rcases c with ⟨c0, c1, c2⟩
  cases j <;> cases w <;> cases d0 <;> cases d1 <;> cases d2 <;>
    simp [simStep] <;> split_ifs <;> rfl

private theorem sim3_true_flip (d0 d1 d2 : FrontStrandDir) (c0 c1 c2 : Fin 9)
    (startJ w1 w2 w3 : Bool) :
    sim3 true d0.flip d1.flip d2.flip c0 c1 c2 startJ w1 w2 w3 =
      sim3 true d0 d1 d2 c0 c1 c2 startJ w1 w2 w3 := by
  simp only [sim3, simStep_flip]
  cases simStep true startJ w1 ((d0, d1, d2), (c0, c1, c2), 0) with
  | none => rfl
  | some st1 =>
      rcases st1 with ⟨⟨e0, e1, e2⟩, c1', π1⟩
      simp only [Option.map_some, simStep_flip]
      cases simStep true (!startJ) w2 ((e0, e1, e2), c1', π1) with
      | none => rfl
      | some st2 =>
          rcases st2 with ⟨⟨f0, f1, f2⟩, c2', π2⟩
          simp only [Option.map_some, simStep_flip]
          cases simStep true startJ w3 ((f0, f1, f2), c2', π2) <;> rfl

private theorem sim3ProfileMatch_false :
    ∀ c0 c1 c2 : Fin 9, validLocal3 c0 c1 c2 = true →
      sim3ProfileMatch false .right .right .right c0 c1 c2 = true := by decide

private theorem sim3ProfileMatch_true_rrr :
    ∀ c0 c1 c2 : Fin 9, validLocal3 c0 c1 c2 = true →
      sim3ProfileMatch true .right .right .right c0 c1 c2 = true := by decide

private theorem sim3ProfileMatch_true_rrl :
    ∀ c0 c1 c2 : Fin 9, validLocal3 c0 c1 c2 = true →
      sim3ProfileMatch true .right .right .left c0 c1 c2 = true := by decide

private theorem sim3ProfileMatch_true_rlr :
    ∀ c0 c1 c2 : Fin 9, validLocal3 c0 c1 c2 = true →
      sim3ProfileMatch true .right .left .right c0 c1 c2 = true := by decide

private theorem sim3ProfileMatch_true_rll :
    ∀ c0 c1 c2 : Fin 9, validLocal3 c0 c1 c2 = true →
      sim3ProfileMatch true .right .left .left c0 c1 c2 = true := by decide

private theorem sim3Count_of_profileMatch {oriented : Bool} {d0 d1 d2 : FrontStrandDir}
    {c0 c1 c2 : Fin 9} (hm : sim3ProfileMatch oriented d0 d1 d2 c0 c1 c2 = true)
    (π : Fin 6) (m : Fin 4) :
    sim3Count oriented d0 d1 d2 c0 c1 c2 false π m =
      sim3Count oriented d0 d1 d2 c0 c1 c2 true π m := by
  have hcnt : ∀ startJ, sim3Count oriented d0 d1 d2 c0 c1 c2 startJ π m =
      (sim3Profile oriented d0 d1 d2 c0 c1 c2 startJ).count (some π, m) := fun startJ => by
    simp only [sim3Count, sim3Profile, List.count, List.countP_map]
    refine List.countP_congr fun w _ => ?_
    simp only [Function.comp_apply, beq_iff_eq, Prod.mk.injEq, decide_eq_true_eq]
  rw [hcnt false, hcnt true]
  simp only [sim3ProfileMatch, Bool.and_eq_true, List.all_eq_true] at hm
  set L1 := sim3Profile oriented d0 d1 d2 c0 c1 c2 false
  set L2 := sim3Profile oriented d0 d1 d2 c0 c1 c2 true
  by_cases h1 : (some π, m) ∈ L1
  · simpa using hm.1 _ h1
  · by_cases h2 : (some π, m) ∈ L2
    · simpa using hm.2 _ h2
    · rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]

private theorem sim3Count_eq_all :
    ∀ (oriented : Bool) (d0 d1 d2 : FrontStrandDir) (c0 c1 c2 : Fin 9),
      validLocal3 c0 c1 c2 = true →
      ∀ (π : Fin 6) (m : Fin 4),
        sim3Count oriented d0 d1 d2 c0 c1 c2 false π m =
          sim3Count oriented d0 d1 d2 c0 c1 c2 true π m := by
  intro oriented d0 d1 d2 c0 c1 c2 hv π m
  cases oriented with
  | false =>
      have h : ∀ startJ, sim3Count false d0 d1 d2 c0 c1 c2 startJ π m =
          sim3Count false .right .right .right c0 c1 c2 startJ π m := fun startJ => by
        simp only [sim3Count, sim3_false_dir_indep]
      rw [h false, h true]
      exact sim3Count_of_profileMatch (sim3ProfileMatch_false c0 c1 c2 hv) π m
  | true =>
      have hflip : ∀ e0 e1 e2 startJ,
          sim3Count true e0.flip e1.flip e2.flip c0 c1 c2 startJ π m =
            sim3Count true e0 e1 e2 c0 c1 c2 startJ π m := fun e0 e1 e2 startJ => by
        simp only [sim3Count, sim3_true_flip]
      cases d0 <;> cases d1 <;> cases d2
      · exact sim3Count_of_profileMatch (sim3ProfileMatch_true_rrr c0 c1 c2 hv) π m
      · exact sim3Count_of_profileMatch (sim3ProfileMatch_true_rrl c0 c1 c2 hv) π m
      · exact sim3Count_of_profileMatch (sim3ProfileMatch_true_rlr c0 c1 c2 hv) π m
      · exact sim3Count_of_profileMatch (sim3ProfileMatch_true_rll c0 c1 c2 hv) π m
      · exact (hflip .right .left .left false).trans
          ((sim3Count_of_profileMatch (sim3ProfileMatch_true_rll c0 c1 c2 hv) π m).trans
            (hflip .right .left .left true).symm)
      · exact (hflip .right .left .right false).trans
          ((sim3Count_of_profileMatch (sim3ProfileMatch_true_rlr c0 c1 c2 hv) π m).trans
            (hflip .right .left .right true).symm)
      · exact (hflip .right .right .left false).trans
          ((sim3Count_of_profileMatch (sim3ProfileMatch_true_rrl c0 c1 c2 hv) π m).trans
            (hflip .right .right .left true).symm)
      · exact (hflip .right .right .right false).trans
          ((sim3Count_of_profileMatch (sim3ProfileMatch_true_rrr c0 c1 c2 hv) π m).trans
            (hflip .right .right .right true).symm)

private def compress3 (i a b c x : ℕ) : Fin 9 :=
  if x = i then 3
  else if x = i + 1 then 4
  else if x = i + 2 then 5
  else if x < i then
    ⟨min 2 ((if a < x then 1 else 0) + (if b < x then 1 else 0) + (if c < x then 1 else 0)),
      by omega⟩
  else
    ⟨6 + min 2 ((if i + 2 < a ∧ a < x then 1 else 0) +
      (if i + 2 < b ∧ b < x then 1 else 0) + (if i + 2 < c ∧ c < x then 1 else 0)), by omega⟩

private theorem compress3_val_lt {i a b c x y : ℕ}
    (hx : x = i ∨ x = i + 1 ∨ x = i + 2 ∨ x = a ∨ x = b ∨ x = c)
    (hy : y = i ∨ y = i + 1 ∨ y = i + 2 ∨ y = a ∨ y = b ∨ y = c) :
    (compress3 i a b c x).1 < (compress3 i a b c y).1 ↔ x < y := by
  have hlt_lt : ∀ u, u < i → (compress3 i a b c u).1 < 3 := fun u hu => by
    simp only [compress3, show u ≠ i by omega, show u ≠ i + 1 by omega,
      show u ≠ i + 2 by omega, hu, ↓reduceIte]; omega
  have hgt_gt : ∀ u, i + 2 < u → 6 ≤ (compress3 i a b c u).1 := fun u hu => by
    simp only [compress3, show u ≠ i by omega, show u ≠ i + 1 by omega,
      show u ≠ i + 2 by omega, show ¬ u < i by omega, ↓reduceIte]; omega
  have h3 : (compress3 i a b c i).1 = 3 := by simp [compress3]
  have h4 : (compress3 i a b c (i + 1)).1 = 4 := by simp [compress3]
  have h5 : (compress3 i a b c (i + 2)).1 = 5 := by simp [compress3]
  have hlt_b : ∀ u v, u < i → v < i → (u = a ∨ u = b ∨ u = c) → (v = a ∨ v = b ∨ v = c) →
      ((compress3 i a b c u).1 < (compress3 i a b c v).1 ↔ u < v) := by
    intro u v hu1 hv1 hu hv
    simp only [compress3, show u ≠ i by omega, show u ≠ i + 1 by omega,
      show u ≠ i + 2 by omega, hu1, show v ≠ i by omega, show v ≠ i + 1 by omega,
      show v ≠ i + 2 by omega, hv1, ↓reduceIte]
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      split_ifs <;> omega
  have hlt_a : ∀ u v, i + 2 < u → i + 2 < v → (u = a ∨ u = b ∨ u = c) →
      (v = a ∨ v = b ∨ v = c) →
      ((compress3 i a b c u).1 < (compress3 i a b c v).1 ↔ u < v) := by
    intro u v hu2 hv2 hu hv
    simp only [compress3, show u ≠ i by omega, show u ≠ i + 1 by omega,
      show u ≠ i + 2 by omega, show ¬ u < i by omega, show v ≠ i by omega,
      show v ≠ i + 1 by omega, show v ≠ i + 2 by omega, show ¬ v < i by omega, ↓reduceIte]
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      split_ifs <;> omega
  rcases lt_trichotomy x i with hxlt | hxi | hxgt
  · rcases lt_trichotomy y i with hylt | hyi | hygt
    · exact hlt_b x y hxlt hylt
        (by rcases hx with h | h | h | h <;> omega)
        (by rcases hy with h | h | h | h <;> omega)
    · subst y; have := hlt_lt x hxlt; rw [h3]; omega
    · rcases eq_or_ne y (i + 1) with rfl | hy1
      · have := hlt_lt x hxlt; rw [h4]; omega
      · rcases eq_or_ne y (i + 2) with rfl | hy2
        · have := hlt_lt x hxlt; rw [h5]; omega
        · have := hlt_lt x hxlt; have := hgt_gt y (by omega); omega
  · subst x
    rcases lt_trichotomy y i with hylt | hyi | hygt
    · have := hlt_lt y hylt; rw [h3]; omega
    · subst y; simp
    · rcases eq_or_ne y (i + 1) with rfl | hy1
      · rw [h3, h4]; omega
      · rcases eq_or_ne y (i + 2) with rfl | hy2
        · rw [h3, h5]; omega
        · have := hgt_gt y (by omega); rw [h3]; omega
  · rcases eq_or_ne x (i + 1) with rfl | hx1
    · rcases lt_trichotomy y i with hylt | hyi | hygt
      · have := hlt_lt y hylt; rw [h4]; omega
      · subst y; rw [h4, h3]; omega
      · rcases eq_or_ne y (i + 1) with rfl | hy1
        · simp
        · rcases eq_or_ne y (i + 2) with rfl | hy2
          · rw [h4, h5]; omega
          · have := hgt_gt y (by omega); rw [h4]; omega
    · rcases eq_or_ne x (i + 2) with rfl | hx2
      · rcases lt_trichotomy y i with hylt | hyi | hygt
        · have := hlt_lt y hylt; rw [h5]; omega
        · subst y; rw [h5, h3]; omega
        · rcases eq_or_ne y (i + 1) with rfl | hy1
          · rw [h5, h4]; omega
          · rcases eq_or_ne y (i + 2) with rfl | hy2
            · simp
            · have := hgt_gt y (by omega); rw [h5]; omega
      · rcases lt_trichotomy y i with hylt | hyi | hygt
        · have := hgt_gt x (by omega); have := hlt_lt y hylt; omega
        · subst y; have := hgt_gt x (by omega); rw [h3]; omega
        · rcases eq_or_ne y (i + 1) with rfl | hy1
          · have := hgt_gt x (by omega); rw [h4]; omega
          · rcases eq_or_ne y (i + 2) with rfl | hy2
            · have := hgt_gt x (by omega); rw [h5]; omega
            · exact hlt_a x y (by omega) (by omega)
                (by rcases hx with h | h | h | h <;> omega)
                (by rcases hy with h | h | h | h <;> omega)

private theorem compress3_eq_iff {i a b c x y : ℕ}
    (hx : x = i ∨ x = i + 1 ∨ x = i + 2 ∨ x = a ∨ x = b ∨ x = c)
    (hy : y = i ∨ y = i + 1 ∨ y = i + 2 ∨ y = a ∨ y = b ∨ y = c) :
    compress3 i a b c x = compress3 i a b c y ↔ x = y := by
  constructor
  · intro h
    have heq : (compress3 i a b c x).1 = (compress3 i a b c y).1 := congrArg Fin.val h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact absurd ((compress3_val_lt hx hy).mpr h1) (by omega)
    · exact absurd ((compress3_val_lt hy hx).mpr h2) (by omega)
  · intro h; rw [h]

private theorem compress3_swapAdj {i a b c x : ℕ} (j : Bool)
    (hx : x = i ∨ x = i + 1 ∨ x = i + 2 ∨ x = a ∨ x = b ∨ x = c) :
    compress3 i a b c (swapAdj (if j then i + 1 else i) x) =
      swap9 j (compress3 i a b c x) := by
  have h3 : compress3 i a b c i = 3 := by simp [compress3]
  have h4 : compress3 i a b c (i + 1) = 4 := by simp [compress3]
  have h5 : compress3 i a b c (i + 2) = 5 := by simp [compress3]
  cases j <;> simp only [↓reduceIte, Bool.false_eq_true, swap9]
  · by_cases hx0 : x = i
    · subst hx0; rw [swapAdj_left, h4, h3]; decide
    · by_cases hx1 : x = i + 1
      · subst hx1; rw [swapAdj_right, h3, h4]; decide
      · have hsw : swapAdj i x = x := by simp [swapAdj_def, hx0, hx1]
        have hn3 : compress3 i a b c x ≠ 3 := fun e =>
          hx0 ((compress3_eq_iff hx (.inl rfl)).mp (e.trans h3.symm))
        have hn4 : compress3 i a b c x ≠ 4 := fun e =>
          hx1 ((compress3_eq_iff hx (.inr (.inl rfl))).mp (e.trans h4.symm))
        simp only [hsw, hn3, hn4, ↓reduceIte]
  · by_cases hx1 : x = i + 1
    · subst hx1; rw [swapAdj_left, h5, h4]; decide
    · by_cases hx2 : x = i + 2
      · subst hx2; rw [swapAdj_right, h4, h5]; decide
      · have hsw : swapAdj (i + 1) x = x := by simp [swapAdj_def, hx1, hx2]
        have hn4 : compress3 i a b c x ≠ 4 := fun e =>
          hx1 ((compress3_eq_iff hx (.inr (.inl rfl))).mp (e.trans h4.symm))
        have hn5 : compress3 i a b c x ≠ 5 := fun e =>
          hx2 ((compress3_eq_iff hx (.inr (.inr (.inl rfl)))).mp (e.trans h5.symm))
        simp only [hsw, hn4, hn5, ↓reduceIte]

private theorem isNormalSwitch_compress3 {i a b c x y : ℕ} (j : Bool)
    (hx : x = i ∨ x = i + 1 ∨ x = i + 2 ∨ x = a ∨ x = b ∨ x = c)
    (hy : y = i ∨ y = i + 1 ∨ y = i + 2 ∨ y = a ∨ y = b ∨ y = c) :
    isNormalSwitch (if j then i + 1 else i) x y =
      isNormalSwitch (if j then 4 else 3) (compress3 i a b c x).1 (compress3 i a b c y).1 := by
  have h3 : (compress3 i a b c i).1 = 3 := by simp [compress3]
  have h4 : (compress3 i a b c (i + 1)).1 = 4 := by simp [compress3]
  have h5 : (compress3 i a b c (i + 2)).1 = 5 := by simp [compress3]
  cases j <;> simp only [↓reduceIte, Bool.false_eq_true, isNormalSwitch_def, decide_eq_decide]
  · rw [show (3 : ℕ) + 1 = 4 from rfl, ← h3, ← h4,
      compress3_val_lt hx (.inl rfl), compress3_val_lt (.inr (.inl rfl)) hy,
      compress3_val_lt hy hx]
  · rw [show (4 : ℕ) + 1 = 5 from rfl, show i + 1 + 1 = i + 2 by omega, ← h4, ← h5,
      compress3_val_lt hx (.inr (.inl rfl)), compress3_val_lt (.inr (.inr (.inl rfl))) hy,
      compress3_val_lt hy hx]

private theorem eval_crossing_simStep {oriented : Bool} {i a b c : ℕ}
    {s s' : List FrontStrandDir} {p : List ℕ} {π : Fin 6} {j w : Bool}
    {d0 d1 d2 : FrontStrandDir} {x0 x1 x2 : ℕ}
    (hi2 : i + 2 < s.length) (hp_len : p.length = s.length)
    (hs : stepFrontSlice s (.crossing (if j then i + 1 else i)) = some s')
    (hd0 : s[i]? = some d0) (hd1 : s[i + 1]? = some d1) (hd2 : s[i + 2]? = some d2)
    (hq0 : (conjS3 i π p)[i]? = some x0) (hq1 : (conjS3 i π p)[i + 1]? = some x1)
    (hq2 : (conjS3 i π p)[i + 2]? = some x2)
    (hx0 : x0 = i ∨ x0 = i + 1 ∨ x0 = i + 2 ∨ x0 = a ∨ x0 = b ∨ x0 = c)
    (hx1 : x1 = i ∨ x1 = i + 1 ∨ x1 = i + 2 ∨ x1 = a ∨ x1 = b ∨ x1 = c)
    (hx2 : x2 = i ∨ x2 = i + 1 ∨ x2 = i + 2 ∨ x2 = a ∨ x2 = b ∨ x2 = c) :
    match stepCrossingPairing oriented s (conjS3 i π p) (if j then i + 1 else i) w,
        simStep oriented j w
          ((d0, d1, d2), (compress3 i a b c x0, compress3 i a b c x1, compress3 i a b c x2), π)
    with
    | none, none => True
    | some q', some ((d0', d1', d2'), (c0', c1', c2'), π') =>
        q' = conjS3 i π' p ∧
        s'[i]? = some d0' ∧ s'[i + 1]? = some d1' ∧ s'[i + 2]? = some d2' ∧
        ∃ y0 y1 y2, q'[i]? = some y0 ∧ q'[i + 1]? = some y1 ∧ q'[i + 2]? = some y2 ∧
          (y0 = i ∨ y0 = i + 1 ∨ y0 = i + 2 ∨ y0 = a ∨ y0 = b ∨ y0 = c) ∧
          (y1 = i ∨ y1 = i + 1 ∨ y1 = i + 2 ∨ y1 = a ∨ y1 = b ∨ y1 = c) ∧
          (y2 = i ∨ y2 = i + 1 ∨ y2 = i + 2 ∨ y2 = a ∨ y2 = b ∨ y2 = c) ∧
          c0' = compress3 i a b c y0 ∧ c1' = compress3 i a b c y1 ∧ c2' = compress3 i a b c y2
    | _, _ => False := by
  have hi2p : i + 2 < p.length := by omega
  have hmem_sw : ∀ x, (x = i ∨ x = i + 1 ∨ x = i + 2 ∨ x = a ∨ x = b ∨ x = c) →
      (swapAdj (if j then i + 1 else i) x = i ∨ swapAdj (if j then i + 1 else i) x = i + 1 ∨
       swapAdj (if j then i + 1 else i) x = i + 2 ∨ swapAdj (if j then i + 1 else i) x = a ∨
       swapAdj (if j then i + 1 else i) x = b ∨ swapAdj (if j then i + 1 else i) x = c) := by
    intro x hx; rw [swapAdj_def]; cases j <;> split_ifs <;> simp_all
  have h4 : (compress3 i a b c (i + 1)).1 = 4 := by simp [compress3]
  have h5 : (compress3 i a b c (i + 2)).1 = 5 := by simp [compress3]
  cases j
  · have hne_iff : (compress3 i a b c x0).1 = 4 ↔ x0 = i + 1 := by
      rw [← h4, Fin.val_eq_val, compress3_eq_iff hx0 (.inr (.inl rfl))]
    have hns := isNormalSwitch_compress3 (i := i) (a := a) (b := b) (c := c) false hx0 hx1
    simp only [Bool.false_eq_true, ↓reduceIte] at hns hs hmem_sw ⊢
    simp only [stepCrossingPairing_def, simStep, Bool.false_eq_true, ↓reduceIte, hd0, hd1, hq0, hq1,
      hne_iff, hns]
    by_cases hbad : x0 = i + 1
    · simp [hbad]
    · simp only [hbad, ↓reduceIte]
      cases w
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hpp := pairingPass_conjS3 (j := false) (π := π) hi2p
        simp only [Bool.false_eq_true, ↓reduceIte] at hpp
        rw [hpp]
        refine ⟨rfl, by rw [stepFrontSlice_getElem?_crossing hs, swapAdj_left, hd1],
          by rw [stepFrontSlice_getElem?_crossing hs, swapAdj_right, hd0],
          by rw [stepFrontSlice_getElem?_crossing hs, swapAdj_def,
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), hd2],
          swapAdj i x1, swapAdj i x0, swapAdj i x2,
          by rw [getElem?_pairingPass hpp, swapAdj_left, hq1]; rfl,
          by rw [getElem?_pairingPass hpp, swapAdj_right, hq0]; rfl,
          by rw [getElem?_pairingPass hpp, swapAdj_def, ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), hq2]; rfl,
          hmem_sw x1 hx1, hmem_sw x0 hx0, hmem_sw x2 hx2,
          (compress3_swapAdj false hx1).symm, (compress3_swapAdj false hx0).symm,
          (compress3_swapAdj false hx2).symm⟩
      · simp only [↓reduceIte]
        by_cases hok : ((!oriented || decide (d0 = d1)) &&
            isNormalSwitch 3 (compress3 i a b c x0).1 (compress3 i a b c x1).1) = true
        · simp only [hok, ↓reduceIte]
          refine ⟨trivial, by rw [stepFrontSlice_getElem?_crossing hs, swapAdj_left, hd1],
            by rw [stepFrontSlice_getElem?_crossing hs, swapAdj_right, hd0],
            by rw [stepFrontSlice_getElem?_crossing hs, swapAdj_def,
              ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), hd2],
            x0, x1, x2, hq0, hq1, hq2, hx0, hx1, hx2, rfl, rfl, rfl⟩
        · simp [hok]
  · have hne_iff : (compress3 i a b c x1).1 = 5 ↔ x1 = i + 2 := by
      rw [← h5, Fin.val_eq_val, compress3_eq_iff hx1 (.inr (.inr (.inl rfl)))]
    have hns := isNormalSwitch_compress3 (i := i) (a := a) (b := b) (c := c) true hx1 hx2
    simp only [↓reduceIte] at hns hs hmem_sw ⊢
    simp only [stepCrossingPairing_def, simStep, ↓reduceIte, hd1, hd2, hq1, hq2, hne_iff, hns]
    by_cases hbad : x1 = i + 2
    · simp [hbad]
    · simp only [hbad, ↓reduceIte]
      cases w
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hpp := pairingPass_conjS3 (j := true) (π := π) hi2p
        simp only [↓reduceIte] at hpp
        rw [hpp]
        refine ⟨rfl,
          by rw [stepFrontSlice_getElem?_crossing hs, swapAdj_def,
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), hd0],
          by rw [stepFrontSlice_getElem?_crossing hs, swapAdj_left, hd2],
          by rw [stepFrontSlice_getElem?_crossing hs, swapAdj_right, hd1],
          swapAdj (i + 1) x0, swapAdj (i + 1) x2, swapAdj (i + 1) x1,
          by rw [getElem?_pairingPass hpp, swapAdj_def, ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), hq0]; rfl,
          by rw [getElem?_pairingPass hpp, swapAdj_left, hq2]; rfl,
          by rw [getElem?_pairingPass hpp, swapAdj_right, hq1]; rfl,
          hmem_sw x0 hx0, hmem_sw x2 hx2, hmem_sw x1 hx1,
          (compress3_swapAdj true hx0).symm, (compress3_swapAdj true hx2).symm,
          (compress3_swapAdj true hx1).symm⟩
      · simp only [↓reduceIte]
        by_cases hok : ((!oriented || decide (d1 = d2)) &&
            isNormalSwitch 4 (compress3 i a b c x1).1 (compress3 i a b c x2).1) = true
        · simp only [hok, ↓reduceIte]
          refine ⟨trivial,
            by rw [stepFrontSlice_getElem?_crossing hs, swapAdj_def,
              ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), hd0],
            by rw [stepFrontSlice_getElem?_crossing hs, swapAdj_left, hd2],
            by rw [stepFrontSlice_getElem?_crossing hs, swapAdj_right, hd1],
            x0, x1, x2, hq0, hq1, hq2, hx0, hx1, hx2, rfl, rfl, rfl⟩
        · simp [hok]

private def optEval {α : Type*} (o : Option α) (f : α → ℕ) : ℕ :=
  match o with
  | some a => f a
  | none => 0

private theorem optEval_bind {α β : Type*} (o : Option α) (g : α → Option β) (f : β → ℕ) :
    optEval (o.bind g) f = optEval o (fun a => optEval (g a) f) := by
  cases o <;> rfl

private theorem optEval_add {α : Type*} (o : Option α) (f g : α → ℕ) :
    optEval o (fun a => f a + g a) = optEval o f + optEval o g := by
  cases o <;> simp [optEval]

private theorem rulingPolyAux_crossing_step (oriented : Bool) (s s' : List FrontStrandDir)
    (p : List ℕ) (pos : ℕ) (post : List FrontEvent) (k : ℤ)
    (hs : stepFrontSlice s (.crossing pos) = some s') :
    rulingPolyAux oriented s p (.crossing pos :: post) k =
      optEval (stepCrossingPairing oriented s p pos false)
        (fun p' => rulingPolyAux oriented s' p' post k) +
      optEval (stepCrossingPairing oriented s p pos true)
        (fun p' => rulingPolyAux oriented s' p' post (k - 1)) := by
  have hc : ∀ (b : Bool) (L : List (List Bool)) (m : ℤ),
      (L.map (b :: ·)).countP (fun sw => decide ((rulingSwitchCount sw : ℤ) = m)) =
        L.countP (fun sw => decide ((rulingSwitchCount sw : ℤ) = m - if b then 1 else 0)) := by
    intro b L m; rw [List.countP_map]
    refine List.countP_congr fun sw _ => ?_
    cases b <;> simp only [Function.comp_apply, rulingSwitchCount_cons, ↓reduceIte,
      Bool.false_eq_true, Nat.add_zero, Nat.cast_add, Nat.cast_one, decide_eq_true_eq] <;> omega
  simp only [rulingPolyAux, normalRulingsAux_crossing, hs, List.countP_append, optEval]
  congr 1
  · cases stepCrossingPairing oriented s p pos false with
    | none => simp
    | some p' => simpa using hc false (normalRulingsAux oriented s' p' post) k
  · cases stepCrossingPairing oriented s p pos true with
    | none => simp
    | some p' => simpa using hc true (normalRulingsAux oriented s' p' post) k

private theorem rulingPolyAux_three_cross (oriented : Bool) (s s₁ s₂ s₃ : List FrontStrandDir)
    (p : List ℕ) (pos₁ pos₂ pos₃ : ℕ) (post : List FrontEvent) (k : ℤ)
    (hs₁ : stepFrontSlice s (.crossing pos₁) = some s₁)
    (hs₂ : stepFrontSlice s₁ (.crossing pos₂) = some s₂)
    (hs₃ : stepFrontSlice s₂ (.crossing pos₃) = some s₃) :
    rulingPolyAux oriented s p (.crossing pos₁ :: .crossing pos₂ :: .crossing pos₃ :: post) k =
      let ws : List (Bool × Bool × Bool) :=
        [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
         (true, false, false), (true, false, true), (true, true, false), (true, true, true)]
      (ws.map fun w =>
        match (stepCrossingPairing oriented s p pos₁ w.1).bind fun p₁ =>
            (stepCrossingPairing oriented s₁ p₁ pos₂ w.2.1).bind fun p₂ =>
              stepCrossingPairing oriented s₂ p₂ pos₃ w.2.2 with
        | some p₃ =>
            rulingPolyAux oriented s₃ p₃ post (k - ((boolCount3 w.1 w.2.1 w.2.2).1 : ℤ))
        | none => 0).sum := by
  have hr1 := rulingPolyAux_crossing_step oriented s s₁ p pos₁
    (.crossing pos₂ :: .crossing pos₃ :: post) k hs₁
  have hr2 : ∀ q m, rulingPolyAux oriented s₁ q (.crossing pos₂ :: .crossing pos₃ :: post) m =
      optEval (stepCrossingPairing oriented s₁ q pos₂ false)
        (fun p₂ => rulingPolyAux oriented s₂ p₂ (.crossing pos₃ :: post) m) +
      optEval (stepCrossingPairing oriented s₁ q pos₂ true)
        (fun p₂ => rulingPolyAux oriented s₂ p₂ (.crossing pos₃ :: post) (m - 1)) :=
    fun q m => rulingPolyAux_crossing_step oriented s₁ s₂ q pos₂ (.crossing pos₃ :: post) m hs₂
  have hr3 : ∀ q m, rulingPolyAux oriented s₂ q (.crossing pos₃ :: post) m =
      optEval (stepCrossingPairing oriented s₂ q pos₃ false)
        (fun p₃ => rulingPolyAux oriented s₃ p₃ post m) +
      optEval (stepCrossingPairing oriented s₂ q pos₃ true)
        (fun p₃ => rulingPolyAux oriented s₃ p₃ post (m - 1)) :=
    fun q m => rulingPolyAux_crossing_step oriented s₂ s₃ q pos₃ post m hs₃
  have hopt : ∀ (o : Option (List ℕ)) (f : List ℕ → ℕ),
      (match o with | some x => f x | none => 0) = optEval o f := fun o f => by cases o <;> rfl
  simp_rw [hr1, hr2, hr3, optEval_add]
  have hsub : ∀ a b : ℤ, k - a - b = k - (a + b) := fun a b => by omega
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, boolCount3,
    Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hopt, optEval_bind]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, show ((1 + 1 : ℕ) : ℤ) = 2 by rfl,
    show ((1 + 1 + 1 : ℕ) : ℤ) = 3 by rfl, hsub, show (1 : ℤ) + 1 = 2 by omega,
    show (2 : ℤ) + 1 = 3 by omega]
  omega

private theorem list_sum_group_fin6_fin4 {α : Type*} (ws : List α)
    (f : α → Option (Fin 6)) (g : α → Fin 4) (val : Fin 6 → Fin 4 → ℕ) :
    (ws.map fun w => match f w with | some π => val π (g w) | none => 0).sum =
      ∑ π : Fin 6, ∑ m : Fin 4,
        (ws.countP fun w => decide (f w = some π ∧ g w = m)) * val π m := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
      cases hf : f w with
      | none => simp
      | some π₀ =>
          have h1 : ∀ π : Fin 6, ∀ m : Fin 4,
              (ws.countP (fun x => decide (f x = some π ∧ g x = m)) +
                if (decide (some π₀ = some π ∧ g w = m)) = true then 1 else 0) * val π m =
              ws.countP (fun x => decide (f x = some π ∧ g x = m)) * val π m +
                if π = π₀ ∧ m = g w then val π m else 0 := fun π m => by
            by_cases h : π = π₀ ∧ m = g w
            · rcases h with ⟨rfl, rfl⟩; simp [add_mul]
            · have h' : ¬ (π₀ = π ∧ g w = m) := fun ⟨e1, e2⟩ => h ⟨e1.symm, e2.symm⟩
              simp [h, h']
          simp_rw [h1, Finset.sum_add_distrib]
          have hdelta : (∑ π : Fin 6, ∑ m : Fin 4,
              if π = π₀ ∧ m = g w then val π m else 0) = val π₀ (g w) := by
            simp [ite_and]
          rw [hdelta, Nat.add_comm]

private theorem local_lr3_eq (oriented : Bool) (i : ℕ) (s s₃ : List FrontStrandDir) (p : List ℕ)
    (post : List FrontEvent) (hP : SlicePairing s.length p)
    (hr1 : runFrontEvents s [.crossing i, .crossing (i + 1), .crossing i] = some s₃)
    (hr2 : runFrontEvents s [.crossing (i + 1), .crossing i, .crossing (i + 1)] = some s₃)
    (k : ℤ) :
    rulingPolyAux oriented s p ([.crossing i, .crossing (i + 1), .crossing i] ++ post) k =
      rulingPolyAux oriented s p
        ([.crossing (i + 1), .crossing i, .crossing (i + 1)] ++ post) k := by
  rcases (slicePairing_def s.length p).mp hP with ⟨hlen, hinv⟩
  simp only [List.cons_append, List.nil_append]
  rcases run_split_one_step hr1 with ⟨s1a, ha1, hr1a⟩
  rcases run_split_one_step hr1a with ⟨s2a, ha2, hr1b⟩
  rcases run_split_one_step hr1b with ⟨s3a, ha3, hr1c⟩
  simp only [runFrontEvents_nil, Option.some.injEq] at hr1c; subst s3a
  rcases run_split_one_step hr2 with ⟨s1b, hb1, hr2a⟩
  rcases run_split_one_step hr2a with ⟨s2b, hb2, hr2b⟩
  rcases run_split_one_step hr2b with ⟨s3b, hb3, hr2c⟩
  simp only [runFrontEvents_nil, Option.some.injEq] at hr2c; subst s3b
  have hi2 : i + 2 < s.length := step_crossing_lt hb1
  have hd0 : s[i]? = some (s[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hd1 : s[i + 1]? = some (s[i + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hd2 : s[i + 2]? = some (s[i + 2]'hi2) := List.getElem?_eq_getElem hi2
  set d0 := s[i]'(by omega); set d1 := s[i + 1]'(by omega); set d2 := s[i + 2]'hi2
  rcases hinv i (by omega) with ⟨a, ha, _, ha_ne, hai⟩
  rcases hinv (i + 1) (by omega) with ⟨b, hb, _, hb_ne, hbi⟩
  rcases hinv (i + 2) hi2 with ⟨c, hc, _, hc_ne, hci⟩
  have hvalid : validLocal3 (compress3 i a b c a) (compress3 i a b c b) (compress3 i a b c c) =
      true := by
    have h3 : compress3 i a b c i = 3 := by simp [compress3]
    have h4 : compress3 i a b c (i + 1) = 4 := by simp [compress3]
    have h5 : compress3 i a b c (i + 2) = 5 := by simp [compress3]
    have hab : a ≠ b := fun e => by have := hP.inj ha (e ▸ hb); omega
    have hac : a ≠ c := fun e => by have := hP.inj ha (e ▸ hc); omega
    have hbc : b ≠ c := fun e => by have := hP.inj hb (e ▸ hc); omega
    have h01 : a = i + 1 ↔ b = i :=
      ⟨fun e => by rw [e, hb] at hai; exact Option.some.inj hai,
       fun e => by rw [e, ha] at hbi; exact Option.some.inj hbi⟩
    have h02 : a = i + 2 ↔ c = i :=
      ⟨fun e => by rw [e, hc] at hai; exact Option.some.inj hai,
       fun e => by rw [e, ha] at hci; exact Option.some.inj hci⟩
    have h12 : b = i + 2 ↔ c = i + 1 :=
      ⟨fun e => by rw [e, hc] at hbi; exact Option.some.inj hbi,
       fun e => by rw [e, hb] at hci; exact Option.some.inj hci⟩
    have hma : a = i ∨ a = i + 1 ∨ a = i + 2 ∨ a = a ∨ a = b ∨ a = c :=
      .inr (.inr (.inr (.inl rfl)))
    have hmb : b = i ∨ b = i + 1 ∨ b = i + 2 ∨ b = a ∨ b = b ∨ b = c :=
      .inr (.inr (.inr (.inr (.inl rfl))))
    have hmc : c = i ∨ c = i + 1 ∨ c = i + 2 ∨ c = a ∨ c = b ∨ c = c :=
      .inr (.inr (.inr (.inr (.inr rfl))))
    simp only [validLocal3, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_decide]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro e; exact ha_ne ((compress3_eq_iff hma (.inl rfl)).mp (e.trans h3.symm))
    · intro e; exact hb_ne ((compress3_eq_iff hmb (.inr (.inl rfl))).mp (e.trans h4.symm))
    · intro e; exact hc_ne ((compress3_eq_iff hmc (.inr (.inr (.inl rfl)))).mp (e.trans h5.symm))
    · intro e; exact hab ((compress3_eq_iff hma hmb).mp e)
    · intro e; exact hac ((compress3_eq_iff hma hmc).mp e)
    · intro e; exact hbc ((compress3_eq_iff hmb hmc).mp e)
    · rw [← h4, ← h3, compress3_eq_iff hma (.inr (.inl rfl)),
        compress3_eq_iff hmb (.inl rfl)]; exact h01
    · rw [← h5, ← h3, compress3_eq_iff hma (.inr (.inr (.inl rfl))),
        compress3_eq_iff hmc (.inl rfl)]; exact h02
    · rw [← h5, ← h4, compress3_eq_iff hmb (.inr (.inr (.inl rfl))),
        compress3_eq_iff hmc (.inr (.inl rfl))]; exact h12
  have hsim : ∀ (startJ : Bool) (s1 s2 : List FrontStrandDir)
      (h1 : stepFrontSlice s (.crossing (if startJ then i + 1 else i)) = some s1)
      (h2 : stepFrontSlice s1 (.crossing (if !startJ then i + 1 else i)) = some s2)
      (h3 : stepFrontSlice s2 (.crossing (if startJ then i + 1 else i)) = some s₃)
      (w : Bool × Bool × Bool),
      ((stepCrossingPairing oriented s p (if startJ then i + 1 else i) w.1).bind fun p₁ =>
        (stepCrossingPairing oriented s1 p₁ (if !startJ then i + 1 else i) w.2.1).bind fun p₂ =>
          stepCrossingPairing oriented s2 p₂ (if startJ then i + 1 else i) w.2.2) =
      (sim3 oriented d0 d1 d2 (compress3 i a b c a) (compress3 i a b c b) (compress3 i a b c c)
        startJ w.1 w.2.1 w.2.2).map (fun π => conjS3 i π p) := by
    intro startJ s1 s2 h1 h2 h3 w
    have hlen1 : s1.length = s.length := by have := stepFrontSlice_length h1; dsimp at this; omega
    have hlen2 : s2.length = s.length := by have := stepFrontSlice_length h2; dsimp at this; omega
    have hp0 : conjS3 i 0 p = p := conjS3_zero i p (by omega)
    have hstep1 := eval_crossing_simStep (oriented := oriented) (i := i) (a := a) (b := b) (c := c)
      (π := 0) (j := startJ) (w := w.1) hi2 hlen h1 hd0 hd1 hd2
      (hp0.symm ▸ ha) (hp0.symm ▸ hb) (hp0.symm ▸ hc)
      (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inl rfl)))))
      (.inr (.inr (.inr (.inr (.inr rfl)))))
    rw [hp0] at hstep1
    simp only [sim3]
    cases hc1 : stepCrossingPairing oriented s p (if startJ then i + 1 else i) w.1 <;>
      cases hm1 : simStep oriented startJ w.1 ((d0, d1, d2),
        (compress3 i a b c a, compress3 i a b c b, compress3 i a b c c), 0)
    · rfl
    · simp [hc1, hm1] at hstep1
    · simp [hc1, hm1] at hstep1
    · rename_i p₁ st1
      rcases st1 with ⟨⟨d0', d1', d2'⟩, ⟨c0', c1', c2'⟩, π1⟩
      simp only [hc1, hm1] at hstep1
      rcases hstep1 with ⟨rfl, hd0', hd1', hd2', y0, y1, y2, hq0', hq1', hq2', hy0, hy1, hy2,
        rfl, rfl, rfl⟩
      have hstep2 := eval_crossing_simStep (oriented := oriented) (i := i) (a := a) (b := b)
        (c := c) (π := π1) (j := !startJ) (w := w.2.1) (by omega) (by omega) h2 hd0' hd1' hd2'
        hq0' hq1' hq2' hy0 hy1 hy2
      simp only [Option.bind_some]
      cases hc2 : stepCrossingPairing oriented s1 (conjS3 i π1 p)
          (if !startJ then i + 1 else i) w.2.1 <;>
        cases hm2 : simStep oriented (!startJ) w.2.1 ((d0', d1', d2'),
          (compress3 i a b c y0, compress3 i a b c y1, compress3 i a b c y2), π1)
      · rfl
      · rw [hc2, hm2] at hstep2; cases hstep2
      · rw [hc2, hm2] at hstep2; cases hstep2
      · rename_i p₂ st2
        rcases st2 with ⟨⟨d0'', d1'', d2''⟩, ⟨c0'', c1'', c2''⟩, π2⟩
        simp only [hc2, hm2] at hstep2
        rcases hstep2 with ⟨rfl, hd0'', hd1'', hd2'', z0, z1, z2, hq0'', hq1'', hq2'',
          hz0, hz1, hz2, rfl, rfl, rfl⟩
        have hstep3 := eval_crossing_simStep (oriented := oriented) (i := i) (a := a) (b := b)
          (c := c) (π := π2) (j := startJ) (w := w.2.2) (by omega) (by omega) h3 hd0'' hd1'' hd2''
          hq0'' hq1'' hq2'' hz0 hz1 hz2
        simp only [Option.bind_some]
        cases hc3 : stepCrossingPairing oriented s2 (conjS3 i π2 p)
            (if startJ then i + 1 else i) w.2.2 <;>
          cases hm3 : simStep oriented startJ w.2.2 ((d0'', d1'', d2''),
            (compress3 i a b c z0, compress3 i a b c z1, compress3 i a b c z2), π2)
        · rfl
        · simp [hc3, hm3] at hstep3
        · simp [hc3, hm3] at hstep3
        · rename_i p₃ st3
          rcases st3 with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, π3⟩
          simp only [hc3, hm3] at hstep3
          exact congrArg some hstep3.1
  rw [rulingPolyAux_three_cross oriented s s1a s2a s₃ p i (i + 1) i post k ha1 ha2 ha3,
    rulingPolyAux_three_cross oriented s s1b s2b s₃ p (i + 1) i (i + 1) post k hb1 hb2 hb3]
  have h1eq := hsim false s1a s2a ha1 ha2 ha3
  have h2eq := hsim true s1b s2b hb1 hb2 hb3
  simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at h1eq h2eq
  have hmap : ∀ (f : Bool × Bool × Bool → Option (Fin 6)),
      (List.map (fun w => match (f w).map (fun π => conjS3 i π p) with
        | some p₃ => rulingPolyAux oriented s₃ p₃ post (k - ((boolCount3 w.1 w.2.1 w.2.2).1 : ℤ))
        | none => 0)
        [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
         (true, false, false), (true, false, true), (true, true, false), (true, true, true)]).sum =
      ∑ π : Fin 6, ∑ m : Fin 4,
        ([(false, false, false), (false, false, true), (false, true, false), (false, true, true),
          (true, false, false), (true, false, true), (true, true, false),
          (true, true, true)].countP fun w =>
            decide (f w = some π ∧ boolCount3 w.1 w.2.1 w.2.2 = m)) *
          rulingPolyAux oriented s₃ (conjS3 i π p) post (k - (m.1 : ℤ)) := fun f => by
    have hrew : (fun w : Bool × Bool × Bool =>
        match (f w).map (fun π => conjS3 i π p) with
        | some p₃ => rulingPolyAux oriented s₃ p₃ post (k - ((boolCount3 w.1 w.2.1 w.2.2).1 : ℤ))
        | none => 0) =
      (fun w : Bool × Bool × Bool =>
        match f w with
        | some π => rulingPolyAux oriented s₃ (conjS3 i π p) post
            (k - ((boolCount3 w.1 w.2.1 w.2.2).1 : ℤ))
        | none => 0) := funext fun w => by cases f w <;> rfl
    rw [hrew]
    exact list_sum_group_fin6_fin4 _ f (fun w => boolCount3 w.1 w.2.1 w.2.2)
      (fun π m => rulingPolyAux oriented s₃ (conjS3 i π p) post (k - (m.1 : ℤ)))
  simp_rw [h1eq, h2eq]
  rw [hmap, hmap]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun m _ => ?_
  have heqc := sim3Count_eq_all oriented d0 d1 d2
    (compress3 i a b c a) (compress3 i a b c b) (compress3 i a b c c) hvalid π m
  simp only [sim3Count] at heqc
  rw [heqc]

/-! ### Section 3: Legendrian Reidemeister and Front-Isotopy Invariance Theorems -/

private theorem rulingPolyAux_lr_inv (oriented : Bool) {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianReidemeisterMove D₁ D₂) (j : ℤ) :
    rulingPolyAux oriented [] [] D₁.events (j + (frontRightCuspCount D₁ : ℤ)) =
      rulingPolyAux oriented [] [] D₂.events (j + (frontRightCuspCount D₂ : ℤ)) := by
  induction h with
  | symm _ ih => exact ih.symm
  | lr1 D₁ D₂ pre post above i u h₁ h₂ =>
      have hv2 := D₂.valid; rw [h₂] at hv2
      rcases runFrontEvents_prefix_isSome hv2 with ⟨s_mid, hpm, _⟩
      rcases runFrontEvents_prefix_isSome hpm with ⟨s₀, hpre, hblk⟩
      have hr : (frontRightCuspCount D₂ : ℤ) = (frontRightCuspCount D₁ : ℤ) + 1 := by
        simp only [frontRightCuspCount_def, h₁, h₂, frontRightCuspCountList_append]
        cases above <;> (simp [lr1Block_def]; omega)
      rw [h₁, h₂, List.append_assoc, hr, show j + ((frontRightCuspCount D₁ : ℤ) + 1) =
        (j + (frontRightCuspCount D₁ : ℤ)) + 1 by omega]
      refine rulingPolyAux_prefix_congr oriented pre post (lr1Block above i u ++ post) 1 [] []
        slicePairing_nil (fun s' p' hP' hrun k => ?_) _
      have hs' : s' = s₀ := Option.some.inj (hrun.symm.trans hpre)
      subst s'
      simp only [rulingPolyAux,
        normalRulingsAux_lr1_eq oriented above i u s₀ s_mid p' post hP' hblk, List.countP_map]
      refine (List.countP_congr fun sw _ => ?_).symm
      have hiff : (rulingSwitchCount sw : ℤ) + 1 = k + 1 ↔ (rulingSwitchCount sw : ℤ) = k := by
        omega
      simp only [Function.comp_apply, rulingSwitchCount_cons, ↓reduceIte, Nat.cast_add,
        Nat.cast_one, hiff]
  | lr2 D₁ D₂ pre post isLeft above i u h₁ h₂ =>
      have hv1 := D₁.valid; rw [h₁] at hv1
      have hv2 := D₂.valid; rw [h₂] at hv2
      rcases runFrontEvents_prefix_isSome hv1 with ⟨s₁, hpm1, _⟩
      rcases runFrontEvents_prefix_isSome hpm1 with ⟨s₀, hpre, hm1⟩
      rcases runFrontEvents_prefix_isSome hv2 with ⟨s₂, hpm2, _⟩
      rw [runFrontEvents_append, hpre, Option.bind_some] at hpm2
      have hs12 : s₁ = s₂ := by
        cases isLeft <;> cases above <;>
          simp only [lr2Blocks_def] at hm1 hpm2
        · rcases run_split_one_step hm1 with ⟨sa, hR, htail1⟩
          rcases run_split_one_step hpm2 with ⟨sb1, hc1, hr2a⟩
          rcases run_split_one_step hr2a with ⟨sb2, hc2, hr2b⟩
          rcases run_split_one_step hr2b with ⟨sb3, hR2, htail2⟩
          simp only [runFrontEvents_nil, Option.some.injEq] at htail1 htail2; subst sa sb3
          apply List.ext_getElem?; intro k
          rw [stepFrontSlice_getElem?_rightCusp hR, stepFrontSlice_getElem?_rightCusp hR2]
          by_cases hlt : k < i
          · simp only [hlt, show k < i + 1 by omega, ↓reduceIte]
            rw [stepFrontSlice_getElem?_crossing hc2, stepFrontSlice_getElem?_crossing hc1]
            congr 1; rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega
          · by_cases heq : k = i
            · subst k; simp only [show i < i + 1 by omega, lt_irrefl, ↓reduceIte]
              rw [stepFrontSlice_getElem?_crossing hc2, stepFrontSlice_getElem?_crossing hc1,
                swapAdj_right, swapAdj_right]
            · simp only [hlt, show ¬ k < i + 1 by omega, ↓reduceIte]
              rw [stepFrontSlice_getElem?_crossing hc2, stepFrontSlice_getElem?_crossing hc1]
              congr 1; rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega
        · rcases run_split_one_step hm1 with ⟨sa, hR, htail1⟩
          rcases run_split_one_step hpm2 with ⟨sb1, hc1, hr2a⟩
          rcases run_split_one_step hr2a with ⟨sb2, hc2, hr2b⟩
          rcases run_split_one_step hr2b with ⟨sb3, hR2, htail2⟩
          simp only [runFrontEvents_nil, Option.some.injEq] at htail1 htail2; subst sa sb3
          apply List.ext_getElem?; intro k
          rw [stepFrontSlice_getElem?_rightCusp hR, stepFrontSlice_getElem?_rightCusp hR2]
          by_cases hlt : k < i
          · simp only [hlt, show k < i + 1 by omega, ↓reduceIte]
            rw [stepFrontSlice_getElem?_crossing hc2, stepFrontSlice_getElem?_crossing hc1]
            congr 1; rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega
          · by_cases heq : k = i
            · subst k; simp only [show i < i + 1 by omega, lt_irrefl, ↓reduceIte]
              rw [stepFrontSlice_getElem?_crossing hc2, stepFrontSlice_getElem?_crossing hc1,
                swapAdj_left, swapAdj_left]
            · simp only [hlt, show ¬ k < i + 1 by omega, ↓reduceIte]
              rw [stepFrontSlice_getElem?_crossing hc2, stepFrontSlice_getElem?_crossing hc1]
              congr 1; rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega
        · rcases run_split_one_step hm1 with ⟨sa, hL, htail1⟩
          rcases run_split_one_step hpm2 with ⟨sb1, hL2, hr2a⟩
          rcases run_split_one_step hr2a with ⟨sb2, hc1, hr2b⟩
          rcases run_split_one_step hr2b with ⟨sb3, hc2, htail2⟩
          simp only [runFrontEvents_nil, Option.some.injEq] at htail1 htail2; subst sa sb3
          apply List.ext_getElem?; intro k
          rw [stepFrontSlice_getElem?_leftCusp hL, stepFrontSlice_getElem?_crossing hc2,
            stepFrontSlice_getElem?_crossing hc1, stepFrontSlice_getElem?_leftCusp hL2]
          by_cases h0 : k < i
          · have hsw : swapAdj (i + 1) (swapAdj i k) = k := by
              rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega
            rw [hsw]; simp [h0, show k < i + 1 by omega]
          · by_cases h1 : k = i
            · subst k
              have hsw : swapAdj (i + 1) (swapAdj i i) = i + 2 := by
                rw [swapAdj_left, swapAdj_left]
              rw [hsw]; simp [show i < i + 1 by omega, show ¬ i + 2 < i by omega,
                show i + 2 - 2 = i by omega]
            · by_cases h2 : k = i + 1
              · subst k
                have hsw : swapAdj (i + 1) (swapAdj i (i + 1)) = i := by
                  rw [swapAdj_right, swapAdj_def]; split_ifs <;> omega
                rw [hsw]; simp
              · by_cases h3 : k = i + 2
                · subst k
                  have hsw : swapAdj (i + 1) (swapAdj i (i + 2)) = i + 1 := by
                    rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega
                  rw [hsw]; simp [show ¬ i + 2 < i + 1 by omega]
                · have hsw : swapAdj (i + 1) (swapAdj i k) = k := by
                    rw [swapAdj_def, swapAdj_def]; split_ifs; omega
                  rw [hsw]; simp [h0, h1, h2, h3, show ¬ k < i + 1 by omega]
        · rcases run_split_one_step hm1 with ⟨sa, hL, htail1⟩
          rcases run_split_one_step hpm2 with ⟨sb1, hL2, hr2a⟩
          rcases run_split_one_step hr2a with ⟨sb2, hc1, hr2b⟩
          rcases run_split_one_step hr2b with ⟨sb3, hc2, htail2⟩
          simp only [runFrontEvents_nil, Option.some.injEq] at htail1 htail2; subst sa sb3
          apply List.ext_getElem?; intro k
          rw [stepFrontSlice_getElem?_leftCusp hL, stepFrontSlice_getElem?_crossing hc2,
            stepFrontSlice_getElem?_crossing hc1, stepFrontSlice_getElem?_leftCusp hL2]
          by_cases h0 : k < i
          · have hsw : swapAdj i (swapAdj (i + 1) k) = k := by
              rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega
            rw [hsw]; simp [h0, show k < i + 1 by omega]
          · by_cases h1 : k = i
            · subst k
              have hsw : swapAdj i (swapAdj (i + 1) i) = i + 1 := by
                rw [swapAdj_def, swapAdj_def]; split_ifs <;> omega
              rw [hsw]; simp
            · by_cases h2 : k = i + 1
              · subst k
                have hsw : swapAdj i (swapAdj (i + 1) (i + 1)) = i + 2 := by
                  rw [swapAdj_left, swapAdj_def]; split_ifs <;> omega
                rw [hsw]; simp [show ¬ i + 2 < i + 1 by omega]
              · by_cases h3 : k = i + 2
                · subst k
                  have hsw : swapAdj i (swapAdj (i + 1) (i + 2)) = i := by
                    rw [swapAdj_right, swapAdj_right]
                  rw [hsw]; simp [show i < i + 1 by omega, show ¬ i + 2 < i by omega,
                    show i + 2 - 2 = i by omega]
                · have hsw : swapAdj i (swapAdj (i + 1) k) = k := by
                    rw [swapAdj_def, swapAdj_def]; split_ifs; omega
                  rw [hsw]; simp [h0, h1, h2, h3, show ¬ k < i + 1 by omega]
      subst hs12
      have hr : (frontRightCuspCount D₂ : ℤ) = (frontRightCuspCount D₁ : ℤ) := by
        simp only [frontRightCuspCount_def, h₁, h₂, frontRightCuspCountList_append]
        cases isLeft <;> cases above <;> simp [lr2Blocks_def]
      rw [h₁, h₂, List.append_assoc, List.append_assoc, hr]
      simpa only [add_zero] using
        rulingPolyAux_prefix_congr oriented pre ((lr2Blocks isLeft above i u).1 ++ post)
          ((lr2Blocks isLeft above i u).2 ++ post) 0 [] [] slicePairing_nil
          (fun s' p' hP' hrun k => by
            have hs' : s' = s₀ := Option.some.inj (hrun.symm.trans hpre)
            subst s'
            simp only [rulingPolyAux,
              normalRulingsAux_lr2_eq oriented isLeft above i u s₀ s₁ p' post hP' hm1 hpm2,
              List.countP_map, add_zero]
            exact (List.countP_congr fun sw _ => by simp).symm)
          (j + (frontRightCuspCount D₁ : ℤ))
  | lr3 D₁ D₂ pre post i h₁ h₂ =>
      have hv1 := D₁.valid; rw [h₁] at hv1
      have hv2 := D₂.valid; rw [h₂] at hv2
      rcases runFrontEvents_prefix_isSome hv1 with ⟨s₁, hpm1, _⟩
      rcases runFrontEvents_prefix_isSome hpm1 with ⟨s₀, hpre, hm1⟩
      rcases runFrontEvents_prefix_isSome hv2 with ⟨s₂, hpm2, _⟩
      rw [runFrontEvents_append, hpre, Option.bind_some] at hpm2
      have hs12 : s₁ = s₂ := by
        rcases run_split_one_step hm1 with ⟨sa1, ha1, hr1a⟩
        rcases run_split_one_step hr1a with ⟨sa2, ha2, hr1b⟩
        rcases run_split_one_step hr1b with ⟨sa3, ha3, hr1c⟩
        simp only [runFrontEvents_nil, Option.some.injEq] at hr1c; subst sa3
        rcases run_split_one_step hpm2 with ⟨sb1, hb1, hr2a⟩
        rcases run_split_one_step hr2a with ⟨sb2, hb2, hr2b⟩
        rcases run_split_one_step hr2b with ⟨sb3, hb3, hr2c⟩
        simp only [runFrontEvents_nil, Option.some.injEq] at hr2c; subst sb3
        apply List.ext_getElem?; intro k
        rw [stepFrontSlice_getElem?_crossing ha3, stepFrontSlice_getElem?_crossing ha2,
          stepFrontSlice_getElem?_crossing ha1, stepFrontSlice_getElem?_crossing hb3,
          stepFrontSlice_getElem?_crossing hb2, stepFrontSlice_getElem?_crossing hb1,
          swapAdj_braid i k]
      subst hs12
      have hr : (frontRightCuspCount D₂ : ℤ) = (frontRightCuspCount D₁ : ℤ) := by
        simp only [frontRightCuspCount_def, h₁, h₂, frontRightCuspCountList_append]; simp
      rw [h₁, h₂, List.append_assoc, List.append_assoc, hr]
      simpa only [add_zero] using
        rulingPolyAux_prefix_congr oriented pre
          ([.crossing i, .crossing (i + 1), .crossing i] ++ post)
          ([.crossing (i + 1), .crossing i, .crossing (i + 1)] ++ post) 0 [] [] slicePairing_nil
          (fun s' p' hP' hrun k => by
            have hs' : s' = s₀ := Option.some.inj (hrun.symm.trans hpre)
            subst s'
            simpa only [add_zero] using local_lr3_eq oriented i s₀ s₁ p' post hP' hm1 hpm2 k)
          (j + (frontRightCuspCount D₁ : ℤ))

/-- Invariance of ungraded Chekanov–Pushkar ruling polynomial coefficients under Legendrian
Reidemeister moves (LR1, LR2, LR3). -/
theorem ungradedRulingPolyCoeff_legendrianReidemeister_inv {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianReidemeisterMove D₁ D₂) (j : ℤ) :
    ungradedRulingPolyCoeff D₁ j = ungradedRulingPolyCoeff D₂ j := by
  have heq := rulingPolyAux_lr_inv false h j
  simp only [ungradedRulingPolyCoeff_def, normalRulings_def]
  have h1 : ∀ D : LegendrianFrontDiagram,
      (normalRulingsAux false [] [] D.events).countP (fun sw => decide (rulingEulerDiff D sw = j)) =
      rulingPolyAux false [] [] D.events (j + (frontRightCuspCount D : ℤ)) := fun D =>
    List.countP_congr fun sw _ => by
      have hiff : (rulingSwitchCount sw : ℤ) - (frontRightCuspCount D : ℤ) = j ↔
          (rulingSwitchCount sw : ℤ) = j + (frontRightCuspCount D : ℤ) := by omega
      simp [rulingEulerDiff_def, hiff]
  rw [h1 D₁, h1 D₂, heq]

/-- Invariance of oriented (2-graded) Chekanov–Pushkar ruling polynomial coefficients under
Legendrian Reidemeister moves (LR1, LR2, LR3). -/
theorem orientedRulingPolyCoeff_legendrianReidemeister_inv {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianReidemeisterMove D₁ D₂) (j : ℤ) :
    orientedRulingPolyCoeff D₁ j = orientedRulingPolyCoeff D₂ j := by
  have heq := rulingPolyAux_lr_inv true h j
  simp only [orientedRulingPolyCoeff_def, orientedNormalRulings_def]
  have h1 : ∀ D : LegendrianFrontDiagram,
      (normalRulingsAux true [] [] D.events).countP (fun sw => decide (rulingEulerDiff D sw = j)) =
      rulingPolyAux true [] [] D.events (j + (frontRightCuspCount D : ℤ)) := fun D =>
    List.countP_congr fun sw _ => by
      have hiff : (rulingSwitchCount sw : ℤ) - (frontRightCuspCount D : ℤ) = j ↔
          (rulingSwitchCount sw : ℤ) = j + (frontRightCuspCount D : ℤ) := by omega
      simp [rulingEulerDiff_def, hiff]
  rw [h1 D₁, h1 D₂, heq]

private theorem length_eq_sum_countP_rulingEulerDiff (oriented : Bool)
    (D : LegendrianFrontDiagram) (N : ℕ)
    (hb : ∀ sw ∈ normalRulingsAux oriented [] [] D.events, rulingSwitchCount sw < N) :
    (normalRulingsAux oriented [] [] D.events).length =
      ∑ k ∈ Finset.range N,
        rulingPolyAux oriented [] [] D.events (k : ℤ) := by
  have hsum : ∀ (L : List (List Bool)), (∀ sw ∈ L, rulingSwitchCount sw < N) →
      L.length = ∑ k ∈ Finset.range N,
        L.countP fun sw => decide ((rulingSwitchCount sw : ℤ) = (k : ℤ)) := by
    intro L hL; induction L with
    | nil => simp
    | cons sw rest ih =>
        have hlt : rulingSwitchCount sw < N := hL sw (.head _)
        rw [List.length_cons, ih fun x hx => hL x (.tail _ hx)]
        have hcons : ∀ k ∈ Finset.range N,
            (sw :: rest).countP (fun x => decide ((rulingSwitchCount x : ℤ) = (k : ℤ))) =
              rest.countP (fun x => decide ((rulingSwitchCount x : ℤ) = (k : ℤ))) +
                if rulingSwitchCount sw = k then 1 else 0 := fun k _ => by
          simp only [List.countP_cons, Nat.cast_inj, decide_eq_true_eq]
        rw [Finset.sum_congr rfl hcons, Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp [Finset.mem_range.mpr hlt]
  exact hsum _ hb

private theorem rulingCount_eq_of_poly_inv (oriented : Bool) {D₁ D₂ : LegendrianFrontDiagram}
    (hpoly : ∀ j : ℤ,
      rulingPolyAux oriented [] [] D₁.events (j + (frontRightCuspCount D₁ : ℤ)) =
        rulingPolyAux oriented [] [] D₂.events (j + (frontRightCuspCount D₂ : ℤ))) :
    (normalRulingsAux oriented [] [] D₁.events).length =
      (normalRulingsAux oriented [] [] D₂.events).length := by
  let M : ℕ :=
    ((normalRulingsAux oriented [] [] D₁.events).map rulingSwitchCount).foldl max 0 +
    ((normalRulingsAux oriented [] [] D₂.events).map rulingSwitchCount).foldl max 0 +
    frontRightCuspCount D₁ + frontRightCuspCount D₂ + 1
  have hfold : ∀ (L : List ℕ) (acc x : ℕ), x ∈ L → x ≤ L.foldl max acc := by
    intro L; induction L with
    | nil => intro _ _ h; cases h
    | cons a as ih =>
        intro acc x hx
        have hmono : ∀ (K : List ℕ) (u v : ℕ), u ≤ v → u ≤ K.foldl max v := by
          intro K; induction K with
          | nil => intro _ _ h; exact h
          | cons b bs ihb => intro u v huv; exact ihb u (max v b) (le_trans huv (le_max_left _ _))
        rcases List.mem_cons.mp hx with rfl | htail
        · exact hmono as x (max acc x) (le_max_right _ _)
        · exact ih (max acc a) x htail
  have hb1 : ∀ sw ∈ normalRulingsAux oriented [] [] D₁.events, rulingSwitchCount sw < M :=
    fun sw hsw => by
      have := hfold ((normalRulingsAux oriented [] [] D₁.events).map rulingSwitchCount) 0
        (rulingSwitchCount sw) (List.mem_map.mpr ⟨sw, hsw, rfl⟩)
      omega
  have hb2 : ∀ sw ∈ normalRulingsAux oriented [] [] D₂.events, rulingSwitchCount sw < M :=
    fun sw hsw => by
      have := hfold ((normalRulingsAux oriented [] [] D₂.events).map rulingSwitchCount) 0
        (rulingSwitchCount sw) (List.mem_map.mpr ⟨sw, hsw, rfl⟩)
      omega
  rw [length_eq_sum_countP_rulingEulerDiff oriented D₁ M hb1,
    length_eq_sum_countP_rulingEulerDiff oriented D₂ M hb2]
  have hshift : ∀ (D : LegendrianFrontDiagram),
      (∀ sw ∈ normalRulingsAux oriented [] [] D.events, rulingSwitchCount sw < M) →
      frontRightCuspCount D ≤ frontRightCuspCount D₁ + frontRightCuspCount D₂ →
      ∑ k ∈ Finset.range M, rulingPolyAux oriented [] [] D.events (k : ℤ) =
        ∑ r ∈ Finset.range (M + frontRightCuspCount D₁ + frontRightCuspCount D₂),
          rulingPolyAux oriented [] [] D.events
            (((r : ℤ) - (frontRightCuspCount D₁ : ℤ) - (frontRightCuspCount D₂ : ℤ)) +
              (frontRightCuspCount D : ℤ)) := fun D hD hle => by
    let δ : ℕ := frontRightCuspCount D₁ + frontRightCuspCount D₂ - frontRightCuspCount D
    have hδ : ∀ r : ℕ, ((r : ℤ) - (frontRightCuspCount D₁ : ℤ) - (frontRightCuspCount D₂ : ℤ)) +
        (frontRightCuspCount D : ℤ) = (r : ℤ) - (δ : ℤ) := fun r => by omega
    simp_rw [hδ]
    have hsub : (Finset.range M).image (· + δ) ⊆
        Finset.range (M + frontRightCuspCount D₁ + frontRightCuspCount D₂) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk ⊢; omega
    have hzero : ∀ r ∈ Finset.range (M + frontRightCuspCount D₁ + frontRightCuspCount D₂),
        r ∉ (Finset.range M).image (· + δ) →
        rulingPolyAux oriented [] [] D.events ((r : ℤ) - (δ : ℤ)) = 0 := by
      intro r _ hr
      have hnot : r < δ ∨ M + δ ≤ r := by
        by_contra h; push Not at h
        exact hr (Finset.mem_image.mpr ⟨r - δ, Finset.mem_range.mpr (by omega), by omega⟩)
      simp only [rulingPolyAux]
      refine List.countP_eq_zero.mpr fun sw hsw => ?_
      have hlt := hD sw hsw
      simp only [decide_eq_true_eq]; omega
    rw [← Finset.sum_subset hsub hzero,
      Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; push_cast; omega
  rw [hshift D₁ hb1 (by omega), hshift D₂ hb2 (by omega)]
  refine Finset.sum_congr rfl fun r _ => hpoly _

/-- Invariance of total ungraded normal ruling counts under Legendrian Reidemeister moves. -/
theorem normalRulingCount_legendrianReidemeister_inv {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianReidemeisterMove D₁ D₂) :
    normalRulingCount D₁ = normalRulingCount D₂ := by
  simp only [normalRulingCount_def, normalRulings_def]
  exact rulingCount_eq_of_poly_inv false (rulingPolyAux_lr_inv false h)

/-- Invariance of total oriented (2-graded) normal ruling counts under Legendrian Reidemeister
moves. -/
theorem orientedNormalRulingCount_legendrianReidemeister_inv {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianReidemeisterMove D₁ D₂) :
    orientedNormalRulingCount D₁ = orientedNormalRulingCount D₂ := by
  simp only [orientedNormalRulingCount_def, orientedNormalRulings_def]
  exact rulingCount_eq_of_poly_inv true (rulingPolyAux_lr_inv true h)

/-- Invariance of ungraded ruling polynomial coefficients under Legendrian front isotopy. -/
theorem ungradedRulingPolyCoeff_legendrianFrontIsotopic_inv {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianFrontIsotopic D₁ D₂) (j : ℤ) :
    ungradedRulingPolyCoeff D₁ j = ungradedRulingPolyCoeff D₂ j := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => exact (ungradedRulingPolyCoeff_legendrianReidemeister_inv hs j).trans ih

/-- Invariance of oriented (2-graded) ruling polynomial coefficients under Legendrian front
isotopy. -/
theorem orientedRulingPolyCoeff_legendrianFrontIsotopic_inv {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianFrontIsotopic D₁ D₂) (j : ℤ) :
    orientedRulingPolyCoeff D₁ j = orientedRulingPolyCoeff D₂ j := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => exact (orientedRulingPolyCoeff_legendrianReidemeister_inv hs j).trans ih

/-- Invariance of total ungraded normal ruling counts under Legendrian front isotopy. -/
theorem normalRulingCount_legendrianFrontIsotopic_inv {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianFrontIsotopic D₁ D₂) :
    normalRulingCount D₁ = normalRulingCount D₂ := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => exact (normalRulingCount_legendrianReidemeister_inv hs).trans ih

/-- Invariance of total oriented (2-graded) normal ruling counts under Legendrian front isotopy. -/
theorem orientedNormalRulingCount_legendrianFrontIsotopic_inv {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianFrontIsotopic D₁ D₂) :
    orientedNormalRulingCount D₁ = orientedNormalRulingCount D₂ := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => exact (orientedNormalRulingCount_legendrianReidemeister_inv hs).trans ih

/-! ### Section 4: Concrete Legendrian Reidemeister Witness -/

/-- The LR1-kinked standard Legendrian unknot front diagram, obtained from `standardUnknotFront`
by inserting an upward LR1 kink on strand `0`. -/
@[expose] def kinkedUnknotFront : LegendrianFrontDiagram where
  events := [.leftCusp 0 true, .leftCusp 1 true, .crossing 0,
    .rightCusp 1 false, .rightCusp 0 false]
  valid := rfl

/-- `standardUnknotFront` and `kinkedUnknotFront` are related by a single LR1 move, hence
Legendrian front isotopic with oriented normal ruling count `1` and identical oriented ruling
polynomial coefficients at every degree `j`. -/
theorem kinkedUnknotFront_isotopic_standardUnknotFront :
    LegendrianFrontIsotopic standardUnknotFront kinkedUnknotFront ∧
      orientedNormalRulingCount kinkedUnknotFront = 1 ∧
      ∀ j : ℤ, orientedRulingPolyCoeff kinkedUnknotFront j =
        orientedRulingPolyCoeff standardUnknotFront j := by
  have hmove : LegendrianReidemeisterMove standardUnknotFront kinkedUnknotFront :=
    .lr1 standardUnknotFront kinkedUnknotFront [.leftCusp 0 true] [.rightCusp 0 false]
      true 0 true rfl rfl
  have hiso : LegendrianFrontIsotopic standardUnknotFront kinkedUnknotFront :=
    .step hmove (.refl _)
  refine ⟨hiso, ?_, fun j =>
    (orientedRulingPolyCoeff_legendrianFrontIsotopic_inv hiso j).symm⟩
  rw [← orientedNormalRulingCount_legendrianFrontIsotopic_inv hiso]
  exact standardUnknotFront_invariants.2.2.2.2.1

end KnotTheory.LegendrianHyperbolicRandom
