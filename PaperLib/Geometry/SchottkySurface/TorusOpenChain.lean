/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SchottkySurface.PairStepForest

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Mod-2 Telescoping Parity and Open-Chain Insertion on the Once-Punctured Torus

Occurrence ranks, fundamental-domain boundary positions, mod-2 oriented-chain telescoping parity
inequality, and open-chain insertion induction for words starting with `genABar` and ending with
`genBBar` on the once-punctured torus (`SymbolicCoding.torusOrder`).

## Main declarations
`idRankA`, `idRankB`, `idRankA_lt_letterCountA`, `idRankB_lt_letterCountB`, `idRankA_injOn`,
`idRankB_injOn`, `chordCrossings`, `wordSelfIntersection_torusOrder_le_chordCrossings`,
`chordCrossings_idRank_le_of_ends`, `wordSelfIntersection_torusOrder_le_prod_of_ends`.
-/

public section
namespace SymbolicCoding
open FreeGroup
open FreeGroup.SignedGen (bar bar_bar bar_fst bar_snd bar_mk bar_ne_self)

/-! ### Letter Ranks, Torus Boundary Positions, and Mod-2 Parity Inequality -/

/-- Number of $a^{\pm 1}$ letters strictly preceding index `i` in `w`. -/
@[expose] def idRankA (w : List (Fin 2 × Bool)) (i : ℕ) : ℕ := (w.take i).countP (fun x ↦ x.1 == 0)

/-- Number of $b^{\pm 1}$ letters strictly preceding index `i` in `w`. -/
@[expose] def idRankB (w : List (Fin 2 × Bool)) (i : ℕ) : ℕ := (w.take i).countP (fun x ↦ x.1 == 1)

lemma idRankA_def (w : List (Fin 2 × Bool)) (i : ℕ) :
    idRankA w i = (w.take i).countP (fun x ↦ x.1 == 0) := rfl

lemma idRankB_def (w : List (Fin 2 × Bool)) (i : ℕ) :
    idRankB w i = (w.take i).countP (fun x ↦ x.1 == 1) := rfl

@[simp, grind =] lemma idRankA_zero (w : List (Fin 2 × Bool)) : idRankA w 0 = 0 := rfl

@[simp, grind =] lemma idRankB_zero (w : List (Fin 2 × Bool)) : idRankB w 0 = 0 := rfl

@[simp, grind =] lemma idRankA_nil (i : ℕ) : idRankA [] i = 0 := by simp [idRankA]

@[simp, grind =] lemma idRankB_nil (i : ℕ) : idRankB [] i = 0 := by simp [idRankB]

@[simp] lemma idRankA_length (w : List (Fin 2 × Bool)) : idRankA w w.length = letterCountA w := by
  rw [idRankA_def, List.take_length, letterCountA_def]

@[simp] lemma idRankB_length (w : List (Fin 2 × Bool)) : idRankB w w.length = letterCountB w := by
  rw [idRankB_def, List.take_length, letterCountB_def]

private lemma take_countP_lt_of_lt {α : Type*} (p : α → Bool) {w : List α} {i j : ℕ}
    (hij : i < j) (hi : i < w.length) (hp : p w[i] = true) :
    (w.take i).countP p < (w.take j).countP p := by
  have h1 : (w.take (i + 1)).countP p = (w.take i).countP p + 1 := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.countP_append, List.countP_singleton, hp]; simp
  have hpre : w.take (i + 1) <+: w.take j := by
    simpa [List.take_take, Nat.min_eq_left (by omega : i + 1 ≤ j)] using
      List.take_prefix (i + 1) (w.take j)
  have := hpre.countP_le (p := p); omega

private lemma take_countP_injOn {α : Type*} (p : α → Bool) {w : List α} {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) (hpi : p w[i] = true) (hpj : p w[j] = true)
    (heq : (w.take i).countP p = (w.take j).countP p) : i = j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd heq (ne_of_lt (take_countP_lt_of_lt p h hi hpi))
  · rfl
  · exact absurd heq (ne_of_gt (take_countP_lt_of_lt p h hj hpj))

/-- The $a$-occurrence rank of an $a^{\pm 1}$ letter in `w` is strictly less than
`letterCountA w`. -/
lemma idRankA_lt_letterCountA {w : List (Fin 2 × Bool)} {i : ℕ} (hi : i < w.length)
    (h0 : w[i].1 = 0) : idRankA w i < letterCountA w := by
  rw [idRankA_def, letterCountA_def]
  simpa [List.take_of_length_le le_rfl] using
    take_countP_lt_of_lt (fun x : Fin 2 × Bool ↦ x.1 == 0) hi hi (by simp [h0])

/-- The $b$-occurrence rank of a $b^{\pm 1}$ letter in `w` is strictly less than
`letterCountB w`. -/
lemma idRankB_lt_letterCountB {w : List (Fin 2 × Bool)} {i : ℕ} (hi : i < w.length)
    (h1 : w[i].1 = 1) : idRankB w i < letterCountB w := by
  rw [idRankB_def, letterCountB_def]
  simpa [List.take_of_length_le le_rfl] using
    take_countP_lt_of_lt (fun x : Fin 2 × Bool ↦ x.1 == 1) hi hi (by simp [h1])

/-- `idRankA w` is injective on indices of $a^{\pm 1}$ letters of `w`. -/
lemma idRankA_injOn {w : List (Fin 2 × Bool)} {i j : ℕ} (hi : i < w.length)
    (hj : j < w.length) (h0i : w[i].1 = 0) (h0j : w[j].1 = 0)
    (heq : idRankA w i = idRankA w j) : i = j :=
  take_countP_injOn _ hi hj (by simp [h0i]) (by simp [h0j]) heq

/-- `idRankB w` is injective on indices of $b^{\pm 1}$ letters of `w`. -/
lemma idRankB_injOn {w : List (Fin 2 × Bool)} {i j : ℕ} (hi : i < w.length)
    (hj : j < w.length) (h1i : w[i].1 = 1) (h1j : w[j].1 = 1)
    (heq : idRankB w i = idRankB w j) : i = j :=
  take_countP_injOn _ hi hj (by simp [h1i]) (by simp [h1j]) heq

/-- Position in `[0, 2 * ka + 2 * kb)` along the fundamental-domain boundary of the punctured torus
in `torusOrder` (`a < b̄ < ā < b`), reversing rank on opposite glued sides. -/
private def torusBoundaryPos (ka kb : ℕ) (rA rB : ℕ → ℕ) (side : Fin 2 × Bool) (idx : ℕ) : ℕ :=
  if side.1 = 0 then if side.2 then rA idx else ka + kb + (ka - 1 - rA idx)
  else if side.2 then 2 * ka + kb + (kb - 1 - rB idx) else ka + rB idx

/-- Strict alternation of two chords `{a, b}` and `{c, d}` on `ℕ`. -/
private def natChordCross (a b c d : ℕ) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
    (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

private instance (a b c d : ℕ) : Decidable (natChordCross a b c d) :=
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)))

private lemma natChordCross_symm (a b c d : ℕ) :
    natChordCross c d a b ↔ natChordCross a b c d := by simp only [natChordCross]; omega

private lemma natChordCross_swap_both (a b c d : ℕ) :
    natChordCross b a d c ↔ natChordCross a b c d := by simp only [natChordCross]; omega

/-- Whether `p` lies in the `side`-interval of `[0, 2 * ka + 2 * kb)`. -/
private def inSideRange (ka kb : ℕ) (side : Fin 2 × Bool) (p : ℕ) : Prop :=
  if side.1 = 0 then if side.2 then p < ka else ka + kb ≤ p ∧ p < 2 * ka + kb
  else if side.2 then 2 * ka + kb ≤ p ∧ p < 2 * ka + 2 * kb else ka ≤ p ∧ p < ka + kb

private lemma torusBoundaryPos_inSideRange {ka kb : ℕ} {rA rB : ℕ → ℕ} {side : Fin 2 × Bool}
    {idx : ℕ} (h : if side.1 = 0 then rA idx < ka else rB idx < kb) :
    inSideRange ka kb side (torusBoundaryPos ka kb rA rB side idx) := by
  by_cases h0 : side.1 = 0 <;> cases hb : side.2 <;>
    simp only [inSideRange, torusBoundaryPos, h0, hb, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
    omega

private lemma torusBoundaryPos_bar_lt_iff {ka kb : ℕ} {rA rB : ℕ → ℕ} {side : Fin 2 × Bool}
    {i₁ i₂ : ℕ}
    (hne : (if side.1 = 0 then rA i₁ else rB i₁) ≠ (if side.1 = 0 then rA i₂ else rB i₂))
    (h₁ : if side.1 = 0 then rA i₁ < ka else rB i₁ < kb)
    (h₂ : if side.1 = 0 then rA i₂ < ka else rB i₂ < kb) :
    torusBoundaryPos ka kb rA rB (bar side) i₁ < torusBoundaryPos ka kb rA rB (bar side) i₂ ↔
      ¬ (torusBoundaryPos ka kb rA rB side i₁ < torusBoundaryPos ka kb rA rB side i₂) := by
  by_cases h0 : side.1 = 0 <;> cases hb : side.2 <;>
    simp only [torusBoundaryPos, bar_fst, bar_snd, h0, hb, ↓reduceIte,
      Bool.false_eq_true, Bool.not_true, Bool.not_false] at hne h₁ h₂ ⊢ <;> omega

private lemma torusBoundaryPos_ne_of_rank_ne {ka kb : ℕ} {rA rB : ℕ → ℕ} {side : Fin 2 × Bool}
    {i₁ i₂ : ℕ}
    (hne : (if side.1 = 0 then rA i₁ else rB i₁) ≠ (if side.1 = 0 then rA i₂ else rB i₂))
    (h₁ : if side.1 = 0 then rA i₁ < ka else rB i₁ < kb)
    (h₂ : if side.1 = 0 then rA i₂ < ka else rB i₂ < kb) :
    torusBoundaryPos ka kb rA rB side i₁ ≠ torusBoundaryPos ka kb rA rB side i₂ := by
  by_cases h0 : side.1 = 0 <;> cases hb : side.2 <;>
    simp only [torusBoundaryPos, h0, hb, ↓reduceIte, Bool.false_eq_true] at hne h₁ h₂ ⊢ <;> omega

private lemma birmanSeriesLt_of_zero_ne' (base : Fin 2 × Bool)
    {u v : InfiniteReducedWord (Fin 2)} (h0 : u 0 ≠ v 0) :
    birmanSeriesLt torusOrder base u v ↔
      cyclicRank torusOrder base (u 0) < cyclicRank torusOrder base (v 0) :=
  ⟨fun h ↦ ((birmanSeriesLt_iff torusOrder base u v).mp h).elim (·.2)
    fun ⟨_, hk, heq, _⟩ ↦ (h0 (heq 0 hk)).elim,
    fun h ↦ ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by simpa using h⟩⟩

private lemma cross_of_four_distinct {ka kb : ℕ} {α₁ β₁ α₂ β₂ : Fin 2 × Bool}
    {a₁ b₁ a₂ b₂ : ℕ} (h12 : α₁ ≠ β₁) (h13 : α₁ ≠ α₂) (h14 : α₁ ≠ β₂)
    (h23 : β₁ ≠ α₂) (h24 : β₁ ≠ β₂) (h34 : α₂ ≠ β₂)
    (ha₁ : inSideRange ka kb α₁ a₁) (hb₁ : inSideRange ka kb β₁ b₁)
    (ha₂ : inSideRange ka kb α₂ a₂) (hb₂ : inSideRange ka kb β₂ b₂)
    {u v : BiInfiniteReducedWord (Fin 2)}
    (hu_neg : negRay u 0 = α₁) (hu_pos : posRay u 0 = β₁)
    (hv_neg : negRay v 0 = α₂) (hv_pos : posRay v 0 = β₂)
    (hlink : IsChordLinking torusOrder u v) : natChordCross a₁ b₁ a₂ b₂ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hr (x y : InfiniteReducedWord (Fin 2)) (h : x 0 ≠ y 0) :=
    birmanSeriesLt_of_zero_ne' genA h
  simp only [isChordLinking_def, isCyclicThreeLt_def,
    hr (negRay u) (negRay v) (by rw [hu_neg, hv_neg]; exact h13),
    hr (negRay v) (posRay u) (by rw [hv_neg, hu_pos]; exact h23.symm),
    hr (posRay u) (negRay u) (by rw [hu_pos, hu_neg]; exact h12.symm),
    hr (negRay u) (posRay u) (by rw [hu_neg, hu_pos]; exact h12),
    hr (posRay u) (posRay v) (by rw [hu_pos, hv_pos]; exact h24),
    hr (posRay v) (negRay u) (by rw [hv_pos, hu_neg]; exact h14.symm),
    hr (negRay u) (posRay v) (by rw [hu_neg, hv_pos]; exact h14),
    hr (posRay v) (posRay u) (by rw [hv_pos, hu_pos]; exact h24.symm),
    hr (posRay u) (negRay v) (by rw [hu_pos, hv_neg]; exact h23),
    hr (negRay v) (negRay u) (by rw [hv_neg, hu_neg]; exact h13.symm),
    hu_neg, hu_pos, hv_neg, hv_pos] at hlink
  rcases α₁ with ⟨s₁, c₁⟩; rcases β₁ with ⟨s₂, c₂⟩
  rcases α₂ with ⟨s₃, c₃⟩; rcases β₂ with ⟨s₄, c₄⟩
  fin_cases s₁ <;> cases c₁ <;> fin_cases s₂ <;> cases c₂ <;>
    fin_cases s₃ <;> cases c₃ <;> fin_cases s₄ <;> cases c₄
  all_goals first
    | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h14
    | exact absurd rfl h23 | exact absurd rfl h24 | exact absurd rfl h34
    | (simp only [inSideRange, Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Bool.false_eq_true,
        natChordCross] at ha₁ hb₁ ha₂ hb₂ ⊢
       first | exact absurd hlink (by decide) | omega)

private lemma no_cross_same_exit {ka kb : ℕ} {e α₁ α₂ : Fin 2 × Bool}
    {in₁ out₁ in₂ out₂ : ℕ} (hα₁ : α₁ ≠ e) (hα₂ : α₂ ≠ e) (hα₁₂ : α₁ ≠ α₂)
    (hin₁ : inSideRange ka kb α₁ in₁) (hin₂ : inSideRange ka kb α₂ in₂)
    (hout₁ : inSideRange ka kb e out₁) (hout₂ : inSideRange ka kb e out₂)
    (hout_ne : out₁ ≠ out₂) (hnc : ¬ natChordCross in₁ out₁ in₂ out₂) :
    out₁ < out₂ ↔ ¬ (cyclicRank torusOrder e α₁ < cyclicRank torusOrder e α₂) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases e with ⟨se, be⟩; rcases α₁ with ⟨s₁, b₁⟩; rcases α₂ with ⟨s₂, b₂⟩
  fin_cases se <;> cases be <;> fin_cases s₁ <;> cases b₁ <;> fin_cases s₂ <;> cases b₂
  all_goals first
    | exact absurd rfl hα₁ | exact absurd rfl hα₂ | exact absurd rfl hα₁₂
    | (simp only [inSideRange, Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Bool.false_eq_true,
        natChordCross] at hin₁ hin₂ hout₁ hout₂ hnc ⊢
       first | (rw [iff_true_right (by decide)]; omega) | (rw [iff_false_right (by decide)]; omega))

private lemma no_cross_interior {ka kb : ℕ} {α β : Fin 2 × Bool} {in₁ out₁ in₂ out₂ : ℕ}
    (hαβ : α ≠ β) (hin₁ : inSideRange ka kb α in₁) (hin₂ : inSideRange ka kb α in₂)
    (hout₁ : inSideRange ka kb β out₁) (hout₂ : inSideRange ka kb β out₂)
    (hin_ne : in₁ ≠ in₂) (hout_ne : out₁ ≠ out₂) (hnc : ¬ natChordCross in₁ out₁ in₂ out₂) :
    out₁ < out₂ ↔ ¬ (in₁ < in₂) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases α with ⟨s₁, b₁⟩; rcases β with ⟨s₂, b₂⟩
  fin_cases s₁ <;> cases b₁ <;> fin_cases s₂ <;> cases b₂
  all_goals try exact absurd rfl hαβ
  all_goals
    simp only [inSideRange, Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Bool.false_eq_true,
      natChordCross] at hin₁ hin₂ hout₁ hout₂ hnc ⊢
    omega

private def inPos (ka kb : ℕ) (rA rB : ℕ → ℕ) (w : List (Fin 2 × Bool)) (i : Fin w.length) : ℕ :=
  torusBoundaryPos ka kb rA rB (bar w[(finPrev i).val]) (finPrev i).val

private def outPos (ka kb : ℕ) (rA rB : ℕ → ℕ) (w : List (Fin 2 × Bool)) (i : Fin w.length) : ℕ :=
  torusBoundaryPos ka kb rA rB w[i.val] i.val

private def isCrossingPair (ka kb : ℕ) (rA rB : ℕ → ℕ) (w : List (Fin 2 × Bool))
    (p : DistinctPair w.length) : Prop :=
  Sym2.lift ⟨fun i j ↦ natChordCross (inPos ka kb rA rB w i) (outPos ka kb rA rB w i)
    (inPos ka kb rA rB w j) (outPos ka kb rA rB w j),
    fun _ _ ↦ propext (natChordCross_symm _ _ _ _)⟩ p.val

/-- Number of unordered pairs of distinct chord segments of `w` whose endpoints strictly alternate
along the fundamental-domain boundary of the punctured torus for side ranks `rA`, `rB`. -/
noncomputable def chordCrossings (ka kb : ℕ) (rA rB : ℕ → ℕ)
    (w : List (Fin 2 × Bool)) : ℕ :=
  Nat.card {p : DistinctPair w.length // isCrossingPair ka kb rA rB w p}

section OrientedTelescoping

private lemma liftWord_eq_shiftInt (w : List (Fin 2 × Bool)) (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (i : Fin w.length) :
    liftWord w hne hcr i = shiftInt (i.val : ℤ) (periodicBiWord w hne hcr) := rfl

private def liftOf (w : List (Fin 2 × Bool)) (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
    (s : Fin w.length × Bool) : BiInfiniteReducedWord (Fin 2) :=
  if s.2 then liftWord w hne hcr s.1 else revBi (liftWord w hne hcr s.1)

private def nextOf {L : ℕ} (s : Fin L × Bool) : Fin L × Bool :=
  if s.2 then (finNext s.1, true) else (finPrev s.1, false)

private def prevOf {L : ℕ} (s : Fin L × Bool) : Fin L × Bool :=
  if s.2 then (finPrev s.1, true) else (finNext s.1, false)

private def revStep {L : ℕ} (s : Fin L × Bool) : Fin L × Bool := (s.1, !s.2)

private def idxOf {L : ℕ} (s : Fin L × Bool) : Fin L := if s.2 then s.1 else finPrev s.1

private def inEnd (ka kb : ℕ) (rA rB : ℕ → ℕ) (w : List (Fin 2 × Bool))
    (s : Fin w.length × Bool) : ℕ :=
  if s.2 then inPos ka kb rA rB w s.1 else outPos ka kb rA rB w s.1

private def outEnd (ka kb : ℕ) (rA rB : ℕ → ℕ) (w : List (Fin 2 × Bool))
    (s : Fin w.length × Bool) : ℕ :=
  if s.2 then outPos ka kb rA rB w s.1 else inPos ka kb rA rB w s.1

private lemma nextOf_prevOf {L : ℕ} (s : Fin L × Bool) : nextOf (prevOf s) = s := by
  rcases s with ⟨i, _ | _⟩ <;> simp [nextOf, prevOf]

private lemma prevOf_nextOf {L : ℕ} (s : Fin L × Bool) : prevOf (nextOf s) = s := by
  rcases s with ⟨i, _ | _⟩ <;> simp [nextOf, prevOf]

private lemma liftOf_revStep (w : List (Fin 2 × Bool)) (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
    (s : Fin w.length × Bool) : liftOf w hne hcr (revStep s) = revBi (liftOf w hne hcr s) := by
  rcases s with ⟨i, _ | _⟩ <;> simp [liftOf, revStep]

private lemma nextOf_iterate_revStep {L : ℕ} (t : ℕ) (s : Fin L × Bool) :
    nextOf^[t] (revStep s) = revStep (prevOf^[t] s) := by
  induction t generalizing s with
  | zero => rfl
  | succ k ih =>
    have h1 : nextOf (revStep s) = revStep (prevOf s) := by
      rcases s with ⟨i, _ | _⟩ <;> simp [nextOf, prevOf, revStep]
    rw [Function.iterate_succ_apply, h1, ih, Function.iterate_succ_apply]

private lemma shift_liftOf (w : List (Fin 2 × Bool)) (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
    (s : Fin w.length × Bool) : shift (liftOf w hne hcr s) = liftOf w hne hcr (nextOf s) := by
  rcases s with ⟨i, _ | _⟩
  · simp only [liftOf, nextOf, Bool.false_eq_true, ↓reduceIte, shift_def, shiftInt_revBi,
      shiftInt_neg_one_liftWord]
  · simp only [liftOf, nextOf, ↓reduceIte, shift_liftWord]

private lemma shiftInt_nat_liftOf (w : List (Fin 2 × Bool)) (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (t : ℕ) (s : Fin w.length × Bool) :
    shiftInt (t : ℤ) (liftOf w hne hcr s) = liftOf w hne hcr (nextOf^[t] s) := by
  induction t generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← shift_liftOf, ← ih, shift_def, shiftInt_add]
    exact congrArg (fun z ↦ shiftInt z _) (by omega)

private lemma shiftInt_length_liftOf (w : List (Fin 2 × Bool)) (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (s : Fin w.length × Bool) :
    shiftInt (w.length : ℤ) (liftOf w hne hcr s) = liftOf w hne hcr s := by
  rcases s with ⟨i, _ | _⟩
  · simp only [liftOf, Bool.false_eq_true, ↓reduceIte, shiftInt_revBi, liftWord_eq_shiftInt,
      shiftInt_add]
    rw [show -(w.length : ℤ) + (i.val : ℤ) = (i.val : ℤ) + (-(w.length : ℤ)) by omega,
      ← shiftInt_add]
    have h0 := congrArg (shiftInt (-(w.length : ℤ))) (shiftInt_length_periodicBiWord w hne hcr)
    simp only [shiftInt_neg] at h0; rw [h0.symm]
  · simp only [liftOf, ↓reduceIte, liftWord_eq_shiftInt, shiftInt_add]
    rw [show (w.length : ℤ) + (i.val : ℤ) = (i.val : ℤ) + (w.length : ℤ) by omega,
      ← shiftInt_add, shiftInt_length_periodicBiWord]

/-- Value of the `i`-th cyclic lift of `w` at position `-1`. -/
lemma liftWord_neg_one (w : List (Fin 2 × Bool)) (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (i : Fin w.length) :
    liftWord w hne hcr i (-1) = w[(finPrev i).val] := by
  have h := shift_liftWord w hne hcr (finPrev i); rw [finNext_finPrev] at h
  rw [← h, shift_apply, show (-1 : ℤ) + 1 = 0 by omega, liftWord_zero]

private lemma posRay_liftOf_zero (w : List (Fin 2 × Bool)) (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (s : Fin w.length × Bool) :
    posRay (liftOf w hne hcr s) 0 = if s.2 then w[(idxOf s).val] else bar w[(idxOf s).val] := by
  rcases s with ⟨i, _ | _⟩ <;> simp [liftOf, idxOf, liftWord_neg_one, liftWord_zero]

private lemma negRay_liftOf_zero (w : List (Fin 2 × Bool)) (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (s : Fin w.length × Bool) :
    negRay (liftOf w hne hcr s) 0 = bar (posRay (liftOf w hne hcr (prevOf s)) 0) := by
  have h := congrArg (fun X : BiInfiniteReducedWord (Fin 2) ↦ X (-1))
    (shift_liftOf w hne hcr (prevOf s))
  rw [nextOf_prevOf, shift_apply, show (-1 : ℤ) + 1 = 0 by omega] at h
  simpa [negRay_apply, posRay_apply] using congrArg bar h.symm

private lemma outEnd_eq (ka kb : ℕ) (rA rB : ℕ → ℕ) (w : List (Fin 2 × Bool)) (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (s : Fin w.length × Bool) :
    outEnd ka kb rA rB w s =
      torusBoundaryPos ka kb rA rB (posRay (liftOf w hne hcr s) 0) (idxOf s).val := by
  rw [posRay_liftOf_zero]; rcases s with ⟨i, _ | _⟩ <;> rfl

private lemma getElem_finNext_ne_bar {w : List (Fin 2 × Bool)} (hcr : IsCyclicallyReduced w)
    (k : Fin w.length) : w[(finNext k).val] ≠ bar w[k.val] :=
  (isCyclicallyReduced_iff_forall_fin w).mp hcr k

private lemma getElem_fin_congr {α : Type*} (w : List α) {i j : Fin w.length} (h : i = j) :
    w[i.val] = w[j.val] := by subst h; rfl

private lemma inEnd_nextOf_eq (ka kb : ℕ) (rA rB : ℕ → ℕ) (w : List (Fin 2 × Bool))
    (hne : w ≠ []) (hcr : IsCyclicallyReduced w) (s : Fin w.length × Bool) :
    inEnd ka kb rA rB w (nextOf s) =
      torusBoundaryPos ka kb rA rB (bar (posRay (liftOf w hne hcr s) 0)) (idxOf s).val := by
  rw [posRay_liftOf_zero]
  rcases s with ⟨i, _ | _⟩ <;> simp [inEnd, nextOf, outPos, inPos, idxOf, bar_bar]

private lemma inEnd_eq_outEnd_prev (ka kb : ℕ) (rA rB : ℕ → ℕ) (w : List (Fin 2 × Bool))
    (hne : w ≠ []) (hcr : IsCyclicallyReduced w) (s : Fin w.length × Bool) :
    inEnd ka kb rA rB w s =
      torusBoundaryPos ka kb rA rB (negRay (liftOf w hne hcr s) 0) (idxOf (prevOf s)).val := by
  have h := inEnd_nextOf_eq ka kb rA rB w hne hcr (prevOf s)
  rwa [nextOf_prevOf, ← negRay_liftOf_zero] at h

private lemma isCrossingPair_of_endCross {ka kb : ℕ} {rA rB : ℕ → ℕ} {w : List (Fin 2 × Bool)}
    {s₁ s₂ : Fin w.length × Bool} (h : s₁.1 ≠ s₂.1)
    (hc : natChordCross (inEnd ka kb rA rB w s₁) (outEnd ka kb rA rB w s₁)
      (inEnd ka kb rA rB w s₂) (outEnd ka kb rA rB w s₂)) :
    isCrossingPair ka kb rA rB w (mkPair h) := by
  change natChordCross (inPos ka kb rA rB w s₁.1) (outPos ka kb rA rB w s₁.1)
    (inPos ka kb rA rB w s₂.1) (outPos ka kb rA rB w s₂.1)
  rcases s₁ with ⟨i, _ | _⟩ <;> rcases s₂ with ⟨j, _ | _⟩ <;>
    (simp only [inEnd, outEnd, Bool.false_eq_true, ↓reduceIte, natChordCross] at hc ⊢; omega)

private lemma liftOf_ne {w : List (Fin 2 × Bool)} (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
    (hprim : ¬ Group.IsProperPower (mk w)) {s₁ s₂ : Fin w.length × Bool} (h : s₁.1 ≠ s₂.1) :
    liftOf w hne hcr s₁ ≠ liftOf w hne hcr s₂ := by
  have same {i j : Fin w.length} (hij : i ≠ j) : liftWord w hne hcr i ≠ liftWord w hne hcr j := by
    intro heq
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))
    have hsh := congrArg (shiftInt (-(i.val : ℤ))) heq
    simp only [liftWord_eq_shiftInt, shiftInt_add] at hsh
    rw [show -(i.val : ℤ) + i.val = 0 by omega, shiftInt_zero,
      show -(i.val : ℤ) + j.val = ((j.val - i.val : ℕ) : ℤ) by omega] at hsh
    exact shiftInt_periodicBiWord_ne_of_not_isProperPower hne hcr hprim
      (by omega) (by omega) hsh.symm
  have opp {i j : Fin w.length} : revBi (liftWord w hne hcr i) ≠ liftWord w hne hcr j := fun h ↦ by
    have hsh := congrArg (shiftInt (-(j.val : ℤ))) h
    rw [liftWord_eq_shiftInt, liftWord_eq_shiftInt, shiftInt_revBi, shiftInt_add, shiftInt_add,
      show -(j.val : ℤ) + j.val = 0 by omega, shiftInt_zero] at hsh
    exact revBi_shiftInt_ne (periodicBiWord w hne hcr) _ hsh
  rcases s₁ with ⟨i, _ | _⟩ <;> rcases s₂ with ⟨j, _ | _⟩
  · exact fun heq ↦ same h (revBi.injective heq)
  · exact opp
  · exact Ne.symm opp
  · exact same h

private lemma exists_posRay_step_ne {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w))
    {s₁ s₂ : Fin w.length × Bool} (h : s₁.1 ≠ s₂.1) :
    ∃ t < w.length, posRay (liftOf w hne hcr (nextOf^[t] s₁)) 0 ≠
      posRay (liftOf w hne hcr (nextOf^[t] s₂)) 0 := by
  by_contra hall; push Not at hall; apply liftOf_ne hne hcr hprim h
  refine BiInfiniteReducedWord.ext fun n ↦ ?_
  have hL : (0 : ℤ) < w.length := by exact_mod_cast List.length_pos_iff.mpr hne
  have hper (s : Fin w.length × Bool) (m k : ℤ) :
      liftOf w hne hcr s (m + k * w.length) = liftOf w hne hcr s m := by
    induction k using Int.induction_on with
    | zero => simp
    | succ a ih =>
      rw [show m + ((a : ℤ) + 1) * w.length = (m + (a : ℤ) * w.length) + w.length by ring,
        ← shiftInt_apply, shiftInt_length_liftOf, ih]
    | pred a ih =>
      have hm := congrArg (fun X : BiInfiniteReducedWord (Fin 2) ↦
        X (m + (-(a : ℤ) - 1) * w.length)) (shiftInt_length_liftOf w hne hcr s)
      simp only [shiftInt_apply] at hm
      rw [show m + (-(a : ℤ) - 1) * w.length + w.length = m + (-(a : ℤ)) * w.length by ring] at hm
      exact hm.symm.trans ih
  set r := (n % w.length).toNat
  have hr_lt : r < w.length := mod_toNat_lt (List.length_pos_iff.mpr hne) n
  have hdecomp : n = (r : ℤ) + (n / w.length) * (w.length : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg n (ne_of_gt hL)), mul_comm, Int.emod_add_mul_ediv]
  have heval (s : Fin w.length × Bool) :
      liftOf w hne hcr s n = posRay (liftOf w hne hcr (nextOf^[r] s)) 0 := by
    conv_lhs => rw [hdecomp]
    rw [hper s r _, ← shiftInt_nat_liftOf]; simp
  rw [heval s₁, heval s₂, hall r hr_lt]

private lemma nextOf_step_equiv {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) {s₁ s₂ : Fin w.length × Bool} (h : s₁.1 ≠ s₂.1)
    (heq : posRay (liftOf w hne hcr s₁) 0 = posRay (liftOf w hne hcr s₂) 0) :
    ∃ h' : (nextOf s₁).1 ≠ (nextOf s₂).1, pairEquiv w (mkPair h) (mkPair h') := by
  rcases s₁ with ⟨i, _ | _⟩ <;> rcases s₂ with ⟨j, _ | _⟩ <;>
    simp only [posRay_liftOf_zero, idxOf, Bool.false_eq_true, ↓reduceIte] at heq
  · have h' : finPrev i ≠ finPrev j := fun hp ↦ h (finPrev_injective hp)
    exact ⟨h', .symm _ _ (.rel _ _ (Or.inl ⟨finPrev i, finPrev j, h',
      by simpa using congrArg bar heq, rfl, by simp⟩))⟩
  · have hj_ne : j ≠ finPrev i := fun hji ↦ by subst hji; exact bar_ne_self _ heq
    have h' : finPrev i ≠ finNext j := fun hp ↦
      getElem_finNext_ne_bar hcr j (by rw [← getElem_fin_congr w hp, ← heq, bar_bar])
    exact ⟨h', .rel _ _ (Or.inr ⟨j, finPrev i, hj_ne, heq.symm,
      by simp only [mkPair_val, finNext_finPrev]; exact Sym2.eq_swap, Sym2.eq_swap⟩)⟩
  · have hi_ne : i ≠ finPrev j := fun hij ↦ by subst hij; exact bar_ne_self _ heq.symm
    have h' : finNext i ≠ finPrev j := fun hp ↦
      getElem_finNext_ne_bar hcr i (by rw [getElem_fin_congr w hp, heq, bar_bar])
    exact ⟨h', .rel _ _ (Or.inr ⟨i, finPrev j, hi_ne, heq, by simp, rfl⟩)⟩
  · exact ⟨fun hp ↦ h (finNext_injective hp), .rel _ _ (Or.inl ⟨i, j, h, heq, rfl, rfl⟩)⟩

private lemma isChordLinking_iff_base_same {base : Fin 2 × Bool}
    {u v : BiInfiniteReducedWord (Fin 2)} (hu0 : posRay u 0 = base) (hv0 : posRay v 0 = base) :
    IsChordLinking torusOrder u v ↔
      (birmanSeriesLt torusOrder base (negRay u) (negRay v) ∧
        birmanSeriesLt torusOrder base (posRay u) (posRay v)) ∨
      (birmanSeriesLt torusOrder base (negRay v) (negRay u) ∧
        birmanSeriesLt torusOrder base (posRay v) (posRay u)) := by
  have mk {a b : InfiniteReducedWord (Fin 2)} (ha : a 0 = base) (hb : b 0 ≠ base) :
      birmanSeriesLt torusOrder base a b :=
    ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
      by simpa [ha] using cyclicRank_pos_of_ne torusOrder hb⟩
  have := mk hu0 (hu0 ▸ negRay_zero_ne_posRay_zero u)
  have := mk hu0 (hv0 ▸ negRay_zero_ne_posRay_zero v)
  have := mk hv0 (hu0 ▸ negRay_zero_ne_posRay_zero u)
  have := mk hv0 (hv0 ▸ negRay_zero_ne_posRay_zero v)
  have {x y} := @birmanSeriesLt_asymm torusOrder base x y
  simp only [isChordLinking_def, isCyclicThreeLt_indep_base torusOrder base]; grind

private lemma idxOf_ne_of_posRay_eq {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) {s₁ s₂ : Fin w.length × Bool} (h : s₁.1 ≠ s₂.1)
    (heq : posRay (liftOf w hne hcr s₁) 0 = posRay (liftOf w hne hcr s₂) 0) :
    idxOf s₁ ≠ idxOf s₂ := fun hidx ↦ by
  rw [posRay_liftOf_zero, posRay_liftOf_zero, getElem_fin_congr w hidx] at heq
  rcases hs₁ : s₁.2 with _ | _ <;> rcases hs₂ : s₂.2 with _ | _ <;>
    simp only [idxOf, hs₁, hs₂, Bool.false_eq_true, ↓reduceIte] at hidx heq
  · exact h (finPrev_injective hidx)
  · exact bar_ne_self _ heq
  · exact bar_ne_self _ heq.symm
  · exact h hidx

private lemma fst_posRay_liftOf_zero (w : List (Fin 2 × Bool)) (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (s : Fin w.length × Bool) :
    (posRay (liftOf w hne hcr s) 0).1 = w[(idxOf s).val].1 := by
  rw [posRay_liftOf_zero]; split_ifs <;> simp [bar_fst]

private lemma fin2_eq_one_of_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | exact absurd rfl h | rfl

private lemma birmanSeriesLt_iff_at_step (e : Fin 2 × Bool) {u v : InfiniteReducedWord (Fin 2)}
    {m : ℕ} (hm_pos : 0 < m) (heq : ∀ i < m, u i = v i) (hne : u m ≠ v m) :
    birmanSeriesLt torusOrder e u v ↔
      cyclicRank torusOrder (bar (u (m - 1))) (u m) <
        cyclicRank torusOrder (bar (u (m - 1))) (v m) := by
  refine ⟨fun ⟨k, hk_eq, hlt⟩ ↦ ?_, fun hlt ↦ ⟨m, heq, by simpa [Nat.ne_of_gt hm_pos] using hlt⟩⟩
  rcases lt_trichotomy k m with hkm | rfl | hkm
  · exact absurd (heq k hkm ▸ hlt) (lt_irrefl _)
  · simpa [Nat.ne_of_gt hm_pos] using hlt
  · exact absurd (hk_eq m hkm) hne

private lemma prevOf_fst_ne_of_posRay_eq {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) {s₁ s₂ : Fin w.length × Bool} (hs_ne : s₁.1 ≠ s₂.1)
    (hp_pos : posRay (liftOf w hne hcr (prevOf s₁)) 0 = posRay (liftOf w hne hcr (prevOf s₂)) 0) :
    (prevOf s₁).1 ≠ (prevOf s₂).1 := by
  revert hp_pos
  rcases x₁ : prevOf s₁ with ⟨b₁, c₁⟩; rcases x₂ : prevOf s₂ with ⟨b₂, c₂⟩
  intro hp_pos heq; simp only at heq; subst heq
  cases c₁ <;> cases c₂
  · have hx : nextOf (prevOf s₁) = nextOf (prevOf s₂) := by rw [x₁, x₂]
    rw [nextOf_prevOf, nextOf_prevOf] at hx; exact hs_ne (congrArg Prod.fst hx)
  · simp only [posRay_liftOf_zero, idxOf, Bool.false_eq_true, ↓reduceIte] at hp_pos
    exact getElem_finNext_ne_bar hcr (finPrev b₁)
      (by rw [getElem_fin_congr w (finNext_finPrev b₁), ← hp_pos])
  · simp only [posRay_liftOf_zero, idxOf, Bool.false_eq_true, ↓reduceIte] at hp_pos
    exact getElem_finNext_ne_bar hcr (finPrev b₁)
      (by rw [getElem_fin_congr w (finNext_finPrev b₁), hp_pos])
  · have hx : nextOf (prevOf s₁) = nextOf (prevOf s₂) := by rw [x₁, x₂]
    rw [nextOf_prevOf, nextOf_prevOf] at hx; exact hs_ne (congrArg Prod.fst hx)

private lemma rank_bound_of_fst {ka kb : ℕ} {rA rB : ℕ → ℕ} {w : List (Fin 2 × Bool)}
    (hrA_lt : ∀ i : Fin w.length, w[i.val].1 = 0 → rA i.val < ka)
    (hrB_lt : ∀ i : Fin w.length, w[i.val].1 = 1 → rB i.val < kb)
    (k : Fin w.length) (side : Fin 2 × Bool) (hsf : side.1 = w[k.val].1) :
    if side.1 = 0 then rA k.val < ka else rB k.val < kb := by
  by_cases h0 : w[k.val].1 = 0
  · simp [hsf, h0, hrA_lt k h0]
  · simp [hsf, h0, hrB_lt k (fin2_eq_one_of_ne_zero h0)]

private lemma cyclicRank_lt_symm_iff_not (e a b : Fin 2 × Bool) (hne : a ≠ b) :
    cyclicRank torusOrder e b < cyclicRank torusOrder e a ↔
      ¬ (cyclicRank torusOrder e a < cyclicRank torusOrder e b) :=
  ⟨fun h h' ↦ lt_asymm h h',
    fun h ↦ lt_of_le_of_ne (not_lt.mp h) (fun hr ↦ hne (cyclicRank_injective torusOrder e hr.symm))⟩

private lemma chain_glue_step {ka kb : ℕ} {rA rB : ℕ → ℕ} {w : List (Fin 2 × Bool)}
    (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
    (hrA_lt : ∀ i : Fin w.length, w[i.val].1 = 0 → rA i.val < ka)
    (hrB_lt : ∀ i : Fin w.length, w[i.val].1 = 1 → rB i.val < kb)
    (hrA_inj : ∀ i j : Fin w.length,
      w[i.val].1 = 0 → w[j.val].1 = 0 → rA i.val = rA j.val → i = j)
    (hrB_inj : ∀ i j : Fin w.length,
      w[i.val].1 = 1 → w[j.val].1 = 1 → rB i.val = rB j.val → i = j)
    {x₁ x₂ : Fin w.length × Bool} (hx_ne : x₁.1 ≠ x₂.1)
    (hpeq : posRay (liftOf w hne hcr x₁) 0 = posRay (liftOf w hne hcr x₂) 0) :
    outEnd ka kb rA rB w x₁ ≠ outEnd ka kb rA rB w x₂ ∧
    inEnd ka kb rA rB w (nextOf x₁) ≠ inEnd ka kb rA rB w (nextOf x₂) ∧
    (inEnd ka kb rA rB w (nextOf x₁) < inEnd ka kb rA rB w (nextOf x₂) ↔
      ¬ (outEnd ka kb rA rB w x₁ < outEnd ka kb rA rB w x₂)) := by
  have hidx_ne := idxOf_ne_of_posRay_eq hne hcr hx_ne hpeq
  set side := posRay (liftOf w hne hcr x₁) 0
  have hf1 : side.1 = w[(idxOf x₁).val].1 := fst_posRay_liftOf_zero w hne hcr x₁
  have hf2 : side.1 = w[(idxOf x₂).val].1 := hpeq ▸ fst_posRay_liftOf_zero w hne hcr x₂
  have hrk_ne : (if side.1 = 0 then rA (idxOf x₁).val else rB (idxOf x₁).val) ≠
      (if side.1 = 0 then rA (idxOf x₂).val else rB (idxOf x₂).val) := by
    by_cases h0 : side.1 = 0
    · simpa [h0] using fun hr ↦ hidx_ne (hrA_inj _ _ (hf1 ▸ h0) (hf2 ▸ h0) hr)
    · have h1 := fin2_eq_one_of_ne_zero h0
      simpa [h0] using fun hr ↦ hidx_ne (hrB_inj _ _ (hf1 ▸ h1) (hf2 ▸ h1) hr)
  have hrk_ne_b : (if (bar side).1 = 0 then rA (idxOf x₁).val else rB (idxOf x₁).val) ≠
      (if (bar side).1 = 0 then rA (idxOf x₂).val else rB (idxOf x₂).val) := by
    rw [bar_fst]; exact hrk_ne
  have hb1 := rank_bound_of_fst hrA_lt hrB_lt (idxOf x₁) side hf1
  have hb2 := rank_bound_of_fst hrA_lt hrB_lt (idxOf x₂) side hf2
  have hb1_b := rank_bound_of_fst hrA_lt hrB_lt (idxOf x₁) (bar side) (by rw [bar_fst, hf1])
  have hb2_b := rank_bound_of_fst hrA_lt hrB_lt (idxOf x₂) (bar side) (by rw [bar_fst, hf2])
  rw [outEnd_eq ka kb rA rB w hne hcr x₁, outEnd_eq ka kb rA rB w hne hcr x₂,
    inEnd_nextOf_eq ka kb rA rB w hne hcr x₁, inEnd_nextOf_eq ka kb rA rB w hne hcr x₂, ← hpeq]
  exact ⟨torusBoundaryPos_ne_of_rank_ne hrk_ne hb1 hb2,
    torusBoundaryPos_ne_of_rank_ne hrk_ne_b hb1_b hb2_b,
    torusBoundaryPos_bar_lt_iff hrk_ne hb1 hb2⟩

private lemma chain_crossing_exists {ka kb : ℕ} {rA rB : ℕ → ℕ} {w : List (Fin 2 × Bool)}
    (hne : w ≠ []) (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w))
    (hrA_lt : ∀ i : Fin w.length, w[i.val].1 = 0 → rA i.val < ka)
    (hrB_lt : ∀ i : Fin w.length, w[i.val].1 = 1 → rB i.val < kb)
    (hrA_inj : ∀ i j : Fin w.length,
      w[i.val].1 = 0 → w[j.val].1 = 0 → rA i.val = rA j.val → i = j)
    (hrB_inj : ∀ i j : Fin w.length,
      w[i.val].1 = 1 → w[j.val].1 = 1 → rB i.val = rB j.val → i = j)
    {s₁ s₂ : Fin w.length × Bool} (h : s₁.1 ≠ s₂.1)
    (hlink : IsChordLinking torusOrder (liftOf w hne hcr s₁) (liftOf w hne hcr s₂))
    (hneg : negRay (liftOf w hne hcr s₁) 0 ≠ negRay (liftOf w hne hcr s₂) 0)
    (hpos0 : posRay (liftOf w hne hcr s₁) 0 = posRay (liftOf w hne hcr s₂) 0) :
    ∃ p' : DistinctPair w.length, pairEquiv w (mkPair h) p' ∧ isCrossingPair ka kb rA rB w p' := by
  classical
  have hex := exists_posRay_step_ne hne hcr hprim h
  set m := Nat.find hex
  have hm_spec : posRay (liftOf w hne hcr (nextOf^[m] s₁)) 0 ≠
      posRay (liftOf w hne hcr (nextOf^[m] s₂)) 0 := (Nat.find_spec hex).2
  have hm_min (t : ℕ) (ht : t < m) : posRay (liftOf w hne hcr (nextOf^[t] s₁)) 0 =
      posRay (liftOf w hne hcr (nextOf^[t] s₂)) 0 := by
    by_contra hne_t; exact Nat.find_min hex ht ⟨lt_trans ht (Nat.find_spec hex).1, hne_t⟩
  rcases hm_eq : m with _ | m'
  · rw [hm_eq] at hm_spec; exact absurd hpos0 hm_spec
  rw [hm_eq] at hm_spec hm_min
  have hchain (t : ℕ) (ht : t ≤ m' + 1) :
      ∃ ht_ne : (nextOf^[t] s₁).1 ≠ (nextOf^[t] s₂).1, pairEquiv w (mkPair h) (mkPair ht_ne) := by
    induction t with
    | zero => exact ⟨h, .refl _⟩
    | succ k ih =>
      obtain ⟨hk_ne, hk_eqv⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨hk1_ne, hk1_eqv⟩ := nextOf_step_equiv hne hcr hk_ne (hm_min k (by omega))
      have hk1_ne' : (nextOf^[k + 1] s₁).1 ≠ (nextOf^[k + 1] s₂).1 := by
        simpa [Function.iterate_succ_apply'] using hk1_ne
      exact ⟨hk1_ne', .trans _ _ _ hk_eqv
        ((Subtype.ext (by simp [Function.iterate_succ_apply']) : mkPair hk1_ne = mkPair hk1_ne') ▸
          hk1_eqv)⟩
  have hrb (s) := rank_bound_of_fst hrA_lt hrB_lt (idxOf s) _ (fst_posRay_liftOf_zero w hne hcr s)
  have hout_range (s) :
      inSideRange ka kb (posRay (liftOf w hne hcr s) 0) (outEnd ka kb rA rB w s) :=
    outEnd_eq ka kb rA rB w hne hcr s ▸ torusBoundaryPos_inSideRange (hrb s)
  have hin_range (s) :
      inSideRange ka kb (negRay (liftOf w hne hcr s) 0) (inEnd ka kb rA rB w s) := by
    rw [inEnd_eq_outEnd_prev ka kb rA rB w hne hcr s, negRay_liftOf_zero]
    exact torusBoundaryPos_inSideRange (rank_bound_of_fst hrA_lt hrB_lt (idxOf (prevOf s)) _
      (by rw [bar_fst, fst_posRay_liftOf_zero]))
  have hglue (t : ℕ) (ht : t < m' + 1) :
      outEnd ka kb rA rB w (nextOf^[t] s₁) ≠ outEnd ka kb rA rB w (nextOf^[t] s₂) ∧
      inEnd ka kb rA rB w (nextOf^[t + 1] s₁) ≠ inEnd ka kb rA rB w (nextOf^[t + 1] s₂) ∧
      (inEnd ka kb rA rB w (nextOf^[t + 1] s₁) < inEnd ka kb rA rB w (nextOf^[t + 1] s₂) ↔
        ¬ (outEnd ka kb rA rB w (nextOf^[t] s₁) < outEnd ka kb rA rB w (nextOf^[t] s₂))) := by
    rw [Function.iterate_succ_apply' nextOf t s₁, Function.iterate_succ_apply' nextOf t s₂]
    exact chain_glue_step hne hcr hrA_lt hrB_lt hrA_inj hrB_inj
      (hchain t (Nat.le_of_lt ht)).1 (hm_min t ht)
  by_cases hex_cross : ∃ t ≤ m' + 1,
      natChordCross (inEnd ka kb rA rB w (nextOf^[t] s₁)) (outEnd ka kb rA rB w (nextOf^[t] s₁))
        (inEnd ka kb rA rB w (nextOf^[t] s₂)) (outEnd ka kb rA rB w (nextOf^[t] s₂))
  · obtain ⟨t, htm, hct⟩ := hex_cross; obtain ⟨ht_ne, ht_eqv⟩ := hchain t htm
    exact ⟨mkPair ht_ne, ht_eqv, isCrossingPair_of_endCross ht_ne hct⟩
  · exfalso; push Not at hex_cross
    set e := posRay (liftOf w hne hcr s₁) 0
    set R₀ := cyclicRank torusOrder e (negRay (liftOf w hne hcr s₁) 0) <
      cyclicRank torusOrder e (negRay (liftOf w hne hcr s₂) 0)
    have hneg_eq_step (k : ℕ) (hk : k < m' + 1) :
        negRay (liftOf w hne hcr (nextOf^[k + 1] s₂)) 0 =
          negRay (liftOf w hne hcr (nextOf^[k + 1] s₁)) 0 := by
      rw [Function.iterate_succ_apply' nextOf k s₁, Function.iterate_succ_apply' nextOf k s₂,
        negRay_liftOf_zero, negRay_liftOf_zero, prevOf_nextOf, prevOf_nextOf, hm_min k hk]
    have hconst (t : ℕ) (ht : t < m' + 1) :
        outEnd ka kb rA rB w (nextOf^[t] s₁) < outEnd ka kb rA rB w (nextOf^[t] s₂) ↔ ¬ R₀ := by
      induction t with
      | zero =>
        exact no_cross_same_exit (negRay_zero_ne_posRay_zero _)
          (hpos0 ▸ negRay_zero_ne_posRay_zero _) hneg (hin_range s₁) (hin_range s₂)
          (hout_range s₁) (hpos0 ▸ hout_range s₂) (hglue 0 (Nat.succ_pos m')).1
          (hex_cross 0 (Nat.zero_le _))
      | succ k ih =>
        have hk_lt : k < m' + 1 := Nat.lt_of_succ_lt ht
        obtain ⟨-, hin_ne, hgl⟩ := hglue k hk_lt; obtain ⟨hout_ne, -, -⟩ := hglue (k + 1) ht
        have hint := no_cross_interior (negRay_zero_ne_posRay_zero _)
          (hin_range (nextOf^[k + 1] s₁)) (hneg_eq_step k hk_lt ▸ hin_range (nextOf^[k + 1] s₂))
          (hout_range (nextOf^[k + 1] s₁)) (hm_min (k + 1) ht ▸ hout_range (nextOf^[k + 1] s₂))
          hin_ne hout_ne (hex_cross (k + 1) (Nat.le_of_lt ht))
        rw [hint, hgl, not_not, ih hk_lt]
    have hm1 : m' < m' + 1 := Nat.lt_succ_self m'
    obtain ⟨-, hin_m_ne, hgl_m⟩ := hglue m' hm1
    have hin_m_iff : inEnd ka kb rA rB w (nextOf^[m' + 1] s₁) <
        inEnd ka kb rA rB w (nextOf^[m' + 1] s₂) ↔ R₀ := by rw [hgl_m, hconst m' hm1, not_not]
    set e' := negRay (liftOf w hne hcr (nextOf^[m' + 1] s₁)) 0
    have he'_eq : negRay (liftOf w hne hcr (nextOf^[m' + 1] s₂)) 0 = e' := hneg_eq_step m' hm1
    set Rₘ := cyclicRank torusOrder e' (posRay (liftOf w hne hcr (nextOf^[m' + 1] s₁)) 0) <
      cyclicRank torusOrder e' (posRay (liftOf w hne hcr (nextOf^[m' + 1] s₂)) 0)
    have hR_opp : R₀ ↔ ¬ Rₘ := hin_m_iff.symm.trans (no_cross_same_exit (e := e')
      (negRay_zero_ne_posRay_zero _).symm (he'_eq ▸ (negRay_zero_ne_posRay_zero _).symm) hm_spec
      (hout_range _) (hout_range _) (hin_range _) (he'_eq ▸ hin_range _) hin_m_ne
      (mt (natChordCross_swap_both _ _ _ _).mp (hex_cross (m' + 1) le_rfl)))
    rw [isChordLinking_iff_base_same rfl hpos0.symm] at hlink
    have hpos_eval (s) (t : ℕ) :
        posRay (liftOf w hne hcr s) t = posRay (liftOf w hne hcr (nextOf^[t] s)) 0 := by
      simp [← shiftInt_nat_liftOf]
    have he'_bar : bar (posRay (liftOf w hne hcr s₁) m') = e' := by
      rw [hpos_eval s₁ m']
      change bar (posRay (liftOf w hne hcr (nextOf^[m'] s₁)) 0) =
        negRay (liftOf w hne hcr (nextOf^[m' + 1] s₁)) 0
      rw [Function.iterate_succ_apply' nextOf m' s₁, negRay_liftOf_zero, prevOf_nextOf]
    have heq_pos (i) (hi : i < m' + 1) :
        posRay (liftOf w hne hcr s₁) i = posRay (liftOf w hne hcr s₂) i := by
      rw [hpos_eval s₁ i, hpos_eval s₂ i, hm_min i hi]
    have hne_pos :
        posRay (liftOf w hne hcr s₁) (m' + 1) ≠ posRay (liftOf w hne hcr s₂) (m' + 1) := by
      rwa [hpos_eval s₁ (m' + 1), hpos_eval s₂ (m' + 1)]
    have hneg_lt1 := birmanSeriesLt_of_zero_ne' e hneg
    have hneg_lt2 : birmanSeriesLt torusOrder e (negRay (liftOf w hne hcr s₂))
        (negRay (liftOf w hne hcr s₁)) ↔ ¬ R₀ :=
      (birmanSeriesLt_of_zero_ne' e hneg.symm).trans (cyclicRank_lt_symm_iff_not e _ _ hneg)
    have hpos_lt1 : birmanSeriesLt torusOrder e (posRay (liftOf w hne hcr s₁))
        (posRay (liftOf w hne hcr s₂)) ↔ Rₘ := by
      rw [birmanSeriesLt_iff_at_step e (Nat.succ_pos m') heq_pos hne_pos, Nat.succ_sub_one,
        he'_bar, hpos_eval s₁ (m' + 1), hpos_eval s₂ (m' + 1)]
    have hpos_lt2 : birmanSeriesLt torusOrder e (posRay (liftOf w hne hcr s₂))
        (posRay (liftOf w hne hcr s₁)) ↔ ¬ Rₘ := by
      rw [birmanSeriesLt_iff_at_step e (Nat.succ_pos m') (fun i hi ↦ (heq_pos i hi).symm)
        hne_pos.symm, Nat.succ_sub_one, ← heq_pos m' hm1, he'_bar,
        hpos_eval s₁ (m' + 1), hpos_eval s₂ (m' + 1)]
      exact cyclicRank_lt_symm_iff_not e' _ _ hm_spec
    rw [hneg_lt1, hpos_lt1, hneg_lt2, hpos_lt2] at hlink
    rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hR_opp.mp h1) h2
    · exact h1 (hR_opp.mpr h2)

private lemma exists_crossing_of_linkingPair {ka kb : ℕ} {rA rB : ℕ → ℕ}
    {w : List (Fin 2 × Bool)} (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
    (hprim : ¬ Group.IsProperPower (mk w))
    (hrA_lt : ∀ i : Fin w.length, w[i.val].1 = 0 → rA i.val < ka)
    (hrB_lt : ∀ i : Fin w.length, w[i.val].1 = 1 → rB i.val < kb)
    (hrA_inj : ∀ i j : Fin w.length,
      w[i.val].1 = 0 → w[j.val].1 = 0 → rA i.val = rA j.val → i = j)
    (hrB_inj : ∀ i j : Fin w.length,
      w[i.val].1 = 1 → w[j.val].1 = 1 → rB i.val = rB j.val → i = j)
    {p : DistinctPair w.length} (hlink : isLinkingPair torusOrder w hne hcr p) :
    ∃ p' : DistinctPair w.length, pairEquiv w p p' ∧ isCrossingPair ka kb rA rB w p' := by
  classical
  rcases p with ⟨sp, hsp⟩
  induction sp using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hsp
    change IsChordLinking torusOrder (liftWord w hne hcr i) (liftWord w hne hcr j) at hlink
    have hreduce {s₁ s₂ : Fin w.length × Bool} (hs_ne : s₁.1 ≠ s₂.1)
        (hs_eqv : pairEquiv w ⟨s(i, j), hsp⟩ (mkPair hs_ne))
        (hs_link : IsChordLinking torusOrder (liftOf w hne hcr s₁) (liftOf w hne hcr s₂))
        (hs_hor : posRay (liftOf w hne hcr s₁) 0 = posRay (liftOf w hne hcr s₂) 0 ∨
          negRay (liftOf w hne hcr s₁) 0 = negRay (liftOf w hne hcr s₂) 0) :
        ∃ p' : DistinctPair w.length, pairEquiv w ⟨s(i, j), hsp⟩ p' ∧
          isCrossingPair ka kb rA rB w p' := by
      have hex_b : ∃ b < w.length, negRay (liftOf w hne hcr (prevOf^[b] s₁)) 0 ≠
          negRay (liftOf w hne hcr (prevOf^[b] s₂)) 0 := by
        obtain ⟨b, hb_lt, hb_ne⟩ := exists_posRay_step_ne hne hcr hprim
          (s₁ := revStep s₁) (s₂ := revStep s₂) hs_ne
        exact ⟨b, hb_lt, by simpa [nextOf_iterate_revStep, liftOf_revStep] using hb_ne⟩
      set b := Nat.find hex_b
      have hb_spec : negRay (liftOf w hne hcr (prevOf^[b] s₁)) 0 ≠
          negRay (liftOf w hne hcr (prevOf^[b] s₂)) 0 := (Nat.find_spec hex_b).2
      have hb_min (t) (ht : t < b) : posRay (liftOf w hne hcr (prevOf^[t + 1] s₁)) 0 =
          posRay (liftOf w hne hcr (prevOf^[t + 1] s₂)) 0 := by
        have hneg_eq : negRay (liftOf w hne hcr (prevOf^[t] s₁)) 0 =
            negRay (liftOf w hne hcr (prevOf^[t] s₂)) 0 := by
          by_contra hne_t; exact Nat.find_min hex_b ht ⟨lt_trans ht (Nat.find_spec hex_b).1, hne_t⟩
        rw [negRay_liftOf_zero, negRay_liftOf_zero] at hneg_eq
        rw [Function.iterate_succ_apply' prevOf t s₁, Function.iterate_succ_apply' prevOf t s₂]
        simpa using congrArg bar hneg_eq
      have hback (t) (ht : t ≤ b) :
          ∃ ht_ne : (prevOf^[t] s₁).1 ≠ (prevOf^[t] s₂).1,
            pairEquiv w ⟨s(i, j), hsp⟩ (mkPair ht_ne) ∧
            IsChordLinking torusOrder (liftOf w hne hcr (prevOf^[t] s₁))
              (liftOf w hne hcr (prevOf^[t] s₂)) := by
        induction t with
        | zero => exact ⟨hs_ne, hs_eqv, hs_link⟩
        | succ k ih =>
          obtain ⟨hk_ne, hk_eqv, hk_link⟩ := ih (Nat.le_of_succ_le ht)
          have hpos_k1 := hb_min k (Nat.lt_of_succ_le ht)
          have hk1_ne : (prevOf^[k + 1] s₁).1 ≠ (prevOf^[k + 1] s₂).1 := by
            rw [Function.iterate_succ_apply' prevOf k s₁, Function.iterate_succ_apply' prevOf k s₂]
            exact prevOf_fst_ne_of_posRay_eq hne hcr hk_ne
              (by simpa [← Function.iterate_succ_apply' prevOf k] using hpos_k1)
          obtain ⟨hnext_ne, hnext_eqv⟩ := nextOf_step_equiv hne hcr hk1_ne hpos_k1
          have hmk_eq : mkPair hnext_ne = mkPair hk_ne :=
            Subtype.ext (by simp [mkPair_val, Function.iterate_succ_apply' prevOf k, nextOf_prevOf])
          rw [hmk_eq] at hnext_eqv
          have hk1_link : IsChordLinking torusOrder (liftOf w hne hcr (prevOf^[k + 1] s₁))
              (liftOf w hne hcr (prevOf^[k + 1] s₂)) := by
            rw [← isChordLinking_shift_step torusOrder hpos_k1, shift_liftOf, shift_liftOf,
              Function.iterate_succ_apply' prevOf k s₁, Function.iterate_succ_apply' prevOf k s₂,
              nextOf_prevOf, nextOf_prevOf]; exact hk_link
          exact ⟨hk1_ne, .trans _ _ _ hk_eqv (.symm _ _ hnext_eqv), hk1_link⟩
      obtain ⟨hb_ne, hb_eqv, hb_link⟩ := hback b le_rfl
      have hb_pos : posRay (liftOf w hne hcr (prevOf^[b] s₁)) 0 =
          posRay (liftOf w hne hcr (prevOf^[b] s₂)) 0 := by
        rcases hb0 : b with _ | b'
        · exact hs_hor.resolve_right (by simpa [hb0] using hb_spec)
        · exact hb_min b' (by omega)
      obtain ⟨p', hp'_eqv, hp'_cross⟩ := chain_crossing_exists hne hcr hprim
        hrA_lt hrB_lt hrA_inj hrB_inj hb_ne hb_link hb_spec hb_pos
      exact ⟨p', .trans _ _ _ hb_eqv hp'_eqv, hp'_cross⟩
    set U := liftWord w hne hcr i; set V := liftWord w hne hcr j
    by_cases h1 : posRay U 0 = posRay V 0
    · exact hreduce (s₁ := (i, true)) (s₂ := (j, true)) hij (.refl _) hlink (Or.inl h1)
    by_cases h2 : negRay U 0 = negRay V 0
    · exact hreduce (s₁ := (i, true)) (s₂ := (j, true)) hij (.refl _) hlink (Or.inr h2)
    by_cases h3 : posRay U 0 = negRay V 0
    · exact hreduce (s₁ := (i, true)) (s₂ := (j, false)) hij (.refl _)
        (by simpa [liftOf] using hlink) (Or.inl (by simpa [liftOf] using h3))
    by_cases h4 : negRay U 0 = posRay V 0
    · exact hreduce (s₁ := (i, true)) (s₂ := (j, false)) hij (.refl _)
        (by simpa [liftOf] using hlink) (Or.inr (by simpa [liftOf] using h4))
    have hin_r (k : Fin w.length) :
        inSideRange ka kb (negRay (liftWord w hne hcr k) 0) (inPos ka kb rA rB w k) := by
      rw [show negRay (liftWord w hne hcr k) 0 = bar w[(finPrev k).val] by simp [liftWord_neg_one],
        inPos]
      exact torusBoundaryPos_inSideRange (rank_bound_of_fst hrA_lt hrB_lt (finPrev k) _ (bar_fst _))
    have hout_r (k : Fin w.length) :
        inSideRange ka kb (posRay (liftWord w hne hcr k) 0) (outPos ka kb rA rB w k) := by
      have hp0 : posRay (liftWord w hne hcr k) 0 = w[k.val] := liftWord_zero w hne hcr k
      rw [hp0, outPos]
      exact torusBoundaryPos_inSideRange (rank_bound_of_fst hrA_lt hrB_lt k _ rfl)
    exact ⟨⟨s(i, j), hsp⟩, .refl _, cross_of_four_distinct (negRay_zero_ne_posRay_zero U)
      h2 h4 h3 h1 (negRay_zero_ne_posRay_zero V) (hin_r i) (hout_r i) (hin_r j) (hout_r j)
      rfl rfl rfl rfl hlink⟩

/-- Mod-2 telescoping parity inequality on the once-punctured torus: for any primitive cyclically
reduced word `w` and injective $a$- and $b$-side rankings bounded by `ka` and `kb`, every linking
equivalence class contains a crossing chord pair, so
`wordSelfIntersection torusOrder w ≤ chordCrossings ka kb rA rB w`. -/
theorem wordSelfIntersection_torusOrder_le_chordCrossings {ka kb : ℕ} {rA rB : ℕ → ℕ}
    {w : List (Fin 2 × Bool)} (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
    (hprim : ¬ Group.IsProperPower (mk w))
    (hrA_lt : ∀ i : Fin w.length, w[i.val].1 = 0 → rA i.val < ka)
    (hrB_lt : ∀ i : Fin w.length, w[i.val].1 = 1 → rB i.val < kb)
    (hrA_inj : ∀ i j : Fin w.length,
      w[i.val].1 = 0 → w[j.val].1 = 0 → rA i.val = rA j.val → i = j)
    (hrB_inj : ∀ i j : Fin w.length,
      w[i.val].1 = 1 → w[j.val].1 = 1 → rB i.val = rB j.val → i = j) :
    wordSelfIntersection torusOrder w ≤ chordCrossings ka kb rA rB w := by
  classical
  rw [wordSelfIntersection_eq torusOrder hne hcr, chordCrossings]
  have hex (c : {c : Quotient (pairEquivSetoid w) // isLinkingClass torusOrder w hne hcr c}) :
      ∃ p' : DistinctPair w.length,
        Quotient.mk (pairEquivSetoid w) p' = c.1 ∧ isCrossingPair ka kb rA rB w p' := by
    rcases c with ⟨c, hc⟩
    induction c using Quotient.inductionOn with
    | _ p =>
      obtain ⟨p', heqv, hcross⟩ := exists_crossing_of_linkingPair hne hcr hprim
        hrA_lt hrB_lt hrA_inj hrB_inj hc
      exact ⟨p', Quotient.sound heqv.symm, hcross⟩
  refine Nat.card_le_card_of_injective
    (fun c ↦ ⟨Classical.choose (hex c), (Classical.choose_spec (hex c)).2⟩) fun c₁ c₂ h ↦ ?_
  exact Subtype.ext (by rw [← (Classical.choose_spec (hex c₁)).1,
    ← (Classical.choose_spec (hex c₂)).1, Subtype.mk.inj h])

end OrientedTelescoping

/-! ### Open-Chain Insertion Induction (`w[0] = genABar`, `w[L - 1] = genBBar`) -/

section OpenChainInduction

private lemma getD_eq {α : Type*} (w : List α) (d : α) {i : ℕ} (hi : i < w.length) :
    w.getD i d = w[i] := by simp [List.getD_eq_getElem?_getD, hi]

private def openIn (w : List (Fin 2 × Bool)) (k : ℕ) : ℕ :=
  torusBoundaryPos (letterCountA w) (letterCountB w) (idRankA w) (idRankB w)
    (bar (w.getD (k - 1) genA)) (k - 1)

private def openOut (w : List (Fin 2 × Bool)) (k : ℕ) : ℕ :=
  torusBoundaryPos (letterCountA w) (letterCountB w) (idRankA w) (idRankB w) (w.getD k genA) k

private def openCross (w : List (Fin 2 × Bool)) (i j : ℕ) : Prop :=
  natChordCross (openIn w i) (openOut w i) (openIn w j) (openOut w j)

private instance (w : List (Fin 2 × Bool)) (i j : ℕ) : Decidable (openCross w i j) :=
  inferInstanceAs (Decidable (natChordCross _ _ _ _))

private def openCrossingsAB (w : List (Fin 2 × Bool)) : ℕ :=
  (((Finset.range w.length ×ˢ Finset.range w.length).filter fun ij ↦
    1 ≤ ij.1 ∧ ij.1 < ij.2 ∧ openCross w ij.1 ij.2)).card

private lemma inSideRange_disjoint {ka kb : ℕ} {s₁ s₂ : Fin 2 × Bool} {p : ℕ}
    (h₁ : inSideRange ka kb s₁ p) (h₂ : inSideRange ka kb s₂ p) : s₁ = s₂ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases s₁ with ⟨a₁, b₁⟩; rcases s₂ with ⟨a₂, b₂⟩
  fin_cases a₁ <;> cases b₁ <;> fin_cases a₂ <;> cases b₂
  all_goals
    simp only [inSideRange, Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Bool.false_eq_true] at h₁ h₂
    first | rfl | omega

private lemma torusBoundaryPos_idRank_inj {w : List (Fin 2 × Bool)} {s₁ s₂ : Fin 2 × Bool}
    {i₁ i₂ : ℕ} (hi₁ : i₁ < w.length) (hi₂ : i₂ < w.length)
    (hs₁ : s₁.1 = w[i₁].1) (hs₂ : s₂.1 = w[i₂].1)
    (heq : torusBoundaryPos (letterCountA w) (letterCountB w) (idRankA w) (idRankB w) s₁ i₁ =
      torusBoundaryPos (letterCountA w) (letterCountB w) (idRankA w) (idRankB w) s₂ i₂) :
    s₁ = s₂ ∧ i₁ = i₂ := by
  have hrb (i : ℕ) (hi : i < w.length) (s : Fin 2 × Bool) (hs : s.1 = w[i].1) :
      if s.1 = 0 then idRankA w i < letterCountA w else idRankB w i < letterCountB w := by
    by_cases h0 : w[i].1 = 0
    · simp [hs, h0, idRankA_lt_letterCountA hi h0]
    · simp [hs, h0, idRankB_lt_letterCountB hi (fin2_eq_one_of_ne_zero h0)]
  have hside := inSideRange_disjoint (torusBoundaryPos_inSideRange (hrb i₁ hi₁ s₁ hs₁))
    (heq ▸ torusBoundaryPos_inSideRange (hrb i₂ hi₂ s₂ hs₂))
  subst hside; refine ⟨rfl, ?_⟩; by_contra hne
  have hrk_ne : (if s₁.1 = 0 then idRankA w i₁ else idRankB w i₁) ≠
      (if s₁.1 = 0 then idRankA w i₂ else idRankB w i₂) := by
    by_cases h0 : s₁.1 = 0
    · simpa [h0] using fun hr ↦ hne (idRankA_injOn hi₁ hi₂ (hs₁ ▸ h0) (hs₂ ▸ h0) hr)
    · have h1 := fin2_eq_one_of_ne_zero h0
      simpa [h0] using fun hr ↦ hne (idRankB_injOn hi₁ hi₂ (hs₁ ▸ h1) (hs₂ ▸ h1) hr)
  exact torusBoundaryPos_ne_of_rank_ne hrk_ne (hrb i₁ hi₁ s₁ hs₁) (hrb i₂ hi₂ s₁ hs₂) heq

private lemma openEndpoints_inj {w : List (Fin 2 × Bool)} {i j : ℕ}
    (hi1 : 1 ≤ i) (hi : i < w.length) (hj1 : 1 ≤ j) (hj : j < w.length) :
    openIn w i ≠ openOut w j ∧ (openIn w i = openIn w j → i = j) ∧
      (openOut w i = openOut w j → i = j) := by
  have hdi := getD_eq w genA (by omega : i - 1 < w.length)
  have hdj := getD_eq w genA (by omega : j - 1 < w.length)
  have hdoi := getD_eq w genA hi; have hdoj := getD_eq w genA hj
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [openIn, openOut, hdi, hdoj] at h
    obtain ⟨hs, hidx⟩ := torusBoundaryPos_idRank_inj (by omega) hj (bar_fst _) rfl h
    subst hidx; exact bar_ne_self _ hs
  · simp only [openIn, hdi, hdj] at h
    have := (torusBoundaryPos_idRank_inj (by omega) (by omega) (bar_fst _) (bar_fst _) h).2; omega
  · simp only [openOut, hdoi, hdoj] at h; exact (torusBoundaryPos_idRank_inj hi hj rfl rfl h).2

private lemma card_filter_endpoint_in_ico {w : List (Fin 2 × Bool)} {M lo width : ℕ}
    (hM : M < w.length) {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ k, 1 ≤ k → k ≤ M → P k →
      (lo ≤ openIn w k ∧ openIn w k < lo + width) ∨
        (lo ≤ openOut w k ∧ openOut w k < lo + width)) :
    ((Finset.range (M + 1)).filter fun k ↦ 1 ≤ k ∧ P k).card ≤ width := by
  classical
  let pick (k : ℕ) : ℕ :=
    if lo ≤ openIn w k ∧ openIn w k < lo + width then openIn w k - lo else openOut w k - lo
  refine (Finset.card_le_card_of_injOn pick (fun k hk ↦ ?_) fun k₁ hk₁ k₂ hk₂ heq ↦ ?_).trans_eq
    (Finset.card_range width)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
    have := hP k hk.2.1 (by omega) hk.2.2; dsimp only [pick]; split_ifs <;> omega
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    have hor₁ := hP k₁ hk₁.2.1 (by omega) hk₁.2.2; have hor₂ := hP k₂ hk₂.2.1 (by omega) hk₂.2.2
    have h12 := openEndpoints_inj hk₁.2.1 (by omega : k₁ < w.length) hk₂.2.1 (by omega)
    have h21 := openEndpoints_inj hk₂.2.1 (by omega : k₂ < w.length) hk₁.2.1 (by omega)
    dsimp only [pick] at heq; split_ifs at heq with hc₁ hc₂ hc₂
    · exact h12.2.1 (by omega)
    · have := hor₂.resolve_left hc₂; exact absurd (by omega) h12.1
    · have := hor₁.resolve_left hc₁; exact absurd (by omega) h21.1
    · have := hor₁.resolve_left hc₁; have := hor₂.resolve_left hc₂; exact h12.2.2 (by omega)

private lemma card_pair_range_succ (P : ℕ → ℕ → Prop) [∀ i j, Decidable (P i j)] (M : ℕ) :
    (((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter fun ij ↦
      1 ≤ ij.1 ∧ ij.1 < ij.2 ∧ P ij.1 ij.2)).card =
    (((Finset.range M ×ˢ Finset.range M).filter fun ij ↦
      1 ≤ ij.1 ∧ ij.1 < ij.2 ∧ P ij.1 ij.2)).card +
    ((Finset.range M).filter fun i ↦ 1 ≤ i ∧ P i M).card := by
  classical
  set S₁ := (Finset.range M ×ˢ Finset.range M).filter fun ij ↦
    1 ≤ ij.1 ∧ ij.1 < ij.2 ∧ P ij.1 ij.2
  set F := (Finset.range M).filter fun i ↦ 1 ≤ i ∧ P i M
  let emb : ℕ ↪ ℕ × ℕ := ⟨fun i ↦ (i, M), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hunion : ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter fun ij ↦
      1 ≤ ij.1 ∧ ij.1 < ij.2 ∧ P ij.1 ij.2) = S₁ ∪ F.map emb := by
    ext ⟨i, j⟩
    simp only [S₁, F, emb, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_map]
    refine ⟨fun ⟨⟨_, hj⟩, hi1, hij, hc⟩ ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
      · exact Or.inl ⟨⟨by omega, hjm⟩, hi1, hij, hc⟩
      · exact Or.inr ⟨i, ⟨hij, hi1, hc⟩, rfl⟩
    · rintro (⟨⟨_, hjm⟩, hi1, hij, hc⟩ | ⟨a, ⟨ham, ha1, hc⟩, heq⟩)
      · exact ⟨⟨by omega, by omega⟩, hi1, hij, hc⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨⟨by omega, by omega⟩, ha1, ham, hc⟩
  have hdisj : Disjoint S₁ (F.map emb) := Finset.disjoint_left.mpr fun ⟨i, j⟩ h₁ h₂ ↦ by
    simp only [S₁, F, emb, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_map] at h₁ h₂
    obtain ⟨_, _, heq⟩ := h₂; obtain ⟨_, rfl⟩ := Prod.mk.inj heq; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]

private lemma natChordCross_congr_mono {f : ℕ → ℕ} (hmono : ∀ x y, f x < f y ↔ x < y)
    (a b c d : ℕ) : natChordCross (f a) (f b) (f c) (f d) ↔ natChordCross a b c d := by
  have hle (x y : ℕ) : f x ≤ f y ↔ x ≤ y := by rw [← not_lt, ← not_lt, hmono]
  have hmin (x y) : min (f x) (f y) = f (min x y) := by simp only [min_def, hle]; split_ifs <;> rfl
  have hmax (x y) : max (f x) (f y) = f (max x y) := by simp only [max_def, hle]; split_ifs <;> rfl
  simp only [natChordCross, hmin, hmax, hmono]

private lemma natChordCross_adjacent_false (n c d : ℕ) :
    ¬ natChordCross n (n + 1) c d ∧ ¬ natChordCross (n + 1) n c d := by
  simp only [natChordCross]; omega

private lemma natChordCross_shift_outside {p a b c d : ℕ} (hab : a ≤ b)
    (hc : ¬ (a ≤ c ∧ c ≤ b)) (hd : ¬ (a ≤ d ∧ d ≤ b)) :
    natChordCross p a c d ↔ natChordCross p b c d := by simp only [natChordCross]; omega

private lemma natChordCross_endpoint_between {a b c d : ℕ} (hab : a < b)
    (hcross : natChordCross a b c d ∨ natChordCross b a c d) :
    (a < c ∧ c < b) ∨ (a < d ∧ d < b) := by simp only [natChordCross] at hcross; omega

private lemma natChordCross_shift_B_aux {d lo hi p c : ℕ} (hlo : lo + 3 ≤ hi)
    (hp : p ≠ lo ∧ p ≠ hi ∧ p ≠ hi - 2 ∧ p ≠ hi - 1)
    (hc : c ≠ lo ∧ c ≠ hi ∧ c ≠ hi - 2 ∧ c ≠ hi - 1)
    (hcr : natChordCross d hi p c) (hnc : ¬ natChordCross d lo p c) :
    (lo + 1 ≤ p ∧ p < hi - 2) ∨ (lo + 1 ≤ c ∧ c < hi - 2) := by
  by_contra h
  exact hnc ((natChordCross_shift_outside (by omega : lo ≤ hi) (by omega) (by omega)).mpr hcr)

private lemma openCrossingsAB_insert_step {u : List (Fin 2 × Bool)}
    {x : Fin 2 × Bool} {φ : ℕ → ℕ} (hφ_mono : ∀ p q, φ p < φ q ↔ p < q)
    (hin_eq : ∀ k, 1 ≤ k → k ≤ u.length →
      openIn (u ++ [x, genBBar]) k = φ (openIn (u ++ [genBBar]) k))
    (hout_eq : ∀ k, k < u.length →
      openOut (u ++ [x, genBBar]) k = φ (openOut (u ++ [genBBar]) k))
    {bound : ℕ}
    (hstep :
      (((Finset.range u.length).filter fun i ↦
          1 ≤ i ∧ openCross (u ++ [x, genBBar]) i u.length).card +
       ((Finset.range (u.length + 1)).filter fun i ↦
          1 ≤ i ∧ openCross (u ++ [x, genBBar]) i (u.length + 1)).card) ≤
      ((Finset.range u.length).filter fun i ↦
          1 ≤ i ∧ openCross (u ++ [genBBar]) i u.length).card + bound) :
    openCrossingsAB (u ++ [x, genBBar]) ≤ openCrossingsAB (u ++ [genBBar]) + bound := by
  classical
  set m := u.length; set w := u ++ [genBBar]; set w' := u ++ [x, genBBar]
  simp only [openCrossingsAB, show w'.length = m + 2 by simp [w', m],
    show w.length = m + 1 by simp [w, m]]
  rw [card_pair_range_succ (openCross w') (m + 1), card_pair_range_succ (openCross w') m,
    card_pair_range_succ (openCross w) m]
  have hS : ((Finset.range m ×ˢ Finset.range m).filter fun ij ↦
        1 ≤ ij.1 ∧ ij.1 < ij.2 ∧ openCross w' ij.1 ij.2) =
      ((Finset.range m ×ˢ Finset.range m).filter fun ij ↦
        1 ≤ ij.1 ∧ ij.1 < ij.2 ∧ openCross w ij.1 ij.2) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine and_congr_right fun ⟨_, hj⟩ ↦ and_congr_right fun hi1 ↦ and_congr_right fun hij ↦ ?_
    simp only [openCross, hin_eq i hi1 (by omega), hout_eq i (by omega),
      hin_eq j (by omega) (by omega), hout_eq j hj]
    exact natChordCross_congr_mono hφ_mono _ _ _ _
  rw [hS]; omega

private lemma openCrossingsAB_sdiff_bound {w w' : List (Fin 2 × Bool)} {m lo width : ℕ}
    (hm_pos : 1 ≤ m) (hw' : m < w'.length)
    (himp : ∀ k, 1 ≤ k → k < m → openCross w' k m → ¬ openCross w k m →
      (lo ≤ openIn w' k ∧ openIn w' k < lo + width) ∨
        (lo ≤ openOut w' k ∧ openOut w' k < lo + width)) :
    ((Finset.range m).filter fun i ↦ 1 ≤ i ∧ openCross w' i m).card ≤
      ((Finset.range m).filter fun i ↦ 1 ≤ i ∧ openCross w i m).card + width := by
  classical
  set T_old := (Finset.range m).filter fun i ↦ 1 ≤ i ∧ openCross w i m
  set T_m := (Finset.range m).filter fun i ↦ 1 ≤ i ∧ openCross w' i m
  have hsub : T_m \ T_old ⊆ (Finset.range (m - 1 + 1)).filter fun k ↦
      1 ≤ k ∧ (openCross w' k m ∧ ¬ openCross w k m) := fun k hk ↦ by
    simp only [T_m, T_old, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.1.2.1, hk.1.2.2, fun ho ↦ hk.2 ⟨hk.1.1, hk.1.2.1, ho⟩⟩
  have hdiff : (T_m \ T_old).card ≤ width :=
    (Finset.card_le_card hsub).trans (card_filter_endpoint_in_ico (w := w') (M := m - 1)
      (by omega) fun k hk1 hkm ⟨hc1, hc2⟩ ↦ himp k hk1 (by omega) hc1 hc2)
  have h1 := Finset.card_sdiff_add_card_inter T_m T_old
  have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := T_m) (s₂ := T_old))
  omega

/-- Shift map on `[0, 2 * ka + 2 * kb)` from inserting a letter of type `c` before `genBBar`. -/
private def insertShift (c : Fin 2) (ka kb p : ℕ) : ℕ :=
  if c = 0 then (if p < ka then p else if p < ka + kb then p + 1 else p + 2)
  else (if p < ka + kb - 1 then p else if p < 2 * ka + kb then p + 1 else p + 2)

private lemma insertShift_mono (c : Fin 2) (ka kb p q : ℕ) :
    insertShift c ka kb p < insertShift c ka kb q ↔ p < q := by
  dsimp only [insertShift]; split_ifs <;> omega

private lemma openInsert_setup {u : List (Fin 2 × Bool)} (hu : u ≠ [])
    (hu0 : u[0]'(List.length_pos_iff.mpr hu) = genABar) (x : Fin 2 × Bool) :
    let m := u.length; let w := u ++ [genBBar]; let w' := u ++ [x, genBBar]
    let ka := letterCountA w; let kb := letterCountB w; let φ := insertShift x.1 ka kb
    (1 ≤ ka ∧ 1 ≤ kb) ∧
    (letterCountA w' = ka + if x.1 = 0 then 1 else 0) ∧
    (letterCountB w' = kb + if x.1 = 0 then 0 else 1) ∧
    (∀ k, 1 ≤ k → k ≤ m → openIn w' k = φ (openIn w k)) ∧
    (∀ k, k < m → openOut w' k = φ (openOut w k)) ∧
    (openOut w m = ka + kb - 1 ∧ φ (openOut w m) = ka + kb) ∧
    (openOut w' (m + 1) = ka + kb) ∧
    (∀ k, 1 ≤ k → k < m →
      (openCross w k m ↔ natChordCross (openIn w' m) (ka + kb) (openIn w' k) (openOut w' k))) := by
  set m := u.length; have hm_pos : 1 ≤ m := List.length_pos_iff.mpr hu
  set w := u ++ [genBBar]; set w' := u ++ [x, genBBar]
  set ka := letterCountA w; set kb := letterCountB w; set φ := insertShift x.1 ka kb
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hka_u : letterCountA u = ka := by simp [ka, w]
  have hkb_u : letterCountB u + 1 = kb := by simp [kb, w]
  have hka_pos : 1 ≤ ka := by
    have := idRankA_lt_letterCountA (w := u) (List.length_pos_iff.mpr hu) (by rw [hu0]); omega
  have hka' : letterCountA w' = ka + if x.1 = 0 then 1 else 0 := by
    rcases x with ⟨s, b⟩; fin_cases s <;> simp [w', ← hka_u]
  have hkb' : letterCountB w' = kb + if x.1 = 0 then 0 else 1 := by
    rcases x with ⟨s, b⟩; fin_cases s <;> simp [w', ← hkb_u]
  have hrA_eq (k) (hk : k ≤ m) : idRankA w k = idRankA u k ∧ idRankA w' k = idRankA u k := by
    simp [w, w', idRankA, List.take_append_of_le_length hk]
  have hrB_eq (k) (hk : k ≤ m) : idRankB w k = idRankB u k ∧ idRankB w' k = idRankB u k := by
    simp [w, w', idRankB, List.take_append_of_le_length hk]
  have hrB_m : idRankB w m = kb - 1 := by
    rw [(hrB_eq m le_rfl).1, idRankB_def, List.take_length, ← letterCountB_def]; omega
  have hget_w (k) (hk : k < m) : w.getD k genA = u[k]'hk := by
    rw [getD_eq w genA (by simp [w]; omega)]; exact List.getElem_append_left hk
  have hget_w' (k) (hk : k < m) : w'.getD k genA = u[k]'hk := by
    rw [getD_eq w' genA (by simp [w']; omega)]; exact List.getElem_append_left hk
  have hside (side : Fin 2 × Bool) (idx : ℕ) (hidx : idx < m) (hsf : side.1 = (u[idx]'hidx).1) :
      torusBoundaryPos (letterCountA w') (letterCountB w') (idRankA w') (idRankB w') side idx =
        φ (torusBoundaryPos ka kb (idRankA w) (idRankB w) side idx) := by
    have hb : if side.1 = 0 then idRankA u idx < ka else idRankB u idx < kb - 1 := by
      by_cases h0 : (u[idx]'hidx).1 = 0
      · have := idRankA_lt_letterCountA hidx h0; simp [hsf, h0]; omega
      · have := idRankB_lt_letterCountB hidx (fin2_eq_one_of_ne_zero h0); simp [hsf, h0]; omega
    obtain ⟨hrA1, hrA2⟩ := hrA_eq idx (Nat.le_of_lt hidx)
    obtain ⟨hrB1, hrB2⟩ := hrB_eq idx (Nat.le_of_lt hidx)
    rw [hka', hkb']
    by_cases hx0 : x.1 = 0 <;> by_cases h0 : side.1 = 0 <;> cases hs2 : side.2 <;>
      simp only [torusBoundaryPos, φ, insertShift, hx0, h0, hs2, hrA1, hrA2, hrB1, hrB2,
        ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> split_ifs <;> omega
  have hin_eq (k) (hk1 : 1 ≤ k) (hkm : k ≤ m) : openIn w' k = φ (openIn w k) := by
    simp only [openIn, hget_w (k - 1) (by omega), hget_w' (k - 1) (by omega)]
    exact hside _ (k - 1) (by omega) (bar_fst _)
  have hout_eq (k) (hkm : k < m) : openOut w' k = φ (openOut w k) := by
    simp only [openOut, hget_w k hkm, hget_w' k hkm]; exact hside _ k hkm rfl
  have hQ : openOut w m = ka + kb - 1 ∧ φ (openOut w m) = ka + kb := by
    have hgm : w.getD m genA = (1, false) := by rw [getD_eq w genA (by simp [w, m])]; simp [w, m]
    simp only [openOut, hgm, torusBoundaryPos, h10, ↓reduceIte, Bool.false_eq_true,
      hrB_m, φ, insertShift]; refine ⟨by omega, ?_⟩; split_ifs <;> omega
  have hQ' : openOut w' (m + 1) = ka + kb := by
    have hgm1 : w'.getD (m + 1) genA = (1, false) := by
      rw [getD_eq w' genA (by simp [w', m])]; simp [w', m]
    have htk : w'.take (m + 1) = u ++ [x] := by
      rw [show w' = (u ++ [x]) ++ [genBBar] by simp [w']]; exact List.take_left' (by simp [m])
    have hrB_m1 : idRankB w' (m + 1) = kb - 1 + if x.1 = 0 then 0 else 1 := by
      have hcu : u.countP (fun z ↦ z.1 == 1) = kb - 1 := by rw [← letterCountB_def]; omega
      rcases x with ⟨s, b⟩; fin_cases s <;> simp [idRankB, htk, hcu]
    simp only [openOut, hgm1, torusBoundaryPos, h10, ↓reduceIte, Bool.false_eq_true,
      hka', hrB_m1]; split_ifs <;> omega
  refine ⟨⟨hka_pos, by omega⟩, hka', hkb', hin_eq, hout_eq, hQ, hQ', fun k hk1 hkm ↦ ?_⟩
  rw [openCross, ← natChordCross_symm, ← natChordCross_congr_mono (f := φ) (insertShift_mono _ _ _),
    ← hin_eq m hm_pos le_rfl, hQ.2, ← hin_eq k hk1 (by omega), ← hout_eq k hkm]

private lemma openCrossingsAB_not_side (v : List (Fin 2 × Bool)) {k j : ℕ} (hk1 : 1 ≤ k)
    (hkv : k < v.length) (hj : j < v.length) (s : Fin 2 × Bool) (hs : s.1 = v[j].1)
    (hji : k - 1 = j → bar v[k - 1] ≠ s) (hjo : k ≠ j) (p : ℕ)
    (hp : p = openIn v k ∨ p = openOut v k) :
    p ≠ torusBoundaryPos (letterCountA v) (letterCountB v) (idRankA v) (idRankB v) s j :=
  fun heq ↦ by
  rcases hp with rfl | rfl
  · rw [openIn, getD_eq v genA (by omega)] at heq
    obtain ⟨h1, h2⟩ := torusBoundaryPos_idRank_inj (w := v) (by omega) hj (bar_fst _) hs heq
    exact hji h2 h1
  · rw [openOut, getD_eq v genA hkv] at heq
    exact hjo (torusBoundaryPos_idRank_inj (w := v) hkv hj rfl hs heq).2

private lemma openCrossingsAB_not_old_Q {u : List (Fin 2 × Bool)} (hu : u ≠ [])
    (hu0 : u[0]'(List.length_pos_iff.mpr hu) = genABar) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < u.length) :
    let w := u ++ [genBBar]
    openIn w k ≠ letterCountA w + letterCountB w - 1 ∧
      openOut w k ≠ letterCountA w + letterCountB w - 1 := by
  have hQ := (openInsert_setup hu hu0 genA).2.2.2.2.2.1.1
  have hm_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have hw_len : (u ++ [genBBar]).length = u.length + 1 := by simp
  exact ⟨fun hq ↦ (openEndpoints_inj (w := u ++ [genBBar]) hk1 (by omega) hm_pos (by omega)).1
      (by rw [hq, hQ]),
    fun hq ↦ by
      have := (openEndpoints_inj (w := u ++ [genBBar]) hk1 (by omega) hm_pos (by omega)).2.2
        (by rw [hq, hQ])
      omega⟩

private lemma filter_openCross_eq {w w' : List (Fin 2 × Bool)} {m : ℕ}
    (h : ∀ i, 1 ≤ i → i < m → (openCross w' i m ↔ openCross w i m)) :
    ((Finset.range m).filter fun i ↦ 1 ≤ i ∧ openCross w' i m) =
      ((Finset.range m).filter fun i ↦ 1 ≤ i ∧ openCross w i m) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun hi ↦ and_congr_right fun hi1 ↦ h i hi1 hi

private lemma openCrossingsAB_insert_B {u : List (Fin 2 × Bool)} (hu : u ≠ [])
    (hu0 : u[0]'(List.length_pos_iff.mpr hu) = genABar) (x : Fin 2 × Bool) (hx0 : x.1 ≠ 0) :
    (((Finset.range u.length).filter fun i ↦ 1 ≤ i ∧ openCross (u ++ [x, genBBar]) i u.length).card
      + ((Finset.range (u.length + 1)).filter fun i ↦
          1 ≤ i ∧ openCross (u ++ [x, genBBar]) i (u.length + 1)).card) ≤
    ((Finset.range u.length).filter fun i ↦ 1 ≤ i ∧ openCross (u ++ [genBBar]) i u.length).card +
      (letterCountA (u ++ [genBBar]) - 1) := by
  classical
  have hsetup := openInsert_setup hu hu0 x
  set m := u.length; set w := u ++ [genBBar]; set w' := u ++ [x, genBBar]
  set ka := letterCountA w; set kb := letterCountB w; set φ := insertShift x.1 ka kb
  change (((Finset.range m).filter fun i ↦ 1 ≤ i ∧ openCross w' i m).card +
      ((Finset.range (m + 1)).filter fun i ↦ 1 ≤ i ∧ openCross w' i (m + 1)).card) ≤
    ((Finset.range m).filter fun i ↦ 1 ≤ i ∧ openCross w i m).card + (ka - 1)
  have hm_pos : 1 ≤ m := List.length_pos_iff.mpr hu
  obtain ⟨⟨hka_pos, hkb_pos⟩, hka', hkb', hin_eq, hout_eq, hQ, hQ', hold_iff⟩ := hsetup
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hx1 : x.1 = 1 := fin2_eq_one_of_ne_zero hx0
  simp only [hx0, ↓reduceIte, add_zero] at hka' hkb'
  have hw_len : w.length = m + 1 := by simp [w, m]
  have hw'_len : w'.length = m + 2 := by simp [w', m]
  have hget_w'm : w'.getD m genA = x := by rw [getD_eq w' genA (by omega)]; simp [w', m]
  have hcu : letterCountB u = kb - 1 := by
    have : letterCountB u + 1 = kb := by simp [kb, w]
    omega
  have hrB_m : idRankB w' m = kb - 1 := by
    rw [idRankB_def, show w'.take m = u by simp [w', m], ← letterCountB_def]; exact hcu
  have hnot_old_Q := openCrossingsAB_not_old_Q hu hu0
  have hnot_unused (k) (hk1 : 1 ≤ k) (hkm : k ≤ m) (p) (hp : p = openIn w' k ∨ p = openOut w' k) :
      p ≠ 2 * ka + kb ∧ p ≠ 2 * ka + kb + 1 := by
    have hw'0 : w'[0]'(by omega) = genABar := by
      rw [List.getElem_append_left (List.length_pos_iff.mpr hu)]; exact hu0
    have hw'm1 : w'[m + 1]'(by omega) = genBBar := by simp [w', m]
    have hpos0 : torusBoundaryPos (letterCountA w') (letterCountB w') (idRankA w') (idRankB w')
        genABar 0 = 2 * ka + kb := by simp [torusBoundaryPos, idRankA, hka', hkb']; omega
    have hpos1 : torusBoundaryPos (letterCountA w') (letterCountB w') (idRankA w') (idRankB w')
        genB (m + 1) = 2 * ka + kb + 1 := by
      have htk : w'.take (m + 1) = u ++ [x] := by
        rw [show w' = (u ++ [x]) ++ [genBBar] by simp [w']]; exact List.take_left' (by simp [m])
      have hrBm1 : idRankB w' (m + 1) = kb := by
        have hxb : (x.1 == 1) = true := by rw [hx1]; decide
        have hcu' : u.countP (fun z ↦ z.1 == 1) = kb - 1 := by rw [← letterCountB_def]; exact hcu
        simp [idRankB, htk, hxb, hcu']; omega
      simp [torusBoundaryPos, h10, hka', hkb', hrBm1]; omega
    exact ⟨hpos0 ▸ openCrossingsAB_not_side w' hk1 (by omega) (by omega) genABar (by rw [hw'0])
        (fun h ↦ by simp only [h, hw'0]; exact bar_ne_self _) (by omega) p hp,
      hpos1 ▸ openCrossingsAB_not_side w' hk1 (by omega) (by omega) genB (by rw [hw'm1])
        (fun h ↦ by omega) (by omega) p hp⟩
  have hnot_endB (k) (hk1 : 1 ≤ k) (hkm : k < m) (p) (hp : p = openIn w' k ∨ p = openOut w' k) :
      p ≠ ka + kb - 1 ∧ p ≠ ka + kb ∧ p ≠ 2 * ka + kb + 2 := by
    have hφr (q) (hq1 : q ≠ ka + kb - 1) (hq2 : q ≠ 2 * ka + kb) :
        φ q ≠ ka + kb - 1 ∧ φ q ≠ ka + kb ∧ φ q ≠ 2 * ka + kb + 2 := by
      simp only [φ, insertShift, hx0, ↓reduceIte]; split_ifs <;> omega
    have hbm : torusBoundaryPos (letterCountA w) (letterCountB w) (idRankA w) (idRankB w) genB m =
        2 * ka + kb := by
      have hrbw : idRankB w m = kb - 1 := by
        rw [idRankB_def, show w.take m = u by simp [w, m], ← letterCountB_def]; exact hcu
      simp [torusBoundaryPos, h10, hrbw, ka, kb]
    have h2_old (q) (hq : q = openIn w k ∨ q = openOut w k) : q ≠ 2 * ka + kb :=
      hbm ▸ openCrossingsAB_not_side w hk1 (by omega) (by omega) genB
        (by rw [show w[m]'(by omega) = genBBar by simp [w, m]]) (fun h ↦ by omega) (by omega) q hq
    rcases hp with rfl | rfl
    · rw [hin_eq k hk1 (by omega)]; exact hφr _ (hnot_old_Q k hk1 hkm).1 (h2_old _ (Or.inl rfl))
    · rw [hout_eq k hkm]; exact hφr _ (hnot_old_Q k hk1 hkm).2 (h2_old _ (Or.inr rfl))
  cases hx2 : x.2
  · have hX1 : openOut w' m = ka + kb - 1 := by
      simp only [openOut, hget_w'm, torusBoundaryPos, hx1, h10, hx2, ↓reduceIte,
        Bool.false_eq_true, hka', hrB_m]; omega
    have hX2 : openIn w' (m + 1) = 2 * ka + kb + 2 := by
      simp only [openIn, Nat.add_sub_cancel, hget_w'm, torusBoundaryPos, bar_fst, bar_snd,
        hx1, h10, hx2, ↓reduceIte, Bool.not_false, hka', hkb', hrB_m]; omega
    have hTm_eq := filter_openCross_eq (w := w) (w' := w') (m := m) fun i hi1 hi ↦ by
      have := hnot_endB i hi1 hi _ (Or.inl rfl); have := hnot_endB i hi1 hi _ (Or.inr rfl)
      rw [hold_iff i hi1 hi, openCross, ← natChordCross_symm, hX1]
      exact natChordCross_shift_outside (a := ka + kb - 1) (b := ka + kb) (by omega) (by omega)
        (by omega)
    have hTm1_le := card_filter_endpoint_in_ico (w := w') (M := m) (lo := ka + kb + 1)
      (width := ka - 1) (P := fun k ↦ openCross w' k (m + 1)) (by omega) fun k hk1 hkm hc ↦ by
      simp only [openCross, hX2, hQ'] at hc
      have := natChordCross_endpoint_between (a := ka + kb) (b := 2 * ka + kb + 2) (by omega)
        (Or.inr ((natChordCross_symm _ _ _ _).mp hc))
      have := hnot_unused k hk1 hkm _ (Or.inl rfl); have := hnot_unused k hk1 hkm _ (Or.inr rfl)
      omega
    rw [hTm_eq]; omega
  · have hX1 : openOut w' m = 2 * ka + kb + 2 := by
      simp only [openOut, hget_w'm, torusBoundaryPos, hx1, h10, hx2, ↓reduceIte,
        hka', hkb', hrB_m]; omega
    have hX2 : openIn w' (m + 1) = ka + kb - 1 := by
      simp only [openIn, Nat.add_sub_cancel, hget_w'm, torusBoundaryPos, bar_fst, bar_snd,
        hx1, h10, hx2, ↓reduceIte, Bool.not_true, Bool.false_eq_true, hka', hrB_m]; omega
    have hTm1_zero : ((Finset.range (m + 1)).filter fun i ↦
        1 ≤ i ∧ openCross w' i (m + 1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _; simp only [openCross, hX2, hQ', not_and]; intro _ hc
      have hc' : natChordCross (ka + kb - 1) (ka + kb - 1 + 1) (openIn w' k) (openOut w' k) := by
        rw [show ka + kb - 1 + 1 = ka + kb by omega]; exact (natChordCross_symm _ _ _ _).mp hc
      exact (natChordCross_adjacent_false (ka + kb - 1) _ _).1 hc'
    have hTm_le := openCrossingsAB_sdiff_bound (w := w) (w' := w') (m := m) (lo := ka + kb + 1)
      (width := ka - 1) hm_pos (by omega) fun k hk1 hk_lt hc_new hnc_old ↦ by
      obtain ⟨_, hp1, hp2⟩ := hnot_endB k hk1 hk_lt _ (Or.inl rfl)
      obtain ⟨_, hc1, hc2⟩ := hnot_endB k hk1 hk_lt _ (Or.inr rfl)
      obtain ⟨hp3, hp4⟩ := hnot_unused k hk1 (Nat.le_of_lt hk_lt) _ (Or.inl rfl)
      obtain ⟨hc3, hc4⟩ := hnot_unused k hk1 (Nat.le_of_lt hk_lt) _ (Or.inr rfl)
      rw [hold_iff k hk1 hk_lt] at hnc_old
      have hc_new' : natChordCross (openIn w' m) (2 * ka + kb + 2) (openIn w' k) (openOut w' k) :=
        by simpa [openCross, hX1, natChordCross_symm] using hc_new
      have hres := natChordCross_shift_B_aux (lo := ka + kb) (hi := 2 * ka + kb + 2) (by omega)
        ⟨hp1, hp2, by simpa using hp3, by simpa using hp4⟩
        ⟨hc1, hc2, by simpa using hc3, by simpa using hc4⟩ hc_new' hnc_old
      simpa [show ka + kb + 1 + (ka - 1) = 2 * ka + kb by omega] using hres
    omega

private lemma openCrossingsAB_insert {u : List (Fin 2 × Bool)} (hu : u ≠ [])
    (hu0 : u[0]'(List.length_pos_iff.mpr hu) = genABar) (x : Fin 2 × Bool) :
    openCrossingsAB (u ++ [x, genBBar]) ≤ openCrossingsAB (u ++ [genBBar]) +
      if x.1 = 0 then letterCountB (u ++ [genBBar]) - 1
      else letterCountA (u ++ [genBBar]) - 1 := by
  classical
  have hsetup := openInsert_setup hu hu0 x
  set m := u.length; set w := u ++ [genBBar]; set w' := u ++ [x, genBBar]
  set ka := letterCountA w; set kb := letterCountB w; set φ := insertShift x.1 ka kb
  have hm_pos : 1 ≤ m := List.length_pos_iff.mpr hu
  obtain ⟨⟨hka_pos, hkb_pos⟩, hka', hkb', hin_eq, hout_eq, hQ, hQ', hold_iff⟩ := hsetup
  refine openCrossingsAB_insert_step (insertShift_mono x.1 ka kb) hin_eq hout_eq ?_
  by_cases hx0 : x.1 = 0
  · simp only [hx0, ↓reduceIte] at hka' hkb' ⊢
    change (((Finset.range m).filter fun i ↦ 1 ≤ i ∧ openCross w' i m).card +
        ((Finset.range (m + 1)).filter fun i ↦ 1 ≤ i ∧ openCross w' i (m + 1)).card) ≤
      ((Finset.range m).filter fun i ↦ 1 ≤ i ∧ openCross w i m).card + (kb - 1)
    have hw'_len : w'.length = m + 2 := by simp [w', m]
    have hget_w'm : w'.getD m genA = x := by rw [getD_eq w' genA (by omega)]; simp [w', m]
    have hrA_m : idRankA w' m = ka := by
      simp [idRankA_def, show w'.take m = u by simp [w', m], ← letterCountA_def, ka, w]
    have hnot_old_Q := openCrossingsAB_not_old_Q hu hu0
    have hnot_end (k) (hk1 : 1 ≤ k) (hkm : k < m) (p) (hp : p = openIn w' k ∨ p = openOut w' k) :
        p ≠ ka ∧ p ≠ ka + kb ∧ p ≠ ka + kb + 1 := by
      have hφr (q) (hq : q ≠ ka + kb - 1) : φ q ≠ ka ∧ φ q ≠ ka + kb ∧ φ q ≠ ka + kb + 1 := by
        simp only [φ, insertShift, hx0, ↓reduceIte]; split_ifs <;> omega
      rcases hp with rfl | rfl
      · rw [hin_eq k hk1 (by omega)]; exact hφr _ (hnot_old_Q k hk1 hkm).1
      · rw [hout_eq k hkm]; exact hφr _ (hnot_old_Q k hk1 hkm).2
    cases hx2 : x.2
    · have hX1 : openOut w' m = ka + kb + 1 := by
        simp only [openOut, hget_w'm, torusBoundaryPos, hx0, hx2, ↓reduceIte,
          Bool.false_eq_true, hka', hkb', hrA_m]; omega
      have hX2 : openIn w' (m + 1) = ka := by
        simp only [openIn, Nat.add_sub_cancel, hget_w'm, torusBoundaryPos, bar_fst, bar_snd,
          hx0, hx2, ↓reduceIte, Bool.not_false, hrA_m]
      have hTm_eq := filter_openCross_eq (w := w) (w' := w') (m := m) fun i hi1 hi ↦ by
        have := hnot_end i hi1 hi _ (Or.inl rfl); have := hnot_end i hi1 hi _ (Or.inr rfl)
        rw [hold_iff i hi1 hi, openCross, ← natChordCross_symm, hX1]
        exact (natChordCross_shift_outside (a := ka + kb) (b := ka + kb + 1)
          (by omega) (by omega) (by omega)).symm
      have hTm1_le := card_filter_endpoint_in_ico (w := w') (M := m) (lo := ka + 1)
        (width := kb - 1) (P := fun k ↦ openCross w' k (m + 1)) (by omega) fun k hk1 hkm hc ↦ by
          simp only [openCross, hX2, hQ'] at hc
          have := natChordCross_endpoint_between (a := ka) (b := ka + kb) (by omega)
            (Or.inl ((natChordCross_symm _ _ _ _).mp hc)); omega
      rw [hTm_eq]; omega
    · have hX1 : openOut w' m = ka := by
        simp only [openOut, hget_w'm, torusBoundaryPos, hx0, hx2, ↓reduceIte, hrA_m]
      have hX2 : openIn w' (m + 1) = ka + kb + 1 := by
        simp only [openIn, Nat.add_sub_cancel, hget_w'm, torusBoundaryPos, bar_fst, bar_snd,
          hx0, hx2, ↓reduceIte, Bool.not_true, Bool.false_eq_true, hka', hkb', hrA_m]; omega
      have hTm1_zero : ((Finset.range (m + 1)).filter fun i ↦
          1 ≤ i ∧ openCross w' i (m + 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _; simp only [openCross, hX2, hQ', not_and]
        exact fun _ hc ↦ (natChordCross_adjacent_false (ka + kb) _ _).2
          ((natChordCross_symm _ _ _ _).mp hc)
      have hTm_le := openCrossingsAB_sdiff_bound (w := w) (w' := w') (m := m) (lo := ka + 1)
        (width := kb - 1) hm_pos (by omega) fun k hk1 hk_lt hc_new hnc_old ↦ by
        have := hnot_end k hk1 hk_lt _ (Or.inl rfl); have := hnot_end k hk1 hk_lt _ (Or.inr rfl)
        rw [hold_iff k hk1 hk_lt] at hnc_old
        have hc_new' : natChordCross (openIn w' m) ka (openIn w' k) (openOut w' k) := by
          simpa [openCross, hX1, natChordCross_symm] using hc_new
        by_contra hnone
        exact hnc_old ((natChordCross_shift_outside (a := ka) (b := ka + kb) (by omega)
          (by omega) (by omega)).mp hc_new')
      omega
  · simp only [hx0, ↓reduceIte]; exact openCrossingsAB_insert_B hu hu0 x hx0

private lemma openCrossingsAB_le (tl : List (Fin 2 × Bool)) :
    openCrossingsAB (genABar :: tl ++ [genBBar]) ≤
      (letterCountA (genABar :: tl ++ [genBBar]) - 1) *
        (letterCountB (genABar :: tl ++ [genBBar]) - 1) := by
  induction tl using List.reverseRecOn with
  | nil =>
    have hempty : ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
        1 ≤ ij.1 ∧ ij.1 < ij.2 ∧ openCross [genABar, genBBar] ij.1 ij.2) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ⟨i, j⟩ h ↦ by
        simp only [Finset.mem_product, Finset.mem_range] at h; omega
    simp [openCrossingsAB, hempty]
  | append_singleton ys x ih =>
    rw [show genABar :: (ys ++ [x]) ++ [genBBar] = (genABar :: ys) ++ [x, genBBar] by simp]
    have hsetup := openInsert_setup (u := genABar :: ys) (List.cons_ne_nil _ _) rfl x
    set u := genABar :: ys
    obtain ⟨⟨hka_pos, hkb_pos⟩, hka', hkb', -⟩ := hsetup
    refine ((openCrossingsAB_insert (u := u) (List.cons_ne_nil _ _) rfl x).trans
      (Nat.add_le_add_right ih _)).trans_eq ?_
    rw [hka', hkb']; by_cases hx0 : x.1 = 0 <;> simp only [hx0, ↓reduceIte, add_zero]
    · rw [show letterCountA (u ++ [genBBar]) + 1 - 1 = letterCountA (u ++ [genBBar]) - 1 + 1 by
        omega]; ring
    · rw [show letterCountB (u ++ [genBBar]) + 1 - 1 = letterCountB (u ++ [genBBar]) - 1 + 1 by
        omega]; ring

/-- Open-chain insertion bound: for a word `w` of length at least `2` starting with `genABar` and
ending with `genBBar`, the crossing count of its identity-ranked chord diagram is at most
`(letterCountA w - 1) * (letterCountB w - 1)`. -/
theorem chordCrossings_idRank_le_of_ends {w : List (Fin 2 × Bool)}
    (hlen : 2 ≤ w.length) (hw0 : w[0]'(by omega) = genABar)
    (hwlast : w[w.length - 1]'(by omega) = genBBar) :
    chordCrossings (letterCountA w) (letterCountB w) (idRankA w) (idRankB w) w ≤
      (letterCountA w - 1) * (letterCountB w - 1) := by
  classical
  have hdecomp : ∃ tl, w = genABar :: tl ++ [genBBar] := by
    rcases w with _ | ⟨c, rest⟩
    · simp at hlen
    · simp only [List.getElem_cons_zero] at hw0; subst hw0
      have hrest : rest ≠ [] := fun hr ↦ by subst hr; simp at hlen
      refine ⟨rest.dropLast, ?_⟩
      have hgl : rest.getLast hrest = genBBar := by
        rw [← List.getLast_cons (a := genABar) hrest, List.getLast_eq_getElem]; exact hwlast
      simpa [hgl] using congrArg (genABar :: ·) (List.dropLast_append_getLast hrest).symm
  obtain ⟨tl, rfl⟩ := hdecomp
  refine le_trans ?_ (openCrossingsAB_le tl)
  set w := genABar :: tl ++ [genBBar]; set ka := letterCountA w; set kb := letterCountB w
  set rA := idRankA w; set rB := idRankB w
  change 2 ≤ w.length at hlen
  have hw0' : w[0]'(by omega) = (0, false) := hw0
  have hwlast' : w[w.length - 1]'(by omega) = (1, false) := hwlast
  rw [chordCrossings, openCrossingsAB]
  set F := (Finset.range w.length ×ˢ Finset.range w.length).filter fun ij ↦
    1 ≤ ij.1 ∧ ij.1 < ij.2 ∧ openCross w ij.1 ij.2
  rw [← (Nat.card_eq_fintype_card.trans (Fintype.card_coe F) : Nat.card ↥F = F.card)]
  have h0_no_cross (j : Fin w.length) :
      ¬ natChordCross (inPos ka kb rA rB w ⟨0, by omega⟩) (outPos ka kb rA rB w ⟨0, by omega⟩)
        (inPos ka kb rA rB w j) (outPos ka kb rA rB w j) := by
    have hka_pos : 1 ≤ ka := by
      have := idRankA_lt_letterCountA (w := w) (i := 0) (by omega) (by rw [hw0']); omega
    have hprev0 : (finPrev (⟨0, by omega⟩ : Fin w.length)).val = w.length - 1 := by
      simp [finPrev_val, Nat.mod_eq_of_lt (by omega : w.length - 1 < w.length)]
    have hrB_last : rB (w.length - 1) = kb - 1 := by
      have hcb : kb = letterCountB (genABar :: tl) + 1 := by simp [kb, w]
      rw [show rB (w.length - 1) = idRankB w (w.length - 1) from rfl, idRankB_def,
        show w.take (w.length - 1) = genABar :: tl by simp [w, List.take_left'],
        ← letterCountB_def]
      omega
    have hin0 : inPos ka kb rA rB w ⟨0, by omega⟩ = 2 * ka + kb := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [inPos, hprev0, hwlast', torusBoundaryPos, bar_fst, bar_snd,
        h10, ↓reduceIte, Bool.not_false, hrB_last]; omega
    have hout0 : outPos ka kb rA rB w ⟨0, by omega⟩ = 2 * ka + kb - 1 := by
      simp only [outPos, hw0', torusBoundaryPos, ↓reduceIte, Bool.false_eq_true,
        rA, idRankA, List.take_zero, List.countP_nil]; omega
    rw [hin0, hout0]; intro hc
    rw [← show 2 * ka + kb - 1 + 1 = 2 * ka + kb by omega] at hc
    exact (natChordCross_adjacent_false _ _ _).2 hc
  have hin_eq (k : Fin w.length) (hk1 : 1 ≤ k.val) : inPos ka kb rA rB w k = openIn w k.val := by
    have hpk : (finPrev k).val = k.val - 1 := by
      simp only [finPrev_val]
      rw [show k.val + (w.length - 1) = w.length + (k.val - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [inPos, openIn, getD_eq w genA (by omega : k.val - 1 < w.length)]; simp only [hpk]; rfl
  have hout_eq (k : Fin w.length) : outPos ka kb rA rB w k = openOut w k.val := by
    rw [outPos, openOut, getD_eq w genA k.isLt]
  let pairToOrd (p : DistinctPair w.length) : ℕ × ℕ :=
    Sym2.lift ⟨fun a b : Fin w.length ↦ (min a.val b.val, max a.val b.val),
      fun _ _ ↦ by simp [min_comm, max_comm]⟩ p.val
  have hmem_ab (a b : Fin w.length) (hlt : a.val < b.val)
      (hcp : natChordCross (inPos ka kb rA rB w a) (outPos ka kb rA rB w a)
        (inPos ka kb rA rB w b) (outPos ka kb rA rB w b)) : (a.val, b.val) ∈ F := by
    have ha1 : 1 ≤ a.val := by
      by_contra ha0; rw [show a = ⟨0, by omega⟩ from Fin.ext (by simp; omega)] at hcp
      exact h0_no_cross b hcp
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨a.isLt, b.isLt⟩, ha1, hlt, ?_⟩
    rwa [openCross, ← hin_eq a ha1, ← hout_eq a, ← hin_eq b (by omega), ← hout_eq b]
  have hmem (p : {p : DistinctPair w.length // isCrossingPair ka kb rA rB w p}) :
      pairToOrd p.1 ∈ F := by
    rcases p with ⟨⟨sp, hsp⟩, hcp⟩
    induction sp using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hsp
      change natChordCross (inPos _ _ _ _ w a) (outPos _ _ _ _ w a)
        (inPos _ _ _ _ w b) (outPos _ _ _ _ w b) at hcp
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
      · simpa [pairToOrd, min_eq_left (Nat.le_of_lt hlt), max_eq_right (Nat.le_of_lt hlt)] using
          hmem_ab a b hlt hcp
      · simpa [pairToOrd, min_eq_right (Nat.le_of_lt hlt), max_eq_left (Nat.le_of_lt hlt)] using
          hmem_ab b a hlt ((natChordCross_symm _ _ _ _).mp hcp)
  refine Nat.card_le_card_of_injective (fun p ↦ ⟨pairToOrd p.1, hmem p⟩) fun p₁ p₂ heq ↦ ?_
  have heq' : pairToOrd p₁.1 = pairToOrd p₂.1 := Subtype.mk.inj heq
  rcases p₁ with ⟨⟨s₁, hs₁⟩, hp₁⟩; rcases p₂ with ⟨⟨s₂, hs₂⟩, hp₂⟩
  refine Subtype.ext (Subtype.ext ?_); change s₁ = s₂
  induction s₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction s₂ using Sym2.ind with
    | _ a₂ b₂ =>
      simp only [pairToOrd, Sym2.lift_mk, Prod.mk.injEq] at heq'
      have hsym (a b : Fin w.length) :
          s(a, b) = s(⟨min a.val b.val, by omega⟩, ⟨max a.val b.val, by omega⟩) := by
        rcases le_total a.val b.val with h | h
        · simp [min_eq_left h, max_eq_right h]
        · rw [Sym2.eq_swap]; simp [min_eq_right h, max_eq_left h]
      exact (hsym a₁ b₁).trans
        ((congrArg₂ (s(·, ·)) (Fin.ext heq'.1) (Fin.ext heq'.2)).trans (hsym a₂ b₂).symm)

/-- Combined self-intersection product bound for a primitive cyclically reduced word `w` of length
at least `2` starting with `genABar` and ending with `genBBar`:
`wordSelfIntersection torusOrder w ≤ (letterCountA w - 1) * (letterCountB w - 1)`. -/
theorem wordSelfIntersection_torusOrder_le_prod_of_ends {w : List (Fin 2 × Bool)}
    (hlen : 2 ≤ w.length) (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w))
    (hw0 : w[0]'(by omega) = genABar) (hwlast : w[w.length - 1]'(by omega) = genBBar) :
    wordSelfIntersection torusOrder w ≤ (letterCountA w - 1) * (letterCountB w - 1) :=
  (wordSelfIntersection_torusOrder_le_chordCrossings
    (List.ne_nil_of_length_pos (by omega)) hcr hprim
    (fun i hi ↦ idRankA_lt_letterCountA i.isLt hi)
    (fun i hi ↦ idRankB_lt_letterCountB i.isLt hi)
    (fun i j hi hj hr ↦ Fin.ext (idRankA_injOn i.isLt j.isLt hi hj hr))
    (fun i j hi hj hr ↦ Fin.ext (idRankB_injOn i.isLt j.isLt hi hj hr))).trans
    (chordCrossings_idRank_le_of_ends hlen hw0 hwlast)

end OpenChainInduction

end SymbolicCoding
