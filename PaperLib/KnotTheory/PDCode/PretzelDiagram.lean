module

public import PaperLib.KnotTheory.PDCode.SeifertGraph
public import PaperLib.KnotTheory.FloerHomology.PretzelLSpace.OddPretzel
public import TauCeti.KnotTheory.PDCode.Planar

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Standard Oriented Planar Diagrams of Odd Pretzel Knots

This module constructs the canonical oriented planar diagram code `pretzelPDCode p hp` of every
odd pretzel knot $P(a_1, \dots, a_n)$ (`hp : PaperLib.KnotTheory.IsOddPretzel p`), and proves its
exact combinatorial invariants: single-component knot property (`componentCount = 1`), spherical
planarity (`IsPlanar`), crossing signs (`-Int.sign p[i]`), writhe (`-p.sum`), explicit Seifert
circle classification `SeifertCircle ≃ Bool ⊕ (Σ i : Fin p.length, Fin (p[i].natAbs - 1))`,
connected Seifert graph (`seifertComponentCount = 1`), signed-subgraph component counts $O_+(D)$
and $O_-(D)$, slice–Bennequin linear-combination evaluations, and explicit small-parameter
evaluations.

## Main declarations

* `TauCeti.OrientedPDCode.pretzelCrossingEquiv`, `pretzelPDCode`: crossing bijection and standard
  oriented PD-code of an odd pretzel knot `p : List ℤ`
  (`hp : PaperLib.KnotTheory.IsOddPretzel p`).
* `TauCeti.OrientedPDCode.pretzelPDCode_crossingSign`, `pretzelPDCode_writhe`,
  `pretzelPDCode_writhe_eq_negAbsSum_sub_posAbsSum`.
* `TauCeti.OrientedPDCode.pretzelPDCode_componentCount`, `pretzelPDCode_isConnected`,
  `pretzelPDCode_faceCount`, `pretzelPDCode_isPlanar`.
* `TauCeti.OrientedPDCode.PretzelSeifertIndex`, `pretzelSeifertCircleEquiv`,
  `pretzelPDCode_seifertCircleCount`, `pretzelPDCode_seifertComponentCount`,
  `pretzelPDCode_posSeifertComponentCount`, `pretzelPDCode_negSeifertComponentCount`.
* `TauCeti.OrientedPDCode.pretzelPDCode_bennequin_lower`, `pretzelPDCode_bennequin_upper`.
* `TauCeti.OrientedPDCode.pretzelPDCode_benchmark_one`,
  `pretzelPDCode_benchmark_one_negFive_negThree`, `pretzelPDCode_benchmark_trefoils`.
-/

public section

namespace TauCeti

open Equiv Equiv.Perm PDCode

namespace OrientedPDCode

/-! ### 1. Crossing Indexing and Diagram Construction -/

private theorem fin_sum_map_eq_list_sum {α M : Type*} [AddCommMonoid M] :
    ∀ (l : List α) (f : α → M), (∑ i : Fin l.length, f l[i]) = (l.map f).sum
  | [], _ => by simp
  | a :: t, f => by
      simp only [List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
      congr 1; exact fin_sum_map_eq_list_sum t f

/-- Explicit bijection indexing the crossings of the standard pretzel diagram by pairs `(i, k)`,
where `i : Fin p.length` is the twist block and `k : Fin p[i].natAbs` is the crossing position
numbered from top (`0`) to bottom (`|p[i]| - 1`). -/
def pretzelCrossingEquiv (p : List ℤ) :
    (Σ i : Fin p.length, Fin p[i].natAbs) ≃ Fin (p.map Int.natAbs).sum :=
  finSigmaFinEquiv.trans (finCongr (fin_sum_map_eq_list_sum p Int.natAbs))

private abbrev PretzelSlot (p : List ℤ) : Type :=
  (Σ i : Fin p.length, Fin p[i].natAbs) × Fin 4

private def pretzelSlotEquiv (p : List ℤ) :
    PretzelSlot p ≃ Fin (4 * (p.map Int.natAbs).sum) :=
  (Equiv.prodCongr (pretzelCrossingEquiv p) (Equiv.refl (Fin 4))).trans
    (crossingSlotEquiv (p.map Int.natAbs).sum)

private lemma natAbs_pos_of_oddPretzel {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) : 0 < p[i].natAbs :=
  hp.natAbs_pos_of_mem (List.getElem_mem i.isLt)

private def pretzelBotFin {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) : Fin p[i].natAbs :=
  ⟨p[i].natAbs - 1, Nat.sub_lt (natAbs_pos_of_oddPretzel hp i) Nat.one_pos⟩

private def pretzelTopFin {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) : Fin p[i].natAbs :=
  ⟨0, natAbs_pos_of_oddPretzel hp i⟩

@[simp] private lemma pretzelTopFin_val {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) : (pretzelTopFin hp i).val = 0 := rfl
@[simp] private lemma pretzelBotFin_val {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) : (pretzelBotFin hp i).val = p[i].natAbs - 1 := rfl
private lemma not_pretzelBotFin_add_one_lt {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) : ¬((pretzelBotFin hp i).val + 1 < p[i].natAbs) := by
  have h := natAbs_pos_of_oddPretzel hp i; simp only [pretzelBotFin_val]; omega
private lemma last_even_of_oddPretzel {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) : (p[i].natAbs - 1) % 2 = 0 := by
  obtain ⟨k, hk⟩ := hp.2 p[i] (List.getElem_mem i.isLt); omega

private lemma pretzelSlot_ext {p : List ℤ} {i₁ i₂ : Fin p.length}
    {k₁ : Fin p[i₁].natAbs} {k₂ : Fin p[i₂].natAbs} {s₁ s₂ : Fin 4}
    (hi : i₁ = i₂) (hk : k₁.val = k₂.val) (hs : s₁ = s₂) :
    ((⟨i₁, k₁⟩, s₁) : PretzelSlot p) = (⟨i₂, k₂⟩, s₂) := by
  subst hi; subst hs; exact Prod.ext (congrArg (Sigma.mk i₁) (Fin.ext hk)) rfl

private def pretzelArcFun (p : List ℤ) (hp : PaperLib.KnotTheory.IsOddPretzel p) :
    PretzelSlot p → PretzelSlot p
  | (⟨i, k⟩, 0) =>
      if h : k.val = 0 then (⟨(finRotate p.length).symm i, pretzelTopFin hp _⟩, 3)
      else (⟨i, ⟨k.val - 1, by omega⟩⟩, 1)
  | (⟨i, k⟩, 1) =>
      if h : k.val + 1 < p[i].natAbs then (⟨i, ⟨k.val + 1, h⟩⟩, 0)
      else (⟨(finRotate p.length).symm i, pretzelBotFin hp _⟩, 2)
  | (⟨i, k⟩, 2) =>
      if h : k.val + 1 < p[i].natAbs then (⟨i, ⟨k.val + 1, h⟩⟩, 3)
      else (⟨finRotate p.length i, pretzelBotFin hp _⟩, 1)
  | (⟨i, k⟩, 3) =>
      if h : k.val = 0 then (⟨finRotate p.length i, pretzelTopFin hp _⟩, 0)
      else (⟨i, ⟨k.val - 1, by omega⟩⟩, 2)

private lemma pretzelArcFun_zero_top {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) (k : Fin p[i].natAbs) (hk : k.val = 0) :
    pretzelArcFun p hp (⟨i, k⟩, 0) = (⟨(finRotate p.length).symm i, pretzelTopFin hp _⟩, 3) := by
  simp only [pretzelArcFun, hk, ↓reduceDIte]
private lemma pretzelArcFun_zero_pos {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) (k : Fin p[i].natAbs) (hk : k.val ≠ 0) :
    pretzelArcFun p hp (⟨i, k⟩, 0) = (⟨i, ⟨k.val - 1, by omega⟩⟩, 1) := by
  simp only [pretzelArcFun, hk, ↓reduceDIte]
private lemma pretzelArcFun_one_lt {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) (k : Fin p[i].natAbs) (hk : k.val + 1 < p[i].natAbs) :
    pretzelArcFun p hp (⟨i, k⟩, 1) = (⟨i, ⟨k.val + 1, hk⟩⟩, 0) := by
  simp only [pretzelArcFun, hk, ↓reduceDIte]
private lemma pretzelArcFun_one_bot {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) (k : Fin p[i].natAbs) (hk : ¬(k.val + 1 < p[i].natAbs)) :
    pretzelArcFun p hp (⟨i, k⟩, 1) = (⟨(finRotate p.length).symm i, pretzelBotFin hp _⟩, 2) := by
  simp only [pretzelArcFun, hk, ↓reduceDIte]
private lemma pretzelArcFun_two_lt {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) (k : Fin p[i].natAbs) (hk : k.val + 1 < p[i].natAbs) :
    pretzelArcFun p hp (⟨i, k⟩, 2) = (⟨i, ⟨k.val + 1, hk⟩⟩, 3) := by
  simp only [pretzelArcFun, hk, ↓reduceDIte]
private lemma pretzelArcFun_two_bot {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) (k : Fin p[i].natAbs) (hk : ¬(k.val + 1 < p[i].natAbs)) :
    pretzelArcFun p hp (⟨i, k⟩, 2) = (⟨finRotate p.length i, pretzelBotFin hp _⟩, 1) := by
  simp only [pretzelArcFun, hk, ↓reduceDIte]
private lemma pretzelArcFun_three_top {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) (k : Fin p[i].natAbs) (hk : k.val = 0) :
    pretzelArcFun p hp (⟨i, k⟩, 3) = (⟨finRotate p.length i, pretzelTopFin hp _⟩, 0) := by
  simp only [pretzelArcFun, hk, ↓reduceDIte]
private lemma pretzelArcFun_three_pos {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i : Fin p.length) (k : Fin p[i].natAbs) (hk : k.val ≠ 0) :
    pretzelArcFun p hp (⟨i, k⟩, 3) = (⟨i, ⟨k.val - 1, by omega⟩⟩, 2) := by
  simp only [pretzelArcFun, hk, ↓reduceDIte]

private theorem pretzelArcFun_involutive (p : List ℤ) (hp : PaperLib.KnotTheory.IsOddPretzel p) :
    Function.Involutive (pretzelArcFun p hp) := by
  rintro ⟨⟨i, k⟩, s⟩; have hlt : k.val < p[i].natAbs := k.isLt; fin_cases s
  · dsimp only [Fin.zero_eta]; by_cases hk : k.val = 0
    · rw [pretzelArcFun_zero_top hp i k hk, pretzelArcFun_three_top hp _ _ rfl]
      exact pretzelSlot_ext (Equiv.apply_symm_apply _ _) hk.symm rfl
    · rw [pretzelArcFun_zero_pos hp i k hk,
        pretzelArcFun_one_lt hp i _ (show k.val - 1 + 1 < p[i].natAbs by omega)]
      exact pretzelSlot_ext rfl (show k.val - 1 + 1 = k.val by omega) rfl
  · dsimp only [Fin.mk_one]; by_cases hk : k.val + 1 < p[i].natAbs
    · rw [pretzelArcFun_one_lt hp i k hk,
        pretzelArcFun_zero_pos hp i _ (show k.val + 1 ≠ 0 by omega)]
      exact pretzelSlot_ext rfl (show k.val + 1 - 1 = k.val by omega) rfl
    · rw [pretzelArcFun_one_bot hp i k hk,
        pretzelArcFun_two_bot hp _ _ (not_pretzelBotFin_add_one_lt hp _)]
      have hi_eq := Equiv.apply_symm_apply (finRotate p.length) i
      exact pretzelSlot_ext hi_eq (by rw [pretzelBotFin_val, hi_eq]; omega) rfl
  · dsimp only [Fin.reduceFinMk]; by_cases hk : k.val + 1 < p[i].natAbs
    · rw [pretzelArcFun_two_lt hp i k hk,
        pretzelArcFun_three_pos hp i _ (show k.val + 1 ≠ 0 by omega)]
      exact pretzelSlot_ext rfl (show k.val + 1 - 1 = k.val by omega) rfl
    · rw [pretzelArcFun_two_bot hp i k hk,
        pretzelArcFun_one_bot hp _ _ (not_pretzelBotFin_add_one_lt hp _)]
      have hi_eq := Equiv.symm_apply_apply (finRotate p.length) i
      exact pretzelSlot_ext hi_eq (by rw [pretzelBotFin_val, hi_eq]; omega) rfl
  · dsimp only [Fin.reduceFinMk]; by_cases hk : k.val = 0
    · rw [pretzelArcFun_three_top hp i k hk, pretzelArcFun_zero_top hp _ _ rfl]
      exact pretzelSlot_ext (Equiv.symm_apply_apply _ _) hk.symm rfl
    · rw [pretzelArcFun_three_pos hp i k hk,
        pretzelArcFun_two_lt hp i _ (show k.val - 1 + 1 < p[i].natAbs by omega)]
      exact pretzelSlot_ext rfl (show k.val - 1 + 1 = k.val by omega) rfl

private theorem pretzelArcFun_ne (p : List ℤ) (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (x : PretzelSlot p) : pretzelArcFun p hp x ≠ x := by
  rcases x with ⟨⟨i, k⟩, s⟩; intro h; have hs := congrArg Prod.snd h
  fin_cases s <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pretzelArcFun] at hs <;>
    split_ifs at hs <;> simp at hs

private def pretzelEdgePair (p : List ℤ) (hp : PaperLib.KnotTheory.IsOddPretzel p) :
    PerfectMatching (Fin (4 * (p.map Int.natAbs).sum)) :=
  PerfectMatching.congr (pretzelSlotEquiv p)
    (PerfectMatching.ofInvolutive (pretzelArcFun_involutive p hp) (pretzelArcFun_ne p hp))

private def pretzelSlotOrientation {p : List ℤ} (x : PretzelSlot p) : Bool :=
  Bool.xor (decide (x.1.2.val % 2 = 1)) (decide (2 ≤ x.2.val))

private lemma xor_parity_flip (a b : ℕ) (hab : (a % 2 = 1) ↔ ¬(b % 2 = 1)) (s₁ s₂ : Fin 4)
    (hs : decide (2 ≤ s₁.val) = decide (2 ≤ s₂.val)) :
    Bool.xor (decide (a % 2 = 1)) (decide (2 ≤ s₁.val)) =
      !Bool.xor (decide (b % 2 = 1)) (decide (2 ≤ s₂.val)) := by
  have hd : decide (a % 2 = 1) = !decide (b % 2 = 1) := by
    by_cases hb : b % 2 = 1
    · rw [decide_eq_true hb, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false hb, decide_eq_true (hab.mpr hb)]; rfl
  rw [hd, hs]; generalize decide (b % 2 = 1) = u; generalize decide (2 ≤ s₂.val) = v
  cases u <;> cases v <;> rfl

private lemma pretzelSlotOrientation_bot_pair {p : List ℤ} (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (i j : Fin p.length) (k : Fin p[i].natAbs) (hk : ¬(k.val + 1 < p[i].natAbs))
    {s₁ s₂ : Fin 4} (hs : decide (2 ≤ s₁.val) = !decide (2 ≤ s₂.val)) :
    pretzelSlotOrientation (⟨j, pretzelBotFin hp j⟩, s₁) =
      !pretzelSlotOrientation (⟨i, k⟩, s₂) := by
  have hlt : k.val < p[i].natAbs := k.isLt
  have hev1 : k.val % 2 = 0 := (show k.val = p[i].natAbs - 1 by omega) ▸
    last_even_of_oddPretzel hp i
  have hev2 := last_even_of_oddPretzel hp j
  have hd1 : decide ((pretzelBotFin hp j).val % 2 = 1) = false :=
    decide_eq_false (by rw [pretzelBotFin_val]; omega)
  have hd2 : decide (k.val % 2 = 1) = false := decide_eq_false (by omega)
  simp only [pretzelSlotOrientation, hd1, hd2, hs, Bool.false_xor]

private theorem pretzelSlotOrientation_arc (p : List ℤ) (hp : PaperLib.KnotTheory.IsOddPretzel p)
    (x : PretzelSlot p) :
    pretzelSlotOrientation (pretzelArcFun p hp x) = !pretzelSlotOrientation x := by
  rcases x with ⟨⟨i, k⟩, s⟩; have hlt : k.val < p[i].natAbs := k.isLt; fin_cases s
  · dsimp only [Fin.zero_eta]; by_cases hk : k.val = 0
    · rw [pretzelArcFun_zero_top hp i k hk]
      simp only [pretzelSlotOrientation, pretzelTopFin_val, hk]; rfl
    · rw [pretzelArcFun_zero_pos hp i k hk]
      exact xor_parity_flip (k.val - 1) k.val (by omega) 1 0 rfl
  · dsimp only [Fin.mk_one]; by_cases hk : k.val + 1 < p[i].natAbs
    · rw [pretzelArcFun_one_lt hp i k hk]
      exact xor_parity_flip (k.val + 1) k.val (by omega) 0 1 rfl
    · rw [pretzelArcFun_one_bot hp i k hk]; exact pretzelSlotOrientation_bot_pair hp i _ k hk rfl
  · dsimp only [Fin.reduceFinMk]; by_cases hk : k.val + 1 < p[i].natAbs
    · rw [pretzelArcFun_two_lt hp i k hk]
      exact xor_parity_flip (k.val + 1) k.val (by omega) 3 2 rfl
    · rw [pretzelArcFun_two_bot hp i k hk]; exact pretzelSlotOrientation_bot_pair hp i _ k hk rfl
  · dsimp only [Fin.reduceFinMk]; by_cases hk : k.val = 0
    · rw [pretzelArcFun_three_top hp i k hk]
      simp only [pretzelSlotOrientation, pretzelTopFin_val, hk]; rfl
    · rw [pretzelArcFun_three_pos hp i k hk]
      exact xor_parity_flip (k.val - 1) k.val (by omega) 2 3 rfl

private lemma xor_oppositeCrossingSlot (b : Bool) (s : Fin 4) :
    Bool.xor b (decide (2 ≤ (oppositeCrossingSlot s).val)) = !Bool.xor b (decide (2 ≤ s.val)) := by
  rw [oppositeCrossingSlot_apply]; fin_cases s <;> cases b <;> decide

/-- The **standard oriented planar diagram code** of the odd pretzel knot $P(a_1, \dots, a_n)$,
with $n$ cyclically connected twist blocks (block `i` having `|p[i]|` half-twists of crossing sign
`-Int.sign p[i]`) oriented so that all bottom arcs point left-to-right and the two strands inside
each twist block are oppositely oriented. -/
def pretzelPDCode (p : List ℤ) (hp : PaperLib.KnotTheory.IsOddPretzel p) :
    OrientedPDCode (p.map Int.natAbs).sum where
  halfEdge := 1
  edgePair := pretzelEdgePair p hp
  crossinglessComponentCount := 0
  overPair := fun c ↦ decide (0 < p[((pretzelCrossingEquiv p).symm c).1])
  orientation := fun h ↦ pretzelSlotOrientation ((pretzelSlotEquiv p).symm h)
  orientation_edgePair := fun h ↦ by
    obtain ⟨x, rfl⟩ := (pretzelSlotEquiv p).surjective h
    rw [pretzelEdgePair, PerfectMatching.congr_val_apply_apply,
      PerfectMatching.ofInvolutive_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact pretzelSlotOrientation_arc p hp x
  orientation_oppositeCrossingSlot := fun c s ↦ by
    obtain ⟨ik, rfl⟩ := (pretzelCrossingEquiv p).surjective c
    have h1 (t : Fin 4) :
        (pretzelSlotEquiv p).symm (crossingSlotEquiv _ (pretzelCrossingEquiv p ik, t)) = (ik, t) :=
      (pretzelSlotEquiv p).symm_apply_apply (ik, t)
    rw [Perm.one_apply, Perm.one_apply, h1, h1]; exact xor_oppositeCrossingSlot _ s
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

section BasicAPI

variable (p : List ℤ) (hp : PaperLib.KnotTheory.IsOddPretzel p)

/-- The half-edge permutation of `pretzelPDCode p hp` is the identity. -/
@[simp] theorem pretzelPDCode_halfEdge : (pretzelPDCode p hp).halfEdge = 1 := (rfl)

/-- The standard pretzel diagram `pretzelPDCode p hp` has no crossingless components. -/
@[simp] theorem pretzelPDCode_crossinglessComponentCount :
    (pretzelPDCode p hp).toPDCode.crossinglessComponentCount = 0 := (rfl)

/-- The over-strand pair at crossing `(i, k)` of `pretzelPDCode p hp` is determined by the sign
of `p[i]`. -/
@[simp] theorem pretzelPDCode_overPair (i : Fin p.length) (k : Fin p[i].natAbs) :
    (pretzelPDCode p hp).overPair (pretzelCrossingEquiv p ⟨i, k⟩) = decide (0 < p[i]) := by
  simp only [pretzelPDCode, Equiv.symm_apply_apply]
private theorem pretzelPDCode_crossing_eq (i : Fin p.length) (k : Fin p[i].natAbs) (s : Fin 4) :
    (pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) s =
      pretzelSlotEquiv p (⟨i, k⟩, s) := by
  simp [PDCode.crossing_apply, pretzelPDCode, pretzelSlotEquiv]
private theorem pretzelPDCode_edgePair_apply (x : PretzelSlot p) :
    (pretzelPDCode p hp).edgePair.val (pretzelSlotEquiv p x) =
      pretzelSlotEquiv p (pretzelArcFun p hp x) := by simp [pretzelPDCode, pretzelEdgePair]
private theorem pretzelPDCode_orientation_apply (x : PretzelSlot p) :
    (pretzelPDCode p hp).orientation (pretzelSlotEquiv p x) = pretzelSlotOrientation x := by
  simp [pretzelPDCode]

private lemma pretzelPDCode_xor_orientation_zero_one (i : Fin p.length) (k : Fin p[i].natAbs) :
    Bool.xor
      ((pretzelPDCode p hp).orientation
        ((pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) 0))
      ((pretzelPDCode p hp).orientation
        ((pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) 1)) = false := by
  rw [pretzelPDCode_crossing_eq, pretzelPDCode_crossing_eq,
    pretzelPDCode_orientation_apply, pretzelPDCode_orientation_apply]
  simp only [pretzelSlotOrientation]; generalize decide (k.val % 2 = 1) = b; cases b <;> rfl

/-- Every crossing in twist block `i` of `pretzelPDCode p hp` has sign `-Int.sign p[i]`. -/
@[simp] theorem pretzelPDCode_crossingSign (i : Fin p.length) (k : Fin p[i].natAbs) :
    (pretzelPDCode p hp).crossingSign (pretzelCrossingEquiv p ⟨i, k⟩) = -Int.sign p[i] := by
  have hne : p[i] ≠ 0 := hp.ne_zero_of_mem (List.getElem_mem i.isLt)
  rw [crossingSign_def, pretzelPDCode_xor_orientation_zero_one, pretzelPDCode_overPair]
  rcases lt_trichotomy p[i] 0 with hlt | heq | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt, decide_eq_false (by omega)]; simp
  · exact absurd heq hne
  · rw [Int.sign_eq_one_of_pos hgt, decide_eq_true hgt]; simp

/-- The writhe of `pretzelPDCode p hp` equals `-p.sum`. -/
@[simp] theorem pretzelPDCode_writhe : (pretzelPDCode p hp).writhe = -p.sum := by
  rw [writhe_def, ← (pretzelCrossingEquiv p).sum_comp, Fintype.sum_sigma]
  have hblock (i : Fin p.length) :
      ∑ k : Fin p[i].natAbs,
        (pretzelPDCode p hp).crossingSign (pretzelCrossingEquiv p ⟨i, k⟩) = -p[i] := by
    simp only [pretzelPDCode_crossingSign, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_neg]; rw [mul_comm, Int.sign_mul_natAbs]
  simp only [hblock, Finset.sum_neg_distrib]; congr 1
  have hsum := fin_sum_map_eq_list_sum p id; rwa [List.map_id] at hsum

/-- The writhe of `pretzelPDCode p hp` equals `negAbsSum p - posAbsSum p` ($Q - P$). -/
theorem pretzelPDCode_writhe_eq_negAbsSum_sub_posAbsSum :
    (pretzelPDCode p hp).writhe =
      (PaperLib.KnotTheory.negAbsSum p : ℤ) - PaperLib.KnotTheory.posAbsSum p := by
  rw [pretzelPDCode_writhe, PaperLib.KnotTheory.negAbsSum_sub_posAbsSum_eq_neg_sum]

end BasicAPI

/-! ### 2. Single-Component Knot Proof (`componentCount = 1`) -/

section ComponentCount

variable (p : List ℤ) (hp : PaperLib.KnotTheory.IsOddPretzel p)

private lemma pretzel_componentPerm_apply (x : PretzelSlot p) :
    (pretzelPDCode p hp).toPDCode.componentPerm (pretzelSlotEquiv p x) =
      pretzelSlotEquiv p ((pretzelArcFun p hp x).1,
        oppositeCrossingSlot (pretzelArcFun p hp x).2) := by
  rw [PDCode.componentPerm_apply, pretzelPDCode_edgePair_apply]
  rcases h : pretzelArcFun p hp x with ⟨ik, s⟩
  have hc := (pretzelPDCode p hp).toPDCode.crossingTurn_crossing (pretzelCrossingEquiv p ik) s
  rw [pretzelPDCode_halfEdge, Perm.one_apply, pretzelPDCode_crossing_eq] at hc
  simpa [pretzelSlotEquiv] using hc

private lemma pretzel_sameCycle_step (x : PretzelSlot p) :
    (pretzelPDCode p hp).toPDCode.componentPerm.SameCycle (pretzelSlotEquiv p x)
      (pretzelSlotEquiv p ((pretzelArcFun p hp x).1,
        oppositeCrossingSlot (pretzelArcFun p hp x).2)) := by
  rw [← pretzel_componentPerm_apply p hp x]; exact ⟨1, by simp⟩

private lemma pretzel_sameCycle_block_down (i : Fin p.length) :
    ∀ k : ℕ, (hk : k < p[i].natAbs) →
      (pretzelPDCode p hp).toPDCode.componentPerm.SameCycle
        (pretzelSlotEquiv p (⟨i, pretzelTopFin hp i⟩, 2))
        (pretzelSlotEquiv p (⟨i, ⟨k, hk⟩⟩, if k % 2 = 0 then 2 else 1)) := by
  intro k; induction k with
  | zero => intro hk; simp [pretzelTopFin, SameCycle.rfl]
  | succ k ih =>
    intro hk; have hprev := ih (by omega); by_cases hpar : k % 2 = 0
    · have hstep := pretzel_sameCycle_step p hp (⟨i, ⟨k, by omega⟩⟩, 2)
      rw [pretzelArcFun_two_lt hp i ⟨k, by omega⟩ hk, oppositeCrossingSlot_apply] at hstep
      simp only [Fin.reduceAdd, hpar, ↓reduceIte] at hstep hprev
      simpa [show ¬((k + 1) % 2 = 0) by omega] using hprev.trans hstep
    · have hstep := pretzel_sameCycle_step p hp (⟨i, ⟨k, by omega⟩⟩, 1)
      rw [pretzelArcFun_one_lt hp i ⟨k, by omega⟩ hk, oppositeCrossingSlot_apply] at hstep
      simp only [Fin.reduceAdd, hpar, ↓reduceIte] at hstep hprev
      simpa [show (k + 1) % 2 = 0 by omega] using hprev.trans hstep

private lemma pretzel_sameCycle_block_up (i : Fin p.length) :
    ∀ k : ℕ, (hk : k < p[i].natAbs) →
      (pretzelPDCode p hp).toPDCode.componentPerm.SameCycle
        (pretzelSlotEquiv p (⟨i, ⟨k, hk⟩⟩, if k % 2 = 0 then 3 else 0))
        (pretzelSlotEquiv p (⟨i, pretzelTopFin hp i⟩, 3)) := by
  intro k; induction k with
  | zero => intro hk; simp [pretzelTopFin, SameCycle.rfl]
  | succ k ih =>
    intro hk; have hnext := ih (by omega); have hne0 : k + 1 ≠ 0 := by omega
    by_cases hpar : k % 2 = 0
    · have hstep := pretzel_sameCycle_step p hp (⟨i, ⟨k + 1, hk⟩⟩, 0)
      rw [pretzelArcFun_zero_pos hp i ⟨k + 1, hk⟩ hne0, oppositeCrossingSlot_apply] at hstep
      simp only [Fin.reduceAdd, hpar, ↓reduceIte] at hstep hnext
      simpa [show ¬((k + 1) % 2 = 0) by omega, Nat.add_sub_cancel] using hstep.trans hnext
    · have hstep := pretzel_sameCycle_step p hp (⟨i, ⟨k + 1, hk⟩⟩, 3)
      rw [pretzelArcFun_three_pos hp i ⟨k + 1, hk⟩ hne0, oppositeCrossingSlot_apply] at hstep
      simp only [Fin.reduceAdd, hpar, ↓reduceIte] at hstep hnext
      simpa [show (k + 1) % 2 = 0 by omega, Nat.add_sub_cancel] using hstep.trans hnext

private lemma pretzel_sameCycle_block_step (i : Fin p.length) (b : Bool) :
    (pretzelPDCode p hp).toPDCode.componentPerm.SameCycle
      (pretzelSlotEquiv p (⟨i, pretzelTopFin hp i⟩, if b then 3 else 2))
      (pretzelSlotEquiv p (⟨finRotate p.length i, pretzelTopFin hp _⟩, if !b then 3 else 2)) := by
  cases b
  · have hdown := pretzel_sameCycle_block_down p hp i (p[i].natAbs - 1)
      (Nat.sub_lt (natAbs_pos_of_oddPretzel hp i) Nat.one_pos)
    rw [ite_eq_left (last_even_of_oddPretzel hp i)] at hdown
    have hbot := pretzel_sameCycle_step p hp (⟨i, pretzelBotFin hp i⟩, 2)
    rw [pretzelArcFun_two_bot hp i _ (not_pretzelBotFin_add_one_lt hp i),
      oppositeCrossingSlot_apply] at hbot
    simp only [Fin.reduceAdd] at hbot
    let j := finRotate p.length i
    have hup := pretzel_sameCycle_block_up p hp j (p[j].natAbs - 1)
      (Nat.sub_lt (natAbs_pos_of_oddPretzel hp j) Nat.one_pos)
    rw [ite_eq_left (last_even_of_oddPretzel hp j)] at hup
    exact hdown.trans (hbot.trans hup)
  · have hstep := pretzel_sameCycle_step p hp (⟨i, pretzelTopFin hp i⟩, 3)
    rw [pretzelArcFun_three_top hp i _ rfl, oppositeCrossingSlot_apply] at hstep
    simpa only [Fin.reduceAdd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hstep

private lemma pretzel_sameCycle_iterate (i : Fin p.length) (b : Bool) :
    ∀ m : ℕ,
      (pretzelPDCode p hp).toPDCode.componentPerm.SameCycle
        (pretzelSlotEquiv p (⟨i, pretzelTopFin hp i⟩, if b then 3 else 2))
        (pretzelSlotEquiv p (⟨(finRotate p.length)^[m] i, pretzelTopFin hp _⟩,
          if m % 2 = 0 then (if b then 3 else 2) else (if !b then 3 else 2))) := by
  intro m; induction m with
  | zero => simp [SameCycle.rfl]
  | succ m ih =>
    rw [Function.iterate_succ_apply']; by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte] at ih; simp only [show ¬((m + 1) % 2 = 0) by omega, ↓reduceIte]
      exact ih.trans (pretzel_sameCycle_block_step p hp _ b)
    · simp only [hm, ↓reduceIte] at ih; simp only [show (m + 1) % 2 = 0 by omega, ↓reduceIte]
      have hstep := pretzel_sameCycle_block_step p hp ((finRotate p.length)^[m] i) (!b)
      rw [Bool.not_not] at hstep; exact ih.trans hstep

private lemma finRotate_succ_iterate_val (m t : ℕ) :
    ((finRotate (m + 1))^[t] (0 : Fin (m + 1))).val = t % (m + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', coe_finRotate]
    by_cases hl : (finRotate (m + 1))^[t] 0 = Fin.last m
    · rw [ite_eq_left hl, Nat.add_mod, show t % (m + 1) = m by rw [← ih, hl, Fin.val_last]]; simp
    · rw [ite_eq_right hl, ih]
      have hlt_t : t % (m + 1) < m := by
        have := Nat.mod_lt t (Nat.succ_pos m)
        have : t % (m + 1) ≠ m := fun he ↦ hl (Fin.ext (ih.trans he)); omega
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m + 1 by omega),
        Nat.mod_eq_of_lt (show t % (m + 1) + 1 < m + 1 by omega)]

private lemma finRotate_iterate_val {n : ℕ} [NeZero n] (t : ℕ) :
    ((finRotate n)^[t] (0 : Fin n)).val = t % n := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact finRotate_succ_iterate_val m t

private lemma finRotate_iterate_length {n : ℕ} [NeZero n] : (finRotate n)^[n] (0 : Fin n) = 0 :=
  Fin.ext (by rw [finRotate_iterate_val, Nat.mod_self]; rfl)

private lemma finRotate_const_of_step {n : ℕ} {α : Type*} (hn : 0 < n) (g : Fin n → α)
    (hstep : ∀ j : Fin n, g (finRotate n j) = g j) (i : Fin n) : g i = g ⟨0, hn⟩ := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hiter : ∀ t : ℕ, g ((finRotate n)^[t] 0) = g ⟨0, hn⟩ := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', hstep, ih]
  have hi : (finRotate n)^[i.val] (0 : Fin n) = i :=
    Fin.ext (by rw [finRotate_iterate_val, Nat.mod_eq_of_lt i.isLt])
  simpa only [hi] using hiter i.val

private lemma sameCycle_componentPermOutgoing_of_sameCycle {m : ℕ} {D : OrientedPDCode m}
    {x y : {h : Fin (4 * m) // D.orientation h = true}}
    (h : D.toPDCode.componentPerm.SameCycle x.val y.val) :
    D.componentPermOutgoing.SameCycle x y := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq; refine ⟨k, ?_⟩
  have hval (z : {h : Fin (4 * m) // D.orientation h = true}) :
      (D.componentPermOutgoing z).val = D.toPDCode.componentPerm z.val := by
    rw [componentPermOutgoing_apply]
  have hpow : ∀ t : ℕ, ((D.componentPermOutgoing ^ t) x).val =
      (D.toPDCode.componentPerm ^ t) x.val := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, hval, ih]
  exact Subtype.ext (by simpa using (hpow k).trans hk)

/-- The standard oriented odd pretzel diagram `pretzelPDCode p hp` has a single link component
(i.e. it is a knot). -/
@[simp] theorem pretzelPDCode_componentCount :
    (pretzelPDCode p hp).toPDCode.componentCount = 1 := by
  have : NeZero p.length := ⟨Nat.ne_of_gt hp.length_pos⟩
  have hodd_len : p.length % 2 = 1 := Nat.odd_iff.mp hp.1
  let base : {h : Fin (4 * (p.map Int.natAbs).sum) //
      (pretzelPDCode p hp).orientation h = true} :=
    ⟨pretzelSlotEquiv p (⟨0, pretzelTopFin hp 0⟩, 2), by
      rw [pretzelPDCode_orientation_apply]; simp [pretzelSlotOrientation, pretzelTopFin]⟩
  have : Nonempty {h : Fin (4 * (p.map Int.natAbs).sum) //
      (pretzelPDCode p hp).orientation h = true} := ⟨base⟩
  have hbase_flip : (pretzelPDCode p hp).toPDCode.componentPerm.SameCycle
      base.val (pretzelSlotEquiv p (⟨0, pretzelTopFin hp 0⟩, 3)) := by
    have h := pretzel_sameCycle_iterate p hp 0 false p.length
    have hslot : ((⟨(finRotate p.length)^[p.length] 0, pretzelTopFin hp _⟩,
        (3 : Fin 4)) : PretzelSlot p) = (⟨0, pretzelTopFin hp 0⟩, 3) :=
      pretzelSlot_ext finRotate_iterate_length rfl rfl
    simp only [show ¬(p.length % 2 = 0) by omega, ↓reduceIte] at h; simpa [base, hslot] using h
  have hreach_top (i : Fin p.length) (b : Bool) :
      (pretzelPDCode p hp).toPDCode.componentPerm.SameCycle base.val
        (pretzelSlotEquiv p (⟨i, pretzelTopFin hp i⟩, if b then 3 else 2)) := by
    have hi_eq : (finRotate p.length)^[i.val] (0 : Fin p.length) = i :=
      Fin.ext (by rw [finRotate_iterate_val, Nat.mod_eq_of_lt i.isLt])
    have hslot (s : Fin 4) : ((⟨(finRotate p.length)^[i.val] (0 : Fin p.length),
        pretzelTopFin hp _⟩, s) : PretzelSlot p) = (⟨i, pretzelTopFin hp i⟩, s) :=
      pretzelSlot_ext hi_eq rfl rfl
    by_cases hpar : i.val % 2 = 0 <;> cases b
    · have h := pretzel_sameCycle_iterate p hp 0 false i.val
      simp only [hpar, ↓reduceIte] at h; rwa [hslot] at h
    · have h := pretzel_sameCycle_iterate p hp 0 true i.val
      simp only [hpar, ↓reduceIte] at h; rw [hslot] at h; exact hbase_flip.trans h
    · have h := pretzel_sameCycle_iterate p hp 0 true i.val
      simp only [hpar, ↓reduceIte] at h; rw [hslot] at h; exact hbase_flip.trans h
    · have h := pretzel_sameCycle_iterate p hp 0 false i.val
      simp only [hpar, ↓reduceIte] at h; rwa [hslot] at h
  have hreach_all (x : {h : Fin (4 * (p.map Int.natAbs).sum) //
      (pretzelPDCode p hp).orientation h = true}) :
      (pretzelPDCode p hp).componentPermOutgoing.SameCycle base x := by
    refine sameCycle_componentPermOutgoing_of_sameCycle ?_
    obtain ⟨⟨⟨i, k⟩, s⟩, hx⟩ := (pretzelSlotEquiv p).surjective x.val
    have hori : pretzelSlotOrientation (⟨i, k⟩, s) = true := by
      have := x.property; rwa [← hx, pretzelPDCode_orientation_apply] at this
    rw [← hx]; by_cases hk : k.val % 2 = 0
    · have hs : s = 2 ∨ s = 3 := by
        simp only [pretzelSlotOrientation, show ¬(k.val % 2 = 1) by omega, decide_false,
          Bool.false_xor] at hori; fin_cases s <;> simp at hori ⊢
      rcases hs with rfl | rfl
      · have hd := pretzel_sameCycle_block_down p hp i k.val k.isLt
        rw [ite_eq_left hk] at hd; exact (hreach_top i false).trans hd
      · have hu := pretzel_sameCycle_block_up p hp i k.val k.isLt
        rw [ite_eq_left hk] at hu; exact (hreach_top i true).trans hu.symm
    · have hs : s = 0 ∨ s = 1 := by
        simp only [pretzelSlotOrientation, show k.val % 2 = 1 by omega, decide_true,
          Bool.true_xor] at hori; fin_cases s <;> simp at hori ⊢
      rcases hs with rfl | rfl
      · have hu := pretzel_sameCycle_block_up p hp i k.val k.isLt
        rw [ite_eq_right hk] at hu; exact (hreach_top i true).trans hu.symm
      · have hd := pretzel_sameCycle_block_down p hp i k.val k.isLt
        rw [ite_eq_right hk] at hd; exact (hreach_top i false).trans hd
  have horb : orbitCount (pretzelPDCode p hp).componentPermOutgoing = 1 :=
    orbitCount_eq_one_of_forall_sameCycle fun x y ↦ (hreach_all x).symm.trans (hreach_all y)
  rw [PDCode.componentCount_eq, pretzelPDCode_crossinglessComponentCount, add_zero,
    ← orbitCount_componentPermOutgoing, horb]

end ComponentCount

/-! ### 3. Seifert Circles and Seifert Graphs -/

section SeifertCircles

variable (p : List ℤ) (hp : PaperLib.KnotTheory.IsOddPretzel p)

/-- The canonical index type of Seifert circles of `pretzelPDCode p hp`:
`Sum.inl false` is the top global Seifert circle, `Sum.inl true` is the bottom global Seifert
circle, and `Sum.inr ⟨i, r⟩` is the internal Seifert circle between crossings `r` and `r + 1` in
twist block `i`. -/
abbrev PretzelSeifertIndex (p : List ℤ) : Type :=
  Bool ⊕ (Σ i : Fin p.length, Fin (p[i].natAbs - 1))

private lemma pretzelPDCode_smoothingChoice_seifert (c : Fin (p.map Int.natAbs).sum) :
    (pretzelPDCode p hp).toPDCode.smoothingChoice (pretzelPDCode p hp).seifertState c = false := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (pretzelCrossingEquiv p).surjective c
  rw [smoothingChoice_seifertState, pretzelPDCode_xor_orientation_zero_one]

private def pretzelSlotSeifertLabel : PretzelSlot p → PretzelSeifertIndex p
  | (⟨i, k⟩, s) =>
      if s = 0 ∨ s = 3 then
        if h : k.val = 0 then .inl false else .inr ⟨i, ⟨k.val - 1, by omega⟩⟩
      else
        if h : k.val + 1 < p[i].natAbs then .inr ⟨i, ⟨k.val, by omega⟩⟩ else .inl true

private theorem pretzelSlotSeifertLabel_arc (x : PretzelSlot p) :
    pretzelSlotSeifertLabel p (pretzelArcFun p hp x) = pretzelSlotSeifertLabel p x := by
  have hs1 : ¬((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3) := by decide
  have hs2 : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3) := by decide
  rcases x with ⟨⟨i, k⟩, s⟩; have hlt : k.val < p[i].natAbs := k.isLt; fin_cases s
  · dsimp only [Fin.zero_eta]; by_cases hk : k.val = 0
    · rw [pretzelArcFun_zero_top hp i k hk]
      simp only [pretzelSlotSeifertLabel, pretzelTopFin_val, hk, ↓reduceDIte, or_true, true_or,
        ↓reduceIte]
    · rw [pretzelArcFun_zero_pos hp i k hk]
      simp only [pretzelSlotSeifertLabel, hs1, true_or, ↓reduceIte, hk,
        show k.val - 1 + 1 < p[i].natAbs by omega, ↓reduceDIte]
  · dsimp only [Fin.mk_one]; by_cases hk : k.val + 1 < p[i].natAbs
    · rw [pretzelArcFun_one_lt hp i k hk]
      simp only [pretzelSlotSeifertLabel, true_or, hs1, ↓reduceIte, show k.val + 1 ≠ 0 by omega, hk,
        ↓reduceDIte, Nat.add_sub_cancel]
    · rw [pretzelArcFun_one_bot hp i k hk]
      simp only [pretzelSlotSeifertLabel, hs1, hs2, ↓reduceIte,
        not_pretzelBotFin_add_one_lt hp _, hk, ↓reduceDIte]
  · dsimp only [Fin.reduceFinMk]; by_cases hk : k.val + 1 < p[i].natAbs
    · rw [pretzelArcFun_two_lt hp i k hk]
      simp only [pretzelSlotSeifertLabel, or_true, hs2, ↓reduceIte, show k.val + 1 ≠ 0 by omega, hk,
        ↓reduceDIte, Nat.add_sub_cancel]
    · rw [pretzelArcFun_two_bot hp i k hk]
      simp only [pretzelSlotSeifertLabel, hs1, hs2, ↓reduceIte,
        not_pretzelBotFin_add_one_lt hp _, hk, ↓reduceDIte]
  · dsimp only [Fin.reduceFinMk]; by_cases hk : k.val = 0
    · rw [pretzelArcFun_three_top hp i k hk]
      simp only [pretzelSlotSeifertLabel, pretzelTopFin_val, hk, ↓reduceDIte, or_true, true_or,
        ↓reduceIte]
    · rw [pretzelArcFun_three_pos hp i k hk]
      simp only [pretzelSlotSeifertLabel, hs2, or_true, ↓reduceIte, hk,
        show k.val - 1 + 1 < p[i].natAbs by omega, ↓reduceDIte]

private theorem pretzelSlotSeifertLabel_smooth (x : PretzelSlot p) :
    pretzelSlotSeifertLabel p (x.1, slotSmoothing false x.2) = pretzelSlotSeifertLabel p x := by
  rcases x with ⟨⟨i, k⟩, s⟩
  have hs : (slotSmoothing false s = 0 ∨ slotSmoothing false s = 3) ↔ (s = 0 ∨ s = 3) := by
    fin_cases s <;> simp only [slotSmoothing_false] <;> decide
  simp only [pretzelSlotSeifertLabel, hs]

private theorem pretzelSlotSeifertLabel_circleStep {h₁ h₂ : Fin (4 * (p.map Int.natAbs).sum)}
    (hstep : (pretzelPDCode p hp).toPDCode.CircleStep (pretzelPDCode p hp).seifertState h₁ h₂) :
    pretzelSlotSeifertLabel p ((pretzelSlotEquiv p).symm h₁) =
      pretzelSlotSeifertLabel p ((pretzelSlotEquiv p).symm h₂) := by
  obtain ⟨⟨ik, s⟩, rfl⟩ := (pretzelSlotEquiv p).surjective h₁
  rcases hstep with rfl | rfl
  · rw [pretzelPDCode_edgePair_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      pretzelSlotSeifertLabel_arc]
  · have hturn := (pretzelPDCode p hp).toPDCode.smoothingTurn_crossing
      ((pretzelPDCode p hp).toPDCode.smoothingChoice (pretzelPDCode p hp).seifertState)
      (pretzelCrossingEquiv p ik) s
    rw [pretzelPDCode_halfEdge, Perm.one_apply, pretzelPDCode_crossing_eq,
      pretzelPDCode_smoothingChoice_seifert] at hturn
    have hslot : (pretzelPDCode p hp).toPDCode.smoothingTurn
        ((pretzelPDCode p hp).toPDCode.smoothingChoice (pretzelPDCode p hp).seifertState)
        (pretzelSlotEquiv p (ik, s)) = pretzelSlotEquiv p (ik, slotSmoothing false s) := by
      simpa [pretzelSlotEquiv] using hturn
    rw [hslot, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      pretzelSlotSeifertLabel_smooth p (ik, s)]

private def pretzelSeifertRep (idx : PretzelSeifertIndex p) :
    (pretzelPDCode p hp).SeifertCircle :=
  let i0 : Fin p.length := ⟨0, hp.length_pos⟩
  match idx with
  | .inl false => .inl ⟦pretzelSlotEquiv p (⟨i0, pretzelTopFin hp i0⟩, 0)⟧
  | .inl true => .inl ⟦pretzelSlotEquiv p (⟨i0, pretzelBotFin hp i0⟩, 2)⟧
  | .inr ⟨i, r⟩ => .inl ⟦pretzelSlotEquiv p (⟨i, ⟨r.val, by omega⟩⟩, 2)⟧

private lemma pretzel_seifert_smooth_eq (i : Fin p.length) (k : Fin p[i].natAbs) (s : Fin 4) :
    (⟦pretzelSlotEquiv p (⟨i, k⟩, slotSmoothing false s)⟧ :
        (pretzelPDCode p hp).CrossingCircle (pretzelPDCode p hp).seifertState) =
      ⟦pretzelSlotEquiv p (⟨i, k⟩, s)⟧ := by
  have h := CrossingCircle.mk_crossing_slotSmoothing (D := (pretzelPDCode p hp).toPDCode)
    (s := (pretzelPDCode p hp).seifertState) (pretzelCrossingEquiv p ⟨i, k⟩) s
  rwa [pretzelPDCode_smoothingChoice_seifert, pretzelPDCode_crossing_eq,
    pretzelPDCode_crossing_eq] at h

private lemma pretzel_seifert_arc_eq (x : PretzelSlot p) :
    (⟦pretzelSlotEquiv p (pretzelArcFun p hp x)⟧ :
        (pretzelPDCode p hp).CrossingCircle (pretzelPDCode p hp).seifertState) =
      ⟦pretzelSlotEquiv p x⟧ := by
  rw [← pretzelPDCode_edgePair_apply]; exact CrossingCircle.mk_edgePair _

private lemma pretzel_seifert_top_eq (i : Fin p.length) :
    (⟦pretzelSlotEquiv p (⟨i, pretzelTopFin hp i⟩, 0)⟧ :
        (pretzelPDCode p hp).CrossingCircle (pretzelPDCode p hp).seifertState) =
      ⟦pretzelSlotEquiv p (⟨⟨0, hp.length_pos⟩, pretzelTopFin hp ⟨0, hp.length_pos⟩⟩, 0)⟧ :=
  finRotate_const_of_step hp.length_pos
    (fun j ↦ (⟦pretzelSlotEquiv p (⟨j, pretzelTopFin hp j⟩, 0)⟧ :
      (pretzelPDCode p hp).CrossingCircle (pretzelPDCode p hp).seifertState))
    (fun j ↦ by
      have ha := pretzel_seifert_arc_eq p hp (⟨j, pretzelTopFin hp j⟩, 3)
      rw [pretzelArcFun_three_top hp j _ rfl] at ha
      have hs := pretzel_seifert_smooth_eq p hp j (pretzelTopFin hp j) 0
      have h03 : slotSmoothing false 0 = 3 := by simp only [slotSmoothing_false]; decide
      rw [h03] at hs; exact ha.trans hs) i

private lemma pretzel_seifert_bot_eq (i : Fin p.length) :
    (⟦pretzelSlotEquiv p (⟨i, pretzelBotFin hp i⟩, 2)⟧ :
        (pretzelPDCode p hp).CrossingCircle (pretzelPDCode p hp).seifertState) =
      ⟦pretzelSlotEquiv p (⟨⟨0, hp.length_pos⟩, pretzelBotFin hp ⟨0, hp.length_pos⟩⟩, 2)⟧ :=
  finRotate_const_of_step hp.length_pos
    (fun j ↦ (⟦pretzelSlotEquiv p (⟨j, pretzelBotFin hp j⟩, 2)⟧ :
      (pretzelPDCode p hp).CrossingCircle (pretzelPDCode p hp).seifertState))
    (fun j ↦ by
      have ha := pretzel_seifert_arc_eq p hp (⟨j, pretzelBotFin hp j⟩, 2)
      rw [pretzelArcFun_two_bot hp j _ (not_pretzelBotFin_add_one_lt hp j)] at ha
      have hs := pretzel_seifert_smooth_eq p hp (finRotate p.length j) (pretzelBotFin hp _) 1
      have h12 : slotSmoothing false 1 = 2 := by simp only [slotSmoothing_false]; decide
      rw [h12] at hs; exact hs.trans ha) i

private lemma pretzel_seifert_mk_eq_rep (x : PretzelSlot p) :
    (.inl ⟦pretzelSlotEquiv p x⟧ : (pretzelPDCode p hp).SeifertCircle) =
      pretzelSeifertRep p hp (pretzelSlotSeifertLabel p x) := by
  rcases x with ⟨⟨i, k⟩, s⟩; have hlt : k.val < p[i].natAbs := k.isLt
  have h03 : (⟦pretzelSlotEquiv p (⟨i, k⟩, 3)⟧ :
      (pretzelPDCode p hp).CrossingCircle (pretzelPDCode p hp).seifertState) =
      ⟦pretzelSlotEquiv p (⟨i, k⟩, 0)⟧ := by
    have hs := pretzel_seifert_smooth_eq p hp i k 0
    have h0 : slotSmoothing false 0 = 3 := by simp only [slotSmoothing_false]; decide
    rwa [h0] at hs
  have h12 : (⟦pretzelSlotEquiv p (⟨i, k⟩, 1)⟧ :
      (pretzelPDCode p hp).CrossingCircle (pretzelPDCode p hp).seifertState) =
      ⟦pretzelSlotEquiv p (⟨i, k⟩, 2)⟧ := by
    have hs := pretzel_seifert_smooth_eq p hp i k 2
    have h2 : slotSmoothing false 2 = 1 := by simp only [slotSmoothing_false]; decide
    rwa [h2] at hs
  have htop : (.inl ⟦pretzelSlotEquiv p (⟨i, k⟩, 0)⟧ : (pretzelPDCode p hp).SeifertCircle) =
      pretzelSeifertRep p hp (if h : k.val = 0 then .inl false
        else .inr ⟨i, ⟨k.val - 1, by omega⟩⟩) := by
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceDIte, pretzelSeifertRep]
      rw [show k = pretzelTopFin hp i from Fin.ext hk]
      exact congrArg Sum.inl (pretzel_seifert_top_eq p hp i)
    · simp only [hk, ↓reduceDIte, pretzelSeifertRep]
      have h1 : k.val - 1 + 1 < p[i].natAbs := by omega
      have ha := pretzel_seifert_arc_eq p hp (⟨i, ⟨k.val - 1, by omega⟩⟩, 1)
      rw [pretzelArcFun_one_lt hp i _ h1] at ha
      rw [show (⟨k.val - 1 + 1, h1⟩ : Fin p[i].natAbs) = k from
        Fin.ext (show k.val - 1 + 1 = k.val by omega)] at ha
      have hs := pretzel_seifert_smooth_eq p hp i ⟨k.val - 1, by omega⟩ 2
      have h21 : slotSmoothing false 2 = 1 := by simp only [slotSmoothing_false]; decide
      rw [h21] at hs; exact congrArg Sum.inl (ha.trans hs)
  have hbot : (.inl ⟦pretzelSlotEquiv p (⟨i, k⟩, 2)⟧ : (pretzelPDCode p hp).SeifertCircle) =
      pretzelSeifertRep p hp (if h : k.val + 1 < p[i].natAbs then .inr ⟨i, ⟨k.val, by omega⟩⟩
        else .inl true) := by
    by_cases hk : k.val + 1 < p[i].natAbs
    · simp only [hk, ↓reduceDIte, pretzelSeifertRep]
    · simp only [hk, ↓reduceDIte, pretzelSeifertRep]
      rw [show k = pretzelBotFin hp i from Fin.ext (show k.val = p[i].natAbs - 1 by omega)]
      exact congrArg Sum.inl (pretzel_seifert_bot_eq p hp i)
  fin_cases s
  · simpa [pretzelSlotSeifertLabel] using htop
  · simpa [pretzelSlotSeifertLabel, h12] using hbot
  · simpa [pretzelSlotSeifertLabel] using hbot
  · simpa [pretzelSlotSeifertLabel, h03] using htop

private def pretzelSeifertToIndex (c : (pretzelPDCode p hp).SeifertCircle) :
    PretzelSeifertIndex p :=
  Sum.elim
    (Quotient.lift (fun h ↦ pretzelSlotSeifertLabel p ((pretzelSlotEquiv p).symm h))
      fun _ _ hrel ↦ by
        induction hrel with
        | rel _ _ hstep => exact pretzelSlotSeifertLabel_circleStep p hp hstep
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂)
    (fun j ↦ Fin.elim0 (j.cast (pretzelPDCode_crossinglessComponentCount p hp))) c

private lemma pretzelSeifertToIndex_inl_mk (x : PretzelSlot p) :
    pretzelSeifertToIndex p hp (.inl ⟦pretzelSlotEquiv p x⟧) = pretzelSlotSeifertLabel p x := by
  change pretzelSlotSeifertLabel p ((pretzelSlotEquiv p).symm (pretzelSlotEquiv p x)) = _
  rw [Equiv.symm_apply_apply]

/-- Explicit bijection classifying all Seifert circles of `pretzelPDCode p hp`:
the top global circle (`Sum.inl false`), the bottom global circle (`Sum.inl true`), and the
`|p[i]| - 1` internal circles (`Sum.inr ⟨i, r⟩`) in each twist block `i`. -/
def pretzelSeifertCircleEquiv :
    (pretzelPDCode p hp).SeifertCircle ≃ PretzelSeifertIndex p where
  toFun := pretzelSeifertToIndex p hp
  invFun := pretzelSeifertRep p hp
  left_inv c := by
    rcases c with c | j
    · induction c using Quotient.inductionOn with
      | _ h =>
        obtain ⟨x, rfl⟩ := (pretzelSlotEquiv p).surjective h
        rw [pretzelSeifertToIndex_inl_mk]
        exact (pretzel_seifert_mk_eq_rep p hp x).symm
    · exact Fin.elim0 (j.cast (pretzelPDCode_crossinglessComponentCount p hp))
  right_inv idx := by
    have hs2 : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3) := by decide
    rcases idx with (b | ⟨i, r⟩)
    · cases b
      · rw [pretzelSeifertRep, pretzelSeifertToIndex_inl_mk]
        simp only [pretzelSlotSeifertLabel, pretzelTopFin_val, true_or, ↓reduceIte, ↓reduceDIte]
      · rw [pretzelSeifertRep, pretzelSeifertToIndex_inl_mk]
        simp only [pretzelSlotSeifertLabel, hs2, ↓reduceIte,
          not_pretzelBotFin_add_one_lt hp _, ↓reduceDIte]
    · rw [pretzelSeifertRep, pretzelSeifertToIndex_inl_mk]
      have hlt : r.val + 1 < p[i].natAbs := by have : r.val < p[i].natAbs - 1 := r.isLt; omega
      simp only [pretzelSlotSeifertLabel, hs2, ↓reduceIte, hlt, ↓reduceDIte]

/-- Under `pretzelSeifertCircleEquiv`, slot `0` at crossing `(i, k)` maps to the top global
Seifert circle when `k = 0`, and otherwise to the internal Seifert circle above crossing `k`. -/
theorem pretzelSeifertCircleEquiv_crossing_zero (i : Fin p.length)
    (k : Fin p[i].natAbs) :
    pretzelSeifertCircleEquiv p hp
        (.inl ⟦(pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) 0⟧) =
      if h : k.val = 0 then .inl false else .inr ⟨i, ⟨k.val - 1, by omega⟩⟩ := by
  rw [pretzelPDCode_crossing_eq]
  change pretzelSeifertToIndex p hp (.inl ⟦pretzelSlotEquiv p (⟨i, k⟩, 0)⟧) = _
  rw [pretzelSeifertToIndex_inl_mk]
  simp only [pretzelSlotSeifertLabel, true_or, ↓reduceIte]

/-- Under `pretzelSeifertCircleEquiv`, slot `2` at crossing `(i, k)` maps to the internal Seifert
circle below crossing `k` when `k + 1 < |p[i]|`, and otherwise to the bottom global circle. -/
theorem pretzelSeifertCircleEquiv_crossing_two (i : Fin p.length)
    (k : Fin p[i].natAbs) :
    pretzelSeifertCircleEquiv p hp
        (.inl ⟦(pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) 2⟧) =
      if h : k.val + 1 < p[i].natAbs then .inr ⟨i, ⟨k.val, by omega⟩⟩ else .inl true := by
  have hs2 : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3) := by decide
  rw [pretzelPDCode_crossing_eq]
  change pretzelSeifertToIndex p hp (.inl ⟦pretzelSlotEquiv p (⟨i, k⟩, 2)⟧) = _
  rw [pretzelSeifertToIndex_inl_mk]
  simp only [pretzelSlotSeifertLabel, hs2, ↓reduceIte]

private lemma sum_natAbs_sub_one_eq_pos_add_neg (p : List ℤ) :
    (p.map fun a : ℤ ↦ a.natAbs - 1).sum =
      (PaperLib.KnotTheory.posAbsSum p - PaperLib.KnotTheory.posCount p) +
        (PaperLib.KnotTheory.negAbsSum p - PaperLib.KnotTheory.negCount p) := by
  induction p with
  | nil => simp
  | cons a l ih =>
    have hpl := PaperLib.KnotTheory.posCount_le_posAbsSum l
    have hnl := PaperLib.KnotTheory.negCount_le_negAbsSum l
    simp only [List.map_cons, List.sum_cons, ih, PaperLib.KnotTheory.posAbsSum_cons,
      PaperLib.KnotTheory.posCount_cons, PaperLib.KnotTheory.negAbsSum_cons,
      PaperLib.KnotTheory.negCount_cons]
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · simp only [show ¬(0 < a) by omega, hlt, ↓reduceIte]; omega
    · simp
    · simp only [hgt, show ¬(a < 0) by omega, ↓reduceIte]; omega

/-- The Seifert circle count of `pretzelPDCode p hp` equals `2 + ∑ (|a_i| - 1)`. -/
theorem pretzelPDCode_seifertCircleCount_eq_list_sum :
    (pretzelPDCode p hp).seifertCircleCount = 2 + (p.map fun a : ℤ ↦ a.natAbs - 1).sum := by
  rw [seifertCircleCount_eq_card, Fintype.card_congr (pretzelSeifertCircleEquiv p hp),
    Fintype.card_sum, Fintype.card_bool, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact congrArg (2 + ·) (fin_sum_map_eq_list_sum p fun a : ℤ ↦ a.natAbs - 1)

/-- The Seifert circle count of `pretzelPDCode p hp` equals
`2 + (posAbsSum p - posCount p) + (negAbsSum p - negCount p)`. -/
@[simp] theorem pretzelPDCode_seifertCircleCount :
    (pretzelPDCode p hp).seifertCircleCount =
      2 + (PaperLib.KnotTheory.posAbsSum p - PaperLib.KnotTheory.posCount p) +
        (PaperLib.KnotTheory.negAbsSum p - PaperLib.KnotTheory.negCount p) := by
  rw [pretzelPDCode_seifertCircleCount_eq_list_sum, sum_natAbs_sub_one_eq_pos_add_neg, add_assoc]

/-! ### 4. Seifert Graph Connectivity and Signed Subgraph Component Counts -/

private lemma seifertGraph_path_reachable {G : SimpleGraph (pretzelPDCode p hp).SeifertCircle}
    (i : Fin p.length)
    (hcross : ∀ k : Fin p[i].natAbs,
      G.Reachable
        (.inl ⟦(pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) 0⟧)
        (.inl ⟦(pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) 2⟧)) :
    (∀ r : Fin (p[i].natAbs - 1),
      G.Reachable (pretzelSeifertRep p hp (.inl false)) (pretzelSeifertRep p hp (.inr ⟨i, r⟩))) ∧
    G.Reachable (pretzelSeifertRep p hp (.inl false)) (pretzelSeifertRep p hp (.inl true)) := by
  have he (c : (pretzelPDCode p hp).SeifertCircle) :
      pretzelSeifertRep p hp (pretzelSeifertCircleEquiv p hp c) = c :=
    (pretzelSeifertCircleEquiv p hp).symm_apply_apply c
  have hstep (k : Fin p[i].natAbs) :
      G.Reachable
        (pretzelSeifertRep p hp (if h : k.val = 0 then .inl false
          else .inr ⟨i, ⟨k.val - 1, by omega⟩⟩))
        (pretzelSeifertRep p hp (if h : k.val + 1 < p[i].natAbs then .inr ⟨i, ⟨k.val, by omega⟩⟩
          else .inl true)) := by
    have h0 := he (.inl ⟦(pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) 0⟧)
    have h2 := he (.inl ⟦(pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) 2⟧)
    rw [pretzelSeifertCircleEquiv_crossing_zero] at h0
    rw [pretzelSeifertCircleEquiv_crossing_two] at h2
    rw [h0, h2]; exact hcross k
  have hreach_int : ∀ r : ℕ, (hr : r < p[i].natAbs - 1) →
      G.Reachable (pretzelSeifertRep p hp (.inl false))
        (pretzelSeifertRep p hp (.inr ⟨i, ⟨r, hr⟩⟩)) := by
    intro r; induction r with
    | zero =>
      intro hr; have h := hstep ⟨0, by omega⟩
      have hlt : 0 + 1 < p[i].natAbs := by omega
      simpa only [↓reduceDIte, hlt] using h
    | succ r ih =>
      intro hr; have h := hstep ⟨r + 1, by omega⟩
      have hne0 : r + 1 ≠ 0 := by omega
      have hlt : r + 1 + 1 < p[i].natAbs := by omega
      simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel, hlt] at h
      exact (ih (by omega)).trans h
  refine ⟨fun r ↦ hreach_int r.val r.isLt, ?_⟩
  have hpos := natAbs_pos_of_oddPretzel hp i
  have hlast := hstep (pretzelBotFin hp i)
  have hval : (pretzelBotFin hp i).val = p[i].natAbs - 1 := rfl
  have hnot : ¬(p[i].natAbs - 1 + 1 < p[i].natAbs) := by omega
  by_cases h1 : p[i].natAbs - 1 = 0
  · simp only [hval, h1, ↓reduceDIte] at hlast
    have hnot0 : ¬(0 + 1 < p[i].natAbs) := by omega
    simpa only [hnot0, ↓reduceDIte] using hlast
  · simp only [hval, h1, ↓reduceDIte, hnot] at hlast
    exact (hreach_int (p[i].natAbs - 1 - 1) (by omega)).trans hlast

/-- The Seifert graph of `pretzelPDCode p hp` is connected. -/
theorem pretzelPDCode_seifertGraph_connected :
    (pretzelPDCode p hp).seifertGraph.Connected := by
  have : Nonempty (pretzelPDCode p hp).SeifertCircle := ⟨pretzelSeifertRep p hp (.inl false)⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach (w : (pretzelPDCode p hp).SeifertCircle) :
      (pretzelPDCode p hp).seifertGraph.Reachable (pretzelSeifertRep p hp (.inl false)) w := by
    rw [← (pretzelSeifertCircleEquiv p hp).symm_apply_apply w]
    rcases pretzelSeifertCircleEquiv p hp w with (b | ⟨i, r⟩)
    · cases b
      · exact .refl _
      · exact (seifertGraph_path_reachable p hp ⟨0, hp.length_pos⟩ fun k ↦
          (pretzelPDCode p hp).seifertGraph_reachable_crossing _).2
    · exact (seifertGraph_path_reachable p hp i fun k ↦
        (pretzelPDCode p hp).seifertGraph_reachable_crossing _).1 r
  exact (hreach u).symm.trans (hreach v)

/-- The Seifert graph of `pretzelPDCode p hp` has exactly one connected component ($O(D) = 1$). -/
@[simp] theorem pretzelPDCode_seifertComponentCount :
    (pretzelPDCode p hp).seifertComponentCount = 1 :=
  (pretzelPDCode p hp).seifertComponentCount_eq_one_iff.mpr
    (pretzelPDCode_seifertGraph_connected p hp)

private lemma pretzel_signedComponentCount_of_exists
    (P Q : ℤ → Prop) [DecidablePred Q]
    (hPQ : ∀ i : Fin p.length, Q p[i] ↔ ¬P p[i])
    {G : SimpleGraph (pretzelPDCode p hp).SeifertCircle} {count : ℕ}
    (hcount : ∀ {ι : Type} (f : (pretzelPDCode p hp).SeifertCircle → ι),
      Function.Surjective f →
      (∀ c : Fin (p.map Int.natAbs).sum,
        P p[((pretzelCrossingEquiv p).symm c).1] →
        f (.inl ⟦(pretzelPDCode p hp).crossing c 0⟧) =
          f (.inl ⟦(pretzelPDCode p hp).crossing c 2⟧)) →
      (∀ ⦃u v⦄, f u = f v → G.Reachable u v) → count = Nat.card ι)
    (hreach_cross : ∀ (i : Fin p.length), P p[i] → ∀ k : Fin p[i].natAbs,
      G.Reachable
        (.inl ⟦(pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) 0⟧)
        (.inl ⟦(pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) 2⟧))
    (i₀ : Fin p.length) (hi₀ : P p[i₀]) :
    count = (∑ i : Fin p.length, if Q p[i] then p[i].natAbs - 1 else 0) + 1 := by
  let ι := Unit ⊕ (Σ i : {i : Fin p.length // Q p[i]}, Fin (p[i.1].natAbs - 1))
  let fIdx : PretzelSeifertIndex p → ι
    | .inl _ => .inl ()
    | .inr ⟨i, r⟩ => if hi : Q p[i] then .inr ⟨⟨i, hi⟩, r⟩ else .inl ()
  let e := pretzelSeifertCircleEquiv p hp
  let f : (pretzelPDCode p hp).SeifertCircle → ι := fIdx ∘ e
  have hsurj : Function.Surjective f := by
    rintro (⟨⟩ | ⟨⟨i, hi⟩, r⟩)
    · exact ⟨e.symm (.inl false), by simp [f, fIdx]⟩
    · refine ⟨e.symm (.inr ⟨i, r⟩), ?_⟩
      change fIdx (e (e.symm (.inr ⟨i, r⟩))) = _
      rw [Equiv.apply_symm_apply]; simp only [fIdx, hi, ↓reduceDIte]
  have hcross : ∀ c : Fin (p.map Int.natAbs).sum,
      P p[((pretzelCrossingEquiv p).symm c).1] →
      f (.inl ⟦(pretzelPDCode p hp).crossing c 0⟧) =
        f (.inl ⟦(pretzelPDCode p hp).crossing c 2⟧) := by
    intro c hc
    obtain ⟨⟨i, k⟩, rfl⟩ := (pretzelCrossingEquiv p).surjective c
    simp only [Equiv.symm_apply_apply] at hc
    have hnotQ : ¬Q p[i] := fun hq ↦ (hPQ i).mp hq hc
    have hf0 : f (.inl ⟦(pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) 0⟧) =
        .inl () := by
      change fIdx (e _) = _; rw [pretzelSeifertCircleEquiv_crossing_zero]
      by_cases hk0 : k.val = 0 <;> simp only [hk0, ↓reduceDIte, fIdx, hnotQ]
    have hf2 : f (.inl ⟦(pretzelPDCode p hp).crossing (pretzelCrossingEquiv p ⟨i, k⟩) 2⟧) =
        .inl () := by
      change fIdx (e _) = _; rw [pretzelSeifertCircleEquiv_crossing_two]
      by_cases hk1 : k.val + 1 < p[i].natAbs <;> simp only [hk1, ↓reduceDIte, fIdx, hnotQ]
    rw [hf0, hf2]
  have hbase_reach (w : (pretzelPDCode p hp).SeifertCircle) (hw : f w = .inl ()) :
      G.Reachable (pretzelSeifertRep p hp (.inl false)) w := by
    have hpath (j : Fin p.length) (hj : P p[j]) :=
      seifertGraph_path_reachable p hp (G := G) j (hreach_cross j hj)
    rw [← e.symm_apply_apply w]
    change G.Reachable (pretzelSeifertRep p hp (.inl false)) (pretzelSeifertRep p hp (e w))
    cases hidx : e w with
    | inl b => cases b with
      | false => exact .refl _
      | true => exact (hpath i₀ hi₀).2
    | inr ir =>
      rcases ir with ⟨i, r⟩
      have hPi : P p[i] := by
        by_contra hnot; have hQi : Q p[i] := (hPQ i).mpr hnot
        have hfw : f w = .inr ⟨⟨i, hQi⟩, r⟩ := by
          change fIdx (e w) = _; rw [hidx]; simp only [fIdx, hQi, ↓reduceDIte]
        rw [hfw] at hw; cases hw
      exact (hpath i hPi).1 r
  have hreach : ∀ ⦃u v : (pretzelPDCode p hp).SeifertCircle⦄, f u = f v → G.Reachable u v := by
    intro u v huv
    cases hfu : f u with
    | inl a =>
      cases a; exact (hbase_reach u hfu).symm.trans (hbase_reach v (huv.symm.trans hfu))
    | inr pr =>
      rcases pr with ⟨⟨i, hi⟩, r⟩
      have hf_eq (w : (pretzelPDCode p hp).SeifertCircle) (hw : f w = .inr ⟨⟨i, hi⟩, r⟩) :
          e w = .inr ⟨i, r⟩ := by
        cases h : e w with
        | inl _ =>
          have hfw : f w = .inl () := by change fIdx (e w) = _; rw [h]
          rw [hfw] at hw; cases hw
        | inr ir' =>
          by_cases h' : Q p[ir'.1]
          · have hfw : f w = .inr ⟨⟨ir'.1, h'⟩, ir'.2⟩ := by
              change fIdx (e w) = _; rw [h]; simp only [fIdx, h', ↓reduceDIte]
            rw [hfw] at hw; rcases Sum.inr.inj hw with hsig
            have h1 : ir'.1 = i := congrArg (fun z ↦ z.1.1) hsig
            rcases ir' with ⟨i', r'⟩; dsimp only at h1; subst h1
            simp only [Sigma.mk.injEq, true_and, heq_eq_eq] at hsig; subst hsig; rfl
          · have hfw : f w = .inl () := by
              change fIdx (e w) = _; rw [h]; simp only [fIdx, h', ↓reduceDIte]
            rw [hfw] at hw; cases hw
      rw [e.injective ((hf_eq u hfu).trans (hf_eq v (huv.symm.trans hfu)).symm)]
  rw [hcount f hsurj hcross hreach, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_sigma, add_comm]
  congr 1; simp only [Fintype.card_fin]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin p.length ↦ Q p[i]) (by simp)
    (fun i ↦ p[i].natAbs - 1), Finset.sum_filter]

private lemma sum_if_pos_natAbs_sub_one (p : List ℤ) :
    (∑ i : Fin p.length, if 0 < p[i] then p[i].natAbs - 1 else 0) =
      PaperLib.KnotTheory.posAbsSum p - PaperLib.KnotTheory.posCount p := by
  rw [fin_sum_map_eq_list_sum p (fun a : ℤ ↦ if 0 < a then a.natAbs - 1 else 0)]
  induction p with
  | nil => simp
  | cons a l ih =>
    have hl := PaperLib.KnotTheory.posCount_le_posAbsSum l
    simp only [List.map_cons, List.sum_cons, ih, PaperLib.KnotTheory.posAbsSum_cons,
      PaperLib.KnotTheory.posCount_cons]; split_ifs <;> omega

private lemma sum_if_neg_natAbs_sub_one (p : List ℤ) :
    (∑ i : Fin p.length, if p[i] < 0 then p[i].natAbs - 1 else 0) =
      PaperLib.KnotTheory.negAbsSum p - PaperLib.KnotTheory.negCount p := by
  rw [fin_sum_map_eq_list_sum p (fun a : ℤ ↦ if a < 0 then a.natAbs - 1 else 0)]
  induction p with
  | nil => simp
  | cons a l ih =>
    have hl := PaperLib.KnotTheory.negCount_le_negAbsSum l
    simp only [List.map_cons, List.sum_cons, ih, PaperLib.KnotTheory.negAbsSum_cons,
      PaperLib.KnotTheory.negCount_cons]; split_ifs <;> omega

private lemma exists_lt_zero_iff_negCount_ne_zero (p : List ℤ) :
    (∃ i : Fin p.length, p[i] < 0) ↔ PaperLib.KnotTheory.negCount p ≠ 0 := by
  rw [PaperLib.KnotTheory.negCount_def, ne_eq, List.countP_eq_zero]
  simp only [decide_eq_true_eq, not_forall, not_not, List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨p[i], ⟨i.val, i.isLt, rfl⟩, hi⟩,
    fun ⟨_, ⟨i, hi, rfl⟩, hlt⟩ ↦ ⟨⟨i, hi⟩, hlt⟩⟩

private lemma exists_pos_iff_posCount_ne_zero (p : List ℤ) :
    (∃ i : Fin p.length, 0 < p[i]) ↔ PaperLib.KnotTheory.posCount p ≠ 0 := by
  rw [PaperLib.KnotTheory.posCount_def, ne_eq, List.countP_eq_zero]
  simp only [decide_eq_true_eq, not_forall, not_not, List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨p[i], ⟨i.val, i.isLt, rfl⟩, hi⟩,
    fun ⟨_, ⟨i, hi, rfl⟩, hgt⟩ ↦ ⟨⟨i, hi⟩, hgt⟩⟩

/-- Exact formula for $O_+(D)$ on the standard odd pretzel diagram:
`O_+(D) = (posAbsSum p - posCount p) + (if negCount p = 0 then 2 else 1)`. -/
@[simp] theorem pretzelPDCode_posSeifertComponentCount :
    (pretzelPDCode p hp).posSeifertComponentCount =
      (PaperLib.KnotTheory.posAbsSum p - PaperLib.KnotTheory.posCount p) +
        if PaperLib.KnotTheory.negCount p = 0 then 2 else 1 := by
  by_cases hneg : PaperLib.KnotTheory.negCount p = 0
  · have hall_pos : ∀ i : Fin p.length, 0 < p[i] := fun i ↦ by
      have hne : p[i] ≠ 0 := hp.ne_zero_of_mem (List.getElem_mem i.isLt)
      have hge : ¬(p[i] < 0) := fun hlt ↦
        ((exists_lt_zero_iff_negCount_ne_zero p).mp ⟨i, hlt⟩) hneg
      omega
    have hall_neg_sign : ∀ c, (pretzelPDCode p hp).crossingSign c = -1 := fun c ↦ by
      obtain ⟨⟨i, k⟩, rfl⟩ := (pretzelCrossingEquiv p).surjective c
      rw [pretzelPDCode_crossingSign, Int.sign_eq_one_of_pos (hall_pos i)]
    have hnegAbs : PaperLib.KnotTheory.negAbsSum p = 0 := by
      have hfilt : p.filter (fun x : ℤ ↦ decide (x < 0)) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        have hpos_x : 0 < p[i] := hall_pos ⟨i, hi⟩; simp only [decide_eq_true_eq]; omega
      simp [PaperLib.KnotTheory.negAbsSum_def, hfilt]
    rw [posSeifertComponentCount_eq_seifertCircleCount_of_all_neg _ hall_neg_sign,
      pretzelPDCode_seifertCircleCount, hneg, hnegAbs]; simp; omega
  · obtain ⟨i₀, hi₀⟩ := (exists_lt_zero_iff_negCount_ne_zero p).mpr hneg
    have hPQ : ∀ i : Fin p.length, 0 < p[i] ↔ ¬(p[i] < 0) := fun i ↦ by
      have hne : p[i] ≠ 0 := hp.ne_zero_of_mem (List.getElem_mem i.isLt)
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    have hmain := pretzel_signedComponentCount_of_exists p hp (· < 0) (0 < ·) hPQ
      (G := (pretzelPDCode p hp).posSeifertGraph)
      (count := (pretzelPDCode p hp).posSeifertComponentCount)
      (fun f hs hc hr ↦ (pretzelPDCode p hp).posSeifertComponentCount_eq_of_labels f hs
        (fun c hsign ↦ hc c (by
          obtain ⟨⟨i, k⟩, rfl⟩ := (pretzelCrossingEquiv p).surjective c
          rw [pretzelPDCode_crossingSign] at hsign
          have hne := hp.ne_zero_of_mem (List.getElem_mem i.isLt)
          rcases lt_trichotomy p[i] 0 with hlt | heq | hgt
          · simpa using hlt
          · exact absurd heq hne
          · rw [Int.sign_eq_one_of_pos hgt] at hsign; omega)) hr)
      (fun i hi k ↦ (pretzelPDCode p hp).posSeifertGraph_reachable_crossing _
        (by rw [pretzelPDCode_crossingSign, Int.sign_eq_neg_one_of_neg hi]; rfl)) i₀ hi₀
    rw [hmain, ite_eq_right hneg, sum_if_pos_natAbs_sub_one]

/-- Exact formula for $O_-(D)$ on the standard odd pretzel diagram:
`O_-(D) = (negAbsSum p - negCount p) + (if posCount p = 0 then 2 else 1)`. -/
@[simp] theorem pretzelPDCode_negSeifertComponentCount :
    (pretzelPDCode p hp).negSeifertComponentCount =
      (PaperLib.KnotTheory.negAbsSum p - PaperLib.KnotTheory.negCount p) +
        if PaperLib.KnotTheory.posCount p = 0 then 2 else 1 := by
  by_cases hpos : PaperLib.KnotTheory.posCount p = 0
  · have hall_neg : ∀ i : Fin p.length, p[i] < 0 := fun i ↦ by
      have hne : p[i] ≠ 0 := hp.ne_zero_of_mem (List.getElem_mem i.isLt)
      have hle : ¬(0 < p[i]) := fun hgt ↦
        ((exists_pos_iff_posCount_ne_zero p).mp ⟨i, hgt⟩) hpos
      omega
    have hall_pos_sign : ∀ c, (pretzelPDCode p hp).crossingSign c = 1 := fun c ↦ by
      obtain ⟨⟨i, k⟩, rfl⟩ := (pretzelCrossingEquiv p).surjective c
      rw [pretzelPDCode_crossingSign, Int.sign_eq_neg_one_of_neg (hall_neg i)]; rfl
    have hposAbs : PaperLib.KnotTheory.posAbsSum p = 0 := by
      have hfilt : p.filter (fun x : ℤ ↦ decide (0 < x)) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        have hneg_x : p[i] < 0 := hall_neg ⟨i, hi⟩; simp only [decide_eq_true_eq]; omega
      simp [PaperLib.KnotTheory.posAbsSum_def, hfilt]
    rw [negSeifertComponentCount_eq_seifertCircleCount_of_all_pos _ hall_pos_sign,
      pretzelPDCode_seifertCircleCount, hpos, hposAbs]; simp; omega
  · obtain ⟨i₀, hi₀⟩ := (exists_pos_iff_posCount_ne_zero p).mpr hpos
    have hPQ : ∀ i : Fin p.length, p[i] < 0 ↔ ¬(0 < p[i]) := fun i ↦ by
      have hne : p[i] ≠ 0 := hp.ne_zero_of_mem (List.getElem_mem i.isLt)
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    have hmain := pretzel_signedComponentCount_of_exists p hp (0 < ·) (· < 0) hPQ
      (G := (pretzelPDCode p hp).negSeifertGraph)
      (count := (pretzelPDCode p hp).negSeifertComponentCount)
      (fun f hs hc hr ↦ (pretzelPDCode p hp).negSeifertComponentCount_eq_of_labels f hs
        (fun c hsign ↦ hc c (by
          obtain ⟨⟨i, k⟩, rfl⟩ := (pretzelCrossingEquiv p).surjective c
          rw [pretzelPDCode_crossingSign] at hsign
          have hne := hp.ne_zero_of_mem (List.getElem_mem i.isLt)
          rcases lt_trichotomy p[i] 0 with hlt | heq | hgt
          · rw [Int.sign_eq_neg_one_of_neg hlt] at hsign; omega
          · exact absurd heq hne
          · simpa using hgt)) hr)
      (fun i hi k ↦ (pretzelPDCode p hp).negSeifertGraph_reachable_crossing _
        (by rw [pretzelPDCode_crossingSign, Int.sign_eq_one_of_pos hi])) i₀ hi₀
    rw [hmain, ite_eq_right hpos, sum_if_neg_natAbs_sub_one]

/-! ### 5. Slice–Bennequin Arithmetic Evaluations -/

/-- Exact evaluation of the slice–Bennequin lower bound expression
`-1 + w(D) - s(D) + 2 O_+(D)` on `pretzelPDCode p hp`. -/
theorem pretzelPDCode_bennequin_lower :
    let D := pretzelPDCode p hp
    (-1 : ℤ) + D.writhe - D.seifertCircleCount + 2 * D.posSeifertComponentCount =
      -PaperLib.KnotTheory.signSum p +
        if PaperLib.KnotTheory.negCount p = 0 then 1 else -1 := by
  dsimp only
  rw [pretzelPDCode_writhe_eq_negAbsSum_sub_posAbsSum, pretzelPDCode_seifertCircleCount,
    pretzelPDCode_posSeifertComponentCount, PaperLib.KnotTheory.signSum_eq_posCount_sub_negCount]
  have hp_le := PaperLib.KnotTheory.posCount_le_posAbsSum p
  have hn_le := PaperLib.KnotTheory.negCount_le_negAbsSum p
  split_ifs <;> omega

/-- Exact evaluation of the slice–Bennequin upper bound expression
`1 + w(D) + s(D) - 2 O_-(D)` on `pretzelPDCode p hp`. -/
theorem pretzelPDCode_bennequin_upper :
    let D := pretzelPDCode p hp
    (1 : ℤ) + D.writhe + D.seifertCircleCount - 2 * D.negSeifertComponentCount =
      -PaperLib.KnotTheory.signSum p +
        if PaperLib.KnotTheory.posCount p = 0 then -1 else 1 := by
  dsimp only
  rw [pretzelPDCode_writhe_eq_negAbsSum_sub_posAbsSum, pretzelPDCode_seifertCircleCount,
    pretzelPDCode_negSeifertComponentCount, PaperLib.KnotTheory.signSum_eq_posCount_sub_negCount]
  have hp_le := PaperLib.KnotTheory.posCount_le_posAbsSum p
  have hn_le := PaperLib.KnotTheory.negCount_le_negAbsSum p
  split_ifs <;> omega

end SeifertCircles

/-! ### 6. Spherical Planarity of `pretzelPDCode` -/

section Planarity

variable (p : List ℤ) (hp : PaperLib.KnotTheory.IsOddPretzel p)

private lemma pretzel_facePerm_apply (x : PretzelSlot p) :
    (pretzelPDCode p hp).toPDCode.facePerm (pretzelSlotEquiv p x) =
      pretzelSlotEquiv p (pretzelArcFun p hp (x.1, x.2 + 1)) := by
  rw [PDCode.facePerm_apply]; rcases x with ⟨ik, s⟩
  have hrot := (pretzelPDCode p hp).toPDCode.crossingRotation_crossing
    (pretzelCrossingEquiv p ik) s
  rw [pretzelPDCode_halfEdge, Perm.one_apply, pretzelPDCode_crossing_eq] at hrot
  have hrot' : (pretzelPDCode p hp).toPDCode.crossingRotation (pretzelSlotEquiv p (ik, s)) =
      pretzelSlotEquiv p (ik, s + 1) := by simpa [pretzelSlotEquiv] using hrot
  rw [hrot', pretzelPDCode_edgePair_apply]

private abbrev PretzelFaceIndex (p : List ℤ) : Type :=
  Bool ⊕ (Fin p.length ⊕ (Σ i : Fin p.length, Fin (p[i].natAbs - 1)))

private def pretzelFaceLabel : PretzelSlot p → PretzelFaceIndex p
  | (⟨i, k⟩, 3) =>
      if h : k.val = 0 then .inl false else .inr (.inr ⟨i, ⟨k.val - 1, by omega⟩⟩)
  | (⟨i, k⟩, 1) =>
      if h : k.val + 1 < p[i].natAbs then .inr (.inr ⟨i, ⟨k.val, by omega⟩⟩) else .inl true
  | (⟨i, _⟩, 0) => .inr (.inl ((finRotate p.length).symm i))
  | (⟨i, _⟩, 2) => .inr (.inl i)

private theorem pretzelFaceLabel_facePerm (x : PretzelSlot p) :
    pretzelFaceLabel p (pretzelArcFun p hp (x.1, x.2 + 1)) = pretzelFaceLabel p x := by
  rcases x with ⟨⟨i, k⟩, s⟩; have hlt : k.val < p[i].natAbs := k.isLt; fin_cases s
  · dsimp only [Fin.zero_eta, Fin.reduceAdd]; by_cases hk : k.val + 1 < p[i].natAbs
    · rw [pretzelArcFun_one_lt hp i k hk]; rfl
    · rw [pretzelArcFun_one_bot hp i k hk]; rfl
  · dsimp only [Fin.mk_one, Fin.reduceAdd]; by_cases hk : k.val + 1 < p[i].natAbs
    · rw [pretzelArcFun_two_lt hp i k hk]
      simp only [pretzelFaceLabel, show k.val + 1 ≠ 0 by omega, hk, ↓reduceDIte, Nat.add_sub_cancel]
    · rw [pretzelArcFun_two_bot hp i k hk]
      simp only [pretzelFaceLabel, not_pretzelBotFin_add_one_lt hp _, hk, ↓reduceDIte]
  · dsimp only [Fin.reduceFinMk, Fin.reduceAdd]; by_cases hk : k.val = 0
    · rw [pretzelArcFun_three_top hp i k hk]; simp only [pretzelFaceLabel, Equiv.symm_apply_apply]
    · rw [pretzelArcFun_three_pos hp i k hk]; rfl
  · dsimp only [Fin.reduceFinMk, Fin.reduceAdd]; by_cases hk : k.val = 0
    · rw [pretzelArcFun_zero_top hp i k hk]
      simp only [pretzelFaceLabel, pretzelTopFin_val, hk, ↓reduceDIte]
    · rw [pretzelArcFun_zero_pos hp i k hk]
      simp only [pretzelFaceLabel, hk, show k.val - 1 + 1 < p[i].natAbs by omega, ↓reduceDIte]

private def pretzelFaceRep (idx : PretzelFaceIndex p) : (pretzelPDCode p hp).toPDCode.Face :=
  let i0 : Fin p.length := ⟨0, hp.length_pos⟩
  match idx with
  | .inl false => ⟦pretzelSlotEquiv p (⟨i0, pretzelTopFin hp i0⟩, 3)⟧
  | .inl true => ⟦pretzelSlotEquiv p (⟨i0, pretzelBotFin hp i0⟩, 1)⟧
  | .inr (.inl i) => ⟦pretzelSlotEquiv p (⟨i, pretzelTopFin hp i⟩, 2)⟧
  | .inr (.inr ⟨i, r⟩) => ⟦pretzelSlotEquiv p (⟨i, ⟨r.val, by omega⟩⟩, 1)⟧

private lemma pretzel_face_step (x : PretzelSlot p) :
    (⟦pretzelSlotEquiv p (pretzelArcFun p hp (x.1, x.2 + 1))⟧ :
        (pretzelPDCode p hp).toPDCode.Face) = ⟦pretzelSlotEquiv p x⟧ := by
  rw [← pretzel_facePerm_apply]
  exact Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))

private lemma pretzel_face_top_eq (i : Fin p.length) :
    (⟦pretzelSlotEquiv p (⟨i, pretzelTopFin hp i⟩, 3)⟧ :
        (pretzelPDCode p hp).toPDCode.Face) = pretzelFaceRep p hp (.inl false) :=
  finRotate_const_of_step hp.length_pos
    (fun j ↦ (⟦pretzelSlotEquiv p (⟨j, pretzelTopFin hp j⟩, 3)⟧ :
      (pretzelPDCode p hp).toPDCode.Face))
    (fun j ↦ by
      have h := (pretzel_face_step p hp (⟨finRotate p.length j, pretzelTopFin hp _⟩, 3)).symm
      have h30 : (3 : Fin 4) + 1 = 0 := by decide
      rw [h30, pretzelArcFun_zero_top hp _ _ rfl] at h
      have hslot : ((⟨(finRotate p.length).symm (finRotate p.length j), pretzelTopFin hp _⟩,
          (3 : Fin 4)) : PretzelSlot p) = (⟨j, pretzelTopFin hp j⟩, 3) :=
        pretzelSlot_ext (Equiv.symm_apply_apply _ _) rfl rfl
      rwa [hslot] at h) i

private lemma pretzel_face_bot_eq (i : Fin p.length) :
    (⟦pretzelSlotEquiv p (⟨i, pretzelBotFin hp i⟩, 1)⟧ :
        (pretzelPDCode p hp).toPDCode.Face) = pretzelFaceRep p hp (.inl true) :=
  finRotate_const_of_step hp.length_pos
    (fun j ↦ (⟦pretzelSlotEquiv p (⟨j, pretzelBotFin hp j⟩, 1)⟧ :
      (pretzelPDCode p hp).toPDCode.Face))
    (fun j ↦ by
      have h := pretzel_face_step p hp (⟨j, pretzelBotFin hp j⟩, 1)
      have h12 : (1 : Fin 4) + 1 = 2 := by decide
      rwa [h12, pretzelArcFun_two_bot hp j _ (not_pretzelBotFin_add_one_lt hp j)] at h) i

private lemma pretzel_face_right_eq (i : Fin p.length) :
    ∀ k : ℕ, (hk : k < p[i].natAbs) →
      (⟦pretzelSlotEquiv p (⟨i, ⟨k, hk⟩⟩, 2)⟧ : (pretzelPDCode p hp).toPDCode.Face) =
        pretzelFaceRep p hp (.inr (.inl i)) := by
  intro k; induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk; have hne : k + 1 ≠ 0 := by omega
    have h := pretzel_face_step p hp (⟨i, ⟨k + 1, hk⟩⟩, 2)
    have h23 : (2 : Fin 4) + 1 = 3 := by decide
    rw [h23, pretzelArcFun_three_pos hp i ⟨k + 1, hk⟩ hne] at h
    simpa [Nat.add_sub_cancel] using h.symm.trans (ih (by omega))

private lemma pretzel_face_left_eq (i : Fin p.length) :
    ∀ k : ℕ, (hk : k < p[i].natAbs) →
      (⟦pretzelSlotEquiv p (⟨i, ⟨k, hk⟩⟩, 0)⟧ : (pretzelPDCode p hp).toPDCode.Face) =
        pretzelFaceRep p hp (.inr (.inl ((finRotate p.length).symm i))) := by
  intro k; induction k with
  | zero =>
    intro hk; let j := (finRotate p.length).symm i
    have h := pretzel_face_step p hp (⟨j, pretzelTopFin hp j⟩, 2)
    have h23 : (2 : Fin 4) + 1 = 3 := by decide
    rw [h23, pretzelArcFun_three_top hp j _ rfl] at h
    have hslot : ((⟨finRotate p.length j, pretzelTopFin hp _⟩,
        (0 : Fin 4)) : PretzelSlot p) = (⟨i, ⟨0, hk⟩⟩, 0) :=
      pretzelSlot_ext (Equiv.apply_symm_apply _ _) rfl rfl
    rwa [hslot] at h
  | succ k ih =>
    intro hk; have h := pretzel_face_step p hp (⟨i, ⟨k, by omega⟩⟩, 0)
    have h01 : (0 : Fin 4) + 1 = 1 := by decide
    rw [h01, pretzelArcFun_one_lt hp i ⟨k, by omega⟩ hk] at h
    exact h.trans (ih (by omega))

private lemma pretzel_face_mk_eq_rep (x : PretzelSlot p) :
    (⟦pretzelSlotEquiv p x⟧ : (pretzelPDCode p hp).toPDCode.Face) =
      pretzelFaceRep p hp (pretzelFaceLabel p x) := by
  rcases x with ⟨⟨i, k⟩, s⟩; have hlt : k.val < p[i].natAbs := k.isLt; fin_cases s
  · exact pretzel_face_left_eq p hp i k.val k.isLt
  · by_cases hk : k.val + 1 < p[i].natAbs
    · simp only [Fin.mk_one, pretzelFaceLabel, hk, ↓reduceDIte, pretzelFaceRep]
    · simp only [Fin.mk_one, pretzelFaceLabel, hk, ↓reduceDIte]
      rw [show k = pretzelBotFin hp i from Fin.ext (show k.val = p[i].natAbs - 1 by omega)]
      exact pretzel_face_bot_eq p hp i
  · exact pretzel_face_right_eq p hp i k.val k.isLt
  · by_cases hk : k.val = 0
    · simp only [Fin.reduceFinMk, pretzelFaceLabel, hk, ↓reduceDIte]
      rw [show k = pretzelTopFin hp i from Fin.ext hk]
      exact pretzel_face_top_eq p hp i
    · simp only [Fin.reduceFinMk, pretzelFaceLabel, hk, ↓reduceDIte]
      have h1 : k.val - 1 + 1 < p[i].natAbs := by omega
      have h := pretzel_face_step p hp (⟨i, ⟨k.val - 1, by omega⟩⟩, 1)
      have h12 : (1 : Fin 4) + 1 = 2 := by decide
      rw [h12, pretzelArcFun_two_lt hp i _ h1] at h
      rw [show (⟨k.val - 1 + 1, h1⟩ : Fin p[i].natAbs) = k from
        Fin.ext (show k.val - 1 + 1 = k.val by omega)] at h
      exact h

private lemma pretzelFaceLabel_pow (h : Fin (4 * (p.map Int.natAbs).sum)) :
    ∀ t : ℕ, pretzelFaceLabel p ((pretzelSlotEquiv p).symm
        (((pretzelPDCode p hp).toPDCode.facePerm ^ t) h)) =
      pretzelFaceLabel p ((pretzelSlotEquiv p).symm h) := by
  intro t; induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply]
    obtain ⟨x, hx⟩ := (pretzelSlotEquiv p).surjective
      (((pretzelPDCode p hp).toPDCode.facePerm ^ t) h)
    rw [← hx, pretzel_facePerm_apply, Equiv.symm_apply_apply, pretzelFaceLabel_facePerm,
      ← Equiv.symm_apply_apply (pretzelSlotEquiv p) x, hx]; exact ih

private def pretzelFaceToIndex (f : (pretzelPDCode p hp).toPDCode.Face) : PretzelFaceIndex p :=
  Quotient.lift (fun h ↦ pretzelFaceLabel p ((pretzelSlotEquiv p).symm h))
    (fun h₁ _ hsc ↦ by
      obtain ⟨t, rfl⟩ := hsc.exists_nat_pow_eq
      exact (pretzelFaceLabel_pow p hp h₁ t).symm) f

private lemma pretzelFaceToIndex_mk (x : PretzelSlot p) :
    pretzelFaceToIndex p hp ⟦pretzelSlotEquiv p x⟧ = pretzelFaceLabel p x := by
  change pretzelFaceLabel p ((pretzelSlotEquiv p).symm (pretzelSlotEquiv p x)) = _
  rw [Equiv.symm_apply_apply]

private def pretzelFaceEquiv : (pretzelPDCode p hp).toPDCode.Face ≃ PretzelFaceIndex p where
  toFun := pretzelFaceToIndex p hp
  invFun := pretzelFaceRep p hp
  left_inv f := by
    induction f using Quotient.inductionOn with
    | _ h =>
      obtain ⟨x, rfl⟩ := (pretzelSlotEquiv p).surjective h
      rw [pretzelFaceToIndex_mk]; exact (pretzel_face_mk_eq_rep p hp x).symm
  right_inv idx := by
    rcases idx with (b | i | ⟨i, r⟩)
    · cases b
      · rw [pretzelFaceRep, pretzelFaceToIndex_mk]
        simp only [pretzelFaceLabel, pretzelTopFin_val, ↓reduceDIte]
      · rw [pretzelFaceRep, pretzelFaceToIndex_mk]
        simp only [pretzelFaceLabel, not_pretzelBotFin_add_one_lt hp _, ↓reduceDIte]
    · rw [pretzelFaceRep, pretzelFaceToIndex_mk]; rfl
    · rw [pretzelFaceRep, pretzelFaceToIndex_mk]
      have hlt : r.val + 1 < p[i].natAbs := by have : r.val < p[i].natAbs - 1 := r.isLt; omega
      simp only [pretzelFaceLabel, hlt, ↓reduceDIte]

/-- The underlying 4-valent graph of `pretzelPDCode p hp` is connected. -/
theorem pretzelPDCode_isConnected :
    (pretzelPDCode p hp).toPDCode.toPermutationTriple.IsConnected := by
  have : NeZero p.length := ⟨Nat.ne_of_gt hp.length_pos⟩
  let D := (pretzelPDCode p hp).toPDCode
  have hN : 4 * (p.map Int.natAbs).sum ≠ 0 := by
    have h0 := natAbs_pos_of_oddPretzel hp ⟨0, hp.length_pos⟩
    have hmem : p[(⟨0, hp.length_pos⟩ : Fin p.length)].natAbs ∈ p.map Int.natAbs :=
      List.mem_map_of_mem (List.getElem_mem hp.length_pos)
    have hle := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hmem
    omega
  refine PermutationTriple.isConnected_iff.mpr ⟨hN, ⟨fun x y ↦ ?_⟩⟩
  let base := pretzelSlotEquiv p (⟨0, pretzelTopFin hp 0⟩, 3)
  have hrot_orb (ik : Σ i : Fin p.length, Fin p[i].natAbs) (s₁ s₂ : Fin 4) :
      pretzelSlotEquiv p (ik, s₂) ∈ MulAction.orbit D.toPermutationTriple.monodromyGroup
        (pretzelSlotEquiv p (ik, s₁)) := by
    have hstep (s : Fin 4) : D.crossingRotation (pretzelSlotEquiv p (ik, s)) =
        pretzelSlotEquiv p (ik, s + 1) := by
      have hr := D.crossingRotation_crossing (pretzelCrossingEquiv p ik) s
      rw [pretzelPDCode_halfEdge, Perm.one_apply, pretzelPDCode_crossing_eq] at hr
      simpa [pretzelSlotEquiv] using hr
    have hpow : ∀ t : ℕ, (D.crossingRotation ^ t) (pretzelSlotEquiv p (ik, s₁)) =
        pretzelSlotEquiv p (ik, s₁ + Fin.ofNat 4 t) := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', Perm.mul_apply, ih, hstep]
        congr 2; ext; simp [Fin.val_add, Nat.add_assoc]
    refine ⟨⟨D.crossingRotation ^ (s₂ - s₁).val,
      pow_mem D.crossingRotation_mem_monodromyGroup _⟩, ?_⟩
    change (D.crossingRotation ^ (s₂ - s₁).val) _ = _
    rw [hpow]
    have hfin : s₁ + Fin.ofNat 4 (s₂ - s₁).val = s₂ := by
      have : Fin.ofNat 4 (s₂ - s₁).val = s₂ - s₁ := Fin.ext (Nat.mod_eq_of_lt (s₂ - s₁).isLt)
      rw [this, add_sub_cancel]
    rw [hfin]
  have hedge_orb (z : PretzelSlot p) :
      pretzelSlotEquiv p (pretzelArcFun p hp z) ∈
        MulAction.orbit D.toPermutationTriple.monodromyGroup (pretzelSlotEquiv p z) :=
    ⟨⟨D.edgePair.val, D.edgePair_mem_monodromyGroup⟩, pretzelPDCode_edgePair_apply p hp z⟩
  have htop_orb (i : Fin p.length) :
      pretzelSlotEquiv p (⟨i, pretzelTopFin hp i⟩, 3) ∈
        MulAction.orbit D.toPermutationTriple.monodromyGroup base := by
    have hiter : ∀ t : ℕ,
        pretzelSlotEquiv p (⟨(finRotate p.length)^[t] 0, pretzelTopFin hp _⟩, 3) ∈
          MulAction.orbit D.toPermutationTriple.monodromyGroup base := by
      intro t; induction t with
      | zero => exact MulAction.mem_orbit_self base
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        let j := (finRotate p.length)^[t] (0 : Fin p.length)
        have he := hedge_orb (⟨j, pretzelTopFin hp j⟩, 3)
        rw [pretzelArcFun_three_top hp j _ rfl] at he
        exact MulAction.mem_orbit_trans (hrot_orb _ 0 3) (MulAction.mem_orbit_trans he ih)
    have hi_eq : (finRotate p.length)^[i.val] (0 : Fin p.length) = i :=
      Fin.ext (by rw [finRotate_iterate_val, Nat.mod_eq_of_lt i.isLt])
    have hslot : ((⟨(finRotate p.length)^[i.val] 0, pretzelTopFin hp _⟩,
        (3 : Fin 4)) : PretzelSlot p) = (⟨i, pretzelTopFin hp i⟩, 3) :=
      pretzelSlot_ext hi_eq rfl rfl
    have h := hiter i.val; rwa [hslot] at h
  have hcol_orb (i : Fin p.length) : ∀ k : ℕ, (hk : k < p[i].natAbs) →
      pretzelSlotEquiv p (⟨i, ⟨k, hk⟩⟩, 3) ∈
        MulAction.orbit D.toPermutationTriple.monodromyGroup base := by
    intro k; induction k with
    | zero => intro hk; exact htop_orb i
    | succ k ih =>
      intro hk; have h1 := hrot_orb ⟨i, ⟨k, by omega⟩⟩ 3 2
      have h2 := hedge_orb (⟨i, ⟨k, by omega⟩⟩, 2)
      rw [pretzelArcFun_two_lt hp i ⟨k, by omega⟩ hk] at h2
      exact MulAction.mem_orbit_trans h2 (MulAction.mem_orbit_trans h1 (ih (by omega)))
  have hall (w : Fin (4 * (p.map Int.natAbs).sum)) :
      w ∈ MulAction.orbit D.toPermutationTriple.monodromyGroup base := by
    obtain ⟨⟨⟨i, k⟩, s⟩, rfl⟩ := (pretzelSlotEquiv p).surjective w
    exact MulAction.mem_orbit_trans (hrot_orb ⟨i, k⟩ 3 s) (hcol_orb i k.val k.isLt)
  exact MulAction.mem_orbit_trans (hall y) (MulAction.mem_orbit_symm.mp (hall x))

/-- The standard odd pretzel diagram `pretzelPDCode p hp` has `(p.map Int.natAbs).sum + 2` faces. -/
@[simp] theorem pretzelPDCode_faceCount :
    (pretzelPDCode p hp).toPDCode.faceCount = (p.map Int.natAbs).sum + 2 := by
  rw [← PDCode.card_face, Nat.card_congr (pretzelFaceEquiv p hp), Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ i : Fin p.length, (p[i].natAbs - 1)) + p.length = (p.map Int.natAbs).sum := by
    have hsplit : ∑ i : Fin p.length, ((p[i].natAbs - 1) + 1) = ∑ i : Fin p.length, p[i].natAbs :=
      Finset.sum_congr rfl fun i _ ↦ by have := natAbs_pos_of_oddPretzel hp i; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, fin_sum_map_eq_list_sum p Int.natAbs] at hsplit
    exact hsplit
  omega

/-- The standard odd pretzel diagram `pretzelPDCode p hp` is spherically planar. -/
@[simp] theorem pretzelPDCode_isPlanar : (pretzelPDCode p hp).toPDCode.IsPlanar := by
  rw [PDCode.isPlanar_iff_faceCount_eq_of_isConnected (pretzelPDCode_isConnected p hp),
    pretzelPDCode_faceCount]

end Planarity

/-! ### 7. Non-Vacuity Witnesses and Concrete Benchmarks -/

section Benchmarks

/-- Concrete invariants of the 1-crossing unknot diagram $P(1)$. -/
theorem pretzelPDCode_benchmark_one :
    let D := pretzelPDCode [1] (by decide)
    D.toPDCode.componentCount = 1 ∧ D.toPDCode.IsPlanar ∧ D.writhe = -1 ∧
      D.seifertCircleCount = 2 ∧ D.seifertComponentCount = 1 ∧
      D.posSeifertComponentCount = 2 ∧ D.negSeifertComponentCount = 1 := by
  refine ⟨pretzelPDCode_componentCount _ _, pretzelPDCode_isPlanar _ _, ?_, ?_,
    pretzelPDCode_seifertComponentCount _ _, ?_, ?_⟩ <;>
    (first | (rw [pretzelPDCode_writhe]; decide) | (rw [pretzelPDCode_seifertCircleCount]; decide) |
      (rw [pretzelPDCode_posSeifertComponentCount]; decide) |
      (rw [pretzelPDCode_negSeifertComponentCount]; decide))

/-- Concrete invariants of $P(1, -5, -3)$:
9 crossings, writhe $7$, $s(D) = 8$, $O(D) = 1$, $O_+(D) = 1$, $O_-(D) = 7$. -/
theorem pretzelPDCode_benchmark_one_negFive_negThree :
    let D := pretzelPDCode [1, -5, -3] (by decide)
    D.toPDCode.componentCount = 1 ∧ D.toPDCode.IsPlanar ∧ D.writhe = 7 ∧
      D.seifertCircleCount = 8 ∧ D.seifertComponentCount = 1 ∧
      D.posSeifertComponentCount = 1 ∧ D.negSeifertComponentCount = 7 := by
  refine ⟨pretzelPDCode_componentCount _ _, pretzelPDCode_isPlanar _ _, ?_, ?_,
    pretzelPDCode_seifertComponentCount _ _, ?_, ?_⟩ <;>
    (first | (rw [pretzelPDCode_writhe]; decide) | (rw [pretzelPDCode_seifertCircleCount]; decide) |
      (rw [pretzelPDCode_posSeifertComponentCount]; decide) |
      (rw [pretzelPDCode_negSeifertComponentCount]; decide))

/-- Concrete invariants of $P(1, 1, 1)$ (left-handed trefoil, `negCount = 0` branch) and
$P(-1, -1, -1)$ (right-handed trefoil, `posCount = 0` branch). -/
theorem pretzelPDCode_benchmark_trefoils :
    let Dpos := pretzelPDCode [1, 1, 1] (by decide)
    let Dneg := pretzelPDCode [-1, -1, -1] (by decide)
    Dpos.writhe = -3 ∧ Dpos.seifertCircleCount = 2 ∧
      Dpos.posSeifertComponentCount = 2 ∧ Dpos.negSeifertComponentCount = 1 ∧
    Dneg.writhe = 3 ∧ Dneg.seifertCircleCount = 2 ∧
      Dneg.posSeifertComponentCount = 1 ∧ Dneg.negSeifertComponentCount = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first | (rw [pretzelPDCode_writhe]; decide) | (rw [pretzelPDCode_seifertCircleCount]; decide) |
      (rw [pretzelPDCode_posSeifertComponentCount]; decide) |
      (rw [pretzelPDCode_negSeifertComponentCount]; decide))

end Benchmarks

end OrientedPDCode

end TauCeti
