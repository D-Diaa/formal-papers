/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Sym.Sym2
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.GroupTheory.Automorphism.RoseNorm
public import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
public import TauCeti.GroupTheory.ProperPower

import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Symbolic Coding, Birman–Series Order, and Self-Intersection on Rank-2 Schottky Surfaces

Combinatorial symbolic coding, Birman–Series circular order, chord linking, unoriented curve
classes, and self-intersection quotient for closed curves on rank-2 Schottky surfaces, modeled on
`FreeGroup (Fin 2)` with signed alphabet `Fin 2 × Bool` and `FreeGroup.SignedGen.bar`.

## Main declarations
`genA`, `genABar`, `genB`, `genBBar`, `invWord`, `isCyclicallyReduced_invWord`,
`isCyclicallyReduced_iff_forall_fin`, `finNext`, `finPrev`, `InfiniteReducedWord`,
`BiInfiniteReducedWord`, `consWord`, `shiftInt`, `shift`, `revBi`, `posRay`, `negRay`, `splice`,
`no_rev_shift_eq`, `periodicBiWord`, `periodicRay`, `periodicBackRay`,
`not_isProperPower_mk_iff_minimal_period`, `pantsOrder`, `torusOrder`, `rotOrder`, `revOrder`,
`cyclicRank`, `birmanSeriesLt`, `IsCyclicThreeLt`, `IsChordLinking`, `isChordLinking_shift_step`,
`isChordLinking_shift_rev_step`, `conjOrInvRel`, `conjOrInvSetoid`, `UnorientedCurve`, `mkCurve`,
`IsPrimitiveCurve`, `combinatorialLength`, `DistinctPair`, `liftWord`, `pairStep`, `pairEquiv`,
`pairEquivSetoid`, `isLinkingPair`, `isLinkingClass`, `wordSelfIntersection`,
`curveSelfIntersection`.
-/

@[expose] public section
namespace SymbolicCoding
open FreeGroup
open FreeGroup.SignedGen (bar bar_bar bar_fst bar_snd bar_mk bar_ne_self)

/-! ### Signed Generators, Word Involution, and Cyclic Indexing -/

/-- Positive generator $a$ of $F_2$. -/
abbrev genA : Fin 2 × Bool := (0, true)

/-- Inverse generator $\bar{a}$ of $F_2$. -/
abbrev genABar : Fin 2 × Bool := (0, false)

/-- Positive generator $b$ of $F_2$. -/
abbrev genB : Fin 2 × Bool := (1, true)

/-- Inverse generator $\bar{b}$ of $F_2$. -/
abbrev genBBar : Fin 2 × Bool := (1, false)

section WordInvolution
variable {α : Type*}

/-- Formal word involution reversing a list and applying `bar` to each letter. -/
def invWord (w : List (α × Bool)) : List (α × Bool) := (w.map bar).reverse

lemma invWord_def (w : List (α × Bool)) : invWord w = (w.map bar).reverse := rfl

@[simp, grind =] lemma invWord_length (w : List (α × Bool)) : (invWord w).length = w.length := by
  simp [invWord]

@[simp, grind =] lemma invWord_invWord (w : List (α × Bool)) : invWord (invWord w) = w :=
  invRev_invRev

@[simp, grind =] lemma invWord_eq_nil_iff {w : List (α × Bool)} : invWord w = [] ↔ w = [] := by
  simp [invWord]

@[simp, grind =] lemma mk_invWord (w : List (α × Bool)) : mk (invWord w) = (mk w)⁻¹ := inv_mk.symm

lemma getElem_invWord (w : List (α × Bool)) (i : ℕ) (hi : i < w.length) :
    (invWord w)[i]'(by simpa using hi) = bar (w[w.length - 1 - i]'(by omega)) := by simp [invWord]

/-- The formal inverse of a cyclically reduced word is cyclically reduced. -/
theorem isCyclicallyReduced_invWord {w : List (α × Bool)} (h : IsCyclicallyReduced w) :
    IsCyclicallyReduced (invWord w) := by
  rw [isCyclicallyReduced_iff_head_getLast] at h ⊢
  refine ⟨h.1.invRev, fun a b ha hb heq ↦ ?_⟩
  simp only [invWord, List.head?_reverse, List.getLast?_map, List.getLast?_reverse,
    List.head?_map, Option.map_eq_some_iff] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
  rw [bar_bar] at heq; exact h.2 y x hy hx heq.symm

@[simp, grind =] lemma isCyclicallyReduced_invWord_iff {w : List (α × Bool)} :
    IsCyclicallyReduced (invWord w) ↔ IsCyclicallyReduced w :=
  ⟨fun h ↦ by simpa using isCyclicallyReduced_invWord h, isCyclicallyReduced_invWord⟩

/-- Exact cyclic-indexing characterization of `FreeGroup.IsCyclicallyReduced`. -/
theorem isCyclicallyReduced_iff_forall_fin (w : List (α × Bool)) :
    IsCyclicallyReduced w ↔
      ∀ i : Fin w.length, w[(i.val + 1) % w.length]'(Nat.mod_lt _ (Fin.pos i)) ≠ bar w[i.val] := by
  rw [isCyclicallyReduced_iff_head_getLast]; refine ⟨fun ⟨hred, hbd⟩ i ↦ ?_, fun h ↦ ?_⟩
  · by_cases hl : i.val + 1 < w.length
    · intro heq; simp only [Nat.mod_eq_of_lt hl] at heq
      have hs := List.isChain_iff_getElem.mp hred i.val hl (by rw [heq, bar_fst])
      have hb : w[i.val + 1].2 = !w[i.val].2 := by rw [heq, bar_snd]
      rw [← hs] at hb; cases h2 : w[i.val].2 <;> simp [h2] at hb
    · simpa [show (i.val + 1) % w.length = 0 by rw [show i.val + 1 = w.length by omega]; simp]
        using hbd (w[0]'(Fin.pos i)) w[i.val]
          (by cases w with | nil => exact i.elim0 | cons => simp)
          (by rw [List.getLast?_eq_getElem?]; simp [show i.val = w.length - 1 by omega, Fin.pos i])
  · refine ⟨List.isChain_iff_getElem.mpr fun i hi hfst ↦ ?_, fun a b ha hb ↦ ?_⟩
    · have hne := h ⟨i, by omega⟩; simp only [Nat.mod_eq_of_lt hi] at hne
      rcases hx : w[i] with ⟨_, x₂⟩; rcases hy : w[i + 1] with ⟨_, y₂⟩
      simp only [hx, hy] at hfst hne ⊢; subst hfst; cases x₂ <;> cases y₂ <;> simp_all [bar_mk]
    · cases w with
      | nil => simp at ha
      | cons c l =>
        simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
        rw [List.getLast?_eq_getElem?] at hb
        cases (by simpa using hb : some ((c :: l)[(c :: l).length - 1]'(by simp)) = some b)
        simpa [show ((c :: l).length - 1 + 1) % (c :: l).length = 0 by simp] using
          h ⟨(c :: l).length - 1, by simp⟩

variable {L : ℕ}
/-- Cyclic successor on `Fin L`. -/
def finNext (i : Fin L) : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩

/-- Cyclic predecessor on `Fin L`. -/
def finPrev (i : Fin L) : Fin L := ⟨(i.val + (L - 1)) % L, Nat.mod_lt _ (Fin.pos i)⟩

@[simp, grind =] lemma finNext_val (i : Fin L) : (finNext i).val = (i.val + 1) % L := rfl

@[simp, grind =] lemma finPrev_val (i : Fin L) : (finPrev i).val = (i.val + (L - 1)) % L := rfl

@[simp, grind =] lemma finNext_finPrev (i : Fin L) : finNext (finPrev i) = i := by
  ext; simp only [finNext_val, finPrev_val, Nat.mod_add_mod]
  rw [Nat.add_assoc, Nat.sub_add_cancel (Fin.pos i), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

@[simp, grind =] lemma finPrev_finNext (i : Fin L) : finPrev (finNext i) = i := by
  ext; simp only [finNext_val, finPrev_val, Nat.mod_add_mod]
  rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel (Fin.pos i), Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

lemma finPrev_injective : Function.Injective (finPrev (L := L)) :=
  Function.LeftInverse.injective finNext_finPrev

lemma finNext_injective : Function.Injective (finNext (L := L)) :=
  Function.LeftInverse.injective finPrev_finNext
end WordInvolution

/-! ### Infinite and Bi-Infinite Reduced Words -/
section InfiniteWords
variable {α : Type*}
/-- One-sided infinite reduced word in $W^+$ over $\alpha \times \mathrm{Bool}$. -/
structure InfiniteReducedWord (α : Type*) where
  /-- Sequence of signed generators indexed by $\mathbb{N}$. -/
  toFun : ℕ → α × Bool
  /-- Adjacent letters do not cancel. -/
  reduced : ∀ n : ℕ, toFun (n + 1) ≠ bar (toFun n)

instance : CoeFun (InfiniteReducedWord α) (fun _ ↦ ℕ → α × Bool) := ⟨InfiniteReducedWord.toFun⟩

@[ext] lemma InfiniteReducedWord.ext {u v : InfiniteReducedWord α} (h : ∀ n, u n = v n) : u = v :=
  by cases u; cases v; congr; exact funext h

/-- Prepending a signed letter `e` to an `InfiniteReducedWord α` when `u 0 ≠ bar e`. -/
def consWord (e : α × Bool) (u : InfiniteReducedWord α) (h : u 0 ≠ bar e) :
    InfiniteReducedWord α := ⟨fun | 0 => e | n + 1 => u n, fun | 0 => h | n + 1 => u.reduced n⟩

@[simp, grind =] lemma consWord_zero (e) (u : InfiniteReducedWord α) (h : u 0 ≠ bar e) :
    consWord e u h 0 = e := rfl

@[simp, grind =] lemma consWord_succ (e) (u : InfiniteReducedWord α) (h : u 0 ≠ bar e) (n : ℕ) :
    consWord e u h (n + 1) = u n := rfl

/-- Bi-infinite reduced word in $W$ over $\alpha \times \mathrm{Bool}$. -/
structure BiInfiniteReducedWord (α : Type*) where
  /-- Bi-infinite sequence indexed by $\mathbb{Z}$. -/
  toFun : ℤ → α × Bool
  /-- Adjacent letters do not cancel. -/
  reduced : ∀ n : ℤ, toFun (n + 1) ≠ bar (toFun n)

instance : CoeFun (BiInfiniteReducedWord α) (fun _ ↦ ℤ → α × Bool) := ⟨BiInfiniteReducedWord.toFun⟩

@[ext] lemma BiInfiniteReducedWord.ext {u v : BiInfiniteReducedWord α} (h : ∀ n, u n = v n) :
    u = v := by cases u; cases v; congr; exact funext h

/-- Two-sided shift by an integer offset $p \in \mathbb{Z}$ on `BiInfiniteReducedWord α`. -/
def shiftInt (p : ℤ) : BiInfiniteReducedWord α ≃ BiInfiniteReducedWord α :=
  ⟨fun w ↦ ⟨fun n ↦ w (n + p), fun n ↦ by simpa [add_right_comm] using w.reduced (n + p)⟩,
   fun w ↦ ⟨fun n ↦ w (n - p), fun n ↦ by simpa [sub_eq_add_neg, add_right_comm] using w.reduced _⟩,
   fun w ↦ BiInfiniteReducedWord.ext fun _ ↦ congrArg w (by omega),
   fun w ↦ BiInfiniteReducedWord.ext fun _ ↦ congrArg w (by omega)⟩

@[simp, grind =] lemma shiftInt_apply (p : ℤ) (w : BiInfiniteReducedWord α) (n : ℤ) :
    shiftInt p w n = w (n + p) := rfl

@[simp, grind =] lemma shiftInt_zero (w : BiInfiniteReducedWord α) : shiftInt 0 w = w :=
  BiInfiniteReducedWord.ext fun _ ↦ congrArg w (by omega)

@[simp, grind =] lemma shiftInt_add (p q : ℤ) (w : BiInfiniteReducedWord α) :
    shiftInt p (shiftInt q w) = shiftInt (p + q) w :=
  BiInfiniteReducedWord.ext fun _ ↦ congrArg w (by omega)

@[grind =] lemma shiftInt_neg (p : ℤ) (w : BiInfiniteReducedWord α) :
    shiftInt (-p) (shiftInt p w) = w := by rw [shiftInt_add]; simp

/-- Unit left shift $\sigma((e_i)) = (e_{i+1})$ on `BiInfiniteReducedWord α`. -/
def shift : BiInfiniteReducedWord α ≃ BiInfiniteReducedWord α := shiftInt 1

lemma shift_def : (shift (α := α)) = shiftInt 1 := rfl

@[simp, grind =] lemma shift_apply (w : BiInfiniteReducedWord α) (n : ℤ) : shift w n = w (n + 1) :=
  rfl

/-- Orientation reversal on `BiInfiniteReducedWord α`: $n \mapsto \overline{w(-1 - n)}$. -/
def revBi : BiInfiniteReducedWord α ≃ BiInfiniteReducedWord α :=
  let f (w : BiInfiniteReducedWord α) : BiInfiniteReducedWord α :=
    ⟨fun n ↦ bar (w (-1 - n)), fun n h ↦ w.reduced (-2 - n) <| by
      rw [bar_bar] at h
      simpa [show -2 - n + 1 = -1 - n by omega, show -1 - (n + 1) = -2 - n by omega] using h.symm⟩
  Function.Involutive.toPerm f fun w ↦ BiInfiniteReducedWord.ext fun n ↦ by
    dsimp only [f]; rw [bar_bar, show -1 - (-1 - n) = n by omega]

@[simp, grind =] lemma revBi_apply (w : BiInfiniteReducedWord α) (n : ℤ) :
    revBi w n = bar (w (-1 - n)) := rfl

@[simp, grind =] lemma revBi_revBi (w : BiInfiniteReducedWord α) : revBi (revBi w) = w :=
  revBi.left_inv w

lemma revBi_shiftInt (p : ℤ) (w : BiInfiniteReducedWord α) :
    revBi (shiftInt p w) = shiftInt (-p) (revBi w) :=
  BiInfiniteReducedWord.ext fun _ ↦ congrArg (fun k ↦ bar (w k)) (by omega)

lemma shiftInt_revBi (p : ℤ) (w : BiInfiniteReducedWord α) :
    shiftInt p (revBi w) = revBi (shiftInt (-p) w) := by rw [revBi_shiftInt, neg_neg]

/-- Forward ray $w^+ \in W^+$ of a bi-infinite reduced word at the origin. -/
def posRay (w : BiInfiniteReducedWord α) : InfiniteReducedWord α :=
  ⟨fun n ↦ w (n : ℤ), fun n ↦ by simpa using w.reduced (n : ℤ)⟩

/-- Backward ray $w^- \in W^+$ of a bi-infinite reduced word at the origin. -/
def negRay (w : BiInfiniteReducedWord α) : InfiniteReducedWord α := posRay (revBi w)

@[simp, grind =] lemma posRay_apply (w : BiInfiniteReducedWord α) (n : ℕ) : posRay w n = w n := rfl

@[simp, grind =] lemma negRay_apply (w : BiInfiniteReducedWord α) (n : ℕ) :
    negRay w n = bar (w (-1 - n)) := rfl

@[simp, grind =] lemma posRay_revBi (w : BiInfiniteReducedWord α) : posRay (revBi w) = negRay w :=
  rfl

@[simp, grind =] lemma negRay_revBi (w : BiInfiniteReducedWord α) : negRay (revBi w) = posRay w :=
  by simp [negRay]

lemma negRay_zero_ne_posRay_zero (w : BiInfiniteReducedWord α) : negRay w 0 ≠ posRay w 0 :=
  fun h ↦ w.reduced (-1) (by simpa using h.symm)

/-- Splicing two infinite reduced rays with distinct initial letters into a bi-infinite word. -/
def splice (wNeg wPos : InfiniteReducedWord α) (h : wNeg 0 ≠ wPos 0) : BiInfiniteReducedWord α where
  toFun n := if 0 ≤ n then wPos n.toNat else bar (wNeg (-1 - n).toNat)
  reduced n := by
    by_cases h0 : 0 ≤ n
    · simp only [h0, show (0 : ℤ) ≤ n + 1 by omega, ↓reduceIte]
      rw [show (n + 1).toNat = n.toNat + 1 by omega]; exact wPos.reduced n.toNat
    · by_cases h1 : 0 ≤ n + 1
      · rw [show n = -1 by omega]; simp [h.symm]
      · simp only [h0, h1, ↓reduceIte, bar_bar]
        rw [show (-1 - n).toNat = (-1 - (n + 1)).toNat + 1 by omega]
        exact fun heq ↦ wNeg.reduced _ heq.symm

@[simp, grind =] lemma posRay_splice (wNeg wPos : InfiniteReducedWord α) (h : wNeg 0 ≠ wPos 0) :
    posRay (splice wNeg wPos h) = wPos := InfiniteReducedWord.ext fun _ ↦ by simp [splice]

@[simp, grind =] lemma negRay_splice (wNeg wPos : InfiniteReducedWord α) (h : wNeg 0 ≠ wPos 0) :
    negRay (splice wNeg wPos h) = wNeg := InfiniteReducedWord.ext fun n ↦ by
  simp only [negRay_apply, splice, show ¬ (0 : ℤ) ≤ -1 - (n : ℤ) by omega, ↓reduceIte, bar_bar]
  exact congrArg wNeg (by omega)

@[simp, grind =] lemma splice_negRay_posRay (w : BiInfiniteReducedWord α) :
    splice (negRay w) (posRay w) (negRay_zero_ne_posRay_zero w) = w :=
  BiInfiniteReducedWord.ext fun n ↦ by
    by_cases hn : 0 ≤ n <;> simp only [splice, hn, ↓reduceIte, posRay_apply, negRay_apply,
      bar_bar] <;> exact congrArg w (by omega)

/-- No bi-infinite reduced word is invariant under any reversed shift `i ↦ bar (W (c - i))`. -/
theorem no_rev_shift_eq (W : BiInfiniteReducedWord α) (c : ℤ) :
    ¬ ∀ i : ℤ, bar (W (c - i)) = W i := fun h ↦ by
  rcases Int.emod_two_eq_zero_or_one c with _ | _
  · exact bar_ne_self (W (c / 2)) (by simpa [show c - c / 2 = c / 2 by omega] using h (c / 2))
  · have hk := h ((c - 1) / 2); rw [show c - (c - 1) / 2 = (c - 1) / 2 + 1 by omega] at hk
    exact W.reduced ((c - 1) / 2) (by rw [← hk, bar_bar])

lemma revBi_shiftInt_ne (W : BiInfiniteReducedWord α) (p : ℤ) : revBi (shiftInt p W) ≠ W :=
  fun h ↦ no_rev_shift_eq W (p - 1) fun i ↦ by
    simpa [show -1 - i + p = p - 1 - i by omega] using
      congrArg (fun f : BiInfiniteReducedWord α ↦ f i) h

lemma mod_toNat_lt {L : ℕ} (hL : 0 < L) (n : ℤ) : (n % (L : ℤ)).toNat < L := by
  have hp : (0 : ℤ) < L := by exact_mod_cast hL
  have := Int.emod_nonneg n (ne_of_gt hp); have := Int.emod_lt_of_pos n hp; omega

private lemma emod_add_nat_toNat {L : ℕ} (hL : 0 < L) (n : ℤ) (k : ℕ) :
    ((n + k) % (L : ℤ)).toNat = ((n % (L : ℤ)).toNat + k) % L := by
  have hp : (0 : ℤ) < L := by exact_mod_cast hL
  have h1 := Int.emod_nonneg n (ne_of_gt hp); have := Int.emod_nonneg (n + k) (ne_of_gt hp)
  have : ((((n % (L : ℤ)).toNat + k) % L : ℕ) : ℤ) = (n + k) % (L : ℤ) := by
    rw [Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg h1,
      Int.add_emod, Int.emod_emod, ← Int.add_emod]
  omega

section Periodic
variable (w : List (α × Bool)) (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
/-- Periodic bi-infinite reduced word obtained by repeating a nonempty cyclically reduced word. -/
def periodicBiWord : BiInfiniteReducedWord α where
  toFun n := w[(n % (w.length : ℤ)).toNat]'(mod_toNat_lt (List.length_pos_iff.mpr hne) n)
  reduced n := by
    have hp := List.length_pos_iff.mpr hne
    have h1 : ((n + 1) % (w.length : ℤ)).toNat = ((n % (w.length : ℤ)).toNat + 1) % w.length := by
      simpa using emod_add_nat_toNat hp n 1
    simpa [h1] using (isCyclicallyReduced_iff_forall_fin w).mp hcr ⟨_, mod_toNat_lt hp n⟩

lemma periodicBiWord_apply (n : ℤ) : periodicBiWord w hne hcr n =
    w[(n % (w.length : ℤ)).toNat]'(mod_toNat_lt (List.length_pos_iff.mpr hne) n) := rfl

/-- Forward periodic ray of a nonempty cyclically reduced word. -/
def periodicRay : InfiniteReducedWord α := posRay (periodicBiWord w hne hcr)

/-- Backward periodic ray of a nonempty cyclically reduced word. -/
def periodicBackRay : InfiniteReducedWord α := negRay (periodicBiWord w hne hcr)

@[simp] lemma shiftInt_length_periodicBiWord :
    shiftInt (w.length : ℤ) (periodicBiWord w hne hcr) = periodicBiWord w hne hcr :=
  BiInfiniteReducedWord.ext fun _ ↦ by simp [periodicBiWord_apply]

lemma periodicBiWord_rotate (k : ℕ) :
    periodicBiWord (w.rotate k) (by simpa using hne) (IsCyclicallyReduced.rotate hcr k) =
      shiftInt (k : ℤ) (periodicBiWord w hne hcr) :=
  BiInfiniteReducedWord.ext fun n ↦ by
    simp only [periodicBiWord_apply, shiftInt_apply, List.length_rotate, List.getElem_rotate]
    congr 1; exact (emod_add_nat_toNat (List.length_pos_iff.mpr hne) n k).symm

lemma periodicBiWord_invWord :
    periodicBiWord (invWord w) (by simpa using hne) (isCyclicallyReduced_invWord hcr) =
      revBi (periodicBiWord w hne hcr) :=
  BiInfiniteReducedWord.ext fun n ↦ by
    have hp : (0 : ℤ) < w.length := by exact_mod_cast List.length_pos_iff.mpr hne
    have := Int.emod_nonneg n (ne_of_gt hp); have := Int.emod_lt_of_pos n hp
    simp only [periodicBiWord_apply, revBi_apply, invWord_length]
    rw [getElem_invWord w _ (mod_toNat_lt (List.length_pos_iff.mpr hne) n)]; congr 2
    have hdec : -1 - n =
        (w.length : ℤ) * (-(n / w.length) - 1) + (w.length - 1 - n % w.length) := by
      have := Int.mul_ediv_add_emod n (w.length : ℤ); grind
    have : (-1 - n) % (w.length : ℤ) = w.length - 1 - n % w.length := by
      rw [hdec, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
end Periodic

private lemma shiftInt_mul_eq_self {p : ℤ} {W : BiInfiniteReducedWord α}
    (h : shiftInt p W = W) (k : ℤ) : shiftInt (k * p) W = W := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih => rw [show (↑m + 1) * p = p + ↑m * p by ring, ← shiftInt_add, ih, h]
  | pred m ih =>
    rw [show (-(↑m) - 1) * p = -p + (-(↑m)) * p by ring, ← shiftInt_add, ih]
    simpa using (congrArg (shiftInt (-p)) h).symm

private lemma mk_flatten_replicate (u : List (α × Bool)) (n : ℕ) :
    mk (List.replicate n u).flatten = (mk u) ^ n := by
  induction n with
  | zero => simp [one_eq_mk]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, ← mul_mk, ih, pow_succ']

/-- A nonempty cyclically reduced word represents a non-proper-power element of `FreeGroup α`
iff its periodic bi-infinite word has no nontrivial period strictly less than `w.length`. -/
theorem not_isProperPower_mk_iff_minimal_period {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) : ¬ Group.IsProperPower (mk w) ↔
      ∀ d : ℕ, 0 < d → d < w.length →
        shiftInt (d : ℤ) (periodicBiWord w hne hcr) ≠ periodicBiWord w hne hcr := by
  set W := periodicBiWord w hne hcr
  refine ⟨fun hprim d hd0 hdl hshift ↦ hprim ?_, fun hmin hpow ↦ ?_⟩
  · set g := Nat.gcd d w.length; set q := w.length / g
    have hglt : g < w.length := lt_of_le_of_lt (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d w.length)) hdl
    have hqg : q * g = w.length := Nat.div_mul_cancel (Nat.gcd_dvd_right d w.length)
    have hq2 : 2 ≤ q := by
      by_contra hlt; have := Nat.mul_le_mul_right g (show q ≤ 1 by omega)
      rw [hqg, one_mul] at this; omega
    have hsg : shiftInt (g : ℤ) W = W := by
      rw [Nat.gcd_eq_gcd_ab d w.length, ← shiftInt_add, mul_comm (d : ℤ), mul_comm (w.length : ℤ),
        shiftInt_mul_eq_self (shiftInt_length_periodicBiWord w hne hcr),
        shiftInt_mul_eq_self hshift]
    have hmul (m r : ℕ) (h : m * g + r < w.length) : w[m * g + r]'h = w[r]'(by omega) := by
      have hW := congrArg (fun f : BiInfiniteReducedWord α ↦ f (r : ℤ))
        (shiftInt_mul_eq_self hsg (m : ℤ))
      simp only [shiftInt_apply, W, periodicBiWord_apply] at hW
      have h1 : (((r : ℤ) + m * g) % w.length).toNat = m * g + r := by
        rw [show (r : ℤ) + m * g = ((m * g + r : ℕ) : ℤ) by push_cast; ring,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr h), Int.toNat_natCast]
      have h2 : ((r : ℤ) % w.length).toNat = r := by
        rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (by omega)), Int.toNat_natCast]
      simpa [h1, h2] using hW
    have htake (k : ℕ) (hk : k * g ≤ w.length) :
        w.take (k * g) = (List.replicate k (w.take g)).flatten := by
      induction k with
      | zero => simp
      | succ m ih =>
        have hmg : (m + 1) * g = m * g + g := by ring
        have hseg : (w.drop (m * g)).take g = w.take g := List.ext_getElem (by simp; omega)
          fun r hr _ ↦ by
            simp only [List.length_take, List.length_drop] at hr; simpa using hmul m r (by omega)
        rw [hmg, List.take_add, ih (by omega), hseg, List.replicate_succ', List.flatten_concat]
    refine Group.isProperPower_iff.mpr ⟨mk (w.take g), q, hq2, ?_⟩
    conv_lhs =>
      rw [show w = (List.replicate q (w.take g)).flatten by simpa [hqg] using htake q hqg.le]
    exact mk_flatten_replicate (w.take g) q
  · obtain ⟨y, n, hn, hyn⟩ := Group.isProperPower_iff.mp hpow
    obtain ⟨u, c, hucr, -, hc⟩ := exists_isCyclicallyReduced_conj y
    have hrot := (isConj_mk_iff_isRotated hcr (hucr.flatten_replicate n)).mp
      (isConj_iff.mpr ⟨c, by rw [hyn, mk_flatten_replicate, ← hc, conj_pow]⟩)
    obtain ⟨k, hk⟩ := hrot.symm
    have hlen : w.length = n * u.length := by
      simpa [List.length_flatten, List.map_replicate] using hrot.perm.length_eq
    have : 0 < w.length := List.length_pos_iff.mpr hne
    have hupos : 0 < u.length := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hlen; omega
    have hult : u.length < w.length := by
      rw [hlen]; exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right u.length hn)
    have hrr : ((List.replicate n u).flatten).rotate u.length = (List.replicate n u).flatten := by
      cases n with | zero => omega | succ m =>
        conv_lhs => rw [List.replicate_succ, List.flatten_cons, List.rotate_append_length_eq,
          ← List.flatten_concat, ← List.replicate_succ']
    have hrw : w.rotate u.length = w := by
      rw [← hk, List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, hrr]
    exact hmin u.length hupos hult
      (by simpa [hrw] using (periodicBiWord_rotate w hne hcr u.length).symm)

lemma shiftInt_periodicBiWord_ne_of_not_isProperPower {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w))
    {d : ℕ} (hd0 : 0 < d) (hdl : d < w.length) :
    shiftInt (d : ℤ) (periodicBiWord w hne hcr) ≠ periodicBiWord w hne hcr :=
  (not_isProperPower_mk_iff_minimal_period hne hcr).mp hprim d hd0 hdl
end InfiniteWords

/-! ### Cyclic Half-Edge Orders, Birman–Series Order, and Chord Linking -/
section BirmanSeriesOrder
/-- Cyclic half-edge order for the pair of pants: $a <_A \bar{b} <_A b <_A \bar{a}$. -/
def pantsOrder : Fin 2 × Bool ≃ Fin 4 :=
  ⟨fun | (0, true) => 0 | (1, false) => 1 | (1, true) => 2 | (0, false) => 3,
   fun | 0 => genA | 1 => genBBar | 2 => genB | 3 => genABar,
   fun | (⟨0, _⟩, true) | (⟨0, _⟩, false) | (⟨1, _⟩, true) | (⟨1, _⟩, false) => rfl,
   fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl⟩

/-- Cyclic half-edge order for the once-punctured torus: $a <_A \bar{b} <_A \bar{a} <_A b$. -/
def torusOrder : Fin 2 × Bool ≃ Fin 4 :=
  ⟨fun | (0, true) => 0 | (1, false) => 1 | (0, false) => 2 | (1, true) => 3,
   fun | 0 => genA | 1 => genBBar | 2 => genABar | 3 => genB,
   fun | (⟨0, _⟩, true) | (⟨0, _⟩, false) | (⟨1, _⟩, true) | (⟨1, _⟩, false) => rfl,
   fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl⟩

/-- Cyclic rotation of a half-edge order `ord` by `c : Fin 4`. -/
def rotOrder (c : Fin 4) (ord : Fin 2 × Bool ≃ Fin 4) : Fin 2 × Bool ≃ Fin 4 :=
  ⟨fun x ↦ ord x + c, fun i ↦ ord.symm (i - c), fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Reflection (reversal) of a half-edge order `ord`, sending $i \mapsto 3 - i$. -/
def revOrder (ord : Fin 2 × Bool ≃ Fin 4) : Fin 2 × Bool ≃ Fin 4 :=
  ⟨fun x ↦ (ord x).rev, fun i ↦ ord.symm i.rev, fun _ ↦ by simp, fun _ ↦ by simp⟩

@[simp, grind =] lemma rotOrder_apply (c : Fin 4) (ord : Fin 2 × Bool ≃ Fin 4) (x) :
    rotOrder c ord x = ord x + c := rfl

@[simp, grind =] lemma revOrder_apply (ord : Fin 2 × Bool ≃ Fin 4) (x) :
    revOrder ord x = (ord x).rev := rfl

variable (ord : Fin 2 × Bool ≃ Fin 4)
/-- Shifted cyclic rank in `{0, 1, 2, 3}` of `x` starting from `base` under `ord`. -/
def cyclicRank (base x : Fin 2 × Bool) : ℕ := ((ord x).val + 4 - (ord base).val) % 4

lemma cyclicRank_def (base x) :
    cyclicRank ord base x = ((ord x).val + 4 - (ord base).val) % 4 := rfl

lemma cyclicRank_lt_four (base x) : cyclicRank ord base x < 4 := Nat.mod_lt _ (by decide)

@[simp, grind =] lemma cyclicRank_self (base) : cyclicRank ord base base = 0 := by
  simp only [cyclicRank]; have := (ord base).isLt; omega

@[simp, grind =] lemma cyclicRank_eq_zero_iff (base x) : cyclicRank ord base x = 0 ↔ x = base := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cyclicRank_self ord base⟩
  simp only [cyclicRank] at h; have := (ord x).isLt; have := (ord base).isLt
  exact ord.injective (Fin.ext (by omega))

lemma cyclicRank_injective (base) : Function.Injective (cyclicRank ord base) := fun x y h ↦ by
  simp only [cyclicRank] at h; have := (ord x).isLt; have := (ord y).isLt; have := (ord base).isLt
  exact ord.injective (Fin.ext (by omega))

lemma cyclicRank_pos_of_ne {base x} (h : x ≠ base) : 0 < cyclicRank ord base x :=
  Nat.pos_of_ne_zero (mt (cyclicRank_eq_zero_iff ord base x).mp h)

lemma cyclicRank_rotOrder (c : Fin 4) (base x) :
    cyclicRank (rotOrder c ord) base x = cyclicRank ord base x := by
  simp only [cyclicRank, rotOrder_apply, Fin.val_add]
  have := (ord x).isLt; have := (ord base).isLt; have := c.isLt; omega

lemma cyclicRank_revOrder_of_ne {base x} (h : x ≠ base) :
    cyclicRank (revOrder ord) base x = 4 - cyclicRank ord base x := by
  have : (ord x).val ≠ (ord base).val := fun hv ↦ h (ord.injective (Fin.ext hv))
  simp only [cyclicRank, revOrder_apply, Fin.val_rev]
  have := (ord x).isLt; have := (ord base).isLt; omega

/-- Exact `0`-indexed Birman–Series lexicographic strict order on `InfiniteReducedWord`. -/
def birmanSeriesLt (base : Fin 2 × Bool) (u v : InfiniteReducedWord (Fin 2)) : Prop :=
  ∃ k : ℕ, (∀ i < k, u i = v i) ∧
    cyclicRank ord (if k = 0 then base else bar (u (k - 1))) (u k) <
      cyclicRank ord (if k = 0 then base else bar (u (k - 1))) (v k)

lemma birmanSeriesLt_def (base) (u v : InfiniteReducedWord (Fin 2)) :
    birmanSeriesLt ord base u v ↔ ∃ k : ℕ, (∀ i < k, u i = v i) ∧
      cyclicRank ord (if k = 0 then base else bar (u (k - 1))) (u k) <
        cyclicRank ord (if k = 0 then base else bar (u (k - 1))) (v k) := Iff.rfl

/-- Sharp `0`-indexed two-branch characterization of `SymbolicCoding.birmanSeriesLt`. -/
lemma birmanSeriesLt_iff (base) (u v : InfiniteReducedWord (Fin 2)) :
    birmanSeriesLt ord base u v ↔
      (u 0 ≠ v 0 ∧ cyclicRank ord base (u 0) < cyclicRank ord base (v 0)) ∨
        ∃ k : ℕ, 0 < k ∧ (∀ i < k, u i = v i) ∧
          cyclicRank ord (bar (u (k - 1))) (u k) < cyclicRank ord (bar (u (k - 1))) (v k) := by
  refine ⟨fun ⟨k, heq, hlt⟩ ↦ ?_, ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · exact Or.inl ⟨fun h ↦ by simp [h] at hlt, by simpa using hlt⟩
    · exact Or.inr ⟨k, Nat.pos_of_ne_zero hk, heq, by simpa [hk] using hlt⟩
  · rintro (⟨_, hlt⟩ | ⟨k, hk, heq, hlt⟩)
    · exact ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by simpa using hlt⟩
    · exact ⟨k, heq, by simp [Nat.ne_of_gt hk, hlt]⟩

private lemma anchor_eq {base : Fin 2 × Bool} {u v : InfiniteReducedWord (Fin 2)} {k : ℕ}
    (heq : ∀ i < k, u i = v i) : (if k = 0 then base else bar (u (k - 1))) =
      (if k = 0 then base else bar (v (k - 1))) := by
  split_ifs with hk <;> [rfl; rw [heq (k - 1) (by omega)]]

lemma birmanSeriesLt_irrefl (base) (u : InfiniteReducedWord (Fin 2)) :
    ¬ birmanSeriesLt ord base u u := fun ⟨_, _, h⟩ ↦ lt_irrefl _ h

lemma birmanSeriesLt_asymm {base} {u v : InfiniteReducedWord (Fin 2)}
    (huv : birmanSeriesLt ord base u v) : ¬ birmanSeriesLt ord base v u := by
  rintro ⟨k₂, heq₂, hlt₂⟩; obtain ⟨k₁, heq₁, hlt₁⟩ := huv
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · rw [heq₂ k₁ h] at hlt₁; exact lt_irrefl _ hlt₁
  · rw [anchor_eq heq₁] at hlt₁; exact lt_asymm hlt₁ hlt₂
  · rw [heq₁ k₂ h] at hlt₂; exact lt_irrefl _ hlt₂

lemma birmanSeriesLt_trans {base} {u v w : InfiniteReducedWord (Fin 2)}
    (huv : birmanSeriesLt ord base u v) (hvw : birmanSeriesLt ord base v w) :
    birmanSeriesLt ord base u w := by
  obtain ⟨k₁, heq₁, hlt₁⟩ := huv; obtain ⟨k₂, heq₂, hlt₂⟩ := hvw
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · exact ⟨k₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i (hi.trans h)), by rwa [← heq₂ k₁ h]⟩
  · exact ⟨k₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i hi), by rw [anchor_eq heq₁] at hlt₁ ⊢; omega⟩
  · refine ⟨k₂, fun i hi ↦ (heq₁ i (hi.trans h)).trans (heq₂ i hi), ?_⟩
    rw [anchor_eq (fun i hi ↦ heq₁ i (hi.trans h)), heq₁ k₂ h]; exact hlt₂

lemma birmanSeriesLt_trichotomy (base) (u v : InfiniteReducedWord (Fin 2)) :
    birmanSeriesLt ord base u v ∨ u = v ∨ birmanSeriesLt ord base v u := by
  classical
  by_cases huv : u = v
  · exact Or.inr (Or.inl huv)
  · have hex : ∃ n : ℕ, u n ≠ v n := by
      by_contra h; push Not at h; exact huv (InfiniteReducedWord.ext h)
    set k := Nat.find hex; set b := if k = 0 then base else bar (u (k - 1))
    have heq : ∀ i < k, u i = v i := fun i hi ↦ by by_contra h; exact Nat.find_min hex hi h
    rcases lt_or_gt_of_ne (fun h ↦ Nat.find_spec hex (cyclicRank_injective ord b h)) with h | h
    · exact Or.inl ⟨k, heq, h⟩
    · exact Or.inr (Or.inr ⟨k, fun i hi ↦ (heq i hi).symm, by rwa [← anchor_eq heq]⟩)

lemma birmanSeriesLt_consWord (base e) {x y : InfiniteReducedWord (Fin 2)}
    (hx : x 0 ≠ bar e) (hy : y 0 ≠ bar e) :
    birmanSeriesLt ord base (consWord e x hx) (consWord e y hy) ↔
      birmanSeriesLt ord (bar e) x y := by
  refine ⟨?_, fun ⟨m, heq, hlt⟩ ↦ ⟨m + 1, fun | 0, _ => rfl | j + 1, hi => heq j (by omega),
    by cases m <;> simpa using hlt⟩⟩
  rintro ⟨_ | m, heq, hlt⟩
  · simp at hlt
  · exact ⟨m, fun i hi ↦ by simpa using heq (i + 1) (by omega), by cases m <;> simpa using hlt⟩

private lemma birmanSeriesLt_of_rank_lt (base) {u v : InfiniteReducedWord (Fin 2)}
    (h : cyclicRank ord base (u 0) < cyclicRank ord base (v 0)) : birmanSeriesLt ord base u v :=
  ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by simpa using h⟩

private lemma birmanSeriesLt_of_zero_ne (base) {u v : InfiniteReducedWord (Fin 2)}
    (h0 : u 0 ≠ v 0) :
    birmanSeriesLt ord base u v ↔ cyclicRank ord base (u 0) < cyclicRank ord base (v 0) :=
  ⟨fun h ↦ ((birmanSeriesLt_iff ord base u v).mp h).elim (·.2)
    fun ⟨_, hk, heq, _⟩ ↦ (h0 (heq 0 hk)).elim, birmanSeriesLt_of_rank_lt ord base⟩

private lemma birmanSeriesLt_revOrder_same_zero (base) {u v : InfiniteReducedWord (Fin 2)}
    (h0 : u 0 = v 0) : birmanSeriesLt (revOrder ord) base u v ↔ birmanSeriesLt ord base v u := by
  have dir o (a b : InfiniteReducedWord (Fin 2)) (hab : a 0 = b 0) :
      birmanSeriesLt (revOrder o) base a b → birmanSeriesLt o base b a := by
    rintro ⟨_ | m, heq, hlt⟩
    · simp [hab] at hlt
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hlt
      have hp := heq m (Nat.lt_succ_self m)
      rw [cyclicRank_revOrder_of_ne o (a.reduced m),
        cyclicRank_revOrder_of_ne o (hp ▸ b.reduced m)] at hlt
      have := cyclicRank_lt_four o (bar (a m)) (a (m + 1))
      have := cyclicRank_lt_four o (bar (a m)) (b (m + 1))
      exact ⟨m + 1, fun i hi ↦ (heq i hi).symm, by
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rw [← hp]; omega⟩
  exact ⟨dir ord u v h0, fun h ↦ dir (revOrder ord) v u h0.symm <| by
    simpa [show revOrder (revOrder ord) = ord from Equiv.ext fun _ ↦ by simp [revOrder]] using h⟩

private lemma cyclicTriple_cut_swap {β : Type*} {lt₁ lt₂ : β → β → Prop} {P : β → Prop}
    (h₁ : ∀ a b, lt₁ a b → ¬ lt₁ b a) (h₂ : ∀ a b, lt₂ a b → ¬ lt₂ b a)
    (hs : ∀ a b, (P a ↔ P b) → (lt₂ a b ↔ lt₁ a b))
    (hc : ∀ a b, P a → ¬ P b → lt₁ a b ∧ lt₂ b a) (x y z : β) :
    ((lt₂ x y ∧ lt₂ y z) ∨ (lt₂ y z ∧ lt₂ z x) ∨ (lt₂ z x ∧ lt₂ x y)) ↔
      ((lt₁ x y ∧ lt₁ y z) ∨ (lt₁ y z ∧ lt₁ z x) ∨ (lt₁ z x ∧ lt₁ x y)) := by
  by_cases hx : P x <;> by_cases hy : P y <;> by_cases hz : P z <;> grind

/-- Positively oriented cyclic triple order on `InfiniteReducedWord (Fin 2)` induced by `ord`. -/
def IsCyclicThreeLt (x y z : InfiniteReducedWord (Fin 2)) : Prop :=
  (birmanSeriesLt ord genA x y ∧ birmanSeriesLt ord genA y z) ∨
    (birmanSeriesLt ord genA y z ∧ birmanSeriesLt ord genA z x) ∨
    (birmanSeriesLt ord genA z x ∧ birmanSeriesLt ord genA x y)

lemma isCyclicThreeLt_def (x y z : InfiniteReducedWord (Fin 2)) :
    IsCyclicThreeLt ord x y z ↔ (birmanSeriesLt ord genA x y ∧ birmanSeriesLt ord genA y z) ∨
      (birmanSeriesLt ord genA y z ∧ birmanSeriesLt ord genA z x) ∨
      (birmanSeriesLt ord genA z x ∧ birmanSeriesLt ord genA x y) := Iff.rfl

lemma isCyclicThreeLt_cyclic (x y z : InfiniteReducedWord (Fin 2)) :
    IsCyclicThreeLt ord x y z ↔ IsCyclicThreeLt ord y z x := by simp only [IsCyclicThreeLt]; tauto

lemma isCyclicThreeLt_ne_left {x y z : InfiniteReducedWord (Fin 2)}
    (h : IsCyclicThreeLt ord x y z) : x ≠ y := by
  rintro rfl; have := birmanSeriesLt_irrefl ord genA x
  have := @birmanSeriesLt_asymm ord genA; simp only [IsCyclicThreeLt] at h; grind

/-- Independence of `SymbolicCoding.IsCyclicThreeLt` from the anchor base letter. -/
theorem isCyclicThreeLt_indep_base (base : Fin 2 × Bool) (x y z : InfiniteReducedWord (Fin 2)) :
    IsCyclicThreeLt ord x y z ↔
      (birmanSeriesLt ord base x y ∧ birmanSeriesLt ord base y z) ∨
        (birmanSeriesLt ord base y z ∧ birmanSeriesLt ord base z x) ∨
        (birmanSeriesLt ord base z x ∧ birmanSeriesLt ord base x y) := by
  symm; refine cyclicTriple_cut_swap
    (lt₁ := birmanSeriesLt ord genA) (lt₂ := birmanSeriesLt ord base)
    (P := fun u ↦ cyclicRank ord genA (u 0) < cyclicRank ord genA base)
    (fun _ _ ↦ birmanSeriesLt_asymm ord) (fun _ _ ↦ birmanSeriesLt_asymm ord) ?_ ?_ x y z
  · intro a b hab; by_cases h0 : a 0 = b 0
    · simp only [birmanSeriesLt_iff, h0, ne_eq, not_true_eq_false, false_and, false_or]
    · rw [birmanSeriesLt_of_zero_ne ord base h0, birmanSeriesLt_of_zero_ne ord genA h0]
      have := (ord (a 0)).isLt; have := (ord (b 0)).isLt
      have := (ord genA).isLt; have := (ord base).isLt
      by_cases ha : cyclicRank ord genA (a 0) < cyclicRank ord genA base <;>
        [have hb := hab.mp ha; have hb := mt hab.mpr ha] <;>
        simp only [cyclicRank] at ha hb ⊢ <;> exact ⟨by omega, by omega⟩
  · intro a b ha hb
    refine ⟨birmanSeriesLt_of_rank_lt ord genA (by omega), birmanSeriesLt_of_rank_lt ord base ?_⟩
    simp only [cyclicRank] at ha hb ⊢; have := (ord (a 0)).isLt; have := (ord (b 0)).isLt
    have := (ord genA).isLt; have := (ord base).isLt; omega

/-- Independence of `SymbolicCoding.IsCyclicThreeLt` under cyclic rotation of `ord`. -/
theorem isCyclicThreeLt_indep_rot (c : Fin 4) (x y z : InfiniteReducedWord (Fin 2)) :
    IsCyclicThreeLt (rotOrder c ord) x y z ↔ IsCyclicThreeLt ord x y z := by
  simp only [IsCyclicThreeLt, birmanSeriesLt, cyclicRank_rotOrder]

/-- Reflection of `ord` reverses `SymbolicCoding.IsCyclicThreeLt`. -/
theorem isCyclicThreeLt_revOrder (x y z : InfiniteReducedWord (Fin 2)) :
    IsCyclicThreeLt (revOrder ord) x y z ↔ IsCyclicThreeLt ord z y x := by
  rw [show IsCyclicThreeLt ord z y x ↔
      ((birmanSeriesLt ord genA y x ∧ birmanSeriesLt ord genA z y) ∨
        (birmanSeriesLt ord genA z y ∧ birmanSeriesLt ord genA x z) ∨
        (birmanSeriesLt ord genA x z ∧ birmanSeriesLt ord genA y x)) by
      simp only [IsCyclicThreeLt]; tauto]
  refine cyclicTriple_cut_swap (lt₁ := fun u v ↦ birmanSeriesLt ord genA v u)
    (lt₂ := birmanSeriesLt (revOrder ord) genA) (P := fun u ↦ u 0 ≠ genA)
    (fun _ _ ↦ birmanSeriesLt_asymm ord) (fun _ _ ↦ birmanSeriesLt_asymm (revOrder ord)) ?_ ?_ x y z
  · intro a b hab; by_cases h0 : a 0 = b 0
    · exact birmanSeriesLt_revOrder_same_zero ord genA h0
    · by_cases ha : a 0 ≠ genA
      · rw [birmanSeriesLt_of_zero_ne (revOrder ord) genA h0,
          birmanSeriesLt_of_zero_ne ord genA (Ne.symm h0),
          cyclicRank_revOrder_of_ne ord ha, cyclicRank_revOrder_of_ne ord (hab.mp ha)]
        have := cyclicRank_lt_four ord genA (a 0); have := cyclicRank_lt_four ord genA (b 0); omega
      · push Not at ha; exact (h0 (ha.trans (by grind : b 0 = genA).symm)).elim
  · intro a b ha hb; push Not at hb
    exact ⟨birmanSeriesLt_of_rank_lt ord genA
        (by rw [hb, cyclicRank_self]; exact cyclicRank_pos_of_ne ord ha),
      birmanSeriesLt_of_rank_lt (revOrder ord) genA
        (by rw [hb, cyclicRank_self]; exact cyclicRank_pos_of_ne (revOrder ord) ha)⟩

/-- Prefix equivariance: prepending a common signed letter preserves `IsCyclicThreeLt`. -/
theorem isCyclicThreeLt_consWord (e : Fin 2 × Bool) {x y z : InfiniteReducedWord (Fin 2)}
    (hx : x 0 ≠ bar e) (hy : y 0 ≠ bar e) (hz : z 0 ≠ bar e) :
    IsCyclicThreeLt ord (consWord e x hx) (consWord e y hy) (consWord e z hz) ↔
      IsCyclicThreeLt ord x y z := by
  rw [IsCyclicThreeLt, birmanSeriesLt_consWord, birmanSeriesLt_consWord,
    birmanSeriesLt_consWord, ← isCyclicThreeLt_indep_base ord (bar e)]

/-- Chord linking of two bi-infinite geodesics with respect to the cyclic half-edge order `ord`. -/
def IsChordLinking (u v : BiInfiniteReducedWord (Fin 2)) : Prop :=
  (IsCyclicThreeLt ord (negRay u) (negRay v) (posRay u) ∧
    IsCyclicThreeLt ord (posRay u) (posRay v) (negRay u)) ∨
  (IsCyclicThreeLt ord (negRay u) (posRay v) (posRay u) ∧
    IsCyclicThreeLt ord (posRay u) (negRay v) (negRay u))

lemma isChordLinking_def (u v : BiInfiniteReducedWord (Fin 2)) :
    IsChordLinking ord u v ↔ (IsCyclicThreeLt ord (negRay u) (negRay v) (posRay u) ∧
      IsCyclicThreeLt ord (posRay u) (posRay v) (negRay u)) ∨
      (IsCyclicThreeLt ord (negRay u) (posRay v) (posRay u) ∧
        IsCyclicThreeLt ord (posRay u) (negRay v) (negRay u)) := Iff.rfl

private lemma cyclic_alt_swap {a b c d : InfiniteReducedWord (Fin 2)}
    (h1 : IsCyclicThreeLt ord a c b) (h2 : IsCyclicThreeLt ord b d a) :
    IsCyclicThreeLt ord c b d ∧ IsCyclicThreeLt ord d a c := by
  have := birmanSeriesLt_irrefl ord genA; have {x y} := @birmanSeriesLt_asymm ord genA x y
  have {x y z} := @birmanSeriesLt_trans ord genA x y z
  have := birmanSeriesLt_trichotomy ord genA a b; simp only [IsCyclicThreeLt] at h1 h2 ⊢; grind

/-- Symmetry of `SymbolicCoding.IsChordLinking`. -/
theorem isChordLinking_symm (u v : BiInfiniteReducedWord (Fin 2)) :
    IsChordLinking ord u v ↔ IsChordLinking ord v u := by
  have mp x y (h : IsChordLinking ord x y) : IsChordLinking ord y x :=
    h.elim (fun ⟨h1, h2⟩ ↦ Or.inr (cyclic_alt_swap ord h1 h2))
      (fun ⟨h1, h2⟩ ↦ Or.inl (cyclic_alt_swap ord h1 h2).symm)
  exact ⟨mp u v, mp v u⟩

/-- Irreflexivity of `SymbolicCoding.IsChordLinking`. -/
@[simp] theorem isChordLinking_irrefl (u : BiInfiniteReducedWord (Fin 2)) :
    ¬ IsChordLinking ord u u := by
  rintro (⟨h1, _⟩ | ⟨_, h2⟩)
  · exact isCyclicThreeLt_ne_left ord h1 rfl
  · exact isCyclicThreeLt_ne_left ord ((isCyclicThreeLt_cyclic ord _ _ _).mp h2) rfl

@[simp] lemma isChordLinking_revBi_left (u v : BiInfiniteReducedWord (Fin 2)) :
    IsChordLinking ord (revBi u) v ↔ IsChordLinking ord u v := by
  simp only [IsChordLinking, negRay_revBi, posRay_revBi]; tauto

@[simp] lemma isChordLinking_revBi_right (u v : BiInfiniteReducedWord (Fin 2)) :
    IsChordLinking ord u (revBi v) ↔ IsChordLinking ord u v := by
  simp only [IsChordLinking, negRay_revBi, posRay_revBi]; tauto

/-- Rotation invariance of `SymbolicCoding.IsChordLinking`. -/
theorem isChordLinking_indep_rot (c : Fin 4) (u v : BiInfiniteReducedWord (Fin 2)) :
    IsChordLinking (rotOrder c ord) u v ↔ IsChordLinking ord u v := by
  simp only [IsChordLinking, isCyclicThreeLt_indep_rot]

/-- Reflection (mirror) invariance of `SymbolicCoding.IsChordLinking`. -/
theorem isChordLinking_revOrder (u v : BiInfiniteReducedWord (Fin 2)) :
    IsChordLinking (revOrder ord) u v ↔ IsChordLinking ord u v := by
  simp only [IsChordLinking, isCyclicThreeLt_revOrder]; tauto

private lemma isChordLinking_iff_of_base_lt {base : Fin 2 × Bool}
    {u v : BiInfiniteReducedWord (Fin 2)} (hu0 : posRay u 0 = base) (hv0 : posRay v 0 = base)
    (hnu : negRay u 0 ≠ base) (hnv : negRay v 0 ≠ base) :
    IsChordLinking ord u v ↔
      (birmanSeriesLt ord base (negRay u) (negRay v) ∧
        birmanSeriesLt ord base (posRay u) (posRay v)) ∨
      (birmanSeriesLt ord base (negRay v) (negRay u) ∧
        birmanSeriesLt ord base (posRay v) (posRay u)) := by
  have mk {a b : InfiniteReducedWord (Fin 2)} (ha : a 0 = base) (hb : b 0 ≠ base) :
      birmanSeriesLt ord base a b := birmanSeriesLt_of_rank_lt ord base
    (by rw [ha, cyclicRank_self]; exact cyclicRank_pos_of_ne ord hb)
  have := mk hu0 hnu; have := mk hu0 hnv; have := mk hv0 hnu; have := mk hv0 hnv
  have {x y} := @birmanSeriesLt_asymm ord base x y
  simp only [IsChordLinking, isCyclicThreeLt_indep_base ord base]; grind

/-- Key one-step shift equivariance: if `u 0 = v 0`, shifting both geodesics by `+1` preserves
`SymbolicCoding.IsChordLinking`. -/
theorem isChordLinking_shift_step {u v : BiInfiniteReducedWord (Fin 2)} (h0 : u 0 = v 0) :
    IsChordLinking ord (shift u) (shift v) ↔ IsChordLinking ord u v := by
  set e := u 0; have hv0 : v 0 = e := h0.symm
  rw [isChordLinking_iff_of_base_lt ord (base := e) rfl hv0 (negRay_zero_ne_posRay_zero u)
    (hv0 ▸ negRay_zero_ne_posRay_zero v), ← isChordLinking_revBi_left, ← isChordLinking_revBi_right,
    isChordLinking_iff_of_base_lt ord (base := bar e) (by simp [e]) (by simp [hv0])
      (by simpa [e] using u.reduced 0) (by simpa [hv0] using v.reduced 0)]
  simp only [negRay_revBi, posRay_revBi]
  have hnc (x : BiInfiniteReducedWord (Fin 2)) (hx : x 0 = e) : negRay (shift x) =
      consWord (bar e) (negRay x) (by rw [bar_bar, ← hx]; exact negRay_zero_ne_posRay_zero x) :=
    InfiniteReducedWord.ext fun
      | 0 => by simp [hx]
      | k + 1 => congrArg (fun m ↦ bar (x m)) (by omega)
  have hpc (x : BiInfiniteReducedWord (Fin 2)) (hx : x 0 = e) :
      posRay x = consWord e (posRay (shift x)) (by simpa [hx] using x.reduced 0) :=
    InfiniteReducedWord.ext fun | 0 => hx | _ + 1 => by simp
  rw [hnc u rfl, hnc v hv0, hpc u rfl, hpc v hv0]
  simp only [birmanSeriesLt_consWord, bar_bar]; tauto

/-- Opposite-orientation one-step shift equivariance: if `u 0 = bar (v (-1))`, shifting `u` by
`+1` and `v` by `-1` preserves `SymbolicCoding.IsChordLinking`. -/
theorem isChordLinking_shift_rev_step {u v : BiInfiniteReducedWord (Fin 2)}
    (h0 : u 0 = bar (v (-1))) :
    IsChordLinking ord (shift u) (shiftInt (-1) v) ↔ IsChordLinking ord u v := by
  have h := isChordLinking_shift_step ord (show u 0 = revBi v 0 by simpa [revBi_apply] using h0)
  rwa [show shift (revBi v) = revBi (shiftInt (-1) v) by simpa [shift_def] using shiftInt_revBi 1 v,
    isChordLinking_revBi_right, isChordLinking_revBi_right] at h
end BirmanSeriesOrder

/-! ### Unoriented Curve Classes and Self-Intersection Quotient -/
section UnorientedCurves
/-- Equivalence relation identifying conjugate and inverse elements in a group `G`. -/
def conjOrInvRel (G : Type*) [Group G] (x y : G) : Prop := IsConj x y ∨ IsConj x y⁻¹

private lemma isConj_inv_inv {G : Type*} [Group G] {x y : G} (h : IsConj x y) :
    IsConj x⁻¹ y⁻¹ := by obtain ⟨g, rfl⟩ := isConj_iff.mp h; exact isConj_iff.mpr ⟨g, by group⟩

/-- Setoid on a group `G` identifying conjugate and inverse elements. -/
def conjOrInvSetoid (G : Type*) [Group G] : Setoid G where
  r := conjOrInvRel G
  iseqv := ⟨fun x ↦ Or.inl (.refl x),
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm)
      (fun h ↦ Or.inr (by simpa using (isConj_inv_inv h).symm)),
    fun hxy hyz ↦ by
      rcases hxy with h | h <;> rcases hyz with k | k
      · exact Or.inl (h.trans k)
      · exact Or.inr (h.trans k)
      · exact Or.inr (h.trans (isConj_inv_inv k))
      · exact Or.inl (h.trans (by simpa using isConj_inv_inv k))⟩

/-- Set of unoriented free homotopy classes of closed curves in a group `G`. -/
def UnorientedCurve (G : Type*) [Group G] : Type _ := Quotient (conjOrInvSetoid G)
section GroupCurve
variable {G : Type*} [Group G]
@[simp, grind =] lemma conjOrInvRel_iff (x y : G) :
    conjOrInvRel G x y ↔ IsConj x y ∨ IsConj x y⁻¹ := Iff.rfl

/-- Quotient projection sending $x \in G$ to its unoriented curve class. -/
def mkCurve (x : G) : UnorientedCurve G := Quotient.mk (conjOrInvSetoid G) x

lemma mkCurve_eq_iff (x y : G) : mkCurve x = mkCurve y ↔ IsConj x y ∨ IsConj x y⁻¹ :=
  Quotient.eq (r := conjOrInvSetoid G)

@[simp, grind =] lemma mkCurve_conj (g x : G) : mkCurve (g * x * g⁻¹) = mkCurve x :=
  (mkCurve_eq_iff _ _).mpr (Or.inl (isConj_iff.mpr ⟨g, rfl⟩).symm)

@[simp, grind =] lemma mkCurve_inv (x : G) : mkCurve x⁻¹ = mkCurve x :=
  (mkCurve_eq_iff _ _).mpr (Or.inr (by simpa using IsConj.refl x⁻¹))

/-- An unoriented curve class is **primitive** (non-proper-power) iff `¬ Group.IsProperPower x`. -/
def IsPrimitiveCurve : UnorientedCurve G → Prop :=
  Quotient.lift (fun x : G ↦ ¬ Group.IsProperPower x) fun x y h ↦ propext <| by
    rcases h with h | h
    · obtain ⟨g, rfl⟩ := isConj_iff.mp h; simp
    · obtain ⟨g, hg⟩ := isConj_iff.mp h; have h1 := Group.isProperPower_conj_iff g x
      rw [hg, Group.isProperPower_inv] at h1; exact h1.symm.not

@[simp, grind =] lemma isPrimitiveCurve_mkCurve (x : G) :
    IsPrimitiveCurve (mkCurve x) ↔ ¬ Group.IsProperPower x := Iff.rfl
end GroupCurve
/-- Combinatorial length of an unoriented curve class in `FreeGroup α`. -/
noncomputable def combinatorialLength {α : Type*} : UnorientedCurve (FreeGroup α) → ℕ :=
  Quotient.lift cyclicNorm fun x y h ↦ by
    rcases h with h | h
    · obtain ⟨g, rfl⟩ := isConj_iff.mp h; exact (cyclicNorm_conj g x).symm
    · obtain ⟨g, hg⟩ := isConj_iff.mp h; have := cyclicNorm_conj g x
      rw [hg, cyclicNorm_inv] at this; exact this.symm

@[simp, grind =] lemma combinatorialLength_mkCurve {α : Type*} (x : FreeGroup α) :
    combinatorialLength (mkCurve x) = x.cyclicNorm := rfl

/-- Every primitive unoriented curve class in `FreeGroup α` has positive combinatorial length. -/
theorem combinatorialLength_pos_of_isPrimitiveCurve {α : Type*}
    {γ : UnorientedCurve (FreeGroup α)} (h : IsPrimitiveCurve γ) : 0 < combinatorialLength γ := by
  induction γ using Quotient.inductionOn with
  | _ x => exact cyclicNorm_pos_of_ne_one (Group.ne_one_of_not_isProperPower h)
end UnorientedCurves

section SelfIntersectionQuotient
/-- Type of unordered pairs of distinct indices in `Fin L`. -/
def DistinctPair (L : ℕ) : Type := {p : Sym2 (Fin L) // ¬ p.IsDiag}

instance (L : ℕ) : Finite (DistinctPair L) :=
  inferInstanceAs (Finite {p : Sym2 (Fin L) // ¬ p.IsDiag})

/-- Constructor for an unordered pair of distinct indices in `Fin L`. -/
def mkPair {L : ℕ} {i j : Fin L} (h : i ≠ j) : DistinctPair L :=
  ⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using h⟩

@[simp, grind =] lemma mkPair_val {L : ℕ} {i j : Fin L} (h : i ≠ j) : (mkPair h).val = s(i, j) :=
  rfl

section LiftAPI
variable {α : Type*} (w : List (α × Bool)) (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
/-- The `i`-th cyclic lift of a nonempty cyclically reduced word `w`. -/
def liftWord (i : Fin w.length) : BiInfiniteReducedWord α :=
  shiftInt (i.val : ℤ) (periodicBiWord w hne hcr)

lemma liftWord_zero (i : Fin w.length) : liftWord w hne hcr i 0 = w[i.val] := by
  simp only [liftWord, shiftInt_apply, zero_add, periodicBiWord_apply]; congr 1
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt), Int.toNat_natCast]

lemma shift_liftWord (i : Fin w.length) :
    shift (liftWord w hne hcr i) = liftWord w hne hcr (finNext i) :=
  BiInfiniteReducedWord.ext fun n ↦ by
    simp only [shift_apply, liftWord, shiftInt_apply, periodicBiWord_apply, finNext_val]; congr 1
    have hp := List.length_pos_iff.mpr hne
    rw [show n + 1 + (i.val : ℤ) = (n + i.val) + (1 : ℕ) by omega,
      emod_add_nat_toNat hp, emod_add_nat_toNat hp, emod_add_nat_toNat hp, Nat.mod_add_mod,
      Nat.add_mod_mod, Nat.add_assoc]

lemma shiftInt_neg_one_liftWord (i : Fin w.length) :
    shiftInt (-1) (liftWord w hne hcr i) = liftWord w hne hcr (finPrev i) := by
  simpa [shift_def] using (congrArg (shiftInt (-1)) (shift_liftWord w hne hcr (finPrev i))).symm
end LiftAPI

/-- One-step deck-transformation equivalence generator on unordered pairs of distinct lifts. -/
def pairStep {α : Type*} (w : List (α × Bool)) (p q : DistinctPair w.length) : Prop :=
  (∃ k m : Fin w.length, k ≠ m ∧ w[k.val] = w[m.val] ∧
    p.val = s(k, m) ∧ q.val = s(finNext k, finNext m)) ∨
  (∃ k m : Fin w.length, k ≠ m ∧ w[k.val] = bar (w[m.val]) ∧
    p.val = s(k, finNext m) ∧ q.val = s(finNext k, m))

lemma pairStep_def {α : Type*} (w : List (α × Bool)) (p q : DistinctPair w.length) :
    pairStep w p q ↔ (∃ k m : Fin w.length, k ≠ m ∧ w[k.val] = w[m.val] ∧
      p.val = s(k, m) ∧ q.val = s(finNext k, finNext m)) ∨
      (∃ k m : Fin w.length, k ≠ m ∧ w[k.val] = bar (w[m.val]) ∧
        p.val = s(k, finNext m) ∧ q.val = s(finNext k, m)) := Iff.rfl

/-- Equivalence relation generated by `SymbolicCoding.pairStep` on `DistinctPair w.length`. -/
def pairEquiv {α : Type*} (w : List (α × Bool)) :
    DistinctPair w.length → DistinctPair w.length → Prop := Relation.EqvGen (pairStep w)

/-- Setoid on `DistinctPair w.length` generated by `SymbolicCoding.pairStep`. -/
def pairEquivSetoid {α : Type*} (w : List (α × Bool)) : Setoid (DistinctPair w.length) :=
  ⟨pairEquiv w, Relation.EqvGen.is_equivalence _⟩

section LinkingPairAPI
variable (ord : Fin 2 × Bool ≃ Fin 4) (w : List (Fin 2 × Bool)) (hne : w ≠ [])
  (hcr : IsCyclicallyReduced w)
/-- Chord-linking predicate on unordered pairs of distinct lifts of `w`. -/
def isLinkingPair (p : DistinctPair w.length) : Prop :=
  Sym2.lift ⟨fun i j ↦ IsChordLinking ord (liftWord w hne hcr i) (liftWord w hne hcr j),
    fun _ _ ↦ propext (isChordLinking_symm ord _ _)⟩ p.val

@[simp, grind =] lemma isLinkingPair_mk {i j : Fin w.length} (h : i ≠ j) :
    isLinkingPair ord w hne hcr (mkPair h) ↔
      IsChordLinking ord (liftWord w hne hcr i) (liftWord w hne hcr j) := Iff.rfl

/-- Invariance of `SymbolicCoding.isLinkingPair` under a single `pairStep`. -/
theorem isLinkingPair_of_pairStep {p q : DistinctPair w.length} (hstep : pairStep w p q) :
    isLinkingPair ord w hne hcr p ↔ isLinkingPair ord w hne hcr q := by
  rcases hstep with ⟨k, m, -, hkm, hp, hq⟩ | ⟨k, m, -, hkm, hp, hq⟩
  · simp only [isLinkingPair, hp, hq, Sym2.lift_mk]
    rw [← shift_liftWord w hne hcr k, ← shift_liftWord w hne hcr m]
    exact (isChordLinking_shift_step ord (by rw [liftWord_zero, liftWord_zero]; exact hkm)).symm
  · simp only [isLinkingPair, hp, hq, Sym2.lift_mk]
    have hm1 : liftWord w hne hcr (finNext m) (-1) = w[m.val] := by
      rw [← shift_liftWord w hne hcr m, shift_apply, show (-1 : ℤ) + 1 = 0 by omega, liftWord_zero]
    rw [← shift_liftWord w hne hcr k,
      show liftWord w hne hcr m = shiftInt (-1) (liftWord w hne hcr (finNext m)) by
        rw [shiftInt_neg_one_liftWord, finPrev_finNext]]
    exact (isChordLinking_shift_rev_step ord (by rw [liftWord_zero, hm1]; exact hkm)).symm

/-- Descended chord-linking predicate on `Quotient (pairEquivSetoid w)`. -/
def isLinkingClass : Quotient (pairEquivSetoid w) → Prop :=
  Quotient.lift (isLinkingPair ord w hne hcr) fun _ _ h ↦ by
    induction h with
    | rel _ _ hs => exact propext (isLinkingPair_of_pairStep ord w hne hcr hs)
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

@[simp, grind =] lemma isLinkingClass_mk (p : DistinctPair w.length) :
    isLinkingClass ord w hne hcr (Quotient.mk (pairEquivSetoid w) p) ↔
      isLinkingPair ord w hne hcr p := Iff.rfl
end LinkingPairAPI

section WordSI
variable (ord : Fin 2 × Bool ≃ Fin 4)
/-- Combinatorial self-intersection number of a word `w` with respect to `ord` (defaulting to `0`
on empty or non-cyclically-reduced words). -/
noncomputable def wordSelfIntersection (w : List (Fin 2 × Bool)) : ℕ := by
  classical exact if h : w ≠ [] ∧ IsCyclicallyReduced w then
    Nat.card {c : Quotient (pairEquivSetoid w) // isLinkingClass ord w h.1 h.2 c} else 0

lemma wordSelfIntersection_eq {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) : wordSelfIntersection ord w =
      Nat.card {c : Quotient (pairEquivSetoid w) // isLinkingClass ord w hne hcr c} := by
  classical dsimp only [wordSelfIntersection]; split_ifs with h <;> [rfl; exact (h ⟨hne, hcr⟩).elim]

lemma wordSelfIntersection_nil : wordSelfIntersection ord [] = 0 := by
  classical simp [wordSelfIntersection]

private def mapDistinctPair {L₁ L₂ : ℕ} (e : Fin L₁ ≃ Fin L₂) :
    DistinctPair L₁ ≃ DistinctPair L₂ :=
  let m {A B} (f : Fin A ≃ Fin B) (p : DistinctPair A) : DistinctPair B :=
    ⟨Sym2.map f p.val, by rcases p with ⟨s, hs⟩; induction s using Sym2.ind with
      | _ i j => simpa [Sym2.mk_isDiag_iff, f.injective.eq_iff] using hs⟩
  ⟨m e, m e.symm, fun _ ↦ Subtype.ext (by simp [m, Sym2.map_map]),
    fun _ ↦ Subtype.ext (by simp [m, Sym2.map_map])⟩

private lemma mapDistinctPair_val {L₁ L₂ : ℕ} (e : Fin L₁ ≃ Fin L₂) (p : DistinctPair L₁) :
    (mapDistinctPair e p).val = Sym2.map e p.val := rfl

private lemma mapDistinctPair_eqv_congr {u v : List (Fin 2 × Bool)}
    (hu : u ≠ []) (hucr : IsCyclicallyReduced u) (hv : v ≠ []) (hvcr : IsCyclicallyReduced v)
    (e : Fin u.length ≃ Fin v.length)
    (hfwd : ∀ p q, pairStep u p q → pairEquiv v (mapDistinctPair e p) (mapDistinctPair e q))
    (hbwd : ∀ p q, pairStep v p q →
      pairEquiv u (mapDistinctPair e.symm p) (mapDistinctPair e.symm q))
    (hlink : ∀ i j : Fin u.length,
      IsChordLinking ord (liftWord u hu hucr i) (liftWord u hu hucr j) ↔
        IsChordLinking ord (liftWord v hv hvcr (e i)) (liftWord v hv hvcr (e j))) :
    wordSelfIntersection ord u = wordSelfIntersection ord v := by
  rw [wordSelfIntersection_eq ord hu hucr, wordSelfIntersection_eq ord hv hvcr]
  have lift {a b : List (Fin 2 × Bool)} (g : DistinctPair a.length → DistinctPair b.length)
      (hs : ∀ p q, pairStep a p q → pairEquiv b (g p) (g q)) {p q} (h : pairEquiv a p q) :
      pairEquiv b (g p) (g q) := by
    induction h with
    | rel _ _ h' => exact hs _ _ h' | refl _ => exact .refl _ | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ i1 i2 => exact .trans _ _ _ i1 i2
  have hrel (p q) : pairEquiv u p q ↔ pairEquiv v (mapDistinctPair e p) (mapDistinctPair e q) :=
    ⟨lift _ hfwd, fun h ↦ by
      have hi (x) : mapDistinctPair e.symm (mapDistinctPair e x) = x :=
        Subtype.ext (by rw [mapDistinctPair_val, mapDistinctPair_val, Sym2.map_map]; simp)
      simpa [hi] using lift _ hbwd h⟩
  refine Nat.card_congr (Equiv.subtypeEquiv (Quotient.congr (mapDistinctPair e) hrel) fun c ↦ ?_)
  induction c using Quotient.inductionOn with
  | _ p => rcases p with ⟨s, hs⟩; induction s using Sym2.ind with | _ i j => exact hlink i j

/-- Invariance of `SymbolicCoding.wordSelfIntersection` under cyclic rotation. -/
theorem wordSelfIntersection_rotate (w : List (Fin 2 × Bool)) (r : ℕ) :
    wordSelfIntersection ord (w.rotate r) = wordSelfIntersection ord w := by
  by_cases h : w ≠ [] ∧ IsCyclicallyReduced w
  · rcases h with ⟨hne, hcr⟩
    have hner : w.rotate r ≠ [] := by simpa using hne
    have hcrr := IsCyclicallyReduced.rotate hcr r
    have hpos := List.length_pos_iff.mpr hne; have : NeZero w.length := ⟨Nat.ne_of_gt hpos⟩
    let rv : Fin w.length := ⟨r % w.length, Nat.mod_lt r hpos⟩
    let e : Fin (w.rotate r).length ≃ Fin w.length :=
      (finCongr (List.length_rotate w r)).trans (Equiv.addRight rv)
    have hev i : (e i).val = (i.val + r) % w.length := by simp [e, rv, Fin.val_add]
    have hen i : e (finNext i) = finNext (e i) := by
      ext; simp only [hev, finNext_val, List.length_rotate, Nat.mod_add_mod]
      rw [show i.val + 1 + r = i.val + r + 1 by omega]
    have heg (i : Fin (w.rotate r).length) : (w.rotate r)[i.val] = w[(e i).val] := by
      simp only [List.getElem_rotate]; congr 1; exact (hev i).symm
    have hstep {u v : List (Fin 2 × Bool)} (g : Fin u.length ≃ Fin v.length)
        (hgn : ∀ i, g (finNext i) = finNext (g i)) (hgg : ∀ i, u[i.val] = v[(g i).val])
        p q (hs : pairStep u p q) : pairEquiv v (mapDistinctPair g p) (mapDistinctPair g q) :=
      .rel _ _ <| by
        rcases hs with ⟨k, m, hkm, hv, hp, hq⟩ | ⟨k, m, hkm, hv, hp, hq⟩
        · exact Or.inl ⟨g k, g m, fun h ↦ hkm (g.injective h), by rwa [← hgg k, ← hgg m],
            by rw [mapDistinctPair_val, hp, Sym2.map_mk],
            by rw [mapDistinctPair_val, hq, Sym2.map_mk, hgn, hgn]⟩
        · exact Or.inr ⟨g k, g m, fun h ↦ hkm (g.injective h), by rwa [← hgg k, ← hgg m],
            by rw [mapDistinctPair_val, hp, Sym2.map_mk, hgn],
            by rw [mapDistinctPair_val, hq, Sym2.map_mk, hgn]⟩
    refine mapDistinctPair_eqv_congr ord hner hcrr hne hcr e (hstep e hen heg)
      (hstep e.symm (fun _ ↦ e.injective (by simp [hen]))
        (fun j ↦ by simpa using (heg (e.symm j)).symm)) fun i j ↦ ?_
    have hlift (x : Fin (w.rotate r).length) :
        liftWord (w.rotate r) hner hcrr x = liftWord w hne hcr (e x) := by
      rw [liftWord, periodicBiWord_rotate w hne hcr r, shiftInt_add]
      refine BiInfiniteReducedWord.ext fun n ↦ ?_
      simp only [liftWord, shiftInt_apply, periodicBiWord_apply, hev]; congr 1
      rw [show n + ((x.val : ℤ) + r) = n + ((x.val + r : ℕ) : ℤ) by simp [Nat.cast_add],
        emod_add_nat_toNat hpos, emod_add_nat_toNat hpos, Nat.add_mod_mod]
    rw [hlift i, hlift j]
  · have h' : ¬ (w.rotate r ≠ [] ∧ IsCyclicallyReduced (w.rotate r)) := by simpa using h
    classical simp only [wordSelfIntersection, h, h', ↓reduceDIte]

lemma wordSelfIntersection_of_isRotated {u v : List (Fin 2 × Bool)} (h : u.IsRotated v) :
    wordSelfIntersection ord u = wordSelfIntersection ord v := by
  obtain ⟨r, rfl⟩ := h; exact (wordSelfIntersection_rotate ord u r).symm

/-- Invariance of `SymbolicCoding.wordSelfIntersection` under word inversion `invWord`. -/
theorem wordSelfIntersection_invWord (w : List (Fin 2 × Bool)) :
    wordSelfIntersection ord (invWord w) = wordSelfIntersection ord w := by
  by_cases h : w ≠ [] ∧ IsCyclicallyReduced w
  · rcases h with ⟨hne, hcr⟩
    have hnei : invWord w ≠ [] := by simpa using hne
    have hcri := isCyclicallyReduced_invWord hcr
    have hpos := List.length_pos_iff.mpr hne; have : NeZero w.length := ⟨Nat.ne_of_gt hpos⟩
    let c : Fin w.length := ⟨1 % w.length, Nat.mod_lt 1 hpos⟩
    have hnc (x : Fin w.length) : finNext x = x + c := by ext; simp [finNext_val, c, Fin.val_add]
    have hpc (x : Fin w.length) : finPrev x = x - c :=
      Function.LeftInverse.injective finPrev_finNext (by rw [finNext_finPrev, hnc, sub_add_cancel])
    let e : Fin (invWord w).length ≃ Fin w.length :=
      (finCongr (invWord_length w)).trans (Equiv.neg (Fin w.length))
    have hev i : (e i).val = (w.length - i.val) % w.length := by simp [e, Fin.val_neg']
    have hen i : e (finNext i) = finPrev (e i) := by
      change -(finCongr (invWord_length w) (finNext i)) =
        finPrev (-(finCongr (invWord_length w) i))
      rw [show finCongr (invWord_length w) (finNext i) = finNext (finCongr (invWord_length w) i) by
        ext; simp [finNext_val, invWord_length], hnc, hpc, neg_add, sub_eq_add_neg]
    have hep i : e (finPrev i) = finNext (e i) := by
      simpa using (congrArg finNext (hen (finPrev i))).symm
    have heg (i : Fin (invWord w).length) : (invWord w)[i.val] = bar w[(finPrev (e i)).val] := by
      have hi : i.val < w.length := by simpa [invWord_length] using i.isLt
      rw [getElem_invWord w i.val hi]; congr 2; simp only [finPrev_val, hev]
      rcases eq_or_ne i.val 0 with h0 | h0
      · simp [h0, Nat.mod_eq_of_lt (by omega : w.length - 1 < w.length)]
      · rw [Nat.mod_eq_of_lt (by omega : w.length - i.val < w.length),
          show w.length - i.val + (w.length - 1) = w.length + (w.length - 1 - i.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hrev {u v : List (Fin 2 × Bool)} (g : Fin u.length ≃ Fin v.length)
        (hgn : ∀ i, g (finNext i) = finPrev (g i))
        (hgg : ∀ i, u[i.val] = bar v[(finPrev (g i)).val])
        p q (hs : pairStep u p q) : pairEquiv v (mapDistinctPair g p) (mapDistinctPair g q) :=
      .symm _ _ <| .rel _ _ <| by
        rcases hs with ⟨k, m, hkm, hv, hp, hq⟩ | ⟨k, m, hkm, hv, hp, hq⟩
        · refine Or.inl ⟨finPrev (g k), finPrev (g m),
            fun h ↦ hkm (g.injective (finPrev_injective h)), ?_,
            by rw [mapDistinctPair_val, hq, Sym2.map_mk, hgn, hgn],
            by rw [mapDistinctPair_val, hp, Sym2.map_mk, finNext_finPrev, finNext_finPrev]⟩
          rw [hgg k, hgg m] at hv; simpa using congrArg bar hv
        · refine Or.inr ⟨finPrev (g k), finPrev (g m),
            fun h ↦ hkm (g.injective (finPrev_injective h)), ?_,
            by rw [mapDistinctPair_val, hq, Sym2.map_mk, hgn, finNext_finPrev],
            by rw [mapDistinctPair_val, hp, Sym2.map_mk, hgn, finNext_finPrev]⟩
          rw [hgg k, hgg m, bar_bar] at hv; simpa [bar_bar] using congrArg bar hv
    have hsg (j : Fin w.length) : w[j.val] = bar (invWord w)[(finPrev (e.symm j)).val] := by
      rw [heg (finPrev (e.symm j)), bar_bar]
      congr 1; exact (congrArg Fin.val (by rw [hep, e.apply_symm_apply, finPrev_finNext])).symm
    refine mapDistinctPair_eqv_congr ord hnei hcri hne hcr e (hrev e hen heg)
      (hrev e.symm (fun _ ↦ e.injective (by simp [hep])) hsg) fun i j ↦ ?_
    have hlift (x : Fin (invWord w).length) :
        liftWord (invWord w) hnei hcri x = revBi (liftWord w hne hcr (e x)) := by
      have hx : x.val < w.length := by simpa [invWord_length] using x.isLt
      rw [liftWord, periodicBiWord_invWord w hne hcr, shiftInt_revBi]
      refine congrArg revBi (BiInfiniteReducedWord.ext fun n ↦ ?_)
      simp only [liftWord, shiftInt_apply, periodicBiWord_apply, hev]; congr 1
      rcases eq_or_ne x.val 0 with h0 | h0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : w.length - x.val < w.length),
          show ((w.length - x.val : ℕ) : ℤ) = (w.length : ℤ) - x.val by omega,
          show n + ((w.length : ℤ) - x.val) = n + -(x.val : ℤ) + w.length by ring,
          Int.add_emod_right]
    rw [hlift i, hlift j, isChordLinking_revBi_left, isChordLinking_revBi_right]
  · have h' : ¬ (invWord w ≠ [] ∧ IsCyclicallyReduced (invWord w)) := by simpa using h
    classical simp only [wordSelfIntersection, h, h', ↓reduceDIte]

private lemma wordSelfIntersection_congr_ord {o₁ o₂ : Fin 2 × Bool ≃ Fin 4}
    (hord : ∀ u v, IsChordLinking o₁ u v ↔ IsChordLinking o₂ u v) (w : List (Fin 2 × Bool)) :
    wordSelfIntersection o₁ w = wordSelfIntersection o₂ w := by
  by_cases h : w ≠ [] ∧ IsCyclicallyReduced w
  · rw [wordSelfIntersection_eq _ h.1 h.2, wordSelfIntersection_eq _ h.1 h.2]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun d ↦ ?_)
    induction d using Quotient.inductionOn with
    | _ p => rcases p with ⟨s, hs⟩; induction s using Sym2.ind with | _ i j => exact hord _ _
  · classical simp only [wordSelfIntersection, h, ↓reduceDIte]

/-- Rotation invariance of `SymbolicCoding.wordSelfIntersection`. -/
theorem wordSelfIntersection_rotOrder (c : Fin 4) (w : List (Fin 2 × Bool)) :
    wordSelfIntersection (rotOrder c ord) w = wordSelfIntersection ord w :=
  wordSelfIntersection_congr_ord (isChordLinking_indep_rot ord c) w

/-- Reflection invariance of `SymbolicCoding.wordSelfIntersection`. -/
theorem wordSelfIntersection_revOrder (w : List (Fin 2 × Bool)) :
    wordSelfIntersection (revOrder ord) w = wordSelfIntersection ord w :=
  wordSelfIntersection_congr_ord (isChordLinking_revOrder ord) w

private lemma isConj_reduce (x : FreeGroup (Fin 2)) :
    IsConj (mk (reduceCyclically x.toWord)) x := by
  have := (isConj_mk_reduceCyclically x.toWord).symm; rwa [mk_toWord] at this

/-- Well-defined combinatorial self-intersection number on unoriented curve classes in
`FreeGroup (Fin 2)` with respect to the cyclic half-edge order `ord`. -/
noncomputable def curveSelfIntersection : UnorientedCurve (FreeGroup (Fin 2)) → ℕ :=
  Quotient.lift (fun x : FreeGroup (Fin 2) ↦ wordSelfIntersection ord (reduceCyclically x.toWord))
    fun x y h ↦ by
      have hcx := reduceCyclically.isCyclicallyReduced (isReduced_toWord (x := x))
      have hcy := reduceCyclically.isCyclicallyReduced (isReduced_toWord (x := y))
      rcases h with h | h
      · exact wordSelfIntersection_of_isRotated ord (isConj_iff_isRotated_reduceCyclically.mp h)
      · have hrot := (isConj_mk_iff_isRotated hcx (isCyclicallyReduced_invWord hcy)).mp
          (((isConj_reduce x).trans h).trans
            (by rw [mk_invWord]; exact (isConj_inv_inv (isConj_reduce y)).symm))
        rw [wordSelfIntersection_of_isRotated ord hrot, wordSelfIntersection_invWord]

/-- Evaluation of `SymbolicCoding.curveSelfIntersection` on a cyclically reduced word. -/
theorem curveSelfIntersection_mk_of_isCyclicallyReduced {w : List (Fin 2 × Bool)}
    (hcr : IsCyclicallyReduced w) :
    curveSelfIntersection ord (mkCurve (mk w)) = wordSelfIntersection ord w := by
  change wordSelfIntersection ord (reduceCyclically (mk w).toWord) = _
  exact wordSelfIntersection_of_isRotated ord ((isConj_mk_iff_isRotated
    (reduceCyclically.isCyclicallyReduced (isReduced_toWord (x := mk w))) hcr).mp
    (isConj_reduce (mk w)))

@[simp] lemma curveSelfIntersection_one :
    curveSelfIntersection ord (mkCurve (1 : FreeGroup (Fin 2))) = 0 := by
  rw [one_eq_mk, curveSelfIntersection_mk_of_isCyclicallyReduced ord .nil, wordSelfIntersection_nil]
end WordSI
end SelfIntersectionQuotient

/-! ### Non-Vacuity and Geometric Witnesses -/
section Witnesses
/-- Generator `a = FreeGroup.of 0` is primitive, has length `1`, and self-intersection `0`. -/
theorem isPrimitiveCurve_genA (ord : Fin 2 × Bool ≃ Fin 4) :
    IsPrimitiveCurve (mkCurve (of (0 : Fin 2))) ∧
      combinatorialLength (mkCurve (of (0 : Fin 2))) = 1 ∧
      curveSelfIntersection ord (mkCurve (of (0 : Fin 2))) = 0 := by
  refine ⟨?_, cyclicNorm_of (0 : Fin 2), ?_⟩
  · rw [isPrimitiveCurve_mkCurve]; intro hpow
    obtain ⟨y, n, hn, hy⟩ := Group.isProperPower_iff.mp hpow
    have hnorm := congrArg cyclicNorm hy; rw [cyclicNorm_of, cyclicNorm_pow] at hnorm
    rcases eq_or_ne y.cyclicNorm 0 with h0 | hpos
    · rw [h0, mul_zero] at hnorm; omega
    · have := Nat.mul_le_mul hn (Nat.pos_of_ne_zero hpos); omega
  · rw [show of (0 : Fin 2) = mk [genA] from rfl,
      curveSelfIntersection_mk_of_isCyclicallyReduced ord .singleton,
      wordSelfIntersection_eq ord (List.cons_ne_nil _ _) .singleton]
    have : IsEmpty {c : Quotient (pairEquivSetoid [genA]) //
        isLinkingClass ord [genA] (List.cons_ne_nil _ _) .singleton c} := ⟨fun ⟨c, _⟩ ↦ by
      induction c using Quotient.inductionOn with
      | _ p => rcases p with ⟨s, hs⟩; induction s using Sym2.ind with
        | _ i j => exact hs (by
            have : i.val < 1 := i.isLt; have : j.val < 1 := j.isLt
            simp [Fin.ext (by omega : i.val = j.val)])⟩
    exact Nat.card_of_isEmpty

/-- The square `a * a` is not a primitive unoriented curve class. -/
theorem not_isPrimitiveCurve_genA_sq :
    ¬ IsPrimitiveCurve (mkCurve (of (0 : Fin 2) * of (0 : Fin 2))) := by
  rw [isPrimitiveCurve_mkCurve, not_not, ← sq]; exact Group.isProperPower_pow _ le_rfl

/-- Positive witness for `IsChordLinking`: `[genA]` and `[genB]` link under `torusOrder`. -/
theorem isChordLinking_torusOrder_genA_genB :
    IsChordLinking torusOrder (periodicBiWord [genA] (List.cons_ne_nil _ _) .singleton)
      (periodicBiWord [genB] (List.cons_ne_nil _ _) .singleton) :=
  Or.inr ⟨Or.inr (Or.inr ⟨birmanSeriesLt_of_rank_lt torusOrder genA (by decide),
    birmanSeriesLt_of_rank_lt torusOrder genA (by decide)⟩),
    Or.inl ⟨birmanSeriesLt_of_rank_lt torusOrder genA (by decide),
    birmanSeriesLt_of_rank_lt torusOrder genA (by decide)⟩⟩

/-- Negative witness for `IsChordLinking`: `[genA]` and `[genB]` do not link under `pantsOrder`. -/
theorem not_isChordLinking_pantsOrder_genA_genB :
    ¬ IsChordLinking pantsOrder (periodicBiWord [genA] (List.cons_ne_nil _ _) .singleton)
      (periodicBiWord [genB] (List.cons_ne_nil _ _) .singleton) := by
  set u := periodicBiWord [genA] (List.cons_ne_nil _ _) .singleton
  set v := periodicBiWord [genB] (List.cons_ne_nil _ _) .singleton
  have := birmanSeriesLt_of_rank_lt pantsOrder genA (u := posRay u) (v := negRay v) (by decide)
  have := birmanSeriesLt_of_rank_lt pantsOrder genA (u := negRay v) (v := posRay v) (by decide)
  have := birmanSeriesLt_of_rank_lt pantsOrder genA (u := posRay v) (v := negRay u) (by decide)
  have {x y} := @birmanSeriesLt_asymm pantsOrder genA x y
  have {x y z} := @birmanSeriesLt_trans pantsOrder genA x y z
  simp only [IsChordLinking, IsCyclicThreeLt]; grind

/-- Positive and negative witnesses for `SymbolicCoding.IsCyclicThreeLt`. -/
theorem exists_isCyclicThreeLt_and_not :
    (∃ x y z : InfiniteReducedWord (Fin 2), IsCyclicThreeLt torusOrder x y z) ∧
      ∃ x y z : InfiniteReducedWord (Fin 2), ¬ IsCyclicThreeLt torusOrder x y z := by
  set a := periodicRay [genA] (List.cons_ne_nil _ _) .singleton
  set b := periodicBackRay [genB] (List.cons_ne_nil _ _) .singleton
  set c := periodicBackRay [genA] (List.cons_ne_nil _ _) .singleton
  have hab := birmanSeriesLt_of_rank_lt torusOrder genA (u := a) (v := b) (by decide)
  have hbc := birmanSeriesLt_of_rank_lt torusOrder genA (u := b) (v := c) (by decide)
  have {x y} := @birmanSeriesLt_asymm torusOrder genA x y
  exact ⟨⟨a, b, c, Or.inl ⟨hab, hbc⟩⟩, ⟨c, b, a, by simp only [IsCyclicThreeLt]; grind⟩⟩
end Witnesses
end SymbolicCoding
