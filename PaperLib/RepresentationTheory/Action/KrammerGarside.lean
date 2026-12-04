/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Braid.GarsideTwist
public import PaperLib.RepresentationTheory.Braid.LawrenceKrammer.Representation

import CslibFrontier.Tactic.FinIndex
import PaperLib.RepresentationTheory.Braid.LawrenceKrammer.Specialization
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Trace, Determinant, and Garside Twists of the Lawrence–Krammer–Bigelow Representation

This module establishes unconditionally under standard Lean axioms the block upper-triangular
trace and determinant formulas for the elementary Lawrence–Krammer–Bigelow (LKB) operators and
computes the exact action of the Garside positive half-twist `halfTwist n` (`t * q ^ n` times
strand-pair reversal) and central full twist `fullTwist n` (scalar `t ^ 2 * q ^ (2 * n)`) on the
LKB module over arbitrary commutative rings.

## Main results

Inside `PaperLib.BraidGroup`:

* `trace_krammerMatrix`: `(krammerMatrix q t i).trace = t * q ^ 2 + (n - 2) * (1 - q) +
  Nat.choose (n - 2) 2`.
* `det_krammerMatrix`, `det_krammerRep_zpow`, `det_krammerRep_units`, `det_krammerRep`:
  `(krammerMatrix q t i).det = t * q ^ 2 * (-q) ^ (n - 2)` and
  `det (krammerRep n q t b) = (t * q ^ 2 * (-q) ^ (n - 2)) ^ e(b)` for `2 ≤ n` (with
  `ℤ`-exponent form valid for all `n : ℕ`).
* `krammerModuleRep_halfTwist_single`, `krammerRep_halfTwist_mulVec_single`,
  `col_krammerRep_halfTwist`: `halfTwist n` sends each basis vector `v_{j, k}` to
  `(t * q ^ n) • v_{n - 1 - k, n - 1 - j}`.
* `coe_krammerRep_fullTwist`, `krammerModuleRep_fullTwist_apply`,
  `krammerRep_three_rat_fullTwist_ne_one`: `fullTwist n` acts by the scalar
  `t ^ 2 * q ^ (2 * n)`, together with a `[Nontrivial]` witness over `ℚ`.

## References

* S. J. Bigelow, *Braid groups are linear*, J. Amer. Math. Soc. **14** (2001), 471–486.
* J. S. Birman, *Braids, Links, and Mapping Class Groups*, Annals of Mathematics Studies **82**,
  Princeton University Press (1974), Chapters 1–3, ISBN 0-691-08149-2.
* F. A. Garside, *The braid group and other groups*, Quart. J. Math. Oxford Ser. (2) **20**
  (1969), 235–254.
* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Graduate Texts in Mathematics **155**,
  Springer-Verlag, New York, Chapter X, Section X.6, doi:10.1007/978-1-4612-0783-2,
  ISBN 0-387-94370-6, MR1321145.
* D. Krammer, *Braid groups are linear*, Ann. of Math. (2) **155** (2002), 131–182.

## Tags

braid group, Lawrence-Krammer-Bigelow representation, Garside twist, trace, determinant
-/

public section

open Matrix BraidGroup TauCeti TauCeti.BraidGroup

namespace PaperLib.BraidGroup

/-! ### 1. Block Upper-Triangular Trace and Determinant -/

section TraceAndDet

variable {R : Type*} [CommRing R] {n : ℕ}

private def hitOneEmbed (i : Fin (n - 1)) (c : Fin (n - 2)) (b : Bool) : StrandPair n :=
  have hc := c.isLt; have hi := i.isLt
  if hlt : (c : ℕ) < (i : ℕ) then
    if b then
      StrandPair.mk' ⟨c, by omega⟩ (strandSucc i) (by fin_index [val_strandSucc])
    else
      StrandPair.mk' ⟨c, by omega⟩ (strand i) (by fin_index [val_strand])
  else
    if b then
      StrandPair.mk' (strandSucc i) ⟨(c : ℕ) + 2, by omega⟩ (by fin_index [val_strandSucc])
    else
      StrandPair.mk' (strand i) ⟨(c : ℕ) + 2, by omega⟩ (by fin_index [val_strand])

private def hitZeroMap (i : Fin (n - 1)) (x : Fin (n - 2)) : Fin n :=
  have hx := x.isLt; have hi := i.isLt
  if (x : ℕ) < (i : ℕ) then ⟨x, by omega⟩ else ⟨(x : ℕ) + 2, by omega⟩

private theorem val_hitZeroMap (i : Fin (n - 1)) (x : Fin (n - 2)) :
    (hitZeroMap i x : ℕ) = if (x : ℕ) < (i : ℕ) then (x : ℕ) else (x : ℕ) + 2 := by
  simp only [hitZeroMap]; split_ifs <;> rfl

private theorem hitZeroMap_strictMono (i : Fin (n - 1)) : StrictMono (hitZeroMap i) :=
  fun _ _ _ ↦ by fin_index [val_hitZeroMap]

private def hitZeroEmbed (i : Fin (n - 1)) (p : StrandPair (n - 2)) : StrandPair n :=
  StrandPair.mk' (hitZeroMap i p.1.1) (hitZeroMap i p.1.2) (hitZeroMap_strictMono i p.2)

private def blockIndexFwd (i : Fin (n - 1)) :
    Unit ⊕ ((Bool × Fin (n - 2)) ⊕ StrandPair (n - 2)) → StrandPair n
  | Sum.inl () => adjPair i
  | Sum.inr (Sum.inl bc) => hitOneEmbed i bc.2 bc.1
  | Sum.inr (Sum.inr p) => hitZeroEmbed i p

private def blockIndexInv (i : Fin (n - 1)) (p : StrandPair n) :
    Unit ⊕ ((Bool × Fin (n - 2)) ⊕ StrandPair (n - 2)) :=
  have hi := i.isLt; have hj := p.val.fst.isLt; have hk := p.val.snd.isLt
  have hjk : (p.val.fst : ℕ) < p.val.snd := p.property
  if hji : p.val.fst < strand i then
    have hj_lt_i : (p.val.fst : ℕ) < i := by fin_index [val_strand]
    have hj' : (p.val.fst : ℕ) < n - 2 := by omega
    if hki : p.val.snd < strand i then
      Sum.inr (Sum.inr (StrandPair.mk' ⟨p.val.fst, hj'⟩
        ⟨p.val.snd, by fin_index [val_strand]⟩ hjk))
    else if hkeq0 : p.val.snd = strand i then Sum.inr (Sum.inl (false, ⟨p.val.fst, hj'⟩))
    else if hkeq1 : p.val.snd = strandSucc i then Sum.inr (Sum.inl (true, ⟨p.val.fst, hj'⟩))
    else
      have hk_gt : (i : ℕ) + 1 < p.val.snd := by fin_index [val_strand, val_strandSucc]
      Sum.inr (Sum.inr (StrandPair.mk' ⟨p.val.fst, hj'⟩ ⟨(p.val.snd : ℕ) - 2, by omega⟩
        (by fin_index)))
  else if hjeq : p.val.fst = strand i then
    if hkeq : p.val.snd = strandSucc i then Sum.inl ()
    else
      have hk_gt : (i : ℕ) + 1 < p.val.snd := by fin_index [val_strand, val_strandSucc]
      Sum.inr (Sum.inl (false, ⟨(p.val.snd : ℕ) - 2, by omega⟩))
  else if hjeq' : p.val.fst = strandSucc i then
    have hk_gt : (i : ℕ) + 1 < p.val.snd := by fin_index [val_strandSucc]
    Sum.inr (Sum.inl (true, ⟨(p.val.snd : ℕ) - 2, by omega⟩))
  else
    have hj_gt : (i : ℕ) + 1 < p.val.fst := by fin_index [val_strand, val_strandSucc]
    Sum.inr (Sum.inr (StrandPair.mk' ⟨(p.val.fst : ℕ) - 2, by omega⟩
      ⟨(p.val.snd : ℕ) - 2, by omega⟩ (by fin_index)))

private theorem val_hitOneEmbed_fst (i : Fin (n - 1)) (c : Fin (n - 2)) (b : Bool) :
    ((hitOneEmbed i c b).1.1 : ℕ) =
      if (c : ℕ) < i then (c : ℕ) else if b then (i : ℕ) + 1 else i := by
  simp only [hitOneEmbed]; split_ifs <;> simp

private theorem val_hitOneEmbed_snd (i : Fin (n - 1)) (c : Fin (n - 2)) (b : Bool) :
    ((hitOneEmbed i c b).1.2 : ℕ) =
      if (c : ℕ) < i then (if b then (i : ℕ) + 1 else i) else (c : ℕ) + 2 := by
  simp only [hitOneEmbed]; split_ifs <;> simp

private theorem blockIndexInv_left_inv (i : Fin (n - 1))
    (x : Unit ⊕ ((Bool × Fin (n - 2)) ⊕ StrandPair (n - 2))) :
    blockIndexInv i (blockIndexFwd i x) = x := by
  rcases x with ⟨⟩ | (⟨b, c⟩ | ⟨⟨u, v⟩, huv⟩)
  · simp [blockIndexFwd, blockIndexInv]
  · cases b <;> by_cases hlt : (c : ℕ) < i
    · rw [blockIndexFwd, blockIndexInv,
        dite_eq_left (by fin_index [val_hitOneEmbed_fst, val_strand]),
        dite_eq_right (by fin_index [val_hitOneEmbed_snd, val_strand]),
        dite_eq_left (by fin_index [val_hitOneEmbed_snd, val_strand])]
      exact congrArg Sum.inr (congrArg Sum.inl (Prod.ext rfl (by fin_index [val_hitOneEmbed_fst])))
    · rw [blockIndexFwd, blockIndexInv,
        dite_eq_right (by fin_index [val_hitOneEmbed_fst, val_strand]),
        dite_eq_left (by fin_index [val_hitOneEmbed_fst, val_strand]),
        dite_eq_right (by fin_index [val_hitOneEmbed_snd, val_strandSucc])]
      exact congrArg Sum.inr (congrArg Sum.inl (Prod.ext rfl (by fin_index [val_hitOneEmbed_snd])))
    · rw [blockIndexFwd, blockIndexInv,
        dite_eq_left (by fin_index [val_hitOneEmbed_fst, val_strand]),
        dite_eq_right (by fin_index [val_hitOneEmbed_snd, val_strand]),
        dite_eq_right (by fin_index [val_hitOneEmbed_snd, val_strand]),
        dite_eq_left (by fin_index [val_hitOneEmbed_snd, val_strandSucc])]
      exact congrArg Sum.inr (congrArg Sum.inl (Prod.ext rfl (by fin_index [val_hitOneEmbed_fst])))
    · rw [blockIndexFwd, blockIndexInv,
        dite_eq_right (by fin_index [val_hitOneEmbed_fst, val_strand]),
        dite_eq_right (by fin_index [val_hitOneEmbed_fst, val_strand]),
        dite_eq_left (by fin_index [val_hitOneEmbed_fst, val_strandSucc])]
      exact congrArg Sum.inr (congrArg Sum.inl (Prod.ext rfl (by fin_index [val_hitOneEmbed_snd])))
  · by_cases hu_lt : (u : ℕ) < i
    · have h1 : (hitZeroEmbed i ⟨(u, v), huv⟩).val.fst < strand i := by
        fin_index [hitZeroEmbed, StrandPair.mk'_fst, val_hitZeroMap, val_strand]
      by_cases hv_lt : (v : ℕ) < i
      · rw [blockIndexFwd, blockIndexInv, dite_eq_left h1,
          dite_eq_left
            (by fin_index [hitZeroEmbed, StrandPair.mk'_snd, val_hitZeroMap, val_strand])]
        exact congrArg Sum.inr (congrArg Sum.inr (StrandPair.ext
          (by fin_index [hitZeroEmbed, StrandPair.mk'_fst, val_hitZeroMap])
          (by fin_index [hitZeroEmbed, StrandPair.mk'_snd, val_hitZeroMap])))
      · rw [blockIndexFwd, blockIndexInv, dite_eq_left h1,
          dite_eq_right
            (by fin_index [hitZeroEmbed, StrandPair.mk'_snd, val_hitZeroMap, val_strand]),
          dite_eq_right
            (by fin_index [hitZeroEmbed, StrandPair.mk'_snd, val_hitZeroMap, val_strand]),
          dite_eq_right
            (by fin_index [hitZeroEmbed, StrandPair.mk'_snd, val_hitZeroMap, val_strandSucc])]
        exact congrArg Sum.inr (congrArg Sum.inr (StrandPair.ext
          (by fin_index [hitZeroEmbed, StrandPair.mk'_fst, val_hitZeroMap])
          (by fin_index [hitZeroEmbed, StrandPair.mk'_snd, val_hitZeroMap])))
    · rw [blockIndexFwd, blockIndexInv,
        dite_eq_right (by fin_index [hitZeroEmbed, StrandPair.mk'_fst, val_hitZeroMap, val_strand]),
        dite_eq_right (by fin_index [hitZeroEmbed, StrandPair.mk'_fst, val_hitZeroMap, val_strand]),
        dite_eq_right
          (by fin_index [hitZeroEmbed, StrandPair.mk'_fst, val_hitZeroMap, val_strandSucc])]
      exact congrArg Sum.inr (congrArg Sum.inr (StrandPair.ext
        (by fin_index [hitZeroEmbed, StrandPair.mk'_fst, val_hitZeroMap])
        (by fin_index [hitZeroEmbed, StrandPair.mk'_snd, val_hitZeroMap])))

private theorem blockIndexFwd_right_inv (i : Fin (n - 1)) (p : StrandPair n) :
    blockIndexFwd i (blockIndexInv i p) = p := by
  rcases p with ⟨⟨j, k⟩, hjk⟩
  change blockIndexFwd i (blockIndexInv i (StrandPair.mk' j k hjk)) = StrandPair.mk' j k hjk
  by_cases hji : (StrandPair.mk' j k hjk).val.fst < strand i
  · by_cases hki : (StrandPair.mk' j k hjk).val.snd < strand i
    · rw [blockIndexInv, dite_eq_left hji, dite_eq_left hki, blockIndexFwd, hitZeroEmbed]
      exact StrandPair.ext
        (by fin_index [StrandPair.mk'_fst, val_hitZeroMap, val_strand])
        (by fin_index [StrandPair.mk'_snd, val_hitZeroMap, val_strand])
    · by_cases hkeq0 : (StrandPair.mk' j k hjk).val.snd = strand i
      · rw [blockIndexInv, dite_eq_left hji, dite_eq_right hki, dite_eq_left hkeq0, blockIndexFwd]
        exact StrandPair.ext
          (by fin_index [StrandPair.mk'_fst, val_hitOneEmbed_fst, val_strand])
          (by fin_index [StrandPair.mk'_fst, StrandPair.mk'_snd, val_hitOneEmbed_snd, val_strand])
      · by_cases hkeq1 : (StrandPair.mk' j k hjk).val.snd = strandSucc i
        · rw [blockIndexInv, dite_eq_left hji, dite_eq_right hki, dite_eq_right hkeq0,
            dite_eq_left hkeq1, blockIndexFwd]
          exact StrandPair.ext
            (by fin_index [StrandPair.mk'_fst, val_hitOneEmbed_fst, val_strand])
            (by fin_index [StrandPair.mk'_fst, StrandPair.mk'_snd, val_hitOneEmbed_snd, val_strand,
              val_strandSucc])
        · rw [blockIndexInv, dite_eq_left hji, dite_eq_right hki, dite_eq_right hkeq0,
            dite_eq_right hkeq1, blockIndexFwd, hitZeroEmbed]
          exact StrandPair.ext
            (by fin_index [StrandPair.mk'_fst, val_hitZeroMap, val_strand])
            (by fin_index [StrandPair.mk'_snd, val_hitZeroMap, val_strand, val_strandSucc])
  · by_cases hjeq : (StrandPair.mk' j k hjk).val.fst = strand i
    · by_cases hkeq : (StrandPair.mk' j k hjk).val.snd = strandSucc i
      · rw [blockIndexInv, dite_eq_right hji, dite_eq_left hjeq, dite_eq_left hkeq, blockIndexFwd]
        exact StrandPair.ext (by fin_index [adjPair_fst, StrandPair.mk'_fst])
          (by fin_index [adjPair_snd, StrandPair.mk'_snd])
      · rw [blockIndexInv, dite_eq_right hji, dite_eq_left hjeq, dite_eq_right hkeq, blockIndexFwd]
        exact StrandPair.ext
          (by fin_index [StrandPair.mk'_fst, StrandPair.mk'_snd, val_hitOneEmbed_fst, val_strand,
            val_strandSucc])
          (by fin_index [StrandPair.mk'_fst, StrandPair.mk'_snd, val_hitOneEmbed_snd, val_strand,
            val_strandSucc])
    · by_cases hjeq' : (StrandPair.mk' j k hjk).val.fst = strandSucc i
      · rw [blockIndexInv, dite_eq_right hji, dite_eq_right hjeq, dite_eq_left hjeq', blockIndexFwd]
        exact StrandPair.ext
          (by fin_index [StrandPair.mk'_fst, StrandPair.mk'_snd, val_hitOneEmbed_fst,
            val_strandSucc])
          (by fin_index [StrandPair.mk'_fst, StrandPair.mk'_snd, val_hitOneEmbed_snd,
            val_strandSucc])
      · rw [blockIndexInv, dite_eq_right hji, dite_eq_right hjeq, dite_eq_right hjeq',
          blockIndexFwd, hitZeroEmbed]
        exact StrandPair.ext
          (by fin_index [StrandPair.mk'_fst, val_hitZeroMap, val_strand, val_strandSucc])
          (by fin_index [StrandPair.mk'_fst, StrandPair.mk'_snd, val_hitZeroMap, val_strand,
            val_strandSucc])

private def blockIndexEquiv (i : Fin (n - 1)) :
    (Unit ⊕ ((Bool × Fin (n - 2)) ⊕ StrandPair (n - 2))) ≃ StrandPair n where
  toFun := blockIndexFwd i
  invFun := blockIndexInv i
  left_inv := blockIndexInv_left_inv i
  right_inv := blockIndexFwd_right_inv i

private def twoPlaneBlock (q : R) (i : Fin (n - 1)) (c : Fin (n - 2)) :
    Matrix Bool Bool R :=
  if (c : ℕ) < (i : ℕ) then
    Matrix.of fun r s ↦ match r, s with
      | false, false => 1 - q | false, true => 1 | true, false => q | true, true => 0
  else
    Matrix.of fun r s ↦ match r, s with
      | false, false => 0 | false, true => q | true, false => 1 | true, true => 1 - q

private theorem trace_twoPlaneBlock (q : R) (i : Fin (n - 1)) (c : Fin (n - 2)) :
    (twoPlaneBlock q i c).trace = 1 - q := by
  simp only [twoPlaneBlock, Matrix.trace, Fintype.sum_bool, Matrix.diag_apply]
  split_ifs <;> simp

private theorem det_twoPlaneBlock (q : R) (i : Fin (n - 1)) (c : Fin (n - 2)) :
    (twoPlaneBlock q i c).det = -q := by
  let e : Bool ≃ Fin 2 := ⟨fun b ↦ if b then 1 else 0, fun x ↦ x = 1,
    fun b ↦ by cases b <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
  rw [← Matrix.det_reindex_self e (twoPlaneBlock q i c)]
  simp only [twoPlaneBlock]
  split_ifs <;> simp [Matrix.det_fin_two, e]

private theorem hitOneEmbed_ne_adjPair (i : Fin (n - 1)) (c : Fin (n - 2)) (b : Bool) :
    hitOneEmbed i c b ≠ adjPair i := fun h ↦ by
  have := (blockIndexEquiv i).injective (a₁ := Sum.inr (Sum.inl (b, c))) (a₂ := Sum.inl ()) h
  nomatch this

private theorem hitZeroEmbed_ne_adjPair (i : Fin (n - 1)) (p : StrandPair (n - 2)) :
    hitZeroEmbed i p ≠ adjPair i := fun h ↦ by
  have := (blockIndexEquiv i).injective (a₁ := Sum.inr (Sum.inr p)) (a₂ := Sum.inl ()) h
  nomatch this

private theorem hitOneEmbed_ne_hitZeroEmbed (i : Fin (n - 1)) (c : Fin (n - 2)) (b : Bool)
    (p : StrandPair (n - 2)) : hitOneEmbed i c b ≠ hitZeroEmbed i p := fun h ↦ by
  have := Sum.inr.inj ((blockIndexEquiv i).injective
    (a₁ := Sum.inr (Sum.inl (b, c))) (a₂ := Sum.inr (Sum.inr p)) h)
  nomatch this

private theorem hitOneEmbed_inj (i : Fin (n - 1)) {c₁ c₂ : Fin (n - 2)} {b₁ b₂ : Bool} :
    hitOneEmbed i c₁ b₁ = hitOneEmbed i c₂ b₂ ↔ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, hc⟩ ↦ by rw [hb, hc]⟩
  have := Sum.inl.inj (Sum.inr.inj ((blockIndexEquiv i).injective
    (a₁ := Sum.inr (Sum.inl (b₁, c₁))) (a₂ := Sum.inr (Sum.inl (b₂, c₂))) h))
  exact Prod.mk.inj this

private theorem krammerMatrix_hitZero_col (q t : R) (i : Fin (n - 1)) (p : StrandPair (n - 2))
    (r : StrandPair n) (hr : r ≠ adjPair i) :
    krammerMatrix q t i r (hitZeroEmbed i p) = if r = hitZeroEmbed i p then 1 else 0 := by
  rw [krammerMatrix_apply]
  by_cases hk : (hitZeroEmbed i p).val.snd < strand i
  · rw [krammerVec_of_disjoint q t i (Or.inl hk), Pi.single_apply, eq_comm]
  · by_cases hj : strandSucc i < (hitZeroEmbed i p).val.fst
    · rw [krammerVec_of_disjoint q t i (Or.inr hj), Pi.single_apply, eq_comm]
    · have hstr : (hitZeroEmbed i p).val.fst < strand i ∧
          strandSucc i < (hitZeroEmbed i p).val.snd := by
        have hp := p.property
        fin_index [hitZeroEmbed, StrandPair.mk'_fst, StrandPair.mk'_snd, val_hitZeroMap,
          val_strand, val_strandSucc]
      rw [krammerVec_of_straddle q t i hstr.left hstr.right, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_of_ne hr, smul_zero, add_zero, Pi.single_apply, eq_comm]

private theorem krammerVec_hitOneEmbed (q t : R) (i : Fin (n - 1)) (c : Fin (n - 2))
    (b : Bool) :
    krammerVec q t i (hitOneEmbed i c b) =
      (∑ b' : Bool, twoPlaneBlock q i c b' b • Pi.single (hitOneEmbed i c b') 1) +
        if ((c : ℕ) < (i : ℕ) ↔ b) then (t * q * (q - 1)) • Pi.single (adjPair i) 1 else 0 := by
  have hc := c.isLt; have hi := i.isLt
  rw [Fintype.sum_bool]
  by_cases hlt : (c : ℕ) < (i : ℕ)
  · have hc_lt : (⟨c, by omega⟩ : Fin n) < strand i := by fin_index [val_strand]
    have hemb0 : hitOneEmbed i c false = StrandPair.mk' ⟨c, by omega⟩ (strand i) hc_lt := by
      simp [hitOneEmbed, hlt]
    have hemb1 : hitOneEmbed i c true =
        StrandPair.mk' ⟨c, by omega⟩ (strandSucc i) (hc_lt.trans (strand_lt_strandSucc i)) := by
      simp [hitOneEmbed, hlt]
    cases b
    · rw [hemb0, krammerVec_mk'_lt_eq_strand q t i hc_lt rfl, ← hemb0, ← hemb1]
      simp [twoPlaneBlock, hlt, add_comm]
    · rw [hemb1, krammerVec_mk'_lt_eq_strandSucc q t i _ hc_lt rfl, ← hemb0]
      simp [twoPlaneBlock, hlt]
  · have hk_gt : strandSucc i < (⟨(c : ℕ) + 2, by omega⟩ : Fin n) := by fin_index [val_strandSucc]
    have hemb0 : hitOneEmbed i c false =
        StrandPair.mk' (strand i) ⟨(c : ℕ) + 2, by omega⟩
          ((strand_lt_strandSucc i).trans hk_gt) := by simp [hitOneEmbed, hlt]
    have hemb1 : hitOneEmbed i c true =
        StrandPair.mk' (strandSucc i) ⟨(c : ℕ) + 2, by omega⟩ hk_gt := by simp [hitOneEmbed, hlt]
    cases b
    · rw [hemb0, krammerVec_mk'_eq_strand_lt q t i _ rfl hk_gt, ← hemb1]
      simp [twoPlaneBlock, hlt]
    · rw [hemb1, krammerVec_mk'_eq_strandSucc_lt q t i hk_gt rfl, ← hemb0, ← hemb1]
      simp [twoPlaneBlock, hlt, add_comm]

private theorem krammerMatrix_hitOne_apply (q t : R) (i : Fin (n - 1))
    (b₁ b₂ : Bool) (c₁ c₂ : Fin (n - 2)) :
    krammerMatrix q t i (hitOneEmbed i c₁ b₁) (hitOneEmbed i c₂ b₂) =
      Matrix.blockDiagonal (twoPlaneBlock q i) (b₁, c₁) (b₂, c₂) := by
  have hadj_ne : hitOneEmbed i c₁ b₁ ≠ adjPair i := hitOneEmbed_ne_adjPair i c₁ b₁
  have hadj0 :
      (if ((c₂ : ℕ) < (i : ℕ) ↔ b₂) then
          (t * q * (q - 1)) • Pi.single (adjPair i) (1 : R)
        else 0) (hitOneEmbed i c₁ b₁) = 0 := by
    split_ifs <;> simp [Pi.single_eq_of_ne hadj_ne]
  rw [krammerMatrix_apply, krammerVec_hitOneEmbed, Pi.add_apply, Finset.sum_apply, hadj0,
    add_zero]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, hitOneEmbed_inj, Fintype.sum_bool]
  by_cases hc : c₁ = c₂
  · subst hc; rw [Matrix.blockDiagonal_apply_eq]
    cases b₁ <;> simp
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ hc]
    simp [hc]

private theorem krammerMatrix_hitOne_hitZero_zero (q t : R) (i : Fin (n - 1))
    (b : Bool) (c : Fin (n - 2)) (p : StrandPair (n - 2)) :
    krammerMatrix q t i (hitZeroEmbed i p) (hitOneEmbed i c b) = 0 := by
  have hadj : hitZeroEmbed i p ≠ adjPair i := hitZeroEmbed_ne_adjPair i p
  have hne : ∀ b' : Bool, hitZeroEmbed i p ≠ hitOneEmbed i c b' :=
    fun b' ↦ (hitOneEmbed_ne_hitZeroEmbed i c b' p).symm
  rw [krammerMatrix_apply, krammerVec_hitOneEmbed, Pi.add_apply, Finset.sum_apply,
    apply_ite (fun f : StrandPair n → R ↦ f (hitZeroEmbed i p))]
  simp [Pi.single_eq_of_ne (hne _), Pi.single_eq_of_ne hadj]

private theorem submatrix_krammerMatrix_blockIndexEquiv (q t : R) (i : Fin (n - 1)) :
    (krammerMatrix q t i).submatrix (blockIndexEquiv i) (blockIndexEquiv i) =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦ t * q ^ 2)
        (Matrix.of fun (_ : Unit) x ↦
          krammerMatrix q t i (adjPair i) (blockIndexEquiv i (Sum.inr x)))
        0
        (Matrix.fromBlocks (Matrix.blockDiagonal (twoPlaneBlock q i)) 0 0 1) := by
  ext r s
  rcases r with ⟨⟩ | (⟨b₁, c₁⟩ | p₁) <;> rcases s with ⟨⟩ | (⟨b₂, c₂⟩ | p₂)
  · simp [blockIndexEquiv, blockIndexFwd, krammerMatrix_apply]
  · rfl
  · rfl
  · simp [blockIndexEquiv, blockIndexFwd, krammerMatrix_apply,
      Pi.single_eq_of_ne (hitOneEmbed_ne_adjPair i c₁ b₁)]
  · exact krammerMatrix_hitOne_apply q t i b₁ b₂ c₁ c₂
  · simpa [blockIndexEquiv, blockIndexFwd, hitOneEmbed_ne_hitZeroEmbed i c₁ b₁ p₂] using
      krammerMatrix_hitZero_col q t i p₂ (hitOneEmbed i c₁ b₁) (hitOneEmbed_ne_adjPair i c₁ b₁)
  · simp [blockIndexEquiv, blockIndexFwd, krammerMatrix_apply,
      Pi.single_eq_of_ne (hitZeroEmbed_ne_adjPair i p₁)]
  · exact krammerMatrix_hitOne_hitZero_zero q t i b₂ c₂ p₁
  · have hinj : hitZeroEmbed i p₁ = hitZeroEmbed i p₂ ↔ p₁ = p₂ :=
      ⟨fun h ↦ Sum.inr.inj (Sum.inr.inj ((blockIndexEquiv i).injective
        (a₁ := Sum.inr (Sum.inr p₁)) (a₂ := Sum.inr (Sum.inr p₂)) h)), congrArg _⟩
    simpa [blockIndexEquiv, blockIndexFwd, Matrix.one_apply, hinj] using
      krammerMatrix_hitZero_col q t i p₂ (hitZeroEmbed i p₁) (hitZeroEmbed_ne_adjPair i p₁)

/-- Trace of the elementary Lawrence–Krammer–Bigelow matrix `krammerMatrix q t i`:
`t * q ^ 2 + (n - 2) * (1 - q) + Nat.choose (n - 2) 2`. -/
@[simp, grind =]
theorem trace_krammerMatrix (q t : R) (i : Fin (n - 1)) :
    (krammerMatrix q t i).trace =
      t * q ^ 2 + ((n - 2 : ℕ) : R) * (1 - q) + (Nat.choose (n - 2) 2 : R) := by
  have htr : (krammerMatrix q t i).trace =
      ((krammerMatrix q t i).submatrix (blockIndexEquiv i) (blockIndexEquiv i)).trace :=
    (Equiv.sum_comp (blockIndexEquiv i) fun p ↦ krammerMatrix q t i p p).symm
  rw [htr, submatrix_krammerMatrix_blockIndexEquiv]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
  have hbd : (∑ x : Bool × Fin (n - 2),
      Matrix.blockDiagonal (twoPlaneBlock q i) x x) = ((n - 2 : ℕ) : R) * (1 - q) := by
    change (Matrix.blockDiagonal (twoPlaneBlock q i)).trace = _
    rw [Matrix.trace_blockDiagonal]
    simp only [trace_twoPlaneBlock, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hbd]
  simp only [Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, card_strandPair, nsmul_eq_mul,
    mul_one]
  ring

/-- Determinant of the elementary Lawrence–Krammer–Bigelow matrix `krammerMatrix q t i`:
`t * q ^ 2 * (-q) ^ (n - 2)`. -/
@[simp, grind =]
theorem det_krammerMatrix (q t : R) (i : Fin (n - 1)) :
    (krammerMatrix q t i).det = t * q ^ 2 * (-q) ^ (n - 2) := by
  rw [← Matrix.det_reindex_self (blockIndexEquiv i).symm (krammerMatrix q t i)]
  change ((krammerMatrix q t i).submatrix (blockIndexEquiv i) (blockIndexEquiv i)).det = _
  rw [submatrix_krammerMatrix_blockIndexEquiv, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_blockDiagonal]
  simp [Matrix.det_unique, det_twoPlaneBlock]

/-- Unconditional unit-valued determinant of `krammerRep n q t b` for every `n : ℕ` (avoiding `ℕ`
subtraction clamping via `(-q) ^ ((n : ℤ) - 2)` in `Rˣ`). -/
theorem det_krammerRep_zpow (n : ℕ) (q t : Rˣ) (b : BraidGroup n) :
    Matrix.GeneralLinearGroup.det (krammerRep n q t b) =
      (t * q ^ 2 * (-q) ^ ((n : ℤ) - 2)) ^
        Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b) := by
  have key : (Matrix.GeneralLinearGroup.det (n := StrandPair n) (R := R)).comp
        (krammerRep n q t) =
      (zpowersHom Rˣ (t * q ^ 2 * (-q) ^ ((n : ℤ) - 2))).comp
        (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))) :=
    TauCeti.BraidGroup.hom_ext fun i ↦ Units.ext <| by
      have hi : 2 ≤ n := by have := i.isLt; omega
      have hexp : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := (Int.ofNat_sub hi).symm
      simp [det_krammerMatrix, hexp]
  exact DFunLike.congr_fun key b

/-- Unit-valued determinant of `krammerRep n q t b` (`2 ≤ n`):
`(t * q ^ 2 * (-q) ^ (n - 2)) ^ e(b)`. -/
theorem det_krammerRep_units (hn : 2 ≤ n) (q t : Rˣ) (b : BraidGroup n) :
    Matrix.GeneralLinearGroup.det (krammerRep n q t b) =
      (t * q ^ 2 * (-q) ^ (n - 2)) ^
        Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b) := by
  rw [det_krammerRep_zpow, show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) from (Int.ofNat_sub hn).symm,
    zpow_natCast]

/-- Ring-valued determinant of `(krammerRep n q t b : Matrix _ _ R)` (`2 ≤ n`). -/
theorem det_krammerRep (hn : 2 ≤ n) (q t : Rˣ) (b : BraidGroup n) :
    (krammerRep n q t b : Matrix (StrandPair n) (StrandPair n) R).det =
      (((t * q ^ 2 * (-q) ^ (n - 2) : Rˣ) ^
        Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b) : Rˣ) : R) :=
  congrArg Units.val (det_krammerRep_units hn q t b)

end TraceAndDet

/-! ### 2. Garside Half-Twist Involution and Central Full Twist -/

section GarsideTwists

variable {R : Type*} [CommRing R]

private theorem ascSweep_eq_sigmaNat_mul :
    ∀ (n len i : ℕ), ascSweep n i (len + 1) = sigmaNat n i * ascSweep n (i + 1) len
  | _, 0, _ => by simp
  | n, len + 1, i => by
    rw [ascSweep_succ, ascSweep_eq_sigmaNat_mul n len i, mul_assoc,
      show i + (len + 1) = (i + 1) + len by omega, ← ascSweep_succ]

private theorem descSweep_eq_mul_sigmaNat :
    ∀ (n len i : ℕ), descSweep n i (len + 1) = descSweep n (i + 1) len * sigmaNat n i
  | _, 0, _ => by simp
  | n, len + 1, i => by
    rw [descSweep_succ, descSweep_eq_mul_sigmaNat n len i, ← mul_assoc,
      show i + (len + 1) = (i + 1) + len by omega, ← descSweep_succ]

private theorem partialHalfTwist_succ_eq_ascSweep_mul :
    ∀ (n k : ℕ), partialHalfTwist n (k + 1) = ascSweep n 0 k * partialHalfTwist n k
  | _, 0 => by simp
  | n, k + 1 => by
    have hcomm : ∀ {j d : ℕ}, d ≤ j →
        sigmaNat n j * partialHalfTwist n d = partialHalfTwist n d * sigmaNat n j := by
      intro j d hd
      induction d with
      | zero => simp
      | succ d ihd =>
        have hcd : ∀ l ≤ d,
            sigmaNat n j * descSweep n 0 l = descSweep n 0 l * sigmaNat n j := by
          intro l hld
          induction l with
          | zero => simp
          | succ l ihl =>
            rw [descSweep_succ, ← mul_assoc, sigmaNat_mul_sigmaNat_comm (Or.inr (by omega)),
              mul_assoc, ihl (by omega), ← mul_assoc]
        rw [partialHalfTwist_succ, ← mul_assoc, ihd (by omega), mul_assoc,
          hcd d le_rfl, ← mul_assoc]
    calc
      partialHalfTwist n (k + 2) =
          (ascSweep n 0 k * partialHalfTwist n k) * (sigmaNat n k * descSweep n 0 k) := by
        rw [partialHalfTwist_succ, partialHalfTwist_succ_eq_ascSweep_mul n k, descSweep_succ,
          zero_add]
      _ = (ascSweep n 0 k * sigmaNat n k) * (partialHalfTwist n k * descSweep n 0 k) := by
        rw [mul_assoc, ← mul_assoc (partialHalfTwist n k), ← hcomm le_rfl]; simp only [mul_assoc]
      _ = ascSweep n 0 (k + 1) * partialHalfTwist n (k + 1) := by
        rw [ascSweep_succ, zero_add, partialHalfTwist_succ]

private theorem krammerModuleRep_sigmaNat {n k : ℕ} (hk : k < n - 1) (q t : Rˣ)
    (v : StrandPair n → R) :
    krammerModuleRep n q t (sigmaNat n k) v =
      krammerMatrix (q : R) (t : R) ⟨k, hk⟩ *ᵥ v := by
  rw [sigmaNat_eq_sigma hk, krammerModuleRep_apply, coe_krammerRep_sigma]

private theorem krammerModuleRep_ascSweep_tail {m k : ℕ} (hk : k < m) (q t : Rˣ)
    (a : Fin m) :
    ∀ (len : ℕ) (hlen : (a : ℕ) + 1 + len ≤ k),
      krammerModuleRep (m + 1) q t (ascSweep (m + 1) ((a : ℕ) + 1) len)
        ((1 - (q : R)) • Pi.single (StrandPair.mk' a.castSucc
            ⟨(a : ℕ) + 1 + len, by omega⟩ (by fin_index)) 1 +
          (q : R) • Pi.single (StrandPair.mk' a.castSucc
            ⟨k + 1, by omega⟩ (by fin_index)) 1) =
        (1 - (q : R)) • Pi.single (StrandPair.mk' a.castSucc a.succ (by fin_index)) 1 +
          (q : R) • Pi.single (StrandPair.mk' a.castSucc
            ⟨k + 1, by omega⟩ (by fin_index)) 1
  | 0, _ => by simp only [ascSweep_zero, map_one, one_apply_eq_self, Nat.add_zero]; rfl
  | len + 1, hlen => by
    have hr_lt : (a : ℕ) + 1 + len < m + 1 - 1 := by omega
    let r : Fin (m + 1 - 1) := ⟨(a : ℕ) + 1 + len, hr_lt⟩
    rw [ascSweep_succ, map_mul, mul_apply_eq_comp, krammerModuleRep_sigmaNat hr_lt,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      krammerMatrix_mulVec_single, krammerMatrix_mulVec_single]
    have ha_lt_r : a.castSucc < strand r := by fin_index [val_strand, r]
    let pMid : StrandPair (m + 1) :=
      StrandPair.mk' a.castSucc ⟨(a : ℕ) + 1 + len, by omega⟩ (by fin_index)
    let pk1 : StrandPair (m + 1) :=
      StrandPair.mk' a.castSucc ⟨k + 1, by omega⟩ (by fin_index)
    have hk1 : krammerVec (q : R) (t : R) r
        (StrandPair.mk' a.castSucc ⟨(a : ℕ) + 1 + (len + 1), by omega⟩ (by fin_index)) =
        Pi.single pMid 1 + ((t : R) * (q : R) * ((q : R) - 1)) • Pi.single (adjPair r) 1 := by
      let p1 : StrandPair (m + 1) :=
        StrandPair.mk' a.castSucc ⟨(a : ℕ) + 1 + (len + 1), by omega⟩ (by fin_index)
      have hp1_lt : p1.val.fst < strand r := ha_lt_r
      have h := krammerVec_of_lt_eq_strandSucc (q : R) (t : R) r
        (p := p1) hp1_lt (by fin_index [p1, StrandPair.mk'_snd, val_strandSucc, r])
      have heq1 : StrandPair.mk' p1.val.fst (strand r) hp1_lt = pMid :=
        StrandPair.ext rfl (by fin_index [r, pMid, StrandPair.mk'_snd, val_strand])
      rwa [heq1] at h
    have hk2 : krammerVec (q : R) (t : R) r pk1 =
        Pi.single pk1 1 + ((t : R) * ((q : R) - 1) ^ 2) • Pi.single (adjPair r) 1 := by
      have hpk1_gt : strandSucc r < pk1.val.snd := by
        fin_index [pk1, StrandPair.mk'_snd, val_strandSucc, r]
      exact krammerVec_of_straddle (q : R) (t : R) r (p := pk1) ha_lt_r hpk1_gt
    have hcomb : (1 - (q : R)) • (Pi.single pMid (1 : R) +
          ((t : R) * (q : R) * ((q : R) - 1)) • Pi.single (adjPair r) 1) +
        (q : R) • (Pi.single pk1 1 + ((t : R) * ((q : R) - 1) ^ 2) • Pi.single (adjPair r) 1) =
        (1 - (q : R)) • Pi.single pMid 1 + (q : R) • Pi.single pk1 1 := by module
    rw [hk1, hk2, hcomb, krammerModuleRep_ascSweep_tail hk q t a len (by omega)]

private theorem krammerModuleRep_ascSweep_prefix_fix (m : ℕ) (q t : Rˣ)
    {p : StrandPair (m + 1)} :
    ∀ len, len + 1 ≤ (p.val.fst : ℕ) →
      krammerModuleRep (m + 1) q t (ascSweep (m + 1) 0 len) (Pi.single p 1) = Pi.single p 1
  | 0, _ => by simp
  | len + 1, hlen => by
    have hlt_m : len < m + 1 - 1 := by
      have : (p.val.fst : ℕ) < p.val.snd := p.property; have := p.val.snd.isLt; omega
    rw [ascSweep_succ, zero_add, map_mul, mul_apply_eq_comp,
      krammerModuleRep_sigmaNat hlt_m, krammerMatrix_mulVec_single,
      krammerVec_of_disjoint (q : R) (t : R) ⟨len, hlt_m⟩
        (Or.inr (by fin_index [val_strandSucc]))]
    exact krammerModuleRep_ascSweep_prefix_fix m q t len (by omega)

private theorem krammerModuleRep_ascSweep_castSucc (m : ℕ) (q t : Rˣ) :
    ∀ (k : ℕ), k ≤ m → ∀ (p : StrandPair m), (p.val.snd : ℕ) < k →
      krammerModuleRep (m + 1) q t (ascSweep (m + 1) 0 k) (Pi.single p.castSucc 1) =
        (q : R) • Pi.single p.succ 1
  | 0, _, _, hp => by omega
  | k + 1, hk, p, hp => by
    obtain hlt | heq : (p.val.snd : ℕ) < k ∨ (p.val.snd : ℕ) = k :=
      Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp)
    · have hk' : k < m + 1 - 1 := by omega
      rw [ascSweep_succ, zero_add, map_mul, mul_apply_eq_comp,
        krammerModuleRep_sigmaNat hk', krammerMatrix_mulVec_single,
        krammerVec_of_disjoint (q : R) (t : R) ⟨k, hk'⟩
          (Or.inl (by fin_index [StrandPair.castSucc_snd, val_strand]))]
      exact krammerModuleRep_ascSweep_castSucc m q t k (by omega) p hlt
    · -- Step 1: Factor `ascSweep (m + 1) 0 (k + 1)` around indices `a` and `k`.
      rcases p with ⟨⟨a, b⟩, hab⟩
      have hab_val : (a : ℕ) < k := by have : (a : ℕ) < b := hab; dsimp only at heq; omega
      have hb_eq : (b : ℕ) = k := heq
      have hk' : k < m + 1 - 1 := by omega
      have ha' : (a : ℕ) < m + 1 - 1 := by omega
      have hsplit : ascSweep (m + 1) 0 (k + 1) =
          ascSweep (m + 1) 0 (a : ℕ) * sigmaNat (m + 1) (a : ℕ) *
            ascSweep (m + 1) ((a : ℕ) + 1) (k - (a : ℕ) - 1) * sigmaNat (m + 1) k := by
        have h1 : k = (a : ℕ) + (k - (a : ℕ)) := by omega
        have hs1 : ascSweep (m + 1) 0 k =
            ascSweep (m + 1) 0 (a : ℕ) * ascSweep (m + 1) (a : ℕ) (k - (a : ℕ)) := by
          simpa only [zero_add, ← h1] using ascSweep_add (m + 1) 0 (a : ℕ) (k - (a : ℕ))
        have hs2 : ascSweep (m + 1) (a : ℕ) (k - (a : ℕ)) =
            sigmaNat (m + 1) (a : ℕ) * ascSweep (m + 1) ((a : ℕ) + 1) (k - (a : ℕ) - 1) := by
          have := ascSweep_eq_sigmaNat_mul (m + 1) (k - (a : ℕ) - 1) (a : ℕ)
          rwa [show k - (a : ℕ) - 1 + 1 = k - (a : ℕ) by omega] at this
        calc
          ascSweep (m + 1) 0 (k + 1) = ascSweep (m + 1) 0 k * sigmaNat (m + 1) k := by
            rw [ascSweep_succ, zero_add]
          _ = ascSweep (m + 1) 0 (a : ℕ) * ascSweep (m + 1) (a : ℕ) (k - (a : ℕ)) *
              sigmaNat (m + 1) k := by rw [hs1]
          _ = ascSweep (m + 1) 0 (a : ℕ) * sigmaNat (m + 1) (a : ℕ) *
              ascSweep (m + 1) ((a : ℕ) + 1) (k - (a : ℕ) - 1) * sigmaNat (m + 1) k := by
            rw [hs2, ← mul_assoc]
      -- Step 2: Apply `sigmaNat k` and propagate the inner ascending sweep `ascSweep (a + 1)`.
      rw [hsplit]
      simp only [map_mul, mul_apply_eq_comp]
      rw [krammerModuleRep_sigmaNat hk', krammerMatrix_mulVec_single]
      rw [show StrandPair.castSucc (⟨(a, b), hab⟩ : StrandPair m) =
          (StrandPair.mk' a b hab).castSucc from rfl,
        show StrandPair.succ (⟨(a, b), hab⟩ : StrandPair m) =
          (StrandPair.mk' a b hab).succ from rfl]
      have hk_step : krammerVec (q : R) (t : R) ⟨k, hk'⟩ (StrandPair.mk' a b hab).castSucc =
          (1 - (q : R)) • Pi.single (StrandPair.mk' a.castSucc
              ⟨(a : ℕ) + 1 + (k - (a : ℕ) - 1), by omega⟩ (by fin_index)) 1 +
            (q : R) • Pi.single (StrandPair.mk' a.castSucc
              ⟨k + 1, by omega⟩ (by fin_index)) 1 := by
        let pk : StrandPair (m + 1) := (StrandPair.mk' a b hab).castSucc
        have hpk_eq : pk.val.snd = strand ⟨k, hk'⟩ := by
          fin_index [pk, StrandPair.castSucc_snd, StrandPair.mk'_snd, val_strand]
        have h := krammerVec_of_lt_eq_strand (q : R) (t : R) ⟨k, hk'⟩ (p := pk) hpk_eq
        have he1 : pk = StrandPair.mk' a.castSucc ⟨(a : ℕ) + 1 + (k - (a : ℕ) - 1), by omega⟩
            (by fin_index) :=
          StrandPair.ext rfl (by fin_index [pk, StrandPair.castSucc_snd, StrandPair.mk'_snd])
        have he2 : StrandPair.mk' pk.val.fst (strandSucc ⟨k, hk'⟩)
              ((hpk_eq ▸ pk.property).trans (strand_lt_strandSucc ⟨k, hk'⟩)) =
            StrandPair.mk' a.castSucc ⟨k + 1, by omega⟩ (by fin_index) :=
          StrandPair.ext rfl (by fin_index [StrandPair.mk'_snd, val_strandSucc])
        exact h.trans (congrArg₂ (· + ·) (congrArg (fun x ↦ (1 - (q : R)) • Pi.single x 1) he1)
          (congrArg (fun x ↦ (q : R) • Pi.single x 1) he2))
      rw [hk_step, krammerModuleRep_ascSweep_tail (by omega : k < m) q t a
        (k - (a : ℕ) - 1) (by omega)]
      -- Step 3: Apply `sigmaNat a`, cancel the quadratic defect, and fix the prefix.
      rw [krammerModuleRep_sigmaNat ha', Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, krammerMatrix_mulVec_single, krammerMatrix_mulVec_single]
      have ha1 : krammerVec (q : R) (t : R) ⟨a, ha'⟩
          (StrandPair.mk' a.castSucc a.succ (by fin_index)) =
          ((t : R) * (q : R) ^ 2) • Pi.single (adjPair ⟨a, ha'⟩) 1 := by
        rw [show StrandPair.mk' a.castSucc a.succ (by fin_index) = adjPair ⟨a, ha'⟩ from
          StrandPair.ext (by fin_index [StrandPair.mk'_fst, adjPair_fst, val_strand])
            (by fin_index [StrandPair.mk'_snd, adjPair_snd, val_strandSucc]),
          krammerVec_adjPair]
      have ha2 : krammerVec (q : R) (t : R) ⟨a, ha'⟩
          (StrandPair.mk' a.castSucc ⟨k + 1, by omega⟩ (by fin_index)) =
          Pi.single (StrandPair.mk' a b hab).succ 1 +
            ((t : R) * (q : R) * ((q : R) - 1)) • Pi.single (adjPair ⟨a, ha'⟩) 1 := by
        let pak : StrandPair (m + 1) :=
          StrandPair.mk' a.castSucc ⟨k + 1, by omega⟩ (by fin_index)
        have hpak_lt : strandSucc ⟨a, ha'⟩ < pak.val.snd := by
          fin_index [pak, StrandPair.mk'_snd, val_strandSucc]
        have h := krammerVec_of_eq_strand_lt (q : R) (t : R) ⟨a, ha'⟩
          (p := pak) (by fin_index [pak, StrandPair.mk'_fst, val_strand]) hpak_lt
        have heq_ak : StrandPair.mk' (strandSucc ⟨a, ha'⟩) pak.val.snd hpak_lt =
            (StrandPair.mk' a b hab).succ :=
          StrandPair.ext (by fin_index [StrandPair.succ_fst, StrandPair.mk'_fst, val_strandSucc])
            (by fin_index [pak, StrandPair.succ_snd, StrandPair.mk'_snd])
        rwa [heq_ak] at h
      have hcollapse : (1 - (q : R)) • (((t : R) * (q : R) ^ 2) •
            Pi.single (adjPair ⟨a, ha'⟩) (1 : R)) +
          (q : R) • (Pi.single (StrandPair.mk' a b hab).succ 1 +
            ((t : R) * (q : R) * ((q : R) - 1)) • Pi.single (adjPair ⟨a, ha'⟩) 1) =
          (q : R) • Pi.single (StrandPair.mk' a b hab).succ 1 := by module
      rw [ha1, ha2, hcollapse, map_smul,
        krammerModuleRep_ascSweep_prefix_fix m q t (a : ℕ) (by simp)]

private theorem krammerModuleRep_descSweep_mid (m : ℕ) (q t : Rˣ) (a b : Fin m)
    (hab : a < b) :
    ∀ (len : ℕ) (hlen : (a : ℕ) + 1 + len ≤ (b : ℕ)),
      krammerModuleRep (m + 1) q t (descSweep (m + 1) ((a : ℕ) + 1) len)
        ((q : R) • Pi.single (StrandPair.mk' a.castSucc b.succ (by fin_index)) 1 +
          (1 - (q : R)) • Pi.single (StrandPair.mk' a.succ b.succ
            (Fin.succ_lt_succ_iff.mpr hab)) 1) =
        (q : R) • Pi.single (StrandPair.mk' a.castSucc b.succ (by fin_index)) 1 +
          (1 - (q : R)) • Pi.single (StrandPair.mk' ⟨(a : ℕ) + 1 + len, by have := b.isLt; omega⟩
            b.succ (by fin_index)) 1
  | 0, _ => by simp only [descSweep_zero, map_one, one_apply_eq_self, Nat.add_zero]; rfl
  | len + 1, hlen => by
    have hr_lt : (a : ℕ) + 1 + len < m + 1 - 1 := by have := b.isLt; omega
    let r : Fin (m + 1 - 1) := ⟨(a : ℕ) + 1 + len, hr_lt⟩
    rw [descSweep_succ, map_mul, mul_apply_eq_comp,
      krammerModuleRep_descSweep_mid m q t a b hab len (by omega),
      krammerModuleRep_sigmaNat hr_lt, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, krammerMatrix_mulVec_single, krammerMatrix_mulVec_single]
    have ha_lt_r : a.castSucc < strand r := by fin_index [val_strand, r]
    have hr_lt_b : strandSucc r < b.succ := by fin_index [val_strandSucc, r]
    have hd1 : krammerVec (q : R) (t : R) r
        (StrandPair.mk' a.castSucc b.succ (by fin_index)) =
        Pi.single (StrandPair.mk' a.castSucc b.succ (by fin_index)) 1 +
          ((t : R) * ((q : R) - 1) ^ 2) • Pi.single (adjPair r) 1 :=
      krammerVec_of_straddle (q : R) (t : R) r ha_lt_r hr_lt_b
    have hd2 : krammerVec (q : R) (t : R) r
        (StrandPair.mk' ⟨(a : ℕ) + 1 + len, by have := b.isLt; omega⟩ b.succ (by fin_index)) =
        Pi.single (StrandPair.mk' ⟨(a : ℕ) + 1 + (len + 1), by have := b.isLt; omega⟩ b.succ
          (by fin_index)) 1 +
          ((t : R) * (q : R) * ((q : R) - 1)) • Pi.single (adjPair r) 1 := by
      let p2 : StrandPair (m + 1) :=
        StrandPair.mk' ⟨(a : ℕ) + 1 + len, by have := b.isLt; omega⟩ b.succ (by fin_index)
      have hp2_lt : strandSucc r < p2.val.snd := hr_lt_b
      have h := krammerVec_of_eq_strand_lt (q : R) (t : R) r
        (p := p2) (by fin_index [p2, StrandPair.mk'_fst, val_strand, r]) hp2_lt
      have heq2 : StrandPair.mk' (strandSucc r) p2.val.snd hp2_lt =
          StrandPair.mk' ⟨(a : ℕ) + 1 + (len + 1), by have := b.isLt; omega⟩ b.succ
            (by fin_index) :=
        StrandPair.ext (by fin_index [r, StrandPair.mk'_fst, val_strandSucc]) rfl
      rwa [heq2] at h
    rw [hd1, hd2]
    module

private theorem krammerModuleRep_descSweep_prefix_fix (m : ℕ) (q t : Rˣ)
    {p : StrandPair (m + 1)} :
    ∀ len, len + 1 ≤ (p.val.fst : ℕ) →
      krammerModuleRep (m + 1) q t (descSweep (m + 1) 0 len) (Pi.single p 1) = Pi.single p 1
  | 0, _ => by simp
  | len + 1, hlen => by
    have hlt_m : len < m + 1 - 1 := by
      have : (p.val.fst : ℕ) < p.val.snd := p.property; have := p.val.snd.isLt; omega
    rw [descSweep_succ, zero_add, map_mul, mul_apply_eq_comp,
      krammerModuleRep_descSweep_prefix_fix m q t len (by omega),
      krammerModuleRep_sigmaNat hlt_m, krammerMatrix_mulVec_single,
      krammerVec_of_disjoint (q : R) (t : R) ⟨len, hlt_m⟩
        (Or.inr (by fin_index [val_strandSucc]))]

private theorem krammerModuleRep_descSweep_suffix_fix (m : ℕ) (q t : Rˣ)
    {p : StrandPair (m + 1)} :
    ∀ len start, (p.val.snd : ℕ) < start → start + len ≤ m →
      krammerModuleRep (m + 1) q t (descSweep (m + 1) start len) (Pi.single p 1) = Pi.single p 1
  | 0, _, _, _ => by simp
  | len + 1, start, hp, hlen => by
    have hlt_m : start + len < m + 1 - 1 := by omega
    rw [descSweep_succ, map_mul, mul_apply_eq_comp,
      krammerModuleRep_descSweep_suffix_fix m q t len start hp (by omega),
      krammerModuleRep_sigmaNat hlt_m, krammerMatrix_mulVec_single,
      krammerVec_of_disjoint (q : R) (t : R) ⟨start + len, hlt_m⟩
        (Or.inl (by fin_index [val_strand]))]

private theorem krammerModuleRep_descSweep_succ (m : ℕ) (q t : Rˣ) (p : StrandPair m) :
    krammerModuleRep (m + 1) q t (descSweep (m + 1) 0 m) (Pi.single p.succ 1) =
      (q : R) • Pi.single p.castSucc 1 := by
  -- Step 1: Factor `descSweep (m + 1) 0 m` around `a` and `b`.
  rcases p with ⟨⟨a, b⟩, hab⟩
  have hab_val : (a : ℕ) < b := hab
  have ha' : (a : ℕ) < m + 1 - 1 := by omega
  have hb' : (b : ℕ) < m + 1 - 1 := by omega
  have hsplit : descSweep (m + 1) 0 m =
      descSweep (m + 1) ((b : ℕ) + 1) (m - (b : ℕ) - 1) * sigmaNat (m + 1) (b : ℕ) *
        descSweep (m + 1) ((a : ℕ) + 1) ((b : ℕ) - (a : ℕ) - 1) * sigmaNat (m + 1) (a : ℕ) *
        descSweep (m + 1) 0 (a : ℕ) := by
    have h1 : m = ((b : ℕ) + 1) + (m - (b : ℕ) - 1) := by omega
    have hstep1 : descSweep (m + 1) 0 m =
        descSweep (m + 1) ((b : ℕ) + 1) (m - (b : ℕ) - 1) * descSweep (m + 1) 0 ((b : ℕ) + 1) := by
      simpa only [zero_add, ← h1] using
        descSweep_add (m + 1) 0 ((b : ℕ) + 1) (m - (b : ℕ) - 1)
    have hb_eq : (b : ℕ) = (a : ℕ) + ((b : ℕ) - (a : ℕ)) := by omega
    have hstep2 : descSweep (m + 1) 0 (b : ℕ) =
        descSweep (m + 1) (a : ℕ) ((b : ℕ) - (a : ℕ)) * descSweep (m + 1) 0 (a : ℕ) := by
      simpa only [zero_add, ← hb_eq] using
        descSweep_add (m + 1) 0 (a : ℕ) ((b : ℕ) - (a : ℕ))
    have hstep3 : descSweep (m + 1) (a : ℕ) ((b : ℕ) - (a : ℕ)) =
        descSweep (m + 1) ((a : ℕ) + 1) ((b : ℕ) - (a : ℕ) - 1) * sigmaNat (m + 1) (a : ℕ) := by
      have := descSweep_eq_mul_sigmaNat (m + 1) ((b : ℕ) - (a : ℕ) - 1) (a : ℕ)
      rwa [show (b : ℕ) - (a : ℕ) - 1 + 1 = (b : ℕ) - (a : ℕ) by omega] at this
    calc
      descSweep (m + 1) 0 m =
          descSweep (m + 1) ((b : ℕ) + 1) (m - (b : ℕ) - 1) * descSweep (m + 1) 0 ((b : ℕ) + 1) :=
        hstep1
      _ = descSweep (m + 1) ((b : ℕ) + 1) (m - (b : ℕ) - 1) *
          (sigmaNat (m + 1) (b : ℕ) * descSweep (m + 1) 0 (b : ℕ)) := by
        rw [descSweep_succ, zero_add]
      _ = descSweep (m + 1) ((b : ℕ) + 1) (m - (b : ℕ) - 1) * sigmaNat (m + 1) (b : ℕ) *
          (descSweep (m + 1) (a : ℕ) ((b : ℕ) - (a : ℕ)) * descSweep (m + 1) 0 (a : ℕ)) := by
        rw [hstep2, ← mul_assoc]
      _ = descSweep (m + 1) ((b : ℕ) + 1) (m - (b : ℕ) - 1) * sigmaNat (m + 1) (b : ℕ) *
          descSweep (m + 1) ((a : ℕ) + 1) ((b : ℕ) - (a : ℕ) - 1) * sigmaNat (m + 1) (a : ℕ) *
          descSweep (m + 1) 0 (a : ℕ) := by
        rw [hstep3]; simp only [mul_assoc]
  -- Step 2: Fix prefix, apply `sigmaNat a`, and propagate the middle descending sweep.
  rw [hsplit]
  simp only [map_mul, mul_apply_eq_comp]
  rw [show StrandPair.succ (⟨(a, b), hab⟩ : StrandPair m) =
      (StrandPair.mk' a b hab).succ from rfl,
    show StrandPair.castSucc (⟨(a, b), hab⟩ : StrandPair m) =
      (StrandPair.mk' a b hab).castSucc from rfl]
  rw [krammerModuleRep_descSweep_prefix_fix m q t (a : ℕ) (by simp)]
  rw [krammerModuleRep_sigmaNat ha', krammerMatrix_mulVec_single]
  have ha_step : krammerVec (q : R) (t : R) ⟨a, ha'⟩ (StrandPair.mk' a b hab).succ =
      (q : R) • Pi.single (StrandPair.mk' a.castSucc b.succ (by fin_index)) 1 +
        (1 - (q : R)) • Pi.single (StrandPair.mk' a.succ b.succ
          (Fin.succ_lt_succ_iff.mpr hab)) 1 := by
    let pa : StrandPair (m + 1) := (StrandPair.mk' a b hab).succ
    have h := krammerVec_of_eq_strandSucc_lt (q : R) (t : R) ⟨a, ha'⟩
      (p := pa) (by fin_index [pa, StrandPair.succ_fst, StrandPair.mk'_fst, val_strandSucc])
    rwa [show StrandPair.mk' (strand ⟨a, ha'⟩) pa.val.snd _ =
      StrandPair.mk' a.castSucc b.succ (by fin_index) from
      StrandPair.ext (by fin_index [StrandPair.mk'_fst, val_strand]) rfl] at h
  rw [ha_step, krammerModuleRep_descSweep_mid m q t a b hab ((b : ℕ) - (a : ℕ) - 1) (by omega)]
  -- Step 3: Apply `sigmaNat b`, cancel the quadratic defect, and fix the suffix.
  rw [krammerModuleRep_sigmaNat hb', Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, krammerMatrix_mulVec_single, krammerMatrix_mulVec_single]
  have hb1 : krammerVec (q : R) (t : R) ⟨b, hb'⟩
      (StrandPair.mk' a.castSucc b.succ (by fin_index)) =
      Pi.single (StrandPair.mk' a b hab).castSucc 1 +
        ((t : R) * (q : R) * ((q : R) - 1)) • Pi.single (adjPair ⟨b, hb'⟩) 1 := by
    let pb : StrandPair (m + 1) := StrandPair.mk' a.castSucc b.succ (by fin_index)
    have h := krammerVec_of_lt_eq_strandSucc (q : R) (t : R) ⟨b, hb'⟩ (p := pb)
      (by fin_index [pb, StrandPair.mk'_fst, val_strand])
      (by fin_index [pb, StrandPair.mk'_snd, val_strandSucc])
    rwa [show StrandPair.mk' pb.val.fst (strand ⟨b, hb'⟩) _ = (StrandPair.mk' a b hab).castSucc from
      StrandPair.ext rfl
        (by fin_index [StrandPair.castSucc_snd, StrandPair.mk'_snd, val_strand])] at h
  have hb2 : krammerVec (q : R) (t : R) ⟨b, hb'⟩
      (StrandPair.mk' ⟨(a : ℕ) + 1 + ((b : ℕ) - (a : ℕ) - 1), by omega⟩ b.succ (by fin_index)) =
      ((t : R) * (q : R) ^ 2) • Pi.single (adjPair ⟨b, hb'⟩) 1 := by
    have heq_adj : StrandPair.mk' ⟨(a : ℕ) + 1 + ((b : ℕ) - (a : ℕ) - 1), by omega⟩ b.succ
        (by fin_index) = adjPair ⟨b, hb'⟩ :=
      StrandPair.ext (by fin_index [StrandPair.mk'_fst, adjPair_fst, val_strand])
        (by fin_index [StrandPair.mk'_snd, adjPair_snd, val_strandSucc])
    rw [heq_adj, krammerVec_adjPair]
  have hcollapse : (q : R) • (Pi.single (StrandPair.mk' a b hab).castSucc (1 : R) +
        ((t : R) * (q : R) * ((q : R) - 1)) • Pi.single (adjPair ⟨b, hb'⟩) 1) +
      (1 - (q : R)) • (((t : R) * (q : R) ^ 2) • Pi.single (adjPair ⟨b, hb'⟩) 1) =
      (q : R) • Pi.single (StrandPair.mk' a b hab).castSucc 1 := by module
  rw [hb1, hb2, hcollapse, map_smul,
    krammerModuleRep_descSweep_suffix_fix m q t (m - (b : ℕ) - 1) ((b : ℕ) + 1) (by simp)
      (by omega)]

private theorem krammerModuleRep_halfTwist_extreme (m : ℕ) (q t : Rˣ)
    (h1m : krammerModuleRep (m + 3) q t (halfTwist (m + 3))
      (Pi.single (StrandPair.mk' ⟨1, by omega⟩ (Fin.last (m + 2)) (by fin_index)) 1) =
      ((t : R) * (q : R) ^ (m + 3)) •
        Pi.single (StrandPair.rev (StrandPair.mk' ⟨1, by omega⟩ (Fin.last (m + 2))
          (by fin_index))) 1) :
    krammerModuleRep (m + 3) q t (halfTwist (m + 3))
      (Pi.single (StrandPair.mk' ⟨0, by omega⟩ (Fin.last (m + 2)) (by fin_index)) 1) =
      ((t : R) * (q : R) ^ (m + 3)) •
        Pi.single (StrandPair.rev (StrandPair.mk' ⟨0, by omega⟩ (Fin.last (m + 2))
          (by fin_index))) 1 := by
  let p_0m : StrandPair (m + 3) :=
    StrandPair.mk' ⟨0, by omega⟩ (Fin.last (m + 2)) (by fin_index)
  let p_1m : StrandPair (m + 3) :=
    StrandPair.mk' ⟨1, by omega⟩ (Fin.last (m + 2)) (by fin_index)
  let p_0prev : StrandPair (m + 3) :=
    StrandPair.mk' ⟨0, by omega⟩ ⟨m + 1, by omega⟩ (by fin_index)
  have hconj := congrArg (fun b ↦ krammerModuleRep (m + 3) q t b (Pi.single p_1m 1))
    (halfTwist_mul_sigma (m + 3) ⟨0, by omega⟩)
  simp only [map_mul, mul_apply_eq_comp] at hconj
  have hs0 : krammerModuleRep (m + 3) q t (sigma ⟨0, by omega⟩) (Pi.single p_1m 1) =
      (q : R) • Pi.single p_0m 1 + (1 - (q : R)) • Pi.single p_1m 1 := by
    rw [krammerModuleRep_apply, coe_krammerRep_sigma, krammerMatrix_mulVec_single]
    have h := krammerVec_of_eq_strandSucc_lt (q : R) (t : R) ⟨0, by omega⟩
      (p := p_1m) (by fin_index [p_1m, StrandPair.mk'_fst, val_strandSucc])
    rwa [show StrandPair.mk' (strand ⟨0, by omega⟩) p_1m.val.snd _ = p_0m from
      StrandPair.ext (by fin_index [p_0m, StrandPair.mk'_fst, val_strand]) rfl] at h
  have hrev_1m : StrandPair.rev p_1m = p_0prev :=
    StrandPair.ext
      (by fin_index [p_1m, p_0prev, StrandPair.rev_fst, StrandPair.mk'_fst, StrandPair.mk'_snd])
      (by fin_index [p_1m, p_0prev, StrandPair.rev_snd, StrandPair.mk'_fst, StrandPair.mk'_snd])
  have hht_1m : krammerModuleRep (m + 3) q t (halfTwist (m + 3)) (Pi.single p_1m 1) =
      ((t : R) * (q : R) ^ (m + 3)) • Pi.single p_0prev 1 := by
    change krammerModuleRep (m + 3) q t (halfTwist (m + 3))
      (Pi.single (StrandPair.mk' ⟨1, by omega⟩ (Fin.last (m + 2)) (by fin_index)) 1) = _
    rw [h1m, ← hrev_1m]
  have hrev_idx : (⟨0, by omega⟩ : Fin (m + 3 - 1)).rev = ⟨m + 1, by omega⟩ := by fin_index
  have hsm1 : krammerModuleRep (m + 3) q t (sigma ⟨m + 1, by omega⟩) (Pi.single p_0prev 1) =
      (1 - (q : R)) • Pi.single p_0prev 1 + (q : R) • Pi.single p_0m 1 := by
    rw [krammerModuleRep_apply, coe_krammerRep_sigma, krammerMatrix_mulVec_single]
    have h := krammerVec_of_lt_eq_strand (q : R) (t : R) ⟨m + 1, by omega⟩
      (p := p_0prev) (by fin_index [p_0prev, StrandPair.mk'_snd, val_strand])
    rwa [show StrandPair.mk' p_0prev.val.fst (strandSucc ⟨m + 1, by omega⟩) _ = p_0m from
      StrandPair.ext rfl (by fin_index [p_0m, StrandPair.mk'_snd, val_strandSucc])] at h
  rw [hs0, map_add, map_smul, map_smul, hht_1m, hrev_idx, map_smul, hsm1] at hconj
  have hq_smul : (q : R) • krammerModuleRep (m + 3) q t (halfTwist (m + 3)) (Pi.single p_0m 1) =
      (q : R) • (((t : R) * (q : R) ^ (m + 3)) • Pi.single p_0m 1) := by
    have hrhs : ((t : R) * (q : R) ^ (m + 3)) •
        ((1 - (q : R)) • Pi.single p_0prev (1 : R) + (q : R) • Pi.single p_0m 1) =
        (q : R) • (((t : R) * (q : R) ^ (m + 3)) • Pi.single p_0m 1) +
          (1 - (q : R)) • (((t : R) * (q : R) ^ (m + 3)) • Pi.single p_0prev 1) := by
      module
    rw [hrhs] at hconj
    exact add_right_cancel hconj
  have hrev_0m : StrandPair.rev p_0m = p_0m :=
    StrandPair.ext
      (by fin_index [p_0m, StrandPair.rev_fst, StrandPair.mk'_fst, StrandPair.mk'_snd])
      (by fin_index [p_0m, StrandPair.rev_snd, StrandPair.mk'_fst, StrandPair.mk'_snd])
  change krammerModuleRep (m + 3) q t (halfTwist (m + 3)) (Pi.single p_0m 1) =
    ((t : R) * (q : R) ^ (m + 3)) • Pi.single (StrandPair.rev p_0m) 1
  rw [hrev_0m]
  have hcancel := congrArg (fun w : StrandPair (m + 3) → R ↦ ((q⁻¹ : Rˣ) : R) • w) hq_smul
  rwa [smul_smul, smul_smul, Units.inv_mul, one_smul, one_smul] at hcancel

/-- Action of the Garside positive half-twist `halfTwist n` on standard basis vectors:
`krammerModuleRep n q t (halfTwist n) (Pi.single p 1) = (t * q ^ n) • Pi.single p.rev 1`. -/
@[grind =]
theorem krammerModuleRep_halfTwist_single :
    ∀ (n : ℕ) (q t : Rˣ) (p : StrandPair n),
      krammerModuleRep n q t (halfTwist n) (Pi.single p 1) =
        ((t : R) * (q : R) ^ n) • Pi.single (StrandPair.rev p) 1
  | 0, _, _, p => (instIsEmptyStrandPairZero.false p).elim
  | 1, _, _, p => (instIsEmptyStrandPairOne.false p).elim
  | 2, q, t, p => by
    have hp : p = adjPair 0 := by
      rcases p with ⟨⟨j, k⟩, hjk⟩
      exact StrandPair.ext (by fin_index [adjPair_fst, val_strand])
        (by fin_index [adjPair_snd, val_strandSucc])
    have hrev : StrandPair.rev (adjPair (n := 2) 0) = adjPair 0 :=
      StrandPair.ext
        (by fin_index [StrandPair.rev_fst, adjPair_fst, adjPair_snd, val_strand, val_strandSucc])
        (by fin_index [StrandPair.rev_snd, adjPair_fst, adjPair_snd, val_strand, val_strandSucc])
    rw [hp, halfTwist_two, krammerModuleRep_apply, coe_krammerRep_sigma,
      krammerMatrix_mulVec_single, krammerVec_adjPair, hrev]
  | m + 3, q, t, p => by
    let m' := m + 2
    have hcast_ht : castSuccHom m' (halfTwist m') = partialHalfTwist (m' + 1) m' := by
      rw [show m' = (m + 1) + 1 from rfl, castSuccHom_succ, strandIncl_halfTwist]
    have hht_asc : halfTwist (m' + 1) = ascSweep (m' + 1) 0 m' * castSuccHom m' (halfTwist m') := by
      rw [hcast_ht, halfTwist_def, partialHalfTwist_succ_eq_ascSweep_mul]
    have hht_desc : halfTwist (m' + 1) =
        castSuccHom m' (halfTwist m') * descSweep (m' + 1) 0 m' := by
      rw [hcast_ht, halfTwist_def, partialHalfTwist_succ]
    -- Step 1: Pairs `(j, k)` with `k < m'` via `halfTwist = ascSweep * castSuccHom halfTwist`.
    have hcase_lt : ∀ r : StrandPair (m' + 1), (r.val.snd : ℕ) < m' →
        krammerModuleRep (m' + 1) q t (halfTwist (m' + 1)) (Pi.single r 1) =
          ((t : R) * (q : R) ^ (m' + 1)) • Pi.single (StrandPair.rev r) 1 := by
      intro r hr
      let r₀ : StrandPair m' :=
        StrandPair.mk' ⟨r.val.fst, by have : (r.val.fst : ℕ) < r.val.snd := r.property; omega⟩
          ⟨r.val.snd, hr⟩ r.property
      have hr_eq : r = r₀.castSucc := StrandPair.ext rfl rfl
      have hrev_eq : (StrandPair.rev r₀).succ = StrandPair.rev r :=
        StrandPair.ext
          (by fin_index [StrandPair.succ_fst, StrandPair.rev_fst, r₀, StrandPair.mk'_snd])
          (by fin_index [StrandPair.succ_snd, StrandPair.rev_snd, r₀, StrandPair.mk'_fst])
      conv_lhs => rw [hr_eq]
      rw [← strandPairCastSuccLinearMap_single, hht_asc, map_mul, mul_apply_eq_comp,
        krammerModuleRep_castSuccHom_comp,
        krammerModuleRep_halfTwist_single m' q t r₀, map_smul,
        strandPairCastSuccLinearMap_single, map_smul,
        krammerModuleRep_ascSweep_castSucc m' q t m' le_rfl (StrandPair.rev r₀)
          (StrandPair.rev r₀).val.snd.isLt,
        hrev_eq, smul_smul]
      congr 1; ring
    -- Step 2: Pairs `(j, k)` with `1 ≤ j` via `halfTwist = castSuccHom halfTwist * descSweep`.
    have hcase_gt : ∀ r : StrandPair (m' + 1), 1 ≤ (r.val.fst : ℕ) →
        krammerModuleRep (m' + 1) q t (halfTwist (m' + 1)) (Pi.single r 1) =
          ((t : R) * (q : R) ^ (m' + 1)) • Pi.single (StrandPair.rev r) 1 := by
      intro r hr
      let r₀ : StrandPair m' :=
        StrandPair.mk' ⟨(r.val.fst : ℕ) - 1, by have := r.val.fst.isLt; omega⟩
          ⟨(r.val.snd : ℕ) - 1, by have := r.val.snd.isLt; omega⟩
          (by have := r.property; fin_index)
      have hr_eq : r = r₀.succ :=
        StrandPair.ext
          (by fin_index [StrandPair.succ_fst, r₀, StrandPair.mk'_fst])
          (by have := r.property; fin_index [StrandPair.succ_snd, r₀, StrandPair.mk'_snd])
      have hrev_eq : (StrandPair.rev r₀).castSucc = StrandPair.rev r :=
        StrandPair.ext
          (by fin_index [StrandPair.castSucc_fst, StrandPair.rev_fst, r₀, StrandPair.mk'_snd])
          (by fin_index [StrandPair.castSucc_snd, StrandPair.rev_snd, r₀, StrandPair.mk'_fst])
      conv_lhs => rw [hr_eq]
      rw [hht_desc, map_mul, mul_apply_eq_comp,
        krammerModuleRep_descSweep_succ m' q t r₀, map_smul,
        ← strandPairCastSuccLinearMap_single, krammerModuleRep_castSuccHom_comp,
        krammerModuleRep_halfTwist_single m' q t r₀, map_smul,
        strandPairCastSuccLinearMap_single, hrev_eq, smul_smul]
      congr 1; ring
    -- Step 3: Remaining extreme pair `(0, m')` via Garside conjugation.
    by_cases hk : (p.val.snd : ℕ) < m'
    · exact hcase_lt p hk
    by_cases hj : 1 ≤ (p.val.fst : ℕ)
    · exact hcase_gt p hj
    let p_0m : StrandPair (m' + 1) :=
      StrandPair.mk' ⟨0, by simp [m']⟩ (Fin.last m') (by fin_index [m'])
    have hp_0m : p = p_0m :=
      StrandPair.ext (by fin_index [p_0m, StrandPair.mk'_fst])
        (by fin_index [p_0m, StrandPair.mk'_snd])
    rw [hp_0m]
    exact krammerModuleRep_halfTwist_extreme m q t
      (h1m := hcase_gt (StrandPair.mk' ⟨1, by omega⟩ (Fin.last (m + 2)) (by fin_index))
        (by fin_index [StrandPair.mk'_fst]))

/-- Matrix column action of `krammerRep n q t (halfTwist n)` on `Pi.single p 1`. -/
@[grind =]
theorem krammerRep_halfTwist_mulVec_single (n : ℕ) (q t : Rˣ) (p : StrandPair n) :
    (krammerRep n q t (halfTwist n) : Matrix (StrandPair n) (StrandPair n) R) *ᵥ Pi.single p 1 =
      ((t : R) * (q : R) ^ n) • Pi.single (StrandPair.rev p) 1 := by
  rw [← krammerModuleRep_apply, krammerModuleRep_halfTwist_single]

/-- Column `p` of the Lawrence–Krammer–Bigelow matrix of `halfTwist n` equals
`((t : R) * (q : R) ^ n) • Pi.single (StrandPair.rev p) 1`. -/
@[simp, grind =]
theorem col_krammerRep_halfTwist (n : ℕ) (q t : Rˣ) (p : StrandPair n) :
    (krammerRep n q t (halfTwist n) : Matrix (StrandPair n) (StrandPair n) R).col p =
      ((t : R) * (q : R) ^ n) • Pi.single (StrandPair.rev p) 1 := by
  rw [← Matrix.mulVec_single_one, krammerRep_halfTwist_mulVec_single]

/-- The central Garside full twist `fullTwist n` acts on the Lawrence–Krammer–Bigelow module by
the scalar `(t : R) ^ 2 * (q : R) ^ (2 * n)` for every `n : ℕ`. -/
@[simp, grind =]
theorem coe_krammerRep_fullTwist (n : ℕ) (q t : Rˣ) :
    (krammerRep n q t (fullTwist n) : Matrix (StrandPair n) (StrandPair n) R) =
      ((t : R) ^ 2 * (q : R) ^ (2 * n)) • 1 := by
  apply Matrix.ext_of_mulVec_single
  intro p
  rw [fullTwist_def, sq, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
    krammerRep_halfTwist_mulVec_single, Matrix.mulVec_smul, krammerRep_halfTwist_mulVec_single,
    StrandPair.rev_rev, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  congr 1; ring

/-- Module-level scalar action of `fullTwist n` under `krammerModuleRep n q t`. -/
@[grind =]
theorem krammerModuleRep_fullTwist_apply (n : ℕ) (q t : Rˣ) (v : StrandPair n → R) :
    krammerModuleRep n q t (fullTwist n) v = ((t : R) ^ 2 * (q : R) ^ (2 * n)) • v := by
  rw [krammerModuleRep_apply, coe_krammerRep_fullTwist, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- `[Nontrivial]` witness over `ℚ`: on `3` strands at `(q, t) = (2, 3)`, `fullTwist 3` acts by
the non-identity scalar `3 ^ 2 * 2 ^ 6 = 576 ≠ 1`, whereas at `(q, t) = (1, 1)` it acts as `1`. -/
theorem krammerRep_three_rat_fullTwist_ne_one :
    krammerRep 3 (1 : ℚˣ) (1 : ℚˣ) (fullTwist 3) = 1 ∧
      krammerRep 3 (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num))
        (fullTwist 3) ≠ 1 := by
  refine ⟨Units.ext (by simp [coe_krammerRep_fullTwist]), fun h ↦ ?_⟩
  have hadj := congrArg
    (fun g : GL (StrandPair 3) ℚ ↦
      (g : Matrix (StrandPair 3) (StrandPair 3) ℚ) (adjPair 0) (adjPair 0)) h
  rw [coe_krammerRep_fullTwist, Units.val_one] at hadj
  norm_num [Matrix.one_apply] at hadj

end GarsideTwists

end PaperLib.BraidGroup
