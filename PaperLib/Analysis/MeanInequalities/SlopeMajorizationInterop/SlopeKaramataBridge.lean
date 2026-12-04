/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.Convex.Sequence.Int.SlopeData
import PaperLib.Analysis.Convex.Karamata
import PaperLib.Analysis.Convex.SchurConcave
import PaperLib.Analysis.Convex.StrictMajorization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Order.WithBot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.Convex.Sequence.SlopeData.Basic

/-!
# Convex Slope Sequences, Majorization, and Karamata Product Inequalities

This module builds a bridge between finite convex slope presentations
(`TauCeti.FiniteSlopeData` and `TauCeti.IntFiniteSlopeData`), majorization orders on real
tuples (`TauCeti.WeaklySupermajorizedBy`, `TauCeti.MajorizedBy`), and Karamata product and
strict convex inequalities (`PaperLib.Analysis.Convex.Karamata`,
`PaperLib.Analysis.Convex.SchurConcave`, `PaperLib.Analysis.Convex.StrictMajorization`).
All results are proved under standard Lean axioms.

## Main contents

1. **Active height vector API (`finiteHeightVec*`)**: extracts the finite active height tuple
   `finiteHeightVec d : Fin (d.length + 1) → Γ` from `d : TauCeti.FiniteSlopeData Γ`, with
   endpoint evaluation, coercion to `d.heights`, one-step recurrence, functoriality under
   order-preserving additive maps, monotonicity/antitonicity criteria, and injectivity.
2. **Discrete first/second differences and log-convexity (`finiteSlopeData_*`)**: exact
   formulas for discrete first and second differences of `d.heights`, nonnegativity
   (`finiteSlopeData_heights_secondDiff_nonneg`), strict positivity characterization,
   discrete midpoint convexity, telescoping sum of second differences, `WithTop`-valued
   additive convexity, and discrete log-convexity of `Real.exp ∘ heights`.
3. **Slope majorization, Newton polygon comparison, and Karamata inequalities (`slopeData_*`)**:
   equivalence between weak supermajorization of monotone slopes and pointwise Newton polygon
   height comparison (`slopeData_weaklySupermajorizedBy_iff_heights_le`,
   `slopeData_majorizedBy_iff_heights_le_and_endpoint_eq`, `slopeData_majorized_heights_le`),
   Karamata product bounds and equality characterizations for slopes and exponential heights
   (`slopeData_slope_karamataProd_le`, `slopeData_expHeights_karamataProd_le`,
   `slopeData_expHeights_karamataProd_lt`, `slopeData_expHeights_karamataProd_eq_iff`,
   `slopeData_heights_karamataProd_le_of_majorizedBy`), strict convex sum and convex-hull
   membership consequences, and nonnegative scaling functoriality.
4. **Integer-anchored affine shifts and translations (`intSlopeData*`)**: affine modification
   `intSlopeDataAddAffine`, translation formula `intSlopeData_translate_heights_affine`,
   invariance of discrete second differences, and integer-anchored majorization height comparison.
-/

public section

open Finset Function

namespace PaperLib.Analysis.SlopeMajorizationInterop

/-! ### Private helpers -/

private lemma prefixSum_comp_cast {Γ : Type*} [AddCommMonoid Γ] {m n : ℕ} (h : m = n)
    (x : Fin n → Γ) (k : ℕ) :
    TauCeti.prefixSum k (x ∘ Fin.cast h) = TauCeti.prefixSum k x := by
  subst h
  rfl

private lemma fin_cast_monotone {m n : ℕ} (h : m = n) : Monotone (Fin.cast h) :=
  fun _ _ hij ↦ hij

private lemma sum_comp_cast {Γ : Type*} [AddCommMonoid Γ] {m n : ℕ} (h : m = n)
    (x : Fin n → Γ) :
    ∑ i : Fin m, x (Fin.cast h i) = ∑ j : Fin n, x j := by
  subst h
  rfl

private lemma prod_comp_cast {Γ : Type*} [CommMonoid Γ] {m n : ℕ} (h : m = n)
    (x : Fin n → Γ) :
    ∏ i : Fin m, x (Fin.cast h i) = ∏ j : Fin n, x j := by
  subst h
  rfl

private lemma withTop_map_mono {α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (hf : Monotone f) {x y : WithTop α} (hxy : x ≤ y) :
    WithTop.map f x ≤ WithTop.map f y := by
  cases x with
  | top =>
    cases y with
    | top => exact le_rfl
    | coe b => simp at hxy
  | coe a =>
    cases y with
    | top => exact le_top
    | coe b =>
      simp only [WithTop.map_coe, WithTop.coe_le_coe] at hxy ⊢
      exact hf hxy

private lemma sum_telescoping_fin {Γ : Type*} [AddCommGroup Γ] :
    ∀ (m : ℕ) (f : Fin (m + 1) → Γ),
      ∑ k : Fin m, (f k.succ - f k.castSucc) = f (Fin.last m) - f 0
  | 0, f => by simp
  | m + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_telescoping_fin m (fun i ↦ f i.castSucc)
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      simp only [Fin.castSucc_succ, Fin.castSucc_zero] at ih ⊢
      rw [ih, hlast]
      abel

private def nonnegMulOrderHom (c : ℝ) (hc : 0 ≤ c) : ℝ →+o ℝ where
  toFun x := c * x
  map_zero' := mul_zero c
  map_add' x y := mul_add c x y
  monotone' _ _ hxy := mul_le_mul_of_nonneg_left hxy hc

private lemma weaklySupermajorizedBy_toFiniteSlopeData
    (d e : TauCeti.IntFiniteSlopeData ℝ) (hl : d.length = e.length)
    (hmaj : TauCeti.WeaklySupermajorizedBy d.slope (e.slope ∘ Fin.cast hl)) :
    TauCeti.WeaklySupermajorizedBy d.toFiniteSlopeData.slope
      (e.toFiniteSlopeData.slope ∘
        Fin.cast (d.toFiniteSlopeData_length.trans
          (hl.trans e.toFiniteSlopeData_length.symm))) := by
  have hd_eq : d.toFiniteSlopeData.slope = d.slope ∘ Fin.cast d.toFiniteSlopeData_length := by
    funext i
    exact d.toFiniteSlopeData_slope i
  have he_eq :
      e.toFiniteSlopeData.slope ∘
        Fin.cast (d.toFiniteSlopeData_length.trans (hl.trans e.toFiniteSlopeData_length.symm)) =
      (e.slope ∘ Fin.cast hl) ∘ Fin.cast d.toFiniteSlopeData_length := by
    funext i
    simp [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_slope]
  rw [hd_eq, he_eq]
  rw [TauCeti.weaklySupermajorizedBy_iff] at hmaj ⊢
  intro k
  have hd_m : Monotone (d.slope ∘ Fin.cast d.toFiniteSlopeData_length) :=
    d.monotone.comp (fin_cast_monotone _)
  have he_m : Monotone ((e.slope ∘ Fin.cast hl) ∘ Fin.cast d.toFiniteSlopeData_length) :=
    (e.monotone.comp (fin_cast_monotone hl)).comp (fin_cast_monotone _)
  rw [TauCeti.incSort_eq_self_of_monotone hd_m, TauCeti.incSort_eq_self_of_monotone he_m,
    prefixSum_comp_cast d.toFiniteSlopeData_length,
    prefixSum_comp_cast d.toFiniteSlopeData_length]
  simpa only [TauCeti.incSort_eq_self_of_monotone d.monotone,
    TauCeti.incSort_eq_self_of_monotone (e.monotone.comp (fin_cast_monotone hl))] using hmaj k

/-! ### 1. Active height vector API for `TauCeti.FiniteSlopeData` -/

section ActiveHeightVec

variable {Γ Γ' : Type*}

/-- The active height vector of finite slope data `d : TauCeti.FiniteSlopeData Γ`, indexing the
`d.length + 1` finite heights `d.initialHeight + prefixSum k d.slope` by `Fin (d.length + 1)`. -/
def finiteHeightVec [Preorder Γ] [AddCommMonoid Γ] (d : TauCeti.FiniteSlopeData Γ) :
    Fin (d.length + 1) → Γ :=
  fun k ↦ d.initialHeight + TauCeti.prefixSum k d.slope

/-- Defining formula for `finiteHeightVec`. -/
theorem finiteHeightVec_def [Preorder Γ] [AddCommMonoid Γ] (d : TauCeti.FiniteSlopeData Γ)
    (k : Fin (d.length + 1)) :
    finiteHeightVec d k = d.initialHeight + TauCeti.prefixSum k d.slope := by
  rw [finiteHeightVec]

/-- At index `0`, the active height vector equals `d.initialHeight`. -/
@[simp]
theorem finiteHeightVec_zero [Preorder Γ] [AddCommMonoid Γ] (d : TauCeti.FiniteSlopeData Γ) :
    finiteHeightVec d 0 = d.initialHeight := by
  simp [finiteHeightVec_def, TauCeti.prefixSum_zero]

/-- At the last index `Fin.last d.length`, the active height vector equals the initial height
plus the sum of all slopes. -/
@[simp]
theorem finiteHeightVec_last [Preorder Γ] [AddCommMonoid Γ] (d : TauCeti.FiniteSlopeData Γ) :
    finiteHeightVec d (Fin.last d.length) = d.initialHeight + ∑ i, d.slope i := by
  simp [finiteHeightVec_def, TauCeti.prefixSum_of_le (le_refl d.length)]

/-- Coercing `finiteHeightVec d k` to `WithTop Γ` recovers `d.heights (d.start + k)`. -/
@[simp]
theorem finiteHeightVec_coe [Preorder Γ] [AddCommMonoid Γ] (d : TauCeti.FiniteSlopeData Γ)
    (k : Fin (d.length + 1)) :
    ((finiteHeightVec d k : Γ) : WithTop Γ) = d.heights (d.start + k) := by
  rw [finiteHeightVec_def]
  exact (d.heights_start_add (Nat.le_of_lt_succ k.isLt)).symm

/-- On the active domain `k ≤ d.length`, `WithTop.untop₀` extracts the exact partial slope sum
from `d.heights (d.start + k)`. -/
theorem finiteSlopeData_untop₀_heights_start_add [Preorder Γ] [AddCommMonoid Γ]
    (d : TauCeti.FiniteSlopeData Γ) {k : ℕ} (hk : k ≤ d.length) :
    (d.heights (d.start + k)).untop₀ = d.initialHeight + TauCeti.prefixSum k d.slope := by
  rw [d.heights_start_add hk, WithTop.untop₀_coe]

/-- The active height vector agrees pointwise with `WithTop.untop₀` applied to `d.heights`. -/
theorem finiteHeightVec_eq_untop₀_heights [Preorder Γ] [AddCommMonoid Γ]
    (d : TauCeti.FiniteSlopeData Γ) (k : Fin (d.length + 1)) :
    finiteHeightVec d k = (d.heights (d.start + k)).untop₀ := by
  rw [finiteHeightVec_def, finiteSlopeData_untop₀_heights_start_add d (Nat.le_of_lt_succ k.isLt)]

/-- One-step recurrence for the active height vector: advancing by one index adds the
corresponding unit slope. -/
theorem finiteHeightVec_succ [Preorder Γ] [AddCommMonoid Γ] (d : TauCeti.FiniteSlopeData Γ)
    (k : Fin d.length) :
    finiteHeightVec d k.succ = finiteHeightVec d k.castSucc + d.slope k := by
  simp [finiteHeightVec_def, TauCeti.prefixSum_succ k.isLt, add_assoc]

/-- Functoriality of `finiteHeightVec` under an order-preserving additive map `f : Γ →+o Γ'`. -/
@[simp]
theorem finiteHeightVec_map [Preorder Γ] [AddCommMonoid Γ] [Preorder Γ'] [AddCommMonoid Γ']
    (d : TauCeti.FiniteSlopeData Γ) (f : Γ →+o Γ') (k : Fin ((d.map f).length + 1)) :
    finiteHeightVec (d.map f) k =
      f (finiteHeightVec d (k.cast (congrArg (· + 1) (d.map_length f)))) := by
  simp only [finiteHeightVec_def, TauCeti.FiniteSlopeData.map_initialHeight, map_add,
    TauCeti.map_prefixSum, Fin.val_cast]
  congr 1
  have hslope : (d.map f).slope = (fun j ↦ f (d.slope j)) ∘ Fin.cast (d.map_length f) := by
    funext i
    exact d.map_slope f i
  rw [hslope, prefixSum_comp_cast (d.map_length f) (fun j ↦ f (d.slope j)) k]

/-- If every slope of `d` is nonnegative, then `finiteHeightVec d` is monotone (nondecreasing). -/
theorem finiteHeightVec_monotone_of_nonneg [Preorder Γ] [AddCommMonoid Γ] [IsOrderedAddMonoid Γ]
    (d : TauCeti.FiniteSlopeData Γ) (h : ∀ i, 0 ≤ d.slope i) :
    Monotone (finiteHeightVec d) := by
  intro i j hij
  simp only [finiteHeightVec_def]
  exact add_le_add_right (TauCeti.monotone_prefixSum h hij) d.initialHeight

/-- If every slope of `d` is nonpositive, then `finiteHeightVec d` is antitone (nonincreasing). -/
theorem finiteHeightVec_antitone_of_nonpos [Preorder Γ] [AddCommMonoid Γ] [IsOrderedAddMonoid Γ]
    (d : TauCeti.FiniteSlopeData Γ) (h : ∀ i, d.slope i ≤ 0) :
    Antitone (finiteHeightVec d) := by
  refine Fin.antitone_iff_succ_le.mpr fun k ↦ ?_
  rw [finiteHeightVec_succ]
  simpa only [add_zero] using add_le_add_right (h k) (finiteHeightVec d k.castSucc)

/-- Over a cancellative commutative monoid, two slope data presentations with the same anchor,
length, and active height vector are equal. -/
theorem finiteHeightVec_injective [Preorder Γ] [AddCancelCommMonoid Γ]
    {d e : TauCeti.FiniteSlopeData Γ} (hs : d.start = e.start) (hl : d.length = e.length)
    (h : ∀ k : Fin (d.length + 1),
      finiteHeightVec d k = finiteHeightVec e (k.cast (congrArg (· + 1) hl))) :
    d = e := by
  refine TauCeti.FiniteSlopeData.ext_of_slope hs ?_ hl ?_
  · simpa [finiteHeightVec_zero] using h 0
  · intro i
    have hsucc := h i.succ
    have hcast := h i.castSucc
    have hsucc' : i.succ.cast (congrArg (· + 1) hl) = (i.cast hl).succ := by
      ext; simp
    have hcast' : i.castSucc.cast (congrArg (· + 1) hl) = (i.cast hl).castSucc := by
      ext; simp
    rw [hsucc', finiteHeightVec_succ, finiteHeightVec_succ] at hsucc
    rw [hcast'] at hcast
    rw [hcast] at hsucc
    exact add_left_cancel hsucc

/-- Equivalence characterizing equality of two `FiniteSlopeData` objects with matching anchor and
length via their active height vectors. -/
theorem finiteHeightVec_eq_iff [Preorder Γ] [AddCancelCommMonoid Γ]
    {d e : TauCeti.FiniteSlopeData Γ} (hs : d.start = e.start) (hl : d.length = e.length) :
    (∀ k : Fin (d.length + 1),
      finiteHeightVec d k = finiteHeightVec e (k.cast (congrArg (· + 1) hl))) ↔ d = e := by
  refine ⟨finiteHeightVec_injective hs hl, fun hde k ↦ ?_⟩
  subst hde
  rfl

end ActiveHeightVec

/-! ### 2. Discrete first/second differences and convexity of `heights` -/

section DiscreteConvexity

variable {Γ : Type*}

/-- First forward difference of `d.heights` on the active domain equals the corresponding slope. -/
theorem finiteSlopeData_heights_firstDiff_eq [AddCommGroup Γ] [PartialOrder Γ]
    (d : TauCeti.FiniteSlopeData Γ) {k : ℕ} (hk : k < d.length) :
    (d.heights (d.start + (k + 1))).untop₀ - (d.heights (d.start + k)).untop₀ =
      d.slope ⟨k, hk⟩ := by
  rw [finiteSlopeData_untop₀_heights_start_add d (Nat.succ_le_of_lt hk),
    finiteSlopeData_untop₀_heights_start_add d (Nat.le_of_lt hk),
    TauCeti.prefixSum_succ hk, ← add_assoc, add_sub_cancel_left]

/-- Exact formula for the discrete second difference of `d.heights`: it equals the difference
of consecutive slopes `d.slope (k + 1) - d.slope k`. -/
theorem finiteSlopeData_heights_secondDiff_eq [AddCommGroup Γ] [PartialOrder Γ]
    (d : TauCeti.FiniteSlopeData Γ) {k : ℕ} (hk : k + 2 ≤ d.length) :
    ((d.heights (d.start + (k + 2))).untop₀ - (d.heights (d.start + (k + 1))).untop₀) -
      ((d.heights (d.start + (k + 1))).untop₀ - (d.heights (d.start + k)).untop₀) =
      d.slope ⟨k + 1, by omega⟩ - d.slope ⟨k, by omega⟩ := by
  rw [finiteSlopeData_heights_firstDiff_eq d (k := k + 1) (by omega),
    finiteSlopeData_heights_firstDiff_eq d (k := k) (by omega)]

/-- The discrete second difference of `d.heights` is nonnegative throughout the active domain. -/
theorem finiteSlopeData_heights_secondDiff_nonneg [AddCommGroup Γ] [PartialOrder Γ]
    [IsOrderedAddMonoid Γ] (d : TauCeti.FiniteSlopeData Γ) {k : ℕ} (hk : k + 2 ≤ d.length) :
    0 ≤ ((d.heights (d.start + (k + 2))).untop₀ - (d.heights (d.start + (k + 1))).untop₀) -
      ((d.heights (d.start + (k + 1))).untop₀ - (d.heights (d.start + k)).untop₀) := by
  rw [finiteSlopeData_heights_secondDiff_eq d hk]
  exact sub_nonneg.mpr (d.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k)))

/-- The discrete second difference at `k` is strictly positive iff the slope strictly increases
from step `k` to step `k + 1`. -/
theorem finiteSlopeData_heights_secondDiff_pos_iff [AddCommGroup Γ] [PartialOrder Γ]
    [IsOrderedAddMonoid Γ] (d : TauCeti.FiniteSlopeData Γ) {k : ℕ} (hk : k + 2 ≤ d.length) :
    0 < ((d.heights (d.start + (k + 2))).untop₀ - (d.heights (d.start + (k + 1))).untop₀) -
      ((d.heights (d.start + (k + 1))).untop₀ - (d.heights (d.start + k)).untop₀) ↔
      d.slope ⟨k, by omega⟩ < d.slope ⟨k + 1, by omega⟩ := by
  rw [finiteSlopeData_heights_secondDiff_eq d hk, sub_pos]

/-- Discrete midpoint convexity of real-valued heights. -/
theorem finiteSlopeData_heights_midpoint_le (d : TauCeti.FiniteSlopeData ℝ) {k : ℕ}
    (hk : k + 2 ≤ d.length) :
    (d.heights (d.start + (k + 1))).untop₀ ≤
      ((d.heights (d.start + k)).untop₀ + (d.heights (d.start + (k + 2))).untop₀) / 2 := by
  have h := finiteSlopeData_heights_secondDiff_nonneg d hk
  linarith

/-- Telescoping sum of all discrete second differences equals the total slope increment
`d.slope (d.length - 1) - d.slope 0`. -/
theorem finiteSlopeData_heights_secondDiff_sum [AddCommGroup Γ] [PartialOrder Γ]
    (d : TauCeti.FiniteSlopeData Γ) (hl : 1 ≤ d.length) :
    ∑ k : Fin (d.length - 1),
      (((d.heights (d.start + (k.val + 2))).untop₀ -
          (d.heights (d.start + (k.val + 1))).untop₀) -
        ((d.heights (d.start + (k.val + 1))).untop₀ -
          (d.heights (d.start + k.val)).untop₀)) =
      d.slope ⟨d.length - 1, by omega⟩ - d.slope ⟨0, by omega⟩ := by
  have hlen : d.length - 1 + 1 = d.length := by omega
  let f : Fin (d.length - 1 + 1) → Γ := fun i ↦ d.slope (i.cast hlen)
  have hsum :
      ∑ k : Fin (d.length - 1),
        (((d.heights (d.start + (k.val + 2))).untop₀ -
            (d.heights (d.start + (k.val + 1))).untop₀) -
          ((d.heights (d.start + (k.val + 1))).untop₀ -
            (d.heights (d.start + k.val)).untop₀)) =
        ∑ k : Fin (d.length - 1), (f k.succ - f k.castSucc) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [finiteSlopeData_heights_secondDiff_eq d (by omega)]
    rfl
  rw [hsum, sum_telescoping_fin]
  rfl

/-- `WithTop`-valued additive discrete convexity of `d.heights` over any ordered commutative
monoid. -/
theorem finiteSlopeData_heights_add_le [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedAddMonoid Γ]
    (d : TauCeti.FiniteSlopeData Γ) {k : ℕ} (hk : k + 2 ≤ d.length) :
    d.heights (d.start + (k + 1)) + d.heights (d.start + (k + 1)) ≤
      d.heights (d.start + k) + d.heights (d.start + (k + 2)) := by
  rw [d.heights_start_add (by omega), d.heights_start_add (by omega),
    d.heights_start_add (by omega), ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
  rw [TauCeti.prefixSum_succ (by omega : k + 1 < d.length),
    TauCeti.prefixSum_succ (by omega : k < d.length)]
  have hsl : d.slope ⟨k, by omega⟩ ≤ d.slope ⟨k + 1, by omega⟩ :=
    d.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))
  have h1 :
      d.initialHeight + (TauCeti.prefixSum k d.slope + d.slope ⟨k, by omega⟩) +
        (d.initialHeight + (TauCeti.prefixSum k d.slope + d.slope ⟨k, by omega⟩)) =
      (d.initialHeight + TauCeti.prefixSum k d.slope) +
        (d.initialHeight + (TauCeti.prefixSum k d.slope + d.slope ⟨k, by omega⟩)) +
        d.slope ⟨k, by omega⟩ := by
    ac_rfl
  have h2 :
      d.initialHeight + TauCeti.prefixSum k d.slope +
        (d.initialHeight + (TauCeti.prefixSum k d.slope + d.slope ⟨k, by omega⟩ +
          d.slope ⟨k + 1, by omega⟩)) =
      (d.initialHeight + TauCeti.prefixSum k d.slope) +
        (d.initialHeight + (TauCeti.prefixSum k d.slope + d.slope ⟨k, by omega⟩)) +
        d.slope ⟨k + 1, by omega⟩ := by
    ac_rfl
  rw [h1, h2]
  exact add_le_add_right hsl _

/-- Discrete log-convexity of exponential heights: `(exp h_{k+1})^2 ≤ exp h_k * exp h_{k+2}`. -/
theorem finiteSlopeData_expHeights_logConvex (d : TauCeti.FiniteSlopeData ℝ) {k : ℕ}
    (hk : k + 2 ≤ d.length) :
    (Real.exp (d.heights (d.start + (k + 1))).untop₀) ^ 2 ≤
      Real.exp (d.heights (d.start + k)).untop₀ *
        Real.exp (d.heights (d.start + (k + 2))).untop₀ := by
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h := finiteSlopeData_heights_secondDiff_nonneg d hk
  linarith

end DiscreteConvexity

/-! ### 3. Slope majorization, height comparison, and Karamata product inequalities -/

section MajorizationKaramata

/-- Weak supermajorization of monotone slopes is equivalent to pointwise comparison of the
associated Newton polygon heights when lengths and initial heights coincide. -/
theorem slopeData_weaklySupermajorizedBy_iff_heights_le
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hinit : d.initialHeight = e.initialHeight) :
    TauCeti.WeaklySupermajorizedBy d.slope (e.slope ∘ Fin.cast hl) ↔
      ∀ k : ℕ, k ≤ d.length → e.heights (e.start + k) ≤ d.heights (d.start + k) := by
  have hd_sort : TauCeti.incSort d.slope = d.slope :=
    TauCeti.incSort_eq_self_of_monotone d.monotone
  have he_sort : TauCeti.incSort (e.slope ∘ Fin.cast hl) = e.slope ∘ Fin.cast hl :=
    TauCeti.incSort_eq_self_of_monotone (e.monotone.comp (fin_cast_monotone hl))
  rw [TauCeti.weaklySupermajorizedBy_iff, hd_sort, he_sort]
  constructor
  · intro h k hk
    rw [e.heights_start_add (hl ▸ hk), d.heights_start_add hk, WithTop.coe_le_coe, hinit]
    have hpk := h k
    rw [prefixSum_comp_cast hl e.slope k] at hpk
    exact add_le_add_right hpk e.initialHeight
  · intro h k
    have hmin : min k d.length ≤ d.length := Nat.min_le_right k d.length
    have hk' := h (min k d.length) hmin
    rw [e.heights_start_add (hl ▸ hmin), d.heights_start_add hmin, WithTop.coe_le_coe, hinit,
      add_le_add_iff_left] at hk'
    have hmin_eq : min k e.length = min k d.length := by rw [hl]
    rw [prefixSum_comp_cast hl e.slope k, ← TauCeti.prefixSum_min k d.slope,
      ← TauCeti.prefixSum_min k e.slope, hmin_eq]
    exact hk'

/-- Strong majorization of monotone slopes is equivalent to pointwise height domination together
with equality of right-endpoint heights. -/
theorem slopeData_majorizedBy_iff_heights_le_and_endpoint_eq
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hinit : d.initialHeight = e.initialHeight) :
    TauCeti.MajorizedBy d.slope (e.slope ∘ Fin.cast hl) ↔
      (∀ k : ℕ, k ≤ d.length → e.heights (e.start + k) ≤ d.heights (d.start + k)) ∧
        e.heights (e.start + e.length) = d.heights (d.start + d.length) := by
  rw [TauCeti.majorizedBy_def,
    slopeData_weaklySupermajorizedBy_iff_heights_le d e hl hinit]
  refine and_congr_right fun _ ↦ ?_
  rw [e.heights_start_add_length, d.heights_start_add_length, WithTop.coe_eq_coe, hinit,
    add_right_inj, Function.comp_def, sum_comp_cast hl e.slope, eq_comm]

/-- Weak supermajorization of slopes together with `e.initialHeight ≤ d.initialHeight` yields
pointwise domination of Newton polygon heights on the active domain. -/
theorem slopeData_majorized_heights_le
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hinit : e.initialHeight ≤ d.initialHeight)
    (hmaj : TauCeti.WeaklySupermajorizedBy d.slope (e.slope ∘ Fin.cast hl)) :
    ∀ k : ℕ, k ≤ d.length → e.heights (e.start + k) ≤ d.heights (d.start + k) := by
  have hd_sort : TauCeti.incSort d.slope = d.slope :=
    TauCeti.incSort_eq_self_of_monotone d.monotone
  have he_sort : TauCeti.incSort (e.slope ∘ Fin.cast hl) = e.slope ∘ Fin.cast hl :=
    TauCeti.incSort_eq_self_of_monotone (e.monotone.comp (fin_cast_monotone hl))
  rw [TauCeti.weaklySupermajorizedBy_iff, hd_sort, he_sort] at hmaj
  intro k hk
  rw [e.heights_start_add (hl ▸ hk), d.heights_start_add hk, WithTop.coe_le_coe]
  have hpk := hmaj k
  rw [prefixSum_comp_cast hl e.slope k] at hpk
  exact add_le_add hinit hpk

/-- Real-valued (`WithTop.untop₀`) height domination under slope weak supermajorization. -/
theorem slopeData_majorized_untop₀_heights_le
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hinit : e.initialHeight ≤ d.initialHeight)
    (hmaj : TauCeti.WeaklySupermajorizedBy d.slope (e.slope ∘ Fin.cast hl)) :
    ∀ k : ℕ, k ≤ d.length →
      (e.heights (e.start + k)).untop₀ ≤ (d.heights (d.start + k)).untop₀ := by
  intro k hk
  have h := slopeData_majorized_heights_le d e hl hinit hmaj k hk
  rw [e.heights_start_add (hl ▸ hk), d.heights_start_add hk, WithTop.coe_le_coe] at h
  rw [finiteSlopeData_untop₀_heights_start_add e (hl ▸ hk),
    finiteSlopeData_untop₀_heights_start_add d hk]
  exact h

/-- Corollary of `slopeData_majorized_heights_le` for strong majorization `MajorizedBy`. -/
theorem slopeData_heights_le_of_majorizedBy
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hinit : e.initialHeight ≤ d.initialHeight)
    (hmaj : TauCeti.MajorizedBy d.slope (e.slope ∘ Fin.cast hl)) :
    ∀ k : ℕ, k ≤ d.length → e.heights (e.start + k) ≤ d.heights (d.start + k) :=
  slopeData_majorized_heights_le d e hl hinit hmaj.weaklySupermajorizedBy

/-- Pointwise dominance of active height vectors under slope weak supermajorization. -/
theorem slopeData_finiteHeightVec_le
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hinit : e.initialHeight ≤ d.initialHeight)
    (hmaj : TauCeti.WeaklySupermajorizedBy d.slope (e.slope ∘ Fin.cast hl))
    (k : Fin (d.length + 1)) :
    finiteHeightVec e (k.cast (congrArg (· + 1) hl)) ≤ finiteHeightVec d k := by
  rw [finiteHeightVec_eq_untop₀_heights, finiteHeightVec_eq_untop₀_heights, Fin.val_cast]
  exact slopeData_majorized_untop₀_heights_le d e hl hinit hmaj k (Nat.le_of_lt_succ k.isLt)

/-- Karamata product inequality on nonnegative slopes under weak supermajorization. -/
theorem slopeData_slope_karamataProd_le
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hmaj : TauCeti.WeaklySupermajorizedBy d.slope (e.slope ∘ Fin.cast hl))
    (he : ∀ i, 0 ≤ e.slope i) :
    ∏ i, e.slope i ≤ ∏ i, d.slope i := by
  have h := Convex.prod_le_prod_of_weaklySupermajorizedBy_nonneg hmaj
    (fun i ↦ he (Fin.cast hl i))
  simpa only [Function.comp_apply, prod_comp_cast hl e.slope] using h

/-- Karamata product inequality on nonnegative slopes under strong majorization. -/
theorem slopeData_slope_karamataProd_le_of_majorizedBy
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hmaj : TauCeti.MajorizedBy d.slope (e.slope ∘ Fin.cast hl))
    (he : ∀ i, 0 ≤ e.slope i) :
    ∏ i, e.slope i ≤ ∏ i, d.slope i := by
  have h := Convex.prod_le_prod_of_majorizedBy_nonneg hmaj (fun i ↦ he (Fin.cast hl i))
  simpa only [Function.comp_apply, prod_comp_cast hl e.slope] using h

/-- Equality characterization in Karamata's slope product inequality for strictly positive
monotone slopes under majorization. -/
theorem slopeData_slope_karamataProd_eq_iff
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hmaj : TauCeti.MajorizedBy d.slope (e.slope ∘ Fin.cast hl))
    (he : ∀ i, 0 < e.slope i) :
    ∏ i, e.slope i = ∏ i, d.slope i ↔ d.slope = e.slope ∘ Fin.cast hl := by
  have h := Convex.prod_eq_prod_iff_eq_of_monotone_of_majorizedBy hmaj d.monotone
    (e.monotone.comp (fin_cast_monotone hl)) (fun i ↦ he (Fin.cast hl i))
  simpa only [Function.comp_apply, prod_comp_cast hl e.slope] using h

/-- Majorization preserves strict positivity of slopes, via symmetric convex-set membership. -/
theorem slopeData_slope_pos_of_majorizedBy
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hmaj : TauCeti.MajorizedBy d.slope (e.slope ∘ Fin.cast hl))
    (he : ∀ i, 0 < e.slope i) :
    ∀ i, 0 < d.slope i := by
  have hconv : Convex ℝ {x : Fin d.length → ℝ | ∀ i, 0 < x i} := by
    intro x hx y hy a b ha hb hab i
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy i
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : 0 < a * x i := mul_pos ha_pos (hx i)
      have h2 : 0 ≤ b * y i := mul_nonneg hb (le_of_lt (hy i))
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using add_pos_of_pos_of_nonneg h1 h2
  exact hmaj.mem_of_convex_of_isSymmetricSet hconv TauCeti.isSymmetricSet_pos
    (fun i ↦ he (Fin.cast hl i))

/-- Strict convex-sum inequality for exponential slopes under proper majorization. -/
theorem slopeData_expSlope_sum_lt_of_majorizedBy
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hmaj : TauCeti.MajorizedBy d.slope (e.slope ∘ Fin.cast hl))
    (hne : d.slope ≠ e.slope ∘ Fin.cast hl) :
    ∑ i, Real.exp (d.slope i) < ∑ i, Real.exp (e.slope i) := by
  have hdec_ne : TauCeti.decSort d.slope ≠ TauCeti.decSort (e.slope ∘ Fin.cast hl) := by
    intro heq
    apply hne
    have hinc : TauCeti.incSort d.slope = TauCeti.incSort (e.slope ∘ Fin.cast hl) := by
      rw [TauCeti.incSort_eq_decSort_rev, TauCeti.incSort_eq_decSort_rev, heq]
    rwa [TauCeti.incSort_eq_self_of_monotone d.monotone,
      TauCeti.incSort_eq_self_of_monotone (e.monotone.comp (fin_cast_monotone hl))] at hinc
  have hlt := hmaj.sum_comp_lt_of_strictConvexOn strictConvexOn_exp
    (fun _ ↦ Set.mem_univ _) hdec_ne
  simpa only [Function.comp_apply, sum_comp_cast hl (fun j ↦ Real.exp (e.slope j))] using hlt

/-- Karamata product inequality for exponential heights induced by slope weak supermajorization
and initial height comparison. -/
theorem slopeData_expHeights_karamataProd_le
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hinit : e.initialHeight ≤ d.initialHeight)
    (hmaj : TauCeti.WeaklySupermajorizedBy d.slope (e.slope ∘ Fin.cast hl)) :
    ∏ k : Fin (d.length + 1), Real.exp (e.heights (e.start + k)).untop₀ ≤
      ∏ k : Fin (d.length + 1), Real.exp (d.heights (d.start + k)).untop₀ := by
  have hle : (fun k : Fin (d.length + 1) ↦ Real.exp (e.heights (e.start + k)).untop₀) ≤
      (fun k : Fin (d.length + 1) ↦ Real.exp (d.heights (d.start + k)).untop₀) := fun k ↦
    Real.exp_le_exp.mpr
      (slopeData_majorized_untop₀_heights_le d e hl hinit hmaj k (Nat.le_of_lt_succ k.isLt))
  exact Convex.prod_le_prod_of_weaklySupermajorizedBy
    (TauCeti.WeaklySupermajorizedBy.of_le hle) (fun _ ↦ Real.exp_pos _)

/-- Strict Karamata product inequality for exponential heights whenever either initial height
strictly increases or the slope tuples differ. -/
theorem slopeData_expHeights_karamataProd_lt
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hinit : e.initialHeight ≤ d.initialHeight)
    (hmaj : TauCeti.WeaklySupermajorizedBy d.slope (e.slope ∘ Fin.cast hl))
    (hstrict : e.initialHeight < d.initialHeight ∨ d.slope ≠ e.slope ∘ Fin.cast hl) :
    ∏ k : Fin (d.length + 1), Real.exp (e.heights (e.start + k)).untop₀ <
      ∏ k : Fin (d.length + 1), Real.exp (d.heights (d.start + k)).untop₀ := by
  rw [← Real.exp_sum, ← Real.exp_sum]
  refine Real.exp_lt_exp.mpr ?_
  have hle : ∀ k : Fin (d.length + 1),
      (e.heights (e.start + k)).untop₀ ≤ (d.heights (d.start + k)).untop₀ := fun k ↦
    slopeData_majorized_untop₀_heights_le d e hl hinit hmaj k (Nat.le_of_lt_succ k.isLt)
  have hex : ∃ k : Fin (d.length + 1),
      (e.heights (e.start + k)).untop₀ < (d.heights (d.start + k)).untop₀ := by
    by_contra hnot
    push Not at hnot
    have heq : ∀ k : Fin (d.length + 1),
        (e.heights (e.start + k)).untop₀ = (d.heights (d.start + k)).untop₀ := fun k ↦
      le_antisymm (hle k) (hnot k)
    rcases hstrict with hlt_init | hne_slope
    · have h0 := heq 0
      simp only [Fin.val_zero, add_zero, TauCeti.FiniteSlopeData.heights_start,
        WithTop.untop₀_coe] at h0
      linarith
    · apply hne_slope
      funext i
      have h1 := heq i.succ
      have h0 := heq i.castSucc
      have hd_diff := finiteSlopeData_heights_firstDiff_eq d i.isLt
      have hi_lt : i.val < e.length := by omega
      have he_diff := finiteSlopeData_heights_firstDiff_eq e hi_lt
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h0
      have hsub :
          (d.heights (d.start + (i.val + 1))).untop₀ - (d.heights (d.start + i.val)).untop₀ =
            (e.heights (e.start + (i.val + 1))).untop₀ - (e.heights (e.start + i.val)).untop₀ := by
        rw [h1, h0]
      rw [hd_diff, he_diff] at hsub
      exact hsub
  rcases hex with ⟨k₀, hk₀⟩
  exact Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩

/-- Equality characterization for exponential height products when initial heights coincide. -/
theorem slopeData_expHeights_karamataProd_eq_iff
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hinit : d.initialHeight = e.initialHeight)
    (hmaj : TauCeti.WeaklySupermajorizedBy d.slope (e.slope ∘ Fin.cast hl)) :
    (∏ k : Fin (d.length + 1), Real.exp (e.heights (e.start + k)).untop₀ =
      ∏ k : Fin (d.length + 1), Real.exp (d.heights (d.start + k)).untop₀) ↔
      d.slope = e.slope ∘ Fin.cast hl := by
  constructor
  · intro heq
    by_contra hne
    have hlt := slopeData_expHeights_karamataProd_lt d e hl (le_of_eq hinit.symm) hmaj
      (Or.inr hne)
    exact ne_of_lt hlt heq
  · intro hslope
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1
    rw [finiteSlopeData_untop₀_heights_start_add e (hl ▸ Nat.le_of_lt_succ k.isLt),
      finiteSlopeData_untop₀_heights_start_add d (Nat.le_of_lt_succ k.isLt), hinit, hslope,
      prefixSum_comp_cast hl e.slope k]

/-- Non-pointwise Karamata product inequality directly on majorized nonnegative active height
vectors. -/
theorem slopeData_heights_karamataProd_le_of_majorizedBy
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hmaj : TauCeti.MajorizedBy (finiteHeightVec d)
      (finiteHeightVec e ∘ Fin.cast (congrArg (· + 1) hl)))
    (he : ∀ k, 0 ≤ finiteHeightVec e k) :
    ∏ k, finiteHeightVec e k ≤ ∏ k, finiteHeightVec d k := by
  have h := Convex.prod_le_prod_of_majorizedBy_nonneg hmaj
    (fun k ↦ he (Fin.cast (congrArg (· + 1) hl) k))
  simpa only [Function.comp_apply,
    prod_comp_cast (congrArg (· + 1) hl) (finiteHeightVec e)] using h

/-- Functoriality of weak supermajorization under nonnegative scalar multiplication realized via
`FiniteSlopeData.map`. -/
theorem slopeData_map_weaklySupermajorizedBy
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hmaj : TauCeti.WeaklySupermajorizedBy d.slope (e.slope ∘ Fin.cast hl))
    {c : ℝ} (hc : 0 ≤ c) (f : ℝ →+o ℝ) (hf : ∀ x, f x = c * x) :
    TauCeti.WeaklySupermajorizedBy (d.map f).slope
      ((e.map f).slope ∘ Fin.cast ((d.map_length f).trans (hl.trans (e.map_length f).symm))) := by
  have hscaled : TauCeti.WeaklySupermajorizedBy (c • d.slope) (c • (e.slope ∘ Fin.cast hl)) :=
    hmaj.smul hc
  have hd_eq : (d.map f).slope = (c • d.slope) ∘ Fin.cast (d.map_length f) := by
    funext i
    simp [TauCeti.FiniteSlopeData.map_slope, hf, smul_eq_mul]
  have he_eq :
      (e.map f).slope ∘ Fin.cast ((d.map_length f).trans (hl.trans (e.map_length f).symm)) =
        (c • (e.slope ∘ Fin.cast hl)) ∘ Fin.cast (d.map_length f) := by
    funext i
    simp [TauCeti.FiniteSlopeData.map_slope, hf, smul_eq_mul]
  rw [hd_eq, he_eq]
  rw [TauCeti.weaklySupermajorizedBy_iff] at hscaled ⊢
  intro k
  have hd_m : Monotone (c • d.slope) := fun i j hij ↦
    mul_le_mul_of_nonneg_left (d.monotone hij) hc
  have he_m : Monotone (c • (e.slope ∘ Fin.cast hl)) := fun i j hij ↦
    mul_le_mul_of_nonneg_left (e.monotone (fin_cast_monotone hl hij)) hc
  rw [TauCeti.incSort_eq_self_of_monotone (hd_m.comp (fin_cast_monotone (d.map_length f))),
    TauCeti.incSort_eq_self_of_monotone (he_m.comp (fin_cast_monotone (d.map_length f))),
    prefixSum_comp_cast (d.map_length f), prefixSum_comp_cast (d.map_length f)]
  simpa only [TauCeti.incSort_eq_self_of_monotone hd_m,
    TauCeti.incSort_eq_self_of_monotone he_m] using hscaled k

/-- Functoriality of strong majorization under nonnegative scalar multiplication realized via
`FiniteSlopeData.map`. -/
theorem slopeData_map_majorizedBy
    (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length)
    (hmaj : TauCeti.MajorizedBy d.slope (e.slope ∘ Fin.cast hl))
    {c : ℝ} (hc : 0 ≤ c) (f : ℝ →+o ℝ) (hf : ∀ x, f x = c * x) :
    TauCeti.MajorizedBy (d.map f).slope
      ((e.map f).slope ∘ Fin.cast ((d.map_length f).trans (hl.trans (e.map_length f).symm))) := by
  refine TauCeti.majorizedBy_def.mpr
    ⟨slopeData_map_weaklySupermajorizedBy d e hl hmaj.weaklySupermajorizedBy hc f hf, ?_⟩
  have hsum : ∑ i, d.slope i = ∑ i, e.slope (Fin.cast hl i) := hmaj.sum_eq
  calc
    ∑ i, (d.map f).slope i
        = ∑ i : Fin (d.map f).length, c * d.slope (i.cast (d.map_length f)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [d.map_slope f i, hf]
    _ = c * ∑ i, d.slope i := by
            rw [← Finset.mul_sum, sum_comp_cast (d.map_length f) d.slope]
    _ = c * ∑ i, e.slope (Fin.cast hl i) := by rw [hsum]
    _ = c * ∑ j, e.slope j := by rw [sum_comp_cast hl e.slope]
    _ = ∑ i, ((e.map f).slope ∘
          Fin.cast ((d.map_length f).trans (hl.trans (e.map_length f).symm))) i := by
            rw [Finset.mul_sum]
            rw [← sum_comp_cast ((d.map_length f).trans hl) (fun j ↦ c * e.slope j)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [TauCeti.FiniteSlopeData.map_slope, hf]

/-- Pointwise height comparison is preserved under any order-preserving additive map
`f : Γ →+o Γ'`. -/
theorem slopeData_map_heights_le {Γ Γ' : Type*} [Preorder Γ] [AddCommMonoid Γ]
    [Preorder Γ'] [AddCommMonoid Γ'] (d e : TauCeti.FiniteSlopeData Γ) (f : Γ →+o Γ')
    (hle : ∀ k : ℕ, k ≤ d.length → e.heights (e.start + k) ≤ d.heights (d.start + k)) :
    ∀ k : ℕ, k ≤ (d.map f).length →
      (e.map f).heights ((e.map f).start + k) ≤ (d.map f).heights ((d.map f).start + k) := by
  intro k hk
  rw [TauCeti.FiniteSlopeData.map_length] at hk
  rw [TauCeti.FiniteSlopeData.map_start, TauCeti.FiniteSlopeData.map_start,
    e.heights_map f, d.heights_map f]
  exact withTop_map_mono f.monotone' (hle k hk)

/-- Nonnegative scalar multiplication on real `FiniteSlopeData`, built via `FiniteSlopeData.map`. -/
def slopeDataScale (c : ℝ) (hc : 0 ≤ c) (d : TauCeti.FiniteSlopeData ℝ) :
    TauCeti.FiniteSlopeData ℝ :=
  d.map (nonnegMulOrderHom c hc)

@[simp]
theorem slopeDataScale_start (c : ℝ) (hc : 0 ≤ c) (d : TauCeti.FiniteSlopeData ℝ) :
    (slopeDataScale c hc d).start = d.start := by
  rw [slopeDataScale, TauCeti.FiniteSlopeData.map_start]

@[simp]
theorem slopeDataScale_initialHeight (c : ℝ) (hc : 0 ≤ c) (d : TauCeti.FiniteSlopeData ℝ) :
    (slopeDataScale c hc d).initialHeight = c * d.initialHeight := by
  rw [slopeDataScale, TauCeti.FiniteSlopeData.map_initialHeight]
  rfl

@[simp]
theorem slopeDataScale_length (c : ℝ) (hc : 0 ≤ c) (d : TauCeti.FiniteSlopeData ℝ) :
    (slopeDataScale c hc d).length = d.length := by
  rw [slopeDataScale, TauCeti.FiniteSlopeData.map_length]

@[simp]
theorem slopeDataScale_slope (c : ℝ) (hc : 0 ≤ c) (d : TauCeti.FiniteSlopeData ℝ)
    (i : Fin (slopeDataScale c hc d).length) :
    (slopeDataScale c hc d).slope i = c * d.slope (i.cast (slopeDataScale_length c hc d)) :=
  d.map_slope (nonnegMulOrderHom c hc) i

/-- Nonnegative scaling preserves slope majorization and pointwise height comparison. -/
theorem slopeData_scale_majorized_heights_le (d e : TauCeti.FiniteSlopeData ℝ)
    (hl : d.length = e.length) (hinit : e.initialHeight ≤ d.initialHeight)
    (hmaj : TauCeti.WeaklySupermajorizedBy d.slope (e.slope ∘ Fin.cast hl))
    {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.WeaklySupermajorizedBy (slopeDataScale c hc d).slope
        ((slopeDataScale c hc e).slope ∘
          Fin.cast ((slopeDataScale_length c hc d).trans
            (hl.trans (slopeDataScale_length c hc e).symm))) ∧
      ∀ k : ℕ, k ≤ (slopeDataScale c hc d).length →
        (slopeDataScale c hc e).heights ((slopeDataScale c hc e).start + k) ≤
          (slopeDataScale c hc d).heights ((slopeDataScale c hc d).start + k) := by
  refine ⟨slopeData_map_weaklySupermajorizedBy d e hl hmaj hc (nonnegMulOrderHom c hc)
    (fun _ ↦ rfl), ?_⟩
  exact slopeData_map_heights_le d e (nonnegMulOrderHom c hc)
    (slopeData_majorized_heights_le d e hl hinit hmaj)

/-- Sharpness witness for nonnegativity in Karamata's slope product inequality: for the signed
monotone slope tuples `![-1, -1, 2] ≺ ![-2, -1, 3]`, majorization and Newton polygon height
domination hold, yet `∏ d.slope = 2 < 6 = ∏ e.slope`, strictly reversing the nonnegative bound. -/
private theorem slopeData_karamataProd_signed_sharpness_witness :
    ∃ (d e : TauCeti.FiniteSlopeData ℝ) (hl : d.length = e.length),
      d.length = 3 ∧
      TauCeti.MajorizedBy d.slope (e.slope ∘ Fin.cast hl) ∧
      (∀ k : ℕ, k ≤ d.length → e.heights (e.start + k) ≤ d.heights (d.start + k)) ∧
      ∏ i, d.slope i = 2 ∧ ∏ i, e.slope i = 6 ∧ ∏ i, d.slope i < ∏ i, e.slope i := by
  let sd : Fin 3 → ℝ := ![-1, -1, 2]
  let se : Fin 3 → ℝ := ![-2, -1, 3]
  have hsd : Monotone sd :=
    Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [sd]
  have hse : Monotone se :=
    Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [se]
  let d : TauCeti.FiniteSlopeData ℝ :=
    { start := 0, initialHeight := 0, length := 3, slope := sd, monotone := hsd }
  let e : TauCeti.FiniteSlopeData ℝ :=
    { start := 0, initialHeight := 0, length := 3, slope := se, monotone := hse }
  have hmaj : TauCeti.MajorizedBy d.slope (e.slope ∘ Fin.cast rfl) := by
    refine TauCeti.majorizedBy_def.mpr ⟨?_, ?_⟩
    · rw [TauCeti.weaklySupermajorizedBy_iff_forall_fin,
        TauCeti.incSort_eq_self_of_monotone d.monotone,
        TauCeti.incSort_eq_self_of_monotone (e.monotone.comp (fin_cast_monotone rfl))]
      intro k
      fin_cases k
      · change ∑ i ∈ Finset.Iic (0 : Fin 3), se i ≤ ∑ i ∈ Finset.Iic (0 : Fin 3), sd i
        rw [show Finset.Iic (0 : Fin 3) = {0} by decide]
        norm_num [sd, se]
      · change ∑ i ∈ Finset.Iic (1 : Fin 3), se i ≤ ∑ i ∈ Finset.Iic (1 : Fin 3), sd i
        rw [show Finset.Iic (1 : Fin 3) = {0, 1} by decide]
        rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        norm_num [sd, se]
      · change ∑ i ∈ Finset.Iic (2 : Fin 3), se i ≤ ∑ i ∈ Finset.Iic (2 : Fin 3), sd i
        rw [show Finset.Iic (2 : Fin 3) = Finset.univ by decide]
        simp only [Fin.sum_univ_three]
        norm_num [sd, se]
    · change ∑ i : Fin 3, sd i = ∑ i : Fin 3, se i
      simp only [Fin.sum_univ_three]
      norm_num [sd, se]
  have hprod_d : ∏ i, d.slope i = 2 := by
    change ∏ i : Fin 3, sd i = 2
    simp only [Fin.prod_univ_three]
    norm_num [sd]
  have hprod_e : ∏ i, e.slope i = 6 := by
    change ∏ i : Fin 3, se i = 6
    simp only [Fin.prod_univ_three]
    norm_num [se]
  exact ⟨d, e, rfl, rfl, hmaj,
    slopeData_heights_le_of_majorizedBy d e rfl le_rfl hmaj,
    hprod_d, hprod_e, by linarith⟩

end MajorizationKaramata

/-! ### 4. Integer-anchored slope data, affine shifts, translation, and witnesses -/

section IntSlopeData

/-- Add the affine function `n ↦ c + m * n` to the height sequence represented by integer-anchored
slope data `d : TauCeti.IntFiniteSlopeData ℝ`, shifting every unit slope by `m` and adjusting
the initial height by `c + m * d.start`. -/
def intSlopeDataAddAffine (d : TauCeti.IntFiniteSlopeData ℝ) (c m : ℝ) :
    TauCeti.IntFiniteSlopeData ℝ where
  start := d.start
  initialHeight := d.initialHeight + (c + m * (d.start : ℝ))
  length := d.length
  slope i := d.slope i + m
  monotone := fun _ _ hij ↦ add_le_add_left (d.monotone hij) m

@[simp]
theorem intSlopeDataAddAffine_start (d : TauCeti.IntFiniteSlopeData ℝ) (c m : ℝ) :
    (intSlopeDataAddAffine d c m).start = d.start := by
  rw [intSlopeDataAddAffine]

@[simp]
theorem intSlopeDataAddAffine_initialHeight (d : TauCeti.IntFiniteSlopeData ℝ) (c m : ℝ) :
    (intSlopeDataAddAffine d c m).initialHeight = d.initialHeight + (c + m * (d.start : ℝ)) := by
  rw [intSlopeDataAddAffine]

@[simp]
theorem intSlopeDataAddAffine_length (d : TauCeti.IntFiniteSlopeData ℝ) (c m : ℝ) :
    (intSlopeDataAddAffine d c m).length = d.length := by
  rw [intSlopeDataAddAffine]

@[simp]
theorem intSlopeDataAddAffine_slope (d : TauCeti.IntFiniteSlopeData ℝ) (c m : ℝ)
    (i : Fin (intSlopeDataAddAffine d c m).length) :
    (intSlopeDataAddAffine d c m).slope i =
      d.slope (i.cast (intSlopeDataAddAffine_length d c m)) + m := by
  simp only [intSlopeDataAddAffine]
  congr 1

/-- Exact height formula for `intSlopeDataAddAffine`: for every integer `n`, the new height is
`d.heights n + (c + m * n)`. -/
@[simp]
theorem intSlopeDataAddAffine_heights (d : TauCeti.IntFiniteSlopeData ℝ) (c m : ℝ) (n : ℤ) :
    (intSlopeDataAddAffine d c m).heights n =
      d.heights n + ((c + m * (n : ℝ) : ℝ) : WithTop ℝ) := by
  by_cases hdom : d.start ≤ n ∧ n ≤ d.start + d.length
  · rcases hdom with ⟨hlo, hhi⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, n = d.start + j :=
      ⟨(n - d.start).toNat, by omega⟩
    have hjle : j ≤ d.length := by omega
    subst hj
    have h1 := (intSlopeDataAddAffine d c m).heights_start_add j
    rw [intSlopeDataAddAffine_start] at h1
    rw [h1, d.heights_start_add j]
    have h2 := (intSlopeDataAddAffine d c m).toFiniteSlopeData.heights_start_add (k := j)
      (by simpa using hjle)
    have h3 := d.toFiniteSlopeData.heights_start_add (k := j) (by simpa using hjle)
    simp only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_start, zero_add] at h2 h3
    rw [h2, h3, ← WithTop.coe_add, WithTop.coe_eq_coe]
    simp only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_initialHeight,
      intSlopeDataAddAffine_initialHeight]
    have hslope_d :
        d.toFiniteSlopeData.slope = d.slope ∘ Fin.cast d.toFiniteSlopeData_length := by
      funext i
      exact d.toFiniteSlopeData_slope i
    have hslope_a :
        (intSlopeDataAddAffine d c m).toFiniteSlopeData.slope =
          (fun i : Fin d.length ↦ d.slope i + m) ∘
            Fin.cast ((intSlopeDataAddAffine d c m).toFiniteSlopeData_length.trans
              (intSlopeDataAddAffine_length d c m)) := by
      funext i
      simp [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_slope]
    rw [hslope_d, hslope_a, prefixSum_comp_cast, prefixSum_comp_cast]
    have hadd : TauCeti.prefixSum j (fun i : Fin d.length ↦ d.slope i + m) =
        TauCeti.prefixSum j d.slope + TauCeti.prefixSum j (fun _ : Fin d.length ↦ m) :=
      TauCeti.prefixSum_add j d.slope (fun _ : Fin d.length ↦ m)
    have hconst : TauCeti.prefixSum j (fun _ : Fin d.length ↦ m) = m * (j : ℝ) := by
      have hrange :
          TauCeti.prefixSum j (fun _ : Fin d.length ↦ m) =
            ∑ _ ∈ Finset.range (min j d.length), m :=
        TauCeti.prefixSum_eq_sum_range j (fun _ : ℕ ↦ m)
      rw [hrange, Nat.min_eq_left hjle, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_comm]
    rw [hadd, hconst]
    push_cast
    ring
  · have htop1 : d.heights n = ⊤ :=
      d.heights_eq_top_iff.mpr (by omega)
    have htop2 : (intSlopeDataAddAffine d c m).heights n = ⊤ :=
      (intSlopeDataAddAffine d c m).heights_eq_top_iff.mpr (by
        simp only [intSlopeDataAddAffine_start, intSlopeDataAddAffine_length]; omega)
    rw [htop1, htop2, WithTop.top_add]

/-- Commutation law between affine height shifts and integer anchor translations. -/
@[simp]
theorem intSlopeDataAddAffine_translate (d : TauCeti.IntFiniteSlopeData ℝ) (c m : ℝ) (k : ℤ) :
    (intSlopeDataAddAffine d c m).translate k =
      intSlopeDataAddAffine (d.translate k) (c - m * (k : ℝ)) m := by
  refine TauCeti.IntFiniteSlopeData.ext (by simp) ?_
  refine TauCeti.FiniteSlopeData.ext_of_slope (by simp) ?_ (by simp) ?_
  · simp only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_initialHeight,
      TauCeti.IntFiniteSlopeData.translate_initialHeight,
      intSlopeDataAddAffine_initialHeight, TauCeti.IntFiniteSlopeData.translate_start]
    push_cast
    ring
  · intro i
    simp

/-- Combined translation and affine-shift height formula: translating `intSlopeDataAddAffine d c m`
by `k` evaluates at `n` to `d.heights (n - k) + (c + m * (n - k))`. -/
theorem intSlopeData_translate_heights_affine (d : TauCeti.IntFiniteSlopeData ℝ) (c m : ℝ)
    (k n : ℤ) :
    ((intSlopeDataAddAffine d c m).translate k).heights n =
      d.heights (n - k) + ((c + m * ((n - k : ℤ) : ℝ) : ℝ) : WithTop ℝ) := by
  rw [TauCeti.IntFiniteSlopeData.heights_translate, intSlopeDataAddAffine_heights]

/-- Integer-anchored height domination from weak supermajorization of relative slopes. -/
theorem intSlopeData_toFiniteSlopeData_majorized_heights_le
    (d e : TauCeti.IntFiniteSlopeData ℝ) (hl : d.length = e.length)
    (hinit : e.initialHeight ≤ d.initialHeight)
    (hmaj : TauCeti.WeaklySupermajorizedBy d.slope (e.slope ∘ Fin.cast hl)) :
    ∀ k : ℕ, k ≤ d.length → e.heights (e.start + k) ≤ d.heights (d.start + k) := by
  intro k hk
  rw [e.heights_start_add k, d.heights_start_add k]
  have hl' : d.toFiniteSlopeData.length = e.toFiniteSlopeData.length :=
    d.toFiniteSlopeData_length.trans (hl.trans e.toFiniteSlopeData_length.symm)
  have hinit' : e.toFiniteSlopeData.initialHeight ≤ d.toFiniteSlopeData.initialHeight := by
    simpa only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_initialHeight] using hinit
  have hmaj' := weaklySupermajorizedBy_toFiniteSlopeData d e hl hmaj
  have h := slopeData_majorized_heights_le d.toFiniteSlopeData e.toFiniteSlopeData hl' hinit'
    hmaj' k (by simpa only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_length] using hk)
  simpa only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_start, zero_add] using h

/-- Translating integer-anchored slope data leaves every discrete second difference invariant. -/
theorem intSlopeData_translate_secondDiff (d : TauCeti.IntFiniteSlopeData ℝ) (t : ℤ) (k : ℕ) :
    ((((d.translate t).heights ((d.translate t).start + (k + 2 : ℕ))).untop₀ -
        ((d.translate t).heights ((d.translate t).start + (k + 1 : ℕ))).untop₀) -
      (((d.translate t).heights ((d.translate t).start + (k + 1 : ℕ))).untop₀ -
        ((d.translate t).heights ((d.translate t).start + k)).untop₀)) =
      ((d.heights (d.start + (k + 2 : ℕ))).untop₀ -
        (d.heights (d.start + (k + 1 : ℕ))).untop₀) -
      ((d.heights (d.start + (k + 1 : ℕ))).untop₀ -
        (d.heights (d.start + k)).untop₀) := by
  simp only [TauCeti.IntFiniteSlopeData.heights_start_add,
    TauCeti.IntFiniteSlopeData.toFiniteSlopeData_translate]

/-- Adding an affine function `n ↦ c + m * n` preserves every discrete second difference. -/
theorem intSlopeDataAddAffine_secondDiff (d : TauCeti.IntFiniteSlopeData ℝ) (c m : ℝ) {k : ℕ}
    (hk : k + 2 ≤ d.length) :
    ((((intSlopeDataAddAffine d c m).heights
          ((intSlopeDataAddAffine d c m).start + (k + 2 : ℕ))).untop₀ -
        ((intSlopeDataAddAffine d c m).heights
          ((intSlopeDataAddAffine d c m).start + (k + 1 : ℕ))).untop₀) -
      (((intSlopeDataAddAffine d c m).heights
          ((intSlopeDataAddAffine d c m).start + (k + 1 : ℕ))).untop₀ -
        ((intSlopeDataAddAffine d c m).heights
          ((intSlopeDataAddAffine d c m).start + k)).untop₀)) =
      ((d.heights (d.start + (k + 2 : ℕ))).untop₀ -
        (d.heights (d.start + (k + 1 : ℕ))).untop₀) -
      ((d.heights (d.start + (k + 1 : ℕ))).untop₀ -
        (d.heights (d.start + k)).untop₀) := by
  simp only [TauCeti.IntFiniteSlopeData.heights_start_add]
  have h1 := finiteSlopeData_heights_secondDiff_eq
    (intSlopeDataAddAffine d c m).toFiniteSlopeData (k := k) (by simpa using hk)
  have h2 := finiteSlopeData_heights_secondDiff_eq d.toFiniteSlopeData (k := k)
    (by simpa using hk)
  simp only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_start, zero_add] at h1 h2
  rw [h1, h2]
  simp only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_slope, intSlopeDataAddAffine_slope,
    Fin.cast_mk]
  ring

/-- Concrete non-degenerate witness on `IntFiniteSlopeData ℝ` with negative anchor `start = -1`
and `length = 3`, comparing quadratic slopes `![3, 5, 7]` against flatter slopes `![4, 5, 6]`:
certifies majorization, global pointwise height domination on `ℤ`, strict Karamata slope
product inequality (`105 < 120`), strict exponential-height product inequality, and strictly
positive discrete second differences throughout the active domain. -/
private theorem quadraticIntSlope_karamata_witness :
    ∃ (d e : TauCeti.IntFiniteSlopeData ℝ) (hl : d.length = e.length),
      d.start = -1 ∧ e.start = -1 ∧ d.initialHeight = 0 ∧ e.initialHeight = 0 ∧
      d.length = 3 ∧
      TauCeti.MajorizedBy d.slope (e.slope ∘ Fin.cast hl) ∧
      (∀ n : ℤ, e.heights n ≤ d.heights n) ∧
      (∏ i, e.slope i = 105 ∧ ∏ i, d.slope i = 120 ∧ ∏ i, e.slope i < ∏ i, d.slope i) ∧
      (∏ k : Fin (d.length + 1), Real.exp (e.heights (e.start + k)).untop₀ <
        ∏ k : Fin (d.length + 1), Real.exp (d.heights (d.start + k)).untop₀) ∧
      (∀ k : ℕ, k + 2 ≤ d.length →
        0 < ((d.heights (d.start + (k + 2 : ℕ))).untop₀ -
              (d.heights (d.start + (k + 1 : ℕ))).untop₀) -
            ((d.heights (d.start + (k + 1 : ℕ))).untop₀ -
              (d.heights (d.start + k)).untop₀)) ∧
      (∀ k : ℕ, k + 2 ≤ e.length →
        0 < ((e.heights (e.start + (k + 2 : ℕ))).untop₀ -
              (e.heights (e.start + (k + 1 : ℕ))).untop₀) -
            ((e.heights (e.start + (k + 1 : ℕ))).untop₀ -
              (e.heights (e.start + k)).untop₀)) := by
  let sd : Fin 3 → ℝ := ![4, 5, 6]
  let se : Fin 3 → ℝ := ![3, 5, 7]
  have hsd : Monotone sd :=
    Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [sd]
  have hse : Monotone se :=
    Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [se]
  let d : TauCeti.IntFiniteSlopeData ℝ :=
    { start := -1, initialHeight := 0, length := 3, slope := sd, monotone := hsd }
  let e : TauCeti.IntFiniteSlopeData ℝ :=
    { start := -1, initialHeight := 0, length := 3, slope := se, monotone := hse }
  have hdlen : d.length = 3 := rfl
  have helen : e.length = 3 := rfl
  have hmaj : TauCeti.MajorizedBy d.slope (e.slope ∘ Fin.cast rfl) := by
    refine TauCeti.majorizedBy_def.mpr ⟨?_, ?_⟩
    · rw [TauCeti.weaklySupermajorizedBy_iff_forall_fin,
        TauCeti.incSort_eq_self_of_monotone d.monotone,
        TauCeti.incSort_eq_self_of_monotone (e.monotone.comp (fin_cast_monotone rfl))]
      intro k
      fin_cases k
      · change ∑ i ∈ Finset.Iic (0 : Fin 3), se i ≤ ∑ i ∈ Finset.Iic (0 : Fin 3), sd i
        rw [show Finset.Iic (0 : Fin 3) = {0} by decide]
        norm_num [sd, se]
      · change ∑ i ∈ Finset.Iic (1 : Fin 3), se i ≤ ∑ i ∈ Finset.Iic (1 : Fin 3), sd i
        rw [show Finset.Iic (1 : Fin 3) = {0, 1} by decide]
        rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        norm_num [sd, se]
      · change ∑ i ∈ Finset.Iic (2 : Fin 3), se i ≤ ∑ i ∈ Finset.Iic (2 : Fin 3), sd i
        rw [show Finset.Iic (2 : Fin 3) = Finset.univ by decide]
        simp only [Fin.sum_univ_three]
        norm_num [sd, se]
    · change ∑ i : Fin 3, sd i = ∑ i : Fin 3, se i
      simp only [Fin.sum_univ_three]
      norm_num [sd, se]
  have hheights_all : ∀ n : ℤ, e.heights n ≤ d.heights n := by
    intro n
    by_cases hdom : (-1 : ℤ) ≤ n ∧ n ≤ (-1 : ℤ) + 3
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (-1 : ℤ) + k :=
        ⟨(n - (-1 : ℤ)).toNat, by omega⟩
      have hkle : k ≤ d.length := by omega
      subst hk
      exact intSlopeData_toFiniteSlopeData_majorized_heights_le d e rfl le_rfl
        hmaj.weaklySupermajorizedBy k hkle
    · have htop : d.heights n = ⊤ := d.heights_eq_top_iff.mpr (by
        change n < -1 ∨ (-1 : ℤ) + 3 < n; omega)
      rw [htop]
      exact le_top
  have hprod_e : ∏ i, e.slope i = 105 := by
    change ∏ i : Fin 3, se i = 105
    simp only [Fin.prod_univ_three]
    norm_num [se]
  have hprod_d : ∏ i, d.slope i = 120 := by
    change ∏ i : Fin 3, sd i = 120
    simp only [Fin.prod_univ_three]
    norm_num [sd]
  have hl' : d.toFiniteSlopeData.length = e.toFiniteSlopeData.length :=
    d.toFiniteSlopeData_length.trans (e.toFiniteSlopeData_length.symm)
  have hinit' : e.toFiniteSlopeData.initialHeight ≤ d.toFiniteSlopeData.initialHeight := by
    simp only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_initialHeight]
    exact le_rfl
  have hmaj' := weaklySupermajorizedBy_toFiniteSlopeData d e rfl hmaj.weaklySupermajorizedBy
  have hne_slope' : d.toFiniteSlopeData.slope ≠ e.toFiniteSlopeData.slope ∘ Fin.cast hl' := by
    intro h
    have h0 := congr_fun h ⟨0, by rw [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_length]; omega⟩
    simp only [Function.comp_apply, TauCeti.IntFiniteSlopeData.toFiniteSlopeData_slope,
      Fin.cast_mk] at h0
    norm_num [d, e, sd, se] at h0
  have hexp_lt :
      ∏ k : Fin (d.length + 1), Real.exp (e.heights (e.start + k)).untop₀ <
        ∏ k : Fin (d.length + 1), Real.exp (d.heights (d.start + k)).untop₀ := by
    have h := slopeData_expHeights_karamataProd_lt d.toFiniteSlopeData e.toFiniteSlopeData
      hl' hinit' hmaj' (Or.inr hne_slope')
    simp only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_start, zero_add] at h
    have hcast :
        (∏ k : Fin (d.toFiniteSlopeData.length + 1),
          Real.exp (e.toFiniteSlopeData.heights k).untop₀) =
        ∏ k : Fin (d.length + 1), Real.exp (e.heights (e.start + k)).untop₀ := by
      simpa only [Fin.val_cast, TauCeti.IntFiniteSlopeData.heights_start_add] using
        prod_comp_cast (congrArg (· + 1) d.toFiniteSlopeData_length)
          (fun k : Fin (d.length + 1) ↦ Real.exp (e.toFiniteSlopeData.heights k).untop₀)
    have hcast' :
        (∏ k : Fin (d.toFiniteSlopeData.length + 1),
          Real.exp (d.toFiniteSlopeData.heights k).untop₀) =
        ∏ k : Fin (d.length + 1), Real.exp (d.heights (d.start + k)).untop₀ := by
      simpa only [Fin.val_cast, TauCeti.IntFiniteSlopeData.heights_start_add] using
        prod_comp_cast (congrArg (· + 1) d.toFiniteSlopeData_length)
          (fun k : Fin (d.length + 1) ↦ Real.exp (d.toFiniteSlopeData.heights k).untop₀)
    rwa [hcast, hcast'] at h
  have hd_pos : ∀ k : ℕ, k + 2 ≤ d.length →
      0 < ((d.heights (d.start + (k + 2 : ℕ))).untop₀ -
            (d.heights (d.start + (k + 1 : ℕ))).untop₀) -
          ((d.heights (d.start + (k + 1 : ℕ))).untop₀ -
            (d.heights (d.start + k)).untop₀) := by
    intro k hk
    simp only [TauCeti.IntFiniteSlopeData.heights_start_add]
    have h := finiteSlopeData_heights_secondDiff_pos_iff d.toFiniteSlopeData (k := k)
      (by simpa only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_length] using hk)
    simp only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_start, zero_add,
      TauCeti.IntFiniteSlopeData.toFiniteSlopeData_slope, Fin.cast_mk] at h
    rw [h]
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl <;> norm_num [d, sd]
  have he_pos : ∀ k : ℕ, k + 2 ≤ e.length →
      0 < ((e.heights (e.start + (k + 2 : ℕ))).untop₀ -
            (e.heights (e.start + (k + 1 : ℕ))).untop₀) -
          ((e.heights (e.start + (k + 1 : ℕ))).untop₀ -
            (e.heights (e.start + k)).untop₀) := by
    intro k hk
    simp only [TauCeti.IntFiniteSlopeData.heights_start_add]
    have h := finiteSlopeData_heights_secondDiff_pos_iff e.toFiniteSlopeData (k := k)
      (by simpa only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_length] using hk)
    simp only [TauCeti.IntFiniteSlopeData.toFiniteSlopeData_start, zero_add,
      TauCeti.IntFiniteSlopeData.toFiniteSlopeData_slope, Fin.cast_mk] at h
    rw [h]
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl <;> norm_num [e, se]
  exact ⟨d, e, rfl, rfl, rfl, rfl, rfl, rfl, hmaj, hheights_all,
    ⟨hprod_e, hprod_d, by linarith⟩, hexp_lt, hd_pos, he_pos⟩

end IntSlopeData

end PaperLib.Analysis.SlopeMajorizationInterop
