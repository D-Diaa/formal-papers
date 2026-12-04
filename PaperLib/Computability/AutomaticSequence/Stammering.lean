/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Fractional Word Powers, Stammering Sequences, and Automatic Stammering

For a finite word `w : List α` and a real exponent `x : ℝ`, the fractional word power `w.rpow x`
concatenates `⌊x⌋₊` full copies of `w` with the prefix of `w` of length
`⌈(x - (⌊x⌋₊ : ℝ)) * (w.length : ℝ)⌉₊` when `0 < x` (and is `[]` when `x ≤ 0`). An infinite
sequence `a : ℕ → α` **stammers at exponent `w > 1`** (`AutomaticSequence.IsStammeringAt w a`) if
it begins with prefixes of the form `U n ++ (V n).rpow w` for nonempty words `V n` of strictly
increasing length whose preperiods `U n` have bounded relative length
`(U n).length / (V n).length ≤ C`, and is **stammering** (`AutomaticSequence.IsStammering a`)
if it stammers at some `w > 1`.

All results in this module are proved under standard Lean axioms.

## Main definitions

* `List.rpow`: fractional word power `w.rpow x` of a finite word `w : List α` at exponent `x : ℝ`.
* `AutomaticSequence.IsWordPrefix`: finite-word prefix relation for an infinite sequence `ℕ → α`.
* `AutomaticSequence.IsStammeringAt`, `AutomaticSequence.IsStammering`: stammering at a given
  exponent `w > 1` and existence of a stammering exponent.
* `AutomaticSequence.highStammerMorphism`, `AutomaticSequence.highStammerCoding`,
  `AutomaticSequence.highStammerSeq`, `AutomaticSequence.highStammerPeriod`: explicit `3`-letter
  `k`-uniform morphism family producing `{0, 1}`-valued `k`-automatic sequences with arbitrarily
  large stammering exponent `k - 1` (`k ≥ 3`).

## Main results

* **Fractional word powers**: `List.rpow_of_le_zero`, `List.nil_rpow`, `List.rpow_natCast`,
  `List.map_rpow`, `List.length_rpow`, `List.getElem_rpow`, and `List.isPrefix_rpow_of_le`.
* **Infinite-word prefixes and stammering closure**: `AutomaticSequence.isWordPrefix_of_isPrefix`,
  `AutomaticSequence.IsWordPrefix.map`, `AutomaticSequence.isWordPrefix_iterWord`,
  `TauCeti.UniformMorphism.IsProlongable.isWordPrefix_expandWord`,
  `AutomaticSequence.IsStammeringAt.mono`, `AutomaticSequence.IsStammeringAt.map`,
  `AutomaticSequence.IsStammering.map`,
  `AutomaticSequence.isStammeringAt_of_eventually_periodic`, and
  `AutomaticSequence.not_isStammering_of_injective`.
* **Automatic sequences are stammering**:
  `TauCeti.UniformMorphism.IsProlongable.isStammeringAt_fixedPoint` (exponent
  `1 + 1 / Fintype.card α`) and `TauCeti.IsAutomatic.isStammering`.
* **High-exponent non-periodic morphic family**: `AutomaticSequence.isAutomatic_highStammerSeq`,
  `AutomaticSequence.isStammeringAt_highStammerSeq`,
  `AutomaticSequence.highStammerSeq_eq_zero_on_tail_block`,
  `AutomaticSequence.not_eventually_periodic_highStammerSeq`, and sharpness at `k = 2`
  (`AutomaticSequence.highStammerSeq_two_eq_zero_of_le`).

## References

* B. Adamczewski and Y. Bugeaud, *On the complexity of algebraic numbers I. Expansions in integer
  bases*, Ann. of Math. **165** (2007), 547–565, `doi:10.4007/annals.2007.165.547`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, ISBN 978-0-521-82332-6, `doi:10.1017/cbo9780511546563`.
* M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  ISBN 978-0-521-81220-7, `doi:10.1017/cbo9781107326019`.

## Tags

combinatorics on words, fractional word powers, stammering sequences, automatic sequences,
uniform morphisms
-/

public section

universe u v

namespace List

section WordRpow

variable {α : Type u} {β : Type v}

/-- Fractional power `w ^ x` of a finite word `w : List α` for a real exponent `x : ℝ`:
for `0 < x`, `⌊x⌋₊` concatenated copies of `w` followed by the prefix of `w` of length
`⌈(x - (⌊x⌋₊ : ℝ)) * (w.length : ℝ)⌉₊`, and the empty word `[]` for `x ≤ 0`. -/
noncomputable def rpow (w : List α) (x : ℝ) : List α :=
  if 0 < x then
    (List.replicate ⌊x⌋₊ w).flatten ++ w.take ⌈(x - (⌊x⌋₊ : ℝ)) * (w.length : ℝ)⌉₊
  else []

/-- Definitional unfolding of `List.rpow`. -/
theorem rpow_def (w : List α) (x : ℝ) :
    w.rpow x =
      if 0 < x then
        (List.replicate ⌊x⌋₊ w).flatten ++ w.take ⌈(x - (⌊x⌋₊ : ℝ)) * (w.length : ℝ)⌉₊
      else [] := (rfl)

/-- Unfolding of `w.rpow x` at a positive real exponent `0 < x`. -/
theorem rpow_of_pos {w : List α} {x : ℝ} (hx : 0 < x) :
    w.rpow x =
      (List.replicate ⌊x⌋₊ w).flatten ++ w.take ⌈(x - (⌊x⌋₊ : ℝ)) * (w.length : ℝ)⌉₊ := by
  simp [rpow_def, hx]

/-- For any nonpositive real exponent `x ≤ 0`, `w.rpow x` is the empty word `[]`. -/
theorem rpow_of_le_zero {w : List α} {x : ℝ} (hx : x ≤ 0) : w.rpow x = [] := by
  simp [rpow_def, not_lt.mpr hx]

/-- At exponent `0`, `w.rpow 0 = []`. -/
@[simp, grind =]
theorem rpow_zero (w : List α) : w.rpow 0 = [] :=
  w.rpow_of_le_zero le_rfl

/-- Every fractional power of the empty word `[]` is `[]`. -/
@[simp, grind =]
theorem nil_rpow (x : ℝ) : ([] : List α).rpow x = [] := by
  by_cases hx : 0 < x
  · simp [rpow_of_pos hx]
  · exact rpow_of_le_zero (not_lt.mp hx)

/-- At a natural-number exponent `(m : ℝ)`, `w.rpow (m : ℝ)` is the concatenation of `m` copies of
`w`. -/
@[simp, grind =]
theorem rpow_natCast (w : List α) (m : ℕ) :
    w.rpow (m : ℝ) = (List.replicate m w).flatten := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · simp
  · have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    simp [rpow_of_pos hm']

/-- At exponent `1`, `w.rpow 1 = w`. -/
@[simp, grind =]
theorem rpow_one (w : List α) : w.rpow 1 = w := by
  simpa using w.rpow_natCast 1

/-- Fractional word powers commute with letter-to-letter maps `List.map f`. -/
theorem map_rpow (f : α → β) (w : List α) (x : ℝ) :
    (w.map f).rpow x = (w.rpow x).map f := by
  by_cases hx : 0 < x
  · rw [rpow_of_pos hx, rpow_of_pos hx, List.length_map, List.map_append, List.map_take,
      List.map_flatten, List.map_replicate]
  · rw [rpow_of_le_zero (not_lt.mp hx), rpow_of_le_zero (not_lt.mp hx), List.map_nil]

/-- For `0 ≤ x`, the length of `w.rpow x` is `⌈x * (w.length : ℝ)⌉₊`. -/
theorem length_rpow {w : List α} {x : ℝ} (hx : 0 ≤ x) :
    (w.rpow x).length = ⌈x * (w.length : ℝ)⌉₊ := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · let q : ℕ := ⌊x⌋₊
    let r : ℝ := x - (q : ℝ)
    have hr0 : 0 ≤ r := Nat.zero_le_self_sub_floor hx
    have hr1 : r ≤ 1 := (Nat.self_sub_floor_lt_one x).le
    have hlen_nn : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg w.length
    have hceil_le : ⌈r * (w.length : ℝ)⌉₊ ≤ w.length :=
      Nat.ceil_le.mpr (by nlinarith)
    have hx_split : x * (w.length : ℝ) = r * (w.length : ℝ) + ((q * w.length : ℕ) : ℝ) := by
      simp only [r, Nat.cast_mul]; ring
    rw [rpow_of_pos hx_pos, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.length_take_of_le hceil_le, hx_split,
      Nat.ceil_add_natCast (mul_nonneg hr0 hlen_nn), add_comm]

private theorem getElem_flatten_replicate {w : List α} (hw : w ≠ []) (m i : ℕ)
    (hi : i < (List.replicate m w).flatten.length) :
    (List.replicate m w).flatten[i] =
      w[i % w.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hw)) := by
  have hL : 0 < w.length := List.length_pos_iff.mpr hw
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons] at hi ⊢
    by_cases hiw : i < w.length
    · rw [List.getElem_append_left hiw]
      congr 1
      exact (Nat.mod_eq_of_lt hiw).symm
    · have hwi : w.length ≤ i := not_lt.mp hiw
      have hi' : i - w.length < (List.replicate m w).flatten.length := by
        rw [List.length_append] at hi; omega
      rw [List.getElem_append_right hwi, ih (i - w.length) hi']
      congr 1
      conv_rhs => rw [← Nat.sub_add_cancel hwi]
      exact (Nat.add_mod_right (i - w.length) w.length).symm

/-- Periodic indexing of fractional word powers: for a nonempty word `w ≠ []`, every entry of
`w.rpow x` at `i < (w.rpow x).length` equals `w[i % w.length]`. -/
theorem getElem_rpow {w : List α} {x : ℝ} (hw : w ≠ []) (i : ℕ) (hi : i < (w.rpow x).length) :
    (w.rpow x)[i] = w[i % w.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hw)) := by
  have hx : 0 < x := by
    by_contra h
    simp [rpow_of_le_zero (not_lt.mp h)] at hi
  have hi' :
      i < ((List.replicate ⌊x⌋₊ w).flatten ++
        w.take ⌈(x - (⌊x⌋₊ : ℝ)) * (w.length : ℝ)⌉₊).length := by
    rwa [← rpow_of_pos hx]
  have heq :
      (w.rpow x)[i] =
        ((List.replicate ⌊x⌋₊ w).flatten ++
          w.take ⌈(x - (⌊x⌋₊ : ℝ)) * (w.length : ℝ)⌉₊)[i]'hi' := by
    congr 1; exact rpow_of_pos hx
  rw [heq]
  let u := (List.replicate ⌊x⌋₊ w).flatten
  let k := ⌈(x - (⌊x⌋₊ : ℝ)) * (w.length : ℝ)⌉₊
  have hu_len : u.length = ⌊x⌋₊ * w.length := by simp [u]
  by_cases hiu : i < u.length
  · rw [List.getElem_append_left hiu]
    exact getElem_flatten_replicate hw ⌊x⌋₊ i hiu
  · have hui : u.length ≤ i := not_lt.mp hiu
    have hsub_take : i - u.length < (w.take k).length := by
      change i < (u ++ w.take k).length at hi'
      rw [List.length_append] at hi'; omega
    have hsub_w : i - u.length < w.length := by rw [List.length_take] at hsub_take; omega
    rw [List.getElem_append_right hui, List.getElem_take]
    congr 1
    have hi_decomp : i = (i - u.length) + ⌊x⌋₊ * w.length := by omega
    conv_rhs => rw [hi_decomp]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_w]

/-- Prefix monotonicity of fractional word powers: whenever `x ≤ y`, `w.rpow x` is a prefix of
`w.rpow y`. -/
theorem isPrefix_rpow_of_le (w : List α) {x y : ℝ} (hxy : x ≤ y) :
    (w.rpow x).IsPrefix (w.rpow y) := by
  by_cases hx : 0 < x
  · rcases eq_or_ne w [] with rfl | hw
    · simp
    · have hy : 0 < y := hx.trans_le hxy
      have hlen : (w.rpow x).length ≤ (w.rpow y).length := by
        rw [length_rpow hx.le, length_rpow hy.le]
        exact Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg w.length))
      have htake : (w.rpow y).take (w.rpow x).length = w.rpow x := by
        refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
        rw [List.getElem_take, getElem_rpow hw i (lt_of_lt_of_le hi₂ hlen), getElem_rpow hw i hi₂]
      rw [← htake]
      exact List.take_prefix _ _
  · rw [rpow_of_le_zero (not_lt.mp hx)]
    exact List.nil_prefix

end WordRpow

end List

namespace AutomaticSequence

open TauCeti

section WordPrefix

variable {α : Type u} {β : Type v}

/-- A finite word `u : List α` is a **prefix** of an infinite sequence `a : ℕ → α` if
`a i = u[i]` for every valid index `i < u.length`. -/
def IsWordPrefix (u : List α) (a : ℕ → α) : Prop :=
  ∀ (i : ℕ) (hi : i < u.length), a i = u[i]

/-- Definitional unfolding of `IsWordPrefix`. -/
theorem isWordPrefix_def (u : List α) (a : ℕ → α) :
    IsWordPrefix u a = ∀ (i : ℕ) (hi : i < u.length), a i = u[i] := (rfl)

/-- Pointwise index characterization of `IsWordPrefix`. -/
@[simp, grind =]
theorem isWordPrefix_iff {u : List α} {a : ℕ → α} :
    IsWordPrefix u a ↔ ∀ (i : ℕ) (hi : i < u.length), a i = u[i] := Iff.rfl

/-- The empty word `[]` is a prefix of every infinite sequence `a : ℕ → α`. -/
theorem isWordPrefix_nil (a : ℕ → α) : IsWordPrefix [] a := by simp

/-- Transitivity of word prefixes: if `u` is a finite prefix of `v` and `v` is a prefix of `a`,
then `u` is a prefix of `a`. -/
theorem isWordPrefix_of_isPrefix {u v : List α} {a : ℕ → α}
    (huv : u.IsPrefix v) (hv : IsWordPrefix v a) : IsWordPrefix u a := by
  obtain ⟨t, rfl⟩ := huv
  intro i hi
  rw [hv i (by rw [List.length_append]; omega), List.getElem_append_left hi]

/-- Mapping both a prefix word `u` and an infinite sequence `a` by `f : α → β` preserves
`IsWordPrefix`. -/
theorem IsWordPrefix.map {u : List α} {a : ℕ → α} (hu : IsWordPrefix u a) (f : α → β) :
    IsWordPrefix (u.map f) (f ∘ a) := by
  intro i hi
  rw [List.length_map] at hi
  simp [hu i hi]

end WordPrefix

end AutomaticSequence

namespace TauCeti.UniformMorphism.IsProlongable

open AutomaticSequence

/-- Expanding any prefix word `u` of `φ.fixedPoint a₀` under a prolongable `k`-uniform morphism
`φ` (`2 ≤ k`) produces a longer prefix word `φ.expandWord u` of `φ.fixedPoint a₀`. -/
theorem isWordPrefix_expandWord {k : ℕ} [NeZero k] {α : Type u}
    {φ : UniformMorphism k α} {a₀ : α} {u : List α} (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀)
    (hu : IsWordPrefix u (φ.fixedPoint a₀)) :
    IsWordPrefix (φ.expandWord u) (φ.fixedPoint a₀) := by
  intro n hn
  rw [φ.getElem_expandWord u n hn,
    ← hu (n / k) (UniformMorphism.div_lt_length_of_lt_length_expandWord hn)]
  exact hφ.fixedPoint_div_mod hk n

/-- Expanding any prefix word `u` of `φ.fixedPoint a₀` under an `m`-fold block power `φ.pow m`
(`2 ≤ k`) preserves `IsWordPrefix · (φ.fixedPoint a₀)`. -/
theorem isWordPrefix_expandWord_pow {k : ℕ} [NeZero k] {α : Type u}
    {φ : UniformMorphism k α} {a₀ : α} {u : List α} (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀)
    (m : ℕ) (hu : IsWordPrefix u (φ.fixedPoint a₀)) :
    IsWordPrefix ((φ.pow m).expandWord u) (φ.fixedPoint a₀) := by
  rw [φ.expandWord_pow m]
  induction m with
  | zero => exact hu
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hφ.isWordPrefix_expandWord hk ih

end TauCeti.UniformMorphism.IsProlongable

namespace AutomaticSequence

open TauCeti

section WordPrefixIter

variable {α : Type u}

/-- For `2 ≤ k` and `φ` prolongable at `a₀`, every iterated word `φ.iterWord a₀ m` is a prefix of
`φ.fixedPoint a₀`. -/
theorem isWordPrefix_iterWord {k : ℕ} [NeZero k] {φ : UniformMorphism k α} {a₀ : α}
    (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) (m : ℕ) :
    IsWordPrefix (φ.iterWord a₀ m) (φ.fixedPoint a₀) :=
  fun _ hi ↦ (hφ.getElem_iterWord hk m hi).symm

end WordPrefixIter

section Stammering

variable {α : Type u} {β : Type v}

/-- An infinite sequence `a : ℕ → α` **stammers at exponent `w`** (`w : ℝ`) if `1 < w` and there
exist sequences of finite words `U V : ℕ → List α` such that every `V n` is nonempty,
`n ↦ (V n).length` is strictly increasing, the preperiod-to-period ratios
`((U n).length : ℝ) / ((V n).length : ℝ)` are bounded above uniformly in `n`, and
`U n ++ (V n).rpow w` is a prefix of `a` for every `n : ℕ`. -/
def IsStammeringAt (w : ℝ) (a : ℕ → α) : Prop :=
  1 < w ∧ ∃ U V : ℕ → List α,
    (∀ n, V n ≠ []) ∧
    StrictMono (fun n ↦ (V n).length) ∧
    (∃ C : ℝ, ∀ n, ((U n).length : ℝ) / ((V n).length : ℝ) ≤ C) ∧
    ∀ n, IsWordPrefix (U n ++ (V n).rpow w) a

/-- Definitional unfolding of `IsStammeringAt`. -/
theorem isStammeringAt_def (w : ℝ) (a : ℕ → α) :
    IsStammeringAt w a =
      (1 < w ∧ ∃ U V : ℕ → List α,
        (∀ n, V n ≠ []) ∧
        StrictMono (fun n ↦ (V n).length) ∧
        (∃ C : ℝ, ∀ n, ((U n).length : ℝ) / ((V n).length : ℝ) ≤ C) ∧
        ∀ n, IsWordPrefix (U n ++ (V n).rpow w) a) := (rfl)

/-- Equivalence unfolding `IsStammeringAt`. -/
theorem isStammeringAt_iff {w : ℝ} {a : ℕ → α} :
    IsStammeringAt w a ↔
      1 < w ∧ ∃ U V : ℕ → List α,
        (∀ n, V n ≠ []) ∧
        StrictMono (fun n ↦ (V n).length) ∧
        (∃ C : ℝ, ∀ n, ((U n).length : ℝ) / ((V n).length : ℝ) ≤ C) ∧
        ∀ n, IsWordPrefix (U n ++ (V n).rpow w) a := Iff.rfl

/-- An infinite sequence `a : ℕ → α` is **stammering** if it stammers at some real exponent
`w > 1`. -/
def IsStammering (a : ℕ → α) : Prop :=
  ∃ w : ℝ, IsStammeringAt w a

/-- Definitional unfolding of `IsStammering`. -/
theorem isStammering_def (a : ℕ → α) :
    IsStammering a = ∃ w : ℝ, IsStammeringAt w a := (rfl)

/-- Equivalence unfolding `IsStammering`. -/
theorem isStammering_iff {a : ℕ → α} :
    IsStammering a ↔ ∃ w : ℝ, IsStammeringAt w a := Iff.rfl

/-- Explicit `w > 1` characterization of `IsStammering`. -/
theorem isStammering_iff_exists_gt_one {a : ℕ → α} :
    IsStammering a ↔ ∃ w > 1, IsStammeringAt w a :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw.1, hw⟩, fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩⟩

/-- Every stammering exponent `w` satisfies `1 < w`. -/
theorem IsStammeringAt.one_lt {w : ℝ} {a : ℕ → α} (h : IsStammeringAt w a) : 1 < w := h.1

/-- Stammering at a specific exponent `w` implies `IsStammering`. -/
theorem IsStammeringAt.isStammering {w : ℝ} {a : ℕ → α} (h : IsStammeringAt w a) :
    IsStammering a := ⟨w, h⟩

/-- Downward monotonicity in the stammering exponent: if `1 < w' ≤ w` and `a` stammers at `w`,
then `a` also stammers at `w'`. -/
theorem IsStammeringAt.mono {w w' : ℝ} {a : ℕ → α} (hw' : 1 < w') (hww : w' ≤ w)
    (h : IsStammeringAt w a) : IsStammeringAt w' a := by
  obtain ⟨-, U, V, hVne, hVmono, hC, hpref⟩ := h
  refine ⟨hw', U, V, hVne, hVmono, hC, fun n ↦ ?_⟩
  have hsub : (U n ++ (V n).rpow w').IsPrefix (U n ++ (V n).rpow w) :=
    (List.prefix_append_right_inj (U n)).mpr ((V n).isPrefix_rpow_of_le hww)
  exact isWordPrefix_of_isPrefix hsub (hpref n)

/-- Post-composing an infinite sequence `a` with any map `f : α → β` preserves stammering at
exponent `w`. -/
theorem IsStammeringAt.map {w : ℝ} {a : ℕ → α} (ha : IsStammeringAt w a) (f : α → β) :
    IsStammeringAt w (f ∘ a) := by
  obtain ⟨hw, U, V, hVne, hVmono, ⟨C, hC⟩, hpref⟩ := ha
  refine ⟨hw, fun n ↦ (U n).map f, fun n ↦ (V n).map f, fun n ↦ by simp [hVne n],
    fun _ _ hmn ↦ by simpa using hVmono hmn, ⟨C, fun n ↦ by simpa using hC n⟩, fun n ↦ ?_⟩
  have hm := (hpref n).map f
  rwa [List.map_append, ← List.map_rpow] at hm

/-- Post-composing a stammering sequence `a` with any map `f : α → β` yields a stammering
sequence. -/
theorem IsStammering.map {a : ℕ → α} (ha : IsStammering a) (f : α → β) :
    IsStammering (f ∘ a) :=
  let ⟨w, hw⟩ := ha; ⟨w, hw.map f⟩

/-- Every eventually periodic sequence (with positive period `p` from index `N` onward) stammers at
every exponent `w > 1`. -/
theorem isStammeringAt_of_eventually_periodic {a : ℕ → α} {w : ℝ} {N p : ℕ}
    (hw : 1 < w) (hp : 0 < p) (hper : ∀ n ≥ N, a (n + p) = a n) :
    IsStammeringAt w a := by
  have hmul : ∀ (q m : ℕ), N ≤ m → a (m + q * p) = a m := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro m hm
      rw [Nat.succ_mul, ← add_assoc, hper (m + q * p) (by omega), ih m hm]
  let U : ℕ → List α := fun _ ↦ (List.range N).map a
  let V : ℕ → List α := fun n ↦ (List.range ((n + 1) * p)).map fun j ↦ a (N + j)
  have hVlen : ∀ n, (V n).length = (n + 1) * p := fun n ↦ by simp [V]
  have hVne : ∀ n, V n ≠ [] := fun n ↦
    List.length_pos_iff.mp (by rw [hVlen]; exact Nat.mul_pos (Nat.succ_pos n) hp)
  refine ⟨hw, U, V, hVne, ?_, ⟨(N : ℝ), fun n ↦ ?_⟩, fun n ↦ ?_⟩
  · intro m n hmn
    dsimp only
    rw [hVlen, hVlen]
    exact Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hmn) hp
  · have h1 : (1 : ℝ) ≤ ((V n).length : ℝ) := by
      have : 1 ≤ (V n).length := by rw [hVlen]; exact Nat.mul_pos (Nat.succ_pos n) hp
      exact_mod_cast this
    simpa [U] using div_le_self (Nat.cast_nonneg N) h1
  · intro i hi
    have hUlen : (U n).length = N := by simp [U]
    by_cases hiN : i < N
    · have hiU : i < (U n).length := hUlen ▸ hiN
      rw [List.getElem_append_left hiU]
      simp [U]
    · have hNi : N ≤ i := not_lt.mp hiN
      have hUi : (U n).length ≤ i := hUlen ▸ hNi
      have hsub : i - (U n).length < ((V n).rpow w).length := by
        rw [List.length_append] at hi; omega
      rw [List.getElem_append_right hUi, List.getElem_rpow (hVne n) _ hsub]
      simp only [hUlen, hVlen, V, List.getElem_map, List.getElem_range]
      let L := (n + 1) * p
      let j := i - N
      have hj_eq : N + j = (N + j % L) + ((n + 1) * (j / L)) * p := by
        have hdiv := Nat.mod_add_div j L
        dsimp only [L] at hdiv ⊢
        calc
          N + j = N + (j % ((n + 1) * p) + (n + 1) * p * (j / ((n + 1) * p))) := by rw [hdiv]
          _ = N + j % ((n + 1) * p) + (n + 1) * (j / ((n + 1) * p)) * p := by ring
      have hi_eq : i = N + j := by omega
      conv_lhs => rw [hi_eq, hj_eq]
      exact hmul ((n + 1) * (j / L)) (N + j % L) (Nat.le_add_right N _)

/-- Every eventually periodic sequence is stammering. -/
theorem isStammering_of_eventually_periodic {a : ℕ → α} {N p : ℕ}
    (hp : 0 < p) (hper : ∀ n ≥ N, a (n + p) = a n) :
    IsStammering a :=
  ⟨2, isStammeringAt_of_eventually_periodic one_lt_two hp hper⟩

/-- No injective sequence `a : ℕ → α` is stammering, since any stammering prefix repeats the
initial letter of `V 0` at distance `(V 0).length > 0`. -/
theorem not_isStammering_of_injective {a : ℕ → α} (hinj : Function.Injective a) :
    ¬ IsStammering a := by
  rintro ⟨w, hw, U, V, hVne, -, -, hpref⟩
  let L := (V 0).length
  have hL_pos : 0 < L := List.length_pos_iff.mpr (hVne 0)
  have hL_lt : L < ((V 0).rpow w).length := by
    rw [List.length_rpow (by linarith), Nat.lt_ceil]
    have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    nlinarith
  have h0_lt : 0 < ((V 0).rpow w).length := lt_trans hL_pos hL_lt
  have ha0 : a (U 0).length = (V 0)[0]'hL_pos := by
    have h1 := hpref 0 (U 0).length (by rw [List.length_append]; omega)
    rw [List.getElem_append_right le_rfl] at h1
    simpa [Nat.sub_self, List.getElem_rpow (hVne 0)] using h1
  have haL : a ((U 0).length + L) = (V 0)[0]'hL_pos := by
    have h2 := hpref 0 ((U 0).length + L) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at h2
    simpa [Nat.add_sub_cancel_left, List.getElem_rpow (hVne 0), L] using h2
  have heq : (U 0).length = (U 0).length + L := hinj (ha0.trans haL.symm)
  omega

/-- The identity sequence `id : ℕ → ℕ` is not stammering. -/
theorem not_isStammering_id : ¬ IsStammering (id : ℕ → ℕ) :=
  not_isStammering_of_injective Function.injective_id

end Stammering

end AutomaticSequence

namespace TauCeti.UniformMorphism.IsProlongable

open AutomaticSequence

private theorem isWordPrefix_range_append_repeat {α : Type u} (x : ℕ → α) {i₁ i₂ : ℕ}
    (hi_lt : i₁ < i₂) (hxeq : x i₁ = x i₂) :
    IsWordPrefix
      ((List.range i₁).map x ++ ((List.range (i₂ - i₁)).map fun j ↦ x (i₁ + j)) ++ [x i₁]) x := by
  let W₁ : List α := (List.range i₁).map x
  let W₂ : List α := (List.range (i₂ - i₁)).map fun j ↦ x (i₁ + j)
  change IsWordPrefix (W₁ ++ W₂ ++ [x i₁]) x
  have hW₁_len : W₁.length = i₁ := by simp [W₁]
  have hW₂_len : W₂.length = i₂ - i₁ := by simp [W₂]
  intro j hj
  simp only [List.length_append, hW₁_len, hW₂_len, List.length_singleton] at hj
  by_cases hj₁ : j < i₁
  · have hjW₁ : j < W₁.length := hW₁_len ▸ hj₁
    have hjW₁₂ : j < (W₁ ++ W₂).length := by rw [List.length_append, hW₁_len]; omega
    rw [List.getElem_append_left hjW₁₂, List.getElem_append_left hjW₁]
    simp [W₁]
  · by_cases hj₂ : j < i₁ + (i₂ - i₁)
    · have hjW₁₂ : j < (W₁ ++ W₂).length := by
        rw [List.length_append, hW₁_len, hW₂_len]; exact hj₂
      rw [List.getElem_append_left hjW₁₂, List.getElem_append_right (by rw [hW₁_len]; omega)]
      simp only [hW₁_len, W₂, List.getElem_map, List.getElem_range]
      congr 1; omega
    · obtain rfl : j = i₁ + (i₂ - i₁) := by omega
      rw [List.getElem_append_right (by rw [List.length_append, hW₁_len, hW₂_len])]
      simp only [List.length_append, hW₁_len, hW₂_len, Nat.sub_self, List.getElem_singleton]
      rw [show i₁ + (i₂ - i₁) = i₂ by omega, hxeq]

private theorem isPrefix_rpow_append_of_isPrefix {α : Type u} {V B : List α} {w : ℝ}
    (hV : V ≠ []) (hBV : B.IsPrefix V) (hlen : (V.rpow w).length ≤ (V ++ B).length) :
    (V.rpow w).IsPrefix (V ++ B) := by
  have htake : (V ++ B).take (V.rpow w).length = V.rpow w := by
    refine List.ext_getElem (by rw [List.length_take, Nat.min_eq_left hlen]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_take, List.getElem_rpow hV i hi₂]
    by_cases hiV : i < V.length
    · rw [List.getElem_append_left hiV]
      congr 1
      exact (Nat.mod_eq_of_lt hiV).symm
    · have hVi : V.length ≤ i := not_lt.mp hiV
      have hi_sum : i < (V ++ B).length := lt_of_lt_of_le hi₂ hlen
      have hsubB : i - V.length < B.length := by rw [List.length_append] at hi_sum; omega
      have hsubV : i - V.length < V.length := lt_of_lt_of_le hsubB hBV.length_le
      have hmod : i % V.length = i - V.length := by
        have hdecomp : i = (i - V.length) + 1 * V.length := by omega
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsubV]
      obtain ⟨t, ht⟩ := hBV
      have hVB_eq : V[i - V.length]'hsubV = B[i - V.length]'hsubB := by
        have hidx : V[i - V.length]'hsubV = (B ++ t)[i - V.length]'(ht.symm ▸ hsubV) := by
          congr 1; exact ht.symm
        rw [hidx, List.getElem_append_left hsubB]
      rw [List.getElem_append_right hVi, ← hVB_eq]
      congr 1
      exact hmod.symm
  rw [← htake]
  exact List.take_prefix _ _

/-- **Morphic fixed-point stammering theorem**: for `2 ≤ k` and a `k`-uniform morphism `φ` over a
finite alphabet `α` prolongable at `a₀ : α`, the infinite fixed point `φ.fixedPoint a₀` stammers at
exponent `1 + 1 / (Fintype.card α : ℝ)`. -/
theorem isStammeringAt_fixedPoint {k : ℕ} [NeZero k]
    {α : Type u} [Fintype α] {φ : UniformMorphism k α} {a₀ : α}
    (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) :
    IsStammeringAt (1 + 1 / (Fintype.card α : ℝ)) (φ.fixedPoint a₀) := by
  -- Step 1: Locate a repeated letter `x i₁ = x i₂` within the first `Fintype.card α + 1` positions.
  let x := φ.fixedPoint a₀
  let r := Fintype.card α
  have hr_pos : 0 < r := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  let w : ℝ := 1 + 1 / (r : ℝ)
  have hw : 1 < w := by
    dsimp only [w]
    linarith [div_pos zero_lt_one hr_real]
  have hpig : ∃ a b : Fin (r + 1), a ≠ b ∧ x a = x b :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (r + 1) ↦ x i) (by simp [r])
  obtain ⟨i₁, i₂, hi_lt, hi₂_le, hxeq⟩ : ∃ i₁ i₂ : ℕ, i₁ < i₂ ∧ i₂ ≤ r ∧ x i₁ = x i₂ := by
    obtain ⟨a, b, hab, hfab⟩ := hpig
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a, b, hlt, Nat.lt_succ_iff.mp b.isLt, hfab⟩
    · exact ⟨b, a, hgt, Nat.lt_succ_iff.mp a.isLt, hfab.symm⟩
  -- Step 2: Form the base prefix `W₁ ++ W₂ ++ [u]` of `x` with `[u] <+: W₂`.
  let u : α := x i₁
  let d : ℕ := i₂ - i₁
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ r := by omega
  let W₁ : List α := (List.range i₁).map x
  let W₂ : List α := (List.range d).map fun j ↦ x (i₁ + j)
  have hW₁_len : W₁.length = i₁ := by simp [W₁]
  have hW₂_len : W₂.length = d := by simp [W₂]
  have hW₂_head : [u].IsPrefix W₂ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    have htake : W₂.take 1 = [u] := by
      refine List.ext_getElem (by simp [hW₂_len, hm]) fun j hj₁ hj₂ ↦ ?_
      obtain rfl : j = 0 := by simpa using hj₂
      simp [W₂, u]
    rw [← htake]
    exact List.take_prefix 1 W₂
  have hbase_pref : IsWordPrefix (W₁ ++ W₂ ++ [u]) x :=
    isWordPrefix_range_append_repeat x hi_lt hxeq
  -- Step 3: Expand `W₁` and `W₂` by `φ.pow (n + 1)` to obtain stammering witnesses `U` and `V`.
  let U : ℕ → List α := fun n ↦ (φ.pow (n + 1)).expandWord W₁
  let V : ℕ → List α := fun n ↦ (φ.pow (n + 1)).expandWord W₂
  have hU_len : ∀ n, (U n).length = k ^ (n + 1) * i₁ := fun n ↦ by
    rw [(φ.pow (n + 1)).length_expandWord, hW₁_len]
  have hV_len : ∀ n, (V n).length = k ^ (n + 1) * d := fun n ↦ by
    rw [(φ.pow (n + 1)).length_expandWord, hW₂_len]
  have hk_pos : 0 < k := by omega
  have hV_ne : ∀ n, V n ≠ [] := fun n ↦
    List.length_pos_iff.mp (by rw [hV_len]; exact Nat.mul_pos (pow_pos hk_pos _) hd_pos)
  refine ⟨hw, U, V, hV_ne, ?_, ⟨(i₁ : ℝ) / (d : ℝ), fun n ↦ ?_⟩, fun n ↦ ?_⟩
  · intro m n hmn
    dsimp only; rw [hV_len, hV_len]
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by omega) (Nat.succ_lt_succ hmn)) hd_pos
  · rw [hU_len, hV_len, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
  -- Step 4: Bound `((V n).rpow w).length ≤ (V n ++ B).length` and deduce the prefix witness.
  · let ψ := φ.pow (n + 1)
    let K := k ^ (n + 1)
    let B := ψ.wordBlock u
    have hB_len : B.length = K := ψ.length_wordBlock u
    have hB_pref_V : B.IsPrefix (V n) := by
      obtain ⟨t, ht⟩ := hW₂_head
      have hexp : V n = B ++ ψ.expandWord t := by
        dsimp only [V, B]
        rw [← ht, List.singleton_append, ψ.expandWord_cons]
      exact ⟨ψ.expandWord t, hexp.symm⟩
    have hexp_pref : IsWordPrefix (U n ++ V n ++ B) x := by
      have h := hφ.isWordPrefix_expandWord_pow hk (n + 1) hbase_pref
      simpa [U, V, B, ψ, List.append_assoc] using h
    have hrpow_len : ((V n).rpow w).length ≤ (V n ++ B).length := by
      rw [List.length_rpow (by linarith), List.length_append, hV_len, hB_len]
      refine Nat.ceil_le.mpr ?_
      have hd_div_r : (d : ℝ) / (r : ℝ) ≤ 1 :=
        (div_le_one hr_real).mpr (Nat.cast_le.mpr hd_le)
      have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      calc
        w * ((K * d : ℕ) : ℝ)
          = (K : ℝ) * (d : ℝ) + (K : ℝ) * ((d : ℝ) / (r : ℝ)) := by
            dsimp only [w]; push_cast; ring
        _ ≤ (K : ℝ) * (d : ℝ) + (K : ℝ) * 1 := by gcongr
        _ = ((K * d + K : ℕ) : ℝ) := by push_cast; ring
    have hrpow_pref : ((V n).rpow w).IsPrefix (V n ++ B) :=
      isPrefix_rpow_append_of_isPrefix (hV_ne n) hB_pref_V hrpow_len
    have hfull_pref : (U n ++ (V n).rpow w).IsPrefix (U n ++ V n ++ B) := by
      rw [List.append_assoc]
      exact (List.prefix_append_right_inj (U n)).mpr hrpow_pref
    exact isWordPrefix_of_isPrefix hfull_pref hexp_pref

end TauCeti.UniformMorphism.IsProlongable

namespace TauCeti.IsAutomatic

open AutomaticSequence

/-- **Cobham–Adamczewski–Bugeaud stammering theorem**: for `2 ≤ k`, every `k`-automatic sequence
is a stammering sequence. -/
theorem isStammering {k : ℕ} [NeZero k] {Δ : Type u} {a : ℕ → Δ}
    (hk : 2 ≤ k) (ha : IsAutomatic k a) : IsStammering a := by
  obtain ⟨α, _, φ, a₀, τ, hφ, hτ⟩ := ha.exists_uniformMorphism hk
  have heq : a = τ ∘ φ.fixedPoint a₀ := funext hτ
  exact heq ▸ ((hφ.isStammeringAt_fixedPoint hk).map τ).isStammering

end TauCeti.IsAutomatic

namespace AutomaticSequence

open TauCeti

section HighStammerMorphism

/-- The `k`-uniform word morphism on `Fin 3` sending `0 ↦ 0^(k - 1) 1`, `1 ↦ 2^k`, and
`2 ↦ 2^k`. For `k ≥ 3`, coding its fixed point at `0` via `0 ↦ 0, 1 ↦ 1, 2 ↦ 0` produces a
non-eventually-periodic `k`-automatic sequence that stammers at exponent `k - 1`. -/
def highStammerMorphism (k : ℕ) : UniformMorphism k (Fin 3) where
  block
    | ⟨0, _⟩, d => if (d : ℕ) + 1 = k then 1 else 0
    | ⟨1, _⟩, _ => 2
    | ⟨2, _⟩, _ => 2

/-- Definitional unfolding of `highStammerMorphism`. -/
theorem highStammerMorphism_def (k : ℕ) :
    highStammerMorphism k =
      ⟨fun a d ↦ match a with
        | ⟨0, _⟩ => if (d : ℕ) + 1 = k then 1 else 0
        | ⟨1, _⟩ => 2
        | ⟨2, _⟩ => 2⟩ := by
  ext ⟨_ | _ | _ | c, hc⟩ _ <;> first | rfl | omega

/-- Block evaluation of `highStammerMorphism k` on `0 : Fin 3`. -/
@[simp, grind =]
theorem highStammerMorphism_block_zero (k : ℕ) (d : Fin k) :
    (highStammerMorphism k).block 0 d = if (d : ℕ) + 1 = k then 1 else 0 := (rfl)

/-- Block evaluation of `highStammerMorphism k` on `1 : Fin 3`. -/
@[simp, grind =]
theorem highStammerMorphism_block_one (k : ℕ) (d : Fin k) :
    (highStammerMorphism k).block 1 d = 2 := (rfl)

/-- Block evaluation of `highStammerMorphism k` on `2 : Fin 3`. -/
@[simp, grind =]
theorem highStammerMorphism_block_two (k : ℕ) (d : Fin k) :
    (highStammerMorphism k).block 2 d = 2 := (rfl)

/-- Letter-to-letter coding `Fin 3 → ℤ` mapping `0 ↦ 0`, `1 ↦ 1`, and `2 ↦ 0`. -/
def highStammerCoding : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

/-- Definitional unfolding of `highStammerCoding`. -/
theorem highStammerCoding_def :
    highStammerCoding = fun a ↦ match a with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 0 := (rfl)

/-- Value of `highStammerCoding` at `0 : Fin 3`. -/
@[simp, grind =]
theorem highStammerCoding_zero : highStammerCoding 0 = 0 := (rfl)

/-- Value of `highStammerCoding` at `1 : Fin 3`. -/
@[simp, grind =]
theorem highStammerCoding_one : highStammerCoding 1 = 1 := (rfl)

/-- Value of `highStammerCoding` at `2 : Fin 3`. -/
@[simp, grind =]
theorem highStammerCoding_two : highStammerCoding 2 = 0 := (rfl)

/-- The integer-valued morphic sequence generated in base `k` from `0 : Fin 3` by
`highStammerMorphism k` and `highStammerCoding`. -/
def highStammerSeq (k : ℕ) [NeZero k] (n : ℕ) : ℤ :=
  highStammerCoding ((highStammerMorphism k).fixedPoint 0 n)

/-- Definitional unfolding of `highStammerSeq`. -/
theorem highStammerSeq_def (k : ℕ) [NeZero k] (n : ℕ) :
    highStammerSeq k n = highStammerCoding ((highStammerMorphism k).fixedPoint 0 n) := (rfl)

/-- The `n`-th coded stammering period word `((highStammerMorphism k).iterWord 0 (n + 1)).map
highStammerCoding` of length `k ^ (n + 1)`. -/
def highStammerPeriod (k n : ℕ) : List ℤ :=
  ((highStammerMorphism k).iterWord 0 (n + 1)).map highStammerCoding

/-- Definitional unfolding of `highStammerPeriod`. -/
theorem highStammerPeriod_def (k n : ℕ) :
    highStammerPeriod k n =
      ((highStammerMorphism k).iterWord 0 (n + 1)).map highStammerCoding := (rfl)

/-- The `n`-th stammering period word `highStammerPeriod k n` has length `k ^ (n + 1)`. -/
@[simp, grind =]
theorem length_highStammerPeriod (k n : ℕ) :
    (highStammerPeriod k n).length = k ^ (n + 1) := by
  simp [highStammerPeriod_def]

/-- For `2 ≤ k`, `highStammerMorphism k` is prolongable at `0 : Fin 3`. -/
theorem isProlongable_highStammerMorphism {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    (highStammerMorphism k).IsProlongable 0 := by
  rw [UniformMorphism.isProlongable_iff, highStammerMorphism_block_zero, Fin.val_zero]
  simp [show ¬ (1 = k) by omega]

/-- For any nonzero base `k`, `highStammerSeq k` is `k`-automatic. -/
theorem isAutomatic_highStammerSeq (k : ℕ) [NeZero k] :
    IsAutomatic k (highStammerSeq k) :=
  (highStammerMorphism k).isAutomatic_map_fixedPoint 0 highStammerCoding

/-- Every entry of `highStammerSeq k` belongs to `{0, 1}`. -/
theorem highStammerSeq_mem_zero_one (k : ℕ) [NeZero k] (n : ℕ) :
    highStammerSeq k n = 0 ∨ highStammerSeq k n = 1 := by
  rw [highStammerSeq_def]
  match (highStammerMorphism k).fixedPoint 0 n with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl
  | ⟨2, _⟩ => left; rfl

private theorem expandWord_replicate {k : ℕ} {α : Type u} (φ : UniformMorphism k α)
    (m : ℕ) (a : α) :
    φ.expandWord (List.replicate m a) = (List.replicate m (φ.wordBlock a)).flatten := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

private theorem wordBlock_highStammerMorphism_zero (k : ℕ) [NeZero k] :
    (highStammerMorphism k).wordBlock 0 = List.replicate (k - 1) 0 ++ [1] := by
  have hk0 : 0 < k := NeZero.pos k
  refine List.ext_getElem
    (by simp only [UniformMorphism.length_wordBlock, List.length_append, List.length_replicate,
      List.length_singleton]; omega) fun i hi₁ hi₂ ↦ ?_
  rw [(highStammerMorphism k).getElem_wordBlock 0 i hi₁, highStammerMorphism_block_zero]
  dsimp only
  by_cases hik : i < k - 1
  · have hlen : i < (List.replicate (k - 1) (0 : Fin 3)).length := by simp [hik]
    have hne : ¬ (i + 1 = k) := by omega
    simp only [hne, ↓reduceIte, List.getElem_append_left hlen, List.getElem_replicate]
  · obtain rfl : i = k - 1 := by simp only [UniformMorphism.length_wordBlock] at hi₁; omega
    have heq : k - 1 + 1 = k := by omega
    simp only [heq, ↓reduceIte]
    rw [List.getElem_append_right (by simp)]
    simp

private theorem wordBlock_highStammerMorphism_two (k : ℕ) :
    (highStammerMorphism k).wordBlock 2 = List.replicate k 2 := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  rw [(highStammerMorphism k).getElem_wordBlock 2 i hi₁, highStammerMorphism_block_two,
    List.getElem_replicate]

private theorem wordBlock_highStammerMorphism_one (k : ℕ) :
    (highStammerMorphism k).wordBlock 1 = List.replicate k 2 := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  rw [(highStammerMorphism k).getElem_wordBlock 1 i hi₁, highStammerMorphism_block_one,
    List.getElem_replicate]

private theorem wordBlock_pow_highStammerMorphism_two (k : ℕ) [NeZero k] (m : ℕ) :
    ((highStammerMorphism k).pow m).wordBlock 2 = List.replicate (k ^ m) 2 := by
  induction m with
  | zero =>
    rw [← UniformMorphism.expandWord_singleton, UniformMorphism.expandWord_pow,
      Function.iterate_zero_apply, pow_zero, List.replicate_one]
  | succ m ih =>
    rw [← UniformMorphism.expandWord_singleton, UniformMorphism.expandWord_pow,
      Function.iterate_succ_apply', ← UniformMorphism.expandWord_pow,
      UniformMorphism.expandWord_singleton, ih, expandWord_replicate,
      wordBlock_highStammerMorphism_two]
    refine List.ext_getElem (by simp [pow_succ, mul_comm]) fun i hi₁ _ ↦ ?_
    rw [List.getElem_replicate,
      List.getElem_flatten_replicate (by simp [NeZero.ne k]) (k ^ m) i hi₁,
      List.getElem_replicate]

private theorem wordBlock_pow_succ_highStammerMorphism_one (k : ℕ) [NeZero k] (n : ℕ) :
    ((highStammerMorphism k).pow (n + 1)).wordBlock 1 = List.replicate (k ^ (n + 1)) 2 := by
  rw [← UniformMorphism.expandWord_singleton, UniformMorphism.expandWord_pow,
    Function.iterate_succ_apply, UniformMorphism.expandWord_singleton,
    wordBlock_highStammerMorphism_one, ← wordBlock_highStammerMorphism_two,
    ← UniformMorphism.expandWord_singleton, ← Function.iterate_succ_apply,
    ← UniformMorphism.expandWord_pow, UniformMorphism.expandWord_singleton,
    wordBlock_pow_highStammerMorphism_two]

/-- Exact block-concatenation recurrence for `highStammerPeriod`: `highStammerPeriod k (n + 1)`
consists of `k - 1` copies of `highStammerPeriod k n` followed by `k ^ (n + 1)` zeros. -/
theorem highStammerPeriod_succ (k : ℕ) [NeZero k] (n : ℕ) :
    highStammerPeriod k (n + 1) =
      (List.replicate (k - 1) (highStammerPeriod k n)).flatten ++
        List.replicate (k ^ (n + 1)) 0 := by
  let φ := highStammerMorphism k
  have hiter :
      φ.iterWord 0 (n + 2) =
        (List.replicate (k - 1) (φ.iterWord 0 (n + 1))).flatten ++
          List.replicate (k ^ (n + 1)) 2 := by
    rw [UniformMorphism.iterWord_succ' φ 0 (n + 1), ← UniformMorphism.expandWord_pow,
      wordBlock_highStammerMorphism_zero, UniformMorphism.expandWord_append,
      expandWord_replicate, UniformMorphism.wordBlock_pow, UniformMorphism.expandWord_singleton,
      wordBlock_pow_succ_highStammerMorphism_one]
  rw [highStammerPeriod_def, hiter, List.map_append, List.map_flatten, List.map_replicate,
    ← highStammerPeriod_def, List.map_replicate, highStammerCoding_two]

/-- For `2 ≤ k`, every `highStammerPeriod k n` is a prefix of `highStammerSeq k`. -/
theorem isWordPrefix_highStammerPeriod {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n : ℕ) :
    IsWordPrefix (highStammerPeriod k n) (highStammerSeq k) :=
  (isWordPrefix_iterWord hk (isProlongable_highStammerMorphism hk) (n + 1)).map highStammerCoding

/-- For `2 ≤ k`, the `(k - 1)`-st word power `(highStammerPeriod k n).rpow ((k : ℝ) - 1)` is a
prefix of `highStammerSeq k` for every `n : ℕ`. -/
theorem isWordPrefix_rpow_highStammerPeriod {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n : ℕ) :
    IsWordPrefix ((highStammerPeriod k n).rpow ((k : ℝ) - 1)) (highStammerSeq k) := by
  have hk1 : 1 ≤ k := by omega
  have hcast : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
    simpa using (Nat.cast_sub (R := ℝ) hk1).symm
  rw [hcast, List.rpow_natCast]
  have hpref :
      (List.replicate (k - 1) (highStammerPeriod k n)).flatten.IsPrefix
        (highStammerPeriod k (n + 1)) := by
    rw [highStammerPeriod_succ]
    exact List.prefix_append _ _
  exact isWordPrefix_of_isPrefix hpref (isWordPrefix_highStammerPeriod hk (n + 1))

/-- For `2 ≤ k`, `highStammerSeq k` vanishes on the entire `(k - 1)`-th block
`[(k - 1) * k ^ (n + 1), k ^ (n + 2))` of length `k ^ (n + 1)`. -/
theorem highStammerSeq_eq_zero_on_tail_block {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n : ℕ) {j : ℕ}
    (hj : j < k ^ (n + 1)) :
    highStammerSeq k ((k - 1) * k ^ (n + 1) + j) = 0 := by
  let u := (List.replicate (k - 1) (highStammerPeriod k n)).flatten
  have hu_len : u.length = (k - 1) * k ^ (n + 1) := by simp [u]
  have hlt : (k - 1) * k ^ (n + 1) + j < (highStammerPeriod k (n + 1)).length := by
    have hk1 : (k - 1) * k ^ (n + 1) + k ^ (n + 1) = k * k ^ (n + 1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    rw [length_highStammerPeriod, pow_succ' k (n + 1)]; omega
  rw [isWordPrefix_highStammerPeriod hk (n + 1) _ hlt]
  have hidx :
      (highStammerPeriod k (n + 1))[(k - 1) * k ^ (n + 1) + j]'hlt =
        (u ++ List.replicate (k ^ (n + 1)) (0 : ℤ))[(k - 1) * k ^ (n + 1) + j]'(by
          rwa [← highStammerPeriod_succ]) := by
    congr 1; exact highStammerPeriod_succ k n
  rw [hidx, List.getElem_append_right (by rw [hu_len]; omega), List.getElem_replicate]

/-- For `2 ≤ k`, `highStammerSeq k (k - 1) = 1`. -/
theorem highStammerSeq_sub_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    highStammerSeq k (k - 1) = 1 := by
  have hp0 : highStammerPeriod k 0 = List.replicate (k - 1) 0 ++ [1] := by
    rw [highStammerPeriod_def, UniformMorphism.iterWord_one, wordBlock_highStammerMorphism_zero,
      List.map_append, List.map_replicate, highStammerCoding_zero, List.map_singleton,
      highStammerCoding_one]
  have hlt : k - 1 < (highStammerPeriod k 0).length := by
    simp only [length_highStammerPeriod, zero_add, pow_one]; omega
  rw [isWordPrefix_highStammerPeriod hk 0 (k - 1) hlt]
  have hidx : (highStammerPeriod k 0)[k - 1]'hlt =
      (List.replicate (k - 1) (0 : ℤ) ++ [1])[k - 1]'(by rwa [← hp0]) := by congr 1
  rw [hidx, List.getElem_append_right (by simp)]; simp

/-- For `2 ≤ k`, the `(k - 1)`-st entry of `highStammerPeriod k n` equals `1`. -/
theorem getElem_highStammerPeriod_sub_one {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (highStammerPeriod k n)[k - 1]'(by
      rw [length_highStammerPeriod]
      exact lt_of_lt_of_le (by omega : k - 1 < k)
        (Nat.le_self_pow (Nat.succ_ne_zero n) k)) = 1 := by
  have : NeZero k := ⟨by omega⟩
  rw [← isWordPrefix_highStammerPeriod hk n (k - 1)]
  exact highStammerSeq_sub_one hk

/-- For `3 ≤ k`, `highStammerSeq k` takes value `1` at `k ^ (n + 1) + (k - 1)` for every `n : ℕ`
(the `(k - 1)`-st entry of the second copy of `highStammerPeriod k n` inside
`highStammerPeriod k (n + 1)`). -/
theorem highStammerSeq_pow_add_sub_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) (n : ℕ) :
    highStammerSeq k (k ^ (n + 1) + (k - 1)) = 1 := by
  have hk2 : 2 ≤ k := by omega
  let P := highStammerPeriod k n
  have htwo : (P ++ P).IsPrefix (highStammerPeriod k (n + 1)) := by
    obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + 2 := ⟨k - 3, by omega⟩
    rw [highStammerPeriod_succ, hm, add_comm m 2, List.replicate_add, List.flatten_append]
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rw [List.append_assoc (P ++ P)]; exact List.prefix_append _ _
  have hpref : IsWordPrefix (P ++ P) (highStammerSeq k) :=
    isWordPrefix_of_isPrefix htwo (isWordPrefix_highStammerPeriod hk2 (n + 1))
  have hk_lt : k - 1 < k ^ (n + 1) :=
    lt_of_lt_of_le (by omega : k - 1 < k) (Nat.le_self_pow (Nat.succ_ne_zero n) k)
  have hP_len : P.length = k ^ (n + 1) := length_highStammerPeriod k n
  have hidx_lt : k ^ (n + 1) + (k - 1) < (P ++ P).length := by
    rw [List.length_append, hP_len]; omega
  rw [hpref _ hidx_lt, List.getElem_append_right (by rw [hP_len]; omega)]
  have hsub : k ^ (n + 1) + (k - 1) - P.length = k - 1 := by rw [hP_len]; omega
  simpa [P, hsub] using getElem_highStammerPeriod_sub_one hk2 n

/-- For `3 ≤ k`, `highStammerSeq k` stammers at the arbitrarily large exponent `(k : ℝ) - 1`. -/
theorem isStammeringAt_highStammerSeq {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    IsStammeringAt ((k : ℝ) - 1) (highStammerSeq k) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  refine ⟨by linarith, fun _ ↦ [], highStammerPeriod k, fun n ↦ ?_, ?_, ⟨0, fun _ ↦ by simp⟩,
    fun n ↦ by simpa using isWordPrefix_rpow_highStammerPeriod (by omega) n⟩
  · exact List.length_pos_iff.mp (by rw [length_highStammerPeriod]; exact pow_pos (by omega) _)
  · intro m n hmn; dsimp only; rw [length_highStammerPeriod, length_highStammerPeriod]
    exact Nat.pow_lt_pow_right (by omega) (Nat.succ_lt_succ hmn)

/-- For `3 ≤ k`, `highStammerSeq k` is stammering. -/
theorem isStammering_highStammerSeq {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    IsStammering (highStammerSeq k) :=
  (isStammeringAt_highStammerSeq hk).isStammering

/-- For `3 ≤ k`, `highStammerSeq k` is **not** eventually periodic: it contains zero blocks of
arbitrarily large length `k ^ (n + 1)` together with infinitely many `1`s at
`k ^ (n + 2) + (k - 1)`. -/
theorem not_eventually_periodic_highStammerSeq {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, highStammerSeq k (m + p) = highStammerSeq k m := by
  rintro ⟨N, p, hp, hper⟩
  -- Step 1: Choose a zero tail block `[M, M + K)` starting past `N` and longer than `p`.
  let n : ℕ := N + p
  let K : ℕ := k ^ (n + 1)
  have hK_gt : N + p < K := by
    have h1 : n + 1 < k ^ (n + 1) := Nat.lt_pow_self (by omega : 1 < k)
    dsimp only [n, K] at h1 ⊢; omega
  let M : ℕ := (k - 1) * K
  have hM_ge : N ≤ M := by have : 2 * K ≤ M := Nat.mul_le_mul_right K (by omega); omega
  -- Step 2: Propagate vanishing across all indices `≥ M` by `p`-periodicity.
  have hzero : ∀ t : ℕ, highStammerSeq k (M + t) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases htp : t < p
      · exact highStammerSeq_eq_zero_on_tail_block (by omega) n (by omega)
      · rw [show M + t = (M + (t - p)) + p by omega, hper (M + (t - p)) (by omega)]
        exact ih (t - p) (by omega)
  -- Step 3: Contradict the value `1` at `k ^ (n + 2) + (k - 1) ≥ M`.
  have hMK : M + (K + (k - 1)) = k ^ (n + 2) + (k - 1) := by
    have hk_mul : (k - 1) * K + K = k * K := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    calc
      M + (K + (k - 1)) = ((k - 1) * K + K) + (k - 1) := by dsimp only [M]; omega
      _ = k * K + (k - 1) := by rw [hk_mul]
      _ = k ^ (n + 2) + (k - 1) := by dsimp only [K]; rw [pow_succ' k (n + 1)]
  have h0 : highStammerSeq k (k ^ (n + 2) + (k - 1)) = 0 := hMK ▸ hzero (K + (k - 1))
  have h1 : highStammerSeq k (k ^ (n + 2) + (k - 1)) = 1 :=
    highStammerSeq_pow_add_sub_one hk (n + 1)
  omega

/-- Sharpness of `3 ≤ k` in `not_eventually_periodic_highStammerSeq`: at `k = 2`,
`highStammerSeq 2 m = 0` for all `m ≥ 2` (so `highStammerSeq 2` is eventually constant). -/
theorem highStammerSeq_two_eq_zero_of_le {m : ℕ} (hm : 2 ≤ m) :
    highStammerSeq 2 m = 0 := by
  have hfp_ne_zero : ∀ q : ℕ, 1 ≤ q → (highStammerMorphism 2).fixedPoint 0 q ≠ 0 := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hq
      rw [(isProlongable_highStammerMorphism (by decide : 2 ≤ 2)).fixedPoint_div_mod (by decide) q]
      rcases eq_or_lt_of_le (Nat.zero_le (q / 2)) with hdiv0 | hdiv_pos
      · obtain rfl : q = 1 := by omega
        simp
      · rcases h : (highStammerMorphism 2).fixedPoint 0 (q / 2) with ⟨_ | _ | _ | c, hc⟩
        · exact absurd h (ih (q / 2) (by omega) hdiv_pos)
        · simp [highStammerMorphism_block_one]
        · simp [highStammerMorphism_block_two]
        · omega
  rw [highStammerSeq_def,
    (isProlongable_highStammerMorphism (by decide : 2 ≤ 2)).fixedPoint_div_mod (by decide) m]
  rcases h : (highStammerMorphism 2).fixedPoint 0 (m / 2) with ⟨_ | _ | _ | c, hc⟩
  · exact absurd h (hfp_ne_zero (m / 2) (by omega))
  · rfl
  · rfl
  · omega

end HighStammerMorphism

end AutomaticSequence
