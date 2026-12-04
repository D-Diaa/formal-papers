/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import TauCeti.Computability.AutomaticSequence

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.Range
import TauCeti.Computability.AutomaticSequence.Kernel
import TauCeti.Data.Nat.Digits

/-!
# Multidimensional Automatic Arrays and Coordinate Synthesis

Given a finite index type `ι` and a tuple of nonzero bases `k : ι → ℕ`, a multidimensional tuple
`n : ι → ℕ` is represented over the product digit alphabet `∀ i, Fin (k i)` by synchronizing the
canonical least-significant-digit-first expansions `Nat.digits (k i) (n i)` to their common maximum
length `Nat.multiDigitsLen k n` via trailing zeros (`Nat.multiDigits k n`). Reversing this word
produces the canonical most-significant-digit-first leading-zero-padded expansion
`Nat.multiDigitsRev k n`, and replacing length `0` at `n = 0` by length `1` produces the nonempty
zero-padded variant `Nat.multiDigitsNonempty k n`. When `2 ≤ k i` for every coordinate `i`, both
`Nat.multiDigits k n` and `Nat.multiDigitsNonempty k n` evaluate back to `n` under coordinatewise
radix evaluation `Nat.ofMultiDigits k`.

Building on `TauCeti.DFAO` and `TauCeti.IsAutomatic`, this module develops multidimensional
`k`-automatic arrays `AutomaticSequence.IsMultiAutomatic k c` for `c : (ι → ℕ) → Δ`, with all
results proved unconditionally under standard Lean axioms:

- equivalence between least-significant-digit-first reading (`Nat.multiDigits`),
  most-significant-digit-first reading (`Nat.multiDigitsRev`), and nonempty zero-padded reading
  (`Nat.multiDigitsNonempty` when `∀ i, 2 ≤ k i`), together with reduction to `TauCeti.IsAutomatic`
  when `ι = Fin 1`;
- closure under output post-composition, pairing, binary maps, and constant arrays, finiteness of
  the range of any multidimensional `k`-automatic array, and non-automaticity of `(m, n) ↦ m + n`;
- coordinatewise parallel products `TauCeti.DFAO.pi` of output automata and the Allouche–Shallit
  coordinate synthesis theorem `AutomaticSequence.IsMultiAutomatic.of_coord_isAutomatic` showing
  that if `2 ≤ k i` and `a i : ℕ → Δ i` is `(k i)`-automatic for every `i : ι`, then
  `n ↦ f (fun i ↦ a i (n i))` is `k`-automatic for every combining map `f : (∀ i, Δ i) → Γ`.

## Main definitions

- `Nat.ofMultiDigits`: coordinatewise least-significant-digit-first radix evaluation over
  `∀ i, Fin (k i)`.
- `Nat.multiDigitsLen`: synchronized maximum base-`k` digit length of `n : ι → ℕ`.
- `Nat.multiDigits`, `Nat.multiDigitsRev`, `Nat.multiDigitsNonempty`: synchronized
  least-significant-first, reversed most-significant-first, and nonempty zero-padded
  multidimensional digit encodings.
- `TauCeti.DFAO.pi`: indexed product automaton running coordinatewise output automata in parallel.
- `AutomaticSequence.IsMultiAutomatic`: multidimensional `k`-automaticity for arrays
  `(ι → ℕ) → Δ`.

## Main results

- `Nat.map_coord_multiDigits`, `Nat.ofMultiDigits_multiDigits`,
  `Nat.map_coord_multiDigitsNonempty`, `Nat.ofMultiDigits_multiDigitsNonempty`: coordinatewise
  projection and exact round-trip evaluation identities for `∀ i, 2 ≤ k i`.
- `AutomaticSequence.isMultiAutomatic_iff_exists_dfao_multiDigitsRev`,
  `AutomaticSequence.isMultiAutomatic_iff_exists_dfao_multiDigitsNonempty`,
  `AutomaticSequence.isMultiAutomatic_fin_one_iff`: reading-direction invariance, nonempty
  zero-padding equivalence, and the one-dimensional bridge.
- `AutomaticSequence.IsMultiAutomatic.map`, `AutomaticSequence.IsMultiAutomatic.prodMk`,
  `AutomaticSequence.IsMultiAutomatic.map₂`, `AutomaticSequence.IsMultiAutomatic.finite_range`,
  `AutomaticSequence.isMultiAutomatic_const`, `AutomaticSequence.not_isMultiAutomatic_sum`:
  closure properties, finite range, and unbounded negative witness.
- `TauCeti.DFAO.evalFrom_pi`, `TauCeti.DFAO.eval_pi`,
  `AutomaticSequence.IsMultiAutomatic.of_coord_isAutomatic`,
  `TauCeti.IsAutomatic.isMultiAutomatic_coord`: product-automaton evaluation, coordinate synthesis
  from one-dimensional automatic sequences, and coordinate projection automaticity.

## References

* S. Eilenberg, *Automata, Languages, and Machines, Vol. A* (1974), Academic Press, New York,
  Chapter V, ISBN 0-12-234001-9.
* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*
  (2003), Cambridge University Press, Cambridge, Chapter 14 (§§14.1--14.2), ISBN 978-0-521-82332-6.

## Tags

automatic sequence, multidimensional automatic array, radix encoding, coordinate synthesis,
Eilenberg kernel
-/

public section

namespace Nat

section MultiDigits

/-- Coordinatewise radix evaluation of a word `w` over the product digit alphabet
`∀ i, Fin (k i)`, reading least significant digit first in base `k i` at each coordinate `i`. -/
def ofMultiDigits {ι : Type*} (k : ι → ℕ) (w : List (∀ i, Fin (k i))) : ι → ℕ :=
  fun i ↦ Nat.ofDigits (k i) ((w.map (· i)).map Fin.val)

/-- Definitional unfolding of `Nat.ofMultiDigits`. -/
theorem ofMultiDigits_def {ι : Type*} (k : ι → ℕ) (w : List (∀ i, Fin (k i))) :
    ofMultiDigits k w = fun i ↦ Nat.ofDigits (k i) ((w.map (· i)).map Fin.val) :=
  (rfl)

/-- Coordinatewise evaluation of `Nat.ofMultiDigits`. -/
@[simp, grind =]
theorem ofMultiDigits_apply {ι : Type*} (k : ι → ℕ) (w : List (∀ i, Fin (k i))) (i : ι) :
    ofMultiDigits k w i = Nat.ofDigits (k i) ((w.map (· i)).map Fin.val) :=
  (rfl)

/-- Evaluating `Nat.ofMultiDigits` on the empty word yields the zero tuple. -/
@[simp]
theorem ofMultiDigits_nil {ι : Type*} (k : ι → ℕ) :
    ofMultiDigits k [] = 0 :=
  (rfl)

/-- Prepending a digit tuple `d` to `w` prepends `d i` in least-significant-first base `k i` at each
coordinate `i`. -/
@[simp]
theorem ofMultiDigits_cons {ι : Type*} (k : ι → ℕ) (d : ∀ i, Fin (k i))
    (w : List (∀ i, Fin (k i))) :
    ofMultiDigits k (d :: w) = fun i ↦ (d i : ℕ) + k i * ofMultiDigits k w i :=
  (rfl)

/-- Evaluating `Nat.ofMultiDigits` on a concatenation `w₁ ++ w₂` shifts the contribution of `w₂` at
coordinate `i` by `k i ^ w₁.length`. -/
theorem ofMultiDigits_append {ι : Type*} (k : ι → ℕ) (w₁ w₂ : List (∀ i, Fin (k i))) :
    ofMultiDigits k (w₁ ++ w₂) =
      fun i ↦ ofMultiDigits k w₁ i + k i ^ w₁.length * ofMultiDigits k w₂ i := by
  funext i
  simp [List.map_append, Nat.ofDigits_append]

/-- The synchronized base-`k` expansion length of a tuple `n : ι → ℕ`, defined as the supremum over
`i : ι` of `(Nat.digits (k i) (n i)).length`. -/
def multiDigitsLen {ι : Type*} [Fintype ι] (k n : ι → ℕ) : ℕ :=
  Finset.univ.sup fun i ↦ (Nat.digits (k i) (n i)).length

/-- Definitional unfolding of `Nat.multiDigitsLen`. -/
theorem multiDigitsLen_def {ι : Type*} [Fintype ι] (k n : ι → ℕ) :
    multiDigitsLen k n = Finset.univ.sup fun i ↦ (Nat.digits (k i) (n i)).length :=
  (rfl)

/-- At every coordinate `i`, the length of `Nat.digits (k i) (n i)` is at most
`Nat.multiDigitsLen k n`. -/
theorem length_digits_le_multiDigitsLen {ι : Type*} [Fintype ι] (k n : ι → ℕ) (i : ι) :
    (Nat.digits (k i) (n i)).length ≤ multiDigitsLen k n :=
  Finset.le_sup (f := fun j ↦ (Nat.digits (k j) (n j)).length) (Finset.mem_univ i)

/-- `Nat.multiDigitsLen k n ≤ L` holds if and only if every coordinate digit list has length at most
`L`. -/
@[simp, grind =]
theorem multiDigitsLen_le_iff {ι : Type*} [Fintype ι] {k n : ι → ℕ} {L : ℕ} :
    multiDigitsLen k n ≤ L ↔ ∀ i, (Nat.digits (k i) (n i)).length ≤ L := by
  simp [multiDigitsLen_def]

/-- The synchronized digit length of the zero tuple is `0`. -/
@[simp]
theorem multiDigitsLen_zero {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    multiDigitsLen k 0 = 0 := by
  simp [multiDigitsLen_def]

/-- `Nat.multiDigitsLen k n = 0` holds if and only if `n = 0`. -/
@[simp, grind =]
theorem multiDigitsLen_eq_zero_iff {ι : Type*} [Fintype ι] {k n : ι → ℕ} :
    multiDigitsLen k n = 0 ↔ n = 0 := by
  rw [← Nat.le_zero, multiDigitsLen_le_iff]
  simp [funext_iff, Nat.digits_eq_nil_iff_eq_zero]

/-- Over `Fin 1`, `Nat.multiDigitsLen k n` equals `(Nat.digits (k 0) (n 0)).length`. -/
@[simp]
theorem multiDigitsLen_fin_one (k n : Fin 1 → ℕ) :
    multiDigitsLen k n = (Nat.digits (k 0) (n 0)).length := by
  rw [multiDigitsLen_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton]

private lemma map_range_getD_eq_append_replicate {b L : ℕ} [NeZero b] (d : List ℕ)
    (hd : d.length ≤ L) :
    (List.range L).map (fun t ↦ Fin.ofNat b (d.getD t 0)) =
      d.map (Fin.ofNat b) ++ List.replicate (L - d.length) 0 := by
  apply List.ext_getElem
  · simp [Nat.add_sub_of_le hd]
  · intro t ht₁ ht₂
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    by_cases ht : t < d.length
    · rw [List.getElem?_eq_getElem ht, List.getElem_append_left (by simpa using ht)]
      simp
    · have hle : d.length ≤ t := Nat.le_of_not_lt ht
      rw [List.getElem?_eq_none hle, List.getElem_append_right (by simpa using hle)]
      simp

private lemma ofMultiDigits_eq_of_map_coord {ι : Type*} {k : ι → ℕ} [∀ i, NeZero (k i)]
    (hk : ∀ i, 2 ≤ k i) {w : List (∀ i, Fin (k i))} {n : ι → ℕ}
    (hw : ∀ i, ∃ m, w.map (· i) =
      (Nat.digits (k i) (n i)).map (Fin.ofNat (k i)) ++ List.replicate m 0) :
    ofMultiDigits k w = n := by
  funext i
  obtain ⟨m, hm⟩ := hw i
  rw [ofMultiDigits_apply, hm, List.map_append, Nat.map_val_map_ofNat_digits (hk i),
    List.map_replicate]
  simp [Nat.ofDigits_digits]

/-- The canonical least-significant-digit-first, trailing-zero-padded base-`k` digit word of a tuple
`n : ι → ℕ`, of length `Nat.multiDigitsLen k n`. -/
def multiDigits {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] (n : ι → ℕ) :
    List (∀ i, Fin (k i)) :=
  (List.range (multiDigitsLen k n)).map fun t i ↦
    Fin.ofNat (k i) ((Nat.digits (k i) (n i)).getD t 0)

/-- Definitional unfolding of `Nat.multiDigits`. -/
theorem multiDigits_def {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] (n : ι → ℕ) :
    multiDigits k n =
      (List.range (multiDigitsLen k n)).map fun t i ↦
        Fin.ofNat (k i) ((Nat.digits (k i) (n i)).getD t 0) :=
  (rfl)

/-- The length of `Nat.multiDigits k n` is `Nat.multiDigitsLen k n`. -/
@[simp, grind =]
theorem length_multiDigits {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] (n : ι → ℕ) :
    (multiDigits k n).length = multiDigitsLen k n := by
  simp [multiDigits_def]

/-- The canonical multidimensional digit word of `0` is the empty word `[]`. -/
@[simp]
theorem multiDigits_zero {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] :
    multiDigits k 0 = [] := by
  simp [multiDigits_def]

/-- `Nat.multiDigits k n` is empty if and only if `n = 0`. -/
@[simp, grind =]
theorem multiDigits_eq_nil_iff {ι : Type*} [Fintype ι] {k : ι → ℕ} [∀ i, NeZero (k i)]
    {n : ι → ℕ} :
    multiDigits k n = [] ↔ n = 0 := by
  rw [← List.length_eq_zero_iff, length_multiDigits, multiDigitsLen_eq_zero_iff]

/-- Projecting `Nat.multiDigits k n` onto coordinate `i` yields `Nat.digits (k i) (n i)` (mapped
into `Fin (k i)`) padded with `Nat.multiDigitsLen k n - (Nat.digits (k i) (n i)).length` trailing
zeros. -/
@[simp]
theorem map_coord_multiDigits {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)]
    (n : ι → ℕ) (i : ι) :
    (multiDigits k n).map (· i) =
      (Nat.digits (k i) (n i)).map (Fin.ofNat (k i)) ++
        List.replicate (multiDigitsLen k n - (Nat.digits (k i) (n i)).length) 0 := by
  rw [multiDigits_def, List.map_map]
  exact map_range_getD_eq_append_replicate _ (length_digits_le_multiDigitsLen k n i)

/-- When `2 ≤ k i` for every coordinate `i`, evaluating `Nat.multiDigits k n` via
`Nat.ofMultiDigits k` recovers `n`. -/
@[simp, grind =]
theorem ofMultiDigits_multiDigits {ι : Type*} [Fintype ι] {k : ι → ℕ} [∀ i, NeZero (k i)]
    (hk : ∀ i, 2 ≤ k i) (n : ι → ℕ) :
    ofMultiDigits k (multiDigits k n) = n :=
  ofMultiDigits_eq_of_map_coord hk fun i ↦ ⟨_, map_coord_multiDigits k n i⟩

/-- The reversed (most-significant-digit-first, leading-zero-padded) base-`k` digit word of a tuple
`n : ι → ℕ`. -/
def multiDigitsRev {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] (n : ι → ℕ) :
    List (∀ i, Fin (k i)) :=
  (multiDigits k n).reverse

/-- Definitional unfolding of `Nat.multiDigitsRev`. -/
theorem multiDigitsRev_def {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] (n : ι → ℕ) :
    multiDigitsRev k n = (multiDigits k n).reverse :=
  (rfl)

/-- Reversing `Nat.multiDigitsRev k n` recovers `Nat.multiDigits k n`. -/
@[simp, grind =]
theorem reverse_multiDigitsRev {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)]
    (n : ι → ℕ) :
    (multiDigitsRev k n).reverse = multiDigits k n :=
  List.reverse_reverse _

/-- The length of `Nat.multiDigitsRev k n` is `Nat.multiDigitsLen k n`. -/
@[simp, grind =]
theorem length_multiDigitsRev {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)]
    (n : ι → ℕ) :
    (multiDigitsRev k n).length = multiDigitsLen k n := by
  simp [multiDigitsRev_def]

/-- The reversed multidimensional digit word of `0` is `[]`. -/
@[simp]
theorem multiDigitsRev_zero {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] :
    multiDigitsRev k 0 = [] := by
  simp [multiDigitsRev_def]

/-- The nonempty zero-padded least-significant-digit-first base-`k` digit word of `n : ι → ℕ`, of
length `max 1 (Nat.multiDigitsLen k n)` so that `0` is represented by `[0]`. -/
def multiDigitsNonempty {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] (n : ι → ℕ) :
    List (∀ i, Fin (k i)) :=
  (List.range (max 1 (multiDigitsLen k n))).map fun t i ↦
    Fin.ofNat (k i) ((Nat.digits (k i) (n i)).getD t 0)

/-- Definitional unfolding of `Nat.multiDigitsNonempty`. -/
theorem multiDigitsNonempty_def {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)]
    (n : ι → ℕ) :
    multiDigitsNonempty k n =
      (List.range (max 1 (multiDigitsLen k n))).map fun t i ↦
        Fin.ofNat (k i) ((Nat.digits (k i) (n i)).getD t 0) :=
  (rfl)

/-- The length of `Nat.multiDigitsNonempty k n` is `max 1 (Nat.multiDigitsLen k n)`. -/
@[simp, grind =]
theorem length_multiDigitsNonempty {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)]
    (n : ι → ℕ) :
    (multiDigitsNonempty k n).length = max 1 (multiDigitsLen k n) := by
  simp [multiDigitsNonempty_def]

/-- Under `Nat.multiDigitsNonempty`, the zero tuple `0` is represented by `[0]`. -/
@[simp]
theorem multiDigitsNonempty_zero {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] :
    multiDigitsNonempty k 0 = [0] := by
  simp only [multiDigitsNonempty_def, multiDigitsLen_zero, Nat.max_zero, List.range_one,
    List.map_singleton]
  congr 1
  funext i
  simp

/-- For every nonzero tuple `n ≠ 0`, `Nat.multiDigitsNonempty k n` coincides with
`Nat.multiDigits k n`. -/
theorem multiDigitsNonempty_of_ne_zero {ι : Type*} [Fintype ι] {k : ι → ℕ} [∀ i, NeZero (k i)]
    {n : ι → ℕ} (hn : n ≠ 0) :
    multiDigitsNonempty k n = multiDigits k n := by
  have hpos : 1 ≤ multiDigitsLen k n :=
    Nat.one_le_iff_ne_zero.mpr (multiDigitsLen_eq_zero_iff.not.mpr hn)
  rw [multiDigitsNonempty_def, multiDigits_def, max_eq_right hpos]

/-- Projecting `Nat.multiDigitsNonempty k n` onto coordinate `i` pads `Nat.digits (k i) (n i)` to
length `max 1 (Nat.multiDigitsLen k n)` with trailing zeros. -/
@[simp]
theorem map_coord_multiDigitsNonempty {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)]
    (n : ι → ℕ) (i : ι) :
    (multiDigitsNonempty k n).map (· i) =
      (Nat.digits (k i) (n i)).map (Fin.ofNat (k i)) ++
        List.replicate (max 1 (multiDigitsLen k n) - (Nat.digits (k i) (n i)).length) 0 := by
  rw [multiDigitsNonempty_def, List.map_map]
  exact map_range_getD_eq_append_replicate _
    ((length_digits_le_multiDigitsLen k n i).trans (le_max_right 1 _))

/-- When `2 ≤ k i` for every coordinate `i`, evaluating `Nat.multiDigitsNonempty k n` via
`Nat.ofMultiDigits k` recovers `n`. -/
@[simp, grind =]
theorem ofMultiDigits_multiDigitsNonempty {ι : Type*} [Fintype ι] {k : ι → ℕ} [∀ i, NeZero (k i)]
    (hk : ∀ i, 2 ≤ k i) (n : ι → ℕ) :
    ofMultiDigits k (multiDigitsNonempty k n) = n :=
  ofMultiDigits_eq_of_map_coord hk fun i ↦ ⟨_, map_coord_multiDigitsNonempty k n i⟩

end MultiDigits

end Nat

namespace TauCeti.DFAO

section Pi

variable {ι : Type*} {α σ Δ : ι → Type*}

/-- The indexed product automaton running a family of output automata `M i` coordinatewise in
parallel on letters in `∀ i, α i` and outputting the tuple of their outputs in `∀ i, Δ i`. -/
def pi (M : ∀ i, DFAO (α i) (σ i) (Δ i)) : DFAO (∀ i, α i) (∀ i, σ i) (∀ i, Δ i) where
  step q d i := (M i).step (q i) (d i)
  start i := (M i).start
  output q i := (M i).output (q i)

/-- Definitional unfolding of `DFAO.pi`. -/
theorem pi_def (M : ∀ i, DFAO (α i) (σ i) (Δ i)) :
    pi M =
      { step := fun q d i ↦ (M i).step (q i) (d i)
        start := fun i ↦ (M i).start
        output := fun q i ↦ (M i).output (q i) } :=
  (rfl)

/-- Coordinatewise transition formula for `DFAO.pi`. -/
@[simp, grind =]
theorem pi_step (M : ∀ i, DFAO (α i) (σ i) (Δ i)) (q : ∀ i, σ i) (d : ∀ i, α i) (i : ι) :
    (pi M).step q d i = (M i).step (q i) (d i) :=
  (rfl)

/-- Coordinatewise initial state of `DFAO.pi`. -/
@[simp, grind =]
theorem pi_start (M : ∀ i, DFAO (α i) (σ i) (Δ i)) (i : ι) :
    (pi M).start i = (M i).start :=
  (rfl)

/-- Coordinatewise output formula for `DFAO.pi`. -/
@[simp, grind =]
theorem pi_output (M : ∀ i, DFAO (α i) (σ i) (Δ i)) (q : ∀ i, σ i) (i : ι) :
    (pi M).output q i = (M i).output (q i) :=
  (rfl)

/-- Evaluating `DFAO.pi M` from state tuple `q` on word `w` evaluates `M i` from `q i` on the
projected word `w.map (· i)` at each coordinate `i`. -/
@[simp, grind =]
theorem evalFrom_pi (M : ∀ i, DFAO (α i) (σ i) (Δ i)) (q : ∀ i, σ i) (w : List (∀ i, α i))
    (i : ι) :
    (pi M).evalFrom q w i = (M i).evalFrom (q i) (w.map (· i)) := by
  induction w generalizing q with
  | nil => simp
  | cons d w ih => simp [ih]

/-- Evaluating `DFAO.pi M` from its initial state on `w` reaches `(M i).eval (w.map (· i))` at each
coordinate `i`. -/
@[simp, grind =]
theorem eval_pi (M : ∀ i, DFAO (α i) (σ i) (Δ i)) (w : List (∀ i, α i)) (i : ι) :
    (pi M).eval w i = (M i).eval (w.map (· i)) := by
  simp [eval_eq_evalFrom]

end Pi

end TauCeti.DFAO

namespace AutomaticSequence

open TauCeti

/-! ### Multidimensional `k`-automatic arrays -/

/-- A multidimensional array `c : (ι → ℕ) → Δ` indexed by a finite type `ι` is **`k`-automatic**
for a nonzero base tuple `k : ι → ℕ` if a finite-state output automaton over the product digit
alphabet `∀ i, Fin (k i)` outputs `c n` on the canonical least-significant-digit-first
trailing-zero-padded word `Nat.multiDigits k n` for every `n : ι → ℕ`. -/
def IsMultiAutomatic {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] {Δ : Type*}
    (c : (ι → ℕ) → Δ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : DFAO (∀ i, Fin (k i)) σ Δ),
    ∀ n, c n = M.output (M.eval (Nat.multiDigits k n))

/-- Definitional unfolding of `IsMultiAutomatic`. -/
theorem isMultiAutomatic_def {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] {Δ : Type*}
    (c : (ι → ℕ) → Δ) :
    IsMultiAutomatic k c =
      ∃ (σ : Type) (_ : Fintype σ) (M : DFAO (∀ i, Fin (k i)) σ Δ),
        ∀ n, c n = M.output (M.eval (Nat.multiDigits k n)) :=
  (rfl)

section Basic

variable {ι : Type*} [Fintype ι] {k : ι → ℕ} [∀ i, NeZero (k i)] {Δ Δ' Δ'' : Type*}
  {c : (ι → ℕ) → Δ} {d : (ι → ℕ) → Δ'}

/-- Unfolding `IsMultiAutomatic` as an equivalence. -/
theorem isMultiAutomatic_iff :
    IsMultiAutomatic k c ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : DFAO (∀ i, Fin (k i)) σ Δ),
        ∀ n, c n = M.output (M.eval (Nat.multiDigits k n)) :=
  Iff.rfl

end Basic

end AutomaticSequence

namespace TauCeti.DFAO

open AutomaticSequence

/-- Any output automaton with finitely many states (in any universe) over `∀ i, Fin (k i)` computes
a multidimensional `k`-automatic array on `Nat.multiDigits k`. -/
theorem isMultiAutomatic {ι : Type*} [Fintype ι] {k : ι → ℕ} [∀ i, NeZero (k i)]
    {Δ σ : Type*} [Finite σ] (M : DFAO (∀ i, Fin (k i)) σ Δ) :
    IsMultiAutomatic k fun n ↦ M.output (M.eval (Nat.multiDigits k n)) := by
  obtain ⟨m, ⟨g⟩⟩ := Finite.exists_equiv_fin σ
  exact ⟨Fin m, inferInstance, DFAO.reindex g M, fun _ ↦ (M.output_eval_reindex g _).symm⟩

end TauCeti.DFAO

namespace AutomaticSequence

open TauCeti

section ReversalAndClosure

variable {ι : Type*} [Fintype ι] {k : ι → ℕ} [∀ i, NeZero (k i)] {Δ Δ' Δ'' : Type*}
  {c : (ι → ℕ) → Δ} {d : (ι → ℕ) → Δ'}

/-- **Reading-direction equivalence for multidimensional automatic arrays.** An array
`c : (ι → ℕ) → Δ` is `k`-automatic if and only if some finite-state output automaton computes `c n`
on the reversed (most-significant-digit-first, leading-zero-padded) words
`Nat.multiDigitsRev k n`. -/
theorem isMultiAutomatic_iff_exists_dfao_multiDigitsRev :
    IsMultiAutomatic k c ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : DFAO (∀ i, Fin (k i)) σ Δ),
        ∀ n, c n = M.output (M.eval (Nat.multiDigitsRev k n)) := by
  constructor
  · intro hc
    obtain ⟨σ, _, M, hM⟩ := isMultiAutomatic_iff.mp hc
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (σ → Set.range M.output)
    refine ⟨Fin m, inferInstance, DFAO.reindex e M.reverse, fun n ↦ ?_⟩
    simpa using hM n
  · rintro ⟨σ, _, M, hM⟩
    simpa only [DFAO.output_eval_reverse, ← Nat.multiDigitsRev_def, ← hM] using
      M.reverse.isMultiAutomatic

private lemma foldl_zeroWordTag_other {α : Type*} [Zero α] [DecidableEq α] (w : List α) :
    w.foldl (fun (t : Fin 3) d ↦ if t = 0 then (if d = 0 then 1 else 2) else 2) 2 = 2 := by
  induction w with
  | nil => rfl
  | cons d w ih => simpa using ih

private lemma foldl_zeroWordTag_eq_one_iff {α : Type*} [Zero α] [DecidableEq α] (w : List α) :
    w.foldl (fun (t : Fin 3) d ↦ if t = 0 then (if d = 0 then 1 else 2) else 2) 0 = 1 ↔
      w = [0] := by
  rcases w with _ | ⟨d₁, _ | ⟨d₂, u⟩⟩
  · simp
  · by_cases hd : d₁ = 0 <;> simp [hd]
  · have hstep : (if d₁ = 0 then (1 : Fin 3) else 2) ≠ 0 := by
      split_ifs <;> decide
    simp only [List.foldl_cons, ↓reduceIte, hstep, foldl_zeroWordTag_other]
    simp

/-- When `2 ≤ k i` for every coordinate `i`, `IsMultiAutomatic k c` is equivalent to computation by
a finite-state output automaton on the nonempty zero-padded words `Nat.multiDigitsNonempty k n`
(under which `0` is represented by `[0]` rather than `[]`). -/
theorem isMultiAutomatic_iff_exists_dfao_multiDigitsNonempty (hk : ∀ i, 2 ≤ k i) :
    IsMultiAutomatic k c ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : DFAO (∀ i, Fin (k i)) σ Δ),
        ∀ n, c n = M.output (M.eval (Nat.multiDigitsNonempty k n)) := by
  classical
  constructor
  · -- Step 1: From `multiDigits` to `multiDigitsNonempty`, track whether the word equals `[0]`.
    intro hc
    obtain ⟨σ, _, M, hM⟩ := isMultiAutomatic_iff.mp hc
    let stepTag : Fin 3 → (∀ i, Fin (k i)) → Fin 3 :=
      fun t d ↦ if t = 0 then (if d = 0 then 1 else 2) else 2
    let N : DFAO (∀ i, Fin (k i)) (σ × Fin 3) Δ :=
      { step := fun q d ↦ (M.step q.1 d, stepTag q.2 d)
        start := (M.start, 0)
        output := fun q ↦ if q.2 = 1 then M.output M.start else M.output q.1 }
    have heval (q : σ × Fin 3) (w : List (∀ i, Fin (k i))) :
        N.evalFrom q w = (M.evalFrom q.1 w, w.foldl stepTag q.2) := by
      induction w generalizing q with
      | nil => simp
      | cons a w ih => simp [N, ih]
    refine ⟨σ × Fin 3, inferInstance, N, fun n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp [N, DFAO.eval_eq_evalFrom, heval, stepTag, hM 0]
    · rw [Nat.multiDigitsNonempty_of_ne_zero hn, DFAO.eval_eq_evalFrom, heval]
      have hne : Nat.multiDigits k n ≠ [0] := by
        intro h0
        apply hn
        calc
          n = Nat.ofMultiDigits k (Nat.multiDigits k n) :=
            (Nat.ofMultiDigits_multiDigits hk n).symm
          _ = Nat.ofMultiDigits k [0] := by rw [h0]
          _ = 0 := by funext i; simp
      have htag : (Nat.multiDigits k n).foldl stepTag 0 ≠ 1 :=
        (foldl_zeroWordTag_eq_one_iff (Nat.multiDigits k n)).not.mpr hne
      simp [N, htag, ← DFAO.eval_eq_evalFrom, hM n]
  · -- Step 2: From `multiDigitsNonempty` to `multiDigits`, add a fresh initial state for `[]`.
    rintro ⟨σ, _, N, hN⟩
    let M : DFAO (∀ i, Fin (k i)) (Option σ) Δ :=
      { step := fun q d ↦ match q with
          | none => some (N.step N.start d)
          | some s => some (N.step s d)
        start := none
        output := fun q ↦ match q with
          | none => N.output (N.step N.start 0)
          | some s => N.output s }
    have heval (s : σ) (w : List (∀ i, Fin (k i))) :
        M.evalFrom (some s) w = some (N.evalFrom s w) := by
      induction w generalizing s with
      | nil => simp
      | cons a w ih => simp [M, ih]
    convert M.isMultiAutomatic with n
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [M, DFAO.eval_singleton] using hN 0
    · have hne : Nat.multiDigits k n ≠ [] := Nat.multiDigits_eq_nil_iff.not.mpr hn
      have hnonempty := Nat.multiDigitsNonempty_of_ne_zero (k := k) hn
      rcases hw : Nat.multiDigits k n with _ | ⟨a, w⟩
      · exact False.elim (hne hw)
      · rw [hN n, hnonempty, hw]
        simp [M, heval]

/-- Post-composing a multidimensional `k`-automatic array with any map preserves
`k`-automaticity. -/
theorem IsMultiAutomatic.map (hc : IsMultiAutomatic k c) (f : Δ → Δ') :
    IsMultiAutomatic k fun n ↦ f (c n) := by
  obtain ⟨σ, _, M, hM⟩ := hc
  simpa [hM] using (M.mapOutput f).isMultiAutomatic

/-- Pairing two multidimensional `k`-automatic arrays produces a `k`-automatic array. -/
theorem IsMultiAutomatic.prodMk (hc : IsMultiAutomatic k c) (hd : IsMultiAutomatic k d) :
    IsMultiAutomatic k fun n ↦ (c n, d n) := by
  obtain ⟨σ, _, M, hM⟩ := hc
  obtain ⟨τ, _, N, hN⟩ := hd
  simpa [hM, hN] using (M.prod N).isMultiAutomatic

/-- Pointwise application of a binary operation preserves multidimensional `k`-automaticity. -/
theorem IsMultiAutomatic.map₂ (hc : IsMultiAutomatic k c) (hd : IsMultiAutomatic k d)
    (f : Δ → Δ' → Δ'') :
    IsMultiAutomatic k fun n ↦ f (c n) (d n) :=
  (hc.prodMk hd).map fun p ↦ f p.1 p.2

/-- Every multidimensional `k`-automatic array takes only finitely many values. -/
theorem IsMultiAutomatic.finite_range (hc : IsMultiAutomatic k c) :
    (Set.range c).Finite := by
  obtain ⟨σ, _, M, hM⟩ := hc
  refine (Set.finite_range M.output).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨_, (hM n).symm⟩

/-- Constant multidimensional arrays are `k`-automatic in every nonzero base tuple `k`. -/
theorem isMultiAutomatic_const (x : Δ) :
    IsMultiAutomatic k fun _ : ι → ℕ ↦ x :=
  (⟨fun _ _ ↦ (), (), fun _ ↦ x⟩ : DFAO (∀ i, Fin (k i)) Unit Δ).isMultiAutomatic

end ReversalAndClosure

/-! ### Negative witness and one-dimensional bridge -/

/-- For any nonzero base pair `k : Fin 2 → ℕ`, the two-dimensional sum array `n ↦ n 0 + n 1` is not
`k`-automatic because its range is infinite. -/
theorem not_isMultiAutomatic_sum (k : Fin 2 → ℕ) [∀ i, NeZero (k i)] :
    ¬ IsMultiAutomatic k (fun n : Fin 2 → ℕ ↦ n 0 + n 1) := fun h ↦ by
  refine Set.infinite_univ (h.finite_range.subset ?_)
  intro m _
  exact ⟨fun i ↦ if i = 0 then m else 0, by simp⟩

/-- Over `Fin 1`, a multidimensional array `c : (Fin 1 → ℕ) → Δ` is `k`-automatic if and only if
the one-dimensional sequence `m ↦ c (fun _ ↦ m)` is `(k 0)`-automatic. -/
theorem isMultiAutomatic_fin_one_iff {k : Fin 1 → ℕ} [∀ i, NeZero (k i)] {Δ : Type*}
    {c : (Fin 1 → ℕ) → Δ} :
    IsMultiAutomatic k c ↔ IsAutomatic (k 0) (fun m ↦ c (fun _ ↦ m)) := by
  rw [isMultiAutomatic_iff, isAutomatic_iff]
  let liftDigit : Fin (k 0) → ∀ i : Fin 1, Fin (k i) :=
    fun d ⟨0, _⟩ ↦ d
  constructor
  · rintro ⟨σ, _, M, hM⟩
    refine ⟨σ, inferInstance, M.comap liftDigit, fun m ↦ ?_⟩
    rw [hM (fun _ ↦ m), DFAO.comap_output, DFAO.eval_comap]
    congr 2
    refine (List.map_injective_iff (f := (· 0)).mpr fun x y h ↦ funext fun ⟨0, _⟩ ↦ h) ?_
    rw [List.map_map]
    simp [liftDigit, Function.comp_def]
  · rintro ⟨σ, _, N, hN⟩
    refine ⟨σ, inferInstance, N.comap (· 0), fun n ↦ ?_⟩
    have hn : n = fun _ ↦ n 0 := funext fun ⟨0, _⟩ ↦ rfl
    conv_lhs => rw [hn]
    rw [hN (n 0), DFAO.comap_output, DFAO.eval_comap, Nat.map_coord_multiDigits,
      Nat.multiDigitsLen_fin_one, Nat.sub_self, List.replicate_zero, List.append_nil]

/-! ### Coordinate synthesis from one-dimensional automatic sequences -/

section CoordinateSynthesis

variable {ι : Type*} [Fintype ι] {k : ι → ℕ} [∀ i, NeZero (k i)]

/-- **Coordinate synthesis for multidimensional automatic arrays.** If `2 ≤ k i` and
`a i : ℕ → Δ i` is `(k i)`-automatic for every coordinate `i : ι`, then for any combining function
`f : (∀ i, Δ i) → Γ`, the multidimensional array `n ↦ f (fun i ↦ a i (n i))` is `k`-automatic. -/
theorem IsMultiAutomatic.of_coord_isAutomatic {Δ : ι → Type*} {Γ : Type*} {a : ∀ i, ℕ → Δ i}
    (hk : ∀ i, 2 ≤ k i) (ha : ∀ i, IsAutomatic (k i) (a i)) (f : (∀ i, Δ i) → Γ) :
    IsMultiAutomatic k (fun n : ι → ℕ ↦ f (fun i ↦ a i (n i))) := by
  have : ∀ i, Finite (kernel (k i) (a i)) := fun i ↦ (ha i).finite_kernel.to_subtype
  let M := (DFAO.pi fun i ↦ kernelDFAO (k i) (a i)).mapOutput f
  convert M.isMultiAutomatic with n
  dsimp only [M]
  rw [DFAO.mapOutput_output, DFAO.eval_mapOutput]
  congr 1
  funext i
  rw [DFAO.pi_output, DFAO.eval_pi, output_eval_kernelDFAO, ← Nat.ofMultiDigits_apply,
    Nat.ofMultiDigits_multiDigits hk]

end CoordinateSynthesis

end AutomaticSequence

namespace TauCeti.IsAutomatic

open AutomaticSequence

/-- Coordinate projection of a one-dimensional `(k i)`-automatic sequence `a : ℕ → Δ` to a
multidimensional array `n ↦ a (n i)` is `k`-automatic whenever `2 ≤ k j` for every `j : ι`. -/
theorem isMultiAutomatic_coord {ι : Type*} [Fintype ι] {k : ι → ℕ} [∀ i, NeZero (k i)]
    {Δ : Type*} {a : ℕ → Δ} (hk : ∀ j, 2 ≤ k j) (i : ι) (ha : IsAutomatic (k i) a) :
    IsMultiAutomatic k fun n : ι → ℕ ↦ a (n i) := by
  have hall : ∀ j : ι, IsAutomatic (k j) (fun m ↦ fun (h : j = i) ↦ a m) := by
    intro j
    by_cases hji : j = i
    · subst hji
      exact ha.map fun x _ ↦ x
    · have heq : (fun m (_ : j = i) ↦ a m) = fun _ h ↦ False.elim (hji h) :=
        funext fun _ ↦ funext fun h ↦ absurd h hji
      rw [heq]
      exact isAutomatic_const (k := k j) fun h ↦ absurd h hji
  exact IsMultiAutomatic.of_coord_isAutomatic hk hall fun g ↦ g i rfl

end TauCeti.IsAutomatic

namespace AutomaticSequence

open TauCeti

/-! ### Non-vacuity witness -/

/-- Positive mixed-radix witness: for `k = (2, 3)` on `Fin 2` (given by `i ↦ (i : ℕ) + 2`), the
array `n ↦ n 0 % 2 + n 1 % 3` is `k`-automatic by `IsMultiAutomatic.of_coord_isAutomatic`. -/
theorem isMultiAutomatic_mixedModAdd :
    IsMultiAutomatic (fun i : Fin 2 ↦ (i : ℕ) + 2)
      (fun n : Fin 2 → ℕ ↦ n 0 % 2 + n 1 % 3) := by
  refine IsMultiAutomatic.of_coord_isAutomatic (ι := Fin 2) (Δ := fun _ ↦ ℕ)
    (a := fun i m ↦ m % ((i : ℕ) + 2)) (fun _ ↦ Nat.le_add_left 2 _) ?_ (fun g ↦ g 0 + g 1)
  intro i
  exact isAutomatic_of_eventually_periodic (N := 0) (p := (i : ℕ) + 2) (Nat.succ_pos _)
    fun m _ ↦ Nat.add_mod_right m ((i : ℕ) + 2)

end AutomaticSequence
