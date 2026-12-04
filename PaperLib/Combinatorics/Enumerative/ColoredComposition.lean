module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.FinRange

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Colored Compositions, Integer Signatures, and Crossing Bilinear Forms

This module develops basic enumerative structures for nonnegative integer signatures,
colored compositions indexed by `Fin n`, coordinate sums and color-shift operators on
integer weight vectors, tuple reversal, and the upper-triangular crossing bilinear form
$\sum_{i < j} X_i Y_j$.

## Main definitions

- `Combinatorics.Signature`: a finite weakly decreasing list of nonnegative integers,
  together with `length`, `size`, `multiplicity`, and cumulative `multiplicityLe`.
- `Combinatorics.ColoredComposition`: an `n`-tuple of signatures indexed by color
  `c : Fin n`, together with `colorLength`, `length`, `size`, `toList`,
  `suffixLength`, `multiplicityGe`, `multiplicityLeGe`, and their `ℕ`-indexed
  variants `multiplicityGeNat` and `multiplicityLeGeNat`.
- `Combinatorics.coordSum`, `Combinatorics.coordIntervalSum`,
  `Combinatorics.coordSuffixSum`, `Combinatorics.stdBasis`, `Combinatorics.colorAdd`,
  `Combinatorics.colorSub`, `Combinatorics.colorSwap`, `Combinatorics.tupleReverse`,
  and `Combinatorics.crossingForm`.

## Axioms

All results in this module depend only on standard Lean axioms.
-/

public section

namespace Combinatorics

/-! ### Nonnegative integer signatures -/

/-- A nonnegative integer signature is a finite weakly decreasing list of natural numbers. -/
@[ext]
structure Signature where
  /-- The underlying weakly decreasing list of nonnegative integer parts. -/
  parts : List ℕ
  /-- The parts are arranged in weakly decreasing order. -/
  sorted : parts.Pairwise (· ≥ ·)
  deriving DecidableEq

namespace Signature

/-- The empty signature with no parts. -/
def empty : Signature :=
  ⟨[], List.Pairwise.nil⟩

/-- The signature consisting of `ℓ` zero parts. -/
def zeros (ℓ : ℕ) : Signature :=
  ⟨List.replicate ℓ 0, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩

/-- The number of parts of a signature. -/
def length (lam : Signature) : ℕ :=
  lam.parts.length

/-- The sum of all parts of a signature. -/
def size (lam : Signature) : ℕ :=
  lam.parts.sum

/-- The multiplicity of `k` as a part of `lam`. -/
def multiplicity (lam : Signature) (k : ℕ) : ℕ :=
  lam.parts.count k

/-- The cumulative multiplicity of parts in `lam` that are at most `k`. -/
def multiplicityLe (lam : Signature) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), lam.multiplicity j

/-- Unfolding lemma for `Signature.length`. -/
theorem length_def (lam : Signature) : lam.length = lam.parts.length := by rfl

/-- Unfolding lemma for `Signature.size`. -/
theorem size_def (lam : Signature) : lam.size = lam.parts.sum := by rfl

/-- Unfolding lemma for `Signature.multiplicity`. -/
theorem multiplicity_def (lam : Signature) (k : ℕ) :
    lam.multiplicity k = lam.parts.count k := by rfl

/-- Unfolding lemma for `Signature.multiplicityLe`. -/
theorem multiplicityLe_def (lam : Signature) (k : ℕ) :
    lam.multiplicityLe k = ∑ j ∈ Finset.range (k + 1), lam.multiplicity j := by rfl

@[simp]
theorem empty_parts : empty.parts = [] := by rfl

@[simp]
theorem empty_length : empty.length = 0 := by rfl

@[simp]
theorem empty_size : empty.size = 0 := by rfl

@[simp]
theorem empty_multiplicity (k : ℕ) : empty.multiplicity k = 0 := by rfl

@[simp]
theorem empty_multiplicityLe (k : ℕ) : empty.multiplicityLe k = 0 := by
  simp [multiplicityLe_def]

@[simp]
theorem zeros_parts (ℓ : ℕ) : (zeros ℓ).parts = List.replicate ℓ 0 := by rfl

@[simp]
theorem zeros_length (ℓ : ℕ) : (zeros ℓ).length = ℓ := by
  simp [length_def]

@[simp]
theorem zeros_size (ℓ : ℕ) : (zeros ℓ).size = 0 := by
  simp [size_def]

@[simp]
theorem zeros_multiplicity (ℓ k : ℕ) :
    (zeros ℓ).multiplicity k = if k = 0 then ℓ else 0 := by
  rw [multiplicity_def, zeros_parts, List.count_replicate]
  by_cases hk : k = 0
  · subst hk; simp
  · have hne : (0 == k) = false := beq_false_of_ne (Ne.symm hk)
    simp [hk, hne]

@[simp]
theorem zeros_multiplicityLe (ℓ k : ℕ) : (zeros ℓ).multiplicityLe k = ℓ := by
  rw [multiplicityLe_def]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0

@[simp]
theorem multiplicityLe_zero (lam : Signature) :
    lam.multiplicityLe 0 = lam.multiplicity 0 := by
  simp [multiplicityLe_def]

/-- Recurrence for cumulative multiplicity upon incrementing the threshold `k`. -/
theorem multiplicityLe_succ (lam : Signature) (k : ℕ) :
    lam.multiplicityLe (k + 1) = lam.multiplicityLe k + lam.multiplicity (k + 1) := by
  simp [multiplicityLe_def, Finset.sum_range_succ]

private theorem sum_count_range_eq_length_filter (l : List ℕ) (M : ℕ) :
    ∑ j ∈ Finset.range M, l.count j = (l.filter (· < M)).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hsplit :
        ∑ j ∈ Finset.range M, (a :: t).count j =
          (∑ j ∈ Finset.range M, if j = a then 1 else 0) +
            ∑ j ∈ Finset.range M, t.count j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [List.count_cons]
      by_cases h : j = a
      · subst h; simp [Nat.add_comm]
      · have hne : (a == j) = false := beq_false_of_ne (Ne.symm h)
        simp [h, hne]
    rw [hsplit, ih]
    by_cases ha : a < M
    · have h1 : ∑ j ∈ Finset.range M, (if j = a then 1 else 0) = 1 := by
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr ha]
      simp [h1, ha, Nat.add_comm]
    · have h0 : ∑ j ∈ Finset.range M, (if j = a then 1 else 0) = 0 := by
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_range, ha]
      simp [h0, ha]

/-- Cumulative multiplicity equals the number of parts bounded above by `k`. -/
theorem multiplicityLe_eq_count_filter (lam : Signature) (k : ℕ) :
    lam.multiplicityLe k = (lam.parts.filter (· ≤ k)).length := by
  rw [multiplicityLe_def]
  simp only [multiplicity_def]
  rw [sum_count_range_eq_length_filter]
  exact congrArg List.length (List.filter_congr fun x _ ↦ decide_eq_decide.mpr Nat.lt_succ_iff)

/-- Cumulative multiplicity is monotone in the threshold `k`. -/
theorem multiplicityLe_mono (lam : Signature) {a b : ℕ} (h : a ≤ b) :
    lam.multiplicityLe a ≤ lam.multiplicityLe b := by
  rw [multiplicityLe_def, multiplicityLe_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right h 1))

/-- Cumulative multiplicity as a monotone function `ℕ → ℕ`. -/
theorem monotone_multiplicityLe (lam : Signature) : Monotone lam.multiplicityLe :=
  fun _ _ h ↦ lam.multiplicityLe_mono h

/-- Cumulative multiplicity is bounded above by the signature length. -/
theorem multiplicityLe_le_length (lam : Signature) (k : ℕ) :
    lam.multiplicityLe k ≤ lam.length := by
  rw [multiplicityLe_eq_count_filter, length_def]
  exact List.length_filter_le _ _

/-- If every part of `lam` is at most `k`, then `lam.multiplicityLe k` equals `lam.length`. -/
theorem multiplicityLe_eq_length_of_forall_le (lam : Signature) (k : ℕ)
    (h : ∀ x ∈ lam.parts, x ≤ k) : lam.multiplicityLe k = lam.length := by
  rw [multiplicityLe_eq_count_filter, length_def]
  rw [List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (h x hx))]

/-- Every individual part multiplicity is at most the signature length. -/
theorem multiplicity_le_length (lam : Signature) (k : ℕ) :
    lam.multiplicity k ≤ lam.length := by
  rw [multiplicity_def, length_def]
  exact List.count_le_length

/-- If all parts of `lam` are strictly below `M`, their multiplicities sum to `lam.length`. -/
theorem sum_multiplicity_eq_length (lam : Signature) (M : ℕ)
    (h : ∀ x ∈ lam.parts, x < M) :
    ∑ j ∈ Finset.range M, lam.multiplicity j = lam.length := by
  simp only [multiplicity_def]
  rw [sum_count_range_eq_length_filter, length_def]
  rw [List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (h x hx))]

end Signature

/-! ### Colored compositions -/

/-- An `n`-colored composition assigns a nonnegative integer signature to each color
`c : Fin n`. -/
@[ext]
structure ColoredComposition (n : ℕ) where
  /-- The signature of parts carrying color `c`. -/
  part : Fin n → Signature

instance instDecidableEqColoredComposition {n : ℕ} : DecidableEq (ColoredComposition n) :=
  fun μ ν ↦
    decidable_of_iff (μ.part = ν.part) ⟨ColoredComposition.ext,
      fun h ↦ congrArg ColoredComposition.part h⟩

namespace ColoredComposition

/-- The empty `n`-colored composition whose color components are all empty. -/
def empty (n : ℕ) : ColoredComposition n :=
  ⟨fun _ ↦ Signature.empty⟩

/-- The `n`-colored composition whose color `c` consists of `ℓ c` zeros. -/
def zeros {n : ℕ} (ℓ : Fin n → ℕ) : ColoredComposition n :=
  ⟨fun c ↦ Signature.zeros (ℓ c)⟩

/-- The number of parts of color `c` in `μ`. -/
def colorLength {n : ℕ} (μ : ColoredComposition n) (c : Fin n) : ℕ :=
  (μ.part c).length

/-- The total number of parts in `μ` across all colors. -/
def length {n : ℕ} (μ : ColoredComposition n) : ℕ :=
  ∑ c : Fin n, μ.colorLength c

/-- The total sum of all parts in `μ` across all colors. -/
def size {n : ℕ} (μ : ColoredComposition n) : ℕ :=
  ∑ c : Fin n, (μ.part c).size

/-- Flattening of `μ` into a single list of parts ordered by color `0, 1, …, n - 1`. -/
def toList {n : ℕ} (μ : ColoredComposition n) : List ℕ :=
  (List.finRange n).flatMap (fun c ↦ (μ.part c).parts)

/-- The total number of parts of color at least `c` (indexed by `c : ℕ`). -/
def suffixLength {n : ℕ} (μ : ColoredComposition n) (c : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i.1), μ.colorLength i

/-- The multiplicity of `k` among parts of color at least `c : Fin n`. -/
def multiplicityGe {n : ℕ} (μ : ColoredComposition n) (c : Fin n) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i), (μ.part i).multiplicity k

/-- The cumulative multiplicity of parts `≤ k` of color at least `c : Fin n`. -/
def multiplicityLeGe {n : ℕ} (μ : ColoredComposition n) (c : Fin n) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i), (μ.part i).multiplicityLe k

/-- The multiplicity of `k` among parts of color at least `c : ℕ` (zero for `n ≤ c`). -/
def multiplicityGeNat {n : ℕ} (μ : ColoredComposition n) (c k : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i.1), (μ.part i).multiplicity k

/-- The cumulative multiplicity of parts `≤ k` of color at least `c : ℕ`
(zero for `n ≤ c`). -/
def multiplicityLeGeNat {n : ℕ} (μ : ColoredComposition n) (c k : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i.1), (μ.part i).multiplicityLe k

/-- Unfolding lemma for `ColoredComposition.colorLength`. -/
theorem colorLength_def {n : ℕ} (μ : ColoredComposition n) (c : Fin n) :
    μ.colorLength c = (μ.part c).length := by rfl

/-- Unfolding lemma for `ColoredComposition.length`. -/
theorem length_def {n : ℕ} (μ : ColoredComposition n) :
    μ.length = ∑ c : Fin n, μ.colorLength c := by rfl

/-- Unfolding lemma for `ColoredComposition.size`. -/
theorem size_def {n : ℕ} (μ : ColoredComposition n) :
    μ.size = ∑ c : Fin n, (μ.part c).size := by rfl

/-- Unfolding lemma for `ColoredComposition.toList`. -/
theorem toList_def {n : ℕ} (μ : ColoredComposition n) :
    μ.toList = (List.finRange n).flatMap (fun c ↦ (μ.part c).parts) := by rfl

/-- Unfolding lemma for `ColoredComposition.suffixLength`. -/
theorem suffixLength_def {n : ℕ} (μ : ColoredComposition n) (c : ℕ) :
    μ.suffixLength c =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i.1), μ.colorLength i := by rfl

/-- Unfolding lemma for `ColoredComposition.multiplicityGe`. -/
theorem multiplicityGe_def {n : ℕ} (μ : ColoredComposition n) (c : Fin n) (k : ℕ) :
    μ.multiplicityGe c k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i), (μ.part i).multiplicity k := by rfl

/-- Unfolding lemma for `ColoredComposition.multiplicityLeGe`. -/
theorem multiplicityLeGe_def {n : ℕ} (μ : ColoredComposition n) (c : Fin n) (k : ℕ) :
    μ.multiplicityLeGe c k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i), (μ.part i).multiplicityLe k := by rfl

/-- Unfolding lemma for `ColoredComposition.multiplicityGeNat`. -/
theorem multiplicityGeNat_def {n : ℕ} (μ : ColoredComposition n) (c k : ℕ) :
    μ.multiplicityGeNat c k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i.1), (μ.part i).multiplicity k := by rfl

/-- Unfolding lemma for `ColoredComposition.multiplicityLeGeNat`. -/
theorem multiplicityLeGeNat_def {n : ℕ} (μ : ColoredComposition n) (c k : ℕ) :
    μ.multiplicityLeGeNat c k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i.1), (μ.part i).multiplicityLe k := by rfl

@[simp]
theorem empty_part (n : ℕ) (c : Fin n) : (empty n).part c = Signature.empty := by rfl

@[simp]
theorem empty_colorLength (n : ℕ) (c : Fin n) : (empty n).colorLength c = 0 := by rfl

@[simp]
theorem empty_length (n : ℕ) : (empty n).length = 0 := by
  simp [length_def]

@[simp]
theorem empty_size (n : ℕ) : (empty n).size = 0 := by
  simp [size_def]

@[simp]
theorem empty_toList (n : ℕ) : (empty n).toList = [] := by
  simp [toList_def]

@[simp]
theorem empty_suffixLength (n c : ℕ) : (empty n).suffixLength c = 0 := by
  simp [suffixLength_def]

@[simp]
theorem empty_multiplicityGe (n : ℕ) (c : Fin n) (k : ℕ) :
    (empty n).multiplicityGe c k = 0 := by
  simp [multiplicityGe_def]

@[simp]
theorem empty_multiplicityLeGe (n : ℕ) (c : Fin n) (k : ℕ) :
    (empty n).multiplicityLeGe c k = 0 := by
  simp [multiplicityLeGe_def]

@[simp]
theorem empty_multiplicityGeNat (n c k : ℕ) : (empty n).multiplicityGeNat c k = 0 := by
  simp [multiplicityGeNat_def]

@[simp]
theorem empty_multiplicityLeGeNat (n c k : ℕ) : (empty n).multiplicityLeGeNat c k = 0 := by
  simp [multiplicityLeGeNat_def]

@[simp]
theorem zeros_part {n : ℕ} (ℓ : Fin n → ℕ) (c : Fin n) :
    (zeros ℓ).part c = Signature.zeros (ℓ c) := by rfl

@[simp]
theorem zeros_colorLength {n : ℕ} (ℓ : Fin n → ℕ) (c : Fin n) :
    (zeros ℓ).colorLength c = ℓ c := by
  simp [colorLength_def]

@[simp]
theorem zeros_length {n : ℕ} (ℓ : Fin n → ℕ) : (zeros ℓ).length = ∑ c : Fin n, ℓ c := by
  simp [length_def]

@[simp]
theorem zeros_size {n : ℕ} (ℓ : Fin n → ℕ) : (zeros ℓ).size = 0 := by
  simp [size_def]

@[simp]
theorem zeros_suffixLength {n : ℕ} (ℓ : Fin n → ℕ) (c : ℕ) :
    (zeros ℓ).suffixLength c =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i.1), ℓ i := by
  simp [suffixLength_def]

@[simp]
theorem zeros_multiplicityGeNat {n : ℕ} (ℓ : Fin n → ℕ) (c k : ℕ) :
    (zeros ℓ).multiplicityGeNat c k =
      if k = 0 then ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i.1), ℓ i else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [multiplicityGeNat_def]
  · simp [multiplicityGeNat_def, hk]

@[simp]
theorem zeros_multiplicityLeGeNat {n : ℕ} (ℓ : Fin n → ℕ) (c k : ℕ) :
    (zeros ℓ).multiplicityLeGeNat c k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c ≤ i.1), ℓ i := by
  simp [multiplicityLeGeNat_def]

private theorem list_sum_map_finRange : ∀ {n : ℕ} (f : Fin n → ℕ),
    ((List.finRange n).map f).sum = ∑ c : Fin n, f c
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (list_sum_map_finRange (fun i : Fin n ↦ f i.succ))

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun a ↦ (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

/-- The length of the flattened list equals the total length of `μ`. -/
theorem toList_length {n : ℕ} (μ : ColoredComposition n) : μ.toList.length = μ.length := by
  rw [toList_def, List.length_flatMap, length_def]
  simpa [colorLength_def, Signature.length_def] using
    list_sum_map_finRange (fun c : Fin n ↦ (μ.part c).parts.length)

/-- The sum of the flattened list equals the total size of `μ`. -/
theorem toList_sum {n : ℕ} (μ : ColoredComposition n) : μ.toList.sum = μ.size := by
  rw [toList_def, list_sum_flatMap, size_def]
  simpa [Signature.size_def] using
    list_sum_map_finRange (fun c : Fin n ↦ (μ.part c).parts.sum)

/-- Equivalence between `Fin n`-indexed and `ℕ`-indexed suffix multiplicities. -/
theorem multiplicityGe_eq_nat {n : ℕ} (μ : ColoredComposition n) (c : Fin n) (k : ℕ) :
    μ.multiplicityGe c k = μ.multiplicityGeNat c.1 k := by
  rfl

/-- Equivalence between `Fin n`-indexed and `ℕ`-indexed cumulative suffix multiplicities. -/
theorem multiplicityLeGe_eq_nat {n : ℕ} (μ : ColoredComposition n) (c : Fin n) (k : ℕ) :
    μ.multiplicityLeGe c k = μ.multiplicityLeGeNat c.1 k := by
  rfl

/-- Suffix multiplicity vanishes for color indices `c ≥ n`. -/
theorem multiplicityGeNat_of_ge {n : ℕ} (μ : ColoredComposition n) {c : ℕ} (hc : n ≤ c) (k : ℕ) :
    μ.multiplicityGeNat c k = 0 := by
  rw [multiplicityGeNat_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hle : c ≤ i.1 := (Finset.mem_filter.mp hi).2
  exact absurd (le_trans hc hle) (not_le_of_gt i.2)

/-- Cumulative suffix multiplicity vanishes for color indices `c ≥ n`. -/
theorem multiplicityLeGeNat_of_ge {n : ℕ} (μ : ColoredComposition n) {c : ℕ} (hc : n ≤ c)
    (k : ℕ) : μ.multiplicityLeGeNat c k = 0 := by
  rw [multiplicityLeGeNat_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hle : c ≤ i.1 := (Finset.mem_filter.mp hi).2
  exact absurd (le_trans hc hle) (not_le_of_gt i.2)

@[simp]
theorem multiplicityLeGeNat_zero_val {n : ℕ} (μ : ColoredComposition n) (c : ℕ) :
    μ.multiplicityLeGeNat c 0 = μ.multiplicityGeNat c 0 := by
  simp [multiplicityLeGeNat_def, multiplicityGeNat_def]

/-- Incrementing the part-size threshold adds the exact multiplicity at `k + 1`. -/
theorem multiplicityLeGeNat_succ_val {n : ℕ} (μ : ColoredComposition n) (c k : ℕ) :
    μ.multiplicityLeGeNat c (k + 1) =
      μ.multiplicityLeGeNat c k + μ.multiplicityGeNat c (k + 1) := by
  rw [multiplicityLeGeNat_def, multiplicityLeGeNat_def, multiplicityGeNat_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Signature.multiplicityLe_succ (μ.part i) k

private theorem filter_ge_eq_insert_succ {n : ℕ} (c : Fin n) :
    Finset.univ.filter (fun i : Fin n ↦ c.1 ≤ i.1) =
      insert c (Finset.univ.filter (fun i : Fin n ↦ c.1 + 1 ≤ i.1)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · left; exact Fin.ext heq.symm
    · right; exact Nat.succ_le_of_lt hlt
  · rintro (rfl | h)
    · exact le_rfl
    · exact Nat.le_of_succ_le h

/-- Splitting off color `c` from the suffix sum of exact multiplicities. -/
theorem multiplicityGeNat_sub_succ_color {n : ℕ} (μ : ColoredComposition n) (c : Fin n) (k : ℕ) :
    μ.multiplicityGeNat c.1 k =
      (μ.part c).multiplicity k + μ.multiplicityGeNat (c.1 + 1) k := by
  rw [multiplicityGeNat_def, multiplicityGeNat_def, filter_ge_eq_insert_succ]
  rw [Finset.sum_insert]
  simp

/-- Splitting off color `c` from the suffix sum of cumulative multiplicities. -/
theorem multiplicityLeGeNat_sub_succ_color {n : ℕ} (μ : ColoredComposition n) (c : Fin n)
    (k : ℕ) :
    μ.multiplicityLeGeNat c.1 k =
      (μ.part c).multiplicityLe k + μ.multiplicityLeGeNat (c.1 + 1) k := by
  rw [multiplicityLeGeNat_def, multiplicityLeGeNat_def, filter_ge_eq_insert_succ]
  rw [Finset.sum_insert]
  simp

/-- Cumulative suffix multiplicity is antitone in the color cutoff `c`. -/
theorem multiplicityLeGeNat_antitone_color {n : ℕ} (μ : ColoredComposition n) {c₁ c₂ : ℕ}
    (hc : c₁ ≤ c₂) (k : ℕ) :
    μ.multiplicityLeGeNat c₂ k ≤ μ.multiplicityLeGeNat c₁ k := by
  rw [multiplicityLeGeNat_def, multiplicityLeGeNat_def]
  refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact le_trans hc hi

/-- Cumulative suffix multiplicity is monotone in the part-size threshold `k`. -/
theorem multiplicityLeGeNat_mono_val {n : ℕ} (μ : ColoredComposition n) (c : ℕ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    μ.multiplicityLeGeNat c k₁ ≤ μ.multiplicityLeGeNat c k₂ := by
  rw [multiplicityLeGeNat_def, multiplicityLeGeNat_def]
  exact Finset.sum_le_sum fun i _ ↦ Signature.multiplicityLe_mono (μ.part i) hk

/-- Cumulative suffix multiplicity is bounded above by the suffix length. -/
theorem multiplicityLeGeNat_le_suffixLength {n : ℕ} (μ : ColoredComposition n) (c k : ℕ) :
    μ.multiplicityLeGeNat c k ≤ μ.suffixLength c := by
  rw [multiplicityLeGeNat_def, suffixLength_def]
  exact Finset.sum_le_sum fun i _ ↦ Signature.multiplicityLe_le_length (μ.part i) k

end ColoredComposition

/-! ### Coordinate sums, color shifts, reversal, and crossing bilinear form -/

/-- The sum of all coordinates of a vector `X : Fin n → R`. -/
def coordSum {n : ℕ} {R : Type*} [AddCommMonoid R] (X : Fin n → R) : R :=
  ∑ k : Fin n, X k

/-- The sum of coordinates `X k` over indices `k : Fin n` satisfying `i ≤ k ≤ j`. -/
def coordIntervalSum {n : ℕ} {R : Type*} [AddCommMonoid R] (X : Fin n → R) (i j : ℕ) : R :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k.1 ∧ k.1 ≤ j), X k

/-- The sum of coordinates `X k` over suffix indices `k : Fin n` satisfying `c ≤ k`. -/
def coordSuffixSum {n : ℕ} {R : Type*} [AddCommMonoid R] (X : Fin n → R) (c : ℕ) : R :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ c ≤ k.1), X k

/-- The `i`-th standard basis vector in `Fin n → R`. -/
def stdBasis {n : ℕ} {R : Type*} [Zero R] [One R] (i : Fin n) : Fin n → R :=
  fun k ↦ if k = i then 1 else 0

/-- Increment the `i`-th coordinate of a natural-number color count vector `A` by `1`. -/
def colorAdd {n : ℕ} (A : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  Function.update A i (A i + 1)

/-- Decrement the `j`-th coordinate of a natural-number color count vector `A` by `1`. -/
def colorSub {n : ℕ} (A : Fin n → ℕ) (j : Fin n) : Fin n → ℕ :=
  Function.update A j (A j - 1)

/-- Increment coordinate `i` and decrement coordinate `j` of a color count vector `A`. -/
def colorSwap {n : ℕ} (A : Fin n → ℕ) (i j : Fin n) : Fin n → ℕ :=
  colorSub (colorAdd A i) j

/-- Reverse a `k`-tuple `w : Fin k → α` via `Fin.rev`. -/
def tupleReverse {k : ℕ} {α : Type*} (w : Fin k → α) : Fin k → α :=
  fun i ↦ w i.rev

/-- The upper-triangular crossing bilinear form `∑_{i < j} X i * Y j`. -/
def crossingForm {n : ℕ} {R : Type*} [CommSemiring R] (X Y : Fin n → R) : R :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), X i * Y j

/-- Unfolding lemma for `coordSum`. -/
theorem coordSum_def {n : ℕ} {R : Type*} [AddCommMonoid R] (X : Fin n → R) :
    coordSum X = ∑ k : Fin n, X k := by rfl

/-- Unfolding lemma for `coordIntervalSum`. -/
theorem coordIntervalSum_def {n : ℕ} {R : Type*} [AddCommMonoid R] (X : Fin n → R) (i j : ℕ) :
    coordIntervalSum X i j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k.1 ∧ k.1 ≤ j), X k := by rfl

/-- Unfolding lemma for `coordSuffixSum`. -/
theorem coordSuffixSum_def {n : ℕ} {R : Type*} [AddCommMonoid R] (X : Fin n → R) (c : ℕ) :
    coordSuffixSum X c = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ c ≤ k.1), X k := by rfl

/-- Unfolding lemma for `stdBasis`. -/
theorem stdBasis_def {n : ℕ} {R : Type*} [Zero R] [One R] (i : Fin n) :
    stdBasis (R := R) i = fun k ↦ if k = i then 1 else 0 := by rfl

/-- Unfolding lemma for `colorAdd`. -/
theorem colorAdd_def {n : ℕ} (A : Fin n → ℕ) (i : Fin n) :
    colorAdd A i = Function.update A i (A i + 1) := by rfl

/-- Unfolding lemma for `colorSub`. -/
theorem colorSub_def {n : ℕ} (A : Fin n → ℕ) (j : Fin n) :
    colorSub A j = Function.update A j (A j - 1) := by rfl

/-- Unfolding lemma for `colorSwap`. -/
theorem colorSwap_def {n : ℕ} (A : Fin n → ℕ) (i j : Fin n) :
    colorSwap A i j = colorSub (colorAdd A i) j := by rfl

/-- Unfolding lemma for `tupleReverse`. -/
theorem tupleReverse_def {k : ℕ} {α : Type*} (w : Fin k → α) :
    tupleReverse w = fun i ↦ w i.rev := by rfl

/-- Unfolding lemma for `crossingForm`. -/
theorem crossingForm_def {n : ℕ} {R : Type*} [CommSemiring R] (X Y : Fin n → R) :
    crossingForm X Y =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), X i * Y j := by rfl

@[simp]
theorem stdBasis_apply {n : ℕ} {R : Type*} [Zero R] [One R] (i k : Fin n) :
    stdBasis (R := R) i k = if k = i then 1 else 0 := by rfl

/-- `stdBasis` agrees with `Pi.single i 1`. -/
theorem stdBasis_eq_single {n : ℕ} {R : Type*} [Zero R] [One R] (i : Fin n) :
    stdBasis (R := R) i = Pi.single i 1 := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

@[simp]
theorem colorAdd_apply {n : ℕ} (A : Fin n → ℕ) (i k : Fin n) :
    colorAdd A i k = if k = i then A i + 1 else A k := by
  rw [colorAdd_def, Function.update_apply]

@[simp]
theorem colorSub_apply {n : ℕ} (A : Fin n → ℕ) (j k : Fin n) :
    colorSub A j k = if k = j then A j - 1 else A k := by
  rw [colorSub_def, Function.update_apply]

@[simp]
theorem colorSwap_apply {n : ℕ} (A : Fin n → ℕ) (i j k : Fin n) :
    colorSwap A i j k =
      if k = j then (if j = i then A i + 1 else A j) - 1
      else if k = i then A i + 1 else A k := by
  simp [colorSwap_def]

@[simp]
theorem tupleReverse_apply {k : ℕ} {α : Type*} (w : Fin k → α) (i : Fin k) :
    tupleReverse w i = w i.rev := by rfl

@[simp]
theorem tupleReverse_tupleReverse {k : ℕ} {α : Type*} (w : Fin k → α) :
    tupleReverse (tupleReverse w) = w := by
  funext i
  simp

@[simp]
theorem coordSum_zero {n : ℕ} {R : Type*} [AddCommMonoid R] :
    coordSum (0 : Fin n → R) = 0 := by
  simp [coordSum_def]

/-- `coordSum` is additive in the vector argument. -/
theorem coordSum_add {n : ℕ} {R : Type*} [AddCommMonoid R] (X Y : Fin n → R) :
    coordSum (X + Y) = coordSum X + coordSum Y := by
  simp [coordSum_def, Finset.sum_add_distrib]

@[simp]
theorem coordSum_stdBasis {n : ℕ} {R : Type*} [AddCommMonoid R] [One R] (i : Fin n) :
    coordSum (stdBasis (R := R) i) = 1 := by
  simp [coordSum_def]

/-- Incrementing one coordinate increases `coordSum` by `1`. -/
@[simp]
theorem coordSum_colorAdd {n : ℕ} (A : Fin n → ℕ) (i : Fin n) :
    coordSum (colorAdd A i) = coordSum A + 1 := by
  rw [coordSum_def, coordSum_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest :
      ∑ k ∈ Finset.univ.erase i, colorAdd A i k = ∑ k ∈ Finset.univ.erase i, A k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [Finset.ne_of_mem_erase hk]
  rw [hrest]
  simp only [colorAdd_apply, ite_true]
  omega

/-- Decrementing a positive coordinate decreases `coordSum` by `1`. -/
theorem coordSum_colorSub {n : ℕ} (A : Fin n → ℕ) (j : Fin n) (hj : 1 ≤ A j) :
    coordSum (colorSub A j) = coordSum A - 1 := by
  rw [coordSum_def, coordSum_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest :
      ∑ k ∈ Finset.univ.erase j, colorSub A j k = ∑ k ∈ Finset.univ.erase j, A k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [Finset.ne_of_mem_erase hk]
  rw [hrest]
  simp only [colorSub_apply, ite_true]
  omega

/-- Swapping one unit from color `j` to color `i` preserves `coordSum` whenever `1 ≤ A j`. -/
theorem coordSum_colorSwap {n : ℕ} (A : Fin n → ℕ) (i j : Fin n) (hj : 1 ≤ A j) :
    coordSum (colorSwap A i j) = coordSum A := by
  rw [colorSwap_def, coordSum_colorSub (colorAdd A i) j]
  · rw [coordSum_colorAdd]
    omega
  · by_cases h : j = i
    · subst h; simp
    · simpa [h] using hj

/-- The suffix sum starting at index `0` equals the total coordinate sum. -/
@[simp]
theorem coordSuffixSum_zero {n : ℕ} {R : Type*} [AddCommMonoid R] (X : Fin n → R) :
    coordSuffixSum X 0 = coordSum X := by
  simp [coordSuffixSum_def, coordSum_def]

/-- The suffix sum vanishes for cutoffs `c ≥ n`. -/
theorem coordSuffixSum_of_ge {n : ℕ} {R : Type*} [AddCommMonoid R] (X : Fin n → R) {c : ℕ}
    (hc : n ≤ c) : coordSuffixSum X c = 0 := by
  rw [coordSuffixSum_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hle : c ≤ k.1 := (Finset.mem_filter.mp hk).2
  exact absurd (le_trans hc hle) (not_le_of_gt k.2)

/-- Splitting off the leading term `X c` from `coordSuffixSum X c.1`. -/
theorem coordSuffixSum_succ {n : ℕ} {R : Type*} [AddCommMonoid R] (X : Fin n → R) (c : Fin n) :
    coordSuffixSum X c.1 = X c + coordSuffixSum X (c.1 + 1) := by
  rw [coordSuffixSum_def, coordSuffixSum_def]
  have hset :
      Finset.univ.filter (fun k : Fin n ↦ c.1 ≤ k.1) =
        insert c (Finset.univ.filter (fun k : Fin n ↦ c.1 + 1 ≤ k.1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.eq_or_lt_of_le h with heq | hlt
      · left; exact Fin.ext heq.symm
      · right; exact Nat.succ_le_of_lt hlt
    · rintro (rfl | h)
      · exact le_rfl
      · exact Nat.le_of_succ_le h
  rw [hset, Finset.sum_insert]
  simp

/-- The suffix length of a colored composition equals the coordinate suffix sum of its
color lengths. -/
theorem ColoredComposition.suffixLength_eq_coordSuffixSum {n : ℕ} (μ : ColoredComposition n)
    (c : ℕ) : μ.suffixLength c = coordSuffixSum μ.colorLength c := by rfl

/-- An interval sum over an empty range `j < i` vanishes. -/
theorem coordIntervalSum_of_gt {n : ℕ} {R : Type*} [AddCommMonoid R] (X : Fin n → R) {i j : ℕ}
    (hij : j < i) : coordIntervalSum X i j = 0 := by
  rw [coordIntervalSum_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have h := (Finset.mem_filter.mp hk).2
  exact absurd (le_trans h.1 h.2) (not_le_of_gt hij)

@[simp]
theorem crossingForm_zero_left {n : ℕ} {R : Type*} [CommSemiring R] (Y : Fin n → R) :
    crossingForm (0 : Fin n → R) Y = 0 := by
  simp [crossingForm_def]

@[simp]
theorem crossingForm_zero_right {n : ℕ} {R : Type*} [CommSemiring R] (X : Fin n → R) :
    crossingForm X (0 : Fin n → R) = 0 := by
  simp [crossingForm_def]

/-- `crossingForm` is additive in the left argument. -/
theorem crossingForm_add_left {n : ℕ} {R : Type*} [CommSemiring R] (X₁ X₂ Y : Fin n → R) :
    crossingForm (X₁ + X₂) Y = crossingForm X₁ Y + crossingForm X₂ Y := by
  simp only [crossingForm_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `crossingForm` is additive in the right argument. -/
theorem crossingForm_add_right {n : ℕ} {R : Type*} [CommSemiring R] (X Y₁ Y₂ : Fin n → R) :
    crossingForm X (Y₁ + Y₂) = crossingForm X Y₁ + crossingForm X Y₂ := by
  simp only [crossingForm_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `crossingForm` is homogeneous in the left argument. -/
theorem crossingForm_smul_left {n : ℕ} {R : Type*} [CommSemiring R] (r : R) (X Y : Fin n → R) :
    crossingForm (r • X) Y = r * crossingForm X Y := by
  simp only [crossingForm_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- `crossingForm` is homogeneous in the right argument. -/
theorem crossingForm_smul_right {n : ℕ} {R : Type*} [CommSemiring R] (r : R) (X Y : Fin n → R) :
    crossingForm X (r • Y) = r * crossingForm X Y := by
  simp only [crossingForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact mul_left_comm (X i) r (Y j)

/-- Ring homomorphisms commute with `crossingForm`. -/
theorem crossingForm_map {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (X Y : Fin n → R) :
    f (crossingForm X Y) = crossingForm (fun i ↦ f (X i)) (fun i ↦ f (Y i)) := by
  simp only [crossingForm_def, map_sum, map_mul]

/-- Coercion from `ℕ` into a commutative semiring commutes with `crossingForm`. -/
theorem crossingForm_natCast {n : ℕ} {R : Type*} [CommSemiring R] (X Y : Fin n → ℕ) :
    ((crossingForm X Y : ℕ) : R) =
      crossingForm (fun i ↦ (X i : R)) (fun i ↦ (Y i : R)) :=
  crossingForm_map (Nat.castRingHom R) X Y

/-- Coercion from `ℤ` into a commutative ring commutes with `crossingForm`. -/
theorem crossingForm_intCast {n : ℕ} {R : Type*} [CommRing R] (X Y : Fin n → ℤ) :
    ((crossingForm X Y : ℤ) : R) =
      crossingForm (fun i ↦ (X i : R)) (fun i ↦ (Y i : R)) :=
  crossingForm_map (Int.castRingHom R) X Y

/-- Evaluating `crossingForm` on a left standard basis vector yields a strict suffix sum. -/
theorem crossingForm_stdBasis_left {n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n)
    (Y : Fin n → R) :
    crossingForm (stdBasis (R := R) i) Y = coordSuffixSum Y (i.1 + 1) := by
  rw [crossingForm_def, coordSuffixSum_def]
  rw [Finset.sum_eq_single i]
  · simp only [stdBasis_apply, ite_true, one_mul]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.lt_def.trans Nat.succ_le_iff.symm
  · intro b _ hb
    simp [hb]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Evaluating `crossingForm` on two standard basis vectors tests strict order `i < j`. -/
theorem crossingForm_stdBasis_stdBasis {n : ℕ} {R : Type*} [CommSemiring R] (i j : Fin n) :
    crossingForm (stdBasis (R := R) i) (stdBasis (R := R) j) = if i < j then 1 else 0 := by
  rw [crossingForm_stdBasis_left, coordSuffixSum_def]
  by_cases hij : i < j
  · have hj : j ∈ Finset.univ.filter (fun k : Fin n ↦ i.1 + 1 ≤ k.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Nat.succ_le_of_lt (Fin.lt_def.mp hij)
    rw [Finset.sum_eq_single j]
    · simp [hij]
    · intro k _ hk
      simp [hk]
    · intro hnj
      exact absurd hj hnj
  · simp only [hij, ite_false]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt : i < k := by
      have hle : i.1 + 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
      exact Fin.lt_def.mpr (Nat.lt_of_succ_le hle)
    have hne : k ≠ j := fun hkj ↦ hij (hkj ▸ hlt)
    simp [hne]

/-! ### Concrete witnesses -/

/-- Example signature `(3, 1, 1, 0)` witnessing nontrivial length, size, and multiplicities. -/
@[expose]
def exampleSignature : Signature :=
  ⟨[3, 1, 1, 0], by decide⟩

/-- Unfolding lemma for `exampleSignature`. -/
theorem exampleSignature_def :
    exampleSignature = ⟨[3, 1, 1, 0], by decide⟩ := by
  rfl

/-- Exact values of length, size, and multiplicities on `exampleSignature`. -/
theorem exampleSignature_values :
    exampleSignature.length = 4 ∧
    exampleSignature.size = 5 ∧
    exampleSignature.multiplicity 1 = 2 ∧
    exampleSignature.multiplicityLe 1 = 3 := by
  refine ⟨by rfl, by rfl, by rfl, ?_⟩
  decide

/-- Example `2`-colored composition `((3, 1, 1, 0), (2, 0))`. -/
@[expose]
def exampleComp2 : ColoredComposition 2 :=
  ⟨![exampleSignature, ⟨[2, 0], by decide⟩]⟩

/-- Unfolding lemma for `exampleComp2`. -/
theorem exampleComp2_def :
    exampleComp2 = ⟨![exampleSignature, ⟨[2, 0], by decide⟩]⟩ := by
  rfl

/-- Exact length, size, and cumulative suffix multiplicities on `exampleComp2`. -/
theorem exampleComp2_values :
    exampleComp2.length = 6 ∧
    exampleComp2.size = 7 ∧
    exampleComp2.multiplicityLeGe 0 1 = 4 ∧
    exampleComp2.multiplicityLeGe 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Example `3`-colored composition `((2, 1), (3, 0, 0), (1))`. -/
@[expose]
def exampleComp3 : ColoredComposition 3 :=
  ⟨![⟨[2, 1], by decide⟩, ⟨[3, 0, 0], by decide⟩, ⟨[1], by decide⟩]⟩

/-- Unfolding lemma for `exampleComp3`. -/
theorem exampleComp3_def :
    exampleComp3 = ⟨![⟨[2, 1], by decide⟩, ⟨[3, 0, 0], by decide⟩, ⟨[1], by decide⟩]⟩ := by
  rfl

/-- Exact length, size, and cumulative suffix multiplicities on `exampleComp3`. -/
theorem exampleComp3_values :
    exampleComp3.length = 6 ∧
    exampleComp3.size = 7 ∧
    exampleComp3.multiplicityLeGe 0 1 = 4 ∧
    exampleComp3.multiplicityLeGe 1 1 = 3 ∧
    exampleComp3.multiplicityLeGe 2 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Exact evaluation of `crossingForm` on concrete `2`- and `3`-vectors. -/
theorem example_crossingForm_values :
    crossingForm (![2, 5] : Fin 2 → ℕ) (![3, 7] : Fin 2 → ℕ) = 14 ∧
    crossingForm (![1, 2, 3] : Fin 3 → ℕ) (![4, 5, 6] : Fin 3 → ℕ) = 23 ∧
    crossingForm (![1, -2, 3] : Fin 3 → ℤ) (![4, 5, -1] : Fin 3 → ℤ) = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end Combinatorics
