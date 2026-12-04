/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Bounded Finitely Supported Sequences and Generalized Inversions

This module defines finitely supported sequences $S : \mathbb{N} \to \mathbb{N}$ whose entries are
uniformly bounded by a natural number $n$ (`Combinatorics.BoundedString n`), together with their
support bound, total weight, entry multiplicities, truncation/extension equivalences, elementary
constructors, and the generalized inversion statistic (`Combinatorics.boundedInv`) on finite
words in $\{0, \dots, n\}$.

## Main declarations

- `Combinatorics.BoundedString`: finitely supported sequences $\mathbb{N} \to \mathbb{N}$ bounded
  above by $n$.
- `Combinatorics.BoundedString.support`, `Combinatorics.BoundedString.supportBound`,
  `Combinatorics.BoundedString.weight`, `Combinatorics.BoundedString.count`: basic invariants and
  weighted multiplicity decompositions.
- `Combinatorics.BoundedString.single`, `Combinatorics.BoundedString.constPrefix`,
  `Combinatorics.BoundedString.ofFin`, `Combinatorics.BoundedString.toFin`,
  `Combinatorics.BoundedString.equivFinBounded`, `Combinatorics.BoundedString.prepend`,
  `Combinatorics.BoundedString.tail`, `Combinatorics.BoundedString.swapAdj`: constructors,
  finite-length truncation equivalences, and operations.
- `Combinatorics.boundedInv`: generalized inversion number
  $\sum_{i < j} I_i (n - I_j)$ on finite words $I : \mathrm{Fin}\,N \to \mathrm{Fin}\,(n + 1)$.
-/

public section

namespace Combinatorics

/-- A finitely supported sequence `ℕ → ℕ` whose entries are bounded above by `n`. -/
structure BoundedString (n : ℕ) where
  /-- The underlying finitely supported function `ℕ →₀ ℕ`. -/
  toFinsupp : ℕ →₀ ℕ
  /-- Every entry is at most `n`. -/
  le_bound : ∀ i : ℕ, toFinsupp i ≤ n

namespace BoundedString

variable {n : ℕ}

/-- Coercion from a bounded string to its underlying function `ℕ → ℕ`. -/
instance instFunLike : FunLike (BoundedString n) ℕ ℕ where
  coe S := S.toFinsupp
  coe_injective S T h := by
    cases S
    cases T
    congr
    exact DFunLike.coe_injective h

@[simp]
theorem toFinsupp_apply (S : BoundedString n) (i : ℕ) : S.toFinsupp i = S i := by
  rfl

/-- Every entry of a bounded string is at most its bound `n`. -/
theorem apply_le (S : BoundedString n) (i : ℕ) : S i ≤ n :=
  S.le_bound i

/-- Extensionality for bounded strings: two bounded strings are equal iff they agree at every
index. -/
@[ext]
theorem ext {S T : BoundedString n} (h : ∀ i : ℕ, S i = T i) : S = T :=
  DFunLike.ext S T h

/-- Decidable equality on `BoundedString n`, inherited from `ℕ →₀ ℕ`. -/
instance instDecidableEq : DecidableEq (BoundedString n) :=
  fun S T ↦ decidable_of_iff (S.toFinsupp = T.toFinsupp)
    ⟨fun h ↦ ext fun i ↦ by rw [← toFinsupp_apply, ← toFinsupp_apply, h], fun h ↦ h ▸ rfl⟩

/-- The identically zero bounded string. -/
instance instZero : Zero (BoundedString n) where
  zero := ⟨0, fun _ ↦ Nat.zero_le n⟩

/-- `BoundedString n` is inhabited by the zero string. -/
instance instInhabited : Inhabited (BoundedString n) :=
  ⟨0⟩

/-- `BoundedString n` is countable since it embeds into `ℕ →₀ ℕ`. -/
instance instCountable : Countable (BoundedString n) :=
  Function.Injective.countable (f := BoundedString.toFinsupp)
    fun _ _ h ↦ ext fun i ↦ by rw [← toFinsupp_apply, ← toFinsupp_apply, h]

@[simp]
theorem toFinsupp_zero : (0 : BoundedString n).toFinsupp = 0 := by
  rfl

@[simp]
theorem zero_apply (i : ℕ) : (0 : BoundedString n) i = 0 := by
  rfl

/-- Construct a `BoundedString n` computably from a finite superset `s` of its support. -/
private def mkOfSupport (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ i : ℕ, f i ≠ 0 → i ∈ s) (hbound : ∀ i : ℕ, f i ≤ n) : BoundedString n where
  toFinsupp :=
    { support := s.filter fun i ↦ f i ≠ 0
      toFun := f
      mem_support_toFun := fun i ↦ by
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact hf i }
  le_bound := hbound

private theorem mkOfSupport_apply (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ i : ℕ, f i ≠ 0 → i ∈ s) (hbound : ∀ i : ℕ, f i ≤ n) (i : ℕ) :
    mkOfSupport s f hf hbound i = f i :=
  rfl

/-- The finite support `{i | S i ≠ 0}` of a bounded string `S`. -/
def support (S : BoundedString n) : Finset ℕ :=
  S.toFinsupp.support

/-- Definitional unfolding of `BoundedString.support`. -/
theorem support_def (S : BoundedString n) : S.support = S.toFinsupp.support := by
  rfl

@[simp]
theorem mem_support_iff (S : BoundedString n) (i : ℕ) : i ∈ S.support ↔ S i ≠ 0 := by
  rw [support_def, Finsupp.mem_support_iff, toFinsupp_apply]

@[simp]
theorem support_zero : (0 : BoundedString n).support = ∅ := by
  rw [support_def, toFinsupp_zero, Finsupp.support_zero]

@[simp]
theorem support_eq_empty_iff {S : BoundedString n} : S.support = ∅ ↔ S = 0 := by
  constructor
  · intro h
    ext i
    by_contra hi
    have hmem : i ∈ S.support := (mem_support_iff S i).mpr hi
    rw [h] at hmem
    exact Finset.notMem_empty i hmem
  · rintro rfl
    exact support_zero

/-- The strict upper bound on the support of `S`: `max(S.support) + 1` if `S` is nonzero,
and `0` if `S = 0`. -/
def supportBound (S : BoundedString n) : ℕ :=
  if h : S.support.Nonempty then S.support.max' h + 1 else 0

/-- Definitional unfolding of `BoundedString.supportBound`. -/
theorem supportBound_def (S : BoundedString n) :
    S.supportBound = if h : S.support.Nonempty then S.support.max' h + 1 else 0 := by
  rfl

/-- Every nonzero index lies strictly below `S.supportBound`. -/
theorem lt_supportBound_of_ne_zero {S : BoundedString n} {i : ℕ} (hi : S i ≠ 0) :
    i < S.supportBound := by
  have hmem : i ∈ S.support := (mem_support_iff S i).mpr hi
  have hne : S.support.Nonempty := ⟨i, hmem⟩
  rw [supportBound_def]
  split_ifs
  exact Nat.lt_succ_of_le (Finset.le_max' S.support i hmem)

/-- Every index at least `S.supportBound` has entry `0`. -/
theorem apply_eq_zero_of_supportBound_le {S : BoundedString n} {i : ℕ}
    (hi : S.supportBound ≤ i) : S i = 0 := by
  by_contra hne
  exact Nat.not_lt_of_ge hi (lt_supportBound_of_ne_zero hne)

/-- Characterization of upper bounds on `S.supportBound`. -/
theorem supportBound_le_iff {S : BoundedString n} {M : ℕ} :
    S.supportBound ≤ M ↔ ∀ i : ℕ, M ≤ i → S i = 0 := by
  constructor
  · intro hM i hi
    exact apply_eq_zero_of_supportBound_le (le_trans hM hi)
  · intro h
    rw [supportBound_def]
    split_ifs with hne
    · have hmax : S.support.max' hne ∈ S.support := Finset.max'_mem S.support hne
      have hne0 : S (S.support.max' hne) ≠ 0 := (mem_support_iff S _).mp hmax
      by_contra hlt
      exact hne0 (h _ (Nat.le_of_not_lt fun h' ↦ hlt (Nat.succ_le_of_lt h')))
    · exact Nat.zero_le M

/-- The support of `S` is contained in `Finset.range M` whenever `S.supportBound ≤ M`. -/
theorem support_subset_range {S : BoundedString n} {M : ℕ} (hM : S.supportBound ≤ M) :
    S.support ⊆ Finset.range M := by
  intro i hi
  rw [Finset.mem_range]
  exact lt_of_lt_of_le (lt_supportBound_of_ne_zero ((mem_support_iff S i).mp hi)) hM

@[simp]
theorem supportBound_zero : (0 : BoundedString n).supportBound = 0 := by
  rw [supportBound_def, support_zero]
  simp

@[simp]
theorem supportBound_eq_zero_iff {S : BoundedString n} : S.supportBound = 0 ↔ S = 0 := by
  rw [← Nat.le_zero, supportBound_le_iff]
  constructor
  · intro h
    ext i
    exact h i (Nat.zero_le i)
  · rintro rfl i _
    exact zero_apply i

/-- The total weight `∑ i, S i` of a bounded string `S`. -/
def weight (S : BoundedString n) : ℕ :=
  S.toFinsupp.sum fun _ v ↦ v

/-- Definitional unfolding of `BoundedString.weight`. -/
theorem weight_def (S : BoundedString n) : S.weight = S.toFinsupp.sum fun _ v ↦ v := by
  rfl

/-- The weight equals the sum of entries over `S.support`. -/
theorem weight_eq_sum_support (S : BoundedString n) : S.weight = ∑ i ∈ S.support, S i := by
  rfl

/-- The weight equals the sum of entries over `Finset.range M` for any `M ≥ S.supportBound`. -/
theorem weight_eq_sum_range {S : BoundedString n} {M : ℕ} (hM : S.supportBound ≤ M) :
    S.weight = ∑ i ∈ Finset.range M, S i := by
  rw [weight_eq_sum_support]
  refine Finset.sum_subset (support_subset_range hM) ?_
  intro i _ hi
  by_contra hne
  exact hi ((mem_support_iff S i).mpr hne)

@[simp]
theorem weight_zero : (0 : BoundedString n).weight = 0 := by
  rw [weight_eq_sum_support, support_zero, Finset.sum_empty]

@[simp]
theorem weight_eq_zero_iff {S : BoundedString n} : S.weight = 0 ↔ S = 0 := by
  rw [weight_eq_sum_support, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ S.support
    · exact h i hi
    · by_contra hne
      exact hi ((mem_support_iff S i).mpr hne)
  · rintro rfl i hi
    simp at hi

/-- Any single entry of `S` is at most its total weight. -/
theorem apply_le_weight (S : BoundedString n) (i : ℕ) : S i ≤ S.weight := by
  by_cases hi : i ∈ S.support
  · rw [weight_eq_sum_support]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  · have h0 : S i = 0 := by
      by_contra hne
      exact hi ((mem_support_iff S i).mpr hne)
    rw [h0]
    exact Nat.zero_le _

/-- The number of indices `i` in `S.support` with `S i = a`. For `a ≥ 1`, this counts all
occurrences of `a` in `S`. -/
def count (a : ℕ) (S : BoundedString n) : ℕ :=
  (S.support.filter fun i ↦ S i = a).card

/-- Definitional unfolding of `BoundedString.count`. -/
theorem count_def (a : ℕ) (S : BoundedString n) :
    S.count a = (S.support.filter fun i ↦ S i = a).card := by
  rfl

@[simp]
theorem count_zero_val (S : BoundedString n) : count 0 S = 0 := by
  rw [count_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  exact (mem_support_iff S i).mp hi

@[simp]
theorem count_zero (a : ℕ) : (0 : BoundedString n).count a = 0 := by
  rw [count_def, support_zero]
  simp

/-- For `a > n`, no entry of a string bounded by `n` equals `a`. -/
theorem count_eq_zero_of_gt {S : BoundedString n} {a : ℕ} (ha : n < a) : S.count a = 0 := by
  rw [count_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hEq
  exact Nat.not_lt_of_ge (S.apply_le i) (hEq ▸ ha)

/-- For `a ≥ 1` and `M ≥ S.supportBound`, `S.count a` counts indices in `Finset.range M` with
`S i = a`. -/
theorem count_eq_card_filter_range {S : BoundedString n} {a M : ℕ} (ha : 1 ≤ a)
    (hM : S.supportBound ≤ M) :
    S.count a = ((Finset.range M).filter fun i ↦ S i = a).card := by
  rw [count_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, mem_support_iff]
  constructor
  · rintro ⟨hne, hEq⟩
    exact ⟨lt_of_lt_of_le (lt_supportBound_of_ne_zero hne) hM, hEq⟩
  · rintro ⟨_, hEq⟩
    refine ⟨?_, hEq⟩
    omega

/-- Decomposition of `S.weight` by entry values `1, …, n`. -/
theorem weight_eq_sum_count (S : BoundedString n) :
    S.weight = ∑ a ∈ Finset.Icc 1 n, a * S.count a := by
  rw [weight_eq_sum_support]
  have hmaps : ∀ i ∈ S.support, S i ∈ Finset.Icc 1 n := by
    intro i hi
    rw [Finset.mem_Icc]
    have hne : S i ≠ 0 := (mem_support_iff S i).mp hi
    exact ⟨Nat.pos_of_ne_zero hne, S.apply_le i⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [count_def, Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2)]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- For binary strings (`n = 1`), the weight equals the count of `1`s. -/
theorem weight_one_eq_count (S : BoundedString 1) : S.weight = S.count 1 := by
  rw [weight_eq_sum_count]
  simp

/-- For ternary strings (`n = 2`), the weight equals `count 1 + 2 * count 2`. -/
theorem weight_two_eq_count (S : BoundedString 2) :
    S.weight = S.count 1 + 2 * S.count 2 := by
  rw [weight_eq_sum_count]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp

/-- The bounded string with value `v ≤ n` at index `k` and `0` elsewhere. -/
def single (n k v : ℕ) (hv : v ≤ n) : BoundedString n :=
  mkOfSupport {k} (fun i ↦ if i = k then v else 0)
    (fun i hi ↦ by
      rw [Finset.mem_singleton]
      by_contra h
      exact hi (ite_eq_right_iff.mpr fun heq ↦ (h heq).elim))
    (fun i ↦ by
      split_ifs
      · exact hv
      · exact Nat.zero_le n)

@[simp]
theorem single_apply (n k v : ℕ) (hv : v ≤ n) (i : ℕ) :
    single n k v hv i = if i = k then v else 0 := by
  exact mkOfSupport_apply _ _ _ _ i

@[simp]
theorem single_zero (n k : ℕ) : single n k 0 (Nat.zero_le n) = 0 := by
  ext i
  simp

/-- The support bound of `single n k v hv` is at most `k + 1`. -/
theorem supportBound_single_le (n k v : ℕ) (hv : v ≤ n) :
    (single n k v hv).supportBound ≤ k + 1 := by
  rw [supportBound_le_iff]
  intro i hi
  rw [single_apply, ite_eq_right_iff]
  intro h
  omega

/-- For `v ≠ 0`, the support bound of `single n k v hv` is `k + 1`. -/
theorem supportBound_single_of_ne_zero (n k v : ℕ) (hv : v ≤ n) (hv0 : v ≠ 0) :
    (single n k v hv).supportBound = k + 1 := by
  refine le_antisymm (supportBound_single_le n k v hv) ?_
  exact Nat.succ_le_of_lt (lt_supportBound_of_ne_zero (by simpa using hv0))

@[simp]
theorem weight_single (n k v : ℕ) (hv : v ≤ n) : (single n k v hv).weight = v := by
  rw [weight_eq_sum_range (supportBound_single_le n k v hv)]
  simp only [single_apply]
  rw [Finset.sum_ite_eq']
  simp

/-- The bounded string equal to `v ≤ n` on `{0, …, K - 1}` and `0` on `[K, ∞)`. -/
def constPrefix (n K v : ℕ) (hv : v ≤ n) : BoundedString n :=
  mkOfSupport (Finset.range K) (fun i ↦ if i < K then v else 0)
    (fun i hi ↦ by
      rw [Finset.mem_range]
      by_contra h
      exact hi (ite_eq_right_iff.mpr fun hlt ↦ (h hlt).elim))
    (fun i ↦ by
      split_ifs
      · exact hv
      · exact Nat.zero_le n)

@[simp]
theorem constPrefix_apply (n K v : ℕ) (hv : v ≤ n) (i : ℕ) :
    constPrefix n K v hv i = if i < K then v else 0 := by
  exact mkOfSupport_apply _ _ _ _ i

/-- The support bound of `constPrefix n K v hv` is at most `K`. -/
theorem supportBound_constPrefix_le (n K v : ℕ) (hv : v ≤ n) :
    (constPrefix n K v hv).supportBound ≤ K := by
  rw [supportBound_le_iff]
  intro i hi
  rw [constPrefix_apply, ite_eq_right_iff]
  intro hlt
  omega

/-- For `v ≠ 0`, the support bound of `constPrefix n K v hv` equals `K`. -/
theorem supportBound_constPrefix_of_ne_zero (n K v : ℕ) (hv : v ≤ n) (hv0 : v ≠ 0) :
    (constPrefix n K v hv).supportBound = K := by
  refine le_antisymm (supportBound_constPrefix_le n K v hv) ?_
  cases K with
  | zero => exact Nat.zero_le _
  | succ K' =>
    have hne : constPrefix n (K' + 1) v hv K' ≠ 0 := by
      rw [constPrefix_apply, ite_eq_left_iff.mpr (fun h ↦ (h (Nat.lt_succ_self K')).elim)]
      exact hv0
    exact Nat.succ_le_of_lt (lt_supportBound_of_ne_zero hne)

@[simp]
theorem weight_constPrefix (n K v : ℕ) (hv : v ≤ n) :
    (constPrefix n K v hv).weight = K * v := by
  rw [weight_eq_sum_range (supportBound_constPrefix_le n K v hv)]
  have hsum : ∑ i ∈ Finset.range K, constPrefix n K v hv i = ∑ _i ∈ Finset.range K, v := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [constPrefix_apply, ite_eq_left_iff]
    intro hnot
    exact (hnot (Finset.mem_range.mp hi)).elim
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Embed a finite word `v : Fin L → Fin (n + 1)` as a bounded string supported in `{0, …, L - 1}`.
-/
def ofFin {L : ℕ} (v : Fin L → Fin (n + 1)) : BoundedString n :=
  mkOfSupport (Finset.range L)
    (fun i ↦ if h : i < L then (v ⟨i, h⟩ : ℕ) else 0)
    (fun i hi ↦ by
      rw [Finset.mem_range]
      by_contra h
      exact hi (dite_eq_right_iff.mpr fun hlt ↦ (h hlt).elim))
    (fun i ↦ by
      split_ifs with h
      · exact Nat.le_of_lt_succ (v ⟨i, h⟩).isLt
      · exact Nat.zero_le n)

@[simp]
theorem ofFin_apply {L : ℕ} (v : Fin L → Fin (n + 1)) (i : ℕ) :
    ofFin v i = if h : i < L then (v ⟨i, h⟩ : ℕ) else 0 := by
  exact mkOfSupport_apply _ _ _ _ i

/-- The support bound of `ofFin v` is at most `L`. -/
theorem supportBound_ofFin_le {L : ℕ} (v : Fin L → Fin (n + 1)) :
    (ofFin v).supportBound ≤ L := by
  rw [supportBound_le_iff]
  intro i hi
  rw [ofFin_apply, dite_eq_right_iff]
  intro hlt
  omega

/-- The weight of `ofFin v` equals the sum of the entries of `v`. -/
theorem weight_ofFin {L : ℕ} (v : Fin L → Fin (n + 1)) :
    (ofFin v).weight = ∑ i : Fin L, (v i : ℕ) := by
  rw [weight_eq_sum_range (supportBound_ofFin_le v), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Restrict a bounded string `S` to its length-`L` prefix `Fin L → Fin (n + 1)`. -/
def toFin (L : ℕ) (S : BoundedString n) : Fin L → Fin (n + 1) :=
  fun i ↦ ⟨S i, Nat.lt_succ_of_le (S.le_bound i)⟩

/-- Definitional unfolding of `BoundedString.toFin`. -/
theorem toFin_def (L : ℕ) (S : BoundedString n) :
    S.toFin L = fun i ↦ ⟨S i, Nat.lt_succ_of_le (S.le_bound i)⟩ := by
  rfl

@[simp]
theorem toFin_apply_val (L : ℕ) (S : BoundedString n) (i : Fin L) :
    (S.toFin L i : ℕ) = S i := by
  rfl

@[simp]
theorem toFin_ofFin {L : ℕ} (v : Fin L → Fin (n + 1)) : (ofFin v).toFin L = v := by
  funext i
  ext
  simp

/-- A bounded string with `S.supportBound ≤ L` is recovered from its length-`L` prefix. -/
theorem ofFin_toFin {L : ℕ} {S : BoundedString n} (hL : S.supportBound ≤ L) :
    ofFin (S.toFin L) = S := by
  ext i
  rw [ofFin_apply]
  split_ifs with h
  · exact toFin_apply_val L S ⟨i, h⟩
  · exact (apply_eq_zero_of_supportBound_le (le_trans hL (Nat.le_of_not_lt h))).symm

/-- Equivalence between bounded strings with `supportBound ≤ L` and finite words
`Fin L → Fin (n + 1)`. -/
def equivFinBounded (n L : ℕ) :
    { S : BoundedString n // S.supportBound ≤ L } ≃ (Fin L → Fin (n + 1)) where
  toFun S := S.1.toFin L
  invFun v := ⟨ofFin v, supportBound_ofFin_le v⟩
  left_inv S := Subtype.ext (ofFin_toFin S.2)
  right_inv v := toFin_ofFin v

@[simp]
theorem equivFinBounded_apply (n L : ℕ) (S : { S : BoundedString n // S.supportBound ≤ L }) :
    equivFinBounded n L S = S.1.toFin L := by
  rfl

@[simp]
theorem equivFinBounded_symm_apply (n L : ℕ) (v : Fin L → Fin (n + 1)) :
    ((equivFinBounded n L).symm v).1 = ofFin v := by
  rfl

/-- Constructive `Fintype` instance on bounded strings of support bound at most `L`. -/
instance instFintypeBounded (n L : ℕ) :
    Fintype { S : BoundedString n // S.supportBound ≤ L } :=
  Fintype.ofEquiv (Fin L → Fin (n + 1)) (equivFinBounded n L).symm

/-- Prepend a finite word `v : Fin K → Fin (n + 1)` to a bounded string `S`. -/
def prepend {K : ℕ} (v : Fin K → Fin (n + 1)) (S : BoundedString n) : BoundedString n :=
  mkOfSupport (Finset.range (K + S.supportBound))
    (fun i ↦ if h : i < K then (v ⟨i, h⟩ : ℕ) else S (i - K))
    (fun i hi ↦ by
      rw [Finset.mem_range]
      by_contra hge
      have hK : ¬ i < K := by omega
      have hval : (if h : i < K then (v ⟨i, h⟩ : ℕ) else S (i - K)) = S (i - K) :=
        dite_eq_right_iff.mpr fun h ↦ (hK h).elim
      rw [hval] at hi
      exact hi (apply_eq_zero_of_supportBound_le (by omega)))
    (fun i ↦ by
      split_ifs with h
      · exact Nat.le_of_lt_succ (v ⟨i, h⟩).isLt
      · exact S.le_bound (i - K))

@[simp]
theorem prepend_apply {K : ℕ} (v : Fin K → Fin (n + 1)) (S : BoundedString n) (i : ℕ) :
    prepend v S i = if h : i < K then (v ⟨i, h⟩ : ℕ) else S (i - K) := by
  exact mkOfSupport_apply _ _ _ _ i

/-- The support bound of `prepend v S` is at most `K + S.supportBound`. -/
theorem supportBound_prepend_le {K : ℕ} (v : Fin K → Fin (n + 1)) (S : BoundedString n) :
    (prepend v S).supportBound ≤ K + S.supportBound := by
  rw [supportBound_le_iff]
  intro i hi
  rw [prepend_apply, dite_eq_right_iff.mpr (fun h ↦ by omega)]
  exact apply_eq_zero_of_supportBound_le (by omega)

/-- The weight of `prepend v S` equals the sum of `v` plus `S.weight`. -/
theorem weight_prepend {K : ℕ} (v : Fin K → Fin (n + 1)) (S : BoundedString n) :
    (prepend v S).weight = (∑ i : Fin K, (v i : ℕ)) + S.weight := by
  rw [weight_eq_sum_range (supportBound_prepend_le v S), Finset.sum_range_add]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  · rw [weight_eq_sum_range (le_refl S.supportBound)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [prepend_apply, dite_eq_right_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel_left]

/-- Shift a bounded string left by one position: `S.tail i = S (i + 1)`. -/
def tail (S : BoundedString n) : BoundedString n :=
  mkOfSupport (Finset.range (S.supportBound - 1))
    (fun i ↦ S (i + 1))
    (fun i hi ↦ by
      rw [Finset.mem_range]
      have hlt := lt_supportBound_of_ne_zero hi
      omega)
    (fun i ↦ S.le_bound (i + 1))

@[simp]
theorem tail_apply (S : BoundedString n) (i : ℕ) : S.tail i = S (i + 1) := by
  exact mkOfSupport_apply _ _ _ _ i

/-- The support bound of `S.tail` is at most `S.supportBound - 1`. -/
theorem supportBound_tail_le (S : BoundedString n) :
    S.tail.supportBound ≤ S.supportBound - 1 := by
  rw [supportBound_le_iff]
  intro i hi
  rw [tail_apply]
  exact apply_eq_zero_of_supportBound_le (by omega)

/-- Splitting off the `0`-th entry gives `S.weight = S 0 + S.tail.weight`. -/
theorem weight_eq_apply_zero_add_weight_tail (S : BoundedString n) :
    S.weight = S 0 + S.tail.weight := by
  rw [weight_eq_sum_range (Nat.le_succ S.supportBound), Finset.sum_range_succ']
  rw [add_comm]
  congr 1
  rw [weight_eq_sum_range (le_trans (supportBound_tail_le S) (Nat.sub_le _ _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tail_apply]

/-- The weight of `S.tail` equals `S.weight - S 0`. -/
theorem weight_tail (S : BoundedString n) : S.tail.weight = S.weight - S 0 := by
  have h := weight_eq_apply_zero_add_weight_tail S
  omega

/-- Swap the entries of `S` at adjacent indices `k` and `k + 1`. -/
def swapAdj (k : ℕ) (S : BoundedString n) : BoundedString n :=
  mkOfSupport (Finset.range (max S.supportBound (k + 2)))
    (fun i ↦ if i = k then S (k + 1) else if i = k + 1 then S k else S i)
    (fun i hi ↦ by
      rw [Finset.mem_range]
      by_cases h1 : i = k
      · omega
      · by_cases h2 : i = k + 1
        · omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)] at hi
          exact lt_of_lt_of_le (lt_supportBound_of_ne_zero hi) (le_max_left _ _))
    (fun i ↦ by
      split_ifs
      · exact S.le_bound (k + 1)
      · exact S.le_bound k
      · exact S.le_bound i)

@[simp]
theorem swapAdj_apply (k : ℕ) (S : BoundedString n) (i : ℕ) :
    swapAdj k S i = if i = k then S (k + 1) else if i = k + 1 then S k else S i := by
  exact mkOfSupport_apply _ _ _ _ i

/-- The support bound of `swapAdj k S` is at most `max S.supportBound (k + 2)`. -/
theorem supportBound_swapAdj_le (k : ℕ) (S : BoundedString n) :
    (swapAdj k S).supportBound ≤ max S.supportBound (k + 2) := by
  rw [supportBound_le_iff]
  intro i hi
  rw [swapAdj_apply]
  split_ifs with h1 h2
  · omega
  · omega
  · exact apply_eq_zero_of_supportBound_le (le_trans (le_max_left _ _) hi)

@[simp]
theorem swapAdj_swapAdj (k : ℕ) (S : BoundedString n) : swapAdj k (swapAdj k S) = S := by
  ext i
  simp only [swapAdj_apply]
  by_cases h1 : i = k
  · subst h1
    simp
  · by_cases h2 : i = k + 1
    · subst h2
      simp
    · simp [h1, h2]

@[simp]
theorem weight_swapAdj (k : ℕ) (S : BoundedString n) : (swapAdj k S).weight = S.weight := by
  let M := max S.supportBound (k + 2)
  rw [weight_eq_sum_range (supportBound_swapAdj_le k S),
      weight_eq_sum_range (le_max_left S.supportBound (k + 2))]
  refine Finset.sum_bij (fun i _ ↦ Equiv.swap k (k + 1) i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  · intro i _ j _ h
    exact (Equiv.swap k (k + 1)).injective h
  · intro j hj
    refine ⟨Equiv.swap k (k + 1) j, ?_, Equiv.swap_apply_self k (k + 1) j⟩
    rw [Finset.mem_range] at hj ⊢
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  · intro i _
    rw [swapAdj_apply, Equiv.swap_apply_def]
    split_ifs <;> rfl

@[simp]
theorem count_swapAdj (k a : ℕ) (S : BoundedString n) : (swapAdj k S).count a = S.count a := by
  rw [count_def, count_def]
  refine Finset.card_bij (fun i _ ↦ Equiv.swap k (k + 1) i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, mem_support_iff] at hi ⊢
    have hval : S (Equiv.swap k (k + 1) i) = swapAdj k S i := by
      rw [swapAdj_apply, Equiv.swap_apply_def]
      split_ifs <;> rfl
    rw [hval]
    exact hi
  · intro i _ j _ h
    exact (Equiv.swap k (k + 1)).injective h
  · intro j hj
    refine ⟨Equiv.swap k (k + 1) j, ?_, Equiv.swap_apply_self k (k + 1) j⟩
    simp only [Finset.mem_filter, mem_support_iff] at hj ⊢
    have hval : swapAdj k S (Equiv.swap k (k + 1) j) = S j := by
      rw [swapAdj_apply, Equiv.swap_apply_def]
      by_cases h1 : j = k
      · subst h1
        simp
      · by_cases h2 : j = k + 1
        · subst h2
          simp
        · simp [h1, h2]
    rw [hval]
    exact hj

end BoundedString

/-- Generalized inversion number `∑_{i < j} I_i * (n - I_j)` for a finite word
`I : Fin N → Fin (n + 1)`. -/
def boundedInv (n : ℕ) {N : ℕ} (I : Fin N → Fin (n + 1)) : ℕ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then (I i : ℕ) * (n - (I j : ℕ)) else 0

/-- Definitional unfolding of `Combinatorics.boundedInv`. -/
theorem boundedInv_def (n : ℕ) {N : ℕ} (I : Fin N → Fin (n + 1)) :
    boundedInv n I =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then (I i : ℕ) * (n - (I j : ℕ)) else 0 := by
  rfl

@[simp]
theorem boundedInv_zero_len (n : ℕ) (I : Fin 0 → Fin (n + 1)) : boundedInv n I = 0 := by
  rw [boundedInv_def]
  simp

@[simp]
theorem boundedInv_const_top (n N : ℕ) :
    boundedInv n (fun _ : Fin N ↦ Fin.last n) = 0 := by
  rw [boundedInv_def]
  simp

@[simp]
theorem boundedInv_const_zero (n N : ℕ) :
    boundedInv n (fun _ : Fin N ↦ (0 : Fin (n + 1))) = 0 := by
  rw [boundedInv_def]
  simp

@[simp]
theorem boundedInv_cons_zero (n : ℕ) {N : ℕ} (I : Fin N → Fin (n + 1)) :
    boundedInv n (Fin.cons 0 I) = boundedInv n I := by
  let f : Fin (N + 1) → Fin (n + 1) := Fin.cons 0 I
  change boundedInv n f = boundedInv n I
  rw [boundedInv_def, boundedInv_def, Fin.sum_univ_succ]
  have hhead :
      ∑ j : Fin (N + 1),
        (if (0 : Fin (N + 1)) < j then (f 0 : ℕ) * (n - (f j : ℕ)) else 0) = 0 := by
    simp [f]
  rw [hhead, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_succ]
  have hzero :
      (if i.succ < (0 : Fin (N + 1)) then (f i.succ : ℕ) * (n - (f 0 : ℕ)) else 0) = 0 := by
    simp
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [f, Fin.succ_lt_succ_iff]

@[simp]
theorem boundedInv_snoc_top (n : ℕ) {N : ℕ} (I : Fin N → Fin (n + 1)) :
    boundedInv n (Fin.snoc I (Fin.last n)) = boundedInv n I := by
  rw [boundedInv_def, boundedInv_def, Fin.sum_univ_castSucc]
  have hlast :
      ∑ j : Fin (N + 1),
        (if Fin.last N < j then
          ((Fin.snoc (α := fun _ ↦ Fin (n + 1)) I (Fin.last n)) (Fin.last N) : ℕ) *
            (n - ((Fin.snoc (α := fun _ ↦ Fin (n + 1)) I (Fin.last n)) j : ℕ))
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hlt
    exact (not_lt_of_ge (Fin.le_last j) hlt).elim
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  have htop :
      (if i.castSucc < Fin.last N then
        ((Fin.snoc (α := fun _ ↦ Fin (n + 1)) I (Fin.last n)) i.castSucc : ℕ) *
          (n - ((Fin.snoc (α := fun _ ↦ Fin (n + 1)) I (Fin.last n)) (Fin.last N) : ℕ))
      else 0) = 0 := by
    simp
  rw [htop, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- For binary words (`n = 1`), `boundedInv 1 I` counts pairs `(i, j)` with `i < j` and
`I j < I i`. -/
theorem boundedInv_one_eq_card_inversions {N : ℕ} (I : Fin N → Fin 2) :
    boundedInv 1 I =
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ I p.2 < I p.1).card := by
  rw [boundedInv_def, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : (I i : ℕ) = 0 ∨ (I i : ℕ) = 1 := by omega
  have hj : (I j : ℕ) = 0 ∨ (I j : ℕ) = 1 := by omega
  by_cases hlt : i < j
  · rcases hi with hi | hi <;> rcases hj with hj | hj
    · simp [hlt, hi, hj, Fin.lt_def]
    · simp [hlt, hi, hj, Fin.lt_def]
    · simp [hlt, hi, hj, Fin.lt_def]
    · simp [hlt, hi, hj, Fin.lt_def]
  · simp [hlt]

end Combinatorics
