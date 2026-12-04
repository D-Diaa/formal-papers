/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

import Mathlib.Data.Fin.VecNotation
public import PaperLib.GroupTheory.Perm.MiddleOrder

/-!
# Permutations with `{0, 1}`-Valued Lehmer Codes

This module develops the combinatorics of permutations $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$
whose Lehmer code `Equiv.Perm.lehmerCode` takes values in $\{0, 1\}$, connecting their maximal
$1^k 0$ run decomposition to contiguous increasing cycles and to the left middle order
`Equiv.Perm.LeftMiddle`:

1. **`{0, 1}`-valued Lehmer codes**: `PaperLib.Equiv.Perm.IsZeroOneLehmer σ` asserts
   `∀ i : Fin n, σ.lehmerCode i ≤ 1`. It is decidable, holds for `1`, and is downward closed under
   `Equiv.Perm.LeftMiddleLE`.
2. **Maximal `1^k 0` Lehmer runs and contiguous increasing cycles**:
   `PaperLib.Equiv.Perm.IsLehmerRun σ a b` captures a maximal contiguous interval
   $[a, b] \subseteq \mathrm{Fin}\,n$ where `σ.lehmerCode` equals `1` on $[a, b)$ and `0` at $b$
   (and at $a - 1$ when $a > 0$). These runs partition `Fin n`, and `σ` acts on each run $[a, b]$
   as the contiguous increasing cycle $a \mapsto a + 1 \mapsto \cdots \mapsto b \mapsto a$
   (`PaperLib.Equiv.Perm.IsZeroOneLehmer.apply_of_isLehmerRun`), with a converse characterization
   (`PaperLib.Equiv.Perm.isZeroOneLehmer_of_contiguousCycles`).
3. **Top element `finRotate n`**: `PaperLib.Equiv.Perm.lehmerCode_finRotate` computes the Lehmer
   code of `finRotate n`, showing that the $\{0, 1\}$-Lehmer permutations form the principal order
   ideal below `finRotate n` in `Equiv.Perm.LeftMiddle`
   (`PaperLib.Equiv.Perm.isZeroOneLehmer_iff_leftMiddleLE_finRotate`,
   `PaperLib.Equiv.Perm.LeftMiddle.le_finRotate_iff`).
4. **Covering relations as adjacent cycle-joining**: raising a `0` entry at $k$ to `1` merges the
   adjacent runs $[a, k]$ and $[k + 1, b]$ into $[a, b]$ and multiplies $\sigma$ on the left by
   `Equiv.swap a (k + 1)` and on the right by `Equiv.swap k b`
   (`PaperLib.Equiv.Perm.IsZeroOneLehmer.cover_eq_swap_mul`,
   `PaperLib.Equiv.Perm.IsZeroOneLehmer.covBy_exists_swap_mul`).

All results in this module are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Equiv.Perm.IsZeroOneLehmer`: predicate asserting `∀ i : Fin n, σ.lehmerCode i ≤ 1`.
- `PaperLib.Equiv.Perm.IsLehmerRun`: maximal contiguous `1^k 0` run `[a, b]` in `σ.lehmerCode`.

## Main results

- `PaperLib.Equiv.Perm.exists_isLehmerRun_containing`, `PaperLib.Equiv.Perm.IsLehmerRun.eq_of_mem`:
  partition of `Fin n` into unique maximal Lehmer runs.
- `PaperLib.Equiv.Perm.IsZeroOneLehmer.remainingVals_of_pred_eq_zero`,
  `PaperLib.Equiv.Perm.IsZeroOneLehmer.apply_of_isLehmerRun`,
  `PaperLib.Equiv.Perm.isZeroOneLehmer_of_contiguousCycles`: contiguous increasing cycle
  characterization.
- `PaperLib.Equiv.Perm.lehmerCode_finRotate`,
  `PaperLib.Equiv.Perm.isZeroOneLehmer_iff_leftMiddleLE_finRotate`,
  `PaperLib.Equiv.Perm.LeftMiddle.le_finRotate_iff`: principal order ideal below `finRotate n`.
- `PaperLib.Equiv.Perm.IsZeroOneLehmer.isLehmerRun_join`,
  `PaperLib.Equiv.Perm.IsZeroOneLehmer.cover_eq_swap_mul`,
  `PaperLib.Equiv.Perm.IsZeroOneLehmer.covBy_exists_swap_mul`: covering relations as adjacent
  cycle-joining.

## References

- D. H. Lehmer, *Teaching combinatorial tricks to a computer*, Proc. Sympos. Appl. Math. 10
  (1960), 179–193, `doi:10.1090/psapm/010/0113289`.
- M. Bouvel, L. Ferrari, and B. E. Tenner, *Between Weak and Bruhat: The Middle Order on
  Permutations*, Graphs and Combinatorics 41 (2025), no. 1, `doi:10.1007/s00373-024-02885-3`.
- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, Cambridge Studies in Advanced Mathematics,
  Cambridge University Press, 1997, `doi:10.1017/cbo9780511805967`.
- D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*, 3rd ed.,
  Addison-Wesley, 1997, ISBN 0-201-89683-4.
- A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics,
  Springer, 2005, ISBN 978-3-540-44238-7.

## Tags

Lehmer code, permutation, middle order, contiguous cycle
-/

public section

open Equiv Equiv.Perm

namespace PaperLib.Equiv.Perm

section ZeroOneLehmerPredicate

variable {n : ℕ}

/-- A permutation `σ : Perm (Fin n)` has a `{0, 1}`-valued Lehmer code if every entry
`σ.lehmerCode i` is at most `1`. -/
@[expose] def IsZeroOneLehmer (σ : Perm (Fin n)) : Prop :=
  ∀ i : Fin n, σ.lehmerCode i ≤ 1

/-- Definitional unfolding of `PaperLib.Equiv.Perm.IsZeroOneLehmer`. -/
theorem isZeroOneLehmer_def (σ : Perm (Fin n)) :
    IsZeroOneLehmer σ = ∀ i : Fin n, σ.lehmerCode i ≤ 1 := by rfl

/-- Characterization of `PaperLib.Equiv.Perm.IsZeroOneLehmer` via pointwise bounds on
`lehmerCode`. -/
@[grind =]
theorem isZeroOneLehmer_iff {σ : Perm (Fin n)} :
    IsZeroOneLehmer σ ↔ ∀ i : Fin n, σ.lehmerCode i ≤ 1 := Iff.rfl

/-- Decidability of `PaperLib.Equiv.Perm.IsZeroOneLehmer`. -/
instance instDecidablePredIsZeroOneLehmer (n : ℕ) :
    DecidablePred (IsZeroOneLehmer (n := n)) :=
  fun σ ↦ decidable_of_iff (∀ i : Fin n, σ.lehmerCode i ≤ 1) isZeroOneLehmer_iff.symm

/-- The identity permutation has a `{0, 1}`-valued Lehmer code. -/
@[simp]
theorem isZeroOneLehmer_one : IsZeroOneLehmer (1 : Perm (Fin n)) := by
  intro i
  rw [lehmerCode_one]
  exact Nat.zero_le 1

/-- Every Lehmer code entry of a `{0, 1}`-Lehmer permutation is at most `1`. -/
theorem IsZeroOneLehmer.lehmerCode_le_one {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ)
    (i : Fin n) : σ.lehmerCode i ≤ 1 :=
  hσ i

/-- Every Lehmer code entry of a `{0, 1}`-Lehmer permutation is `0` or `1`. -/
theorem IsZeroOneLehmer.lehmerCode_eq_zero_or_one {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ)
    (i : Fin n) : σ.lehmerCode i = 0 ∨ σ.lehmerCode i = 1 := by
  have h := hσ i
  omega

/-- The property `IsZeroOneLehmer` is downward closed in the left middle order. -/
theorem IsZeroOneLehmer.of_leftMiddleLE {σ τ : Perm (Fin n)} (h : LeftMiddleLE σ τ)
    (hτ : IsZeroOneLehmer τ) : IsZeroOneLehmer σ := by
  rw [leftMiddleLE_iff] at h
  exact fun i ↦ le_trans (h i) (hτ i)

end ZeroOneLehmerPredicate

section LehmerRuns

variable {n : ℕ}

/-- A maximal `1^k 0` run `[a, b]` in the Lehmer code of `σ : Perm (Fin n)`:
`a ≤ b`, the entry immediately before `a` (if any) is `0`, every entry in `[a, b)` is `1`,
and the entry at `b` is `0`. -/
@[expose] def IsLehmerRun (σ : Perm (Fin n)) (a b : Fin n) : Prop :=
  a ≤ b ∧
    (∀ h : 0 < a.val, σ.lehmerCode ⟨a.val - 1, by omega⟩ = 0) ∧
    (∀ j : Fin n, a ≤ j → j < b → σ.lehmerCode j = 1) ∧
    σ.lehmerCode b = 0

/-- Definitional unfolding of `PaperLib.Equiv.Perm.IsLehmerRun`. -/
theorem isLehmerRun_def (σ : Perm (Fin n)) (a b : Fin n) :
    IsLehmerRun σ a b =
      (a ≤ b ∧
        (∀ h : 0 < a.val, σ.lehmerCode ⟨a.val - 1, by omega⟩ = 0) ∧
        (∀ j : Fin n, a ≤ j → j < b → σ.lehmerCode j = 1) ∧
        σ.lehmerCode b = 0) := by rfl

/-- Characterization of `PaperLib.Equiv.Perm.IsLehmerRun`. -/
@[grind =]
theorem isLehmerRun_iff {σ : Perm (Fin n)} {a b : Fin n} :
    IsLehmerRun σ a b ↔
      a ≤ b ∧
        (∀ h : 0 < a.val, σ.lehmerCode ⟨a.val - 1, by omega⟩ = 0) ∧
        (∀ j : Fin n, a ≤ j → j < b → σ.lehmerCode j = 1) ∧
        σ.lehmerCode b = 0 := Iff.rfl

/-- Private helper: any index `m` in a `{0, 1}`-Lehmer permutation has a maximal prefix run
of `1`s starting at some `a ≤ m`. -/
private theorem exists_runStart_le {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ) :
    ∀ (m : ℕ) (_hm : m < n),
      ∃ a : Fin n, a.val ≤ m ∧
        (∀ h : 0 < a.val, σ.lehmerCode ⟨a.val - 1, by omega⟩ = 0) ∧
        (∀ j : Fin n, a ≤ j → j.val < m → σ.lehmerCode j = 1)
  | 0, hm =>
    ⟨⟨0, hm⟩, le_rfl, fun h ↦ by simp at h, fun j _ hj ↦ by omega⟩
  | m + 1, hm => by
    rcases hσ.lehmerCode_eq_zero_or_one ⟨m, by omega⟩ with h0 | h1
    · refine ⟨⟨m + 1, hm⟩, le_rfl, fun _ ↦ ?_, fun j haj hjm ↦ ?_⟩
      · simpa using h0
      · exfalso
        exact not_lt.mpr haj hjm
    · obtain ⟨a, ham, ha0, ha1⟩ := exists_runStart_le hσ m (by omega)
      refine ⟨a, by omega, ha0, fun j haj hjm ↦ ?_⟩
      by_cases hlt : j.val < m
      · exact ha1 j haj hlt
      · have hj : j = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        simpa [hj] using h1

/-- Every zero position `k` of a `{0, 1}`-Lehmer permutation terminates a maximal Lehmer run. -/
theorem exists_isLehmerRun_ending_at {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ)
    (k : Fin n) (hk : σ.lehmerCode k = 0) :
    ∃ a : Fin n, IsLehmerRun σ a k := by
  obtain ⟨a, hak, ha0, ha1⟩ := exists_runStart_le hσ k.val k.isLt
  exact ⟨a, hak, ha0, fun j haj hjk ↦ ha1 j haj hjk, hk⟩

/-- Private helper: from any index `m < n` in a `{0, 1}`-Lehmer permutation, there is a first
zero position `b ≥ m` with all entries in `[m, b)` equal to `1`. -/
private theorem exists_runEnd_ge {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ) :
    ∀ (d : ℕ) (m : Fin n), n - 1 - m.val = d →
      ∃ b : Fin n, m ≤ b ∧ (∀ j : Fin n, m ≤ j → j < b → σ.lehmerCode j = 1) ∧
        σ.lehmerCode b = 0
  | 0, m, hd => by
    have hm : m.val = n - 1 := by omega
    refine ⟨m, le_rfl, fun j hmj hjm ↦ (not_lt.mpr hmj hjm).elim, ?_⟩
    exact lehmerCode_eq_zero_of_eq_sub_one σ hm
  | d + 1, m, hd => by
    rcases hσ.lehmerCode_eq_zero_or_one m with h0 | h1
    · exact ⟨m, le_rfl, fun j hmj hjm ↦ (not_lt.mpr hmj hjm).elim, h0⟩
    · have hm1 : m.val + 1 < n := by omega
      obtain ⟨b, hmb, hb1, hb0⟩ := exists_runEnd_ge hσ d ⟨m.val + 1, hm1⟩ (by dsimp; omega)
      refine ⟨b, le_trans (Fin.le_def.mpr (by dsimp; omega)) hmb, fun j hmj hjb ↦ ?_, hb0⟩
      by_cases hjm : j = m
      · simpa [hjm] using h1
      · have hle : (⟨m.val + 1, hm1⟩ : Fin n) ≤ j := by
          rw [Fin.le_def]
          dsimp
          have : m.val < j.val := lt_of_le_of_ne hmj (fun h ↦ hjm (Fin.ext h.symm))
          omega
        exact hb1 j hle hjb

/-- Every position `a` preceded by a zero (or equal to `0`) begins a maximal Lehmer run. -/
theorem exists_isLehmerRun_starting_at {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ)
    (a : Fin n) (ha : ∀ h : 0 < a.val, σ.lehmerCode ⟨a.val - 1, by omega⟩ = 0) :
    ∃ b : Fin n, IsLehmerRun σ a b := by
  obtain ⟨b, hab, hb1, hb0⟩ := exists_runEnd_ge hσ (n - 1 - a.val) a rfl
  exact ⟨b, hab, ha, hb1, hb0⟩

/-- Every position `i : Fin n` of a `{0, 1}`-Lehmer permutation belongs to a maximal Lehmer run. -/
theorem exists_isLehmerRun_containing {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ)
    (i : Fin n) : ∃ a b : Fin n, IsLehmerRun σ a b ∧ a ≤ i ∧ i ≤ b := by
  obtain ⟨a, hai, ha0, ha1⟩ := exists_runStart_le hσ i.val i.isLt
  obtain ⟨b, hib, hb1, hb0⟩ := exists_runEnd_ge hσ (n - 1 - i.val) i rfl
  refine ⟨a, b, ⟨le_trans hai hib, ha0, fun j haj hjb ↦ ?_, hb0⟩, hai, hib⟩
  by_cases hji : j < i
  · exact ha1 j haj hji
  · exact hb1 j (not_lt.mp hji) hjb

/-- Overlapping maximal Lehmer runs coincide. -/
theorem IsLehmerRun.eq_of_mem {σ : Perm (Fin n)} {a₁ b₁ a₂ b₂ i : Fin n}
    (h₁ : IsLehmerRun σ a₁ b₁) (h₂ : IsLehmerRun σ a₂ b₂)
    (hi₁ : a₁ ≤ i ∧ i ≤ b₁) (hi₂ : a₂ ≤ i ∧ i ≤ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hle_a : ∀ {a b a' b' : Fin n}, IsLehmerRun σ a b → IsLehmerRun σ a' b' →
      a ≤ i → i ≤ b → a' ≤ i → a' ≤ a := by
    intro a b a' b' hr hr' _ hib ha'i
    by_contra hlt
    have : a < a' := not_le.mp hlt
    have hpos : 0 < a'.val := by omega
    have h0 : σ.lehmerCode ⟨a'.val - 1, by omega⟩ = 0 := hr'.2.1 hpos
    have h1 : σ.lehmerCode ⟨a'.val - 1, by omega⟩ = 1 :=
      hr.2.2.1 ⟨a'.val - 1, by omega⟩
        (Fin.le_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
    omega
  have hle_b : ∀ {a b a' b' : Fin n}, IsLehmerRun σ a b → IsLehmerRun σ a' b' →
      i ≤ b → a' ≤ i → b' ≤ b := by
    intro a b a' b' hr hr' hib ha'i
    by_contra hlt
    have hlt' : b < b' := not_le.mp hlt
    have h0 : σ.lehmerCode b = 0 := hr.2.2.2
    have h1 : σ.lehmerCode b = 1 := hr'.2.2.1 b (le_trans ha'i hib) hlt'
    omega
  exact ⟨le_antisymm (hle_a h₂ h₁ hi₂.1 hi₂.2 hi₁.1) (hle_a h₁ h₂ hi₁.1 hi₁.2 hi₂.1),
    le_antisymm (hle_b h₂ h₁ hi₂.2 hi₁.1) (hle_b h₁ h₂ hi₁.2 hi₂.1)⟩

end LehmerRuns

section CycleDecomposition

variable {n : ℕ}

/-- Advancing the remaining-value finset by one step removes `σ j`. -/
private theorem remainingVals_succ (σ : Perm (Fin n)) (j : Fin n) :
    σ.remainingVals (j.val + 1) = (σ.remainingVals j.val).erase (σ j) := by
  ext x
  simp only [mem_remainingVals_iff, Finset.mem_erase, ne_eq]
  constructor
  · intro hx
    refine ⟨?_, by omega⟩
    intro hxe
    have : σ.symm x = j := by rw [hxe, Equiv.symm_apply_apply]
    omega
  · rintro ⟨hne, hx⟩
    have hne' : σ.symm x ≠ j := fun h ↦ hne (by rw [← h, Equiv.apply_symm_apply])
    have : (σ.symm x).val ≠ j.val := fun h ↦ hne' (Fin.ext h)
    omega

/-- An element of a finite linear order with `0` strictly smaller elements in `S` equals the
minimum element of `S`. -/
private theorem eq_of_mem_of_card_filter_lt_eq_zero {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ S) (hcard : (S.filter fun z ↦ z < x).card = 0)
    (hy : y ∈ S) (hmin : ∀ z ∈ S, y ≤ z) : x = y := by
  have hyx : y ≤ x := hmin x hx
  rcases eq_or_lt_of_le hyx with h | hlt
  · exact h.symm
  · exfalso
    have hmem : y ∈ S.filter fun z ↦ z < x := Finset.mem_filter.mpr ⟨hy, hlt⟩
    have hpos : 0 < (S.filter fun z ↦ z < x).card := Finset.card_pos.mpr ⟨y, hmem⟩
    omega

/-- An element of a finite linear order with `1` strictly smaller element in `S` equals the
second smallest element of `S`. -/
private theorem eq_of_mem_of_card_filter_lt_eq_one {S : Finset (Fin n)} {x : Fin n}
    (y₀ y₁ : Fin n) (hx : x ∈ S) (hcard : (S.filter fun z ↦ z < x).card = 1)
    (hy₀ : y₀ ∈ S) (hy₁ : y₁ ∈ S) (h01 : y₀ < y₁)
    (hbound : ∀ z ∈ S, z = y₀ ∨ y₁ ≤ z) : x = y₁ := by
  rcases hbound x hx with hx0 | hy₁x
  · exfalso
    subst hx0
    have hemp : (S.filter fun z ↦ z < x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z hz
      rcases hbound z hz with rfl | hle
      · exact lt_irrefl _
      · exact not_lt.mpr (le_trans h01.le hle)
    rw [hemp, Finset.card_empty] at hcard
    omega
  · rcases eq_or_lt_of_le hy₁x with h | hlt
    · exact h.symm
    · exfalso
      have hsub : ({y₀, y₁} : Finset (Fin n)) ⊆ S.filter fun z ↦ z < x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hy₀, lt_trans h01 hlt⟩
        · exact Finset.mem_filter.mpr ⟨hy₁, hlt⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair h01.ne, hcard] at hle
      omega

/-- For `m : Fin n`, `{x | m ≤ x}` equals `insert m {x | m < x}`. -/
private theorem filter_ge_eq_insert_filter_gt (m : Fin n) :
    (Finset.univ.filter fun x : Fin n ↦ m.val ≤ x.val) =
      insert m (Finset.univ.filter fun x : Fin n ↦ m.val < x.val) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hle
    rcases eq_or_lt_of_le hle with h | hlt
    · exact Or.inl (Fin.ext h.symm)
    · exact Or.inr hlt
  · rintro (rfl | hlt) <;> omega

/-- Single-step update when `remainingVals j = {r} ∪ {x | j < x}` (`r ≤ j`) and `lehmerCode j = 0`:
`σ j = r` and `remainingVals (j + 1) = {x | j + 1 ≤ x}`. -/
private theorem apply_and_remainingVals_succ_of_zero {σ : Perm (Fin n)} {j r : Fin n}
    (hr : r ≤ j)
    (hrem : σ.remainingVals j.val =
      insert r (Finset.univ.filter fun x : Fin n ↦ j.val < x.val))
    (h0 : σ.lehmerCode j = 0) :
    σ j = r ∧
      σ.remainingVals (j.val + 1) = Finset.univ.filter fun x : Fin n ↦ j.val + 1 ≤ x.val := by
  have hjmem : σ j ∈ σ.remainingVals j.val := (apply_mem_remainingVals_iff σ j.val j).mpr le_rfl
  have hjcard : ((σ.remainingVals j.val).filter fun x ↦ x < σ j).card = 0 := by
    rw [← lehmerCode_eq_card_lt_remainingVals, h0]
  have hσj : σ j = r := by
    refine eq_of_mem_of_card_filter_lt_eq_zero hjmem hjcard ?_ ?_
    · rw [hrem]; exact Finset.mem_insert_self r _
    · intro z hz
      rw [hrem, Finset.mem_insert, Finset.mem_filter] at hz
      rcases hz with rfl | ⟨_, hjz⟩
      · exact le_rfl
      · exact Fin.le_def.mpr (by omega)
  refine ⟨hσj, ?_⟩
  rw [remainingVals_succ, hrem, hσj]
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    ne_eq]
  constructor
  · rintro ⟨hne, rfl | hlt⟩
    · exact (hne rfl).elim
    · omega
  · intro hle
    exact ⟨fun h ↦ by rw [h] at hle; omega, Or.inr (by omega)⟩

/-- Single-step update when `remainingVals j = {r} ∪ {x | j < x}` (`r ≤ j`) and `lehmerCode j = 1`:
`j + 1 < n`, `σ j = j + 1`, and `remainingVals (j + 1) = {r} ∪ {x | j + 1 < x}`. -/
private theorem apply_and_remainingVals_succ_of_one {σ : Perm (Fin n)} {j r : Fin n}
    (hr : r ≤ j)
    (hrem : σ.remainingVals j.val =
      insert r (Finset.univ.filter fun x : Fin n ↦ j.val < x.val))
    (h1 : σ.lehmerCode j = 1) :
    ∃ hj1 : j.val + 1 < n, σ j = ⟨j.val + 1, hj1⟩ ∧
      σ.remainingVals (j.val + 1) =
        insert r (Finset.univ.filter fun x : Fin n ↦ j.val + 1 < x.val) := by
  have hj1 : j.val + 1 < n := by
    have := lehmerCode_lt σ j
    omega
  let j' : Fin n := ⟨j.val + 1, hj1⟩
  have hjmem : σ j ∈ σ.remainingVals j.val := (apply_mem_remainingVals_iff σ j.val j).mpr le_rfl
  have hjcard : ((σ.remainingVals j.val).filter fun x ↦ x < σ j).card = 1 := by
    rw [← lehmerCode_eq_card_lt_remainingVals, h1]
  have hσj : σ j = j' := by
    refine eq_of_mem_of_card_filter_lt_eq_one r j' hjmem hjcard ?_ ?_
      (Fin.lt_def.mpr (by dsimp [j']; omega)) ?_
    · rw [hrem]; exact Finset.mem_insert_self r _
    · rw [hrem]
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [j']⟩)
    · intro z hz
      rw [hrem, Finset.mem_insert, Finset.mem_filter] at hz
      rcases hz with rfl | ⟨_, hjz⟩
      · exact Or.inl rfl
      · exact Or.inr (Fin.le_def.mpr (by dsimp [j']; omega))
  refine ⟨hj1, hσj, ?_⟩
  rw [remainingVals_succ, hrem, hσj]
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    ne_eq]
  constructor
  · rintro ⟨hne, rfl | hlt⟩
    · exact Or.inl rfl
    · have hne' : x.val ≠ j.val + 1 := fun h ↦ hne (Fin.ext h)
      exact Or.inr (by omega)
  · rintro (rfl | hlt)
    · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j'] at this; omega, Or.inl rfl⟩
    · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j'] at this; omega, Or.inr (by omega)⟩

/-- Exact remaining-value invariant along a `{0, 1}`-Lehmer permutation:
at a closed boundary (`m = 0` or `lehmerCode (m - 1) = 0`), `remainingVals m = {x | m ≤ x}`;
inside an open run of `1`s starting at `a < m`,
`remainingVals m = insert a {x | m < x}`. -/
private theorem remainingVals_invariant {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ) :
    ∀ (m : ℕ) (_hm : m ≤ n),
      ((∀ h : 0 < m, σ.lehmerCode ⟨m - 1, by omega⟩ = 0) →
        σ.remainingVals m = Finset.univ.filter fun x : Fin n ↦ m ≤ x.val) ∧
      (∀ a : Fin n, a.val < m →
        (∀ h : 0 < a.val, σ.lehmerCode ⟨a.val - 1, by omega⟩ = 0) →
        (∀ j : Fin n, a ≤ j → j.val < m → σ.lehmerCode j = 1) →
        σ.remainingVals m = insert a (Finset.univ.filter fun x : Fin n ↦ m < x.val))
  | 0, _ => by
    refine ⟨fun _ ↦ ?_, fun a ha _ _ ↦ by omega⟩
    ext x; simp
  | m + 1, hm => by
    obtain ⟨ih0, ih1⟩ := remainingVals_invariant hσ m (by omega)
    let j : Fin n := ⟨m, by omega⟩
    -- Step 1: Identify the active run start `r ≤ j` so `remainingVals m = {r} ∪ {x | m < x}`.
    have hactive : ∃ r : Fin n, r ≤ j ∧
        (∀ h : 0 < r.val, σ.lehmerCode ⟨r.val - 1, by omega⟩ = 0) ∧
        (∀ i : Fin n, r ≤ i → i.val < m → σ.lehmerCode i = 1) ∧
        σ.remainingVals j.val = insert r (Finset.univ.filter fun x : Fin n ↦ j.val < x.val) := by
      by_cases hclosed : ∀ h : 0 < m, σ.lehmerCode ⟨m - 1, by omega⟩ = 0
      · refine ⟨j, le_rfl, hclosed, fun i hij him ↦ by exfalso; exact not_lt.mpr hij him, ?_⟩
        rw [show j.val = m from rfl, ih0 hclosed, filter_ge_eq_insert_filter_gt j]
      · push Not at hclosed
        obtain ⟨hmpos, hne0⟩ := hclosed
        have hprev1 : σ.lehmerCode ⟨m - 1, by omega⟩ = 1 :=
          (hσ.lehmerCode_eq_zero_or_one ⟨m - 1, by omega⟩).resolve_left hne0
        obtain ⟨a₀, ha₀m, ha₀0, ha₀1⟩ := exists_runStart_le hσ (m - 1) (by omega)
        have ha₀1' : ∀ i : Fin n, a₀ ≤ i → i.val < m → σ.lehmerCode i = 1 := by
          intro i hai him
          by_cases hlt : i.val < m - 1
          · exact ha₀1 i hai hlt
          · have hi : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            simpa [hi] using hprev1
        exact ⟨a₀, Fin.le_def.mpr (by dsimp [j]; omega), ha₀0, ha₀1',
          ih1 a₀ (by omega) ha₀0 ha₀1'⟩
    obtain ⟨r, hrj, hr0, hr1, hrem⟩ := hactive
    have hrm : r.val ≤ m := hrj
    -- Step 2: Advance by one coordinate according to `σ.lehmerCode j ∈ {0, 1}`.
    rcases hσ.lehmerCode_eq_zero_or_one j with h0 | h1
    · have hsucc := (apply_and_remainingVals_succ_of_zero hrj hrem h0).2
      refine ⟨fun _ ↦ hsucc, fun a ham _ ha1 ↦ ?_⟩
      have h1' : σ.lehmerCode j = 1 :=
        ha1 j (Fin.le_def.mpr (by dsimp [j]; omega)) (by dsimp [j]; omega)
      omega
    · obtain ⟨_, _, hsucc⟩ := apply_and_remainingVals_succ_of_one hrj hrem h1
      refine ⟨fun h0' ↦ ?_, fun a ham ha0 ha1 ↦ ?_⟩
      · have h0j : σ.lehmerCode j = 0 := by simpa [j] using h0' (Nat.succ_pos m)
        omega
      · have haeq : a = r := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h0r := hr0 (by omega)
            have h1r := ha1 ⟨r.val - 1, by omega⟩
              (Fin.le_def.mpr (by dsimp; omega)) (by dsimp; omega)
            omega
          · have h0a := ha0 (by omega)
            have h1a := hr1 ⟨a.val - 1, by omega⟩
              (Fin.le_def.mpr (by dsimp; omega)) (by dsimp; omega)
            omega
        rw [haeq]
        exact hsucc

/-- At any boundary `m ≤ n` preceded by a zero (or `m = 0`) in a `{0, 1}`-Lehmer permutation,
the remaining values are precisely `{x : Fin n | m ≤ x.val}`. -/
theorem IsZeroOneLehmer.remainingVals_of_pred_eq_zero {σ : Perm (Fin n)}
    (hσ : IsZeroOneLehmer σ) {m : ℕ} (hm : m ≤ n)
    (h0 : ∀ h : 0 < m, σ.lehmerCode ⟨m - 1, by omega⟩ = 0) :
    σ.remainingVals m = Finset.univ.filter fun x : Fin n ↦ m ≤ x.val :=
  (remainingVals_invariant hσ m hm).1 h0

/-- Unified remaining-value description along a maximal Lehmer run `[a, b]`: for every
`j ∈ [a, b]`, `remainingVals j = {a} ∪ {x | j < x}`. -/
private theorem remainingVals_of_isLehmerRun {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ)
    {a b j : Fin n} (hrun : IsLehmerRun σ a b) (haj : a ≤ j) (hjb : j ≤ b) :
    σ.remainingVals j.val = insert a (Finset.univ.filter fun x : Fin n ↦ j.val < x.val) := by
  rcases eq_or_lt_of_le haj with rfl | halt
  · rw [(remainingVals_invariant hσ a.val (le_of_lt a.isLt)).1 hrun.2.1,
      filter_ge_eq_insert_filter_gt a]
  · exact (remainingVals_invariant hσ j.val (le_of_lt j.isLt)).2 a halt hrun.2.1
      (fun i hai hij ↦ hrun.2.2.1 i hai (lt_of_lt_of_le hij hjb))

/-- On every maximal Lehmer run `[a, b]` of a `{0, 1}`-Lehmer permutation `σ`,
`σ` acts as the contiguous increasing cycle `a ↦ a + 1 ↦ ⋯ ↦ b ↦ a`. -/
theorem IsZeroOneLehmer.apply_of_isLehmerRun {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ)
    {a b : Fin n} (hrun : IsLehmerRun σ a b) :
    (∀ j : Fin n, a ≤ j → j < b → (σ j).val = j.val + 1) ∧ σ b = a := by
  constructor
  · intro j haj hjb
    have hrem := remainingVals_of_isLehmerRun hσ hrun haj hjb.le
    obtain ⟨_, hσj, _⟩ := apply_and_remainingVals_succ_of_one haj hrem (hrun.2.2.1 j haj hjb)
    exact congrArg Fin.val hσj
  · have hrem := remainingVals_of_isLehmerRun hσ hrun hrun.1 le_rfl
    exact (apply_and_remainingVals_succ_of_zero hrun.1 hrem hrun.2.2.2).1

/-- `Fin`-valued form of the interior step of `IsZeroOneLehmer.apply_of_isLehmerRun`. -/
theorem IsZeroOneLehmer.apply_eq_succ_of_isLehmerRun {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ)
    {a b j : Fin n} (hrun : IsLehmerRun σ a b) (haj : a ≤ j) (hjb : j < b) :
    σ j = ⟨j.val + 1, by omega⟩ :=
  Fin.ext ((hσ.apply_of_isLehmerRun hrun).1 j haj hjb)

/-- Right-endpoint wraparound of `IsZeroOneLehmer.apply_of_isLehmerRun`. -/
theorem IsZeroOneLehmer.apply_right_of_isLehmerRun {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ)
    {a b : Fin n} (hrun : IsLehmerRun σ a b) : σ b = a :=
  (hσ.apply_of_isLehmerRun hrun).2

/-- Each maximal Lehmer run `[a, b]` is invariant under `σ`. -/
theorem IsZeroOneLehmer.apply_mem_Icc_of_isLehmerRun {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ)
    {a b j : Fin n} (hrun : IsLehmerRun σ a b) (haj : a ≤ j) (hjb : j ≤ b) :
    a ≤ σ j ∧ σ j ≤ b := by
  rcases eq_or_lt_of_le hjb with rfl | hlt
  · rw [hσ.apply_right_of_isLehmerRun hrun]
    exact ⟨le_rfl, hrun.1⟩
  · have hval := (hσ.apply_of_isLehmerRun hrun).1 j haj hlt
    exact ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩

/-- Converse characterization: if `c : Fin n → ℕ` is a valid `{0, 1}`-valued Lehmer vector and
`σ : Perm (Fin n)` acts as the contiguous increasing cycle `a ↦ a + 1 ↦ ⋯ ↦ b ↦ a` on every
maximal `1^k 0` run `[a, b]` of `c`, then `σ.lehmerCode = c` and `IsZeroOneLehmer σ`. -/
theorem isZeroOneLehmer_of_contiguousCycles {σ : Perm (Fin n)} {c : Fin n → ℕ}
    (hc1 : ∀ i : Fin n, c i ≤ 1) (hc2 : ∀ i : Fin n, c i < n - i.val)
    (hcycle : ∀ a b : Fin n, a ≤ b →
      (∀ h : 0 < a.val, c ⟨a.val - 1, by omega⟩ = 0) →
      (∀ j : Fin n, a ≤ j → j < b → c j = 1) →
      c b = 0 →
      (∀ j : Fin n, a ≤ j → j < b → (σ j).val = j.val + 1) ∧ σ b = a) :
    σ.lehmerCode = c ∧ IsZeroOneLehmer σ := by
  let τ : Perm (Fin n) := (lehmerCodeEquiv n).symm ⟨c, hc2⟩
  have hτcode : τ.lehmerCode = c := lehmerCode_lehmerCodeEquiv_symm ⟨c, hc2⟩
  have hτ : IsZeroOneLehmer τ := fun i ↦ by rw [hτcode]; exact hc1 i
  have hστ : σ = τ := by
    ext i
    obtain ⟨a, b, hrun, hai, hib⟩ := exists_isLehmerRun_containing hτ i
    have hτact := hτ.apply_of_isLehmerRun hrun
    have hσact := hcycle a b hrun.1
      (fun h ↦ by simpa [hτcode] using hrun.2.1 h)
      (fun j haj hjb ↦ by simpa [hτcode] using hrun.2.2.1 j haj hjb)
      (by simpa [hτcode] using hrun.2.2.2)
    rcases eq_or_lt_of_le hib with rfl | hlt
    · rw [hσact.2, hτact.2]
    · exact (hσact.1 i hai hlt).trans (hτact.1 i hai hlt).symm
  rw [hστ]
  exact ⟨hτcode, hτ⟩

end CycleDecomposition

section FinRotateTop

variable {n : ℕ}

/-- The Lehmer code of the long cycle `finRotate n` is `1` on every non-final coordinate and `0`
on the final coordinate. -/
theorem lehmerCode_finRotate (i : Fin n) :
    (finRotate n).lehmerCode i = if i.val + 1 < n then 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    split_ifs with hi
    · rw [lehmerCode_def]
      have hine : i ≠ Fin.last m := fun h ↦ by
        have := congrArg Fin.val h
        simp [Fin.val_last] at this
        omega
      have hfi : (finRotate (m + 1) i).val = i.val + 1 := coe_finRotate_of_ne_last hine
      have hset : (Finset.univ.filter fun j : Fin (m + 1) ↦
          i < j ∧ finRotate (m + 1) j < finRotate (m + 1) i) = {Fin.last m} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hij, hlt⟩
          by_contra hjne
          have hfj : (finRotate (m + 1) j).val = j.val + 1 := coe_finRotate_of_ne_last hjne
          rw [Fin.lt_def, hfj, hfi] at hlt
          omega
        · rintro rfl
          refine ⟨Fin.lt_def.mpr (by simp [Fin.val_last]; omega), Fin.lt_def.mpr ?_⟩
          rw [finRotate_last, hfi]
          simp
      rw [hset, Finset.card_singleton]
    · exact lehmerCode_eq_zero_of_eq_sub_one (finRotate (m + 1)) (by omega)

/-- The long cycle `finRotate n` has a `{0, 1}`-valued Lehmer code. -/
@[simp]
theorem isZeroOneLehmer_finRotate (n : ℕ) : IsZeroOneLehmer (finRotate n) := by
  intro i
  rw [lehmerCode_finRotate]
  split_ifs <;> omega

/-- Every `{0, 1}`-Lehmer permutation lies below `finRotate n` in the left middle order. -/
theorem IsZeroOneLehmer.leftMiddleLE_finRotate {σ : Perm (Fin n)} (hσ : IsZeroOneLehmer σ) :
    LeftMiddleLE σ (finRotate n) := by
  rw [leftMiddleLE_iff]
  intro i
  rw [lehmerCode_finRotate]
  split_ifs with hi
  · exact hσ i
  · have hlt := lehmerCode_lt σ i
    omega

/-- A permutation has a `{0, 1}`-valued Lehmer code if and only if it lies below `finRotate n`
in the left middle order. -/
theorem isZeroOneLehmer_iff_leftMiddleLE_finRotate {σ : Perm (Fin n)} :
    IsZeroOneLehmer σ ↔ LeftMiddleLE σ (finRotate n) :=
  ⟨IsZeroOneLehmer.leftMiddleLE_finRotate,
    fun h ↦ (isZeroOneLehmer_finRotate n).of_leftMiddleLE h⟩

/-- In the bundled left middle order `LeftMiddle n`, the principal order ideal below
`⟨finRotate n⟩` consists precisely of the `{0, 1}`-Lehmer permutations. -/
theorem LeftMiddle.le_finRotate_iff {x : LeftMiddle n} :
    x ≤ ⟨finRotate n⟩ ↔ IsZeroOneLehmer x.elem := by
  rw [LeftMiddle.le_iff, isZeroOneLehmer_iff_leftMiddleLE_finRotate]

end FinRotateTop

section CoverRelations

variable {n : ℕ}

/-- Incrementing the `0` at position `k` to `1` merges the adjacent Lehmer runs `[a, k]` and
`[k + 1, b]` into the single Lehmer run `[a, b]`. -/
theorem IsZeroOneLehmer.isLehmerRun_join {σ τ : Perm (Fin n)} {k a b : Fin n}
    (hk : k.val + 1 < n) (hτk : τ.lehmerCode k = 1)
    (heq : ∀ i : Fin n, i ≠ k → τ.lehmerCode i = σ.lehmerCode i)
    (ha : IsLehmerRun σ a k) (hb : IsLehmerRun σ ⟨k.val + 1, hk⟩ b) :
    IsLehmerRun τ a b := by
  have hak : a.val ≤ k.val := ha.1
  have hkb : k.val + 1 ≤ b.val := hb.1
  refine ⟨Fin.le_def.mpr (by omega), ?_, ?_, ?_⟩
  · intro hpos
    have hne : (⟨a.val - 1, by omega⟩ : Fin n) ≠ k := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    rw [heq _ hne]
    exact ha.2.1 hpos
  · intro j haj hjb
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · rw [heq j hlt.ne]
      exact ha.2.2.1 j haj hlt
    · exact hτk
    · rw [heq j hgt.ne']
      exact hb.2.2.1 j (Fin.le_def.mpr (by dsimp; omega)) hjb
  · have hne : b ≠ k := by
      rintro rfl
      omega
    rw [heq b hne]
    exact hb.2.2.2

/-- Covering relation among `{0, 1}`-Lehmer permutations as adjacent cycle-joining:
if `τ` agrees with `σ` in Lehmer code outside `k` and raises entry `k` from `0` to `1`,
merging the adjacent runs `[a, k]` and `[k + 1, b]` into `[a, b]`, then
`τ = Equiv.swap a ⟨k.val + 1, hk⟩ * σ` and `τ = σ * Equiv.swap k b`. -/
theorem IsZeroOneLehmer.cover_eq_swap_mul {σ τ : Perm (Fin n)}
    (hσ : IsZeroOneLehmer σ) (hτ : IsZeroOneLehmer τ) {k a b : Fin n}
    (hk : k.val + 1 < n) (hτk : τ.lehmerCode k = 1)
    (heq : ∀ i : Fin n, i ≠ k → τ.lehmerCode i = σ.lehmerCode i)
    (ha : IsLehmerRun σ a k) (hb : IsLehmerRun σ ⟨k.val + 1, hk⟩ b) :
    IsLehmerRun τ a b ∧
      τ = Equiv.swap a ⟨k.val + 1, hk⟩ * σ ∧
      τ = σ * Equiv.swap k b := by
  let k' : Fin n := ⟨k.val + 1, hk⟩
  have hk'val : k'.val = k.val + 1 := rfl
  have hak : a.val ≤ k.val := ha.1
  have hkb : k.val + 1 ≤ b.val := hb.1
  have hjoin : IsLehmerRun τ a b :=
    IsZeroOneLehmer.isLehmerRun_join hk hτk heq ha hb
  have hσa := hσ.apply_of_isLehmerRun ha
  have hσb := hσ.apply_of_isLehmerRun hb
  have hτab := hτ.apply_of_isLehmerRun hjoin
  -- Step 1: Outside `[a, b]`, maximal runs are disjoint from `k`, so `τ x = σ x`.
  have hout : ∀ x : Fin n, x < a ∨ b < x → τ x = σ x := by
    intro x hx
    obtain ⟨a', b', hrun', ha'x, hxb'⟩ := exists_isLehmerRun_containing hσ x
    have hdisj : b' < a ∨ b < a' := by
      rcases hx with hxa | hbx
      · left
        by_contra hge
        have heq' := hrun'.eq_of_mem ha ⟨le_of_lt (lt_of_le_of_lt ha'x hxa), not_lt.mp hge⟩
          ⟨le_rfl, ha.1⟩
        exact not_lt.mpr (heq'.1 ▸ ha'x) hxa
      · right
        by_contra hge
        have heq' := hrun'.eq_of_mem hb ⟨not_lt.mp hge, le_of_lt (lt_of_lt_of_le hbx hxb')⟩
          ⟨hb.1, le_rfl⟩
        exact not_lt.mpr (heq'.2 ▸ hxb') hbx
    have ha'b' : a'.val ≤ b'.val := hrun'.1
    have hrunτ : IsLehmerRun τ a' b' := by
      refine ⟨hrun'.1, ?_, ?_, ?_⟩
      · intro hpos
        have hne : (⟨a'.val - 1, by omega⟩ : Fin n) ≠ k := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; rcases hdisj with hlt | hgt <;> omega
        rw [heq _ hne]
        exact hrun'.2.1 hpos
      · intro j haj hjb'
        have hne : j ≠ k := by
          rintro rfl
          rcases hdisj with hlt | hgt <;> omega
        rw [heq j hne]
        exact hrun'.2.2.1 j haj hjb'
      · have hne : b' ≠ k := by
          rintro rfl
          rcases hdisj with hlt | hgt <;> omega
        rw [heq b' hne]
        exact hrun'.2.2.2
    have hσ' := hσ.apply_of_isLehmerRun hrun'
    have hτ' := hτ.apply_of_isLehmerRun hrunτ
    rcases eq_or_lt_of_le hxb' with rfl | hlt
    · rw [hτ'.2, hσ'.2]
    · exact Fin.ext ((hτ'.1 x ha'x hlt).trans (hσ'.1 x ha'x hlt).symm)
  -- Step 2: Verify `τ = σ * Equiv.swap k b` pointwise on `[a, b]` and its complement.
  have hright : τ = σ * Equiv.swap k b := by
    ext x
    rw [Equiv.Perm.mul_apply]
    by_cases hx : x < a ∨ b < x
    · have hnek : x ≠ k := fun h ↦ by rw [h] at hx; rcases hx with hlt | hgt <;> omega
      have hneb : x ≠ b := fun h ↦ by rw [h] at hx; rcases hx with hlt | hgt <;> omega
      rw [Equiv.swap_apply_of_ne_of_ne hnek hneb, hout x hx]
    · push Not at hx
      obtain ⟨hax, hxb⟩ := hx
      rcases lt_trichotomy x k with hxk | rfl | hkx
      · have hxb' : x < b := Fin.lt_def.mpr (by omega)
        rw [Equiv.swap_apply_of_ne_of_ne hxk.ne hxb'.ne]
        exact (hτab.1 x hax hxb').trans (hσa.1 x hax hxk).symm
      · have hxb' : x < b := Fin.lt_def.mpr (by omega)
        rw [Equiv.swap_apply_left, hσb.2]
        exact (hτab.1 x ha.1 hxb').trans hk'val.symm
      · rcases eq_or_lt_of_le hxb with rfl | hxb'
        · rw [Equiv.swap_apply_right, hσa.2, hτab.2]
        · have hk'x : k' ≤ x := Fin.le_def.mpr (by omega)
          rw [Equiv.swap_apply_of_ne_of_ne hkx.ne' hxb'.ne]
          exact (hτab.1 x hax hxb').trans (hσb.1 x hk'x hxb').symm
  -- Step 3: Conjugate `Equiv.swap k b` across `σ` using `σ k = a` and `σ b = k + 1`.
  have hleft : τ = Equiv.swap a k' * σ := by
    have hσb' : σ b = k' := hσb.2
    rw [hright]
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, ← hσa.2, ← hσb', σ.injective.eq_iff]
    split_ifs <;> rfl
  exact ⟨hjoin, hleft, hright⟩

/-- Every covering relation `⟨σ⟩ ⋖ ⟨τ⟩` in `LeftMiddle n` between `{0, 1}`-Lehmer permutations
merges two adjacent Lehmer runs of `σ` and multiplies `σ` by the corresponding transposition on
the left and on the right. -/
theorem IsZeroOneLehmer.covBy_exists_swap_mul {σ τ : Perm (Fin n)}
    (hσ : IsZeroOneLehmer σ) (hτ : IsZeroOneLehmer τ)
    (hcov : (⟨σ⟩ : LeftMiddle n) ⋖ ⟨τ⟩) :
    ∃ (k : Fin n) (hk : k.val + 1 < n) (a b : Fin n),
      IsLehmerRun σ a k ∧
      IsLehmerRun σ ⟨k.val + 1, hk⟩ b ∧
      IsLehmerRun τ a b ∧
      τ = Equiv.swap a ⟨k.val + 1, hk⟩ * σ ∧
      τ = σ * Equiv.swap k b := by
  rw [Equiv.Perm.LeftMiddle.covBy_iff] at hcov
  obtain ⟨k, hkinc, heq⟩ := hcov
  dsimp only at hkinc heq
  have hσk : σ.lehmerCode k = 0 := by
    have := hσ k; have := hτ k; omega
  have hτk : τ.lehmerCode k = 1 := by omega
  have hk : k.val + 1 < n := by
    have := lehmerCode_lt τ k
    omega
  obtain ⟨a, ha⟩ := exists_isLehmerRun_ending_at hσ k hσk
  obtain ⟨b, hb⟩ := exists_isLehmerRun_starting_at hσ ⟨k.val + 1, hk⟩ (fun _ ↦ by simpa using hσk)
  obtain ⟨hjoin, hleft, hright⟩ := hσ.cover_eq_swap_mul hτ hk hτk heq ha hb
  exact ⟨k, hk, a, b, ha, hb, hjoin, hleft, hright⟩

end CoverRelations

section ConcreteWitnesses

-- Concrete witness on `Fin 9`: the permutation with cycle decomposition
-- `(0)(1 2 3)(4 5)(6 7 8)` has `{0, 1}`-valued Lehmer code `![0, 1, 1, 0, 1, 0, 1, 1, 0]` and
-- maximal Lehmer runs `[0, 0]`, `[1, 3]`, `[4, 5]`, `[6, 8]`.
example :
    let σ : Perm (Fin 9) :=
      Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 4 5 *
        (Equiv.swap 6 7 * Equiv.swap 7 8)
    IsZeroOneLehmer σ ∧
      (∀ i : Fin 9, σ.lehmerCode i = ![0, 1, 1, 0, 1, 0, 1, 1, 0] i) ∧
      IsLehmerRun σ 0 0 ∧ IsLehmerRun σ 1 3 ∧ IsLehmerRun σ 4 5 ∧ IsLehmerRun σ 6 8 := by
  intro σ
  have hcode : ∀ i : Fin 9, σ.lehmerCode i = ![0, 1, 1, 0, 1, 0, 1, 1, 0] i := by
    intro i
    fin_cases i <;> decide
  have hzo : IsZeroOneLehmer σ := by
    intro i
    rw [hcode i]
    fin_cases i <;> decide
  refine ⟨hzo, hcode, ?_, ?_, ?_, ?_⟩
  · refine ⟨le_rfl, fun h ↦ by omega, fun j h0j hj0 ↦ (not_lt.mpr h0j hj0).elim, ?_⟩
    exact hcode 0
  · refine ⟨by decide, fun _ ↦ hcode 0, fun j h1j hj3 ↦ ?_, hcode 3⟩
    fin_cases j <;> simp_all
  · refine ⟨by decide, fun _ ↦ hcode 3, fun j h4j hj5 ↦ ?_, hcode 5⟩
    fin_cases j <;> simp_all
  · refine ⟨by decide, fun _ ↦ hcode 5, fun j h6j hj8 ↦ ?_, hcode 8⟩
    fin_cases j <;> simp_all

/-- Negative witness on `Fin 3`: `Fin.revPerm` does not have a `{0, 1}`-valued Lehmer code,
since its first Lehmer code entry is `2`. -/
theorem not_isZeroOneLehmer_revPerm_three :
    ¬ IsZeroOneLehmer (Fin.revPerm : Perm (Fin 3)) := by
  intro h
  have h0 : (Fin.revPerm : Perm (Fin 3)).lehmerCode 0 ≤ 1 := h 0
  have hval : (Fin.revPerm : Perm (Fin 3)).lehmerCode 0 = 2 := by decide
  omega

end ConcreteWitnesses

end PaperLib.Equiv.Perm
