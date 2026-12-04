module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Grid Passage Percolation and Finite Bernoulli Tail Bounds

This module defines two-dimensional directed passage percolation on Boolean grids
`Fin R → Fin C → Bool`, connects zero-boundary passage values to longest common subsequences of
words, establishes the tropical boundary-exit inequality on suffix sub-grids, and proves upper
and lower exponential moment-generating-function tail bounds on finite Bernoulli product spaces:

1. **Planar grid dynamic programming (`TauCeti.gridPassage`, `TauCeti.gridLcsLen`,
   `TauCeti.le_gridLcsLen_iff`, `TauCeti.wordLcsLen_eq_gridLcsLen`)**: defines directed passage
   tables with arbitrary top and left boundary increments, characterizes `k ≤ gridLcsLen η` via
   strictly increasing row/column chains, and proves `wordLcsLen u v = gridLcsLen (matchGrid u v)`
   for rectangular word pairs `u : Fin R → α`, `v : Fin C → α`.
2. **Suffix sub-grids and tropical boundary-exit inequality (`TauCeti.subGridFrom`,
   `TauCeti.gridPassage_le_boundary_exit_sup`)**: proves that any boundary-augmented passage value
   is bounded above by a top-axis or left-axis exit coordinate's boundary prefix sum plus
   zero-boundary passage on the complementary suffix rectangle.
3. **Finite Bernoulli product weights and MGF tails (`TauCeti.bernoulliVecWeight`,
   `TauCeti.bernoulliGridWeight`, `TauCeti.sum_bernoulliVecWeight_prefix`,
   `TauCeti.sum_bernoulliGridWeight_subGridFrom`, `TauCeti.bernoulliVec_tail_le_exp`,
   `TauCeti.bernoulliVec_lower_tail_le_exp`)**: proves normalization, first-moment identities,
   prefix/sub-grid marginal invariance, and explicit exponential upper and lower tail bounds.

## Main declarations

- `TauCeti.gridPassageAux`, `TauCeti.gridPassage`, `TauCeti.gridPassage_zero_zero`,
  `TauCeti.gridPassage_zero_succ`, `TauCeti.gridPassage_succ_zero`,
  `TauCeti.gridPassage_succ_succ`, `TauCeti.gridPassage_zero_top_eq`,
  `TauCeti.gridPassage_zero_left_eq`, `TauCeti.gridPassage_mono`
- `TauCeti.gridLcsLen`, `TauCeti.gridLcsLen_def`, `TauCeti.le_gridLcsLen_iff`,
  `TauCeti.matchGrid`, `TauCeti.matchGrid_def`, `TauCeti.wordLcsLen_eq_gridLcsLen`
- `TauCeti.subGridFrom`, `TauCeti.subGridFrom_def`, `TauCeti.gridLcsLen_subGridFrom_le`,
  `TauCeti.gridPassage_le_boundary_exit_sup`
- `TauCeti.boolVecCount`, `TauCeti.boolVecCount_def`, `TauCeti.boolGridCount`,
  `TauCeti.boolGridCount_def`, `TauCeti.gridLcsLen_le_boolGridCount`
- `TauCeti.bernoulliVecWeight`, `TauCeti.bernoulliVecWeight_def`,
  `TauCeti.bernoulliVecWeight_nonneg`, `TauCeti.sum_bernoulliVecWeight`,
  `TauCeti.sum_bernoulliVecWeight_count`, `TauCeti.sum_bernoulliVecWeight_prefix`
- `TauCeti.bernoulliGridWeight`, `TauCeti.bernoulliGridWeight_def`,
  `TauCeti.bernoulliGridWeight_nonneg`, `TauCeti.sum_bernoulliGridWeight`,
  `TauCeti.sum_bernoulliGridWeight_subGridFrom`
- `TauCeti.bernoulliVec_tail_le_exp`, `TauCeti.bernoulliVec_lower_tail_le_exp`
-/

@[expose] public section

open Finset Function Set
open scoped List

namespace TauCeti

/-! ### Planar grid dynamic programming and equivalence with `wordLcsLen` -/

section PlanarGridDP

/-- Auxiliary natural-number Bellman recurrence underlying `TauCeti.gridPassage`. -/
def gridPassageAux (top left : ℕ → ℕ) (η : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, j + 1 => gridPassageAux top left η 0 j + top j
  | i + 1, 0 => gridPassageAux top left η i 0 + left i
  | i + 1, j + 1 =>
    max (max (gridPassageAux top left η i (j + 1)) (gridPassageAux top left η (i + 1) j))
      (gridPassageAux top left η i j + if η i j then 1 else 0)

/-- Directed planar LCS passage table on `Fin (R + 1) → Fin (C + 1) → ℕ` with top-boundary
increments `top : Fin C → ℕ`, left-boundary increments `left : Fin R → ℕ`, and bulk match matrix
`η : Fin R → Fin C → Bool`. -/
def gridPassage {R C : ℕ} (top : Fin C → ℕ) (left : Fin R → ℕ) (η : Fin R → Fin C → Bool) :
    Fin (R + 1) → Fin (C + 1) → ℕ :=
  fun r c ↦ gridPassageAux
    (fun j ↦ if hj : j < C then top ⟨j, hj⟩ else 0)
    (fun i ↦ if hi : i < R then left ⟨i, hi⟩ else 0)
    (fun i j ↦ if hi : i < R then if hj : j < C then η ⟨i, hi⟩ ⟨j, hj⟩ else false else false)
    r.1 c.1

/-- Origin value `gridPassage top left η 0 0 = 0`. -/
@[simp, grind =]
theorem gridPassage_zero_zero {R C : ℕ} (top : Fin C → ℕ) (left : Fin R → ℕ)
    (η : Fin R → Fin C → Bool) :
    gridPassage top left η 0 0 = 0 := by
  simp [gridPassage, gridPassageAux]

/-- Top-boundary recurrence of `TauCeti.gridPassage`. -/
@[simp, grind =]
theorem gridPassage_zero_succ {R C : ℕ} (top : Fin C → ℕ) (left : Fin R → ℕ)
    (η : Fin R → Fin C → Bool) (j : Fin C) :
    gridPassage top left η 0 j.succ = gridPassage top left η 0 j.castSucc + top j := by
  simp [gridPassage, gridPassageAux, j.isLt]

/-- Left-boundary recurrence of `TauCeti.gridPassage`. -/
@[simp, grind =]
theorem gridPassage_succ_zero {R C : ℕ} (top : Fin C → ℕ) (left : Fin R → ℕ)
    (η : Fin R → Fin C → Bool) (i : Fin R) :
    gridPassage top left η i.succ 0 = gridPassage top left η i.castSucc 0 + left i := by
  simp [gridPassage, gridPassageAux, i.isLt]

/-- Interior Bellman recurrence of `TauCeti.gridPassage`. -/
@[simp, grind =]
theorem gridPassage_succ_succ {R C : ℕ} (top : Fin C → ℕ) (left : Fin R → ℕ)
    (η : Fin R → Fin C → Bool) (i : Fin R) (j : Fin C) :
    gridPassage top left η i.succ j.succ =
      max (max (gridPassage top left η i.castSucc j.succ)
          (gridPassage top left η i.succ j.castSucc))
        (gridPassage top left η i.castSucc j.castSucc + if η i j then 1 else 0) := by
  simp [gridPassage, gridPassageAux, i.isLt, j.isLt]

/-- Zero-boundary planar grid longest-common-subsequence length on `η : Fin R → Fin C → Bool`. -/
def gridLcsLen {R C : ℕ} (η : Fin R → Fin C → Bool) : ℕ :=
  gridPassage (fun _ ↦ 0) (fun _ ↦ 0) η (Fin.last R) (Fin.last C)

/-- Definitional unfolding of `TauCeti.gridLcsLen`. -/
theorem gridLcsLen_def {R C : ℕ} (η : Fin R → Fin C → Bool) :
    gridLcsLen η = gridPassage (fun _ ↦ 0) (fun _ ↦ 0) η (Fin.last R) (Fin.last C) := rfl

/-- Boolean letter-match matrix `(i, j) ↦ decide (u i = v j)` of two words `u` and `v`. -/
def matchGrid {α : Type*} [DecidableEq α] {R C : ℕ} (u : Fin R → α) (v : Fin C → α) :
    Fin R → Fin C → Bool :=
  fun i j ↦ decide (u i = v j)

/-- Definitional unfolding of `TauCeti.matchGrid`. -/
theorem matchGrid_def {α : Type*} [DecidableEq α] {R C : ℕ} (u : Fin R → α) (v : Fin C → α)
    (i : Fin R) (j : Fin C) :
    matchGrid u v i j = decide (u i = v j) := rfl

/-- Top-row prefix-sum formula for `gridPassage top left η 0 c`. -/
theorem gridPassage_zero_top_eq {R C : ℕ} (top : Fin C → ℕ) (left : Fin R → ℕ)
    (η : Fin R → Fin C → Bool) (c : Fin (C + 1)) :
    gridPassage top left η 0 c = ∑ j : Fin C, if j.1 < c.1 then top j else 0 := by
  induction c using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [gridPassage_zero_succ, ih]
    have hsplit : (∑ k : Fin C, if k.1 < j.succ.1 then top k else 0) =
        (∑ k : Fin C, if k.1 < j.castSucc.1 then top k else 0) +
          ∑ k : Fin C, if k = j then top k else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp [Fin.val_succ]
      · have hne : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
        by_cases hlt : k.1 < j.1
        · have hlt' : k.1 < j.1 + 1 := by omega
          simp [Fin.val_succ, hlt, hlt', hkj]
        · have hlt' : ¬ k.1 < j.1 + 1 := by omega
          simp [Fin.val_succ, hlt, hlt', hkj]
    rw [hsplit]; simp

/-- Left-column prefix-sum formula for `gridPassage top left η r 0`. -/
theorem gridPassage_zero_left_eq {R C : ℕ} (top : Fin C → ℕ) (left : Fin R → ℕ)
    (η : Fin R → Fin C → Bool) (r : Fin (R + 1)) :
    gridPassage top left η r 0 = ∑ i : Fin R, if i.1 < r.1 then left i else 0 := by
  induction r using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [gridPassage_succ_zero, ih]
    have hsplit : (∑ k : Fin R, if k.1 < i.succ.1 then left k else 0) =
        (∑ k : Fin R, if k.1 < i.castSucc.1 then left k else 0) +
          ∑ k : Fin R, if k = i then left k else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [Fin.val_succ]
      · have hne : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
        by_cases hlt : k.1 < i.1
        · have hlt' : k.1 < i.1 + 1 := by omega
          simp [Fin.val_succ, hlt, hlt', hki]
        · have hlt' : ¬ k.1 < i.1 + 1 := by omega
          simp [Fin.val_succ, hlt, hlt', hki]
    rw [hsplit]; simp

/-- Pointwise monotonicity of `gridPassage` with respect to boundary increments and bulk matches. -/
theorem gridPassage_mono {R C : ℕ} {top₁ top₂ : Fin C → ℕ} {left₁ left₂ : Fin R → ℕ}
    {η₁ η₂ : Fin R → Fin C → Bool}
    (htop : ∀ j, top₁ j ≤ top₂ j) (hleft : ∀ i, left₁ i ≤ left₂ i)
    (hη : ∀ i j, η₁ i j = true → η₂ i j = true) (r : Fin (R + 1)) (c : Fin (C + 1)) :
    gridPassage top₁ left₁ η₁ r c ≤ gridPassage top₂ left₂ η₂ r c := by
  induction r using Fin.induction generalizing c with
  | zero =>
    induction c using Fin.induction with
    | zero => simp
    | succ j ih_c =>
      rw [gridPassage_zero_succ, gridPassage_zero_succ]
      exact Nat.add_le_add ih_c (htop j)
  | succ i ih_r =>
    induction c using Fin.induction with
    | zero =>
      rw [gridPassage_succ_zero, gridPassage_succ_zero]
      exact Nat.add_le_add (ih_r 0) (hleft i)
    | succ j ih_c =>
      rw [gridPassage_succ_succ, gridPassage_succ_succ]
      have hcell : (if η₁ i j then 1 else 0) ≤ (if η₂ i j then 1 else 0) := by
        cases h1 : η₁ i j
        · simp
        · simp [hη i j h1]
      exact max_le_max (max_le_max (ih_r j.succ) ih_c) (Nat.add_le_add (ih_r j.castSucc) hcell)

private lemma strictMono_snoc {k N : ℕ} {f : Fin k → Fin N} (hf : StrictMono f) (a : Fin N)
    (ha : ∀ t : Fin k, f t < a) :
    StrictMono (Fin.snoc f a) := by
  intro x y
  refine Fin.lastCases ?_ (fun y' ↦ ?_) y
  · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun x' _ ↦ ?_) x
    simpa using ha x'
  · refine Fin.lastCases (fun h ↦ absurd h (not_lt_of_ge (Fin.le_last _))) (fun x' h ↦ ?_) x
    simp only [Fin.snoc_castSucc]
    exact hf (Fin.castSucc_lt_castSucc_iff.mp h)

private lemma le_gridPassage_zero_iff {R C : ℕ} (η : Fin R → Fin C → Bool) (r : Fin (R + 1))
    (c : Fin (C + 1)) (k : ℕ) :
    k ≤ gridPassage (fun _ ↦ 0) (fun _ ↦ 0) η r c ↔
      ∃ (f : Fin k → Fin R) (g : Fin k → Fin C),
        StrictMono f ∧ StrictMono g ∧
          ∀ t : Fin k, (f t).1 < r.1 ∧ (g t).1 < c.1 ∧ η (f t) (g t) = true := by
  induction r using Fin.induction generalizing c k with
  | zero =>
    rw [gridPassage_zero_top_eq]
    simp only [ite_self, Finset.sum_const_zero, Nat.le_zero]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, Fin.elim0, fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x⟩
    · rintro ⟨f, _, _, _, ht⟩
      cases k with
      | zero => rfl
      | succ k' => exact absurd (ht 0).1 (Nat.not_lt_zero _)
  | succ i ih_r =>
    induction c using Fin.induction generalizing k with
    | zero =>
      rw [gridPassage_zero_left_eq]
      simp only [ite_self, Finset.sum_const_zero, Nat.le_zero]
      constructor
      · rintro rfl
        exact ⟨Fin.elim0, Fin.elim0, fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x,
          fun x ↦ Fin.elim0 x⟩
      · rintro ⟨_, g, _, _, ht⟩
        cases k with
        | zero => rfl
        | succ k' => exact absurd (ht 0).2.1 (Nat.not_lt_zero _)
    | succ j ih_c =>
      rw [gridPassage_succ_succ]
      constructor
      · intro hk
        rcases le_max_iff.mp hk with h12 | hdiag
        · rcases le_max_iff.mp h12 with h1 | h2
          · rcases (ih_r j.succ k).mp h1 with ⟨f, g, hf, hg, ht⟩
            refine ⟨f, g, hf, hg, fun t ↦ ?_⟩
            rcases ht t with ⟨hft, hgt, hηt⟩
            exact ⟨by simp [Fin.val_succ] at hft ⊢; omega, hgt, hηt⟩
          · rcases (ih_c k).mp h2 with ⟨f, g, hf, hg, ht⟩
            refine ⟨f, g, hf, hg, fun t ↦ ?_⟩
            rcases ht t with ⟨hft, hgt, hηt⟩
            exact ⟨hft, by simp [Fin.val_succ] at hgt ⊢; omega, hηt⟩
        · cases k with
          | zero =>
            exact ⟨Fin.elim0, Fin.elim0, fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x,
              fun x ↦ Fin.elim0 x⟩
          | succ k' =>
            by_cases hηij : η i j = true
            · simp only [hηij, ↓reduceIte, Nat.add_le_add_iff_right] at hdiag
              rcases (ih_r j.castSucc k').mp hdiag with ⟨f', g', hf', hg', ht'⟩
              refine ⟨Fin.snoc f' i, Fin.snoc g' j,
                strictMono_snoc hf' i (fun t ↦ (ht' t).1),
                strictMono_snoc hg' j (fun t ↦ (ht' t).2.1), fun t ↦ ?_⟩
              refine Fin.lastCases ?_ (fun t' ↦ ?_) t
              · simp [Fin.val_succ, hηij]
              · simp only [Fin.snoc_castSucc]
                rcases ht' t' with ⟨h1, h2, h3⟩
                exact ⟨by simp [Fin.val_succ] at h1 ⊢; omega,
                  by simp [Fin.val_succ] at h2 ⊢; omega, h3⟩
            · simp only [hηij, Bool.false_eq_true, ↓reduceIte, add_zero] at hdiag
              rcases (ih_r j.castSucc (k' + 1)).mp hdiag with ⟨f, g, hf, hg, ht⟩
              refine ⟨f, g, hf, hg, fun t ↦ ?_⟩
              rcases ht t with ⟨h1, h2, h3⟩
              exact ⟨by simp [Fin.val_succ] at h1 ⊢; omega,
                by simp [Fin.val_succ] at h2 ⊢; omega, h3⟩
      · rintro ⟨f, g, hf, hg, ht⟩
        cases k with
        | zero => exact Nat.zero_le _
        | succ k' =>
          by_cases hfi : (f (Fin.last k')).1 < i.1
          · refine le_max_of_le_left (le_max_of_le_left ((ih_r j.succ (k' + 1)).mpr ?_))
            refine ⟨f, g, hf, hg, fun t ↦ ?_⟩
            have hle : f t ≤ f (Fin.last k') := hf.monotone (Fin.le_last t)
            exact ⟨lt_of_le_of_lt hle hfi, (ht t).2.1, (ht t).2.2⟩
          · by_cases hgj : (g (Fin.last k')).1 < j.1
            · refine le_max_of_le_left (le_max_of_le_right ((ih_c (k' + 1)).mpr ?_))
              refine ⟨f, g, hf, hg, fun t ↦ ?_⟩
              have hle : g t ≤ g (Fin.last k') := hg.monotone (Fin.le_last t)
              exact ⟨(ht t).1, lt_of_le_of_lt hle hgj, (ht t).2.2⟩
            · have hlast := ht (Fin.last k')
              have hfeq : f (Fin.last k') = i :=
                Fin.ext (by simp [Fin.val_succ] at hlast; omega)
              have hgeq : g (Fin.last k') = j :=
                Fin.ext (by simp [Fin.val_succ] at hlast; omega)
              have hηij : η i j = true := by rw [← hfeq, ← hgeq]; exact hlast.2.2
              refine le_max_of_le_right ?_
              simp only [hηij, ↓reduceIte, Nat.add_le_add_iff_right]
              refine (ih_r j.castSucc k').mpr ⟨Fin.init f, Fin.init g,
                fun a b hab ↦ hf (Fin.castSucc_lt_castSucc_iff.mpr hab),
                fun a b hab ↦ hg (Fin.castSucc_lt_castSucc_iff.mpr hab), fun t ↦ ?_⟩
              have hlt_f : f t.castSucc < i := hfeq ▸ hf (Fin.castSucc_lt_last t)
              have hlt_g : g t.castSucc < j := hgeq ▸ hg (Fin.castSucc_lt_last t)
              exact ⟨hlt_f, hlt_g, (ht t.castSucc).2.2⟩

private lemma gridPassage_zero_mono_rc {R C : ℕ} (η : Fin R → Fin C → Bool)
    {r₁ r₂ : Fin (R + 1)} {c₁ c₂ : Fin (C + 1)} (hr : r₁.1 ≤ r₂.1) (hc : c₁.1 ≤ c₂.1) :
    gridPassage (fun _ ↦ 0) (fun _ ↦ 0) η r₁ c₁ ≤
      gridPassage (fun _ ↦ 0) (fun _ ↦ 0) η r₂ c₂ := by
  have hk : gridPassage (fun _ ↦ 0) (fun _ ↦ 0) η r₁ c₁ ≤
      gridPassage (fun _ ↦ 0) (fun _ ↦ 0) η r₁ c₁ := le_rfl
  rw [le_gridPassage_zero_iff] at hk ⊢
  rcases hk with ⟨f, g, hf, hg, ht⟩
  exact ⟨f, g, hf, hg, fun t ↦ ⟨lt_of_lt_of_le (ht t).1 hr, lt_of_lt_of_le (ht t).2.1 hc,
    (ht t).2.2⟩⟩

private lemma gridPassage_zero_diag_le {R C : ℕ} (η : Fin R → Fin C → Bool)
    (r₁ r₂ : Fin (R + 1)) (c₁ c₂ : Fin (C + 1)) (i₀ : Fin R) (j₀ : Fin C)
    (hr₁ : r₁.1 ≤ i₀.1) (hr₂ : i₀.1 < r₂.1) (hc₁ : c₁.1 ≤ j₀.1) (hc₂ : j₀.1 < c₂.1) :
    gridPassage (fun _ ↦ 0) (fun _ ↦ 0) η r₁ c₁ + (if η i₀ j₀ then 1 else 0) ≤
      gridPassage (fun _ ↦ 0) (fun _ ↦ 0) η r₂ c₂ := by
  by_cases hη : η i₀ j₀ = true
  · simp only [hη, ↓reduceIte]
    have hk : gridPassage (fun _ ↦ 0) (fun _ ↦ 0) η r₁ c₁ ≤
        gridPassage (fun _ ↦ 0) (fun _ ↦ 0) η r₁ c₁ := le_rfl
    rw [le_gridPassage_zero_iff] at hk ⊢
    rcases hk with ⟨f, g, hf, hg, ht⟩
    refine ⟨Fin.snoc f i₀, Fin.snoc g j₀,
      strictMono_snoc hf i₀ (fun t ↦ Fin.lt_def.mpr (lt_of_lt_of_le (ht t).1 hr₁)),
      strictMono_snoc hg j₀ (fun t ↦ Fin.lt_def.mpr (lt_of_lt_of_le (ht t).2.1 hc₁)), fun t ↦ ?_⟩
    refine Fin.lastCases ?_ (fun t' ↦ ?_) t
    · simp [hr₂, hc₂, hη]
    · simp only [Fin.snoc_castSucc]
      exact ⟨lt_trans (lt_of_lt_of_le (ht t').1 hr₁) hr₂,
        lt_trans (lt_of_lt_of_le (ht t').2.1 hc₁) hc₂, (ht t').2.2⟩
  · simp only [hη, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact gridPassage_zero_mono_rc η (hr₁.trans hr₂.le) (hc₁.trans hc₂.le)

/-- **Increasing-Chain Characterization of `TauCeti.gridLcsLen`**: `k ≤ gridLcsLen η` if and only
if there exist strictly increasing maps `f : Fin k → Fin R` and `g : Fin k → Fin C` such that
`η (f t) (g t) = true` for every `t : Fin k`. -/
theorem le_gridLcsLen_iff {R C : ℕ} {η : Fin R → Fin C → Bool} {k : ℕ} :
    k ≤ gridLcsLen η ↔
      ∃ (f : Fin k → Fin R) (g : Fin k → Fin C),
        StrictMono f ∧ StrictMono g ∧ ∀ t : Fin k, η (f t) (g t) = true := by
  rw [gridLcsLen_def, le_gridPassage_zero_iff]
  constructor
  · rintro ⟨f, g, hf, hg, ht⟩
    exact ⟨f, g, hf, hg, fun t ↦ (ht t).2.2⟩
  · rintro ⟨f, g, hf, hg, ht⟩
    exact ⟨f, g, hf, hg, fun t ↦ ⟨by simp [Fin.val_last], by simp [Fin.val_last], ht t⟩⟩

private lemma ofFn_comp_sublist {α : Type*} {k R : ℕ} (u : Fin R → α) {f : Fin k → Fin R}
    (hf : StrictMono f) :
    List.ofFn (u ∘ f) <+ List.ofFn u := by
  induction R generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k' => exact Fin.elim0 (f 0)
  | succ R ih =>
    rw [List.ofFn_succ]
    cases k with
    | zero => simp
    | succ k' =>
      by_cases hf0 : f 0 = 0
      · rw [List.ofFn_succ, Function.comp_apply, hf0]
        refine List.Sublist.cons_cons _ ?_
        let f' : Fin k' → Fin R := fun t ↦ (f t.succ).pred (by
          have hlt : f 0 < f t.succ := hf (Fin.succ_pos t)
          rw [hf0] at hlt
          exact ne_of_gt hlt)
        have hf' : StrictMono f' := fun a b hab ↦ by
          simp only [f', Fin.lt_def, Fin.val_pred]
          have hlt : (f a.succ).1 < (f b.succ).1 := hf (Fin.succ_lt_succ_iff.mpr hab)
          have ha0 : 0 < (f a.succ).1 := by
            have h := hf (Fin.succ_pos a); rw [hf0] at h; exact h
          omega
        have heq : (fun i : Fin k' ↦ (u ∘ f) i.succ) = (fun i : Fin R ↦ u i.succ) ∘ f' := by
          funext t; simp [f', Fin.succ_pred]
        rw [heq]
        exact ih (fun i ↦ u i.succ) hf'
      · refine List.Sublist.cons _ ?_
        let f' : Fin (k' + 1) → Fin R := fun t ↦ (f t).pred (by
          intro h0
          have hle : f 0 ≤ f t := hf.monotone (Fin.zero_le t)
          exact hf0 (le_antisymm (h0 ▸ hle) (Fin.zero_le _)))
        have hf' : StrictMono f' := fun a b hab ↦ by
          simp only [f', Fin.lt_def, Fin.val_pred]
          have hlt : (f a).1 < (f b).1 := hf hab
          have ha0 : f a ≠ 0 := by
            intro h0
            have hle : f 0 ≤ f a := hf.monotone (Fin.zero_le a)
            exact hf0 (le_antisymm (h0 ▸ hle) (Fin.zero_le _))
          have ha_pos : 0 < (f a).1 := Nat.pos_of_ne_zero (fun h ↦ ha0 (Fin.ext h))
          omega
        have heq : u ∘ f = (fun i : Fin R ↦ u i.succ) ∘ f' := by
          funext t; simp [f', Fin.succ_pred]
        rw [heq]
        exact ih (fun i ↦ u i.succ) hf'

private lemma sublist_ofFn_exists_strictMono {α : Type*} {R : ℕ} (u : Fin R → α) {s : List α}
    (hs : s <+ List.ofFn u) :
    ∃ f : Fin s.length → Fin R, StrictMono f ∧ List.ofFn (u ∘ f) = s := by
  induction R generalizing s with
  | zero =>
    simp only [List.ofFn_zero, List.sublist_nil] at hs
    subst hs
    exact ⟨Fin.elim0, fun x ↦ Fin.elim0 x, by simp⟩
  | succ R ih =>
    rw [List.ofFn_succ, List.sublist_cons_iff] at hs
    rcases hs with hs' | ⟨s', rfl, hs'⟩
    · rcases ih (fun i ↦ u i.succ) hs' with ⟨f', hf', heq⟩
      exact ⟨Fin.succ ∘ f', fun a b hab ↦ Fin.succ_lt_succ_iff.mpr (hf' hab), heq⟩
    · rcases ih (fun i ↦ u i.succ) hs' with ⟨f', hf', heq⟩
      refine ⟨Fin.cons 0 (Fin.succ ∘ f'), ?_, ?_⟩
      · intro a b
        refine Fin.cases ?_ (fun a' ↦ ?_) a
        · refine Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun b' _ ↦ ?_) b
          simp [Fin.succ_pos]
        · refine Fin.cases (fun h ↦ absurd h (not_lt_of_ge (Fin.zero_le _))) (fun b' h ↦ ?_) b
          simp only [Fin.cons_succ, Function.comp_apply, Fin.succ_lt_succ_iff]
          exact hf' (Fin.succ_lt_succ_iff.mp h)
      · rw [List.ofFn_succ]
        simp only [Function.comp_apply, Fin.cons_zero]
        exact congrArg (u 0 :: ·) heq

/-- **Equivalence between `TauCeti.wordLcsLen` and `TauCeti.gridLcsLen`**: for all words
`u : Fin R → α` and `v : Fin C → α`, `wordLcsLen u v = gridLcsLen (matchGrid u v)`. -/
theorem wordLcsLen_eq_gridLcsLen {α : Type*} [DecidableEq α] {R C : ℕ}
    (u : Fin R → α) (v : Fin C → α) :
    wordLcsLen u v = gridLcsLen (matchGrid u v) := by
  apply le_antisymm
  · rw [le_gridLcsLen_iff]
    have hk : wordLcsLen u v ≤ wordLcsLen u v := le_rfl
    rw [le_wordLcsLen_iff] at hk
    rcases hk with ⟨s, hsu, hsv, hlen⟩
    rcases sublist_ofFn_exists_strictMono u hsu with ⟨f, hf, hfu⟩
    rcases sublist_ofFn_exists_strictMono v hsv with ⟨g, hg, hgv⟩
    refine ⟨fun t ↦ f (t.cast hlen.symm), fun t ↦ g (t.cast hlen.symm),
      fun a b hab ↦ hf (by simpa using hab), fun a b hab ↦ hg (by simpa using hab), fun t ↦ ?_⟩
    rw [matchGrid_def, decide_eq_true_eq]
    have h1 := congrArg (fun l : List α ↦ l[t.1]?) (hfu.trans hgv.symm)
    have ht_lt : t.1 < s.length := by omega
    have hfu_len : (List.ofFn (u ∘ f)).length = s.length := by simp
    have hgv_len : (List.ofFn (v ∘ g)).length = s.length := by simp
    simp only [List.getElem?_ofFn, ht_lt, ↓reduceDIte, Option.some.injEq] at h1
    exact h1
  · have hk : gridLcsLen (matchGrid u v) ≤ gridLcsLen (matchGrid u v) := le_rfl
    rw [le_gridLcsLen_iff] at hk
    rcases hk with ⟨f, g, hf, hg, hfg⟩
    rw [le_wordLcsLen_iff]
    refine ⟨List.ofFn (u ∘ f), ofFn_comp_sublist u hf, ?_, by simp⟩
    have heq : u ∘ f = v ∘ g := by
      funext t
      have ht := hfg t
      rw [matchGrid_def, decide_eq_true_eq] at ht
      exact ht
    rw [heq]
    exact ofFn_comp_sublist v hg

/-! ### Sub-grid suffix embedding and tropical boundary-exit variational inequality -/

/-- Suffix sub-grid of `η : Fin R → Fin C → Bool` starting at row offset `r₀` and column offset
`c₀`. -/
def subGridFrom {R C : ℕ} (η : Fin R → Fin C → Bool) (r₀ c₀ : ℕ)
    (hr : r₀ ≤ R) (hc : c₀ ≤ C) : Fin (R - r₀) → Fin (C - c₀) → Bool :=
  fun i j ↦ η ⟨r₀ + i.1, by omega⟩ ⟨c₀ + j.1, by omega⟩

/-- Definitional unfolding of `TauCeti.subGridFrom`. -/
theorem subGridFrom_def {R C : ℕ} (η : Fin R → Fin C → Bool) (r₀ c₀ : ℕ)
    (hr : r₀ ≤ R) (hc : c₀ ≤ C) (i : Fin (R - r₀)) (j : Fin (C - c₀)) :
    subGridFrom η r₀ c₀ hr hc i j = η ⟨r₀ + i.1, by omega⟩ ⟨c₀ + j.1, by omega⟩ := rfl

/-- Monotonicity of `gridLcsLen` when shrinking to a suffix sub-grid `subGridFrom`. -/
theorem gridLcsLen_subGridFrom_le {R C : ℕ} (η : Fin R → Fin C → Bool) (r₀ c₀ : ℕ)
    (hr : r₀ ≤ R) (hc : c₀ ≤ C) :
    gridLcsLen (subGridFrom η r₀ c₀ hr hc) ≤ gridLcsLen η := by
  have hk : gridLcsLen (subGridFrom η r₀ c₀ hr hc) ≤ gridLcsLen (subGridFrom η r₀ c₀ hr hc) :=
    le_rfl
  rw [le_gridLcsLen_iff] at hk ⊢
  rcases hk with ⟨f, g, hf, hg, ht⟩
  refine ⟨fun t ↦ ⟨r₀ + (f t).1, by omega⟩, fun t ↦ ⟨c₀ + (g t).1, by omega⟩,
    fun a b hab ↦ by simp only [Fin.lt_def]; exact Nat.add_lt_add_left (hf hab) r₀,
    fun a b hab ↦ by simp only [Fin.lt_def]; exact Nat.add_lt_add_left (hg hab) c₀,
    fun t ↦ ht t⟩

private def topExitTerm {R C : ℕ} (top : Fin C → ℕ) (η : Fin R → Fin C → Bool)
    (r : Fin (R + 1)) (c : Fin (C + 1)) (c₀ : ℕ) : ℕ :=
  if hc₀ : c₀ ≤ c.1 ∧ c₀ ≤ C then
    (∑ j : Fin C, if j.1 < c₀ then top j else 0) +
      gridPassage (fun _ ↦ 0) (fun _ ↦ 0)
        (subGridFrom η 0 c₀ (Nat.zero_le R) hc₀.2)
        ⟨r.1, by have := r.isLt; omega⟩ ⟨c.1 - c₀, by have := c.isLt; omega⟩
  else 0

private def leftExitTerm {R C : ℕ} (left : Fin R → ℕ) (η : Fin R → Fin C → Bool)
    (r : Fin (R + 1)) (c : Fin (C + 1)) (r₀ : ℕ) : ℕ :=
  if hr₀ : r₀ ≤ r.1 ∧ r₀ ≤ R then
    (∑ i : Fin R, if i.1 < r₀ then left i else 0) +
      gridPassage (fun _ ↦ 0) (fun _ ↦ 0)
        (subGridFrom η r₀ 0 hr₀.2 (Nat.zero_le C))
        ⟨r.1 - r₀, by have := r.isLt; omega⟩ ⟨c.1, by have := c.isLt; omega⟩
  else 0

private lemma topExitTerm_mono_rc {R C : ℕ} (top : Fin C → ℕ) (η : Fin R → Fin C → Bool)
    {r₁ r₂ : Fin (R + 1)} {c₁ c₂ : Fin (C + 1)} (hr : r₁.1 ≤ r₂.1) (hc : c₁.1 ≤ c₂.1) (c₀ : ℕ) :
    topExitTerm top η r₁ c₁ c₀ ≤ topExitTerm top η r₂ c₂ c₀ := by
  dsimp [topExitTerm]
  split_ifs with h1 h2
  · exact Nat.add_le_add_left (gridPassage_zero_mono_rc _ hr (Nat.sub_le_sub_right hc c₀)) _
  · exfalso; exact h2 ⟨h1.1.trans hc, h1.2⟩
  · exact Nat.zero_le _
  · exact le_rfl

private lemma leftExitTerm_mono_rc {R C : ℕ} (left : Fin R → ℕ) (η : Fin R → Fin C → Bool)
    {r₁ r₂ : Fin (R + 1)} {c₁ c₂ : Fin (C + 1)} (hr : r₁.1 ≤ r₂.1) (hc : c₁.1 ≤ c₂.1) (r₀ : ℕ) :
    leftExitTerm left η r₁ c₁ r₀ ≤ leftExitTerm left η r₂ c₂ r₀ := by
  dsimp [leftExitTerm]
  split_ifs with h1 h2
  · exact Nat.add_le_add_left (gridPassage_zero_mono_rc _ (Nat.sub_le_sub_right hr r₀) hc) _
  · exfalso; exact h2 ⟨h1.1.trans hr, h1.2⟩
  · exact Nat.zero_le _
  · exact le_rfl

private lemma topExitTerm_diag_step {R C : ℕ} (top : Fin C → ℕ) (η : Fin R → Fin C → Bool)
    (i : Fin R) (j : Fin C) {c₀ : ℕ} (hc₀ : c₀ ≤ j.castSucc.1) :
    topExitTerm top η i.castSucc j.castSucc c₀ + (if η i j then 1 else 0) ≤
      topExitTerm top η i.succ j.succ c₀ := by
  have hjC : j.1 < C := j.isLt
  have hiR : i.1 < R := i.isLt
  have h1 : c₀ ≤ j.castSucc.1 ∧ c₀ ≤ C := ⟨hc₀, by simp [Fin.val_castSucc] at hc₀; omega⟩
  have h2 : c₀ ≤ j.succ.1 ∧ c₀ ≤ C := ⟨by simp [Fin.val_succ, Fin.val_castSucc] at hc₀ ⊢; omega,
    h1.2⟩
  dsimp only [topExitTerm]
  simp only [h1, h2, and_self, ↓reduceDIte]
  rw [add_assoc]
  refine Nat.add_le_add_left ?_ _
  have hcell : subGridFrom η 0 c₀ (Nat.zero_le R) h1.2 ⟨i.1, by omega⟩
      ⟨j.1 - c₀, by simp [Fin.val_castSucc] at hc₀; omega⟩ = η i j := by
    rw [subGridFrom_def]
    congr 1
    · apply Fin.ext; simp
    · apply Fin.ext; simp [Fin.val_castSucc] at hc₀ ⊢; omega
  rw [← hcell]
  exact gridPassage_zero_diag_le _ _ _ _ _ ⟨i.1, by omega⟩
    ⟨j.1 - c₀, by simp [Fin.val_castSucc] at hc₀; omega⟩
    (by simp) (by simp [Fin.val_succ]) (by simp)
    (by simp [Fin.val_succ, Fin.val_castSucc] at hc₀ ⊢; omega)

private lemma leftExitTerm_diag_step {R C : ℕ} (left : Fin R → ℕ) (η : Fin R → Fin C → Bool)
    (i : Fin R) (j : Fin C) {r₀ : ℕ} (hr₀ : r₀ ≤ i.castSucc.1) :
    leftExitTerm left η i.castSucc j.castSucc r₀ + (if η i j then 1 else 0) ≤
      leftExitTerm left η i.succ j.succ r₀ := by
  have hjC : j.1 < C := j.isLt
  have hiR : i.1 < R := i.isLt
  have h1 : r₀ ≤ i.castSucc.1 ∧ r₀ ≤ R := ⟨hr₀, by simp [Fin.val_castSucc] at hr₀; omega⟩
  have h2 : r₀ ≤ i.succ.1 ∧ r₀ ≤ R := ⟨by simp [Fin.val_succ, Fin.val_castSucc] at hr₀ ⊢; omega,
    h1.2⟩
  dsimp only [leftExitTerm]
  simp only [h1, h2, and_self, ↓reduceDIte]
  rw [add_assoc]
  refine Nat.add_le_add_left ?_ _
  have hcell : subGridFrom η r₀ 0 h1.2 (Nat.zero_le C)
      ⟨i.1 - r₀, by simp [Fin.val_castSucc] at hr₀; omega⟩ ⟨j.1, by omega⟩ = η i j := by
    rw [subGridFrom_def]
    congr 1
    · apply Fin.ext; simp [Fin.val_castSucc] at hr₀ ⊢; omega
    · apply Fin.ext; simp
  rw [← hcell]
  exact gridPassage_zero_diag_le _ _ _ _ _
    ⟨i.1 - r₀, by simp [Fin.val_castSucc] at hr₀; omega⟩ ⟨j.1, by omega⟩
    (by simp) (by simp [Fin.val_succ, Fin.val_castSucc] at hr₀ ⊢; omega)
    (by simp) (by simp [Fin.val_succ])

/-- **Tropical Boundary-Exit Upper Bound**: for every `top`, `left`, and `η`, `gridPassage` at
`(Fin.last R, Fin.last C)` is bounded above by a top-axis or left-axis exit coordinate's boundary
prefix sum plus zero-boundary passage on the remaining suffix rectangle. -/
theorem gridPassage_le_boundary_exit_sup {R C : ℕ} (top : Fin C → ℕ) (left : Fin R → ℕ)
    (η : Fin R → Fin C → Bool) :
    ∃ (exitTop : Bool) (idx : ℕ),
      (exitTop = true → ∃ hc : idx ≤ C,
        gridPassage top left η (Fin.last R) (Fin.last C) ≤
          (∑ j : Fin C, if j.1 < idx then top j else 0) +
            gridLcsLen (subGridFrom η 0 idx (Nat.zero_le R) hc)) ∧
      (exitTop = false → ∃ hr : idx ≤ R,
        gridPassage top left η (Fin.last R) (Fin.last C) ≤
          (∑ i : Fin R, if i.1 < idx then left i else 0) +
            gridLcsLen (subGridFrom η idx 0 hr (Nat.zero_le C))) := by
  let M : Fin (R + 1) → Fin (C + 1) → ℕ := fun r c ↦
    max ((Finset.range (c.1 + 1)).sup (topExitTerm top η r c))
      ((Finset.range (r.1 + 1)).sup (leftExitTerm left η r c))
  have hle_M : ∀ (r : Fin (R + 1)) (c : Fin (C + 1)), gridPassage top left η r c ≤ M r c := by
    intro r
    induction r using Fin.induction with
    | zero =>
      intro c
      rw [gridPassage_zero_top_eq]
      refine le_max_of_le_left (Finset.le_sup_of_le (b := c.1)
        (Finset.mem_range.mpr (by omega)) ?_)
      have hcC : c.1 ≤ C := Nat.le_of_lt_succ c.isLt
      have hcond : c.1 ≤ c.1 ∧ c.1 ≤ C := ⟨le_rfl, hcC⟩
      dsimp only [topExitTerm]
      simp only [hcond, and_self, ↓reduceDIte]
      exact Nat.le_add_right _ _
    | succ i ih_r =>
      intro c
      induction c using Fin.induction with
      | zero =>
        rw [gridPassage_zero_left_eq]
        refine le_max_of_le_right (Finset.le_sup_of_le (b := i.succ.1)
          (Finset.mem_range.mpr (by omega)) ?_)
        have hiR : i.succ.1 ≤ R := Nat.le_of_lt_succ i.succ.isLt
        have hcond : i.succ.1 ≤ i.succ.1 ∧ i.succ.1 ≤ R := ⟨le_rfl, hiR⟩
        dsimp only [leftExitTerm]
        simp only [hcond, and_self, ↓reduceDIte]
        exact Nat.le_add_right _ _
      | succ j ih_c =>
        rw [gridPassage_succ_succ]
        refine max_le (max_le ?_ ?_) ?_
        · refine (ih_r j.succ).trans (max_le_max
            (Finset.sup_mono_fun fun c₀ _ ↦
              topExitTerm_mono_rc top η (Fin.castSucc_le_succ i) le_rfl c₀) ?_)
          refine Finset.sup_le fun r₀ hr₀ ↦ Finset.le_sup_of_le
            (Finset.mem_range.mpr (by
              rw [Finset.mem_range] at hr₀; simp [Fin.val_succ, Fin.val_castSucc] at hr₀ ⊢; omega))
            (leftExitTerm_mono_rc left η (Fin.castSucc_le_succ i) le_rfl r₀)
        · refine ih_c.trans (max_le_max ?_
            (Finset.sup_mono_fun fun r₀ _ ↦
              leftExitTerm_mono_rc left η le_rfl (Fin.castSucc_le_succ j) r₀))
          refine Finset.sup_le fun c₀ hc₀ ↦ Finset.le_sup_of_le
            (Finset.mem_range.mpr (by
              rw [Finset.mem_range] at hc₀; simp [Fin.val_succ, Fin.val_castSucc] at hc₀ ⊢; omega))
            (topExitTerm_mono_rc top η le_rfl (Fin.castSucc_le_succ j) c₀)
        · rcases le_max_iff.mp (ih_r j.castSucc) with htop_p | hleft_p
          · rcases Finset.exists_mem_eq_sup _
              (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
              (topExitTerm top η i.castSucc j.castSucc) with ⟨c₀, hc₀_m, hc₀_eq⟩
            rw [hc₀_eq] at htop_p
            have hc₀ : c₀ ≤ j.castSucc.1 := by rw [Finset.mem_range] at hc₀_m; omega
            refine le_max_of_le_left ((Nat.add_le_add_right htop_p _).trans ?_)
            exact Finset.le_sup_of_le
              (Finset.mem_range.mpr (by simp [Fin.val_succ, Fin.val_castSucc] at hc₀ ⊢; omega))
              (topExitTerm_diag_step top η i j hc₀)
          · rcases Finset.exists_mem_eq_sup _
              (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
              (leftExitTerm left η i.castSucc j.castSucc) with ⟨r₀, hr₀_m, hr₀_eq⟩
            rw [hr₀_eq] at hleft_p
            have hr₀ : r₀ ≤ i.castSucc.1 := by rw [Finset.mem_range] at hr₀_m; omega
            refine le_max_of_le_right ((Nat.add_le_add_right hleft_p _).trans ?_)
            exact Finset.le_sup_of_le
              (Finset.mem_range.mpr (by simp [Fin.val_succ, Fin.val_castSucc] at hr₀ ⊢; omega))
              (leftExitTerm_diag_step left η i j hr₀)
  rcases le_max_iff.mp (hle_M (Fin.last R) (Fin.last C)) with htop_f | hleft_f
  · rcases Finset.exists_mem_eq_sup _
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      (topExitTerm top η (Fin.last R) (Fin.last C)) with ⟨c₀, hc₀_m, hc₀_eq⟩
    rw [hc₀_eq] at htop_f
    have hc₀C : c₀ ≤ C := by rw [Finset.mem_range, Fin.val_last] at hc₀_m; omega
    have hcond : c₀ ≤ (Fin.last C).1 ∧ c₀ ≤ C := ⟨by simpa [Fin.val_last] using hc₀C, hc₀C⟩
    dsimp only [topExitTerm] at htop_f
    simp only [hcond, and_self, ↓reduceDIte] at htop_f
    refine ⟨true, c₀, fun _ ↦ ⟨hc₀C, htop_f.trans ?_⟩, fun h ↦ Bool.noConfusion h⟩
    rw [gridLcsLen_def]
    exact le_rfl
  · rcases Finset.exists_mem_eq_sup _
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      (leftExitTerm left η (Fin.last R) (Fin.last C)) with ⟨r₀, hr₀_m, hr₀_eq⟩
    rw [hr₀_eq] at hleft_f
    have hr₀R : r₀ ≤ R := by rw [Finset.mem_range, Fin.val_last] at hr₀_m; omega
    have hcond : r₀ ≤ (Fin.last R).1 ∧ r₀ ≤ R := ⟨by simpa [Fin.val_last] using hr₀R, hr₀R⟩
    dsimp only [leftExitTerm] at hleft_f
    simp only [hcond, and_self, ↓reduceDIte] at hleft_f
    refine ⟨false, r₀, fun h ↦ Bool.noConfusion h, fun _ ↦ ⟨hr₀R, hleft_f.trans ?_⟩⟩
    rw [gridLcsLen_def]
    exact le_rfl

end PlanarGridDP

/-! ### Finite Bernoulli product weights and MGF exponential tail bounds -/

section BernoulliWeights

/-- Number of `true` bits in `x : Fin n → Bool`. -/
def boolVecCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 1 else 0

/-- Definitional unfolding of `TauCeti.boolVecCount`. -/
theorem boolVecCount_def {n : ℕ} (x : Fin n → Bool) :
    boolVecCount x = ∑ i : Fin n, if x i then 1 else 0 := rfl

/-- Total number of `true` cells in an `R × C` Boolean grid `η`. -/
def boolGridCount {R C : ℕ} (η : Fin R → Fin C → Bool) : ℕ :=
  ∑ i : Fin R, boolVecCount (η i)

/-- Definitional unfolding of `TauCeti.boolGridCount`. -/
theorem boolGridCount_def {R C : ℕ} (η : Fin R → Fin C → Bool) :
    boolGridCount η = ∑ i : Fin R, boolVecCount (η i) := rfl

/-- Every common subsequence step uses a distinct `true` cell, so
`gridLcsLen η ≤ boolGridCount η`. -/
theorem gridLcsLen_le_boolGridCount {R C : ℕ} (η : Fin R → Fin C → Bool) :
    gridLcsLen η ≤ boolGridCount η := by
  have hk : gridLcsLen η ≤ gridLcsLen η := le_rfl
  rw [le_gridLcsLen_iff] at hk
  rcases hk with ⟨f, g, hf, _, hη⟩
  have hcard_eq : boolGridCount η =
      ((Finset.univ : Finset (Fin R × Fin C)).filter (fun p ↦ η p.1 p.2 = true)).card := by
    rw [boolGridCount_def]
    simp_rw [boolVecCount_def, Finset.card_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hcard_eq]
  have hinj : Function.Injective (fun t : Fin (gridLcsLen η) ↦ (f t, g t)) :=
    fun a b hab ↦ hf.injective (congrArg Prod.fst hab)
  have hsub : Finset.univ.image (fun t : Fin (gridLcsLen η) ↦ (f t, g t)) ⊆
      (Finset.univ : Finset (Fin R × Fin C)).filter (fun p ↦ η p.1 p.2 = true) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη t⟩
  calc
    gridLcsLen η = (Finset.univ : Finset (Fin (gridLcsLen η))).card := by simp
    _ = (Finset.univ.image (fun t : Fin (gridLcsLen η) ↦ (f t, g t))).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Product probability weight of an `n`-bit vector `x : Fin n → Bool` under `Ber(q)^⊗n`. -/
def bernoulliVecWeight {n : ℕ} (q : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i then q else 1 - q

/-- Definitional unfolding of `TauCeti.bernoulliVecWeight`. -/
theorem bernoulliVecWeight_def {n : ℕ} (q : ℝ) (x : Fin n → Bool) :
    bernoulliVecWeight q x = ∏ i : Fin n, if x i then q else 1 - q := rfl

/-- Product probability weight of an `R × C` Boolean grid `η` under `Ber(p)^⊗(R × C)`. -/
def bernoulliGridWeight {R C : ℕ} (p : ℝ) (η : Fin R → Fin C → Bool) : ℝ :=
  ∏ i : Fin R, bernoulliVecWeight p (η i)

/-- Definitional unfolding of `TauCeti.bernoulliGridWeight`. -/
theorem bernoulliGridWeight_def {R C : ℕ} (p : ℝ) (η : Fin R → Fin C → Bool) :
    bernoulliGridWeight p η = ∏ i : Fin R, bernoulliVecWeight p (η i) := rfl

/-- Nonnegativity of `TauCeti.bernoulliVecWeight` for `q ∈ [0, 1]`. -/
theorem bernoulliVecWeight_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x : Fin n → Bool) :
    0 ≤ bernoulliVecWeight q x := by
  rw [bernoulliVecWeight_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  cases x i <;> simp <;> linarith

/-- Nonnegativity of `TauCeti.bernoulliGridWeight` for `p ∈ [0, 1]`. -/
theorem bernoulliGridWeight_nonneg {R C : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (η : Fin R → Fin C → Bool) :
    0 ≤ bernoulliGridWeight p η := by
  rw [bernoulliGridWeight_def]
  exact Finset.prod_nonneg fun i _ ↦ bernoulliVecWeight_nonneg hp0 hp1 (η i)

/-- Total mass of `TauCeti.bernoulliVecWeight` equals `1`. -/
@[simp]
theorem sum_bernoulliVecWeight (n : ℕ) (q : ℝ) :
    ∑ x : Fin n → Bool, bernoulliVecWeight q x = 1 := by
  induction n with
  | zero => simp [bernoulliVecWeight_def]
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun x ↦ (x 0, Fin.tail x)
        left_inv := fun p ↦ by simp
        right_inv := fun x ↦ Fin.cons_self_tail x }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have hw : ∀ (b : Bool) (y : Fin n → Bool),
        bernoulliVecWeight q (e (b, y)) =
          (if b then q else 1 - q) * bernoulliVecWeight q y := by
      intro b y; simp [e, bernoulliVecWeight_def, Fin.prod_univ_succ]
    simp_rw [hw, ← Finset.mul_sum, ih]
    simp

/-- Total mass of `TauCeti.bernoulliGridWeight` equals `1`. -/
@[simp]
theorem sum_bernoulliGridWeight (R C : ℕ) (p : ℝ) :
    ∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η = 1 := by
  induction R with
  | zero => simp [bernoulliGridWeight_def]
  | succ R ih =>
    let e : ((Fin C → Bool) × (Fin R → Fin C → Bool)) ≃ (Fin (R + 1) → Fin C → Bool) :=
      { toFun := fun q ↦ Fin.cons q.1 q.2
        invFun := fun η ↦ (η 0, Fin.tail η)
        left_inv := fun q ↦ by simp
        right_inv := fun η ↦ Fin.cons_self_tail η }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hw : ∀ (r₀ : Fin C → Bool) (rest : Fin R → Fin C → Bool),
        bernoulliGridWeight p (e (r₀, rest)) =
          bernoulliVecWeight p r₀ * bernoulliGridWeight p rest := by
      intro r₀ rest; simp [e, bernoulliGridWeight_def, Fin.prod_univ_succ]
    simp_rw [hw, ← Finset.mul_sum, ih, mul_one, sum_bernoulliVecWeight]

/-- First-moment identity `𝔼[boolVecCount] = n * q` under `TauCeti.bernoulliVecWeight`. -/
theorem sum_bernoulliVecWeight_count (n : ℕ) (q : ℝ) :
    ∑ x : Fin n → Bool, bernoulliVecWeight q x * (boolVecCount x : ℝ) = (n : ℝ) * q := by
  induction n with
  | zero => simp [boolVecCount_def, bernoulliVecWeight_def]
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun x ↦ (x 0, Fin.tail x)
        left_inv := fun p ↦ by simp
        right_inv := fun x ↦ Fin.cons_self_tail x }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have hw : ∀ (b : Bool) (y : Fin n → Bool),
        bernoulliVecWeight q (e (b, y)) =
          (if b then q else 1 - q) * bernoulliVecWeight q y := by
      intro b y; simp [e, bernoulliVecWeight_def, Fin.prod_univ_succ]
    have hc : ∀ (b : Bool) (y : Fin n → Bool),
        (boolVecCount (e (b, y)) : ℝ) = (if b then 1 else 0) + (boolVecCount y : ℝ) := by
      intro b y
      rw [boolVecCount_def, Fin.sum_univ_succ]
      simp [e, boolVecCount_def]
    simp only [hw, hc, ↓reduceIte, Bool.false_eq_true, zero_add]
    have h1 : (∑ y : Fin n → Bool, q * bernoulliVecWeight q y * (1 + (boolVecCount y : ℝ))) =
        q * (∑ y : Fin n → Bool, bernoulliVecWeight q y) +
          q * (∑ y : Fin n → Bool, bernoulliVecWeight q y * (boolVecCount y : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have h2 : (∑ y : Fin n → Bool, (1 - q) * bernoulliVecWeight q y * (boolVecCount y : ℝ)) =
        (1 - q) * ∑ y : Fin n → Bool, bernoulliVecWeight q y * (boolVecCount y : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [h1, h2, sum_bernoulliVecWeight, ih]
    push_cast; ring

private lemma sum_bernoulliProd_comp_injective {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ℝ) {emb : κ → ι} (hemb : Function.Injective emb)
    (g : (κ → Bool) → ℝ) :
    (∑ x : ι → Bool, (∏ i : ι, if x i then p else 1 - p) * g (x ∘ emb)) =
      ∑ y : κ → Bool, (∏ k : κ, if y k then p else 1 - p) * g y := by
  set n := (Finset.univ.filter (fun i : ι ↦ ∀ k : κ, emb k ≠ i)).card with hn
  clear_value n
  induction n generalizing ι with
  | zero =>
    have hbij : Function.Bijective emb := by
      refine ⟨hemb, fun i ↦ ?_⟩
      by_contra hnot
      have hmem : i ∈ Finset.univ.filter (fun j : ι ↦ ∀ k : κ, emb k ≠ j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k hk ↦ hnot ⟨k, hk⟩⟩
      exact absurd (Finset.card_pos.mpr ⟨i, hmem⟩) (by omega)
    let e := Equiv.ofBijective emb hbij
    let ePi : (ι → Bool) ≃ (κ → Bool) :=
      { toFun := fun x ↦ x ∘ e
        invFun := fun y ↦ y ∘ e.symm
        left_inv := fun x ↦ by funext i; simp
        right_inv := fun y ↦ by funext k; simp }
    rw [← Equiv.sum_comp ePi.symm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcomp : (ePi.symm y) ∘ emb = y := by
      funext k; change y (e.symm (e k)) = y k; simp
    have hprod : (∏ i : ι, if ePi.symm y i then p else 1 - p) =
        ∏ k : κ, if y k then p else 1 - p := by
      rw [← Equiv.prod_comp e]
      exact Finset.prod_congr rfl fun k _ ↦ by change (if y (e.symm (e k)) then p else _) = _; simp
    rw [hcomp, hprod]
  | succ m ih =>
    have hpos : 0 < (Finset.univ.filter (fun i : ι ↦ ∀ k : κ, emb k ≠ i)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨i₀, hi₀⟩
    have hi₀_not : ∀ k : κ, emb k ≠ i₀ := (Finset.mem_filter.mp hi₀).2
    let ι' := { i : ι // i ≠ i₀ }
    let eSplit : (Bool × (ι' → Bool)) ≃ (ι → Bool) :=
      { toFun := fun q i ↦ if h : i = i₀ then q.1 else q.2 ⟨i, h⟩
        invFun := fun x ↦ (x i₀, fun j ↦ x j.1)
        left_inv := fun q ↦ by
          ext
          · simp
          · rename_i j; simp [j.2]
        right_inv := fun x ↦ by funext i; by_cases h : i = i₀ <;> simp [h] }
    rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
    let emb' : κ → ι' := fun k ↦ ⟨emb k, hi₀_not k⟩
    have hemb' : Function.Injective emb' := fun a b h ↦ hemb (congrArg Subtype.val h)
    have hcomp : ∀ (b : Bool) (z : ι' → Bool), (eSplit (b, z)) ∘ emb = z ∘ emb' := by
      intro b z; funext k; simp [eSplit, emb', hi₀_not k]
    have hprod : ∀ (b : Bool) (z : ι' → Bool),
        (∏ i : ι, if eSplit (b, z) i then p else 1 - p) =
          (if b then p else 1 - p) * ∏ j : ι', if z j then p else 1 - p := by
      intro b z
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      · simp [eSplit]
      · symm
        refine Finset.prod_bij (fun (j : ι') _ ↦ j.1) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
        · intro j₁ _ j₂ _ h; exact Subtype.ext h
        · intro i hi; exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
        · intro j _; simp [eSplit, j.2]
    simp_rw [hcomp, hprod]
    have hsum_b : (∑ b : Bool, ∑ z : ι' → Bool,
          ((if b then p else 1 - p) * ∏ j : ι', if z j then p else 1 - p) * g (z ∘ emb')) =
        ∑ z : ι' → Bool, (∏ j : ι', if z j then p else 1 - p) * g (z ∘ emb') := by
      rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [↓reduceIte, Bool.false_eq_true]; ring
    rw [hsum_b]
    apply ih hemb'
    have hcard_eq : (Finset.univ.filter (fun j : ι' ↦ ∀ k : κ, emb' k ≠ j)).card =
        ((Finset.univ.filter (fun i : ι ↦ ∀ k : κ, emb k ≠ i)).erase i₀).card := by
      refine Finset.card_bij (fun (j : ι') _ ↦ j.1) ?_ ?_ ?_
      · intro j hj
        have hjk := (Finset.mem_filter.mp hj).2
        refine Finset.mem_erase.mpr ⟨j.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk ↦ ?_⟩⟩
        exact hjk k (Subtype.ext hk)
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro i hi
        rcases Finset.mem_erase.mp hi with ⟨hne, hfilt⟩
        have hik := (Finset.mem_filter.mp hfilt).2
        exact ⟨⟨i, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun k hk ↦ hik k (congrArg Subtype.val hk)⟩, rfl⟩
    rw [hcard_eq, Finset.card_erase_of_mem hi₀]
    omega

/-- **Prefix Marginal Invariance**: integrating a function of the length-`d` prefix of
`x : Fin N → Bool` against `bernoulliVecWeight q` equals integrating against `bernoulliVecWeight q`
on `Fin d → Bool`. -/
theorem sum_bernoulliVecWeight_prefix {N d : ℕ} (q : ℝ) (hd : d ≤ N)
    (g : (Fin d → Bool) → ℝ) :
    (∑ x : Fin N → Bool, bernoulliVecWeight q x * g (fun j : Fin d ↦ x ⟨j.1, by omega⟩)) =
      ∑ y : Fin d → Bool, bernoulliVecWeight q y * g y := by
  let emb : Fin d → Fin N := fun j ↦ ⟨j.1, by omega⟩
  have hemb : Function.Injective emb :=
    fun a b h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
  simp only [bernoulliVecWeight_def]
  exact sum_bernoulliProd_comp_injective q hemb g

/-- **Suffix Sub-Grid Marginal Invariance**: integrating any function of `subGridFrom η r₀ c₀ hr hc`
against `bernoulliGridWeight p` on `R × C` equals integrating against `bernoulliGridWeight p` on
`(R - r₀) × (C - c₀)`. -/
theorem sum_bernoulliGridWeight_subGridFrom {R C : ℕ} (p : ℝ) (r₀ c₀ : ℕ)
    (hr : r₀ ≤ R) (hc : c₀ ≤ C) (f : (Fin (R - r₀) → Fin (C - c₀) → Bool) → ℝ) :
    (∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * f (subGridFrom η r₀ c₀ hr hc)) =
      ∑ η' : Fin (R - r₀) → Fin (C - c₀) → Bool, bernoulliGridWeight p η' * f η' := by
  let e1 : (Fin R × Fin C → Bool) ≃ (Fin R → Fin C → Bool) := Equiv.curry _ _ _
  let e2 : (Fin (R - r₀) × Fin (C - c₀) → Bool) ≃ (Fin (R - r₀) → Fin (C - c₀) → Bool) :=
    Equiv.curry _ _ _
  let emb : Fin (R - r₀) × Fin (C - c₀) → Fin R × Fin C :=
    fun q ↦ (⟨r₀ + q.1.1, by omega⟩, ⟨c₀ + q.2.1, by omega⟩)
  have hemb : Function.Injective emb := by
    intro a b h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have ha1 := congrArg Fin.val h1
    have ha2 := congrArg Fin.val h2
    exact Prod.ext (Fin.ext (by dsimp [emb] at ha1; omega))
      (Fin.ext (by dsimp [emb] at ha2; omega))
  rw [← Equiv.sum_comp e1, ← Equiv.sum_comp e2]
  have hw1 : ∀ x : Fin R × Fin C → Bool,
      bernoulliGridWeight p (e1 x) = ∏ q : Fin R × Fin C, if x q then p else 1 - p := by
    intro x
    simp only [e1, bernoulliGridWeight_def, bernoulliVecWeight_def, Fintype.prod_prod_type]
    rfl
  have hw2 : ∀ y : Fin (R - r₀) × Fin (C - c₀) → Bool,
      bernoulliGridWeight p (e2 y) =
        ∏ q : Fin (R - r₀) × Fin (C - c₀), if y q then p else 1 - p := by
    intro y
    simp only [e2, bernoulliGridWeight_def, bernoulliVecWeight_def, Fintype.prod_prod_type]
    rfl
  have hsub : ∀ x : Fin R × Fin C → Bool, subGridFrom (e1 x) r₀ c₀ hr hc = e2 (x ∘ emb) := by
    intro x; ext i j; rfl
  simp_rw [hw1, hw2, hsub]
  exact sum_bernoulliProd_comp_injective p hemb (fun y ↦ f (e2 y))

private lemma sum_prod_bool_eq_pow (n : ℕ) (a b : ℝ) :
    (∑ x : Fin n → Bool, ∏ i : Fin n, if x i then a else b) = (b + a) ^ n := by
  induction n with
  | zero => simp
  | succ m ihm =>
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun x ↦ (x 0, Fin.tail x)
        left_inv := fun p ↦ by simp
        right_inv := fun x ↦ Fin.cons_self_tail x }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have hp : ∀ (c : Bool) (y : Fin m → Bool),
        (∏ i : Fin (m + 1), if e (c, y) i then a else b) =
          (if c then a else b) * ∏ j : Fin m, if y j then a else b := by
      intro c y; simp [e, Fin.prod_univ_succ]
    simp_rw [hp, ← Finset.mul_sum, ihm]
    simp only [↓reduceIte, Bool.false_eq_true]; ring

/-- **Bernstein Exponential Upper Tail** for finite Bernoulli vectors: whenever `q ∈ [0, 1]`,
`n * q ≤ μ`, `0 < μ`, and `0 < t`, the `bernoulliVecWeight q` probability that
`μ + t ≤ boolVecCount x` is at most `exp (- t ^ 2 / (8 * μ + 4 * t))`. -/
theorem bernoulliVec_tail_le_exp {n : ℕ} {q μ t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hμ_ge : (n : ℝ) * q ≤ μ) (hμ_pos : 0 < μ) (ht : 0 < t) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ μ + t ≤ (boolVecCount x : ℝ)),
        bernoulliVecWeight q x) ≤
      Real.exp (-(t ^ 2) / (8 * μ + 4 * t)) := by
  set lam : ℝ := t / (4 * μ + 2 * t)
  have hlam_pos : 0 < lam := by positivity
  have hlam_half : lam ≤ 1 / 2 := by
    dsimp [lam]; rw [div_le_iff₀ (by positivity)]; linarith
  have hexp_lam : Real.exp lam - 1 ≤ lam + 2 * lam ^ 2 := by
    have h1 := Real.add_one_le_exp (-lam)
    have hmul : (1 - lam) * Real.exp lam ≤ 1 := by
      calc
        (1 - lam) * Real.exp lam = (-lam + 1) * Real.exp lam := by ring
        _ ≤ Real.exp (-lam) * Real.exp lam :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos lam).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpoly : 1 ≤ (1 - lam) * (1 + lam + 2 * lam ^ 2) := by nlinarith
    nlinarith [Real.exp_pos lam]
  have hmgf : ∑ x : Fin n → Bool, bernoulliVecWeight q x * Real.exp (lam * (boolVecCount x : ℝ)) =
      (1 - q + q * Real.exp lam) ^ n := by
    have hterm : ∀ x : Fin n → Bool,
        bernoulliVecWeight q x * Real.exp (lam * (boolVecCount x : ℝ)) =
          ∏ i : Fin n, if x i then q * Real.exp lam else 1 - q := by
      intro x
      rw [bernoulliVecWeight_def, boolVecCount_def, Nat.cast_sum, Finset.mul_sum, Real.exp_sum,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases x i <;> simp [mul_one]
    simp_rw [hterm]
    exact sum_prod_bool_eq_pow n (q * Real.exp lam) (1 - q)
  have hmgf_le : (1 - q + q * Real.exp lam) ^ n ≤ Real.exp (μ * (lam + 2 * lam ^ 2)) := by
    have hbase_nn : 0 ≤ 1 - q + q * Real.exp lam := by
      have : 0 ≤ 1 - q := by linarith
      positivity
    have h1 : 1 - q + q * Real.exp lam ≤ Real.exp (q * (Real.exp lam - 1)) := by
      have := Real.add_one_le_exp (q * (Real.exp lam - 1)); linarith
    calc
      (1 - q + q * Real.exp lam) ^ n ≤ (Real.exp (q * (Real.exp lam - 1))) ^ n :=
        pow_le_pow_left₀ hbase_nn h1 n
      _ = Real.exp ((n : ℝ) * q * (Real.exp lam - 1)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (μ * (lam + 2 * lam ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ Real.exp lam - 1 := by linarith [Real.add_one_le_exp lam]
        exact (mul_le_mul_of_nonneg_right hμ_ge hnn).trans
          (mul_le_mul_of_nonneg_left hexp_lam hμ_pos.le)
  have hmarkov : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ μ + t ≤ (boolVecCount x : ℝ)),
        bernoulliVecWeight q x) * Real.exp (lam * (μ + t)) ≤
      ∑ x : Fin n → Bool, bernoulliVecWeight q x * Real.exp (lam * (boolVecCount x : ℝ)) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun x ↦
        mul_nonneg (bernoulliVecWeight_nonneg hq0 hq1 x) (Real.exp_pos _).le)
    rw [Finset.mem_filter] at hx
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hlam_pos.le))
      (bernoulliVecWeight_nonneg hq0 hq1 x)
  rw [← le_div_iff₀ (Real.exp_pos _)] at hmarkov
  refine hmarkov.trans ?_
  rw [hmgf]
  calc
    (1 - q + q * Real.exp lam) ^ n / Real.exp (lam * (μ + t))
        ≤ Real.exp (μ * (lam + 2 * lam ^ 2)) / Real.exp (lam * (μ + t)) :=
      div_le_div_of_nonneg_right hmgf_le (Real.exp_pos _).le
    _ = Real.exp (μ * (lam + 2 * lam ^ 2) - lam * (μ + t)) :=
      (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-(t ^ 2) / (8 * μ + 4 * t)) := by
      apply Real.exp_le_exp.mpr
      have hden : 4 * μ + 2 * t ≠ 0 := by positivity
      rw [show 8 * μ + 4 * t = 2 * (4 * μ + 2 * t) by ring]
      dsimp [lam]; field_simp [hden]; nlinarith

/-- **Bernstein Exponential Lower Tail** for finite Bernoulli vectors: whenever `q ∈ [0, 1]`,
`μ ≤ n * q`, `n * q ≤ ν`, `0 < ν`, and `0 < t`, the `bernoulliVecWeight q` probability that
`boolVecCount x ≤ μ - t` is at most `exp (- t ^ 2 / (4 * ν))`. -/
theorem bernoulliVec_lower_tail_le_exp {n : ℕ} {q μ ν t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hμ_le : μ ≤ (n : ℝ) * q) (hν_ge : (n : ℝ) * q ≤ ν) (hν_pos : 0 < ν) (ht : 0 < t) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ (boolVecCount x : ℝ) ≤ μ - t),
        bernoulliVecWeight q x) ≤
      Real.exp (-(t ^ 2) / (4 * ν)) := by
  set lam : ℝ := t / (2 * ν)
  have hlam_pos : 0 < lam := by positivity
  have hexp_neg : Real.exp (-lam) - 1 ≤ -lam + lam ^ 2 := by
    have h1 := Real.add_one_le_exp lam
    have hmul : (1 + lam) * Real.exp (-lam) ≤ 1 := by
      calc
        (1 + lam) * Real.exp (-lam) = (lam + 1) * Real.exp (-lam) := by ring
        _ ≤ Real.exp lam * Real.exp (-lam) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-lam)).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpoly : 1 ≤ (1 + lam) * (1 - lam + lam ^ 2) := by nlinarith [sq_nonneg lam]
    nlinarith [hmul, hpoly]
  have hmgf :
      ∑ x : Fin n → Bool, bernoulliVecWeight q x * Real.exp (-lam * (boolVecCount x : ℝ)) =
        (1 - q + q * Real.exp (-lam)) ^ n := by
    have hterm : ∀ x : Fin n → Bool,
        bernoulliVecWeight q x * Real.exp (-lam * (boolVecCount x : ℝ)) =
          ∏ i : Fin n, if x i then q * Real.exp (-lam) else 1 - q := by
      intro x
      rw [bernoulliVecWeight_def, boolVecCount_def, Nat.cast_sum, Finset.mul_sum, Real.exp_sum,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases x i <;> simp [mul_one]
    simp_rw [hterm]
    exact sum_prod_bool_eq_pow n (q * Real.exp (-lam)) (1 - q)
  have hmgf_le :
      (1 - q + q * Real.exp (-lam)) ^ n ≤
        Real.exp ((n : ℝ) * q * (-lam) + ν * lam ^ 2) := by
    have hbase_nn : 0 ≤ 1 - q + q * Real.exp (-lam) := by
      have : 0 ≤ 1 - q := by linarith
      positivity
    have h1 : 1 - q + q * Real.exp (-lam) ≤ Real.exp (q * (Real.exp (-lam) - 1)) := by
      have := Real.add_one_le_exp (q * (Real.exp (-lam) - 1)); linarith
    calc
      (1 - q + q * Real.exp (-lam)) ^ n ≤ (Real.exp (q * (Real.exp (-lam) - 1))) ^ n :=
        pow_le_pow_left₀ hbase_nn h1 n
      _ = Real.exp ((n : ℝ) * q * (Real.exp (-lam) - 1)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp ((n : ℝ) * q * (-lam) + ν * lam ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hnq_nn : 0 ≤ (n : ℝ) * q := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hexp_neg hnq_nn]
  have hmarkov :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ (boolVecCount x : ℝ) ≤ μ - t),
        bernoulliVecWeight q x) * Real.exp (-lam * ((n : ℝ) * q - t)) ≤
      ∑ x : Fin n → Bool, bernoulliVecWeight q x * Real.exp (-lam * (boolVecCount x : ℝ)) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun x ↦
        mul_nonneg (bernoulliVecWeight_nonneg hq0 hq1 x) (Real.exp_pos _).le)
    rw [Finset.mem_filter] at hx
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (bernoulliVecWeight_nonneg hq0 hq1 x)
    nlinarith [hx.2]
  rw [← le_div_iff₀ (Real.exp_pos _)] at hmarkov
  refine hmarkov.trans ?_
  rw [hmgf]
  calc
    (1 - q + q * Real.exp (-lam)) ^ n / Real.exp (-lam * ((n : ℝ) * q - t))
        ≤ Real.exp ((n : ℝ) * q * (-lam) + ν * lam ^ 2) /
            Real.exp (-lam * ((n : ℝ) * q - t)) :=
      div_le_div_of_nonneg_right hmgf_le (Real.exp_pos _).le
    _ = Real.exp (((n : ℝ) * q * (-lam) + ν * lam ^ 2) - (-lam * ((n : ℝ) * q - t))) :=
      (Real.exp_sub _ _).symm
    _ = Real.exp (-(t ^ 2) / (4 * ν)) := by
      congr 1; dsimp [lam]; field_simp [hν_pos.ne']; ring

end BernoulliWeights

end TauCeti
