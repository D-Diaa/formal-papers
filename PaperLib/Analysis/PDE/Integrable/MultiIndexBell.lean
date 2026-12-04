/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Pi.Interval
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Multi-Index Partial Derivatives and Algebraic Bell Polynomials

This module develops multi-index coordinate derivatives on `CoordinateSpace l` together with the
algebraic calculus of word-indexed and multi-index exponential Bell polynomials, binary Bell
polynomials, and $P$-polynomials over arbitrary commutative unital rings.

## Main declarations

* **Multi-index and word derivatives**: `IntegrablePDE.multiIndexWord`,
  `IntegrablePDE.wordMultiIndex`, `IntegrablePDE.sum_revzip_sublists'_wordMultiIndex`,
  `IntegrablePDE.coordinateDeriv_perm`, `IntegrablePDE.multiPartialDeriv`,
  `IntegrablePDE.multiPartialDeriv_add_eq`, `IntegrablePDE.multiPartialDeriv_add_single`,
  `IntegrablePDE.multiPartialDeriv_single_add`, `IntegrablePDE.ContDiff.multiPartialDeriv_of_le`,
  `IntegrablePDE.ContDiff.multiPartialDeriv`, `IntegrablePDE.multiPartialDeriv_add`,
  `IntegrablePDE.multiPartialDeriv_const_smul`, `IntegrablePDE.multiPartialDeriv_neg`,
  `IntegrablePDE.multiPartialDeriv_zero_fun`, `IntegrablePDE.Filter.EventuallyEq.multiPartialDeriv`,
  `IntegrablePDE.multiPartialDeriv_mul`.
* **Algebraic Bell, binary Bell, and $P$-polynomials**: `IntegrablePDE.wordBellJet`,
  `IntegrablePDE.wordBellJet_congr`, `IntegrablePDE.wordBellJet_scale`,
  `IntegrablePDE.multiBellJet`, `IntegrablePDE.multiBellJet_scale`, `IntegrablePDE.binaryJet`,
  `IntegrablePDE.binaryBellJet`, `IntegrablePDE.pBellJet`, `IntegrablePDE.pBellJet_eq_zero_of_odd`.
* **Exponential formula and algebraic Bell identities**: `IntegrablePDE.coordinateDeriv_exp`,
  `IntegrablePDE.wordBellJet_perm`, `IntegrablePDE.wordBellJet_add`,
  `IntegrablePDE.multiBellJet_add_single`, `IntegrablePDE.multiBellJet_add`,
  `IntegrablePDE.binaryBellJet_add_eq_sum`.
-/

@[expose] public section

noncomputable section

namespace IntegrablePDE

open Filter Set TauCeti
open scoped ContDiff Topology

/-! ### 1. Multi-Index and Word Partial Derivatives on `CoordinateSpace l` -/

section MultiIndexWord

variable {l : ℕ}

/-- Canonical word in `List (Fin l)` associated to a multi-index `n : Fin l → ℕ`. -/
def multiIndexWord (n : Fin l → ℕ) : List (Fin l) :=
  (List.finRange l).flatMap fun i ↦ List.replicate (n i) i

/-- Definitional equation for `IntegrablePDE.multiIndexWord`. -/
theorem multiIndexWord_def (n : Fin l → ℕ) :
    multiIndexWord n = (List.finRange l).flatMap fun i ↦ List.replicate (n i) i := rfl

/-- The canonical word of the zero multi-index is empty. -/
@[simp, grind =]
theorem multiIndexWord_zero : multiIndexWord (0 : Fin l → ℕ) = [] := by simp [multiIndexWord_def]

/-- The length of `multiIndexWord n` equals the total weight `∑ i, n i`. -/
@[simp, grind =]
theorem length_multiIndexWord (n : Fin l → ℕ) : (multiIndexWord n).length = ∑ i, n i := by
  rw [multiIndexWord_def, List.length_flatMap]; simp [Fin.sum_univ_def]

private lemma count_flatMap_replicate_nodup {α : Type*} [DecidableEq α]
    {L : List α} (hL : L.Nodup) (f : α → ℕ) (i : α) :
    (L.flatMap fun j ↦ List.replicate (f j) j).count i = if i ∈ L then f i else 0 := by
  induction L with
  | nil => simp
  | cons j js ih =>
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hL.2]
    by_cases hij : i = j <;> simp [hL.1, hij, Ne.symm]

/-- Each coordinate `i` occurs `n i` times in `multiIndexWord n`. -/
@[simp, grind =]
theorem count_multiIndexWord (n : Fin l → ℕ) (i : Fin l) : (multiIndexWord n).count i = n i := by
  rw [multiIndexWord_def, count_flatMap_replicate_nodup (List.nodup_finRange l)]
  simp [List.mem_finRange]

/-- Multi-index `Fin l → ℕ` counting coordinate occurrences in a word `α : List (Fin l)`. -/
def wordMultiIndex (α : List (Fin l)) : Fin l → ℕ := fun i ↦ α.count i

/-- Definitional equation for `IntegrablePDE.wordMultiIndex`. -/
theorem wordMultiIndex_def (α : List (Fin l)) : wordMultiIndex α = fun i ↦ α.count i := rfl

/-- Evaluation of `wordMultiIndex α` at coordinate `i`. -/
@[grind =]
theorem wordMultiIndex_apply (α : List (Fin l)) (i : Fin l) : wordMultiIndex α i = α.count i := rfl

/-- The multi-index of the empty word is `0`. -/
@[simp, grind =]
theorem wordMultiIndex_nil : wordMultiIndex ([] : List (Fin l)) = 0 := by
  ext i; simp [wordMultiIndex_def]

/-- Prepending `j` to `α` adds the unit multi-index `Pi.single j 1`. -/
@[simp, grind =]
theorem wordMultiIndex_cons (j : Fin l) (α : List (Fin l)) :
    wordMultiIndex (j :: α) = wordMultiIndex α + Pi.single j 1 := by
  ext i; rcases eq_or_ne i j with rfl | hij
  · simp [wordMultiIndex_def, List.count_cons_self]
  · simp [wordMultiIndex_def, List.count_cons_of_ne hij.symm, Pi.single_eq_of_ne hij]

/-- Concatenating words adds their multi-indices. -/
@[simp, grind =]
theorem wordMultiIndex_append (α β : List (Fin l)) :
    wordMultiIndex (α ++ β) = wordMultiIndex α + wordMultiIndex β := by
  ext i; simp [wordMultiIndex_def]

/-- The total weight of `wordMultiIndex α` equals `α.length`. -/
@[simp, grind =]
theorem sum_wordMultiIndex (α : List (Fin l)) : ∑ i, wordMultiIndex α i = α.length := by
  induction α with
  | nil => simp
  | cons j js ih => simp only [wordMultiIndex_cons, Pi.add_apply, Finset.sum_add_distrib, ih]; simp

/-- `wordMultiIndex` is a left inverse to `multiIndexWord`. -/
@[simp, grind =]
theorem wordMultiIndex_multiIndexWord (n : Fin l → ℕ) : wordMultiIndex (multiIndexWord n) = n := by
  ext i; exact count_multiIndexWord n i

/-- `multiIndexWord (wordMultiIndex α)` is a permutation of `α`. -/
theorem multiIndexWord_wordMultiIndex_perm (α : List (Fin l)) :
    (multiIndexWord (wordMultiIndex α)).Perm α := by
  rw [List.perm_iff_count]; intro i; exact count_multiIndexWord (wordMultiIndex α) i

/-- `multiIndexWord (m + n)` is a permutation of `multiIndexWord m ++ multiIndexWord n`. -/
theorem multiIndexWord_add_perm (m n : Fin l → ℕ) :
    (multiIndexWord (m + n)).Perm (multiIndexWord m ++ multiIndexWord n) := by
  rw [List.perm_iff_count]; intro i; simp

/-- `multiIndexWord (Pi.single i 1)` is a permutation of `[i]`. -/
theorem multiIndexWord_single_perm (i : Fin l) : (multiIndexWord (Pi.single i 1)).Perm [i] := by
  rw [List.perm_iff_count]; intro j
  by_cases hij : j = i <;> simp [hij, Pi.single_eq_of_ne, List.count_cons_of_ne, Ne.symm]

private lemma choose_prod_add_single (m γ : Fin l → ℕ) (i : Fin l) :
    (∏ j, (m j).choose (γ j)) +
        (if γ i = 0 then 0 else ∏ j, (m j).choose ((γ - (Pi.single i 1 : Fin l → ℕ)) j)) =
      ∏ j, ((m + (Pi.single i 1 : Fin l → ℕ)) j).choose (γ j) := by
  classical
  have herase : ∀ f : Fin l → ℕ, (∏ j, f j) = f i * ∏ j ∈ Finset.univ.erase i, f j :=
    fun f ↦ (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
  have hrest1 : (∏ j ∈ Finset.univ.erase i, (m j).choose ((γ - (Pi.single i 1 : Fin l → ℕ)) j)) =
      ∏ j ∈ Finset.univ.erase i, (m j).choose (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  have hrest2 : (∏ j ∈ Finset.univ.erase i, ((m + (Pi.single i 1 : Fin l → ℕ)) j).choose (γ j)) =
      ∏ j ∈ Finset.univ.erase i, (m j).choose (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [herase (fun j ↦ (m j).choose (γ j)),
    herase (fun j ↦ ((m + (Pi.single i 1 : Fin l → ℕ)) j).choose (γ j)), hrest2]
  rcases Nat.eq_zero_or_pos (γ i) with h0 | hpos
  · simp [h0]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hneg : ¬ γ i = 0 := hpos.ne'; rw [ite_eq_right_iff.mpr fun h ↦ (hneg h).elim,
      herase (fun j ↦ (m j).choose ((γ - (Pi.single i 1 : Fin l → ℕ)) j)), hrest1,
      show (γ - (Pi.single i 1 : Fin l → ℕ)) i = k by simp [hk], ← add_mul]
    congr 1; simp [hk, Nat.choose_succ_succ, add_comm]

private lemma sub_add_single_eq_add_single_sub {m β : Fin l → ℕ} (i : Fin l) (hβ : β ≤ m) :
    (m - β) + (Pi.single i 1 : Fin l → ℕ) = (m + (Pi.single i 1 : Fin l → ℕ)) - β := by
  ext j; have hj : β j ≤ m j := hβ j; by_cases hij : j = i
  · subst hij; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hij, add_zero]

/-- Reindexing a `sublists'.revzip` sum over complementary subwords by multi-indices and
componentwise binomial coefficients. -/
theorem sum_revzip_sublists'_wordMultiIndex {M : Type*} [AddCommMonoid M]
    (α : List (Fin l)) (Φ : (Fin l → ℕ) → (Fin l → ℕ) → M) :
    (α.sublists'.revzip.map fun p ↦ Φ (wordMultiIndex p.1) (wordMultiIndex p.2)).sum =
      ∑ β ∈ Finset.Iic (wordMultiIndex α),
        (∏ j, (wordMultiIndex α j).choose (β j)) • Φ β (wordMultiIndex α - β) := by
  classical
  induction α generalizing Φ with
  | nil =>
    have hbot : Finset.Iic (0 : Fin l → ℕ) = {0} := Finset.Iic_bot
    have hsub0 : (0 : Fin l → ℕ) - 0 = 0 := by ext i; simp
    rw [List.revzip, List.sublists'_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, wordMultiIndex_nil, hbot, Finset.sum_singleton, hsub0]; simp
  | cons i js ih =>
    set m : Fin l → ℕ := wordMultiIndex js
    rw [List.revzip_sublists'_cons, List.map_append, List.sum_append, List.map_map, List.map_map]
    have h1 : (js.sublists'.revzip.map
        ((fun p ↦ Φ (wordMultiIndex p.1) (wordMultiIndex p.2)) ∘ Prod.map id (i :: ·))).sum =
        ∑ β ∈ Finset.Iic m, (∏ j, (m j).choose (β j)) • Φ β ((m - β) + Pi.single i 1) := by
      simpa [Function.comp_def, wordMultiIndex_cons] using ih (fun β γ ↦ Φ β (γ + Pi.single i 1))
    have h2 : (js.sublists'.revzip.map
        ((fun p ↦ Φ (wordMultiIndex p.1) (wordMultiIndex p.2)) ∘ Prod.map (i :: ·) id)).sum =
        ∑ β ∈ Finset.Iic m, (∏ j, (m j).choose (β j)) • Φ (β + Pi.single i 1) (m - β) := by
      simpa [Function.comp_def, wordMultiIndex_cons] using ih (fun β γ ↦ Φ (β + Pi.single i 1) γ)
    have hs1 : (∑ β ∈ Finset.Iic m, (∏ j, (m j).choose (β j)) • Φ β ((m - β) + Pi.single i 1)) =
        ∑ γ ∈ Finset.Iic (m + Pi.single i 1),
          (∏ j, (m j).choose (γ j)) • Φ γ ((m + Pi.single i 1) - γ) := by
      rw [← Finset.sum_subset (Finset.Iic_subset_Iic.mpr le_self_add)]
      · exact Finset.sum_congr rfl fun β hβ ↦
          by rw [sub_add_single_eq_add_single_sub i (Finset.mem_Iic.mp hβ)]
      · intro γ hγ1 hγ2; rw [Finset.mem_Iic] at hγ1 hγ2
        have hlt : m i < γ i := by
          by_contra! hle; exact hγ2 fun j ↦ by
            by_cases hij : j = i
            · subst hij; exact hle
            · have hj := hγ1 j
              simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at hj; exact hj
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hlt), zero_smul]
    have hs2 : (∑ β ∈ Finset.Iic m, (∏ j, (m j).choose (β j)) • Φ (β + Pi.single i 1) (m - β)) =
        ∑ γ ∈ Finset.Iic (m + Pi.single i 1), (if γ i = 0 then 0 else
            ∏ j, (m j).choose ((γ - (Pi.single i 1 : Fin l → ℕ)) j)) •
            Φ γ ((m + Pi.single i 1) - γ) := by
      rw [show (∑ γ ∈ Finset.Iic (m + Pi.single i 1), (if γ i = 0 then 0 else
            ∏ j, (m j).choose ((γ - (Pi.single i 1 : Fin l → ℕ)) j)) •
            Φ γ ((m + Pi.single i 1) - γ)) =
          ∑ γ ∈ (Finset.Iic (m + Pi.single i 1)).filter (fun γ ↦ γ i ≠ 0),
            (∏ j, (m j).choose ((γ - (Pi.single i 1 : Fin l → ℕ)) j)) •
              Φ γ ((m + Pi.single i 1) - γ) from by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
        by_cases h0 : γ i = 0 <;> simp [h0]]
      refine Finset.sum_bij' (fun β _ ↦ β + Pi.single i 1) (fun γ _ ↦ γ - Pi.single i 1)
        (fun β hβ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_Iic.mpr (add_le_add (Finset.mem_Iic.mp hβ) le_rfl), by simp⟩)
        (fun γ hγ ↦ Finset.mem_Iic.mpr fun j ↦ by
          have hj := Finset.mem_Iic.mp (Finset.mem_filter.mp hγ).1 j
          have hne := (Finset.mem_filter.mp hγ).2
          rcases eq_or_ne j i with rfl | hij
          · simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same] at hj ⊢; omega
          · simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hij, tsub_zero,
              add_zero] at hj ⊢; exact hj)
        (fun β _ ↦ by ext j; by_cases hij : j = i <;> simp [hij])
        (fun γ hγ ↦ by
          have hne : γ i ≠ 0 := (Finset.mem_filter.mp hγ).2; ext j; by_cases hij : j = i
          · subst hij; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
          · simp [Pi.single_eq_of_ne hij])
        (fun β hβ ↦ by
          have hcancel : (β + (Pi.single i 1 : Fin l → ℕ)) - Pi.single i 1 = β := by
            ext j; by_cases hij : j = i <;> simp [hij]
          have hsub : (m + (Pi.single i 1 : Fin l → ℕ)) - (β + Pi.single i 1) = m - β := by
            ext j; have hj : β j ≤ m j := Finset.mem_Iic.mp hβ j; by_cases hij : j = i
            · subst hij; simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]; omega
            · simp [Pi.single_eq_of_ne hij]
          rw [hcancel, hsub])
    rw [h1, h2, hs1, hs2, ← Finset.sum_add_distrib]; simp only [wordMultiIndex_cons]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [← add_smul, choose_prod_add_single m γ i]

end MultiIndexWord

section CoordinateDerivAndMultiPartial

variable {l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Permuting the letters of a word `α` does not change `coordinateDeriv α f` for `C^|α|` `f`. -/
theorem coordinateDeriv_perm {α β : List (Fin l)} {f : CoordinateSpace l → F}
    (hf : ContDiff ℝ α.length f) (h : α.Perm β) : coordinateDeriv α f = coordinateDeriv β f := by
  induction h with
  | nil => rfl
  | cons j h' ih =>
    funext x
    rw [coordinateDeriv_cons, coordinateDeriv_cons, ih (hf.of_le (by exact_mod_cast Nat.le_succ _))]
  | swap j k ks =>
    have hle : (2 : WithTop ℕ∞) + ks.length ≤ (k :: j :: ks).length := by
      simp only [List.length_cons]; exact_mod_cast (by omega : 2 + ks.length ≤ ks.length + 1 + 1)
    have h2 : ContDiff ℝ 2 (coordinateDeriv ks f) := hf.coordinateDeriv_of_le ks hle
    change coordinateDeriv ([k, j] ++ ks) f = coordinateDeriv ([j, k] ++ ks) f
    rw [coordinateDeriv_append, coordinateDeriv_append]
    funext x; exact coordinateDeriv_pair_comm h2 k j x
  | trans h₁₂ h₂₃ ih₁₂ ih₂₃ => exact (ih₁₂ hf).trans (ih₂₃ (h₁₂.length_eq ▸ hf))

/-- Multi-index partial derivative `∂^n f` on `CoordinateSpace l`. -/
def multiPartialDeriv (n : Fin l → ℕ) (f : CoordinateSpace l → F) : CoordinateSpace l → F :=
  coordinateDeriv (multiIndexWord n) f

/-- Definitional equation for `IntegrablePDE.multiPartialDeriv`. -/
theorem multiPartialDeriv_def (n : Fin l → ℕ) (f : CoordinateSpace l → F) :
    multiPartialDeriv n f = coordinateDeriv (multiIndexWord n) f := rfl

/-- The zero multi-index partial derivative is the identity operator. -/
@[simp, grind =]
theorem multiPartialDeriv_zero (f : CoordinateSpace l → F) :
    multiPartialDeriv (0 : Fin l → ℕ) f = f := by simp [multiPartialDeriv_def]

/-- For `C^|α|` `f`, `coordinateDeriv α f = multiPartialDeriv (wordMultiIndex α) f`. -/
theorem coordinateDeriv_eq_multiPartialDeriv {α : List (Fin l)} {f : CoordinateSpace l → F}
    (hf : ContDiff ℝ α.length f) :
    coordinateDeriv α f = multiPartialDeriv (wordMultiIndex α) f :=
  coordinateDeriv_perm hf (multiIndexWord_wordMultiIndex_perm α).symm

/-- Multi-index partial derivatives of a `C^(|m| + |n|)` function compose additively. -/
theorem multiPartialDeriv_add_eq (m n : Fin l → ℕ) {f : CoordinateSpace l → F}
    (hf : ContDiff ℝ (∑ i, (m i + n i)) f) :
    multiPartialDeriv (m + n) f = multiPartialDeriv m (multiPartialDeriv n f) := by
  have hlen : ((multiIndexWord (m + n)).length : WithTop ℕ∞) =
      ∑ i, ((m i : WithTop ℕ∞) + n i) := by
    rw [length_multiIndexWord]; push_cast; simp [Pi.add_apply]
  rw [multiPartialDeriv_def, coordinateDeriv_perm (hlen ▸ hf) (multiIndexWord_add_perm m n),
    coordinateDeriv_append, multiPartialDeriv_def, multiPartialDeriv_def]

/-- Adding a coordinate unit vector `Pi.single i 1` differentiates once more in direction `i`. -/
theorem multiPartialDeriv_add_single (n : Fin l → ℕ) (i : Fin l) {f : CoordinateSpace l → F}
    (hf : ContDiff ℝ (∑ j, n j + 1) f) :
    multiPartialDeriv (n + Pi.single i 1) f = coordinateDeriv [i] (multiPartialDeriv n f) := by
  have hf' : ContDiff ℝ (∑ j, ((Pi.single i 1 : Fin l → ℕ) j + n j)) f := by
    convert hf using 2
    simp only [Finset.sum_add_distrib, ← Nat.cast_sum, Finset.sum_pi_single',
      Finset.mem_univ, ↓reduceIte, Nat.cast_one, add_comm]
  rw [add_comm n (Pi.single i 1), multiPartialDeriv_add_eq (Pi.single i 1) n hf']
  rw [multiPartialDeriv_def]; refine coordinateDeriv_perm ?_ (multiIndexWord_single_perm i)
  have hle : ((multiIndexWord (Pi.single i 1)).length : WithTop ℕ∞) + (multiIndexWord n).length ≤
      ((∑ j, n j : ℕ) : WithTop ℕ∞) + 1 := by
    rw [length_multiIndexWord, length_multiIndexWord, Finset.sum_pi_single']
    simp only [Finset.mem_univ, ↓reduceIte, Nat.cast_one, add_comm, le_rfl]
  exact hf.coordinateDeriv_of_le (multiIndexWord n) hle

/-- Adding a coordinate unit vector on the right differentiates in direction `i` first. -/
theorem multiPartialDeriv_single_add (n : Fin l → ℕ) (i : Fin l) {f : CoordinateSpace l → F}
    (hf : ContDiff ℝ (∑ j, n j + 1) f) :
    multiPartialDeriv (n + Pi.single i 1) f = multiPartialDeriv n (coordinateDeriv [i] f) := by
  have hf' : ContDiff ℝ (∑ j, (n j + (Pi.single i 1 : Fin l → ℕ) j)) f := by
    convert hf using 2
    simp only [Finset.sum_add_distrib, ← Nat.cast_sum, Finset.sum_pi_single',
      Finset.mem_univ, ↓reduceIte, Nat.cast_one]
  rw [multiPartialDeriv_add_eq n (Pi.single i 1) hf', multiPartialDeriv_def]
  congr 1; exact coordinateDeriv_perm (hf.of_le (by simp)) (multiIndexWord_single_perm i)

/-- Multi-index partial derivatives of order `≤ N - m` of a `C^N` function are `C^m`. -/
theorem _root_.ContDiff.multiPartialDeriv_of_le {N m : WithTop ℕ∞} {f : CoordinateSpace l → F}
    (hf : ContDiff ℝ N f) (n : Fin l → ℕ) (hm : m + (∑ i, n i) ≤ N) :
    ContDiff ℝ m (multiPartialDeriv n f) := by
  rw [multiPartialDeriv_def]; exact hf.coordinateDeriv_of_le (multiIndexWord n) (by simpa using hm)

/-- Multi-index partial derivatives of a smooth function are smooth. -/
theorem _root_.ContDiff.multiPartialDeriv {f : CoordinateSpace l → F} (hf : ContDiff ℝ ∞ f)
    (n : Fin l → ℕ) : ContDiff ℝ ∞ (multiPartialDeriv n f) :=
  hf.multiPartialDeriv_of_le n (by simp)

/-- Multi-index partial derivatives are additive on `C^|n|` functions. -/
theorem multiPartialDeriv_add (n : Fin l → ℕ) {f g : CoordinateSpace l → F}
    (hf : ContDiff ℝ (∑ i, n i) f) (hg : ContDiff ℝ (∑ i, n i) g) :
    multiPartialDeriv n (f + g) = multiPartialDeriv n f + multiPartialDeriv n g := by
  have hlen : ((multiIndexWord n).length : WithTop ℕ∞) = ∑ i, (n i : WithTop ℕ∞) := by
    rw [length_multiIndexWord]; push_cast; rfl
  rw [multiPartialDeriv_def]; exact coordinateDeriv_add (multiIndexWord n) (hlen ▸ hf) (hlen ▸ hg)

/-- Scalar multiples commute with `multiPartialDeriv`. -/
@[simp, grind =]
theorem multiPartialDeriv_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (n : Fin l → ℕ) (f : CoordinateSpace l → F) (c : 𝕜) :
    multiPartialDeriv n (c • f) = c • multiPartialDeriv n f :=
  coordinateDeriv_const_smul (multiIndexWord n) f c

/-- Negation commutes with `multiPartialDeriv`. -/
@[simp, grind =]
theorem multiPartialDeriv_neg (n : Fin l → ℕ) (f : CoordinateSpace l → F) :
    multiPartialDeriv n (-f) = -multiPartialDeriv n f := coordinateDeriv_neg (multiIndexWord n) f

/-- Every multi-index partial derivative of the zero function vanishes. -/
@[simp, grind =]
theorem multiPartialDeriv_zero_fun (n : Fin l → ℕ) :
    multiPartialDeriv n (0 : CoordinateSpace l → F) = 0 := coordinateDeriv_zero (multiIndexWord n)

/-- Multi-index partial derivatives at `x` depend only on the germ of the function at `x`. -/
theorem _root_.Filter.EventuallyEq.multiPartialDeriv {f g : CoordinateSpace l → F}
    {x : CoordinateSpace l} (h : f =ᶠ[𝓝 x] g) (n : Fin l → ℕ) :
    multiPartialDeriv n f =ᶠ[𝓝 x] multiPartialDeriv n g := h.coordinateDeriv (multiIndexWord n)

/-- Multidimensional Leibniz rule for `multiPartialDeriv n (f * g)`. -/
theorem multiPartialDeriv_mul (n : Fin l → ℕ) {f g : CoordinateSpace l → ℝ}
    (hf : ContDiff ℝ (∑ i, n i) f) (hg : ContDiff ℝ (∑ i, n i) g) (x : CoordinateSpace l) :
    multiPartialDeriv n (f * g) x = ∑ β ∈ Finset.Iic n, ((∏ j, (n j).choose (β j) : ℕ) : ℝ) *
        multiPartialDeriv β f x * multiPartialDeriv (n - β) g x := by
  have hlen0 : ((multiIndexWord n).length : WithTop ℕ∞) = ∑ i, (n i : WithTop ℕ∞) := by
    rw [length_multiIndexWord]; push_cast; rfl
  have hle : ∀ q : List (Fin l), q.length ≤ (multiIndexWord n).length →
      (q.length : WithTop ℕ∞) ≤ ∑ i, (n i : WithTop ℕ∞) := fun q hq ↦ by
    rw [← hlen0]; exact_mod_cast hq
  rw [multiPartialDeriv_def]
  have hbil := (ContinuousLinearMap.mul ℝ ℝ).coordinateDeriv_of_bilinear
    (α := multiIndexWord n) (hlen0 ▸ hf) (hlen0 ▸ hg) x
  change coordinateDeriv (multiIndexWord n) (fun y ↦ ContinuousLinearMap.mul ℝ ℝ (f y) (g y)) x = _
  rw [hbil]; simp only [ContinuousLinearMap.mul_apply']
  have hmap : ((multiIndexWord n).sublists'.revzip.map fun p ↦
      coordinateDeriv p.1 f x * coordinateDeriv p.2 g x) =
      ((multiIndexWord n).sublists'.revzip.map fun p ↦ multiPartialDeriv (wordMultiIndex p.1) f x *
          multiPartialDeriv (wordMultiIndex p.2) g x) := by
    refine List.map_congr_left fun p hp ↦ ?_; rcases p with ⟨l₁, l₂⟩
    have hlen := (List.revzip_sublists' (multiIndexWord n) l₁ l₂ hp).length_eq
    rw [List.length_append] at hlen
    rw [coordinateDeriv_eq_multiPartialDeriv (α := l₁) (hf.of_le (hle _ (by omega))),
      coordinateDeriv_eq_multiPartialDeriv (α := l₂) (hg.of_le (hle _ (by omega)))]
  rw [hmap]
  trans ∑ β ∈ Finset.Iic (wordMultiIndex (multiIndexWord n)),
      (∏ j, (wordMultiIndex (multiIndexWord n) j).choose (β j)) •
        (multiPartialDeriv β f x * multiPartialDeriv (wordMultiIndex (multiIndexWord n) - β) g x)
  · exact sum_revzip_sublists'_wordMultiIndex (multiIndexWord n)
      (fun β γ ↦ multiPartialDeriv β f x * multiPartialDeriv γ g x)
  · simp only [wordMultiIndex_multiIndexWord, nsmul_eq_mul, mul_assoc]

end CoordinateDerivAndMultiPartial

/-! ### 2. Algebraic Multidimensional Bell, Binary Bell, and `P`-Polynomials -/

section AlgebraicBell

variable {l : ℕ}

private lemma list_attach_map {α β : Type*} (L : List α) (f : α → β) :
    (L.attach.map fun ⟨x, _⟩ ↦ f x) = L.map f := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, ih]

private lemma sum_map_const_mul {α R : Type*} [NonUnitalNonAssocSemiring R] (L : List α)
    (r : R) (f : α → R) : (L.map fun x ↦ r * f x).sum = r * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih, mul_add]

/-- Word-indexed exponential Bell polynomial `Y_α(y)` over a commutative ring `R`. -/
def wordBellJet {R : Type*} [CommRing R] (α : List (Fin l)) (y : List (Fin l) → R) : R :=
  match α with
  | [] => 1
  | j :: js =>
    (js.sublists'.revzip.attach.map fun ⟨p, _⟩ ↦ y (j :: p.1) * wordBellJet p.2 y).sum
termination_by α.length
decreasing_by
  have h := (List.revzip_sublists' js _ _ ‹_›).length_eq
  rw [List.length_append] at h; change p.2.length < (j :: js).length
  simp only [List.length_cons]; omega

/-- Base case `wordBellJet [] y = 1`. -/
@[simp, grind =]
theorem wordBellJet_nil {R : Type*} [CommRing R] (y : List (Fin l) → R) :
    wordBellJet [] y = 1 := by rw [wordBellJet]

/-- Recursive step for `wordBellJet (j :: js) y`. -/
theorem wordBellJet_cons {R : Type*} [CommRing R] (j : Fin l) (js : List (Fin l))
    (y : List (Fin l) → R) :
    wordBellJet (j :: js) y =
      (js.sublists'.revzip.map fun p ↦ y (j :: p.1) * wordBellJet p.2 y).sum := by
  rw [wordBellJet, list_attach_map js.sublists'.revzip (fun p ↦ y (j :: p.1) * wordBellJet p.2 y)]

/-- Congruence of `wordBellJet α y₁` and `wordBellJet α y₂` when `y₁` and `y₂` agree up to
length `α.length`. -/
theorem wordBellJet_congr {R : Type*} [CommRing R] {α : List (Fin l)}
    {y₁ y₂ : List (Fin l) → R} (h : ∀ γ, γ.length ≤ α.length → y₁ γ = y₂ γ) :
    wordBellJet α y₁ = wordBellJet α y₂ := by
  suffices ∀ n (α : List (Fin l)), α.length ≤ n →
      (∀ γ, γ.length ≤ α.length → y₁ γ = y₂ γ) → wordBellJet α y₁ = wordBellJet α y₂ from
    this α.length α le_rfl h
  intro n; induction n with
  | zero =>
    intro α hα _; obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hα); simp
  | succ n ih =>
    intro α hα h; rcases α with _ | ⟨j, js⟩
    · simp
    · rw [wordBellJet_cons, wordBellJet_cons]; congr 1; refine List.map_congr_left fun p hp ↦ ?_
      rcases p with ⟨l₁, l₂⟩
      have hp_len := (List.revzip_sublists' js l₁ l₂ hp).length_eq
      rw [List.length_append] at hp_len; rw [h (j :: l₁) (by simp; omega),
        ih l₂ (by simp at hα; omega) fun γ hγ ↦ h γ (by simp; omega)]

private lemma map_wordBellJet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (α : List (Fin l)) (y : List (Fin l) → R) :
    f (wordBellJet α y) = wordBellJet α (fun γ ↦ f (y γ)) := by
  suffices ∀ n (α : List (Fin l)), α.length ≤ n →
      f (wordBellJet α y) = wordBellJet α (fun γ ↦ f (y γ)) from this α.length α le_rfl
  intro n; induction n with
  | zero =>
    intro α hα; obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hα); simp
  | succ n ih =>
    intro α hα; rcases α with _ | ⟨j, js⟩
    · simp
    · rw [wordBellJet_cons, wordBellJet_cons, map_list_sum, List.map_map]; congr 1
      refine List.map_congr_left fun p hp ↦ ?_; rcases p with ⟨l₁, l₂⟩
      have hp_len := (List.revzip_sublists' js l₁ l₂ hp).length_eq
      rw [List.length_append] at hp_len
      rw [Function.comp_apply, map_mul, ih l₂ (by simp at hα; omega)]

/-- Homogeneity of `wordBellJet`: scaling `y β` by `c ^ β.length` scales `wordBellJet α y` by
`c ^ α.length`. -/
theorem wordBellJet_scale {R : Type*} [CommRing R] (c : R) (α : List (Fin l))
    (y : List (Fin l) → R) :
    wordBellJet α (fun β ↦ c ^ β.length * y β) = c ^ α.length * wordBellJet α y := by
  suffices ∀ n (α : List (Fin l)), α.length ≤ n →
      wordBellJet α (fun β ↦ c ^ β.length * y β) = c ^ α.length * wordBellJet α y from
    this α.length α le_rfl
  intro n; induction n with
  | zero =>
    intro α hα; obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hα); simp
  | succ n ih =>
    intro α hα; rcases α with _ | ⟨j, js⟩
    · simp
    · rw [wordBellJet_cons, wordBellJet_cons]
      have hmap : (js.sublists'.revzip.map fun p ↦ (c ^ (j :: p.1).length * y (j :: p.1)) *
            wordBellJet p.2 (fun β ↦ c ^ β.length * y β)) = js.sublists'.revzip.map fun p ↦
            c ^ (j :: js).length * (y (j :: p.1) * wordBellJet p.2 y) := by
        refine List.map_congr_left fun p hp ↦ ?_; rcases p with ⟨l₁, l₂⟩
        have hp_len := (List.revzip_sublists' js l₁ l₂ hp).length_eq
        rw [List.length_append] at hp_len; rw [ih l₂ (by simp at hα; omega),
          show (j :: js).length = (j :: l₁).length + l₂.length by simp; omega, pow_add]; ring
      rw [hmap, sum_map_const_mul]

private lemma wordBellJet_eq_zero_of_odd {R : Type*} [CommRing R] {α : List (Fin l)}
    {y : List (Fin l) → R} (hy : ∀ γ, Odd γ.length → y γ = 0) (hα : Odd α.length) :
    wordBellJet α y = 0 := by
  suffices ∀ n (α : List (Fin l)), α.length ≤ n → Odd α.length → wordBellJet α y = 0 from
    this α.length α le_rfl hα
  intro n; induction n with
  | zero =>
    intro α hα hodd; obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hα)
    simp at hodd
  | succ n ih =>
    intro α hα hodd; rcases α with _ | ⟨j, js⟩
    · simp at hodd
    · rw [wordBellJet_cons]; refine List.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨⟨l₁, l₂⟩, hp, rfl⟩ := List.mem_map.mp hx
      have hp_len := (List.revzip_sublists' js l₁ l₂ hp).length_eq
      rw [List.length_append] at hp_len
      by_cases hp1 : Odd (j :: l₁).length
      · simp [hy (j :: l₁) hp1]
      · rw [Nat.not_odd_iff_even] at hp1
        have hp2 : Odd l₂.length := by
          rw [List.length_cons] at hodd hp1; obtain ⟨m, hm⟩ := hodd; obtain ⟨r, hr⟩ := hp1
          exact ⟨m - r, by omega⟩
        simp [ih l₂ (by simp at hα; omega) hp2]

/-- Multidimensional exponential Bell polynomial `Y_n(y)` over a commutative ring `R`. -/
def multiBellJet {R : Type*} [CommRing R] (n : Fin l → ℕ) (y : (Fin l → ℕ) → R) : R :=
  wordBellJet (multiIndexWord n) (fun α ↦ y (wordMultiIndex α))

/-- Definitional equation for `IntegrablePDE.multiBellJet`. -/
theorem multiBellJet_def {R : Type*} [CommRing R] (n : Fin l → ℕ) (y : (Fin l → ℕ) → R) :
    multiBellJet n y = wordBellJet (multiIndexWord n) (fun α ↦ y (wordMultiIndex α)) := rfl

/-- Base case `multiBellJet 0 y = 1`. -/
@[simp, grind =]
theorem multiBellJet_zero {R : Type*} [CommRing R] (y : (Fin l → ℕ) → R) :
    multiBellJet (0 : Fin l → ℕ) y = 1 := by simp [multiBellJet_def]

/-- Homogeneity of `multiBellJet` with respect to total weight `∑ i, β i`. -/
theorem multiBellJet_scale {R : Type*} [CommRing R] (c : R) (n : Fin l → ℕ)
    (y : (Fin l → ℕ) → R) :
    multiBellJet n (fun β ↦ c ^ (∑ i, β i) * y β) = c ^ (∑ i, n i) * multiBellJet n y := by
  rw [multiBellJet_def, multiBellJet_def,
    show (fun α : List (Fin l) ↦ c ^ (∑ i, wordMultiIndex α i) * y (wordMultiIndex α)) =
      fun α : List (Fin l) ↦ c ^ α.length * y (wordMultiIndex α) from by
        ext α; rw [sum_wordMultiIndex], wordBellJet_scale, length_multiIndexWord]

/-- Parity-selected jet sequence taking `v β` when `∑ i, β i` is odd and `w β` when even. -/
def binaryJet {R : Type*} (v w : (Fin l → ℕ) → R) (β : Fin l → ℕ) : R :=
  if Odd (∑ i, β i) then v β else w β

/-- Definitional equation for `IntegrablePDE.binaryJet`. -/
theorem binaryJet_def {R : Type*} (v w : (Fin l → ℕ) → R) (β : Fin l → ℕ) :
    binaryJet v w β = if Odd (∑ i, β i) then v β else w β := rfl

/-- Evaluation of `binaryJet v w β` at an odd-weight multi-index. -/
theorem binaryJet_of_odd {R : Type*} (v w : (Fin l → ℕ) → R) {β : Fin l → ℕ}
    (h : Odd (∑ i, β i)) : binaryJet v w β = v β := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

/-- Evaluation of `binaryJet v w β` at an even-weight multi-index. -/
theorem binaryJet_of_even {R : Type*} (v w : (Fin l → ℕ) → R) {β : Fin l → ℕ}
    (h : Even (∑ i, β i)) : binaryJet v w β = w β :=
  ite_eq_right_iff.mpr fun ho ↦ (Nat.not_odd_iff_even.mpr h ho).elim

/-- Multidimensional binary Bell polynomial `𝒴_n(v, w)` over a commutative ring `R`. -/
def binaryBellJet {R : Type*} [CommRing R] (n : Fin l → ℕ) (v w : (Fin l → ℕ) → R) : R :=
  multiBellJet n (binaryJet v w)

/-- Definitional equation for `IntegrablePDE.binaryBellJet`. -/
theorem binaryBellJet_def {R : Type*} [CommRing R] (n : Fin l → ℕ) (v w : (Fin l → ℕ) → R) :
    binaryBellJet n v w = multiBellJet n (binaryJet v w) := rfl

/-- Base case `binaryBellJet 0 v w = 1`. -/
@[simp, grind =]
theorem binaryBellJet_zero {R : Type*} [CommRing R] (v w : (Fin l → ℕ) → R) :
    binaryBellJet (0 : Fin l → ℕ) v w = 1 := by simp [binaryBellJet_def]

/-- Multidimensional $P$-polynomial `P_n(q) = 𝒴_n(0, q)` over a commutative ring `R`. -/
def pBellJet {R : Type*} [CommRing R] (n : Fin l → ℕ) (q : (Fin l → ℕ) → R) : R :=
  binaryBellJet n 0 q

/-- Definitional equation for `IntegrablePDE.pBellJet`. -/
theorem pBellJet_def {R : Type*} [CommRing R] (n : Fin l → ℕ) (q : (Fin l → ℕ) → R) :
    pBellJet n q = binaryBellJet n 0 q := rfl

/-- Base case `pBellJet 0 q = 1`. -/
@[simp, grind =]
theorem pBellJet_zero {R : Type*} [CommRing R] (q : (Fin l → ℕ) → R) :
    pBellJet (0 : Fin l → ℕ) q = 1 := by simp [pBellJet_def]

/-- Every odd-weight $P$-polynomial `P_n(q)` vanishes over any commutative ring `R`. -/
theorem pBellJet_eq_zero_of_odd {R : Type*} [CommRing R] {n : Fin l → ℕ}
    (hn : Odd (∑ i, n i)) (q : (Fin l → ℕ) → R) : pBellJet n q = 0 := by
  rw [pBellJet_def, binaryBellJet_def, multiBellJet_def]
  refine wordBellJet_eq_zero_of_odd (fun γ hγ ↦ ?_) (by simpa using hn)
  rw [← sum_wordMultiIndex γ] at hγ; simp [binaryJet_of_odd _ _ hγ]

end AlgebraicBell

/-! ### 3. Exponential Faà di Bruno Formula and Algebraic Bell Identities -/

section AnalyticAndAlgebraicIdentities

variable {l : ℕ}

/-- Exponential Faà di Bruno formula: `∂^α (e^y)(x) = e^{y(x)} Y_α(y)(x)` along any word `α`. -/
theorem coordinateDeriv_exp (α : List (Fin l)) {y : CoordinateSpace l → ℝ}
    (hy : ContDiff ℝ α.length y) (x : CoordinateSpace l) :
    coordinateDeriv α (fun z ↦ Real.exp (y z)) x =
      Real.exp (y x) * wordBellJet α (fun β ↦ coordinateDeriv β y x) := by
  induction hlen : α.length using Nat.strong_induction_on generalizing α x with
  | _ k ih =>
    rcases α with _ | ⟨j, js⟩
    · simp
    · rcases js with _ | ⟨k', ks⟩
      · have hd := (hy.differentiable one_ne_zero x).hasFDerivAt.exp
        rw [coordinateDeriv_cons, coordinateDeriv_nil, hd.fderiv, smul_apply, smul_eq_mul,
          wordBellJet_cons]
        simp [List.revzip, coordinateDeriv_cons]
      · have hexp_cd : ContDiff ℝ (j :: k' :: ks).length (fun z ↦ Real.exp (y z)) :=
          Real.contDiff_exp.comp hy
        have hcomm1 : coordinateDeriv (j :: k' :: ks) (fun z ↦ Real.exp (y z)) x =
            coordinateDeriv [k'] (coordinateDeriv (j :: ks) (fun z ↦ Real.exp (y z))) x := by
          rw [congrFun (coordinateDeriv_perm hexp_cd (List.Perm.swap k' j ks)) x,
            ← List.singleton_append, ← coordinateDeriv_append]
        have hfun : coordinateDeriv (j :: ks) (fun z ↦ Real.exp (y z)) =
            fun z ↦ (ks.sublists'.revzip.map fun p ↦ coordinateDeriv (j :: p.1) y z *
                coordinateDeriv p.2 (fun w ↦ Real.exp (y w)) z).sum := by
          ext z; rw [ih (j :: ks).length (by rw [← hlen]; simp) (j :: ks)
            (hy.of_le (by exact_mod_cast Nat.le_succ _)) z rfl,
            wordBellJet_cons, ← List.sum_map_mul_left]
          congr 1; refine List.map_congr_left fun p hp ↦ ?_; rcases p with ⟨l₁, l₂⟩
          have hp_len := (List.revzip_sublists' ks l₁ l₂ hp).length_eq
          rw [List.length_append] at hp_len; rw [ih l₂.length (by rw [← hlen]; simp; omega) l₂
            (hy.of_le (by exact_mod_cast (show l₂.length ≤ (j :: k' :: ks).length by simp; omega)))
            z rfl]; ring
        have hle_sub : ∀ l₁ l₂, (l₁, l₂) ∈ ks.sublists'.revzip →
            ((1 : WithTop ℕ∞) + (j :: l₁).length ≤ (j :: k' :: ks).length) ∧
              ((1 : WithTop ℕ∞) + l₂.length ≤ (j :: k' :: ks).length) ∧
              l₂.length ≤ ks.length := fun l₁ l₂ hp ↦ by
          have hp_len := (List.revzip_sublists' ks l₁ l₂ hp).length_eq
          rw [List.length_append] at hp_len
          have h1 : (1 : ℕ) + (j :: l₁).length ≤ (j :: k' :: ks).length := by simp; omega
          have h2 : (1 : ℕ) + l₂.length ≤ (j :: k' :: ks).length := by simp; omega
          exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by omega⟩
        have hterm_cd : ∀ p ∈ ks.sublists'.revzip, ContDiff ℝ ([k'] : List (Fin l)).length
            (fun z ↦ coordinateDeriv (j :: p.1) y z *
              coordinateDeriv p.2 (fun w ↦ Real.exp (y w)) z) := fun p hp ↦ by
          rcases p with ⟨l₁, l₂⟩
          exact (hy.coordinateDeriv_of_le (j :: l₁) (hle_sub l₁ l₂ hp).1).mul
            (hexp_cd.coordinateDeriv_of_le l₂ (hle_sub l₁ l₂ hp).2.1)
        rw [hcomm1, hfun, coordinateDeriv_list_sum [k'] hterm_cd x, wordBellJet_cons,
          List.revzip_sublists'_cons, List.map_append, List.sum_append, List.map_map, List.map_map]
        have hmap_term : (ks.sublists'.revzip.map fun p ↦
            coordinateDeriv [k'] (fun z ↦ coordinateDeriv (j :: p.1) y z *
              coordinateDeriv p.2 (fun w ↦ Real.exp (y w)) z) x) = (ks.sublists'.revzip.map fun p ↦
              Real.exp (y x) * (coordinateDeriv (j :: k' :: p.1) y x *
                wordBellJet p.2 (fun β ↦ coordinateDeriv β y x)) +
              Real.exp (y x) * (coordinateDeriv (j :: p.1) y x *
                wordBellJet (k' :: p.2) (fun β ↦ coordinateDeriv β y x))) := by
          refine List.map_congr_left fun p hp ↦ ?_; rcases p with ⟨l₁, l₂⟩
          have hp_len := (List.revzip_sublists' ks l₁ l₂ hp).length_eq
          rw [List.length_append] at hp_len
          have hbil := (ContinuousLinearMap.mul ℝ ℝ).coordinateDeriv_of_bilinear
            (α := [k']) (hy.coordinateDeriv_of_le (j :: l₁) (hle_sub l₁ l₂ hp).1)
            (hexp_cd.coordinateDeriv_of_le l₂ (hle_sub l₁ l₂ hp).2.1) x
          change coordinateDeriv [k'] (fun z ↦ ContinuousLinearMap.mul ℝ ℝ
            (coordinateDeriv (j :: l₁) y z) (coordinateDeriv l₂ (fun w ↦ Real.exp (y w)) z)) x = _
          rw [hbil, show ([k'] : List (Fin l)).sublists'.revzip = [([], [k']), ([k'], [])] from
            by simp [List.revzip]]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            coordinateDeriv_nil, ContinuousLinearMap.mul_apply']
          have hcomm_y : coordinateDeriv [k'] (coordinateDeriv (j :: l₁) y) x =
              coordinateDeriv (j :: k' :: l₁) y x := by
            have hy_cd : ContDiff ℝ (k' :: j :: l₁).length y := hy.of_le
              (by simp only [List.length_cons]
                  exact_mod_cast (by omega : l₁.length + 2 ≤ ks.length + 2))
            rw [← List.singleton_append, ← coordinateDeriv_append]
            exact congrFun (coordinateDeriv_perm hy_cd (List.Perm.swap j k' l₁)) x
          have hk_p2 : coordinateDeriv [k'] (coordinateDeriv l₂ (fun w ↦ Real.exp (y w))) x =
              coordinateDeriv (k' :: l₂) (fun w ↦ Real.exp (y w)) x :=
            congrFun (coordinateDeriv_append [k'] l₂ (fun w ↦ Real.exp (y w))).symm x
          rw [hcomm_y, hk_p2, ih l₂.length (by rw [← hlen]; simp; omega) l₂
              (hy.of_le (by exact_mod_cast
                (show l₂.length ≤ (j :: k' :: ks).length by simp; omega)))
              x rfl, ih (k' :: l₂).length (by rw [← hlen]; simp; omega) (k' :: l₂)
              (hy.of_le (by exact_mod_cast
                (show (k' :: l₂).length ≤ (j :: k' :: ks).length by simp; omega)))
              x rfl]; ring
        rw [hmap_term, List.sum_map_add, sum_map_const_mul ks.sublists'.revzip (Real.exp (y x)),
          sum_map_const_mul ks.sublists'.revzip (Real.exp (y x)), ← mul_add, add_comm]; rfl

private lemma coordinateDeriv_pi_prod (g : Fin l → ℝ → ℝ) (α : List (Fin l))
    (hg : ∀ i, ContDiff ℝ α.length (g i)) (z : CoordinateSpace l) :
    coordinateDeriv α (fun w ↦ ∏ i : Fin l, g i (w i)) z =
      ∏ i : Fin l, iteratedDeriv (α.count i) (g i) (z i) := by
  induction α generalizing z with
  | nil => simp
  | cons j js ih =>
    have hfun : coordinateDeriv js (fun w ↦ ∏ i : Fin l, g i (w i)) =
        fun w ↦ ∏ i : Fin l, iteratedDeriv (js.count i) (g i) (w i) :=
      funext (ih fun i ↦ (hg i).of_le (by exact_mod_cast Nat.le_succ js.length))
    have hd : ∀ i : Fin l, DifferentiableAt ℝ (iteratedDeriv (js.count i) (g i)) (z i) :=
      fun i ↦ ((hg i).differentiable_iteratedDeriv (js.count i)
        (by exact_mod_cast Nat.lt_succ_of_le List.count_le_length) (z i))
    have hfd : HasFDerivAt (fun w : CoordinateSpace l ↦
        ∏ i : Fin l, iteratedDeriv (js.count i) (g i) (w i))
        (∑ i : Fin l, (∏ k ∈ Finset.univ.erase i, iteratedDeriv (js.count k) (g k) (z k)) •
          ((deriv (iteratedDeriv (js.count i) (g i)) (z i)) •
            (EuclideanSpace.proj (𝕜 := ℝ) i))) z := by
      refine (HasFDerivAt.finsetProd fun i _ ↦
        (hd i).hasFDerivAt.comp z (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).congr_fderiv ?_
      ext v; simp [mul_comm]
    rw [coordinateDeriv_cons, hfun, hfd.fderiv]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hproj : ∀ i : Fin l, (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ)) =
          if i = j then 1 else 0 := fun i ↦ by simp [EuclideanSpace.single]
    simp only [hproj, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq' Finset.univ j _,
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ j)).elim]
    rw [← iteratedDeriv_succ]; rw [← Finset.mul_prod_erase Finset.univ
      (fun i ↦ iteratedDeriv ((j :: js).count i) (g i) (z i)) (Finset.mem_univ j), mul_comm]
    congr 1; · simp
    · exact Finset.prod_congr rfl fun k hk ↦
        by rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hk).symm]

private def taylorPolyReal (l N : ℕ) (c : (Fin l → ℕ) → ℝ) (z : CoordinateSpace l) : ℝ :=
  ∑ m : Fin l → Fin (N + 1),
    (c (fun i ↦ (m i).1) / ∏ i, (((m i).1).factorial : ℝ)) * ∏ i, (z i) ^ (m i).1

private lemma contDiff_taylorPolyReal (l N : ℕ) (c : (Fin l → ℕ) → ℝ) :
    ContDiff ℝ ∞ (taylorPolyReal l N c) := by
  unfold taylorPolyReal
  exact ContDiff.sum fun m _ ↦ (contDiff_const (n := ∞)).mul
    (contDiff_prod fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ∞)).pow (m i).1)

private lemma coordinateDeriv_taylorPolyReal (l N : ℕ) (c : (Fin l → ℕ) → ℝ)
    {γ : List (Fin l)} (hγ : γ.length ≤ N) :
    coordinateDeriv γ (taylorPolyReal l N c) 0 = c (wordMultiIndex γ) := by
  have hterm_cd : ∀ m ∈ (Finset.univ : Finset (Fin l → Fin (N + 1))),
      ContDiff ℝ γ.length (fun z : CoordinateSpace l ↦
        (c (fun i ↦ (m i).1) / ∏ i, (((m i).1).factorial : ℝ)) * ∏ i, (z i) ^ (m i).1) :=
    fun m _ ↦ (contDiff_const (n := γ.length)).mul
      (contDiff_prod fun i _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := γ.length)).pow (m i).1)
  unfold taylorPolyReal
  rw [← Finset.sum_fn, coordinateDeriv_sum γ hterm_cd, Finset.sum_apply]
  set m₀ : Fin l → Fin (N + 1) :=
    fun i ↦ ⟨γ.count i, Nat.lt_succ_of_le (List.count_le_length.trans hγ)⟩
  have hsingle : ∀ m : Fin l → Fin (N + 1), coordinateDeriv γ (fun z : CoordinateSpace l ↦
        (c (fun i ↦ (m i).1) / ∏ i, (((m i).1).factorial : ℝ)) * ∏ i, (z i) ^ (m i).1) 0 =
      if m = m₀ then c (wordMultiIndex γ) else 0 := by
    intro m
    have hsmul := coordinateDeriv_const_smul γ
      (fun z : CoordinateSpace l ↦ ∏ i : Fin l, (z i) ^ (m i).1)
      (c (fun i ↦ (m i).1) / ∏ i, (((m i).1).factorial : ℝ))
    change coordinateDeriv γ ((c (fun i ↦ (m i).1) / ∏ i, (((m i).1).factorial : ℝ)) •
      (fun z : CoordinateSpace l ↦ ∏ i, (z i) ^ (m i).1)) 0 = _
    rw [hsmul, Pi.smul_apply, smul_eq_mul, coordinateDeriv_pi_prod (fun i (t : ℝ) ↦ t ^ (m i).1) γ
        (fun i ↦ (contDiff_id (n := γ.length)).pow (m i).1) 0]
    simp only [PiLp.zero_apply, iteratedDeriv_fun_pow_zero]
    by_cases hm : m = m₀
    · subst hm; dsimp only [m₀]
      have hne0 : (∏ i : Fin l, (((γ.count i).factorial : ℕ) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp [hne0]; rfl
    · obtain ⟨i, hi⟩ : ∃ i : Fin l, γ.count i ≠ (m i).1 := by
        by_contra! hall; exact hm (funext fun i ↦ Fin.ext (hall i).symm)
      have hzero : (∏ j : Fin l,
          if γ.count j = (m j).1 then (((m j).1.factorial : ℕ) : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [hm, hzero]
  simp_rw [hsingle]; simp

private def univWordJet (l N k : ℕ) (a : Fin k) (α : List (Fin l)) :
    MvPolynomial (Fin k × (Fin l → Fin (N + 1))) ℤ := if h : α.length ≤ N then
    MvPolynomial.X (a, fun i ↦ ⟨α.count i, Nat.lt_succ_of_le (List.count_le_length.trans h)⟩)
  else 0

private lemma mvPolynomial_eq_zero_of_eval_real {σ : Type*} (P : MvPolynomial σ ℤ)
    (h : ∀ φ : σ → ℝ, MvPolynomial.eval₂ (Int.castRingHom ℝ) φ P = 0) : P = 0 := by
  have hmap : MvPolynomial.map (Int.castRingHom ℝ) P = 0 :=
    MvPolynomial.funext fun φ ↦ by simpa [MvPolynomial.eval_map] using h φ
  exact MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by simpa using hmap)

private def taylorRealFun (l N k : ℕ) (φ : Fin k × (Fin l → Fin (N + 1)) → ℝ) (a : Fin k) :
    CoordinateSpace l → ℝ :=
  taylorPolyReal l N (fun m ↦ if hm : ∀ i, m i < N + 1 then φ (a, fun i ↦ ⟨m i, hm i⟩) else 0)

private lemma eval_taylor_wordBell {l N k : ℕ} (φ : Fin k × (Fin l → Fin (N + 1)) → ℝ)
    (a : Fin k) {δ : List (Fin l)} (hδ : δ.length ≤ N) :
    MvPolynomial.eval₂Hom (Int.castRingHom ℝ) φ (wordBellJet δ (univWordJet l N k a)) =
      wordBellJet δ (fun γ ↦ coordinateDeriv γ (taylorRealFun l N k φ a) 0) := by
  rw [map_wordBellJet]; refine wordBellJet_congr fun γ hγ ↦ ?_
  have hle : γ.length ≤ N := hγ.trans hδ
  rw [taylorRealFun, coordinateDeriv_taylorPolyReal l N _ hle]
  have hm : ∀ i, wordMultiIndex γ i < N + 1 := fun i ↦
    Nat.lt_succ_of_le (List.count_le_length.trans hle)
  change MvPolynomial.eval₂ (Int.castRingHom ℝ) φ (univWordJet l N k a γ) = _
  dsimp only [univWordJet]; rw [dite_eq_left_of_eq_true (eq_true hle), MvPolynomial.eval₂_X,
    dite_eq_left_of_eq_true (eq_true hm)]
  rfl

private lemma eval₂_u_wordBell {R : Type*} [CommRing R] {l N k : ℕ}
    (u : Fin k → List (Fin l) → R) (hu : ∀ a {γ η : List (Fin l)}, γ.Perm η → u a γ = u a η)
    (a : Fin k) {δ : List (Fin l)} (hδ : δ.length ≤ N) :
    MvPolynomial.eval₂Hom (Int.castRingHom R)
        (fun p : Fin k × (Fin l → Fin (N + 1)) ↦ u p.1 (multiIndexWord fun i ↦ (p.2 i).1))
        (wordBellJet δ (univWordJet l N k a)) = wordBellJet δ (u a) := by
  rw [map_wordBellJet]; refine wordBellJet_congr fun γ hγ ↦ ?_
  have hle : γ.length ≤ N := hγ.trans hδ
  change MvPolynomial.eval₂ (Int.castRingHom R) _ (univWordJet l N k a γ) = _
  dsimp only [univWordJet]; rw [dite_eq_left_of_eq_true (eq_true hle), MvPolynomial.eval₂_X]
  exact hu a (multiIndexWord_wordMultiIndex_perm γ)

/-- Permutation invariance of `wordBellJet α u` whenever `u` is permutation-invariant. -/
theorem wordBellJet_perm {R : Type*} [CommRing R] {α β : List (Fin l)}
    {u : List (Fin l) → R} (hu : ∀ {γ η : List (Fin l)}, γ.Perm η → u γ = u η)
    (h : α.Perm β) : wordBellJet α u = wordBellJet β u := by
  set N := α.length; have hβ : β.length ≤ N := h.length_eq.symm.le
  set P : MvPolynomial (Fin 1 × (Fin l → Fin (N + 1))) ℤ :=
    wordBellJet α (univWordJet l N 1 0) - wordBellJet β (univWordJet l N 1 0)
  have hP0 : P = 0 := by
    refine mvPolynomial_eq_zero_of_eval_real P fun φ ↦ ?_
    change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) φ P = 0
    rw [map_sub, eval_taylor_wordBell φ 0 le_rfl, eval_taylor_wordBell φ 0 hβ]
    set f := taylorRealFun l N 1 φ 0; have hf : ContDiff ℝ ∞ f := contDiff_taylorPolyReal l N _
    have hexp_cd : ContDiff ℝ α.length (fun z ↦ Real.exp (f z)) :=
      ((Real.contDiff_exp (n := ∞)).comp hf).of_le (by simp)
    have hexp := congrFun (coordinateDeriv_perm hexp_cd h) 0
    rw [coordinateDeriv_exp α (hf.of_le (by simp)) 0,
      coordinateDeriv_exp β (hf.of_le (by simp)) 0] at hexp
    exact sub_eq_zero.mpr (mul_left_cancel₀ (Real.exp_ne_zero (f 0)) hexp)
  set ψ : Fin 1 × (Fin l → Fin (N + 1)) → R := fun p ↦ u (multiIndexWord fun i ↦ (p.2 i).1)
  have hevR := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ψ) hP0
  rw [map_sub, map_zero, sub_eq_zero, eval₂_u_wordBell (fun _ ↦ u) (fun _ ↦ hu) 0 le_rfl,
    eval₂_u_wordBell (fun _ ↦ u) (fun _ ↦ hu) 0 hβ] at hevR
  exact hevR

/-- Convolution addition formula for `wordBellJet α (y₁ + y₂)` on permutation-invariant jets. -/
theorem wordBellJet_add {R : Type*} [CommRing R] (α : List (Fin l))
    {y₁ y₂ : List (Fin l) → R}
    (hy₁ : ∀ {γ η : List (Fin l)}, γ.Perm η → y₁ γ = y₁ η)
    (hy₂ : ∀ {γ η : List (Fin l)}, γ.Perm η → y₂ γ = y₂ η) :
    wordBellJet α (y₁ + y₂) =
      (α.sublists'.revzip.map fun p ↦ wordBellJet p.1 y₁ * wordBellJet p.2 y₂).sum := by
  set N := α.length; set U₁ := univWordJet l N 2 0; set U₂ := univWordJet l N 2 1
  set P : MvPolynomial (Fin 2 × (Fin l → Fin (N + 1))) ℤ := wordBellJet α (U₁ + U₂) -
      (α.sublists'.revzip.map fun p ↦ wordBellJet p.1 U₁ * wordBellJet p.2 U₂).sum
  have hP0 : P = 0 := by
    refine mvPolynomial_eq_zero_of_eval_real P fun φ ↦ ?_
    set hom := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) φ; change hom P = 0; rw [map_sub]
    set f₁ := taylorRealFun l N 2 φ 0; set f₂ := taylorRealFun l N 2 φ 1
    have hf₁ : ContDiff ℝ ∞ f₁ := contDiff_taylorPolyReal l N _
    have hf₂ : ContDiff ℝ ∞ f₂ := contDiff_taylorPolyReal l N _
    have hlhs : hom (wordBellJet α (U₁ + U₂)) =
        wordBellJet α (fun γ ↦ coordinateDeriv γ (f₁ + f₂) 0) := by
      rw [map_wordBellJet hom]; refine wordBellJet_congr fun γ hγ ↦ ?_
      change hom (U₁ γ + U₂ γ) = _
      have hm₀ : ∀ i, wordMultiIndex γ i < N + 1 := fun i ↦
        Nat.lt_succ_of_le (List.count_le_length.trans hγ)
      rw [coordinateDeriv_add γ (hf₁.of_le (by simp)) (hf₂.of_le (by simp)), Pi.add_apply]
      dsimp only [f₁, f₂, taylorRealFun, U₁, U₂, univWordJet]
      rw [coordinateDeriv_taylorPolyReal l N _ hγ, coordinateDeriv_taylorPolyReal l N _ hγ,
        dite_eq_left_of_eq_true (eq_true hγ), dite_eq_left_of_eq_true (eq_true hγ), map_add,
        MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
        dite_eq_left_of_eq_true (eq_true hm₀), dite_eq_left_of_eq_true (eq_true hm₀)]; rfl
    have hrhs : hom ((α.sublists'.revzip.map fun p ↦ wordBellJet p.1 U₁ * wordBellJet p.2 U₂).sum) =
        (α.sublists'.revzip.map fun p ↦ wordBellJet p.1 (fun γ ↦ coordinateDeriv γ f₁ 0) *
            wordBellJet p.2 (fun γ ↦ coordinateDeriv γ f₂ 0)).sum := by
      rw [map_list_sum, List.map_map]; congr 1
      refine List.map_congr_left fun p hp ↦ ?_; rcases p with ⟨l₁, l₂⟩
      have hp_len := (List.revzip_sublists' α l₁ l₂ hp).length_eq
      rw [List.length_append] at hp_len; change hom (wordBellJet l₁ U₁ * wordBellJet l₂ U₂) = _
      rw [map_mul, eval_taylor_wordBell φ 0 (by omega), eval_taylor_wordBell φ 1 (by omega)]
    rw [hlhs, hrhs]
    have hexp_add : coordinateDeriv α (fun z ↦ Real.exp ((f₁ + f₂) z)) 0 =
        Real.exp (f₁ 0 + f₂ 0) * wordBellJet α (fun γ ↦ coordinateDeriv γ (f₁ + f₂) 0) :=
      coordinateDeriv_exp α ((hf₁.add hf₂).of_le (by simp)) 0
    have hexp_mul : coordinateDeriv α (fun z ↦ Real.exp ((f₁ + f₂) z)) 0 =
        Real.exp (f₁ 0 + f₂ 0) * (α.sublists'.revzip.map fun p ↦
          wordBellJet p.1 (fun γ ↦ coordinateDeriv γ f₁ 0) *
            wordBellJet p.2 (fun γ ↦ coordinateDeriv γ f₂ 0)).sum := by
      have hexp1 : ContDiff ℝ α.length (fun z ↦ Real.exp (f₁ z)) :=
        ((Real.contDiff_exp (n := ∞)).comp hf₁).of_le (by simp)
      have hexp2 : ContDiff ℝ α.length (fun z ↦ Real.exp (f₂ z)) :=
        ((Real.contDiff_exp (n := ∞)).comp hf₂).of_le (by simp)
      have hbil := (ContinuousLinearMap.mul ℝ ℝ).coordinateDeriv_of_bilinear hexp1 hexp2 0
      rw [show (fun z ↦ Real.exp ((f₁ + f₂) z)) =
          fun z ↦ ContinuousLinearMap.mul ℝ ℝ (Real.exp (f₁ z)) (Real.exp (f₂ z)) from by
            ext z; exact Real.exp_add (f₁ z) (f₂ z), hbil]
      change (α.sublists'.revzip.map fun p ↦ coordinateDeriv p.1 (fun z ↦ Real.exp (f₁ z)) 0 *
            coordinateDeriv p.2 (fun z ↦ Real.exp (f₂ z)) 0).sum = _
      rw [← sum_map_const_mul α.sublists'.revzip (Real.exp (f₁ 0 + f₂ 0))]
      congr 1; refine List.map_congr_left fun p hp ↦ ?_; rcases p with ⟨l₁, l₂⟩
      rw [coordinateDeriv_exp l₁ (hf₁.of_le (by simp)) 0,
        coordinateDeriv_exp l₂ (hf₂.of_le (by simp)) 0, Real.exp_add]; ring
    exact sub_eq_zero.mpr (mul_left_cancel₀ (Real.exp_ne_zero _) (hexp_add.symm.trans hexp_mul))
  set u : Fin 2 → List (Fin l) → R := ![y₁, y₂]
  have hu : ∀ a {γ η : List (Fin l)}, γ.Perm η → u a γ = u a η := by
    intro a γ η h; fin_cases a
    · exact hy₁ h
    · exact hy₂ h
  set ψ : Fin 2 × (Fin l → Fin (N + 1)) → R := fun p ↦ u p.1 (multiIndexWord fun i ↦ (p.2 i).1)
  have hevR := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ψ) hP0
  rw [map_sub, map_zero, sub_eq_zero] at hevR
  have hlhsR : MvPolynomial.eval₂Hom (Int.castRingHom R) ψ (wordBellJet α (U₁ + U₂)) =
      wordBellJet α (y₁ + y₂) := by
    rw [map_wordBellJet]; refine wordBellJet_congr fun γ hγ ↦ ?_
    change MvPolynomial.eval₂Hom (Int.castRingHom R) ψ (U₁ γ + U₂ γ) = y₁ γ + y₂ γ
    dsimp only [U₁, U₂, univWordJet]
    rw [dite_eq_left_of_eq_true (eq_true hγ), dite_eq_left_of_eq_true (eq_true hγ), map_add,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    change u 0 (multiIndexWord (wordMultiIndex γ)) + u 1 (multiIndexWord (wordMultiIndex γ)) =
      y₁ γ + y₂ γ
    rw [hu 0 (multiIndexWord_wordMultiIndex_perm γ), hu 1 (multiIndexWord_wordMultiIndex_perm γ)];
      rfl
  have hrhsR : MvPolynomial.eval₂Hom (Int.castRingHom R) ψ
      ((α.sublists'.revzip.map fun p ↦ wordBellJet p.1 U₁ * wordBellJet p.2 U₂).sum) =
      (α.sublists'.revzip.map fun p ↦ wordBellJet p.1 y₁ * wordBellJet p.2 y₂).sum := by
    rw [map_list_sum, List.map_map]; congr 1
    refine List.map_congr_left fun p hp ↦ ?_; rcases p with ⟨l₁, l₂⟩
    have hp_len := (List.revzip_sublists' α l₁ l₂ hp).length_eq; rw [List.length_append] at hp_len
    change MvPolynomial.eval₂Hom (Int.castRingHom R) ψ (wordBellJet l₁ U₁ * wordBellJet l₂ U₂) = _
    rw [map_mul, eval₂_u_wordBell u hu 0 (by omega), eval₂_u_wordBell u hu 1 (by omega)]; rfl
  rw [hlhsR, hrhsR] at hevR; exact hevR

/-- Recursive step for multidimensional exponential Bell polynomials `Y_{n + e_i}(y)`. -/
theorem multiBellJet_add_single {R : Type*} [CommRing R] (n : Fin l → ℕ) (i : Fin l)
    (y : (Fin l → ℕ) → R) :
    multiBellJet (n + Pi.single i 1) y = ∑ β ∈ Finset.Iic n, ((∏ j, (n j).choose (β j) : ℕ) : R) *
        y (β + Pi.single i 1) * multiBellJet (n - β) y := by
  have hu : ∀ {γ η : List (Fin l)}, γ.Perm η → y (wordMultiIndex γ) = y (wordMultiIndex η) := by
    intro γ η h; have h' : wordMultiIndex γ = wordMultiIndex η := funext (List.perm_iff_count.mp h)
    rw [h']
  have hperm : (multiIndexWord (n + Pi.single i 1)).Perm (i :: multiIndexWord n) := by
    rw [List.perm_iff_count]; intro j
    by_cases hij : j = i <;> simp [hij, Pi.single_eq_of_ne, List.count_cons_of_ne, Ne.symm]
  rw [multiBellJet_def, wordBellJet_perm hu hperm, wordBellJet_cons]
  have hmap : ((multiIndexWord n).sublists'.revzip.map fun p ↦
      y (wordMultiIndex (i :: p.1)) * wordBellJet p.2 (fun α ↦ y (wordMultiIndex α))) =
      ((multiIndexWord n).sublists'.revzip.map fun p ↦
        y (wordMultiIndex p.1 + Pi.single i 1) * multiBellJet (wordMultiIndex p.2) y) := by
    refine List.map_congr_left fun p _ ↦ ?_
    rw [wordMultiIndex_cons, multiBellJet_def]; congr 1
    exact wordBellJet_perm hu (multiIndexWord_wordMultiIndex_perm p.2).symm
  rw [hmap]
  trans ∑ β ∈ Finset.Iic (wordMultiIndex (multiIndexWord n)),
      (∏ j, (wordMultiIndex (multiIndexWord n) j).choose (β j)) •
        (y (β + Pi.single i 1) * multiBellJet (wordMultiIndex (multiIndexWord n) - β) y)
  · exact sum_revzip_sublists'_wordMultiIndex (multiIndexWord n)
      (fun β γ ↦ y (β + Pi.single i 1) * multiBellJet γ y)
  · simp only [wordMultiIndex_multiIndexWord, nsmul_eq_mul, mul_assoc]

/-- Convolution addition identity for multidimensional exponential Bell polynomials
`Y_n(y₁ + y₂)`. -/
theorem multiBellJet_add {R : Type*} [CommRing R] (n : Fin l → ℕ)
    (y₁ y₂ : (Fin l → ℕ) → R) :
    multiBellJet n (y₁ + y₂) = ∑ β ∈ Finset.Iic n, ((∏ j, (n j).choose (β j) : ℕ) : R) *
        multiBellJet β y₁ * multiBellJet (n - β) y₂ := by
  have hu₁ : ∀ {γ η : List (Fin l)}, γ.Perm η → y₁ (wordMultiIndex γ) = y₁ (wordMultiIndex η) := by
    intro γ η h; have h' : wordMultiIndex γ = wordMultiIndex η := funext (List.perm_iff_count.mp h)
    rw [h']
  have hu₂ : ∀ {γ η : List (Fin l)}, γ.Perm η → y₂ (wordMultiIndex γ) = y₂ (wordMultiIndex η) := by
    intro γ η h; have h' : wordMultiIndex γ = wordMultiIndex η := funext (List.perm_iff_count.mp h)
    rw [h']
  rw [multiBellJet_def, show (fun α : List (Fin l) ↦ (y₁ + y₂) (wordMultiIndex α)) =
      (fun α ↦ y₁ (wordMultiIndex α)) + (fun α ↦ y₂ (wordMultiIndex α)) from rfl,
    wordBellJet_add (multiIndexWord n) hu₁ hu₂]
  have hmap : ((multiIndexWord n).sublists'.revzip.map fun p ↦
      wordBellJet p.1 (fun α ↦ y₁ (wordMultiIndex α)) *
        wordBellJet p.2 (fun α ↦ y₂ (wordMultiIndex α))) =
      ((multiIndexWord n).sublists'.revzip.map fun p ↦
        multiBellJet (wordMultiIndex p.1) y₁ * multiBellJet (wordMultiIndex p.2) y₂) := by
    refine List.map_congr_left fun p _ ↦ ?_
    rw [multiBellJet_def, multiBellJet_def,
      wordBellJet_perm hu₁ (multiIndexWord_wordMultiIndex_perm p.1).symm,
      wordBellJet_perm hu₂ (multiIndexWord_wordMultiIndex_perm p.2).symm]
  rw [hmap]
  trans ∑ β ∈ Finset.Iic (wordMultiIndex (multiIndexWord n)),
      (∏ j, (wordMultiIndex (multiIndexWord n) j).choose (β j)) •
        (multiBellJet β y₁ * multiBellJet (wordMultiIndex (multiIndexWord n) - β) y₂)
  · exact sum_revzip_sublists'_wordMultiIndex (multiIndexWord n)
      (fun β γ ↦ multiBellJet β y₁ * multiBellJet γ y₂)
  · simp only [wordMultiIndex_multiIndexWord, nsmul_eq_mul, mul_assoc]

/-- Decomposition of `𝒴_n(v, v + q)` into a binomial convolution of `P`-polynomials and
exponential Bell polynomials over any commutative ring `R`. -/
theorem binaryBellJet_add_eq_sum {R : Type*} [CommRing R] (n : Fin l → ℕ)
    (v q : (Fin l → ℕ) → R) :
    binaryBellJet n v (v + q) = ∑ β ∈ Finset.Iic n, ((∏ j, (n j).choose (β j) : ℕ) : R) *
        pBellJet β q * multiBellJet (n - β) v := by
  have hsplit : binaryJet v (v + q) = binaryJet (0 : (Fin l → ℕ) → R) q + v := by
    ext β; by_cases hodd : Odd (∑ i, β i)
    · simp [binaryJet_of_odd _ _ hodd]
    · simp [binaryJet_of_even _ _ (Nat.not_odd_iff_even.mp hodd), add_comm]
  rw [binaryBellJet_def, hsplit, multiBellJet_add]; rfl


end AnalyticAndAlgebraicIdentities

end IntegrablePDE
