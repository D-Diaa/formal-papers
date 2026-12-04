/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathRes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized Simplex and Bar Basis Complexes

This module constructs the normalized simplex chain complex `SimplexN k q` and the normalized bar
chain complex `NormBar k G` in the `BasisComplex` framework of `GlWreathPow`/`GlWreathRes`:

1. **Normalized Simplex Complex (`SimplexN`, `simplexContraction`, `simplexMap`)**:
   Basis `SimplexBasis q m := {f : Fin (m + 1) → Fin (q + 1) // StrictMono f}` (empty for `m > q`,
   singleton `{simplexTop q}` at `m = q`), cone homotopy `simplexContraction k q` strictly
   commuting with every monotone map `α : Fin (q + 1) →o Fin (q' + 1)` satisfying `α 0 = 0` (in
   particular every degeneracy `degenHom`), and simplicial face/degeneracy identities.
2. **Normalized Bar Complex (`NormBar`, `normBarContraction`, `normBarEvalSimplex`)**:
   Basis `NonDegTuple G m := {x : Fin (m + 1) → G // ∀ i : Fin m, x i.castSucc ≠ x i.succ}`,
   left `G`-action `normBarMulLeftHom`, cone homotopy, and evaluation chain maps
   `normBarEvalSimplex k x : BasisHom (SimplexN k q) (NormBar k G)`.

## References

* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Math. Studies **50**,
  Princeton Univ. Press, 1962, Ch. VII.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Simplicial Identities and Normalized Simplex Complex `SimplexN k q` -/

section SimplexComplex

variable {k : Type} [CommRing k]

private lemma succAbove_comp_succAbove_of_lt {m : ℕ} (i : Fin (m + 3)) (j : Fin (m + 2))
    (h : j.val < i.val) :
    i.succAbove ∘ j.succAbove =
      j.castSucc.succAbove ∘ (i.pred (fun h0 ↦ by simp [h0] at h)).succAbove := by
  funext t
  apply Fin.ext
  have hi0 : i ≠ 0 := fun h0 ↦ by simp [h0] at h
  change (i.succAbove (j.succAbove t)).val =
    (j.castSucc.succAbove ((i.pred hi0).succAbove t)).val
  simp only [Fin.succAbove]
  split_ifs <;> simp_all [Fin.lt_def] <;> omega

/-- Standard simplicial cancellation `∑_i ∑_j (-1)^(i+j) F(x ∘ δ_i ∘ δ_j) = 0`. -/
theorem simplicial_sum_cancel {α M : Type} [AddCommGroup M] (m : ℕ)
    (x : Fin (m + 3) → α) (F : (Fin (m + 1) → α) → M) :
    ∑ i : Fin (m + 3), ∑ j : Fin (m + 2),
      ((-1 : ℤ) ^ (i.val + j.val)) • F (x ∘ i.succAbove ∘ j.succAbove) = 0 := by
  have hsplit : ∑ i : Fin (m + 3), ∑ j : Fin (m + 2),
        ((-1 : ℤ) ^ (i.val + j.val)) • F (x ∘ i.succAbove ∘ j.succAbove) =
      (∑ i : Fin (m + 3), ∑ j : Fin (m + 2),
        if j.val < i.val then
          ((-1 : ℤ) ^ (i.val + j.val)) • F (x ∘ i.succAbove ∘ j.succAbove) else 0) +
      (∑ i : Fin (m + 3), ∑ j : Fin (m + 2),
        if i.val ≤ j.val then
          ((-1 : ℤ) ^ (i.val + j.val)) • F (x ∘ i.succAbove ∘ j.succAbove) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j.val < i.val
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_lt h]
  rw [hsplit, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Finset.sum_filter, ← Finset.sum_filter, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun p hp ↦ (p.2.castSucc, p.1.pred (fun h0 ↦ by
      have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
      simp [h0] at hlt)))
    ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Fin.val_castSucc, Fin.val_pred]
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hj : p₁.2 = p₂.2 := Fin.castSucc_injective _ h1
    have hi : p₁.1 = p₂.1 := Fin.ext (by
      have hv := congrArg Fin.val h2
      have hlt₁ : p₁.2.val < p₁.1.val := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : p₂.2.val < p₂.1.val := (Finset.mem_filter.mp hp₂).2
      simp only [Fin.val_pred] at hv; omega)
    exact Prod.ext hi hj
  · intro q hq
    have hle : q.1.val ≤ q.2.val := (Finset.mem_filter.mp hq).2
    have hq1_lt : q.1.val < m + 2 := lt_of_le_of_lt hle q.2.isLt
    refine ⟨(q.2.succ, ⟨q.1.val, hq1_lt⟩), ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp; omega⟩
    · ext <;> simp
  · intro p hp
    have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
    have hp1 : p.1 ≠ 0 := fun h0 ↦ by simp [h0] at hlt
    have hcomp : x ∘ p.1.succAbove ∘ p.2.succAbove =
        x ∘ p.2.castSucc.succAbove ∘ (p.1.pred hp1).succAbove := by
      rw [succAbove_comp_succAbove_of_lt p.1 p.2 hlt]
    rw [hcomp, ← neg_zsmul]
    congr 1
    have hexp : p.1.val + p.2.val = (p.2.castSucc.val + (p.1.pred hp1).val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_pred]; omega
    rw [hexp, pow_succ, mul_neg_one]

/-- Strictly monotone `m`-simplices in `Fin (q + 1)`. -/
abbrev SimplexBasis (q m : ℕ) : Type := {f : Fin (m + 1) → Fin (q + 1) // StrictMono f}

/-- Canonical top simplex `id : Fin (q + 1) → Fin (q + 1)`. -/
@[expose] def simplexTop (q : ℕ) : SimplexBasis q q := ⟨id, strictMono_id⟩

@[simp]
theorem simplexTop_val (q : ℕ) : (simplexTop q).1 = id := rfl

/-- No strictly monotone `m`-simplices exist in `Fin (q + 1)` when `q < m`. -/
theorem simplexBasis_isEmpty_of_gt {q m : ℕ} (h : q < m) : IsEmpty (SimplexBasis q m) := by
  refine ⟨fun f ↦ ?_⟩
  have hcard : Fintype.card (Fin (m + 1)) ≤ Fintype.card (Fin (q + 1)) :=
    Fintype.card_le_of_injective f.1 f.2.injective
  simp only [Fintype.card_fin] at hcard; omega

/-- Every strictly monotone `Fin (q + 1) → Fin (q + 1)` equals `simplexTop q`. -/
theorem simplexBasis_eq_top {q : ℕ} (f : SimplexBasis q q) : f = simplexTop q := by
  apply Subtype.ext; funext i
  have hge : ∀ j : Fin (q + 1), j.val ≤ (f.1 j).val := fun j ↦ by
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : (f.1 j.castSucc).val < (f.1 j.succ).val := f.2 j.castSucc_lt_succ
      have ih' : j.val ≤ (f.1 j.castSucc).val := ih
      change j.val + 1 ≤ (f.1 j.succ).val; omega
  have hle : ∀ j : Fin (q + 1), (f.1 j).val ≤ j.val := fun j ↦ by
    induction j using Fin.reverseInduction with
    | last => exact Nat.le_of_lt_succ (f.1 (Fin.last q)).isLt
    | cast j ih =>
      have hlt : (f.1 j.castSucc).val < (f.1 j.succ).val := f.2 j.castSucc_lt_succ
      change (f.1 j.castSucc).val ≤ j.val
      have ih' : (f.1 j.succ).val ≤ j.val + 1 := ih; omega
  exact Fin.ext (le_antisymm (hle i) (hge i))

variable (k) in
/-- Differential on the normalized simplex complex `SimplexN k q`. -/
@[expose] def simplexDiff (q m : ℕ) (f : SimplexBasis q (m + 1)) : SimplexBasis q m →₀ k :=
  ∑ j : Fin (m + 2),
    ((-1 : ℤ) ^ j.val) •
      Finsupp.single (⟨f.1 ∘ j.succAbove,
        f.2.comp (Fin.succAboveOrderEmb j).strictMono⟩ : SimplexBasis q m) (1 : k)

variable (k) in
/-- Differential on `SimplexN k q` squares to zero. -/
theorem simplexN_diff_diff (q m : ℕ) (f : SimplexBasis q (m + 2)) :
    (simplexDiff k q (m + 1) f).sum (fun y c ↦ c • simplexDiff k q m y) = 0 := by
  rw [← Finsupp.linearCombination_apply]
  unfold simplexDiff
  rw [map_sum]
  simp_rw [map_zsmul, Finsupp.linearCombination_single, one_smul, Finset.smul_sum, smul_smul,
    ← pow_add]
  classical
  have hrew : ∀ (i : Fin (m + 3)) (j : Fin (m + 2)),
      Finsupp.single (⟨(f.1 ∘ i.succAbove) ∘ j.succAbove,
          (f.2.comp (Fin.succAboveOrderEmb i).strictMono).comp
            (Fin.succAboveOrderEmb j).strictMono⟩ : SimplexBasis q m) (1 : k) =
      if h : StrictMono (f.1 ∘ i.succAbove ∘ j.succAbove) then
        Finsupp.single (⟨f.1 ∘ i.succAbove ∘ j.succAbove, h⟩ : SimplexBasis q m) (1 : k)
      else 0 := fun i j ↦ by
    have hsm : StrictMono (f.1 ∘ i.succAbove ∘ j.succAbove) :=
      (f.2.comp (Fin.succAboveOrderEmb i).strictMono).comp (Fin.succAboveOrderEmb j).strictMono
    rw [dite_eq_left hsm]; rfl
  simp_rw [hrew]
  exact simplicial_sum_cancel m f.1 fun g ↦
    if h : StrictMono g then Finsupp.single (⟨g, h⟩ : SimplexBasis q m) (1 : k) else 0

variable (k) in
/-- Normalized simplex chain complex `SimplexN k q`. -/
abbrev SimplexN (q : ℕ) : BasisComplex k where
  B m := SimplexBasis q m
  diff m f := simplexDiff k q m f
  diff_diff m f := simplexN_diff_diff k q m f

theorem strictMono_cons_zero {q m : ℕ} {f : SimplexBasis q m} (h0 : f.1 0 ≠ 0) :
    StrictMono (Fin.cons (0 : Fin (q + 1)) f.1) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ b =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hpos : (0 : Fin (q + 1)) < f.1 0 := Fin.pos_of_ne_zero h0
      exact lt_of_lt_of_le hpos (f.2.monotone (Fin.zero_le b))
  | succ a =>
    cases b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b =>
      simp only [Fin.cons_succ]
      exact f.2 (Fin.succ_lt_succ_iff.mp hab)

variable (k) in
/-- Cone contracting homotopy on `SimplexN k q` sending `f` to `[0, f 0, …, f m]` when `f 0 ≠ 0`
and `0` when `f 0 = 0`. -/
@[expose] def simplexContraction (q : ℕ) : BasisContraction (SimplexN k q) where
  aug _ := 1
  unit := ⟨fun _ ↦ 0, fun a b hab ↦ by
    rw [Fin.eq_zero a, Fin.eq_zero b] at hab; exact absurd hab (lt_irrefl _)⟩
  aug_unit := rfl
  aug_diff f := by
    simp_rw [← smul_eq_mul]
    rw [← Finsupp.linearCombination_apply]
    change (Finsupp.linearCombination k (fun _ : SimplexBasis q 0 ↦ (1 : k)))
      (simplexDiff k q 0 f) = 0
    unfold simplexDiff
    rw [map_sum, Fin.sum_univ_two]
    simp [Finsupp.linearCombination_single]
  homotopy m f :=
    if h0 : f.1 0 = 0 then 0
    else Finsupp.single ⟨Fin.cons 0 f.1, strictMono_cons_zero h0⟩ (1 : k)
  contract_zero f := by
    by_cases h0 : f.1 0 = 0
    · rw [dite_eq_left h0, map_zero]
      have hf : f = ⟨fun _ ↦ 0, fun a b hab ↦ by
          rw [Fin.eq_zero a, Fin.eq_zero b] at hab; exact absurd hab (lt_irrefl _)⟩ := by
        apply Subtype.ext; funext i; rw [Fin.eq_zero i, h0]
      rw [hf, sub_self]
    · rw [dite_eq_right h0, BasisComplex.diffLin_single, one_smul]
      change simplexDiff k q 0 ⟨Fin.cons 0 f.1, strictMono_cons_zero h0⟩ =
        Finsupp.single f (1 : k) -
          Finsupp.single (⟨fun _ ↦ 0, fun a b hab ↦ by
            rw [Fin.eq_zero a, Fin.eq_zero b] at hab; exact absurd hab (lt_irrefl _)⟩ :
              SimplexBasis q 0) (1 : k)
      unfold simplexDiff
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
        ← sub_eq_add_neg]
      refine congrArg₂ (· - ·) ?_ ?_
      · rfl
      · congr 1; apply Subtype.ext; funext i; rw [Fin.eq_zero i]; rfl
  contract_succ m f := by
    by_cases h0 : f.1 0 = 0
    · rw [dite_eq_left h0, map_zero, zero_add]
      change (Finsupp.linearCombination k fun y : SimplexBasis q m ↦
          if hy : y.1 0 = 0 then 0
          else Finsupp.single (⟨Fin.cons 0 y.1, strictMono_cons_zero hy⟩ :
            SimplexBasis q (m + 1)) (1 : k))
        (simplexDiff k q m f) = Finsupp.single f (1 : k)
      unfold simplexDiff
      rw [map_sum, Fin.sum_univ_succ]
      have hrest : ∑ j : Fin (m + 1),
          (Finsupp.linearCombination k fun y : SimplexBasis q m ↦
            if hy : y.1 0 = 0 then 0
            else Finsupp.single (⟨Fin.cons 0 y.1, strictMono_cons_zero hy⟩ :
              SimplexBasis q (m + 1)) (1 : k))
          (((-1 : ℤ) ^ j.succ.val) •
            Finsupp.single
              (⟨f.1 ∘ j.succ.succAbove, f.2.comp (Fin.succAboveOrderEmb j.succ).strictMono⟩ :
                SimplexBasis q m) (1 : k)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_zsmul, Finsupp.linearCombination_single, one_smul, dite_eq_left]
        · rw [smul_zero]
        · simp [h0]
      rw [hrest, add_zero, map_zsmul, Finsupp.linearCombination_single, one_smul]
      have h1 : (f.1 ∘ (0 : Fin (m + 2)).succAbove) 0 ≠ 0 := by
        change f.1 (Fin.succ 0) ≠ 0
        have hlt : f.1 0 < f.1 (Fin.succ 0) := f.2 (Fin.zero_lt_one)
        rw [h0] at hlt; exact ne_of_gt hlt
      rw [dite_eq_right h1, Fin.val_zero, pow_zero, one_zsmul]
      congr 1; apply Subtype.ext; funext i
      cases i using Fin.cases with
      | zero => simp [h0]
      | succ i => rfl
    · rw [dite_eq_right h0, BasisComplex.diffLin_single, one_smul]
      change simplexDiff k q (m + 1) ⟨Fin.cons 0 f.1, strictMono_cons_zero h0⟩ +
        (Finsupp.linearCombination k fun y : SimplexBasis q m ↦
          if hy : y.1 0 = 0 then 0
          else Finsupp.single (⟨Fin.cons 0 y.1, strictMono_cons_zero hy⟩ :
            SimplexBasis q (m + 1)) (1 : k))
          (simplexDiff k q m f) = Finsupp.single f (1 : k)
      unfold simplexDiff
      rw [Fin.sum_univ_succ, map_sum, add_assoc]
      have hcancel : (∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.succ.val) •
            Finsupp.single (⟨Fin.cons 0 f.1 ∘ j.succ.succAbove,
              (strictMono_cons_zero h0).comp (Fin.succAboveOrderEmb j.succ).strictMono⟩ :
              SimplexBasis q (m + 1)) (1 : k)) +
          ∑ j : Fin (m + 2), (Finsupp.linearCombination k fun y : SimplexBasis q m ↦
            if hy : y.1 0 = 0 then 0
            else Finsupp.single (⟨Fin.cons 0 y.1, strictMono_cons_zero hy⟩ :
              SimplexBasis q (m + 1)) (1 : k))
            (((-1 : ℤ) ^ j.val) •
              Finsupp.single (⟨f.1 ∘ j.succAbove,
                f.2.comp (Fin.succAboveOrderEmb j).strictMono⟩ : SimplexBasis q m)
                (1 : k)) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_zsmul, Finsupp.linearCombination_single, one_smul]
        have hj0 : (f.1 ∘ j.succAbove) 0 ≠ 0 := by
          have hle : f.1 0 ≤ f.1 (j.succAbove 0) := f.2.monotone (Fin.zero_le _)
          exact ne_of_gt (lt_of_lt_of_le (Fin.pos_of_ne_zero h0) hle)
        rw [dite_eq_right hj0]
        have heq_simp : (⟨Fin.cons 0 f.1 ∘ j.succ.succAbove,
              (strictMono_cons_zero h0).comp (Fin.succAboveOrderEmb j.succ).strictMono⟩ :
              SimplexBasis q (m + 1)) =
            ⟨Fin.cons 0 (f.1 ∘ j.succAbove),
              strictMono_cons_zero (f := ⟨f.1 ∘ j.succAbove,
                f.2.comp (Fin.succAboveOrderEmb j).strictMono⟩) hj0⟩ := by
          apply Subtype.ext; funext i
          cases i using Fin.cases with
          | zero => simp
          | succ i => simp [Fin.succ_succAbove_succ]
        rw [heq_simp, ← add_zsmul, Fin.val_succ, pow_succ, mul_neg_one, neg_add_cancel, zero_zsmul]
      rw [hcancel, add_zero, Fin.val_zero, pow_zero, one_zsmul]
      exact congrArg (Finsupp.single · (1 : k)) (Subtype.ext (by funext i; rfl))

/-- Shared helper: if a tuple `g : Fin (m + 2) → α` repeats two adjacent values `g a = g (a + 1)`,
then the alternating sum of faces over any predicate `P` that fails whenever two adjacent entries
are equal vanishes. -/
private lemma alternating_degen_sum_zero {α : Type} {m : ℕ} (g : Fin (m + 2) → α)
    (P : (Fin (m + 1) → α) → Prop) [DecidablePred P]
    (a : Fin (m + 1)) (ha : g a.castSucc = g a.succ)
    (hfail : ∀ (h : Fin (m + 1) → α) (b : Fin m), h b.castSucc = h b.succ → ¬ P h) :
    ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
      (if h : P (g ∘ j.succAbove) then
        Finsupp.single (⟨g ∘ j.succAbove, h⟩ : Subtype P) (1 : k) else 0) = 0 := by
  have hother : ∀ j : Fin (m + 2), j ≠ a.castSucc → j ≠ a.succ → ¬ P (g ∘ j.succAbove) := by
    intro j hj1 hj2
    by_cases hlt : j.val < a.val
    · have h1 : j.succAbove ⟨a.val - 1, by omega⟩ = a.castSucc := by
        apply Fin.ext; unfold Fin.succAbove
        rw [ite_eq_right (by rw [Fin.lt_def]; simp; omega)]; simp; omega
      have h2 : j.succAbove ⟨a.val, by omega⟩ = a.succ := by
        apply Fin.ext; unfold Fin.succAbove
        rw [ite_eq_right (by rw [Fin.lt_def]; simp; omega)]
      refine hfail (g ∘ j.succAbove) ⟨a.val - 1, by omega⟩ ?_
      change g (j.succAbove ⟨a.val - 1, by omega⟩) = g (j.succAbove ⟨a.val - 1 + 1, by omega⟩)
      have hidx : (⟨a.val - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨a.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hidx, h1, h2, ha]
    · have hgt : a.val + 1 < j.val := by
        have h1 : j.val ≠ a.val := fun h ↦ hj1 (Fin.ext h)
        have h2 : j.val ≠ a.val + 1 := fun h ↦ hj2 (Fin.ext h)
        omega
      have h1 : j.succAbove ⟨a.val, by omega⟩ = a.castSucc := by
        apply Fin.ext; unfold Fin.succAbove
        rw [ite_eq_left (by rw [Fin.lt_def]; simp; omega)]
      have h2 : j.succAbove ⟨a.val + 1, by omega⟩ = a.succ := by
        apply Fin.ext; unfold Fin.succAbove
        rw [ite_eq_left (by rw [Fin.lt_def]; simp; omega)]; rfl
      refine hfail (g ∘ j.succAbove) ⟨a.val, by omega⟩ ?_
      change g (j.succAbove ⟨a.val, by omega⟩) = g (j.succAbove ⟨a.val + 1, by omega⟩)
      rw [h1, h2, ha]
  have heq_ab : g ∘ a.castSucc.succAbove = g ∘ a.succ.succAbove := by
    funext t; change g (a.castSucc.succAbove t) = g (a.succ.succAbove t)
    unfold Fin.succAbove
    by_cases h1 : t.castSucc < a.castSucc
    · simp [h1, lt_trans h1 a.castSucc_lt_succ]
    · by_cases h2 : t.castSucc < a.succ
      · have hta : t = a := Fin.ext (by rw [Fin.lt_def] at h1 h2; simp at h1 h2; omega)
        subst hta; simp only [h1, h2, ↓reduceIte]; exact ha.symm
      · simp [h1, h2]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a.castSucc),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨Fin.castSucc_lt_succ.ne', Finset.mem_univ a.succ⟩)]
  have hzero : ∑ j ∈ (Finset.univ.erase a.castSucc).erase a.succ,
      ((-1 : ℤ) ^ j.val) • (if h : P (g ∘ j.succAbove) then
        Finsupp.single (⟨g ∘ j.succAbove, h⟩ : Subtype P) (1 : k) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [dite_eq_right (hother j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj)), smul_zero]
  rw [hzero, add_zero]
  by_cases hp : P (g ∘ a.castSucc.succAbove)
  · have hp' : P (g ∘ a.succ.succAbove) := heq_ab ▸ hp
    rw [dite_eq_left hp, dite_eq_left hp']
    have hsub : (⟨g ∘ a.castSucc.succAbove, hp⟩ : Subtype P) =
        ⟨g ∘ a.succ.succAbove, hp'⟩ := Subtype.ext heq_ab
    rw [hsub, ← add_zsmul, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one,
      add_neg_cancel, zero_zsmul]
  · have hp' : ¬ P (g ∘ a.succ.succAbove) := heq_ab ▸ hp
    rw [dite_eq_right hp, dite_eq_right hp', smul_zero, smul_zero, add_zero]

private lemma exists_adj_eq_of_not_strictMono {q' m : ℕ} (g : Fin (m + 1) →o Fin (q' + 1))
    (hnot : ¬ StrictMono g) : ∃ a : Fin m, g a.castSucc = g a.succ := by
  by_contra hall; push Not at hall
  apply hnot; intro x y hxy
  have hstep : ∀ (t : ℕ) (ht : t < m), g ⟨t, by omega⟩ < g ⟨t + 1, by omega⟩ := fun t ht ↦
    lt_of_le_of_ne (g.monotone (by simp [Fin.le_def])) (hall ⟨t, ht⟩)
  have hrec : ∀ d : ℕ, ∀ (hd : x.val + d + 1 ≤ m),
      g x < g ⟨x.val + d + 1, by omega⟩ := fun d ↦ by
    induction d with
    | zero => intro hd; exact hstep x.val (by omega)
    | succ d ih =>
      intro hd; exact lt_trans (ih (by omega)) (hstep (x.val + d + 1) (by omega))
  have hdiff : y.val = x.val + (y.val - x.val - 1) + 1 := by
    have : x.val < y.val := hxy; omega
  have := hrec (y.val - x.val - 1) (by have := y.isLt; omega)
  convert this using 2; exact Fin.ext hdiff

private lemma simplex_degen_diff_zero {q' m : ℕ} (g : Fin (m + 2) →o Fin (q' + 1))
    (hnot : ¬ StrictMono g)
    [DecidablePred (StrictMono (α := Fin (m + 1)) (β := Fin (q' + 1)))] :
    ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
      (if h : StrictMono (g ∘ j.succAbove) then
        Finsupp.single (⟨g ∘ j.succAbove, h⟩ : SimplexBasis q' m) (1 : k) else 0) = 0 := by
  obtain ⟨a, ha⟩ := exists_adj_eq_of_not_strictMono g hnot
  exact alternating_degen_sum_zero g StrictMono a ha fun h b hb hsm ↦
    lt_irrefl _ (hb ▸ hsm b.castSucc_lt_succ)

variable (k) in
/-- Chain map `SimplexN k q ⟶ SimplexN k q'` induced by any monotone map
`α : Fin (q + 1) →o Fin (q' + 1)`. -/
@[expose] def simplexMap {q q' : ℕ} (α : Fin (q + 1) →o Fin (q' + 1)) :
    BasisHom (SimplexN k q) (SimplexN k q') where
  map _ f := if h : StrictMono (α ∘ f.1) then Finsupp.single ⟨α ∘ f.1, h⟩ (1 : k) else 0
  comm m f := by
    change (SimplexN k q').diffLin m
        (if h : StrictMono (α ∘ f.1) then
          Finsupp.single (⟨α ∘ f.1, h⟩ : SimplexBasis q' (m + 1)) (1 : k) else 0) =
      (Finsupp.linearCombination k fun y : SimplexBasis q m ↦
        if h : StrictMono (α ∘ y.1) then
          Finsupp.single (⟨α ∘ y.1, h⟩ : SimplexBasis q' m) (1 : k) else 0)
        (simplexDiff k q m f)
    unfold simplexDiff
    rw [map_sum]
    simp_rw [map_zsmul, Finsupp.linearCombination_single, one_smul]
    by_cases h : StrictMono (α ∘ f.1)
    · rw [dite_eq_left h, BasisComplex.diffLin_single, one_smul]
      change simplexDiff k q' m ⟨α ∘ f.1, h⟩ = _
      unfold simplexDiff
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : StrictMono (α ∘ (f.1 ∘ j.succAbove)) :=
        h.comp (Fin.succAboveOrderEmb j).strictMono
      rw [dite_eq_left hj]; rfl
    · rw [dite_eq_right h, map_zero]
      symm
      exact simplex_degen_diff_zero (α.comp ⟨f.1, f.2.monotone⟩) h

variable (k) in
theorem simplexMap_map {q q' : ℕ} (α : Fin (q + 1) →o Fin (q' + 1)) (m : ℕ)
    (f : SimplexBasis q m) :
    (simplexMap k α).map m f =
      if h : StrictMono (α ∘ f.1) then Finsupp.single ⟨α ∘ f.1, h⟩ (1 : k) else 0 := rfl

variable (k) in
@[simp]
theorem simplexContraction_aug (q : ℕ) (f : SimplexBasis q 0) :
    (simplexContraction k q).aug f = 1 := rfl

variable (k) in
@[simp]
theorem simplexContraction_unit_val (q : ℕ) :
    (simplexContraction k q).unit.1 = fun _ ↦ 0 := rfl

variable (k) in
theorem simplexContraction_homotopy (q m : ℕ) (f : SimplexBasis q m) :
    (simplexContraction k q).homotopy m f =
      if h0 : f.1 0 = 0 then 0
      else Finsupp.single ⟨Fin.cons 0 f.1, strictMono_cons_zero h0⟩ (1 : k) := rfl

theorem simplexMap_comp {q₁ q₂ q₃ : ℕ} (β : Fin (q₂ + 1) →o Fin (q₃ + 1))
    (α : Fin (q₁ + 1) →o Fin (q₂ + 1)) (m : ℕ) (z : (SimplexN k q₁).B m →₀ k) :
    (simplexMap k (β.comp α)).toLin m z =
      (simplexMap k β).toLin m ((simplexMap k α).toLin m z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single f c =>
    rw [BasisHom.toLin_single, BasisHom.toLin_single, map_smul]; congr 1
    dsimp only [simplexMap]
    by_cases hα : StrictMono (α ∘ f.1)
    · rw [dite_eq_left hα, BasisHom.toLin_single, one_smul]; rfl
    · have hβα : ¬ StrictMono ((β.comp α) ∘ f.1) := fun h ↦ hα (fun a b hab ↦ by
        have hlt : β (α (f.1 a)) < β (α (f.1 b)) := h hab
        have hle : α (f.1 a) ≤ α (f.1 b) := α.monotone (f.2.monotone (le_of_lt hab))
        exact lt_of_le_of_ne hle fun heq ↦ by
          have heq' : α (f.1 a) = α (f.1 b) := heq
          rw [heq'] at hlt; exact lt_irrefl _ hlt)
      rw [dite_eq_right hα, dite_eq_right hβα, map_zero]

theorem simplexMap_comp_hom {q₁ q₂ q₃ : ℕ} (β : Fin (q₂ + 1) →o Fin (q₃ + 1))
    (α : Fin (q₁ + 1) →o Fin (q₂ + 1)) :
    simplexMap k (β.comp α) = (simplexMap k β).comp (simplexMap k α) := by
  cases h1 : simplexMap k (β.comp α)
  cases h2 : (simplexMap k β).comp (simplexMap k α)
  congr 1; funext m f
  have h := simplexMap_comp (k := k) β α m (Finsupp.single f 1)
  rw [BasisHom.toLin_single, one_smul, BasisHom.toLin_single, one_smul] at h
  change (simplexMap k (β.comp α)).map m f = ((simplexMap k β).comp (simplexMap k α)).map m f at h
  simpa [h1, h2] using h

theorem simplexMap_id (q m : ℕ) (z : (SimplexN k q).B m →₀ k) :
    (simplexMap k (OrderHom.id : Fin (q + 1) →o Fin (q + 1))).toLin m z = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single f c =>
    rw [BasisHom.toLin_single]
    dsimp only [simplexMap]
    have hid : StrictMono ((OrderHom.id : Fin (q + 1) →o Fin (q + 1)) ∘ f.1) := f.2
    rw [dite_eq_left hid, Finsupp.smul_single, smul_eq_mul, mul_one]; rfl

/-- `simplexMap k α` commutes strictly with `simplexContraction` for EVERY monotone map
`α : Fin (q + 1) →o Fin (q' + 1)` with `α 0 = 0`. -/
theorem simplexMap_comm_contraction {q q' : ℕ} (α : Fin (q + 1) →o Fin (q' + 1)) (hα0 : α 0 = 0)
    (m : ℕ) (f : SimplexBasis q m) :
    (simplexMap k α).toLin (m + 1) ((simplexContraction k q).homotopy m f) =
      (simplexContraction k q').homLin m ((simplexMap k α).map m f) := by
  dsimp only [simplexContraction, simplexMap]
  by_cases h0 : f.1 0 = 0
  · rw [dite_eq_left h0, map_zero]
    by_cases hsm : StrictMono (α ∘ f.1)
    · rw [dite_eq_left hsm, BasisContraction.homLin_single, one_smul]
      dsimp only [simplexContraction]
      rw [dite_eq_left (by simp [h0, hα0])]
    · rw [dite_eq_right hsm, map_zero]
  · rw [dite_eq_right h0, BasisHom.toLin_single, one_smul]
    dsimp only [simplexMap]
    by_cases hαf0 : α (f.1 0) = 0
    · have hnot : ¬ StrictMono (α ∘ Fin.cons 0 f.1) := fun h ↦ by
        have hlt := h (Fin.zero_lt_one : (0 : Fin (m + 2)) < 1)
        change α 0 < α (f.1 0) at hlt
        rw [hα0, hαf0] at hlt; exact lt_irrefl _ hlt
      rw [dite_eq_right hnot]
      by_cases hsm : StrictMono (α ∘ f.1)
      · rw [dite_eq_left hsm, BasisContraction.homLin_single, one_smul]
        dsimp only [simplexContraction]
        simp only [Function.comp_apply, hαf0, ↓reduceDIte]
      · rw [dite_eq_right hsm, map_zero]
    · have hcons : α ∘ Fin.cons (0 : Fin (q + 1)) f.1 = Fin.cons (0 : Fin (q' + 1)) (α ∘ f.1) := by
        funext i; cases i using Fin.cases with
        | zero => simp [hα0]
        | succ i => rfl
      have hiff : StrictMono (α ∘ Fin.cons 0 f.1) ↔ StrictMono (α ∘ f.1) := by
        constructor
        · intro h a b hab
          simpa using h (Fin.succ_lt_succ_iff.mpr hab)
        · intro h
          rw [hcons]
          exact strictMono_cons_zero (f := ⟨α ∘ f.1, h⟩) hαf0
      by_cases hsm : StrictMono (α ∘ f.1)
      · rw [dite_eq_left (hiff.mpr hsm), dite_eq_left hsm, BasisContraction.homLin_single, one_smul]
        dsimp only [simplexContraction]
        simp only [Function.comp_apply, hαf0, ↓reduceDIte]
        congr 1; exact Subtype.ext hcons
      · rw [dite_eq_right (mt hiff.mp hsm), dite_eq_right hsm, map_zero]

/-- Elementary degeneracy `degenHom i : Fin (q + 2) →o Fin (q + 1)` collapsing `i` and `i + 1`. -/
@[expose] def degenHom {q : ℕ} (i : Fin (q + 1)) : Fin (q + 2) →o Fin (q + 1) where
  toFun j := if hj : j.val ≤ i.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩
  monotone' a b hab := by
    dsimp only
    rw [Fin.le_def] at hab ⊢
    split_ifs <;> simp <;> omega

@[simp]
theorem degenHom_apply {q : ℕ} (i : Fin (q + 1)) (j : Fin (q + 2)) :
    degenHom i j = if hj : j.val ≤ i.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩ := rfl

theorem degenHom_zero {q : ℕ} (i : Fin (q + 1)) : degenHom i 0 = 0 := by
  apply Fin.ext; simp [degenHom_apply]

/-- Elementary face map `faceHom j : Fin (q + 1) →o Fin (q + 2)`. -/
@[expose] def faceHom {q : ℕ} (j : Fin (q + 2)) : Fin (q + 1) →o Fin (q + 2) :=
  (Fin.succAboveOrderEmb j).toOrderHom

theorem degenHom_comp_faceHom_castSucc {q : ℕ} (i : Fin (q + 1)) :
    (degenHom i).comp (faceHom i.castSucc) = OrderHom.id := by
  ext t; change (degenHom i (i.castSucc.succAbove t)).val = t.val
  simp only [degenHom_apply, Fin.succAbove]
  by_cases h : t.castSucc < i.castSucc
  · have hle : t.val ≤ i.val := by rw [Fin.lt_def] at h; simp at h; omega
    simp [h, hle]
  · have hgt : ¬ t.val + 1 ≤ i.val := by rw [Fin.lt_def] at h; simp at h; omega
    simp [h, hgt]

theorem degenHom_comp_faceHom_succ {q : ℕ} (i : Fin (q + 1)) :
    (degenHom i).comp (faceHom i.succ) = OrderHom.id := by
  ext t; change (degenHom i (i.succ.succAbove t)).val = t.val
  simp only [degenHom_apply, Fin.succAbove]
  by_cases h : t.castSucc < i.succ
  · have hle : t.val ≤ i.val := by rw [Fin.lt_def] at h; simp at h; omega
    simp [h, hle]
  · have hgt : ¬ t.val + 1 ≤ i.val := by rw [Fin.lt_def] at h; simp at h; omega
    simp [h, hgt]

theorem degenHom_comp_faceHom_of_lt {q : ℕ} (i : Fin (q + 2)) (j : Fin (q + 3))
    (h : j.val < i.val) :
    (degenHom i).comp (faceHom j) =
      (faceHom ⟨j.val, by omega⟩).comp (degenHom (i.pred (fun h0 ↦ by simp [h0] at h))) := by
  ext t
  have hi0 : i ≠ 0 := fun h0 ↦ by simp [h0] at h
  change (degenHom i (j.succAbove t)).val =
    ((⟨j.val, by omega⟩ : Fin (q + 2)).succAbove (degenHom (i.pred hi0) t)).val
  by_cases h1 : t.val < j.val
  · have hJ : j.succAbove t = t.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using h1)
    have hD : degenHom (i.pred hi0) t = ⟨t.val, by omega⟩ := by
      rw [degenHom_apply, dite_eq_left (by simp [Fin.val_pred]; omega)]
    rw [hJ, hD, degenHom_apply, dite_eq_left (by simp; omega),
      Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using h1)]
    rfl
  · by_cases h2 : t.val < i.val
    · have hJ : j.succAbove t = t.succ :=
        Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)
      have hD : degenHom (i.pred hi0) t = ⟨t.val, by omega⟩ := by
        rw [degenHom_apply, dite_eq_left (by simp [Fin.val_pred]; omega)]
      rw [hJ, hD, degenHom_apply, dite_eq_left (by simp; omega),
        Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
      rfl
    · have hJ : j.succAbove t = t.succ :=
        Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)
      have hD : degenHom (i.pred hi0) t = ⟨t.val - 1, by omega⟩ := by
        rw [degenHom_apply, dite_eq_right (by simp [Fin.val_pred]; omega)]
      rw [hJ, hD, degenHom_apply, dite_eq_right (by simp; omega),
        Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
      simp; omega

theorem degenHom_comp_faceHom_of_gt {q : ℕ} (i : Fin (q + 2)) (j : Fin (q + 3))
    (h : i.val + 1 < j.val) :
    (degenHom i).comp (faceHom j) =
      (faceHom (j.pred (fun h0 ↦ by simp [h0] at h))).comp
        (degenHom ⟨i.val, by omega⟩) := by
  ext t
  have hj0 : j ≠ 0 := fun h0 ↦ by simp [h0] at h
  change (degenHom i (j.succAbove t)).val =
    ((j.pred hj0).succAbove (degenHom ⟨i.val, by omega⟩ t)).val
  by_cases h1 : t.val ≤ i.val
  · have hJ : j.succAbove t = t.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)
    have hD : degenHom ⟨i.val, by omega⟩ t = ⟨t.val, by omega⟩ := by
      rw [degenHom_apply, dite_eq_left h1]
    rw [hJ, hD, degenHom_apply, dite_eq_left (by simpa using h1),
      Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp [Fin.val_pred]; omega)]
    rfl
  · by_cases h2 : t.val < j.val
    · have hJ : j.succAbove t = t.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using h2)
      have hD : degenHom ⟨i.val, by omega⟩ t = ⟨t.val - 1, by omega⟩ := by
        rw [degenHom_apply, dite_eq_right h1]
      rw [hJ, hD, degenHom_apply, dite_eq_right (by simpa using h1),
        Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp [Fin.val_pred]; omega)]
      rfl
    · have hJ : j.succAbove t = t.succ :=
        Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)
      have hD : degenHom ⟨i.val, by omega⟩ t = ⟨t.val - 1, by omega⟩ := by
        rw [degenHom_apply, dite_eq_right h1]
      rw [hJ, hD, degenHom_apply, dite_eq_right (by simp; omega),
        Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp [Fin.val_pred]; omega)]
      simp; omega

end SimplexComplex

/-! ### 2. Normalized Bar Complex `NormBar k G` -/

section NormalizedBar

variable (k : Type) [CommRing k]

/-- Non-degenerate `(m + 1)`-tuples in `G`: adjacent entries are distinct. -/
@[expose] def IsNonDeg {G : Type} {m : ℕ} (x : Fin (m + 1) → G) : Prop :=
  ∀ i : Fin m, x i.castSucc ≠ x i.succ

theorem isNonDeg_iff {G : Type} {m : ℕ} (x : Fin (m + 1) → G) :
    IsNonDeg x ↔ ∀ i : Fin m, x i.castSucc ≠ x i.succ := Iff.rfl

/-- Basis of `NormBar k G` in degree `m`. -/
abbrev NonDegTuple (G : Type) (m : ℕ) : Type := {x : Fin (m + 1) → G // IsNonDeg x}

/-- Alternating face sum of any degenerate `(m + 2)`-tuple vanishes after projecting out
degenerate tuples. -/
theorem normBar_degen_diff_zero {G : Type} {m : ℕ} (x : Fin (m + 2) → G)
    (hnot : ¬ IsNonDeg x) [DecidablePred (@IsNonDeg G m)] :
    ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
      (if h : IsNonDeg (x ∘ j.succAbove) then
        Finsupp.single (⟨x ∘ j.succAbove, h⟩ : NonDegTuple G m) (1 : k) else 0) = 0 := by
  unfold IsNonDeg at hnot; push Not at hnot
  obtain ⟨a, ha⟩ := hnot
  exact alternating_degen_sum_zero x IsNonDeg a ha fun h b hb hnd ↦ hnd b hb

/-- Differential on the normalized bar complex `NormBar k G`. -/
@[expose] def normBarDiff (G : Type) (m : ℕ) (x : NonDegTuple G (m + 1)) :
    NonDegTuple G m →₀ k := by
  classical
  exact ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
    if h : IsNonDeg (x.1 ∘ j.succAbove) then
      Finsupp.single (⟨x.1 ∘ j.succAbove, h⟩ : NonDegTuple G m) (1 : k) else 0

theorem normBarDiff_eq (G : Type) (m : ℕ) (x : NonDegTuple G (m + 1))
    [DecidablePred (@IsNonDeg G m)] :
    normBarDiff k G m x = ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
      if h : IsNonDeg (x.1 ∘ j.succAbove) then
        Finsupp.single (⟨x.1 ∘ j.succAbove, h⟩ : NonDegTuple G m) (1 : k) else 0 := by
  unfold normBarDiff
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  by_cases h : IsNonDeg (x.1 ∘ j.succAbove) <;> simp [h]

/-- Differential on `NormBar k G` squares to zero. -/
theorem normBar_diff_diff {G : Type} (m : ℕ) (x : NonDegTuple G (m + 2)) :
    (normBarDiff k G (m + 1) x).sum (fun y c ↦ c • normBarDiff k G m y) = 0 := by
  classical
  rw [← Finsupp.linearCombination_apply]
  unfold normBarDiff
  rw [map_sum]
  have hterm : ∀ i : Fin (m + 3),
      (Finsupp.linearCombination k fun y : NonDegTuple G (m + 1) ↦
        ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
          if h : IsNonDeg (y.1 ∘ j.succAbove) then
            Finsupp.single (⟨y.1 ∘ j.succAbove, h⟩ : NonDegTuple G m) (1 : k) else 0)
        (((-1 : ℤ) ^ i.val) •
          if h : IsNonDeg (x.1 ∘ i.succAbove) then
            Finsupp.single (⟨x.1 ∘ i.succAbove, h⟩ : NonDegTuple G (m + 1)) (1 : k) else 0) =
      ∑ j : Fin (m + 2), ((-1 : ℤ) ^ (i.val + j.val)) •
        if h : IsNonDeg (x.1 ∘ i.succAbove ∘ j.succAbove) then
          Finsupp.single (⟨x.1 ∘ i.succAbove ∘ j.succAbove, h⟩ : NonDegTuple G m) (1 : k)
        else 0 := fun i ↦ by
    rw [map_zsmul]
    by_cases hi : IsNonDeg (x.1 ∘ i.succAbove)
    · rw [dite_eq_left hi, Finsupp.linearCombination_single, one_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, ← pow_add]; rfl
    · rw [dite_eq_right hi, map_zero, smul_zero]
      have hz := normBar_degen_diff_zero k (x.1 ∘ i.succAbove) hi
      have hz' : ((-1 : ℤ) ^ i.val) •
          (∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
            if h : IsNonDeg ((x.1 ∘ i.succAbove) ∘ j.succAbove) then
              Finsupp.single (⟨(x.1 ∘ i.succAbove) ∘ j.succAbove, h⟩ : NonDegTuple G m) (1 : k)
            else 0) = 0 := by
        rw [hz, smul_zero]
      rw [Finset.smul_sum] at hz'
      exact (hz'.symm.trans (Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← pow_add]; rfl))
  simp_rw [hterm]
  exact simplicial_sum_cancel m x.1 fun g ↦
    if h : IsNonDeg g then Finsupp.single (⟨g, h⟩ : NonDegTuple G m) (1 : k) else 0

/-- Normalized bar complex `NormBar k G` of a group `G`. -/
abbrev NormBar (G : Type) : BasisComplex k where
  B m := NonDegTuple G m
  diff m x := normBarDiff k G m x
  diff_diff m x := normBar_diff_diff k m x

/-- Left multiplication of a `NonDegTuple` by `g : G`. -/
@[expose] def NonDegTuple.mulLeft {G : Type} [Group G] {m : ℕ} (g : G) (x : NonDegTuple G m) :
    NonDegTuple G m :=
  ⟨fun i ↦ g * x.1 i, fun i h ↦ x.2 i (mul_left_cancel h)⟩

/-- Left `G`-action chain automorphism on `NormBar k G`. -/
@[expose] def normBarMulLeftHom (G : Type) [Group G] (g : G) :
    BasisHom (NormBar k G) (NormBar k G) where
  map _ x := Finsupp.single (x.mulLeft g) (1 : k)
  comm m x := by
    classical
    rw [BasisComplex.diffLin_single, one_smul]
    change normBarDiff k G m (x.mulLeft g) =
      (Finsupp.linearCombination k fun y : NonDegTuple G m ↦
        Finsupp.single (y.mulLeft g) (1 : k)) (normBarDiff k G m x)
    unfold normBarDiff
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul]; congr 1
    have hiff : IsNonDeg ((x.mulLeft g).1 ∘ j.succAbove) ↔ IsNonDeg (x.1 ∘ j.succAbove) :=
      ⟨fun h i heq ↦ h i (congrArg (g * ·) heq),
        fun h i heq ↦ h i (mul_left_cancel heq)⟩
    by_cases h : IsNonDeg (x.1 ∘ j.succAbove)
    · rw [dite_eq_left (hiff.mpr h), dite_eq_left h, Finsupp.linearCombination_single, one_smul]
      rfl
    · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h, map_zero]

theorem isNonDeg_cons_one {G : Type} [Group G] {m : ℕ} {x : NonDegTuple G m}
    (h0 : x.1 0 ≠ 1) : IsNonDeg (Fin.cons (1 : G) x.1) := fun i ↦ by
  cases i using Fin.cases with
  | zero => simp [Ne.symm h0]
  | succ i => exact x.2 i

/-- Cone contracting homotopy on `NormBar k G`. -/
@[expose] def normBarContraction (G : Type) [Group G] : BasisContraction (NormBar k G) where
  aug _ := 1
  unit := ⟨fun _ ↦ 1, fun i ↦ Fin.elim0 i⟩
  aug_unit := rfl
  aug_diff x := by
    classical
    simp_rw [← smul_eq_mul]
    rw [← Finsupp.linearCombination_apply]
    change (Finsupp.linearCombination k (fun _ : NonDegTuple G 0 ↦ (1 : k)))
      (normBarDiff k G 0 x) = 0
    unfold normBarDiff
    rw [map_sum, Fin.sum_univ_two]
    have hnd0 : IsNonDeg (x.1 ∘ Fin.succ) := fun i ↦ Fin.elim0 i
    have hnd1 : IsNonDeg (x.1 ∘ (1 : Fin 2).succAbove) := fun i ↦ Fin.elim0 i
    simp [hnd0, hnd1, Finsupp.linearCombination_single]
  homotopy m x := by
    classical
    exact if h0 : x.1 0 = 1 then 0
      else Finsupp.single ⟨Fin.cons 1 x.1, isNonDeg_cons_one h0⟩ (1 : k)
  contract_zero x := by
    classical
    by_cases h0 : x.1 0 = 1
    · rw [dite_eq_left h0, map_zero]
      have hx : x = ⟨fun _ ↦ 1, fun i ↦ Fin.elim0 i⟩ := by
        apply Subtype.ext; funext i; rw [Fin.eq_zero i, h0]
      rw [hx, sub_self]
    · rw [dite_eq_right h0, BasisComplex.diffLin_single, one_smul]
      change normBarDiff k G 0 ⟨Fin.cons 1 x.1, isNonDeg_cons_one h0⟩ =
        Finsupp.single x (1 : k) -
          Finsupp.single (⟨fun _ ↦ 1, fun i ↦ Fin.elim0 i⟩ : NonDegTuple G 0) (1 : k)
      unfold normBarDiff
      rw [Fin.sum_univ_two]
      have hnd0 : IsNonDeg (Fin.cons (1 : G) x.1 ∘ (0 : Fin 2).succAbove) := fun i ↦ Fin.elim0 i
      have hnd1 : IsNonDeg (Fin.cons (1 : G) x.1 ∘ (1 : Fin 2).succAbove) := fun i ↦ Fin.elim0 i
      simp only [hnd0, hnd1, ↓reduceDIte, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
        neg_one_zsmul, ← sub_eq_add_neg]
      refine congrArg₂ (· - ·) ?_ ?_
      · rfl
      · congr 1; apply Subtype.ext; funext i; rw [Fin.eq_zero i]; rfl
  contract_succ m x := by
    classical
    by_cases h0 : x.1 0 = 1
    · rw [dite_eq_left h0, map_zero, zero_add]
      change (Finsupp.linearCombination k fun y : NonDegTuple G m ↦
          if hy : y.1 0 = 1 then 0
          else Finsupp.single (⟨Fin.cons 1 y.1, isNonDeg_cons_one hy⟩ :
            NonDegTuple G (m + 1)) (1 : k))
        (normBarDiff k G m x) = Finsupp.single x (1 : k)
      unfold normBarDiff
      rw [map_sum, Fin.sum_univ_succ]
      have hrest : ∑ j : Fin (m + 1), (Finsupp.linearCombination k fun y : NonDegTuple G m ↦
          if hy : y.1 0 = 1 then 0
          else Finsupp.single (⟨Fin.cons 1 y.1, isNonDeg_cons_one hy⟩ :
            NonDegTuple G (m + 1)) (1 : k))
          (((-1 : ℤ) ^ j.succ.val) • if h : IsNonDeg (x.1 ∘ j.succ.succAbove) then
            Finsupp.single (⟨x.1 ∘ j.succ.succAbove, h⟩ : NonDegTuple G m) (1 : k) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_zsmul]
        by_cases h : IsNonDeg (x.1 ∘ j.succ.succAbove)
        · rw [dite_eq_left h, Finsupp.linearCombination_single, one_smul, dite_eq_left]
          · rw [smul_zero]
          · simp [h0]
        · rw [dite_eq_right h, map_zero, smul_zero]
      rw [hrest, add_zero, map_zsmul]
      have hnd0 : IsNonDeg (x.1 ∘ (0 : Fin (m + 2)).succAbove) := fun i ↦ by
        change x.1 i.succ.castSucc ≠ x.1 i.succ.succ
        exact x.2 i.succ
      have h1 : (x.1 ∘ (0 : Fin (m + 2)).succAbove) 0 ≠ 1 := by
        change x.1 (Fin.succ 0) ≠ 1
        rw [← h0]; exact (x.2 0).symm
      rw [dite_eq_left hnd0, Finsupp.linearCombination_single, one_smul, dite_eq_right h1,
        Fin.val_zero, pow_zero, one_zsmul]
      congr 1; apply Subtype.ext; funext i
      cases i using Fin.cases with
      | zero => simp [h0]
      | succ i => rfl
    · rw [dite_eq_right h0, BasisComplex.diffLin_single, one_smul]
      change normBarDiff k G (m + 1) ⟨Fin.cons 1 x.1, isNonDeg_cons_one h0⟩ +
        (Finsupp.linearCombination k fun y : NonDegTuple G m ↦
          if hy : y.1 0 = 1 then 0
          else Finsupp.single (⟨Fin.cons 1 y.1, isNonDeg_cons_one hy⟩ :
            NonDegTuple G (m + 1)) (1 : k))
          (normBarDiff k G m x) = Finsupp.single x (1 : k)
      unfold normBarDiff
      rw [Fin.sum_univ_succ, map_sum, add_assoc]
      have hcancel : (∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.succ.val) •
            if h : IsNonDeg (Fin.cons (1 : G) x.1 ∘ j.succ.succAbove) then
              Finsupp.single (⟨Fin.cons 1 x.1 ∘ j.succ.succAbove, h⟩ :
                NonDegTuple G (m + 1)) (1 : k) else 0) +
          ∑ j : Fin (m + 2), (Finsupp.linearCombination k fun y : NonDegTuple G m ↦
            if hy : y.1 0 = 1 then 0
            else Finsupp.single (⟨Fin.cons 1 y.1, isNonDeg_cons_one hy⟩ :
              NonDegTuple G (m + 1)) (1 : k))
            (((-1 : ℤ) ^ j.val) • if h : IsNonDeg (x.1 ∘ j.succAbove) then
              Finsupp.single (⟨x.1 ∘ j.succAbove, h⟩ : NonDegTuple G m) (1 : k) else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_zsmul]
        have hcomp : Fin.cons (1 : G) x.1 ∘ j.succ.succAbove = Fin.cons 1 (x.1 ∘ j.succAbove) := by
          funext i; cases i using Fin.cases with
          | zero => simp
          | succ i => simp [Fin.succ_succAbove_succ]
        rw [hcomp]
        by_cases hnd : IsNonDeg (x.1 ∘ j.succAbove)
        · rw [dite_eq_left hnd, Finsupp.linearCombination_single, one_smul]
          by_cases hj0 : (x.1 ∘ j.succAbove) 0 = 1
          · have hnot : ¬ IsNonDeg (Fin.cons (1 : G) (x.1 ∘ j.succAbove)) := fun h ↦
              h 0 (by
                simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one,
                  Function.comp_apply]
                exact hj0.symm)
            rw [dite_eq_right hnot, dite_eq_left hj0, smul_zero, smul_zero, add_zero]
          · have hcons_nd : IsNonDeg (Fin.cons (1 : G) (x.1 ∘ j.succAbove)) :=
              isNonDeg_cons_one (x := ⟨x.1 ∘ j.succAbove, hnd⟩) hj0
            rw [dite_eq_left hcons_nd, dite_eq_right hj0, ← add_zsmul, Fin.val_succ, pow_succ,
              mul_neg_one, neg_add_cancel, zero_zsmul]
        · have hnot : ¬ IsNonDeg (Fin.cons (1 : G) (x.1 ∘ j.succAbove)) := fun h ↦
            hnd fun i ↦ h i.succ
          rw [dite_eq_right hnot, dite_eq_right hnd, map_zero, smul_zero, smul_zero, add_zero]
      have hx' : IsNonDeg ((⟨Fin.cons 1 x.1, isNonDeg_cons_one h0⟩ :
          NonDegTuple G (m + 2)).1 ∘ (0 : Fin (m + 3)).succAbove) := x.2
      rw [hcancel, add_zero, dite_eq_left hx', Fin.val_zero, pow_zero, one_zsmul]
      exact congrArg (Finsupp.single · (1 : k)) (Subtype.ext (by funext i; rfl))

@[simp]
theorem normBarContraction_aug {G : Type} [Group G] (x : NonDegTuple G 0) :
    (normBarContraction k G).aug x = 1 := rfl

theorem normBarContraction_homotopy {G : Type} [Group G] (m : ℕ) (x : NonDegTuple G m)
    [Decidable (x.1 0 = 1)] :
    (normBarContraction k G).homotopy m x =
      if h0 : x.1 0 = 1 then 0
      else Finsupp.single ⟨Fin.cons 1 x.1, isNonDeg_cons_one h0⟩ (1 : k) := by
  unfold normBarContraction; dsimp only
  by_cases h0 : x.1 0 = 1 <;> simp [h0]

/-- Evaluation chain map `SimplexN k q ⟶ NormBar k G` attached to `x : Fin (q + 1) → G`. -/
@[expose] def normBarEvalSimplex {G : Type} {q : ℕ} (x : Fin (q + 1) → G) :
    BasisHom (SimplexN k q) (NormBar k G) where
  map _ f := by
    classical
    exact if h : IsNonDeg (x ∘ f.1) then Finsupp.single ⟨x ∘ f.1, h⟩ (1 : k) else 0
  comm m f := by
    classical
    change (NormBar k G).diffLin m
        (if h : IsNonDeg (x ∘ f.1) then
          Finsupp.single (⟨x ∘ f.1, h⟩ : NonDegTuple G (m + 1)) (1 : k) else 0) =
      (Finsupp.linearCombination k fun y : SimplexBasis q m ↦
        if h : IsNonDeg (x ∘ y.1) then
          Finsupp.single (⟨x ∘ y.1, h⟩ : NonDegTuple G m) (1 : k) else 0)
        (simplexDiff k q m f)
    unfold simplexDiff
    rw [map_sum]
    simp_rw [map_zsmul, Finsupp.linearCombination_single, one_smul]
    by_cases h : IsNonDeg (x ∘ f.1)
    · rw [dite_eq_left h, BasisComplex.diffLin_single, one_smul]
      change normBarDiff k G m ⟨x ∘ f.1, h⟩ = _
      unfold normBarDiff; rfl
    · rw [dite_eq_right h, map_zero]; symm
      exact normBar_degen_diff_zero k (x ∘ f.1) h

theorem normBarEvalSimplex_map {G : Type} {q : ℕ} (x : Fin (q + 1) → G) (m : ℕ)
    (f : SimplexBasis q m) [Decidable (IsNonDeg (x ∘ f.1))] :
    (normBarEvalSimplex k x).map m f =
      if h : IsNonDeg (x ∘ f.1) then Finsupp.single ⟨x ∘ f.1, h⟩ (1 : k) else 0 := by
  unfold normBarEvalSimplex; dsimp only
  by_cases h : IsNonDeg (x ∘ f.1) <;> simp [h]

theorem normBarEvalSimplex_comp_simplexMap {G : Type} {q q' : ℕ}
    (x : Fin (q' + 1) → G) (α : Fin (q + 1) →o Fin (q' + 1)) :
    normBarEvalSimplex k (x ∘ α) = (normBarEvalSimplex k x).comp (simplexMap k α) := by
  classical
  cases h1 : normBarEvalSimplex k (x ∘ α)
  cases h2 : (normBarEvalSimplex k x).comp (simplexMap k α)
  congr 1; funext m f
  have h : (normBarEvalSimplex k (x ∘ α)).map m f =
      ((normBarEvalSimplex k x).comp (simplexMap k α)).map m f := by
    change (if h : IsNonDeg ((x ∘ α) ∘ f.1) then Finsupp.single ⟨(x ∘ α) ∘ f.1, h⟩ (1 : k) else 0) =
      (normBarEvalSimplex k x).toLin m
        (if h : StrictMono (α ∘ f.1) then Finsupp.single ⟨α ∘ f.1, h⟩ (1 : k) else 0)
    by_cases hα : StrictMono (α ∘ f.1)
    · rw [dite_eq_left hα, BasisHom.toLin_single, one_smul]; rfl
    · have hnot : ¬ IsNonDeg ((x ∘ α) ∘ f.1) := by
        intro hnd
        obtain ⟨a, ha⟩ := exists_adj_eq_of_not_strictMono (α.comp ⟨f.1, f.2.monotone⟩) hα
        exact hnd a (congrArg x ha)
      rw [dite_eq_right hα, dite_eq_right hnot, map_zero]
  simpa [h1, h2] using h

theorem normBarEvalSimplex_mulLeft {G : Type} [Group G] {q : ℕ} (g : G) (x : Fin (q + 1) → G) :
    normBarEvalSimplex k (fun i ↦ g * x i) =
      (normBarMulLeftHom k G g).comp (normBarEvalSimplex k x) := by
  classical
  cases h1 : normBarEvalSimplex k (fun i ↦ g * x i)
  cases h2 : (normBarMulLeftHom k G g).comp (normBarEvalSimplex k x)
  congr 1; funext m f
  have h : (normBarEvalSimplex k (fun i ↦ g * x i)).map m f =
      ((normBarMulLeftHom k G g).comp (normBarEvalSimplex k x)).map m f := by
    change (if h : IsNonDeg ((fun i ↦ g * x i) ∘ f.1) then
        Finsupp.single ⟨(fun i ↦ g * x i) ∘ f.1, h⟩ (1 : k) else 0) =
      (normBarMulLeftHom k G g).toLin m
        (if h : IsNonDeg (x ∘ f.1) then Finsupp.single ⟨x ∘ f.1, h⟩ (1 : k) else 0)
    have hiff : IsNonDeg ((fun i ↦ g * x i) ∘ f.1) ↔ IsNonDeg (x ∘ f.1) :=
      ⟨fun h i heq ↦ h i (congrArg (g * ·) heq), fun h i heq ↦ h i (mul_left_cancel heq)⟩
    by_cases hnd : IsNonDeg (x ∘ f.1)
    · rw [dite_eq_left (hiff.mpr hnd), dite_eq_left hnd, BasisHom.toLin_single, one_smul]; rfl
    · rw [dite_eq_right (mt hiff.mp hnd), dite_eq_right hnd, map_zero]
  simpa [h1, h2] using h

end NormalizedBar

end PaperLib.Algebra.KTheory.QuillenFiniteField
