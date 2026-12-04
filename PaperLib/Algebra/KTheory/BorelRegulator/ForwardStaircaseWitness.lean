/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.AlternatingWedgeAlgebra

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward Staircase Matrix Witnesses for Odd Alternating Trace Forms

Building on `PaperLib.Algebra.KTheory.BorelRegulator.AlternatingWedgeAlgebra`, this module
constructs the traceless cyclic forward staircase tuple `forwardStaircase R j hj` of $2j - 1$
matrices of size $j \times j$ ($j \ge 2$) over any commutative ring `R`, proves its exact
alternating trace evaluation `alternatingTraceForm_forwardStaircase` ($\pm j (2j - 1)$), and
defines the shared cycle-staircase support predicate `IsCycleStaircase`.
-/

public noncomputable section

open Matrix Equiv PaperLib.NumberTheory.Iwasawa.BorelRegulator
open PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms
open PaperLib.NumberTheory.Iwasawa.BorelRationalVanish
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalTraceExhaustion
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalInvariantForms
open PaperLib.Algebra.KTheory.BorelRegulator.AlternatingWedgeAlgebra
open scoped PaperLib.NumberTheory.Iwasawa.BorelRegulator

namespace PaperLib.Algebra.KTheory.BorelRegulator.ForwardStaircaseWitness

/-! ### 1. Forward and Symmetric Staircase Single-Block Nonvanishing -/

/-- Forward cyclic staircase tuple of $2j - 1$ traceless $j \times j$ matrices ($j \ge 2$):
$j$ directed cycle edges $E_{r, (r+1) \bmod j}$ ($0 \le r < j$) followed by $j - 1$ traceless
diagonal matrices $E_{k,k} - E_{j-1, j-1}$ ($0 \le k < j - 1$) (`\label{def:br-fsw-staircase}`). -/
@[expose] def forwardStaircase (R : Type*) [CommRing R] (j : ℕ) (hj : 2 ≤ j) :
    Fin (2 * j - 1) → Matrix (Fin j) (Fin j) R := fun t ↦
  if ht : t.1 < j then
    Matrix.single ⟨t.1, ht⟩ ⟨(t.1 + 1) % j, Nat.mod_lt _ (by omega)⟩ 1
  else
    Matrix.single ⟨t.1 - j, by omega⟩ ⟨t.1 - j, by omega⟩ 1 -
      Matrix.single ⟨j - 1, by omega⟩ ⟨j - 1, by omega⟩ 1

theorem forwardStaircase_trace_zero (R : Type*) [CommRing R] {j : ℕ} (hj : 2 ≤ j)
    (t : Fin (2 * j - 1)) : (forwardStaircase R j hj t).trace = 0 := by
  dsimp only [forwardStaircase]; split_ifs with ht
  · refine Matrix.trace_single_eq_of_ne _ _ _ fun h ↦ ?_
    have hv := congrArg Fin.val h; dsimp only at hv
    by_cases h1 : t.1 + 1 < j
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · rw [show t.1 + 1 = j by omega, Nat.mod_self] at hv; omega
  · simp [Matrix.trace_sub]

private theorem card_filter_lt_fin {j : ℕ} (k : ℕ) (hk : k ≤ j) :
    (Finset.univ.filter fun r : Fin j ↦ r.1 < k).card = k := by
  have h : (Finset.univ.filter fun r : Fin j ↦ r.1 < k) =
      (Finset.range k).attach.image fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hr ↦ ⟨r.1, hr, Fin.ext rfl⟩, fun ⟨_, hx, hEq⟩ ↦ hEq ▸ hx⟩
  rw [h, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private theorem mul_single_edge {R : Type*} [CommRing R] {j : ℕ} (c : R) (a v r w : Fin j) :
    (c • Matrix.single a v (1 : R)) * Matrix.single r w 1 =
      (if v = r then c else 0) • Matrix.single a w 1 := by
  ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · by_cases hvr : v = r
    · subst hvr; by_cases hxa : x = a <;> by_cases hyw : y = w <;> simp [hxa, hyw, Ne.symm]
    · simp [Matrix.single_apply, hvr]
  · intro m _ hmr; simp [Matrix.single_apply, Ne.symm hmr]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ r))

theorem mul_single_diag {R : Type*} [CommRing R] {j : ℕ} (c : R) (a v k l : Fin j) :
    (c • Matrix.single a v (1 : R)) * (Matrix.single k k 1 - Matrix.single l l 1) =
      (c * ((if v = k then (1 : R) else 0) - (if v = l then 1 else 0))) • Matrix.single a v 1 := by
  rw [mul_sub, mul_single_edge, mul_single_edge]; ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  split_ifs <;> subst_vars <;> simp_all

private def forwardStep (R : Type*) [CommRing R] {j : ℕ} (hj : 2 ≤ j)
    (τ : Equiv.Perm (Fin (2 * j - 1))) : ℕ → R × Fin j
  | 0 => (1, ⟨0, by omega⟩)
  | m + 1 =>
    let prev := forwardStep R hj τ m
    if hm : m < 2 * j - 1 then
      let u := τ ⟨m, hm⟩
      if hu : u.1 < j then
        if prev.2.1 = u.1 then (prev.1, ⟨(u.1 + 1) % j, Nat.mod_lt _ (by omega)⟩) else (0, prev.2)
      else (prev.1 * ((if prev.2.1 = u.1 - j then 1 else 0) -
        (if prev.2.1 = j - 1 then 1 else 0)), prev.2)
    else prev

private theorem orderedMatrixProd_prefix_forward {R : Type*} [CommRing R] {j : ℕ} (hj : 2 ≤ j)
    (τ : Equiv.Perm (Fin (2 * j - 1))) (hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    ∀ (m : ℕ) (hm : 1 ≤ m) (hml : m ≤ 2 * j - 1),
      orderedMatrixProd R j m (fun t ↦ forwardStaircase R j hj (τ ⟨t.1, by omega⟩)) =
        (forwardStep R hj τ m).1 •
          Matrix.single (⟨0, by omega⟩ : Fin j) (forwardStep R hj τ m).2 1 := by
  intro m hm hml; induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [orderedMatrixProd_one]
      have h0 : (⟨(0 : Fin 1).1, by omega⟩ : Fin (2 * j - 1)) = ⟨0, by omega⟩ := rfl
      simp only [h0, hτ0, forwardStep, show (0 : ℕ) < 2 * j - 1 by omega, ↓reduceDIte,
        show (0 : ℕ) < j by omega, ↓reduceIte, one_smul, forwardStaircase]
    · have hprod : orderedMatrixProd R j (m + 1)
          (fun t ↦ forwardStaircase R j hj (τ ⟨t.1, by omega⟩)) =
          orderedMatrixProd R j m (fun t ↦ forwardStaircase R j hj (τ ⟨t.1, by omega⟩)) *
            forwardStaircase R j hj (τ ⟨m, by omega⟩) := by
        simp only [orderedMatrixProd_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
          List.prod_cons, List.prod_nil, mul_one, Fin.val_castSucc, Fin.val_last]
      rw [hprod, ih hmpos (by omega)]
      simp only [forwardStep, show m < 2 * j - 1 by omega, ↓reduceDIte]
      by_cases hu : (τ ⟨m, by omega⟩).1 < j
      · simp only [forwardStaircase, hu, ↓reduceDIte]
        rw [mul_single_edge]
        by_cases hcol : (forwardStep R hj τ m).2.1 = (τ ⟨m, by omega⟩).1
        · have hcol' : (forwardStep R hj τ m).2 = ⟨(τ ⟨m, by omega⟩).1, hu⟩ := Fin.ext hcol
          simp [hcol']
        · simp [hcol, show (forwardStep R hj τ m).2 ≠ ⟨(τ ⟨m, by omega⟩).1, hu⟩ from
            fun h ↦ hcol (congrArg Fin.val h)]
      · simp only [forwardStaircase, hu, ↓reduceDIte]
        rw [mul_single_diag]; congr 2; congr 1 <;> simp [Fin.ext_iff]

private theorem perm_apply_inv {α : Type*} (τ : Equiv.Perm α) (x : α) : τ (τ⁻¹ x) = x :=
  τ.apply_symm_apply x

private def edgePos {j : ℕ} (hj : 2 ≤ j) (τ : Equiv.Perm (Fin (2 * j - 1))) (r : Fin j) :
    Fin (2 * j - 1) := τ⁻¹ ⟨r.1, by omega⟩

private def diagPos {j : ℕ} (hj : 2 ≤ j) (τ : Equiv.Perm (Fin (2 * j - 1))) (k : Fin (j - 1)) :
    Fin (2 * j - 1) := τ⁻¹ ⟨j + k.1, by omega⟩

private def isEdgeOrdered {j : ℕ} (hj : 2 ≤ j) (τ : Equiv.Perm (Fin (2 * j - 1))) : Prop :=
  ∀ r : Fin (j - 1), (edgePos hj τ ⟨r.1, by omega⟩).1 < (edgePos hj τ ⟨r.1 + 1, by omega⟩).1

private def slotOfPos {j : ℕ} (hj : 2 ≤ j) (τ : Equiv.Perm (Fin (2 * j - 1))) (p : ℕ) : Fin j :=
  ⟨((Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < p).card) % j,
    Nat.mod_lt _ (by omega)⟩

private theorem edgePos_mono_of_ordered {j : ℕ} {hj : 2 ≤ j} {τ : Equiv.Perm (Fin (2 * j - 1))}
    (hord : isEdgeOrdered hj τ) {r₁ r₂ : Fin j} (hlt : r₁.1 < r₂.1) :
    (edgePos hj τ r₁).1 < (edgePos hj τ r₂).1 := by
  have hstep : ∀ d a (ha : a + d + 1 < j),
      (edgePos hj τ ⟨a, by omega⟩).1 < (edgePos hj τ ⟨a + d + 1, by omega⟩).1 := by
    intro d; induction d with
    | zero => intro a ha; exact hord ⟨a, by omega⟩
    | succ d ih => intro a ha; exact lt_trans (ih a (by omega)) (hord ⟨a + d + 1, by omega⟩)
  have h := hstep (r₂.1 - r₁.1 - 1) r₁.1 (by have := r₂.2; omega)
  rwa [show (⟨r₁.1, by omega⟩ : Fin j) = r₁ from Fin.ext rfl,
    show (⟨r₁.1 + (r₂.1 - r₁.1 - 1) + 1, by omega⟩ : Fin j) = r₂ from
      Fin.ext (by dsimp only; omega)] at h

private theorem forwardStep_eval_of_ordered {R : Type*} [CommRing R] {j : ℕ} (hj : 2 ≤ j)
    (τ : Equiv.Perm (Fin (2 * j - 1))) (hord : isEdgeOrdered hj τ) :
    ∀ (m : ℕ) (_hm : m ≤ 2 * j - 1),
      (forwardStep R hj τ m).2 = slotOfPos hj τ m ∧
      (forwardStep R hj τ m).1 =
        ∏ k ∈ Finset.univ.filter (fun k : Fin (j - 1) ↦ (diagPos hj τ k).1 < m),
          ((if (slotOfPos hj τ (diagPos hj τ k).1).1 = k.1 then (1 : R) else 0) -
           (if (slotOfPos hj τ (diagPos hj τ k).1).1 = j - 1 then 1 else 0)) := by
  have hcard_lt : ∀ m (hm : m < 2 * j - 1) (u : Fin j), τ ⟨m, hm⟩ = ⟨u.1, by omega⟩ →
      (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m).card = u.1 := by
    intro m hm u hu
    have hpos_u : (edgePos hj τ u).1 = m :=
      congrArg Fin.val (show edgePos hj τ u = ⟨m, hm⟩ by
        dsimp [edgePos]; rw [← hu]; exact τ.symm_apply_apply _)
    have hset : (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m) =
        Finset.univ.filter fun r : Fin j ↦ r.1 < u.1 := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hpos_u]
      refine ⟨fun h ↦ by
        by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · rw [Fin.ext heq] at h; exact lt_irrefl _ h
        · exact lt_asymm h (edgePos_mono_of_ordered hord hgt), edgePos_mono_of_ordered hord⟩
    rw [hset, card_filter_lt_fin u.1 (le_of_lt u.2)]
  intro m hm; induction m with
  | zero => exact ⟨Fin.ext (by simp [forwardStep, slotOfPos]), by simp [forwardStep]⟩
  | succ m ih =>
    obtain ⟨ih_col, ih_val⟩ := ih (by omega)
    simp only [forwardStep, show m < 2 * j - 1 by omega, ↓reduceDIte, ih_col, ih_val]
    by_cases hu : (τ ⟨m, by omega⟩).1 < j
    · let u : Fin j := ⟨(τ ⟨m, by omega⟩).1, hu⟩
      have hu_eq : τ ⟨m, by omega⟩ = ⟨u.1, by omega⟩ := Fin.ext rfl
      have hcard := hcard_lt m (by omega) u hu_eq
      have hcol_m : (slotOfPos hj τ m).1 = u.1 := by simp [slotOfPos, hcard, Nat.mod_eq_of_lt u.2]
      have hpos_u : (edgePos hj τ u).1 = m :=
        congrArg Fin.val (show edgePos hj τ u = ⟨m, by omega⟩ by
          dsimp [edgePos]; rw [← hu_eq]; exact τ.symm_apply_apply _)
      have hins : (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m + 1) =
          insert u (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨fun hlt ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt)).elim Or.inr fun h2 ↦
          Or.inl (Fin.ext (by
            have h1 : edgePos hj τ r = ⟨m, by omega⟩ := Fin.ext h2
            have hv := congrArg (fun z ↦ (τ z).1) h1
            simp only [edgePos, perm_apply_inv] at hv
            exact hv)),
          fun h ↦ h.elim (fun h ↦ by subst h; omega) (fun h ↦ by omega)⟩
      have hdiag_same : (Finset.univ.filter fun k : Fin (j - 1) ↦ (diagPos hj τ k).1 < m + 1) =
          Finset.univ.filter fun k : Fin (j - 1) ↦ (diagPos hj τ k).1 < m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : (diagPos hj τ k).1 ≠ m := fun h ↦ by
          have hv := congrArg (fun z ↦ (τ z).1) (Fin.ext h : diagPos hj τ k = ⟨m, by omega⟩)
          simp only [diagPos, perm_apply_inv] at hv; omega
        omega
      have hcol_m' : (slotOfPos hj τ m).1 = (τ ⟨m, by omega⟩).1 := hcol_m
      simp only [hu, ↓reduceDIte, hcol_m', ↓reduceIte, hdiag_same]
      refine ⟨Fin.ext ?_, trivial⟩
      simp only [slotOfPos]
      rw [hins, Finset.card_insert_of_notMem (by simp [hpos_u]), hcard]
    · let k₀ : Fin (j - 1) := ⟨(τ ⟨m, by omega⟩).1 - j, by omega⟩
      have hk₀_eq : τ ⟨m, by omega⟩ = ⟨j + k₀.1, by omega⟩ := Fin.ext (by dsimp [k₀]; omega)
      have hpos_k : (diagPos hj τ k₀).1 = m :=
        congrArg Fin.val (show diagPos hj τ k₀ = ⟨m, by omega⟩ by
          dsimp [diagPos]; rw [← hk₀_eq]; exact τ.symm_apply_apply _)
      have hedge_same : (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m + 1) =
          Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : (edgePos hj τ r).1 ≠ m := fun h ↦ by
          have hv := congrArg (fun z ↦ (τ z).1) (Fin.ext h : edgePos hj τ r = ⟨m, by omega⟩)
          simp only [edgePos, perm_apply_inv] at hv; omega
        omega
      have hdiag_ins : (Finset.univ.filter fun k : Fin (j - 1) ↦ (diagPos hj τ k).1 < m + 1) =
          insert k₀ (Finset.univ.filter fun k : Fin (j - 1) ↦ (diagPos hj τ k).1 < m) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨fun hlt ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt)).elim Or.inr fun h2 ↦
          Or.inl (Fin.ext (by
            have hv := congrArg (fun z ↦ (τ z).1) (Fin.ext h2 : diagPos hj τ k = ⟨m, by omega⟩)
            simp only [diagPos, perm_apply_inv] at hv; dsimp [k₀] at hv ⊢; omega)),
          fun h ↦ h.elim (fun h ↦ by subst h; omega) (fun h ↦ by omega)⟩
      simp only [hu, ↓reduceDIte, hdiag_ins]
      refine ⟨Fin.ext (by simp only [slotOfPos]; rw [hedge_same]), ?_⟩
      rw [Finset.prod_insert (by simp [hpos_k]), hpos_k, mul_comm]

private theorem forwardStep_zero_of_not_ordered {R : Type*} [CommRing R] {j : ℕ} (hj : 2 ≤ j)
    (τ : Equiv.Perm (Fin (2 * j - 1))) (hnot : ¬ isEdgeOrdered hj τ) :
    (forwardStep R hj τ (2 * j - 1)).1 = 0 := by
  have hzero_prop : ∀ m₁ m₂, m₁ ≤ m₂ → (forwardStep R hj τ m₁).1 = 0 →
      (forwardStep R hj τ m₂).1 = 0 := fun m₁ m₂ hle h0 ↦ by
    induction m₂ with
    | zero => rwa [Nat.le_zero.mp hle] at h0
    | succ m₂ ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact h0
      · have hm0 := ih (Nat.lt_succ_iff.mp hlt); simp only [forwardStep]; split_ifs <;> simp [hm0]
  have hcol_bound : ∀ m : ℕ, (forwardStep R hj τ m).1 = 0 ∨
      ((forwardStep R hj τ m).2.1 =
        (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m).card % j ∧
       ∀ r : Fin j, (edgePos hj τ r).1 < m →
        (Finset.univ.filter fun s : Fin j ↦
          (edgePos hj τ s).1 < (edgePos hj τ r).1).card = r.1) := by
    intro m; induction m with
    | zero => right; simp [forwardStep]
    | succ m ih =>
      rcases ih with h0 | ⟨hcol, hprev⟩
      · exact Or.inl (hzero_prop m (m + 1) (Nat.le_succ m) h0)
      · by_cases hm : m < 2 * j - 1
        · simp only [forwardStep, hm, ↓reduceDIte]
          by_cases hu : (τ ⟨m, hm⟩).1 < j
          · simp only [hu, ↓reduceDIte]
            by_cases heq : (forwardStep R hj τ m).2.1 = (τ ⟨m, hm⟩).1
            · right
              let u : Fin j := ⟨(τ ⟨m, hm⟩).1, hu⟩
              have hu_eq : τ ⟨m, hm⟩ = ⟨u.1, by omega⟩ := Fin.ext rfl
              have hpos_u : (edgePos hj τ u).1 = m :=
                congrArg Fin.val (show edgePos hj τ u = ⟨m, hm⟩ by
                  dsimp [edgePos]; rw [← hu_eq]; exact τ.symm_apply_apply _)
              have hlt_j :
                  (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m).card < j := by
                have hle := Finset.card_le_card (show (Finset.univ.filter fun r : Fin j ↦
                    (edgePos hj τ r).1 < m) ⊆ Finset.univ.erase u from fun r hr ↦
                  Finset.mem_erase.mpr ⟨fun h ↦ by subst h; simp [hpos_u] at hr, Finset.mem_univ _⟩)
                rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
                  Fintype.card_fin] at hle; omega
              have hcard_u :
                  (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m).card = u.1 := by
                rw [Nat.mod_eq_of_lt hlt_j] at hcol; exact hcol.symm.trans heq
              have hins : (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m + 1) =
                  insert u (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m) := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                refine ⟨fun hlt ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt)).elim Or.inr fun h2 ↦
                  Or.inl (Fin.ext (by
                    have h1 : edgePos hj τ r = ⟨m, hm⟩ := Fin.ext h2
                    have hv := congrArg (fun z ↦ (τ z).1) h1
                    simp only [edgePos, perm_apply_inv] at hv
                    exact hv)),
                  fun h ↦ h.elim (fun h ↦ by subst h; omega) (fun h ↦ by omega)⟩
              have hcard_ins : (Finset.univ.filter fun r : Fin j ↦
                  (edgePos hj τ r).1 < m + 1).card = u.1 + 1 := by
                rw [hins, Finset.card_insert_of_notMem (by simp [hpos_u]), hcard_u]
              simp only [heq, ↓reduceIte, hcard_ins]
              refine ⟨rfl, fun r hr ↦
                (lt_or_eq_of_le (Nat.lt_succ_iff.mp hr)).elim (hprev r) fun h2 ↦ ?_⟩
              have hru : r = u := Fin.ext (by
                have h1 : edgePos hj τ r = ⟨m, hm⟩ := Fin.ext h2
                have hv := congrArg (fun z ↦ (τ z).1) h1
                simp only [edgePos, perm_apply_inv] at hv
                exact hv)
              subst hru; rw [hpos_u, hcard_u]
            · exact Or.inl (by simp [heq])
          · right
            have hedge_same : (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m + 1) =
                Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hne : (edgePos hj τ r).1 ≠ m := fun h ↦ by
                have hv := congrArg Fin.val
                  (show (⟨r.1, by omega⟩ : Fin (2 * j - 1)) = τ ⟨m, hm⟩ by
                    have h1 : edgePos hj τ r = ⟨m, hm⟩ := Fin.ext h
                    rw [← h1]; exact (τ.apply_symm_apply _).symm)
                dsimp at hv; omega
              omega
            simp only [hu, ↓reduceDIte, hedge_same]
            refine ⟨hcol, fun r hr ↦ hprev r ?_⟩
            have hr' : r ∈ Finset.univ.filter (fun r : Fin j ↦ (edgePos hj τ r).1 < m) := by
              rw [← hedge_same]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
            exact (Finset.mem_filter.mp hr').2
        · right; simp only [forwardStep, hm, ↓reduceDIte]
          have hedge_same : (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m + 1) =
              Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < m := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := (edgePos hj τ r).2; omega
          rw [hedge_same]; exact ⟨hcol, fun r _ ↦ hprev r (by have := (edgePos hj τ r).2; omega)⟩
  rcases hcol_bound (2 * j - 1) with h0 | ⟨_, hprev⟩
  · exact h0
  · exfalso; apply hnot; intro r
    have hr1 := hprev ⟨r.1, by omega⟩ (edgePos hj τ _).2
    have hr2 := hprev ⟨r.1 + 1, by omega⟩ (edgePos hj τ _).2
    by_contra hge
    have hle := Finset.card_le_card (show (Finset.univ.filter fun s : Fin j ↦
        (edgePos hj τ s).1 < (edgePos hj τ ⟨r.1 + 1, by omega⟩).1) ⊆
        Finset.univ.filter fun s : Fin j ↦
          (edgePos hj τ s).1 < (edgePos hj τ ⟨r.1, by omega⟩).1 from fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)
    rw [hr1, hr2] at hle; dsimp only at hle; omega

private def shiftRightCycle {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < n) : Equiv.Perm (Fin n) :=
  ⟨fun x ↦ if x.1 = b then ⟨a, by omega⟩
     else if h : a ≤ x.1 ∧ x.1 < b then ⟨x.1 + 1, by omega⟩ else x,
   fun x ↦ if x.1 = a then ⟨b, hb⟩
     else if h : a < x.1 ∧ x.1 ≤ b then ⟨x.1 - 1, by have := x.2; omega⟩ else x,
   fun x ↦ by
     have := x.2; apply Fin.ext; dsimp only; split_ifs <;> dsimp only at * <;> omega,
   fun x ↦ by
     have := x.2; apply Fin.ext; dsimp only; split_ifs <;> dsimp only at * <;> omega⟩

private theorem sign_shiftRightCycle {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < n) :
    Equiv.Perm.sign (shiftRightCycle a b hab hb) = (-1 : ℤˣ) ^ (b - a) := by
  have hdiag : ∀ c (hc : c < n), shiftRightCycle (n := n) c c le_rfl hc = 1 := fun c hc ↦ by
    ext x; dsimp only [shiftRightCycle, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
    split_ifs <;> dsimp only at * <;> omega
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rw [hdiag 0 hb, map_one]; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [hdiag (b + 1) hb, map_one]; simp
    · have hfac : shiftRightCycle a (b + 1) hab hb =
          shiftRightCycle a b (by omega) (by omega) *
            Equiv.swap (⟨b, by omega⟩ : Fin n) ⟨b + 1, hb⟩ := by
        ext x; simp only [Equiv.Perm.mul_apply]; dsimp only [shiftRightCycle, Equiv.coe_fn_mk]
        by_cases h1 : x = ⟨b, by omega⟩
        · subst h1; simp [Equiv.swap_apply_left, show a ≤ b by omega]
        · by_cases h2 : x = ⟨b + 1, hb⟩
          · subst h2; simp [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            have hne1 : x.1 ≠ b := fun h ↦ h1 (Fin.ext h)
            have hne2 : x.1 ≠ b + 1 := fun h ↦ h2 (Fin.ext h)
            split_ifs <;> first | rfl | omega
      rw [hfac, map_mul, ih (by omega) (by omega),
        Equiv.Perm.sign_swap (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
        show b + 1 - a = (b - a) + 1 by omega, pow_succ]

private def baseGoodPerm {j : ℕ} (hj : 2 ≤ j) : Equiv.Perm (Fin (2 * j - 1)) :=
  ⟨fun p ↦ if p.1 = 0 then ⟨0, by omega⟩ else if h1 : p.1 = 2 * j - 3 then ⟨j - 1, by omega⟩
     else if h2 : p.1 = 2 * j - 2 then ⟨j, by omega⟩
     else if h3 : p.1 % 2 = 1 then ⟨j + (p.1 + 1) / 2, by have := p.2; omega⟩
     else ⟨p.1 / 2, by have := p.2; omega⟩,
   fun u ↦ if u.1 = 0 then ⟨0, by omega⟩ else if h1 : u.1 = j - 1 then ⟨2 * j - 3, by omega⟩
     else if h2 : u.1 < j then ⟨2 * u.1, by omega⟩
     else if h3 : u.1 = j then ⟨2 * j - 2, by omega⟩
     else ⟨2 * (u.1 - j) - 1, by have := u.2; omega⟩,
   fun p ↦ by
     have hp := p.2; apply Fin.ext; dsimp only
     by_cases h0 : p.1 = 0; · simp [h0]
     simp only [h0, ↓reduceIte]
     by_cases h1 : p.1 = 2 * j - 3; · simp [h1, show j - 1 ≠ 0 by omega]
     simp only [h1, ↓reduceDIte]
     by_cases h2 : p.1 = 2 * j - 2; · simp [h2, show j ≠ 0 by omega, show j ≠ j - 1 by omega]
     simp only [h2, ↓reduceDIte]
     by_cases h3 : p.1 % 2 = 1
     · simp only [h3, ↓reduceDIte, show j + (p.1 + 1) / 2 ≠ 0 by omega,
         show j + (p.1 + 1) / 2 ≠ j - 1 by omega, show ¬ j + (p.1 + 1) / 2 < j by omega,
         show j + (p.1 + 1) / 2 ≠ j by omega, ↓reduceIte, ↓reduceDIte]; omega
     · simp only [h3, ↓reduceDIte, show p.1 / 2 ≠ 0 by omega, show p.1 / 2 ≠ j - 1 by omega,
         show p.1 / 2 < j by omega, ↓reduceIte, ↓reduceDIte]; omega,
   fun u ↦ by
     have hu := u.2; apply Fin.ext; dsimp only
     by_cases h0 : u.1 = 0; · simp [h0]
     simp only [h0, ↓reduceIte]
     by_cases h1 : u.1 = j - 1; · simp [h1, show 2 * j - 3 ≠ 0 by omega]
     simp only [h1, ↓reduceDIte]
     by_cases h2 : u.1 < j
     · simp only [h2, ↓reduceDIte, show 2 * u.1 ≠ 0 by omega, show 2 * u.1 ≠ 2 * j - 3 by omega,
         show 2 * u.1 ≠ 2 * j - 2 by omega, show ¬ (2 * u.1) % 2 = 1 by omega,
         ↓reduceIte, ↓reduceDIte]; omega
     simp only [h2, ↓reduceDIte]
     by_cases h3 : u.1 = j
     · simp [h3, show 2 * j - 2 ≠ 0 by omega, show 2 * j - 2 ≠ 2 * j - 3 by omega]
     · simp only [h3, ↓reduceDIte, show 2 * (u.1 - j) - 1 ≠ 0 by omega,
         show 2 * (u.1 - j) - 1 ≠ 2 * j - 3 by omega, show 2 * (u.1 - j) - 1 ≠ 2 * j - 2 by omega,
         show (2 * (u.1 - j) - 1) % 2 = 1 by omega, ↓reduceIte, ↓reduceDIte]; omega⟩

private def goodPerm {j : ℕ} (hj : 2 ≤ j) (v₀ : Fin j) : Equiv.Perm (Fin (2 * j - 1)) :=
  if hv : v₀.1 = j - 1 then baseGoodPerm hj
  else if hv0 : v₀.1 = 0 then
    baseGoodPerm hj * Equiv.swap ⟨2 * j - 3, by omega⟩ ⟨2 * j - 2, by omega⟩
  else
    baseGoodPerm hj * shiftRightCycle (2 * v₀.1 - 1) (2 * j - 4) (by omega) (by omega)

private theorem goodPerm_props {j : ℕ} (hj : 2 ≤ j) (v₀ : Fin j) :
    goodPerm hj v₀ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
    isEdgeOrdered hj (goodPerm hj v₀) ∧
    (edgePos hj (goodPerm hj v₀) ⟨j - 1, by omega⟩).1 ≤
      (edgePos hj (goodPerm hj v₀) ⟨j - 2, by omega⟩).1 + 2 ∧
    (∀ k : Fin (j - 1), (slotOfPos hj (goodPerm hj v₀) (diagPos hj (goodPerm hj v₀) k).1).1 =
      if k.1 = v₀.1 then j - 1 else k.1) ∧
    Equiv.Perm.sign (goodPerm hj v₀) =
      (if v₀.1 = j - 1 then (1 : ℤˣ) else -1) * Equiv.Perm.sign (baseGoodPerm hj) := by
  have hbase_ep : ∀ r : Fin j, (edgePos hj (baseGoodPerm hj) r).1 =
      if r.1 = 0 then 0 else if r.1 = j - 1 then 2 * j - 3 else 2 * r.1 := fun r ↦ by
    have := r.2; change ((baseGoodPerm hj).symm ⟨r.1, by omega⟩).1 = _
    simp only [baseGoodPerm, Equiv.symm_mk, Equiv.coe_fn_mk]
    split_ifs <;> dsimp only at *
  have hbase_dp : ∀ k : Fin (j - 1), (diagPos hj (baseGoodPerm hj) k).1 =
      if k.1 = 0 then 2 * j - 2 else 2 * k.1 - 1 := fun k ↦ by
    have := k.2; change ((baseGoodPerm hj).symm ⟨j + k.1, by omega⟩).1 = _
    simp only [baseGoodPerm, Equiv.symm_mk, Equiv.coe_fn_mk]
    split_ifs <;> dsimp only at * <;> omega
  by_cases hv : v₀.1 = j - 1
  · have hgp : goodPerm hj v₀ = baseGoodPerm hj := by simp [goodPerm, hv]
    rw [hgp]; simp only [hv, ↓reduceIte, one_mul]
    refine ⟨by simp [baseGoodPerm], fun r ↦ ?_,
      by simp only [hbase_ep]; split_ifs <;> omega, fun k ↦ ?_, trivial⟩
    · have hr := r.2
      change (edgePos hj (baseGoodPerm hj) ⟨r.1, by omega⟩).1 <
        (edgePos hj (baseGoodPerm hj) ⟨r.1 + 1, by omega⟩).1
      rw [hbase_ep, hbase_ep]; dsimp only; split_ifs <;> (try contradiction) <;> omega
    · simp only [slotOfPos, hbase_dp, hbase_ep, show k.1 ≠ j - 1 by omega, ↓reduceIte]
      by_cases hk0 : k.1 = 0
      · have hall : (Finset.univ.filter fun r : Fin j ↦
            (if r.1 = 0 then 0 else if r.1 = j - 1 then 2 * j - 3 else 2 * r.1) < 2 * j - 2) =
            Finset.univ := Finset.filter_true_of_mem fun r _ ↦ by
          have := r.2; split_ifs <;> omega
        simp [hk0, hall]
      · have hfilt : (Finset.univ.filter fun r : Fin j ↦
            (if r.1 = 0 then 0 else if r.1 = j - 1 then 2 * j - 3 else 2 * r.1) < 2 * k.1 - 1) =
            Finset.univ.filter fun r : Fin j ↦ r.1 < k.1 := by
          ext r; have := r.2; have := k.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
        simp only [hk0, ↓reduceIte]
        rw [hfilt, card_filter_lt_fin k.1 (by have := k.2; omega),
          Nat.mod_eq_of_lt (by have := k.2; omega)]
  · by_cases hv0 : v₀.1 = 0
    · let sw := Equiv.swap (⟨2 * j - 3, by omega⟩ : Fin (2 * j - 1)) ⟨2 * j - 2, by omega⟩
      have hgp : goodPerm hj v₀ = baseGoodPerm hj * sw := by
        simp [goodPerm, hv0, sw, show (0 : ℕ) ≠ j - 1 by omega]
      rw [hgp]; simp only [hv, ↓reduceIte]
      have hep : ∀ r : Fin j, (edgePos hj (baseGoodPerm hj * sw) r).1 =
          if r.1 = 0 then 0 else if r.1 = j - 1 then 2 * j - 2 else 2 * r.1 := fun r ↦ by
        have := r.2
        rw [show edgePos hj (baseGoodPerm hj * sw) r = sw (edgePos hj (baseGoodPerm hj) r) by
          simp [edgePos, _root_.mul_inv_rev, sw]]
        have hbe := hbase_ep r
        by_cases hr1 : r.1 = j - 1
        · rw [show edgePos hj (baseGoodPerm hj) r = ⟨2 * j - 3, by omega⟩ from
            Fin.ext (by simp [hbe, hr1, show j - 1 ≠ 0 by omega]), Equiv.swap_apply_left]
          simp [hr1, show j - 1 ≠ 0 by omega]
        · rw [Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; split_ifs at hbe <;> omega)
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; split_ifs at hbe <;> omega)]
          rw [hbe]; split_ifs <;> omega
      have hdp : ∀ k : Fin (j - 1), (diagPos hj (baseGoodPerm hj * sw) k).1 =
          if k.1 = 0 then 2 * j - 3 else 2 * k.1 - 1 := fun k ↦ by
        have := k.2
        rw [show diagPos hj (baseGoodPerm hj * sw) k = sw (diagPos hj (baseGoodPerm hj) k) by
          simp [diagPos, _root_.mul_inv_rev, sw]]
        have hbd := hbase_dp k
        by_cases hk0 : k.1 = 0
        · rw [show diagPos hj (baseGoodPerm hj) k = ⟨2 * j - 2, by omega⟩ from
            Fin.ext (by simp [hbd, hk0]), Equiv.swap_apply_right]; simp [hk0]
        · rw [Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; simp [hk0] at hbd; omega)
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; simp [hk0] at hbd; omega)]
          rw [hbd]; simp [hk0]
      have hsw0 : sw ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
      refine ⟨by rw [Equiv.Perm.mul_apply, hsw0]; simp [baseGoodPerm], fun r ↦ ?_,
        by simp only [hep]; split_ifs <;> omega, fun k ↦ ?_, by
          rw [map_mul, Equiv.Perm.sign_swap
            (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega),
            mul_comm]⟩
      · have hr := r.2
        change (edgePos hj (baseGoodPerm hj * sw) ⟨r.1, by omega⟩).1 <
          (edgePos hj (baseGoodPerm hj * sw) ⟨r.1 + 1, by omega⟩).1
        rw [hep, hep]; dsimp only; split_ifs <;> (try contradiction) <;> omega
      · simp only [slotOfPos, hdp, hep, hv0]
        by_cases hk0 : k.1 = 0
        · have hfilt : (Finset.univ.filter fun r : Fin j ↦
              (if r.1 = 0 then 0 else if r.1 = j - 1 then 2 * j - 2 else 2 * r.1) < 2 * j - 3) =
              Finset.univ.erase ⟨j - 1, by omega⟩ := by
            ext r; have := r.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
              ne_eq, Fin.ext_iff]
            split_ifs <;> constructor <;> intro <;> omega
          simp only [hk0, ↓reduceIte]
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, Nat.mod_eq_of_lt (by omega)]
        · have hfilt : (Finset.univ.filter fun r : Fin j ↦
              (if r.1 = 0 then 0 else if r.1 = j - 1 then 2 * j - 2 else 2 * r.1) < 2 * k.1 - 1) =
              Finset.univ.filter fun r : Fin j ↦ r.1 < k.1 := by
            ext r; have := r.2; have := k.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
          simp only [hk0, ↓reduceIte]
          rw [hfilt, card_filter_lt_fin k.1 (by have := k.2; omega),
            Nat.mod_eq_of_lt (by have := k.2; omega)]
    · let cyc := shiftRightCycle (n := 2 * j - 1) (2 * v₀.1 - 1) (2 * j - 4) (by omega) (by omega)
      have hgp : goodPerm hj v₀ = baseGoodPerm hj * cyc := by
        simp [goodPerm, hv, hv0, cyc]
      rw [hgp]; simp only [hv, ↓reduceIte]
      have hcyc_inv : ∀ x : Fin (2 * j - 1), (cyc⁻¹ x).1 =
          if x.1 = 2 * v₀.1 - 1 then 2 * j - 4
          else if 2 * v₀.1 - 1 < x.1 ∧ x.1 ≤ 2 * j - 4 then x.1 - 1 else x.1 := fun x ↦ by
        change (cyc.symm x).1 = _
        simp only [cyc, shiftRightCycle, Equiv.symm_mk, Equiv.coe_fn_mk]
        split_ifs <;> rfl
      have hep : ∀ r : Fin j, (edgePos hj (baseGoodPerm hj * cyc) r).1 =
          if r.1 = 0 then 0 else if r.1 = j - 1 then 2 * j - 3
          else if v₀.1 ≤ r.1 then 2 * r.1 - 1 else 2 * r.1 := fun r ↦ by
        have := r.2; have := v₀.2
        rw [show edgePos hj (baseGoodPerm hj * cyc) r = cyc⁻¹ (edgePos hj (baseGoodPerm hj) r) by
          simp [edgePos, _root_.mul_inv_rev], hcyc_inv, hbase_ep]
        split_ifs <;> omega
      have hdp : ∀ k : Fin (j - 1), (diagPos hj (baseGoodPerm hj * cyc) k).1 =
          if k.1 = 0 then 2 * j - 2 else if k.1 = v₀.1 then 2 * j - 4
          else if v₀.1 < k.1 then 2 * k.1 - 2 else 2 * k.1 - 1 := fun k ↦ by
        have := k.2; have := v₀.2
        rw [show diagPos hj (baseGoodPerm hj * cyc) k = cyc⁻¹ (diagPos hj (baseGoodPerm hj) k) by
          simp [diagPos, _root_.mul_inv_rev], hcyc_inv, hbase_dp]
        split_ifs <;> omega
      have hc0 : cyc ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by
        have := v₀.2; dsimp only [cyc, shiftRightCycle, Equiv.coe_fn_mk]
        split_ifs <;> (try dsimp only) <;> omega)
      refine ⟨by rw [Equiv.Perm.mul_apply, hc0]; simp [baseGoodPerm], fun r ↦ ?_,
        by have := v₀.2; simp only [hep]; split_ifs <;> omega, fun k ↦ ?_, by
          rw [map_mul, sign_shiftRightCycle, (show Odd ((2 * j - 4) - (2 * v₀.1 - 1)) from
            ⟨j - 2 - v₀.1, by have := v₀.2; omega⟩).neg_one_pow, mul_comm]⟩
      · have hr := r.2; have := v₀.2
        change (edgePos hj (baseGoodPerm hj * cyc) ⟨r.1, by omega⟩).1 <
          (edgePos hj (baseGoodPerm hj * cyc) ⟨r.1 + 1, by omega⟩).1
        rw [hep, hep]; dsimp only; split_ifs <;> (try contradiction) <;> omega
      · simp only [slotOfPos, hdp, hep]
        by_cases hkv : k.1 = v₀.1
        · have hfilt : (Finset.univ.filter fun r : Fin j ↦
              (if r.1 = 0 then 0 else if r.1 = j - 1 then 2 * j - 3
               else if v₀.1 ≤ r.1 then 2 * r.1 - 1 else 2 * r.1) < 2 * j - 4) =
              Finset.univ.erase ⟨j - 1, by omega⟩ := by
            ext r; have := r.2; have := v₀.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
              ne_eq, Fin.ext_iff]
            split_ifs <;> constructor <;> intro <;> omega
          simp only [hkv, hv0, ↓reduceIte]
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Nat.mod_eq_of_lt (by omega)]
        · by_cases hk0 : k.1 = 0
          · have hall : (Finset.univ.filter fun r : Fin j ↦
                (if r.1 = 0 then 0 else if r.1 = j - 1 then 2 * j - 3
                 else if v₀.1 ≤ r.1 then 2 * r.1 - 1 else 2 * r.1) < 2 * j - 2) =
                Finset.univ := Finset.filter_true_of_mem fun r _ ↦ by
              have := r.2; have := v₀.2; split_ifs <;> omega
            simp only [hk0, show (0 : ℕ) ≠ v₀.1 from fun h ↦ hv0 h.symm, ↓reduceIte]
            rw [hall, Finset.card_univ, Fintype.card_fin, Nat.mod_self]
          · have hfilt : (Finset.univ.filter fun r : Fin j ↦
                (if r.1 = 0 then 0 else if r.1 = j - 1 then 2 * j - 3
                 else if v₀.1 ≤ r.1 then 2 * r.1 - 1 else 2 * r.1) <
                (if v₀.1 < k.1 then 2 * k.1 - 2 else 2 * k.1 - 1)) =
                Finset.univ.filter fun r : Fin j ↦ r.1 < k.1 := by
              ext r; have := r.2; have := k.2; have := v₀.2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
            simp only [hk0, hkv, ↓reduceIte]
            rw [hfilt, card_filter_lt_fin k.1 (by have := k.2; omega),
              Nat.mod_eq_of_lt (by have := k.2; omega)]

private theorem diagPos_bracket_of_ordered {j : ℕ} {hj : 2 ≤ j} {τ : Equiv.Perm (Fin (2 * j - 1))}
    (hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩) (hord : isEdgeOrdered hj τ) (k : Fin (j - 1)) :
    let s := slotOfPos hj τ (diagPos hj τ k).1
    if s.1 = 0 then (edgePos hj τ ⟨j - 1, by omega⟩).1 < (diagPos hj τ k).1
    else (edgePos hj τ ⟨s.1 - 1, by omega⟩).1 < (diagPos hj τ k).1 ∧
         (diagPos hj τ k).1 < (edgePos hj τ s).1 := by
  dsimp only
  have hp0 : (edgePos hj τ ⟨0, by omega⟩).1 = 0 :=
    congrArg Fin.val (show edgePos hj τ ⟨0, by omega⟩ = ⟨0, by omega⟩ by
      dsimp [edgePos]; exact τ.symm_apply_eq.mpr hτ0.symm)
  have hne_e : ∀ r : Fin j, (edgePos hj τ r).1 ≠ (diagPos hj τ k).1 := fun r h ↦ by
    have hv := congrArg (fun x ↦ (τ x).1) (Fin.ext h : edgePos hj τ r = diagPos hj τ k)
    simp only [edgePos, diagPos, perm_apply_inv] at hv; omega
  have hdown : ∀ s : Fin j, (edgePos hj τ s).1 < (diagPos hj τ k).1 →
      ∀ t : Fin j, t.1 ≤ s.1 → (edgePos hj τ t).1 < (diagPos hj τ k).1 := fun s hs t ht ↦
    (eq_or_lt_of_le ht).elim (fun h ↦ Fin.ext h ▸ hs)
      (fun h ↦ lt_trans (edgePos_mono_of_ordered hord h) hs)
  have hpos_c :
      0 < (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < (diagPos hj τ k).1).card :=
    Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hp0]; exact Nat.pos_of_ne_zero (fun h ↦ hne_e ⟨0, by omega⟩ (hp0.trans h.symm))⟩⟩
  have hle_c :
      (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < (diagPos hj τ k).1).card ≤ j :=
    (Finset.card_le_univ _).trans (by simp)
  split_ifs with hs0
  · have hc :
        (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < (diagPos hj τ k).1).card = j :=
      (eq_or_lt_of_le hle_c).resolve_right fun h ↦ by
        simp only [slotOfPos, Nat.mod_eq_of_lt h] at hs0; omega
    have hall : (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < (diagPos hj τ k).1) =
        Finset.univ := Finset.eq_univ_of_card _ (by rw [hc, Fintype.card_fin])
    have hmem : (⟨j - 1, by omega⟩ : Fin j) ∈
        Finset.univ.filter (fun r : Fin j ↦ (edgePos hj τ r).1 < (diagPos hj τ k).1) := by
      rw [hall]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hmem).2
  · have hlt_c :
        (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < (diagPos hj τ k).1).card < j :=
      (eq_or_lt_of_le hle_c).resolve_left fun h ↦ hs0 (by simp only [slotOfPos, h, Nat.mod_self])
    have hcs : (Finset.univ.filter fun r : Fin j ↦ (edgePos hj τ r).1 < (diagPos hj τ k).1).card =
        (slotOfPos hj τ (diagPos hj τ k).1).1 := by
      simp only [slotOfPos, Nat.mod_eq_of_lt hlt_c]
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hle2 := Finset.card_le_card (show (Finset.univ.filter fun r : Fin j ↦
          (edgePos hj τ r).1 < (diagPos hj τ k).1) ⊆ Finset.univ.filter fun r : Fin j ↦
            r.1 < (slotOfPos hj τ (diagPos hj τ k).1).1 - 1 from fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        by_contra hge
        have := hdown r hr ⟨(slotOfPos hj τ (diagPos hj τ k).1).1 - 1, by omega⟩
          (by dsimp only; omega)
        omega)
      rw [card_filter_lt_fin _ (by omega)] at hle2; omega
    · by_contra hle
      have hgt : (edgePos hj τ (slotOfPos hj τ (diagPos hj τ k).1)).1 < (diagPos hj τ k).1 :=
        lt_of_le_of_ne (not_lt.mp hle) (hne_e _)
      have hle2 := Finset.card_le_card (show (Finset.univ.filter fun r : Fin j ↦
          r.1 < (slotOfPos hj τ (diagPos hj τ k).1).1 + 1) ⊆ Finset.univ.filter fun r : Fin j ↦
            (edgePos hj τ r).1 < (diagPos hj τ k).1 from fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact hdown _ hgt r (Nat.lt_succ_iff.mp hr))
      rw [card_filter_lt_fin _ (by omega)] at hle2; omega

/-- **Forward Staircase Nonvanishing**: for every commutative ring `R` and $j \ge 2$,
`alternatingTraceForm R j (2 * j - 1) (forwardStaircase R j hj) = ± j (2j - 1)`
(`\label{thm:br-fsw-staircase}`). -/
theorem alternatingTraceForm_forwardStaircase (R : Type*) [CommRing R] {j : ℕ} (hj : 2 ≤ j) :
    ∃ ε : ℤˣ, alternatingTraceForm R j (2 * j - 1) (forwardStaircase R j hj) =
      (ε : ℤ) • ((j * (2 * j - 1) : ℕ) : R) := by
  classical
  let X := forwardStaircase R j hj
  let rot := finRotate (2 * j - 1)
  have hrot_sign : Equiv.Perm.sign rot = 1 := by
    have h2 : Equiv.Perm.sign (finRotate (2 * j - 1)) = (-1 : ℤˣ) ^ (2 * j - 2) := by
      obtain ⟨m, hm⟩ : ∃ m, 2 * j - 1 = m + 1 := ⟨2 * j - 2, by omega⟩
      rw [hm, sign_finRotate, Nat.add_sub_cancel]; congr 1; omega
    have hev : Even (2 * j - 2) := ⟨j - 1, by omega⟩
    exact h2.trans hev.neg_one_pow
  have hcyc : ∀ (σ : Equiv.Perm (Fin (2 * j - 1))) (k : ℕ),
      Matrix.trace (orderedMatrixProd R j (2 * j - 1) (X ∘ ⇑(σ * rot ^ k))) =
        Matrix.trace (orderedMatrixProd R j (2 * j - 1) (X ∘ σ)) := fun σ k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact (trace_orderedMatrixProd_finRotate R j (2 * j - 1) (X ∘ ⇑(σ * rot ^ k))).trans ih
  let S₀ : Finset (Equiv.Perm (Fin (2 * j - 1))) :=
    Finset.univ.filter fun τ ↦ τ ⟨0, by omega⟩ = ⟨0, by omega⟩
  have hred : alternatingTraceForm R j (2 * j - 1) X =
      ((2 * j - 1 : ℕ) : R) * ∑ τ ∈ S₀,
        ((Equiv.Perm.sign τ : ℤ) : R) *
          Matrix.trace (orderedMatrixProd R j (2 * j - 1) (X ∘ τ)) := by
    rw [alternatingTraceForm_apply]
    let e : S₀ × Fin (2 * j - 1) ≃ Equiv.Perm (Fin (2 * j - 1)) :=
      { toFun := fun p ↦ p.1.1 * rot ^ p.2.1
        invFun := fun σ ↦
          let k : Fin (2 * j - 1) := ⟨(2 * j - 1 - (σ⁻¹ ⟨0, by omega⟩).1) % (2 * j - 1),
            Nat.mod_lt _ (by omega)⟩
          (⟨σ * (rot ^ k.1)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Equiv.Perm.mul_apply]
            have hinv : ((rot ^ k.1)⁻¹ ⟨0, by omega⟩) = σ⁻¹ ⟨0, by omega⟩ := by
              apply (rot ^ k.1).injective
              change (rot ^ k.1 * (rot ^ k.1)⁻¹) _ = _
              rw [mul_inv_cancel, Equiv.Perm.one_apply]
              apply Fin.ext; rw [finRotate_pow_apply (2 * j - 1) (by omega)]; dsimp only [k]
              rcases Nat.eq_zero_or_pos (σ⁻¹ ⟨0, by omega⟩).1 with h0 | hpos
              · simp
              · have hlt_m : 2 * j - 1 - (σ⁻¹ ⟨0, by omega⟩).1 < 2 * j - 1 := by omega
                rw [Nat.mod_eq_of_lt hlt_m,
                  show (σ⁻¹ ⟨0, by omega⟩).1 + (2 * j - 1 - (σ⁻¹ ⟨0, by omega⟩).1) =
                    2 * j - 1 by omega, Nat.mod_self]
            rw [hinv]; exact σ.apply_symm_apply _⟩⟩, k)
        left_inv := fun ⟨⟨τ, hτ⟩, k⟩ ↦ by
          have hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := (Finset.mem_filter.mp hτ).2
          have hpos : ((τ * rot ^ k.1)⁻¹ ⟨0, by omega⟩).1 = (2 * j - 1 - k.1) % (2 * j - 1) := by
            have h1 : (rot ^ k.1) ((τ * rot ^ k.1)⁻¹ ⟨0, by omega⟩) = ⟨0, by omega⟩ := by
              rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply,
                show τ⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩ from τ.injective (by simp [hτ0])]
              change (rot ^ k.1 * (rot ^ k.1)⁻¹) _ = _; rw [mul_inv_cancel]; rfl
            have h2 := congrArg Fin.val h1
            rw [finRotate_pow_apply (2 * j - 1) (by omega)] at h2; dsimp only at h2
            rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
            · have hτ0' : τ⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
                τ.injective (by rw [perm_apply_inv, hτ0])
              simp [hk0, hτ0']
            · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h2
              have hlt := ((τ * rot ^ k.1)⁻¹ ⟨0, by omega⟩).2
              have hklt := k.2
              have hq1 : q = 1 := by nlinarith
              rw [hq1, mul_one] at hq
              rw [Nat.mod_eq_of_lt (show 2 * j - 1 - k.1 < 2 * j - 1 by omega)]; omega
          have hk_eq : (⟨(2 * j - 1 - ((τ * rot ^ k.1)⁻¹ ⟨0, by omega⟩).1) % (2 * j - 1),
              Nat.mod_lt _ (by omega)⟩ : Fin (2 * j - 1)) = k := by
            apply Fin.ext; dsimp only; rw [hpos]
            rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
            · simp [hk0]
            · rw [Nat.mod_eq_of_lt (show 2 * j - 1 - k.1 < 2 * j - 1 by omega),
                show 2 * j - 1 - (2 * j - 1 - k.1) = k.1 by omega, Nat.mod_eq_of_lt k.2]
          have hk_val : (2 * j - 1 - ((τ * rot ^ k.1)⁻¹ ⟨0, by omega⟩).1) % (2 * j - 1) = k.1 :=
            congrArg Fin.val hk_eq
          exact Prod.ext (Subtype.ext (by dsimp only; rw [hk_val, mul_inv_cancel_right])) hk_eq
        right_inv := fun σ ↦ by dsimp only; rw [inv_mul_cancel_right] }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hconst : ∀ τ : S₀, (∑ k : Fin (2 * j - 1), ((Equiv.Perm.sign (τ.1 * rot ^ k.1) : ℤ) : R) *
          Matrix.trace (orderedMatrixProd R j (2 * j - 1) (X ∘ ⇑(τ.1 * rot ^ k.1)))) =
        ((2 * j - 1 : ℕ) : R) * (((Equiv.Perm.sign τ.1 : ℤ) : R) *
          Matrix.trace (orderedMatrixProd R j (2 * j - 1) (X ∘ τ.1))) := fun τ ↦ by
      simp_rw [map_mul, map_pow, hrot_sign, one_pow, mul_one, hcyc, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [show ∀ p : S₀ × Fin (2 * j - 1), e p = p.1.1 * rot ^ p.2.1 from fun _ ↦ rfl,
      show ∀ σ : Equiv.Perm (Fin (2 * j - 1)),
        (Equiv.Perm.sign σ) • Matrix.trace (orderedMatrixProd R j (2 * j - 1) (X ∘ σ)) =
          ((Equiv.Perm.sign σ : ℤ) : R) *
            Matrix.trace (orderedMatrixProd R j (2 * j - 1) (X ∘ σ)) from
        fun _ ↦ by simp [Units.smul_def, zsmul_eq_mul],
      hconst, ← Finset.mul_sum]
    rw [← Finset.sum_attach S₀]
    rfl
  let F (τ : Equiv.Perm (Fin (2 * j - 1))) : R :=
    ((Equiv.Perm.sign τ : ℤ) : R) * ∏ k : Fin (j - 1),
      ((if (slotOfPos hj τ (diagPos hj τ k).1).1 = k.1 then (1 : R) else 0) -
       (if (slotOfPos hj τ (diagPos hj τ k).1).1 = j - 1 then 1 else 0))
  have htr_eval : ∀ τ ∈ S₀,
      Matrix.trace (orderedMatrixProd R j (2 * j - 1) (X ∘ τ)) =
        if isEdgeOrdered hj τ then ∏ k : Fin (j - 1),
          ((if (slotOfPos hj τ (diagPos hj τ k).1).1 = k.1 then (1 : R) else 0) -
           (if (slotOfPos hj τ (diagPos hj τ k).1).1 = j - 1 then 1 else 0)) else 0 := fun τ hτ ↦ by
    have hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := (Finset.mem_filter.mp hτ).2
    have hprod :=
      orderedMatrixProd_prefix_forward (R := R) hj τ hτ0 (2 * j - 1) (by omega) le_rfl
    rw [show (fun t : Fin (2 * j - 1) ↦ forwardStaircase R j hj (τ ⟨t.1, by omega⟩)) =
      X ∘ τ from rfl] at hprod
    rw [hprod, Matrix.trace_smul, smul_eq_mul]
    split_ifs with hord
    · obtain ⟨hcol, hval⟩ := forwardStep_eval_of_ordered (R := R) hj τ hord (2 * j - 1) le_rfl
      have hcol0 : (forwardStep R hj τ (2 * j - 1)).2 = ⟨0, by omega⟩ := by
        rw [hcol]; apply Fin.ext; simp only [slotOfPos]
        rw [Finset.filter_true_of_mem fun r _ ↦ (edgePos hj τ r).2]; simp
      rw [hcol0, Matrix.trace_single_eq_same, mul_one, hval,
        Finset.filter_true_of_mem fun k _ ↦ (diagPos hj τ k).2]
    · rw [forwardStep_zero_of_not_ordered (R := R) hj τ hord, zero_mul]
  let S_nz := S₀.filter fun τ ↦ isEdgeOrdered hj τ ∧ ∀ k : Fin (j - 1),
    (slotOfPos hj τ (diagPos hj τ k).1).1 = k.1 ∨ (slotOfPos hj τ (diagPos hj τ k).1).1 = j - 1
  have hsum_nz : (∑ τ ∈ S₀, ((Equiv.Perm.sign τ : ℤ) : R) *
        Matrix.trace (orderedMatrixProd R j (2 * j - 1) (X ∘ τ))) = ∑ τ ∈ S_nz, F τ := by
    have hsub : S_nz ⊆ S₀ := Finset.filter_subset _ S₀
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      simp only [htr_eval τ (Finset.mem_filter.mp hτ).1,
        (Finset.mem_filter.mp hτ).2.1, ↓reduceIte, F]
    · intro τ hτ hnot; rw [htr_eval τ hτ]; split_ifs with hord
      · have hex : ∃ k : Fin (j - 1), (slotOfPos hj τ (diagPos hj τ k).1).1 ≠ k.1 ∧
            (slotOfPos hj τ (diagPos hj τ k).1).1 ≠ j - 1 := by
          by_contra hall; push Not at hall
          exact hnot (Finset.mem_filter.mpr ⟨hτ, hord, fun k ↦
            by_cases Or.inl (fun h ↦ Or.inr (hall k h))⟩)
        obtain ⟨k, hk1, hk2⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk1, hk2]), mul_zero]
      · rw [mul_zero]
  let S_multi := S_nz.filter fun τ ↦
    (edgePos hj τ ⟨j - 2, by omega⟩).1 + 2 < (edgePos hj τ ⟨j - 1, by omega⟩).1
  let S_good := S_nz.filter fun τ ↦
    ¬ ((edgePos hj τ ⟨j - 2, by omega⟩).1 + 2 < (edgePos hj τ ⟨j - 1, by omega⟩).1)
  have hmulti_zero : ∑ τ ∈ S_multi, F τ = 0 := by
    let p₁ (τ : Equiv.Perm (Fin (2 * j - 1))) : Fin (2 * j - 1) :=
      if h : (edgePos hj τ ⟨j - 2, by omega⟩).1 + 2 < (edgePos hj τ ⟨j - 1, by omega⟩).1 then
        ⟨(edgePos hj τ ⟨j - 2, by omega⟩).1 + 1,
          by have := (edgePos hj τ ⟨j - 1, by omega⟩).2; omega⟩
      else ⟨0, by omega⟩
    let p₂ (τ : Equiv.Perm (Fin (2 * j - 1))) : Fin (2 * j - 1) :=
      if h : (edgePos hj τ ⟨j - 2, by omega⟩).1 + 2 < (edgePos hj τ ⟨j - 1, by omega⟩).1 then
        ⟨(edgePos hj τ ⟨j - 2, by omega⟩).1 + 2,
          by have := (edgePos hj τ ⟨j - 1, by omega⟩).2; omega⟩
      else ⟨0, by omega⟩
    let sw (τ : Equiv.Perm (Fin (2 * j - 1))) := τ * Equiv.swap (p₁ τ) (p₂ τ)
    have hsw_prop : ∀ τ ∈ S_multi, sw τ ∈ S_multi ∧ sw (sw τ) = τ ∧
        Equiv.Perm.sign (sw τ) = -Equiv.Perm.sign τ ∧
        ∀ k : Fin (j - 1), slotOfPos hj (sw τ) (diagPos hj (sw τ) k).1 =
          slotOfPos hj τ (diagPos hj τ k).1 := by
      intro τ hτ
      have hτ_nz := (Finset.mem_filter.mp hτ).1
      have hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hτ_nz).1).2
      have hord := (Finset.mem_filter.mp hτ_nz).2.1
      have hslot_ok := (Finset.mem_filter.mp hτ_nz).2.2
      have hgap : (edgePos hj τ ⟨j - 2, by omega⟩).1 + 2 < (edgePos hj τ ⟨j - 1, by omega⟩).1 :=
        (Finset.mem_filter.mp hτ).2
      have hp_ne : p₁ τ ≠ p₂ τ := fun h ↦ by have := congrArg Fin.val h; simp [p₁, p₂, hgap] at this
      have hr_cases : ∀ r : Fin j,
          (edgePos hj τ r).1 ≤ (edgePos hj τ ⟨j - 2, by omega⟩).1 ∨
            (edgePos hj τ ⟨j - 1, by omega⟩).1 ≤ (edgePos hj τ r).1 := fun r ↦ by
        have := r.2
        rcases lt_trichotomy r.1 (j - 2) with hlt | heq | hgt
        · exact Or.inl (le_of_lt (edgePos_mono_of_ordered hord (r₂ := ⟨j - 2, by omega⟩) hlt))
        · exact Or.inl (le_of_eq (congrArg (fun x ↦ (edgePos hj τ x).1) (Fin.ext heq)))
        · exact Or.inr (le_of_eq (congrArg (fun x ↦ (edgePos hj τ x).1)
            (Fin.ext (by dsimp only; omega))).symm)
      have hedge_fix : ∀ r : Fin j, edgePos hj (sw τ) r = edgePos hj τ r := fun r ↦ by
        have hne1 : edgePos hj τ r ≠ p₁ τ := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [p₁, hgap, ↓reduceDIte] at hv
          rcases hr_cases r with hle | hge <;> omega
        have hne2 : edgePos hj τ r ≠ p₂ τ := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [p₂, hgap, ↓reduceDIte] at hv
          rcases hr_cases r with hle | hge <;> omega
        rw [show edgePos hj (sw τ) r = Equiv.swap (p₁ τ) (p₂ τ) (edgePos hj τ r) by
          simp [edgePos, sw, _root_.mul_inv_rev], Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hslot_same : ∀ k : Fin (j - 1),
          slotOfPos hj (sw τ) (diagPos hj (sw τ) k).1 = slotOfPos hj τ (diagPos hj τ k).1 := by
        intro k
        rw [show diagPos hj (sw τ) k = Equiv.swap (p₁ τ) (p₂ τ) (diagPos hj τ k) by
          simp [diagPos, sw, _root_.mul_inv_rev]]
        apply Fin.ext; simp only [slotOfPos, hedge_fix]
        by_cases h1 : diagPos hj τ k = p₁ τ
        · rw [h1, Equiv.swap_apply_left]; congr 1; congr 1; ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₁, p₂, hgap, ↓reduceDIte]
          rcases hr_cases r with hle | hge <;> omega
        · by_cases h2 : diagPos hj τ k = p₂ τ
          · rw [h2, Equiv.swap_apply_right]; congr 1; congr 1; ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₁, p₂, hgap, ↓reduceDIte]
            rcases hr_cases r with hle | hge <;> omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have h0_ne1 : (⟨0, by omega⟩ : Fin (2 * j - 1)) ≠ p₁ τ := fun h ↦ by
        have hv := congrArg Fin.val h; simp only [p₁, hgap, ↓reduceDIte] at hv; omega
      have h0_ne2 : (⟨0, by omega⟩ : Fin (2 * j - 1)) ≠ p₂ τ := fun h ↦ by
        have hv := congrArg Fin.val h; simp only [p₂, hgap, ↓reduceDIte] at hv; omega
      refine ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [sw, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne h0_ne1 h0_ne2, hτ0]⟩,
          fun r ↦ by simp only [hedge_fix]; exact hord r,
          fun k ↦ by rw [hslot_same k]; exact hslot_ok k⟩, by simp only [hedge_fix]; exact hgap⟩,
        by simp only [sw, show p₁ (sw τ) = p₁ τ by simp only [p₁, hedge_fix],
            show p₂ (sw τ) = p₂ τ by simp only [p₂, hedge_fix],
            mul_assoc, Equiv.swap_mul_self, mul_one],
        by simp only [sw, map_mul, Equiv.Perm.sign_swap hp_ne, mul_neg, mul_one], hslot_same⟩
    let _ : LinearOrder (Equiv.Perm (Fin (2 * j - 1))) := linearOrderOfSTO WellOrderingRel
    let S_lt := S_multi.filter fun τ ↦ τ < sw τ
    have hne_sw : ∀ τ ∈ S_multi, sw τ ≠ τ := fun τ hτ h ↦ by
      have h3 : Equiv.Perm.sign (sw τ) = -Equiv.Perm.sign τ := (hsw_prop τ hτ).2.2.1
      rw [h] at h3
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2 <;>
        (rw [h2] at h3; revert h3; decide)
    have hgt_eq : S_multi.filter (fun τ ↦ ¬ τ < sw τ) = S_lt.image sw := by
      ext τ; simp only [S_lt, Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨hτ, hnot⟩ ↦ ⟨sw τ, ⟨(hsw_prop τ hτ).1,
          (hsw_prop τ hτ).2.1.symm ▸ lt_of_le_of_ne (not_lt.mp hnot) (hne_sw τ hτ)⟩,
          (hsw_prop τ hτ).2.1⟩,
        fun ⟨σ, ⟨hσ, hlt⟩, hEq⟩ ↦ hEq ▸ ⟨(hsw_prop σ hσ).1,
          not_lt.mpr (le_of_lt ((hsw_prop σ hσ).2.1.symm ▸ hlt))⟩⟩
    rw [← Finset.sum_filter_add_sum_filter_not S_multi (fun τ ↦ τ < sw τ), hgt_eq,
      Finset.sum_image (fun a ha b hb hab ↦ by
        rw [← (hsw_prop a (Finset.mem_filter.mp ha).1).2.1,
          ← (hsw_prop b (Finset.mem_filter.mp hb).1).2.1, hab]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    obtain ⟨_, _, hsign, hslot⟩ := hsw_prop τ (Finset.mem_filter.mp hτ).1
    simp only [F, hsign, hslot, Units.val_neg, Int.cast_neg, neg_mul, add_neg_cancel]
  have hgood_eval : ∀ v₀ : Fin j, goodPerm hj v₀ ∈ S_good ∧
      F (goodPerm hj v₀) = ((Equiv.Perm.sign (baseGoodPerm hj) : ℤ) : R) := fun v₀ ↦ by
    obtain ⟨h0, hord, hnogap, hslot, hsign⟩ := goodPerm_props hj v₀
    refine ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          hord, fun k ↦ by rw [hslot k]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]⟩,
      not_lt.mpr hnogap⟩, ?_⟩
    simp only [F, hsign, hslot]
    by_cases hv : v₀.1 = j - 1
    · simp only [hv, ↓reduceIte, one_mul]
      rw [Finset.prod_eq_one fun k _ ↦ by simp [show k.1 ≠ j - 1 by omega], mul_one]
    · simp only [hv, ↓reduceIte, neg_mul, one_mul, Units.val_neg, Int.cast_neg]
      let kv : Fin (j - 1) := ⟨v₀.1, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kv)]
      have hkv : ((if (if kv.1 = v₀.1 then j - 1 else kv.1) = kv.1 then (1 : R) else 0) -
          (if (if kv.1 = v₀.1 then j - 1 else kv.1) = j - 1 then 1 else 0)) = -1 := by
        simp [kv, Ne.symm hv]
      have hrest : ∏ k ∈ Finset.univ.erase kv,
          ((if (if k.1 = v₀.1 then j - 1 else k.1) = k.1 then (1 : R) else 0) -
           (if (if k.1 = v₀.1 then j - 1 else k.1) = j - 1 then 1 else 0)) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          have hne : k.1 ≠ v₀.1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
          simp [hne, show k.1 ≠ j - 1 by omega]
      rw [hkv, hrest]; ring
  have huniq : ∀ π₁ ∈ S_good, ∀ π₂ ∈ S_good,
      (∀ k : Fin (j - 1), slotOfPos hj π₁ (diagPos hj π₁ k).1 =
        slotOfPos hj π₂ (diagPos hj π₂ k).1) → π₁ = π₂ := by
    intro π₁ h1 π₂ h2 hsame
    let key (π : Equiv.Perm (Fin (2 * j - 1))) (x : Fin (2 * j - 1)) : ℕ :=
      if hx : x.1 < j then 2 * x.1
      else let s := (slotOfPos hj π (diagPos hj π ⟨x.1 - j, by omega⟩).1).1
           if s = 0 then 2 * j else 2 * s - 1
    have hkey_lt : ∀ π ∈ S_good, ∀ x y : Fin (2 * j - 1),
        (π⁻¹ x).1 < (π⁻¹ y).1 ↔ key π x < key π y := by
      intro π hπ x y
      have hπ_nz := (Finset.mem_filter.mp hπ).1
      have hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hπ_nz).1).2
      have hπ_ord := (Finset.mem_filter.mp hπ_nz).2.1
      have hπ_ok := (Finset.mem_filter.mp hπ_nz).2.2
      have hπ_gap : (edgePos hj π ⟨j - 1, by omega⟩).1 ≤ (edgePos hj π ⟨j - 2, by omega⟩).1 + 2 :=
        not_lt.mp (Finset.mem_filter.mp hπ).2
      have hslot_diag_inj : ∀ k₁ k₂ : Fin (j - 1),
          slotOfPos hj π (diagPos hj π k₁).1 = slotOfPos hj π (diagPos hj π k₂).1 → k₁ = k₂ := by
        intro k₁ k₂ hs_eq
        rcases hπ_ok k₁ with h1' | h1' <;> rcases hπ_ok k₂ with h2' | h2'
        · exact Fin.ext (by have := congrArg Fin.val hs_eq; omega)
        · exfalso; have := congrArg Fin.val hs_eq; omega
        · exfalso; have := congrArg Fin.val hs_eq; omega
        · have hbr1 := diagPos_bracket_of_ordered hπ0 hπ_ord k₁
          have hbr2 := diagPos_bracket_of_ordered hπ0 hπ_ord k₂
          have hs1 : slotOfPos hj π (diagPos hj π k₁).1 = ⟨j - 1, by omega⟩ := Fin.ext h1'
          have hs2 : slotOfPos hj π (diagPos hj π k₂).1 = ⟨j - 1, by omega⟩ := Fin.ext h2'
          simp only [hs1, hs2, Fin.val_mk, show j - 1 ≠ 0 by omega, ↓reduceIte,
            show j - 1 - 1 = j - 2 by omega] at hbr1 hbr2
          have hv := congrArg (fun z ↦ (π z).1)
            (Fin.ext (by omega) : diagPos hj π k₁ = diagPos hj π k₂)
          simp only [diagPos, perm_apply_inv] at hv
          exact Fin.ext (by omega)
      have hkey_inj : Function.Injective (key π) := fun a b hab ↦ by
        dsimp only [key] at hab; split_ifs at hab with ha hb
        · exact Fin.ext (by omega)
        all_goals try omega
        · have hk := hslot_diag_inj ⟨a.1 - j, by omega⟩ ⟨b.1 - j, by omega⟩ (Fin.ext (by omega))
          have := congrArg Fin.val hk; dsimp only at this; exact Fin.ext (by omega)
        · have hk := hslot_diag_inj ⟨a.1 - j, by omega⟩ ⟨b.1 - j, by omega⟩ (Fin.ext (by omega))
          have := congrArg Fin.val hk; dsimp only at this; exact Fin.ext (by omega)
      have hdir : ∀ a b : Fin (2 * j - 1), key π a < key π b → (π⁻¹ a).1 < (π⁻¹ b).1 :=
        fun a b hlt ↦ by
        dsimp only [key] at hlt
        by_cases ha : a.1 < j <;> by_cases hb : b.1 < j
        · simp only [ha, hb, ↓reduceDIte] at hlt
          have ha_eq : π⁻¹ a = edgePos hj π ⟨a.1, ha⟩ := congrArg (fun z ↦ π⁻¹ z) (Fin.ext rfl)
          have hb_eq : π⁻¹ b = edgePos hj π ⟨b.1, hb⟩ := congrArg (fun z ↦ π⁻¹ z) (Fin.ext rfl)
          rw [ha_eq, hb_eq]
          exact edgePos_mono_of_ordered hπ_ord (r₁ := ⟨a.1, ha⟩) (r₂ := ⟨b.1, hb⟩)
            (by dsimp only; omega)
        · simp only [ha, hb, ↓reduceDIte] at hlt
          have hbr := diagPos_bracket_of_ordered hπ0 hπ_ord ⟨b.1 - j, by omega⟩
          dsimp only at hbr
          have ha_eq : π⁻¹ a = edgePos hj π ⟨a.1, ha⟩ := congrArg (fun z ↦ π⁻¹ z) (Fin.ext rfl)
          have hb_eq : π⁻¹ b = diagPos hj π ⟨b.1 - j, by omega⟩ :=
            congrArg (fun z ↦ π⁻¹ z) (Fin.ext (by dsimp only; omega))
          rw [ha_eq, hb_eq]
          split_ifs at hlt hbr with hs0
          · rcases eq_or_lt_of_le (show a.1 ≤ j - 1 by omega) with ha' | ha'
            · rwa [show (⟨a.1, ha⟩ : Fin j) = ⟨j - 1, by omega⟩ from Fin.ext ha']
            · exact lt_trans (edgePos_mono_of_ordered hπ_ord (by dsimp only; omega)) hbr
          · set sb := slotOfPos hj π (diagPos hj π ⟨b.1 - j, by omega⟩).1
            rcases eq_or_lt_of_le (show a.1 ≤ sb.1 - 1 by omega) with ha' | ha'
            · rw [show (⟨a.1, ha⟩ : Fin j) = ⟨_, by omega⟩ from Fin.ext ha']; exact hbr.1
            · exact lt_trans (edgePos_mono_of_ordered hπ_ord (by dsimp only; omega)) hbr.1
        · simp only [ha, hb, ↓reduceDIte] at hlt
          have hbr := diagPos_bracket_of_ordered hπ0 hπ_ord ⟨a.1 - j, by omega⟩; dsimp only at hbr
          have ha_eq : π⁻¹ a = diagPos hj π ⟨a.1 - j, by omega⟩ :=
            congrArg (fun z ↦ π⁻¹ z) (Fin.ext (by dsimp only; omega))
          have hb_eq : π⁻¹ b = edgePos hj π ⟨b.1, hb⟩ := congrArg (fun z ↦ π⁻¹ z) (Fin.ext rfl)
          rw [ha_eq, hb_eq]; split_ifs at hlt hbr with hs0
          · omega
          · set sa := slotOfPos hj π (diagPos hj π ⟨a.1 - j, by omega⟩).1
            rcases eq_or_lt_of_le (show sa.1 ≤ b.1 by omega) with hb' | hb'
            · rw [show (⟨b.1, hb⟩ : Fin j) = sa from Fin.ext hb'.symm]; exact hbr.2
            · exact lt_trans hbr.2 (edgePos_mono_of_ordered hπ_ord (by dsimp only; omega))
        · simp only [ha, hb, ↓reduceDIte] at hlt
          have hbra := diagPos_bracket_of_ordered hπ0 hπ_ord ⟨a.1 - j, by omega⟩
          have hbrb := diagPos_bracket_of_ordered hπ0 hπ_ord ⟨b.1 - j, by omega⟩
          dsimp only at hbra hbrb
          have ha_eq : π⁻¹ a = diagPos hj π ⟨a.1 - j, by omega⟩ :=
            congrArg (fun z ↦ π⁻¹ z) (Fin.ext (by dsimp only; omega))
          have hb_eq : π⁻¹ b = diagPos hj π ⟨b.1 - j, by omega⟩ :=
            congrArg (fun z ↦ π⁻¹ z) (Fin.ext (by dsimp only; omega))
          rw [ha_eq, hb_eq]; split_ifs at hlt hbra hbrb with hsa hsb
          · omega
          · omega
          · set sa := slotOfPos hj π (diagPos hj π ⟨a.1 - j, by omega⟩).1
            rcases eq_or_lt_of_le (show sa.1 ≤ j - 1 by omega) with h' | h'
            · have hbra2 := hbra.2
              rw [show slotOfPos hj π (diagPos hj π ⟨a.1 - j, by omega⟩).1 =
                ⟨j - 1, by omega⟩ from Fin.ext h'] at hbra2
              exact lt_trans hbra2 hbrb
            · exact lt_trans (lt_trans hbra.2 (edgePos_mono_of_ordered hπ_ord (by omega))) hbrb
          · set sa := slotOfPos hj π (diagPos hj π ⟨a.1 - j, by omega⟩).1
            set sb := slotOfPos hj π (diagPos hj π ⟨b.1 - j, by omega⟩).1
            rcases eq_or_lt_of_le (show sa.1 ≤ sb.1 - 1 by omega) with h' | h'
            · have hbra2 := hbra.2
              rw [show slotOfPos hj π (diagPos hj π ⟨a.1 - j, by omega⟩).1 =
                ⟨sb.1 - 1, by omega⟩ from Fin.ext h'] at hbra2
              exact lt_trans hbra2 hbrb.1
            · exact lt_trans (lt_trans hbra.2 (edgePos_mono_of_ordered hπ_ord (by omega))) hbrb.1
      refine ⟨fun hlt ↦ ?_, hdir x y⟩
      rcases lt_trichotomy (key π x) (key π y) with h | h | h
      · exact h
      · rw [hkey_inj h] at hlt; exact False.elim (lt_irrefl _ hlt)
      · exact False.elim (lt_asymm hlt (hdir y x h))
    have hkey_eq : ∀ x, key π₁ x = key π₂ x := fun x ↦ by
      dsimp only [key]
      by_cases hx : x.1 < j
      · simp [hx]
      · simp only [hx, ↓reduceDIte, hsame ⟨x.1 - j, by omega⟩]
    have hcard : ∀ (π : Equiv.Perm (Fin (2 * j - 1))) (u : Fin (2 * j - 1)),
        (Finset.univ.filter fun w : Fin (2 * j - 1) ↦ (π⁻¹ w).1 < (π⁻¹ u).1).card = (π⁻¹ u).1 := by
      intro π u
      have : (Finset.univ.filter fun w : Fin (2 * j - 1) ↦ (π⁻¹ w).1 < (π⁻¹ u).1) =
          (Finset.range (π⁻¹ u).1).attach.image fun x ↦
            π ⟨x.1, lt_trans (Finset.mem_range.mp x.2) (π⁻¹ u).2⟩ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hw ↦ ⟨(π⁻¹ w).1, hw, by simp⟩, fun ⟨x, hx, hEq⟩ ↦ by subst hEq; simpa using hx⟩
      rw [this, Finset.card_image_of_injective _ (fun _ _ h ↦
        Subtype.ext (congrArg Fin.val (π.injective h))), Finset.card_attach, Finset.card_range]
    exact inv_injective (Equiv.ext fun u ↦ Fin.ext <| by
      rw [← hcard π₁ u, ← hcard π₂ u]; congr 1; ext w
      simp only [hkey_lt π₁ h1, hkey_lt π₂ h2, hkey_eq])
  have hgood_eq_image : S_good = Finset.univ.image (goodPerm hj) := by
    refine Finset.Subset.antisymm (fun τ hτ ↦ ?_)
      (Finset.image_subset_iff.mpr fun v₀ _ ↦ (hgood_eval v₀).1)
    have hτ_nz := (Finset.mem_filter.mp hτ).1
    have hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hτ_nz).1).2
    have hord := (Finset.mem_filter.mp hτ_nz).2.1
    have hslot_ok := (Finset.mem_filter.mp hτ_nz).2.2
    have hnogap : (edgePos hj τ ⟨j - 1, by omega⟩).1 ≤ (edgePos hj τ ⟨j - 2, by omega⟩).1 + 2 :=
      not_lt.mp (Finset.mem_filter.mp hτ).2
    have hslot_inj :
        Function.Injective fun k : Fin (j - 1) ↦ slotOfPos hj τ (diagPos hj τ k).1 := by
      intro k₁ k₂ h
      rcases hslot_ok k₁ with h1 | h1 <;> rcases hslot_ok k₂ with h2 | h2
      · exact Fin.ext (h1.symm.trans ((congrArg Fin.val h).trans h2))
      · exfalso; have := h1.symm.trans ((congrArg Fin.val h).trans h2); omega
      · exfalso; have := h2.symm.trans ((congrArg Fin.val h.symm).trans h1); omega
      · have hbr1 := diagPos_bracket_of_ordered hτ0 hord k₁
        have hbr2 := diagPos_bracket_of_ordered hτ0 hord k₂
        have hs1 : slotOfPos hj τ (diagPos hj τ k₁).1 = ⟨j - 1, by omega⟩ := Fin.ext h1
        have hs2 : slotOfPos hj τ (diagPos hj τ k₂).1 = ⟨j - 1, by omega⟩ := Fin.ext h2
        simp only [hs1, hs2, Fin.val_mk, show j - 1 ≠ 0 by omega, ↓reduceIte,
          show j - 1 - 1 = j - 2 by omega] at hbr1 hbr2
        have hv := congrArg (fun x ↦ (τ x).1)
          (Fin.ext (by omega) : diagPos hj τ k₁ = diagPos hj τ k₂)
        simp only [diagPos, perm_apply_inv] at hv
        exact Fin.ext (by omega)
    have hcard_im : (Finset.univ.image fun k : Fin (j - 1) ↦
        slotOfPos hj τ (diagPos hj τ k).1).card = j - 1 := by
      rw [Finset.card_image_of_injective _ hslot_inj, Finset.card_univ, Fintype.card_fin]
    obtain ⟨v₀, _, hv₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (Finset.univ.image fun k : Fin (j - 1) ↦ slotOfPos hj τ (diagPos hj τ k).1).card <
          (Finset.univ : Finset (Fin j)).card by
        rw [hcard_im, Finset.card_univ, Fintype.card_fin]; omega)
    refine Finset.mem_image.mpr ⟨v₀, Finset.mem_univ v₀, huniq _ (hgood_eval v₀).1 τ hτ fun k ↦ ?_⟩
    apply Fin.ext; rw [(goodPerm_props hj v₀).2.2.2.1 k]
    have hcompl : (Finset.univ.image fun k' : Fin (j - 1) ↦
        slotOfPos hj τ (diagPos hj τ k').1) = Finset.univ.erase v₀ :=
      Finset.eq_of_subset_of_card_le (fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hv₀_not (h ▸ hx), Finset.mem_univ _⟩)
        (by rw [hcard_im, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
          Fintype.card_fin])
    split_ifs with hkv
    · exact ((hslot_ok k).resolve_left fun h1 ↦
        hv₀_not (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Fin.ext (h1.trans hkv)⟩)).symm
    · exact ((hslot_ok k).resolve_right fun h1 ↦ by
        obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp (hcompl ▸ Finset.mem_erase.mpr
          ⟨fun h ↦ hkv (congrArg Fin.val h), Finset.mem_univ (⟨k.1, by omega⟩ : Fin j)⟩)
        have hk'_val : (slotOfPos hj τ (diagPos hj τ k').1).1 = k.1 := congrArg Fin.val hk'
        rcases hslot_ok k' with h2 | h2
        · have : k' = k := Fin.ext (h2.symm.trans hk'_val)
          subst this; omega
        · omega).symm
  have hgood_inj : Function.Injective (goodPerm hj) := fun v₁ v₂ h ↦ by
    by_contra hne
    by_cases hv1 : v₁.1 = j - 1
    · have hc := congrArg (fun π ↦ (slotOfPos hj π (diagPos hj π ⟨v₂.1, by omega⟩).1).1) h
      rw [(goodPerm_props hj v₁).2.2.2.1, (goodPerm_props hj v₂).2.2.2.1] at hc
      simp [hv1, show v₂.1 ≠ j - 1 by omega] at hc
    · have hc := congrArg (fun π ↦ (slotOfPos hj π (diagPos hj π ⟨v₁.1, by omega⟩).1).1) h
      rw [(goodPerm_props hj v₁).2.2.2.1, (goodPerm_props hj v₂).2.2.2.1] at hc
      simp [show v₁.1 ≠ v₂.1 from fun heq ↦ hne (Fin.ext heq), show j - 1 ≠ v₁.1 by omega] at hc
  refine ⟨Equiv.Perm.sign (baseGoodPerm hj), ?_⟩
  rw [hred, hsum_nz, ← Finset.sum_filter_add_sum_filter_not S_nz
      (fun τ ↦ (edgePos hj τ ⟨j - 2, by omega⟩).1 + 2 < (edgePos hj τ ⟨j - 1, by omega⟩).1),
    show S_nz.filter _ = S_multi from rfl, show S_nz.filter _ = S_good from rfl,
    hmulti_zero, zero_add, hgood_eq_image, Finset.sum_image (fun a _ b _ hab ↦ hgood_inj hab)]
  simp_rw [(hgood_eval _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    zsmul_eq_mul, Nat.cast_mul]; ring

/-- Support specification for a cycle-staircase tuple (satisfied by both `forwardStaircase` and
`symmStaircase`) (`\label{def:br-fsw-cycle}`). -/
@[expose] def IsCycleStaircase {K : Type*} [CommRing K] {j : ℕ} (_hj : 2 ≤ j)
    (X : Fin (2 * j - 1) → Matrix (Fin j) (Fin j) K) : Prop :=
  (∀ t : Fin (2 * j - 1), t.1 < j → ∀ x y : Fin j, X t x y ≠ 0 →
    (x.1 = t.1 ∧ y.1 = (t.1 + 1) % j) ∨ (x.1 = (t.1 + 1) % j ∧ y.1 = t.1)) ∧
  (∀ t : Fin (2 * j - 1), j ≤ t.1 → ∀ x y : Fin j, X t x y ≠ 0 → x = y)

theorem isCycleStaircase_forwardStaircase {K : Type*} [CommRing K] {j : ℕ} (hj : 2 ≤ j) :
    IsCycleStaircase hj (forwardStaircase K j hj) := by
  refine ⟨fun t ht x y hne ↦ ?_, fun t ht x y hne ↦ ?_⟩
  · simp only [forwardStaircase, ht, ↓reduceDIte, Matrix.single_apply] at hne
    by_cases h1 : (⟨t.1, ht⟩ : Fin j) = x ∧ (⟨(t.1 + 1) % j, Nat.mod_lt _ (by omega)⟩ : Fin j) = y
    · exact Or.inl ⟨(congrArg Fin.val h1.1).symm, (congrArg Fin.val h1.2).symm⟩
    · simp [h1] at hne
  · simp only [forwardStaircase, show ¬ t.1 < j by omega, ↓reduceDIte, Matrix.sub_apply,
      Matrix.single_apply] at hne
    by_contra hxy
    simp [show ¬ ((⟨t.1 - j, by omega⟩ : Fin j) = x ∧ (⟨t.1 - j, by omega⟩ : Fin j) = y) from
        fun h ↦ hxy (h.1.symm.trans h.2),
      show ¬ ((⟨j - 1, by omega⟩ : Fin j) = x ∧ (⟨j - 1, by omega⟩ : Fin j) = y) from
        fun h ↦ hxy (h.1.symm.trans h.2)] at hne

end PaperLib.Algebra.KTheory.BorelRegulator.ForwardStaircaseWitness
