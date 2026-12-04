/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.SixVertexUniqueness
public import PaperLib.Combinatorics.SymmetricFunction.SixVertexRational
public import PaperLib.Combinatorics.SymmetricFunction.NPermMatrix

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetrization Formulas for Six-Vertex Rational Symmetric Functions

This module develops the explicit symmetrization formulas for the six-vertex rational symmetric
functions `Combinatorics.sixVertexF`, including the pairwise interaction kernel
`Combinatorics.sixVertexDelta`, the increasing support enumeration `Combinatorics.onePositions`,
the `1`-permutation matrix and symmetric-group symmetrization expressions
`Combinatorics.sixVertexSymM1` and `Combinatorics.sixVertexSymSN`, the profile equivalence
`Combinatorics.NPermMatrix.equivPermOfProfile`, and the main symmetrization identities
`Combinatorics.sixVertexSymM1_eq_sixVertexSymSN`, `Combinatorics.sixVertexF_eq_symSN`, and
`Combinatorics.sixVertexF_eq_symM1`.

All declarations depend only on standard Lean axioms.
-/

public section

open scoped BigOperators Matrix

namespace Combinatorics

open VertexModel

/-! ### 1. Symmetrization formulas -/

section Symmetrization

/-- Pairwise interaction factor `Δ_{U, V}(x, y)` in the `1`-permutation symmetrization. -/
noncomputable def sixVertexDelta {K : Type*} [Field K] (q : K) (U V : BoundedString 1)
    (x y : K) : K :=
  if U.supportBound < V.supportBound then (y - q * x) / (y - x) else (x - q * y) / (x - y)

/-- Definitional unfolding of `sixVertexDelta`. -/
theorem sixVertexDelta_def {K : Type*} [Field K] (q : K) (U V : BoundedString 1) (x y : K) :
    sixVertexDelta q U V x y =
      if U.supportBound < V.supportBound then (y - q * x) / (y - x) else (x - q * y) / (x - y) :=
  by rfl

@[simp]
theorem sixVertexDelta_single_lt {K : Type*} [Field K] (q : K) {k l : ℕ} (hkl : k < l)
    (x y : K) :
    sixVertexDelta q (BoundedString.single 1 k 1 (le_refl 1))
        (BoundedString.single 1 l 1 (le_refl 1)) x y = (y - q * x) / (y - x) := by
  rw [sixVertexDelta_def,
    BoundedString.supportBound_single_of_ne_zero 1 k 1 (le_refl 1) one_ne_zero,
    BoundedString.supportBound_single_of_ne_zero 1 l 1 (le_refl 1) one_ne_zero,
    ite_eq_left_iff.mpr (fun h ↦ (h (Nat.succ_lt_succ hkl)).elim)]

@[simp]
theorem sixVertexDelta_single_gt {K : Type*} [Field K] (q : K) {k l : ℕ} (hlk : l < k)
    (x y : K) :
    sixVertexDelta q (BoundedString.single 1 k 1 (le_refl 1))
        (BoundedString.single 1 l 1 (le_refl 1)) x y = (x - q * y) / (x - y) := by
  rw [sixVertexDelta_def,
    BoundedString.supportBound_single_of_ne_zero 1 k 1 (le_refl 1) one_ne_zero,
    BoundedString.supportBound_single_of_ne_zero 1 l 1 (le_refl 1) one_ne_zero,
    ite_eq_right_iff.mpr (fun h ↦ by omega)]

theorem card_support_eq_of_weight {N : ℕ} {S : BoundedString 1} (hS : S.weight = N) :
    S.support.card = N := by
  have hf : S.support.filter (fun i ↦ S i = 1) = S.support := Finset.filter_true_of_mem fun i hi ↦
    by rw [BoundedString.mem_support_iff] at hi; have hle : S i ≤ 1 := S.le_bound i; omega
  rw [← hS, BoundedString.weight_one_eq_count, BoundedString.count_def, hf]

/-- Strictly increasing enumeration `{k₀ < k₁ < ⋯ < k_{N-1}}` of `S.support` for `|S| = N`. -/
noncomputable def onePositions {N : ℕ} (S : BoundedString 1) (hS : S.weight = N) : Fin N → ℕ :=
  S.support.orderEmbOfFin (card_support_eq_of_weight hS)

/-- Definitional unfolding of `onePositions`. -/
theorem onePositions_def {N : ℕ} (S : BoundedString 1) (hS : S.weight = N) :
    onePositions S hS = S.support.orderEmbOfFin (card_support_eq_of_weight hS) := by rfl

theorem onePositions_strictMono {N : ℕ} (S : BoundedString 1) (hS : S.weight = N) :
    StrictMono (onePositions S hS) :=
  (S.support.orderEmbOfFin (card_support_eq_of_weight hS)).strictMono

theorem onePositions_mem_support {N : ℕ} (S : BoundedString 1) (hS : S.weight = N) (i : Fin N) :
    onePositions S hS i ∈ S.support := Finset.orderEmbOfFin_mem _ _ i

theorem onePositions_apply {N : ℕ} (S : BoundedString 1) (hS : S.weight = N) (i : Fin N) :
    S (onePositions S hS i) = 1 := by
  have hm := onePositions_mem_support S hS i; rw [BoundedString.mem_support_iff] at hm
  have hle : S (onePositions S hS i) ≤ 1 := S.le_bound _; omega

private theorem image_onePositions_eq_support {N : ℕ} (S : BoundedString 1) (hS : S.weight = N) :
    Finset.image (onePositions S hS) Finset.univ = S.support := by
  refine Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun i _ ↦ onePositions_mem_support S hS i) ?_
  rw [Finset.card_image_of_injective _ (onePositions_strictMono S hS).injective,
    Finset.card_univ, Fintype.card_fin, card_support_eq_of_weight hS]

@[simp]
theorem onePositions_constPrefix (N : ℕ)
    (hS : (BoundedString.constPrefix 1 N 1 (le_refl 1)).weight = N := by simp) (i : Fin N) :
    onePositions (BoundedString.constPrefix 1 N 1 (le_refl 1)) hS i = i :=
  (congrFun (Finset.orderEmbOfFin_unique (card_support_eq_of_weight hS) (fun j ↦ by
    simp [BoundedString.mem_support_iff, BoundedString.constPrefix_apply, j.isLt])
    (fun _ _ h ↦ h)) i).symm

theorem onePositions_swapAdj {N : ℕ} {S : BoundedString 1} (hS : S.weight = N) {k : ℕ}
    (hSk : S k = 0) (hSk1 : S (k + 1) = 1)
    (hS' : (BoundedString.swapAdj k S).weight = N := by simp [hS]) :
    ∃ i₀ : Fin N, onePositions S hS i₀ = k + 1 ∧ ∀ i : Fin N,
      onePositions (BoundedString.swapAdj k S) hS' i =
        if i = i₀ then k else onePositions S hS i := by
  classical
  have hk1 : k + 1 ∈ Finset.image (onePositions S hS) Finset.univ := by
    rw [image_onePositions_eq_support, BoundedString.mem_support_iff]; omega
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hk1
  let f : Fin N → ℕ := fun j ↦ if j = i₀ then k else onePositions S hS j
  have hf_mem : ∀ j : Fin N, f j ∈ (BoundedString.swapAdj k S).support := fun j ↦ by
    simp only [f, BoundedString.mem_support_iff, BoundedString.swapAdj_apply]
    by_cases hj : j = i₀
    · subst hj; simp [hSk1]
    · have h1 : onePositions S hS j ≠ k + 1 :=
        fun h ↦ hj ((onePositions_strictMono S hS).injective (h.trans hi₀.symm))
      have h0 : onePositions S hS j ≠ k := fun h ↦ by
        have h1' := onePositions_apply S hS j; rw [h, hSk] at h1'; omega
      simp [hj, h0, h1, onePositions_apply S hS j]
  have hf_mono : StrictMono f := fun a b hab ↦ by
    dsimp only [f]
    by_cases ha : a = i₀
    · subst ha; simp only [↓reduceIte, ne_of_gt hab]
      have hlt : k + 1 < onePositions S hS b := hi₀ ▸ onePositions_strictMono S hS hab; omega
    · by_cases hb : b = i₀
      · subst hb; simp only [ha, ↓reduceIte]
        have hlt : onePositions S hS a < k + 1 := hi₀ ▸ onePositions_strictMono S hS hab
        have h0 : onePositions S hS a ≠ k := fun h ↦ by
          have h1' := onePositions_apply S hS a; rw [h, hSk] at h1'; omega
        omega
      · simp only [ha, hb, ↓reduceIte]; exact onePositions_strictMono S hS hab
  exact ⟨i₀, hi₀, fun i ↦
    congrFun (Finset.orderEmbOfFin_unique (card_support_eq_of_weight hS') hf_mem hf_mono).symm i⟩

/-- `1`-permutation matrix symmetrization formula (`symformulasix1`) for `sixVertexF`. -/
noncomputable def sixVertexSymM1 {K : Type*} [Field K] {N : ℕ} (q : K) (x : Fin N → K)
    (z : ℕ → K) (S : BoundedString 1) : K :=
  ∑ σ : NPermMatrix 1 N S,
    (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
      sixVertexDelta q (σ.row i) (σ.row j) (x i) (x j)) *
    (∏ i : Fin N, sixVertexF q ![x i] z (σ.row i))

/-- Definitional unfolding of `sixVertexSymM1`. -/
theorem sixVertexSymM1_def {K : Type*} [Field K] {N : ℕ} (q : K) (x : Fin N → K)
    (z : ℕ → K) (S : BoundedString 1) :
    sixVertexSymM1 q x z S =
      ∑ σ : NPermMatrix 1 N S,
        (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
          sixVertexDelta q (σ.row i) (σ.row j) (x i) (x j)) *
        (∏ i : Fin N, sixVertexF q ![x i] z (σ.row i)) := by rfl

/-- Symmetric-group symmetrization formula (`symformulasix1-SN`) for `sixVertexF`. -/
noncomputable def sixVertexSymSN {K : Type*} [Field K] {N : ℕ} (q : K) (x : Fin N → K)
    (z : ℕ → K) (S : BoundedString 1) (hS : S.weight = N) : K :=
  ∑ σ : Equiv.Perm (Fin N),
    (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
      (x (σ j) - q * x (σ i)) / (x (σ j) - x (σ i))) *
    (∏ i : Fin N, sixVertexF q ![x (σ i)] z
      (BoundedString.single 1 (onePositions S hS i) 1 (le_refl 1)))

/-- Definitional unfolding of `sixVertexSymSN`. -/
theorem sixVertexSymSN_def {K : Type*} [Field K] {N : ℕ} (q : K) (x : Fin N → K)
    (z : ℕ → K) (S : BoundedString 1) (hS : S.weight = N) :
    sixVertexSymSN q x z S hS =
      ∑ σ : Equiv.Perm (Fin N),
        (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (x (σ j) - q * x (σ i)) / (x (σ j) - x (σ i))) *
        (∏ i : Fin N, sixVertexF q ![x (σ i)] z
          (BoundedString.single 1 (onePositions S hS i) 1 (le_refl 1))) := by rfl

private noncomputable def getOnePosIdx {N : ℕ} (S : BoundedString 1) (hS : S.weight = N)
    (τ : NPermMatrix 1 N S) (r : Fin N) :
    { i : Fin N // τ.row r = BoundedString.single 1 (onePositions S hS i) 1 (le_refl 1) } := by
  classical
  have hex := (BoundedString.existsUnique_of_weight_one (τ.row_weight r)).exists
  let k := Classical.choose hex
  have hk : τ.row r = BoundedString.single 1 k 1 (le_refl 1) := Classical.choose_spec hex
  have hk_mem : k ∈ S.support := by
    rw [BoundedString.mem_support_iff, ← τ.col_sum k]
    have h1 : τ.row r k = 1 := by simp [hk]
    have hle : τ.row r k ≤ ∑ r' : Fin N, τ.row r' k :=
      Finset.single_le_sum (f := fun r' : Fin N ↦ τ.row r' k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ r)
    omega
  rw [← image_onePositions_eq_support S hS] at hk_mem
  let i := Classical.choose (Finset.mem_image.mp hk_mem)
  exact ⟨i, by rw [hk, (Classical.choose_spec (Finset.mem_image.mp hk_mem)).2]⟩

private noncomputable def mkPermMat {N : ℕ} (S : BoundedString 1) (hS : S.weight = N)
    (σ : Equiv.Perm (Fin N)) : NPermMatrix 1 N S where
  row r := BoundedString.single 1 (onePositions S hS (σ.symm r)) 1 (le_refl 1)
  row_weight _ := BoundedString.weight_single 1 _ 1 (le_refl 1)
  col_sum j := by
    classical
    simp only [BoundedString.single_apply]
    rw [Fintype.sum_equiv σ.symm _ (fun i ↦ if j = onePositions S hS i then 1 else 0)
      (fun _ ↦ rfl)]
    by_cases hj : j ∈ S.support
    · have hj' := hj; rw [← image_onePositions_eq_support S hS] at hj'
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hj'
      have hif : ∀ i, (if j = onePositions S hS i then 1 else 0) = if i = i₀ then 1 else 0 :=
        fun i ↦ by
          by_cases hi : i = i₀
          · simp [hi, ← hi₀]
          · simp [hi, show j ≠ onePositions S hS i from
              fun h ↦ hi ((onePositions_strictMono S hS).injective (hi₀.trans h).symm)]
      simp only [hif, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [BoundedString.mem_support_iff] at hj; have hle : S j ≤ 1 := S.le_bound j; omega
    · have hzero : ∀ i, j ≠ onePositions S hS i :=
      fun i h ↦ hj (h ▸ onePositions_mem_support S hS i)
      simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
      rw [BoundedString.mem_support_iff, not_not] at hj; exact hj.symm

private noncomputable def toPermOfMat {N : ℕ} (S : BoundedString 1) (hS : S.weight = N)
    (τ : NPermMatrix 1 N S) : Equiv.Perm (Fin N) :=
  (Equiv.ofBijective (fun r ↦ (getOnePosIdx S hS τ r).1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ heq ↦ by
      by_contra hne
      let k := onePositions S hS (getOnePosIdx S hS τ r₁).1
      have h1 : τ.row r₁ k = 1 := by simp [(getOnePosIdx S hS τ r₁).2, k]
      have h2 : τ.row r₂ k = 1 := by simp [(getOnePosIdx S hS τ r₂).2, k, heq]
      have hsum := Finset.add_le_sum (f := fun r : Fin N ↦ τ.row r k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ r₁) (Finset.mem_univ r₂) hne
      rw [τ.col_sum k, onePositions_apply S hS] at hsum; omega, rfl⟩)).symm

/-- Explicit bijection between `NPermMatrix 1 N S` and `Equiv.Perm (Fin N)` when `|S| = N`. -/
noncomputable def NPermMatrix.equivPermOfProfile {N : ℕ} (S : BoundedString 1) (hS : S.weight = N) :
    NPermMatrix 1 N S ≃ Equiv.Perm (Fin N) where
  toFun := toPermOfMat S hS
  invFun := mkPermMat S hS
  left_inv τ := NPermMatrix.ext fun r ↦ (getOnePosIdx S hS τ r).2.symm
  right_inv σ := by
    ext i
    have hr := (getOnePosIdx S hS (mkPermMat S hS σ) (σ i)).2
    have hpk : onePositions S hS i =
        onePositions S hS (getOnePosIdx S hS (mkPermMat S hS σ) (σ i)).1 := by
      have h1 := congrFun (congrArg DFunLike.coe hr) (onePositions S hS i)
      have hrow : (mkPermMat S hS σ).row (σ i) (onePositions S hS i) = 1 := by simp [mkPermMat]
      rw [hrow, BoundedString.single_apply] at h1; by_contra hne; simp [hne] at h1
    have hsymm : (toPermOfMat S hS (mkPermMat S hS σ)).symm (σ i) = i :=
      ((onePositions_strictMono S hS).injective hpk).symm
    exact congrArg Fin.val
      ((Equiv.symm_apply_eq (toPermOfMat S hS (mkPermMat S hS σ))).mp hsymm).symm

@[simp]
theorem NPermMatrix.equivPermOfProfile_symm_row {N : ℕ} (S : BoundedString 1) (hS : S.weight = N)
    (σ : Equiv.Perm (Fin N)) (r : Fin N) :
    ((NPermMatrix.equivPermOfProfile S hS).symm σ).row r =
      BoundedString.single 1 (onePositions S hS (σ.symm r)) 1 (le_refl 1) := by rfl

private theorem prod_lt_eq_prod_pairs {K : Type*} [CommMonoid K] {N : ℕ} (f : Fin N → Fin N → K) :
    (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j) =
      ∏ u ∈ Finset.univ.filter (fun u : Fin N × Fin N ↦ u.1 < u.2), f u.1 u.2 := by
  simp_rw [Finset.prod_filter]; exact (Fintype.prod_prod_type' _).symm

/-- Equivalence of the `1`-permutation matrix and `S_N` symmetrization formulas. -/
theorem sixVertexSymM1_eq_sixVertexSymSN {K : Type*} [Field K] {N : ℕ} (q : K) (x : Fin N → K)
    (z : ℕ → K) (S : BoundedString 1) (hS : S.weight = N) :
    sixVertexSymM1 q x z S = sixVertexSymSN q x z S hS := by
  rw [sixVertexSymM1_def, sixVertexSymSN_def]
  refine (Fintype.sum_equiv (NPermMatrix.equivPermOfProfile S hS).symm _ _ fun σ ↦ ?_).symm
  symm; congr 1
  · rw [prod_lt_eq_prod_pairs (fun i j ↦ sixVertexDelta q
      (((NPermMatrix.equivPermOfProfile S hS).symm σ).row i)
      (((NPermMatrix.equivPermOfProfile S hS).symm σ).row j) (x i) (x j)),
      prod_lt_eq_prod_pairs (fun i j ↦ (x (σ j) - q * x (σ i)) / (x (σ j) - x (σ i)))]
    refine Finset.prod_bij
      (fun u _ ↦ if σ.symm u.1 < σ.symm u.2 then (σ.symm u.1, σ.symm u.2)
        else (σ.symm u.2, σ.symm u.1))
      (fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        split_ifs with hlt
        · exact hlt
        · exact lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ ne_of_lt hu (σ.symm.injective h.symm)))
      (fun u hu v hv heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        by_cases hu' : σ.symm u.1 < σ.symm u.2 <;> by_cases hv' : σ.symm v.1 < σ.symm v.2 <;>
          simp only [hu', hv', ↓reduceIte, Prod.mk.injEq] at heq
        · exact Prod.ext (σ.symm.injective heq.1) (σ.symm.injective heq.2)
        · have h1 := σ.symm.injective heq.1; have h2 := σ.symm.injective heq.2; omega
        · have h1 := σ.symm.injective heq.1; have h2 := σ.symm.injective heq.2; omega
        · exact Prod.ext (σ.symm.injective heq.2) (σ.symm.injective heq.1))
      (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        by_cases hlt : σ w.1 < σ w.2
        · exact ⟨(σ w.1, σ w.2), by simp [hlt], by simp [hw]⟩
        · have hgt : σ w.2 < σ w.1 :=
            lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ ne_of_lt hw (σ.injective h.symm))
          exact ⟨(σ w.2, σ w.1), by simp [hgt], by simp [not_lt.mpr (le_of_lt hw)]⟩)
      (fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        by_cases hlt : σ.symm u.1 < σ.symm u.2
        · have hpos := onePositions_strictMono S hS hlt
          simp only [hlt, ↓reduceIte, NPermMatrix.equivPermOfProfile_symm_row,
            Equiv.apply_symm_apply, sixVertexDelta_single_lt q hpos]
        · have hgt : σ.symm u.2 < σ.symm u.1 :=
            lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ ne_of_lt hu (σ.symm.injective h.symm))
          have hpos := onePositions_strictMono S hS hgt
          simp only [hlt, ↓reduceIte, NPermMatrix.equivPermOfProfile_symm_row,
            Equiv.apply_symm_apply, sixVertexDelta_single_gt q hpos])
  · exact Fintype.prod_equiv σ.symm _ _ fun r ↦ by simp

private theorem sixVertexF_single_swapAdjSeq {K : Type*} [Field K] (q y : K) (z : ℕ → K)
    {k p : ℕ} (hp0 : p ≠ k) (hp1 : p ≠ k + 1) :
    sixVertexF q ![y] (swapAdjSeq k z) (BoundedString.single 1 p 1 (le_refl 1)) =
      sixVertexF q ![y] z (BoundedString.single 1 p 1 (le_refl 1)) := by
  rw [sixVertexF_single, sixVertexF_single, show swapAdjSeq k z p = z p by simp [hp0, hp1]]
  congr 1; rcases lt_or_gt_of_ne hp0 with hlt | hgt
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; simp [show j ≠ k by omega, show j ≠ k + 1 by omega]
  · refine Finset.prod_bij (fun j _ ↦ Equiv.swap k (k + 1) j)
      (fun j hj ↦ Finset.mem_range.mpr (by
        rw [Finset.mem_range] at hj; simp only [Equiv.swap_apply_def]; split_ifs <;> omega))
      (fun _ _ _ _ h ↦ (Equiv.swap k (k + 1)).injective h)
      (fun j hj ↦ ⟨Equiv.swap k (k + 1) j, Finset.mem_range.mpr (by
        rw [Finset.mem_range] at hj; simp only [Equiv.swap_apply_def]; split_ifs <;> omega),
        by simp⟩)
      (fun j _ ↦ by simp only [swapAdjSeq_apply, Equiv.swap_apply_def]; split_ifs <;> rfl)

private theorem prod_univ_filter_zero_lt {K : Type*} [CommMonoid K] (M : ℕ) (g : Fin (M + 2) → K) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin (M + 2) ↦ (0 : Fin (M + 2)) < j), g j) =
      ∏ j' : Fin (M + 1), g j'.succ :=
  (Finset.prod_bij (fun (j' : Fin (M + 1)) _ ↦ j'.succ) (fun _ _ ↦ by simp [Fin.succ_pos])
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    (fun j hj ↦ Fin.cases (fun h ↦ absurd (Finset.mem_filter.mp h).2 (lt_irrefl _))
      (fun j' _ ↦ ⟨j', Finset.mem_univ _, rfl⟩) j hj)
    (fun _ _ ↦ rfl)).symm

private theorem prod_univ_filter_succ_lt {K : Type*} [CommMonoid K] (M : ℕ) (i' : Fin (M + 1))
    (g : Fin (M + 2) → K) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin (M + 2) ↦ i'.succ < j), g j) =
      ∏ j' ∈ Finset.univ.filter (fun j' : Fin (M + 1) ↦ i' < j'), g j'.succ :=
  (Finset.prod_bij (fun (j' : Fin (M + 1)) _ ↦ j'.succ)
    (fun _ hj' ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hj').2⟩)
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    (fun j hj ↦ Fin.cases
      (fun h ↦ absurd (Finset.mem_filter.mp h).2 (not_lt_of_ge (Fin.zero_le _)))
      (fun j' hj' ↦ ⟨j', Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mp (Finset.mem_filter.mp hj').2⟩, rfl⟩) j hj)
    (fun _ _ ↦ rfl)).symm

private theorem symSN_exchange {K : Type*} [Field K] (q : K) (hq : q ≠ 0) {L : ℕ}
    (x : Fin (L + 1) → K) (z : ℕ → K) (k : ℕ) {S : BoundedString 1}
    (hSw : S.weight = L + 1) (hSk : S k = 0) (hSk1 : S (k + 1) = 1)
    (hzz : z k - z (k + 1) ≠ 0) (hzk : z k - q * z (k + 1) ≠ 0)
    (hxk : ∀ i, x i - q * z k ≠ 0) (hxk1 : ∀ i, x i - q * z (k + 1) ≠ 0)
    (hSw' : (BoundedString.swapAdj k S).weight = L + 1) :
    sixVertexSymSN q x z S hSw =
      ((z k - q * z (k + 1)) / (q * (z k - z (k + 1)))) *
          sixVertexSymSN q x (swapAdjSeq k z) (BoundedString.swapAdj k S) hSw' -
        (((1 - q) * z (k + 1)) / (q * (z k - z (k + 1)))) *
          sixVertexSymSN q x z (BoundedString.swapAdj k S) hSw' := by
  simp only [sixVertexSymSN_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  obtain ⟨i₀, hi₀_eq, hi₀_spec⟩ := onePositions_swapAdj hSw hSk hSk1 hSw'
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let P : (ℕ → K) → (S' : BoundedString 1) → S'.weight = L + 1 → K := fun z' S' h ↦
    ∏ i : Fin (L + 1), sixVertexF q ![x (σ i)] z'
      (BoundedString.single 1 (onePositions S' h i) 1 (le_refl 1))
  have hrest_z : ∀ (z' : ℕ → K), (z' = swapAdjSeq k z ∨ z' = z) →
      (∏ i ∈ Finset.univ.erase i₀, sixVertexF q ![x (σ i)] z'
        (BoundedString.single 1 (onePositions (BoundedString.swapAdj k S) hSw' i) 1
          (le_refl 1))) =
      ∏ i ∈ Finset.univ.erase i₀, sixVertexF q ![x (σ i)] z
        (BoundedString.single 1 (onePositions S hSw i) 1 (le_refl 1)) := fun z' hz' ↦ by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne := Finset.ne_of_mem_erase hi
    rw [hi₀_spec i, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
    rcases hz' with rfl | rfl
    · have hp0 : onePositions S hSw i ≠ k := fun h ↦ by
        have := onePositions_apply S hSw i; rw [h, hSk] at this; omega
      exact sixVertexF_single_swapAdjSeq q _ z hp0
        (fun h ↦ hne ((onePositions_strictMono S hSw).injective (h.trans hi₀_eq.symm)))
    · rfl
  have hloc := sixVertexF_exchange_div q ![x (σ i₀)] z k
    (S := BoundedString.single 1 (k + 1) 1 (le_refl 1)) (by simp) (by simp)
    hq hzz hzk (fun r ↦ by fin_cases r; exact hxk (σ i₀))
    (fun r ↦ by fin_cases r; exact hxk1 (σ i₀))
  have hsw_s : BoundedString.swapAdj k (BoundedString.single 1 (k + 1) 1 (le_refl 1)) =
      BoundedString.single 1 k 1 (le_refl 1) := by
    ext m; simp only [BoundedString.swapAdj_apply, BoundedString.single_apply]; split_ifs <;> omega
  rw [hsw_s] at hloc
  have hmain_prod : P z S hSw =
      ((z k - q * z (k + 1)) / (q * (z k - z (k + 1)))) *
          P (swapAdjSeq k z) (BoundedString.swapAdj k S) hSw' -
        (((1 - q) * z (k + 1)) / (q * (z k - z (k + 1)))) *
          P z (BoundedString.swapAdj k S) hSw' := by
    dsimp only [P]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      hi₀_eq, hi₀_spec i₀, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      hrest_z (swapAdjSeq k z) (Or.inl rfl), hrest_z z (Or.inr rfl), hloc]; ring
  change _ * P z S hSw = _ * (_ * P (swapAdjSeq k z) (BoundedString.swapAdj k S) hSw') -
    _ * (_ * P z (BoundedString.swapAdj k S) hSw')
  rw [hmain_prod]; ring

private theorem symSN_isPoly_z0 {K : Type*} [Field K] (q : K) {L : ℕ}
    (x : Fin (L + 1) → K) (z : ℕ → K) :
    ∃ P : Polynomial K, P.natDegree ≤ L + 1 ∧
      ∀ t : K, (∀ i, x i - q * t ≠ 0) →
        P.eval t = (∏ i : Fin (L + 1), ∏ j : Fin (L + 1), (x i - q * Function.update z 0 t j)) *
          sixVertexSymSN q x (Function.update z 0 t)
            (BoundedString.constPrefix 1 (L + 1) 1 (le_refl 1)) (by simp) := by
  let c_σ : Equiv.Perm (Fin (L + 1)) → K := fun σ ↦
    ∏ i : Fin (L + 1), ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
      (x (σ j) - q * x (σ i)) / (x (σ j) - x (σ i))
  let Q_σ : Equiv.Perm (Fin (L + 1)) → Fin (L + 1) → Polynomial K := fun σ i ↦
    Fin.cases (Polynomial.C ((1 - q) * ∏ j : Fin L, (x (σ 0) - q * z (j + 1))) * Polynomial.X)
      (fun i' ↦ Polynomial.C (((∏ m ∈ Finset.range i',
          (x (σ i'.succ) - z (m + 1)) / (x (σ i'.succ) - q * z (m + 1))) *
        ((1 - q) * z (i' + 1) / (x (σ i'.succ) - q * z (i' + 1)))) *
        (∏ j : Fin L, (x (σ i'.succ) - q * z (j + 1)))) *
        (Polynomial.C (x (σ i'.succ)) - Polynomial.X)) i
  have hQ_deg : ∀ σ i, (Q_σ σ i).natDegree ≤ 1 := fun σ i ↦ Fin.cases
    (Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le))
    (fun _ ↦ Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le))) i
  refine ⟨∑ σ : Equiv.Perm (Fin (L + 1)), Polynomial.C (c_σ σ) * ∏ i : Fin (L + 1), Q_σ σ i,
    ?_, fun t ht ↦ ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦
      Polynomial.natDegree_mul_le.trans ?_)
    rw [Polynomial.natDegree_C, zero_add]
    have hprod_deg : ∀ s : Finset (Fin (L + 1)), (∏ i ∈ s, Q_σ σ i).natDegree ≤ s.card := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        exact Polynomial.natDegree_mul_le.trans (by have := hQ_deg σ a; omega)
    exact (hprod_deg Finset.univ).trans (by simp)
  · let z'' := Function.update z 0 t
    simp only [sixVertexSymSN_def, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hprod_split : (∏ i : Fin (L + 1), ∏ j : Fin (L + 1), (x i - q * z'' j)) =
        ∏ i : Fin (L + 1), (x (σ i) - q * t) * ∏ j : Fin L, (x (σ i) - q * z (j + 1)) := by
      rw [← Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.prod_univ_succ]; simp [z'']
    rw [hprod_split, mul_left_comm _ (c_σ σ)]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [onePositions_constPrefix (L + 1), sixVertexF_single]
    cases i using Fin.cases with
    | zero =>
      simp only [Q_σ, Fin.val_zero, Finset.range_zero, Finset.prod_empty, one_mul, Fin.cases_zero,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Function.update_self,
        Matrix.cons_val_zero]
      have hxt := ht (σ 0); field_simp [hxt]
    | succ i' =>
      simp only [Q_σ, Fin.cases_succ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, Matrix.cons_val_zero, Fin.val_succ, Finset.prod_range_succ']
      have hrange : (∏ m ∈ Finset.range i',
          (x (σ i'.succ) - z'' (m + 1)) / (x (σ i'.succ) - q * z'' (m + 1))) =
          ∏ m ∈ Finset.range i',
            (x (σ i'.succ) - z (m + 1)) / (x (σ i'.succ) - q * z (m + 1)) :=
        Finset.prod_congr rfl fun m _ ↦ by simp [z'']
      rw [hrange]
      simp only [Function.update_self, Function.update_of_ne (Nat.succ_ne_zero _)]
      have hxt := ht (σ i'.succ); field_simp [hxt]
      simp only [mul_comm (z _) q]; ring

private theorem symSN_rec {K : Type*} [Field K] (q : K) {L : ℕ}
    (x : Fin (L + 2) → K) (z : ℕ → K) (hinj : Function.Injective x)
    (hqx : ∀ i j : Fin (L + 2), x i - q * x j ≠ 0) :
    sixVertexSymSN q x (Function.update z 0 (x (Fin.last (L + 1))))
        (BoundedString.constPrefix 1 (L + 2) 1 (le_refl 1)) (by simp) =
      sixVertexSymSN q (x ∘ Fin.castSucc) (fun k ↦ z (k + 1))
        (BoundedString.constPrefix 1 (L + 1) 1 (le_refl 1)) (by simp) := by
  classical
  simp only [sixVertexSymSN_def]
  let z'' := Function.update z 0 (x (Fin.last (L + 1)))
  let lastIdx := Fin.last (L + 1)
  have hzero2 : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (L + 2)) ↦ ¬ σ 0 = lastIdx),
      (∏ i : Fin (L + 2), ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (x (σ j) - q * x (σ i)) / (x (σ j) - x (σ i))) *
      (∏ i : Fin (L + 2), sixVertexF q ![x (σ i)] z''
        (BoundedString.single 1 (onePositions (BoundedString.constPrefix 1 (L + 2) 1 (le_refl 1))
          (by simp) i) 1 (le_refl 1)))) = 0 := Finset.sum_eq_zero fun σ hσ ↦ by
    have hne : σ 0 ≠ lastIdx := by simpa using hσ
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (σ.symm lastIdx)) ?_)
    have hi₁_pos : 0 < (σ.symm lastIdx : ℕ) := Nat.pos_of_ne_zero fun h ↦ hne
      (by simpa using (congrArg σ (Fin.ext (by simpa using h) : σ.symm lastIdx = 0)).symm)
    rw [onePositions_constPrefix (L + 2), sixVertexF_single]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_range.mpr hi₁_pos)
      (by simp [z'', lastIdx])) _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin (L + 2)) ↦
    σ 0 = lastIdx), hzero2, add_zero]
  let lift : Equiv.Perm (Fin (L + 1)) → Equiv.Perm (Fin (L + 2)) := fun ρ ↦
    Equiv.ofBijective (Fin.cons lastIdx (fun i ↦ (ρ i).castSucc))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
        cases a using Fin.cases with
        | zero => cases b using Fin.cases with
          | zero => rfl
          | succ b' =>
            have hv := congrArg Fin.val hab
            simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_last, Fin.val_castSucc, lastIdx] at hv
            have := (ρ b').isLt; omega
        | succ a' => cases b using Fin.cases with
          | zero =>
            have hv := congrArg Fin.val hab
            simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_last, Fin.val_castSucc, lastIdx] at hv
            have := (ρ a').isLt; omega
          | succ b' => exact congrArg Fin.succ (ρ.injective (Fin.castSucc_injective _ hab)),
        rfl⟩)
  refine (Finset.sum_bij (fun (ρ : Equiv.Perm (Fin (L + 1))) _ ↦ lift ρ)
    (fun ρ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun ρ₁ _ ρ₂ _ h ↦ by
      ext i
      have h' : lift ρ₁ i.succ = lift ρ₂ i.succ := congrArg (fun τ ↦ τ i.succ) h
      exact congrArg Fin.val (Fin.castSucc_injective _ h'))
    (fun σ hσ ↦ by
      have hσ0 : σ 0 = lastIdx := (Finset.mem_filter.mp hσ).2
      let ρ : Equiv.Perm (Fin (L + 1)) := Equiv.ofBijective (fun i : Fin (L + 1) ↦
        ⟨(σ i.succ : ℕ), by
          have hlt := (σ i.succ).isLt
          have hne : σ i.succ ≠ lastIdx :=
            fun h ↦ absurd (σ.injective (h.trans hσ0.symm)) (Fin.succ_ne_zero _)
          have hne' : (σ i.succ : ℕ) ≠ L + 1 := fun h ↦ hne (Fin.ext h)
          omega⟩) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦
        Fin.succ_injective _ (σ.injective (Fin.ext (congrArg (Fin.val : Fin (L + 1) → ℕ) hab))),
        rfl⟩)
      refine ⟨ρ, Finset.mem_univ _, Equiv.ext fun i ↦ ?_⟩
      cases i using Fin.cases with | zero => simp [lift, hσ0] | succ i' => simp [lift, ρ])
    (fun ρ _ ↦ ?_)).symm
  let σ := lift ρ
  have hσ0 : σ 0 = lastIdx := rfl
  have hσs : ∀ i : Fin (L + 1), σ i.succ = (ρ i).castSucc := fun _ ↦ rfl
  have hΔ_split : (∏ i : Fin (L + 2), ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (x (σ j) - q * x (σ i)) / (x (σ j) - x (σ i))) =
      (∏ j' : Fin (L + 1), (x (ρ j').castSucc - q * x lastIdx) / (x (ρ j').castSucc - x lastIdx)) *
      (∏ i' : Fin (L + 1), ∏ j' ∈ Finset.univ.filter (fun j' ↦ i' < j'),
        (x (ρ j').castSucc - q * x (ρ i').castSucc) /
          (x (ρ j').castSucc - x (ρ i').castSucc)) := by
    rw [Fin.prod_univ_succ, prod_univ_filter_zero_lt]; congr 1
    exact Finset.prod_congr rfl fun i' _ ↦ by rw [prod_univ_filter_succ_lt]; rfl
  have hF_split : (∏ i : Fin (L + 2), sixVertexF q ![x (σ i)] z''
        (BoundedString.single 1 (onePositions (BoundedString.constPrefix 1 (L + 2) 1
          (le_refl 1)) (by simp) i) 1 (le_refl 1))) =
      ∏ j' : Fin (L + 1), ((x (ρ j').castSucc - x lastIdx) / (x (ρ j').castSucc - q * x lastIdx)) *
        sixVertexF q ![x (ρ j').castSucc] (fun k ↦ z (k + 1))
          (BoundedString.single 1 j' 1 (le_refl 1)) := by
    rw [Fin.prod_univ_succ]
    have hF0 : sixVertexF q ![x (σ 0)] z'' (BoundedString.single 1
        (onePositions (BoundedString.constPrefix 1 (L + 2) 1 (le_refl 1)) (by simp)
          (0 : Fin (L + 2))) 1 (le_refl 1)) = 1 := by
      rw [onePositions_constPrefix (L + 2), sixVertexF_single]
      simp only [Fin.val_zero, Finset.range_zero, Finset.prod_empty, one_mul, z'', hσ0,
        Function.update_self, Matrix.cons_val_zero]
      rw [show (1 - q) * x lastIdx =
        x lastIdx - q * x lastIdx by ring, div_self (hqx lastIdx lastIdx)]
    rw [hF0, one_mul]; refine Finset.prod_congr rfl fun j' _ ↦ ?_
    rw [onePositions_constPrefix (L + 2), sixVertexF_single, sixVertexF_single,
      Fin.val_succ, Finset.prod_range_succ']
    have htail : (∏ m ∈ Finset.range j',
          (x (σ j'.succ) - z'' (m + 1)) / (x (σ j'.succ) - q * z'' (m + 1))) =
        ∏ m ∈ Finset.range j',
          (x (ρ j').castSucc - z (m + 1)) / (x (ρ j').castSucc - q * z (m + 1)) :=
      Finset.prod_congr rfl fun m _ ↦ by simp [hσs, z'']
    simp only [Matrix.cons_val_zero] at htail ⊢
    rw [htail]; simp only [hσs, z'', Function.update_self, Function.update_of_ne
      (Nat.succ_ne_zero _)]; ring
  rw [hΔ_split, hF_split, Finset.prod_mul_distrib]
  have hcancel : (∏ j' : Fin (L + 1),
        (x (ρ j').castSucc - q * x lastIdx) / (x (ρ j').castSucc - x lastIdx)) *
      (∏ j' : Fin (L + 1),
        (x (ρ j').castSucc - x lastIdx) / (x (ρ j').castSucc - q * x lastIdx)) = 1 := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun j' _ ↦ ?_
    have h1 : x (ρ j').castSucc - x lastIdx ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ (Fin.castSucc_lt_last (ρ j')).ne (hinj h))
    have h2 := hqx (ρ j').castSucc lastIdx; field_simp [h1, h2]
  simp only [onePositions_constPrefix (L + 1), Function.comp_apply]
  rw [← mul_one ((∏ x_1 : Fin (L + 1), _) * ∏ x_1 : Fin (L + 1), _), ← hcancel]; ring

/-- Symmetrization formula (`thm:F6sym`, `S_N` form) for `sixVertexF`. -/
theorem sixVertexF_eq_symSN {K : Type*} [Field K] {N : ℕ} (q : K) (hq : q ≠ 0)
    (x : Fin N → K) (z : ℕ → K) (S : BoundedString 1) (hS : S.weight = N)
    (hx0 : ∀ i : Fin N, x i ≠ 0) (hxi : Function.Injective x)
    (hqx : ∀ i j : Fin N, x i - q * x j ≠ 0)
    (hz_inj : ∀ i j : ℕ, i ≠ j → z i ≠ z j)
    (hzqz : ∀ i j : ℕ, i ≠ j → z i - q * z j ≠ 0)
    (hxz : ∀ (i : Fin N) (k : ℕ), x i - q * z k ≠ 0) :
    sixVertexF q x z S = sixVertexSymSN q x z S hS := by
  cases N with
  | zero =>
    have hS0 : S = 0 := BoundedString.weight_eq_zero_iff.mp hS
    simp [hS0, sixVertexF_zero, sixVertexSymSN_def]
  | succ M =>
    classical
    let Z : ∀ {L : ℕ}, (Fin L → K) → (ℕ → K) → BoundedString 1 → K :=
      fun {L} x' z' S' ↦ if h : S'.weight = L then sixVertexSymSN q x' z' S' h else 0
    have hZ : sixVertexSymSN q x z S hS = Z x z S := by simp [Z, hS]
    rw [hZ, eq_comm]
    refine sixVertexF_unique q hq Z ?_ ?_ ?_ ?_ ?_ ?_ x z S hS hx0 hxi hqx hz_inj hzqz hxz
    · intro L x' z' k S' hSw' hSk hSk1 hzz' hzk' hxk' hxk1'
      have hSw'' : (BoundedString.swapAdj k S').weight = L + 1 := by simp [hSw']
      simp only [Z, hSw', hSw'', ↓reduceDIte]
      exact symSN_exchange q hq x' z' k hSw' hSk hSk1 hzz' hzk' hxk' hxk1' hSw''
    · intro L x' z' π _ _ _ _
      simp only [Z, BoundedString.weight_constPrefix, mul_one, ↓reduceDIte, sixVertexSymSN_def]
      exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ ↦ by
        simp [Function.comp_apply, Equiv.Perm.mul_apply]
    · intro L x' z' _ _ _ _
      obtain ⟨P, hdeg, hev⟩ := symSN_isPoly_z0 q x' z'
      exact ⟨P, hdeg, fun t ht ↦ by simpa [Z] using hev t ht⟩
    · intro L x' z' _ _ _ _
      simp only [Z, BoundedString.weight_constPrefix, mul_one, ↓reduceDIte, sixVertexSymSN_def]
      exact Finset.sum_eq_zero fun σ _ ↦ mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (Finset.mem_univ (0 : Fin (L + 1))) (by simp [onePositions_constPrefix, sixVertexF_single]))
    · intro L x' z' _ hinj' hqx' _
      simp only [Z, BoundedString.weight_constPrefix, mul_one, ↓reduceDIte]
      exact symSN_rec q x' z' hinj' hqx'
    · intro x' z' _ _ _
      simp [Z, sixVertexSymSN_def, Finset.filter_singleton, onePositions_constPrefix,
        sixVertexF_single]

/-- `1`-permutation matrix symmetrization formula (`symformulasix1`) for `sixVertexF`. -/
theorem sixVertexF_eq_symM1 {K : Type*} [Field K] {N : ℕ} (q : K) (hq : q ≠ 0)
    (x : Fin N → K) (z : ℕ → K) (S : BoundedString 1) (hS : S.weight = N)
    (hx0 : ∀ i : Fin N, x i ≠ 0) (hxi : Function.Injective x)
    (hqx : ∀ i j : Fin N, x i - q * x j ≠ 0)
    (hz_inj : ∀ i j : ℕ, i ≠ j → z i ≠ z j)
    (hzqz : ∀ i j : ℕ, i ≠ j → z i - q * z j ≠ 0)
    (hxz : ∀ (i : Fin N) (k : ℕ), x i - q * z k ≠ 0) :
    sixVertexF q x z S = sixVertexSymM1 q x z S :=
  (sixVertexF_eq_symSN q hq x z S hS hx0 hxi hqx hz_inj hzqz hxz).trans
    (sixVertexSymM1_eq_sixVertexSymSN q x z S hS).symm

end Symmetrization

/-! ### 2. Concrete rational witness -/

section Witnesses

/-- Concrete non-degenerate rational witness verifying `sixVertexF_eq_symSN`,
`sixVertexF_eq_symM1`, and `sixVertexSymM1_eq_sixVertexSymSN` at `q = 1/3`, `x = ![5]`,
`z k = 2 ^ k`, and `S = e_1`. -/
theorem sixVertexSym_rat_witness :
    let q : ℚ := 1 / 3
    let x : Fin 1 → ℚ := ![5]
    let z : ℕ → ℚ := fun k ↦ (2 : ℚ) ^ k
    let S := BoundedString.single 1 1 1 (le_refl 1)
    have hS : S.weight = 1 := by simp [S]
    sixVertexF q x z S = sixVertexSymSN q x z S hS ∧
      sixVertexF q x z S = sixVertexSymM1 q x z S ∧
      sixVertexSymM1 q x z S = sixVertexSymSN q x z S hS ∧
      sixVertexF q x z S = 24 / 91 := by
  dsimp only
  have hS : (BoundedString.single 1 1 1 (le_refl 1)).weight = 1 := by simp
  have hz_inj : ∀ i j : ℕ, i ≠ j → (2 : ℚ) ^ i ≠ (2 : ℚ) ^ j := fun i j hij h ↦
    hij (pow_right_injective₀ (by norm_num) (by norm_num) h)
  have hzqz : ∀ i j : ℕ, i ≠ j → (2 : ℚ) ^ i - (1 / 3 : ℚ) * (2 : ℚ) ^ j ≠ 0 := by
    intro i j _ h
    have hq : (3 : ℚ) * (2 : ℚ) ^ i = (2 : ℚ) ^ j := by linarith
    have hnat : 3 * 2 ^ i = 2 ^ j := by exact_mod_cast hq
    have hdvd : 3 ∣ 2 ^ j := ⟨2 ^ i, hnat.symm⟩
    exact absurd ((by decide : Nat.Prime 3).dvd_of_dvd_pow hdvd) (by decide)
  have hxz : ∀ (i : Fin 1) (k : ℕ), (![5] : Fin 1 → ℚ) i - (1 / 3 : ℚ) * (2 : ℚ) ^ k ≠ 0 := by
    intro i k h
    fin_cases i
    change (5 : ℚ) - 1 / 3 * (2 : ℚ) ^ k = 0 at h
    have hq : (15 : ℚ) = (2 : ℚ) ^ k := by linarith
    have hnat : 15 = 2 ^ k := by exact_mod_cast hq
    have hdvd : 5 ∣ 2 ^ k := ⟨3, by omega⟩
    exact absurd ((by decide : Nat.Prime 5).dvd_of_dvd_pow hdvd) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sixVertexF_eq_symSN (1 / 3 : ℚ) (by norm_num) ![5] (fun k ↦ (2 : ℚ) ^ k) _ hS
      (fun _ ↦ by norm_num) (fun a b _ ↦ Subsingleton.elim a b) (fun _ _ ↦ by norm_num)
      hz_inj hzqz hxz
  · exact sixVertexF_eq_symM1 (1 / 3 : ℚ) (by norm_num) ![5] (fun k ↦ (2 : ℚ) ^ k) _ hS
      (fun _ ↦ by norm_num) (fun a b _ ↦ Subsingleton.elim a b) (fun _ _ ↦ by norm_num)
      hz_inj hzqz hxz
  · exact sixVertexSymM1_eq_sixVertexSymSN (1 / 3 : ℚ) ![5] (fun k ↦ (2 : ℚ) ^ k) _ hS
  · rw [sixVertexF_single]
    simp only [Finset.prod_range_one]
    norm_num

end Witnesses

end Combinatorics
