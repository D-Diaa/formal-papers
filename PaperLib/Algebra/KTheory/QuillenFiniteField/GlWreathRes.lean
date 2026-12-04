/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathFun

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
# Closed-Form Telescoping Contraction on `BasisComplex.pow`

Building on `GlWreathFun`, this module lifts any `BasisContraction C` to an explicit telescoping
contracting homotopy `BasisContraction.pow` on the `ℓ`-fold tensor power `C.pow ℓ` and proves
naturality under contraction-preserving `BasisHom`s (`BasisHom.pow_contraction`).

## References

* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Math. Studies **50**,
  Princeton Univ. Press, 1962, Ch. VII.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

section TensorPowerContraction

variable {k : Type} [CommRing k]

/-! ### 3. Closed-Form Telescoping Contraction on `C.pow ℓ` -/

/-- Auxiliary state `T(r)` replacing coordinates `j.val < r` by `s.aug(x_j) • [s.unit]`. -/
private def powContractState {C : BasisComplex k} (s : BasisContraction C) (ℓ : ℕ) [NeZero ℓ]
    (n : ℕ) (x : PowCell C.B ℓ n) (r : ℕ) : PowCell C.B ℓ n →₀ k :=
  if h0 : ∀ j : ZMod ℓ, j.val < r → (x.val j).1 = 0 then
    (∏ j : ZMod ℓ, if hj : j.val < r then s.aug ((h0 j hj) ▸ (x.val j).2) else 1) •
      Finsupp.single ⟨fun j ↦ if j.val < r then ⟨0, s.unit⟩ else x.val j, by
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans x.sum_deg
        split_ifs with hj
        · exact (h0 j hj).symm
        · rfl⟩ (1 : k)
  else 0

/-- Coordinate vector used in `powContractTerm s ℓ n x r`. -/
@[expose] def powContractVec {C : BasisComplex k} (s : BasisContraction C) (ℓ : ℕ) [NeZero ℓ]
    (n : ℕ) (x : PowCell C.B ℓ n) (r : ZMod ℓ)
    (h0 : ∀ j : ZMod ℓ, j.val < r.val → (x.val j).1 = 0)
    (j : ZMod ℓ) : C.B (Function.update x.deg r ((x.val r).1 + 1) j) →₀ k :=
  if hjr : j = r then
    (by rw [hjr, Function.update_self] :
      Function.update x.deg r ((x.val r).1 + 1) j = (x.val r).1 + 1).symm ▸
      s.homotopy (x.val r).1 (x.val r).2
  else if hj : j.val < r.val then
    (by rw [Function.update_of_ne hjr]; exact h0 j hj :
      Function.update x.deg r ((x.val r).1 + 1) j = 0).symm ▸
      Finsupp.single s.unit (1 : k)
  else
    (by rw [Function.update_of_ne hjr] :
      Function.update x.deg r ((x.val r).1 + 1) j = (x.val j).1).symm ▸
      Finsupp.single (x.val j).2 (1 : k)

/-- Single coordinate term `S_r(x)` of the closed-form telescoping homotopy on `C.pow ℓ`. -/
@[expose] def powContractTerm {C : BasisComplex k} (s : BasisContraction C) (ℓ : ℕ) [NeZero ℓ]
    (n : ℕ) (x : PowCell C.B ℓ n) (r : ZMod ℓ) : PowCell C.B ℓ (n + 1) →₀ k :=
  if h0 : ∀ j : ZMod ℓ, j.val < r.val → (x.val j).1 = 0 then
    (∏ j : ZMod ℓ, if hj : j.val < r.val then s.aug ((h0 j hj) ▸ (x.val j).2) else 1) •
      powTensor (Function.update x.deg r ((x.val r).1 + 1))
        (sum_update_nat_add_one x.deg x.sum_deg r) (powContractVec s ℓ n x r h0)
  else 0

private lemma powContractTerm_eq_zero_of_lt {C : BasisComplex k} (s : BasisContraction C)
    (ℓ : ℕ) [NeZero ℓ] (n : ℕ) (x : PowCell C.B ℓ n) (r j : ZMod ℓ)
    (hjr : j.val < r.val) (hpos : 0 < (x.val j).1) :
    powContractTerm s ℓ n x r = 0 := by
  unfold powContractTerm; rw [dite_eq_right]; intro h0; have := h0 j hjr; omega

/-- Shared single-coordinate `r`-evaluation lemma when `(x.val j).1 = 0` for all `j.val < r.val`. -/
private lemma powContract_eval_r {C : BasisComplex k} (s : BasisContraction C) (ℓ : ℕ) [NeZero ℓ]
    (n : ℕ) (x : PowCell C.B ℓ n) (r : ZMod ℓ)
    (h0 : ∀ j : ZMod ℓ, j.val < r.val → (x.val j).1 = 0)
    (b : C.B (x.val r).1) (c : k) :
    (∏ j : ZMod ℓ, if hj : j.val < r.val then s.aug ((h0 j hj) ▸ (x.val j).2) else 1) •
      powTensor x.deg x.sum_deg (fun j ↦
        if hjr : j = r then hjr ▸ Finsupp.single b c
        else if hj : j.val < r.val then
          (show C.B (x.val j).1 →₀ k from (h0 j hj) ▸ Finsupp.single s.unit (1 : k))
        else Finsupp.single (x.val j).2 (1 : k)) =
    ((∏ j : ZMod ℓ, if hj : j.val < r.val then s.aug ((h0 j hj) ▸ (x.val j).2) else 1) * c) •
      Finsupp.single ⟨fun j ↦ if j = r then ⟨(x.val r).1, b⟩
        else if j.val < r.val then ⟨0, s.unit⟩ else x.val j, by
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans x.sum_deg
          split_ifs with h1 h2
          · subst h1; rfl
          · exact (h0 j h2).symm
          · rfl⟩ (1 : k) := by
  let b' : ∀ j : ZMod ℓ, C.B (x.deg j) := fun j ↦
    if hjr : j = r then hjr ▸ b
    else if hj : j.val < r.val then (show C.B (x.val j).1 from (h0 j hj) ▸ s.unit)
    else (x.val j).2
  let c' : ZMod ℓ → k := fun j ↦ if j = r then c else 1
  have hfn : (fun j ↦ if hjr : j = r then hjr ▸ Finsupp.single b c
      else if hj : j.val < r.val then
        (show C.B (x.val j).1 →₀ k from (h0 j hj) ▸ Finsupp.single s.unit (1 : k))
      else Finsupp.single (x.val j).2 (1 : k)) = fun j ↦ Finsupp.single (b' j) (c' j) := by
    funext j
    by_cases hjr : j = r
    · subst hjr; simp [b', c']
    · by_cases hj : j.val < r.val
      · simp only [hjr, hj, ↓reduceDIte, ↓reduceIte, b', c']
        exact cast_single (h0 j hj).symm s.unit 1
      · simp [hjr, hj, b', c']
  rw [hfn, powTensor_single]
  have hprod : ∏ j : ZMod ℓ, c' j = c := by
    rw [Finset.prod_eq_single r]
    · simp [c']
    · intro j _ hj; simp [c', hj]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hprod, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one]
  congr 1
  apply PowCell.ext; funext j
  by_cases hjr : j = r
  · subst hjr; simp [b', PowCell.deg_apply]
  · by_cases hj : j.val < r.val
    · simp only [hjr, hj, ↓reduceIte, ↓reduceDIte, b', PowCell.deg_apply]
      exact Sigma.ext (h0 j hj) (cast_heq_symm (h0 j hj) _)
    · simp [hjr, hj, b', PowCell.deg_apply]

/-- Shared step for degree-`0` coordinate `r`: the `r`-th face of `S_r(x)` equals
`T(r) - T(r + 1)` (reused by both `contract_zero` and the `r < r₀` branch of `contract_succ`). -/
private lemma powContract_zero_coord_step {C : BasisComplex k} (s : BasisContraction C)
    (ℓ : ℕ) [NeZero ℓ] (n : ℕ) (x : PowCell C.B ℓ n) (r : ZMod ℓ)
    (h0 : ∀ j : ZMod ℓ, j.val < r.val → (x.val j).1 = 0) (hr0 : (x.val r).1 = 0)
    (u : ∀ j : ZMod ℓ, C.B (Function.update x.deg r ((x.val r).1 + 1) j) →₀ k)
    (hur : u r = (by simp : Function.update x.deg r ((x.val r).1 + 1) r = (x.val r).1 + 1).symm ▸
      s.homotopy (x.val r).1 (x.val r).2)
    (hult : ∀ j (hjr : j ≠ r) (hj : j.val < r.val),
      u j = (by rw [Function.update_of_ne hjr]; exact h0 j hj :
        Function.update x.deg r ((x.val r).1 + 1) j = 0).symm ▸ Finsupp.single s.unit (1 : k))
    (huge : ∀ j (hjr : j ≠ r), ¬ j.val < r.val →
      u j = (by rw [Function.update_of_ne hjr] :
        Function.update x.deg r ((x.val r).1 + 1) j = (x.val j).1).symm ▸
        Finsupp.single (x.val j).2 (1 : k)) :
    (∏ j : ZMod ℓ, if hj : j.val < r.val then s.aug ((h0 j hj) ▸ (x.val j).2) else 1) •
      powTensor (Function.update (Function.update x.deg r ((x.val r).1 + 1)) r
        (Function.update x.deg r ((x.val r).1 + 1) r - 1))
        (sum_update_nat_sub_one (Function.update x.deg r ((x.val r).1 + 1))
          (sum_update_nat_add_one x.deg x.sum_deg r) r (by simp))
        (fun j ↦ if hj : j = r then
            (by rw [hj, Function.update_self] :
              Function.update (Function.update x.deg r ((x.val r).1 + 1)) r
                (Function.update x.deg r ((x.val r).1 + 1) r - 1) j =
              Function.update x.deg r ((x.val r).1 + 1) r - 1).symm ▸
              C.diffLin (Function.update x.deg r ((x.val r).1 + 1) r - 1)
                ((Nat.sub_add_cancel
                    (by simp : 0 < Function.update x.deg r ((x.val r).1 + 1) r)).symm ▸ u r)
          else (by simp [hj] : Function.update (Function.update x.deg r ((x.val r).1 + 1)) r
            (Function.update x.deg r ((x.val r).1 + 1) r - 1) j =
            Function.update x.deg r ((x.val r).1 + 1) j).symm ▸ u j) =
      powContractState s ℓ n x r.val - powContractState s ℓ n x (r.val + 1) := by
  have hupd0 : Function.update (Function.update x.deg r ((x.val r).1 + 1)) r
      (Function.update x.deg r ((x.val r).1 + 1) r - 1) = x.deg := by
    funext j; by_cases hj : j = r <;> simp [hj, PowCell.deg_apply]
  let base : ∀ j : ZMod ℓ, C.B (x.deg j) →₀ k := fun j ↦
    if _hjr : j = r then 0
    else if hj : j.val < r.val then
      (show C.B (x.val j).1 →₀ k from (h0 j hj) ▸ Finsupp.single s.unit (1 : k))
    else Finsupp.single (x.val j).2 (1 : k)
  trans ((∏ j : ZMod ℓ, if hj : j.val < r.val then s.aug ((h0 j hj) ▸ (x.val j).2) else 1) •
      powTensor x.deg x.sum_deg (Function.update base r
        (Finsupp.single (x.val r).2 (1 : k) -
          Finsupp.single (hr0.symm ▸ s.unit) (s.aug (hr0 ▸ (x.val r).2)))))
  · congr 1
    refine powTensor_congr_deg hupd0 _ _ _ _ fun j ↦ ?_
    by_cases hjr : j = r
    · subst hjr
      simp only [↓reduceDIte, Function.update_self, hur]
      have hstep : ∀ (d : ℕ) (hd : d = 0) (b : C.B d) (d1 d2 : ℕ)
          (h1 : d1 = d + 1) (h2 : d2 = d1 - 1) (h3 : d2 = d) (hpos : 0 < d1),
          (h3 ▸ (h2.symm ▸ C.diffLin (d1 - 1)
            ((Nat.sub_add_cancel hpos).symm ▸ (h1.symm ▸ s.homotopy d b))) : C.B d →₀ k) =
            Finsupp.single b (1 : k) - Finsupp.single (hd.symm ▸ s.unit) (s.aug (hd ▸ b)) := by
        rintro _ rfl b _ _ rfl rfl _ _
        exact s.contract_zero b
      exact hstep (x.val j).1 hr0 (x.val j).2 _ _ (by simp) (by simp) (congrFun hupd0 j) (by simp)
    · by_cases hj : j.val < r.val
      · simp only [hjr, hj, ↓reduceDIte, Function.update_of_ne hjr, base, hult j hjr hj]
        exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
          ((cast_finsupp_heq _ _).trans (cast_finsupp_heq_symm (h0 j hj) _).symm)))
      · simp only [hjr, hj, ↓reduceDIte, Function.update_of_ne hjr, base, huge j hjr hj]
        exact eq_of_heq ((cast_finsupp_heq _ _).trans
          ((cast_finsupp_heq _ _).trans (cast_finsupp_heq _ _)))
  rw [powTensor_update_sub, smul_sub]
  have h1 : Function.update base r (Finsupp.single (x.val r).2 (1 : k)) =
      fun j ↦ if hjr : j = r then hjr ▸ Finsupp.single (x.val r).2 (1 : k)
        else if hj : j.val < r.val then
          (show C.B (x.val j).1 →₀ k from (h0 j hj) ▸ Finsupp.single s.unit (1 : k))
        else Finsupp.single (x.val j).2 (1 : k) := by
    funext j; by_cases hj : j = r
    · subst hj; simp
    · simp [base, hj]
  have h2 : Function.update base r
        (Finsupp.single (show C.B (x.val r).1 from hr0.symm ▸ s.unit)
          (s.aug (hr0 ▸ (x.val r).2))) =
      fun j ↦ if hjr : j = r then
          hjr ▸ Finsupp.single (show C.B (x.val r).1 from hr0.symm ▸ s.unit)
            (s.aug (hr0 ▸ (x.val r).2))
        else if hj : j.val < r.val then
          (show C.B (x.val j).1 →₀ k from (h0 j hj) ▸ Finsupp.single s.unit (1 : k))
        else Finsupp.single (x.val j).2 (1 : k) := by
    funext j; by_cases hj : j = r
    · subst hj; simp
    · simp [base, hj]
  rw [h1, h2, powContract_eval_r s ℓ n x r h0, powContract_eval_r s ℓ n x r h0]
  have h0' : ∀ j : ZMod ℓ, j.val < r.val + 1 → (x.val j).1 = 0 := fun j hj ↦ by
    by_cases hjr : j = r
    · subst hjr; exact hr0
    · have hne : j.val ≠ r.val := fun h ↦ hjr (ZMod.val_injective ℓ h)
      exact h0 j (by omega)
  unfold powContractState
  rw [dite_eq_left h0, dite_eq_left h0']
  congr 1
  · rw [mul_one]; congr 2; apply PowCell.ext; funext j
    by_cases hjr : j = r
    · subst hjr; simp
    · by_cases hj : j.val < r.val <;> simp [hjr, hj]
  · have hprod_succ :
        (∏ j : ZMod ℓ, if hj : j.val < r.val then s.aug ((h0 j hj) ▸ (x.val j).2) else 1) *
          s.aug (hr0 ▸ (x.val r).2) =
        ∏ j : ZMod ℓ, if hj : j.val < r.val + 1 then s.aug ((h0' j hj) ▸ (x.val j).2) else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [Nat.lt_irrefl, ↓reduceDIte, one_mul, Nat.lt_succ_self, mul_comm (s.aug _)]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ r := Finset.ne_of_mem_erase hj
      have hvalne : j.val ≠ r.val := fun h ↦ hne (ZMod.val_injective ℓ h)
      have hiff : j.val < r.val ↔ j.val < r.val + 1 := by omega
      by_cases hlt : j.val < r.val
      · simp [hlt, hiff.mp hlt]
      · simp [hlt, mt hiff.mpr hlt]
    rw [hprod_succ]; congr 2; apply PowCell.ext; funext j
    by_cases hjr : j = r
    · subst hjr; simp only [↓reduceIte, Nat.lt_succ_self]
      exact Sigma.ext hr0 (cast_heq _ _)
    · have hvalne : j.val ≠ r.val := fun h ↦ hjr (ZMod.val_injective ℓ h)
      have hiff : j.val < r.val ↔ j.val < r.val + 1 := by omega
      by_cases hlt : j.val < r.val
      · simp [hjr, hlt, hiff.mp hlt]
      · simp [hjr, hlt, mt hiff.mpr hlt]

/-- Closed-form telescoping contracting homotopy on `C.pow ℓ`. -/
@[expose] def BasisContraction.pow {C : BasisComplex k} (s : BasisContraction C) (ℓ : ℕ)
    [NeZero ℓ] : BasisContraction (C.pow ℓ) where
  aug x := ∏ i : ZMod ℓ,
    s.aug ((Finset.sum_eq_zero_iff.mp x.sum_deg i (Finset.mem_univ i)) ▸ (x.val i).2)
  unit := ⟨fun _ ↦ ⟨0, s.unit⟩, by simp⟩
  aug_unit := Finset.prod_eq_one fun _ _ ↦ s.aug_unit
  aug_diff x := by
    classical
    let A : (PowCell C.B ℓ 0 →₀ k) →ₗ[k] k :=
      Finsupp.linearCombination k fun y : PowCell C.B ℓ 0 ↦
        ∏ i : ZMod ℓ, s.aug ((Finset.sum_eq_zero_iff.mp y.sum_deg i (Finset.mem_univ i)) ▸
          (y.val i).2)
    change A (C.powDiff ℓ 0 x) = 0
    simp_rw [BasisComplex.powDiff_eq]; rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : 0 < (x.val i).1
    · simp only [hi, ↓reduceDIte, map_zsmul]
      suffices hz : A (powReplace x i (C.diff ((x.val i).1 - 1)
          ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)) _) = 0 by rw [hz, smul_zero]
      have hi1 : (x.val i).1 = 1 := by
        have hsum : ∑ j : ZMod ℓ, (x.val j).1 = 1 := x.sum_deg
        have hle := Finset.single_le_sum (f := fun j : ZMod ℓ ↦ (x.val j).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hrest0 : ∀ j : ZMod ℓ, j ≠ i → (x.val j).1 = 0 := fun j hj ↦ by
        have hsum : ∑ r : ZMod ℓ, (x.val r).1 = 1 := x.sum_deg
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi1] at hsum
        have hz : ∑ r ∈ Finset.univ.erase i, (x.val r).1 = 0 := by omega
        exact Finset.sum_eq_zero_iff.mp hz j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      rw [linearCombination_powReplace]
      let updX (b : C.B ((x.val i).1 - 1)) : PowCell C.B ℓ 0 :=
        x.update i ⟨(x.val i).1 - 1, b⟩ (by
          refine Eq.trans ?_ (sum_update_deg_sub_one x i hi)
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj, PowCell.deg_apply])
      change (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)).sum
        (fun b c ↦ c * ∏ j : ZMod ℓ, s.aug ((Finset.sum_eq_zero_iff.mp
          (updX b).sum_deg j (Finset.mem_univ j)) ▸ ((updX b).val j).2)) = 0
      have hrewrite : (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)).sum
          (fun b c ↦ c * ∏ j : ZMod ℓ, s.aug ((Finset.sum_eq_zero_iff.mp
            (updX b).sum_deg j (Finset.mem_univ j)) ▸ ((updX b).val j).2)) =
          (∏ j ∈ Finset.univ.erase i,
            if hj : j ≠ i then s.aug ((hrest0 j hj) ▸ (x.val j).2) else 1) *
          ((C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)).sum
            fun b c ↦ c * s.aug ((by omega : (x.val i).1 - 1 = 0) ▸ b)) := by
        unfold Finsupp.sum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have haug_eq : ∀ (s₁ s₂ : (d : ℕ) × C.B d) (_hs : s₁ = s₂)
            (h1 : s₁.1 = 0) (h2 : s₂.1 = 0), s.aug (h1 ▸ s₁.2) = s.aug (h2 ▸ s₂.2) := by
          rintro _ _ rfl _ _; rfl
        have h1 : ∏ j ∈ Finset.univ.erase i,
            s.aug ((Finset.sum_eq_zero_iff.mp
              (updX b).sum_deg j (Finset.mem_univ j)) ▸ ((updX b).val j).2) =
            ∏ j ∈ Finset.univ.erase i,
              if hj : j ≠ i then s.aug ((hrest0 j hj) ▸ (x.val j).2) else 1 :=
          Finset.prod_congr rfl fun j hj ↦ by
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            rw [dite_eq_left hne]
            exact haug_eq ((updX b).val j) (x.val j) (Function.update_of_ne hne _ _) _ _
        have h2 : s.aug ((Finset.sum_eq_zero_iff.mp
              (updX b).sum_deg i (Finset.mem_univ i)) ▸ ((updX b).val i).2) =
            s.aug ((by omega : (x.val i).1 - 1 = 0) ▸ b) :=
          haug_eq ((updX b).val i) ⟨(x.val i).1 - 1, b⟩ (Function.update_self i _ x.val) _ _
        rw [h1, h2]; ring
      rw [hrewrite]
      have hzero : (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)).sum
          (fun b c ↦ c * s.aug ((by omega : (x.val i).1 - 1 = 0) ▸ b)) = 0 := by
        have hstep : ∀ (d : ℕ) (hd : d = 1) (v : C.B d) (hpos : 0 < d),
            (C.diff (d - 1) ((Nat.sub_add_cancel hpos).symm ▸ v)).sum
              (fun b c ↦ c * s.aug ((by omega : d - 1 = 0) ▸ b)) = 0 := by
          rintro _ rfl v _; exact s.aug_diff v
        exact hstep (x.val i).1 hi1 (x.val i).2 hi
      rw [hzero, mul_zero]
    · simp [hi]
  homotopy n x := ∑ r : ZMod ℓ, powContractTerm s ℓ n x r
  contract_zero x := by
    classical
    have hx0 : ∀ j : ZMod ℓ, (x.val j).1 = 0 := fun j ↦
      Finset.sum_eq_zero_iff.mp x.sum_deg j (Finset.mem_univ j)
    rw [map_sum]
    have hstep : ∀ r : ZMod ℓ,
        (C.pow ℓ).diffLin 0 (powContractTerm s ℓ 0 x r) =
          powContractState s ℓ 0 x r.val - powContractState s ℓ 0 x (r.val + 1) := fun r ↦ by
      unfold powContractTerm
      have h0 : ∀ j : ZMod ℓ, j.val < r.val → (x.val j).1 = 0 := fun j _ ↦ hx0 j
      rw [dite_eq_left h0, map_smul, powDiff_powTensor, Finset.sum_eq_single r]
      · have hpos : 0 < Function.update x.deg r ((x.val r).1 + 1) r := by simp
        rw [dite_eq_left hpos]
        have hpre : prefixDegSum (Function.update x.deg r ((x.val r).1 + 1)) r = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            split_ifs with hlt
            · rw [Function.update_of_ne (fun h ↦ by subst h; omega)]; exact hx0 j
            · rfl
        rw [hpre, pow_zero, one_zsmul]
        exact powContract_zero_coord_step s ℓ 0 x r h0 (hx0 r) (powContractVec s ℓ 0 x r h0)
          (by simp [powContractVec]) (fun j hjr hj ↦ by simp [powContractVec, hjr, hj])
          (fun j hjr hj ↦ by simp [powContractVec, hjr, hj])
      · intro i _ hne
        have hnot : ¬ 0 < Function.update x.deg r ((x.val r).1 + 1) i := by
          rw [Function.update_of_ne hne]; simp [PowCell.deg_apply, hx0 i]
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ r) h
    simp_rw [hstep]
    have htele : ∑ r : ZMod ℓ, (powContractState s ℓ 0 x r.val -
          powContractState s ℓ 0 x (r.val + 1)) =
        ∑ m ∈ Finset.range ℓ, (powContractState s ℓ 0 x m - powContractState s ℓ 0 x (m + 1)) :=
      Finset.sum_nbij' (fun r ↦ r.val) (fun m ↦ (m : ZMod ℓ))
        (fun r _ ↦ Finset.mem_range.mpr (ZMod.val_lt r)) (fun _ _ ↦ Finset.mem_univ _)
        (fun r _ ↦ ZMod.natCast_zmod_val r)
        (fun _ hm ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hm))
        (fun _ _ ↦ rfl)
    rw [htele, Finset.sum_range_sub']
    have hT0 : powContractState s ℓ 0 x 0 = Finsupp.single x 1 := by
      unfold powContractState; rw [dite_eq_left (fun _ hj ↦ by omega)]
      simp only [Nat.not_lt_zero, ↓reduceDIte, Finset.prod_const_one, one_smul, ↓reduceIte]
    have hTℓ : powContractState s ℓ 0 x ℓ =
        Finsupp.single ⟨fun _ ↦ ⟨0, s.unit⟩, by simp⟩
          (∏ i : ZMod ℓ, s.aug ((hx0 i) ▸ (x.val i).2)) := by
      unfold powContractState; rw [dite_eq_left (fun j _ ↦ hx0 j)]
      simp only [ZMod.val_lt, ↓reduceDIte, ↓reduceIte, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hT0, hTℓ]
  contract_succ n x := by
    classical
    have hex : ∃ i : ZMod ℓ, 0 < (x.val i).1 := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : ZMod ℓ, (x.val i).1 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      have := x.sum_deg; omega
    let Spos : Finset (ZMod ℓ) := Finset.univ.filter fun i : ZMod ℓ ↦ 0 < (x.val i).1
    have hSpos : Spos.Nonempty := by
      obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := Spos.exists_min_image ZMod.val hSpos
    have hr₀_pos : 0 < (x.val r₀).1 := (Finset.mem_filter.mp hr₀_mem).2
    have hlt_r₀ : ∀ j : ZMod ℓ, j.val < r₀.val → (x.val j).1 = 0 := fun j hj ↦ by
      by_contra hne
      have hle := hr₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hne⟩)
      omega
    have haug_eq : ∀ (s₁ s₂ : (d : ℕ) × C.B d) (_hs : s₁ = s₂)
        (h1 : s₁.1 = 0) (h2 : s₂.1 = 0), s.aug (h1 ▸ s₁.2) = s.aug (h2 ▸ s₂.2) := by
      rintro _ _ rfl _ _; rfl
    let updX (i : ZMod ℓ) (hi : 0 < (x.val i).1) (b : C.B ((x.val i).1 - 1)) : PowCell C.B ℓ n :=
      x.update i ⟨(x.val i).1 - 1, b⟩ (by
        refine Eq.trans ?_ (sum_update_deg_sub_one x i hi)
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, PowCell.deg_apply])
    rw [map_sum]
    change ∑ r : ZMod ℓ, (C.pow ℓ).diffLin (n + 1) (powContractTerm s ℓ (n + 1) x r) +
        (C.powDiff ℓ n x).sum (fun y c ↦ c • ∑ r : ZMod ℓ, powContractTerm s ℓ n y r) = _
    simp_rw [Finset.smul_sum]
    rw [Finsupp.sum, Finset.sum_comm, ← Finset.sum_add_distrib]
    have hterm_gt : ∀ r : ZMod ℓ, r₀.val < r.val →
        (C.pow ℓ).diffLin (n + 1) (powContractTerm s ℓ (n + 1) x r) +
          (C.powDiff ℓ n x).sum (fun y c ↦ c • powContractTerm s ℓ n y r) = 0 := fun r hr ↦ by
      rw [powContractTerm_eq_zero_of_lt s ℓ (n + 1) x r r₀ hr hr₀_pos, map_zero, zero_add]
      change (Finsupp.linearCombination k fun y ↦ powContractTerm s ℓ n y r) (C.powDiff ℓ n x) = 0
      simp_rw [BasisComplex.powDiff_eq]; rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : 0 < (x.val i).1
      · simp only [hi, ↓reduceDIte, map_zsmul]
        suffices hz : (Finsupp.linearCombination k fun y ↦ powContractTerm s ℓ n y r)
            (powReplace x i (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2))
              (sum_update_deg_sub_one x i hi)) = 0 by rw [hz, smul_zero]
        rw [linearCombination_powReplace]
        by_cases hir : i = r₀
        · subst i
          by_cases h1 : (x.val r₀).1 = 1
          · let V : PowCell C.B ℓ (n + 1) →₀ k :=
              if h0' : ∀ j : ZMod ℓ, j.val < r.val → j ≠ r₀ → (x.val j).1 = 0 then
                (∏ j ∈ Finset.univ.erase r₀, if hj : j.val < r.val then
                    if hne : j ≠ r₀ then s.aug ((h0' j hj hne) ▸ (x.val j).2) else 1
                  else 1) •
                powTensor (Function.update (Function.update x.deg r₀ 0) r ((x.val r).1 + 1))
                  (by
                    have hsum1 := sum_update_nat_sub_one x.deg x.sum_deg r₀ hi
                    have hsum2 := sum_update_nat_add_one
                      (Function.update x.deg r₀ ((x.val r₀).1 - 1)) hsum1 r
                    have hrne : r ≠ r₀ := fun h ↦ by subst h; omega
                    simpa [h1, Function.update_of_ne hrne, PowCell.deg_apply] using hsum2)
                  (fun j ↦
                    if hjr : j = r then
                      (by rw [hjr, Function.update_self] :
                        Function.update (Function.update x.deg r₀ 0) r
                          ((x.val r).1 + 1) j = (x.val r).1 + 1).symm ▸
                        s.homotopy (x.val r).1 (x.val r).2
                    else if hj : j.val < r.val then
                      (by
                        rw [Function.update_of_ne hjr]
                        by_cases hj0 : j = r₀
                        · subst hj0; simp
                        · rw [Function.update_of_ne hj0]; exact h0' j hj hj0 :
                          Function.update (Function.update x.deg r₀ 0) r
                            ((x.val r).1 + 1) j = 0).symm ▸
                        Finsupp.single s.unit (1 : k)
                    else
                      (by
                        have hj0 : j ≠ r₀ := fun h ↦ by subst h; omega
                        rw [Function.update_of_ne hjr, Function.update_of_ne hj0] :
                        Function.update (Function.update x.deg r₀ 0) r ((x.val r).1 + 1) j =
                          (x.val j).1).symm ▸
                        Finsupp.single (x.val j).2 (1 : k))
              else 0
            have hfactor : ∀ b : C.B ((x.val r₀).1 - 1),
                powContractTerm s ℓ n (updX r₀ hi b) r =
                  s.aug ((by omega : (x.val r₀).1 - 1 = 0) ▸ b) • V := fun b ↦ by
              unfold powContractTerm powContractVec
              dsimp only [V]
              have hiff : (∀ j : ZMod ℓ, j.val < r.val → ((updX r₀ hi b).val j).1 = 0) ↔
                  (∀ j : ZMod ℓ, j.val < r.val → j ≠ r₀ → (x.val j).1 = 0) :=
                ⟨fun h j hj hne ↦ by simpa [updX, PowCell.update_val, hne] using h j hj,
                 fun h j hj ↦ by
                   by_cases hne : j = r₀
                   · subst hne; simp [updX, PowCell.update_val, h1]
                   · simpa [updX, PowCell.update_val, hne] using h j hj hne⟩
              by_cases h0' : ∀ j : ZMod ℓ, j.val < r.val → j ≠ r₀ → (x.val j).1 = 0
              · rw [dite_eq_left (hiff.mpr h0'), dite_eq_left h0', smul_smul]; congr 1
                · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
                  rw [dite_eq_left hr]; congr 1
                  · exact haug_eq ((updX r₀ hi b).val r₀) ⟨(x.val r₀).1 - 1, b⟩
                      (Function.update_self r₀ _ x.val) _ _
                  · refine Finset.prod_congr rfl fun j hj ↦ ?_
                    have hne : j ≠ r₀ := Finset.ne_of_mem_erase hj
                    by_cases hlt : j.val < r.val
                    · rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hne]
                      exact haug_eq ((updX r₀ hi b).val j) (x.val j)
                        (Function.update_of_ne hne _ _) _ _
                    · simp [hlt]
                · have hne : r ≠ r₀ := fun h ↦ by subst h; omega
                  have hdeg_eq : Function.update (updX r₀ hi b).deg r
                      (((updX r₀ hi b).val r).1 + 1) =
                      Function.update (Function.update x.deg r₀ 0) r ((x.val r).1 + 1) := by
                    funext j
                    by_cases hjr : j = r
                    · subst hjr; simp [updX, PowCell.update_val, hne]
                    · by_cases hj0 : j = r₀
                      · subst hj0; simp [updX, PowCell.deg_apply, PowCell.update_val, hjr, h1]
                      · simp [updX, PowCell.deg_apply, PowCell.update_val, hjr, hj0]
                  refine powTensor_congr_deg hdeg_eq _ _ _ _ fun j ↦ ?_
                  by_cases hjr : j = r
                  · subst hjr; simp only [↓reduceDIte]
                    have hu : (updX r₀ hi b).val j = x.val j := Function.update_of_ne hne _ _
                    have hs : ∀ s₁ : (d : ℕ) × C.B d, s₁ = x.val j →
                        HEq (s.homotopy s₁.1 s₁.2) (s.homotopy (x.val j).1 (x.val j).2) := by
                      rintro _ rfl; rfl
                    exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
                      ((hs _ hu).trans (cast_finsupp_heq _ _).symm)))
                  · by_cases hj : j.val < r.val
                    · simp only [hjr, hj, ↓reduceDIte]
                      exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
                        (cast_finsupp_heq _ _).symm))
                    · have hj0 : j ≠ r₀ := fun h ↦ by subst h; omega
                      simp only [hjr, hj, ↓reduceDIte]
                      have hu : (updX r₀ hi b).val j = x.val j := Function.update_of_ne hj0 _ _
                      have hs : ∀ s₁ : (d : ℕ) × C.B d, s₁ = x.val j →
                          HEq (Finsupp.single s₁.2 (1 : k))
                            (Finsupp.single (x.val j).2 (1 : k)) := by
                        rintro _ rfl; rfl
                      exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
                        ((hs _ hu).trans (cast_finsupp_heq _ _).symm)))
              · rw [dite_eq_right (mt hiff.mp h0'), dite_eq_right h0', smul_zero]
            have hzero : (C.diff ((x.val r₀).1 - 1)
                  ((Nat.sub_add_cancel hi).symm ▸ (x.val r₀).2)).sum
                (fun b c ↦ c * s.aug ((by omega : (x.val r₀).1 - 1 = 0) ▸ b)) = 0 := by
              have hstep : ∀ (d : ℕ) (hd : d = 1) (v : C.B d) (hpos : 0 < d),
                  (C.diff (d - 1) ((Nat.sub_add_cancel hpos).symm ▸ v)).sum
                    (fun b c ↦ c * s.aug ((by omega : d - 1 = 0) ▸ b)) = 0 := by
                rintro _ rfl v _; exact s.aug_diff v
              exact hstep (x.val r₀).1 h1 (x.val r₀).2 hi
            change (C.diff ((x.val r₀).1 - 1)
                ((Nat.sub_add_cancel hi).symm ▸ (x.val r₀).2)).sum
                (fun b c ↦ c • powContractTerm s ℓ n (updX r₀ hi b) r) = 0
            rw [Finsupp.sum]
            simp_rw [hfactor, smul_smul]
            have hpull : (∑ b ∈ (C.diff ((x.val r₀).1 - 1)
                ((Nat.sub_add_cancel hi).symm ▸ (x.val r₀).2)).support,
                ((C.diff ((x.val r₀).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val r₀).2)) b *
                  s.aug ((by omega : (x.val r₀).1 - 1 = 0) ▸ b)) • V) =
              ((C.diff ((x.val r₀).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val r₀).2)).sum
                fun b c ↦ c * s.aug ((by omega : (x.val r₀).1 - 1 = 0) ▸ b)) • V :=
              (Finset.sum_smul (x := V)).symm
            exact hpull.trans (by rw [hzero, zero_smul])
          · unfold Finsupp.sum
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            dsimp only
            rw [powContractTerm_eq_zero_of_lt s ℓ n _ r r₀ hr (by
              dsimp only [updX, PowCell.update_val]; rw [Function.update_self]; dsimp only; omega),
              smul_zero]
        · unfold Finsupp.sum
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          dsimp only
          rw [powContractTerm_eq_zero_of_lt s ℓ n _ r r₀ hr (by
            simp only [PowCell.update_val]
            rw [Function.update_of_ne (Ne.symm hir)]; exact hr₀_pos),
            smul_zero]
      · simp [hi]
    have hterm_le : ∀ r : ZMod ℓ, r.val ≤ r₀.val →
        (C.pow ℓ).diffLin (n + 1) (powContractTerm s ℓ (n + 1) x r) +
          (C.powDiff ℓ n x).sum (fun y c ↦ c • powContractTerm s ℓ n y r) =
        if r = r₀ then powContractState s ℓ (n + 1) x r₀.val
        else powContractState s ℓ (n + 1) x r.val - powContractState s ℓ (n + 1) x (r.val + 1) := by
      intro r hrle
      have h0 : ∀ j : ZMod ℓ, j.val < r.val → (x.val j).1 = 0 := fun j hj ↦
        hlt_r₀ j (lt_of_lt_of_le hj hrle)
      have h_rhs : (C.powDiff ℓ n x).sum (fun y c ↦ c • powContractTerm s ℓ n y r) =
          ∑ i : ZMod ℓ, if hi : 0 < (x.val i).1 then
            ((-1 : ℤ) ^ prefixDegSum x.deg i) •
              (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)).sum
                fun b c ↦ c • powContractTerm s ℓ n (updX i hi b) r
          else 0 := by
        change (Finsupp.linearCombination k fun y ↦ powContractTerm s ℓ n y r) (C.powDiff ℓ n x) = _
        simp_rw [BasisComplex.powDiff_eq]; rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : 0 < (x.val i).1
        · simp only [hi, ↓reduceDIte, map_zsmul]; congr 1
          exact linearCombination_powReplace _ _ _ _ _
        · simp [hi]
      conv_lhs => arg 1; unfold powContractTerm; rw [dite_eq_left h0, map_smul, powDiff_powTensor]
      rw [h_rhs, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.sum_eq_single r]
      · have hpos : 0 < Function.update x.deg r ((x.val r).1 + 1) r := by simp
        have hpre : prefixDegSum (Function.update x.deg r ((x.val r).1 + 1)) r = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            split_ifs with hlt
            · rw [Function.update_of_ne (fun h ↦ by subst h; omega)]; exact h0 j hlt
            · rfl
        have hpre_x : prefixDegSum x.deg r = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            split_ifs with hlt
            · exact h0 j hlt
            · rfl
        rw [dite_eq_left hpos, hpre, pow_zero, one_zsmul]
        by_cases hrr₀ : r = r₀
        · subst r
          rw [ite_eq_left rfl, dite_eq_left hr₀_pos, hpre_x, pow_zero, one_zsmul]
          let base : ∀ j : ZMod ℓ, C.B (x.deg j) →₀ k := fun j ↦
            if _hjr : j = r₀ then 0
            else if hj : j.val < r₀.val then
              (show C.B (x.val j).1 →₀ k from (h0 j hj) ▸ Finsupp.single s.unit 1)
            else Finsupp.single (x.val j).2 1
          have hupd_eq : Function.update (Function.update x.deg r₀ ((x.val r₀).1 + 1)) r₀
              (Function.update x.deg r₀ ((x.val r₀).1 + 1) r₀ - 1) = x.deg := by
            funext j; by_cases hj : j = r₀ <;> simp [hj, PowCell.deg_apply]
          have h2_eq : (C.diff ((x.val r₀).1 - 1)
                  ((Nat.sub_add_cancel hr₀_pos).symm ▸ (x.val r₀).2)).sum
                (fun b c ↦ c • powContractTerm s ℓ n (updX r₀ hr₀_pos b) r₀) =
              (∏ j : ZMod ℓ, if hj : j.val < r₀.val then s.aug ((h0 j hj) ▸ (x.val j).2) else 1) •
                powTensor x.deg x.sum_deg (Function.update base r₀
                  (show C.B (x.val r₀).1 →₀ k from (Nat.sub_add_cancel hr₀_pos) ▸
                    s.homLin ((x.val r₀).1 - 1) (C.diff ((x.val r₀).1 - 1)
                      ((Nat.sub_add_cancel hr₀_pos).symm ▸ (x.val r₀).2)))) := by
            have hlin_c : (Nat.sub_add_cancel hr₀_pos) ▸ s.homLin ((x.val r₀).1 - 1)
                (C.diff ((x.val r₀).1 - 1) ((Nat.sub_add_cancel hr₀_pos).symm ▸ (x.val r₀).2)) =
                Finsupp.linearCombination k (fun b : C.B ((x.val r₀).1 - 1) ↦
                  (Nat.sub_add_cancel hr₀_pos) ▸ s.homotopy ((x.val r₀).1 - 1) b)
                  (C.diff ((x.val r₀).1 - 1)
                    ((Nat.sub_add_cancel hr₀_pos).symm ▸ (x.val r₀).2)) := by
              have hstep : ∀ (a b : ℕ) (h : a + 1 = b) (u : C.B a →₀ k),
                  (h ▸ s.homLin a u : C.B b →₀ k) =
                    Finsupp.linearCombination k
                      (fun c : C.B a ↦ (h ▸ s.homotopy a c : C.B b →₀ k)) u := by
                rintro _ _ rfl u; rfl
              exact hstep ((x.val r₀).1 - 1) (x.val r₀).1 (Nat.sub_add_cancel hr₀_pos) _
            rw [hlin_c, powTensor_update_linearCombination, Finsupp.smul_sum]
            refine Finsupp.sum_congr fun b _ ↦ ?_
            rw [smul_comm]
            congr 1
            unfold powContractTerm powContractVec
            have h0_upd : ∀ j : ZMod ℓ, j.val < r₀.val →
                ((updX r₀ hr₀_pos b).val j).1 = 0 := fun j hj ↦ by
              dsimp only [updX, PowCell.update_val]
              rw [Function.update_of_ne (fun h ↦ by subst h; omega)]
              exact h0 j hj
            rw [dite_eq_left h0_upd]
            have hprod_eq :
                ∏ j : ZMod ℓ, (if hj : j.val < r₀.val then
                  s.aug ((h0_upd j hj) ▸ ((updX r₀ hr₀_pos b).val j).2) else 1) =
                ∏ j : ZMod ℓ, if hj : j.val < r₀.val then s.aug ((h0 j hj) ▸ (x.val j).2) else 1 :=
              Finset.prod_congr rfl fun j _ ↦ by
                by_cases hj : j.val < r₀.val
                · have hne : j ≠ r₀ := fun h ↦ by subst h; omega
                  rw [dite_eq_left hj, dite_eq_left hj]
                  exact haug_eq ((updX r₀ hr₀_pos b).val j) (x.val j)
                    (Function.update_of_ne hne _ _) _ _
                · simp [hj]
            rw [hprod_eq]; congr 1
            have hdeg_eq : Function.update (updX r₀ hr₀_pos b).deg r₀
                (((updX r₀ hr₀_pos b).val r₀).1 + 1) = x.deg := by
              funext j
              by_cases hj : j = r₀
              · subst hj
                simp [updX, PowCell.deg_apply, PowCell.update_val, Nat.sub_add_cancel hr₀_pos]
              · simp [updX, PowCell.deg_apply, PowCell.update_val, hj]
            refine powTensor_congr_deg hdeg_eq _ _ _ _ fun j ↦ ?_
            by_cases hjr : j = r₀
            · subst j; simp only [↓reduceDIte, Function.update_self]
              have hu : (updX r₀ hr₀_pos b).val r₀ = ⟨(x.val r₀).1 - 1, b⟩ :=
                Function.update_self r₀ _ x.val
              have hs : ∀ s₁ : (d : ℕ) × C.B d, s₁ = ⟨(x.val r₀).1 - 1, b⟩ →
                  HEq (s.homotopy s₁.1 s₁.2) (s.homotopy ((x.val r₀).1 - 1) b) := by
                rintro _ rfl; rfl
              exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
                ((hs _ hu).trans (cast_finsupp_heq _ _).symm)))
            · by_cases hj : j.val < r₀.val
              · simp only [hjr, hj, ↓reduceDIte, Function.update_of_ne hjr, base]
                exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
                  (cast_finsupp_heq_symm (h0 j hj) _).symm))
              · simp only [hjr, hj, ↓reduceDIte, Function.update_of_ne hjr, base]
                have hu : (updX r₀ hr₀_pos b).val j = x.val j :=
                  Function.update_of_ne hjr _ _
                have hs : ∀ s₁ : (d : ℕ) × C.B d, s₁ = x.val j →
                    HEq (Finsupp.single s₁.2 (1 : k)) (Finsupp.single (x.val j).2 (1 : k)) := by
                  rintro _ rfl; rfl
                exact eq_of_heq ((cast_finsupp_heq _ _).trans
                  ((cast_finsupp_heq _ _).trans (hs _ hu)))
          rw [h2_eq]
          trans ((∏ j : ZMod ℓ,
              if hj : j.val < r₀.val then s.aug ((h0 j hj) ▸ (x.val j).2) else 1) •
              powTensor x.deg x.sum_deg (Function.update base r₀
                (C.diffLin (x.val r₀).1 (s.homotopy (x.val r₀).1 (x.val r₀).2))) +
            (∏ j : ZMod ℓ, if hj : j.val < r₀.val then s.aug ((h0 j hj) ▸ (x.val j).2) else 1) •
              powTensor x.deg x.sum_deg (Function.update base r₀
                (show C.B (x.val r₀).1 →₀ k from (Nat.sub_add_cancel hr₀_pos) ▸
                  s.homLin ((x.val r₀).1 - 1) (C.diff ((x.val r₀).1 - 1)
                    ((Nat.sub_add_cancel hr₀_pos).symm ▸ (x.val r₀).2)))))
          · congr 2
            refine powTensor_congr_deg hupd_eq _ _ _ _ fun j ↦ ?_
            by_cases hjr : j = r₀
            · subst hjr; simp only [↓reduceDIte, Function.update_self, powContractVec]
              have hstep : ∀ (d : ℕ) (b : C.B d) (d1 d2 : ℕ)
                  (h1 : d1 = d + 1) (h2 : d2 = d1 - 1) (h3 : d2 = d) (hpos : 0 < d1),
                  (h3 ▸ (h2.symm ▸ C.diffLin (d1 - 1)
                    ((Nat.sub_add_cancel hpos).symm ▸ (h1.symm ▸ s.homotopy d b))) : C.B d →₀ k) =
                    C.diffLin d (s.homotopy d b) := by
                intro d b d1 d2 h1 h2 h3 _; subst h1; subst h3; rfl
              exact hstep (x.val j).1 (x.val j).2 _ _ (by simp) (by simp) (congrFun hupd_eq j)
                (by simp)
            · by_cases hj : j.val < r₀.val
              · simp only [hjr, hj, ↓reduceDIte, Function.update_of_ne hjr, base, powContractVec]
                exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
                  ((cast_finsupp_heq _ _).trans (cast_finsupp_heq_symm (h0 j hj) _).symm)))
              · simp only [hjr, hj, ↓reduceDIte, Function.update_of_ne hjr, base, powContractVec]
                exact eq_of_heq ((cast_finsupp_heq _ _).trans
                  ((cast_finsupp_heq _ _).trans (cast_finsupp_heq _ _)))
          rw [← smul_add, ← powTensor_update_add]
          have hcs : C.diffLin (x.val r₀).1 (s.homotopy (x.val r₀).1 (x.val r₀).2) +
              ((Nat.sub_add_cancel hr₀_pos) ▸
                s.homLin ((x.val r₀).1 - 1) (C.diff ((x.val r₀).1 - 1)
                  ((Nat.sub_add_cancel hr₀_pos).symm ▸ (x.val r₀).2))) =
              Finsupp.single (x.val r₀).2 (1 : k) := by
            have hstep : ∀ (d : ℕ) (hpos : 0 < d) (v : C.B d),
                C.diffLin d (s.homotopy d v) +
                  ((Nat.sub_add_cancel hpos) ▸
                    s.homLin (d - 1) (C.diff (d - 1) ((Nat.sub_add_cancel hpos).symm ▸ v))) =
                  Finsupp.single v (1 : k) := by
              intro d hpos v
              obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hpos).symm⟩
              exact s.contract_succ m v
            exact hstep (x.val r₀).1 hr₀_pos (x.val r₀).2
          rw [hcs]
          have hfn : Function.update base r₀ (Finsupp.single (x.val r₀).2 (1 : k)) =
              fun j ↦ if hjr : j = r₀ then hjr ▸ Finsupp.single (x.val r₀).2 (1 : k)
                else if hj : j.val < r₀.val then
                  (show C.B (x.val j).1 →₀ k from (h0 j hj) ▸ Finsupp.single s.unit 1)
                else Finsupp.single (x.val j).2 1 := by
            funext j; by_cases hj : j = r₀
            · subst hj; simp
            · simp [base, hj]
          rw [hfn, powContract_eval_r s ℓ (n + 1) x r₀ h0, mul_one]
          unfold powContractState; rw [dite_eq_left h0]
          congr 2; apply PowCell.ext; funext j
          by_cases hjr : j = r₀
          · subst hjr; simp
          · by_cases hj : j.val < r₀.val <;> simp [hjr, hj]
        · have hr_lt : r.val < r₀.val := lt_of_le_of_ne hrle fun h ↦ hrr₀ (ZMod.val_injective ℓ h)
          have hr0 : (x.val r).1 = 0 := hlt_r₀ r hr_lt
          rw [ite_eq_right hrr₀, dite_eq_right (by omega), add_zero]
          exact powContract_zero_coord_step s ℓ (n + 1) x r h0 hr0
            (powContractVec s ℓ (n + 1) x r h0) (by simp [powContractVec])
            (fun j hjr hj ↦ by simp [powContractVec, hjr, hj])
            (fun j hjr hj ↦ by simp [powContractVec, hjr, hj])
      · intro i _ hir
        by_cases hi : 0 < (x.val i).1
        · have hir_gt : r.val < i.val := by
            have hne : i.val ≠ r.val := fun h ↦ hir (ZMod.val_injective ℓ h)
            by_contra hnot; have := h0 i (by omega); omega
          have hi_upd : 0 < Function.update x.deg r ((x.val r).1 + 1) i := by
            rwa [Function.update_of_ne hir]
          rw [dite_eq_left hi_upd, dite_eq_left hi]
          have hpre_inc : prefixDegSum (Function.update x.deg r ((x.val r).1 + 1)) i =
              prefixDegSum x.deg i + 1 := by
            simp_rw [prefixDegSum_eq]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
            simp only [hir_gt, ↓reduceIte, Function.update_self]
            have he : ∑ j ∈ Finset.univ.erase r,
                (if j.val < i.val then Function.update x.deg r ((x.val r).1 + 1) j else 0) =
                ∑ j ∈ Finset.univ.erase r, if j.val < i.val then x.deg j else 0 :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [he]; change ((x.val r).1 + 1) + _ = ((x.val r).1 + _) + 1; omega
          rw [hpre_inc, pow_succ, mul_neg_one, neg_zsmul, smul_neg, neg_add_eq_zero, smul_comm]
          congr 1
          set deg' := Function.update (Function.update x.deg r ((x.val r).1 + 1)) i
            (Function.update x.deg r ((x.val r).1 + 1) i - 1)
          let base : ∀ j : ZMod ℓ, C.B (deg' j) →₀ k := fun j ↦
            if hji : j = i then 0
            else if hjr : j = r then
              (by rw [hjr]; simp [deg', Ne.symm hir] : deg' j = (x.val r).1 + 1).symm ▸
                s.homotopy (x.val r).1 (x.val r).2
            else if hj : j.val < r.val then
              (by dsimp only [deg']; rw [Function.update_of_ne hji, Function.update_of_ne hjr]
                  exact h0 j hj : deg' j = 0).symm ▸ Finsupp.single s.unit (1 : k)
            else
              (by dsimp only [deg']; rw [Function.update_of_ne hji, Function.update_of_ne hjr] :
                deg' j = (x.val j).1).symm ▸ Finsupp.single (x.val j).2 (1 : k)
          trans ((∏ j : ZMod ℓ, if hj : j.val < r.val then s.aug ((h0 j hj) ▸ (x.val j).2) else 1) •
              powTensor deg' (sum_update_nat_sub_one (Function.update x.deg r ((x.val r).1 + 1))
                (sum_update_nat_add_one x.deg x.sum_deg r) i hi_upd)
                (Function.update base i (Finsupp.linearCombination k
                  (fun b : C.B ((x.val i).1 - 1) ↦
                    (by simp [deg', hir] : deg' i = (x.val i).1 - 1).symm ▸
                      Finsupp.single b (1 : k))
                  (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)))))
          · congr 1
            congr 1; funext j
            by_cases hji : j = i
            · subst hji
              have hnotlt : ¬ j.val < r.val := by omega
              simp only [hir, hnotlt, ↓reduceDIte, Function.update_self, powContractVec]
              have hstep : ∀ (d1 d2 d3 : ℕ) (h1 : d1 = d2) (h2 : d3 = d1 - 1) (h3 : d3 = d2 - 1)
                  (hpos1 : 0 < d1) (hpos2 : 0 < d2) (v : C.B d2),
                  (h2.symm ▸ C.diffLin (d1 - 1)
                    ((Nat.sub_add_cancel hpos1).symm ▸ (h1.symm ▸ Finsupp.single v (1 : k))) :
                    C.B d3 →₀ k) =
                  Finsupp.linearCombination k
                    (fun b : C.B (d2 - 1) ↦ (h3.symm ▸ Finsupp.single b (1 : k) : C.B d3 →₀ k))
                    (C.diff (d2 - 1) ((Nat.sub_add_cancel hpos2).symm ▸ v)) := by
                rintro _ _ _ rfl rfl _ _ _ v
                rw [cast_single, BasisComplex.diffLin_single, one_smul,
                  linearCombination_single_one]
              exact hstep (Function.update x.deg r ((x.val r).1 + 1) j) (x.val j).1 (deg' j)
                (Function.update_of_ne hir _ _) (by simp [deg']) (by simp [deg', hir]) hi_upd hi
                (x.val j).2
            · by_cases hjr : j = r
              · subst hjr
                simp only [hji, ↓reduceDIte, Function.update_of_ne hji, base, powContractVec]
                exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
                  (cast_finsupp_heq _ _).symm))
              · by_cases hj : j.val < r.val
                · simp only [hji, hjr, hj, ↓reduceDIte, Function.update_of_ne hji, base,
                    powContractVec]
                  exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
                    (cast_finsupp_heq _ _).symm))
                · simp only [hji, hjr, hj, ↓reduceDIte, Function.update_of_ne hji, base,
                    powContractVec]
                  exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
                    (cast_finsupp_heq _ _).symm))
          rw [powTensor_update_linearCombination, Finsupp.smul_sum]
          refine Finsupp.sum_congr fun b _ ↦ ?_
          rw [smul_comm]; congr 1
          unfold powContractTerm powContractVec
          have h0_upd : ∀ j : ZMod ℓ, j.val < r.val → ((updX i hi b).val j).1 = 0 := fun j hj ↦ by
            dsimp only [updX, PowCell.update_val]
            rw [Function.update_of_ne (fun h ↦ by subst h; omega)]
            exact h0 j hj
          rw [dite_eq_left h0_upd]
          have hprod_eq :
              ∏ j : ZMod ℓ, (if hj : j.val < r.val then
                s.aug ((h0_upd j hj) ▸ ((updX i hi b).val j).2) else 1) =
              ∏ j : ZMod ℓ, if hj : j.val < r.val then s.aug ((h0 j hj) ▸ (x.val j).2) else 1 :=
            Finset.prod_congr rfl fun j _ ↦ by
              by_cases hj : j.val < r.val
              · have hne : j ≠ i := fun h ↦ by subst h; omega
                rw [dite_eq_left hj, dite_eq_left hj]
                exact haug_eq ((updX i hi b).val j) (x.val j) (Function.update_of_ne hne _ _) _ _
              · simp [hj]
          rw [hprod_eq]; congr 1
          have hdeg_comm : deg' = Function.update (updX i hi b).deg r
              (((updX i hi b).val r).1 + 1) := by
            funext j
            by_cases hji : j = i
            · subst hji; simp [deg', updX, PowCell.deg_apply, PowCell.update_val, hir]
            · by_cases hjr : j = r
              · subst hjr; simp [deg', updX, PowCell.update_val, Ne.symm hir]
              · simp [deg', updX, PowCell.deg_apply, PowCell.update_val, hji, hjr]
          refine powTensor_congr_deg hdeg_comm _ _ _ _ fun j ↦ ?_
          by_cases hji : j = i
          · subst hji
            have hnotlt : ¬ j.val < r.val := by omega
            simp only [hir, hnotlt, ↓reduceDIte, Function.update_self]
            have hu : (updX j hi b).val j = ⟨(x.val j).1 - 1, b⟩ := Function.update_self j _ x.val
            have hs : ∀ s₁ : (d : ℕ) × C.B d, s₁ = ⟨(x.val j).1 - 1, b⟩ →
                HEq (Finsupp.single b (1 : k)) (Finsupp.single s₁.2 (1 : k)) := by
              rintro _ rfl; rfl
            exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
              ((hs _ hu).trans (cast_finsupp_heq _ _).symm)))
          · by_cases hjr : j = r
            · subst hjr
              simp only [hji, ↓reduceDIte, Function.update_of_ne hji, base]
              have hu : (updX i hi b).val j = x.val j :=
                Function.update_of_ne (Ne.symm hir) _ _
              have hs : ∀ s₁ : (d : ℕ) × C.B d, s₁ = x.val j →
                  HEq (s.homotopy (x.val j).1 (x.val j).2) (s.homotopy s₁.1 s₁.2) := by
                rintro _ rfl; rfl
              exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
                ((hs _ hu).trans (cast_finsupp_heq _ _).symm)))
            · by_cases hj : j.val < r.val
              · simp only [hji, hjr, hj, ↓reduceDIte, Function.update_of_ne hji, base]
                exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
                  (cast_finsupp_heq _ _).symm))
              · simp only [hji, hjr, hj, ↓reduceDIte, Function.update_of_ne hji, base]
                have hu : (updX i hi b).val j = x.val j := Function.update_of_ne hji _ _
                have hs : ∀ s₁ : (d : ℕ) × C.B d, s₁ = x.val j →
                    HEq (Finsupp.single (x.val j).2 (1 : k)) (Finsupp.single s₁.2 (1 : k)) := by
                  rintro _ rfl; rfl
                exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans
                  ((hs _ hu).trans (cast_finsupp_heq _ _).symm)))
        · have hi_upd : ¬ 0 < Function.update x.deg r ((x.val r).1 + 1) i := by
            rwa [Function.update_of_ne hir]
          simp [hi, hi_upd]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hsum_all : ∑ r : ZMod ℓ,
        ((C.pow ℓ).diffLin (n + 1) (powContractTerm s ℓ (n + 1) x r) +
          (C.powDiff ℓ n x).sum (fun y c ↦ c • powContractTerm s ℓ n y r)) =
        (∑ m ∈ Finset.range r₀.val,
          (powContractState s ℓ (n + 1) x m - powContractState s ℓ (n + 1) x (m + 1))) +
        powContractState s ℓ (n + 1) x r₀.val := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : ZMod ℓ ↦ r.val ≤ r₀.val)]
      have hgt0 : ∑ r ∈ Finset.univ.filter (fun r : ZMod ℓ ↦ ¬ r.val ≤ r₀.val),
          ((C.pow ℓ).diffLin (n + 1) (powContractTerm s ℓ (n + 1) x r) +
            (C.powDiff ℓ n x).sum (fun y c ↦ c • powContractTerm s ℓ n y r)) = 0 :=
        Finset.sum_eq_zero fun r hr ↦
          hterm_gt r (Nat.lt_of_not_le (Finset.mem_filter.mp hr).2)
      rw [hgt0, add_zero,
        ← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, le_refl r₀.val⟩),
        hterm_le r₀ le_rfl, ite_eq_left rfl, add_comm (powContractState s ℓ (n + 1) x r₀.val)]
      congr 1
      refine Finset.sum_nbij' (fun r ↦ r.val) (fun m ↦ (m : ZMod ℓ)) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
        have hle : r.val ≤ r₀.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
        exact Finset.mem_range.mpr (lt_of_le_of_ne hle fun h ↦ hne (ZMod.val_injective ℓ h))
      · intro m hm
        have hmlt : m < r₀.val := Finset.mem_range.mp hm
        have hmℓ : m < ℓ := lt_trans hmlt (ZMod.val_lt r₀)
        rw [Finset.mem_erase, Finset.mem_filter]
        refine ⟨fun h ↦ by
            have := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt hmℓ] at this; omega,
          Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hmℓ]; exact le_of_lt hmlt⟩
      · intro r _; exact ZMod.natCast_zmod_val r
      · intro m hm
        exact ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hm) (ZMod.val_lt r₀))
      · intro r hr
        rw [hterm_le r (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2,
          ite_eq_right (Finset.ne_of_mem_erase hr)]
    change ∑ r : ZMod ℓ,
        ((C.pow ℓ).diffLin (n + 1) (powContractTerm s ℓ (n + 1) x r) +
          (C.powDiff ℓ n x).sum fun y c ↦ c • powContractTerm s ℓ n y r) = _
    rw [hsum_all, Finset.sum_range_sub', sub_add_cancel]
    unfold powContractState; rw [dite_eq_left (fun _ hj ↦ by omega)]
    simp only [Nat.not_lt_zero, ↓reduceDIte, Finset.prod_const_one, one_smul, ↓reduceIte]

@[simp]
theorem BasisContraction.pow_aug {C : BasisComplex k} (s : BasisContraction C) (ℓ : ℕ) [NeZero ℓ]
    (x : PowCell C.B ℓ 0) :
    (s.pow ℓ).aug x = ∏ i : ZMod ℓ,
      s.aug ((Finset.sum_eq_zero_iff.mp x.sum_deg i (Finset.mem_univ i)) ▸ (x.val i).2) := rfl

/-- If `f : BasisHom C D` preserves `aug`, `unit`, and `homotopy`, then `f.pow ℓ` commutes with
the telescoping contracting homotopy `BasisContraction.pow`. -/
theorem BasisHom.pow_contraction {C D : BasisComplex k} {sC : BasisContraction C}
    {sD : BasisContraction D} (f : BasisHom C D) (ℓ : ℕ) [NeZero ℓ]
    (haug : ∀ x : C.B 0, sD.augLin (f.map 0 x) = sC.aug x)
    (hunit : f.map 0 sC.unit = Finsupp.single sD.unit (1 : k))
    (hhom : ∀ n (x : C.B n), f.toLin (n + 1) (sC.homotopy n x) = sD.homLin n (f.map n x))
    (n : ℕ) (z : (C.pow ℓ).B n →₀ k) :
    (f.pow ℓ).toLin (n + 1) ((sC.pow ℓ).homLin n z) =
      (sD.pow ℓ).homLin n ((f.pow ℓ).toLin n z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x c =>
    rw [BasisContraction.homLin_single, map_smul, BasisHom.toLin_single, map_smul]; congr 1
    change (f.pow ℓ).toLin (n + 1) (∑ r : ZMod ℓ, powContractTerm sC ℓ n x r) =
      (sD.pow ℓ).homLin n (powTensor x.deg x.sum_deg (fun i ↦ f.map (x.val i).1 (x.val i).2))
    rw [map_sum]
    have hsum_rhs : (sD.pow ℓ).homLin n (powTensor x.deg x.sum_deg
        (fun i ↦ f.map (x.val i).1 (x.val i).2)) =
        ∑ g ∈ Fintype.piFinset (fun i ↦ (f.map (x.val i).1 (x.val i).2).support),
          (∏ i, f.map (x.val i).1 (x.val i).2 (g i)) •
            ∑ r : ZMod ℓ, powContractTerm sD ℓ n ⟨fun i ↦ ⟨x.deg i, g i⟩, x.sum_deg⟩ r := by
      simp_rw [powTensor_eq]; rw [map_sum]
      refine Finset.sum_congr rfl fun g _ ↦
        BasisContraction.homLin_single (sD.pow ℓ) n ⟨fun i ↦ ⟨x.deg i, g i⟩, x.sum_deg⟩ _
    rw [hsum_rhs]
    simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h0 : ∀ j : ZMod ℓ, j.val < r.val → (x.val j).1 = 0
    · unfold powContractTerm
      rw [dite_eq_left h0, map_smul]
      ext w
      rw [Finsupp.smul_apply, smul_eq_mul, finsupp_sum_eval]
      have hLHS : ((f.pow ℓ).toLin (n + 1)
          (powTensor (Function.update x.deg r ((x.val r).1 + 1))
            (sum_update_nat_add_one x.deg x.sum_deg r) (powContractVec sC ℓ n x r h0))) w =
          if hw : ∀ j : ZMod ℓ, (w.val j).1 = Function.update x.deg r ((x.val r).1 + 1) j then
            ∏ j : ZMod ℓ,
              if hjr : j = r then
                (sD.homLin (x.val r).1 (f.map (x.val r).1 (x.val r).2))
                  ((by rw [hw r]; simp : (w.val r).1 = (x.val r).1 + 1) ▸ (w.val r).2)
              else if hj : j.val < r.val then
                (Finsupp.single sD.unit (1 : k))
                  ((by rw [hw j, Function.update_of_ne hjr]; exact h0 j hj : (w.val j).1 = 0) ▸
                    (w.val j).2)
              else
                (f.map (x.val j).1 (x.val j).2)
                  ((by rw [hw j, Function.update_of_ne hjr] : (w.val j).1 = (x.val j).1) ▸
                    (w.val j).2)
          else 0 := by
        simp_rw [powTensor_eq]; rw [map_sum, finsupp_sum_eval]
        have hsingle_l : ∀ g : ∀ j : ZMod ℓ, C.B (Function.update x.deg r ((x.val r).1 + 1) j),
            ((f.pow ℓ).toLin (n + 1) (Finsupp.single
              ⟨fun j ↦ ⟨Function.update x.deg r ((x.val r).1 + 1) j, g j⟩,
                sum_update_nat_add_one x.deg x.sum_deg r⟩
              (∏ j, powContractVec sC ℓ n x r h0 j (g j)))) w =
            (∏ j, powContractVec sC ℓ n x r h0 j (g j)) *
              (f.pow ℓ).map (n + 1)
                ⟨fun j ↦ ⟨Function.update x.deg r ((x.val r).1 + 1) j, g j⟩,
                  sum_update_nat_add_one x.deg x.sum_deg r⟩ w := fun g ↦ by
          rw [BasisHom.toLin_single, Finsupp.smul_apply, smul_eq_mul]
        simp_rw [hsingle_l]
        by_cases hw : ∀ j : ZMod ℓ, (w.val j).1 = Function.update x.deg r ((x.val r).1 + 1) j
        · rw [dite_eq_left hw]
          have hmap_w : ∀ g : ∀ j : ZMod ℓ, C.B (Function.update x.deg r ((x.val r).1 + 1) j),
              (f.pow ℓ).map (n + 1)
                ⟨fun j ↦ ⟨Function.update x.deg r ((x.val r).1 + 1) j, g j⟩,
                  sum_update_nat_add_one x.deg x.sum_deg r⟩ w =
              ∏ j : ZMod ℓ, f.map (Function.update x.deg r ((x.val r).1 + 1) j) (g j)
                ((hw j) ▸ (w.val j).2) := fun g ↦ by
            change powTensor _ _ _ w = _; rw [powTensor_apply, dite_eq_left hw]
          simp_rw [hmap_w, ← Finset.prod_mul_distrib]
          rw [← Finset.prod_univ_sum
            (t := fun j : ZMod ℓ ↦ (powContractVec sC ℓ n x r h0 j).support)
            (f := fun j b ↦ (powContractVec sC ℓ n x r h0 j b *
              f.map (Function.update x.deg r ((x.val r).1 + 1) j) b ((hw j) ▸ (w.val j).2) : k))]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hsum_cast : ∀ (d1 d2 d3 : ℕ) (h1 : d1 = d2) (h2 : d3 = d1) (h3 : d3 = d2)
              (u : C.B d2 →₀ k) (v : D.B d3),
              ∑ b ∈ (h1.symm ▸ u : C.B d1 →₀ k).support,
                (h1.symm ▸ u : C.B d1 →₀ k) b * f.map d1 b (h2 ▸ v) =
              f.toLin d2 u (h3 ▸ v) := by
            rintro _ _ _ rfl rfl _ u v
            rw [BasisHom.toLin_eq, Finsupp.linearCombination_apply, Finsupp.sum, finsupp_sum_eval]
            refine Finset.sum_congr rfl fun b _ ↦ by rw [Finsupp.smul_apply, smul_eq_mul]
          unfold powContractVec
          by_cases hjr : j = r
          · subst hjr; rw [dite_eq_left rfl, dite_eq_left rfl, ← hhom (x.val j).1 (x.val j).2]
            exact hsum_cast (Function.update x.deg j ((x.val j).1 + 1) j) ((x.val j).1 + 1)
              (w.val j).1 (Function.update_self _ _ _) (hw j) (by rw [hw j]; simp) _ (w.val j).2
          · by_cases hj : j.val < r.val
            · simp only [hjr, hj, ↓reduceDIte]
              have hstep : ∀ (d d3 : ℕ) (hd : d = 0) (h2 : d3 = d) (h3 : d3 = 0) (v : D.B d3),
                  ∑ b ∈ (hd.symm ▸ Finsupp.single sC.unit (1 : k) : C.B d →₀ k).support,
                    (hd.symm ▸ Finsupp.single sC.unit (1 : k) : C.B d →₀ k) b *
                      f.map d b (h2 ▸ v) =
                  Finsupp.single sD.unit (1 : k) (h3 ▸ v) := by
                rintro _ _ rfl rfl _ v
                change (Finsupp.single sC.unit (1 : k)).sum (fun b c ↦ c * f.map 0 b v) = _
                rw [Finsupp.sum_single_index (zero_mul _), one_mul, hunit]
              exact hstep (Function.update x.deg r ((x.val r).1 + 1) j) (w.val j).1
                (by rw [Function.update_of_ne hjr]; exact h0 j hj) (hw j)
                (by rw [hw j, Function.update_of_ne hjr]; exact h0 j hj) (w.val j).2
            · simp only [hjr, hj, ↓reduceDIte]
              have hstep : ∀ (d1 d2 d3 : ℕ) (hd : d1 = d2) (h2 : d3 = d1) (h3 : d3 = d2)
                  (x0 : C.B d2) (v : D.B d3),
                  ∑ b ∈ (hd.symm ▸ Finsupp.single x0 (1 : k) : C.B d1 →₀ k).support,
                    (hd.symm ▸ Finsupp.single x0 (1 : k) : C.B d1 →₀ k) b *
                      f.map d1 b (h2 ▸ v) =
                  f.map d2 x0 (h3 ▸ v) := by
                rintro _ _ _ rfl rfl _ x0 v
                change (Finsupp.single x0 (1 : k)).sum (fun b c ↦ c * f.map _ b v) = _
                rw [Finsupp.sum_single_index (zero_mul _), one_mul]
              exact hstep (Function.update x.deg r ((x.val r).1 + 1) j) (x.val j).1 (w.val j).1
                (Function.update_of_ne hjr _ _) (hw j)
                (by rw [hw j, Function.update_of_ne hjr]) (x.val j).2 (w.val j).2
        · simp only [hw, ↓reduceDIte]
          refine Finset.sum_eq_zero fun g _ ↦ by
            change _ * powTensor _ _ _ w = 0; rw [powTensor_apply]; simp [hw]
      rw [hLHS]
      by_cases hw : ∀ j : ZMod ℓ, (w.val j).1 = Function.update x.deg r ((x.val r).1 + 1) j
      · rw [dite_eq_left hw]
        have hcast_ev : ∀ {a b c : ℕ} (h1 : a = b) (h2 : c = b) (h3 : c = a)
            (u : D.B b →₀ k) (v : D.B c),
            (h1.symm ▸ u : D.B a →₀ k) (h3 ▸ v) = u (h2 ▸ v) := by
          rintro _ _ _ rfl rfl _ _ _; rfl
        have hsum_rhs : ∑ g ∈ Fintype.piFinset (fun i ↦ (f.map (x.val i).1 (x.val i).2).support),
            ((∏ i : ZMod ℓ, f.map (x.val i).1 (x.val i).2 (g i)) •
              powContractTerm sD ℓ n ⟨fun i ↦ ⟨x.deg i, g i⟩, x.sum_deg⟩ r) w =
            ∑ g ∈ Fintype.piFinset (fun i ↦ (f.map (x.val i).1 (x.val i).2).support),
              ∏ j : ZMod ℓ,
                f.map (x.val j).1 (x.val j).2 (g j) *
                  ((if hj : j.val < r.val then sD.aug ((h0 j hj) ▸ g j) else 1) *
                    if hjr : j = r then
                      (sD.homotopy (x.val j).1 (g j))
                        ((by rw [hw j, hjr]; simp : (w.val j).1 = (x.val j).1 + 1) ▸ (w.val j).2)
                    else if hj : j.val < r.val then
                      (Finsupp.single sD.unit (1 : k))
                        ((by rw [hw j, Function.update_of_ne hjr]; exact h0 j hj :
                          (w.val j).1 = 0) ▸ (w.val j).2)
                    else
                      (Finsupp.single (g j) (1 : k))
                        ((by rw [hw j, Function.update_of_ne hjr] :
                          (w.val j).1 = (x.val j).1) ▸ (w.val j).2)) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          unfold powContractTerm
          rw [dite_eq_left h0, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
            powTensor_apply, dite_eq_left hw, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          congr 2; unfold powContractVec
          by_cases hjr : j = r
          · subst hjr; rw [dite_eq_left rfl, dite_eq_left rfl]
            exact hcast_ev (by simp) (by rw [hw j]; simp) (hw j) _ _
          · by_cases hj : j.val < r.val
            · simp only [hjr, hj, ↓reduceDIte]
              exact hcast_ev (by rw [Function.update_of_ne hjr]; exact h0 j hj)
                (by rw [hw j, Function.update_of_ne hjr]; exact h0 j hj) (hw j) _ _
            · simp only [hjr, hj, ↓reduceDIte]
              exact hcast_ev (Function.update_of_ne hjr _ _)
                (by rw [hw j, Function.update_of_ne hjr]) (hw j) _ _
        change _ = ∑ g ∈ Fintype.piFinset (fun i ↦ (f.map (x.val i).1 (x.val i).2).support),
            ((∏ i : ZMod ℓ, f.map (x.val i).1 (x.val i).2 (g i)) •
              powContractTerm sD ℓ n ⟨fun i ↦ ⟨x.deg i, g i⟩, x.sum_deg⟩ r) w
        rw [hsum_rhs, ← Finset.prod_univ_sum
          (t := fun i : ZMod ℓ ↦ (f.map (x.val i).1 (x.val i).2).support)
          (f := fun j b ↦ f.map (x.val j).1 (x.val j).2 b *
            ((if hj : j.val < r.val then sD.aug ((h0 j hj) ▸ b) else 1) *
              if hjr : j = r then
                (sD.homotopy (x.val j).1 b)
                  ((by rw [hw j, hjr]; simp : (w.val j).1 = (x.val j).1 + 1) ▸ (w.val j).2)
              else if hj : j.val < r.val then
                (Finsupp.single sD.unit (1 : k))
                  ((by rw [hw j, Function.update_of_ne hjr]; exact h0 j hj : (w.val j).1 = 0) ▸
                    (w.val j).2)
              else
                (Finsupp.single b (1 : k))
                  ((by rw [hw j, Function.update_of_ne hjr] : (w.val j).1 = (x.val j).1) ▸
                    (w.val j).2))),
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hjr : j = r
        · subst hjr; simp only [Nat.lt_irrefl, ↓reduceDIte, one_mul]
          rw [BasisContraction.homLin_eq, Finsupp.linearCombination_apply, Finsupp.sum,
            finsupp_sum_eval]
          refine Finset.sum_congr rfl fun b _ ↦ by rw [Finsupp.smul_apply, smul_eq_mul]
        · by_cases hj : j.val < r.val
          · simp only [hjr, hj, ↓reduceDIte]; rw [← haug ((h0 j hj) ▸ (x.val j).2)]
            have hstep : ∀ (d : ℕ) (hd : d = 0) (v : C.B d) (w0 : D.B 0),
                ∑ b ∈ (f.map d v).support, f.map d v b * (sD.aug (hd ▸ b) *
                  Finsupp.single sD.unit (1 : k) w0) =
                sD.augLin (f.map 0 (hd ▸ v)) * Finsupp.single sD.unit (1 : k) w0 := by
              rintro _ rfl v w0
              rw [BasisContraction.augLin_eq, Finsupp.linearCombination_apply, Finsupp.sum,
                Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ ↦ by rw [smul_eq_mul, mul_assoc]
            exact (hstep (x.val j).1 (h0 j hj) (x.val j).2 _).symm
          · simp only [hjr, hj, ↓reduceDIte, one_mul]
            have hsingle_eq : ∀ b : D.B (x.val j).1,
                f.map (x.val j).1 (x.val j).2 b *
                  Finsupp.single b (1 : k)
                    ((by rw [hw j, Function.update_of_ne hjr] : (w.val j).1 = (x.val j).1) ▸
                      (w.val j).2) =
                if b = (by rw [hw j, Function.update_of_ne hjr] : (w.val j).1 = (x.val j).1) ▸
                    (w.val j).2 then f.map (x.val j).1 (x.val j).2 b else 0 := fun b ↦ by
              by_cases hb : b = (by rw [hw j, Function.update_of_ne hjr] :
                  (w.val j).1 = (x.val j).1) ▸ (w.val j).2
              · subst hb; simp
              · rw [Finsupp.single_eq_of_ne (Ne.symm hb), mul_zero, ite_eq_right hb]
            simp_rw [hsingle_eq]
            by_cases hmem : ((by rw [hw j, Function.update_of_ne hjr] :
                (w.val j).1 = (x.val j).1) ▸ (w.val j).2) ∈ (f.map (x.val j).1 (x.val j).2).support
            · rw [Finset.sum_ite_eq', ite_eq_left hmem]
            · rw [Finset.sum_ite_eq', ite_eq_right hmem]; exact (Finsupp.notMem_support_iff.mp hmem)
      · simp only [hw, ↓reduceDIte, mul_zero]; symm
        refine Finset.sum_eq_zero fun g _ ↦ by
          rw [dite_eq_left h0, Finsupp.smul_apply, Finsupp.smul_apply, powTensor_apply,
            dite_eq_right hw, smul_zero, smul_zero]
    · unfold powContractTerm; rw [dite_eq_right h0, map_zero]; symm
      refine Finset.sum_eq_zero fun g _ ↦ by rw [dite_eq_right h0, smul_zero]

end TensorPowerContraction

end PaperLib.Algebra.KTheory.QuillenFiniteField
