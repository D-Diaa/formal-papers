/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlDyadicAlgebra
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlStableLimit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable Dyadic Odd-`q` Pure-Polynomial Inverse Limit

This module constructs the generic pure-polynomial inverse-limit algebra isomorphism
`stableGLCohomologyEquivDyadicPoly :`
`StableGLCohomologyRing F 2 ≃ₐ[ZMod 2] MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2)`
and the degree-preserving linear equivalence `dyadicStablePolyLinearEquivLangFrob` to
`LangFrobE2Alg (ZMod 2)` / `langFrobCohomologyEquivTensorModTwo`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§6–7.
-/

public noncomputable section

open Matrix
open PaperLib.Algebra.KTheory.QuillenFiniteField.PolyExteriorDga
open PaperLib.Algebra.KTheory.QuillenFiniteField.KoszulHomotopy
open scoped BigOperators DirectSum TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### Dyadic Odd-`q` Pure-Polynomial Inverse Limit (`MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2)`) -/

section DyadicOddQInverseLimit

private def dyadicVarDeg : ℕ+ ⊕ ℕ+ → ℕ
  | Sum.inl j => 4 * (j : ℕ)
  | Sum.inr k => 2 * (k : ℕ) - 1

private def dyadicVarIdx : ℕ+ ⊕ ℕ+ → ℕ
  | Sum.inl j => (j : ℕ)
  | Sum.inr k => (k : ℕ)

private def dyadicBaseInclVar (N : ℕ) : (Fin (N / 2) ⊕ Fin ((N + 1) / 2)) → (ℕ+ ⊕ ℕ+)
  | Sum.inl r => Sum.inl (Nat.toPNat (r.val + 1) (Nat.succ_pos _))
  | Sum.inr k => Sum.inr (Nat.toPNat (k.val + 1) (Nat.succ_pos _))

private def dyadicBaseProjVar (N : ℕ) : (ℕ+ ⊕ ℕ+) → DyadicBasePoly N
  | Sum.inl j =>
    if h : (j : ℕ) - 1 < N / 2 then MvPolynomial.X (Sum.inl ⟨(j : ℕ) - 1, h⟩) else 0
  | Sum.inr k =>
    if h : (k : ℕ) - 1 < (N + 1) / 2 then MvPolynomial.X (Sum.inr ⟨(k : ℕ) - 1, h⟩) else 0

private lemma cohomologyRing_one_apply_ne_two {G : Type} [Group G] (d : ℕ) (hd : d ≠ 0) :
    (1 : groupCohomology.CohomologyRing (ZMod 2) G) d = 0 :=
  DirectSum.of_eq_of_ne _ _ _ hd

/-- Iterated stabilization projection `DyadicOddQAlg M →ₐ[ZMod 2] DyadicOddQAlg N` for `N ≤ M`,
killing `c_k, e_k` for `N < k ≤ M`. -/
def dyadicStabProjLe {N M : ℕ} (h : N ≤ M) :
    DyadicOddQAlg M →ₐ[ZMod 2] DyadicOddQAlg N :=
  dyadicOddQLift M
    (fun k ↦ if hk : k.val < N then dyadicC N ⟨k.val, hk⟩ else 0)
    (fun k ↦ if hk : k.val < N then dyadicE N ⟨k.val, hk⟩ else 0)
    (fun k ↦ by
      let cProj : Fin M → DyadicOddQAlg N :=
        fun j ↦ if hj : j.val < N then dyadicC N ⟨j.val, hj⟩ else 0
      have hcProj_le : ∀ t ≤ N, dyadicSeqExt M cProj t = dyadicCExt N t := fun t ht ↦ by
        cases t with
        | zero => rw [dyadicSeqExt_zero, dyadicCExt_zero]
        | succ t =>
          rw [dyadicSeqExt_succ, dyadicCExt_succ, dite_eq_left (by omega : t < M)]
      have hcProj_gt : ∀ t, N < t → dyadicSeqExt M cProj t = 0 := fun t ht ↦ by
        obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        rw [dyadicSeqExt_succ]
        split_ifs with hM
        · exact dite_eq_right (by omega : ¬ t' < N)
        · rfl
      split_ifs with hk
      · rw [dyadicE_sq N ⟨k.val, hk⟩, strictPairSum_eq, strictPairSum_eq]
        symm
        have hsub :
            (Finset.range (N + 1)).filter (fun a ↦ a < 2 * k.val + 1 - a ∧ 2 * k.val + 1 - a ≤ N) ⊆
            (Finset.range (M + 1)).filter (fun a ↦ a < 2 * k.val + 1 - a ∧ 2 * k.val + 1 - a ≤ M) :=
          fun a ha ↦ by
            have h' := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp h'.1; omega),
                h'.2.1, by omega⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun a ha ↦ ?_
          have h' := Finset.mem_filter.mp ha
          have ha_le : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp h'.1)
          rw [hcProj_le a ha_le, hcProj_le _ h'.2.2]
        · intro a ha hnot
          have h' := Finset.mem_filter.mp ha
          have hb_gt : N < 2 * k.val + 1 - a := by
            by_contra hle
            have hle' : 2 * k.val + 1 - a ≤ N := not_lt.mp hle
            exact hnot (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), h'.2.1, hle'⟩)
          rw [hcProj_gt _ hb_gt, mul_zero]
      · rw [sq, mul_zero]
        symm
        rw [strictPairSum_eq]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have h' := Finset.mem_filter.mp ha
        have hb_gt : N < 2 * k.val + 1 - a := by omega
        rw [hcProj_gt _ hb_gt, mul_zero])

@[simp]
theorem dyadicStabProjLe_dyadicC {N M : ℕ} (h : N ≤ M) (k : Fin M) :
    dyadicStabProjLe h (dyadicC M k) = if hk : k.val < N then dyadicC N ⟨k.val, hk⟩ else 0 :=
  dyadicOddQLift_dyadicC _ _ _ _ k

@[simp]
theorem dyadicStabProjLe_dyadicE {N M : ℕ} (h : N ≤ M) (k : Fin M) :
    dyadicStabProjLe h (dyadicE M k) = if hk : k.val < N then dyadicE N ⟨k.val, hk⟩ else 0 :=
  dyadicOddQLift_dyadicE _ _ _ _ k

/-- Evaluation map `MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2) →ₐ[ZMod 2] DyadicOddQAlg N` sending
`Sum.inl j ↦ c_{2j}` (if `2j ≤ N`) and `Sum.inr k ↦ e_k` (if `k ≤ N`). -/
def dyadicPolyToAlg (N : ℕ) : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2) →ₐ[ZMod 2] DyadicOddQAlg N :=
  MvPolynomial.aeval fun
    | Sum.inl j => if h : 2 * (j : ℕ) - 1 < N then dyadicC N ⟨2 * (j : ℕ) - 1, h⟩ else 0
    | Sum.inr k => if h : (k : ℕ) - 1 < N then dyadicE N ⟨(k : ℕ) - 1, h⟩ else 0

@[simp]
theorem dyadicPolyToAlg_X_inl (N : ℕ) (j : ℕ+) :
    dyadicPolyToAlg N (MvPolynomial.X (Sum.inl j)) =
      if h : 2 * (j : ℕ) - 1 < N then dyadicC N ⟨2 * (j : ℕ) - 1, h⟩ else 0 := by
  simp [dyadicPolyToAlg]

@[simp]
theorem dyadicPolyToAlg_X_inr (N : ℕ) (k : ℕ+) :
    dyadicPolyToAlg N (MvPolynomial.X (Sum.inr k)) =
      if h : (k : ℕ) - 1 < N then dyadicE N ⟨(k : ℕ) - 1, h⟩ else 0 := by
  simp [dyadicPolyToAlg]

theorem dyadicStabProjLe_comp_dyadicPolyToAlg {N M : ℕ} (h : N ≤ M) :
    (dyadicStabProjLe h).comp (dyadicPolyToAlg M) = dyadicPolyToAlg N := by
  refine MvPolynomial.algHom_ext fun v ↦ ?_
  rw [AlgHom.comp_apply]
  rcases v with j | k
  · simp only [dyadicPolyToAlg, MvPolynomial.aeval_X]
    by_cases hM : 2 * (j : ℕ) - 1 < M
    · rw [dite_eq_left hM, dyadicStabProjLe_dyadicC]
    · rw [dite_eq_right hM, map_zero, dite_eq_right (by omega)]
  · simp only [dyadicPolyToAlg, MvPolynomial.aeval_X]
    by_cases hM : (k : ℕ) - 1 < M
    · rw [dite_eq_left hM, dyadicStabProjLe_dyadicE]
    · rw [dite_eq_right hM, map_zero, dite_eq_right (by omega)]

private lemma dyadicPolyToAlg_comp_rename (N : ℕ) :
    (dyadicPolyToAlg N).comp (MvPolynomial.rename (dyadicBaseInclVar N)) = dyadicBaseToAlg N := by
  refine MvPolynomial.algHom_ext fun v ↦ ?_
  rw [AlgHom.comp_apply]
  rcases v with r | k
  · simp only [dyadicBaseInclVar, MvPolynomial.rename_X, dyadicPolyToAlg,
      dyadicBaseToAlg_X_inl, MvPolynomial.aeval_X]
    have hr : 2 * (r.val + 1) - 1 < N := by have := r.isLt; omega
    change (if h : 2 * (r.val + 1) - 1 < N then dyadicC N ⟨2 * (r.val + 1) - 1, h⟩ else 0) = _
    rw [dite_eq_left hr]
    congr 1
  · simp only [dyadicBaseInclVar, MvPolynomial.rename_X, dyadicPolyToAlg,
      dyadicBaseToAlg_X_inr, MvPolynomial.aeval_X]
    have hk : (k.val + 1) - 1 < N := by have := k.isLt; omega
    change (if h : (k.val + 1) - 1 < N then dyadicE N ⟨(k.val + 1) - 1, h⟩ else 0) = _
    rw [dite_eq_left hk]
    congr 1

private lemma rename_aeval_dyadicBaseProjVar (N : ℕ) (p : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2))
    (hbound : ∀ α ∈ p.support, ∀ v ∈ α.support,
      match v with
      | Sum.inl j => (j : ℕ) - 1 < N / 2
      | Sum.inr k => (k : ℕ) - 1 < (N + 1) / 2) :
    MvPolynomial.rename (dyadicBaseInclVar N) (MvPolynomial.aeval (dyadicBaseProjVar N) p) = p := by
  rw [MvPolynomial.as_sum p, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [MvPolynomial.aeval_monomial, map_mul, AlgHom.commutes, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod, map_prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [map_pow]; congr 1
  have hlt := hbound α hα v hv
  rcases v with j | k
  · dsimp only [dyadicBaseProjVar]
    rw [dite_eq_left hlt, MvPolynomial.rename_X]
    congr 1; dsimp only [dyadicBaseInclVar]
    congr 1; apply Subtype.ext; have := j.pos; change ((j : ℕ) - 1) + 1 = (j : ℕ); omega
  · dsimp only [dyadicBaseProjVar]
    rw [dite_eq_left hlt, MvPolynomial.rename_X]
    congr 1; dsimp only [dyadicBaseInclVar]
    congr 1; apply Subtype.ext; have := k.pos; change ((k : ℕ) - 1) + 1 = (k : ℕ); omega

/-- Cohomological degree of a monomial `α : (ℕ+ ⊕ ℕ+) →₀ ℕ` in the pure-polynomial stable algebra
`(ZMod 2)[c_2, c_4, …, e_1, e_2, …]`: `deg(c_{2j}) = 4j`, `deg(e_k) = 2k - 1`. -/
@[expose] def dyadicStableMonomDeg (α : (ℕ+ ⊕ ℕ+) →₀ ℕ) : ℕ :=
  α.sum fun v n ↦ (match v with | Sum.inl j => 4 * (j : ℕ) | Sum.inr k => 2 * (k : ℕ) - 1) * n

theorem dyadicStableMonomDeg_eq (α : (ℕ+ ⊕ ℕ+) →₀ ℕ) :
    dyadicStableMonomDeg α =
      α.sum fun v n ↦
        (match v with | Sum.inl j => 4 * (j : ℕ) | Sum.inr k => 2 * (k : ℕ) - 1) * n := rfl

@[simp]
theorem dyadicStableMonomDeg_zero : dyadicStableMonomDeg 0 = 0 := by
  simp [dyadicStableMonomDeg]

@[simp]
theorem dyadicStableMonomDeg_single_inl (j : ℕ+) (n : ℕ) :
    dyadicStableMonomDeg (Finsupp.single (Sum.inl j) n) = 4 * (j : ℕ) * n := by
  simp [dyadicStableMonomDeg]

@[simp]
theorem dyadicStableMonomDeg_single_inr (k : ℕ+) (n : ℕ) :
    dyadicStableMonomDeg (Finsupp.single (Sum.inr k) n) = (2 * (k : ℕ) - 1) * n := by
  simp [dyadicStableMonomDeg]

@[simp]
theorem dyadicStableMonomDeg_add (α β : (ℕ+ ⊕ ℕ+) →₀ ℕ) :
    dyadicStableMonomDeg (α + β) = dyadicStableMonomDeg α + dyadicStableMonomDeg β := by
  unfold dyadicStableMonomDeg
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

/-- Degree-`d` homogeneous subspace of the stable pure-polynomial algebra
`MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2)` with `deg(c_{2j}) = 4j` and `deg(e_k) = 2k - 1`. -/
@[expose] def dyadicStablePolyGrading (d : ℕ) :
    Submodule (ZMod 2) (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2)) where
  carrier := { p | ∀ α ∈ p.support, dyadicStableMonomDeg α = d }
  zero_mem' := fun _ h ↦ by simp at h
  add_mem' {p q} hp hq α hα := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h | h
    · exact hp α h
    · exact hq α h
  smul_mem' c {p} hp α hα := hp α (Finsupp.support_smul hα)

@[simp]
theorem mem_dyadicStablePolyGrading {d : ℕ} {p : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2)} :
    p ∈ dyadicStablePolyGrading d ↔ ∀ α ∈ p.support, dyadicStableMonomDeg α = d := Iff.rfl

private def pnatSumEquiv : (ℕ+ ⊕ ℕ+) ≃ ℕ+ where
  toFun
    | Sum.inl j => Nat.toPNat (2 * (j : ℕ)) (Nat.mul_pos (by omega) j.pos)
    | Sum.inr k => Nat.toPNat (2 * (k : ℕ) - 1) (by have := k.pos; omega)
  invFun n :=
    if h : (n : ℕ) % 2 = 0 then
      Sum.inl (Nat.toPNat ((n : ℕ) / 2) (by have := n.pos; omega))
    else
      Sum.inr (Nat.toPNat (((n : ℕ) + 1) / 2) (by have := n.pos; omega))
  left_inv v := by
    rcases v with j | k
    · dsimp only
      have hev : (Nat.toPNat (2 * (j : ℕ)) (Nat.mul_pos (by omega) j.pos) : ℕ) % 2 = 0 := by
        change (2 * (j : ℕ)) % 2 = 0; omega
      rw [dite_eq_left hev]
      congr 1; apply Subtype.ext; change (2 * (j : ℕ)) / 2 = (j : ℕ); omega
    · dsimp only
      have hodd : ¬ (Nat.toPNat (2 * (k : ℕ) - 1) (by have := k.pos; omega) : ℕ) % 2 = 0 := by
        change ¬ (2 * (k : ℕ) - 1) % 2 = 0; have := k.pos; omega
      rw [dite_eq_right hodd]
      congr 1; apply Subtype.ext; change (2 * (k : ℕ) - 1 + 1) / 2 = (k : ℕ); have := k.pos; omega
  right_inv n := by
    dsimp only
    by_cases hev : (n : ℕ) % 2 = 0
    · rw [dite_eq_left hev]; apply Subtype.ext; change 2 * ((n : ℕ) / 2) = (n : ℕ); omega
    · rw [dite_eq_right hev]; apply Subtype.ext; change 2 * (((n : ℕ) + 1) / 2) - 1 = (n : ℕ); omega

private lemma langFrob_coeff_sum_dyadic {ι : Type*} (s : Finset ι)
    (f : ι → LangFrobE2Alg (ZMod 2)) (m : PolyExteriorDga.LangFrobMonom) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LangFrobE2Alg.coeff_add, ih]

private def dyadicFwdMon (α : (ℕ+ ⊕ ℕ+) →₀ ℕ) : PolyExteriorDga.LangFrobMonom := by
  classical
  let γ : ℕ+ →₀ ℕ :=
    Finsupp.onFinset (α.support.image pnatSumEquiv)
      (fun n ↦ match pnatSumEquiv.symm n with
        | Sum.inl j => α (Sum.inl j)
        | Sum.inr k => α (Sum.inr k) / 2)
      (fun n hn ↦ by
        rw [Finset.mem_image]
        cases h : pnatSumEquiv.symm n with
        | inl j =>
          rw [h] at hn
          refine ⟨Sum.inl j, Finsupp.mem_support_iff.mpr hn, ?_⟩
          simp [← h]
        | inr k =>
          rw [h] at hn
          dsimp only at hn
          refine ⟨Sum.inr k, Finsupp.mem_support_iff.mpr (by omega), ?_⟩
          simp [← h])
  let I : Finset ℕ+ :=
    (α.support.filter fun v ↦ match v with
      | Sum.inl _ => False
      | Sum.inr k => α (Sum.inr k) % 2 = 1).image fun
      | Sum.inl j => j
      | Sum.inr k => k
  exact (γ, I)

private def dyadicInvMon (m : PolyExteriorDga.LangFrobMonom) : (ℕ+ ⊕ ℕ+) →₀ ℕ := by
  classical
  exact Finsupp.onFinset (m.1.support.image pnatSumEquiv.symm ∪ m.2.image Sum.inr)
    (fun v ↦ match v with
      | Sum.inl j => m.1 (pnatSumEquiv (Sum.inl j))
      | Sum.inr k => 2 * m.1 (pnatSumEquiv (Sum.inr k)) + if k ∈ m.2 then 1 else 0)
    (fun v hv ↦ by
      rw [Finset.mem_union]
      rcases v with j | k
      · left; exact Finset.mem_image.mpr
          ⟨pnatSumEquiv (Sum.inl j), Finsupp.mem_support_iff.mpr hv,
            pnatSumEquiv.symm_apply_apply _⟩
      · by_cases hkI : k ∈ m.2
        · right; exact Finset.mem_image.mpr ⟨k, hkI, rfl⟩
        · left
          change 2 * m.1 (pnatSumEquiv (Sum.inr k)) + (if k ∈ m.2 then 1 else 0) ≠ 0 at hv
          rw [ite_eq_right hkI, add_zero] at hv
          exact Finset.mem_image.mpr
            ⟨pnatSumEquiv (Sum.inr k), Finsupp.mem_support_iff.mpr (by omega),
              pnatSumEquiv.symm_apply_apply _⟩)

/-- Degree-preserving monomial bijection between `((ℕ+ ⊕ ℕ+) →₀ ℕ)` (representing `c_{2j}, e_k`)
and `LangFrobMonom` (representing `c_n, e_k`), splitting `e_k^{2m + ε} ↔ c_{2k-1}^m ⊗ e_k^ε`. -/
def dyadicStableMonomEquiv : ((ℕ+ ⊕ ℕ+) →₀ ℕ) ≃ PolyExteriorDga.LangFrobMonom where
  toFun := dyadicFwdMon
  invFun := dyadicInvMon
  left_inv := fun α ↦ Finsupp.ext fun v ↦ by
    classical
    dsimp only [dyadicInvMon, dyadicFwdMon]
    rw [Finsupp.onFinset_apply]
    rcases v with j | k
    · dsimp
      rw [pnatSumEquiv.symm_apply_apply]
    · dsimp
      rw [pnatSumEquiv.symm_apply_apply]
      have hmem : k ∈ ((α.support.filter fun v ↦ match v with
          | Sum.inl _ => False
          | Sum.inr k' => α (Sum.inr k') % 2 = 1).image fun
          | Sum.inl j => j
          | Sum.inr k' => k') ↔ α (Sum.inr k) % 2 = 1 := by
        rw [Finset.mem_image]; constructor
        · rintro ⟨v, hv, hvk⟩
          rcases v with j' | k'
          · exact False.elim (Finset.mem_filter.mp hv).2
          · dsimp only at hvk; subst hvk; exact (Finset.mem_filter.mp hv).2
        · intro hmod
          refine ⟨Sum.inr k, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega),
            hmod⟩, rfl⟩
      by_cases hmod : α (Sum.inr k) % 2 = 1
      · rw [ite_eq_left (hmem.mpr hmod)]; dsimp; omega
      · rw [ite_eq_right (mt hmem.mp hmod)]; dsimp; omega
  right_inv := fun ⟨γ, I⟩ ↦ Prod.ext
    (Finsupp.ext fun n ↦ by
      classical
      dsimp only [dyadicFwdMon, dyadicInvMon]
      rw [Finsupp.onFinset_apply]
      cases h : pnatSumEquiv.symm n with
      | inl j =>
        dsimp
        have hn : pnatSumEquiv (Sum.inl j) = n := by simp [← h]
        rw [hn]
      | inr k =>
        dsimp
        have hn : pnatSumEquiv (Sum.inr k) = n := by simp [← h]
        rw [hn]; split_ifs <;> omega)
    (Finset.ext fun k ↦ by
      classical
      dsimp only [dyadicFwdMon, dyadicInvMon]
      rw [Finset.mem_image]; constructor
      · rintro ⟨v, hv, hvk⟩
        rcases v with j' | k'
        · exact False.elim (Finset.mem_filter.mp hv).2
        · dsimp only at hvk; subst hvk
          have hmod := (Finset.mem_filter.mp hv).2
          dsimp only at hmod
          rw [Finsupp.onFinset_apply] at hmod
          dsimp only at hmod
          by_contra hnot
          rw [ite_eq_right hnot, add_zero] at hmod; omega
      · intro hkI
        refine ⟨Sum.inr k, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, ?_⟩, rfl⟩
        · rw [Finsupp.onFinset_apply]; dsimp only; rw [ite_eq_left hkI]; omega
        · dsimp only; rw [Finsupp.onFinset_apply]; dsimp only; rw [ite_eq_left hkI]; omega)

theorem dyadicStableMonomEquiv_fst (α : (ℕ+ ⊕ ℕ+) →₀ ℕ) (n : ℕ+) :
    (dyadicStableMonomEquiv α).1 n =
      if h : (n : ℕ) % 2 = 0 then
        α (Sum.inl (Nat.toPNat ((n : ℕ) / 2) (by have := n.pos; omega)))
      else
        α (Sum.inr (Nat.toPNat (((n : ℕ) + 1) / 2) (by have := n.pos; omega))) / 2 := by
  classical
  change (dyadicFwdMon α).1 n = _
  dsimp only [dyadicFwdMon]
  rw [Finsupp.onFinset_apply]
  dsimp only [pnatSumEquiv, Equiv.coe_fn_symm_mk]
  split_ifs <;> rfl

@[simp]
theorem dyadicStableMonomEquiv_fst_two_mul (α : (ℕ+ ⊕ ℕ+) →₀ ℕ) (j : ℕ+) :
    (dyadicStableMonomEquiv α).1 (2 * j) = α (Sum.inl j) := by
  rw [dyadicStableMonomEquiv_fst]
  have hev : ((2 * j : ℕ+) : ℕ) % 2 = 0 := by
    change (2 * (j : ℕ)) % 2 = 0; omega
  rw [dite_eq_left hev]
  congr 1; apply congrArg Sum.inl; apply Subtype.ext
  change (2 * (j : ℕ)) / 2 = (j : ℕ); omega

@[simp]
theorem dyadicStableMonomEquiv_fst_two_mul_sub_one (α : (ℕ+ ⊕ ℕ+) →₀ ℕ) (k : ℕ+) :
    (dyadicStableMonomEquiv α).1 (Nat.toPNat (2 * (k : ℕ) - 1) (by have := k.pos; omega)) =
      α (Sum.inr k) / 2 := by
  rw [dyadicStableMonomEquiv_fst]
  have hodd : ¬ ((Nat.toPNat (2 * (k : ℕ) - 1) (by have := k.pos; omega) : ℕ+) : ℕ) % 2 = 0 := by
    change ¬ (2 * (k : ℕ) - 1) % 2 = 0; have := k.pos; omega
  rw [dite_eq_right hodd]
  congr 2; apply congrArg Sum.inr; apply Subtype.ext
  change (2 * (k : ℕ) - 1 + 1) / 2 = (k : ℕ); have := k.pos; omega

@[simp]
theorem mem_dyadicStableMonomEquiv_snd (α : (ℕ+ ⊕ ℕ+) →₀ ℕ) (k : ℕ+) :
    k ∈ (dyadicStableMonomEquiv α).2 ↔ α (Sum.inr k) % 2 = 1 := by
  classical
  change k ∈ (dyadicFwdMon α).2 ↔ _
  dsimp only [dyadicFwdMon]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, hvk⟩
    rcases v with j | k'
    · exact False.elim (Finset.mem_filter.mp hv).2
    · dsimp only at hvk; subst hvk; exact (Finset.mem_filter.mp hv).2
  · intro hmod
    exact ⟨Sum.inr k, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), hmod⟩, rfl⟩

@[simp]
theorem dyadicStableMonomEquiv_symm_inl (m : PolyExteriorDga.LangFrobMonom) (j : ℕ+) :
    dyadicStableMonomEquiv.symm m (Sum.inl j) = m.1 (2 * j) := by
  classical
  change dyadicInvMon m (Sum.inl j) = _
  dsimp only [dyadicInvMon]
  rw [Finsupp.onFinset_apply]
  congr 1

@[simp]
theorem dyadicStableMonomEquiv_symm_inr (m : PolyExteriorDga.LangFrobMonom) (k : ℕ+) :
    dyadicStableMonomEquiv.symm m (Sum.inr k) =
      2 * m.1 (Nat.toPNat (2 * (k : ℕ) - 1) (by have := k.pos; omega)) +
        if k ∈ m.2 then 1 else 0 := by
  classical
  change dyadicInvMon m (Sum.inr k) = _
  dsimp only [dyadicInvMon]
  rw [Finsupp.onFinset_apply]
  rfl

/-- `dyadicStableMonomEquiv` preserves total cohomological degree on the nose! -/
theorem totalDeg_dyadicStableMonomEquiv (α : (ℕ+ ⊕ ℕ+) →₀ ℕ) :
    PolyExteriorDga.totalDeg (dyadicStableMonomEquiv α) = dyadicStableMonomDeg α := by
  classical
  have h1 : ∀ n : ℕ+, (dyadicStableMonomEquiv α).1 n =
      match pnatSumEquiv.symm n with
      | Sum.inl j => α (Sum.inl j)
      | Sum.inr k => α (Sum.inr k) / 2 := fun n ↦ by
    change (dyadicFwdMon α).1 n = _
    dsimp only [dyadicFwdMon]
    exact Finsupp.onFinset_apply
  have h2 : (dyadicStableMonomEquiv α).2 =
      (α.support.filter fun v ↦ match v with
        | Sum.inl _ => False
        | Sum.inr k => α (Sum.inr k) % 2 = 1).image fun
        | Sum.inl j => j
        | Sum.inr k => k := rfl
  have hbase_sub : (dyadicStableMonomEquiv α).1.support ⊆ α.support.image pnatSumEquiv := by
    intro n hn
    have hne : (dyadicStableMonomEquiv α).1 n ≠ 0 := Finsupp.mem_support_iff.mp hn
    rw [h1] at hne
    rw [Finset.mem_image]
    cases h : pnatSumEquiv.symm n with
    | inl j =>
      rw [h] at hne; exact ⟨Sum.inl j, Finsupp.mem_support_iff.mpr hne, by simp [← h]⟩
    | inr k =>
      rw [h] at hne
      have hne' : α (Sum.inr k) / 2 ≠ 0 := hne
      exact ⟨Sum.inr k, Finsupp.mem_support_iff.mpr (by omega), by simp [← h]⟩
  have hbase : PolyExteriorDga.baseDeg (dyadicStableMonomEquiv α) =
      ∑ v ∈ α.support, match v with
        | Sum.inl j => 4 * (j : ℕ) * α (Sum.inl j)
        | Sum.inr k => 2 * (2 * (k : ℕ) - 1) * (α (Sum.inr k) / 2) := by
    rw [PolyExteriorDga.baseDeg_eq, Finsupp.sum, Finset.sum_subset hbase_sub (fun n _ hn ↦ by
      rw [Finsupp.notMem_support_iff.mp hn, mul_zero]),
      Finset.sum_image (fun _ _ _ _ h ↦ pnatSumEquiv.injective h)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [h1, pnatSumEquiv.symm_apply_apply]
    rcases v with j | k
    · change 2 * (2 * (j : ℕ)) * α (Sum.inl j) = 4 * (j : ℕ) * α (Sum.inl j); ring
    · change 2 * (2 * (k : ℕ) - 1) * (α (Sum.inr k) / 2) = _; rfl
  have hfib : PolyExteriorDga.fiberDeg (dyadicStableMonomEquiv α) =
      ∑ v ∈ α.support, match v with
        | Sum.inl _ => 0
        | Sum.inr k => if α (Sum.inr k) % 2 = 1 then 2 * (k : ℕ) - 1 else 0 := by
    rw [PolyExteriorDga.fiberDeg_eq, h2]
    have hinj : Set.InjOn (fun v : ℕ+ ⊕ ℕ+ ↦ match v with | Sum.inl j => j | Sum.inr k => k)
        (α.support.filter fun v ↦ match v with
          | Sum.inl _ => False
          | Sum.inr k => α (Sum.inr k) % 2 = 1) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      rcases a with _ | ka
      · exact False.elim ha.2
      · rcases b with _ | kb
        · exact False.elim hb.2
        · dsimp only at hab; rw [hab]
    rw [Finset.sum_image hinj, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases v with j | k
    · simp
    · dsimp only; split_ifs <;> rfl
  rw [PolyExteriorDga.totalDeg_eq, hbase, hfib, ← Finset.sum_add_distrib, dyadicStableMonomDeg,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases v with j | k
  · simp
  · dsimp only
    have hdiv := Nat.div_add_mod (α (Sum.inr k)) 2
    by_cases hmod : α (Sum.inr k) % 2 = 1
    · rw [ite_eq_left hmod]; nlinarith
    · have hmod0 : α (Sum.inr k) % 2 = 0 := by omega
      rw [ite_eq_right hmod, add_zero]; nlinarith

/-- **Degree-Preserving Linear Equivalence** between the pure-polynomial algebra
`MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2)` (with `deg(c_{2j}) = 4j`, `deg(e_k) = 2k - 1`) and
`LangFrobE2Alg (ZMod 2)` (with `deg(c_k) = 2k`, `deg(e_k) = 2k - 1`), via the monomial bijection
`e_k^{2m + ε} ↔ c_{2k-1}^m ⊗ e_k^ε`! -/
def dyadicStablePolyLinearEquivLangFrob :
    MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2) ≃ₗ[ZMod 2] LangFrobE2Alg (ZMod 2) :=
  (MvPolynomial.basisMonomials (ℕ+ ⊕ ℕ+) (ZMod 2)).equiv
    (LangFrobE2Alg.monomBasis (ZMod 2)) dyadicStableMonomEquiv

@[simp]
theorem dyadicStablePolyLinearEquivLangFrob_monomial (α : (ℕ+ ⊕ ℕ+) →₀ ℕ) :
    dyadicStablePolyLinearEquivLangFrob (MvPolynomial.monomial α (1 : ZMod 2)) =
      LangFrobE2Alg.monom (ZMod 2) (dyadicStableMonomEquiv α).1 (dyadicStableMonomEquiv α).2 := by
  change ((MvPolynomial.basisMonomials (ℕ+ ⊕ ℕ+) (ZMod 2)).equiv
      (LangFrobE2Alg.monomBasis (ZMod 2)) dyadicStableMonomEquiv)
      ((MvPolynomial.basisMonomials (ℕ+ ⊕ ℕ+) (ZMod 2)) α) = _
  rw [Module.Basis.equiv_apply, LangFrobE2Alg.monomBasis_apply]

/-- `dyadicStablePolyLinearEquivLangFrob` maps every monomial `α` into the exact degree
`dyadicStableMonomDeg α` subspace of `LangFrobE2Alg (ZMod 2)`. -/
theorem dyadicStablePolyLinearEquivLangFrob_mem_deg (α : (ℕ+ ⊕ ℕ+) →₀ ℕ) :
    dyadicStablePolyLinearEquivLangFrob (MvPolynomial.monomial α (1 : ZMod 2)) ∈
      LangFrobE2Alg.totalGrading (ZMod 2) (dyadicStableMonomDeg α : ℤ) := by
  rw [dyadicStablePolyLinearEquivLangFrob_monomial]
  exact LangFrobE2Alg.mem_totalGrading_monom _ _
    (congrArg Nat.cast (totalDeg_dyadicStableMonomEquiv α))

/-- **Exact Grading Preservation of `dyadicStablePolyLinearEquivLangFrob`**:
for every degree `d : ℕ` and polynomial `p`, `p ∈ dyadicStablePolyGrading d` if and only if
`dyadicStablePolyLinearEquivLangFrob p ∈ LangFrobE2Alg.totalGrading (ZMod 2) d`. -/
theorem dyadicStablePolyLinearEquivLangFrob_mem_grading (d : ℕ)
    (p : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2)) :
    p ∈ dyadicStablePolyGrading d ↔
      dyadicStablePolyLinearEquivLangFrob p ∈ LangFrobE2Alg.totalGrading (ZMod 2) (d : ℤ) := by
  classical
  have hcoeff : ∀ m : PolyExteriorDga.LangFrobMonom,
      (dyadicStablePolyLinearEquivLangFrob p).coeff m =
        p.coeff (dyadicStableMonomEquiv.symm m) := fun m ↦ by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum, langFrob_coeff_sum_dyadic]
    have hterm : ∀ α ∈ p.support,
        (dyadicStablePolyLinearEquivLangFrob (MvPolynomial.monomial α (p.coeff α))).coeff m =
          if dyadicStableMonomEquiv α = m then p.coeff α else 0 := fun α _ ↦ by
      have hsmul : MvPolynomial.monomial α (p.coeff α) =
          p.coeff α • MvPolynomial.monomial α (1 : ZMod 2) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, LangFrobE2Alg.coeff_smul, dyadicStablePolyLinearEquivLangFrob_monomial,
        LangFrobE2Alg.coeff_eq_toFinsupp, LangFrobE2Alg.toFinsupp_monom, Prod.mk.eta]
      by_cases hEq : dyadicStableMonomEquiv α = m
      · rw [hEq, Finsupp.single_eq_same, mul_one, ite_eq_left rfl]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hEq), mul_zero, ite_eq_right hEq]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : dyadicStableMonomEquiv.symm m ∈ p.support
    · rw [Finset.sum_eq_single (dyadicStableMonomEquiv.symm m)]
      · simp
      · intro α _ hne
        exact ite_eq_right fun h ↦ hne (by rw [← h, Equiv.symm_apply_apply])
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
      · intro α hα
        exact ite_eq_right fun h ↦ hmem (by rw [← h, Equiv.symm_apply_apply]; exact hα)
  rw [mem_dyadicStablePolyGrading, LangFrobE2Alg.mem_totalGrading_iff]
  constructor
  · intro hp m hm
    have hne : p.coeff (dyadicStableMonomEquiv.symm m) ≠ 0 := by
      rw [← hcoeff m]; exact LangFrobE2Alg.mem_support_iff.mp hm
    have hdeg := hp (dyadicStableMonomEquiv.symm m) (MvPolynomial.mem_support_iff.mpr hne)
    rw [← totalDeg_dyadicStableMonomEquiv, Equiv.apply_symm_apply] at hdeg
    exact congrArg Nat.cast hdeg
  · intro hm α hα
    have hne : (dyadicStablePolyLinearEquivLangFrob p).coeff (dyadicStableMonomEquiv α) ≠ 0 := by
      rw [hcoeff, Equiv.symm_apply_apply]; exact MvPolynomial.mem_support_iff.mp hα
    have hdeg := hm (dyadicStableMonomEquiv α) (LangFrobE2Alg.mem_support_iff.mpr hne)
    rw [totalDeg_dyadicStableMonomEquiv] at hdeg
    exact Int.ofNat.inj hdeg

private lemma dyadicPoly_monom_exact_deg {F : Type} [Field F]
    (e : ∀ N : ℕ, DyadicOddQAlg N ≃ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F))
    (hdegC : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * (k.val + 1) → (e N (dyadicC N k)) d = 0)
    (hdegE : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * k.val + 1 → (e N (dyadicE N k)) d = 0)
    (M : ℕ) (α : (ℕ+ ⊕ ℕ+) →₀ ℕ) (n : ℕ) (hn : n ≠ dyadicStableMonomDeg α) :
    (e M (dyadicPolyToAlg M (MvPolynomial.monomial α 1))) n = 0 := by
  classical
  induction α using Finsupp.induction generalizing n with
  | zero =>
    have h0 : dyadicStableMonomDeg 0 = 0 := by simp [dyadicStableMonomDeg]
    rw [MvPolynomial.monomial_zero', map_one, map_one, map_one]
    exact cohomologyRing_one_apply_ne_two (G := Matrix.GeneralLinearGroup (Fin M) F) n (by omega)
  | single_add v k α _ _ ih =>
    have hv1 : ∀ m, m ≠ dyadicVarDeg v →
        (e M (dyadicPolyToAlg M (MvPolynomial.X v))) m = 0 := fun m hm ↦ by
      rcases v with j | j
      · simp only [dyadicPolyToAlg, MvPolynomial.aeval_X]
        split_ifs with hlt
        · exact hdegC M ⟨2 * (j : ℕ) - 1, hlt⟩ m (by
            have := j.pos; dsimp only [dyadicVarDeg] at hm ⊢; omega)
        · rw [map_zero]; rfl
      · simp only [dyadicPolyToAlg, MvPolynomial.aeval_X]
        split_ifs with hlt
        · exact hdegE M ⟨(j : ℕ) - 1, hlt⟩ m (by
            have := j.pos; dsimp only [dyadicVarDeg] at hm ⊢; omega)
        · rw [map_zero]; rfl
    have h1_exact : ∀ t m, m ≠ dyadicVarDeg v * t →
        (e M (dyadicPolyToAlg M ((MvPolynomial.X v) ^ t))) m = 0 := by
      intro t
      induction t with
      | zero =>
        intro m hm
        rw [pow_zero, map_one, map_one]
        exact cohomologyRing_one_apply_ne_two m (by simpa using hm)
      | succ t iht =>
        intro m hm
        rw [pow_succ, map_mul, map_mul]
        let x := e M (dyadicPolyToAlg M (MvPolynomial.X v ^ t))
        let y := e M (dyadicPolyToAlg M (MvPolynomial.X v))
        have hx_of : x = DirectSum.of _ (dyadicVarDeg v * t) (x (dyadicVarDeg v * t)) := by
          ext m'; by_cases hm' : m' = dyadicVarDeg v * t
          · subst hm'; rw [DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne _ _ _ hm', iht m' hm']
        have hy_of : y = DirectSum.of _ (dyadicVarDeg v) (y (dyadicVarDeg v)) := by
          ext m'; by_cases hm' : m' = dyadicVarDeg v
          · subst hm'; rw [DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne _ _ _ hm', hv1 m' hm']
        change (x * y) m = 0
        rw [hx_of, hy_of, DirectSum.of_mul_of]
        exact DirectSum.of_eq_of_ne _ _ _ (by
          intro hEq; apply hm; linarith)
    have hsplit : MvPolynomial.monomial (Finsupp.single v k + α) (1 : ZMod 2) =
        (MvPolynomial.X v) ^ k * MvPolynomial.monomial α 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hsplit, map_mul, map_mul]
    let x := e M (dyadicPolyToAlg M (MvPolynomial.X v ^ k))
    let y := e M (dyadicPolyToAlg M (MvPolynomial.monomial α 1))
    have hx_of : x = DirectSum.of _ (dyadicVarDeg v * k) (x (dyadicVarDeg v * k)) := by
      ext m'; by_cases hm' : m' = dyadicVarDeg v * k
      · subst hm'; rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hm', h1_exact k m' hm']
    have hy_of : y = DirectSum.of _ (dyadicStableMonomDeg α) (y (dyadicStableMonomDeg α)) := by
      ext m'; by_cases hm' : m' = dyadicStableMonomDeg α
      · subst hm'; rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hm', ih m' hm']
    have hdeg_add : dyadicStableMonomDeg (Finsupp.single v k + α) =
        dyadicVarDeg v * k + dyadicStableMonomDeg α := by
      rw [dyadicStableMonomDeg_add]
      rcases v with j | j <;> simp [dyadicVarDeg]
    change (x * y) n = 0
    rw [hx_of, hy_of, DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)

private lemma dyadicPoly_vanish_of_ne_deg {F : Type} [Field F]
    (e : ∀ N : ℕ, DyadicOddQAlg N ≃ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F))
    (hdegC : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * (k.val + 1) → (e N (dyadicC N k)) d = 0)
    (hdegE : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * k.val + 1 → (e N (dyadicE N k)) d = 0)
    (M d : ℕ) (q : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2))
    (hq : ∀ α ∈ q.support, d ≠ dyadicStableMonomDeg α) :
    (e M (dyadicPolyToAlg M q)) d = 0 := by
  classical
  rw [MvPolynomial.as_sum q, map_sum, map_sum]
  change (DirectSum.component (ZMod 2) ℕ _ d) _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hmC : MvPolynomial.monomial α (q.coeff α) =
      q.coeff α • MvPolynomial.monomial α (1 : ZMod 2) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmC, map_smul, map_smul, map_smul]
  change q.coeff α • (e M (dyadicPolyToAlg M (MvPolynomial.monomial α 1))) d = 0
  rw [dyadicPoly_monom_exact_deg e hdegC hdegE M α d (hq α hα), smul_zero]

private lemma dyadicHighEProd_vanish_le {F : Type} [Field F]
    (e : ∀ N : ℕ, DyadicOddQAlg N ≃ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F))
    (hdegE : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * k.val + 1 → (e N (dyadicE N k)) d = 0)
    {D M : ℕ} (hM : 2 * D + 2 ≤ M) (c : DyadicBasePoly M)
    (S : Finset (Fin (M / 2))) (hS : S.Nonempty) (d : ℕ) (hd : d ≤ D) :
    (e M (dyadicBaseToAlg M c * dyadicHighEProd M S)) d = 0 := by
  classical
  rcases hS with ⟨r₀, hr₀⟩
  have hfac : dyadicHighEProd M S =
      dyadicE M ⟨(M + 1) / 2 + r₀.val, by have := r₀.isLt; omega⟩ *
        dyadicHighEProd M (S.erase r₀) := by
    rw [dyadicHighEProd_eq, dyadicHighEProd_eq]
    exact (Finset.mul_prod_erase S _ hr₀).symm
  rw [hfac, ← mul_assoc, mul_comm (dyadicBaseToAlg M c), mul_assoc, map_mul]
  let x := e M (dyadicE M ⟨(M + 1) / 2 + r₀.val, by have := r₀.isLt; omega⟩)
  let y := e M (dyadicBaseToAlg M c * dyadicHighEProd M (S.erase r₀))
  have hx_of : x = DirectSum.of _ (2 * ((M + 1) / 2 + r₀.val) + 1)
      (x (2 * ((M + 1) / 2 + r₀.val) + 1)) := by
    ext n; by_cases hn : n = 2 * ((M + 1) / 2 + r₀.val) + 1
    · subst hn; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hn, hdegE M _ n hn]
  have hy_sum : y = ∑ i ∈ y.support, DirectSum.of _ i (y i) :=
    (DirectSum.sum_support_of y).symm
  change (x * y) d = 0
  rw [hx_of, hy_sum, Finset.mul_sum]
  change (DirectSum.component (ZMod 2) ℕ _ d) _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [DirectSum.of_mul_of]
  exact DirectSum.of_eq_of_ne _ _ _ (by omega)

private lemma exists_lowDeg_poly_eq {F : Type} [Field F]
    (e : ∀ N : ℕ, DyadicOddQAlg N ≃ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F))
    (hdegC : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * (k.val + 1) → (e N (dyadicC N k)) d = 0)
    (hdegE : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * k.val + 1 → (e N (dyadicE N k)) d = 0)
    {D M : ℕ} (hM : 2 * D + 2 ≤ M)
    (y : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin M) F))
    (hyD : ∀ d, D < d → y d = 0) :
    ∃ p : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2),
      (∀ α ∈ p.support, dyadicStableMonomDeg α ≤ D) ∧ e M (dyadicPolyToAlg M p) = y := by
  classical
  let u : DyadicOddQAlg M := (e M).symm y
  obtain ⟨coeff, hdecomp⟩ := exists_dyadicOddQ_decomp M u
  let pRaw : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2) :=
    MvPolynomial.rename (dyadicBaseInclVar M) (coeff ∅)
  let p : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2) :=
    ∑ α ∈ pRaw.support.filter (fun α ↦ dyadicStableMonomDeg α ≤ D),
      MvPolynomial.monomial α (pRaw.coeff α)
  have hp_deg : ∀ α ∈ p.support, dyadicStableMonomDeg α ≤ D := fun α hα ↦ by
    have hne : p.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
    dsimp only [p] at hne
    rw [MvPolynomial.coeff_sum] at hne
    by_contra hgt
    apply hne
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    rintro rfl; exact hgt (Finset.mem_filter.mp hβ).2
  refine ⟨p, hp_deg, ?_⟩
  ext d
  by_cases hd : d ≤ D
  · have hpHigh_deg : ∀ α ∈ (pRaw - p).support, d ≠ dyadicStableMonomDeg α := fun α hα ↦ by
      have hne : (pRaw - p).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
      have hgt : D < dyadicStableMonomDeg α := by
        by_contra hle'
        have hle : dyadicStableMonomDeg α ≤ D := not_lt.mp hle'
        apply hne
        rw [MvPolynomial.coeff_sub]
        by_cases hmem : α ∈ pRaw.support
        · have hfmem : α ∈ pRaw.support.filter (fun β ↦ dyadicStableMonomDeg β ≤ D) :=
            Finset.mem_filter.mpr ⟨hmem, hle⟩
          have hpc : p.coeff α = pRaw.coeff α := by
            dsimp only [p]; rw [MvPolynomial.coeff_sum,
              Finset.sum_eq_single α (fun _ _ hne' ↦ by rw [MvPolynomial.coeff_monomial,
                ite_eq_right hne']) (fun h ↦ absurd hfmem h),
              MvPolynomial.coeff_monomial, ite_eq_left rfl]
          rw [hpc, sub_self]
        · have h0 : pRaw.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hmem
          have hpc : p.coeff α = 0 := by
            dsimp only [p]; rw [MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun β hβ ↦ ?_
            rw [MvPolynomial.coeff_monomial, ite_eq_right]
            rintro rfl; exact hmem (Finset.mem_filter.mp hβ).1
          rw [h0, hpc, sub_self]
      omega
    have hdiff_poly : (e M (dyadicPolyToAlg M pRaw)) d = (e M (dyadicPolyToAlg M p)) d := by
      have h0 := dyadicPoly_vanish_of_ne_deg e hdegC hdegE M d (pRaw - p) hpHigh_deg
      rw [map_sub, map_sub] at h0
      exact sub_eq_zero.mp h0
    have hcomp_base : dyadicPolyToAlg M pRaw = dyadicBaseToAlg M (coeff ∅) :=
      congrArg (fun φ ↦ φ (coeff ∅)) (dyadicPolyToAlg_comp_rename M)
    rw [← hdiff_poly, hcomp_base]
    have hu_eq : y = e M u := ((e M).apply_symm_apply y).symm
    rw [hu_eq, hdecomp, map_sum]
    symm
    change (DirectSum.component (ZMod 2) ℕ _ d) _ = _
    rw [map_sum, Finset.sum_eq_single ∅]
    · simp only [dyadicHighEProd_empty, mul_one]; rfl
    · intro S _ hSne
      exact dyadicHighEProd_vanish_le e hdegE hM (coeff S) S
        (Finset.nonempty_iff_ne_empty.mpr hSne) d hd
    · intro h; exact absurd (Finset.mem_univ ∅) h
  · have hgt : D < d := not_le.mp hd
    rw [dyadicPoly_vanish_of_ne_deg e hdegC hdegE M d p (fun α hα ↦ by
      have := hp_deg α hα; omega), hyD d hgt]

/-- **Generic Dyadic Odd-`q` Pure-Polynomial Inverse-Limit Isomorphism**:
given compatible rank-`N` isomorphisms
`e N : DyadicOddQAlg N ≃ₐ[ZMod 2] CohomologyRing (ZMod 2) (GL (Fin N) F)` with generator degrees
`deg(c_k) = 2k` and `deg(e_k) = 2k - 1`, constructs the exact `ZMod 2`-algebra isomorphism
`StableGLCohomologyRing F 2 ≃ₐ[ZMod 2] MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2)`! -/
def stableGLCohomologyEquivDyadicPoly (F : Type) [Field F]
    (e : ∀ N : ℕ, DyadicOddQAlg N ≃ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F))
    (hcompat : ∀ {N M : ℕ} (h : N ≤ M) (z : DyadicOddQAlg M),
      groupCohomology.cohomologyRingMap (k := ZMod 2) (glStabHom F h) (e M z) =
        e N (dyadicStabProjLe h z))
    (hdegC : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * (k.val + 1) → (e N (dyadicC N k)) d = 0)
    (hdegE : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * k.val + 1 → (e N (dyadicE N k)) d = 0) :
    StableGLCohomologyRing F 2 ≃ₐ[ZMod 2] MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2) := by
  classical
  let toStable : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2) →ₐ[ZMod 2] StableGLCohomologyRing F 2 :=
    { toFun := fun p ↦
        ⟨fun N ↦ e N (dyadicPolyToAlg N p),
          mem_stableGLCohomologyRing.mpr ⟨fun N M h ↦ by
            rw [hcompat h, ← AlgHom.comp_apply, dyadicStabProjLe_comp_dyadicPolyToAlg],
          ⟨p.support.sup dyadicStableMonomDeg, fun N d hd ↦
            dyadicPoly_vanish_of_ne_deg e hdegC hdegE N d p fun α hα ↦ by
              have := Finset.le_sup (f := dyadicStableMonomDeg) hα; omega⟩⟩⟩
      map_one' := Subtype.ext (funext fun N ↦ by simp)
      map_mul' := fun x y ↦ Subtype.ext (funext fun N ↦ by simp)
      map_zero' := Subtype.ext (funext fun N ↦ by simp)
      map_add' := fun x y ↦ Subtype.ext (funext fun N ↦ by simp)
      commutes' := fun c ↦ Subtype.ext (funext fun N ↦ by
        change e N (dyadicPolyToAlg N (algebraMap (ZMod 2) _ c)) = algebraMap (ZMod 2) _ c
        rw [AlgHom.commutes, AlgEquiv.commutes]) }
  have hbase_inj : ∀ (N : ℕ) (p : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2)),
      (∀ α ∈ p.support, ∀ v ∈ α.support,
        match v with
        | Sum.inl j => (j : ℕ) - 1 < N / 2
        | Sum.inr k => (k : ℕ) - 1 < (N + 1) / 2) →
      dyadicPolyToAlg N p = 0 → p = 0 := fun N p hbound hpN ↦ by
    let q : DyadicBasePoly N := MvPolynomial.aeval (dyadicBaseProjVar N) p
    have hp_eq : MvPolynomial.rename (dyadicBaseInclVar N) q = p :=
      rename_aeval_dyadicBaseProjVar N p hbound
    have hbase0 : dyadicBaseToAlg N q = 0 := by
      rw [← dyadicPolyToAlg_comp_rename N, AlgHom.comp_apply, hp_eq, hpN]
    have hq0 : q = 0 := by
      have huniq := dyadicOddQ_decomp_unique N
        (c₁ := fun S ↦ if S = ∅ then q else 0) (c₂ := fun _ ↦ 0) (by
          rw [Finset.sum_eq_single ∅]
          · simp [dyadicHighEProd_empty, hbase0]
          · intro S _ hS; simp [hS]
          · intro h; exact absurd (Finset.mem_univ ∅) h)
      simpa using congrFun huniq ∅
    rw [← hp_eq, hq0, map_zero]
  have htoStable_inj : Function.Injective toStable := by
    intro p₁ p₂ hEq
    suffices h0 : ∀ p : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2), toStable p = 0 → p = 0 by
      exact sub_eq_zero.mp (h0 (p₁ - p₂) (by rw [map_sub, hEq, sub_self]))
    intro p hp
    let maxIdx : ℕ := p.support.sup fun α ↦ α.support.sup dyadicVarIdx
    let N := 2 * maxIdx + 2
    have hpN : dyadicPolyToAlg N p = 0 :=
      (e N).injective (by
        have h := congrFun (congrArg Subtype.val hp) N
        simpa [toStable] using h)
    refine hbase_inj N p (fun α hα v hv ↦ ?_) hpN
    have hvle : dyadicVarIdx v ≤ maxIdx :=
      le_trans (Finset.le_sup (f := dyadicVarIdx) hv)
        (Finset.le_sup (f := fun β : (ℕ+ ⊕ ℕ+) →₀ ℕ ↦ β.support.sup dyadicVarIdx) hα)
    rcases v with j | k
    · dsimp only [dyadicVarIdx] at hvle; have := j.pos; omega
    · dsimp only [dyadicVarIdx] at hvle; have := k.pos; omega
  have htoStable_surj : Function.Surjective toStable := by
    intro f
    rcases (mem_stableGLCohomologyRing.mp f.2).2 with ⟨D, hD⟩
    let N₀ := 2 * D + 2
    obtain ⟨p₀, hp₀_deg, hp₀_N₀⟩ := exists_lowDeg_poly_eq e hdegC hdegE (le_refl N₀)
      (f.1 N₀) (hD N₀)
    refine ⟨p₀, Subtype.ext (funext fun N ↦ ?_)⟩
    change e N (dyadicPolyToAlg N p₀) = f.1 N
    by_cases hle : N ≤ N₀
    · rw [← (mem_stableGLCohomologyRing.mp f.2).1 N N₀ hle, ← hp₀_N₀, hcompat hle,
        ← AlgHom.comp_apply, dyadicStabProjLe_comp_dyadicPolyToAlg]
    · have hge : N₀ ≤ N := le_of_not_ge hle
      obtain ⟨pN, hpN_deg, hpN_eq⟩ := exists_lowDeg_poly_eq e hdegC hdegE hge (f.1 N) (hD N)
      have hpN_p₀ : pN = p₀ := by
        have hEqN0 : dyadicPolyToAlg N₀ (pN - p₀) = 0 := by
          apply (e N₀).injective
          rw [map_zero, map_sub, map_sub, sub_eq_zero]
          have h1 : e N₀ (dyadicPolyToAlg N₀ pN) = f.1 N₀ := by
            rw [← dyadicStabProjLe_comp_dyadicPolyToAlg hge, AlgHom.comp_apply,
              ← hcompat hge, hpN_eq, (mem_stableGLCohomologyRing.mp f.2).1 N₀ N hge]
          exact h1.trans hp₀_N₀.symm
        have hdeg_diff : ∀ α ∈ (pN - p₀).support, dyadicStableMonomDeg α ≤ D := fun α hα ↦ by
          by_cases h1 : α ∈ pN.support
          · exact hpN_deg α h1
          · by_cases h2 : α ∈ p₀.support
            · exact hp₀_deg α h2
            · exact absurd (by
                rw [MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp h1,
                  MvPolynomial.notMem_support_iff.mp h2, sub_zero])
                (MvPolynomial.mem_support_iff.mp hα)
        refine sub_eq_zero.mp (hbase_inj N₀ (pN - p₀) (fun α hα v hv ↦ ?_) hEqN0)
        have hαD := hdeg_diff α hα
        have hpos : 0 < α v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hle_sum : dyadicVarDeg v * α v ≤ dyadicStableMonomDeg α := by
          unfold dyadicStableMonomDeg; rw [Finsupp.sum]
          exact Finset.single_le_sum (f := fun a ↦ dyadicVarDeg a * α a)
            (fun _ _ ↦ Nat.zero_le _) hv
        have hN0_div : N₀ / 2 = D + 1 := by omega
        have hN0_div2 : (N₀ + 1) / 2 = D + 1 := by omega
        rcases v with j | k
        · dsimp only [dyadicVarDeg] at hle_sum
          have := j.pos
          have hle4 : 4 * (j : ℕ) ≤ D := by nlinarith
          omega
        · dsimp only [dyadicVarDeg] at hle_sum
          have := k.pos
          have hle2 : 2 * (k : ℕ) - 1 ≤ D := by nlinarith
          omega
      rw [← hpN_p₀, hpN_eq]
  exact (AlgEquiv.ofBijective toStable ⟨htoStable_inj, htoStable_surj⟩).symm

/-- **Rank-`N` Projection Compatibility of `stableGLCohomologyEquivDyadicPoly`**:
evaluating the inverse isomorphism at `p` and projecting to rank `N` gives
`e N (dyadicPolyToAlg N p)`. -/
theorem stableGLProj_stableGLCohomologyEquivDyadicPoly_symm (F : Type) [Field F]
    (e : ∀ N : ℕ, DyadicOddQAlg N ≃ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F))
    (hcompat : ∀ {N M : ℕ} (h : N ≤ M) (z : DyadicOddQAlg M),
      groupCohomology.cohomologyRingMap (k := ZMod 2) (glStabHom F h) (e M z) =
        e N (dyadicStabProjLe h z))
    (hdegC : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * (k.val + 1) → (e N (dyadicC N k)) d = 0)
    (hdegE : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * k.val + 1 → (e N (dyadicE N k)) d = 0)
    (N : ℕ) (p : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2)) :
    stableGLProj F 2 N
        ((stableGLCohomologyEquivDyadicPoly F e hcompat hdegC hdegE).symm p) =
      e N (dyadicPolyToAlg N p) := by
  rfl

/-- **Exact Grading Preservation of `stableGLCohomologyEquivDyadicPoly`**:
for every degree `d : ℕ`, `x ∈ stableGLGrading F 2 d` if and only if
`stableGLCohomologyEquivDyadicPoly ... x ∈ dyadicStablePolyGrading d`. -/
theorem stableGLCohomologyEquivDyadicPoly_mem_grading (F : Type) [Field F]
    (e : ∀ N : ℕ, DyadicOddQAlg N ≃ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F))
    (hcompat : ∀ {N M : ℕ} (h : N ≤ M) (z : DyadicOddQAlg M),
      groupCohomology.cohomologyRingMap (k := ZMod 2) (glStabHom F h) (e M z) =
        e N (dyadicStabProjLe h z))
    (hdegC : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * (k.val + 1) → (e N (dyadicC N k)) d = 0)
    (hdegE : ∀ (N : ℕ) (k : Fin N) (d : ℕ),
      d ≠ 2 * k.val + 1 → (e N (dyadicE N k)) d = 0)
    (d : ℕ) (x : StableGLCohomologyRing F 2) :
    x ∈ stableGLGrading F 2 d ↔
      stableGLCohomologyEquivDyadicPoly F e hcompat hdegC hdegE x ∈
        dyadicStablePolyGrading d := by
  classical
  let eStab := stableGLCohomologyEquivDyadicPoly F e hcompat hdegC hdegE
  let p := eStab x
  have hproj : ∀ N : ℕ, stableGLProj F 2 N x = e N (dyadicPolyToAlg N p) := fun N ↦ by
    have hx : x = eStab.symm p := (eStab.symm_apply_apply x).symm
    conv_lhs => rw [hx]
    exact stableGLProj_stableGLCohomologyEquivDyadicPoly_symm F e hcompat hdegC hdegE N p
  rw [mem_stableGLGrading, mem_dyadicStablePolyGrading]
  constructor
  · intro hx α hα
    let pEq : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2) :=
      ∑ β ∈ p.support.filter (fun β ↦ dyadicStableMonomDeg β = d),
        MvPolynomial.monomial β (p.coeff β)
    let pNe : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2) := p - pEq
    have hcoeff_eq : ∀ β : (ℕ+ ⊕ ℕ+) →₀ ℕ,
        pEq.coeff β = if dyadicStableMonomDeg β = d then p.coeff β else 0 := fun β ↦ by
      dsimp only [pEq]
      rw [MvPolynomial.coeff_sum]
      by_cases hβ : β ∈ p.support.filter (fun γ ↦ dyadicStableMonomDeg γ = d)
      · rw [Finset.sum_eq_single β]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, ite_eq_left (Finset.mem_filter.mp hβ).2]
        · intro γ _ hne; rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
        · intro h; exact absurd hβ h
      · rw [Finset.sum_eq_zero]
        · by_cases hd' : dyadicStableMonomDeg β = d
          · rw [ite_eq_left hd']
            have hnot : β ∉ p.support := fun hs ↦ hβ (Finset.mem_filter.mpr ⟨hs, hd'⟩)
            exact (MvPolynomial.notMem_support_iff.mp hnot).symm
          · rw [ite_eq_right hd']
        · intro γ hγ
          have hne : γ ≠ β := fun h ↦ hβ (h ▸ hγ)
          rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
    have hsupp_eq : ∀ β ∈ pEq.support, dyadicStableMonomDeg β = d := fun β hβ ↦ by
      by_contra hne
      have h0 := hcoeff_eq β
      rw [ite_eq_right hne] at h0
      exact (MvPolynomial.mem_support_iff.mp hβ) h0
    have hsupp_ne : ∀ β ∈ pNe.support, d ≠ dyadicStableMonomDeg β := fun β hβ heq ↦ by
      have h0 : pNe.coeff β = 0 := by
        dsimp only [pNe]
        rw [MvPolynomial.coeff_sub, hcoeff_eq β, ite_eq_left heq.symm, sub_self]
      exact (MvPolynomial.mem_support_iff.mp hβ) h0
    have hpNe0 : pNe = 0 := by
      suffices hxNe0 : eStab.symm pNe = 0 from
        eStab.symm.injective (hxNe0.trans (map_zero eStab.symm).symm)
      apply Subtype.ext; funext N; ext n
      change stableGLProj F 2 N (eStab.symm pNe) n = 0
      rw [stableGLProj_stableGLCohomologyEquivDyadicPoly_symm]
      by_cases hn : n = d
      · subst hn
        exact dyadicPoly_vanish_of_ne_deg e hdegC hdegE N n pNe hsupp_ne
      · have hp0 : (e N (dyadicPolyToAlg N p)) n = 0 := by
          rw [← hproj N]; exact hx N n hn
        have hpEq0 : (e N (dyadicPolyToAlg N pEq)) n = 0 :=
          dyadicPoly_vanish_of_ne_deg e hdegC hdegE N n pEq fun β hβ ↦ by
            rw [hsupp_eq β hβ]; exact hn
        dsimp only [pNe]
        rw [map_sub, map_sub]
        change (e N (dyadicPolyToAlg N p)) n - (e N (dyadicPolyToAlg N pEq)) n = 0
        rw [hp0, hpEq0, sub_self]
    have hEqp : p = pEq := sub_eq_zero.mp hpNe0
    exact hsupp_eq α (hEqp ▸ hα)
  · intro hp N n hn
    rw [hproj N]
    exact dyadicPoly_vanish_of_ne_deg e hdegC hdegE N n p fun α hα ↦ by
      rw [hp α hα]; exact hn

end DyadicOddQInverseLimit

end PaperLib.Algebra.KTheory.QuillenFiniteField
