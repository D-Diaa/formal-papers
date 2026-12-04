/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.ModuleAction

import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.ModuleBracket
import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.ModuleExtraction
import PaperLib.Algebra.DifferentialGraded.LInfinityModule.Shuffles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Classical Master Equation Equivalence for $L_\infty$-Modules

Combines the pairwise BV antibracket expansion (`ModuleBracket`) with ghost-matter monomial
coefficient extraction and permutation antisymmetrization (`ModuleExtraction`) to prove over any
characteristic-zero field `R` that `IsClassicalMasterEquation (bvActionLInfinityModule bL bM d N T)`
holds if and only if `truncateBrackets N T` defines an `IsLInfinityModule` over `L` (and
equivalently full `IsLInfinityModule ℳ d T` when brackets vanish above `N`), specializing at
`N = 1` to strict differential graded Lie modules.

## Main declarations

- `DifferentialGraded.isClassicalMasterEquation_bvActionLInfinityModule_iff`,
  `DifferentialGraded.isClassicalMasterEquation_bvActionLInfinityModule_iff_of_vanish`:
  exact equivalence between `{S_{M_\infty}, S_{M_\infty}} = 0` and `IsLInfinityModule`.
- `DifferentialGraded.isClassicalMasterEquation_bvActionDGLieModule_iff`:
  `N = 1` strict DG Lie-module CME specialization.
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace DifferentialGraded

open TauCeti Superalgebra

section LInfinityModuleMasterEq

variable {R L M : Type*} [Field R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-! ### 6. Main Classical Master Equation equivalence theorems -/

private noncomputable def bvMasterCoeff {ι₁ ν₀ ν₁ : Type*}
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M)
    (d : Module.End R M) (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) :
    ∀ m : ℕ, (Fin m → ι₁) → (ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R
  | 0, _, i, j => (2 : R) * bM.repr ((d ∘ₗ d) (bM j)) i
  | 1, a, i, j =>
      if 0 < N then
        (-2 : R) * bM.repr ((d ∘ₗ T 0 (fun k ↦ bL (a k)) -
          T 0 (fun k ↦ bL (a k)) ∘ₗ d) (bM j)) i
      else 0
  | n + 2, a, i, j =>
      (if n + 1 < N then
        (2 : R) * ((n + 2).factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
          bM.repr ((d ∘ₗ T (n + 1) (fun k ↦ bL (a k)) -
            (-1 : ℤ) ^ (n + 1) • (T (n + 1) (fun k ↦ bL (a k)) ∘ₗ d)) (bM j)) i
      else 0) +
      (if n < N then
        - ((n.factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
          bM.repr (T n (Fin.cons ⁅bL (a 0), bL (a 1)⁆ (fun r ↦ bL (a r.succ.succ))) (bM j)) i)
      else 0) +
      ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
        if _ : r + s = n then
          (2 : R) * (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) *
            ((-1 : ℤ) ^ (n.choose 2 + r) : R) *
            bM.repr ((T r (fun k : Fin (r + 1) ↦ bL (a ⟨k.val, by omega⟩)) ∘ₗ
              T s (fun k : Fin (s + 1) ↦ bL (a ⟨r + 1 + k.val, by omega⟩))) (bM j)) i
        else 0

private lemma bvBracket_bvActionLInfinityModule_eq_sum [CharZero R]
    {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1))
    {N : ℕ} {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT_mem : ∀ p < N, ∀ ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ))) :
    bvBracket (bvActionLInfinityModule bL bM d N T)
        (bvActionLInfinityModule bL bM d N T) =
      ∑ m ∈ Finset.range (2 * N + 1), ∑ a : Fin m → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        bvMasterCoeff bL bM d N T m a i j •
          (bvCoordMonomial (fun k ↦ ghostCoord (a k)) * bvGradedAnti i *
            bvGradedField j) := by
  classical
  rw [bvBracket_bvActionLInfinityModule bL bM deg hbM hdeg hd_mem hT_mem,
    bvBracket_bvModQ_self bM deg hbM hdeg hd_mem,
    bvBracket_bvModQ_bvModT bL bM deg hbM hdeg hd_mem hT_mem,
    bvBracket_bvModT_bvModL bL bM deg hbM hdeg hT_mem,
    bvBracket_bvModT_self bL bM deg hbM hdeg hT_mem]
  let mon {m : ℕ} (a : Fin m → ι₁) (i j : ν₀ ⊕ ν₁) : BVAlgebra R ν₀ (ι₁ ⊕ ν₁) :=
    bvCoordMonomial (fun k ↦ ghostCoord (a k)) * bvGradedAnti i * bvGradedField j
  have hQQ : (2 : R) • ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        bM.repr ((d ∘ₗ d) (bM j)) i • (bvGradedAnti (ι₁ := ι₁) i * bvGradedField j) =
      ∑ m ∈ Finset.range (2 * N + 1), ∑ a : Fin m → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        (match m with
        | 0 => (2 : R) * bM.repr ((d ∘ₗ d) (bM j)) i
        | _ + 1 => 0) • mon a i j := by
    conv_rhs =>
      rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by
        change ∑ a : Fin (k + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁, (0 : R) • mon a i j = 0
        simp only [zero_smul, Finset.sum_const_zero]), zero_add]
    change _ = ∑ a : Fin 0 → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
      ((2 : R) * bM.repr ((d ∘ₗ d) (bM j)) i) • mon a i j
    have huniv0 : (Finset.univ : Finset (Fin 0 → ι₁)) = {Fin.elim0} := by
      ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun k ↦ Fin.elim0 k
    rw [huniv0, Finset.sum_singleton, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mon, bvCoordMonomial_zero, one_mul, smul_smul]
  have hQT : (2 : R) • (∑ p ∈ Finset.range N, ((p + 1).factorial : R)⁻¹ •
        (-1 : ℤ) ^ (p.choose 2 + p + 1) •
        ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          bM.repr ((d ∘ₗ T p (fun r ↦ bL (a r)) -
            (-1 : ℤ) ^ p • (T p (fun r ↦ bL (a r)) ∘ₗ d)) (bM j)) i • mon a i j) =
      ∑ m ∈ Finset.range (2 * N + 1), ∑ a : Fin m → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        (match m with
        | 0 => 0
        | 1 => if 0 < N then (-2 : R) * bM.repr ((d ∘ₗ T 0 (fun k ↦ bL (a k)) -
            T 0 (fun k ↦ bL (a k)) ∘ₗ d) (bM j)) i else 0
        | n + 2 => if n + 1 < N then
            (2 : R) * ((n + 2).factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
              bM.repr ((d ∘ₗ T (n + 1) (fun k ↦ bL (a k)) -
                (-1 : ℤ) ^ (n + 1) • (T (n + 1) (fun k ↦ bL (a k)) ∘ₗ d)) (bM j)) i
          else 0) • mon a i j := by
    symm
    rw [Finset.sum_range_succ']
    have h0 : (∑ a : Fin 0 → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        (match (0 : ℕ), a with
        | 0, _ => (0 : R)
        | 1, a => if 0 < N then (-2 : R) * bM.repr ((d ∘ₗ T 0 (fun k ↦ bL (a k)) -
            T 0 (fun k ↦ bL (a k)) ∘ₗ d) (bM j)) i else 0
        | n + 2, a => if n + 1 < N then
            (2 : R) * ((n + 2).factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
              bM.repr ((d ∘ₗ T (n + 1) (fun k ↦ bL (a k)) -
                (-1 : ℤ) ^ (n + 1) • (T (n + 1) (fun k ↦ bL (a k)) ∘ₗ d)) (bM j)) i
          else 0) • mon a i j) = 0 := by
      change ∑ a : Fin 0 → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁, (0 : R) • mon a i j = 0
      simp only [zero_smul, Finset.sum_const_zero]
    rw [h0, add_zero]
    simp only [Finset.smul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : N ≤ 2 * N)) fun p hp hpN ↦ ?_]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpN := Finset.mem_range.mp hp
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases p with
      | zero =>
        change (if 0 < N then (-2 : R) * bM.repr ((d ∘ₗ T 0 (fun k ↦ bL (a k)) -
            T 0 (fun k ↦ bL (a k)) ∘ₗ d) (bM j)) i else 0) • mon a i j = _
        simp only [hpN, ↓reduceIte, zero_add, pow_zero, Nat.factorial_one, Nat.cast_one,
          inv_one, one_smul, neg_smul, neg_mul]
        change -(((2 : R) * _) • mon a i j) = (2 : R) • (-1 : ℤ) • (_ • mon a i j)
        rw [neg_one_smul, smul_neg, smul_smul]
      | succ n =>
        change (if n + 1 < N then
            (2 : R) * ((n + 2).factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
              bM.repr ((d ∘ₗ T (n + 1) (fun k ↦ bL (a k)) -
                (-1 : ℤ) ^ (n + 1) • (T (n + 1) (fun k ↦ bL (a k)) ∘ₗ d)) (bM j)) i
          else 0) • mon a i j = _
        have hpow : ((-1 : ℤ) ^ ((n + 1).choose 2 + (n + 1) + 1) : R) =
            ((-1 : ℤ) ^ (n.choose 2) : R) := by
          rw [choose_two_succ, show n.choose 2 + n + (n + 1) + 1 =
            n.choose 2 + 2 * (n + 1) by omega, pow_add, pow_mul]
          norm_num
        simp only [hpN, ↓reduceIte]
        rw [← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ ((n + 1).choose 2 + (n + 1) + 1)),
          Int.cast_pow, smul_smul, smul_smul, smul_smul, hpow]
    · have hge : N ≤ p := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hpN)
      cases p with
      | zero =>
        change ∑ a : Fin 1 → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          (if 0 < N then (-2 : R) * bM.repr ((d ∘ₗ T 0 (fun k ↦ bL (a k)) -
            T 0 (fun k ↦ bL (a k)) ∘ₗ d) (bM j)) i else 0) • mon a i j = 0
        simp only [Nat.not_lt_of_ge hge, ↓reduceIte, zero_smul, Finset.sum_const_zero]
      | succ n =>
        change ∑ a : Fin (n + 2) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          (if n + 1 < N then
            (2 : R) * ((n + 2).factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
              bM.repr ((d ∘ₗ T (n + 1) (fun k ↦ bL (a k)) -
                (-1 : ℤ) ^ (n + 1) • (T (n + 1) (fun k ↦ bL (a k)) ∘ₗ d)) (bM j)) i
          else 0) • mon a i j = 0
        simp only [Nat.not_lt_of_ge hge, ↓reduceIte, zero_smul, Finset.sum_const_zero]
  have hTL : (2 : R) • (-(2 : R)⁻¹ • ∑ p ∈ Finset.range N, ((p + 1 : ℕ) : R) •
        ((p + 1).factorial : R)⁻¹ • (-1 : ℤ) ^ (p.choose 2) •
        ∑ a : Fin (p + 2) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          bM.repr (T p (Fin.cons ⁅bL (a 0), bL (a 1)⁆ (fun r ↦ bL (a r.succ.succ))) (bM j)) i •
            mon a i j) =
      ∑ m ∈ Finset.range (2 * N + 1), ∑ a : Fin m → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        (match m with
        | 0 => 0
        | 1 => 0
        | n + 2 => if n < N then
            - ((n.factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
              bM.repr (T n (Fin.cons ⁅bL (a 0), bL (a 1)⁆
                (fun r ↦ bL (a r.succ.succ))) (bM j)) i)
          else 0) • mon a i j := by
    have h2inv : (2 : R) * (-(2 : R)⁻¹) = -1 := by field_simp
    rw [smul_smul, h2inv, neg_one_smul]
    cases N with
    | zero =>
      simp only [Nat.mul_zero, zero_add, Finset.range_zero, Finset.sum_empty, neg_zero,
        Finset.sum_range_one, zero_smul, Finset.sum_const_zero]
    | succ N' =>
      conv_rhs =>
        rw [show 2 * (N' + 1) + 1 = (2 * N' + 1) + 1 + 1 by omega,
          Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_smul, Finset.sum_const_zero, add_zero]
      have hfin : ∑ n ∈ Finset.range (2 * N' + 1), ∑ a : Fin (n + 2) → ι₁, ∑ i : ν₀ ⊕ ν₁,
          ∑ j : ν₀ ⊕ ν₁,
          (if n < N' + 1 then
            - ((n.factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
              bM.repr (T n (Fin.cons ⁅bL (a 0), bL (a 1)⁆
                (fun r ↦ bL (a r.succ.succ))) (bM j)) i)
          else 0) • mon a i j =
          - ∑ p ∈ Finset.range (N' + 1), ((p + 1 : ℕ) : R) •
            ((p + 1).factorial : R)⁻¹ • (-1 : ℤ) ^ (p.choose 2) •
            ∑ a : Fin (p + 2) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
              bM.repr (T p (Fin.cons ⁅bL (a 0), bL (a 1)⁆
                (fun r ↦ bL (a r.succ.succ))) (bM j)) i • mon a i j := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : N' + 1 ≤ 2 * N' + 1))
          fun n _ hn ↦ by
            have hge : ¬ n < N' + 1 := by simpa [Finset.mem_range] using hn
            simp only [hge, ↓reduceIte, zero_smul, Finset.sum_const_zero],
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpN := Finset.mem_range.mp hp
        rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [hpN, ↓reduceIte]
        have hfac : ((p + 1 : ℕ) : R) * ((p + 1).factorial : R)⁻¹ = (p.factorial : R)⁻¹ := by
          have h1 : ((p + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
          have h2 : (p.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
          rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
        rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, smul_smul, smul_smul, smul_smul, ← neg_smul]
        congr 1
        rw [hfac]
      exact hfin.symm
  have hTT : (2 : R) • (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
        (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) •
        (-1 : ℤ) ^ ((r + s).choose 2 + r) •
        ∑ a : Fin (r + 1) → ι₁, ∑ b : Fin (s + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          bM.repr ((T r (fun m ↦ bL (a m)) ∘ₗ T s (fun m ↦ bL (b m))) (bM j)) i •
            (bvCoordMonomial (Fin.append (fun m ↦ ghostCoord (a m))
              (fun m ↦ ghostCoord (b m))) * bvGradedAnti i * bvGradedField j)) =
      ∑ m ∈ Finset.range (2 * N + 1), ∑ a : Fin m → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        (match m with
        | 0 => 0
        | 1 => 0
        | n + 2 => ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
            if h : r + s = n then
              (2 : R) * (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) *
                ((-1 : ℤ) ^ (n.choose 2 + r) : R) *
                bM.repr ((T r (fun k : Fin (r + 1) ↦ bL (a ⟨k.val, by omega⟩)) ∘ₗ
                  T s (fun k : Fin (s + 1) ↦ bL (a ⟨r + 1 + k.val, by omega⟩))) (bM j)) i
            else 0) • mon a i j := by
    cases N with
    | zero =>
      simp only [Nat.mul_zero, zero_add, Finset.range_zero, Finset.sum_empty, smul_zero,
        Finset.sum_range_one, zero_smul, Finset.sum_const_zero]
    | succ N' =>
      conv_rhs =>
        rw [show 2 * (N' + 1) + 1 = (2 * N' + 1) + 1 + 1 by omega,
          Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_smul, Finset.sum_const_zero, add_zero]
      have hre : (2 : R) • (∑ r ∈ Finset.range (N' + 1), ∑ s ∈ Finset.range (N' + 1),
          (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) •
          (-1 : ℤ) ^ ((r + s).choose 2 + r) •
          ∑ a : Fin (r + 1) → ι₁, ∑ b : Fin (s + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
            bM.repr ((T r (fun m ↦ bL (a m)) ∘ₗ T s (fun m ↦ bL (b m))) (bM j)) i •
              (bvCoordMonomial (Fin.append (fun m ↦ ghostCoord (a m))
                (fun m ↦ ghostCoord (b m))) * bvGradedAnti i * bvGradedField j)) =
        ∑ r ∈ Finset.range (N' + 1), ∑ s ∈ Finset.range (N' + 1),
          ∑ n ∈ Finset.range (2 * N' + 1), if h : r + s = n then
            ∑ a : Fin (n + 2) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
              ((2 : R) * (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) *
                ((-1 : ℤ) ^ (n.choose 2 + r) : R) *
                bM.repr ((T r (fun k : Fin (r + 1) ↦ bL (a ⟨k.val, by omega⟩)) ∘ₗ
                  T s (fun k : Fin (s + 1) ↦ bL (a ⟨r + 1 + k.val, by omega⟩))) (bM j)) i) •
                mon a i j
          else 0 := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hrN := Finset.mem_range.mp hr
        have hsN := Finset.mem_range.mp hs
        have hlt : r + s < 2 * N' + 1 := by omega
        simp only [Finset.sum_dite_eq, Finset.mem_range.mpr hlt, ↓reduceIte]
        let eFin : ((Fin (r + 1) → ι₁) × (Fin (s + 1) → ι₁)) ≃ (Fin (r + s + 2) → ι₁) :=
          { toFun := fun p k ↦ Fin.append p.1 p.2 ⟨k.val, by omega⟩
            invFun := fun a ↦
              (fun k ↦ a ⟨k.val, by omega⟩, fun k ↦ a ⟨r + 1 + k.val, by omega⟩)
            left_inv := fun ⟨p1, p2⟩ ↦ by
              refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
              · dsimp only
                have hk : (⟨k.val, by omega⟩ : Fin (r + 1 + (s + 1))) =
                    Fin.castAdd (s + 1) k := rfl
                rw [hk, Fin.append_left]
              · dsimp only
                have hk : (⟨r + 1 + k.val, by omega⟩ : Fin (r + 1 + (s + 1))) =
                    Fin.natAdd (r + 1) k := rfl
                rw [hk, Fin.append_right]
            right_inv := fun a ↦ by
              ext k; dsimp only
              by_cases hk : k.val < r + 1
              · have hk' : (⟨k.val, by omega⟩ : Fin (r + 1 + (s + 1))) =
                    Fin.castAdd (s + 1) ⟨k.val, hk⟩ := rfl
                rw [hk', Fin.append_left]
              · have hk' : (⟨k.val, by omega⟩ : Fin (r + 1 + (s + 1))) =
                    Fin.natAdd (r + 1) ⟨k.val - (r + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hk', Fin.append_right]
                exact congrArg a (Fin.ext (by dsimp; omega)) }
        rw [← Fintype.sum_prod_type', Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
        refine Fintype.sum_equiv eFin _ _ fun ⟨p1, p2⟩ ↦ ?_
        rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hp1 : (fun k : Fin (r + 1) ↦ bL (eFin (p1, p2) ⟨k.val, by omega⟩)) =
            fun k ↦ bL (p1 k) := by
          ext k
          have hk : (⟨k.val, by omega⟩ : Fin (r + 1 + (s + 1))) = Fin.castAdd (s + 1) k := rfl
          dsimp only [eFin, Equiv.coe_fn_mk]
          rw [hk, Fin.append_left]
        have hp2 : (fun k : Fin (s + 1) ↦ bL (eFin (p1, p2) ⟨r + 1 + k.val, by omega⟩)) =
            fun k ↦ bL (p2 k) := by
          ext k
          have hk : (⟨r + 1 + k.val, by omega⟩ : Fin (r + 1 + (s + 1))) =
              Fin.natAdd (r + 1) k := rfl
          dsimp only [eFin, Equiv.coe_fn_mk]
          rw [hk, Fin.append_right]
        have hmon : bvCoordMonomial (R := R)
            (Fin.append (fun m ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (p1 m))
              (fun m ↦ ghostCoord (p2 m))) =
            bvCoordMonomial (fun k : Fin (r + s + 2) ↦ ghostCoord (eFin (p1, p2) k)) := by
          have hcast : ∀ {a b : ℕ} (h : a = b) (x : Fin a → ν₀ ⊕ (ι₁ ⊕ ν₁))
              (y : Fin b → ν₀ ⊕ (ι₁ ⊕ ν₁)),
              (∀ k : Fin a, x k = y ⟨k.val, h ▸ k.isLt⟩) →
              bvCoordMonomial (R := R) x = bvCoordMonomial y := by
            intro a b h x y hxy; subst h; congr 1; ext k; exact hxy k
          refine hcast (by omega) _ _ fun k ↦ ?_
          dsimp only [eFin, Equiv.coe_fn_mk]
          by_cases hk : k.val < r + 1
          · have hk1 : k = Fin.castAdd (s + 1) ⟨k.val, hk⟩ := rfl
            conv_lhs => rw [hk1, Fin.append_left]
            conv_rhs => rw [hk1, Fin.append_left]
          · have hk1 : k = Fin.natAdd (r + 1) ⟨k.val - (r + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            conv_lhs => rw [hk1, Fin.append_right]
            conv_rhs => rw [hk1, Fin.append_right]
        dsimp only [mon]
        rw [hp1, hp2, hmon, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, smul_smul, smul_smul,
          smul_smul]
      rw [hre]
      conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hpush : ∀ r s,
          (if h : r + s = n then ∑ a : Fin (n + 2) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
            ((2 : R) * (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) *
              ((-1 : ℤ) ^ (n.choose 2 + r) : R) *
              bM.repr ((T r (fun k : Fin (r + 1) ↦ bL (a ⟨k.val, by omega⟩)) ∘ₗ
                T s (fun k : Fin (s + 1) ↦ bL (a ⟨r + 1 + k.val, by omega⟩))) (bM j)) i) •
              mon a i j else 0) =
          ∑ a : Fin (n + 2) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
            (if h : r + s = n then
              (2 : R) * (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) *
                ((-1 : ℤ) ^ (n.choose 2 + r) : R) *
                bM.repr ((T r (fun k : Fin (r + 1) ↦ bL (a ⟨k.val, by omega⟩)) ∘ₗ
                  T s (fun k : Fin (s + 1) ↦ bL (a ⟨r + 1 + k.val, by omega⟩))) (bM j)) i
            else 0) • mon a i j := fun r s ↦ by
        split_ifs <;> simp only [zero_smul, Finset.sum_const_zero]
      simp_rw [hpush]
      conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← Finset.sum_smul]
  rw [hQQ, hQT, hTL, hTT, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul, ← add_smul, ← add_smul]
  congr 1
  cases m with
  | zero => simp [bvMasterCoeff]
  | succ m' =>
    cases m' with
    | zero => simp [bvMasterCoeff]
    | succ n => simp [bvMasterCoeff]

private lemma alt_sum_bvMasterCoeff_zero {ι₁ ν₀ ν₁ : Type*}
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M)
    (d : Module.End R M) (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1)))
    (a : Fin 0 → ι₁) (i j : ν₀ ⊕ ν₁) :
    (∑ σ : Equiv.Perm (Fin 0), Equiv.Perm.sign σ • bvMasterCoeff bL bM d N T 0 (a ∘ σ) i j) =
      (2 : R) * bM.repr ((d ∘ₗ d) (bM j)) i := by
  simp [bvMasterCoeff]

private lemma alt_sum_bvMasterCoeff_one {ι₁ ν₀ ν₁ : Type*}
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M)
    (d : Module.End R M) (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1)))
    (a : Fin 1 → ι₁) (i j : ν₀ ⊕ ν₁) :
    (∑ σ : Equiv.Perm (Fin 1), Equiv.Perm.sign σ • bvMasterCoeff bL bM d N T 1 (a ∘ σ) i j) =
      if 0 < N then (-2 : R) * bM.repr ((d ∘ₗ T 0 (fun k ↦ bL (a k)) -
        T 0 (fun k ↦ bL (a k)) ∘ₗ d) (bM j)) i else 0 := by
  simp [bvMasterCoeff]

private lemma alt_sum_bvMasterCoeff_add_two [CharZero R] {ι₁ ν₀ ν₁ : Type*}
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M)
    (d : Module.End R M) (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1)))
    (n : ℕ) (a : Fin (n + 2) → ι₁) (i j : ν₀ ⊕ ν₁) :
    (∑ σ : Equiv.Perm (Fin (n + 2)),
        Equiv.Perm.sign σ • bvMasterCoeff bL bM d N T (n + 2) (a ∘ σ) i j) =
      (2 : R) * ((-1 : ℤ) ^ (n.choose 2) : R) *
        bM.repr ((d ∘ₗ truncateBrackets N T (n + 1) (fun k ↦ bL (a k)) -
          (-1 : ℤ) ^ (n + 1) • (truncateBrackets N T (n + 1) (fun k ↦ bL (a k)) ∘ₗ d) -
          linfChevalleyTerm (truncateBrackets N T) n (fun k ↦ bL (a k)) +
          linfUnshuffleTerm (truncateBrackets N T) n (fun k ↦ bL (a k))) (bM j)) i := by
  classical
  let T' := truncateBrackets N T
  let fi : Module.End R M →ₗ[R] R :=
    (Finsupp.lapply (R := R) i).comp <| bM.repr.toLinearMap.comp (LinearMap.applyₗ (bM j))
  have hfi : ∀ E : Module.End R M, fi E = bM.repr (E (bM j)) i := fun _ ↦ rfl
  let x : Fin (n + 2) → L := fun k ↦ bL (a k)
  simp only [bvMasterCoeff, smul_add, Finset.sum_add_distrib]
  have hpart1 : (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
      if n + 1 < N then
        (2 : R) * ((n + 2).factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
          bM.repr ((d ∘ₗ T (n + 1) (fun k ↦ bL ((a ∘ σ) k)) -
            (-1 : ℤ) ^ (n + 1) • (T (n + 1) (fun k ↦ bL ((a ∘ σ) k)) ∘ₗ d)) (bM j)) i
      else 0) =
      (2 : R) * ((-1 : ℤ) ^ (n.choose 2) : R) *
        bM.repr ((d ∘ₗ T' (n + 1) x - (-1 : ℤ) ^ (n + 1) • (T' (n + 1) x ∘ₗ d)) (bM j)) i := by
    by_cases hN : n + 1 < N
    · have hT' : T' (n + 1) = T (n + 1) := truncateBrackets_of_lt hN T
      simp only [hN, ↓reduceIte, hT']
      have hterm : ∀ σ : Equiv.Perm (Fin (n + 2)),
          Equiv.Perm.sign σ • ((2 : R) * ((n + 2).factorial : R)⁻¹ *
            ((-1 : ℤ) ^ (n.choose 2) : R) *
            bM.repr ((d ∘ₗ T (n + 1) (x ∘ σ) -
              (-1 : ℤ) ^ (n + 1) • (T (n + 1) (x ∘ σ) ∘ₗ d)) (bM j)) i) =
          (2 : R) * ((n + 2).factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
            bM.repr ((d ∘ₗ T (n + 1) x -
              (-1 : ℤ) ^ (n + 1) • (T (n + 1) x ∘ₗ d)) (bM j)) i := fun σ ↦ by
        rw [AlternatingMap.map_perm, LinearMap.comp_smul, LinearMap.smul_comp,
          smul_comm ((-1 : ℤ) ^ (n + 1)), ← smul_sub, ← hfi, Units.smul_def, Units.smul_def,
          map_zsmul, hfi, zsmul_eq_mul, zsmul_eq_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> push_cast <;> ring
      simp_rw [show ∀ σ : Equiv.Perm (Fin (n + 2)), (fun k ↦ bL ((a ∘ σ) k)) = x ∘ σ from
        fun _ ↦ rfl, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      have hfac : ((n + 2).factorial : R) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    · have hT' : T' (n + 1) = 0 := truncateBrackets_of_le (Nat.le_of_not_lt hN) T
      simp [hN, hT']
  have hpart2 : (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
      if n < N then
        -((n.factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
          bM.repr (T n (Fin.cons ⁅bL ((a ∘ σ) 0), bL ((a ∘ σ) 1)⁆
            (fun r ↦ bL ((a ∘ σ) r.succ.succ))) (bM j)) i)
      else 0) =
      -((2 : R) * ((-1 : ℤ) ^ (n.choose 2) : R) *
        bM.repr (linfChevalleyTerm T' n x (bM j)) i) := by
    by_cases hN : n < N
    · have hT' : T' n = T n := truncateBrackets_of_lt hN T
      simp only [hN, ↓reduceIte]
      have hchev := congrArg fi (alt_sum_chevalley T n x)
      rw [map_sum, map_zsmul] at hchev
      simp_rw [Units.smul_def, map_zsmul, ← Units.smul_def, hfi] at hchev
      have hchev' : (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
          bM.repr (T n (Fin.cons ⁅x (σ 0), x (σ 1)⁆ (fun r ↦ x (σ r.succ.succ))) (bM j)) i) =
          ((2 * n.factorial : ℤ) : R) * bM.repr (linfChevalleyTerm T n x (bM j)) i := by
        simpa only [zsmul_eq_mul] using hchev
      have hpull : (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
          -((n.factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
            bM.repr (T n (Fin.cons ⁅bL ((a ∘ σ) 0), bL ((a ∘ σ) 1)⁆
              (fun r ↦ bL ((a ∘ σ) r.succ.succ))) (bM j)) i)) =
          -((n.factorial : R)⁻¹ * ((-1 : ℤ) ^ (n.choose 2) : R) *
            ∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
              bM.repr (T n (Fin.cons ⁅x (σ 0), x (σ 1)⁆
                (fun r ↦ x (σ r.succ.succ))) (bM j)) i) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        dsimp only [x, Function.comp_apply]
        simp only [Units.smul_def, zsmul_eq_mul]; ring
      have hchev_eq : linfChevalleyTerm T' n x = linfChevalleyTerm T n x := by
        simp [linfChevalleyTerm_def, hT']
      rw [hpull, hchev', hchev_eq]
      have hfac : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp
    · have hT' : T' n = 0 := truncateBrackets_of_le (Nat.le_of_not_lt hN) T
      have hchev0 : linfChevalleyTerm T' n x = 0 := by
        simp [linfChevalleyTerm_def, hT']
      simp [hN, hchev0]
  have hpart3 : (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
      ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
        if _ : r + s = n then
          (2 : R) * (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) *
            ((-1 : ℤ) ^ (n.choose 2 + r) : R) *
            bM.repr ((T r (fun k : Fin (r + 1) ↦ bL ((a ∘ σ) ⟨k.val, by omega⟩)) ∘ₗ
              T s (fun k : Fin (s + 1) ↦ bL ((a ∘ σ) ⟨r + 1 + k.val, by omega⟩))) (bM j)) i
        else 0) =
      (2 : R) * ((-1 : ℤ) ^ (n.choose 2) : R) *
        bM.repr (linfUnshuffleTerm T' n x (bM j)) i := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
    have hfin : (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
        ∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
          if _ : r + s = n then
            (2 : R) * (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) *
              ((-1 : ℤ) ^ (n.choose 2 + r) : R) *
              bM.repr ((T r (fun k : Fin (r + 1) ↦ bL ((a ∘ σ) ⟨k.val, by omega⟩)) ∘ₗ
                T s (fun k : Fin (s + 1) ↦ bL ((a ∘ σ) ⟨r + 1 + k.val, by omega⟩))) (bM j)) i
          else 0) =
      ∑ r : Fin (n + 1), (2 : R) * ((-1 : ℤ) ^ (n.choose 2) : R) *
        ((-1 : ℤ) ^ (r : ℕ) : R) *
        bM.repr ((∑ I : Finset (Fin (n + 2)),
          if hI : I.card = r.val + 1 then
            have hIc : Iᶜ.card = n - r.val + 1 := by
              rw [Finset.card_compl, Fintype.card_fin, hI]; omega
            unshuffleSign I hI •
              (T' r.val (fun k ↦ x (I.orderEmbOfFin hI k)) ∘ₗ
                T' (n - r.val) (fun k ↦ x (Iᶜ.orderEmbOfFin hIc k)))
          else 0) (bM j)) i := by
      let g : ℕ → ℕ → R := fun r s ↦
        if _ : r + s = n then
          ∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
            ((2 : R) * (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) *
              ((-1 : ℤ) ^ (n.choose 2 + r) : R) *
              bM.repr ((T r (fun k : Fin (r + 1) ↦ bL ((a ∘ σ) ⟨k.val, by omega⟩)) ∘ₗ
                T s (fun k : Fin (s + 1) ↦ bL ((a ∘ σ) ⟨r + 1 + k.val, by omega⟩))) (bM j)) i)
        else 0
      have hg_eq : ∀ r s, (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
          if _ : r + s = n then
            (2 : R) * (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) *
              ((-1 : ℤ) ^ (n.choose 2 + r) : R) *
              bM.repr ((T r (fun k : Fin (r + 1) ↦ bL ((a ∘ σ) ⟨k.val, by omega⟩)) ∘ₗ
                T s (fun k : Fin (s + 1) ↦ bL ((a ∘ σ) ⟨r + 1 + k.val, by omega⟩))) (bM j)) i
          else 0) = g r s := fun r s ↦ by
        by_cases h : r + s = n <;> simp [g, h]
      simp_rw [hg_eq]
      have hcol : ∀ r ∈ Finset.range N, ∑ s ∈ Finset.range N, g r s =
          if r ≤ n ∧ n - r < N then g r (n - r) else 0 := fun r _ ↦ by
        by_cases hr : r ≤ n ∧ n - r < N
        · simp only [hr, and_self, ↓reduceIte]
          refine Finset.sum_eq_single (n - r) (fun s _ hsn ↦ ?_) (fun h ↦ ?_)
          · have hne : r + s ≠ n := by omega
            simp [g, hne]
          · exact absurd (Finset.mem_range.mpr hr.2) h
        · simp only [hr, ↓reduceIte]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hsN := Finset.mem_range.mp hs
          have hne : r + s ≠ n := fun heq ↦ hr ⟨by omega, by omega⟩
          simp [g, hne]
      simp_rw [Finset.sum_congr rfl hcol]
      have hrsum : (∑ r ∈ Finset.range N, if r ≤ n ∧ n - r < N then g r (n - r) else 0) =
          ∑ r : Fin (n + 1), if r.val < N ∧ n - r.val < N then g r.val (n - r.val) else 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r < N ∧ n - r < N then g r (n - r) else 0)]
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hrsum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hboth : r.val < N ∧ n - r.val < N
      · simp only [hboth, and_self, ↓reduceIte, g, show r.val + (n - r.val) = n by omega,
          ↓reduceDIte]
        have hTr : T' r.val = T r.val := truncateBrackets_of_lt hboth.1 T
        have hTs : T' (n - r.val) = T (n - r.val) := truncateBrackets_of_lt hboth.2 T
        have hunsh := congrArg fi (alt_sum_unshuffle T n r x)
        rw [map_sum, map_zsmul] at hunsh
        simp_rw [Units.smul_def, map_zsmul, ← Units.smul_def, hfi] at hunsh
        have hunsh' : (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
            bM.repr ((T r.val (fun k : Fin (r.val + 1) ↦ x (σ (Fin.castLE (by omega) k))) ∘ₗ
              T (n - r.val) (fun k : Fin (n - r.val + 1) ↦
                x (σ ⟨r.val + 1 + k.val, by omega⟩))) (bM j)) i) =
            (((r.val + 1).factorial * (n - r.val + 1).factorial : ℕ) : R) *
              bM.repr ((∑ I : Finset (Fin (n + 2)),
                if hI : I.card = r.val + 1 then
                  have hIc : Iᶜ.card = n - r.val + 1 := by
                    rw [Finset.card_compl, Fintype.card_fin, hI]; omega
                  unshuffleSign I hI •
                    (T r.val (fun k ↦ x (I.orderEmbOfFin hI k)) ∘ₗ
                      T (n - r.val) (fun k ↦ x (Iᶜ.orderEmbOfFin hIc k)))
                else 0) (bM j)) i := by
          simpa only [zsmul_eq_mul, Int.cast_natCast] using hunsh
        have hpull : (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
            ((2 : R) * (((r.val + 1).factorial : R)⁻¹ * ((n - r.val + 1).factorial : R)⁻¹) *
              ((-1 : ℤ) ^ (n.choose 2 + r.val) : R) *
              bM.repr ((T r.val (fun k : Fin (r.val + 1) ↦ bL ((a ∘ σ) ⟨k.val, by omega⟩)) ∘ₗ
                T (n - r.val) (fun k : Fin (n - r.val + 1) ↦
                  bL ((a ∘ σ) ⟨r.val + 1 + k.val, by omega⟩))) (bM j)) i)) =
            ((2 : R) * (((r.val + 1).factorial : R)⁻¹ * ((n - r.val + 1).factorial : R)⁻¹) *
              ((-1 : ℤ) ^ (n.choose 2 + r.val) : R)) *
              ∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
                bM.repr ((T r.val (fun k : Fin (r.val + 1) ↦ x (σ (Fin.castLE (by omega) k))) ∘ₗ
                  T (n - r.val) (fun k : Fin (n - r.val + 1) ↦
                    x (σ ⟨r.val + 1 + k.val, by omega⟩))) (bM j)) i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          dsimp only [x, Function.comp_apply, Fin.castLE]
          simp only [Units.smul_def, zsmul_eq_mul]
          ring
        rw [hpull, hunsh', hTr, hTs, pow_add]
        have hf1 : ((r.val + 1).factorial : R) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((n - r.val + 1).factorial : R) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast
        field_simp
      · simp only [hboth, ↓reduceIte]
        have hzero : (∑ I : Finset (Fin (n + 2)),
            if hI : I.card = r.val + 1 then
              have hIc : Iᶜ.card = n - r.val + 1 := by
                rw [Finset.card_compl, Fintype.card_fin, hI]; omega
              unshuffleSign I hI •
                (T' r.val (fun k ↦ x (I.orderEmbOfFin hI k)) ∘ₗ
                  T' (n - r.val) (fun k ↦ x (Iᶜ.orderEmbOfFin hIc k)))
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun I _ ↦ ?_
          split_ifs with hI
          · by_cases hrN : r.val < N
            · have hsN : N ≤ n - r.val := Nat.le_of_not_lt fun h ↦ hboth ⟨hrN, h⟩
              simp [T', truncateBrackets_of_le hsN]
            · simp [T', truncateBrackets_of_le (Nat.le_of_not_lt hrN)]
          · rfl
        rw [hzero, LinearMap.zero_apply, map_zero, Finsupp.zero_apply, mul_zero]
    rw [hfin, linfUnshuffleTerm_def, ← hfi, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_zsmul, hfi, zsmul_eq_mul]
    push_cast
    ring
  rw [hpart1, hpart2, hpart3]
  change _ = (2 : R) * ((-1 : ℤ) ^ (n.choose 2) : R) *
    fi (d ∘ₗ T' (n + 1) x - (-1 : ℤ) ^ (n + 1) • (T' (n + 1) x ∘ₗ d) -
      linfChevalleyTerm T' n x + linfUnshuffleTerm T' n x)
  rw [map_add, map_sub, hfi, hfi, hfi]
  ring

/-- **Classical Master Equation for $L_\infty$-modules**: over a characteristic-zero field `R`,
`bvActionLInfinityModule bL bM d N T` satisfies `{S_{M_\infty}, S_{M_\infty}} = 0` if and only if
the truncated bracket family `truncateBrackets N T` endows `(M, ℳ, d)` with an
`IsLInfinityModule` structure over `L`. -/
theorem isClassicalMasterEquation_bvActionLInfinityModule_iff [CharZero R]
    {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1))
    {N : ℕ} {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT_mem : ∀ p < N, ∀ ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ))) :
    IsClassicalMasterEquation (bvActionLInfinityModule bL bM d N T) ↔
      IsLInfinityModule ℳ d (truncateBrackets N T) := by
  classical
  let T' := truncateBrackets N T
  rw [isClassicalMasterEquation_iff,
    bvBracket_bvActionLInfinityModule_eq_sum bL bM deg hbM hdeg hd_mem hT_mem]
  constructor
  · intro hzero
    refine
      { d_mem := hd_mem
        d_sq_zero := ?_
        bracket_mem := fun p q x m hm ↦ ?_
        rel_zero := fun x ↦ ?_
        rel_succ := fun n x ↦ ?_ }
    · refine bM.ext fun j ↦ bM.repr.injective <| Finsupp.ext fun i ↦ ?_
      have he := extract_ghost_matter_coeff (bvMasterCoeff bL bM d N T) hzero
        (Nat.succ_pos _) Fin.elim0 i j
      rw [alt_sum_bvMasterCoeff_zero] at he
      simpa using (mul_eq_zero.mp he).resolve_left two_ne_zero
    · by_cases hp : p < N
      · simpa [T', truncateBrackets_of_lt hp] using hT_mem p hp x hm
      · simp [truncateBrackets_of_le (Nat.le_of_not_lt hp), zero_mem]
    · by_cases hN : 0 < N
      · have hbas : ∀ a₀ : ι₁, d ∘ₗ T' 0 ![bL a₀] - T' 0 ![bL a₀] ∘ₗ d = 0 := fun a₀ ↦ by
          refine bM.ext fun j ↦ bM.repr.injective <| Finsupp.ext fun i ↦ ?_
          have he := extract_ghost_matter_coeff (bvMasterCoeff bL bM d N T) hzero
            (by omega : 1 < 2 * N + 1) (fun _ : Fin 1 ↦ a₀) i j
          rw [alt_sum_bvMasterCoeff_one] at he
          simp only [hN, ↓reduceIte] at he
          have h2 : (-2 : R) ≠ 0 := by norm_num
          have h0 := (mul_eq_zero.mp he).resolve_left h2
          have hT0 : T' 0 = T 0 := truncateBrackets_of_lt hN T
          have hvec : (fun _ : Fin 1 ↦ bL a₀) = ![bL a₀] := by ext k; fin_cases k; rfl
          simpa [hT0, hvec] using h0
        have hlin : d ∘ₗ T' 0 ![x] - T' 0 ![x] ∘ₗ d = 0 :=
          multilinear_zero_of_basis bL (fun y : Fin 1 → L ↦ d ∘ₗ T' 0 y - T' 0 y ∘ₗ d)
            (fun y k u v ↦ by
              simp only [AlternatingMap.map_update_add, LinearMap.comp_add, LinearMap.add_comp]
              abel)
            (fun y k c u ↦ by
              simp only [AlternatingMap.map_update_smul, LinearMap.comp_smul, LinearMap.smul_comp,
                smul_sub])
            (fun a ↦ by
              have hv : (fun k : Fin 1 ↦ bL (a k)) = ![bL (a 0)] := by ext k; fin_cases k; rfl
              rw [hv]; exact hbas (a 0))
            ![x]
        exact sub_eq_zero.mp hlin
      · have hT0 : T' 0 = 0 := truncateBrackets_of_le (Nat.le_of_not_lt hN) T
        simp [T', hT0]
    · by_cases hlt : n + 2 < 2 * N + 1
      · let D : (Fin (n + 2) → L) → Module.End R M := fun y ↦
          d ∘ₗ T' (n + 1) y - (-1 : ℤ) ^ (n + 1) • (T' (n + 1) y ∘ₗ d) -
            linfChevalleyTerm T' n y + linfUnshuffleTerm T' n y
        suffices hD : D x = 0 by
          have hsub : d ∘ₗ T' (n + 1) x - (-1 : ℤ) ^ (n + 1) • (T' (n + 1) x ∘ₗ d) -
              (linfChevalleyTerm T' n x - linfUnshuffleTerm T' n x) = D x := by
            dsimp only [D]; abel
          exact sub_eq_zero.mp (hsub.trans hD)
        refine multilinear_zero_of_basis bL D (fun y k u v ↦ ?_) (fun y k c u ↦ ?_) (fun a ↦ ?_) x
        · simp only [D, AlternatingMap.map_update_add, LinearMap.comp_add, LinearMap.add_comp,
            smul_add, linfChevalleyTerm_update_add, linfUnshuffleTerm_update_add]
          abel
        · simp only [D, AlternatingMap.map_update_smul, LinearMap.comp_smul, LinearMap.smul_comp,
            smul_comm ((-1 : ℤ) ^ (n + 1)) c, linfChevalleyTerm_update_smul,
            linfUnshuffleTerm_update_smul, smul_add, smul_sub]
        · refine bM.ext fun j ↦ bM.repr.injective <| Finsupp.ext fun i ↦ ?_
          have he := extract_ghost_matter_coeff (bvMasterCoeff bL bM d N T) hzero hlt a i j
          rw [alt_sum_bvMasterCoeff_add_two] at he
          have hnz : (2 : R) * ((-1 : R) ^ (n.choose 2)) ≠ 0 :=
            mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))
          have he' : (2 : R) * ((-1 : R) ^ (n.choose 2)) * bM.repr (D (fun k ↦ bL (a k)) (bM j)) i =
              0 := by simpa [D, T'] using he
          simpa using (mul_eq_zero.mp he').resolve_left hnz
      · have hT1 : T' (n + 1) = 0 := truncateBrackets_of_le (by omega) T
        have hT0 : T' n = 0 := truncateBrackets_of_le (by omega) T
        have hchev0 : linfChevalleyTerm T' n x = 0 := by simp [linfChevalleyTerm_def, hT0]
        have hunsh0 : linfUnshuffleTerm T' n x = 0 := by
          rw [linfUnshuffleTerm_def]
          refine Finset.sum_eq_zero fun r _ ↦ smul_eq_zero_of_right _ <|
            Finset.sum_eq_zero fun I _ ↦ ?_
          split_ifs with hI
          · by_cases hrN : r.val < N
            · have hsN : N ≤ n - r.val := by omega
              simp [T', truncateBrackets_of_le hsN]
            · simp [T', truncateBrackets_of_le (Nat.le_of_not_lt hrN)]
          · rfl
        simp [T', hT1, hchev0, hunsh0]
  · intro hinf
    refine sum_ghost_matter_eq_zero_of_alt_eq_zero (bvMasterCoeff bL bM d N T) fun m _ a i j ↦ ?_
    cases m with
    | zero =>
      rw [alt_sum_bvMasterCoeff_zero]
      simp [hinf.d_sq_zero]
    | succ m' =>
      cases m' with
      | zero =>
        rw [alt_sum_bvMasterCoeff_one]
        split_ifs with hN
        · have hT0 : T 0 = T' 0 := (truncateBrackets_of_lt hN T).symm
          have hvec : (fun k : Fin 1 ↦ bL (a k)) = ![bL (a 0)] := by ext k; fin_cases k; rfl
          rw [hT0, hvec, hinf.rel_zero (bL (a 0)), sub_self, LinearMap.zero_apply, map_zero,
            Finsupp.zero_apply, mul_zero]
        · rfl
      | succ n =>
        rw [alt_sum_bvMasterCoeff_add_two]
        have hrel := hinf.rel_succ n (fun k ↦ bL (a k))
        change (2 : R) * ((-1 : ℤ) ^ (n.choose 2) : R) *
          bM.repr ((d ∘ₗ T' (n + 1) (fun k ↦ bL (a k)) -
            (-1 : ℤ) ^ (n + 1) • (T' (n + 1) (fun k ↦ bL (a k)) ∘ₗ d) -
            linfChevalleyTerm T' n (fun k ↦ bL (a k)) +
            linfUnshuffleTerm T' n (fun k ↦ bL (a k))) (bM j)) i = 0
        rw [hrel]
        have hzero : linfChevalleyTerm T' n (fun k ↦ bL (a k)) -
            linfUnshuffleTerm T' n (fun k ↦ bL (a k)) -
            linfChevalleyTerm T' n (fun k ↦ bL (a k)) +
            linfUnshuffleTerm T' n (fun k ↦ bL (a k)) = 0 := by abel
        rw [hzero, LinearMap.zero_apply, map_zero, Finsupp.zero_apply, mul_zero]

/-- **Classical Master Equation for finite-arity $L_\infty$-modules**: when all brackets above
arity `N` vanish (`∀ p ≥ N, T p = 0`), `bvActionLInfinityModule bL bM d N T` satisfies
`{S_{M_\infty}, S_{M_\infty}} = 0` if and only if `IsLInfinityModule ℳ d T`. -/
theorem isClassicalMasterEquation_bvActionLInfinityModule_iff_of_vanish [CharZero R]
    {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1))
    {N : ℕ} {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT_mem : ∀ p < N, ∀ ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ)))
    (hvan : ∀ p ≥ N, T p = 0) :
    IsClassicalMasterEquation (bvActionLInfinityModule bL bM d N T) ↔
      IsLInfinityModule ℳ d T := by
  have heq : truncateBrackets N T = T := by
    funext p
    by_cases hp : p < N
    · exact truncateBrackets_of_lt hp T
    · rw [truncateBrackets_of_le (Nat.le_of_not_lt hp) T, hvan p (Nat.le_of_not_lt hp)]
  rw [isClassicalMasterEquation_bvActionLInfinityModule_iff bL bM deg hbM hdeg hd_mem hT_mem, heq]

/-- **`N = 1` strict DG Lie-module CME specialization**: `bvActionDGLieModule bL bM d T₀` satisfies
`{S_M^{DG}, S_M^{DG}} = 0` if and only if `d² = 0`, `d` commutes with every `T₀ x`, and `T₀` is a
Lie algebra representation (`T₀ ⁅x, y⁆ = T₀ x ∘ₗ T₀ y - T₀ y ∘ₗ T₀ x`). -/
theorem isClassicalMasterEquation_bvActionDGLieModule_iff [CharZero R]
    {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1))
    {T₀ : L →ₗ[R] Module.End R M}
    (hT₀_mem : ∀ (x : L) ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → T₀ x m ∈ ℳ q) :
    IsClassicalMasterEquation (bvActionDGLieModule bL bM d T₀) ↔
      d ∘ₗ d = 0 ∧
      (∀ x : L, d ∘ₗ T₀ x = T₀ x ∘ₗ d) ∧
      (∀ x y : L, T₀ ⁅x, y⁆ = T₀ x ∘ₗ T₀ y - T₀ y ∘ₗ T₀ x) := by
  let T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))
    | 0 => AlternatingMap.ofSubsingleton R L (Module.End R M) (0 : Fin 1) T₀
    | _ + 1 => 0
  have hT_mem : ∀ p < 1, ∀ ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ)) := fun p hp q x m hm ↦ by
    have hp0 : p = 0 := by omega
    subst hp0
    simpa [T] using hT₀_mem (x 0) hm
  have hvan : ∀ p ≥ 1, T p = 0 := fun p hp ↦ by
    cases p with
    | zero => omega
    | succ k => rfl
  rw [bvActionDGLieModule_def]
  change IsClassicalMasterEquation (bvActionLInfinityModule bL bM d 1 T) ↔ _
  rw [isClassicalMasterEquation_bvActionLInfinityModule_iff_of_vanish
      bL bM deg hbM hdeg hd_mem hT_mem hvan]
  constructor
  · intro hinf
    refine ⟨hinf.d_sq_zero, fun x ↦ ?_, fun x y ↦ ?_⟩
    · simpa [T] using hinf.rel_zero x
    · have h1 := hinf.rel_one x y
      simp only [T, zero_apply, LinearMap.comp_zero, LinearMap.zero_comp, add_zero] at h1
      exact sub_eq_zero.mp h1.symm
  · rintro ⟨hd_sq, hcomm, hlie⟩
    let _ : LieRing (Module.End R M) := LieRing.ofAssociativeRing
    let _ : LieAlgebra R (Module.End R M) := LieAlgebra.ofAssociativeAlgebra
    let ρ : L →ₗ⁅R⁆ Module.End R M :=
      { toLinearMap := T₀
        map_lie' := fun {x y} ↦ by
          change T₀ ⁅x, y⁆ = ⁅T₀ x, T₀ y⁆
          rw [hlie x y, LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
            Module.End.mul_eq_comp] }
    have hTeq : lieHomAction ρ = T := by
      funext p
      cases p with
      | zero => rfl
      | succ k => rfl
    rw [← hTeq]
    exact isLInfinityModule_of_lieHom hd_mem hd_sq ρ hT₀_mem hcomm

end LInfinityModuleMasterEq

end DifferentialGraded
