/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import Mathlib.Analysis.Complex.Basic
import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Frobenius-Block Spectral Decomposition and Peripheral Spectrum

Block-triangular characteristic polynomial factorization on exit-closed index subsets, reduction of
nonzero complex eigenvalues of finite nonnegative real matrices to irreducible communicating-class
principal submatrices, attainment of positive Perron roots on basic communicating classes, and the
Perron–Frobenius root-of-unity theorem for peripheral eigenvalues, proved under standard Lean
axioms:

* **Block-triangular spectral reduction**: `Matrix.charpoly_map_ofReal_eq_mul_of_closed` and
  `Matrix.mem_spectrum_of_closed_subset` factor the complex characteristic polynomial across any
  exit-closed subset `S ⊆ ι` (`A a b = 0` for `a ∈ S, b ∉ S`).
* **Communicating-class and basic-class realization**:
  `Matrix.exists_communicatingClass_mem_spectrum_of_ne_zero` locates every nonzero complex
  eigenvalue of a nonnegative matrix `A` in the spectrum of a communicating-class principal
  submatrix, and `Matrix.exists_isBasicClass_mem_spectrum_of_perronRoot_pos` realizes a positive
  Perron root and a peripheral eigenvalue of modulus `perronRoot A` on a basic class.
* **Peripheral eigenvalues as roots of unity**:
  `Matrix.is_root_of_unity_of_isIrreducible_perronRoot_one`,
  `Matrix.is_root_of_unity_of_nonneg_perronRoot_one`, and
  `Matrix.is_root_of_unity_div_perronRoot_of_nonneg` show that every eigenvalue `μ` with
  `‖μ‖ = perronRoot A > 0` satisfies `(μ / perronRoot A) ^ N = 1` for some `N ≥ 1`.
* **Sharpness counterexample**: `Matrix.exists_nonneg_perronRoot_one_interior_eigenvalue` exhibits
  a `2 × 2` nonnegative diagonal matrix with Perron root `1` and interior eigenvalue `1 / 2` that
  is not a root of unity.

## Main results

* `Matrix.charpoly_map_ofReal_eq_mul_of_closed`, `Matrix.mem_spectrum_of_closed_subset`.
* `Matrix.exists_communicatingClass_mem_spectrum_of_ne_zero`,
  `Matrix.exists_isBasicClass_mem_spectrum_of_perronRoot_pos`.
* `Matrix.is_root_of_unity_of_isIrreducible_perronRoot_one`,
  `Matrix.is_root_of_unity_of_nonneg_perronRoot_one`,
  `Matrix.is_root_of_unity_div_perronRoot_of_nonneg`.
* `Matrix.exists_nonneg_perronRoot_one_interior_eigenvalue`.

## References

* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013, Chapter 8, DOI `10.1017/cbo9781139020411`, ISBN `978-0-521-83940-2`.
* Eugene Seneta, *Non-negative Matrices and Markov Chains*, rev. ed., Springer, 2006.
* Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  SIAM, 1994, DOI `10.1137/1.9781611971262`, ISBN `978-0-89871-321-3`.
-/

public section

namespace Matrix

open scoped Matrix Topology ENNReal
open Filter

private theorem map_ofReal_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

/-! ### 1. Block-triangular reduction on exit-closed subsets -/

/-- If `S ⊆ ι` has no outgoing edges (`A a b = 0` for `a ∈ S, b ∉ S`), then the complex
characteristic polynomial of `A` factors as the product of the characteristic polynomials of the
principal submatrices on `S` and `Sᶜ`. -/
theorem charpoly_map_ofReal_eq_mul_of_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : Set ι)
    [Fintype S] [Fintype (↥Sᶜ)] [DecidableEq S] [DecidableEq (↥Sᶜ)]
    (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0) :
    (A.map Complex.ofReal).charpoly =
      ((submatrixClass A S).map Complex.ofReal).charpoly *
        ((submatrixClass A Sᶜ).map Complex.ofReal).charpoly := by
  classical
  let e : (↥S ⊕ ↥Sᶜ) ≃ ι := Equiv.Set.sumCompl S
  have hblocks :
      reindex e.symm e.symm (A.map Complex.ofReal) =
        fromBlocks
          ((submatrixClass A S).map Complex.ofReal) 0
          ((A.map Complex.ofReal).submatrix Subtype.val Subtype.val)
          ((submatrixClass A Sᶜ).map Complex.ofReal) := by
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · simp [e, Equiv.Set.sumCompl_apply_inl]
    · simp only [reindex_apply, submatrix_apply, Equiv.symm_symm,
        fromBlocks_apply₁₂, map_apply, e, Equiv.Set.sumCompl_apply_inl,
        Equiv.Set.sumCompl_apply_inr]
      rw [hclosed a.1 a.2 b.1 b.2, Complex.ofReal_zero]
      rfl
    · simp [e, Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]
    · simp [e, Equiv.Set.sumCompl_apply_inr]
  have hchar := charpoly_reindex e.symm (A.map Complex.ofReal)
  rw [hblocks, charpoly_fromBlocks_zero₁₂] at hchar
  exact hchar.symm

/-- Every complex eigenvalue of `submatrixClass A S` on an exit-closed subset `S` is a complex
eigenvalue of `A`. -/
theorem mem_spectrum_of_closed_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : Set ι) [Fintype S] [DecidableEq S]
    (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((submatrixClass A S).map Complex.ofReal)) :
    μ ∈ spectrum ℂ (A.map Complex.ofReal) := by
  classical
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot] at hμ ⊢
  rw [charpoly_map_ofReal_eq_mul_of_closed A S hclosed, Polynomial.eval_mul, hμ, zero_mul]

private theorem pow_apply_eq_zero_of_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : Set ι) (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0)
    (m : ℕ) {a b : ι} (ha : a ∈ S) (hb : b ∉ S) : (A ^ m) a b = 0 := by
  induction m generalizing a b with
  | zero =>
    have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
    simp [one_apply_ne hne]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ S
    · rw [ih hz hb, mul_zero]
    · rw [hclosed a ha z hz, zero_mul]

private theorem pow_submatrixClass_eq_of_closed_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : Set ι) [Fintype S] [DecidableEq S]
    (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0) (m : ℕ) (x y : S) :
    ((submatrixClass A S) ^ m) x y = (A ^ m) x.1 y.1 := by
  induction m generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst h; simp
    · have hne : x.1 ≠ y.1 := fun h1 ↦ h (Subtype.ext h1)
      simp [h, hne]
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hmap :
        ∑ z : S, ((submatrixClass A S) ^ m) x z * submatrixClass A S z y =
          ∑ z ∈ (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.coe_injective⟩,
            (A ^ m) x.1 z * A z y.1 := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [ih x z, submatrixClass_apply]; rfl
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
    have hzS : z ∉ S := fun hzS ↦ hz (Finset.mem_map.mpr ⟨⟨z, hzS⟩, Finset.mem_univ _, rfl⟩)
    rw [pow_apply_eq_zero_of_closed A S hclosed m x.2 hzS, zero_mul]

private theorem pow_submatrixClass_eq_of_closed_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : Set ι) [Fintype (↥Sᶜ)] [DecidableEq (↥Sᶜ)]
    (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0) (m : ℕ) (x y : ↥Sᶜ) :
    ((submatrixClass A Sᶜ) ^ m) x y = (A ^ m) x.1 y.1 := by
  induction m generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst h; simp
    · have hne : x.1 ≠ y.1 := fun h1 ↦ h (Subtype.ext h1)
      simp [h, hne]
  | succ m ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    have hmap :
        ∑ z : ↥Sᶜ, submatrixClass A Sᶜ x z * ((submatrixClass A Sᶜ) ^ m) z y =
          ∑ z ∈ (Finset.univ : Finset (↥Sᶜ)).map ⟨Subtype.val, Subtype.coe_injective⟩,
            A x.1 z * (A ^ m) z y.1 := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [ih z y, submatrixClass_apply]; rfl
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
    have hzS : z ∈ S := by
      by_contra hzc
      exact hz (Finset.mem_map.mpr ⟨⟨z, hzc⟩, Finset.mem_univ _, rfl⟩)
    rw [pow_apply_eq_zero_of_closed A S hclosed m hzS y.2, mul_zero]

private theorem isCommunicatingClass_image_of_closed_left {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (S : Set ι) [Fintype S] [DecidableEq S]
    (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0)
    {J' : Set S} (hJ' : IsCommunicatingClass (submatrixClass A S) J') :
    IsCommunicatingClass A (Subtype.val '' J') := by
  have hacc : ∀ x y : S, HasAccess (submatrixClass A S) x y ↔ HasAccess A x.1 y.1 := fun x y ↦ by
    simp only [hasAccess_def, pow_submatrixClass_eq_of_closed_left A S hclosed]
  have hcomm : ∀ x y : S, Communicates (submatrixClass A S) x y ↔
      Communicates A x.1 y.1 := fun x y ↦ by
    simp only [communicates_def, hacc]
  refine ⟨hJ'.1.image Subtype.val, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hcomm x y).mp (hJ'.2.1 x hx y hy)
  · rintro _ ⟨x, hx, rfl⟩ k hk hxk
    by_cases hkS : k ∈ S
    · have hkJ' : (⟨k, hkS⟩ : S) ∉ J' := fun hmem ↦ hk ⟨⟨k, hkS⟩, hmem, rfl⟩
      exact hJ'.2.2 x hx ⟨k, hkS⟩ hkJ' ((hcomm x ⟨k, hkS⟩).mpr hxk)
    · obtain ⟨m, _, hm⟩ := hxk.1
      have h0 : (A ^ m) x.1 k = 0 := pow_apply_eq_zero_of_closed A S hclosed m x.2 hkS
      linarith

private theorem isCommunicatingClass_image_of_closed_right {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (S : Set ι) [Fintype (↥Sᶜ)] [DecidableEq (↥Sᶜ)]
    (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0)
    {J' : Set (↥Sᶜ)} (hJ' : IsCommunicatingClass (submatrixClass A Sᶜ) J') :
    IsCommunicatingClass A (Subtype.val '' J') := by
  have hacc : ∀ x y : ↥Sᶜ, HasAccess (submatrixClass A Sᶜ) x y ↔
      HasAccess A x.1 y.1 := fun x y ↦ by
    simp only [hasAccess_def, pow_submatrixClass_eq_of_closed_right A S hclosed]
  have hcomm : ∀ x y : ↥Sᶜ, Communicates (submatrixClass A Sᶜ) x y ↔
      Communicates A x.1 y.1 := fun x y ↦ by
    simp only [communicates_def, hacc]
  refine ⟨hJ'.1.image Subtype.val, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hcomm x y).mp (hJ'.2.1 x hx y hy)
  · rintro _ ⟨x, hx, rfl⟩ k hk hxk
    by_cases hkS : k ∈ S
    · obtain ⟨m, _, hm⟩ := hxk.2
      have h0 : (A ^ m) k x.1 = 0 := pow_apply_eq_zero_of_closed A S hclosed m hkS x.2
      linarith
    · have hkJ' : (⟨k, hkS⟩ : ↥Sᶜ) ∉ J' := fun hmem ↦ hk ⟨⟨k, hkS⟩, hmem, rfl⟩
      exact hJ'.2.2 x hx ⟨k, hkS⟩ hkJ' ((hcomm x ⟨k, hkS⟩).mpr hxk)

private theorem spectrum_submatrixClass_image_eq {ι κ : Type*}
    (A : Matrix ι ι ℝ) (f : κ → ι) (hf : Function.Injective f) (J' : Set κ)
    [Fintype J'] [DecidableEq J'] [Fintype (↥(f '' J'))] [DecidableEq (↥(f '' J'))] :
    spectrum ℂ ((submatrixClass A (f '' J')).map Complex.ofReal) =
      spectrum ℂ ((submatrixClass (A.submatrix f f) J').map Complex.ofReal) := by
  let e : J' ≃ ↥(f '' J') :=
    { toFun := fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      left_inv := fun x ↦ Subtype.ext <| hf <| by
        simpa using (Classical.choose_spec (⟨x.1, x.2, rfl⟩ : f x.1 ∈ f '' J')).2
      right_inv := fun y ↦ Subtype.ext <| (Classical.choose_spec y.2).2 }
  have hmat :
      reindex e.symm e.symm ((submatrixClass A (f '' J')).map Complex.ofReal) =
        (submatrixClass (A.submatrix f f) J').map Complex.ofReal := by
    ext x y
    simp [e]
  have hchar :
      ((submatrixClass A (f '' J')).map Complex.ofReal).charpoly =
        ((submatrixClass (A.submatrix f f) J').map Complex.ofReal).charpoly := by
    rw [← hmat, charpoly_reindex]
  ext μ
  simp only [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar]

/-! ### 2. Frobenius-block reduction for nonzero eigenvalues and basic classes -/

private theorem exists_nontrivial_closed_subset_of_not_isIrreducible
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hnotIrr : ¬ A.IsIrreducible)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hμ0 : μ ≠ 0) :
    ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0 := by
  have hnot : ¬ ∀ i j : ι, HasAccess A i j := by
    rwa [← isIrreducible_iff_forall_hasAccess hA]
  push Not at hnot
  obtain ⟨i₀, j₀, hno⟩ := hnot
  by_cases hrow : ∃ k : ι, 0 < A i₀ k
  · obtain ⟨k, hk⟩ := hrow
    refine ⟨{x : ι | HasAccess A i₀ x}, ⟨k, hasAccess_of_pos hk⟩,
      ⟨j₀, hno⟩, fun a ha b hb ↦ ?_⟩
    by_contra hab
    have hpos : 0 < A a b := lt_of_le_of_ne (hA a b) (Ne.symm hab)
    exact hb (ha.trans hA (hasAccess_of_pos hpos))
  · push Not at hrow
    have hrow0 : ∀ k : ι, A i₀ k = 0 := fun k ↦ le_antisymm (hrow k) (hA i₀ k)
    rcases Nat.lt_or_ge (Fintype.card ι) 2 with hn2 | hn2
    · have h1 : Fintype.card ι = 1 := by
        have hpos : 0 < Fintype.card ι := Fintype.card_pos
        omega
      rw [Fintype.card_eq_one_iff_nonempty_unique] at h1
      obtain ⟨_⟩ := h1
      have hA0 : A = 0 := by
        ext a b
        rw [Unique.eq_default a, Unique.eq_default i₀] at *
        exact hrow0 b
      have hAmap0 : A.map Complex.ofReal = 0 := by
        ext a b
        simp [hA0]
      rw [mem_spectrum_iff_isRoot_charpoly, hAmap0, charpoly_zero] at hμ
      simp only [Polynomial.IsRoot, Polynomial.eval_X, Fintype.card_unique, pow_one] at hμ
      exact (hμ0 hμ).elim
    · have hcomp_ne : ∃ x : ι, x ≠ i₀ := by
        by_contra hall
        push Not at hall
        have hle : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
          (hall a).trans (hall b).symm
        omega
      obtain ⟨x, hx⟩ := hcomp_ne
      refine ⟨{i₀}, ⟨i₀, Set.mem_singleton i₀⟩, ⟨x, hx⟩, fun a ha b _ ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp ha]
      exact hrow0 b

private theorem exists_communicatingClass_mem_spectrum_of_ne_zero_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι],
      Fintype.card ι = n →
      ∀ {A : Matrix ι ι ℝ}, (∀ i j, 0 ≤ A i j) →
      ∀ {μ : ℂ}, μ ∈ spectrum ℂ (A.map Complex.ofReal) → μ ≠ 0 →
      ∃ J : Set ι, IsCommunicatingClass A J ∧
        ∀ [Fintype J], μ ∈ spectrum ℂ ((submatrixClass A J).map Complex.ofReal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ _ hcard A hA μ hμ hμ0
    have hne_ι : Nonempty ι := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      rw [spectrum.mem_iff] at hμ
      apply hμ
      rw [isUnit_iff_isUnit_det, det_isEmpty]
      exact isUnit_one
    by_cases hIrr : A.IsIrreducible
    · refine ⟨Set.univ, ⟨⟨Classical.arbitrary ι, Set.mem_univ _⟩,
        fun i _ j _ ↦ hIrr.communicates i j, fun _ _ _ hk ↦ (hk (Set.mem_univ _)).elim⟩, ?_⟩
      intro _
      let e : ↥(Set.univ : Set ι) ≃ ι := Equiv.Set.univ ι
      have hmat :
          reindex e e ((submatrixClass A Set.univ).map Complex.ofReal) =
            A.map Complex.ofReal := by
        ext i j
        simp [e]
      have hchar :
          ((submatrixClass A Set.univ).map Complex.ofReal).charpoly =
            (A.map Complex.ofReal).charpoly := by
        rw [← hmat, charpoly_reindex]
      rwa [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar,
        ← Polynomial.IsRoot, ← mem_spectrum_iff_isRoot_charpoly]
    · obtain ⟨S, ⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩, hclosed⟩ :=
        exists_nontrivial_closed_subset_of_not_isIrreducible hA hIrr hμ hμ0
      classical
      have hcardS : Fintype.card S < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt ht₀
      have hcardSc : Fintype.card (↥Sᶜ) < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (by simpa using hs₀)
      have hsplit := charpoly_map_ofReal_eq_mul_of_closed A S hclosed
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hsplit,
        Polynomial.eval_mul, mul_eq_zero] at hμ
      rcases hμ with hS | hSc
      · have hμS : μ ∈ spectrum ℂ ((submatrixClass A S).map Complex.ofReal) := by
          rwa [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot]
        obtain ⟨J', hJ', hmemJ'⟩ := ih (Fintype.card S) hcardS rfl
          (fun a b ↦ hA a.1 b.1) hμS hμ0
        refine ⟨Subtype.val '' J', isCommunicatingClass_image_of_closed_left A S hclosed hJ', ?_⟩
        intro _
        rw [spectrum_submatrixClass_image_eq A Subtype.val Subtype.coe_injective J']
        exact hmemJ'
      · have hμSc : μ ∈ spectrum ℂ ((submatrixClass A Sᶜ).map Complex.ofReal) := by
          rwa [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot]
        obtain ⟨J', hJ', hmemJ'⟩ := ih (Fintype.card (↥Sᶜ)) hcardSc rfl
          (fun a b ↦ hA a.1 b.1) hμSc hμ0
        refine ⟨Subtype.val '' J', isCommunicatingClass_image_of_closed_right A S hclosed hJ', ?_⟩
        intro _
        rw [spectrum_submatrixClass_image_eq A Subtype.val Subtype.coe_injective J']
        exact hmemJ'

/-- Every nonzero complex eigenvalue of a finite nonnegative real matrix `A` is an eigenvalue of
the principal submatrix on some communicating class `J` of `A`. -/
theorem exists_communicatingClass_mem_spectrum_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hμ0 : μ ≠ 0) :
    ∃ J : Set ι, IsCommunicatingClass A J ∧
      ∀ [Fintype J], μ ∈ spectrum ℂ ((submatrixClass A J).map Complex.ofReal) :=
  exists_communicatingClass_mem_spectrum_of_ne_zero_aux (Fintype.card ι) rfl hA hμ hμ0

private theorem norm_le_perronRoot_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ perronRoot A := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_trans (le_iSup (fun _ : μ ∈ spectrum ℂ (A.map Complex.ofReal) ↦ (‖μ‖₊ : ℝ≥0∞)) hμ)
      (le_iSup (fun k : ℂ ↦ ⨆ (_ : k ∈ spectrum ℂ (A.map Complex.ofReal)), (‖k‖₊ : ℝ≥0∞)) μ)
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hle
  have hnorm_nn : (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rwa [hnorm_nn, ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)] at hle

private theorem exists_spectrum_norm_eq_perronRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hρ : 0 < perronRoot A) :
    ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), ‖μ‖ = perronRoot A := by
  let Aℂ := A.map Complex.ofReal
  have hchar_ne : Aℂ.charpoly ≠ 0 := (charpoly_monic Aℂ).ne_zero
  have hspec_roots : ∀ μ : ℂ, μ ∈ spectrum ℂ Aℂ ↔ μ ∈ Aℂ.charpoly.roots.toFinset := fun μ ↦ by
    rw [mem_spectrum_iff_isRoot_charpoly, Multiset.mem_toFinset, Polynomial.mem_roots hchar_ne]
  have hne : Aℂ.charpoly.roots.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsp_empty : ∀ μ : ℂ, μ ∉ spectrum ℂ Aℂ := fun μ hμ ↦ by
      have hm := (hspec_roots μ).mp hμ
      simp [hemp] at hm
    have hrad0 : spectralRadius ℂ Aℂ = 0 := by
      rw [spectralRadius_eq_of_unital]
      simp [hsp_empty]
    have hρ0 : perronRoot A = 0 := by
      rw [perronRoot_def, hrad0, ENNReal.toReal_zero]
    linarith
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ :=
    Finset.exists_max_image Aℂ.charpoly.roots.toFinset (fun μ ↦ ‖μ‖) hne
  have hspec₀ : μ₀ ∈ spectrum ℂ Aℂ := (hspec_roots μ₀).mpr hμ₀_mem
  have hle : spectralRadius ℂ Aℂ ≤ (‖μ₀‖₊ : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (hμ₀_max μ ((hspec_roots μ).mp hμ)))
  have hge : (‖μ₀‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ Aℂ := by
    rw [spectralRadius_eq_of_unital]
    exact le_trans (le_iSup (fun _ : μ₀ ∈ spectrum ℂ Aℂ ↦ (‖μ₀‖₊ : ℝ≥0∞)) hspec₀)
      (le_iSup (fun k : ℂ ↦ ⨆ (_ : k ∈ spectrum ℂ Aℂ), (‖k‖₊ : ℝ≥0∞)) μ₀)
  have heq : spectralRadius ℂ Aℂ = (‖μ₀‖₊ : ℝ≥0∞) := le_antisymm hle hge
  refine ⟨μ₀, hspec₀, ?_⟩
  rw [perronRoot_def, heq, ENNReal.coe_toReal]
  rfl

/-- Any finite nonnegative real matrix with strictly positive Perron root admits a basic
communicating class `J` and a peripheral eigenvalue `μ` with `‖μ‖ = perronRoot A` lying in the
spectrum of the principal submatrix `submatrixClass A J`. -/
theorem exists_isBasicClass_mem_spectrum_of_perronRoot_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : 0 < perronRoot A) :
    ∃ J : Set ι, IsBasicClass A J ∧
      ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal),
        ‖μ‖ = perronRoot A ∧
        ∀ [Fintype J], μ ∈ spectrum ℂ ((submatrixClass A J).map Complex.ofReal) := by
  obtain ⟨μ, hμ, hnorm⟩ := exists_spectrum_norm_eq_perronRoot A hρ
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith
  obtain ⟨J, hJ, hmemJ⟩ := exists_communicatingClass_mem_spectrum_of_ne_zero hA hμ hμ0
  refine ⟨J, ⟨hJ, ?_⟩, μ, hμ, hnorm, hmemJ⟩
  intro _
  have hle : perronRoot (submatrixClass A J) ≤ perronRoot A := perronRoot_submatrixClass_le hA J
  have hge : perronRoot A ≤ perronRoot (submatrixClass A J) := by
    rw [← hnorm]
    exact norm_le_perronRoot_of_mem_spectrum (submatrixClass A J) hmemJ
  exact le_antisymm hle hge

/-! ### 3. Peripheral eigenvalues as roots of unity -/

private theorem tendsto_finset_sum_seq {α : Type*} (s : Finset α) {f : α → ℕ → ℂ} {L : α → ℂ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (L a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- By cyclic Perron–Frobenius theory (`Matrix.tendsto_pow_cyclic_of_isIrreducible`), every
unit-modulus eigenvalue of an irreducible nonnegative matrix with Perron root `1` is a root of
unity (with exponent `Matrix.matrixPeriod D`). -/
theorem is_root_of_unity_of_isIrreducible_perronRoot_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.IsIrreducible) (hρ : perronRoot D = 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (D.map Complex.ofReal)) (hnorm : ‖μ‖ = 1) :
    ∃ N : ℕ, 1 ≤ N ∧ μ ^ N = 1 := by
  -- Step 1: Extract a complex eigenvector `w` for `μ` and positive left/right Perron vectors.
  obtain ⟨w, hw0, hDw⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hw0 (funext fun x ↦ IsEmpty.elim hemp x)
  obtain ⟨r, u, v, hr, hu, hv, hDu, hvD, hvu⟩ := exists_left_right_perron_eigenvectors hD
  have hr1 : r = 1 := by
    have := perronRoot_eq_of_isIrreducible_mulVec hD hr.le hu hDu
    linarith
  rw [hr1] at hDu hvD
  -- Step 2: Apply cyclic Perron–Frobenius convergence along steps of size `ϱ = matrixPeriod D`.
  set ϱ := matrixPeriod D
  have hϱ_pos : 1 ≤ ϱ := one_le_matrixPeriod_of_isIrreducible hD
  have hentry : ∀ i j : ι, ∃ L : ℝ,
      Tendsto (fun q : ℕ ↦ (D ^ (q * ϱ)) i j) atTop (𝓝 L) := by
    intro i j
    by_cases hpos : ∃ q₀ : ℕ, 0 < (D ^ (q₀ * ϱ + 0)) i j
    · refine ⟨(ϱ : ℝ) * u i * v j, ?_⟩
      have ht := tendsto_pow_cyclic_of_isIrreducible hD one_pos hu hv hDu hvD hvu i j 0 hpos
      simpa using ht
    · have hnot : ¬ ((0 : ℤ) ≡ (firstPassageTime D i j : ℤ) [ZMOD (ϱ : ℤ)]) := by
        intro hmod
        exact hpos ((exists_pow_cyclic_pos_iff_modEq hD i j 0).mpr hmod)
      refine ⟨0, ?_⟩
      have h0 : ∀ q : ℕ, (D ^ (q * ϱ)) i j = 0 := fun q ↦ by
        simpa using pow_cyclic_eq_zero_of_not_modEq hD i j 0 hnot q
      simp_rw [h0]
      exact tendsto_const_nhds
  choose L hL using hentry
  -- Step 3: Pass to the limit on a nonzero coordinate `w i₀ ≠ 0` to deduce `μ ^ ϱ = 1`.
  have hpow_eig : ∀ k : ℕ, ((D ^ k).map Complex.ofReal) *ᵥ w = (μ ^ k) • w := by
    intro k
    rw [← map_ofReal_pow]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hDw, smul_smul, ← pow_succ]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
  have hsum_lim :
      Tendsto (fun q : ℕ ↦ ∑ j : ι, ((D ^ (q * ϱ)) i₀ j : ℂ) * w j) atTop
        (𝓝 (∑ j : ι, (L i₀ j : ℂ) * w j)) := by
    refine tendsto_finset_sum_seq Finset.univ fun j _ ↦ ?_
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hL i₀ j)).mul_const (w j))
  have hcoord : ∀ q : ℕ,
      ∑ j : ι, ((D ^ (q * ϱ)) i₀ j : ℂ) * w j = (μ ^ ϱ) ^ q * w i₀ := fun q ↦ by
    have hq := congrFun (hpow_eig (q * ϱ)) i₀
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at hq
    rw [hq, ← pow_mul, mul_comm ϱ q]
  simp_rw [hcoord] at hsum_lim
  have hpow_lim :
      Tendsto (fun q : ℕ ↦ (μ ^ ϱ) ^ q) atTop
        (𝓝 ((∑ j : ι, (L i₀ j : ℂ) * w j) * (w i₀)⁻¹)) := by
    have hmul := hsum_lim.mul_const (w i₀)⁻¹
    simpa [mul_assoc, mul_inv_cancel₀ hi₀, mul_one] using hmul
  set ζ : ℂ := μ ^ ϱ
  set l : ℂ := (∑ j : ι, (L i₀ j : ℂ) * w j) * (w i₀)⁻¹
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ, norm_pow, hnorm, one_pow]
  have hl_norm : ‖l‖ = 1 := by
    have h1 : Tendsto (fun q : ℕ ↦ ‖ζ ^ q‖) atTop (𝓝 ‖l‖) := hpow_lim.norm
    have h2 : (fun q : ℕ ↦ ‖ζ ^ q‖) = fun _ ↦ (1 : ℝ) := funext fun q ↦ by
      rw [norm_pow, hζ_norm, one_pow]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hl_ne : l ≠ 0 := by
    intro hl0
    rw [hl0, norm_zero] at hl_norm
    norm_num at hl_norm
  have hshift1 : Tendsto (fun q : ℕ ↦ ζ ^ (q + 1)) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat 1).mpr hpow_lim
  have hshift2 : Tendsto (fun q : ℕ ↦ ζ ^ (q + 1)) atTop (𝓝 (ζ * l)) := by
    simpa [pow_succ'] using hpow_lim.const_mul ζ
  have hmul_eq : ζ * l = l := tendsto_nhds_unique hshift2 hshift1
  exact ⟨ϱ, hϱ_pos, (mul_eq_right₀ hl_ne).mp hmul_eq⟩

/-- Every unit-modulus eigenvalue of an arbitrary finite nonnegative real matrix with Perron root
`1` is a root of unity. -/
theorem is_root_of_unity_of_nonneg_perronRoot_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : perronRoot A = 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hnorm : ‖μ‖ = 1) :
    ∃ N : ℕ, 1 ≤ N ∧ μ ^ N = 1 := by
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨J, hJ, hmemJ⟩ := exists_communicatingClass_mem_spectrum_of_ne_zero hA hμ hμ0
  classical
  have hDJ : (submatrixClass A J).IsIrreducible := isIrreducible_submatrixClass hA hJ
  have hρJ : perronRoot (submatrixClass A J) = 1 := by
    have hle : perronRoot (submatrixClass A J) ≤ 1 :=
      (perronRoot_submatrixClass_le hA J).trans_eq hρ
    have hge : 1 ≤ perronRoot (submatrixClass A J) := by
      rw [← hnorm]
      exact norm_le_perronRoot_of_mem_spectrum (submatrixClass A J) hmemJ
    exact le_antisymm hle hge
  exact is_root_of_unity_of_isIrreducible_perronRoot_one hDJ hρJ hmemJ hnorm

private theorem map_ofReal_smul {ι : Type*} (c : ℝ) (A : Matrix ι ι ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • (A.map Complex.ofReal) := by
  ext i j
  simp [Complex.ofReal_mul]

private theorem smul_mem_spectrum_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Matrix ι ι ℝ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    (c : ℂ) * μ ∈ spectrum ℂ ((c • A).map Complex.ofReal) := by
  obtain ⟨v, hv0, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, ?_⟩
  rw [map_ofReal_smul, smul_mulVec, hAv, smul_smul]

private theorem perronRoot_smul_of_pos {ι : Type*} [Fintype ι]
    {c : ℝ} (hc : 0 < c) (A : Matrix ι ι ℝ) (hρ : 0 < perronRoot A) :
    perronRoot (c • A) = c * perronRoot A := by
  classical
  obtain ⟨μ₀, hμ₀, hnorm₀⟩ := exists_spectrum_norm_eq_perronRoot A hρ
  have hge : c * perronRoot A ≤ perronRoot (c • A) := by
    have hle := norm_le_perronRoot_of_mem_spectrum (c • A) (smul_mem_spectrum_map_ofReal c A hμ₀)
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hnorm₀] at hle
  have hρc : 0 < perronRoot (c • A) := by
    linarith [mul_pos hc hρ]
  obtain ⟨ν, hν, hnormν⟩ := exists_spectrum_norm_eq_perronRoot (c • A) hρc
  have hle : perronRoot (c • A) ≤ c * perronRoot A := by
    have hν' : ((c⁻¹ : ℝ) : ℂ) * ν ∈ spectrum ℂ (A.map Complex.ofReal) := by
      have h1 := smul_mem_spectrum_map_ofReal c⁻¹ (c • A) hν
      rwa [inv_smul_smul₀ hc.ne'] at h1
    have hbound := norm_le_perronRoot_of_mem_spectrum A hν'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), hnormν] at hbound
    exact (inv_mul_le_iff₀ hc).mp hbound
  exact le_antisymm hle hge

/-- Every peripheral complex eigenvalue `μ` (`‖μ‖ = perronRoot A`) of a finite nonnegative real
matrix `A` with strictly positive Perron root satisfies `(μ / perronRoot A) ^ N = 1` for some
`N ≥ 1`. -/
theorem is_root_of_unity_div_perronRoot_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : 0 < perronRoot A)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hnorm : ‖μ‖ = perronRoot A) :
    ∃ N : ℕ, 1 ≤ N ∧ (μ / (perronRoot A : ℂ)) ^ N = 1 := by
  set ρ : ℝ := perronRoot A
  set B : Matrix ι ι ℝ := ρ⁻¹ • A
  have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ mul_nonneg (inv_nonneg.mpr hρ.le) (hA i j)
  have hρB : perronRoot B = 1 := by
    rw [perronRoot_smul_of_pos (inv_pos.mpr hρ) A hρ, inv_mul_cancel₀ hρ.ne']
  have hμB : μ / (ρ : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) := by
    rw [div_eq_inv_mul]
    simpa [B] using smul_mem_spectrum_map_ofReal ρ⁻¹ A hμ
  have hnormB : ‖μ / (ρ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, hnorm, div_self hρ.ne']
  exact is_root_of_unity_of_nonneg_perronRoot_one hB hρB hμB hnormB

/-! ### 4. Concrete non-vacuity and sharpness witness -/

/-- Concrete `2 × 2` sharpness witness: `Matrix.diagonal ![(1 : ℝ), 1 / 2]` is entrywise
nonnegative with Perron root `1` and complex eigenvalue `1 / 2` in the interior of the unit disk,
no positive integer power of which equals `1`. -/
theorem exists_nonneg_perronRoot_one_interior_eigenvalue :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ perronRoot A = 1 ∧
        (1 / 2 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
        ∀ N : ℕ, 1 ≤ N → ((1 / 2 : ℂ)) ^ N ≠ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 1 / 2]
  have hnn : ∀ i j, 0 ≤ A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hspec1 : (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have h := congrFun h0 0
      simp at h
    · ext i
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hρ : perronRoot A = 1 := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hrow : ∀ i : Fin 2, ∑ j : Fin 2, (A ^ 1) i j < 1 + ε := by
        rw [Fin.forall_fin_two]
        refine ⟨?_, ?_⟩
        · have h0 : ∑ j : Fin 2, (A ^ 1) 0 j = 1 := by simp [A, Fin.sum_univ_two]
          linarith
        · have h1 : ∑ j : Fin 2, (A ^ 1) 1 j = 1 / 2 := by simp [A, Fin.sum_univ_two]
          linarith
      have hlt := perronRoot_lt_of_pow_rowSum_lt hnn one_pos hrow
      simpa using hlt.le
    · have hle := norm_le_perronRoot_of_mem_spectrum A hspec1
      simpa using hle
  have hspec_half : (1 / 2 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![0, 1], ?_, ?_⟩
    · intro h0
      have h := congrFun h0 1
      simp at h
    · ext i
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hnot_root : ∀ N : ℕ, 1 ≤ N → ((1 / 2 : ℂ)) ^ N ≠ 1 := by
    intro N hN hpow
    have hnorm : ‖((1 / 2 : ℂ)) ^ N‖ = 1 := by
      rw [hpow, norm_one]
    rw [norm_pow] at hnorm
    have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf_norm] at hnorm
    have hle : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    linarith
  exact ⟨A, hnn, hρ, hspec_half, hnot_root⟩

end Matrix
