/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RootBound
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard's Determinant Bound and Integer Cramer Basis Constructions

This module establishes Hadamard's determinant inequality for real and integer square matrices on
arbitrary finite index types, Leibniz factorial bounds for Cramer's rule numerators, and two
canonical integer linear-algebraic constructions via Cramer's rule under standard Lean axioms:

1. Constructing a bounded integer basis for the orthogonal complement of a subspace of `ℝ^n`
   spanned by bounded integer vectors, with infinity norm at most `t ^ (t / 2) * M ^ t`.
2. Scaling any bounded integer vector in the real column span of a bounded integer matrix by a
   fixed positive subdeterminant `D` so that it becomes an explicit bounded integer combination of
   the columns.

## Main results

* `PaperLib.Matrix.det_sq_le_prod_row_sq`: Hadamard's squared determinant inequality
  `A.det ^ 2 ≤ ∏ i, ∑ j, A i j ^ 2` for real square matrices.
* `PaperLib.Matrix.abs_det_le_card_rpow_half_mul_pow`,
  `PaperLib.Matrix.int_abs_det_le_card_rpow_half_mul_pow`: entrywise Hadamard bound
  `|A.det| ≤ |ι| ^ (|ι| / 2) * M ^ |ι|` for real and integer matrices with entries bounded by `M`.
* `PaperLib.Matrix.abs_det_le_factorial_mul_pow`,
  `PaperLib.Matrix.abs_cramer_le_factorial_mul`: Leibniz factorial bounds on integer determinants
  and Cramer's rule coordinates.
* `PaperLib.Matrix.exists_orthog_int_basis_of_bounded`: bounded integer basis of the orthogonal
  complement of `t` linearly independent integer vectors in `ℤ^n`.
* `PaperLib.Matrix.exists_int_cramer_of_mem_colSpan`: uniform positive subdeterminant multiplier
  realizing real column-span membership via bounded integer coefficients.

## References

* [J. Hadamard, *Résolution d'une question relative aux déterminants*][hadamard1893] (1893),
  Bull. Sci. Math. (2) **17**, 240–246.
* [R. A. Horn and C. R. Johnson, *Matrix Analysis*][horn2013] (2013), 2nd ed., Cambridge
  University Press, Section 0.8.4 & Theorem 7.8.1, ISBN 978-0-521-54823-6.

## Tags

Hadamard determinant inequality, Cramer's rule, integer lattice basis, orthogonal complement
-/

public section

open scoped _root_.Matrix

namespace PaperLib.Matrix

open Finset

/-! ### 1. Hadamard's Determinant Inequality for Real and Integer Matrices -/

/-- Hadamard's squared determinant inequality for a real square matrix indexed by any finite type:
`A.det ^ 2` is at most the product of the squared Euclidean row norms of `A`. -/
theorem det_sq_le_prod_row_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A.det ^ 2 ≤ ∏ i : ι, ∑ j : ι, A i j ^ 2 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix (A.reindex e e)
  have hB : ‖B.det‖ ^ 2 ≤ ∏ i, ∑ j, ‖B i j‖ ^ 2 := _root_.Matrix.hadamard_det_sq_le B
  have hdet : ‖B.det‖ ^ 2 = A.det ^ 2 := by
    rw [← RingHom.map_det]
    simp only [Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have habs : |(A.reindex e e).det| = |A.det| := _root_.Matrix.abs_det_reindex e e A
    rw [← sq_abs ((A.reindex e e).det), ← sq_abs A.det, habs]
  have hprod : (∏ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι), ‖B i j‖ ^ 2) =
      ∏ i : ι, ∑ j : ι, A i j ^ 2 := by
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [B, RingHom.mapMatrix_apply, _root_.Matrix.map_apply, _root_.Matrix.reindex_apply,
      _root_.Matrix.submatrix_apply, Equiv.symm_apply_apply, Complex.ofRealHom_eq_coe,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith

/-- Entrywise Hadamard determinant bound for a real square matrix `A` whose entries satisfy
`|A i j| ≤ M`: `|A.det| ≤ |ι| ^ (|ι| / 2) * M ^ |ι|`. -/
theorem abs_det_le_card_rpow_half_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {M : ℝ} (hM0 : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ (Fintype.card ι : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * M ^ Fintype.card ι := by
  set t := Fintype.card ι
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp ht0
    simp [ht0]
  · have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
    have hrow : ∀ i : ι, ∑ j : ι, A i j ^ 2 ≤ (t : ℝ) * M ^ 2 := fun i ↦ by
      calc ∑ j : ι, A i j ^ 2
          ≤ ∑ _j : ι, M ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs (A i j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
        _ = (t : ℝ) * M ^ 2 := by simp [t]
    have hsq : A.det ^ 2 ≤ ((t : ℝ) * M ^ 2) ^ t := by
      calc A.det ^ 2
          ≤ ∏ i : ι, ∑ j : ι, A i j ^ 2 := det_sq_le_prod_row_sq A
        _ ≤ ∏ _i : ι, ((t : ℝ) * M ^ 2) :=
            Finset.prod_le_prod₀
              (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) fun i _ ↦ hrow i
        _ = ((t : ℝ) * M ^ 2) ^ t := by simp [t]
    have hrhs_nonneg : 0 ≤ (t : ℝ) ^ ((t : ℝ) / 2) * M ^ t := by positivity
    have hrhs_sq : ((t : ℝ) ^ ((t : ℝ) / 2) * M ^ t) ^ 2 = ((t : ℝ) * M ^ 2) ^ t := by
      rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ ((t : ℝ) / 2)) 2,
        ← Real.rpow_mul htR.le]
      have hmul2 : ((t : ℝ) / 2) * ((2 : ℕ) : ℝ) = (t : ℝ) := by push_cast; ring
      rw [hmul2, Real.rpow_natCast, ← pow_mul, mul_comm t 2, pow_mul, mul_pow]
    have habs_sq : |A.det| ^ 2 ≤ ((t : ℝ) ^ ((t : ℝ) / 2) * M ^ t) ^ 2 := by
      rw [sq_abs, hrhs_sq]
      exact hsq
    nlinarith [abs_nonneg A.det]

/-- Entrywise Hadamard determinant bound for an integer square matrix `A` whose entries satisfy
`|A i j| ≤ M`: `|(A.det : ℝ)| ≤ |ι| ^ (|ι| / 2) * M ^ |ι|`. -/
theorem int_abs_det_le_card_rpow_half_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {M : ℤ} (hM0 : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) :
    |(A.det : ℝ)| ≤ (Fintype.card ι : ℝ) ^ ((Fintype.card ι : ℝ) / 2) *
      (M : ℝ) ^ Fintype.card ι := by
  let AR : Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix A
  have hdet : (A.det : ℝ) = AR.det := by
    simpa [AR] using RingHom.map_det (Int.castRingHom ℝ) A
  rw [hdet]
  refine abs_det_le_card_rpow_half_mul_pow AR (by exact_mod_cast hM0) fun i j ↦ ?_
  simpa only [AR, RingHom.mapMatrix_apply, _root_.Matrix.map_apply, Int.coe_castRingHom,
    ← Int.cast_abs, Int.cast_le] using hA i j

/-! ### 2. Leibniz Factorial Determinant and Cramer Numerator Bounds -/

/-- Leibniz factorial determinant bound for an integer square matrix `A` with `|A i j| ≤ M`:
`|A.det| ≤ |ι|! * M ^ |ι|`. -/
theorem abs_det_le_factorial_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {M : ℤ} (hA : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ ((Fintype.card ι).factorial : ℤ) * M ^ Fintype.card ι := by
  rw [_root_.Matrix.det_apply']
  calc |∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm ι, |Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, M ^ Fintype.card ι := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : |Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i| = ∏ i : ι, |A (σ i) i| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
            simp [Units.smul_def, hs, Finset.abs_prod]
        rw [hsign]
        calc ∏ i : ι, |A (σ i) i|
            ≤ ∏ _i : ι, M :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hA (σ i) i
          _ = M ^ Fintype.card ι := by simp
    _ = ((Fintype.card ι).factorial : ℤ) * M ^ Fintype.card ι := by
        simp [Fintype.card_perm]

/-- Leibniz factorial bound on the `k`-th Cramer numerator `A.cramer b k` for an integer square
matrix `A` with `|A i j| ≤ M` and vector `b` with `|b i| ≤ B` (`0 ≤ B`). -/
theorem abs_cramer_le_factorial_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (b : ι → ℤ) {M B : ℤ} (hB0 : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ M) (hb : ∀ i, |b i| ≤ B) (k : ι) :
    |A.cramer b k| ≤ ((Fintype.card ι).factorial : ℤ) * B * M ^ (Fintype.card ι - 1) := by
  rw [_root_.Matrix.cramer_apply, _root_.Matrix.det_apply']
  calc |∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ j : ι, (A.updateCol k b) (σ j) j|
      ≤ ∑ σ : Equiv.Perm ι, |Equiv.Perm.sign σ • ∏ j : ι, (A.updateCol k b) (σ j) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, (B * M ^ (Fintype.card ι - 1)) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : |Equiv.Perm.sign σ • ∏ j : ι, (A.updateCol k b) (σ j) j| =
            ∏ j : ι, |(A.updateCol k b) (σ j) j| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
            simp [Units.smul_def, hs, Finset.abs_prod]
        rw [hsign, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          _root_.Matrix.updateCol_self]
        have herase : ∏ j ∈ Finset.univ.erase k, |(A.updateCol k b) (σ j) j| ≤
            M ^ (Fintype.card ι - 1) := by
          calc ∏ j ∈ Finset.univ.erase k, |(A.updateCol k b) (σ j) j|
              ≤ ∏ _j ∈ Finset.univ.erase k, M := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
                rw [_root_.Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
                exact hA (σ j) j
            _ = M ^ (Fintype.card ι - 1) := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]
        exact mul_le_mul (hb (σ k)) herase (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hB0
    _ = ((Fintype.card ι).factorial : ℤ) * B * M ^ (Fintype.card ι - 1) := by
        simp [Fintype.card_perm, mul_assoc]

/-! ### 3. Extraction of Nonsingular Principal Submatrices from Linearly Independent Rows -/

private lemma exists_nonsingular_col_finset_of_row_linearIndependent {t n : ℕ}
    (B : Matrix (Fin t) (Fin n) ℝ) (hli : LinearIndependent ℝ B) :
    ∃ (C : Finset (Fin n)) (hC : C.card = t),
      (B.submatrix id (fun r : Fin t ↦ (C.orderIsoOfFin hC r : Fin n))).det ≠ 0 := by
  classical
  have hrank_tr : Bᵀ.rank = t := by
    have hcol : Set.range Bᵀ.col = Set.range B := rfl
    rw [_root_.Matrix.rank_eq_finrank_span_cols, hcol,
      finrank_span_eq_card hli, Fintype.card_fin]
  have hrank : B.rank = t := by rw [← _root_.Matrix.rank_transpose, hrank_tr]
  rw [_root_.Matrix.rank_eq_finrank_span_cols] at hrank
  have hcolB : Set.range B.col = Set.range (fun c : Fin n ↦ Bᵀ c) := rfl
  rw [hcolB] at hrank
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ :=
    exists_linearIndependent ℝ (Set.range fun c : Fin n ↦ Bᵀ c)
  have hS_fin : S.Finite := (Set.finite_range fun c : Fin n ↦ Bᵀ c).subset hS_sub
  let _ : Fintype S := hS_fin.fintype
  have hS_card : Fintype.card S = t := by
    have hfin := finrank_span_eq_card hS_li
    rw [Subtype.range_coe, hS_span, hrank] at hfin
    exact hfin.symm
  choose colIdx hcolIdx using fun s : S ↦ hS_sub s.2
  have hcol_inj : Function.Injective colIdx := fun s₁ s₂ hEq ↦
    Subtype.ext (by rw [← hcolIdx s₁, ← hcolIdx s₂, hEq])
  let C : Finset (Fin n) := Finset.univ.image colIdx
  have hC : C.card = t := by
    rw [Finset.card_image_of_injective _ hcol_inj, Finset.card_univ, hS_card]
  refine ⟨C, hC, ?_⟩
  let eC : Fin t ≃ C := (C.orderIsoOfFin hC).toEquiv
  let eS : C ≃ S := (Equiv.ofBijective (fun s : S ↦ ⟨colIdx s, Finset.mem_image_of_mem _
    (Finset.mem_univ s)⟩) ⟨fun s₁ s₂ h ↦ hcol_inj (congrArg Subtype.val h), fun c ↦ by
      obtain ⟨s, -, hs⟩ := Finset.mem_image.mp c.2
      exact ⟨s, Subtype.ext hs⟩⟩).symm
  have hcols_li : LinearIndependent ℝ (fun r : Fin t ↦ Bᵀ (eC r).1) := by
    have h1 : LinearIndependent ℝ (fun s : S ↦ (s : Fin t → ℝ)) := hS_li
    have h2 : (fun r : Fin t ↦ Bᵀ (eC r).1) = (fun s : S ↦ (s : Fin t → ℝ)) ∘ (eC.trans eS) := by
      funext r
      dsimp only [Function.comp_apply, Equiv.trans_apply]
      have hval : colIdx (eS (eC r)) = (eC r).1 :=
        congrArg Subtype.val ((eS.symm_apply_apply (eC r)))
      rw [← hcolIdx (eS (eC r)), hval]
    rw [h2]
    exact h1.comp (eC.trans eS) (eC.trans eS).injective
  intro hdet
  obtain ⟨c, hc_ne, hc0⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsum0 : ∑ r : Fin t, c r • Bᵀ (eC r).1 = 0 := by
    ext i
    have hi := congrFun hc0 i
    simpa [_root_.Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm, eC] using hi
  exact hc_ne (Fintype.linearIndependent_iff.mp hcols_li c hsum0 |> fun h ↦ funext h)

/-! ### 4. Bounded Integer Basis for the Orthogonal Complement -/

/-- Given `t` integer vectors `v : Fin t → Fin n → ℤ` with `|v i j| ≤ M` (`1 ≤ M`) whose real casts
are linearly independent over `ℝ`, there exist `n - t` integer vectors `u : Fin (n - t) → Fin n → ℤ`
forming a basis of the orthogonal complement of `span_ℝ {v_0, …, v_{t-1}}` with entrywise bound
`|u k j| ≤ t ^ (t / 2) * M ^ t`, and together with `v` forming a basis of `ℝ^n`. -/
theorem exists_orthog_int_basis_of_bounded {t n : ℕ} (v : Fin t → Fin n → ℤ) {M : ℤ}
    (hM1 : 1 ≤ M)
    (hv_bound : ∀ i j, |v i j| ≤ M)
    (hv_li : LinearIndependent ℝ (fun i : Fin t ↦ fun j : Fin n ↦ (v i j : ℝ))) :
    t ≤ n ∧ ∃ u : Fin (n - t) → Fin n → ℤ,
      (∀ i : Fin t, ∀ k : Fin (n - t), v i ⬝ᵥ u k = 0) ∧
      LinearIndependent ℝ (fun k : Fin (n - t) ↦ fun j : Fin n ↦ (u k j : ℝ)) ∧
      Submodule.span ℝ (Set.range fun k : Fin (n - t) ↦ fun j : Fin n ↦ (u k j : ℝ)) =
        {x : Fin n → ℝ | ∀ i : Fin t, (fun j ↦ (v i j : ℝ)) ⬝ᵥ x = 0} ∧
      LinearIndependent ℝ (Sum.elim (fun i : Fin t ↦ fun j : Fin n ↦ (v i j : ℝ))
        (fun k : Fin (n - t) ↦ fun j : Fin n ↦ (u k j : ℝ))) ∧
      Submodule.span ℝ (Set.range (Sum.elim (fun i : Fin t ↦ fun j : Fin n ↦ (v i j : ℝ))
        (fun k : Fin (n - t) ↦ fun j : Fin n ↦ (u k j : ℝ)))) = ⊤ ∧
      (∀ k j, |(u k j : ℝ)| ≤ (t : ℝ) ^ ((t : ℝ) / 2) * (M : ℝ) ^ t) := by
  classical
  have hM0 : 0 ≤ M := by omega
  let B : Matrix (Fin t) (Fin n) ℤ := _root_.Matrix.of v
  let BR : Matrix (Fin t) (Fin n) ℝ := B.map (Int.cast : ℤ → ℝ)
  obtain ⟨C, hC, hBR_det⟩ := exists_nonsingular_col_finset_of_row_linearIndependent BR hv_li
  have htn : t ≤ n := by
    have hle := C.card_le_univ
    simpa [hC] using hle
  refine ⟨htn, ?_⟩
  let eC : Fin t ≃ C := (C.orderIsoOfFin hC).toEquiv
  have hCc_card : Fintype.card {j : Fin n // j ∉ C} = n - t := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hC]
  let eCc : Fin (n - t) ≃ {j : Fin n // j ∉ C} :=
    (finCongr hCc_card).symm.trans (Fintype.equivFin {j : Fin n // j ∉ C}).symm
  let B' : Matrix (Fin t) (Fin t) ℤ := B.submatrix id (fun r ↦ (eC r).1)
  have hB'_det_cast : ((B'.det : ℤ) : ℝ) =
      (BR.submatrix id (fun r ↦ (C.orderIsoOfFin hC r : Fin n))).det := by
    have hsub : (Int.castRingHom ℝ).mapMatrix B' =
        BR.submatrix id (fun r ↦ (C.orderIsoOfFin hC r : Fin n)) := by
      ext i r; rfl
    exact (RingHom.map_det (Int.castRingHom ℝ) B').trans (congrArg _root_.Matrix.det hsub)
  have hB'_det_ne : B'.det ≠ 0 := fun h0 ↦ hBR_det (by rw [← hB'_det_cast, h0, Int.cast_zero])
  let u : Fin (n - t) → Fin n → ℤ := fun k j ↦
    if hjC : j ∈ C then
      B'.cramer (fun i ↦ B i (eCc k).1) (eC.symm ⟨j, hjC⟩)
    else if j = (eCc k).1 then
      -B'.det
    else
      0
  have horth_int : ∀ i : Fin t, ∀ k : Fin (n - t), v i ⬝ᵥ u k = 0 := by
    intro i k
    have hsplit : (∑ j : Fin n, v i j * u k j) =
        (∑ j ∈ C, v i j * u k j) + ∑ j ∈ Cᶜ, v i j * u k j := by
      rw [← Finset.sum_add_sum_compl C]
    change ∑ j : Fin n, v i j * u k j = 0
    rw [hsplit]
    have hsumC : ∑ j ∈ C, v i j * u k j = B'.det * B i (eCc k).1 := by
      have h1 : ∑ j ∈ C, v i j * u k j = ∑ c : C, v i c.1 * u k c.1 :=
        (Finset.sum_coe_sort C (fun j ↦ v i j * u k j)).symm
      rw [h1, ← Equiv.sum_comp eC]
      have h2 : (∑ r : Fin t, v i (eC r).1 * u k (eC r).1) =
          (B' *ᵥ B'.cramer (fun i' ↦ B i' (eCc k).1)) i := by
        simp only [_root_.Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hsymm : eC.symm ⟨(eC r).1, (eC r).2⟩ = r := by
          rw [Subtype.eta, Equiv.symm_apply_apply]
        simp only [u, (eC r).2, ↓reduceDIte, hsymm, B', _root_.Matrix.submatrix_apply, id_eq,
          B, _root_.Matrix.of_apply]
      rw [h2, _root_.Matrix.mulVec_cramer, Pi.smul_apply, smul_eq_mul]
    have hsumCc : ∑ j ∈ Cᶜ, v i j * u k j = -(B'.det * B i (eCc k).1) := by
      have hmem : (eCc k).1 ∈ Cᶜ := Finset.mem_compl.mpr (eCc k).2
      rw [← Finset.add_sum_erase Cᶜ _ hmem]
      have hzero : ∑ j ∈ Cᶜ.erase (eCc k).1, v i j * u k j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_notC : j ∉ C := Finset.mem_compl.mp (Finset.mem_of_mem_erase hj)
        have hj_ne : j ≠ (eCc k).1 := Finset.ne_of_mem_erase hj
        simp [u, hj_notC, hj_ne]
      rw [hzero, add_zero]
      simp [u, (eCc k).2, B, mul_comm]
    omega
  have huR_li : LinearIndependent ℝ (fun k : Fin (n - t) ↦ fun j : Fin n ↦ (u k j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hk := congrFun hc (eCc k).1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hk
    have hrest : ∑ k' ∈ Finset.univ.erase k, c k' * (u k' (eCc k).1 : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k' hk' ↦ ?_
      have hne : (eCc k).1 ≠ (eCc k').1 := fun hEq ↦
        (Finset.ne_of_mem_erase hk').symm (eCc.injective (Subtype.ext hEq))
      simp [u, (eCc k).2, hne]
    rw [hrest, add_zero] at hk
    have huk : (u k (eCc k).1 : ℝ) = -(B'.det : ℝ) := by simp [u, (eCc k).2]
    rw [huk] at hk
    have hdetR_ne : (B'.det : ℝ) ≠ 0 := by exact_mod_cast hB'_det_ne
    exact (mul_eq_zero.mp hk).resolve_right (neg_ne_zero.mpr hdetR_ne)
  have hjoint_li : LinearIndependent ℝ (Sum.elim (fun i : Fin t ↦ fun j : Fin n ↦ (v i j : ℝ))
      (fun k : Fin (n - t) ↦ fun j : Fin n ↦ (u k j : ℝ))) := by
    let vR : Fin t → Fin n → ℝ := fun i j ↦ (v i j : ℝ)
    let uR : Fin (n - t) → Fin n → ℝ := fun k j ↦ (u k j : ℝ)
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [Sum.elim_inl, Sum.elim_inr] at hc
    let wv : Fin n → ℝ := ∑ i : Fin t, c (Sum.inl i) • vR i
    let wu : Fin n → ℝ := ∑ k : Fin (n - t), c (Sum.inr k) • uR k
    have hsum_zero : wv + wu = 0 := hc
    have horth_vu : ∀ i k, vR i ⬝ᵥ uR k = 0 := fun i k ↦ by
      change ∑ j : Fin n, (v i j : ℝ) * (u k j : ℝ) = 0
      exact_mod_cast horth_int i k
    have hdot_wv_wu : wv ⬝ᵥ wu = 0 := by
      simp only [wv, wu, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
        horth_vu, smul_zero, Finset.sum_const_zero]
    have hdot_self : wv ⬝ᵥ wv = 0 := by
      have h0 : wv ⬝ᵥ (wv + wu) = 0 := by rw [hsum_zero, dotProduct_zero]
      rw [dotProduct_add, hdot_wv_wu, add_zero] at h0
      exact h0
    have hwv_zero : wv = 0 := by
      ext j
      have hsq : ∑ j' : Fin n, (wv j') ^ 2 = 0 := by simpa [dotProduct, sq] using hdot_self
      have hj2 : (wv j) ^ 2 = 0 :=
        le_antisymm ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
          hsq.le) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hj2
    have hwu_zero : wu = 0 := by simpa [hwv_zero] using hsum_zero
    intro s
    cases s with
    | inl i =>
      exact Fintype.linearIndependent_iff.mp hv_li (fun i' ↦ c (Sum.inl i')) hwv_zero i
    | inr k =>
      exact Fintype.linearIndependent_iff.mp huR_li (fun k' ↦ c (Sum.inr k')) hwu_zero k
  refine ⟨u, horth_int, huR_li, ?_, hjoint_li, ?_, ?_⟩
  · let vR : Fin t → Fin n → ℝ := fun i j ↦ (v i j : ℝ)
    let uR : Fin (n - t) → Fin n → ℝ := fun k j ↦ (u k j : ℝ)
    let W_orth : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {x : Fin n → ℝ | ∀ i : Fin t, vR i ⬝ᵥ x = 0}
        add_mem' := fun {x y} hx hy i ↦ by rw [dotProduct_add, hx i, hy i, add_zero]
        zero_mem' := fun i ↦ dotProduct_zero (vR i)
        smul_mem' := fun r {x} hx i ↦ by rw [dotProduct_smul, hx i, smul_zero] }
    change (Submodule.span ℝ (Set.range uR) : Set (Fin n → ℝ)) = ↑W_orth
    have hsub : Submodule.span ℝ (Set.range uR) ≤ W_orth := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩ i
      change ∑ j : Fin n, (v i j : ℝ) * (u k j : ℝ) = 0
      exact_mod_cast horth_int i k
    have hW_eq_ker : W_orth = LinearMap.ker BR.mulVecLin := by
      ext x
      simp [W_orth, LinearMap.mem_ker, funext_iff, _root_.Matrix.mulVec, BR, B, vR]
    have hfin_ker : Module.finrank ℝ W_orth = n - t := by
      rw [hW_eq_ker]
      have hnull := LinearMap.finrank_range_add_finrank_ker BR.mulVecLin
      have hrange : Module.finrank ℝ (LinearMap.range BR.mulVecLin) = t := by
        change BR.rank = t
        have hcol : Set.range BRᵀ.col =
            Set.range (fun i : Fin t ↦ fun j : Fin n ↦ (v i j : ℝ)) := rfl
        rw [← _root_.Matrix.rank_transpose, _root_.Matrix.rank_eq_finrank_span_cols,
          hcol, finrank_span_eq_card hv_li, Fintype.card_fin]
      rw [hrange, Module.finrank_pi, Fintype.card_fin] at hnull
      omega
    have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range uR)) = n - t := by
      rw [finrank_span_eq_card huR_li, Fintype.card_fin]
    exact congrArg SetLike.coe (Submodule.eq_of_le_of_finrank_eq hsub (by rw [hfin_span, hfin_ker]))
  · have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range
        (Sum.elim (fun i : Fin t ↦ fun j : Fin n ↦ (v i j : ℝ))
          (fun k : Fin (n - t) ↦ fun j : Fin n ↦ (u k j : ℝ))))) =
        Module.finrank ℝ (Fin n → ℝ) := by
      rw [finrank_span_eq_card hjoint_li, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        Module.finrank_pi, Fintype.card_fin]
      omega
    exact Submodule.eq_top_of_finrank_eq hfin
  · intro k j
    dsimp only [u]
    split_ifs with hjC _
    · rw [_root_.Matrix.cramer_apply]
      simpa [Fintype.card_fin] using int_abs_det_le_card_rpow_half_mul_pow
        (B'.updateCol (eC.symm ⟨j, hjC⟩) fun i ↦ B i (eCc k).1) hM0 fun i r ↦ by
          by_cases hr : r = eC.symm ⟨j, hjC⟩
          · subst hr; rw [_root_.Matrix.updateCol_self]; exact hv_bound i (eCc k).1
          · rw [_root_.Matrix.updateCol_ne hr]; exact hv_bound i (eC r).1
    · rw [Int.cast_neg, abs_neg]
      simpa [Fintype.card_fin] using int_abs_det_le_card_rpow_half_mul_pow B' hM0
        fun i r ↦ hv_bound i (eC r).1
    · rw [Int.cast_zero, abs_zero]
      positivity

/-! ### 5. Integer Cramer Realization of Real Column-Span Membership -/

/-- Let `W : Matrix (Fin n) (Fin t) ℤ` have entries bounded by `|W j i| ≤ M` (`1 ≤ M`) and
linearly independent columns over `ℝ`. Then there exists a positive integer `D` with
`1 ≤ D ≤ t! * M ^ t` depending only on `W` such that for every integer vector `z : Fin n → ℤ`
with `|z j| ≤ B` (`0 ≤ B`) whose real cast lies in the real column span of `W`, there exists an
integer vector `α : Fin t → ℤ` satisfying `W *ᵥ α = (D : ℤ) • z` and
`|α i| ≤ t! * B * M ^ (t - 1)`. -/
theorem exists_int_cramer_of_mem_colSpan {n t : ℕ} (W : Matrix (Fin n) (Fin t) ℤ) {M : ℤ}
    (_hM1 : 1 ≤ M) (hW_bound : ∀ j i, |W j i| ≤ M)
    (hW_li : LinearIndependent ℝ (fun i : Fin t ↦ fun j : Fin n ↦ (W j i : ℝ))) :
    ∃ D : ℕ, 1 ≤ D ∧ (D : ℤ) ≤ (t.factorial : ℤ) * M ^ t ∧
      ∀ (z : Fin n → ℤ) (B : ℤ), 0 ≤ B → (∀ j, |z j| ≤ B) →
        (∃ αR : Fin t → ℝ, (W.map (Int.cast : ℤ → ℝ)) *ᵥ αR = fun j ↦ (z j : ℝ)) →
        ∃ α : Fin t → ℤ, W *ᵥ α = (D : ℤ) • z ∧
          ∀ i : Fin t, |α i| ≤ (t.factorial : ℤ) * B * M ^ (t - 1) := by
  classical
  let WR : Matrix (Fin n) (Fin t) ℝ := W.map (Int.cast : ℤ → ℝ)
  obtain ⟨R, hR, hWR_det⟩ :=
    exists_nonsingular_col_finset_of_row_linearIndependent WRᵀ hW_li
  let eR : Fin t ≃ R := (R.orderIsoOfFin hR).toEquiv
  let W' : Matrix (Fin t) (Fin t) ℤ := W.submatrix (fun r ↦ (eR r).1) id
  have hW'_det_cast : ((W'.det : ℤ) : ℝ) =
      (WR.submatrix (fun r ↦ (R.orderIsoOfFin hR r : Fin n)) id).det := by
    have hsub : (Int.castRingHom ℝ).mapMatrix W' =
        WR.submatrix (fun r ↦ (R.orderIsoOfFin hR r : Fin n)) id := by
      ext r c; rfl
    exact (RingHom.map_det (Int.castRingHom ℝ) W').trans (congrArg _root_.Matrix.det hsub)
  have hW'_det_ne : W'.det ≠ 0 := by
    intro h0
    have htr : ((WRᵀ).submatrix id (fun r ↦ (R.orderIsoOfFin hR r : Fin n))).det = 0 := by
      have heq : (WRᵀ).submatrix id (fun r ↦ (R.orderIsoOfFin hR r : Fin n)) =
          (WR.submatrix (fun r ↦ (R.orderIsoOfFin hR r : Fin n)) id)ᵀ := by ext c r; rfl
      rw [heq, _root_.Matrix.det_transpose, ← hW'_det_cast, h0, Int.cast_zero]
    exact hWR_det htr
  let D : ℕ := W'.det.natAbs
  have hD_pos : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hW'_det_ne)
  have hD_cast : (D : ℤ) = |W'.det| := Int.natCast_natAbs W'.det
  have hD_le : (D : ℤ) ≤ (t.factorial : ℤ) * M ^ t := by
    rw [hD_cast]
    simpa [Fintype.card_fin] using
      abs_det_le_factorial_mul_pow W' fun r c ↦ hW_bound (eR r).1 c
  refine ⟨D, hD_pos, hD_le, fun z B hB0 hz hspan ↦ ?_⟩
  obtain ⟨αR, hαR⟩ := hspan
  let s : ℤ := W'.det.sign
  have hs_mul : s * W'.det = (D : ℤ) := by
    rw [hD_cast]
    exact (Int.sign_mul_self W'.det).trans (Int.natCast_natAbs W'.det)
  have hs_abs : |s| = 1 :=
    mul_right_cancel₀ (abs_ne_zero.mpr hW'_det_ne)
      (by rw [← abs_mul, hs_mul, hD_cast, abs_abs, one_mul])
  let zR_sub : Fin t → ℤ := fun r ↦ z (eR r).1
  let α : Fin t → ℤ := fun i ↦ s * W'.cramer zR_sub i
  refine ⟨α, ?_, ?_⟩
  · let W'R : Matrix (Fin t) (Fin t) ℝ := WR.submatrix (fun r ↦ (eR r).1) id
    have hW'R_det_ne : W'R.det ≠ 0 := by
      have heq : W'R = WR.submatrix (fun r ↦ (R.orderIsoOfFin hR r : Fin n)) id := rfl
      rw [heq, ← hW'_det_cast]
      exact_mod_cast hW'_det_ne
    have hW'R_α : W'R *ᵥ (fun i ↦ (α i : ℝ)) = W'R *ᵥ ((D : ℝ) • αR) := by
      have h1 : W' *ᵥ α = (D : ℤ) • zR_sub := by
        have hcr : W' *ᵥ W'.cramer zR_sub = W'.det • zR_sub :=
          _root_.Matrix.mulVec_cramer W' zR_sub
        have hsm : α = s • W'.cramer zR_sub := rfl
        rw [hsm, _root_.Matrix.mulVec_smul, hcr, smul_smul, hs_mul]
      ext r
      have hr1 : (W'R *ᵥ fun i ↦ (α i : ℝ)) r = (((W' *ᵥ α) r : ℤ) : ℝ) := by
        simp [W'R, WR, W', _root_.Matrix.mulVec, dotProduct]
      rw [hr1, h1, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      have hr2 : (W'R *ᵥ αR) r = (z (eR r).1 : ℝ) := by
        have h := congrFun hαR (eR r).1
        simpa [W'R, WR, _root_.Matrix.map_apply, _root_.Matrix.mulVec, dotProduct] using h
      simp [_root_.Matrix.mulVec_smul, Pi.smul_apply, hr2, zR_sub]
    have hdiff_zero : W'R *ᵥ ((fun i ↦ (α i : ℝ)) - (D : ℝ) • αR) = 0 := by
      rw [_root_.Matrix.mulVec_sub, hW'R_α, sub_self]
    have hα_eq : (fun i ↦ (α i : ℝ)) = (D : ℝ) • αR := by
      by_contra hne
      have hsub_ne : (fun i ↦ (α i : ℝ)) - (D : ℝ) • αR ≠ 0 := sub_ne_zero.mpr hne
      exact hW'R_det_ne (_root_.Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hsub_ne, hdiff_zero⟩)
    ext j
    have hjR : (((W *ᵥ α) j : ℤ) : ℝ) = (((D : ℤ) • z) j : ℝ) := by
      have hL : (((W *ᵥ α) j : ℤ) : ℝ) = (WR *ᵥ fun i ↦ (α i : ℝ)) j := by
        simp [WR, _root_.Matrix.mulVec, dotProduct]
      rw [hL, hα_eq, _root_.Matrix.mulVec_smul, hαR]
      simp
    exact_mod_cast hjR
  · intro i
    dsimp only [α]
    rw [abs_mul, hs_abs, one_mul]
    simpa [Fintype.card_fin] using
      abs_cramer_le_factorial_mul W' zR_sub hB0 (fun r c ↦ hW_bound (eR r).1 c)
        (fun r ↦ hz (eR r).1) i

/-! ### 6. Internal Non-Vacuity Check -/

private example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := _root_.Matrix.of fun i j ↦ if i = j then 1 else -1
    |(A.det : ℝ)| ≤ (2 : ℝ) ^ ((2 : ℝ) / 2) * (1 : ℝ) ^ 2 := by
  intro A
  simpa using int_abs_det_le_card_rpow_half_mul_pow A zero_le_one fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]

end PaperLib.Matrix
