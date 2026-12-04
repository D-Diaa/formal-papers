/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SignatureClifford

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Orthogonal Skew-Symmetric Block Diagonalization and `O(n)`-Invariance of `cliffQuad`

Establishes orthogonal block diagonalization of real `2r × 2r` skew-symmetric matrices, Cartan–
Dieudonné factorization of orthogonal matrices into Householder reflections, and `O(n)`-invariance
of the trace of powers of the right-Clifford quadratic operator
`cliffQuad A = (1/4) ∑ p q, A p q • (ĉ_p ĉ_q)`.

## Main declarations

- `TauCeti.skewBlockDiag`, `TauCeti.skewBlockDiag_sq`, `TauCeti.trace_skewBlockDiag_pow_two_mul`,
  `TauCeti.exists_orthogonal_skewBlockDiag`: real skew-symmetric block diagonalization.
- `TauCeti.householder`, `TauCeti.exists_list_householder_eq`: Householder reflections and
  Cartan–Dieudonné factorization of `O(n)`.
- `TauCeti.cliffRVec`, `TauCeti.cliffQuad`, `TauCeti.trace_cliffQuad_conj_orthogonal`:
  right-Clifford vector/quadratic operators and `O(n)`-invariance of `tr((-cliffQuad A) ^ d)`.
-/

public section

noncomputable section

open Finset Module
open scoped InnerProductSpace Matrix

namespace TauCeti

/-! ### 1. Orthogonal block diagonalization of real skew-symmetric matrices -/

section SkewBlockDiag

/-- Real skew-symmetric `2r × 2r` block-diagonal matrix with `2 × 2` blocks
`[[0, -lam a], [lam a, 0]]`. -/
def skewBlockDiag {r : ℕ} (lam : Fin r → ℝ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 / 2 = j.1 / 2 then
      if i.1 % 2 = 0 ∧ j.1 % 2 = 1 then -lam ⟨i.1 / 2, by omega⟩
      else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then lam ⟨i.1 / 2, by omega⟩
      else 0
    else 0

/-- Definitional unfolding of `TauCeti.skewBlockDiag`. -/
theorem skewBlockDiag_def {r : ℕ} (lam : Fin r → ℝ) :
    skewBlockDiag lam = Matrix.of fun i j ↦
      if i.1 / 2 = j.1 / 2 then
        if i.1 % 2 = 0 ∧ j.1 % 2 = 1 then -lam ⟨i.1 / 2, by omega⟩
        else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then lam ⟨i.1 / 2, by omega⟩
        else 0
      else 0 := by rfl

@[simp]
theorem skewBlockDiag_transpose {r : ℕ} (lam : Fin r → ℝ) :
    (skewBlockDiag lam)ᵀ = -skewBlockDiag lam := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewBlockDiag_def, Matrix.of_apply]
  by_cases h : j.1 / 2 = i.1 / 2
  · have heq : (⟨j.1 / 2, by omega⟩ : Fin r) = ⟨i.1 / 2, by omega⟩ := Fin.ext h
    rw [ite_eq_left h, ite_eq_left h.symm, heq]
    by_cases h1 : j.1 % 2 = 0 ∧ i.1 % 2 = 1
    · rcases h1 with ⟨hj, hi⟩
      simp [hj, hi]
    · by_cases h2 : j.1 % 2 = 1 ∧ i.1 % 2 = 0
      · rcases h2 with ⟨hj, hi⟩
        simp [hj, hi]
      · have h3 : ¬(i.1 % 2 = 0 ∧ j.1 % 2 = 1) := fun ⟨hi, hj⟩ ↦ h2 ⟨hj, hi⟩
        have h4 : ¬(i.1 % 2 = 1 ∧ j.1 % 2 = 0) := fun ⟨hi, hj⟩ ↦ h1 ⟨hj, hi⟩
        simp [h1, h2, h3, h4]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), neg_zero]

@[simp]
theorem skewBlockDiag_even_odd {r : ℕ} (lam : Fin r → ℝ) (a : Fin r) :
    skewBlockDiag lam ⟨2 * a.1, by omega⟩ ⟨2 * a.1 + 1, by omega⟩ = -lam a := by
  have hdiv1 : 2 * a.1 / 2 = a.1 := by omega
  have hdiv2 : (2 * a.1 + 1) / 2 = a.1 := by omega
  have hmod1 : 2 * a.1 % 2 = 0 := by omega
  have hmod2 : (2 * a.1 + 1) % 2 = 1 := by omega
  simp [skewBlockDiag_def, hdiv1, hdiv2, hmod1, hmod2]

@[simp]
theorem skewBlockDiag_odd_even {r : ℕ} (lam : Fin r → ℝ) (a : Fin r) :
    skewBlockDiag lam ⟨2 * a.1 + 1, by omega⟩ ⟨2 * a.1, by omega⟩ = lam a := by
  have hdiv1 : 2 * a.1 / 2 = a.1 := by omega
  have hdiv2 : (2 * a.1 + 1) / 2 = a.1 := by omega
  have hmod1 : 2 * a.1 % 2 = 0 := by omega
  have hmod2 : (2 * a.1 + 1) % 2 = 1 := by omega
  simp [skewBlockDiag_def, hdiv1, hdiv2, hmod1, hmod2]

theorem skewBlockDiag_sq {r : ℕ} (lam : Fin r → ℝ) :
    skewBlockDiag lam ^ 2 =
      Matrix.diagonal (fun i : Fin (2 * r) ↦ -(lam ⟨i.1 / 2, by omega⟩) ^ 2) := by
  ext i j
  rw [sq, Matrix.mul_apply, Matrix.diagonal_apply]
  let a : Fin r := ⟨i.1 / 2, by omega⟩
  let i' : Fin (2 * r) :=
    ⟨if i.1 % 2 = 0 then 2 * a.1 + 1 else 2 * a.1, by split_ifs <;> dsimp [a] <;> omega⟩
  rw [Finset.sum_eq_single i']
  · by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      change skewBlockDiag lam i i' * skewBlockDiag lam i' i = -(lam a) ^ 2
      by_cases hm : i.1 % 2 = 0
      · have hi : i = ⟨2 * a.1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
        have hi' : i' = ⟨2 * a.1 + 1, by omega⟩ := Fin.ext (by simp [i', hm])
        rw [show skewBlockDiag lam i i' = -lam a by rw [hi, hi', skewBlockDiag_even_odd],
          show skewBlockDiag lam i' i = lam a by rw [hi, hi', skewBlockDiag_odd_even]]
        ring
      · have hi : i = ⟨2 * a.1 + 1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
        have hi' : i' = ⟨2 * a.1, by omega⟩ := Fin.ext (by simp [i', hm])
        rw [show skewBlockDiag lam i i' = lam a by rw [hi, hi', skewBlockDiag_odd_even],
          show skewBlockDiag lam i' i = -lam a by rw [hi, hi', skewBlockDiag_even_odd]]
        ring
    · rw [ite_eq_right hij]
      have hzero : skewBlockDiag lam i' j = 0 := by
        simp only [skewBlockDiag_def, Matrix.of_apply]
        by_cases hd : i'.1 / 2 = j.1 / 2
        · rw [ite_eq_left hd]
          have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          have hia : i'.1 / 2 = a.1 := by dsimp [i']; split_ifs <;> omega
          have hja : j.1 / 2 = a.1 := hd.symm.trans hia
          by_cases hm : i.1 % 2 = 0
          · have hj : j.1 % 2 = 1 := by dsimp [a] at hja; omega
            have hi'm : i'.1 % 2 = 1 := by simp [i', hm]
            simp [hi'm, hj]
          · have hj : j.1 % 2 = 0 := by dsimp [a] at hja; omega
            have hi'm : i'.1 % 2 = 0 := by simp [i', hm]
            simp [hi'm, hj]
        · rw [ite_eq_right hd]
      rw [hzero, mul_zero]
  · intro k _ hki'
    have hzero : skewBlockDiag lam i k = 0 := by
      simp only [skewBlockDiag_def, Matrix.of_apply]
      by_cases hd : i.1 / 2 = k.1 / 2
      · rw [ite_eq_left hd]
        have hkne : k.1 ≠ i'.1 := fun h ↦ hki' (Fin.ext h)
        by_cases hm : i.1 % 2 = 0
        · have hk : k.1 % 2 ≠ 1 := by
            intro h1
            apply hkne
            simp only [i', hm, ↓reduceIte]
            dsimp [a]
            omega
          simp [hm, hk]
        · have hi1 : i.1 % 2 = 1 := by omega
          have hk : k.1 % 2 ≠ 0 := by
            intro h0
            apply hkne
            simp only [i', hm, ↓reduceIte]
            dsimp [a]
            omega
          simp [hi1, hk]
      · rw [ite_eq_right hd]
    rw [hzero, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem trace_skewBlockDiag_pow_two_mul {r : ℕ} (lam : Fin r → ℝ) (j : ℕ) :
    Matrix.trace (skewBlockDiag lam ^ (2 * j)) =
      2 * ∑ a : Fin r, (-1 : ℝ) ^ j * (lam a) ^ (2 * j) := by
  rw [pow_mul, skewBlockDiag_sq, Matrix.diagonal_pow, Matrix.trace_diagonal]
  have hsplit : ∀ f : Fin (2 * r) → ℝ,
      ∑ i : Fin (2 * r), f i =
        ∑ a : Fin r, (f ⟨2 * a.1, by omega⟩ + f ⟨2 * a.1 + 1, by omega⟩) := by
    intro f
    let e : Fin r × Fin 2 ≃ Fin (2 * r) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm r 2))
    rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h0 : e (a, 0) = ⟨2 * a.1, by omega⟩ := Fin.ext (by simp [e, mul_comm])
    have h1 : e (a, 1) = ⟨2 * a.1 + 1, by omega⟩ := Fin.ext (by simp [e, mul_comm, add_comm])
    rw [h0, h1]
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Pi.pow_apply]
  have h1 : (⟨(⟨2 * a.1, by omega⟩ : Fin (2 * r)).1 / 2, by omega⟩ : Fin r) = a :=
    Fin.ext (by dsimp; omega)
  have h2 : (⟨(⟨2 * a.1 + 1, by omega⟩ : Fin (2 * r)).1 / 2, by omega⟩ : Fin r) = a :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2, ← two_mul, show -(lam a) ^ 2 = (-1 : ℝ) * (lam a) ^ 2 by ring, mul_pow, ← pow_mul]

private lemma exists_orthonormalBasis_skew :
    ∀ (r : ℕ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (_hdim : Module.finrank ℝ V = 2 * r) (T : V →ₗ[ℝ] V)
      (_hskew : ∀ x y : V, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ),
      ∃ (e : OrthonormalBasis (Fin (2 * r)) ℝ V) (lam : Fin r → ℝ),
        ∀ a : Fin r,
          T (e ⟨2 * a.1, by omega⟩) = lam a • e ⟨2 * a.1 + 1, by omega⟩ ∧
          T (e ⟨2 * a.1 + 1, by omega⟩) = -lam a • e ⟨2 * a.1, by omega⟩
  | 0, V, _, _, _, hdim, _, _ => by
      let _ : Subsingleton V := Module.finrank_zero_iff.mp (by simpa using hdim)
      let b : Module.Basis (Fin 0) ℝ V :=
        Module.Basis.mk (v := (Fin.elim0 : Fin 0 → V))
          (linearIndependent_empty_type (v := (Fin.elim0 : Fin 0 → V)))
          (fun x _ ↦ by
            rw [Subsingleton.elim x 0]
            exact Submodule.zero_mem _)
      refine ⟨b.toOrthonormalBasis (orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i), Fin.elim0,
        fun a ↦ Fin.elim0 a⟩
  | m + 1, V, _, _, _, hdim, T, hskew => by
      let S : V →ₗ[ℝ] V := -(T ∘ₗ T)
      have hS_symm : S.IsSymmetric := fun x y ↦ by
        simp only [S, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_left, inner_neg_right,
          hskew (T x) y, hskew x (T y), neg_neg]
      let b := hS_symm.eigenvectorBasis hdim
      let μ := hS_symm.eigenvalues hdim ⟨0, by omega⟩
      have heig_sq : ∀ i : Fin (2 * (m + 1)), ‖T (b i)‖ ^ 2 = hS_symm.eigenvalues hdim i := by
        intro i
        rw [← real_inner_self_eq_norm_sq, hskew (b i) (T (b i))]
        have hbi : -(T (T (b i))) = (hS_symm.eigenvalues hdim i) • b i := by
          simpa [S] using hS_symm.apply_eigenvectorBasis hdim i
        have h1 : ⟪-(T (T (b i))), b i⟫_ℝ = hS_symm.eigenvalues hdim i := by
          rw [hbi, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
            mul_one]
        rw [inner_neg_left, real_inner_comm] at h1
        linarith
      by_cases hμ : μ = 0
      · refine ⟨b, 0, fun a ↦ ?_⟩
        have hzero : ∀ i : Fin (2 * (m + 1)), T (b i) = 0 := by
          intro i
          have hle : hS_symm.eigenvalues hdim i ≤ μ :=
            hS_symm.eigenvalues_antitone hdim (Fin.zero_le i)
          have hge : 0 ≤ hS_symm.eigenvalues hdim i := by rw [← heig_sq i]; positivity
          have hsq : ‖T (b i)‖ ^ 2 = 0 := by rw [heig_sq i]; linarith
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        simp [hzero]
      · have hμ_ge : 0 ≤ μ := by dsimp [μ]; rw [← heig_sq 0]; positivity
        have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_ge (Ne.symm hμ)
        let u : V := b ⟨0, by omega⟩
        let lam0 : ℝ := Real.sqrt μ
        have hlam0_pos : 0 < lam0 := Real.sqrt_pos.mpr hμ_pos
        have hlam0_ne : lam0 ≠ 0 := ne_of_gt hlam0_pos
        let v : V := lam0⁻¹ • T u
        have hu_norm : ‖u‖ = 1 := b.orthonormal.1 ⟨0, by omega⟩
        have hTu_norm : ‖T u‖ = lam0 := by
          have hsq : ‖T u‖ ^ 2 = μ := heig_sq ⟨0, by omega⟩
          rw [← Real.sqrt_sq (norm_nonneg (T u)), hsq]
        have hv_norm : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam0_pos), hTu_norm,
            inv_mul_cancel₀ hlam0_ne]
        have huv : ⟪u, v⟫_ℝ = 0 := by
          have h0 : ⟪u, T u⟫_ℝ = 0 := by
            have := hskew u u
            rw [real_inner_comm] at this
            linarith
          rw [real_inner_smul_right, h0, mul_zero]
        have hTu : T u = lam0 • v := by
          simp only [v, smul_smul, mul_inv_cancel₀ hlam0_ne, one_smul]
        have hTv : T v = -lam0 • u := by
          have hTTu : T (T u) = -μ • u := by
            have hbi : -(T (T u)) = μ • u := by
              simpa [S, u, μ] using hS_symm.apply_eigenvectorBasis hdim ⟨0, by omega⟩
            rw [← neg_neg (T (T u)), hbi, neg_smul]
          rw [show T v = lam0⁻¹ • T (T u) from map_smul T lam0⁻¹ (T u), hTTu, smul_smul,
            show lam0⁻¹ * -μ = -lam0 by
              have hsq : lam0 ^ 2 = μ := Real.sq_sqrt hμ_pos.le
              field_simp [hlam0_ne]; linarith]
        let P : Submodule ℝ V := Submodule.span ℝ {u, v}
        let W : Submodule ℝ V := Pᗮ
        have hP_ortho : Orthonormal ℝ ![u, v] := by
          rw [orthonormal_iff_ite]
          intro i j
          fin_cases i <;> fin_cases j <;> simp [hu_norm, hv_norm, huv, real_inner_comm u v]
        have hP_finrank : Module.finrank ℝ P = 2 := by
          have hspan : Submodule.span ℝ (Set.range ![u, v]) = P := by
            simp [P, Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
          rw [← hspan, finrank_span_eq_card hP_ortho.linearIndependent, Fintype.card_fin]
        have hW_finrank : Module.finrank ℝ W = 2 * m := by
          have hsum := Submodule.finrank_add_finrank_orthogonal P
          change Module.finrank ℝ P + Module.finrank ℝ W = Module.finrank ℝ V at hsum
          omega
        have hW_inv : ∀ w : V, w ∈ W → T w ∈ W := by
          intro w hw
          rw [Submodule.mem_orthogonal] at hw ⊢
          intro z hz
          have hzw_u : ⟪u, w⟫_ℝ = 0 := hw u (Submodule.subset_span (by simp))
          have hzw_v : ⟪v, w⟫_ℝ = 0 := hw v (Submodule.subset_span (by simp))
          have hTu_w : ⟪u, T w⟫_ℝ = 0 := by
            rw [real_inner_comm, hskew w u, hTu, real_inner_smul_right, real_inner_comm v w,
              hzw_v, mul_zero, neg_zero]
          have hTv_w : ⟪v, T w⟫_ℝ = 0 := by
            rw [real_inner_comm, hskew w v, hTv, real_inner_smul_right, real_inner_comm u w,
              hzw_u, mul_zero, neg_zero]
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · rintro x (rfl | rfl)
            · exact hTu_w
            · exact hTv_w
          · simp
          · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
          · intro c x _ hx; rw [real_inner_smul_left, hx, mul_zero]
        let TW : W →ₗ[ℝ] W := T.restrict (fun x hx ↦ hW_inv x hx)
        have hTW_skew : ∀ x y : W, ⟪TW x, y⟫_ℝ = -⟪x, TW y⟫_ℝ := fun x y ↦ hskew x.1 y.1
        obtain ⟨eW, lamW, heW⟩ := exists_orthonormalBasis_skew m hW_finrank TW hTW_skew
        let f : Fin (2 * (m + 1)) → V := fun i ↦
          if h : i.1 < 2 * m then (eW ⟨i.1, h⟩ : V)
          else if i.1 = 2 * m then u else v
        have hf_ortho : Orthonormal ℝ f := by
          rw [orthonormal_iff_ite]
          intro i j
          have hW_u : ∀ k : Fin (2 * m), ⟪(eW k : V), u⟫_ℝ = 0 := fun k ↦
            real_inner_comm u (eW k : V) ▸
              (Submodule.mem_orthogonal P (eW k : V)).mp (eW k).2 u
                (Submodule.subset_span (by simp))
          have hW_v : ∀ k : Fin (2 * m), ⟪(eW k : V), v⟫_ℝ = 0 := fun k ↦
            real_inner_comm v (eW k : V) ▸
              (Submodule.mem_orthogonal P (eW k : V)).mp (eW k).2 v
                (Submodule.subset_span (by simp))
          by_cases hi : i.1 < 2 * m <;> by_cases hj : j.1 < 2 * m
          · simp only [f, hi, hj, ↓reduceDIte]
            have h1 : ⟪(eW ⟨i.1, hi⟩ : V), (eW ⟨j.1, hj⟩ : V)⟫_ℝ =
                ⟪eW ⟨i.1, hi⟩, eW ⟨j.1, hj⟩⟫_ℝ := rfl
            rw [h1, orthonormal_iff_ite.mp eW.orthonormal]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨i.1, hi⟩ : Fin (2 * m)) ≠ ⟨j.1, hj⟩ :=
                fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h))
              simp [hij, hne]
          · simp only [f, hi, hj, ↓reduceDIte]
            have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            rw [ite_eq_right hij]
            split_ifs
            · exact hW_u _
            · exact hW_v _
          · simp only [f, hi, hj, ↓reduceDIte]
            have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
            rw [ite_eq_right hij]
            split_ifs
            · rw [real_inner_comm]; exact hW_u _
            · rw [real_inner_comm]; exact hW_v _
          · simp only [f, hi, hj, ↓reduceDIte]
            by_cases hi2 : i.1 = 2 * m <;> by_cases hj2 : j.1 = 2 * m
            · have hij : i = j := Fin.ext (by omega)
              simp [hj2, hij, hu_norm]
            · have hij : i ≠ j := fun h ↦ hj2 (by omega)
              simp [hi2, hj2, hij, huv]
            · have hij : i ≠ j := fun h ↦ hi2 (by omega)
              simp [hi2, hj2, hij, real_inner_comm u v, huv]
            · have hij : i = j := Fin.ext (by omega)
              simp [hj2, hij, hv_norm]
        let b_new : Module.Basis (Fin (2 * (m + 1))) ℝ V :=
          basisOfLinearIndependentOfCardEqFinrank hf_ortho.linearIndependent
            (by rw [Fintype.card_fin, hdim])
        let e : OrthonormalBasis (Fin (2 * (m + 1))) ℝ V :=
          b_new.toOrthonormalBasis (by
            simpa [b_new, coe_basisOfLinearIndependentOfCardEqFinrank] using hf_ortho)
        let lam : Fin (m + 1) → ℝ := fun a ↦
          if h : a.1 < m then lamW ⟨a.1, h⟩ else lam0
        refine ⟨e, lam, fun a ↦ ?_⟩
        have he_apply : ∀ i : Fin (2 * (m + 1)), e i = f i := fun i ↦ by
          simp [e, b_new, Module.Basis.coe_toOrthonormalBasis]
        rw [he_apply, he_apply]
        by_cases ha : a.1 < m
        · have h1 : 2 * a.1 < 2 * m := by omega
          have h2 : 2 * a.1 + 1 < 2 * m := by omega
          simp only [f, lam, ha, h1, h2, ↓reduceDIte]
          have ⟨he1, he2⟩ := heW ⟨a.1, ha⟩
          exact ⟨congrArg Subtype.val he1, congrArg Subtype.val he2⟩
        · have ham : a.1 = m := by omega
          have h1 : ¬(2 * a.1 < 2 * m) := by omega
          have h2 : ¬(2 * a.1 + 1 < 2 * m) := by omega
          have h1e : 2 * a.1 = 2 * m := by omega
          have h2e : 2 * a.1 + 1 ≠ 2 * m := by omega
          dsimp only [f, lam]
          rw [dite_eq_right ha, dite_eq_right h1, dite_eq_right h2, ite_eq_left h1e,
            ite_eq_right h2e]
          exact ⟨hTu, hTv⟩

/-- **Real skew-symmetric block diagonalization**: every real `2r × 2r` skew-symmetric matrix `A`
is orthogonally congruent to `skewBlockDiag lam` for some `lam : Fin r → ℝ`. -/
theorem exists_orthogonal_skewBlockDiag {r : ℕ} (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ)
    (hA : Aᵀ = -A) :
    ∃ (Q : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ) (lam : Fin r → ℝ),
      Qᵀ * Q = 1 ∧ Qᵀ * A * Q = skewBlockDiag lam := by
  let b0 := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
  let T : EuclideanSpace ℝ (Fin (2 * r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * r)) :=
    Matrix.toLin b0.toBasis b0.toBasis A
  have hT_inner : ∀ x y : EuclideanSpace ℝ (Fin (2 * r)),
      ⟪T x, y⟫_ℝ = ∑ i, ∑ j, A i j * x.ofLp j * y.ofLp i := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hTi : (T x).ofLp i = ∑ j, A i j * x.ofLp j := by
      have hrepr : b0.toBasis.repr (T x) = Finsupp.equivFunOnFinite.symm
          (A.mulVec (b0.toBasis.repr x)) := by
        ext k
        simp [T, Matrix.toLin_apply, Matrix.mulVec, dotProduct]
      have hki := congrArg (fun f : Fin (2 * r) →₀ ℝ ↦ f i) hrepr
      simpa [b0, Matrix.mulVec, dotProduct] using hki
    rw [star_trivial, hTi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hT_skew : ∀ x y : EuclideanSpace ℝ (Fin (2 * r)), ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ := by
    intro x y
    rw [hT_inner x y, real_inner_comm, hT_inner y x, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : A j i = -A i j := by
      have := congrArg (fun M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ ↦ M i j) hA
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    rw [hji]
    ring
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * r))) = 2 * r :=
    finrank_euclideanSpace_fin
  obtain ⟨e, lam, he⟩ := exists_orthonormalBasis_skew r hdim T hT_skew
  let Q : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ := b0.toBasis.toMatrix e
  have hQ_apply : ∀ i j, Q i j = (e j).ofLp i := fun i j ↦ by
    simp [Q, Module.Basis.toMatrix_apply, b0]
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp e.orthonormal,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_apply, hQ_apply, hQ_apply, star_trivial, mul_comm]
  have hQAQ : Qᵀ * A * Q = skewBlockDiag lam := by
    ext i j
    have hij : (Qᵀ * A * Q) i j = ⟪e i, T (e j)⟫_ℝ := by
      rw [real_inner_comm, hT_inner (e j) (e i), Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, hQ_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hij]
    let a : Fin r := ⟨j.1 / 2, by omega⟩
    obtain ⟨he1, he2⟩ := he a
    by_cases hjm : j.1 % 2 = 0
    · have hj : j = ⟨2 * a.1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
      rw [hj, he1, real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
      simp only [skewBlockDiag_def, Matrix.of_apply]
      have hja : (2 * a.1) / 2 = a.1 := by omega
      have hjm0 : (2 * a.1) % 2 = 0 := by omega
      rw [hja, hjm0]
      by_cases hi : i = ⟨2 * a.1 + 1, by omega⟩
      · subst hi
        have hia : (2 * a.1 + 1) / 2 = a.1 := by omega
        have him1 : (2 * a.1 + 1) % 2 = 1 := by omega
        simp [hia, him1]
      · rw [ite_eq_right hi, mul_zero]
        by_cases hd : i.1 / 2 = a.1
        · have him : i.1 % 2 = 0 := by
            have hne : i.1 ≠ 2 * a.1 + 1 := fun h ↦ hi (Fin.ext h)
            omega
          simp [hd, him]
        · rw [ite_eq_right hd]
    · have hj : j = ⟨2 * a.1 + 1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
      rw [hj, he2, real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
      simp only [skewBlockDiag_def, Matrix.of_apply]
      have hja : (2 * a.1 + 1) / 2 = a.1 := by omega
      have hjm1 : (2 * a.1 + 1) % 2 = 1 := by omega
      rw [hja, hjm1]
      by_cases hi : i = ⟨2 * a.1, by omega⟩
      · subst hi
        have hia : (2 * a.1) / 2 = a.1 := by omega
        have him0 : (2 * a.1) % 2 = 0 := by omega
        simp [hia, him0]
      · rw [ite_eq_right hi, mul_zero]
        by_cases hd : i.1 / 2 = a.1
        · have him : i.1 % 2 = 1 := by
            have hne : i.1 ≠ 2 * a.1 := fun h ↦ hi (Fin.ext h)
            omega
          simp [hd, him]
        · rw [ite_eq_right hd]
  exact ⟨Q, lam, hQtQ, hQAQ⟩

end SkewBlockDiag

/-! ### 2. Householder reflections, Cartan–Dieudonné, and `O(n)`-invariance of `cliffQuad` -/

section HouseholderClifford

/-- Householder reflection matrix `H_u = I - 2 u uᵀ`. -/
def householder {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec u u

/-- Definitional unfolding of `TauCeti.householder`. -/
theorem householder_def {n : ℕ} (u : Fin n → ℝ) :
    householder u = 1 - (2 : ℝ) • Matrix.vecMulVec u u := by rfl

@[simp]
theorem householder_transpose {n : ℕ} (u : Fin n → ℝ) : (householder u)ᵀ = householder u := by
  ext i j
  simp [householder_def, Matrix.one_apply, Matrix.vecMulVec_apply, mul_comm, eq_comm]

theorem householder_mulVec {n : ℕ} (u v : Fin n → ℝ) :
    (householder u).mulVec v = v - (2 * ∑ j : Fin n, u j * v j) • u := by
  ext i
  simp only [householder_def, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
    simp
  · rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem householder_mul_self {n : ℕ} {u : Fin n → ℝ} (hu : ∑ i : Fin n, u i ^ 2 = 1) :
    householder u * householder u = 1 := by
  ext i j
  let e : Fin n → ℝ := Pi.single j 1
  have hmv := congrArg (fun w ↦ w i)
    (show (householder u * householder u).mulVec e = e by
      rw [← Matrix.mulVec_mulVec, householder_mulVec, householder_mulVec]
      have h1 : ∑ l : Fin n, u l * e l = u j := by
        rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [e, Pi.single_eq_of_ne hl]) (by simp)]
        simp [e]
      have hdot : ∑ k : Fin n, u k * (e k - (2 * ∑ l, u l * e l) * u k) = -u j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [h1]
        have h2 : ∑ k : Fin n, u k * (2 * u j * u k) = 2 * u j * ∑ k, u k ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h2, hu]
        ring
      ext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hdot ⊢
      rw [hdot, h1]
      ring)
  simpa [e, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hmv

/-- Right-Clifford multiplication by a vector `v ∈ ℝⁿ`: `ĉ(v) = ∑ i, v_i ĉ_i`. -/
def cliffRVec {n : ℕ} (v : Fin n → ℝ) : Module.End ℝ (ExteriorSpace n) :=
  ∑ i : Fin n, v i • cliffR i

/-- Definitional unfolding of `TauCeti.cliffRVec`. -/
theorem cliffRVec_def {n : ℕ} (v : Fin n → ℝ) :
    cliffRVec v = ∑ i : Fin n, v i • cliffR i := by rfl

/-- Quadratic right-Clifford operator `F(A) = (1/4) ∑ p q, A p q • (ĉ_p ĉ_q)`. -/
def cliffQuad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Module.End ℝ (ExteriorSpace n) :=
  (1 / 4 : ℝ) • ∑ p : Fin n, ∑ q : Fin n, A p q • (cliffR p * cliffR q)

/-- Definitional unfolding of `TauCeti.cliffQuad`. -/
theorem cliffQuad_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    cliffQuad A = (1 / 4 : ℝ) • ∑ p : Fin n, ∑ q : Fin n, A p q • (cliffR p * cliffR q) := by rfl

private lemma cliffRVec_anticomm {n : ℕ} (u v : Fin n → ℝ) :
    cliffRVec u * cliffRVec v + cliffRVec v * cliffRVec u =
      (2 * ∑ i : Fin n, u i * v i) • (1 : Module.End ℝ (ExteriorSpace n)) := by
  have hexp : ∀ a b : Fin n → ℝ,
      cliffRVec a * cliffRVec b =
        ∑ i : Fin n, ∑ j : Fin n, (a i * b j) • (cliffR i * cliffR j) := by
    intro a b
    rw [cliffRVec_def, cliffRVec_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm]
  rw [hexp u v, hexp v u]
  rw [show (∑ i : Fin n, ∑ j : Fin n, (v i * u j) • (cliffR i * cliffR j)) =
      ∑ i : Fin n, ∑ j : Fin n, (u i * v j) • (cliffR j * cliffR i) by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, ← smul_add, cliffR_anticomm]
  rw [Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
  rw [ite_eq_left rfl, smul_smul]
  congr 1
  ring

private lemma cliffRVec_mul_self_of_unit {n : ℕ} {u : Fin n → ℝ} (hu : ∑ i : Fin n, u i ^ 2 = 1) :
    cliffRVec u * cliffRVec u = 1 := by
  have h := cliffRVec_anticomm u u
  have hsq : ∑ i : Fin n, u i * u i = 1 := by
    simpa [sq] using hu
  rw [hsq, mul_one, ← two_smul ℝ] at h
  have h2 := congrArg ((1 / 2 : ℝ) • ·) h
  simpa [smul_smul] using h2

private lemma cliffRVec_conj_cliffRVec {n : ℕ} {u : Fin n → ℝ} (hu : ∑ i : Fin n, u i ^ 2 = 1)
    (v : Fin n → ℝ) :
    cliffRVec u * cliffRVec v * cliffRVec u = -cliffRVec ((householder u).mulVec v) := by
  have hant := cliffRVec_anticomm u v
  have hsq := cliffRVec_mul_self_of_unit hu
  have h1 : cliffRVec u * cliffRVec v =
      (2 * ∑ i, u i * v i) • (1 : Module.End ℝ (ExteriorSpace n)) - cliffRVec v * cliffRVec u :=
    eq_sub_of_add_eq hant
  rw [h1, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hsq, mul_one, householder_mulVec]
  have hlin : cliffRVec (v - (2 * ∑ j, u j * v j) • u) =
      cliffRVec v - (2 * ∑ j, u j * v j) • cliffRVec u := by
    simp only [cliffRVec_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul,
      Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
  rw [hlin, neg_sub]

private lemma cliffRVec_conj_cliffQuad {n : ℕ} {u : Fin n → ℝ} (hu : ∑ i : Fin n, u i ^ 2 = 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    cliffRVec u * cliffQuad A * cliffRVec u =
      cliffQuad (householder u * A * (householder u)ᵀ) := by
  have hsq := cliffRVec_mul_self_of_unit hu
  have hsingle : ∀ p : Fin n, cliffR p = cliffRVec (Pi.single p (1 : ℝ)) := fun p ↦ by
    rw [cliffRVec_def, Finset.sum_eq_single p (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
      (by simp)]
    simp
  simp only [cliffQuad_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  have hterm : ∀ p q : Fin n,
      cliffRVec u * (cliffR p * cliffR q) * cliffRVec u =
        ∑ i : Fin n, ∑ j : Fin n,
          (householder u i p * householder u j q) • (cliffR i * cliffR j) := by
    intro p q
    calc cliffRVec u * (cliffR p * cliffR q) * cliffRVec u
        = (cliffRVec u * cliffR p * cliffRVec u) * (cliffRVec u * cliffR q * cliffRVec u) := by
            simp only [mul_assoc]
            rw [← mul_assoc (cliffRVec u) (cliffRVec u), hsq, one_mul]
      _ = (-cliffRVec ((householder u).mulVec (Pi.single p (1 : ℝ)))) *
            (-cliffRVec ((householder u).mulVec (Pi.single q (1 : ℝ)))) := by
            rw [hsingle p, hsingle q, cliffRVec_conj_cliffRVec hu, cliffRVec_conj_cliffRVec hu]
      _ = cliffRVec (fun i ↦ householder u i p) * cliffRVec (fun j ↦ householder u j q) := by
            rw [neg_mul_neg]
            congr 1 <;> congr 1 <;> ext k <;> simp [Matrix.mulVec_single]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (householder u i p * householder u j q) • (cliffR i * cliffR j) := by
            rw [cliffRVec_def, cliffRVec_def, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_mul_smul_comm]
  simp_rw [hterm, Finset.smul_sum, smul_smul]
  rw [show (∑ p : Fin n, ∑ q : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (A p q * (householder u i p * householder u j q)) • (cliffR i * cliffR j)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      (A p q * (householder u i p * householder u j q)) • (cliffR i * cliffR j) by
    rw [show (∑ p, ∑ q, ∑ i, ∑ j,
        (A p q * (householder u i p * householder u j q)) • (cliffR i * cliffR j)) =
        ∑ pq : Fin n × Fin n, ∑ ij : Fin n × Fin n,
        (A pq.1 pq.2 * (householder u ij.1 pq.1 * householder u ij.2 pq.2)) •
          (cliffR ij.1 * cliffR ij.2) by simp [Fintype.sum_prod_type]]
    rw [Finset.sum_comm]
    simp [Fintype.sum_prod_type]]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    congr 1
    ring

private lemma exists_list_householder_aux {n : ℕ} :
    ∀ (k : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 →
      (Finset.univ.filter fun i : Fin n ↦ Q.mulVec (Pi.single i (1 : ℝ)) ≠ Pi.single i (1 : ℝ)).card
        ≤ k →
      ∃ l : List (Fin n → ℝ), (∀ u ∈ l, ∑ i : Fin n, u i ^ 2 = 1) ∧
        (l.map householder).prod = Q
  | 0, Q, _, hcard => by
      refine ⟨[], by simp, ?_⟩
      simp only [List.map_nil, List.prod_nil]
      have hemp : (Finset.univ.filter fun i : Fin n ↦
          Q.mulVec (Pi.single i (1 : ℝ)) ≠ Pi.single i (1 : ℝ)) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      ext i j
      have hj : Q.mulVec (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℝ) := by
        by_contra hne
        have : j ∈ Finset.univ.filter fun k : Fin n ↦
            Q.mulVec (Pi.single k (1 : ℝ)) ≠ Pi.single k (1 : ℝ) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hemp] at this
        exact Finset.notMem_empty j this
      have hji := congrArg (fun w ↦ w i) hj
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hji.symm
  | k + 1, Q, hQ, hcard => by
      let S := Finset.univ.filter fun i : Fin n ↦
        Q.mulVec (Pi.single i (1 : ℝ)) ≠ Pi.single i (1 : ℝ)
      have hScard : S.card ≤ k + 1 := hcard
      by_cases hS : S = ∅
      · exact exists_list_householder_aux 0 Q hQ (by rw [Finset.card_eq_zero.mpr hS])
      · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hne : Q.mulVec (Pi.single i₀ (1 : ℝ)) ≠ Pi.single i₀ (1 : ℝ) :=
          (Finset.mem_filter.mp hi₀).2
        let e : Fin n → Fin n → ℝ := fun j ↦ Pi.single j (1 : ℝ)
        let v : Fin n → ℝ := Q.mulVec (e i₀) - e i₀
        have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
        have hv_sq_pos : 0 < ∑ j : Fin n, v j ^ 2 := by
          obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
          exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ j₀))
        let r : ℝ := Real.sqrt (∑ j : Fin n, v j ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_sq_pos
        have hr_sq : r ^ 2 = ∑ j : Fin n, v j ^ 2 := Real.sq_sqrt hv_sq_pos.le
        let u : Fin n → ℝ := r⁻¹ • v
        have hu_unit : ∑ j : Fin n, u j ^ 2 = 1 := by
          have h1 : ∑ j : Fin n, u j ^ 2 = (r ^ 2)⁻¹ * ∑ j : Fin n, v j ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow]
          rw [h1, hr_sq, inv_mul_cancel₀ (ne_of_gt hv_sq_pos)]
        have hdot_Q : ∀ x y : Fin n → ℝ,
            ∑ j : Fin n, (Q.mulVec x) j * (Q.mulVec y) j = ∑ j : Fin n, x j * y j := by
          intro x y
          have h1 : ∑ j : Fin n, (Q.mulVec x) j * (Q.mulVec y) j =
              ∑ a : Fin n, ∑ b : Fin n, ((Qᵀ * Q) a b) * (x a * y b) := by
            simp_rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
            rw [show (∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, Q j a * x a * (Q j b * y b)) =
                ∑ a : Fin n, ∑ b : Fin n, ∑ j : Fin n, (Qᵀ a j * Q j b) * (x a * y b) by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                rw [Matrix.transpose_apply]; ring]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
          rw [h1, hQ]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
          simp
        have he_dot : ∀ a b : Fin n, ∑ j : Fin n, e a j * e b j = if a = b then 1 else 0 := by
          intro a b
          rw [Finset.sum_eq_single a (fun j _ hj ↦ by simp [e, Pi.single_eq_of_ne hj]) (by simp)]
          simp [e, Pi.single_apply]
        have hHQ_i₀ : (householder u * Q).mulVec (e i₀) = e i₀ := by
          rw [← Matrix.mulVec_mulVec, householder_mulVec]
          have hvdot : 2 * ∑ j : Fin n, v j * (Q.mulVec (e i₀)) j = ∑ j : Fin n, v j ^ 2 := by
            have h1 : ∑ j : Fin n, v j * (Q.mulVec (e i₀)) j =
                1 - ∑ j : Fin n, e i₀ j * (Q.mulVec (e i₀)) j := by
              simp only [v, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
              rw [hdot_Q, he_dot, ite_eq_left rfl]
            have h2 : ∑ j : Fin n, v j ^ 2 =
                2 - 2 * ∑ j : Fin n, e i₀ j * (Q.mulVec (e i₀)) j := by
              have hexp : ∑ j : Fin n, v j ^ 2 =
                  ∑ j : Fin n, (Q.mulVec (e i₀)) j * (Q.mulVec (e i₀)) j -
                  2 * ∑ j : Fin n, e i₀ j * (Q.mulVec (e i₀)) j +
                  ∑ j : Fin n, e i₀ j * e i₀ j := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [v, Pi.sub_apply]; ring
              rw [hexp, hdot_Q, he_dot, ite_eq_left rfl]; ring
            linarith
          have hudot : (2 * ∑ j : Fin n, u j * (Q.mulVec (e i₀)) j) • u = v := by
            have hcoef : 2 * ∑ j : Fin n, u j * (Q.mulVec (e i₀)) j = r := by
              have h1 : ∑ j : Fin n, u j * (Q.mulVec (e i₀)) j =
                  r⁻¹ * ∑ j : Fin n, v j * (Q.mulVec (e i₀)) j := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by
                  simp only [u, Pi.smul_apply, smul_eq_mul]; ring
              rw [h1, show 2 * (r⁻¹ * ∑ j, v j * Q.mulVec (e i₀) j) =
                  r⁻¹ * (2 * ∑ j, v j * Q.mulVec (e i₀) j) by ring, hvdot, ← hr_sq]
              field_simp [ne_of_gt hr_pos]
            rw [hcoef]
            simp only [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
          rw [hudot]
          simp [v]
        have hHQ_fix : ∀ j : Fin n, Q.mulVec (e j) = e j → (householder u * Q).mulVec (e j) = e j :=
          fun j hj ↦ by
            rw [← Matrix.mulVec_mulVec, hj, householder_mulVec]
            have h0 : ∑ l : Fin n, u l * e j l = 0 := by
              have h1 : ∑ l : Fin n, v l * e j l = 0 := by
                simp only [v, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
                conv_lhs => arg 1; arg 2; ext l; rw [← hj]
                rw [hdot_Q, sub_self]
              have h2 : ∑ l : Fin n, u l * e j l = r⁻¹ * ∑ l : Fin n, v l * e j l := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun l _ ↦ by
                  simp only [u, Pi.smul_apply, smul_eq_mul]; ring
              rw [h2, h1, mul_zero]
            simp [h0]
        have hHQ_orth : (householder u * Q)ᵀ * (householder u * Q) = 1 := by
          rw [Matrix.transpose_mul, householder_transpose, Matrix.mul_assoc,
            ← Matrix.mul_assoc (householder u), householder_mul_self hu_unit, Matrix.one_mul, hQ]
        have hsub : (Finset.univ.filter fun j : Fin n ↦
            (householder u * Q).mulVec (e j) ≠ e j) ⊆ S.erase i₀ := by
          intro j hj
          have hjne := (Finset.mem_filter.mp hj).2
          refine Finset.mem_erase.mpr ⟨fun hji₀ ↦ hjne (hji₀ ▸ hHQ_i₀), ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hfix ↦ hjne (hHQ_fix j hfix)⟩
        have hcard' : (Finset.univ.filter fun j : Fin n ↦
            (householder u * Q).mulVec (e j) ≠ e j).card ≤ k := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hi₀] at h1
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
          omega
        obtain ⟨l, hl_unit, hl_prod⟩ := exists_list_householder_aux k (householder u * Q) hHQ_orth
          hcard'
        refine ⟨u :: l, ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hwl
          · exact hu_unit
          · exact hl_unit w hwl
        · simp only [List.map_cons, List.prod_cons, hl_prod, ← Matrix.mul_assoc,
            householder_mul_self hu_unit, Matrix.one_mul]

/-- **Cartan–Dieudonné factorization**: every real orthogonal matrix `Q` (`Qᵀ * Q = 1`) is a
finite product of Householder reflections `householder u` with unit vectors `u`. -/
theorem exists_list_householder_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) :
    ∃ l : List (Fin n → ℝ), (∀ u ∈ l, ∑ i : Fin n, u i ^ 2 = 1) ∧
      (l.map householder).prod = Q :=
  exists_list_householder_aux n Q hQ (by
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := by simp)

/-- **`O(n)`-invariance of `tr((-cliffQuad A) ^ d)`**: orthogonal conjugation of `A` preserves the
trace of every power of `-cliffQuad A`. -/
theorem trace_cliffQuad_conj_orthogonal {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) (d : ℕ) :
    LinearMap.trace ℝ (ExteriorSpace n) ((-cliffQuad (Qᵀ * A * Q)) ^ d) =
      LinearMap.trace ℝ (ExteriorSpace n) ((-cliffQuad A) ^ d) := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  obtain ⟨l, hl_unit, hl_prod⟩ := exists_list_householder_eq Qᵀ (by simpa using hQQt)
  have hconj : ∀ (l : List (Fin n → ℝ)), (∀ u ∈ l, ∑ i : Fin n, u i ^ 2 = 1) →
      ∃ U V : Module.End ℝ (ExteriorSpace n),
        U * V = 1 ∧ V * U = 1 ∧
        U * cliffQuad A * V =
          cliffQuad ((l.map householder).prod * A * ((l.map householder).prod)ᵀ) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨1, 1, by simp, by simp, by simp⟩
    | cons u tl ih =>
      intro hunit
      have hu : ∑ i : Fin n, u i ^ 2 = 1 := hunit u List.mem_cons_self
      obtain ⟨U, V, hUV, hVU, hconj_tl⟩ := ih fun w hw ↦ hunit w (List.mem_cons_of_mem u hw)
      have hru := cliffRVec_mul_self_of_unit hu
      refine ⟨cliffRVec u * U, V * cliffRVec u, ?_, ?_, ?_⟩
      · calc cliffRVec u * U * (V * cliffRVec u)
            = cliffRVec u * (U * V) * cliffRVec u := by simp only [mul_assoc]
          _ = 1 := by rw [hUV, mul_one, hru]
      · calc V * cliffRVec u * (cliffRVec u * U)
            = V * (cliffRVec u * cliffRVec u) * U := by simp only [mul_assoc]
          _ = 1 := by rw [hru, mul_one, hVU]
      · calc cliffRVec u * U * cliffQuad A * (V * cliffRVec u)
            = cliffRVec u * (U * cliffQuad A * V) * cliffRVec u := by simp only [mul_assoc]
          _ = cliffRVec u *
                cliffQuad ((tl.map householder).prod * A * ((tl.map householder).prod)ᵀ) *
                cliffRVec u := by rw [hconj_tl]
          _ = cliffQuad (householder u *
                ((tl.map householder).prod * A * ((tl.map householder).prod)ᵀ) *
                (householder u)ᵀ) := cliffRVec_conj_cliffQuad hu _
          _ = cliffQuad (((u :: tl).map householder).prod * A *
                (((u :: tl).map householder).prod)ᵀ) := by
                simp only [List.map_cons, List.prod_cons, Matrix.transpose_mul, Matrix.mul_assoc]
  obtain ⟨U, V, hUV, hVU, hconj_Q⟩ := hconj l hl_unit
  rw [hl_prod, Matrix.transpose_transpose] at hconj_Q
  have hneg : U * (-cliffQuad A) * V = -cliffQuad (Qᵀ * A * Q) := by
    rw [mul_neg, neg_mul, hconj_Q]
  have hpow : ∀ m : ℕ, (-cliffQuad (Qᵀ * A * Q)) ^ m = U * (-cliffQuad A) ^ m * V := by
    intro m
    induction m with
    | zero => simp [hUV]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, ← hneg]
      simp only [mul_assoc]
      rw [← mul_assoc V U, hVU, one_mul]
  rw [hpow d, LinearMap.trace_mul_comm, ← mul_assoc, hVU, one_mul]

end HouseholderClifford

end TauCeti
