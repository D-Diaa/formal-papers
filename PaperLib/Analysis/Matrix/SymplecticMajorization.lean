/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Analysis.Matrix.SymplecticEigenvalues

import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Symplectic Submatrix Interlacing, Ky Fan Partial Sums, and Symplectic Schur–Horn Supermajorization

Building on `PaperLib.Analysis.Matrix.SymplecticEigenvalues` (`Matrix.symplecticJ`,
`Matrix.williamsonDiag`, `Matrix.PosDef.symplecticEigenvalues`) and
`PaperLib.Analysis.Convex.SchurConcave` (`TauCeti.WeaklySupermajorizedBy`,
`TauCeti.IsSchurConcaveOn`), this module establishes the variational, interlacing, and majorization
theory of symplectic eigenvalues for `2n × 2n` real positive definite matrices:

1. **Symplectic diagonal average (`Matrix.symplecticDiagAvg`)**: the averaged diagonal pairing
   $\Delta_{\mathrm{symp}}(A)_i = \frac{1}{2}(A_{i,i} + A_{n+i,n+i})$, with evaluation on
   `williamsonDiag`, transpose invariance, half-trace sum identity, and positivity for `A.PosDef`.
2. **Symplectic Poincaré inequality and Williamson lower-subspace bound**: for every subspace `M` of
   dimension `2n - i`, there exist `u, v ∈ M` with `⟪u, J_n v⟫ = 1` and
   `(⟪u, A u⟫ + ⟪v, A v⟫) / 2 ≤ d_i(A)`; dually, there exists a `(2n - i)`-dimensional
   subspace `M` on which `(⟪x, A x⟫ + ⟪y, A y⟫) / 2 ≥ d_i(A)` for all `x, y ∈ M` with
   `⟪x, J_n y⟫ = 1`, with equality attained.
3. **Symplectic submatrix Cauchy lower interlacing and Bhatia–Jain bounds**: for any
   `P : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ` satisfying `Pᵀ * J_n * P = J_k`, `P.mulVec` is
   injective, `k ≤ n`, `(Pᵀ * A * P).PosDef`, `d_j(A) ≤ d_j(Pᵀ * A * P)` for all `j : Fin k`,
   `2 * ∑ j, d_j(A) ≤ (Pᵀ * A * P).trace`, and `∏ j, d_j(A)^2 ≤ (Pᵀ * A * P).det`.
4. **Symplectic Schur–Horn weak supermajorization**: `A.symplecticDiagAvg ≺^w`
   `hA.symplecticEigenvalues`, with monotone Schur-concave transfer
   `φ(d(A)) ≤ φ(Δ_symp(A))` on `[0, ∞)^n` and `(0, ∞)^n`, and an explicit `4 × 4` non-diagonal
   witness showing strict weak supermajorization without majorization.

## Main declarations

- `Matrix.symplecticDiagAvg`, `Matrix.symplecticDiagAvg_def`, `Matrix.symplecticDiagAvg_apply`,
  `Matrix.symplecticDiagAvg_williamsonDiag`, `Matrix.symplecticDiagAvg_transpose`,
  `Matrix.sum_symplecticDiagAvg_eq_half_trace`, `Matrix.PosDef.symplecticDiagAvg_pos`.
- `Matrix.PosDef.exists_symplecticJ_inner_eq_one_average_le`,
  `Matrix.PosDef.exists_subspace_finrank_eq_symplecticEigenvalues_le_average`.
- `Matrix.mulVec_injective_of_transpose_mul_symplecticJ_mul`,
  `Matrix.le_of_transpose_mul_symplecticJ_mul`, `Matrix.PosDef.transpose_mul_mul_of_symplecticJ`,
  `Matrix.PosDef.symplecticEigenvalues_le_of_transpose_mul_symplecticJ_mul`,
  `Matrix.PosDef.two_mul_sum_symplecticEigenvalues_le_trace_of_symplecticJ`,
  `Matrix.PosDef.prod_symplecticEigenvalues_sq_le_det_of_symplecticJ`.
- `Matrix.PosDef.weaklySupermajorizedBy_symplecticDiagAvg`,
  `Matrix.PosDef.le_symplecticDiagAvg_of_isSchurConcaveOn`,
  `Matrix.PosDef.le_symplecticDiagAvg_of_isSchurConcaveOn_pos`,
  `Matrix.exists_strict_symplecticDiagAvg_supermajorization_fin_two`.
-/

public section

noncomputable section

open Finset Module
open scoped BigOperators InnerProductSpace

namespace Matrix

/-! ### 1. Symplectic Diagonal Average -/

section SymplecticDiagAvg

variable {n : ℕ}

/-- The `i`-th symplectic diagonal average
`((A (Sum.inl i) (Sum.inl i) + A (Sum.inr i) (Sum.inr i)) / 2)` of a `2n × 2n` real matrix `A`. -/
def symplecticDiagAvg (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i : Fin n) : ℝ :=
  (A (Sum.inl i) (Sum.inl i) + A (Sum.inr i) (Sum.inr i)) / 2

/-- Definitional expansion of `Matrix.symplecticDiagAvg`. -/
theorem symplecticDiagAvg_def (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    A.symplecticDiagAvg =
      fun i ↦ (A (Sum.inl i) (Sum.inl i) + A (Sum.inr i) (Sum.inr i)) / 2 := by
  funext i
  rw [symplecticDiagAvg]

/-- Entrywise evaluation of `Matrix.symplecticDiagAvg`. -/
@[simp, grind =]
theorem symplecticDiagAvg_apply (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i : Fin n) :
    A.symplecticDiagAvg i = (A (Sum.inl i) (Sum.inl i) + A (Sum.inr i) (Sum.inr i)) / 2 := by
  rw [symplecticDiagAvg]

/-- The symplectic diagonal average of `williamsonDiag d` recovers `d`. -/
@[simp, grind =]
theorem symplecticDiagAvg_williamsonDiag (d : Fin n → ℝ) :
    (williamsonDiag d).symplecticDiagAvg = d := by
  ext i
  simp [symplecticDiagAvg_apply, williamsonDiag_eq_diagonal_sumElim]

/-- Transposing a matrix preserves its symplectic diagonal average. -/
@[simp, grind =]
theorem symplecticDiagAvg_transpose (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Aᵀ.symplecticDiagAvg = A.symplecticDiagAvg := by
  ext i
  simp [symplecticDiagAvg_apply]

/-- The sum of the symplectic diagonal averages of `A` equals `A.trace / 2`. -/
theorem sum_symplecticDiagAvg_eq_half_trace (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    ∑ i, A.symplecticDiagAvg i = A.trace / 2 := by
  simp only [symplecticDiagAvg_apply, ← Finset.sum_div, Finset.sum_add_distrib,
    Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]

/-- Every symplectic diagonal average of a positive definite matrix is strictly positive. -/
theorem PosDef.symplecticDiagAvg_pos {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.PosDef) (i : Fin n) : 0 < A.symplecticDiagAvg i := by
  rw [symplecticDiagAvg_apply]
  exact half_pos (add_pos hA.diag_pos hA.diag_pos)

end SymplecticDiagAvg

/-! ### 2. Symplectic Poincaré Inequality and Williamson Subspace Bounds -/

section SymplecticPoincare

private lemma inner_toEuclideanLin_mul {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (P : Matrix α β ℝ) (B : Matrix α α ℝ)
    (x y : EuclideanSpace ℝ β) :
    ⟪P.toEuclideanLin x, B.toEuclideanLin (P.toEuclideanLin y)⟫_ℝ =
      ⟪x, (Pᵀ * B * P).toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

private noncomputable def symplecticEquiv {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  have hu : IsUnit M.det := SymplecticGroup.symplectic_det hM
  LinearEquiv.ofLinearMap M.toEuclideanLin M⁻¹.toEuclideanLin
    (by
      simp only [toEuclideanLin, ← toLpLin_mul_same, Matrix.mul_nonsing_inv M hu, toLpLin_one])
    (by
      simp only [toEuclideanLin, ← toLpLin_mul_same, Matrix.nonsing_inv_mul M hu, toLpLin_one])

private lemma finrank_euclideanSpace_sum_fin (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)) = 2 * n := by
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]

private def inrZeroCoordProj {n : ℕ} (p : Fin n → Prop) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) →ₗ[ℝ] ({r : Fin n // p r} → ℝ) where
  toFun x r := x.ofLp (Sum.inr r.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def inrZeroSubmodule {n : ℕ} (p : Fin n → Prop) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  LinearMap.ker (inrZeroCoordProj p)

private lemma mem_inrZeroSubmodule {n : ℕ} (p : Fin n → Prop)
    {x : EuclideanSpace ℝ (Fin n ⊕ Fin n)} :
    x ∈ inrZeroSubmodule p ↔ ∀ r : Fin n, p r → x.ofLp (Sum.inr r) = 0 := by
  simp only [inrZeroSubmodule, LinearMap.mem_ker, funext_iff, Pi.zero_apply, Subtype.forall]
  rfl

private lemma finrank_inrZeroSubmodule {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    Module.finrank ℝ (inrZeroSubmodule p) = 2 * n - Fintype.card {r : Fin n // p r} := by
  have hsurj : Function.Surjective (inrZeroCoordProj p) := fun g ↦ by
    refine ⟨WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun r ↦ if h : p r then g ⟨r, h⟩ else 0)), ?_⟩
    ext r
    change (if h : p r.1 then g ⟨r.1, h⟩ else 0) = g r
    simp [r.2]
  rw [inrZeroSubmodule, LinearMap.finrank_ker_eq_sub_of_surjective _ hsurj,
    finrank_euclideanSpace_sum_fin, Module.finrank_fintype_fun_eq_card]

private lemma card_subtype_lt_fin {n : ℕ} (i : Fin n) :
    Fintype.card {r : Fin n // r.val < i.val} = i.val := by
  let e : {r : Fin n // r.val < i.val} ≃ Fin i.val :=
    { toFun := fun r ↦ ⟨r.1.val, r.2⟩
      invFun := fun a ↦ ⟨⟨a.val, lt_trans a.isLt i.isLt⟩, a.isLt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma card_subtype_gt_fin {n : ℕ} (i : Fin n) :
    Fintype.card {r : Fin n // i.val < r.val} = n - (i.val + 1) := by
  let e : {r : Fin n // i.val < r.val} ≃ Fin (n - (i.val + 1)) :=
    { toFun := fun r ↦ ⟨r.1.val - (i.val + 1), by have := r.1.isLt; have := r.2; omega⟩
      invFun := fun a ↦ ⟨⟨a.val + (i.val + 1), by have := a.isLt; omega⟩, by dsimp; omega⟩
      left_inv := fun r ↦ by ext; have := r.2; dsimp; omega
      right_inv := fun a ↦ by ext; dsimp; omega }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma symplecticJ_toEuclideanLin_inl {n : ℕ} (x : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (r : Fin n) : ((symplecticJ n).toEuclideanLin x).ofLp (Sum.inl r) = x.ofLp (Sum.inr r) := by
  have hx : x.ofLp = Sum.elim (x.ofLp ∘ Sum.inl) (x.ofLp ∘ Sum.inr) := by
    ext (a | a) <;> rfl
  change ((symplecticJ n) *ᵥ x.ofLp) (Sum.inl r) = x.ofLp (Sum.inr r)
  rw [hx, symplecticJ_def, fromBlocks_mulVec]
  simp

private lemma symplecticJ_toEuclideanLin_inr {n : ℕ} (x : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (r : Fin n) : ((symplecticJ n).toEuclideanLin x).ofLp (Sum.inr r) = -x.ofLp (Sum.inl r) := by
  have hx : x.ofLp = Sum.elim (x.ofLp ∘ Sum.inl) (x.ofLp ∘ Sum.inr) := by
    ext (a | a) <;> rfl
  change ((symplecticJ n) *ᵥ x.ofLp) (Sum.inr r) = -x.ofLp (Sum.inl r)
  rw [hx, symplecticJ_def, fromBlocks_mulVec]
  simp [Matrix.neg_mulVec]

private lemma symplecticJ_toEuclideanLin_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (symplecticJ n).toEuclideanLin ((symplecticJ n).toEuclideanLin x) = -x := by
  ext (r | r) <;> simp [symplecticJ_toEuclideanLin_inl, symplecticJ_toEuclideanLin_inr]

private lemma inner_symplecticJ_eq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪x, (symplecticJ n).toEuclideanLin y⟫_ℝ =
      ∑ r : Fin n, (x.ofLp (Sum.inl r) * y.ofLp (Sum.inr r) -
        x.ofLp (Sum.inr r) * y.ofLp (Sum.inl r)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    symplecticJ_toEuclideanLin_inl, symplecticJ_toEuclideanLin_inr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma inner_williamsonDiag_self_eq {n : ℕ} (d : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪x, (williamsonDiag d).toEuclideanLin x⟫_ℝ =
      ∑ r : Fin n, d r * (x.ofLp (Sum.inl r) ^ 2 + x.ofLp (Sum.inr r) ^ 2) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply,
    williamsonDiag_eq_diagonal_sumElim, mulVec_diagonal, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma norm_sq_sum_fin {n : ℕ} (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖x‖ ^ 2 = ∑ r : Fin n, (x.ofLp (Sum.inl r) ^ 2 + x.ofLp (Sum.inr r) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma exists_symplecticJ_inner_eq_one_average_le_of_le {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) (i : Fin n)
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (hM : 2 * n - i.val ≤ Module.finrank ℝ M) :
    ∃ u ∈ M, ∃ v ∈ M, ⟪u, (symplecticJ n).toEuclideanLin v⟫_ℝ = 1 ∧
      (⟪u, A.toEuclideanLin u⟫_ℝ + ⟪v, A.toEuclideanLin v⟫_ℝ) / 2 ≤
        hA.symplecticEigenvalues i := by
  set eW := symplecticEquiv hA.williamsonMatrix_mem_symplecticGroup
  set M' : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)) := M.map eW.symm.toLinearMap
  have hM' : 2 * n - i.val ≤ Module.finrank ℝ M' := by
    rwa [LinearEquiv.finrank_map_eq]
  set N := inrZeroSubmodule (fun r : Fin n ↦ i.val < r.val)
  have hN : Module.finrank ℝ N = n + i.val + 1 := by
    rw [finrank_inrZeroSubmodule, card_subtype_gt_fin]
    have := i.isLt
    omega
  set K := M' ⊓ N
  have hK : n + 1 ≤ Module.finrank ℝ K := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq M' N
    have hle : Module.finrank ℝ (M' ⊔ N : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n))) ≤
        2 * n := by
      simpa only [finrank_euclideanSpace_sum_fin] using (M' ⊔ N).finrank_le
    have := i.isLt
    dsimp only [K]
    omega
  set Jlin := (symplecticJ n).toEuclideanLin
  have hJinj : Function.Injective Jlin := fun x y hxy ↦ by
    have hsq := congrArg Jlin hxy
    simpa only [Jlin, symplecticJ_toEuclideanLin_sq, neg_inj] using hsq
  have hKJ : n + 1 ≤ Module.finrank ℝ (K.map Jlin) := by
    rw [← (Submodule.equivMapOfInjective Jlin hJinj K).finrank_eq]
    exact hK
  have hne : K ⊓ K.map Jlin ≠ ⊥ := by
    refine Submodule.inf_ne_bot_of_finrank_lt ?_
    rw [finrank_euclideanSpace_sum_fin]
    omega
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hu₀_norm : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.mpr hu₀_ne
  set u' : EuclideanSpace ℝ (Fin n ⊕ Fin n) := ‖u₀‖⁻¹ • u₀
  have hu'_norm : ‖u'‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu₀_norm]
  have hu'_L : u' ∈ K ⊓ K.map Jlin := (K ⊓ K.map Jlin).smul_mem _ hu₀_mem
  obtain ⟨hu'_K, hu'_J⟩ := Submodule.mem_inf.mp hu'_L
  obtain ⟨hu'_M', hu'_N⟩ := Submodule.mem_inf.mp hu'_K
  set v' : EuclideanSpace ℝ (Fin n ⊕ Fin n) := -Jlin u'
  have hv'_K : v' ∈ K := by
    obtain ⟨w, hwK, hwu⟩ := Submodule.mem_map.mp hu'_J
    have hvw : v' = w := by
      dsimp only [v']
      rw [← hwu]
      simp [Jlin, symplecticJ_toEuclideanLin_sq]
    exact hvw ▸ hwK
  obtain ⟨hv'_M', hv'_N⟩ := Submodule.mem_inf.mp hv'_K
  have huv_symp : ⟪u', Jlin v'⟫_ℝ = 1 := by
    have hjv : Jlin v' = u' := by simp [v', Jlin, symplecticJ_toEuclideanLin_sq]
    rw [hjv, real_inner_self_eq_norm_sq, hu'_norm, one_pow]
  have hv'_norm : ‖v'‖ ^ 2 = 1 := by
    rw [norm_sq_sum_fin, ← one_pow 2, ← hu'_norm, norm_sq_sum_fin]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [v', Jlin, symplecticJ_toEuclideanLin_inl, symplecticJ_toEuclideanLin_inr, add_comm]
  have hquad_le : ∀ x ∈ N, ∀ r : Fin n, (i.val < r.val → x.ofLp (Sum.inl r) = 0) →
      hA.symplecticEigenvalues r * (x.ofLp (Sum.inl r) ^ 2 + x.ofLp (Sum.inr r) ^ 2) ≤
        hA.symplecticEigenvalues i * (x.ofLp (Sum.inl r) ^ 2 + x.ofLp (Sum.inr r) ^ 2) := by
    intro x hxN r hxinl
    rcases le_or_gt r i with hri | hir
    · exact mul_le_mul_of_nonneg_right (hA.symplecticEigenvalues_mono hri)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · have hxinr : x.ofLp (Sum.inr r) = 0 := (mem_inrZeroSubmodule _).mp hxN r hir
      simp [hxinl hir, hxinr]
  have hu'_quad : ⟪u', (williamsonDiag hA.symplecticEigenvalues).toEuclideanLin u'⟫_ℝ ≤
      hA.symplecticEigenvalues i := by
    rw [inner_williamsonDiag_self_eq]
    calc ∑ r : Fin n, hA.symplecticEigenvalues r *
          (u'.ofLp (Sum.inl r) ^ 2 + u'.ofLp (Sum.inr r) ^ 2)
        ≤ ∑ r : Fin n, hA.symplecticEigenvalues i *
            (u'.ofLp (Sum.inl r) ^ 2 + u'.ofLp (Sum.inr r) ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ hquad_le u' hu'_N r fun hr ↦ by
            have h1 : u'.ofLp (Sum.inl r) = v'.ofLp (Sum.inr r) := by
              have hjv : u' = Jlin v' := by simp [v', Jlin, symplecticJ_toEuclideanLin_sq]
              rw [hjv, symplecticJ_toEuclideanLin_inl]
            rw [h1]
            exact (mem_inrZeroSubmodule _).mp hv'_N r hr
      _ = hA.symplecticEigenvalues i := by
          rw [← Finset.mul_sum, ← norm_sq_sum_fin, hu'_norm, one_pow, mul_one]
  have hv'_quad : ⟪v', (williamsonDiag hA.symplecticEigenvalues).toEuclideanLin v'⟫_ℝ ≤
      hA.symplecticEigenvalues i := by
    rw [inner_williamsonDiag_self_eq]
    calc ∑ r : Fin n, hA.symplecticEigenvalues r *
          (v'.ofLp (Sum.inl r) ^ 2 + v'.ofLp (Sum.inr r) ^ 2)
        ≤ ∑ r : Fin n, hA.symplecticEigenvalues i *
            (v'.ofLp (Sum.inl r) ^ 2 + v'.ofLp (Sum.inr r) ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ hquad_le v' hv'_N r fun hr ↦ by
            simp only [v', Jlin, PiLp.neg_apply, symplecticJ_toEuclideanLin_inl, neg_eq_zero]
            exact (mem_inrZeroSubmodule _).mp hu'_N r hr
      _ = hA.symplecticEigenvalues i := by
          rw [← Finset.mul_sum, ← norm_sq_sum_fin, hv'_norm, mul_one]
  refine ⟨eW u', ?_, eW v', ?_, ?_, ?_⟩
  · obtain ⟨x, hxM, hxu⟩ := Submodule.mem_map.mp hu'_M'
    simpa [← hxu] using hxM
  · obtain ⟨y, hyM, hyv⟩ := Submodule.mem_map.mp hv'_M'
    simpa [← hyv] using hyM
  · change ⟪hA.williamsonMatrix.toEuclideanLin u',
        (symplecticJ n).toEuclideanLin (hA.williamsonMatrix.toEuclideanLin v')⟫_ℝ = 1
    rw [mem_symplecticGroup_iff_inner_symplecticJ.mp hA.williamsonMatrix_mem_symplecticGroup]
    exact huv_symp
  · change (⟪hA.williamsonMatrix.toEuclideanLin u',
        A.toEuclideanLin (hA.williamsonMatrix.toEuclideanLin u')⟫_ℝ +
        ⟪hA.williamsonMatrix.toEuclideanLin v',
          A.toEuclideanLin (hA.williamsonMatrix.toEuclideanLin v')⟫_ℝ) / 2 ≤
      hA.symplecticEigenvalues i
    rw [inner_toEuclideanLin_mul, inner_toEuclideanLin_mul,
      hA.transpose_williamsonMatrix_mul_mul]
    linarith

/-- **Symplectic Poincaré inequality**: on any `(2n - i)`-dimensional subspace `M` of
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`, there exist vectors `u, v ∈ M` with `⟪u, J_n v⟫ = 1` and
`(⟪u, A u⟫ + ⟪v, A v⟫) / 2 ≤ d_i(A)`. -/
theorem PosDef.exists_symplecticJ_inner_eq_one_average_le {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) (i : Fin n)
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (hM : Module.finrank ℝ M = 2 * n - i.val) :
    ∃ u ∈ M, ∃ v ∈ M, ⟪u, (symplecticJ n).toEuclideanLin v⟫_ℝ = 1 ∧
      (⟪u, A.toEuclideanLin u⟫_ℝ + ⟪v, A.toEuclideanLin v⟫_ℝ) / 2 ≤
        hA.symplecticEigenvalues i :=
  exists_symplecticJ_inner_eq_one_average_le_of_le hA i M hM.ge

/-- **Williamson lower-subspace bound**: for every `i : Fin n`, there exists a
`(2n - i)`-dimensional subspace `M` of `EuclideanSpace ℝ (Fin n ⊕ Fin n)` on which
`d_i(A) ≤ (⟪x, A x⟫ + ⟪y, A y⟫) / 2` for all `x, y ∈ M` with `⟪x, J_n y⟫ = 1`, with equality
attained by a pair `u, v ∈ M`. -/
theorem PosDef.exists_subspace_finrank_eq_symplecticEigenvalues_le_average {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    ∃ M : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      Module.finrank ℝ M = 2 * n - i.val ∧
      (∀ x ∈ M, ∀ y ∈ M, ⟪x, (symplecticJ n).toEuclideanLin y⟫_ℝ = 1 →
        hA.symplecticEigenvalues i ≤ (⟪x, A.toEuclideanLin x⟫_ℝ + ⟪y, A.toEuclideanLin y⟫_ℝ) / 2) ∧
      (∃ u ∈ M, ∃ v ∈ M, ⟪u, (symplecticJ n).toEuclideanLin v⟫_ℝ = 1 ∧
        (⟪u, A.toEuclideanLin u⟫_ℝ + ⟪v, A.toEuclideanLin v⟫_ℝ) / 2 =
          hA.symplecticEigenvalues i) := by
  set eW := symplecticEquiv hA.williamsonMatrix_mem_symplecticGroup
  set M' := inrZeroSubmodule (fun r : Fin n ↦ r.val < i.val)
  set M : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)) := M'.map eW.toLinearMap
  have hMdim : Module.finrank ℝ M = 2 * n - i.val := by
    rw [LinearEquiv.finrank_map_eq, finrank_inrZeroSubmodule, card_subtype_lt_fin]
  refine ⟨M, hMdim, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Submodule.mem_map.mp hy
    have hxy' : ⟪x', (symplecticJ n).toEuclideanLin y'⟫_ℝ = 1 := by
      change ⟪hA.williamsonMatrix.toEuclideanLin x',
          (symplecticJ n).toEuclideanLin (hA.williamsonMatrix.toEuclideanLin y')⟫_ℝ = 1 at hxy
      rwa [mem_symplecticGroup_iff_inner_symplecticJ.mp hA.williamsonMatrix_mem_symplecticGroup]
        at hxy
    have hterm : ∀ r : Fin n,
        hA.symplecticEigenvalues i * (x'.ofLp (Sum.inl r) * y'.ofLp (Sum.inr r) -
          x'.ofLp (Sum.inr r) * y'.ofLp (Sum.inl r)) ≤
          hA.symplecticEigenvalues r * (x'.ofLp (Sum.inl r) ^ 2 + x'.ofLp (Sum.inr r) ^ 2 +
            (y'.ofLp (Sum.inl r) ^ 2 + y'.ofLp (Sum.inr r) ^ 2)) / 2 := fun r ↦ by
      rcases lt_or_ge r i with hri | hir
      · have hxr : x'.ofLp (Sum.inr r) = 0 := (mem_inrZeroSubmodule _).mp hx' r hri
        have hyr : y'.ofLp (Sum.inr r) = 0 := (mem_inrZeroSubmodule _).mp hy' r hri
        rw [hxr, hyr]
        simp only [mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        positivity [hA.symplecticEigenvalues_nonneg r]
      · have ham : x'.ofLp (Sum.inl r) * y'.ofLp (Sum.inr r) -
            x'.ofLp (Sum.inr r) * y'.ofLp (Sum.inl r) ≤
            (x'.ofLp (Sum.inl r) ^ 2 + x'.ofLp (Sum.inr r) ^ 2 +
              (y'.ofLp (Sum.inl r) ^ 2 + y'.ofLp (Sum.inr r) ^ 2)) / 2 := by
          nlinarith [sq_nonneg (x'.ofLp (Sum.inl r) - y'.ofLp (Sum.inr r)),
            sq_nonneg (x'.ofLp (Sum.inr r) + y'.ofLp (Sum.inl r))]
        have hd_le : hA.symplecticEigenvalues i ≤ hA.symplecticEigenvalues r :=
          hA.symplecticEigenvalues_mono hir
        have hpos_sum : 0 ≤ (x'.ofLp (Sum.inl r) ^ 2 + x'.ofLp (Sum.inr r) ^ 2 +
            (y'.ofLp (Sum.inl r) ^ 2 + y'.ofLp (Sum.inr r) ^ 2)) / 2 := by positivity
        calc hA.symplecticEigenvalues i * (x'.ofLp (Sum.inl r) * y'.ofLp (Sum.inr r) -
              x'.ofLp (Sum.inr r) * y'.ofLp (Sum.inl r))
            ≤ hA.symplecticEigenvalues i * ((x'.ofLp (Sum.inl r) ^ 2 + x'.ofLp (Sum.inr r) ^ 2 +
                (y'.ofLp (Sum.inl r) ^ 2 + y'.ofLp (Sum.inr r) ^ 2)) / 2) :=
              mul_le_mul_of_nonneg_left ham (hA.symplecticEigenvalues_nonneg i)
          _ ≤ hA.symplecticEigenvalues r * ((x'.ofLp (Sum.inl r) ^ 2 + x'.ofLp (Sum.inr r) ^ 2 +
                (y'.ofLp (Sum.inl r) ^ 2 + y'.ofLp (Sum.inr r) ^ 2)) / 2) :=
              mul_le_mul_of_nonneg_right hd_le hpos_sum
          _ = hA.symplecticEigenvalues r * (x'.ofLp (Sum.inl r) ^ 2 + x'.ofLp (Sum.inr r) ^ 2 +
                (y'.ofLp (Sum.inl r) ^ 2 + y'.ofLp (Sum.inr r) ^ 2)) / 2 := by ring
    change hA.symplecticEigenvalues i ≤ (⟪hA.williamsonMatrix.toEuclideanLin x',
        A.toEuclideanLin (hA.williamsonMatrix.toEuclideanLin x')⟫_ℝ +
        ⟪hA.williamsonMatrix.toEuclideanLin y',
          A.toEuclideanLin (hA.williamsonMatrix.toEuclideanLin y')⟫_ℝ) / 2
    rw [inner_toEuclideanLin_mul, inner_toEuclideanLin_mul, hA.transpose_williamsonMatrix_mul_mul,
      inner_williamsonDiag_self_eq, inner_williamsonDiag_self_eq]
    rw [inner_symplecticJ_eq] at hxy'
    calc hA.symplecticEigenvalues i
        = hA.symplecticEigenvalues i *
            ∑ r : Fin n, (x'.ofLp (Sum.inl r) * y'.ofLp (Sum.inr r) -
              x'.ofLp (Sum.inr r) * y'.ofLp (Sum.inl r)) := by rw [hxy', mul_one]
      _ = ∑ r : Fin n, hA.symplecticEigenvalues i *
            (x'.ofLp (Sum.inl r) * y'.ofLp (Sum.inr r) -
              x'.ofLp (Sum.inr r) * y'.ofLp (Sum.inl r)) := Finset.mul_sum _ _ _
      _ ≤ ∑ r : Fin n, hA.symplecticEigenvalues r *
            (x'.ofLp (Sum.inl r) ^ 2 + x'.ofLp (Sum.inr r) ^ 2 +
              (y'.ofLp (Sum.inl r) ^ 2 + y'.ofLp (Sum.inr r) ^ 2)) / 2 :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (∑ r : Fin n, hA.symplecticEigenvalues r *
              (x'.ofLp (Sum.inl r) ^ 2 + x'.ofLp (Sum.inr r) ^ 2) +
            ∑ r : Fin n, hA.symplecticEigenvalues r *
              (y'.ofLp (Sum.inl r) ^ 2 + y'.ofLp (Sum.inr r) ^ 2)) / 2 := by
          rw [← Finset.sum_div, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ by ring
  · set u' : EuclideanSpace ℝ (Fin n ⊕ Fin n) := EuclideanSpace.single (Sum.inl i) 1
    set v' : EuclideanSpace ℝ (Fin n ⊕ Fin n) := EuclideanSpace.single (Sum.inr i) 1
    have hu' : u' ∈ M' := (mem_inrZeroSubmodule _).mpr fun r _ ↦ by simp [u']
    have hv' : v' ∈ M' := (mem_inrZeroSubmodule _).mpr fun r hr ↦ by
      have hne : r ≠ i := Fin.ne_of_lt hr
      simp [v', hne]
    refine ⟨eW u', Submodule.mem_map_of_mem hu', eW v', Submodule.mem_map_of_mem hv', ?_, ?_⟩
    · change ⟪hA.williamsonMatrix.toEuclideanLin u',
          (symplecticJ n).toEuclideanLin (hA.williamsonMatrix.toEuclideanLin v')⟫_ℝ = 1
      rw [mem_symplecticGroup_iff_inner_symplecticJ.mp hA.williamsonMatrix_mem_symplecticGroup,
        inner_symplecticJ_eq]
      rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [u', v', hr])
        (fun h ↦ absurd (mem_univ _) h)]
      simp [u', v']
    · change (⟪hA.williamsonMatrix.toEuclideanLin u',
          A.toEuclideanLin (hA.williamsonMatrix.toEuclideanLin u')⟫_ℝ +
          ⟪hA.williamsonMatrix.toEuclideanLin v',
            A.toEuclideanLin (hA.williamsonMatrix.toEuclideanLin v')⟫_ℝ) / 2 =
        hA.symplecticEigenvalues i
      rw [inner_toEuclideanLin_mul, inner_toEuclideanLin_mul, hA.transpose_williamsonMatrix_mul_mul,
        inner_williamsonDiag_self_eq, inner_williamsonDiag_self_eq]
      rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [u', hr]) (fun h ↦ absurd (mem_univ _) h),
        Finset.sum_eq_single i (fun r _ hr ↦ by simp [v', hr]) (fun h ↦ absurd (mem_univ _) h)]
      simp [u', v']

end SymplecticPoincare

/-! ### 3. Symplectic Submatrix Cauchy Lower Interlacing and Bhatia–Jain Bounds -/

section SymplecticInterlacing

/-- Any matrix `P` satisfying `Pᵀ * symplecticJ n * P = symplecticJ k` has injective `mulVec`. -/
theorem mulVec_injective_of_transpose_mul_symplecticJ_mul {n k : ℕ}
    {P : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hP : Pᵀ * symplecticJ n * P = symplecticJ k) : Function.Injective P.mulVec := by
  intro x y hxy
  have hsub : P *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have hJ : (symplecticJ k) *ᵥ (x - y) = 0 := by
    calc (symplecticJ k) *ᵥ (x - y)
        = (Pᵀ * symplecticJ n * P) *ᵥ (x - y) := by rw [hP]
      _ = (Pᵀ * symplecticJ n) *ᵥ (P *ᵥ (x - y)) := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hsub, mulVec_zero]
  have hzero : x - y = 0 := by
    calc x - y = (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) *ᵥ (x - y) := (one_mulVec _).symm
      _ = (-symplecticJ k * symplecticJ k) *ᵥ (x - y) := by
          rw [Matrix.neg_mul, symplecticJ_mul_symplecticJ, neg_neg]
      _ = (-symplecticJ k) *ᵥ ((symplecticJ k) *ᵥ (x - y)) := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hJ, mulVec_zero]
  exact sub_eq_zero.mp hzero

/-- Any matrix `P : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ` satisfying
`Pᵀ * symplecticJ n * P = symplecticJ k` forces `k ≤ n`. -/
theorem le_of_transpose_mul_symplecticJ_mul {n k : ℕ}
    {P : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hP : Pᵀ * symplecticJ n * P = symplecticJ k) : k ≤ n := by
  have hinj : Function.Injective P.toEuclideanLin := fun x y hxy ↦ by
    apply WithLp.ofLp_injective 2
    apply mulVec_injective_of_transpose_mul_symplecticJ_mul hP
    exact congrArg WithLp.ofLp hxy
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_euclideanSpace_sum_fin, finrank_euclideanSpace_sum_fin] at hle
  omega

/-- Compression `Pᵀ * A * P` of a positive definite matrix `A` by a rectangular symplectic
matrix `P` (`Pᵀ * J_n * P = J_k`) is positive definite. -/
theorem PosDef.transpose_mul_mul_of_symplecticJ {n k : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    {P : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hP : Pᵀ * symplecticJ n * P = symplecticJ k) : (Pᵀ * A * P).PosDef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hA.conjTranspose_mul_mul_same (mulVec_injective_of_transpose_mul_symplecticJ_mul hP)

/-- **Symplectic Cauchy lower interlacing (Bhatia–Jain 2015, Theorem 4)**: if `A` is positive
definite and `Pᵀ * J_n * P = J_k`, then `d_j(A) ≤ d_j(Pᵀ * A * P)` for every `j : Fin k`. -/
theorem PosDef.symplecticEigenvalues_le_of_transpose_mul_symplecticJ_mul {n k : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    {P : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hP : Pᵀ * symplecticJ n * P = symplecticJ k) (j : Fin k) :
    hA.symplecticEigenvalues (Fin.castLE (le_of_transpose_mul_symplecticJ_mul hP) j) ≤
      (hA.transpose_mul_mul_of_symplecticJ hP).symplecticEigenvalues j := by
  set hB := hA.transpose_mul_mul_of_symplecticJ hP
  set i : Fin n := Fin.castLE (le_of_transpose_mul_symplecticJ_mul hP) j
  obtain ⟨M, hMdim, hMlow, -⟩ := hA.exists_subspace_finrank_eq_symplecticEigenvalues_le_average i
  set N := M.comap P.toEuclideanLin
  have hNdim : 2 * k - j.val ≤ Module.finrank ℝ N := by
    have hcodim := Submodule.finrank_add_finrank_le_finrank_comap_add_finrank P.toEuclideanLin M
    rw [finrank_euclideanSpace_sum_fin, finrank_euclideanSpace_sum_fin, hMdim] at hcodim
    change 2 * k + (2 * n - j.val) ≤ Module.finrank ℝ N + 2 * n at hcodim
    omega
  obtain ⟨u, huN, v, hvN, huv_symp, huv_le⟩ :=
    exists_symplecticJ_inner_eq_one_average_le_of_le hB j N hNdim
  have hx_symp :
      ⟪P.toEuclideanLin u, (symplecticJ n).toEuclideanLin (P.toEuclideanLin v)⟫_ℝ = 1 := by
    rwa [inner_toEuclideanLin_mul, hP]
  calc hA.symplecticEigenvalues i
      ≤ (⟪P.toEuclideanLin u, A.toEuclideanLin (P.toEuclideanLin u)⟫_ℝ +
          ⟪P.toEuclideanLin v, A.toEuclideanLin (P.toEuclideanLin v)⟫_ℝ) / 2 :=
        hMlow (P.toEuclideanLin u) huN (P.toEuclideanLin v) hvN hx_symp
    _ = (⟪u, (Pᵀ * A * P).toEuclideanLin u⟫_ℝ + ⟪v, (Pᵀ * A * P).toEuclideanLin v⟫_ℝ) / 2 := by
        rw [inner_toEuclideanLin_mul, inner_toEuclideanLin_mul]
    _ ≤ hB.symplecticEigenvalues j := huv_le

/-- **Bhatia–Jain partial trace inequality (Theorem 5(i))**: for positive definite `A` and
`Pᵀ * J_n * P = J_k`, the sum of the `k` smallest symplectic eigenvalues satisfies
`2 * ∑ j : Fin k, d_j(A) ≤ (Pᵀ * A * P).trace`. -/
theorem PosDef.two_mul_sum_symplecticEigenvalues_le_trace_of_symplecticJ {n k : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    {P : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hP : Pᵀ * symplecticJ n * P = symplecticJ k) :
    2 * ∑ j : Fin k, hA.symplecticEigenvalues
        (Fin.castLE (le_of_transpose_mul_symplecticJ_mul hP) j) ≤
      (Pᵀ * A * P).trace := by
  have hsum : 2 * ∑ j : Fin k, hA.symplecticEigenvalues
        (Fin.castLE (le_of_transpose_mul_symplecticJ_mul hP) j) ≤
      2 * ∑ j : Fin k, (hA.transpose_mul_mul_of_symplecticJ hP).symplecticEigenvalues j :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦
        hA.symplecticEigenvalues_le_of_transpose_mul_symplecticJ_mul hP j)
      two_pos.le
  exact hsum.trans
    (hA.transpose_mul_mul_of_symplecticJ hP).two_mul_sum_symplecticEigenvalues_le_trace

/-- **Bhatia–Jain partial determinant inequality (Theorem 5(ii))**: for positive definite `A` and
`Pᵀ * J_n * P = J_k`, `∏ j : Fin k, d_j(A)^2 ≤ (Pᵀ * A * P).det`. -/
theorem PosDef.prod_symplecticEigenvalues_sq_le_det_of_symplecticJ {n k : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    {P : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hP : Pᵀ * symplecticJ n * P = symplecticJ k) :
    ∏ j : Fin k, hA.symplecticEigenvalues
        (Fin.castLE (le_of_transpose_mul_symplecticJ_mul hP) j) ^ 2 ≤
      (Pᵀ * A * P).det := by
  have hprod : ∏ j : Fin k, hA.symplecticEigenvalues
        (Fin.castLE (le_of_transpose_mul_symplecticJ_mul hP) j) ^ 2 ≤
      ∏ j : Fin k, (hA.transpose_mul_mul_of_symplecticJ hP).symplecticEigenvalues j ^ 2 := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ sq_nonneg _) fun j _ ↦ ?_
    exact pow_le_pow_left₀ (hA.symplecticEigenvalues_nonneg _)
      (hA.symplecticEigenvalues_le_of_transpose_mul_symplecticJ_mul hP j) 2
  exact hprod.trans_eq
    (hA.transpose_mul_mul_of_symplecticJ hP).det_eq_prod_symplecticEigenvalues_sq.symm

end SymplecticInterlacing

/-! ### 4. Symplectic Schur–Horn Weak Supermajorization -/

section SymplecticSchurHorn

private def coordSelectMatrix {n k : ℕ} (f : Fin k → Fin n) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = f j then 1 else 0

private lemma coordSelectMatrix_transpose_mul_self {n k : ℕ} {f : Fin k → Fin n}
    (hf : Function.Injective f) : (coordSelectMatrix f)ᵀ * coordSelectMatrix f = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, transpose_apply, coordSelectMatrix, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (f j₁)]
  · by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h, hf.ne h]
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma blockCoordSelect_symplecticJ {n k : ℕ} {f : Fin k → Fin n}
    (hf : Function.Injective f) :
    let E := coordSelectMatrix f
    let P := Matrix.fromBlocks E 0 0 E
    Pᵀ * symplecticJ n * P = symplecticJ k := by
  intro E P
  have hE : Eᵀ * E = 1 := coordSelectMatrix_transpose_mul_self hf
  simp only [P, symplecticJ_def, fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add,
    transpose_zero, neg_zero, hE]

private lemma diag_coordSelect_mul {n k : ℕ} (f : Fin k → Fin n)
    (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin k) :
    ((coordSelectMatrix f)ᵀ * B * coordSelectMatrix f) j j = B (f j) (f j) := by
  simp only [Matrix.mul_apply, transpose_apply, coordSelectMatrix, of_apply]
  rw [Finset.sum_eq_single (f j) (fun b _ hb ↦ by simp [hb])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, mul_one]
  rw [Finset.sum_eq_single (f j) (fun a _ ha ↦ by simp [ha])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma trace_blockCoordSelect_mul {n k : ℕ} (f : Fin k → Fin n)
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    ((Matrix.fromBlocks (coordSelectMatrix f) 0 0 (coordSelectMatrix f))ᵀ * A *
      Matrix.fromBlocks (coordSelectMatrix f) 0 0 (coordSelectMatrix f)).trace =
      2 * ∑ j : Fin k, A.symplecticDiagAvg (f j) := by
  have hA_eq : A = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
    (fromBlocks_toBlocks A).symm
  have hprod : (Matrix.fromBlocks (coordSelectMatrix f) 0 0 (coordSelectMatrix f))ᵀ * A *
        Matrix.fromBlocks (coordSelectMatrix f) 0 0 (coordSelectMatrix f) =
      Matrix.fromBlocks ((coordSelectMatrix f)ᵀ * A.toBlocks₁₁ * coordSelectMatrix f)
        ((coordSelectMatrix f)ᵀ * A.toBlocks₁₂ * coordSelectMatrix f)
        ((coordSelectMatrix f)ᵀ * A.toBlocks₂₁ * coordSelectMatrix f)
        ((coordSelectMatrix f)ᵀ * A.toBlocks₂₂ * coordSelectMatrix f) := by
    conv_lhs => rw [hA_eq]
    simp only [fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, transpose_zero]
  rw [hprod, Matrix.trace, Fintype.sum_sum_type]
  simp only [Matrix.diag_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂, diag_coordSelect_mul]
  simp only [toBlocks₁₁, toBlocks₂₂, of_apply, ← Finset.sum_add_distrib, Finset.mul_sum,
    symplecticDiagAvg_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma prefixSum_eq_sum_fin_castLE {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    TauCeti.prefixSum k x = ∑ j : Fin k, x (Fin.castLE hk j) := by
  rw [TauCeti.prefixSum_def]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Symplectic Schur–Horn weak supermajorization (Bhatia–Jain 2020, Theorem 3)**: for every
`2n × 2n` real positive definite matrix `A`, `A.symplecticDiagAvg ≺^w hA.symplecticEigenvalues`. -/
theorem PosDef.weaklySupermajorizedBy_symplecticDiagAvg {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    TauCeti.WeaklySupermajorizedBy A.symplecticDiagAvg hA.symplecticEigenvalues := by
  rw [TauCeti.weaklySupermajorizedBy_def]
  intro m
  rw [← TauCeti.prefixSum_min m, ← TauCeti.prefixSum_min m (TauCeti.incSort _),
    TauCeti.incSort_eq_self_of_monotone hA.symplecticEigenvalues_mono]
  set k : ℕ := min m n
  have hk : k ≤ n := min_le_right m n
  set σ : Equiv.Perm (Fin n) := Tuple.sort A.symplecticDiagAvg
  set f : Fin k → Fin n := fun j ↦ σ (Fin.castLE hk j)
  have hf : Function.Injective f := σ.injective.comp (Fin.castLE_injective hk)
  set P := Matrix.fromBlocks (coordSelectMatrix f) 0 0 (coordSelectMatrix f)
  have hP : Pᵀ * symplecticJ n * P = symplecticJ k := blockCoordSelect_symplecticJ hf
  have htr := hA.two_mul_sum_symplecticEigenvalues_le_trace_of_symplecticJ hP
  rw [trace_blockCoordSelect_mul f A] at htr
  have hcast : ∀ j : Fin k,
      Fin.castLE (le_of_transpose_mul_symplecticJ_mul hP) j = Fin.castLE hk j :=
    fun _ ↦ Fin.ext rfl
  simp_rw [hcast] at htr
  rw [prefixSum_eq_sum_fin_castLE hk hA.symplecticEigenvalues,
    prefixSum_eq_sum_fin_castLE hk (TauCeti.incSort A.symplecticDiagAvg)]
  have hinc : ∑ j : Fin k, TauCeti.incSort A.symplecticDiagAvg (Fin.castLE hk j) =
      ∑ j : Fin k, A.symplecticDiagAvg (f j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.incSort_def]
    rfl
  linarith

/-- **Symplectic Schur–Horn transfer on `[0, ∞)^n`**: for every function `φ : (Fin n → ℝ) → ℝ`
that is Schur-concave and coordinatewise monotone on `{x | ∀ i, 0 ≤ x i}`,
`φ hA.symplecticEigenvalues ≤ φ A.symplecticDiagAvg`. -/
theorem PosDef.le_symplecticDiagAvg_of_isSchurConcaveOn {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    {φ : (Fin n → ℝ) → ℝ} (hφ : TauCeti.IsSchurConcaveOn {x | ∀ i, 0 ≤ x i} φ)
    (hmono : MonotoneOn φ {x | ∀ i, 0 ≤ x i}) :
    φ hA.symplecticEigenvalues ≤ φ A.symplecticDiagAvg :=
  hφ.le_of_weaklySupermajorizedBy_nonneg hmono (fun i ↦ (hA.symplecticDiagAvg_pos i).le)
    hA.symplecticEigenvalues_nonneg hA.weaklySupermajorizedBy_symplecticDiagAvg

/-- **Symplectic Schur–Horn transfer on `(0, ∞)^n`**: for every function `φ : (Fin n → ℝ) → ℝ`
that is Schur-concave and coordinatewise monotone on `{x | ∀ i, 0 < x i}`,
`φ hA.symplecticEigenvalues ≤ φ A.symplecticDiagAvg`. -/
theorem PosDef.le_symplecticDiagAvg_of_isSchurConcaveOn_pos {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    {φ : (Fin n → ℝ) → ℝ} (hφ : TauCeti.IsSchurConcaveOn {x | ∀ i, 0 < x i} φ)
    (hmono : MonotoneOn φ {x | ∀ i, 0 < x i}) :
    φ hA.symplecticEigenvalues ≤ φ A.symplecticDiagAvg :=
  hφ.le_of_weaklySupermajorizedBy_pos hmono hA.symplecticDiagAvg_pos
    hA.symplecticEigenvalues_pos hA.weaklySupermajorizedBy_symplecticDiagAvg

/-- **Non-vacuity and strict supermajorization witness on `Fin 2 ⊕ Fin 2`**: there exists a
non-diagonal positive definite matrix `A` not commuting with `symplecticJ 2` such that
`A.symplecticDiagAvg ≺^w hA.symplecticEigenvalues` holds strictly (without majorization). -/
theorem exists_strict_symplecticDiagAvg_supermajorization_fin_two :
    ∃ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hA : A.PosDef),
      ¬ A.IsDiag ∧ ¬ Commute A (symplecticJ 2) ∧
        TauCeti.WeaklySupermajorizedBy A.symplecticDiagAvg hA.symplecticEigenvalues ∧
        ¬ TauCeti.MajorizedBy A.symplecticDiagAvg hA.symplecticEigenvalues := by
  obtain ⟨A, hA, hndiag, hncomm, _, _, hstrict⟩ := exists_nondiag_not_commute_symplecticJ_fin_two
  refine ⟨A, hA, hndiag, hncomm, hA.weaklySupermajorizedBy_symplecticDiagAvg, fun hmaj ↦ ?_⟩
  have hsum := hmaj.sum_eq
  rw [sum_symplecticDiagAvg_eq_half_trace] at hsum
  linarith

end SymplecticSchurHorn

end Matrix
