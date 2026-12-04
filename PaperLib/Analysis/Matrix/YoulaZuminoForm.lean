/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.RealSchur
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Skew-Symmetric 2-Plane Spectral Decomposition and Youla–Zumino Real Normal Form

Real orthogonal 2-plane spectral decomposition for finite-dimensional skew-adjoint operators and
real skew-symmetric matrices (Youla–Zumino normal form), block-skew canonical matrix API,
complex-structure factorization, singular values, and best even-rank Frobenius approximations.

## Main declarations

- **Block skew**: `Matrix.blockDiscMatrix`, `Matrix.blockDiscMatrix_def`,
  `Matrix.blockDiscMatrix_apply`, `Matrix.blockDiscMatrix_transpose`,
  `Matrix.blockDiscMatrix_mul_blockDiscMatrix`, `Matrix.blockDiscMatrix_transpose_mul_self`,
  `Matrix.dotProduct_blockDiscMatrix_mulVec`, `Matrix.canonicalDiscMatrix`,
  `Matrix.canonicalDiscMatrix_def`, `Matrix.canonicalDiscMatrix_transpose`,
  `Matrix.canonicalDiscMatrix_mul_self_neg`, `Matrix.det_canonicalDiscMatrix`,
  `Matrix.canonicalDiscMatrix_mem_orthogonalGroup`.
- **`LinearMap` spectral**: `LinearMap.adjoint_eq_neg_iff_inner_skew`,
  `LinearMap.inner_self_eq_zero_of_inner_skew`, `LinearMap.isSymmetric_neg_comp_self`,
  `LinearMap.inner_neg_comp_self_eq_norm_sq`, `LinearMap.mem_eigenspace_neg_comp_self_map`,
  `LinearMap.exists_orthonormal_pairs_of_isSkewAdjoint`,
  `LinearMap.exists_orthonormal_pairs_on_eigenspace_of_pos`.
- **Normal form & optimality**: `Matrix.exists_skewSymmetricNormalForm`,
  `Matrix.exists_orthogonal_skewSymmetricNormalForm`, `Matrix.exists_discFactorization`,
  `Matrix.singularValues_eq_of_skewSymmetricNormalForm`,
  `Matrix.isLeast_frobenius_norm_sub_even_rank_of_skewSymmetricNormalForm`,
  `Matrix.isLeast_frobenius_norm_sub_even_rank_of_skewSymmetric`.
- **Witnesses**: `Matrix.exists_skewSymmetricNormalForm_rotGen2`,
  `LinearMap.not_exists_odd_rank_skewSymmetric`, `Matrix.even_rank_of_transpose_eq_neg`,
  `Matrix.not_exists_odd_rank_of_transpose_eq_neg`,
  `Matrix.exists_not_skewSymmetricNormalForm_fin_two`.
-/

public section
noncomputable section
open scoped InnerProductSpace

/-! ### 1. Block-Diagonal $2 \times 2$ Skew-Symmetric Normal-Form Matrices -/

namespace Matrix

private def blockDiscEquiv (k : ℕ) : Fin 2 × Fin k ≃ Fin (2 * k) :=
  ⟨fun p ↦ ⟨2 * p.2.1 + p.1.1, by omega⟩, fun r ↦ (⟨r.1 % 2, Nat.mod_lt _ two_pos⟩,
    ⟨r.1 / 2, by omega⟩), fun _ ↦ by ext <;> dsimp <;> omega, fun _ ↦ by ext; dsimp; omega⟩

/-- The `(2k) × (2k)` block-diagonal skew-symmetric matrix with `i`-th `2 × 2` diagonal block
`ω i • Matrix.rotGen2 (-1)`. -/
def blockDiscMatrix {k : ℕ} (ω : Fin k → ℝ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun r c ↦ if r.1 / 2 = c.1 / 2 then (ω ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩ •
    rotGen2 (-1)) ⟨r.1 % 2, Nat.mod_lt _ two_pos⟩ ⟨c.1 % 2, Nat.mod_lt _ two_pos⟩ else 0

/-- Definitional expansion of `Matrix.blockDiscMatrix`. -/
theorem blockDiscMatrix_def {k : ℕ} (ω : Fin k → ℝ) :
    blockDiscMatrix ω = Matrix.of fun r c ↦ if r.1 / 2 = c.1 / 2 then (ω ⟨r.1 / 2,
      Nat.div_lt_of_lt_mul r.2⟩ • rotGen2 (-1)) ⟨r.1 % 2, Nat.mod_lt _ two_pos⟩
      ⟨c.1 % 2, Nat.mod_lt _ two_pos⟩ else 0 := by rfl

/-- Entrywise formula for `Matrix.blockDiscMatrix`. -/
@[simp, grind =] theorem blockDiscMatrix_apply {k : ℕ} (ω : Fin k → ℝ) (r c : Fin (2 * k)) :
    blockDiscMatrix ω r c = if r.1 / 2 = c.1 / 2 then (ω ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩ •
      rotGen2 (-1)) ⟨r.1 % 2, Nat.mod_lt _ two_pos⟩ ⟨c.1 % 2, Nat.mod_lt _ two_pos⟩ else 0 := by rfl

private lemma blockDiscMatrix_sub {k : ℕ} (ω₁ ω₂ : Fin k → ℝ) :
    blockDiscMatrix ω₁ - blockDiscMatrix ω₂ = blockDiscMatrix (fun i ↦ ω₁ i - ω₂ i) := by
  ext r c; simp only [Matrix.sub_apply, blockDiscMatrix_apply]; split_ifs <;> simp [sub_mul]

private lemma blockDiscMatrix_mulVec_equiv {k : ℕ} (ω : Fin k → ℝ) (y : Fin (2 * k) → ℝ)
    (a : Fin 2) (i : Fin k) : (blockDiscMatrix ω *ᵥ y) (blockDiscEquiv k (a, i)) = if a = 0 then
      ω i * y (blockDiscEquiv k (1, i)) else -(ω i * y (blockDiscEquiv k (0, i))) := by
  rw [mulVec, dotProduct, ← (blockDiscEquiv k).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Fintype.sum_eq_single i fun j hji ↦ by rw [Fin.sum_univ_two]; simp [blockDiscMatrix_apply,
      show ∀ b : Fin 2, (blockDiscEquiv k (a, i)).1 / 2 ≠ (blockDiscEquiv k (b, j)).1 / 2 from
        fun b ↦ by dsimp [blockDiscEquiv]; have := Fin.val_ne_of_ne hji.symm; omega]]
  have hd (x : Fin 2) : (blockDiscEquiv k (x, i)).1 / 2 = i.1 := by dsimp [blockDiscEquiv]; omega
  have hm (x : Fin 2) : (blockDiscEquiv k (x, i)).1 % 2 = x.1 := by dsimp [blockDiscEquiv]; omega
  have hblk (a' b : Fin 2) : blockDiscMatrix ω (blockDiscEquiv k (a', i))
      (blockDiscEquiv k (b, i)) = (ω i • rotGen2 (-1)) a' b := by
    simp only [blockDiscMatrix_apply, hd, hm, ↓reduceIte, Fin.eta]
  rw [Fin.sum_univ_two]; fin_cases a <;> dsimp <;> simp only [hblk, Matrix.smul_apply, smul_eq_mul,
    rotGen2_zero_zero, rotGen2_zero_one, rotGen2_one_zero, rotGen2_one_one, mul_zero, zero_mul,
    zero_add, add_zero, mul_neg, mul_one, neg_neg, neg_mul]

/-- `Matrix.blockDiscMatrix ω` is skew-symmetric. -/
@[simp] theorem blockDiscMatrix_transpose {k : ℕ} (ω : Fin k → ℝ) :
    (blockDiscMatrix ω)ᵀ = -blockDiscMatrix ω := by
  ext r c; simp only [transpose_apply, Matrix.neg_apply, blockDiscMatrix_apply, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs with h1
  · have ht := congrFun (congrFun (rotGen2_transpose (-1)) ⟨c.1 % 2, Nat.mod_lt _ two_pos⟩)
      ⟨r.1 % 2, Nat.mod_lt _ two_pos⟩
    simp only [transpose_apply, Matrix.neg_apply] at ht
    rw [show (⟨c.1 / 2, Nat.div_lt_of_lt_mul c.2⟩ : Fin k) = ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
      from Fin.ext h1, ht]; ring
  all_goals first | exact neg_zero.symm | omega

/-- Product of two `Matrix.blockDiscMatrix` matrices of the same block count. -/
theorem blockDiscMatrix_mul_blockDiscMatrix {k : ℕ} (ω₁ ω₂ : Fin k → ℝ) :
    blockDiscMatrix ω₁ * blockDiscMatrix ω₂ = -diagonal fun j : Fin (2 * k) ↦
      ω₁ ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩ * ω₂ ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩ := by
  have hmv (y : Fin (2 * k) → ℝ) : (blockDiscMatrix ω₁ * blockDiscMatrix ω₂) *ᵥ y =
      (-diagonal fun j : Fin (2 * k) ↦ ω₁ ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩ *
        ω₂ ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩) *ᵥ y := by
    ext r; obtain ⟨⟨a, i⟩, rfl⟩ := (blockDiscEquiv k).surjective r
    rw [← mulVec_mulVec, blockDiscMatrix_mulVec_equiv, neg_mulVec, Pi.neg_apply, mulVec_diagonal]
    have hd (x : Fin 2) : (blockDiscEquiv k (x, i)).1 / 2 = i.1 := by dsimp [blockDiscEquiv]; omega
    fin_cases a <;> dsimp <;> simp only [blockDiscMatrix_mulVec_equiv, Fin.isValue, ↓reduceIte,
      one_ne_zero, hd, Fin.eta] <;> ring
  ext r c; have h := congrFun (hmv (Pi.single c 1)) r
  rwa [mulVec_single_one, mulVec_single_one] at h

/-- Gram product `(blockDiscMatrix ω)ᵀ * blockDiscMatrix ω` is diagonal with `ω (j / 2) ^ 2`. -/
theorem blockDiscMatrix_transpose_mul_self {k : ℕ} (ω : Fin k → ℝ) :
    (blockDiscMatrix ω)ᵀ * blockDiscMatrix ω =
      diagonal fun j : Fin (2 * k) ↦ ω ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩ ^ 2 := by
  rw [blockDiscMatrix_transpose, Matrix.neg_mul, blockDiscMatrix_mul_blockDiscMatrix, neg_neg]
  simp_rw [sq]

/-- Symplectic bilinear pairing `dotProduct x (blockDiscMatrix ω *ᵥ y)` over the `k` blocks. -/
theorem dotProduct_blockDiscMatrix_mulVec {k : ℕ} (ω : Fin k → ℝ) (x y : Fin (2 * k) → ℝ) :
    dotProduct x (blockDiscMatrix ω *ᵥ y) = ∑ i : Fin k, ω i * (x ⟨2 * i.1, by omega⟩ *
      y ⟨2 * i.1 + 1, by omega⟩ - x ⟨2 * i.1 + 1, by omega⟩ * y ⟨2 * i.1, by omega⟩) := by
  rw [dotProduct, ← (blockDiscEquiv k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockDiscMatrix_mulVec_equiv, blockDiscMatrix_mulVec_equiv]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, blockDiscEquiv, Equiv.coe_fn_mk, Fin.val_zero,
    add_zero, Fin.val_one]; ring

/-- The canonical `(2k) × (2k)` skew-symmetric complex-structure matrix. -/
def canonicalDiscMatrix (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := blockDiscMatrix fun _ ↦ 1

/-- Definitional expansion of `Matrix.canonicalDiscMatrix`. -/
theorem canonicalDiscMatrix_def (k : ℕ) :
    canonicalDiscMatrix k = blockDiscMatrix fun _ ↦ 1 := by rfl

/-- `Matrix.canonicalDiscMatrix k` is skew-symmetric. -/
@[simp] theorem canonicalDiscMatrix_transpose (k : ℕ) :
    (canonicalDiscMatrix k)ᵀ = -canonicalDiscMatrix k := blockDiscMatrix_transpose _

/-- Squaring `Matrix.canonicalDiscMatrix k` gives `-1`. -/
theorem canonicalDiscMatrix_mul_self_neg (k : ℕ) :
    canonicalDiscMatrix k * canonicalDiscMatrix k = -1 := by
  rw [canonicalDiscMatrix_def, blockDiscMatrix_mul_blockDiscMatrix]; simp [diagonal_one]

/-- Determinant of `Matrix.canonicalDiscMatrix k` is `1`. -/
@[simp] theorem det_canonicalDiscMatrix (k : ℕ) : (canonicalDiscMatrix k).det = 1 := by
  rw [show canonicalDiscMatrix k = reindex (blockDiscEquiv k) (blockDiscEquiv k)
      (blockDiagonal fun _ : Fin k ↦ rotGen2 (-1)) by
    ext r c; simp only [canonicalDiscMatrix_def, blockDiscMatrix_apply, reindex_apply,
      submatrix_apply, blockDiagonal_apply, blockDiscEquiv, Equiv.coe_fn_symm_mk, Fin.ext_iff]
    split_ifs <;> simp, det_reindex_self, det_blockDiagonal]
  exact Finset.prod_eq_one fun i _ ↦ by rw [det_fin_two]; simp

/-- `Matrix.canonicalDiscMatrix k` belongs to the orthogonal group. -/
theorem canonicalDiscMatrix_mem_orthogonalGroup (k : ℕ) :
    canonicalDiscMatrix k ∈ orthogonalGroup (Fin (2 * k)) ℝ := by
  rw [mem_orthogonalGroup_iff, canonicalDiscMatrix_transpose, Matrix.mul_neg,
    canonicalDiscMatrix_mul_self_neg, neg_neg]

end Matrix

/-! ### 2. Skew-Adjoint `LinearMap` 2-Plane Spectral Decomposition -/

namespace LinearMap

section SkewAdjointBasic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real linear operator satisfies `T.adjoint = -T` iff `⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ`. -/
theorem adjoint_eq_neg_iff_inner_skew [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) :
    T.adjoint = -T ↔ ∀ x y : E, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ := by
  rw [eq_comm, eq_adjoint_iff]; refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have := h x y; rw [LinearMap.neg_apply, inner_neg_left] at this; linarith
  · rw [LinearMap.neg_apply, inner_neg_left, h x y, neg_neg]

/-- Every real skew-adjoint operator satisfies `⟪T x, x⟫_ℝ = 0`. -/
theorem inner_self_eq_zero_of_inner_skew {T : E →ₗ[ℝ] E} (hT : ∀ x y : E, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ)
    (x : E) : ⟪T x, x⟫_ℝ = 0 := by have := hT x x; rw [real_inner_comm] at this ⊢; linarith

/-- If `T` is skew-adjoint, then `-(T ∘ₗ T)` is symmetric (`LinearMap.IsSymmetric`). -/
theorem isSymmetric_neg_comp_self {T : E →ₗ[ℝ] E} (hT : ∀ x y : E, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) :
    (-(T ∘ₗ T)).IsSymmetric := fun x y ↦ by
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_left, inner_neg_right, hT,
    neg_neg]

/-- For a skew-adjoint operator `T`, `⟪(-(T ∘ₗ T)) x, x⟫_ℝ = ‖T x‖ ^ 2`. -/
theorem inner_neg_comp_self_eq_norm_sq {T : E →ₗ[ℝ] E} (hT : ∀ x y : E, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ)
    (x : E) : ⟪(-(T ∘ₗ T)) x, x⟫_ℝ = ‖T x‖ ^ 2 := by
  rw [LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_left, hT, neg_neg,
    real_inner_self_eq_norm_sq]

/-- Every eigenspace of `-(T ∘ₗ T)` is `T`-invariant. -/
theorem mem_eigenspace_neg_comp_self_map {T : E →ₗ[ℝ] E} {μ : ℝ} {x : E}
    (hx : x ∈ Module.End.eigenspace (-(T ∘ₗ T)) μ) : T x ∈ Module.End.eigenspace (-(T ∘ₗ T)) μ := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  simp only [LinearMap.neg_apply, LinearMap.comp_apply] at hx ⊢; rw [← map_neg, hx, map_smul]

end SkewAdjointBasic

section SkewAdjointEigenspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma extract_skew_two_plane {T : E →ₗ[ℝ] E}
    (hT : ∀ x y : E, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) {μ : ℝ} (hμ : 0 < μ) {u : E}
    (hu_norm : ‖u‖ = 1) (hu_eig : -(T (T u)) = μ • u) :
    let ω := √μ; let q₁ := u; let q₂ := -(ω⁻¹) • T u
    0 < ω ∧ Orthonormal ℝ ![q₁, q₂] ∧ (T q₁ = -ω • q₂ ∧ T q₂ = ω • q₁) ∧
      (∀ w ∈ (Submodule.span ℝ {q₁, q₂})ᗮ, T w ∈ (Submodule.span ℝ {q₁, q₂})ᗮ) ∧
      Module.finrank ℝ (Submodule.span ℝ {q₁, q₂})ᗮ + 2 = Module.finrank ℝ E := by
  intro ω q₁ q₂
  have hω : 0 < ω := Real.sqrt_pos.mpr hμ; have hω_sq : ω ^ 2 = μ := Real.sq_sqrt hμ.le
  have hTu_sq : ‖T u‖ ^ 2 = μ := by
    rw [← inner_neg_comp_self_eq_norm_sq hT u, LinearMap.neg_apply, LinearMap.comp_apply, hu_eig,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]; simp
  have hq₂_norm : ‖q₂‖ = 1 := (sq_eq_one_iff.mp (by dsimp only [q₂]; rw [norm_smul, norm_neg,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hω), mul_pow, inv_pow, hTu_sq, hω_sq,
    inv_mul_cancel₀ hμ.ne'])).resolve_right (by linarith [norm_nonneg q₂])
  have hq₁₂ : ⟪q₁, q₂⟫_ℝ = 0 := by dsimp only [q₁, q₂]; rw [inner_smul_right, real_inner_comm,
    inner_self_eq_zero_of_inner_skew hT u, mul_zero]
  have horth : Orthonormal ℝ ![q₁, q₂] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      simp [q₁, hu_norm, hq₂_norm, hq₁₂, real_inner_comm q₂ q₁ ▸ hq₁₂]
  have hTq₁ : T q₁ = -ω • q₂ := by simp [q₁, q₂, smul_smul, mul_inv_cancel₀ hω.ne']
  have hTq₂ : T q₂ = ω • q₁ := by dsimp only [q₁, q₂]; rw [map_smul, neg_smul, ← smul_neg, hu_eig,
    smul_smul, ← hω_sq, sq, ← mul_assoc, inv_mul_cancel₀ hω.ne', one_mul]
  refine ⟨hω, horth, ⟨hTq₁, hTq₂⟩, fun w hw v hv ↦ ?_, ?_⟩
  · rw [Submodule.mem_span_pair] at hv; obtain ⟨a, b, rfl⟩ := hv
    have hwq (v) (hv : v ∈ ({q₁, q₂} : Set E)) : ⟪w, v⟫_ℝ = 0 :=
      real_inner_comm v w ▸ hw v (Submodule.subset_span hv)
    rw [real_inner_comm, hT, map_add, map_smul, map_smul, hTq₁, hTq₂]
    simp [inner_add_right, inner_smul_right, hwq q₁ (Set.mem_insert _ _),
      hwq q₂ (Set.mem_insert_of_mem _ rfl)]
  · have h2 : Module.finrank ℝ (Submodule.span ℝ {q₁, q₂}) = 2 := by
      rw [show Submodule.span ℝ {q₁, q₂} = Submodule.span ℝ (Set.range ![q₁, q₂]) from congrArg _
        (by ext x; simp [or_comm]), finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
    have := (Submodule.span ℝ {q₁, q₂}).finrank_add_finrank_orthogonal; omega

private lemma orthonormal_cons_pairs {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m' : ℕ} {q₁₀ q₂₀ : F} (horth2 : Orthonormal ℝ ![q₁₀, q₂₀])
    {q₁' q₂' : Fin m' → (Submodule.span ℝ {q₁₀, q₂₀})ᗮ}
    (horth' : Orthonormal ℝ (Sum.elim q₁' q₂')) : Orthonormal ℝ
      (Sum.elim (Fin.cons q₁₀ fun i ↦ (q₁' i : F)) (Fin.cons q₂₀ fun i ↦ (q₂' i : F))) := by
  let e : Fin 2 ⊕ (Fin m' ⊕ Fin m') ≃ Fin (m' + 1) ⊕ Fin (m' + 1) :=
    ⟨Sum.elim (fun a ↦ if a = 0 then Sum.inl 0 else Sum.inr 0) (Sum.map Fin.succ Fin.succ),
     Sum.elim (Fin.cons (Sum.inl 0) fun i ↦ Sum.inr (.inl i))
       (Fin.cons (Sum.inl 1) fun i ↦ Sum.inr (.inr i)),
     by rintro (a | (i | i)) <;> [fin_cases a <;> rfl; rfl; rfl],
     by rintro (i | i) <;> induction i using Fin.cases <;> simp⟩
  have helim : Orthonormal ℝ (Sum.elim ![q₁₀, q₂₀] fun x ↦ (Sum.elim q₁' q₂' x).1) := by
    have hm (a : Fin 2) : ![q₁₀, q₂₀] a ∈ Submodule.span ℝ {q₁₀, q₂₀} := by
      fin_cases a <;> exact Submodule.subset_span (by simp)
    rw [orthonormal_iff_ite]; rintro (a | x) (b | y)
    · simpa using orthonormal_iff_ite.mp horth2 a b
    · simpa using (Sum.elim q₁' q₂' y).2 _ (hm a)
    · simpa [real_inner_comm] using (Sum.elim q₁' q₂' x).2 _ (hm b)
    · simpa using orthonormal_iff_ite.mp horth' x y
  convert helim.comp e.symm e.symm.injective; ext (i | i) <;> induction i using Fin.cases <;> rfl

private lemma mem_orthogonal_span_pair_proj {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {q₁₀ q₂₀ : F} (horth2 : Orthonormal ℝ ![q₁₀, q₂₀]) (x : F) :
    x - ⟪q₁₀, x⟫_ℝ • q₁₀ - ⟪q₂₀, x⟫_ℝ • q₂₀ ∈ (Submodule.span ℝ {q₁₀, q₂₀})ᗮ := by
  have h12 : ⟪q₁₀, q₂₀⟫_ℝ = 0 := by simpa using horth2.2 (by decide : (0 : Fin 2) ≠ 1)
  have h21 : ⟪q₂₀, q₁₀⟫_ℝ = 0 := real_inner_comm q₂₀ q₁₀ ▸ h12
  intro v hv; rw [Submodule.mem_span_pair] at hv; obtain ⟨a, b, rfl⟩ := hv
  simp only [inner_add_left, inner_smul_left, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, show ‖q₁₀‖ = 1 by simpa using horth2.norm_eq_one 0,
    show ‖q₂₀‖ = 1 by simpa using horth2.norm_eq_one 1, h12, h21]; ring

private lemma exists_orthonormal_pairs_of_isSkewAdjoint_aux :
    ∀ n : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (T : E →ₗ[ℝ] E), (∀ x y : E, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) → Module.finrank ℝ E ≤ n →
      ∃ (k : ℕ) (ω : Fin k → ℝ) (q₁ q₂ : Fin k → E),
        (∀ i, 0 < ω i) ∧ Antitone ω ∧ Orthonormal ℝ (Sum.elim q₁ q₂) ∧
        (∀ i, T (q₁ i) = -(ω i) • q₂ i ∧ T (q₂ i) = (ω i) • q₁ i) ∧
        (∀ x, T x = ∑ i : Fin k, ω i • (⟪q₂ i, x⟫_ℝ • q₁ i - ⟪q₁ i, x⟫_ℝ • q₂ i)) ∧
        Module.finrank ℝ (LinearMap.range T) = 2 * k := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ T hT hdim; by_cases hT0 : T = 0
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        by rw [orthonormal_iff_ite]; rintro (i | i) <;> exact Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun _ ↦ by simp [hT0], by simp [hT0]⟩
    · obtain ⟨x0, hx0⟩ : ∃ x : E, T x ≠ 0 := by by_contra! hall; exact hT0 (LinearMap.ext hall)
      have hEpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero fun h0 ↦
        hx0 (@Subsingleton.elim _ (Module.finrank_zero_iff.mp h0) _ _)
      have : NeZero (Module.finrank ℝ E) := ⟨hEpos.ne'⟩
      let A : E →ₗ[ℝ] E := -(T ∘ₗ T); have hA : A.IsSymmetric := isSymmetric_neg_comp_self hT
      let b := hA.eigenvectorBasis rfl; let μ := hA.eigenvalues rfl; let μ₀ : ℝ := μ ⟨0, hEpos⟩
      have hRayleigh (z : E) : ⟪A z, z⟫_ℝ ≤ μ₀ * ‖z‖ ^ 2 := by
        have h1 : ⟪A z, z⟫_ℝ = ∑ i, μ i * (b.repr z i) ^ 2 := by
          rw [← b.repr.inner_map_map, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [b, μ, hA.eigenvectorBasis_apply_self_apply rfl z i, RCLike.inner_apply,
            conj_trivial, RCLike.ofReal_real_eq_id, id_eq]; ring
        have h2 : ‖z‖ ^ 2 = ∑ i, (b.repr z i) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map, PiLp.inner_apply]; simp [sq]
        rw [h1, h2, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hA.eigenvalues_antitone rfl (Fin.zero_le i)) (sq_nonneg _)
      have hμ₀_pos : 0 < μ₀ := by
        have h0 : 0 < ⟪A x0, x0⟫_ℝ :=
          (inner_neg_comp_self_eq_norm_sq hT x0).symm ▸ sq_pos_of_pos (norm_pos_iff.mpr hx0)
        nlinarith [hRayleigh x0, sq_nonneg ‖x0‖]
      let u : E := b ⟨0, hEpos⟩
      obtain ⟨hω₀, horth2, ⟨hTu1, hTu2⟩, hW_inv, hW_dim⟩ := extract_skew_two_plane hT hμ₀_pos
        (b.norm_eq_one ⟨0, hEpos⟩) (hA.apply_eigenvectorBasis rfl ⟨0, hEpos⟩)
      let q₁₀ : E := u; let q₂₀ : E := -(√μ₀)⁻¹ • T u; let W := (Submodule.span ℝ {q₁₀, q₂₀})ᗮ
      obtain ⟨k', ω', q₁', q₂', hω'_pos, hω'_anti, horth', hT', hsum', _⟩ := ih (Module.finrank ℝ W)
        (by dsimp only [W, q₁₀, q₂₀, u]; omega) (T.restrict hW_inv) (fun x y ↦ hT x.1 y.1) le_rfl
      let ω : Fin (k' + 1) → ℝ := Fin.cons (√μ₀) ω'
      let q₁ : Fin (k' + 1) → E := Fin.cons q₁₀ fun i ↦ (q₁' i : E)
      let q₂ : Fin (k' + 1) → E := Fin.cons q₂₀ fun i ↦ (q₂' i : E)
      have hω_pos : ∀ i, 0 < ω i := Fin.cases hω₀ hω'_pos
      have hω_anti : Antitone ω := fun i j hij ↦ by
        induction i using Fin.cases with
        | zero => cases j using Fin.cases with
          | zero => exact le_rfl
          | succ j =>
            dsimp only [ω, Fin.cons_zero, Fin.cons_succ]
            have hq₁ : ‖(q₁' j : E)‖ = 1 :=
              (Submodule.norm_coe (q₁' j)).trans (horth'.norm_eq_one (.inl j))
            have hq₂ : ‖(q₂' j : E)‖ = 1 :=
              (Submodule.norm_coe (q₂' j)).trans (horth'.norm_eq_one (.inr j))
            have hTq : T (q₁' j : E) = -(ω' j) • (q₂' j : E) := congrArg Subtype.val (hT' j).1
            have hsq : ω' j ^ 2 ≤ (√μ₀) ^ 2 := by
              rw [Real.sq_sqrt hμ₀_pos.le, ← show ⟪A (q₁' j : E), (q₁' j : E)⟫_ℝ = ω' j ^ 2 by
                rw [inner_neg_comp_self_eq_norm_sq hT, hTq, norm_smul, norm_neg, Real.norm_eq_abs,
                  abs_of_pos (hω'_pos j), hq₂, mul_one]]
              simpa [hq₁] using hRayleigh (q₁' j : E)
            exact (pow_le_pow_iff_left₀ (hω'_pos j).le hω₀.le two_ne_zero).mp hsq
        | succ i => cases j using Fin.cases with
          | zero => exact absurd hij (Fin.succ_pos i).not_ge
          | succ j => exact hω'_anti (Fin.succ_le_succ_iff.mp hij)
      have hT_pairs : ∀ i, T (q₁ i) = -(ω i) • q₂ i ∧ T (q₂ i) = (ω i) • q₁ i := Fin.cases
        ⟨hTu1, hTu2⟩ fun i ↦ ⟨congrArg Subtype.val (hT' i).1, congrArg Subtype.val (hT' i).2⟩
      have hsum (x : E) :
          T x = ∑ i : Fin (k' + 1), ω i • (⟪q₂ i, x⟫_ℝ • q₁ i - ⟪q₁ i, x⟫_ℝ • q₂ i) := by
        let c₁ := ⟪q₁₀, x⟫_ℝ; let c₂ := ⟪q₂₀, x⟫_ℝ; let w := x - c₁ • q₁₀ - c₂ • q₂₀
        have hwW : w ∈ W := mem_orthogonal_span_pair_proj horth2 x
        have hx_split : x = c₁ • q₁₀ + c₂ • q₂₀ + w := by simp [w]
        have h_orth (z : E) (hz : z ∈ W) : ⟪z, w⟫_ℝ = ⟪z, x⟫_ℝ := by
          have hq (v) (hv : v ∈ ({q₁₀, q₂₀} : Set E)) : ⟪z, v⟫_ℝ = 0 :=
            real_inner_comm z v ▸ hz v (Submodule.subset_span hv)
          rw [hx_split, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            hq q₁₀ (Set.mem_insert _ _), hq q₂₀ (Set.mem_insert_of_mem _ rfl)]; ring
        have hTw : T w = ∑ i : Fin k',
            ω' i • (⟪(q₂' i : E), x⟫_ℝ • (q₁' i : E) - ⟪(q₁' i : E), x⟫_ℝ • (q₂' i : E)) := by
          have hsub := congrArg Subtype.val (hsum' ⟨w, hwW⟩)
          simp only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_sub, Submodule.coe_inner]
            at hsub
          refine hsub.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [h_orth _ (q₁' i).2, h_orth _ (q₂' i).2]
        have hTx : T x = √μ₀ • (c₂ • q₁₀ - c₁ • q₂₀) + T w := by
          have h1 : T q₁₀ = -√μ₀ • q₂₀ := hTu1; have h2 : T q₂₀ = √μ₀ • q₁₀ := hTu2
          rw [hx_split, map_add, map_add, map_smul, map_smul, h1, h2]
          simp only [neg_smul, smul_neg, smul_sub, smul_comm _ (√μ₀)]; abel
        rw [Fin.sum_univ_succ, hTx, hTw]; simp [ω, q₁, q₂, c₁, c₂]
      have horth := orthonormal_cons_pairs horth2 horth'
      refine ⟨k' + 1, ω, q₁, q₂, hω_pos, hω_anti, horth, hT_pairs, hsum, ?_⟩
      have hrange_eq : LinearMap.range T = Submodule.span ℝ (Set.range (Sum.elim q₁ q₂)) := by
        refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
        · rintro _ ⟨x, rfl⟩; rw [hsum x]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
            (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩)))
        · rintro _ ⟨i | i, rfl⟩ <;> dsimp; exacts
            [⟨(ω i)⁻¹ • q₂ i, by simp [(hT_pairs i).2, (hω_pos i).ne']⟩,
             ⟨-(ω i)⁻¹ • q₁ i, by simp [(hT_pairs i).1, (hω_pos i).ne']⟩]
      rw [hrange_eq, finrank_span_eq_card horth.linearIndependent, Fintype.card_sum,
        Fintype.card_fin]; omega

/-- **Real skew-adjoint 2-plane spectral decomposition**: every skew-adjoint operator
`T : E →ₗ[ℝ] E` decomposes into `k` mutually orthogonal 2-planes `(q₁ i, q₂ i)` with positive
decreasing frequencies `ω` and `finrank ℝ (LinearMap.range T) = 2 * k`. -/
theorem exists_orthonormal_pairs_of_isSkewAdjoint (T : E →ₗ[ℝ] E)
    (hT : ∀ x y : E, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) :
    ∃ (k : ℕ) (ω : Fin k → ℝ) (q₁ q₂ : Fin k → E),
      (∀ i, 0 < ω i) ∧ Antitone ω ∧ Orthonormal ℝ (Sum.elim q₁ q₂) ∧
      (∀ i, T (q₁ i) = -(ω i) • q₂ i ∧ T (q₂ i) = (ω i) • q₁ i) ∧
      (∀ x, T x = ∑ i : Fin k, ω i • (⟪q₂ i, x⟫_ℝ • q₁ i - ⟪q₁ i, x⟫_ℝ • q₂ i)) ∧
      Module.finrank ℝ (LinearMap.range T) = 2 * k :=
  exists_orthonormal_pairs_of_isSkewAdjoint_aux (Module.finrank ℝ E) T hT le_rfl

/-- Every positive eigenspace `E_μ` (`0 < μ`) of `-(T ∘ₗ T)` splits into orthonormal 2-planes
`{q₁ i, q₂ i}` with `T (q₁ i) = -(√μ) • q₂ i`, `T (q₂ i) = (√μ) • q₁ i`, and
`finrank ℝ E_μ = 2 * m`. -/
theorem exists_orthonormal_pairs_on_eigenspace_of_pos {T : E →ₗ[ℝ] E}
    (hT : ∀ x y : E, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (m : ℕ) (q₁ q₂ : Fin m → E),
      (∀ i, q₁ i ∈ Module.End.eigenspace (-(T ∘ₗ T)) μ ∧
        q₂ i ∈ Module.End.eigenspace (-(T ∘ₗ T)) μ) ∧ Orthonormal ℝ (Sum.elim q₁ q₂) ∧
      (∀ i, T (q₁ i) = -(√μ) • q₂ i ∧ T (q₂ i) = (√μ) • q₁ i) ∧
      Submodule.span ℝ (Set.range (Sum.elim q₁ q₂)) = Module.End.eigenspace (-(T ∘ₗ T)) μ ∧
      Module.finrank ℝ (Module.End.eigenspace (-(T ∘ₗ T)) μ) = 2 * m := by
  let V := Module.End.eigenspace (-(T ∘ₗ T)) μ
  let S : V →ₗ[ℝ] V := T.restrict (fun _ hx ↦ mem_eigenspace_neg_comp_self_map hx)
  have hS2 (x : V) : -(S (S x)) = μ • x := Subtype.ext (by
    simpa [S, LinearMap.neg_apply, LinearMap.comp_apply] using Module.End.mem_eigenspace_iff.mp x.2)
  obtain ⟨m, ω, q₁', q₂', hω_pos, _, horth', hS_pairs, _, hrank'⟩ :=
    exists_orthonormal_pairs_of_isSkewAdjoint S (fun x y ↦ hT x.1 y.1)
  have hω_eq (i : Fin m) : ω i = √μ := by
    have h1 : -(S (S (q₁' i))) = (ω i ^ 2) • q₁' i := by
      rw [(hS_pairs i).1, map_smul, (hS_pairs i).2, smul_smul, neg_mul, neg_smul, neg_neg, sq]
    have hdiff : (ω i ^ 2 - μ) • q₁' i = 0 := by rw [sub_smul, ← h1, hS2, sub_self]
    rw [← sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right fun h0 ↦ by
      simpa [h0] using horth'.norm_eq_one (Sum.inl i)), Real.sqrt_sq (hω_pos i).le]
  have hrange_top : LinearMap.range S = ⊤ := eq_top_iff.mpr fun x _ ↦ ⟨-(μ⁻¹) • S x, by
    rw [map_smul, neg_smul, ← smul_neg, hS2, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]⟩
  have hdim_V : Module.finrank ℝ V = 2 * m := by rw [← hrank', hrange_top, finrank_top]
  have hspan_V : Submodule.span ℝ (Set.range (Sum.elim (fun i ↦ (q₁' i : E))
      (fun i ↦ (q₂' i : E)))) = V := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨i | i, rfl⟩ <;> [exact (q₁' i).2; exact (q₂' i).2]
    · have htop_rank : Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim q₁' q₂'))) =
          Module.finrank ℝ V := by
        rw [finrank_span_eq_card horth'.linearIndependent, Fintype.card_sum, Fintype.card_fin,
          hdim_V]; omega
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span V.subtype
        (by rw [Submodule.eq_top_of_finrank_eq htop_rank]; trivial : (⟨x, hx⟩ : V) ∈ _))
      rintro _ ⟨y, ⟨i | i, rfl⟩, rfl⟩ <;> [exact ⟨Sum.inl i, rfl⟩; exact ⟨Sum.inr i, rfl⟩]
  have horthE : Orthonormal ℝ (Sum.elim (fun i ↦ (q₁' i : E)) (fun i ↦ (q₂' i : E))) := by
    rw [orthonormal_iff_ite] at horth' ⊢; rintro (i | i) (j | j) <;> [simpa using horth'
      (Sum.inl i) (Sum.inl j); simpa using horth' (Sum.inl i) (Sum.inr j);
      simpa using horth' (Sum.inr i) (Sum.inl j); simpa using horth' (Sum.inr i) (Sum.inr j)]
  refine ⟨m, fun i ↦ (q₁' i : E), fun i ↦ (q₂' i : E), fun i ↦ ⟨(q₁' i).2, (q₂' i).2⟩, horthE,
    fun i ↦ ⟨congrArg Subtype.val ((hω_eq i) ▸ (hS_pairs i).1),
      congrArg Subtype.val ((hω_eq i) ▸ (hS_pairs i).2)⟩, hspan_V, hdim_V⟩

end SkewAdjointEigenspace

end LinearMap

/-! ### 3. Youla–Zumino Real Normal Form, Disc Factorization, and Even-Rank Optimality -/

namespace Matrix

private lemma exists_orthonormalBasis_extend_cols {d r : ℕ} {Q : Matrix (Fin d) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) : ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ (j : Fin d) (hj : j.1 < r), (b j).ofLp = fun i ↦ Q i ⟨j.1, hj⟩ := by
  let q : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ if hj : j.1 < r then WithLp.toLp 2 (fun i ↦ Q i ⟨j.1, hj⟩) else 0
  have hq_val (j : Fin d) (hj : j.1 < r) : (q j).ofLp = fun i ↦ Q i ⟨j.1, hj⟩ := by simp [q, hj]
  have horth : Orthonormal ℝ ({j : Fin d | j.1 < r}.domRestrict q) := by
    rw [orthonormal_iff_ite]; rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    have h := congrFun (congrFun hQ ⟨j₁.1, hj₁⟩) ⟨j₂.1, hj₂⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] at h
    simpa [Set.domRestrict_apply, hq_val j₁ hj₁, hq_val j₂ hj₂, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, mul_comm (Q _ ⟨j₂.1, hj₂⟩), Subtype.ext_iff, Fin.ext_iff]
      using h
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, fun j hj ↦ (congrArg WithLp.ofLp (hb j hj)).trans (hq_val j hj)⟩

/-- **Youla–Zumino thin real normal form**: every real skew-symmetric `d × d` matrix `F`
factors as `F = Q * blockDiscMatrix ω * Qᵀ` with `2 * k ≤ d`, `0 < ω i`, `Antitone ω`,
`Qᵀ * Q = 1`, and `F.rank = 2 * k`. -/
theorem exists_skewSymmetricNormalForm {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} (hF : Fᵀ = -F) :
    ∃ (k : ℕ), 2 * k ≤ d ∧ ∃ (ω : Fin k → ℝ) (Q : Matrix (Fin d) (Fin (2 * k)) ℝ),
      (∀ i, 0 < ω i) ∧ Antitone ω ∧ Qᵀ * Q = 1 ∧
        F = Q * blockDiscMatrix ω * Qᵀ ∧ F.rank = 2 * k := by
  let T := F.toEuclideanLin
  have hT_skew : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ := by
    rw [← LinearMap.adjoint_eq_neg_iff_inner_skew, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, hF, map_neg]
  obtain ⟨k, ω, q₁, q₂, hω_pos, hω_anti, horth, _, hsum, hrank⟩ :=
    LinearMap.exists_orthonormal_pairs_of_isSkewAdjoint T hT_skew
  let eSum : Fin (2 * k) ≃ Fin k ⊕ Fin k := (blockDiscEquiv k).symm.trans
    ⟨fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2, Sum.elim (0, ·) (1, ·),
     fun ⟨a, _⟩ ↦ by fin_cases a <;> rfl, fun s ↦ by rcases s with _ | _ <;> rfl⟩
  let q := Sum.elim q₁ q₂ ∘ eSum
  let Q : Matrix (Fin d) (Fin (2 * k)) ℝ := Matrix.of fun i j ↦ (q j).ofLp i
  have hQ_gram : Qᵀ * Q = 1 := by
    ext a b; simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply,
      RCLike.inner_apply, mul_comm, Matrix.one_apply, q] using
      orthonormal_iff_ite.mp (horth.comp eSum eSum.injective) a b
  have hF_rank : F.rank = 2 * k := (rank_eq_finrank_range_toEuclideanLin F).trans hrank
  have hk : 2 * k ≤ d := by rw [← hF_rank]; simpa using F.rank_le_card_width
  have hF_eq : F = Q * blockDiscMatrix ω * Qᵀ := by
    have hmv (x : Fin d → ℝ) : F *ᵥ x = (Q * blockDiscMatrix ω * Qᵀ) *ᵥ x := by
      let xl : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      have hQT (a : Fin 2) (i : Fin k) : (Qᵀ *ᵥ x) (blockDiscEquiv k (a, i)) =
          if a = 0 then ⟪q₁ i, xl⟫_ℝ else ⟪q₂ i, xl⟫_ℝ := by
        simp only [mulVec, dotProduct, transpose_apply, Q, of_apply, q, Function.comp_apply, eSum,
          Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, xl]; fin_cases a <;> simp [mul_comm]
      ext r; rw [show (F *ᵥ x) r = (T xl).ofLp r from rfl, hsum xl, Matrix.mul_assoc,
        ← mulVec_mulVec, ← mulVec_mulVec, mulVec, dotProduct, ← (blockDiscEquiv k).sum_comp,
        Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib, WithLp.ofLp_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [blockDiscMatrix_mulVec_equiv, blockDiscMatrix_mulVec_equiv]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, hQT, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, show Q r (blockDiscEquiv k (0, i)) = (q₁ i).ofLp r by simp [Q, q, eSum],
        show Q r (blockDiscEquiv k (1, i)) = (q₂ i).ofLp r by simp [Q, q, eSum]]; ring
    ext i j; simpa [mulVec_single_one] using congrFun (hmv (Pi.single j 1)) i
  exact ⟨k, hk, ω, Q, hω_pos, hω_anti, hQ_gram, hF_eq, hF_rank⟩

/-- **Full orthogonal Youla–Zumino normal form**: extends the orthonormal columns `Q` to an
orthogonal matrix `O ∈ orthogonalGroup (Fin d) ℝ`. -/
theorem exists_orthogonal_skewSymmetricNormalForm {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : Fᵀ = -F) :
    ∃ (k : ℕ), 2 * k ≤ d ∧ ∃ (ω : Fin k → ℝ) (O : Matrix (Fin d) (Fin d) ℝ),
      (∀ i, 0 < ω i) ∧ Antitone ω ∧ O ∈ orthogonalGroup (Fin d) ℝ ∧
        F = O * (Matrix.of fun i j : Fin d ↦
          if hi : i.1 < 2 * k then
            if hj : j.1 < 2 * k then blockDiscMatrix ω ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
          else 0) * Oᵀ ∧ F.rank = 2 * k := by
  obtain ⟨k, hk, ω, Q, hω_pos, hω_anti, hQ, hF_eq, hF_rank⟩ := exists_skewSymmetricNormalForm hF
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_extend_cols hQ
  let O := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.toMatrix b.toBasis
  have hO : O ∈ orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff]; simpa [O, mem_unitaryGroup_iff, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using
      (EuclideanSpace.basisFun (Fin d) ℝ).toMatrix_orthonormalBasis_mem_unitary b
  have hO_apply (i j : Fin d) : O i j = (b j).ofLp i := by simp [O, Module.Basis.toMatrix_apply]
  let P : Matrix (Fin d) (Fin (2 * k)) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hOP : O * P = Q := by
    ext r a; rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨a.1, lt_of_lt_of_le a.2 hk⟩ fun x hx ↦
      by simp [P, show x.1 ≠ a.1 from fun h ↦ hx (Fin.ext h)]]
    simp only [P, of_apply, ↓reduceIte, mul_one]; rw [hO_apply, hb _ a.2]
  let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j : Fin d ↦ if hi : i.1 < 2 * k then
    if hj : j.1 < 2 * k then blockDiscMatrix ω ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
  have hPBP : P * blockDiscMatrix ω * Pᵀ = B := by
    ext i j; simp only [Matrix.mul_apply, P, B, of_apply, transpose_apply]
    by_cases hj : j.1 < 2 * k
    · rw [Fintype.sum_eq_single ⟨j.1, hj⟩ fun b' hb' ↦ by simp [Fin.ext_iff.ne.mp hb'.symm]]
      by_cases hi : i.1 < 2 * k
      · rw [Fintype.sum_eq_single ⟨i.1, hi⟩ fun a ha ↦ by simp [Fin.ext_iff.ne.mp ha.symm]]
        simp [hi, hj]
      · rw [Finset.sum_eq_zero fun a _ ↦ by simp [show i.1 ≠ a.1 from fun h ↦ hi (h ▸ a.2)]]
        simp [hi]
    · rw [Finset.sum_eq_zero fun b' _ ↦ by simp [show j.1 ≠ b'.1 from fun h ↦ hj (h ▸ b'.2)]]
      simp [hj]
  refine ⟨k, hk, ω, O, hω_pos, hω_anti, hO, ?_, hF_rank⟩
  change F = O * B * Oᵀ; rw [hF_eq, ← hOP, ← hPBP]; simp only [transpose_mul, Matrix.mul_assoc]

/-- **Standard block-involution factorization**: every real skew-symmetric `d × d` matrix `F`
factors as `F = Mᵀ * canonicalDiscMatrix k * M` with `2 * k ≤ d` and `M.rank = 2 * k = F.rank`. -/
theorem exists_discFactorization {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} (hF : Fᵀ = -F) :
    ∃ (k : ℕ), 2 * k ≤ d ∧ ∃ M : Matrix (Fin (2 * k)) (Fin d) ℝ,
      M.rank = 2 * k ∧ F = Mᵀ * canonicalDiscMatrix k * M ∧ F.rank = 2 * k := by
  obtain ⟨k, hk, ω, Q, hω_pos, _, _, hF_eq, hF_rank⟩ := exists_skewSymmetricNormalForm hF
  let s : Fin (2 * k) → ℝ := fun j ↦ √(ω ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩)
  let M : Matrix (Fin (2 * k)) (Fin d) ℝ := diagonal s * Qᵀ
  have hD_conj : diagonal s * canonicalDiscMatrix k * diagonal s = blockDiscMatrix ω := by
    ext r c; simp only [Matrix.mul_diagonal, diagonal_mul, canonicalDiscMatrix_def,
      blockDiscMatrix_apply, Matrix.smul_apply, smul_eq_mul, one_mul, s]
    split_ifs with h
    · rw [mul_assoc, mul_comm (rotGen2 (-1) _ _), ← mul_assoc, show (⟨c.1 / 2,
        Nat.div_lt_of_lt_mul c.2⟩ : Fin k) = ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩ from Fin.ext
        h.symm, Real.mul_self_sqrt (hω_pos _).le]
    · simp
  have hFM : F = Mᵀ * canonicalDiscMatrix k * M := by
    rw [hF_eq, ← hD_conj]; simp [M, Matrix.mul_assoc]
  have hMrank : M.rank = 2 * k := le_antisymm (by simpa using M.rank_le_card_height) <| by
    conv_lhs => rw [← hF_rank, hFM, Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_right _ _)
  exact ⟨k, hk, M, hMrank, hFM, hF_rank⟩

/-- **Singular values of a skew-symmetric normal form**: if `0 ≤ ω i`, `Antitone ω`, and
`Qᵀ * Q = 1`, the singular values of `Q * blockDiscMatrix ω * Qᵀ` are `(ω₀, ω₀, ..., 0, ...)`. -/
theorem singularValues_eq_of_skewSymmetricNormalForm {d k : ℕ} (ω : Fin k → ℝ)
    (hω_nonneg : ∀ i, 0 ≤ ω i) (hanti : Antitone ω) (Q : Matrix (Fin d) (Fin (2 * k)) ℝ)
    (hQ : Qᵀ * Q = 1) (j : ℕ) :
    (toEuclideanLin (Q * blockDiscMatrix ω * Qᵀ)).singularValues j =
      if h : j < 2 * k then ω ⟨j / 2, Nat.div_lt_of_lt_mul h⟩ else 0 := by
  let A := Q * blockDiscMatrix ω * Qᵀ
  have hk : 2 * k ≤ d := by
    simpa [(Matrix.isOrthonormalCols_iff.mpr hQ).rank_eq] using Q.rank_le_card_height
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_extend_cols hQ
  let μ : Fin d → ℝ := fun i ↦
    if hi : i.1 < 2 * k then ω ⟨i.1 / 2, Nat.div_lt_of_lt_mul hi⟩ ^ 2 else 0
  have hμ_anti : Antitone μ := fun i₁ i₂ hi ↦ by
    dsimp only [μ]; by_cases h2 : i₂.1 < 2 * k
    · simp only [lt_of_le_of_lt (Fin.le_def.mp hi) h2, h2, ↓reduceDIte]
      exact pow_le_pow_left₀ (hω_nonneg _) (hanti (Nat.div_le_div_right hi)) 2
    · simp only [h2, ↓reduceDIte]; split_ifs; exacts [sq_nonneg _, le_rfl]
  have hGram : Aᵀ * A =
      Q * diagonal (fun a : Fin (2 * k) ↦ ω ⟨a.1 / 2, Nat.div_lt_of_lt_mul a.2⟩ ^ 2) * Qᵀ := by
    calc Aᵀ * A = Q * ((blockDiscMatrix ω)ᵀ * (Qᵀ * Q) * blockDiscMatrix ω) * Qᵀ := by
          simp only [A, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Q * ((blockDiscMatrix ω)ᵀ * blockDiscMatrix ω) * Qᵀ := by rw [hQ, Matrix.mul_one]
      _ = _ := by rw [blockDiscMatrix_transpose_mul_self]
  have heig (i : Fin d) :
      (LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A) (b i) = μ i • b i := by
    rw [LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, show (toEuclideanLin Aᵀ) (toEuclideanLin A (b i)) =
        toEuclideanLin (Aᵀ * A) (b i) by simp [toEuclideanLin, toLpLin_mul_same]]
    ext r; change ((Aᵀ * A) *ᵥ (b i).ofLp) r = μ i * (b i).ofLp r
    have hQT (a : Fin (2 * k)) : (Qᵀ *ᵥ (b i).ofLp) a = if a.1 = i.1 then 1 else 0 := by
      rw [mulVec, show dotProduct (Qᵀ a) (b i).ofLp = ⟪b ⟨a.1, lt_of_lt_of_le a.2 hk⟩, b i⟫_ℝ by
        simp [PiLp.inner_apply, dotProduct, RCLike.inner_apply,
          hb ⟨a.1, lt_of_lt_of_le a.2 hk⟩ a.2, mul_comm], orthonormal_iff_ite.mp b.orthonormal]
      simp [Fin.ext_iff]
    rw [hGram, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec, dotProduct]
    simp_rw [mulVec_diagonal, hQT]
    by_cases hi : i.1 < 2 * k
    · rw [Fintype.sum_eq_single ⟨i.1, hi⟩ fun _ ha ↦ by simp [Fin.ext_iff.ne.mp ha]]
      simp [μ, hi, (congrFun (hb i hi) r).symm]; ring
    · rw [Finset.sum_eq_zero fun a _ ↦ by simp [show a.1 ≠ i.1 from fun h ↦ hi (h ▸ a.2)]]
      simp [μ, hi]
  rcases lt_or_ge j d with hj | hj
  · have hsq := (toEuclideanLin A).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      b hμ_anti heig ⟨j, hj⟩
    dsimp only [μ] at hsq; by_cases hjk : j < 2 * k <;> simp only [hjk, ↓reduceDIte] at hsq ⊢
    exacts [(sq_eq_sq₀ ((toEuclideanLin A).singularValues_nonneg j) (hω_nonneg _)).mp hsq,
      sq_eq_zero_iff.mp hsq]
  · rw [(toEuclideanLin A).singularValues_of_finrank_le
      (by simpa [finrank_euclideanSpace] using hj)]; simp [show ¬ j < 2 * k by omega]

open scoped Matrix.Norms.Frobenius in
/-- **Best even-rank Frobenius approximation from a Youla–Zumino normal form**: truncating
`Q * blockDiscMatrix ω * Qᵀ` to its top `r` blocks produces a skew-symmetric matrix `F_r` of
rank `2 * min r k ≤ 2 * r` attaining the minimum Frobenius distance to `F` over all matrices of
rank at most `2 * r`. -/
theorem isLeast_frobenius_norm_sub_even_rank_of_skewSymmetricNormalForm {d k : ℕ}
    {ω : Fin k → ℝ} (hω_pos : ∀ i, 0 < ω i) (hanti : Antitone ω)
    {Q : Matrix (Fin d) (Fin (2 * k)) ℝ} (hQ : Qᵀ * Q = 1) (r : ℕ) :
    let F := Q * blockDiscMatrix ω * Qᵀ
    let F_r := Q * blockDiscMatrix (fun i : Fin k ↦ if i.1 < r then ω i else 0) * Qᵀ
    F_rᵀ = -F_r ∧ F_r.rank = 2 * min r k ∧
      ‖F - F_r‖ ^ 2 = ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r ≤ i.1), 2 * ω i ^ 2 ∧
      IsLeast ((fun B : Matrix (Fin d) (Fin d) ℝ ↦ ‖F - B‖) '' {B | B.rank ≤ 2 * r})
        ‖F - F_r‖ := by
  intro F F_r
  let ω_r : Fin k → ℝ := fun i ↦ if i.1 < r then ω i else 0
  have hωr_nonneg (i : Fin k) : 0 ≤ ω_r i := by dsimp [ω_r]; split_ifs <;> linarith [hω_pos i]
  have hωr_anti : Antitone ω_r := fun i j hij ↦ by
    dsimp only [ω_r]; split_ifs <;> first
      | exact hanti hij | exact (hω_pos i).le | exact le_rfl | (have := Fin.le_def.mp hij; omega)
  have hFr_skew : F_rᵀ = -F_r := by simp only [F_r, transpose_mul, transpose_transpose,
    blockDiscMatrix_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hFr_sv (j : ℕ) : (toEuclideanLin F_r).singularValues j = if h : j < 2 * min r k then
      ω ⟨j / 2, lt_of_lt_of_le (Nat.div_lt_of_lt_mul h) (min_le_right r k)⟩ else 0 := by
    rw [singularValues_eq_of_skewSymmetricNormalForm ω_r hωr_nonneg hωr_anti Q hQ j]
    dsimp only [ω_r]; split_ifs <;> first | rfl | omega
  have hFr_rank : F_r.rank = 2 * min r k := by
    rw [rank_eq_finrank_range_toEuclideanLin]; apply le_antisymm
    · rw [← LinearMap.singularValues_eq_zero_iff_le_finrank_range (toEuclideanLin F_r), hFr_sv]
      simp
    · by_contra! hlt
      have h0 := (LinearMap.singularValues_eq_zero_iff_le_finrank_range
        (toEuclideanLin F_r)).mpr le_rfl
      rw [hFr_sv] at h0; simp [hlt, (hω_pos _).ne'] at h0
  let ω_tail : Fin k → ℝ := fun i ↦ if i.1 < r then 0 else ω i
  have hdiff_eq : F - F_r = Q * blockDiscMatrix ω_tail * Qᵀ := by
    dsimp only [F, F_r]; rw [← Matrix.sub_mul, ← Matrix.mul_sub, blockDiscMatrix_sub,
      show (fun i : Fin k ↦ ω i - ω_r i) = ω_tail by ext i; dsimp [ω_r, ω_tail]; split_ifs <;> ring]
  have hk : 2 * k ≤ d := by
    simpa [(Matrix.isOrthonormalCols_iff.mpr hQ).rank_eq] using Q.rank_le_card_height
  have hnorm_diff_sq : ‖F - F_r‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r ≤ i.1), 2 * ω i ^ 2 := by
    let M := blockDiscMatrix ω_tail
    have htr : ((Q * M * Qᵀ)ᵀ * (Q * M * Qᵀ)).trace = (Mᵀ * M).trace := by
      rw [show (Q * M * Qᵀ)ᵀ * (Q * M * Qᵀ) = Q * (Mᵀ * (Qᵀ * Q) * M) * Qᵀ by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc],
        hQ, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, hdiff_eq, htr, blockDiscMatrix_transpose_mul_self,
      trace_diagonal, ← (blockDiscEquiv k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
      ← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd (a : Fin 2) : (blockDiscEquiv k (a, i)).1 / 2 = i.1 := by dsimp [blockDiscEquiv]; omega
    simp only [hd, Fin.eta, ω_tail]; split_ifs <;> [omega; ring; ring; omega]
  have htrunc_sq : ‖F - F.truncatedSVD (2 * r)‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r ≤ i.1), 2 * ω i ^ 2 := by
    rw [F.frobenius_norm_sub_truncatedSVD_sq (2 * r), Fintype.card_fin, min_self]
    let e_split : Fin (2 * k) ⊕ Fin (d - 2 * k) ≃ Fin d :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hk))
    have hsv := singularValues_eq_of_skewSymmetricNormalForm ω (fun i ↦ (hω_pos i).le) hanti Q hQ
    have htail0 : ∑ j : Fin (d - 2 * k), (if 2 * r ≤ (e_split (Sum.inr j)).1 then
        (toEuclideanLin F).singularValues (e_split (Sum.inr j)).1 ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        dsimp only [F]; rw [hsv]; simp [show ¬ (e_split (Sum.inr j)).1 < 2 * k by simp [e_split]]
    rw [Finset.sum_filter, ← e_split.sum_comp, Fintype.sum_sum_type, htail0, add_zero,
      ← (blockDiscEquiv k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
      ← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv (a : Fin 2) : (e_split (Sum.inl (blockDiscEquiv k (a, i)))).1 = 2 * i.1 + a.1 := by
      simp [e_split, finSumFinEquiv_apply_left, blockDiscEquiv]
    dsimp only [F]; rw [hv 0, hv 1, hsv, hsv]
    simp only [Fin.val_zero, add_zero, Fin.val_one, show 2 * i.1 < 2 * k by omega,
      show 2 * i.1 + 1 < 2 * k by omega, ↓reduceDIte,
      show (⟨(2 * i.1) / 2, by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega),
      show (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega)]
    by_cases hri : r ≤ i.1 <;> simp [hri, show 2 * r ≤ 2 * i.1 ↔ r ≤ i.1 by omega,
      show 2 * r ≤ 2 * i.1 + 1 ↔ r ≤ i.1 by omega]; ring
  have hnorm_eq : ‖F - F_r‖ = ‖F - F.truncatedSVD (2 * r)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm_diff_sq.trans htrunc_sq.symm)
  refine ⟨hFr_skew, hFr_rank, hnorm_diff_sq, ⟨⟨F_r, hFr_rank.le.trans (by omega), rfl⟩, ?_⟩⟩
  rintro _ ⟨B, hB, rfl⟩
  rw [hnorm_eq]
  exact PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le F hB

open scoped Matrix.Norms.Frobenius in
/-- **Best even-rank Frobenius approximation for real skew-symmetric matrices**: every real
skew-symmetric matrix `F` admits a Youla–Zumino normal form `F = Q * blockDiscMatrix ω * Qᵀ`
whose rank-`≤ 2 * r` truncation `F_r` attains the minimum Frobenius distance to `F` over all
matrices of rank at most `2 * r`. -/
theorem isLeast_frobenius_norm_sub_even_rank_of_skewSymmetric {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} (hF : Fᵀ = -F) (r : ℕ) :
    ∃ (k : ℕ), 2 * k ≤ d ∧ ∃ (ω : Fin k → ℝ) (Q : Matrix (Fin d) (Fin (2 * k)) ℝ),
      (∀ i, 0 < ω i) ∧ Antitone ω ∧ Qᵀ * Q = 1 ∧ F = Q * blockDiscMatrix ω * Qᵀ ∧
        F.rank = 2 * k ∧
        let F_r := Q * blockDiscMatrix (fun i : Fin k ↦ if i.1 < r then ω i else 0) * Qᵀ
        F_rᵀ = -F_r ∧ F_r.rank = 2 * min r k ∧
          ‖F - F_r‖ ^ 2 = ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r ≤ i.1), 2 * ω i ^ 2 ∧
          IsLeast ((fun B : Matrix (Fin d) (Fin d) ℝ ↦ ‖F - B‖) '' {B | B.rank ≤ 2 * r})
            ‖F - F_r‖ := by
  obtain ⟨k, hk, ω, Q, hω_pos, hω_anti, hQ, hF_eq, hF_rank⟩ := exists_skewSymmetricNormalForm hF
  obtain ⟨hskew, hrank, hnorm, hleast⟩ :=
    isLeast_frobenius_norm_sub_even_rank_of_skewSymmetricNormalForm hω_pos hω_anti hQ r
  exact ⟨k, hk, ω, Q, hω_pos, hω_anti, hQ, hF_eq, hF_rank, hskew, hrank,
    hF_eq ▸ hnorm, hF_eq ▸ hleast⟩

end Matrix

/-! ### 4. Non-Vacuity Witnesses and Odd-Rank Obstructions -/

namespace LinearMap

/-- **No odd-rank skew-adjoint operator**: no skew-adjoint linear endomorphism on a
finite-dimensional real inner product space can have odd rank. -/
theorem not_exists_odd_rank_skewSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ¬ ∃ T : E →ₗ[ℝ] E,
      (∀ x y : E, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) ∧ Odd (Module.finrank ℝ (LinearMap.range T)) := by
  rintro ⟨T, hT, hodd⟩
  obtain ⟨k, _, _, _, _, _, _, _, _, hrank⟩ := exists_orthonormal_pairs_of_isSkewAdjoint T hT
  exact Nat.not_odd_iff_even.mpr ⟨k, by omega⟩ (hrank ▸ hodd)

end LinearMap

namespace Matrix

/-- Every real skew-symmetric matrix has even rank. -/
theorem even_rank_of_transpose_eq_neg {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} (hF : Fᵀ = -F) :
    Even F.rank := by
  obtain ⟨k, _, _, _, _, _, _, _, hrank⟩ := exists_skewSymmetricNormalForm hF
  exact hrank ▸ ⟨k, by omega⟩

/-- No real skew-symmetric matrix can have odd rank. -/
theorem not_exists_odd_rank_of_transpose_eq_neg (d : ℕ) :
    ¬ ∃ F : Matrix (Fin d) (Fin d) ℝ, Fᵀ = -F ∧ Odd F.rank :=
  fun ⟨_, hF, hodd⟩ ↦ Nat.not_odd_iff_even.mpr (even_rank_of_transpose_eq_neg hF) hodd

/-- Positive non-vacuity witness: `Matrix.rotGen2 (-2)` has rank `2` and normal form
`1 * blockDiscMatrix ![2] * 1ᵀ`. -/
theorem exists_skewSymmetricNormalForm_rotGen2 :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℝ) (ω : Fin 1 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ),
      F = rotGen2 (-2) ∧ Fᵀ = -F ∧ (∀ i, 0 < ω i) ∧ Antitone ω ∧ Qᵀ * Q = 1 ∧
        F = Q * blockDiscMatrix ω * Qᵀ ∧ F.rank = 2 := by
  refine ⟨rotGen2 (-2), fun _ ↦ 2, 1, rfl, rotGen2_transpose (-2), fun _ ↦ two_pos,
    antitone_const, by simp, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiscMatrix_apply]
  · simpa using Matrix.rank_of_isUnit (rotGen2 (-2))
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by rw [det_fin_two]; norm_num)))

/-- Negative sharpness witness: `diagonal ![1, (0 : ℝ)]` has odd rank `1`, fails skew-symmetry,
and admits no skew-symmetric normal form. -/
theorem exists_not_skewSymmetricNormalForm_fin_two :
    ∃ F : Matrix (Fin 2) (Fin 2) ℝ,
      F = diagonal ![1, 0] ∧ Fᵀ ≠ -F ∧ F.rank = 1 ∧
        ¬ ∃ (k : ℕ) (ω : Fin k → ℝ) (Q : Matrix (Fin 2) (Fin (2 * k)) ℝ),
          F = Q * blockDiscMatrix ω * Qᵀ := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hrank : F.rank = 1 := by
    simp [F, Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  refine ⟨F, rfl, fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [F] at h00,
    hrank, fun ⟨k, ω, Q, hFQ⟩ ↦ not_exists_odd_rank_of_transpose_eq_neg 2 ⟨F, by
      rw [hFQ]; simp [Matrix.mul_assoc], hrank ▸ odd_one⟩⟩

end Matrix
