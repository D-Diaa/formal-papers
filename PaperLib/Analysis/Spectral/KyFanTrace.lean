/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Analysis.Matrix.KyFan
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.Statistics.Whitening.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Ky Fan Trace Extremal Principles for Hermitian and Generalized Pencils

Ky Fan trace maximization and minimization over `Vᴴ * V = 1` and generalized `Vᴴ * B * V = 1`,
bridging `TauCeti.Analysis.InnerProductSpace.KyFan`, `PaperLib.Analysis.Matrix.KyFan`, and
`PaperLib.Statistics.Whitening.Basic`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-- Every real symmetric matrix is Hermitian over `ℝ`. -/
theorem IsSymm.isHermitian_of_real {m : Type*} {A : Matrix m m ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA

private lemma sum_filter_lt_eq_sum_castLE {m d : ℕ} (hd : d ≤ m) (f : Fin m → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d), f j =
      ∑ i : Fin d, f (Fin.castLE hd i) :=
  Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨Fin.castLE hd i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-! ### 1. Orthonormal Columns and Ky Fan Trace Maximization -/

section KyFanMax

/-- `V : Matrix m n 𝕜` satisfies `Vᴴ * V = 1` iff its columns are orthonormal in
`EuclideanSpace 𝕜 m`. -/
theorem isUnitaryCols_iff_orthonormal_cols {𝕜 : Type*} [RCLike 𝕜] {m n : Type*}
    [Fintype m] [DecidableEq n] (V : Matrix m n 𝕜) :
    V.IsUnitaryCols ↔ Orthonormal 𝕜 (fun j : n ↦ WithLp.toLp 2 (V.col j)) := by
  rw [isUnitaryCols_iff, orthonormal_iff_ite]
  refine ⟨fun h j₁ j₂ ↦ ?_, fun h ↦ Matrix.ext fun j₁ j₂ ↦ ?_⟩ <;>
  [have hj := congrFun (congrFun h j₁) j₂; have hj := h j₁ j₂] <;> [skip; skip] <;>
  · simp only [Matrix.mul_apply, conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, col_apply, Pi.star_apply] at hj ⊢
    exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans hj

/-- `RCLike.re (Vᴴ * A * V).trace` equals the sum of column Rayleigh inner products. -/
theorem re_trace_conjTranspose_mul_mul_eq_sum_inner {𝕜 : Type*} [RCLike 𝕜] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] (A : Matrix m m 𝕜) (V : Matrix m n 𝕜) :
    RCLike.re ((Vᴴ * A * V).trace) = ∑ j : n,
      RCLike.re ⟪WithLp.toLp 2 (V.col j), A.toEuclideanLin (WithLp.toLp 2 (V.col j))⟫_𝕜 := by
  rw [Matrix.trace, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ congrArg RCLike.re ?_
  simp only [Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
    EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, dotProduct, mulVec, col_apply,
    Pi.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Real specialization of `Matrix.re_trace_conjTranspose_mul_mul_eq_sum_inner`. -/
theorem trace_transpose_mul_mul_eq_sum_inner {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m m ℝ) (V : Matrix m n ℝ) :
    (Vᵀ * A * V).trace =
      ∑ j : n, ⟪WithLp.toLp 2 (V.col j), A.toEuclideanLin (WithLp.toLp 2 (V.col j))⟫_ℝ := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    re_trace_conjTranspose_mul_mul_eq_sum_inner (𝕜 := ℝ) A V

/-- **Ky Fan trace maximization (Hermitian case)**: bridges to
`LinearMap.IsSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues`. -/
theorem IsHermitian.re_trace_conjTranspose_mul_mul_le_sum_eigenvalues₀ {𝕜 : Type*}
    [RCLike 𝕜] {m d : ℕ} {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian)
    {V : Matrix (Fin m) (Fin d) 𝕜} (hV : V.IsUnitaryCols) :
    RCLike.re ((Vᴴ * A * V).trace) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
        hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  have hle := hT.sum_re_inner_apply_self_le_sum_eigenvalues finrank_euclideanSpace
    ((isUnitaryCols_iff_orthonormal_cols V).mp hV)
  rw [re_trace_conjTranspose_mul_mul_eq_sum_inner, show (∑ j : Fin d, RCLike.re
      ⟪WithLp.toLp 2 (V.col j), A.toEuclideanLin (WithLp.toLp 2 (V.col j))⟫_𝕜) =
    ∑ j : Fin d, RCLike.re
      ⟪A.toEuclideanLin (WithLp.toLp 2 (V.col j)), WithLp.toLp 2 (V.col j)⟫_𝕜 from
    Finset.sum_congr rfl fun j _ ↦ by rw [← inner_conj_symm, RCLike.conj_re]]
  refine hle.trans_eq (Finset.sum_bij (fun j _ ↦ Fin.cast (Fintype.card_fin m) j)
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, Fintype.card_fin,
      true_and] at hj ⊢; exact hj)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun j hj ↦ ⟨Fin.cast (Fintype.card_fin m).symm j, by
      simp only [Finset.mem_filter, Finset.mem_univ, Fintype.card_fin, true_and] at hj ⊢; exact hj,
      Fin.ext rfl⟩)
    (fun _ _ ↦ by simp [IsHermitian.eigenvalues₀]))

/-- **Attainment of Ky Fan trace maximum (Hermitian case)** when `d ≤ m`. -/
theorem IsHermitian.exists_isUnitaryCols_re_trace_eq_sum_eigenvalues₀ {𝕜 : Type*}
    [RCLike 𝕜] {m d : ℕ} {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hd : d ≤ m) :
    ∃ V : Matrix (Fin m) (Fin d) 𝕜, V.IsUnitaryCols ∧
      RCLike.re ((Vᴴ * A * V).trace) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
          hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  let v := hT.eigenvectorBasis finrank_euclideanSpace
  let hd' : d ≤ Fintype.card (Fin m) := by simpa using hd
  let V : Matrix (Fin m) (Fin d) 𝕜 := Matrix.of fun i j ↦ (v (Fin.castLE hd' j)).ofLp i
  have hcol : ∀ j : Fin d, WithLp.toLp 2 (V.col j) = v (Fin.castLE hd' j) := fun _ ↦ rfl
  have hV : V.IsUnitaryCols := by
    rw [isUnitaryCols_iff_orthonormal_cols, orthonormal_iff_ite]; intro j₁ j₂; rw [hcol, hcol]
    simpa [(Fin.castLE_injective hd').eq_iff] using
      orthonormal_iff_ite.mp v.orthonormal (Fin.castLE hd' j₁) (Fin.castLE hd' j₂)
  refine ⟨V, hV, ?_⟩
  rw [re_trace_conjTranspose_mul_mul_eq_sum_inner, show (∑ j : Fin d, RCLike.re
      ⟪WithLp.toLp 2 (V.col j), A.toEuclideanLin (WithLp.toLp 2 (V.col j))⟫_𝕜) =
    ∑ i : Fin d, hA.eigenvalues₀ (Fin.castLE hd' i) from Finset.sum_congr rfl fun j _ ↦ by
      rw [hcol, hT.apply_eigenvectorBasis finrank_euclideanSpace (Fin.castLE hd' j),
        inner_smul_right, inner_self_eq_norm_sq_to_K, v.orthonormal.1 (Fin.castLE hd' j)]
      simp [IsHermitian.eigenvalues₀]]
  exact ((sum_filter_lt_eq_sum_castLE hd _).trans
    (Finset.sum_congr rfl fun _ _ ↦ congrArg hA.eigenvalues₀ (Fin.ext rfl))).symm

/-- **Ky Fan trace maximization (real symmetric case)**: bridges to
`Matrix.IsHermitian.trace_transpose_mul_le_sum_eigenvalues₀`. -/
theorem IsSymm.trace_transpose_mul_mul_le_sum_eigenvalues₀ {m d : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm)
    {V : Matrix (Fin m) (Fin d) ℝ} (hV : V.IsOrthonormalCols) :
    (Vᵀ * A * V).trace ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
      hA.isHermitian_of_real.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) := by
  have hd : d ≤ m := by simpa only [Fintype.card_fin] using
    ((isUnitaryCols_real_iff_isOrthonormalCols V).mpr hV).card_le
  have hle := hA.isHermitian_of_real.trace_transpose_mul_le_sum_eigenvalues₀
    (by simpa using hd) (mem_stiefelMatrixSet_iff.mpr hV)
  exact hle.trans_eq ((sum_filter_lt_eq_sum_castLE hd _).trans
    (Finset.sum_congr rfl fun _ _ ↦ congrArg hA.isHermitian_of_real.eigenvalues₀
      (Fin.ext rfl))).symm

/-- **Attainment of Ky Fan trace maximum (real symmetric case)**: bridges to
`Matrix.IsHermitian.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀`. -/
theorem IsSymm.exists_isOrthonormalCols_trace_eq_sum_eigenvalues₀ {m d : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hd : d ≤ m) :
    ∃ V : Matrix (Fin m) (Fin d) ℝ, V.IsOrthonormalCols ∧ (Vᵀ * A * V).trace =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
        hA.isHermitian_of_real.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) := by
  obtain ⟨V, hV, htr⟩ :=
    hA.isHermitian_of_real.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀ (by simpa using hd)
  exact ⟨V, mem_stiefelMatrixSet_iff.mp hV, htr.trans ((sum_filter_lt_eq_sum_castLE hd _).trans
    (Finset.sum_congr rfl fun _ _ ↦ congrArg hA.isHermitian_of_real.eigenvalues₀
      (Fin.ext rfl))).symm⟩

end KyFanMax

/-! ### 2. Ky Fan Trace Minimization via Negation Duality -/

section KyFanMin

private lemma eigenvalues₀_neg {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin m))) :
    (IsHermitian.neg hA).eigenvalues₀ k = -hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm
      ⟨m - 1 - k.1, by have := k.2; simp only [Fintype.card_fin] at *; omega⟩) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  have hT_neg := isSymmetric_toEuclideanLin_iff.mpr (IsHermitian.neg hA)
  let rev : Fin (Fintype.card (Fin m)) ≃ Fin (Fintype.card (Fin m)) :=
    { toFun := fun j ↦ ⟨Fintype.card (Fin m) - 1 - j.1, by omega⟩
      invFun := fun j ↦ ⟨Fintype.card (Fin m) - 1 - j.1, by omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp; omega)
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  let μ : Fin (Fintype.card (Fin m)) → ℝ := fun j ↦ -hA.eigenvalues₀ (rev j)
  have hμ : Antitone μ := fun j₁ j₂ hj ↦ neg_le_neg (hA.eigenvalues₀_antitone (by
    change Fintype.card (Fin m) - 1 - j₂.1 ≤ Fintype.card (Fin m) - 1 - j₁.1
    have := j₁.2; have := j₂.2; have hj' : j₁.1 ≤ j₂.1 := hj; omega))
  let w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex rev
  have hw : ∀ j, (-A).toEuclideanLin (w j) = (μ j : 𝕜) • w j := fun j ↦ by
    have hre : w j = hT.eigenvectorBasis finrank_euclideanSpace (rev j) := by
      simp [w, OrthonormalBasis.coe_reindex, rev]
    rw [map_neg, LinearMap.neg_apply, hre,
      hT.apply_eigenvectorBasis finrank_euclideanSpace (rev j)]
    simp [μ, IsHermitian.eigenvalues₀]
  refine (congrFun (hT_neg.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w hμ hw) k).trans ?_
  simp only [μ, neg_inj]; congr 1; ext; simp [rev, Fintype.card_fin]

private lemma sum_eigenvalues₀_neg_eq_neg_sum_smallest {𝕜 : Type*} [RCLike 𝕜]
    {m d : ℕ} {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hd : d ≤ m) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
        (IsHermitian.neg hA).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) =
      -∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
        hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) := by
  simp_rw [eigenvalues₀_neg hA, Finset.sum_neg_distrib]
  refine congrArg Neg.neg (Finset.sum_bij (fun k _ ↦ (⟨m - 1 - k.1, by omega⟩ : Fin m))
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hk).2; have := k.2; dsimp only; omega⟩)
    (fun k₁ _ k₂ _ h ↦ Fin.ext (by
      have hv := congrArg (Fin.val : Fin m → ℕ) h
      have := k₁.2; have := k₂.2; dsimp only at hv; omega))
    (fun j hj ↦ ⟨⟨m - 1 - j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hj).2; have := j.2; dsimp only; omega⟩,
      Fin.ext (by have := j.2; dsimp only; omega)⟩) (fun _ _ ↦ rfl))

/-- **Ky Fan trace minimization (Hermitian case)**. -/
theorem IsHermitian.sum_smallest_eigenvalues₀_le_re_trace_conjTranspose_mul_mul {𝕜 : Type*}
    [RCLike 𝕜] {m d : ℕ} {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian)
    {V : Matrix (Fin m) (Fin d) 𝕜} (hV : V.IsUnitaryCols) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
        hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) ≤
      RCLike.re ((Vᴴ * A * V).trace) := by
  have hdm : d ≤ m := by simpa only [Fintype.card_fin] using hV.card_le
  have hmax := (IsHermitian.neg hA).re_trace_conjTranspose_mul_mul_le_sum_eigenvalues₀ hV
  rw [sum_eigenvalues₀_neg_eq_neg_sum_smallest hA hdm, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.trace_neg, map_neg] at hmax; linarith

/-- **Attainment of Ky Fan trace minimum (Hermitian case)** when `d ≤ m`. -/
theorem IsHermitian.exists_isUnitaryCols_re_trace_eq_sum_smallest_eigenvalues₀ {𝕜 : Type*}
    [RCLike 𝕜] {m d : ℕ} {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hd : d ≤ m) :
    ∃ V : Matrix (Fin m) (Fin d) 𝕜, V.IsUnitaryCols ∧ RCLike.re ((Vᴴ * A * V).trace) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
        hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) := by
  obtain ⟨V, hV, htr⟩ := (IsHermitian.neg hA).exists_isUnitaryCols_re_trace_eq_sum_eigenvalues₀ hd
  rw [sum_eigenvalues₀_neg_eq_neg_sum_smallest hA hd, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.trace_neg, map_neg, neg_inj] at htr; exact ⟨V, hV, htr⟩

/-- **Ky Fan trace minimization (real symmetric case)**. -/
theorem IsSymm.sum_smallest_eigenvalues₀_le_trace_transpose_mul_mul {m d : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) {V : Matrix (Fin m) (Fin d) ℝ}
    (hV : V.IsOrthonormalCols) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
        hA.isHermitian_of_real.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) ≤
      (Vᵀ * A * V).trace := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    hA.isHermitian_of_real.sum_smallest_eigenvalues₀_le_re_trace_conjTranspose_mul_mul
      ((isUnitaryCols_real_iff_isOrthonormalCols V).mpr hV)

/-- **Attainment of Ky Fan trace minimum (real symmetric case)**. -/
theorem IsSymm.exists_isOrthonormalCols_trace_eq_sum_smallest_eigenvalues₀ {m d : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hd : d ≤ m) :
    ∃ V : Matrix (Fin m) (Fin d) ℝ, V.IsOrthonormalCols ∧ (Vᵀ * A * V).trace =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
        hA.isHermitian_of_real.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) := by
  obtain ⟨V, hV, htr⟩ :=
    hA.isHermitian_of_real.exists_isUnitaryCols_re_trace_eq_sum_smallest_eigenvalues₀ hd
  exact ⟨V, (isUnitaryCols_real_iff_isOrthonormalCols V).mp hV,
    by simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using htr⟩

end KyFanMin

/-! ### 3. Positive-Definite Spectral Square Root, Inverse Square Root, and Whitening -/

section SpectralSqrt

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

/-- Uniqueness of positive-definite matrix square roots over any `RCLike` field. -/
theorem PosDef.posDef_sqrt_unique {S₁ S₂ B : Matrix n n 𝕜}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (h₁ : S₁ * S₁ = B) (h₂ : S₂ * S₂ = B) :
    S₁ = S₂ := by
  classical
  have hT₁ := isSymmetric_toEuclideanLin_iff.mpr hS₁.isHermitian
  have hT₂ := isSymmetric_toEuclideanLin_iff.mpr hS₂.isHermitian
  let u := hT₁.eigenvectorBasis finrank_euclideanSpace
  let v := hT₂.eigenvectorBasis finrank_euclideanSpace
  let α := hT₁.eigenvalues finrank_euclideanSpace
  let β := hT₂.eigenvalues finrank_euclideanSpace
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hα : ∀ i, 0 < α i := fun i ↦ by
    simpa [α, IsHermitian.eigenvalues, IsHermitian.eigenvalues₀, e] using hS₁.eigenvalues_pos (e i)
  have hβ : ∀ j, 0 < β j := fun j ↦ by
    simpa [β, IsHermitian.eigenvalues, IsHermitian.eigenvalues₀, e] using hS₂.eigenvalues_pos (e j)
  have hS_sq : ∀ x, S₁.toEuclideanLin (S₁.toEuclideanLin x) =
      S₂.toEuclideanLin (S₂.toEuclideanLin x) := fun x ↦ by
    ext i; change (S₁ *ᵥ (S₁ *ᵥ x.ofLp)) i = (S₂ *ᵥ (S₂ *ᵥ x.ofLp)) i
    simp only [mulVec_mulVec, h₁, h₂]
  have hij : ∀ i j, ⟪v j, S₁.toEuclideanLin (u i)⟫_𝕜 = ⟪v j, S₂.toEuclideanLin (u i)⟫_𝕜 := by
    intro i j
    have hlhs : ⟪v j, S₁.toEuclideanLin (u i)⟫_𝕜 = (α i : 𝕜) * ⟪v j, u i⟫_𝕜 := by
      rw [show u i = hT₁.eigenvectorBasis finrank_euclideanSpace i from rfl,
        hT₁.apply_eigenvectorBasis finrank_euclideanSpace i, inner_smul_right]
    have hrhs : ⟪v j, S₂.toEuclideanLin (u i)⟫_𝕜 = (β j : 𝕜) * ⟪v j, u i⟫_𝕜 := by
      rw [← hT₂ (v j) (u i), show v j = hT₂.eigenvectorBasis finrank_euclideanSpace j from rfl,
        hT₂.apply_eigenvectorBasis finrank_euclideanSpace j, inner_smul_left, RCLike.conj_ofReal]
    rw [hlhs, hrhs]; by_cases h0 : ⟪v j, u i⟫_𝕜 = 0
    · simp [h0]
    · have h1 : ⟪v j, S₁.toEuclideanLin (S₁.toEuclideanLin (u i))⟫_𝕜 =
          ((α i : 𝕜) ^ 2) * ⟪v j, u i⟫_𝕜 := by
        rw [show u i = hT₁.eigenvectorBasis finrank_euclideanSpace i from rfl,
          hT₁.apply_eigenvectorBasis finrank_euclideanSpace i, map_smul,
          hT₁.apply_eigenvectorBasis finrank_euclideanSpace i, inner_smul_right,
          inner_smul_right]; dsimp [α]; ring
      have h2 : ⟪v j, S₂.toEuclideanLin (S₂.toEuclideanLin (u i))⟫_𝕜 =
          ((β j : 𝕜) ^ 2) * ⟪v j, u i⟫_𝕜 := by
        rw [← hT₂ (v j) _, show v j = hT₂.eigenvectorBasis finrank_euclideanSpace j from rfl,
          hT₂.apply_eigenvectorBasis finrank_euclideanSpace j, inner_smul_left,
          RCLike.conj_ofReal, ← hT₂ (hT₂.eigenvectorBasis finrank_euclideanSpace j) _,
          hT₂.apply_eigenvectorBasis finrank_euclideanSpace j, inner_smul_left, RCLike.conj_ofReal]
        dsimp [β]; ring
      have hsq : ((α i : 𝕜) ^ 2) * ⟪v j, u i⟫_𝕜 = ((β j : 𝕜) ^ 2) * ⟪v j, u i⟫_𝕜 := by
        rw [← h1, hS_sq (u i), h2]
      have hαβ_sq : (α i) ^ 2 = (β j) ^ 2 := RCLike.ofReal_injective (K := 𝕜)
        (by simpa [RCLike.ofReal_pow] using mul_right_cancel₀ h0 hsq)
      rw [show α i = β j by nlinarith [hα i, hβ j]]
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [← u.sum_repr' x, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  rw [← v.sum_repr' (S₁.toEuclideanLin (u i)), ← v.sum_repr' (S₂.toEuclideanLin (u i))]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hij i j]

variable [DecidableEq n]

/-- The positive-definite spectral square root `B^{1/2}` of `B : Matrix n n 𝕜` (`B.PosDef`). -/
noncomputable def PosDef.spectralSqrt {B : Matrix n n 𝕜} (hB : B.PosDef) : Matrix n n 𝕜 :=
  (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
    diagonal (fun i ↦ RCLike.ofReal (Real.sqrt (hB.isHermitian.eigenvalues i))) *
    (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ

/-- Definitional expansion of `Matrix.PosDef.spectralSqrt`. -/
theorem PosDef.spectralSqrt_def {B : Matrix n n 𝕜} (hB : B.PosDef) :
    hB.spectralSqrt = (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ RCLike.ofReal (Real.sqrt (hB.isHermitian.eigenvalues i))) *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by rfl

/-- Entrywise evaluation of `Matrix.PosDef.spectralSqrt`. -/
@[simp] theorem PosDef.spectralSqrt_apply {B : Matrix n n 𝕜} (hB : B.PosDef) (i j : n) :
    hB.spectralSqrt i j = (((hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun k ↦ RCLike.ofReal (Real.sqrt (hB.isHermitian.eigenvalues k))) *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ : Matrix n n 𝕜)) i j := by rfl

/-- The positive-definite spectral inverse square root `B^{-1/2}` of `B : Matrix n n 𝕜`. -/
noncomputable def PosDef.spectralInvSqrt {B : Matrix n n 𝕜} (hB : B.PosDef) : Matrix n n 𝕜 :=
  (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
    diagonal (fun i ↦ RCLike.ofReal (Real.sqrt (hB.isHermitian.eigenvalues i))⁻¹) *
    (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ

/-- Definitional expansion of `Matrix.PosDef.spectralInvSqrt`. -/
theorem PosDef.spectralInvSqrt_def {B : Matrix n n 𝕜} (hB : B.PosDef) :
    hB.spectralInvSqrt = (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ RCLike.ofReal (Real.sqrt (hB.isHermitian.eigenvalues i))⁻¹) *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by rfl

/-- Entrywise evaluation of `Matrix.PosDef.spectralInvSqrt`. -/
@[simp] theorem PosDef.spectralInvSqrt_apply {B : Matrix n n 𝕜} (hB : B.PosDef) (i j : n) :
    hB.spectralInvSqrt i j = (((hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun k ↦ RCLike.ofReal (Real.sqrt (hB.isHermitian.eigenvalues k))⁻¹) *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ : Matrix n n 𝕜)) i j := by rfl

private lemma isHermitian_unitary_conj_diagonal_real (U : Matrix n n 𝕜) (d : n → ℝ) :
    (U * diagonal (fun i ↦ RCLike.ofReal (d i)) * Uᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j; simp [diagonal_apply, RCLike.star_def]

private lemma unitary_conj_diagonal_mul (U : Matrix.unitaryGroup n 𝕜) (f g : n → ℝ) :
    ((U : Matrix n n 𝕜) * diagonal (fun i ↦ RCLike.ofReal (f i)) * (U : Matrix n n 𝕜)ᴴ) *
        ((U : Matrix n n 𝕜) * diagonal (fun i ↦ RCLike.ofReal (g i)) * (U : Matrix n n 𝕜)ᴴ) =
      (U : Matrix n n 𝕜) * diagonal (fun i ↦ RCLike.ofReal (f i * g i)) *
        (U : Matrix n n 𝕜)ᴴ := by
  have hU_left : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  calc ((U : Matrix n n 𝕜) * diagonal (fun i ↦ RCLike.ofReal (f i)) * (U : Matrix n n 𝕜)ᴴ) *
        ((U : Matrix n n 𝕜) * diagonal (fun i ↦ RCLike.ofReal (g i)) * (U : Matrix n n 𝕜)ᴴ)
      = (U : Matrix n n 𝕜) * (diagonal (fun i ↦ RCLike.ofReal (f i)) *
          ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) *
          diagonal (fun i ↦ RCLike.ofReal (g i))) * (U : Matrix n n 𝕜)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n 𝕜) * diagonal (fun i ↦ RCLike.ofReal (f i * g i)) *
          (U : Matrix n n 𝕜)ᴴ := by
          rw [hU_left, Matrix.mul_one, diagonal_mul_diagonal]
          congr 2; ext i j; simp [diagonal_apply, RCLike.ofReal_mul]

private lemma unitary_conj_diagonal_mul_eq_one (U : Matrix.unitaryGroup n 𝕜) (f g : n → ℝ)
    (hfg : ∀ i, f i * g i = 1) :
    ((U : Matrix n n 𝕜) * diagonal (fun i ↦ RCLike.ofReal (f i)) * (U : Matrix n n 𝕜)ᴴ) *
        ((U : Matrix n n 𝕜) * diagonal (fun i ↦ RCLike.ofReal (g i)) *
          (U : Matrix n n 𝕜)ᴴ) = 1 := by
  rw [unitary_conj_diagonal_mul]
  have hd : diagonal (fun i ↦ RCLike.ofReal (K := 𝕜) (f i * g i)) = 1 := by
    ext i j; simp only [diagonal_apply]; split_ifs with h
    · rw [h, hfg j, RCLike.ofReal_one, one_apply_eq]
    · exact (one_apply_ne h).symm
  rw [hd, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star]
  exact Unitary.coe_mul_star_self U

/-- `hB.spectralSqrt` is Hermitian. -/
theorem PosDef.isHermitian_spectralSqrt {B : Matrix n n 𝕜} (hB : B.PosDef) :
    hB.spectralSqrt.IsHermitian := isHermitian_unitary_conj_diagonal_real _ _

/-- `hB.spectralInvSqrt` is Hermitian. -/
theorem PosDef.isHermitian_spectralInvSqrt {B : Matrix n n 𝕜} (hB : B.PosDef) :
    hB.spectralInvSqrt.IsHermitian := isHermitian_unitary_conj_diagonal_real _ _

/-- Over `ℝ`, `hB.spectralSqrt` is symmetric. -/
theorem PosDef.isSymm_spectralSqrt {B : Matrix n n ℝ} (hB : B.PosDef) : hB.spectralSqrt.IsSymm := by
  simpa only [IsSymm, ← conjTranspose_eq_transpose_of_trivial] using hB.isHermitian_spectralSqrt.eq

/-- Over `ℝ`, `hB.spectralInvSqrt` is symmetric. -/
theorem PosDef.isSymm_spectralInvSqrt {B : Matrix n n ℝ} (hB : B.PosDef) :
    hB.spectralInvSqrt.IsSymm := by
  simpa only [IsSymm, ← conjTranspose_eq_transpose_of_trivial] using
    hB.isHermitian_spectralInvSqrt.eq

/-- `hB.spectralSqrt * hB.spectralSqrt = B`. -/
theorem PosDef.spectralSqrt_mul_spectralSqrt {B : Matrix n n 𝕜} (hB : B.PosDef) :
    hB.spectralSqrt * hB.spectralSqrt = B := by
  rw [PosDef.spectralSqrt_def, unitary_conj_diagonal_mul]
  have hs := hB.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
  refine Eq.trans ?_ hs.symm; congr 2; ext i j; simp only [diagonal_apply, Function.comp_apply]
  split_ifs with hij
  · rw [hij, Real.mul_self_sqrt (le_of_lt (hB.eigenvalues_pos j))]
  · rfl

/-- `hB.spectralSqrt * hB.spectralInvSqrt = 1`. -/
theorem PosDef.spectralSqrt_mul_spectralInvSqrt {B : Matrix n n 𝕜} (hB : B.PosDef) :
    hB.spectralSqrt * hB.spectralInvSqrt = 1 := by
  rw [PosDef.spectralSqrt_def, PosDef.spectralInvSqrt_def]
  exact unitary_conj_diagonal_mul_eq_one _ _ _ fun i ↦
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)).ne'

/-- `hB.spectralInvSqrt * hB.spectralSqrt = 1`. -/
theorem PosDef.spectralInvSqrt_mul_spectralSqrt {B : Matrix n n 𝕜} (hB : B.PosDef) :
    hB.spectralInvSqrt * hB.spectralSqrt = 1 := by
  rw [PosDef.spectralInvSqrt_def, PosDef.spectralSqrt_def]
  exact unitary_conj_diagonal_mul_eq_one _ _ _ fun i ↦
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)).ne'

/-- `hB.spectralInvSqrt * B * hB.spectralInvSqrt = 1`. -/
theorem PosDef.spectralInvSqrt_mul_self_mul_spectralInvSqrt {B : Matrix n n 𝕜} (hB : B.PosDef) :
    hB.spectralInvSqrt * B * hB.spectralInvSqrt = 1 := by
  have h1 : hB.spectralInvSqrt * B = hB.spectralSqrt := by
    simpa only [← Matrix.mul_assoc, hB.spectralInvSqrt_mul_spectralSqrt, Matrix.one_mul] using
      congrArg (hB.spectralInvSqrt * ·) hB.spectralSqrt_mul_spectralSqrt.symm
  rw [h1, hB.spectralSqrt_mul_spectralInvSqrt]

/-- `hB.spectralSqrt` is invertible. -/
theorem PosDef.isUnit_spectralSqrt {B : Matrix n n 𝕜} (hB : B.PosDef) : IsUnit hB.spectralSqrt :=
  ⟨⟨hB.spectralSqrt, hB.spectralInvSqrt, hB.spectralSqrt_mul_spectralInvSqrt,
    hB.spectralInvSqrt_mul_spectralSqrt⟩, rfl⟩

/-- `hB.spectralInvSqrt` is invertible. -/
theorem PosDef.isUnit_spectralInvSqrt {B : Matrix n n 𝕜} (hB : B.PosDef) :
    IsUnit hB.spectralInvSqrt :=
  ⟨⟨hB.spectralInvSqrt, hB.spectralSqrt, hB.spectralInvSqrt_mul_spectralSqrt,
    hB.spectralSqrt_mul_spectralInvSqrt⟩, rfl⟩

private lemma posDef_unitary_conj_diagonal_pos
    (U : Matrix.unitaryGroup n 𝕜) (d : n → ℝ) (hd : ∀ i, 0 < d i) :
    ((U : Matrix n n 𝕜) * diagonal (fun i ↦ RCLike.ofReal (d i)) *
      (U : Matrix n n 𝕜)ᴴ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_unitary_conj_diagonal_real (U : Matrix n n 𝕜) d) fun x hx ↦ ?_
  let y : n → 𝕜 := (U : Matrix n n 𝕜)ᴴ *ᵥ x
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by
    have hUr : (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star]; exact Unitary.coe_mul_star_self U
    calc x = ((U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ) *ᵥ x := by rw [hUr, one_mulVec]
      _ = (U : Matrix n n 𝕜) *ᵥ y := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hy0, mulVec_zero])
  have hquad : star x ⬝ᵥ (((U : Matrix n n 𝕜) * diagonal (fun i ↦ RCLike.ofReal (d i)) *
        (U : Matrix n n 𝕜)ᴴ) *ᵥ x) = RCLike.ofReal (∑ i : n, d i * ‖y i‖ ^ 2) := by
    have hMx : ((U : Matrix n n 𝕜) * diagonal (fun i ↦ RCLike.ofReal (d i)) *
        (U : Matrix n n 𝕜)ᴴ) *ᵥ x =
        (U : Matrix n n 𝕜) *ᵥ (diagonal (fun i ↦ RCLike.ofReal (d i)) *ᵥ y) := by
      simp only [y, ← mulVec_mulVec]
    rw [hMx, dotProduct_mulVec, show star x ᵥ* (U : Matrix n n 𝕜) = star y by
      simp only [y, star_mulVec, conjTranspose_conjTranspose], RCLike.ofReal_sum]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, ← starRingEnd_apply, RCLike.conj_mul, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul]
  rw [hquad]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
  exact (RCLike.ofReal_pos (K := 𝕜)).mpr
    (Finset.sum_pos' (fun i _ ↦ mul_nonneg (le_of_lt (hd i)) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩)

/-- `hB.spectralSqrt` is positive definite. -/
theorem PosDef.posDef_spectralSqrt {B : Matrix n n 𝕜} (hB : B.PosDef) : hB.spectralSqrt.PosDef :=
  posDef_unitary_conj_diagonal_pos hB.isHermitian.eigenvectorUnitary
    (fun i ↦ Real.sqrt (hB.isHermitian.eigenvalues i))
    (fun i ↦ Real.sqrt_pos.mpr (hB.eigenvalues_pos i))

/-- `hB.spectralInvSqrt` is positive definite. -/
theorem PosDef.posDef_spectralInvSqrt {B : Matrix n n 𝕜} (hB : B.PosDef) :
    hB.spectralInvSqrt.PosDef :=
  posDef_unitary_conj_diagonal_pos hB.isHermitian.eigenvectorUnitary
    (fun i ↦ (Real.sqrt (hB.isHermitian.eigenvalues i))⁻¹)
    (fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)))

omit [DecidableEq n] in
private lemma map_star_mul (A B : Matrix n n ℂ) : (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply]

/-- Entrywise conjugation of `hB.spectralSqrt` equals `(B.map star)`'s spectral square root. -/
theorem PosDef.spectralSqrt_map_star {B : Matrix n n ℂ}
    (hB : B.PosDef) (hBc : (B.map star).PosDef) :
    hB.spectralSqrt.map star = hBc.spectralSqrt := by
  have hS_pos : (hB.spectralSqrt.map star).PosDef := by
    have hHerm : (hB.spectralSqrt.map star).IsHermitian := by
      ext i j; simpa [conjTranspose_apply, Matrix.map_apply] using
        congrArg star (congrFun (congrFun hB.isHermitian_spectralSqrt.eq i) j)
    refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hsx : star x ≠ 0 := fun h0 ↦ hx (by simpa using congrArg star h0)
    have hpos := hB.posDef_spectralSqrt.dotProduct_mulVec_pos hsx
    have hst : star (star (star x) ⬝ᵥ (hB.spectralSqrt *ᵥ star x)) =
        star x ⬝ᵥ ((hB.spectralSqrt.map star) *ᵥ x) := by
      simp [dotProduct, mulVec, Matrix.map_apply, star_sum, star_mul', mul_comm]
    rw [← hst]; exact Complex.lt_def.mpr ⟨by simpa using (Complex.lt_def.mp hpos).1,
      by simpa using (Complex.lt_def.mp hpos).2.symm⟩
  exact posDef_sqrt_unique hS_pos hBc.posDef_spectralSqrt
    (by rw [← map_star_mul, hB.spectralSqrt_mul_spectralSqrt]) hBc.spectralSqrt_mul_spectralSqrt

/-- Entrywise conjugation of `hB.spectralInvSqrt` equals `(B.map star)`'s inverse square root. -/
theorem PosDef.spectralInvSqrt_map_star {B : Matrix n n ℂ}
    (hB : B.PosDef) (hBc : (B.map star).PosDef) :
    hB.spectralInvSqrt.map star = hBc.spectralInvSqrt := by
  calc hB.spectralInvSqrt.map star
      = hBc.spectralInvSqrt * (hB.spectralSqrt.map star * hB.spectralInvSqrt.map star) := by
          rw [← Matrix.mul_assoc, hB.spectralSqrt_map_star hBc,
            hBc.spectralInvSqrt_mul_spectralSqrt, Matrix.one_mul]
    _ = hBc.spectralInvSqrt := by
          rw [← map_star_mul, hB.spectralSqrt_mul_spectralInvSqrt,
            show (1 : Matrix n n ℂ).map star = 1 by ext i j; simp [Matrix.one_apply],
            Matrix.mul_one]

/-- Over `ℝ`, `hB.spectralSqrt` coincides with `Matrix.covSqrt B`. -/
theorem PosDef.spectralSqrt_eq_covSqrt {B : Matrix n n ℝ} (hB : B.PosDef) :
    hB.spectralSqrt = covSqrt B :=
  (hB.posSemidef.eq_covSqrt_iff hB.posDef_spectralSqrt.posSemidef).mpr
    hB.spectralSqrt_mul_spectralSqrt

/-- Over `ℝ`, `hB.spectralInvSqrt` coincides with `Matrix.posDefInvSqrt B`. -/
theorem PosDef.spectralInvSqrt_eq_posDefInvSqrt {B : Matrix n n ℝ} (hB : B.PosDef) :
    hB.spectralInvSqrt = posDefInvSqrt B := by
  rw [posDefInvSqrt_def, ← hB.spectralSqrt_eq_covSqrt]
  exact (inv_eq_left_inv hB.spectralInvSqrt_mul_spectralSqrt).symm

/-- The whitened matrix `B^{-1/2} A B^{-1/2}` associated with a Hermitian pencil `(A, B)`. -/
noncomputable def IsHermitian.whitenedMatrix {A B : Matrix n n 𝕜}
    (_hA : A.IsHermitian) (hB : B.PosDef) : Matrix n n 𝕜 :=
  hB.spectralInvSqrt * A * hB.spectralInvSqrt

/-- Definitional expansion of `Matrix.IsHermitian.whitenedMatrix`. -/
theorem IsHermitian.whitenedMatrix_def {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    hA.whitenedMatrix hB = hB.spectralInvSqrt * A * hB.spectralInvSqrt := by rfl

/-- Entrywise evaluation of `Matrix.IsHermitian.whitenedMatrix`. -/
@[simp] theorem IsHermitian.whitenedMatrix_apply {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) (i j : n) :
    hA.whitenedMatrix hB i j = (hB.spectralInvSqrt * A * hB.spectralInvSqrt) i j := by rfl

/-- The whitened matrix `B^{-1/2} A B^{-1/2}` of a Hermitian matrix `A` is Hermitian. -/
theorem IsHermitian.isHermitian_whitenedMatrix {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) : (hA.whitenedMatrix hB).IsHermitian := by
  rw [IsHermitian.whitenedMatrix_def, IsHermitian, conjTranspose_mul, conjTranspose_mul,
    hB.isHermitian_spectralInvSqrt.eq, hA.eq, Matrix.mul_assoc]

/-- The generalized eigenvalues `μ₁ ≥ … ≥ μ_n` of `(A, B)`, defined via `whitenedMatrix`. -/
noncomputable def IsHermitian.genEigenvalues₀ {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) : Fin (Fintype.card n) → ℝ :=
  (hA.isHermitian_whitenedMatrix hB).eigenvalues₀

/-- Definitional expansion of `Matrix.IsHermitian.genEigenvalues₀`. -/
theorem IsHermitian.genEigenvalues₀_def {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    hA.genEigenvalues₀ hB = (hA.isHermitian_whitenedMatrix hB).eigenvalues₀ := by rfl

/-- Pointwise evaluation of `Matrix.IsHermitian.genEigenvalues₀`. -/
@[simp] theorem IsHermitian.genEigenvalues₀_apply {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) (k : Fin (Fintype.card n)) :
    hA.genEigenvalues₀ hB k = (hA.isHermitian_whitenedMatrix hB).eigenvalues₀ k := by rfl

/-- The generalized eigenvalues `hA.genEigenvalues₀ hB` are non-increasing. -/
theorem IsHermitian.genEigenvalues₀_antitone {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) : Antitone (hA.genEigenvalues₀ hB) :=
  (hA.isHermitian_whitenedMatrix hB).eigenvalues₀_antitone

/-- For `B = 1`, `hA.genEigenvalues₀ PosDef.one` coincides with `hA.eigenvalues₀`. -/
theorem IsHermitian.genEigenvalues₀_one {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.genEigenvalues₀ (PosDef.one : (1 : Matrix n n 𝕜).PosDef) = hA.eigenvalues₀ := by
  have hsqrt1 : (PosDef.one : (1 : Matrix n n 𝕜).PosDef).spectralSqrt = 1 :=
    PosDef.posDef_sqrt_unique PosDef.one.posDef_spectralSqrt PosDef.one
      PosDef.one.spectralSqrt_mul_spectralSqrt (Matrix.mul_one 1)
  have h1 : (PosDef.one : (1 : Matrix n n 𝕜).PosDef).spectralInvSqrt = 1 := by
    have hmul := (PosDef.one : (1 : Matrix n n 𝕜).PosDef).spectralInvSqrt_mul_spectralSqrt
    rwa [hsqrt1, Matrix.mul_one] at hmul
  rw [IsHermitian.genEigenvalues₀_def]; congr 1
  rw [IsHermitian.whitenedMatrix_def, h1, Matrix.one_mul, Matrix.mul_one]

/-- Every generalized eigenvalue admits a nonzero generalized eigenvector `A *ᵥ v = μ • (B *ᵥ v)`.
-/
theorem IsHermitian.exists_genEigenvector_genEigenvalues₀
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) (k : Fin (Fintype.card n)) :
    ∃ v : n → 𝕜, v ≠ 0 ∧ A *ᵥ v = (hA.genEigenvalues₀ hB k) • (B *ᵥ v) := by
  let M := hA.whitenedMatrix hB; let hM := hA.isHermitian_whitenedMatrix hB
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let u : n → 𝕜 := ⇑(hM.eigenvectorBasis (e k))
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h1 := hM.eigenvectorBasis.orthonormal.1 (e k)
    have hz : ‖(hM.eigenvectorBasis (e k) : EuclideanSpace 𝕜 n)‖ = 0 := by
      rw [EuclideanSpace.norm_eq]; simp [u, h0]
    linarith
  have hMu : M *ᵥ u = (hA.genEigenvalues₀ hB k) • u := by
    simpa [IsHermitian.eigenvalues, e] using hM.mulVec_eigenvectorBasis (e k)
  refine ⟨hB.spectralInvSqrt *ᵥ u, fun hv0 ↦ hu_ne ?_, ?_⟩
  · calc u = (hB.spectralSqrt * hB.spectralInvSqrt) *ᵥ u := by
          rw [hB.spectralSqrt_mul_spectralInvSqrt, one_mulVec]
      _ = hB.spectralSqrt *ᵥ (hB.spectralInvSqrt *ᵥ u) := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hv0, mulVec_zero]
  · have hAv : A *ᵥ (hB.spectralInvSqrt *ᵥ u) = hB.spectralSqrt *ᵥ (M *ᵥ u) := by
      have h1 : A * hB.spectralInvSqrt = hB.spectralSqrt * M := by
        dsimp only [M]; rw [IsHermitian.whitenedMatrix_def, ← Matrix.mul_assoc hB.spectralSqrt,
          ← Matrix.mul_assoc hB.spectralSqrt, hB.spectralSqrt_mul_spectralInvSqrt, Matrix.one_mul]
      rw [mulVec_mulVec, h1, ← mulVec_mulVec]
    have hBv : B *ᵥ (hB.spectralInvSqrt *ᵥ u) = hB.spectralSqrt *ᵥ u := by
      have h1 : B * hB.spectralInvSqrt = hB.spectralSqrt := by
        simpa only [Matrix.mul_assoc, hB.spectralSqrt_mul_spectralInvSqrt, Matrix.mul_one] using
          congrArg (· * hB.spectralInvSqrt) hB.spectralSqrt_mul_spectralSqrt.symm
      rw [mulVec_mulVec, h1]
    rw [hAv, hMu, hBv, mulVec_smul]

end SpectralSqrt

/-! ### 4. Generalized Ky Fan Trace Maximization and Minimization -/

section GeneralizedKyFan

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma unitaryCols_spectralSqrt_mul_iff {m d : ℕ} {B : Matrix (Fin m) (Fin m) 𝕜}
    (hB : B.PosDef) (V : Matrix (Fin m) (Fin d) 𝕜) :
    (hB.spectralSqrt * V).IsUnitaryCols ↔ Vᴴ * B * V = 1 := by
  rw [isUnitaryCols_iff, conjTranspose_mul, hB.isHermitian_spectralSqrt.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc hB.spectralSqrt, hB.spectralSqrt_mul_spectralSqrt, Matrix.mul_assoc]

private lemma conjTranspose_mul_whitened_mul_spectralSqrt {m d : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (V : Matrix (Fin m) (Fin d) 𝕜) :
    (hB.spectralSqrt * V)ᴴ * (hA.whitenedMatrix hB) * (hB.spectralSqrt * V) = Vᴴ * A * V := by
  rw [conjTranspose_mul, hB.isHermitian_spectralSqrt.eq, IsHermitian.whitenedMatrix_def]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc hB.spectralSqrt, hB.spectralSqrt_mul_spectralInvSqrt, Matrix.one_mul,
    ← Matrix.mul_assoc hB.spectralInvSqrt, hB.spectralInvSqrt_mul_spectralSqrt, Matrix.one_mul]

private lemma whitened_lift {m d : ℕ} {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) {W : Matrix (Fin m) (Fin d) 𝕜} (hW : W.IsUnitaryCols) :
    (hB.spectralInvSqrt * W)ᴴ * B * (hB.spectralInvSqrt * W) = 1 ∧
      RCLike.re (((hB.spectralInvSqrt * W)ᴴ * A * (hB.spectralInvSqrt * W)).trace) =
        RCLike.re ((Wᴴ * hA.whitenedMatrix hB * W).trace) := by
  have hSV : hB.spectralSqrt * (hB.spectralInvSqrt * W) = W := by
    rw [← Matrix.mul_assoc, hB.spectralSqrt_mul_spectralInvSqrt, Matrix.one_mul]
  refine ⟨(unitaryCols_spectralSqrt_mul_iff hB _).mp (hSV.symm ▸ hW), ?_⟩
  rw [← conjTranspose_mul_whitened_mul_spectralSqrt hA hB, hSV]

/-- **Generalized Ky Fan trace maximization (Hermitian pencil `(A, B)`)**. -/
theorem IsHermitian.re_trace_conjTranspose_mul_mul_le_sum_genEigenvalues₀ {m d : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    {V : Matrix (Fin m) (Fin d) 𝕜} (hVB : Vᴴ * B * V = 1) :
    RCLike.re ((Vᴴ * A * V).trace) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
      hA.genEigenvalues₀ hB (Fin.cast (Fintype.card_fin m).symm j) := by
  rw [← conjTranspose_mul_whitened_mul_spectralSqrt hA hB V]
  exact (hA.isHermitian_whitenedMatrix hB).re_trace_conjTranspose_mul_mul_le_sum_eigenvalues₀
    ((unitaryCols_spectralSqrt_mul_iff hB V).mpr hVB)

/-- **Attainment of generalized Ky Fan trace maximum (Hermitian pencil `(A, B)`)**. -/
theorem IsHermitian.exists_re_trace_eq_sum_genEigenvalues₀ {m d : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) (hd : d ≤ m) :
    ∃ V : Matrix (Fin m) (Fin d) 𝕜, Vᴴ * B * V = 1 ∧ RCLike.re ((Vᴴ * A * V).trace) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
        hA.genEigenvalues₀ hB (Fin.cast (Fintype.card_fin m).symm j) := by
  obtain ⟨W, hW, htr⟩ :=
    (hA.isHermitian_whitenedMatrix hB).exists_isUnitaryCols_re_trace_eq_sum_eigenvalues₀ hd
  obtain ⟨hVB, htr'⟩ := whitened_lift hA hB hW; exact ⟨hB.spectralInvSqrt * W, hVB, htr'.trans htr⟩

/-- **Generalized Ky Fan trace minimization (Hermitian pencil `(A, B)`)**. -/
theorem IsHermitian.sum_smallest_genEigenvalues₀_le_re_trace_conjTranspose_mul_mul {m d : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    {V : Matrix (Fin m) (Fin d) 𝕜} (hVB : Vᴴ * B * V = 1) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
        hA.genEigenvalues₀ hB (Fin.cast (Fintype.card_fin m).symm j) ≤
      RCLike.re ((Vᴴ * A * V).trace) := by
  rw [← conjTranspose_mul_whitened_mul_spectralSqrt hA hB V]
  exact (hA.isHermitian_whitenedMatrix
    hB).sum_smallest_eigenvalues₀_le_re_trace_conjTranspose_mul_mul
    ((unitaryCols_spectralSqrt_mul_iff hB V).mpr hVB)

/-- **Attainment of generalized Ky Fan trace minimum (Hermitian pencil `(A, B)`)**. -/
theorem IsHermitian.exists_re_trace_eq_sum_smallest_genEigenvalues₀ {m d : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) (hd : d ≤ m) :
    ∃ V : Matrix (Fin m) (Fin d) 𝕜, Vᴴ * B * V = 1 ∧ RCLike.re ((Vᴴ * A * V).trace) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
        hA.genEigenvalues₀ hB (Fin.cast (Fintype.card_fin m).symm j) := by
  obtain ⟨W, hW, htr⟩ := (hA.isHermitian_whitenedMatrix
    hB).exists_isUnitaryCols_re_trace_eq_sum_smallest_eigenvalues₀ hd
  obtain ⟨hVB, htr'⟩ := whitened_lift hA hB hW; exact ⟨hB.spectralInvSqrt * W, hVB, htr'.trans htr⟩

/-- **Generalized Ky Fan trace maximization (real symmetric pencil `(A, B)`)**. -/
theorem IsSymm.trace_transpose_mul_mul_le_sum_genEigenvalues₀ {m d : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    {V : Matrix (Fin m) (Fin d) ℝ} (hVB : Vᵀ * B * V = 1) :
    (Vᵀ * A * V).trace ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
      hA.isHermitian_of_real.genEigenvalues₀ hB (Fin.cast (Fintype.card_fin m).symm j) := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    hA.isHermitian_of_real.re_trace_conjTranspose_mul_mul_le_sum_genEigenvalues₀ hB
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hVB)

/-- **Attainment of generalized Ky Fan trace maximum (real symmetric pencil `(A, B)`)**. -/
theorem IsSymm.exists_trace_eq_sum_genEigenvalues₀ {m d : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hB : B.PosDef) (hd : d ≤ m) :
    ∃ V : Matrix (Fin m) (Fin d) ℝ, Vᵀ * B * V = 1 ∧ (Vᵀ * A * V).trace =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
        hA.isHermitian_of_real.genEigenvalues₀ hB (Fin.cast (Fintype.card_fin m).symm j) := by
  obtain ⟨V, hVB, htr⟩ := hA.isHermitian_of_real.exists_re_trace_eq_sum_genEigenvalues₀ hB hd
  exact ⟨V, by simpa only [conjTranspose_eq_transpose_of_trivial] using hVB,
    by simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using htr⟩

/-- **Generalized Ky Fan trace minimization (real symmetric pencil `(A, B)`)**. -/
theorem IsSymm.sum_smallest_genEigenvalues₀_le_trace_transpose_mul_mul {m d : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    {V : Matrix (Fin m) (Fin d) ℝ} (hVB : Vᵀ * B * V = 1) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
        hA.isHermitian_of_real.genEigenvalues₀ hB (Fin.cast (Fintype.card_fin m).symm j) ≤
      (Vᵀ * A * V).trace := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    hA.isHermitian_of_real.sum_smallest_genEigenvalues₀_le_re_trace_conjTranspose_mul_mul hB
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hVB)

/-- **Attainment of generalized Ky Fan trace minimum (real symmetric pencil `(A, B)`)**. -/
theorem IsSymm.exists_trace_eq_sum_smallest_genEigenvalues₀ {m d : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hB : B.PosDef) (hd : d ≤ m) :
    ∃ V : Matrix (Fin m) (Fin d) ℝ, Vᵀ * B * V = 1 ∧ (Vᵀ * A * V).trace =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
        hA.isHermitian_of_real.genEigenvalues₀ hB (Fin.cast (Fintype.card_fin m).symm j) := by
  obtain ⟨V, hVB, htr⟩ :=
    hA.isHermitian_of_real.exists_re_trace_eq_sum_smallest_genEigenvalues₀ hB hd
  exact ⟨V, by simpa only [conjTranspose_eq_transpose_of_trivial] using hVB,
    by simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using htr⟩

end GeneralizedKyFan

/-! ### 5. Non-Degenerate `2 × 2` Concrete Witnesses -/

section Witnesses

/-- Non-degenerate `2 × 2` complex Hermitian Ky Fan witness: diagonal `3` and off-diagonal `1`
achieves trace `4` on `V = (1 / √2) [1, 1]ᵀ`. -/
theorem exists_isHermitian_fin_two_kyFan_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 1) ℂ),
      A.IsHermitian ∧ A 0 1 ≠ 0 ∧ V.IsUnitaryCols ∧ RCLike.re ((Vᴴ * A * V).trace) = 4 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 3 else 1
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ c
  have hc_sq : star c * c = (2⁻¹ : ℂ) := by
    simp only [c, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  refine ⟨A, V, by ext i j; fin_cases i <;> fin_cases j <;> simp [A], by simp [A], ?_, ?_⟩
  · rw [isUnitaryCols_iff]; ext j₁ j₂; fin_cases j₁; fin_cases j₂
    simp only [V, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.of_apply,
      one_apply_eq, hc_sq]; norm_num
  · simp only [A, V, Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply,
      Fin.sum_univ_two, conjTranspose_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero]
    rw [show (star c * 3 + star c * 1) * c + (star c * 1 + star c * 3) * c =
        8 * (star c * c) by ring, hc_sq]; norm_num

/-- Non-degenerate `2 × 2` real generalized Ky Fan witness (`A = 16 • 1`, `B` with diagonal `5`
and off-diagonal `3`, `V = (1 / 4) [1, 1]ᵀ`). -/
theorem exists_posDef_fin_two_generalized_kyFan_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ),
      A.IsSymm ∧ B.PosDef ∧ B 0 1 ≠ 0 ∧ Vᵀ * B * V = 1 ∧ (Vᵀ * A * V).trace = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 16 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 5 else 3
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (4⁻¹ : ℝ)
  have hB_symm : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB_pos : B.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hB_symm.isHermitian_of_real fun x hx ↦ ?_
    simp only [B, dotProduct, mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    rw [show x 0 * (5 * x 0 + 3 * x 1) + x 1 * (3 * x 0 + 5 * x 1) =
        4 * (x 0 + x 1) ^ 2 + (x 0 - x 1) ^ 2 by ring]
    by_cases hsum : x 0 + x 1 = 0
    · have hdiff : x 0 - x 1 ≠ 0 := fun hd ↦ hx (by ext i; fin_cases i <;> simp <;> linarith)
      rw [hsum]; linarith [sq_pos_of_ne_zero hdiff]
    · linarith [mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_ne_zero hsum), sq_nonneg (x 0 - x 1)]
  refine ⟨A, B, V, by ext i j; fin_cases i <;> fin_cases j <;> simp [A], hB_pos, by simp [B],
    ?_, ?_⟩
  · ext j₁ j₂
    fin_cases j₁; fin_cases j₂
    simp [V, B, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
    norm_num
  · simp [A, V, Matrix.trace, Matrix.mul_apply, Function.swap]; norm_num
end Witnesses
end Matrix
