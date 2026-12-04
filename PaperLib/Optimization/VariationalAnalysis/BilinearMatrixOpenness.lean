/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LocalOpenness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Pointwise Local Openness of Bilinear Matrix Multiplication and Scalar-Vector Multiplication

This module characterizes pointwise local openness of bilinear matrix multiplication
`(A, B) ↦ A * B` on `Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ`
(Nouiehed, Razaviyayn, and Lee 2022, Proposition 1), establishes the dimension-rank
characterization and `min m n ≤ z` necessity bound, formalizes Rudin's `2 × 2` matrix
multiplication counterexamples (`Matrix.not_isLocallyOpenAt_mul_two` and
`Matrix.not_isOpenMap_mul_square`), and develops the exact locus of pointwise local openness and
variational local-minima transfer for Euclidean scalar-vector multiplication `(u, ν) ↦ ν • u`
together with its equivalence to the `n × 1 × 1` matrix multiplication theorem.

## Main declarations

- `Matrix.surjective_mulVecLin_iff_rank_eq`, `Matrix.injective_mulVecLin_iff_rank_eq`,
  `Matrix.injective_mulVecLin_iff_surjective_transpose`,
  `Matrix.surjective_mulVecLin_iff_det_mul_transpose_ne_zero`: full row-rank and full column-rank
  equivalences for `Matrix.mulVecLin`.
- `Matrix.isLocallyOpenAt_mul_of_row_or_col_rank`, `Matrix.row_or_col_rank_of_isLocallyOpenAt_mul`,
  `Matrix.isLocallyOpenAt_mul_iff`, `Matrix.isLocallyOpenAt_mul_iff_rank`,
  `Matrix.min_le_of_isLocallyOpenAt_mul`, `Matrix.isOpenMap_mul_of_add_sub_one_le`: full
  if-and-only-if characterization of pointwise local openness of matrix multiplication for arbitrary
  dimensions `m, z, n : ℕ`, dimension-rank criterion, and global openness regime `m + n - 1 ≤ z`.
- `Matrix.not_isLocallyOpenAt_mul_two`, `Matrix.not_isOpenMap_mul_square`: Rudin's `2 × 2`
  counterexamples and general `n ≥ 2` square-matrix failure of global openness.
- `Optimization.isLocallyOpenAt_smul_euclidean`,
  `Optimization.not_isLocallyOpenAt_smul_euclidean_of_ne`,
  `Optimization.isLocallyOpenAt_smul_euclidean_iff`,
  `Optimization.not_isLocallyOpenAt_smul_euclidean_two`,
  `Optimization.isLocalMin_of_comp_smul_euclidean`,
  `Optimization.isLocalMin_comp_smul_euclidean_iff`,
  `Optimization.isLocallyOpenAt_smul_euclidean_iff_matrix`: pointwise local openness locus for
  Euclidean scalar-vector multiplication `(u, ν) ↦ ν • u`, local-minima transfer, and reduction
  to the `n × 1 × 1` matrix multiplication criterion.
-/

public section

open Filter Set Topology Module Polynomial
open scoped RealInnerProductSpace

/-! ### Full row-rank and column-rank characterizations -/

namespace Matrix

section RankEquiv

/-- Over a field, `A.mulVecLin` is surjective if and only if `A` has full row rank. -/
theorem surjective_mulVecLin_iff_rank_eq {m n R : Type*} [Field R] [Fintype m] [Fintype n]
    (A : Matrix m n R) : Function.Surjective A.mulVecLin ↔ A.rank = Fintype.card m := by
  simpa [Matrix.coe_mulVecLin] using Matrix.mulVec_surjective_iff_rank_eq_card (M := A)

/-- Over a field, `B.mulVecLin` is injective if and only if `B` has full column rank. -/
theorem injective_mulVecLin_iff_rank_eq {m n R : Type*} [Field R] [Fintype n]
    (B : Matrix m n R) : Function.Injective B.mulVecLin ↔ B.rank = Fintype.card n := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hsum := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_pi R, ← Matrix.rank] at hsum; omega

/-- Over a field, `B.mulVecLin` is injective if and only if `Bᵀ.mulVecLin` is surjective. -/
theorem injective_mulVecLin_iff_surjective_transpose {m n R : Type*} [Field R] [Fintype m]
    [Fintype n] (B : Matrix m n R) :
    Function.Injective B.mulVecLin ↔ Function.Surjective Bᵀ.mulVecLin := by
  rw [injective_mulVecLin_iff_rank_eq, surjective_mulVecLin_iff_rank_eq, Matrix.rank_transpose]

/-- Over `ℝ`, a matrix `A : Matrix m n ℝ` has surjective `A.mulVecLin` if and only if
`(A * Aᵀ).det ≠ 0`. -/
theorem surjective_mulVecLin_iff_det_mul_transpose_ne_zero {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℝ) : Function.Surjective A.mulVecLin ↔ (A * Aᵀ).det ≠ 0 := by
  let S : Matrix m m ℝ := A * Aᵀ
  have hS_det : S.det ≠ 0 ↔ Function.Injective S.mulVec := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, Matrix.mulVec_injective_iff_isUnit]
  have hS_bij : Function.Injective S.mulVec ↔ Function.Surjective S.mulVec := by
    simpa [Matrix.coe_mulVecLin] using LinearMap.injective_iff_surjective (f := S.mulVecLin)
  rw [surjective_mulVecLin_iff_rank_eq, ← Matrix.rank_self_mul_transpose A,
    ← Matrix.mulVec_surjective_iff_rank_eq_card, ← hS_bij, ← hS_det]

end RankEquiv

/-! ### Entrywise neighborhood helpers and transpose/basis homeomorphisms -/

section Helpers

private lemma mem_nhds_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {M : Matrix m n ℝ} {U : Set (Matrix m n ℝ)} :
    U ∈ 𝓝 M ↔ ∃ ε > 0, {A : Matrix m n ℝ | ∀ i j, |A i j - M i j| < ε} ⊆ U := by
  have : Fintype m := Fintype.ofFinite m; have : Fintype n := Fintype.ofFinite n
  let e : Matrix m n ℝ ≃ₜ (m × n → ℝ) :=
    { toFun := fun A p ↦ A p.1 p.2, invFun := fun f i j ↦ f (i, j)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun p ↦ continuous_id.matrix_elem p.1 p.2
      continuous_invFun := continuous_matrix fun i j ↦ continuous_apply (i, j) }
  have he_apply : ∀ A p, e A p = A p.1 p.2 := fun _ _ ↦ rfl
  have hnhds : U ∈ 𝓝 M ↔ e.symm ⁻¹' U ∈ 𝓝 (e M) :=
    ⟨fun h ↦ e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using h),
      fun h ↦ by simpa [Set.preimage_preimage] using e.continuous.continuousAt.preimage_mem_nhds h⟩
  rw [hnhds, Metric.mem_nhds_iff]
  refine exists_congr fun ε ↦ and_congr_right fun hε ↦ ?_
  have hball : e ⁻¹' Metric.ball (e M) ε = {A : Matrix m n ℝ | ∀ i j, |A i j - M i j| < ε} := by
    ext A; rw [Set.mem_preimage, Metric.mem_ball, dist_pi_lt_iff hε, Prod.forall]
    simp [Real.dist_eq, he_apply]
  refine ⟨fun h A hA ↦ ?_, fun h f hf ↦ ?_⟩
  · have : e A ∈ Metric.ball (e M) ε := by rwa [← Set.mem_preimage, hball]
    simpa [e] using h this
  · rw [← e.right_inv f, Set.mem_preimage]; refine h ?_
    rw [← Set.mem_preimage, ← hball]; simpa [e] using hf

private def transposeHomeomorph (m n : Type*) : Matrix m n ℝ ≃ₜ Matrix n m ℝ where
  toFun A := Aᵀ
  invFun B := Bᵀ
  left_inv := Matrix.transpose_transpose
  right_inv := Matrix.transpose_transpose
  continuous_toFun := continuous_id.matrix_transpose
  continuous_invFun := continuous_id.matrix_transpose

private def conjBasisHomeomorph {l l' r r' : Type*}
    [Fintype l] [DecidableEq l] [Fintype l'] [DecidableEq l']
    [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
    (P : Matrix l' l ℝ) (P_inv : Matrix l l' ℝ) (Q : Matrix r r' ℝ) (Q_inv : Matrix r' r ℝ)
    (hPP : P * P_inv = 1) (hPP' : P_inv * P = 1) (hQQ : Q * Q_inv = 1) (hQQ' : Q_inv * Q = 1) :
    Matrix l r ℝ ≃ₜ Matrix l' r' ℝ where
  toFun A := P * A * Q
  invFun B := P_inv * B * Q_inv
  left_inv A := by
    calc P_inv * (P * A * Q) * Q_inv = (P_inv * P) * A * (Q * Q_inv) := by simp [Matrix.mul_assoc]
      _ = A := by rw [hPP', hQQ, Matrix.one_mul, Matrix.mul_one]
  right_inv B := by
    calc P * (P_inv * B * Q_inv) * Q = (P * P_inv) * B * (Q_inv * Q) := by simp [Matrix.mul_assoc]
      _ = B := by rw [hPP, hQQ', Matrix.one_mul, Matrix.mul_one]
  continuous_toFun := (continuous_const.matrix_mul
    (continuous_id : Continuous (id : Matrix l r ℝ → Matrix l r ℝ))).matrix_mul continuous_const
  continuous_invFun := (continuous_const.matrix_mul
    (continuous_id : Continuous (id : Matrix l' r' ℝ → Matrix l' r' ℝ))).matrix_mul continuous_const

end Helpers

/-! ### Sufficiency of row/column perturbability -/

section Sufficiency

private lemma isLocallyOpenAt_mul_of_row_rank {m z n : ℕ}
    (M₁ : Matrix (Fin m) (Fin z) ℝ) (M₂ : Matrix (Fin z) (Fin n) ℝ)
    (M₁' : Matrix (Fin m) (Fin z) ℝ) (hM₁'M₂ : M₁' * M₂ = 0)
    (hsurj : Function.Surjective (M₁ + M₁').mulVecLin) :
    Optimization.IsLocallyOpenAt
      (fun p : Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ ↦ p.1 * p.2) (M₁, M₂) := by
  rw [Optimization.isLocallyOpenAt_iff]; intro U hU
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨ε₁, hε₁, hball₁⟩ := mem_nhds_matrix_iff.mp hU₁
  obtain ⟨ε₂, hε₂, hball₂⟩ := mem_nhds_matrix_iff.mp hU₂
  let ε : ℝ := min ε₁ ε₂; have hε : 0 < ε := lt_min hε₁ hε₂
  let Q : Matrix (Fin m) (Fin z) ℝ[X] :=
    M₁.map Polynomial.C + (Polynomial.X : ℝ[X]) • M₁'.map Polynomial.C
  let p : ℝ[X] := (Q * Qᵀ).det
  have hp_eval : ∀ t : ℝ, p.eval t = ((M₁ + t • M₁') * (M₁ + t • M₁')ᵀ).det := fun t ↦ by
    have heval : p.eval t = ((Q * Qᵀ).map (Polynomial.evalRingHom t)).det := by
      simpa [p] using (Polynomial.evalRingHom t).map_det (Q * Qᵀ)
    have hQmap : Q.map (Polynomial.evalRingHom t) = M₁ + t • M₁' := by ext i j; simp [Q]; ring
    rw [heval, Matrix.map_mul, Matrix.transpose_map, hQmap]
  have hp_ne : p ≠ 0 := fun hp0 ↦ by
    have h1 : ((M₁ + (1 : ℝ) • M₁') * (M₁ + (1 : ℝ) • M₁')ᵀ).det = 0 := by
      rw [← hp_eval 1, hp0, Polynomial.eval_zero]
    rw [one_smul] at h1
    exact (surjective_mulVecLin_iff_det_mul_transpose_ne_zero (M₁ + M₁')).mp hsurj h1
  let S : ℝ := 1 + ∑ i : Fin m, ∑ j : Fin z, |M₁' i j|
  have hS_pos : 0 < S := by positivity
  obtain ⟨t, ⟨ht_pos, ht_lt⟩, ht_nroot⟩ :=
    (Set.Ioo_infinite (div_pos hε hS_pos)).exists_notMem_finset p.roots.toFinset
  have hp_t : p.eval t ≠ 0 := fun hzero ↦
    ht_nroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hzero))
  let A : Matrix (Fin m) (Fin z) ℝ := M₁ + t • M₁'
  have hA_ball : A ∈ U₁ := hball₁ fun i j ↦ by
    have h1 : |M₁' i j| ≤ ∑ j' : Fin z, |M₁' i j'| :=
      Finset.single_le_sum (f := fun j' ↦ |M₁' i j'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin z, |M₁' i j'| ≤ ∑ i' : Fin m, ∑ j' : Fin z, |M₁' i' j'| :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin z, |M₁' i' j'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hltS : |M₁' i j| < S := lt_of_le_of_lt (h1.trans h2) (by dsimp [S]; linarith)
    calc |A i j - M₁ i j| = t * |M₁' i j| := by simp [A, abs_mul, abs_of_pos ht_pos]
      _ < (ε / S) * S := by gcongr
      _ = ε := div_mul_cancel₀ ε hS_pos.ne'
      _ ≤ ε₁ := min_le_left ε₁ ε₂
  have hA_mul : A * M₂ = M₁ * M₂ := by simp [A, Matrix.add_mul, Matrix.smul_mul, hM₁'M₂]
  have hA_surj : Function.Surjective A.mulVecLin :=
    (surjective_mulVecLin_iff_det_mul_transpose_ne_zero A).mpr (hp_eval t ▸ hp_t)
  obtain ⟨R, hR⟩ :=
    LinearMap.exists_rightInverse_of_surjective A.mulVecLin (LinearMap.range_eq_top.mpr hA_surj)
  let C_R : ℝ := 1 + ∑ k : Fin z, ∑ i : Fin m, |R (Pi.single i 1) k|
  have hCR_pos : 0 < C_R := by positivity
  let δ : ℝ := ε / C_R; have hδ_pos : 0 < δ := div_pos hε hCR_pos
  refine mem_nhds_matrix_iff.mpr ⟨δ, hδ_pos, fun Y hY ↦ ?_⟩
  let ΔY : Matrix (Fin m) (Fin n) ℝ := Y - M₁ * M₂
  let ΔB : Matrix (Fin z) (Fin n) ℝ := Matrix.of fun k j ↦ R (fun i ↦ ΔY i j) k
  have hB_ball : M₂ + ΔB ∈ U₂ := hball₂ fun k j ↦ by
    have hvec : (fun i ↦ ΔY i j) = ∑ i : Fin m, ΔY i j • Pi.single i (1 : ℝ) := by
      ext i'; simp [Finset.sum_apply, Pi.single_apply]
    have hRk : R (fun i ↦ ΔY i j) k = ∑ i : Fin m, ΔY i j * R (Pi.single i 1) k := by
      conv_lhs => rw [hvec, map_sum]
      simp [Finset.sum_apply, map_smul, smul_eq_mul]
    have hbound : |ΔB k j| ≤ δ * ∑ i : Fin m, |R (Pi.single i 1) k| := by
      change |R (fun i ↦ ΔY i j) k| ≤ _; rw [hRk, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hY i j).le (abs_nonneg _)
    have hsum_lt : ∑ i : Fin m, |R (Pi.single i 1) k| < C_R := by
      have hle : ∑ i : Fin m, |R (Pi.single i 1) k| ≤
          ∑ k' : Fin z, ∑ i : Fin m, |R (Pi.single i 1) k'| :=
        Finset.single_le_sum (f := fun k' ↦ ∑ i : Fin m, |R (Pi.single i 1) k'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
      dsimp [C_R]; linarith
    calc |(M₂ + ΔB) k j - M₂ k j| = |ΔB k j| := by simp
      _ ≤ δ * ∑ i : Fin m, |R (Pi.single i 1) k| := hbound
      _ < δ * C_R := mul_lt_mul_of_pos_left hsum_lt hδ_pos
      _ = ε := div_mul_cancel₀ ε hCR_pos.ne'
      _ ≤ ε₂ := min_le_right ε₁ ε₂
  refine ⟨(A, M₂ + ΔB), hsub ⟨hA_ball, hB_ball⟩, ?_⟩
  change A * (M₂ + ΔB) = Y
  rw [Matrix.mul_add, hA_mul]; ext i j
  have hcol : (A * ΔB) i j = (A.mulVecLin (R (fun i' ↦ ΔY i' j))) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, ΔB]
  have hR' : A.mulVecLin (R (fun i' ↦ ΔY i' j)) = fun i' ↦ ΔY i' j := by
    simpa [LinearMap.comp_apply] using congrFun (congrArg DFunLike.coe hR) (fun i' ↦ ΔY i' j)
  rw [Matrix.add_apply, hcol, hR']; simp [ΔY]

/-- **Sufficiency of Nouiehed–Razaviyayn–Lee (2022), Proposition 1**: bilinear matrix
multiplication `(A, B) ↦ A * B` is locally open at `(M₁, M₂)` whenever either `M₁` admits a
perturbation `M₁'` with `M₁' * M₂ = 0` making `M₁ + M₁'` full row rank, or `M₂` admits a
perturbation `M₂'` with `M₁ * M₂' = 0` making `M₂ + M₂'` full column rank. -/
theorem isLocallyOpenAt_mul_of_row_or_col_rank {m z n : ℕ}
    (M₁ : Matrix (Fin m) (Fin z) ℝ) (M₂ : Matrix (Fin z) (Fin n) ℝ)
    (h : (∃ M₁' : Matrix (Fin m) (Fin z) ℝ,
        M₁' * M₂ = 0 ∧ Function.Surjective (M₁ + M₁').mulVecLin) ∨
      (∃ M₂' : Matrix (Fin z) (Fin n) ℝ,
        M₁ * M₂' = 0 ∧ Function.Injective (M₂ + M₂').mulVecLin)) :
    Optimization.IsLocallyOpenAt
      (fun p : Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ ↦ p.1 * p.2) (M₁, M₂) := by
  rcases h with ⟨M₁', hM₁'M₂, hsurj⟩ | ⟨M₂', hM₁M₂', hinj⟩
  · exact isLocallyOpenAt_mul_of_row_rank M₁ M₂ M₁' hM₁'M₂ hsurj
  · let e₁ := (Homeomorph.prodComm (Matrix (Fin n) (Fin z) ℝ) (Matrix (Fin z) (Fin m) ℝ)).trans
      ((transposeHomeomorph (Fin z) (Fin m)).prodCongr (transposeHomeomorph (Fin n) (Fin z)))
    let e₂ := transposeHomeomorph (Fin m) (Fin n)
    have hcomp : (e₂ ∘ (fun p : Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ ↦
        p.1 * p.2) ∘ e₁) = fun q ↦ q.1 * q.2 := by
      funext ⟨B, A⟩; dsimp [e₁, e₂, transposeHomeomorph]
      rw [← Matrix.transpose_mul, Matrix.transpose_transpose]
    have hT : Optimization.IsLocallyOpenAt (fun q ↦ q.1 * q.2) (M₂ᵀ, M₁ᵀ) :=
      isLocallyOpenAt_mul_of_row_rank M₂ᵀ M₁ᵀ M₂'ᵀ
        (by rw [← Matrix.transpose_mul, hM₁M₂', Matrix.transpose_zero])
        (by rw [← Matrix.transpose_add]
            exact (injective_mulVecLin_iff_surjective_transpose _).mp hinj)
    have hcomp_open : Optimization.IsLocallyOpenAt
        (e₂ ∘ (fun p : Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ ↦ p.1 * p.2) ∘ e₁)
        (M₂ᵀ, M₁ᵀ) := hcomp ▸ hT
    rw [Optimization.isLocallyOpenAt_homeomorph_comp_left e₂,
      Optimization.isLocallyOpenAt_homeomorph_comp_right e₁] at hcomp_open
    simpa [e₁, transposeHomeomorph] using hcomp_open

end Sufficiency

/-! ### Rank characterizations and necessity via block Schur elimination -/

section Necessity

private lemma exists_surjective_linearMap_of_finrank_le {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [Module.Finite ℝ U]
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (h : Module.finrank ℝ V ≤ Module.finrank ℝ U) :
    ∃ L : U →ₗ[ℝ] V, Function.Surjective L := by
  by_cases hV0 : Module.finrank ℝ V = 0
  · have : Subsingleton V := Module.finrank_zero_iff.mp hV0
    exact ⟨0, fun v ↦ ⟨0, Subsingleton.elim 0 v⟩⟩
  · let bU := Module.finBasis ℝ U; let bV := Module.finBasis ℝ V
    let f : Fin (Module.finrank ℝ U) → V := fun i ↦
      if hi : (i : ℕ) < Module.finrank ℝ V then bV ⟨i, hi⟩ else 0
    refine ⟨bU.constr ℝ f, fun v ↦ ?_⟩
    have hv : v ∈ Submodule.span ℝ (Set.range bV) := by rw [bV.span_eq]; trivial
    refine LinearMap.mem_range.mp (Submodule.span_le.mpr ?_ hv)
    rintro y ⟨j, rfl⟩
    exact ⟨bU ⟨j, lt_of_lt_of_le j.isLt h⟩, by simp [f, bU.constr_basis, j.isLt]⟩

private lemma exists_mul_eq_zero_and_surjective_iff {m z n : ℕ}
    (M₁ : Matrix (Fin m) (Fin z) ℝ) (M₂ : Matrix (Fin z) (Fin n) ℝ) :
    (∃ M₁' : Matrix (Fin m) (Fin z) ℝ,
        M₁' * M₂ = 0 ∧ Function.Surjective (M₁ + M₁').mulVecLin) ↔
      m - (M₁ * M₂).rank ≤ z - M₂.rank := by
  let W₂ := LinearMap.range M₂.mulVecLin; let W₀ := LinearMap.range (M₁ * M₂).mulVecLin
  have hr₂ : Module.finrank ℝ W₂ = M₂.rank := rfl
  have hr₀ : Module.finrank ℝ W₀ = (M₁ * M₂).rank := rfl
  constructor
  · rintro ⟨M₁', hM₁'M₂, hsurj⟩
    let A := M₁ + M₁'
    have hAm : A.rank = m := by simpa using (surjective_mulVecLin_iff_rank_eq A).mp hsurj
    have hm_le_z : m ≤ z := by rw [← hAm]; simpa using A.rank_le_card_width
    have hkerA : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = z - m := by
      have hsum := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [Module.finrank_pi ℝ, Fintype.card_fin, ← Matrix.rank, hAm] at hsum; omega
    let f : W₂ →ₗ[ℝ] (Fin m → ℝ) := A.mulVecLin.comp W₂.subtype
    have hf_range : LinearMap.range f = W₀ := by
      have hAM₂ : A * M₂ = M₁ * M₂ := by simp [A, Matrix.add_mul, hM₁'M₂]
      rw [LinearMap.range_comp, Submodule.range_subtype, ← LinearMap.range_comp,
        ← Matrix.mulVecLin_mul, hAM₂]
    have hf_ker_finrank : Module.finrank ℝ (LinearMap.ker f) ≤ z - m := by
      rw [← Submodule.finrank_map_subtype_eq W₂ (LinearMap.ker f)]
      refine (Submodule.finrank_mono ?_).trans_eq hkerA
      rintro x ⟨⟨x, _⟩, hkx, rfl⟩; simpa [f] using hkx
    have hf_sum := LinearMap.finrank_range_add_finrank_ker f
    rw [hf_range, hr₂, hr₀] at hf_sum
    have := (M₁ * M₂).rank_le_card_height; have := Matrix.rank_mul_le_right M₁ M₂
    have := M₂.rank_le_card_height; simp only [Fintype.card_fin] at *; omega
  · intro hdim
    obtain ⟨W₂', hW₂⟩ := Submodule.exists_isCompl W₂
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl W₀
    have hW₂'_dim : Module.finrank ℝ W₂' = z - M₂.rank := by
      have h := Submodule.finrank_add_eq_of_isCompl hW₂
      rw [Module.finrank_pi ℝ, Fintype.card_fin, hr₂] at h; omega
    have hU'_dim : Module.finrank ℝ U' = m - (M₁ * M₂).rank := by
      have h := Submodule.finrank_add_eq_of_isCompl hU'
      rw [Module.finrank_pi ℝ, Fintype.card_fin, hr₀] at h; omega
    obtain ⟨L', hL'⟩ := exists_surjective_linearMap_of_finrank_le
      (hU'_dim ▸ hW₂'_dim ▸ hdim : Module.finrank ℝ U' ≤ Module.finrank ℝ W₂')
    let F := LinearMap.ofIsCompl hW₂ (M₁.mulVecLin.comp W₂.subtype) (U'.subtype.comp L')
    let M₁' := LinearMap.toMatrix' (F - M₁.mulVecLin)
    refine ⟨M₁', ?_, ?_⟩
    · apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
      have hFx : F (M₂.mulVecLin x) = M₁.mulVecLin (M₂.mulVecLin x) :=
        LinearMap.ofIsCompl_apply_left hW₂ ⟨M₂.mulVecLin x, ⟨x, rfl⟩⟩
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_mul, LinearMap.comp_apply,
        ← Matrix.toLin'_apply' M₁', show Matrix.toLin' M₁' = F - M₁.mulVecLin from by simp [M₁'],
        LinearMap.sub_apply, hFx, sub_self, Matrix.toLin'_apply', Matrix.mulVecLin_zero,
        LinearMap.zero_apply]
    · have hadd : (M₁ + M₁').mulVecLin = F := by
        rw [Matrix.mulVecLin_add]; simp [M₁', ← Matrix.toLin'_apply']
      rw [hadd, ← LinearMap.range_eq_top, LinearMap.range_ofIsCompl, LinearMap.range_comp,
        Submodule.range_subtype, ← LinearMap.range_comp, ← Matrix.mulVecLin_mul,
        LinearMap.range_comp, LinearMap.range_eq_top.mpr hL', Submodule.map_top,
        Submodule.range_subtype]
      exact hU'.sup_eq_top

private lemma exists_mul_eq_zero_and_injective_iff {m z n : ℕ}
    (M₁ : Matrix (Fin m) (Fin z) ℝ) (M₂ : Matrix (Fin z) (Fin n) ℝ) :
    (∃ M₂' : Matrix (Fin z) (Fin n) ℝ,
        M₁ * M₂' = 0 ∧ Function.Injective (M₂ + M₂').mulVecLin) ↔
      n - (M₁ * M₂).rank ≤ z - M₁.rank := by
  have heq : (∃ M₂' : Matrix (Fin z) (Fin n) ℝ,
      M₁ * M₂' = 0 ∧ Function.Injective (M₂ + M₂').mulVecLin) ↔
      (∃ N : Matrix (Fin n) (Fin z) ℝ, N * M₁ᵀ = 0 ∧ Function.Surjective (M₂ᵀ + N).mulVecLin) :=
    ⟨fun ⟨M₂', hmul, hinj⟩ ↦ ⟨M₂'ᵀ, by rw [← Matrix.transpose_mul, hmul, Matrix.transpose_zero],
        by rw [← Matrix.transpose_add]
           exact (injective_mulVecLin_iff_surjective_transpose _).mp hinj⟩,
     fun ⟨N, hmul, hsurj⟩ ↦ ⟨Nᵀ,
        by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hmul,
        by rwa [injective_mulVecLin_iff_surjective_transpose, Matrix.transpose_add,
          Matrix.transpose_transpose]⟩⟩
  rw [heq, exists_mul_eq_zero_and_surjective_iff M₂ᵀ M₁ᵀ, ← Matrix.transpose_mul,
    Matrix.rank_transpose, Matrix.rank_transpose]

private lemma rank_le_of_block_factorization {a b c d e f : Type*}
    [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c] [Fintype d] [Fintype f]
    (A : Matrix (a ⊕ b) (a ⊕ (c ⊕ d)) ℝ) (B : Matrix (a ⊕ (c ⊕ d)) ((e ⊕ c) ⊕ f) ℝ)
    (C : Matrix (a ⊕ b) ((e ⊕ c) ⊕ f) ℝ) (hAB : A * B = C) (hA : IsUnit (A.toBlocks₁₁).det)
    (hB : IsUnit (B.toBlocks₂₁.submatrix Sum.inl Sum.inr).det) (hC₁₂ : C.toBlocks₁₂ = 0)
    (hC₁₁_c : C.toBlocks₁₁.submatrix id Sum.inr = 0)
    (hC₂₁_c : C.toBlocks₂₁.submatrix id Sum.inr = 0) : C.toBlocks₂₂.rank ≤ Fintype.card d := by
  classical
  let A₁₁ := A.toBlocks₁₁; let A₁₂ := A.toBlocks₁₂; let A₂₁ := A.toBlocks₂₁; let A₂₂ := A.toBlocks₂₂
  let B₁₁ := B.toBlocks₁₁; let B₁₂ := B.toBlocks₁₂; let B₂₁ := B.toBlocks₂₁; let B₂₂ := B.toBlocks₂₂
  let C₁₁ := C.toBlocks₁₁; let C₁₂ := C.toBlocks₁₂; let C₂₁ := C.toBlocks₂₁; let C₂₂ := C.toBlocks₂₂
  have hmul : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      Matrix.fromBlocks C₁₁ C₁₂ C₂₁ C₂₂ := by
    simpa only [A₁₁, A₁₂, A₂₁, A₂₂, B₁₁, B₁₂, B₂₁, B₂₂, C₁₁, C₁₂, C₂₁, C₂₂,
      Matrix.fromBlocks_toBlocks] using hAB
  rw [Matrix.fromBlocks_multiply] at hmul
  have h11 : A₁₁ * B₁₁ + A₁₂ * B₂₁ = C₁₁ := by simpa using congrArg Matrix.toBlocks₁₁ hmul
  have h12 : A₁₁ * B₁₂ + A₁₂ * B₂₂ = C₁₂ := by simpa using congrArg Matrix.toBlocks₁₂ hmul
  have h21 : A₂₁ * B₁₁ + A₂₂ * B₂₁ = C₂₁ := by simpa using congrArg Matrix.toBlocks₂₁ hmul
  have h22 : A₂₁ * B₁₂ + A₂₂ * B₂₂ = C₂₂ := by simpa using congrArg Matrix.toBlocks₂₂ hmul
  let K : Matrix b a ℝ := -(A₂₁ * A₁₁⁻¹); let S : Matrix b (c ⊕ d) ℝ := A₂₂ + K * A₁₂
  have hKA : K * A₁₁ + A₂₁ = 0 := by simp [K, Matrix.mul_assoc, Matrix.nonsing_inv_mul A₁₁ hA]
  have hS_B₂₁ : S * B₂₁ = K * C₁₁ + C₂₁ := by
    calc S * B₂₁ = (K * A₁₁ + A₂₁) * B₁₁ + (A₂₂ + K * A₁₂) * B₂₁ := by
          rw [hKA, Matrix.zero_mul, zero_add]
      _ = K * (A₁₁ * B₁₁ + A₁₂ * B₂₁) + (A₂₁ * B₁₁ + A₂₂ * B₂₁) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = K * C₁₁ + C₂₁ := by rw [h11, h21]
  have hS_B₂₂ : S * B₂₂ = C₂₂ := by
    calc S * B₂₂ = (K * A₁₁ + A₂₁) * B₁₂ + (A₂₂ + K * A₁₂) * B₂₂ := by
          rw [hKA, Matrix.zero_mul, zero_add]
      _ = K * (A₁₁ * B₁₂ + A₁₂ * B₂₂) + (A₂₁ * B₁₂ + A₂₂ * B₂₂) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = K * C₁₂ + C₂₂ := by rw [h12, h22]
      _ = C₂₂ := by simp [C₁₂, hC₁₂]
  let S₂ := S.submatrix id Sum.inl; let S₃ := S.submatrix id Sum.inr
  let B₂₂' := B₂₁.submatrix Sum.inl Sum.inr; let B₃₂' := B₂₁.submatrix Sum.inr Sum.inr
  let B₂₃' := B₂₂.submatrix Sum.inl id; let B₃₃' := B₂₂.submatrix Sum.inr id
  have hS_zero : S₂ * B₂₂' + S₃ * B₃₂' = 0 := by
    ext i j; have hij := congrFun (congrFun hS_B₂₁ i) (Sum.inr j)
    have hKc : (K * C₁₁) i (Sum.inr j) = (0 : ℝ) := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hc : C₁₁ k (Sum.inr j) = 0 := by simpa using congrFun (congrFun hC₁₁_c k) j
      rw [hc, mul_zero]
    have hCc : C₂₁ i (Sum.inr j) = 0 := by simpa using congrFun (congrFun hC₂₁_c i) j
    have hSB : (S * B₂₁) i (Sum.inr j) = (S₂ * B₂₂' + S₃ * B₃₂') i j := by
      simp [Matrix.mul_apply, Fintype.sum_sum_type, S₂, S₃, B₂₂', B₃₂']
    rw [← hSB, hij, Matrix.add_apply, hKc, hCc, zero_add, Matrix.zero_apply]
  have hS₂_eq : S₂ = -(S₃ * B₃₂') * B₂₂'⁻¹ := by
    calc S₂ = (S₂ * B₂₂') * B₂₂'⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv B₂₂' hB, Matrix.mul_one]
      _ = -(S₃ * B₃₂') * B₂₂'⁻¹ := by rw [eq_neg_of_add_eq_zero_left hS_zero]
  have hC₂₂_fac : C₂₂ = S₃ * (B₃₃' - B₃₂' * B₂₂'⁻¹ * B₂₃') := by
    have hSB2 : S * B₂₂ = S₂ * B₂₃' + S₃ * B₃₃' := by
      ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type, S₂, S₃, B₂₃', B₃₃']
    rw [← hS_B₂₂, hSB2, hS₂_eq]; simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  calc C₂₂.rank = (S₃ * (B₃₃' - B₃₂' * B₂₂'⁻¹ * B₂₃')).rank := by rw [hC₂₂_fac]
    _ ≤ S₃.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card d := Matrix.rank_le_card_width S₃

private lemma exists_submodule_compl_within {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B : Submodule ℝ V) (hAB : A ≤ B) :
    ∃ C : Submodule ℝ V, C ≤ B ∧ C ⊓ A = ⊥ ∧ C ⊔ A = B := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (A.comap B.subtype)
  refine ⟨C'.map B.subtype, Submodule.map_subtype_le B C', ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]; rintro x ⟨⟨⟨y, hyB⟩, hyC', rfl⟩, hxA⟩
    have hy : (⟨y, hyB⟩ : B) ∈ A.comap B.subtype ⊓ C' := ⟨hxA, hyC'⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at hy; exact congrArg Subtype.val hy
  · refine le_antisymm (sup_le (Submodule.map_subtype_le B C') hAB) fun x hxB ↦ ?_
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
      (by rw [hC'.sup_eq_top]; trivial : (⟨x, hxB⟩ : B) ∈ A.comap B.subtype ⊔ C')
    have huv' : (u : V) + (v : V) = x := congrArg Subtype.val huv
    rw [← huv', add_comm]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hv) hu

private def basisSupMap {V : Type*} [AddCommGroup V] [Module ℝ V] (P Q : Submodule ℝ V) :
    (P × Q) →ₗ[ℝ] ↥(P ⊔ Q) where
  toFun uv := ⟨(uv.1 : V) + (uv.2 : V), Submodule.add_mem_sup uv.1.2 uv.2.2⟩
  map_add' _ _ := Subtype.ext (by simp [add_assoc, add_left_comm])
  map_smul' _ _ := Subtype.ext (by simp [smul_add])

private lemma basisSupMap_bijective {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P Q : Submodule ℝ V} (hPQ : P ⊓ Q = ⊥) : Function.Bijective (basisSupMap P Q) := by
  refine ⟨fun uv₁ uv₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hdiff : (uv₁.1 : V) - (uv₂.1 : V) = (uv₂.2 : V) - (uv₁.2 : V) :=
      sub_eq_sub_iff_add_eq_add.mpr ((congrArg Subtype.val h).trans (add_comm _ _))
    have h0 : (uv₁.1 : V) - (uv₂.1 : V) = 0 := by
      rw [← Submodule.mem_bot (R := ℝ), ← hPQ]
      exact ⟨P.sub_mem uv₁.1.2 uv₂.1.2, hdiff ▸ Q.sub_mem uv₂.2.2 uv₁.2.2⟩
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
      (Subtype.ext (sub_eq_zero.mp (by rw [← hdiff, h0])).symm)
  · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Subtype.ext huv⟩

private noncomputable def basisSupOfDisjoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P Q : Submodule ℝ V} (hPQ : P ⊓ Q = ⊥) {α β : Type*}
    (bP : Basis α ℝ P) (bQ : Basis β ℝ Q) : Basis (α ⊕ β) ℝ ↥(P ⊔ Q) :=
  (bP.prod bQ).map (LinearEquiv.ofBijective (basisSupMap P Q) (basisSupMap_bijective hPQ))

private lemma basisSupOfDisjoint_apply_inl {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P Q : Submodule ℝ V} (hPQ : P ⊓ Q = ⊥) {α β : Type*}
    (bP : Basis α ℝ P) (bQ : Basis β ℝ Q) (i : α) :
    ((basisSupOfDisjoint hPQ bP bQ (Sum.inl i) : ↥(P ⊔ Q)) : V) = bP i := by
  rw [basisSupOfDisjoint, Basis.map_apply, LinearEquiv.ofBijective_apply]; simp [basisSupMap]

private lemma basisSupOfDisjoint_apply_inr {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P Q : Submodule ℝ V} (hPQ : P ⊓ Q = ⊥) {α β : Type*}
    (bP : Basis α ℝ P) (bQ : Basis β ℝ Q) (j : β) :
    ((basisSupOfDisjoint hPQ bP bQ (Sum.inr j) : ↥(P ⊔ Q)) : V) = bQ j := by
  rw [basisSupOfDisjoint, Basis.map_apply, LinearEquiv.ofBijective_apply]; simp [basisSupMap]

private noncomputable def linearEquivRangeOfCompl {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (f : U →ₗ[ℝ] V) {P : Submodule ℝ U} (hPK : IsCompl P (LinearMap.ker f)) :
    P ≃ₗ[ℝ] LinearMap.range f :=
  let φ : P →ₗ[ℝ] LinearMap.range f :=
    { toFun := fun x ↦ ⟨f x.1, x.1, rfl⟩
      map_add' := fun x y ↦ Subtype.ext (f.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (f.map_smul c x.1) }
  LinearEquiv.ofBijective φ
    ⟨fun x y h ↦ by
      have h0 : f (x.1 - y.1) = 0 := by rw [f.map_sub, sub_eq_zero]; exact congrArg Subtype.val h
      have hmem : x.1 - y.1 ∈ P ⊓ LinearMap.ker f := ⟨P.sub_mem x.2 y.2, h0⟩
      rw [hPK.inf_eq_bot, Submodule.mem_bot] at hmem; exact Subtype.ext (sub_eq_zero.mp hmem),
     fun ⟨v, u, hu⟩ ↦ by
      obtain ⟨p, hp, k, hk, hpk⟩ := Submodule.mem_sup.mp
        (by rw [hPK.sup_eq_top]; trivial : u ∈ P ⊔ LinearMap.ker f)
      refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
      change f p = v
      rw [← add_zero (f p), ← LinearMap.mem_ker.mp hk, ← f.map_add, hpk, hu]⟩

private lemma toMatrix_id_mul {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b₁ : Basis ι ℝ V) (b₂ : Basis κ ℝ V) :
    LinearMap.toMatrix b₂ b₁ LinearMap.id * LinearMap.toMatrix b₁ b₂ LinearMap.id = 1 := by
  rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]

private lemma conjBasis_mulVecLin {m z n₁ n₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype z] [Finite n₁] [Fintype n₂] [DecidableEq n₂]
    (b₁ : Basis n₁ ℝ (m → ℝ)) (b₂ : Basis n₂ ℝ (z → ℝ)) (A : Matrix m z ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ m) b₁ LinearMap.id * A *
      LinearMap.toMatrix b₂ (Pi.basisFun ℝ z) LinearMap.id =
    LinearMap.toMatrix b₂ b₁ A.mulVecLin := by
  classical
  have : Fintype n₁ := Fintype.ofFinite n₁
  have hA : A = LinearMap.toMatrix (Pi.basisFun ℝ z) (Pi.basisFun ℝ m) A.mulVecLin := by
    ext i j; simp
  conv_lhs => arg 1; arg 2; rw [hA]
  rw [← LinearMap.toMatrix_comp (Pi.basisFun ℝ z) (Pi.basisFun ℝ m) b₁, LinearMap.id_comp,
    ← LinearMap.toMatrix_comp b₂ (Pi.basisFun ℝ z) b₁, LinearMap.comp_id]

private lemma not_isLocallyOpenAt_mul_of_rank_lt {m z n : ℕ}
    (M₁ : Matrix (Fin m) (Fin z) ℝ) (M₂ : Matrix (Fin z) (Fin n) ℝ)
    (hm_lt : z - M₂.rank < m - (M₁ * M₂).rank)
    (hn_lt : z - M₁.rank < n - (M₁ * M₂).rank) :
    ¬ Optimization.IsLocallyOpenAt
      (fun p : Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ ↦ p.1 * p.2) (M₁, M₂) := by
  classical
  let K₁ := LinearMap.ker M₁.mulVecLin; let W₁ := LinearMap.range M₁.mulVecLin
  let W₂ := LinearMap.range M₂.mulVecLin; let W₀ := LinearMap.range (M₁ * M₂).mulVecLin
  let K₂ := LinearMap.ker M₂.mulVecLin; let V₂ := W₂ ⊓ K₁
  obtain ⟨V₀, hV₀_le, hV₀_inf_V₂, hV₀_sup_V₂⟩ := exists_submodule_compl_within V₂ W₂ inf_le_left
  obtain ⟨V₃, _, hV₃_inf_V₂, hV₃_sup_V₂⟩ := exists_submodule_compl_within V₂ K₁ inf_le_right
  have hV₀_inf_K₁ : V₀ ⊓ K₁ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x ⟨hx₀, hxK₁⟩
    rw [← Submodule.mem_bot (R := ℝ), ← hV₀_inf_V₂]; exact ⟨hx₀, hV₀_le hx₀, hxK₁⟩
  have hW₂_sup_K₁ : W₂ ⊔ K₁ = V₀ ⊔ K₁ := le_antisymm
    (sup_le (hV₀_sup_V₂ ▸ sup_le le_sup_left (inf_le_right.trans le_sup_right)) le_sup_right)
    (sup_le (hV₀_le.trans le_sup_left) le_sup_right)
  obtain ⟨V₁, hV₁⟩ := Submodule.exists_isCompl (W₂ ⊔ K₁)
  have hV₀_inf_V₁ : V₀ ⊓ V₁ = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right V₁ (hV₀_le.trans le_sup_left)).trans hV₁.inf_eq_bot.le)
  have hV₀₁_compl_K₁ : IsCompl (V₀ ⊔ V₁) K₁ := by
    refine ⟨?_, codisjoint_iff.mpr ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]; intro x ⟨hx₀₁, hxK₁⟩
      obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hx₀₁
      have hv₁_mem : v₁ ∈ W₂ ⊔ K₁ := (show v₁ = (v₀ + v₁) - v₀ by abel) ▸
        (W₂ ⊔ K₁).sub_mem (Submodule.mem_sup_right hxK₁) (Submodule.mem_sup_left (hV₀_le hv₀))
      have hv₁_0 : v₁ = 0 := by
        rw [← Submodule.mem_bot (R := ℝ), ← hV₁.inf_eq_bot]; exact ⟨hv₁_mem, hv₁⟩
      rw [hv₁_0, add_zero] at hxK₁ ⊢
      rw [← Submodule.mem_bot (R := ℝ), ← hV₀_inf_K₁]; exact ⟨hv₀, hxK₁⟩
    · calc (V₀ ⊔ V₁) ⊔ K₁ = V₁ ⊔ (V₀ ⊔ K₁) := by ac_rfl
        _ = V₁ ⊔ (W₂ ⊔ K₁) := by rw [hW₂_sup_K₁]
        _ = ⊤ := hV₁.symm.sup_eq_top
  have hW₀_eq : W₀ = V₀.map M₁.mulVecLin := by
    have hW₀' : W₀ = W₂.map M₁.mulVecLin := by rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul]
    rw [hW₀', ← hV₀_sup_V₂, Submodule.map_sup]
    have hV₂_map : V₂.map M₁.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro y ⟨x, hxV₂, rfl⟩; exact LinearMap.mem_ker.mp hxV₂.2
    rw [hV₂_map, sup_bot_eq]
  have hr₀_eq : Module.finrank ℝ V₀ = (M₁ * M₂).rank := by
    have hV₀_inj : Function.Injective (M₁.mulVecLin.comp V₀.subtype) := by
      rw [LinearMap.ker_eq_bot.symm, Submodule.eq_bot_iff]; rintro ⟨x, hx₀⟩ hxker
      refine Subtype.ext ?_; change x = 0
      rw [← Submodule.mem_bot (R := ℝ), ← hV₀_inf_K₁]; exact ⟨hx₀, hxker⟩
    have hfin := LinearMap.finrank_range_of_inj hV₀_inj
    rw [LinearMap.range_comp, Submodule.range_subtype, ← hW₀_eq] at hfin; exact hfin.symm
  let r₀ := (M₁ * M₂).rank; let r₁ := M₁.rank; let r₂ := M₂.rank
  let d₁ := Module.finrank ℝ V₁; let d₂ := Module.finrank ℝ V₂; let d₃ := Module.finrank ℝ V₃
  have := M₁.rank_le_card_height; have := M₁.rank_le_card_width
  have := M₂.rank_le_card_height; have := M₂.rank_le_card_width
  have := Matrix.rank_mul_le_left M₁ M₂; have := Matrix.rank_mul_le_right M₁ M₂
  simp only [Fintype.card_fin] at *
  have hK₁_dim : Module.finrank ℝ K₁ = z - r₁ := by
    have hsum := LinearMap.finrank_range_add_finrank_ker M₁.mulVecLin
    rw [Module.finrank_pi ℝ, Fintype.card_fin] at hsum; change r₁ + Module.finrank ℝ K₁ = z at hsum
    omega
  have hd₂₃ : d₂ + d₃ = z - r₁ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V₃ V₂
    rw [hV₃_sup_V₂, hV₃_inf_V₂, finrank_bot, add_zero, hK₁_dim] at hsum; omega
  have hr₀d₂ : r₀ + d₂ = r₂ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V₀ V₂
    rw [hV₀_sup_V₂, hV₀_inf_V₂, finrank_bot, add_zero, hr₀_eq] at hsum; exact hsum.symm
  have hr₀d₁ : r₀ + d₁ = r₁ := by
    have hV₀₁_dim : Module.finrank ℝ ↥(V₀ ⊔ V₁) = r₀ + d₁ := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq V₀ V₁
      rw [hV₀_inf_V₁, finrank_bot, add_zero, hr₀_eq] at h; exact h
    have hK₁_compl := Submodule.finrank_add_eq_of_isCompl hV₀₁_compl_K₁
    rw [Module.finrank_pi ℝ, Fintype.card_fin, hV₀₁_dim, hK₁_dim] at hK₁_compl; omega
  have hd₃_m : d₃ + 1 ≤ m - r₁ := by omega
  have hd₃_n : d₃ + 1 ≤ n - r₂ := by omega
  let b₀ := Module.finBasisOfFinrankEq ℝ V₀ hr₀_eq; let b₁ := Module.finBasis ℝ V₁
  let b₂ := Module.finBasis ℝ V₂; let b₃ := Module.finBasis ℝ V₃
  let b₀₁ := basisSupOfDisjoint hV₀_inf_V₁ b₀ b₁
  let b₂₃ := (basisSupOfDisjoint (by rw [inf_comm]; exact hV₃_inf_V₂) b₂ b₃).map
    (LinearEquiv.ofEq _ _ ((sup_comm V₂ V₃).trans hV₃_sup_V₂))
  let b_z := (b₀₁.prod b₂₃).map (Submodule.prodEquivOfIsCompl (V₀ ⊔ V₁) K₁ hV₀₁_compl_K₁)
  let e_W₁ := linearEquivRangeOfCompl M₁.mulVecLin hV₀₁_compl_K₁; let b_W₁ := b₀₁.map e_W₁
  obtain ⟨W₁', hW₁'⟩ := Submodule.exists_isCompl W₁
  have hW₁'_dim : Module.finrank ℝ W₁' = m - r₁ := by
    have h := Submodule.finrank_add_eq_of_isCompl hW₁'
    rw [Module.finrank_pi ℝ, Fintype.card_fin] at h; change r₁ + Module.finrank ℝ W₁' = m at h
    omega
  let b_m := (b_W₁.prod (Module.finBasisOfFinrankEq ℝ W₁' hW₁'_dim)).map
    (Submodule.prodEquivOfIsCompl W₁ W₁' hW₁')
  let b₀₂ := (basisSupOfDisjoint hV₀_inf_V₂ b₀ b₂).map (LinearEquiv.ofEq _ _ hV₀_sup_V₂)
  obtain ⟨N', hN'⟩ := Submodule.exists_isCompl K₂
  have hK₂_dim : Module.finrank ℝ K₂ = n - r₂ := by
    have hsum := LinearMap.finrank_range_add_finrank_ker M₂.mulVecLin
    rw [Module.finrank_pi ℝ, Fintype.card_fin] at hsum; change r₂ + Module.finrank ℝ K₂ = n at hsum
    omega
  let e_N' := linearEquivRangeOfCompl M₂.mulVecLin hN'.symm
  let b_n := ((b₀₂.map e_N'.symm).prod (Module.finBasisOfFinrankEq ℝ K₂ hK₂_dim)).map
    (Submodule.prodEquivOfIsCompl N' K₂ hN'.symm)
  let P := LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) b_m LinearMap.id
  let P_inv := LinearMap.toMatrix b_m (Pi.basisFun ℝ (Fin m)) LinearMap.id
  let Q := LinearMap.toMatrix b_z (Pi.basisFun ℝ (Fin z)) LinearMap.id
  let Q_inv := LinearMap.toMatrix (Pi.basisFun ℝ (Fin z)) b_z LinearMap.id
  let R := LinearMap.toMatrix b_n (Pi.basisFun ℝ (Fin n)) LinearMap.id
  let R_inv := LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) b_n LinearMap.id
  have hPP := toMatrix_id_mul b_m (Pi.basisFun ℝ (Fin m))
  have hPP' := toMatrix_id_mul (Pi.basisFun ℝ (Fin m)) b_m
  have hQQ := toMatrix_id_mul (Pi.basisFun ℝ (Fin z)) b_z
  have hQQ' := toMatrix_id_mul b_z (Pi.basisFun ℝ (Fin z))
  have hRR := toMatrix_id_mul (Pi.basisFun ℝ (Fin n)) b_n
  have hRR' := toMatrix_id_mul b_n (Pi.basisFun ℝ (Fin n))
  let Φ₁ := conjBasisHomeomorph P P_inv Q Q_inv hPP hPP' hQQ hQQ'
  let Φ₂ := conjBasisHomeomorph Q_inv Q R R_inv hQQ' hQQ hRR hRR'
  let Φ₃ := conjBasisHomeomorph P P_inv R R_inv hPP hPP' hRR hRR'
  let M₁b := Φ₁ M₁; let M₂b := Φ₂ M₂
  have hM₁b_val : M₁b =
      Matrix.fromBlocks (1 : Matrix (Fin r₀ ⊕ Fin d₁) (Fin r₀ ⊕ Fin d₁) ℝ) 0 0 0 := by
    rw [show M₁b = LinearMap.toMatrix b_z b_m M₁.mulVecLin from conjBasis_mulVecLin b_m b_z M₁]
    ext i j; rw [LinearMap.toMatrix_apply]
    rcases j with j₁ | j₂
    · rw [show M₁.mulVecLin (b_z (Sum.inl j₁)) = b_m (Sum.inl j₁) by
        simp [b_z, b_m, b_W₁, e_W₁, linearEquivRangeOfCompl], b_m.repr_self, Finsupp.single_apply]
      rcases i with i₁ | i₂
      · by_cases h : i₁ = j₁ <;> [simp [h]; simp [h, Ne.symm h]]
      · simp
    · rw [show M₁.mulVecLin (b_z (Sum.inr j₂)) = 0 from LinearMap.mem_ker.mp (by simp [b_z]),
        map_zero]
      rcases i with i₁ | i₂ <;> simp
  have hM₂b_val : M₂b = Matrix.fromBlocks
      (Matrix.fromBlocks (1 : Matrix (Fin r₀) (Fin r₀) ℝ) 0 0 0) 0
      (Matrix.fromBlocks (0 : Matrix (Fin d₂) (Fin r₀) ℝ) 1 0 0) 0 := by
    rw [show M₂b = LinearMap.toMatrix b_n b_z M₂.mulVecLin from conjBasis_mulVecLin b_z b_n M₂]
    ext i j; rw [LinearMap.toMatrix_apply]
    rcases j with j₁ | j₂
    · have hj_mem : M₂.mulVecLin (b_n (Sum.inl j₁)) = (b₀₂ j₁ : Fin z → ℝ) := by
        have hbn : b_n (Sum.inl j₁) = ((b₀₂.map e_N'.symm) j₁ : Fin n → ℝ) := by simp [b_n]
        rw [hbn]; exact congrArg Subtype.val (e_N'.apply_symm_apply (b₀₂ j₁))
      rcases j₁ with j₀ | j₂'
      · rw [show M₂.mulVecLin (b_n (Sum.inl (Sum.inl j₀))) = b_z (Sum.inl (Sum.inl j₀)) by
          rw [hj_mem]; simp [b₀₂, b_z, b₀₁, basisSupOfDisjoint_apply_inl], b_z.repr_self]
        rcases i with (i₀ | i₁) | (i₂ | i₃)
        · by_cases h : i₀ = j₀ <;> simp [h]
        all_goals simp
      · rw [show M₂.mulVecLin (b_n (Sum.inl (Sum.inr j₂'))) = b_z (Sum.inr (Sum.inl j₂')) by
          rw [hj_mem]; simp [b₀₂, b_z, b₂₃, basisSupOfDisjoint_apply_inr,
            basisSupOfDisjoint_apply_inl], b_z.repr_self]
        rcases i with (i₀ | i₁) | (i₂ | i₃) <;> [simp; simp;
          (by_cases h : i₂ = j₂' <;> simp [h]); simp]
    · rw [show M₂.mulVecLin (b_n (Sum.inr j₂)) = 0 from LinearMap.mem_ker.mp (by simp [b_n]),
        map_zero]
      rcases i with (i₀ | i₁) | (i₂ | i₃) <;> simp
  have hM₁₂b_val : M₁b * M₂b = Matrix.fromBlocks
      (Matrix.fromBlocks (1 : Matrix (Fin r₀) (Fin r₀) ℝ) 0 0 0) 0 0 0 := by
    rw [hM₁b_val, hM₂b_val, Matrix.fromBlocks_multiply]; simp
  intro hopen
  have hopenb : Optimization.IsLocallyOpenAt
      (fun p : Matrix ((Fin r₀ ⊕ Fin d₁) ⊕ Fin (m - r₁))
          ((Fin r₀ ⊕ Fin d₁) ⊕ (Fin d₂ ⊕ Fin d₃)) ℝ ×
        Matrix ((Fin r₀ ⊕ Fin d₁) ⊕ (Fin d₂ ⊕ Fin d₃))
          ((Fin r₀ ⊕ Fin d₂) ⊕ Fin (n - r₂)) ℝ ↦ p.1 * p.2) (M₁b, M₂b) := by
    have hcomp : (Φ₃ ∘ (fun p : Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ ↦
        p.1 * p.2) ∘ (Φ₁.symm.prodCongr Φ₂.symm)) = fun p ↦ p.1 * p.2 := by
      funext ⟨A, B⟩; change P * ((P_inv * A * Q_inv) * (Q * B * R_inv)) * R = A * B
      calc P * ((P_inv * A * Q_inv) * (Q * B * R_inv)) * R
            = (P * P_inv) * A * (Q_inv * Q) * B * (R_inv * R) := by simp only [Matrix.mul_assoc]
        _ = A * B := by rw [hPP, hQQ', hRR', Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    have hopen' : Optimization.IsLocallyOpenAt
        (Φ₃ ∘ (fun p : Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ ↦
          p.1 * p.2) ∘ (Φ₁.symm.prodCongr Φ₂.symm)) (M₁b, M₂b) := by
      rw [Optimization.isLocallyOpenAt_homeomorph_comp_left Φ₃,
        Optimization.isLocallyOpenAt_homeomorph_comp_right (Φ₁.symm.prodCongr Φ₂.symm)]
      simpa [M₁b, M₂b] using hopen
    rwa [hcomp] at hopen'
  let U₁ := {A : Matrix ((Fin r₀ ⊕ Fin d₁) ⊕ Fin (m - r₁))
      ((Fin r₀ ⊕ Fin d₁) ⊕ (Fin d₂ ⊕ Fin d₃)) ℝ | IsUnit (A.toBlocks₁₁).det}
  let U₂ := {B : Matrix ((Fin r₀ ⊕ Fin d₁) ⊕ (Fin d₂ ⊕ Fin d₃))
      ((Fin r₀ ⊕ Fin d₂) ⊕ Fin (n - r₂)) ℝ |
      IsUnit (B.toBlocks₂₁.submatrix Sum.inl Sum.inr).det}
  have hU₁_open : IsOpen U₁ := (show U₁ = (fun A : Matrix ((Fin r₀ ⊕ Fin d₁) ⊕ Fin (m - r₁))
      ((Fin r₀ ⊕ Fin d₁) ⊕ (Fin d₂ ⊕ Fin d₃)) ℝ ↦ (A.toBlocks₁₁).det) ⁻¹' {x | x ≠ 0} by
    ext A; simp [U₁, isUnit_iff_ne_zero]) ▸
      isOpen_ne.preimage (continuous_id.matrix_submatrix Sum.inl Sum.inl).matrix_det
  have hU₂_open : IsOpen U₂ := (show U₂ = (fun B : Matrix ((Fin r₀ ⊕ Fin d₁) ⊕ (Fin d₂ ⊕ Fin d₃))
      ((Fin r₀ ⊕ Fin d₂) ⊕ Fin (n - r₂)) ℝ ↦ (B.toBlocks₂₁.submatrix Sum.inl Sum.inr).det) ⁻¹'
      {x | x ≠ 0} by ext B; simp [U₂, isUnit_iff_ne_zero]) ▸
      isOpen_ne.preimage ((continuous_id.matrix_submatrix Sum.inr Sum.inl).matrix_submatrix
        Sum.inl Sum.inr).matrix_det
  have hU₁_mem : M₁b ∈ U₁ := by
    change IsUnit M₁b.toBlocks₁₁.det; rw [hM₁b_val, Matrix.toBlocks_fromBlocks₁₁, Matrix.det_one]
    exact isUnit_one
  have hU₂_mem : M₂b ∈ U₂ := by
    have hsub : M₂b.toBlocks₂₁.submatrix Sum.inl Sum.inr = (1 : Matrix (Fin d₂) (Fin d₂) ℝ) := by
      rw [hM₂b_val, Matrix.toBlocks_fromBlocks₂₁]; ext i j; simp
    change IsUnit (M₂b.toBlocks₂₁.submatrix Sum.inl Sum.inr).det
    rw [hsub, Matrix.det_one]; exact isUnit_one
  obtain ⟨ε, hε, hball⟩ := mem_nhds_matrix_iff.mp
    (hopenb _ (prod_mem_nhds (hU₁_open.mem_nhds hU₁_mem) (hU₂_open.mem_nhds hU₂_mem)))
  let δ : ℝ := ε / 2; have hδ_pos : 0 < δ := half_pos hε
  let J : Matrix (Fin (m - r₁)) (Fin (n - r₂)) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < d₃ + 1 then δ else 0
  let C := M₁b * M₂b + Matrix.fromBlocks 0 0 0 J
  have hC_mem : ∀ i j, |C i j - (M₁b * M₂b) i j| < ε := fun i j ↦ by
    rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂ <;> try (simpa [C] using hε)
    simp only [C, Matrix.add_apply, add_sub_cancel_left, Matrix.fromBlocks_apply₂₂, J,
      Matrix.of_apply]
    split_ifs <;> [exact (abs_of_pos hδ_pos).symm ▸ half_lt_self hε; simpa using hε]
  obtain ⟨⟨A, B⟩, ⟨hA_U₁, hB_U₂⟩, hAB⟩ := hball hC_mem
  have hC_val : C = Matrix.fromBlocks
      (Matrix.fromBlocks (1 : Matrix (Fin r₀) (Fin r₀) ℝ) 0 0 0) 0 0 J := by
    simp [C, hM₁₂b_val, Matrix.fromBlocks_add]
  have hC_rank : C.toBlocks₂₂.rank ≤ d₃ := by
    refine (rank_le_of_block_factorization A B C hAB hA_U₁ hB_U₂ ?_ ?_ ?_).trans_eq
      (Fintype.card_fin d₃)
    · simp [hC_val]
    · ext i j; rcases i with i₀ | i₁ <;> simp [hC_val]
    · simp [hC_val]
  have hdiag : J.submatrix (Fin.castLE hd₃_m) (Fin.castLE hd₃_n) =
      Matrix.diagonal (fun _ : Fin (d₃ + 1) ↦ δ) := by
    ext i j; simp [J, Matrix.diagonal_apply, Fin.ext_iff, Nat.le_of_lt_succ i.isLt]
  have hrank_J : d₃ + 1 ≤ J.rank := calc
    d₃ + 1 = Fintype.card {i : Fin (d₃ + 1) // (fun _ : Fin (d₃ + 1) ↦ δ) i ≠ 0} := by
      simp [hδ_pos.ne']
    _ = (Matrix.diagonal (fun _ : Fin (d₃ + 1) ↦ δ)).rank := (Matrix.rank_diagonal _).symm
    _ = (J.submatrix (Fin.castLE hd₃_m) (Fin.castLE hd₃_n)).rank := by rw [hdiag]
    _ ≤ J.rank := Matrix.rank_submatrix_le J _ _
  have hJ_eq : C.toBlocks₂₂ = J := by simp [hC_val]
  rw [hJ_eq] at hC_rank; omega

/-- **Necessity of Nouiehed–Razaviyayn–Lee (2022), Proposition 1**: if bilinear matrix
multiplication `(A, B) ↦ A * B` is locally open at `(M₁, M₂)`, then either `M₁` admits a
perturbation `M₁'` with `M₁' * M₂ = 0` making `M₁ + M₁'` full row rank, or `M₂` admits a
perturbation `M₂'` with `M₁ * M₂' = 0` making `M₂ + M₂'` full column rank. -/
theorem row_or_col_rank_of_isLocallyOpenAt_mul {m z n : ℕ}
    (M₁ : Matrix (Fin m) (Fin z) ℝ) (M₂ : Matrix (Fin z) (Fin n) ℝ)
    (hopen : Optimization.IsLocallyOpenAt
      (fun p : Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ ↦ p.1 * p.2) (M₁, M₂)) :
    (∃ M₁' : Matrix (Fin m) (Fin z) ℝ,
        M₁' * M₂ = 0 ∧ Function.Surjective (M₁ + M₁').mulVecLin) ∨
      (∃ M₂' : Matrix (Fin z) (Fin n) ℝ,
        M₁ * M₂' = 0 ∧ Function.Injective (M₂ + M₂').mulVecLin) := by
  by_contra h
  rw [not_or, exists_mul_eq_zero_and_surjective_iff, exists_mul_eq_zero_and_injective_iff] at h
  push Not at h; exact not_isLocallyOpenAt_mul_of_rank_lt M₁ M₂ h.1 h.2 hopen

/-- **Nouiehed–Razaviyayn–Lee (2022), Proposition 1**: bilinear matrix multiplication
`(A, B) ↦ A * B` is locally open at `(M₁, M₂)` if and only if either there exists `M₁'` with
`M₁' * M₂ = 0` and `(M₁ + M₁').mulVecLin` surjective, or there exists `M₂'` with `M₁ * M₂' = 0`
and `(M₂ + M₂').mulVecLin` injective. -/
theorem isLocallyOpenAt_mul_iff {m z n : ℕ}
    (M₁ : Matrix (Fin m) (Fin z) ℝ) (M₂ : Matrix (Fin z) (Fin n) ℝ) :
    Optimization.IsLocallyOpenAt
        (fun p : Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ ↦ p.1 * p.2)
        (M₁, M₂) ↔
      (∃ M₁' : Matrix (Fin m) (Fin z) ℝ,
        M₁' * M₂ = 0 ∧ Function.Surjective (M₁ + M₁').mulVecLin) ∨
      (∃ M₂' : Matrix (Fin z) (Fin n) ℝ,
        M₁ * M₂' = 0 ∧ Function.Injective (M₂ + M₂').mulVecLin) :=
  ⟨row_or_col_rank_of_isLocallyOpenAt_mul M₁ M₂, isLocallyOpenAt_mul_of_row_or_col_rank M₁ M₂⟩

/-- Rank-dimension characterization of pointwise local openness of matrix multiplication:
`(A, B) ↦ A * B` is locally open at `(M₁, M₂)` if and only if
`m - (M₁ * M₂).rank ≤ z - M₂.rank ∨ n - (M₁ * M₂).rank ≤ z - M₁.rank`. -/
theorem isLocallyOpenAt_mul_iff_rank {m z n : ℕ}
    (M₁ : Matrix (Fin m) (Fin z) ℝ) (M₂ : Matrix (Fin z) (Fin n) ℝ) :
    Optimization.IsLocallyOpenAt
        (fun p : Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ ↦ p.1 * p.2)
        (M₁, M₂) ↔
      m - (M₁ * M₂).rank ≤ z - M₂.rank ∨ n - (M₁ * M₂).rank ≤ z - M₁.rank := by
  rw [isLocallyOpenAt_mul_iff, exists_mul_eq_zero_and_surjective_iff,
    exists_mul_eq_zero_and_injective_iff]

/-- If matrix multiplication
`Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ` is locally open at
some pair `(M₁, M₂)`, then `min m n ≤ z`. -/
theorem min_le_of_isLocallyOpenAt_mul {m z n : ℕ}
    {M₁ : Matrix (Fin m) (Fin z) ℝ} {M₂ : Matrix (Fin z) (Fin n) ℝ}
    (hopen : Optimization.IsLocallyOpenAt
      (fun p : Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ ↦ p.1 * p.2) (M₁, M₂)) :
    min m n ≤ z := by
  rcases row_or_col_rank_of_isLocallyOpenAt_mul M₁ M₂ hopen with ⟨M₁', _, hsurj⟩ | ⟨M₂', _, hinj⟩
  · have hm : (M₁ + M₁').rank = m := by
      simpa using (surjective_mulVecLin_iff_rank_eq (M₁ + M₁')).mp hsurj
    have hle : (M₁ + M₁').rank ≤ z := by simpa using (M₁ + M₁').rank_le_card_width
    omega
  · have hn : (M₂ + M₂').rank = n := by
      simpa using (injective_mulVecLin_iff_rank_eq (M₂ + M₂')).mp hinj
    have hle : (M₂ + M₂').rank ≤ z := by simpa using (M₂ + M₂').rank_le_card_height
    omega

/-- Bilinear matrix multiplication is globally open whenever `m = 0`, `n = 0`, or
`m + n - 1 ≤ z`. -/
theorem isOpenMap_mul_of_add_sub_one_le {m z n : ℕ} (h : m = 0 ∨ n = 0 ∨ m + n - 1 ≤ z) :
    IsOpenMap
      (fun p : Matrix (Fin m) (Fin z) ℝ × Matrix (Fin z) (Fin n) ℝ ↦ p.1 * p.2) := by
  rw [Optimization.isOpenMap_iff_forall_isLocallyOpenAt]; rintro ⟨M₁, M₂⟩
  rw [isLocallyOpenAt_mul_iff_rank]
  have := Matrix.rank_mul_le_left M₁ M₂; have := Matrix.rank_mul_le_right M₁ M₂
  have := M₁.rank_le_card_height; have := M₁.rank_le_card_width
  have := M₂.rank_le_card_width; have := M₂.rank_le_card_height
  simp only [Fintype.card_fin] at *
  have hSylv : M₁.rank + M₂.rank ≤ (M₁ * M₂).rank + z := by
    let W₂ := LinearMap.range M₂.mulVecLin
    let f : W₂ →ₗ[ℝ] (Fin m → ℝ) := M₁.mulVecLin.comp W₂.subtype
    have hkerM₁ : Module.finrank ℝ (LinearMap.ker M₁.mulVecLin) = z - M₁.rank := by
      have hsum := LinearMap.finrank_range_add_finrank_ker M₁.mulVecLin
      rw [Module.finrank_pi ℝ, Fintype.card_fin] at hsum
      change M₁.rank + Module.finrank ℝ (LinearMap.ker M₁.mulVecLin) = z at hsum; omega
    have hfk_dim : Module.finrank ℝ (LinearMap.ker f) ≤ z - M₁.rank := by
      rw [← Submodule.finrank_map_subtype_eq W₂ (LinearMap.ker f)]
      refine (Submodule.finrank_mono ?_).trans_eq hkerM₁
      rintro x ⟨⟨x, _⟩, hkx, rfl⟩; simpa [f] using hkx
    have hsum := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_comp, Submodule.range_subtype, ← LinearMap.range_comp,
      ← Matrix.mulVecLin_mul] at hsum
    change (M₁ * M₂).rank + Module.finrank ℝ (LinearMap.ker f) = M₂.rank at hsum; omega
  rcases h with rfl | rfl | hsum
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)
  · by_cases h1 : m - (M₁ * M₂).rank ≤ z - M₂.rank <;> [exact Or.inl h1; exact Or.inr (by omega)]

end Necessity

/-! ### Rudin's 2×2 matrix multiplication counterexample -/

section RudinCounterexample

private lemma rank_single_one {m n : ℕ} (i : Fin m) (j : Fin n) :
    (Matrix.single i j (1 : ℝ)).rank = 1 := by
  have hsub : (Matrix.single i j (1 : ℝ)).submatrix ![i] ![j] = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b; fin_cases a; fin_cases b; simp [Matrix.single]
  have hge : 1 ≤ (Matrix.single i j (1 : ℝ)).rank := calc
    1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp
    _ = ((Matrix.single i j (1 : ℝ)).submatrix ![i] ![j]).rank := by rw [hsub]
    _ ≤ (Matrix.single i j (1 : ℝ)).rank := Matrix.rank_submatrix_le _ _ _
  have hle : (Matrix.single i j (1 : ℝ)).rank ≤ 1 := by
    refine (Matrix.rank_le_card_of_support_subset _ {i} fun k hk ↦ ?_).trans
      (Finset.card_singleton i).le
    rw [Finset.mem_coe, Finset.mem_singleton]; by_contra hne; apply hk; ext l; simp [Ne.symm hne]
  omega

/-- **Rudin's `2 × 2` matrix multiplication counterexamples**: multiplication on `2 × 2` real
matrices fails to be locally open at `(E₀₀, E₁₁)` (orthogonal rank-one idempotents with zero
product) and at `(E₀₁, E₀₁)` (nilpotent rank-one square-zero witness). -/
theorem not_isLocallyOpenAt_mul_two :
    ¬ Optimization.IsLocallyOpenAt
        (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦ p.1 * p.2)
        (Matrix.single 0 0 (1 : ℝ), Matrix.single 1 1 (1 : ℝ)) ∧
    ¬ Optimization.IsLocallyOpenAt
        (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦ p.1 * p.2)
        (Matrix.single 0 1 (1 : ℝ), Matrix.single 0 1 (1 : ℝ)) := by
  refine ⟨?_, ?_⟩ <;> rw [isLocallyOpenAt_mul_iff_rank]
  · have hmul : (Matrix.single 0 0 (1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.single 1 1 (1 : ℝ) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]
    rw [hmul, Matrix.rank_zero, rank_single_one, rank_single_one]; decide
  · have hmul : (Matrix.single 0 1 (1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.single 0 1 (1 : ℝ) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]
    rw [hmul, Matrix.rank_zero, rank_single_one]; decide

/-- For every `n ≥ 2`, multiplication on `Matrix (Fin n) (Fin n) ℝ` is not a globally open map. -/
theorem not_isOpenMap_mul_square {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsOpenMap (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2) := by
  intro hopen
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let M₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.single i₀ i₀ 1
  let M₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.single i₁ i₁ 1
  have hloc := Optimization.isOpenMap_iff_forall_isLocallyOpenAt.mp hopen (M₁, M₂)
  rw [isLocallyOpenAt_mul_iff_rank] at hloc
  have hmul : M₁ * M₂ = 0 := by
    ext i j; simp only [M₁, M₂, Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = i₀
    · simp [hk, hi_ne.symm]
    · simp [Ne.symm hk]
  rw [hmul, Matrix.rank_zero, rank_single_one, rank_single_one] at hloc; omega

end RudinCounterexample

end Matrix

/-! ### Euclidean scalar-vector multiplication openness -/

namespace Optimization

section EuclideanHadamard

/-- Scalar-vector multiplication `(u, ν) ↦ ν • u` on `EuclideanSpace ℝ (Fin n) × ℝ` is locally
open at `(u, ν)` whenever `ν = 0 → u = 0` (i.e., either `ν ≠ 0`, or `(u, ν) = (0, 0)`). -/
theorem isLocallyOpenAt_smul_euclidean {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (ν : ℝ)
    (h : ν = 0 → u = 0) :
    IsLocallyOpenAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 • p.1) (u, ν) := by
  rw [isLocallyOpenAt_iff]; intro U hU
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨s, hs, hs_ball⟩ := Metric.mem_nhds_iff.mp hU₂
  refine Filter.mem_of_superset ?_ (Set.image_mono ((Set.prod_mono hr_ball hs_ball).trans hsub))
  by_cases hν : ν = 0
  · obtain rfl : u = 0 := h hν; subst hν
    refine Metric.mem_nhds_iff.mpr ⟨r * s, mul_pos hr hs, fun w hw ↦ ?_⟩
    rw [zero_smul, Metric.mem_ball, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · subst hw0; exact ⟨(0, 0), ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hs⟩, zero_smul ℝ 0⟩
    · have hdiv_lt : ‖w‖ / r < s := (div_lt_iff₀' hr).mpr hw
      let t : ℝ := (‖w‖ / r + s) / 2; have ht_pos : 0 < t := by have := norm_nonneg w; positivity
      have hw_lt_rt : ‖w‖ < r * t := (div_lt_iff₀' hr).mp (by dsimp only [t]; linarith)
      refine ⟨(t⁻¹ • w, t), ⟨?_, ?_⟩, smul_inv_smul₀ ht_pos.ne' w⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos ht_pos, inv_mul_eq_div]; exact (div_lt_iff₀ ht_pos).mpr hw_lt_rt
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp only [t]; linarith
  · refine Metric.mem_nhds_iff.mpr ⟨|ν| * r, mul_pos (abs_pos.mpr hν) hr, fun w hw ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    refine ⟨(ν⁻¹ • w, ν), ⟨?_, Metric.mem_ball_self hs⟩, smul_inv_smul₀ hν w⟩
    rw [Metric.mem_ball, dist_eq_norm, show ν⁻¹ • w - u = ν⁻¹ • (w - ν • u) by
      rw [smul_sub, inv_smul_smul₀ hν], norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div]
    exact (div_lt_iff₀' (abs_pos.mpr hν)).mpr hw

private lemma exists_orthogonal_ne_zero_euclidean {n : ℕ} (hn : 2 ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) : ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ ⟪u, v⟫ = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases h0 : u i₀ = 0
  · refine ⟨EuclideanSpace.single i₀ (1 : ℝ), fun hz ↦ ?_, by
      rw [EuclideanSpace.inner_single_right]; simp [h0]⟩
    have h1 : (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i₀ = 0 := by
      rw [hz]; rfl
    simp at h1
  · refine ⟨u i₁ • EuclideanSpace.single i₀ (1 : ℝ) -
        u i₀ • EuclideanSpace.single i₁ (1 : ℝ), fun hz ↦ ?_, ?_⟩
    · have h1 : (u i₁ • EuclideanSpace.single i₀ (1 : ℝ) -
          u i₀ • EuclideanSpace.single i₁ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i₁ = 0 := by
        rw [hz]; rfl
      simp [hi_ne.symm, h0] at h1
    · rw [inner_sub_right, inner_smul_right, inner_smul_right,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]; simp [mul_comm]

/-- When `2 ≤ n` and `u : EuclideanSpace ℝ (Fin n)` is nonzero, group Hadamard scaling
`(x, ν) ↦ ν • x` fails to be locally open at `(u, 0)`: every neighborhood of `(u, 0)` misses
nonzero vectors orthogonal to `u`. -/
theorem not_isLocallyOpenAt_smul_euclidean_of_ne {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ¬ IsLocallyOpenAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 • p.1) (u, (0 : ℝ)) := by
  intro hopen; have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have himg : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 • p.1) ''
      (Metric.ball u (‖u‖ / 2) ×ˢ (Set.univ : Set ℝ)) ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := by
    simpa using hopen.image_mem_nhds
      (prod_mem_nhds (Metric.ball_mem_nhds u (half_pos hu_pos)) Filter.univ_mem)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp himg
  obtain ⟨v, hv_ne, hv_orth⟩ := exists_orthogonal_ne_zero_euclidean hn u
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let c : ℝ := (δ / 2) / ‖v‖; have hc_pos : 0 < c := div_pos (half_pos hδ) hv_pos
  have hw_ball : (c • v) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
      div_mul_cancel₀ _ hv_pos.ne']; exact half_lt_self hδ
  obtain ⟨⟨x, t⟩, ⟨hx_ball, _⟩, (htx : t • x = c • v)⟩ := hball hw_ball
  have ht_ne : t ≠ 0 := by
    rintro rfl; rw [zero_smul] at htx; exact smul_ne_zero hc_pos.ne' hv_ne htx.symm
  have hx_orth : ⟪u, x⟫ = 0 := (mul_eq_zero.mp (by
    rw [← inner_smul_right, htx, inner_smul_right, hv_orth, mul_zero])).resolve_left ht_ne
  have hx_dist : ‖u - x‖ < ‖u‖ / 2 := by
    rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hx_ball
  have hlt : ‖u‖ ^ 2 < ‖u‖ * (‖u‖ / 2) := calc
    ‖u‖ ^ 2 = ⟪u, u - x⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hx_orth, sub_zero]
    _ ≤ ‖u‖ * ‖u - x‖ := real_inner_le_norm u (u - x)
    _ < ‖u‖ * (‖u‖ / 2) := mul_lt_mul_of_pos_left hx_dist hu_pos
  nlinarith

/-- For `2 ≤ n`, group Hadamard scaling `(x, ν) ↦ ν • x` on `EuclideanSpace ℝ (Fin n) × ℝ` is
locally open at `(u, ν)` if and only if `ν = 0 → u = 0`. -/
theorem isLocallyOpenAt_smul_euclidean_iff {n : ℕ} (hn : 2 ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    IsLocallyOpenAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 • p.1) (u, ν) ↔
      (ν = 0 → u = 0) :=
  ⟨fun hopen hν ↦ by
      by_contra hu; subst hν; exact not_isLocallyOpenAt_smul_euclidean_of_ne hn hu hopen,
    isLocallyOpenAt_smul_euclidean u ν⟩

/-- Concrete `n = 2` witness: group Hadamard scaling `(x, ν) ↦ ν • x` on
`EuclideanSpace ℝ (Fin 2) × ℝ` is not locally open at `(!₂[1, 0], 0)`. -/
theorem not_isLocallyOpenAt_smul_euclidean_two :
    ¬ IsLocallyOpenAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2 • p.1)
        (!₂[(1 : ℝ), 0], (0 : ℝ)) := by
  refine not_isLocallyOpenAt_smul_euclidean_of_ne le_rfl fun h ↦ ?_
  have h0 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by rw [h]; rfl
  simp at h0

/-- Smooth variational transfer for group Hadamard reparametrization: if
`(ψ, (u, ν)) ↦ P ψ (ν • u)` attains a local minimum at `(ψ₀, (u₀, ν₀))` and `ν₀ = 0 → u₀ = 0`,
then `(ψ, w) ↦ P ψ w` attains a local minimum at `(ψ₀, ν₀ • u₀)`. -/
theorem isLocalMin_of_comp_smul_euclidean {Ψ R : Type*} [TopologicalSpace Ψ] [Preorder R]
    {n : ℕ} {P : Ψ → EuclideanSpace ℝ (Fin n) → R}
    {ψ₀ : Ψ} {u₀ : EuclideanSpace ℝ (Fin n)} {ν₀ : ℝ}
    (hmin : IsLocalMin (fun p : Ψ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ P p.1 (p.2.2 • p.2.1))
      (ψ₀, (u₀, ν₀))) (hν : ν₀ = 0 → u₀ = 0) :
    IsLocalMin (fun p : Ψ × EuclideanSpace ℝ (Fin n) ↦ P p.1 p.2) (ψ₀, ν₀ • u₀) :=
  isLocalMin_of_comp_of_isLocallyOpenAt (K := fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ q.2 • q.1)
    hmin (isLocallyOpenAt_smul_euclidean u₀ ν₀ hν)

/-- Local-minimum equivalence for group Hadamard reparametrization `(ψ, (u, ν)) ↦ P ψ (ν • u)`
whenever `ν₀ = 0 → u₀ = 0`. -/
theorem isLocalMin_comp_smul_euclidean_iff {Ψ R : Type*} [TopologicalSpace Ψ] [Preorder R]
    {n : ℕ} {P : Ψ → EuclideanSpace ℝ (Fin n) → R}
    {ψ₀ : Ψ} {u₀ : EuclideanSpace ℝ (Fin n)} {ν₀ : ℝ} (hν : ν₀ = 0 → u₀ = 0) :
    IsLocalMin (fun p : Ψ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ P p.1 (p.2.2 • p.2.1))
        (ψ₀, (u₀, ν₀)) ↔
      IsLocalMin (fun p : Ψ × EuclideanSpace ℝ (Fin n) ↦ P p.1 p.2) (ψ₀, ν₀ • u₀) :=
  isLocalMin_comp_iff_of_continuousAt_of_isLocallyOpenAt
    (K := fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ q.2 • q.1)
    (continuous_snd.smul continuous_fst).continuousAt (isLocallyOpenAt_smul_euclidean u₀ ν₀ hν)

/-- Equivalence between local openness of Euclidean scalar-vector Hadamard scaling
`(u, ν) ↦ ν • u` and the `n × 1 × 1` case of Nouiehed–Razaviyayn–Lee's matrix multiplication
characterization. -/
theorem isLocallyOpenAt_smul_euclidean_iff_matrix {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    IsLocallyOpenAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 • p.1) (u, ν) ↔
      IsLocallyOpenAt
        (fun p : Matrix (Fin n) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦ p.1 * p.2)
        (Matrix.of (fun i _ ↦ u i), Matrix.of (fun _ _ ↦ ν)) := by
  let eVec : EuclideanSpace ℝ (Fin n) ≃ₜ Matrix (Fin n) (Fin 1) ℝ :=
    { toFun := fun v ↦ Matrix.of fun i _ ↦ v i, invFun := fun M ↦ WithLp.toLp 2 fun i ↦ M i 0
      left_inv := fun _ ↦ by ext i; rfl, right_inv := fun _ ↦ by ext i j; fin_cases j; rfl
      continuous_toFun := continuous_matrix fun i _ ↦
        (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))
      continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_pi fun i ↦ continuous_id.matrix_elem i 0) }
  let eScal : ℝ ≃ₜ Matrix (Fin 1) (Fin 1) ℝ :=
    { toFun := fun s ↦ Matrix.of fun _ _ ↦ s, invFun := fun M ↦ M 0 0
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ by ext i j; fin_cases i; fin_cases j; rfl
      continuous_toFun := continuous_matrix fun _ _ ↦ continuous_id
      continuous_invFun := continuous_id.matrix_elem 0 0 }
  have hfac : (eVec ∘ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 • p.1)) =
      (fun p : Matrix (Fin n) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦ p.1 * p.2) ∘
        (eVec.prodCongr eScal) := by
    ext ⟨v, s⟩ i j; fin_cases j
    change s * v i = ∑ _ : Fin 1, v i * s
    rw [Fin.sum_univ_one, mul_comm]
  rw [← isLocallyOpenAt_homeomorph_comp_left eVec, hfac,
    isLocallyOpenAt_homeomorph_comp_right (eVec.prodCongr eScal)]; rfl

end EuclideanHadamard
end Optimization
end
