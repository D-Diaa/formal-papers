module

public import PaperLib.Analysis.Matrix.KyFan
public import PaperLib.LinearAlgebra.Matrix.StiefelKyFan
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Stiefel Trace Minimization and Kovač-Striko--Veselić Local-to-Global Theorem

Orthogonal right-action trace invariance, Ky Fan minimum equality characterization and
spectral-gap uniqueness, Kovač-Striko--Veselić local-to-global trace minimization on
`Matrix.stiefelMatrixSet` (under `Matrix.Norms.Frobenius`), and `Fin 3`, `r = 1` witnesses.
All theorems are proved under standard Lean axioms.

## Main declarations

Orthogonal invariance, Ky Fan minimum characterization and spectral-gap uniqueness,
Kovač-Striko--Veselić local-to-global minimization, and `Fin 3`, `r = 1` witnesses (listed below).
-/

public section

open scoped InnerProductSpace

namespace Matrix

/-! ### 1. Orthogonal right-action trace invariance -/

section OrthogonalInvariance

/-- Right multiplication of `U : Matrix ι κ ℝ` by an orthogonal matrix `Q : Matrix κ κ ℝ`
(`Q * Qᵀ = 1`) preserves the compressed quadratic trace `(Uᵀ * M * U).trace`. -/
theorem trace_transpose_mul_orth_right {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) {Q : Matrix κ κ ℝ} (hQ : Q * Qᵀ = 1) :
    ((U * Q)ᵀ * M * (U * Q)).trace = (Uᵀ * M * U).trace := by
  rw [Matrix.transpose_mul]
  calc (Qᵀ * Uᵀ * M * (U * Q)).trace
      = ((Qᵀ * (Uᵀ * M * U)) * Q).trace := by simp only [Matrix.mul_assoc]
    _ = (Q * (Qᵀ * (Uᵀ * M * U))).trace := Matrix.trace_mul_comm _ Q
    _ = ((Q * Qᵀ) * (Uᵀ * M * U)).trace := by simp only [Matrix.mul_assoc]
    _ = (Uᵀ * M * U).trace := by rw [hQ, Matrix.one_mul]

/-- Right multiplication of `U : Matrix ι κ ℝ` by `Q : Matrix.orthogonalGroup κ ℝ` preserves the
compressed quadratic trace `(Uᵀ * M * U).trace`. -/
theorem trace_transpose_mul_orthogonalGroup_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (Q : Matrix.orthogonalGroup κ ℝ) :
    ((U * Q.1)ᵀ * M * (U * Q.1)).trace = (Uᵀ * M * U).trace :=
  trace_transpose_mul_orth_right M U <| by
    simpa only [Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self Q

end OrthogonalInvariance

/-! ### 2. Ky Fan minimum equality, invariance, and spectral-gap uniqueness -/

section KyFanMinEquality

private lemma eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst hAB; rfl

private lemma sum_eigenvalues₀_neg {n r : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hr : r ≤ n) :
    (∑ j : Fin r,
        (hH.neg).eigenvalues₀ (Fin.castLE (by simpa only [Fintype.card_fin] using hr) j)) =
      -∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩ := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : Fin.castLE (by simpa only [Fintype.card_fin] using hr) j =
      ((⟨j.1, lt_of_lt_of_le j.2 hr⟩ : Fin n).cast (Fintype.card_fin n).symm) := Fin.ext rfl
  rw [hc, eigenvalues₀_neg_eq_neg_smallestEigenvalue H hH]

/-- **Ky Fan minimum equality characterization**: `(Uᵀ * H * U).trace` equals the sum of the `r`
smallest eigenvalues of `H` iff `colSubmodule U` is `H.toEuclideanLin`-invariant and the
nondecreasing eigenvalues of `Uᵀ * H * U` match the `r` smallest eigenvalues of `H`. -/
theorem IsHermitian.sum_smallestEigenvalue_eq_trace_transpose_mul_iff {n r : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (hr : r ≤ n)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    (Uᵀ * H * U).trace = ∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩ ↔
      (∀ v ∈ colSubmodule U, H.toEuclideanLin v ∈ colSubmodule U) ∧
        (∀ j : Fin r,
          smallestEigenvalue (Uᵀ * H * U) (hH.transpose_mul_mul U) j =
            smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩) := by
  have hr' : r ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hr
  have hiff := hH.neg.trace_transpose_mul_eq_sum_eigenvalues₀_iff hr'
    (mem_stiefelMatrixSet_iff.mpr hU)
  have htr_neg : (Uᵀ * (-H) * U).trace = -(Uᵀ * H * U).trace := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
  rw [htr_neg, sum_eigenvalues₀_neg H hH hr, neg_inj] at hiff
  refine hiff.trans (and_congr
    (forall₂_congr fun v _ ↦ by rw [map_neg, LinearMap.neg_apply, (colSubmodule U).neg_mem_iff])
    (forall_congr' fun j ↦ ?_))
  have hcongr := eigenvalues₀_congr (by rw [Matrix.mul_neg, Matrix.neg_mul])
    (hH.neg.transpose_mul_mul U) (hH.transpose_mul_mul U).neg
  have hcr : Fin.castLE hr' j =
      ((⟨j.1, lt_of_lt_of_le j.2 hr⟩ : Fin n).cast (Fintype.card_fin n).symm) := Fin.ext rfl
  rw [congrFun hcongr _, eigenvalues₀_neg_eq_neg_smallestEigenvalue, hcr,
    eigenvalues₀_neg_eq_neg_smallestEigenvalue, neg_inj]

/-- **Invariance at Ky Fan minimum equality**: whenever `U : Matrix (Fin n) (Fin r) ℝ` has
orthonormal columns and attains the Ky Fan minimum trace, `H * U = U * (Uᵀ * H * U)`. -/
theorem IsHermitian.mul_eq_mul_transpose_mul_of_trace_eq_sum_smallestEigenvalue {n r : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (hr : r ≤ n)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (htrace :
      (Uᵀ * H * U).trace = ∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩) :
    H * U = U * (Uᵀ * H * U) := by
  have hr' : r ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hr
  have htr_neg : (Uᵀ * (-H) * U).trace = ∑ j : Fin r, (hH.neg).eigenvalues₀ (Fin.castLE hr' j) :=
    by rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, htrace, sum_eigenvalues₀_neg H hH hr]
  have hmul :=
    hH.neg.mul_eq_mul_transpose_mul_of_trace_eq hr' (mem_stiefelMatrixSet_iff.mpr hU) htr_neg
  rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg] at hmul
  exact neg_inj.mp hmul

/-- Two orthonormal frames `U₁, U₂ : Matrix ι κ ℝ` with identical column subspaces differ on the
right by an orthogonal matrix `Q : Matrix.orthogonalGroup κ ℝ`. -/
theorem exists_orthogonalGroup_eq_mul_of_colSubmodule_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {U₁ U₂ : Matrix ι κ ℝ} (hU₁ : U₁.IsOrthonormalCols)
    (hU₂ : U₂.IsOrthonormalCols) (hcol : colSubmodule U₁ = colSubmodule U₂) :
    ∃ Q : Matrix.orthogonalGroup κ ℝ, U₂ = U₁ * Q.1 := by
  let Q : Matrix κ κ ℝ := U₁ᵀ * U₂
  have hgram₁ : U₁ᵀ * U₁ = 1 := isOrthonormalCols_iff.mp hU₁
  have hmul : U₂ = U₁ * Q := by
    ext i j
    obtain ⟨c, hc⟩ := mem_colSubmodule_iff.mp (hcol ▸ col_mem_colSubmodule U₂ j)
    have hUc : U₁ *ᵥ c = U₂.col j := congrArg WithLp.ofLp hc
    have hc_eq : c = Q.col j := calc
      c = (U₁ᵀ * U₁) *ᵥ c := by rw [hgram₁, Matrix.one_mulVec]
      _ = U₁ᵀ *ᵥ (U₁ *ᵥ c) := by rw [Matrix.mulVec_mulVec]
      _ = Q.col j := by
        rw [hUc]; ext a; simp [Q, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply]
    have hcol_eq := congr_fun hUc i; rw [hc_eq] at hcol_eq
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hcol_eq.symm
  have hQtQ : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = U₂ᵀ * (U₁ * Q) := by
          simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [← hmul, isOrthonormalCols_iff.mp hU₂]
  exact ⟨⟨Q, by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl κ)).mp hQtQ⟩, hmul⟩

private lemma orthonormal_cols_fin {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) :
    Orthonormal ℝ (fun j : Fin r ↦ (WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ (Fin n))) := by
  rw [orthonormal_iff_ite]; intro j₁ j₂; rw [PiLp.inner_apply]
  simpa [Matrix.mul_apply, Matrix.one_apply, RCLike.inner_apply, mul_comm] using
    congr_fun (congr_fun (isOrthonormalCols_iff.mp hU) j₁) j₂

private lemma finrank_colSubmodule_eq {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) : Module.finrank ℝ (colSubmodule U) = r := by
  rw [colSubmodule_eq_span, finrank_span_eq_card (orthonormal_cols_fin hU).linearIndependent,
    Fintype.card_fin]

private lemma orthogonal_invariant_of_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {W : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hinv : ∀ v ∈ W, H.toEuclideanLin v ∈ W) : ∀ y ∈ Wᗮ, H.toEuclideanLin y ∈ Wᗮ := by
  intro y hy; rw [Submodule.mem_orthogonal] at hy ⊢; intro v hv
  rw [← (isSymmetric_toEuclideanLin_iff.mpr hH) v y]; exact hy _ (hinv v hv)

private lemma eigenvector_mem_orthogonal_of_gt {n r : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (hr : r ≤ n) (hr0 : 0 < r) {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols)
    (htrace :
      (Uᵀ * H * U).trace = ∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩)
    {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (hx : H.toEuclideanLin x = μ • x)
    (hμ : smallestEigenvalue H hH ⟨r - 1, by omega⟩ < μ) :
    x ∈ (colSubmodule U)ᗮ := by
  obtain ⟨hinv, heig⟩ := (hH.sum_smallestEigenvalue_eq_trace_transpose_mul_iff hr hU).mp htrace
  obtain ⟨w, hw, y, hy, hxy⟩ := (colSubmodule U).exists_add_mem_mem_orthogonal x
  have hdiff : H.toEuclideanLin w - μ • w = μ • y - H.toEuclideanLin y := by
    have hsum : H.toEuclideanLin w + H.toEuclideanLin y = μ • w + μ • y := by
      rw [← map_add, ← hxy, hx, hxy, smul_add]
    exact sub_eq_iff_eq_add.mpr (by rw [sub_add_eq_add_sub, add_comm (μ • y), ← hsum]; abel)
  have hWp : H.toEuclideanLin w - μ • w ∈ (colSubmodule U)ᗮ := by
    rw [hdiff]; exact (colSubmodule U)ᗮ.sub_mem ((colSubmodule U)ᗮ.smul_mem μ hy)
      (orthogonal_invariant_of_invariant hH hinv y hy)
  have hw_eig : H.toEuclideanLin w = μ • w := sub_eq_zero.mp <| inner_self_eq_zero.mp <|
    (Submodule.mem_orthogonal (colSubmodule U) _).mp hWp _
      ((colSubmodule U).sub_mem (hinv w hw) ((colSubmodule U).smul_mem μ hw))
  obtain ⟨c, hc⟩ := mem_colSubmodule_iff_toEuclideanLin.mp hw
  have hnorm_w : ‖w‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hc]
    simpa [conjTranspose_eq_transpose_of_trivial, isOrthonormalCols_iff.mp hU] using
      Matrix.inner_toEuclideanLin_toEuclideanLin U (1 : Matrix (Fin n) (Fin n) ℝ) c
  have hT_sub := isSymmetric_toEuclideanLin_iff.mpr (hH.transpose_mul_mul U)
  have hquad_rhs : ⟪c, (Uᵀ * H * U).toEuclideanLin c⟫_ℝ ≤
      smallestEigenvalue H hH ⟨r - 1, by omega⟩ * ‖c‖ ^ 2 := by
    let b := hT_sub.eigenvectorBasis finrank_euclideanSpace
    have hexp := hT_sub.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace c
    rw [RCLike.re_to_real, real_inner_comm] at hexp
    have hlam_top : hT_sub.eigenvalues finrank_euclideanSpace
          (⟨0, by simp [hr0]⟩ : Fin (Fintype.card (Fin r))) =
        smallestEigenvalue H hH ⟨r - 1, by omega⟩ := by
      have he := heig ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩; rw [smallestEigenvalue_def] at he
      rwa [show ((⟨r - 1 - (r - 1), by omega⟩ : Fin r).cast (Fintype.card_fin r).symm) =
        (⟨0, by simp [hr0]⟩ : Fin (Fintype.card (Fin r))) from Fin.ext (by simp)] at he
    rw [hexp, ← show ∑ j : Fin (Fintype.card (Fin r)), ‖b.repr c j‖ ^ 2 = ‖c‖ ^ 2 by
        simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right c, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← hlam_top]
    exact hT_sub.eigenvalues_antitone finrank_euclideanSpace (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
  have hw_zero : w = 0 := by
    have hle : μ * ‖w‖ ^ 2 ≤ smallestEigenvalue H hH ⟨r - 1, by omega⟩ * ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_smul_right, ← hw_eig, ← hc]
      have hq : ⟪U.toEuclideanLin c, H.toEuclideanLin (U.toEuclideanLin c)⟫_ℝ =
          ⟪c, (Uᵀ * H * U).toEuclideanLin c⟫_ℝ := by
        simpa [conjTranspose_eq_transpose_of_trivial] using
          Matrix.inner_toEuclideanLin_toEuclideanLin U H c
      exact hq.le.trans
        (hquad_rhs.trans_eq (by rw [← hnorm_w, hc, real_inner_self_eq_norm_sq]))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w‖]))
  rwa [hxy, hw_zero, zero_add]

private lemma colSubmodule_eq_tailEigenvectorSpan {n r : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (hr : r ≤ n) (hr0 : 0 < r) (hrn : r < n)
    (hgap : smallestEigenvalue H hH ⟨r - 1, by omega⟩ < smallestEigenvalue H hH ⟨r, hrn⟩)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (htrace :
      (Uᵀ * H * U).trace = ∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩) :
    let hT := isSymmetric_toEuclideanLin_iff.mpr hH
    let v := hT.eigenvectorBasis finrank_euclideanSpace
    colSubmodule U =
      Submodule.span ℝ (Set.range fun j : Fin r ↦ v ⟨n - r + j.1, by simp; omega⟩) := by
  intro hT v
  let W_min := Submodule.span ℝ (Set.range fun j : Fin r ↦ v ⟨n - r + j.1, by simp; omega⟩)
  have hv_perp (k : Fin (Fintype.card (Fin n))) (hk : (k : ℕ) < n - r) :
      v k ∈ (colSubmodule U)ᗮ := by
    have hm := smallestEigenvalue_mono H hH (show (⟨r, hrn⟩ : Fin n) ≤
        ⟨n - 1 - k.1, by have := k.2; simp at this; omega⟩ by change r ≤ n - 1 - k.1; omega)
    have heq : smallestEigenvalue H hH ⟨n - 1 - k.1, by have := k.2; simp at this; omega⟩ =
        hT.eigenvalues finrank_euclideanSpace k := by
      rw [smallestEigenvalue_def]
      exact congrArg hH.eigenvalues₀ (Fin.ext (by simp; have := k.2; simp at this; omega))
    exact eigenvector_mem_orthogonal_of_gt hH hr hr0 hU htrace
      (hT.apply_eigenvectorBasis finrank_euclideanSpace k) (hgap.trans_le (hm.trans_eq heq))
  have hle : colSubmodule U ≤ W_min := fun z hz ↦ by
    rw [← v.sum_repr' z]; refine Submodule.sum_mem W_min fun k _ ↦ ?_
    by_cases hk : (k : ℕ) < n - r
    · rw [show ⟪v k, z⟫_ℝ = 0 by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal (colSubmodule U) _).mp (hv_perp k hk) z hz, zero_smul]
      exact W_min.zero_mem
    · have hk' : k.1 < n := k.2.trans_eq (Fintype.card_fin n)
      refine W_min.smul_mem _ (Submodule.subset_span ⟨⟨k.1 - (n - r), by omega⟩, by
        dsimp only; rw [show (⟨n - r + (k.1 - (n - r)), by simp; omega⟩ :
          Fin (Fintype.card (Fin n))) = k from Fin.ext (by simp; omega)]⟩)
  have horth : Orthonormal ℝ (fun j : Fin r ↦ v ⟨n - r + j.1, by simp; omega⟩) :=
    v.orthonormal.comp _ fun a b hab ↦ Fin.ext (by have h := Fin.ext_iff.mp hab; simp at h; omega)
  exact Submodule.eq_of_le_of_finrank_eq hle <| by
    rw [finrank_colSubmodule_eq hU, finrank_span_eq_card horth.linearIndependent,
      Fintype.card_fin]

/-- **Spectral-gap column-subspace uniqueness**: under the spectral-gap hypothesis, any two
orthonormal frames attaining the Ky Fan minimum trace span the same column subspace. -/
theorem IsHermitian.colSubmodule_eq_of_trace_eq_sum_smallestEigenvalue_of_gap {n r : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (hr : r ≤ n)
    (hgap : r = n ∨ ∀ (hr0 : 0 < r) (hrn : r < n),
      smallestEigenvalue H hH ⟨r - 1, by omega⟩ < smallestEigenvalue H hH ⟨r, hrn⟩)
    {U₁ U₂ : Matrix (Fin n) (Fin r) ℝ} (hU₁ : U₁.IsOrthonormalCols)
    (hU₂ : U₂.IsOrthonormalCols)
    (htrace₁ :
      (U₁ᵀ * H * U₁).trace = ∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩)
    (htrace₂ :
      (U₂ᵀ * H * U₂).trace = ∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩) :
    colSubmodule U₁ = colSubmodule U₂ := by
  by_cases hrn_eq : r = n
  · subst hrn_eq
    have htop (U : Matrix (Fin r) (Fin r) ℝ) (hU : U.IsOrthonormalCols) : colSubmodule U = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| by
        rw [finrank_colSubmodule_eq hU, finrank_euclideanSpace_fin]
    exact (htop U₁ hU₁).trans (htop U₂ hU₂).symm
  · have hrn : r < n := lt_of_le_of_ne hr hrn_eq
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have hbot (U : Matrix (Fin n) (Fin 0) ℝ) : colSubmodule U = ⊥ := by
        rw [eq_bot_iff]; intro v hv; obtain ⟨c, rfl⟩ := mem_colSubmodule_iff.mp hv
        rw [Subsingleton.elim c 0, Matrix.mulVec_zero]; rfl
      exact (hbot U₁).trans (hbot U₂).symm
    · have hgap' := (hgap.resolve_left hrn_eq) hr0 hrn
      exact (colSubmodule_eq_tailEigenvectorSpan hH hr hr0 hrn hgap' hU₁ htrace₁).trans
        (colSubmodule_eq_tailEigenvectorSpan hH hr hr0 hrn hgap' hU₂ htrace₂).symm

/-- **Spectral-gap orthogonal uniqueness**: under the spectral-gap hypothesis, any two orthonormal
frames `U₁, U₂` attaining the Ky Fan minimum trace satisfy `U₂ = U₁ * Q.1` for some `Q ∈ O(r)`. -/
theorem IsHermitian.exists_orthogonalGroup_eq_mul_of_trace_eq_sum_smallestEigenvalue {n r : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (hr : r ≤ n)
    (hgap : r = n ∨ ∀ (hr0 : 0 < r) (hrn : r < n),
      smallestEigenvalue H hH ⟨r - 1, by omega⟩ < smallestEigenvalue H hH ⟨r, hrn⟩)
    {U₁ U₂ : Matrix (Fin n) (Fin r) ℝ} (hU₁ : U₁.IsOrthonormalCols)
    (hU₂ : U₂.IsOrthonormalCols)
    (htrace₁ :
      (U₁ᵀ * H * U₁).trace = ∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩)
    (htrace₂ :
      (U₂ᵀ * H * U₂).trace = ∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩) :
    ∃ Q : Matrix.orthogonalGroup (Fin r) ℝ, U₂ = U₁ * Q.1 :=
  exists_orthogonalGroup_eq_mul_of_colSubmodule_eq hU₁ hU₂
    (hH.colSubmodule_eq_of_trace_eq_sum_smallestEigenvalue_of_gap hr hgap hU₁ hU₂ htrace₁ htrace₂)

/-- **Spectral-gap trace uniqueness**: under the spectral-gap hypothesis, any two orthonormal
frames `U₁, U₂` attaining the Ky Fan minimum trace satisfy
`(U₂ᵀ * S * U₂).trace = (U₁ᵀ * S * U₁).trace` for every `S : Matrix (Fin n) (Fin n) ℝ`. -/
theorem IsHermitian.trace_transpose_mul_eq_of_trace_eq_sum_smallestEigenvalue {n r : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (hr : r ≤ n)
    (hgap : r = n ∨ ∀ (hr0 : 0 < r) (hrn : r < n),
      smallestEigenvalue H hH ⟨r - 1, by omega⟩ < smallestEigenvalue H hH ⟨r, hrn⟩)
    {U₁ U₂ : Matrix (Fin n) (Fin r) ℝ} (hU₁ : U₁.IsOrthonormalCols)
    (hU₂ : U₂.IsOrthonormalCols)
    (htrace₁ :
      (U₁ᵀ * H * U₁).trace = ∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩)
    (htrace₂ :
      (U₂ᵀ * H * U₂).trace = ∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    (U₂ᵀ * S * U₂).trace = (U₁ᵀ * S * U₁).trace := by
  obtain ⟨Q, rfl⟩ :=
    hH.exists_orthogonalGroup_eq_mul_of_trace_eq_sum_smallestEigenvalue hr hgap hU₁ hU₂ htrace₁
      htrace₂
  exact trace_transpose_mul_orthogonalGroup_right S U₁ Q

end KyFanMinEquality

/-! ### 3. Kovač-Striko--Veselić local-to-global trace minimization on Stiefel -/

section KovacStrikoVeselic

open scoped Matrix.Norms.Frobenius

private noncomputable def frameMatrix {n r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ v j i

private lemma col_frameMatrix {n r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin n)) (j : Fin r) :
    WithLp.toLp 2 (fun i ↦ frameMatrix v i j) = v j := by ext i; rfl

private lemma frameMatrix_isOrthonormalCols {n r : ℕ}
    {v : Fin r → EuclideanSpace ℝ (Fin n)} (hv : Orthonormal ℝ v) :
    (frameMatrix v).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]; ext j₁ j₂
  have h := (orthonormal_iff_ite.mp hv) j₁ j₂; rw [PiLp.inner_apply] at h
  simpa [frameMatrix, Matrix.mul_apply, Matrix.one_apply, RCLike.inner_apply, mul_comm] using h

private lemma frobenius_norm_mul_orth_right {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q * Qᵀ = 1) : ‖A * Q‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have htr (B : Matrix (Fin n) (Fin r) ℝ) : ‖B‖ ^ 2 = (Bᵀ * B).trace := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
  rw [htr, htr]
  simpa only [Matrix.mul_one] using
    trace_transpose_mul_orth_right (1 : Matrix (Fin n) (Fin n) ℝ) A hQ

private lemma frobenius_norm_sq_eq_sum_col_norm_sq {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin r, ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]; simp only [sq]

private lemma rotation_curve_properties {n r : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (hr0 : 0 < r) {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin n) (Fin r))
    {x y : EuclideanSpace ℝ (Fin n)} (hxW : x ∈ colSubmodule U) (hx1 : ‖x‖ = 1)
    (hyW : y ∈ (colSubmodule U)ᗮ) (hy1 : ‖y‖ = 1) :
    ∀ θ : ℝ, ∃ U_rot : Matrix (Fin n) (Fin r) ℝ,
      U_rot ∈ stiefelMatrixSet (Fin n) (Fin r) ∧ ‖U_rot - U‖ ≤ |θ| ∧
      (U_rotᵀ * H * U_rot).trace - (Uᵀ * H * U).trace =
        2 * Real.sin θ * Real.cos θ * ⟪x, H.toEuclideanLin y⟫_ℝ +
          Real.sin θ ^ 2 * (⟪y, H.toEuclideanLin y⟫_ℝ - ⟪x, H.toEuclideanLin x⟫_ℝ) := by
  have hU_orth : U.IsOrthonormalCols := mem_stiefelMatrixSet_iff.mp hU
  let r0 : Fin r := ⟨0, hr0⟩
  have hs_orth :
      Orthonormal ℝ (({r0} : Set (Fin r)).domRestrict (fun _ ↦ (⟨x, hxW⟩ : colSubmodule U))) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Set.mem_singleton_iff] at ha hb; subst ha hb; simp [hx1]
  obtain ⟨e, he0⟩ := hs_orth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_colSubmodule_eq hU_orth, Fintype.card_fin])
  have he0' : (e r0 : EuclideanSpace ℝ (Fin n)) = x :=
    congrArg Subtype.val (he0 r0 (Set.mem_singleton r0))
  let U_e := frameMatrix (fun j ↦ (e j : EuclideanSpace ℝ (Fin n)))
  have hU_e : U_e.IsOrthonormalCols := frameMatrix_isOrthonormalCols <| by
    simpa [orthonormal_iff_ite, Submodule.coe_inner] using orthonormal_iff_ite.mp e.orthonormal
  have hcol_e : colSubmodule U_e = colSubmodule U := by
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (by rw [finrank_colSubmodule_eq hU_e, finrank_colSubmodule_eq hU_orth])
    rw [colSubmodule_eq_span, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    change WithLp.toLp 2 (fun i ↦ U_e i j) ∈ colSubmodule U; rw [col_frameMatrix]; exact (e j).2
  obtain ⟨Q, hUQ⟩ := exists_orthogonalGroup_eq_mul_of_colSubmodule_eq hU_orth hU_e hcol_e.symm
  have hQQt : Q.1 * Q.1ᵀ = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self Q
  have hQt_orth : Q.1ᵀ * (Q.1ᵀ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    simpa only [Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self Q
  have hU_eq : U = U_e * Q.1ᵀ := calc
    U = U * (Q.1 * Q.1ᵀ) := by rw [hQQt, Matrix.mul_one]
    _ = U_e * Q.1ᵀ := by rw [← Matrix.mul_assoc, ← hUQ]
  intro θ
  let f : Fin r → EuclideanSpace ℝ (Fin n) := fun j ↦
    if j = r0 then Real.cos θ • x + Real.sin θ • y else (e j : EuclideanSpace ℝ (Fin n))
  let U_e_rot := frameMatrix f; let U_rot := U_e_rot * Q.1ᵀ
  have hxy : ⟪x, y⟫_ℝ = 0 := (Submodule.mem_orthogonal (colSubmodule U) _).mp hyW x hxW
  have hyx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm, hxy]
  have hey (j : Fin r) : ⟪(e j : EuclideanSpace ℝ (Fin n)), y⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal (colSubmodule U) _).mp hyW _ (e j).2
  have hye (j : Fin r) : ⟪y, (e j : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
    rw [real_inner_comm, hey j]
  have hee {j : Fin r} (hj : j ≠ r0) : ⟪x, (e j : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
    rw [← he0']; exact (orthonormal_iff_ite.mp e.orthonormal r0 j).trans
      (ite_eq_right_iff.mpr fun h ↦ absurd h hj.symm)
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    by_cases h1 : j₁ = r0 <;> by_cases h2 : j₂ = r0
    · subst h1 h2
      simp only [f, ↓reduceIte, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
        hx1, hy1, hxy, hyx]
      linear_combination Real.sin_sq_add_cos_sq θ
    · subst h1; simp [f, h2, inner_add_left, inner_smul_left, hee h2, hye j₂, Ne.symm h2]
    · subst h2
      have hee' : ⟪(e j₁ : EuclideanSpace ℝ (Fin n)), x⟫_ℝ = 0 := by rw [real_inner_comm, hee h1]
      simp [f, h1, inner_add_right, inner_smul_right, hee', hey j₁]
    · simp only [f, h1, h2, ↓reduceIte]; exact (orthonormal_iff_ite.mp e.orthonormal) j₁ j₂
  have hU_rot : U_rot ∈ stiefelMatrixSet (Fin n) (Fin r) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    calc U_rotᵀ * U_rot = Q.1 * (U_e_rotᵀ * U_e_rot) * Q.1ᵀ := by
          simp only [U_rot, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by
        rw [isOrthonormalCols_iff.mp (frameMatrix_isOrthonormalCols hf_orth),
          Matrix.mul_one, hQQt]
  have hnorm_rot : ‖U_rot - U‖ ≤ |θ| := by
    rw [show U_rot - U = (U_e_rot - U_e) * Q.1ᵀ from by rw [hU_eq, ← Matrix.sub_mul],
      frobenius_norm_mul_orth_right _ hQt_orth]
    have hcol_sq (j : Fin r) : ‖WithLp.toLp 2 (fun i ↦ (U_e_rot - U_e) i j)‖ ^ 2 =
        if j = r0 then 2 * (1 - Real.cos θ) else 0 := by
      rw [show WithLp.toLp 2 (fun i ↦ (U_e_rot - U_e) i j) =
          f j - (e j : EuclideanSpace ℝ (Fin n)) from by ext i; rfl]
      by_cases hj : j = r0
      · subst hj
        rw [show f r0 - (e r0 : EuclideanSpace ℝ (Fin n)) =
            (Real.cos θ - 1) • x + Real.sin θ • y by
          simp only [f, ↓reduceIte, he0', sub_smul, one_smul]; abel, ← real_inner_self_eq_norm_sq]
        simp only [↓reduceIte, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hx1, hy1, hxy, hyx]
        linear_combination Real.sin_sq_add_cos_sq θ
      · simp only [hj, ↓reduceIte, f, sub_self, norm_zero, sq, mul_zero]
    have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have hcos := Real.cos_two_mul (θ / 2); have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hcos; linarith
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      simpa only [sq_abs] using sq_le_sq.mpr (Real.abs_sin_le_abs (x := θ / 2))
    exact le_of_sq_le_sq (by rw [frobenius_norm_sq_eq_sum_col_norm_sq]; simp only [hcol_sq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h1, sq_abs]; linarith) (abs_nonneg θ)
  refine ⟨U_rot, hU_rot, hnorm_rot, ?_⟩
  rw [show (U_rotᵀ * H * U_rot).trace = (U_e_rotᵀ * H * U_e_rot).trace from
      trace_transpose_mul_orth_right H U_e_rot hQt_orth,
    show (Uᵀ * H * U).trace = (U_eᵀ * H * U_e).trace by
      rw [hU_eq]; exact trace_transpose_mul_orth_right H U_e hQt_orth,
    trace_transpose_mul_eq_sum_inner, trace_transpose_mul_eq_sum_inner, ← Finset.sum_sub_distrib]
  dsimp only [U_e_rot, U_e]; simp_rw [col_frameMatrix]
  have hterm (j : Fin r) : ⟪f j, H.toEuclideanLin (f j)⟫_ℝ -
      ⟪(e j : EuclideanSpace ℝ (Fin n)), H.toEuclideanLin (e j : EuclideanSpace ℝ (Fin n))⟫_ℝ =
        if j = r0 then 2 * Real.sin θ * Real.cos θ * ⟪x, H.toEuclideanLin y⟫_ℝ +
          Real.sin θ ^ 2 * (⟪y, H.toEuclideanLin y⟫_ℝ - ⟪x, H.toEuclideanLin x⟫_ℝ) else 0 := by
    by_cases hj : j = r0
    · subst hj
      have hsym : ⟪y, H.toEuclideanLin x⟫_ℝ = ⟪x, H.toEuclideanLin y⟫_ℝ := by
        rw [real_inner_comm, (isSymmetric_toEuclideanLin_iff.mpr hH) x y]
      simp only [f, ↓reduceIte, he0', map_add, map_smul, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hsym]
      linear_combination ⟪x, H.toEuclideanLin x⟫_ℝ * Real.sin_sq_add_cos_sq θ
    · simp only [hj, ↓reduceIte, f, sub_self]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma orth_rayleigh_of_local_bound {n r : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (hr0 : 0 < r) {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin n) (Fin r))
    (hloc : ∃ ε > 0, ∀ V ∈ stiefelMatrixSet (Fin n) (Fin r),
      ‖V - U‖ < ε → (Uᵀ * H * U).trace ≤ (Vᵀ * H * V).trace)
    {x y : EuclideanSpace ℝ (Fin n)} (hxW : x ∈ colSubmodule U) (hx1 : ‖x‖ = 1)
    (hyW : y ∈ (colSubmodule U)ᗮ) (hy1 : ‖y‖ = 1) :
    ⟪x, H.toEuclideanLin y⟫_ℝ = 0 ∧ ⟪x, H.toEuclideanLin x⟫_ℝ ≤ ⟪y, H.toEuclideanLin y⟫_ℝ := by
  obtain ⟨ε, hε, hmin⟩ := hloc
  have hrot := rotation_curve_properties hH hr0 hU hxW hx1 hyW hy1
  let a : ℝ := ⟪x, H.toEuclideanLin y⟫_ℝ
  let b : ℝ := ⟪y, H.toEuclideanLin y⟫_ℝ - ⟪x, H.toEuclideanLin x⟫_ℝ
  have hineq (θ : ℝ) (hθ : |θ| < ε) :
      0 ≤ 2 * Real.sin θ * Real.cos θ * a + Real.sin θ ^ 2 * b := by
    obtain ⟨U_rot, hU_rot, hnorm, hdiff⟩ := hrot θ
    have hle := hmin U_rot hU_rot (lt_of_le_of_lt hnorm hθ); linarith
  have ha : a = 0 := by
    by_contra hne
    let δ : ℝ := min (ε / 2) (min (Real.pi / 4) (|a| / (2 * (|b| + 1))))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_pi4 : δ ≤ Real.pi / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hsin_pos : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos, hδ_le_pi4])
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos δ := by
      simpa [Real.cos_pi_div_three] using Real.cos_le_cos_of_nonneg_of_le_pi (y := Real.pi / 3)
        hδ_pos.le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos, hδ_le_pi4])
    have hp := hineq δ (by
      rw [abs_of_pos hδ_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hε))
    have hn := hineq (-δ) (by
      rw [abs_neg, abs_of_pos hδ_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hε))
    rw [Real.sin_neg, Real.cos_neg] at hn
    have habs_le : 2 * Real.cos δ * |a| ≤ Real.sin δ * |b| := by
      have hpos : 0 ≤ 2 * Real.cos δ * a + Real.sin δ * b :=
        (mul_nonneg_iff_of_pos_left hsin_pos).mp (by linarith)
      have hneg : 0 ≤ -(2 * Real.cos δ * a) + Real.sin δ * b :=
        (mul_nonneg_iff_of_pos_left hsin_pos).mp (by linarith)
      have h1 : 2 * Real.cos δ * |a| ≤ Real.sin δ * b := by
        rcases le_or_gt 0 a with ha0 | ha0 <;>
          [rw [abs_of_nonneg ha0]; rw [abs_of_neg ha0]] <;> linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self b) hsin_pos.le)
    have hsin_le : Real.sin δ ≤ δ :=
      (abs_le.mp Real.abs_sin_le_abs).2.trans_eq (abs_of_pos hδ_pos)
    have hδ_le_a : δ ≤ |a| / (2 * (|b| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hδ_mul : δ * (|b| + 1) ≤ |a| / 2 :=
      (mul_le_mul_of_nonneg_right hδ_le_a (by positivity)).trans_eq (by field_simp)
    linarith [abs_pos.mpr hne,
      show |a| ≤ 2 * Real.cos δ * |a| by nlinarith [abs_pos.mpr hne],
      (mul_le_mul_of_nonneg_right hsin_le (abs_nonneg b)).trans
        (mul_le_mul_of_nonneg_left (by linarith : |b| ≤ |b| + 1) hδ_pos.le)]
  have hb : 0 ≤ b := by
    let θ₀ : ℝ := min (ε / 2) (Real.pi / 2)
    have hθ₀_pos : 0 < θ₀ := by positivity
    have h0 := hineq θ₀ (by
      rw [abs_of_pos hθ₀_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
    rw [ha, mul_zero, zero_add] at h0
    exact (mul_nonneg_iff_of_pos_left (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ₀_pos
      (by linarith [Real.pi_pos, min_le_right (ε / 2) (Real.pi / 2)])))).mp h0
  exact ⟨ha, sub_nonneg.mp hb⟩

/-- **Kovač-Striko--Veselić theorem (metric-ball form)**: if
`U ∈ stiefelMatrixSet (Fin n) (Fin r)` (`r ≤ n`) minimizes `X ↦ (Xᵀ * H * X).trace` on a
Frobenius-norm ball around `U` in `stiefelMatrixSet (Fin n) (Fin r)`, then `U` attains the
Ky Fan minimum trace. -/
theorem IsHermitian.eq_sum_smallestEigenvalue_of_exists_pos_norm_sub_le {n r : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (hr : r ≤ n)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U ∈ stiefelMatrixSet (Fin n) (Fin r))
    (hloc : ∃ ε > 0, ∀ V ∈ stiefelMatrixSet (Fin n) (Fin r),
      ‖V - U‖ < ε → (Uᵀ * H * U).trace ≤ (Vᵀ * H * V).trace) :
    (Uᵀ * H * U).trace =
      ∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp [Matrix.trace]
  · have hU_orth : U.IsOrthonormalCols := mem_stiefelMatrixSet_iff.mp hU
    let W := colSubmodule U
    have h_orth (x) (hxW : x ∈ W) (hx1 : ‖x‖ = 1) (y) (hyW : y ∈ Wᗮ) (hy1 : ‖y‖ = 1) :=
      orth_rayleigh_of_local_bound hH hr0 hU hloc hxW hx1 hyW hy1
    have hT := isSymmetric_toEuclideanLin_iff.mpr hH
    have hinv : ∀ v ∈ W, H.toEuclideanLin v ∈ W := fun v hv ↦ by
      rw [← Submodule.orthogonal_orthogonal W, Submodule.mem_orthogonal]; intro z hz
      by_cases hv0 : v = 0; · simp [hv0]
      by_cases hz0 : z = 0; · simp [hz0]
      have h0 := (h_orth _ (W.smul_mem _ hv) (norm_smul_inv_norm hv0)
        _ (Wᗮ.smul_mem _ hz) (norm_smul_inv_norm hz0)).1
      rw [real_inner_comm, hT v z]
      simp only [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial] at h0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.mpr hz0)))).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.mpr hv0))
    have hinv_perp := orthogonal_invariant_of_invariant hH hinv
    let T₁ := H.toEuclideanLin.restrict hinv; let T₂ := H.toEuclideanLin.restrict hinv_perp
    have hT₁ := hT.restrict_invariant hinv; have hT₂ := hT.restrict_invariant hinv_perp
    have hfin_W : Module.finrank ℝ W = r := finrank_colSubmodule_eq hU_orth
    let m : ℕ := Module.finrank ℝ Wᗮ
    have hfin_sum : m + r = n := by
      have hadd := W.finrank_add_finrank_orthogonal
      rw [hfin_W, finrank_euclideanSpace_fin] at hadd; omega
    let b₁ := hT₁.eigenvectorBasis hfin_W; let b₂ := hT₂.eigenvectorBasis (rfl : m = m)
    let μ₁ := hT₁.eigenvalues hfin_W; let μ₂ := hT₂.eigenvalues (rfl : m = m)
    have hμ_le (k : Fin m) (i : Fin r) : μ₁ i ≤ μ₂ k := by
      let x : EuclideanSpace ℝ (Fin n) := b₁ i; let y : EuclideanSpace ℝ (Fin n) := b₂ k
      have hx1 : ‖x‖ = 1 := b₁.norm_eq_one i; have hy1 : ‖y‖ = 1 := b₂.norm_eq_one k
      have hray := (h_orth x (b₁ i).2 hx1 y (b₂ k).2 hy1).2
      rw [show H.toEuclideanLin x = μ₁ i • x from
          congrArg Subtype.val (hT₁.apply_eigenvectorBasis hfin_W i),
        show H.toEuclideanLin y = μ₂ k • y from
          congrArg Subtype.val (hT₂.apply_eigenvectorBasis rfl k),
        inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hx1, hy1, one_pow, mul_one, mul_one] at hray
      exact hray
    let w : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
      if hj : (j : ℕ) < m then (b₂ ⟨j.1, hj⟩ : EuclideanSpace ℝ (Fin n))
      else (b₁ ⟨j.1 - m, by omega⟩ : EuclideanSpace ℝ (Fin n))
    let μ : Fin n → ℝ := fun j ↦
      if hj : (j : ℕ) < m then μ₂ ⟨j.1, hj⟩ else μ₁ ⟨j.1 - m, by omega⟩
    have hw_orth : Orthonormal ℝ w := by
      rw [orthonormal_iff_ite]; intro j₁ j₂
      by_cases h1 : (j₁ : ℕ) < m <;> by_cases h2 : (j₂ : ℕ) < m <;>
        simp only [w, h1, h2, ↓reduceDIte]
      · have h := orthonormal_iff_ite.mp b₂.orthonormal ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩
        rw [Submodule.coe_inner] at h; convert h using 2; simp only [Fin.ext_iff]
      · rw [ite_eq_right_iff.mpr (by rintro rfl; exact absurd h1 h2), real_inner_comm]
        exact (Submodule.mem_orthogonal W _).mp (b₂ ⟨j₁.1, h1⟩).2 _ (b₁ ⟨j₂.1 - m, by omega⟩).2
      · rw [ite_eq_right_iff.mpr (by rintro rfl; exact absurd h2 h1)]
        exact (Submodule.mem_orthogonal W _).mp (b₂ ⟨j₂.1, h2⟩).2 _ (b₁ ⟨j₁.1 - m, by omega⟩).2
      · have h := orthonormal_iff_ite.mp b₁.orthonormal ⟨j₁.1 - m, by omega⟩ ⟨j₂.1 - m, by omega⟩
        rw [Submodule.coe_inner] at h; convert h using 2; simp only [Fin.ext_iff]; omega
    let wb : OrthonormalBasis (Fin (Fintype.card (Fin n))) ℝ (EuclideanSpace ℝ (Fin n)) :=
      (OrthonormalBasis.mk hw_orth (Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hw_orth.linearIndependent, Fintype.card_fin,
          finrank_euclideanSpace_fin])).ge).reindex (finCongr (Fintype.card_fin n)).symm
    let μ' : Fin (Fintype.card (Fin n)) → ℝ := fun k ↦ μ (Fin.cast (Fintype.card_fin n) k)
    have hμ'_anti : Antitone μ' := fun a b (hab : a.1 ≤ b.1) ↦ by
      by_cases ha : (a : ℕ) < m <;> by_cases hb : (b : ℕ) < m <;>
        simp only [μ', μ, Fin.val_cast, ha, hb, ↓reduceDIte]
      · exact hT₂.eigenvalues_antitone rfl (Fin.mk_le_mk.mpr hab)
      · have hb_lt : b.1 < n := b.2.trans_eq (Fintype.card_fin n)
        exact hμ_le ⟨a.1, ha⟩ ⟨b.1 - m, by omega⟩
      · exact absurd (lt_of_le_of_lt hab hb) ha
      · exact hT₁.eigenvalues_antitone hfin_W (Fin.mk_le_mk.mpr (by omega))
    have hwb_eig : ∀ k, H.toEuclideanLin (wb k) = μ' k • wb k := fun k ↦ by
      let j : Fin n := Fin.cast (Fintype.card_fin n) k
      rw [show wb k = w j by
        simp [wb, OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk, j]]
      by_cases hj : (j : ℕ) < m <;> simp only [w, μ', μ, j, hj, ↓reduceDIte]
      · exact congrArg Subtype.val (hT₂.apply_eigenvectorBasis rfl ⟨j.1, hj⟩)
      · exact congrArg Subtype.val (hT₁.apply_eigenvectorBasis hfin_W ⟨j.1 - m, by omega⟩)
    have heig_eq := hT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace wb hμ'_anti hwb_eig
    have hrhs_sum : (∑ j : Fin r,
        smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩) = ∑ i : Fin r, μ₁ i := by
      have hterm (j : Fin r) :
          smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩ = μ₁ ⟨r - 1 - j.1, by omega⟩ := by
        rw [smallestEigenvalue_def]; change hT.eigenvalues finrank_euclideanSpace _ = _
        have hnotlt : ¬ (n - 1 - j.1 : ℕ) < m := by omega
        rw [congrFun heig_eq ((⟨n - 1 - j.1, by omega⟩ : Fin n).cast (Fintype.card_fin n).symm)]
        simp only [μ', μ, Fin.val_cast, hnotlt, ↓reduceDIte]; congr 1; ext; simp; omega
      simp_rw [hterm]
      exact (Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by
        congr 1; ext; simp [Fin.val_rev]; omega).symm
    have hlhs_sum : (Uᵀ * H * U).trace = ∑ i : Fin r, μ₁ i := by
      let u : Fin r → W := fun j ↦ ⟨WithLp.toLp 2 (U.col j), col_mem_colSubmodule U j⟩
      have hu_orth : Orthonormal ℝ u := by
        simpa [orthonormal_iff_ite, Submodule.coe_inner] using
          orthonormal_iff_ite.mp (orthonormal_cols_fin hU_orth)
      let ub : OrthonormalBasis (Fin r) ℝ W := OrthonormalBasis.mk hu_orth
        (Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hu_orth.linearIndependent, Fintype.card_fin, hfin_W])).ge
      have hcol_term (j : Fin r) :
          ⟪WithLp.toLp 2 (fun i ↦ U i j), H.toEuclideanLin (WithLp.toLp 2 (fun i ↦ U i j))⟫_ℝ =
            ∑ i : Fin r, μ₁ i * ⟪u j, b₁ i⟫_ℝ ^ 2 := by
        have h2 := hT₁.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hfin_W (u j)
        rw [RCLike.re_to_real] at h2
        rw [show ⟪WithLp.toLp 2 (fun i ↦ U i j),
            H.toEuclideanLin (WithLp.toLp 2 (fun i ↦ U i j))⟫_ℝ = ⟪T₁ (u j), u j⟫_ℝ from
          real_inner_comm _ _, h2]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [b₁.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]
      rw [trace_transpose_mul_eq_sum_inner]; simp_rw [hcol_term]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs := ub.sum_sq_norm_inner_right (b₁ i); rw [b₁.norm_eq_one i, one_pow] at hs
      rw [← Finset.mul_sum, show ∑ j : Fin r, ⟪u j, b₁ i⟫_ℝ ^ 2 = 1 by
        simpa [ub, Real.norm_eq_abs, sq_abs] using hs, mul_one]
    exact hlhs_sum.trans hrhs_sum.symm

/-- **Kovač-Striko--Veselić theorem (trace equality at local minima)**: any local minimizer
`U ∈ stiefelMatrixSet (Fin n) (Fin r)` (`r ≤ n`) attains the Ky Fan minimum trace. -/
theorem IsHermitian.trace_transpose_mul_eq_sum_smallestEigenvalue_of_isLocalMinOn {n r : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (hr : r ≤ n)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U ∈ stiefelMatrixSet (Fin n) (Fin r))
    (hloc : IsLocalMinOn (fun X : Matrix (Fin n) (Fin r) ℝ ↦ (Xᵀ * H * X).trace)
      (stiefelMatrixSet (Fin n) (Fin r)) U) :
    (Uᵀ * H * U).trace =
      ∑ j : Fin r, smallestEigenvalue H hH ⟨j.1, lt_of_lt_of_le j.2 hr⟩ := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  exact hH.eq_sum_smallestEigenvalue_of_exists_pos_norm_sub_le hr hU
    ⟨ε, hε, fun V hV hdist ↦ hball (by rwa [dist_eq_norm]) hV⟩

/-- **Kovač-Striko--Veselić local-to-global theorem**: every local minimizer
`U ∈ stiefelMatrixSet (Fin n) (Fin r)` (`r ≤ n`) of `X ↦ (Xᵀ * H * X).trace` is global. -/
theorem IsHermitian.isGlobalMinOn_of_isLocalMinOn_trace_transpose_mul {n r : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (hr : r ≤ n)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U ∈ stiefelMatrixSet (Fin n) (Fin r))
    (hloc : IsLocalMinOn (fun X : Matrix (Fin n) (Fin r) ℝ ↦ (Xᵀ * H * X).trace)
      (stiefelMatrixSet (Fin n) (Fin r)) U) :
    ∀ V ∈ stiefelMatrixSet (Fin n) (Fin r), (Uᵀ * H * U).trace ≤ (Vᵀ * H * V).trace := by
  intro V hV
  rw [hH.trace_transpose_mul_eq_sum_smallestEigenvalue_of_isLocalMinOn hr hU hloc]
  exact sum_smallestEigenvalue_le_trace_transpose_mul hH (mem_stiefelMatrixSet_iff.mp hV) hr

end KovacStrikoVeselic

/-! ### 4. Low-dimensional attainment and stationary non-minimum witnesses -/

section Witnesses

private lemma eigenvalues₀_diagonal_antitone {r : ℕ} {d : Fin r → ℝ} (hd : Antitone d)
    (i : Fin r) :
    (isHermitian_diagonal d).eigenvalues₀ (i.cast (Fintype.card_fin r).symm) = d i := by
  let D := diagonal d; have hD := isHermitian_diagonal d
  let w := (EuclideanSpace.basisFun (Fin r) ℝ).reindex (finCongr (Fintype.card_fin r)).symm
  let μ : Fin (Fintype.card (Fin r)) → ℝ := fun a ↦ d (Fin.cast (Fintype.card_fin r) a)
  have hw : ∀ a, D.toEuclideanLin (w a) = μ a • w a := fun a ↦ by
    rw [show w a = EuclideanSpace.single (Fin.cast (Fintype.card_fin r) a) (1 : ℝ) by
      simp [w, EuclideanSpace.basisFun_apply], EuclideanSpace.single]
    ext b; simp [D, toLpLin_apply, μ]
  change (isSymmetric_toEuclideanLin_iff.mpr hD).eigenvalues finrank_euclideanSpace
    (i.cast (Fintype.card_fin r).symm) = d i
  rw [LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis (isSymmetric_toEuclideanLin_iff.mpr hD)
    finrank_euclideanSpace w (fun a b hab ↦ hd (Fin.le_def.mpr hab)) hw]; simp

private lemma finThree_diag_smallestEigenvalue_zero :
    smallestEigenvalue (diagonal ![(5 : ℝ), 2, -1]) (isHermitian_diagonal _) 0 = -1 := by
  have hd : Antitone ![(5 : ℝ), 2, -1] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  rw [smallestEigenvalue_def]; exact eigenvalues₀_diagonal_antitone hd (2 : Fin 3)

private lemma finThree_diag_unit_col (k : Fin 3) (U : Matrix (Fin 3) (Fin 1) ℝ)
    (hU : ∀ i, U i 0 = if i = k then 1 else 0) :
    let H : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(5 : ℝ), 2, -1]
    U ∈ stiefelMatrixSet (Fin 3) (Fin 1) ∧ H * U = U * (Uᵀ * H * U) ∧
      (Uᵀ * H * U).trace = ![(5 : ℝ), 2, -1] k := by
  have hU_eq : U = Matrix.of fun i _ ↦ if i = k then 1 else 0 :=
    Matrix.ext fun i j ↦ by fin_cases j; exact hU i
  subst hU_eq
  fin_cases k <;> refine ⟨?_, ?_, ?_⟩ <;> first
    | (rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b;
        simp [Matrix.mul_apply])
    | (ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply])
    | simp [Matrix.trace, Matrix.mul_apply]

/-- Concrete `Fin 3`, `r = 1` attainment witness: for `H = diagonal ![5, 2, -1]`,
`U₀ = [0, 0, 1]ᵀ` is stationary in `stiefelMatrixSet (Fin 3) (Fin 1)` and attains the global
minimum trace `-1`. -/
theorem stiefelTraceMin_finThree_attainment_witness :
    let H : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(5 : ℝ), 2, -1]
    let U₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(0 : ℝ)], ![0], ![1]]
    ∃ hH : H.IsHermitian, U₀ ∈ stiefelMatrixSet (Fin 3) (Fin 1) ∧ (U₀ᵀ * H * U₀).trace = -1 ∧
      smallestEigenvalue H hH 0 = -1 ∧ H * U₀ = U₀ * (U₀ᵀ * H * U₀) ∧
      ∀ V ∈ stiefelMatrixSet (Fin 3) (Fin 1), (U₀ᵀ * H * U₀).trace ≤ (Vᵀ * H * V).trace := by
  intro H U₀
  obtain ⟨hU₀, hstat, htr⟩ := finThree_diag_unit_col 2 U₀ (fun i ↦ by fin_cases i <;> rfl)
  have htr' : (U₀ᵀ * H * U₀).trace = -1 := htr.trans (by simp)
  have hH : H.IsHermitian := isHermitian_diagonal _
  have hbot : smallestEigenvalue H hH 0 = -1 := finThree_diag_smallestEigenvalue_zero
  refine ⟨hH, hU₀, htr', hbot, hstat, fun V hV ↦ ?_⟩
  have hle := sum_smallestEigenvalue_le_trace_transpose_mul hH
    (mem_stiefelMatrixSet_iff.mp hV) (by omega : 1 ≤ 3)
  rw [Fin.sum_univ_one] at hle; rw [htr']
  exact le_trans (le_of_eq hbot.symm) hle

/-- Concrete `Fin 3`, `r = 1` non-minimizing stationary frame witness: for
`H = diagonal ![5, 2, -1]`, `U₁ = [0, 1, 0]ᵀ` is stationary with trace `2 > -1`, yet is not a
local minimizer on `stiefelMatrixSet (Fin 3) (Fin 1)`. -/
theorem stiefelTraceMin_finThree_stationary_nonmin_witness :
    let H : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(5 : ℝ), 2, -1]
    let U₁ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(0 : ℝ)], ![1], ![0]]
    ∃ hH : H.IsHermitian, U₁ ∈ stiefelMatrixSet (Fin 3) (Fin 1) ∧
      H * U₁ = U₁ * (U₁ᵀ * H * U₁) ∧ (U₁ᵀ * H * U₁).trace = 2 ∧
      smallestEigenvalue H hH 0 = -1 ∧
      ¬ IsLocalMinOn (fun X : Matrix (Fin 3) (Fin 1) ℝ ↦ (Xᵀ * H * X).trace)
        (stiefelMatrixSet (Fin 3) (Fin 1)) U₁ := by
  intro H U₁
  obtain ⟨hU₁, hstat, htr⟩ := finThree_diag_unit_col 1 U₁ (fun i ↦ by fin_cases i <;> rfl)
  have htr' : (U₁ᵀ * H * U₁).trace = 2 := htr.trans (by simp)
  have hH : H.IsHermitian := isHermitian_diagonal _
  have hbot : smallestEigenvalue H hH 0 = -1 := finThree_diag_smallestEigenvalue_zero
  refine ⟨hH, hU₁, hstat, htr', hbot, fun hloc ↦ ?_⟩
  have heq := hH.trace_transpose_mul_eq_sum_smallestEigenvalue_of_isLocalMinOn
    (by omega : 1 ≤ 3) hU₁ hloc
  rw [Fin.sum_univ_one, htr'] at heq
  exact absurd (heq.trans hbot) (by norm_num)

end Witnesses

end Matrix
