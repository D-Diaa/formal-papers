/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.RectangularPolar

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Semi-Orthogonal Procrustes, SVD Polar Alignment, and Polar Perturbation Bounds

Building on `PaperLib.Analysis.Matrix.RectangularPolar`, this module develops:

1. **Semi-orthogonal Procrustes trace maximization, Frobenius optimality, and uniqueness**:
   global optimality of `Matrix.rectPolar M` over the Stiefel manifold `{W | Wᵀ * W = 1}`
   (`Matrix.isGreatest_trace_transpose_mul_semiOrthogonal`,
   `Matrix.isLeast_frobenius_sub_sq_semiOrthogonal`,
   `Matrix.isLeast_frobenius_sub_semiOrthogonal`), and positive-definite uniqueness among spectral
   contractions (`Matrix.eq_rectPolar_of_trace_transpose_mul_eq_nuclearNorm`,
   `Matrix.eq_rectPolar_of_frobenius_sub_sq_eq`).
2. **SVD polar alignment (`Matrix.svdPolarAlign`)**:
   `Matrix.svdPolarAlign X Y = rectPolar (Yᵀ * X)`, unconditional orthogonality, membership in
   `Matrix.traceMaximizerSet (Xᵀ * Y)`, orthogonal Procrustes optimality
   (`Matrix.frobenius_sub_mul_svdPolarAlign_le`), exact recovery, and invertible SVD uniqueness.
3. **Orthogonal positive-semidefinite perturbation and polar-factor stability**:
   distance-to-identity bound
   `Matrix.l2_opNorm_sub_one_le_sqrt_two_mul_of_orthogonal_add_posSemidef`
   (`‖O - 1‖ ≤ √2 * ε` when `Oᵀ * O = 1`, `‖F‖ ≤ ε ≤ 1 / 2`, and `(O + F).PosSemidef`),
   R.-C. Li's sharp Frobenius perturbation bound (`Matrix.frobenius_norm_sub_le_of_polar_bounds`,
   `Matrix.frobenius_norm_rectPolar_sub_le_of_bounds`,
   `Matrix.frobenius_norm_svdPolarAlign_sub_le`), Sylvester operator-norm `rectPolar` stability
   (`Matrix.l2_opNorm_rectPolar_sub_le_of_bounds`), and explicit `Fin 3 × Fin 2` and `Fin 2`
   witnesses.

## Main declarations

* `Matrix.isGreatest_trace_transpose_mul_semiOrthogonal`,
  `Matrix.frobenius_sub_rectPolar_sq`,
  `Matrix.isLeast_frobenius_sub_sq_semiOrthogonal`,
  `Matrix.isLeast_frobenius_sub_semiOrthogonal`,
  `Matrix.eq_rectPolar_of_trace_transpose_mul_eq_nuclearNorm`,
  `Matrix.eq_rectPolar_of_frobenius_sub_sq_eq`.
* `Matrix.svdPolarAlign`, `Matrix.transpose_svdPolarAlign_mul_self`,
  `Matrix.svdPolarAlign_mul_transpose_self`, `Matrix.svdPolarAlign_mem_traceMaximizerSet`,
  `Matrix.frobenius_sub_mul_svdPolarAlign_sq`, `Matrix.frobenius_sub_mul_svdPolarAlign_le`,
  `Matrix.svdPolarAlign_eq_mul_transpose_of_svd`, `Matrix.svdPolarAlign_eq_self_of_eq_mul`,
  `Matrix.svdPolarAlign_eq_transpose_rectPolar_of_det_ne_zero`.
* `Matrix.l2_opNorm_sub_one_le_sqrt_two_mul_of_orthogonal_add_posSemidef`.
* `Matrix.frobenius_norm_sub_le_of_polar_bounds`,
  `Matrix.frobenius_norm_rectPolar_sub_le_of_bounds`,
  `Matrix.frobenius_norm_rectPolar_sub_le_minEigenvalue`,
  `Matrix.frobenius_norm_svdPolarAlign_sub_le`,
  `Matrix.l2_opNorm_cfcSqrt_transpose_mul_self_sub_le`,
  `Matrix.l2_opNorm_rectPolar_sub_le_of_bounds`.
* `Matrix.svdPolarAlign_finThreeTwo_witness`,
  `Matrix.orthogonal_add_posSemidef_finTwo_witness`,
  `Matrix.rectPolar_sharpness_and_singular_nonuniqueness_finTwo`.
-/

public section

noncomputable section

open scoped InnerProductSpace MatrixOrder

namespace Matrix

section LocalHelpers

private lemma isHermitian_transpose_mul_self {m n : Type*} [Fintype m] (M : Matrix m n ℝ) :
    (Mᵀ * M).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self M

private lemma dotProduct_self_pos {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  have hx' : WithLp.toLp 2 x ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  simpa only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, dotProduct] using sq_pos_of_pos (norm_pos_iff.mpr hx')

private lemma posDef_transpose_mul_self_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) : (Mᵀ * M).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_transpose_mul_self M, fun x hx ↦ ?_⟩
  have hMx : M *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    have h1 : (M⁻¹ * M) *ᵥ x = 0 := by rw [← mulVec_mulVec, h0, mulVec_zero]
    simpa [nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)] using h1
  simpa only [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] using
    dotProduct_self_pos hMx

private lemma spectral_orth_diag {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ}
    (hA : A.IsHermitian) :
    ∃ (U : Matrix k k ℝ) (d : k → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal d * Uᵀ ∧
      (∀ {a : ℝ}, a • (1 : Matrix k k ℝ) ≤ A → ∀ i, a ≤ d i) ∧
      (A.PosDef → ∀ i, 0 < d i) := by
  let U : Matrix k k ℝ := hA.eigenvectorUnitary
  let d : k → ℝ := hA.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  refine ⟨U, d, hUtU, mul_eq_one_comm.mp hUtU, ?_, fun ha i ↦ ?_, fun hpd i ↦ hpd.eigenvalues_pos i⟩
  · simpa only [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.mul_assoc] using hA.spectral_theorem
  · exact (hA.smul_one_le_iff_le_spectrum _).mp ha (d i)
      (by rw [hA.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩)

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

end LocalHelpers

/-! ### 1. Semi-Orthogonal Procrustes and SVD Polar Alignment (`Matrix.svdPolarAlign`) -/

section SemiOrthogonalAndAlignment

variable {d k : Type*} [Fintype d] [Fintype k]

section SemiOrthogonalProcrustes

variable [DecidableEq k]

open scoped Matrix.Norms.Frobenius

/-- **Quadratic expansion for semi-orthogonal Procrustes**. -/
theorem frobenius_sub_sq_eq_of_transpose_mul_self_eq_one (M : Matrix d k ℝ)
    {W : Matrix d k ℝ} (hW : Wᵀ * W = 1) :
    ‖M - W‖ ^ 2 = ‖M‖ ^ 2 + (Fintype.card k : ℝ) - 2 * (Mᵀ * W).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, frobenius_norm_sq_eq_trace_transpose_mul_self]
  have hexp : (M - W)ᵀ * (M - W) = Mᵀ * M - Mᵀ * W - Wᵀ * M + Wᵀ * W := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
  have hcross : (Wᵀ * M).trace = (Mᵀ * W).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose]
  have htr1 : (1 : Matrix k k ℝ).trace = (Fintype.card k : ℝ) := by simp [trace]
  rw [hexp, trace_add, trace_sub, trace_sub, hW, htr1, hcross]; ring

private lemma l2_opNorm_le_one_of_transpose_mul_self_eq_one {W : Matrix d k ℝ} (hW : Wᵀ * W = 1) :
    @Norm.norm (Matrix d k ℝ) instL2OpNormedAddCommGroup.toNorm W ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
    conjTranspose_eq_transpose_of_trivial, hW, sub_self]
  exact PosSemidef.zero

private lemma trace_transpose_mul_le_nuclearNorm_of_orth (M : Matrix d k ℝ) {W : Matrix d k ℝ}
    (hW : Wᵀ * W = 1) : (Mᵀ * W).trace ≤ nuclearNorm M := by
  rw [show (Mᵀ * W).trace = (Wᵀ * M).trace by
    rw [← trace_transpose, transpose_mul, transpose_transpose]]
  exact (le_abs_self _).trans <| (abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm W M).trans
    (mul_le_of_le_one_left (nuclearNorm_nonneg M)
      (l2_opNorm_le_one_of_transpose_mul_self_eq_one hW))

/-- **Semi-orthogonal trace maximization** over `{W : Matrix d k ℝ | Wᵀ * W = 1}`. -/
theorem isGreatest_trace_transpose_mul_semiOrthogonal (hkd : Fintype.card k ≤ Fintype.card d)
    (M : Matrix d k ℝ) :
    IsGreatest ((fun W : Matrix d k ℝ ↦ (Mᵀ * W).trace) '' {W | Wᵀ * W = 1})
      (nuclearNorm M) := by
  refine ⟨⟨rectPolar M, transpose_rectPolar_mul_self_of_card_le hkd M,
    trace_transpose_mul_rectPolar M⟩, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  exact trace_transpose_mul_le_nuclearNorm_of_orth M hW

/-- **Semi-orthogonal Procrustes lower bound**. -/
theorem frobenius_sub_sq_ge_of_transpose_mul_self_eq_one (M : Matrix d k ℝ)
    {W : Matrix d k ℝ} (hW : Wᵀ * W = 1) :
    ‖M‖ ^ 2 + (Fintype.card k : ℝ) - 2 * nuclearNorm M ≤ ‖M - W‖ ^ 2 := by
  rw [frobenius_sub_sq_eq_of_transpose_mul_self_eq_one M hW]
  linarith [trace_transpose_mul_le_nuclearNorm_of_orth M hW]

/-- Exact squared Frobenius distance from `M` to `rectPolar M` when `card k ≤ card d`. -/
theorem frobenius_sub_rectPolar_sq (hkd : Fintype.card k ≤ Fintype.card d) (M : Matrix d k ℝ) :
    ‖M - rectPolar M‖ ^ 2 = ‖M‖ ^ 2 + (Fintype.card k : ℝ) - 2 * nuclearNorm M := by
  rw [frobenius_sub_sq_eq_of_transpose_mul_self_eq_one M
      (transpose_rectPolar_mul_self_of_card_le hkd M), trace_transpose_mul_rectPolar]

/-- **Semi-orthogonal Procrustes Theorem (squared form)**. -/
theorem isLeast_frobenius_sub_sq_semiOrthogonal (hkd : Fintype.card k ≤ Fintype.card d)
    (M : Matrix d k ℝ) :
    IsLeast ((fun W : Matrix d k ℝ ↦ ‖M - W‖ ^ 2) '' {W | Wᵀ * W = 1})
      (‖M‖ ^ 2 + (Fintype.card k : ℝ) - 2 * nuclearNorm M) := by
  refine ⟨⟨rectPolar M, transpose_rectPolar_mul_self_of_card_le hkd M,
    frobenius_sub_rectPolar_sq hkd M⟩, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  exact frobenius_sub_sq_ge_of_transpose_mul_self_eq_one M hW

/-- **Semi-orthogonal Procrustes Theorem (distance form)**. -/
theorem isLeast_frobenius_sub_semiOrthogonal (hkd : Fintype.card k ≤ Fintype.card d)
    (M : Matrix d k ℝ) :
    IsLeast ((fun W : Matrix d k ℝ ↦ ‖M - W‖) '' {W | Wᵀ * W = 1})
      (Real.sqrt (‖M‖ ^ 2 + (Fintype.card k : ℝ) - 2 * nuclearNorm M)) := by
  refine ⟨⟨rectPolar M, transpose_rectPolar_mul_self_of_card_le hkd M, ?_⟩, ?_⟩
  · rw [← frobenius_sub_rectPolar_sq hkd M, Real.sqrt_sq (norm_nonneg _)]
  · rintro _ ⟨W, hW, rfl⟩
    exact Real.sqrt_le_iff.mpr
      ⟨norm_nonneg _, frobenius_sub_sq_ge_of_transpose_mul_self_eq_one M hW⟩

end SemiOrthogonalProcrustes

section SemiOrthogonalUniqueness

open scoped Matrix.Norms.L2Operator

private lemma transpose_l2_opNorm_le_one_of_orth [DecidableEq k]
    {V : Matrix k k ℝ} (hV : Vᵀ * V = 1) : ‖V‖ ≤ 1 ∧ ‖Vᵀ‖ ≤ 1 := by
  have h1 : ‖V‖ ≤ 1 := by
    rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
      conjTranspose_eq_transpose_of_trivial, hV, sub_self]
    exact PosSemidef.zero
  exact ⟨h1, by rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]⟩

/-- **Uniqueness of semi-orthogonal Procrustes / trace maximizer** when `(Mᵀ * M).PosDef`. -/
theorem eq_rectPolar_of_trace_transpose_mul_eq_nuclearNorm [DecidableEq k] {M W : Matrix d k ℝ}
    (hM : (Mᵀ * M).PosDef) (hW_norm : ‖W‖ ≤ 1) (hW_tr : (Mᵀ * W).trace = nuclearNorm M) :
    W = rectPolar M := by
  classical
  set H : Matrix k k ℝ := CFC.sqrt (Mᵀ * M)
  have hH_pd : H.PosDef := posDef_cfcSqrt_transpose_mul_self hM
  let U₁ : Matrix d k ℝ := rectPolar M
  have hU₁ : U₁ᵀ * U₁ = 1 := transpose_rectPolar_mul_self_of_posDef hM
  have hH_symm : Hᵀ = H := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hH_pd.isHermitian.eq
  obtain ⟨V, σ, hVtV, hVVt, hH_spec, _, hσ_pos_fn⟩ := spectral_orth_diag hH_pd.isHermitian
  have hσ_pos := hσ_pos_fn hH_pd
  let P := Vᵀ * (U₁ᵀ * W) * V
  obtain ⟨hV_norm, hVt_norm⟩ := transpose_l2_opNorm_le_one_of_orth hVtV
  have hU₁t_norm : ‖U₁ᵀ‖ ≤ 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    exact l2_opNorm_rectPolar_le_one M
  have hP_norm : ‖P‖ ≤ 1 := (l2_opNorm_mul _ _).trans <| by
    have h1 := (l2_opNorm_mul Vᵀ (U₁ᵀ * W)).trans
      (mul_le_mul_of_nonneg_left (l2_opNorm_mul _ _) (norm_nonneg _))
    calc ‖Vᵀ * (U₁ᵀ * W)‖ * ‖V‖ ≤ (‖Vᵀ‖ * (‖U₁ᵀ‖ * ‖W‖)) * ‖V‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ 1 * (1 * 1) * 1 := by gcongr
      _ = 1 := by norm_num
  have htr_P : (Mᵀ * W).trace = ∑ i : k, σ i * P i i := by
    have hMU : U₁ * H = M := rectPolar_mul_cfcSqrt M
    calc (Mᵀ * W).trace = ((U₁ * H)ᵀ * W).trace := by rw [hMU]
      _ = (V * (diagonal σ * (Vᵀ * (U₁ᵀ * W)))).trace := by
          rw [transpose_mul, hH_symm, hH_spec]; simp only [Matrix.mul_assoc]
      _ = (diagonal σ * P).trace := by
          rw [trace_mul_comm V (diagonal σ * (Vᵀ * (U₁ᵀ * W)))]
          simp only [P, Matrix.mul_assoc]
      _ = ∑ i : k, σ i * P i i := by simp only [trace, diag_apply, diagonal_mul]
  have hsum_σ : nuclearNorm M = ∑ i : k, σ i := by
    rw [nuclearNorm_eq_trace_sqrt_transpose_mul_self, show CFC.sqrt (Mᵀ * M) = H from rfl,
      hH_spec, trace_mul_cycle, hVtV, Matrix.one_mul, trace_diagonal]
  have hP_diag (i : k) : P i i = 1 := by
    have hdiff : ∑ i : k, σ i * (1 - P i i) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [← hsum_σ, ← htr_P, hW_tr, sub_self]
    have hle : ∀ j, P j j ≤ 1 := fun j ↦ (le_abs_self _).trans <|
      (Real.norm_eq_abs _).symm.trans_le <| (norm_apply_le_l2_opNorm P j j).trans hP_norm
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hσ_pos j).le (sub_nonneg.mpr (hle j))).mp hdiff i (Finset.mem_univ i))
      with h0 | h0
    · exact absurd h0 (hσ_pos i).ne'
    · linarith
  have hP_one : P = 1 := by
    ext i j; rw [Matrix.one_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp [hP_diag]
    · simp only [hij, ↓reduceIte]
      have hcol : ∑ r : k, P r j ^ 2 ≤ 1 := by
        let ev := (P.toEuclideanLin) (EuclideanSpace.single j (1 : ℝ))
        have hv : ‖ev‖ ≤ 1 := by
          simpa [ev, toLpLin_apply] using
            (P.l2_opNorm_mulVec (EuclideanSpace.single j (1 : ℝ))).trans
              (mul_le_of_le_one_left (norm_nonneg _) hP_norm)
        have hv2 : ‖ev‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ev]
        rw [EuclideanSpace.norm_sq_eq] at hv2
        simpa [ev, toLpLin_apply, Matrix.mulVec_single, Real.norm_eq_abs, sq_abs] using hv2
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg (s := ({j, i} : Finset k))
        (Finset.subset_univ _) fun r _ _ ↦ sq_nonneg (P r j)
      rw [Finset.sum_pair hij.symm, hP_diag j, one_pow] at hpair
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hU₁tW : U₁ᵀ * W = 1 := by
    calc U₁ᵀ * W = (V * Vᵀ) * (U₁ᵀ * W) * (V * Vᵀ) := by
          rw [hVVt, Matrix.one_mul, Matrix.mul_one]
      _ = V * P * Vᵀ := by simp only [P, Matrix.mul_assoc]
      _ = 1 := by rw [hP_one, Matrix.mul_one, hVVt]
  have htr1 : (1 : Matrix k k ℝ).trace = (Fintype.card k : ℝ) := by simp [trace]
  open scoped Matrix.Norms.Frobenius in
  have hW_frob : @Norm.norm (Matrix d k ℝ) frobeniusSeminormedAddCommGroup.toNorm W ^ 2 ≤
      (Fintype.card k : ℝ) := by
    have hpsd : (1 - Wᵀ * W).PosSemidef := by
      rwa [← conjTranspose_eq_transpose_of_trivial,
        posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
    have htr_nn := hpsd.trace_nonneg
    rw [trace_sub, htr1] at htr_nn
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]; linarith
  open scoped Matrix.Norms.Frobenius in
  have hsub_sq :
      @Norm.norm (Matrix d k ℝ) frobeniusSeminormedAddCommGroup.toNorm (W - U₁) ^ 2 ≤ 0 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, show (W - U₁)ᵀ * (W - U₁) =
        Wᵀ * W - Wᵀ * U₁ - U₁ᵀ * W + U₁ᵀ * U₁ by
      rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel,
      trace_add, trace_sub, trace_sub, show (Wᵀ * U₁).trace = (U₁ᵀ * W).trace by
        rw [← trace_transpose, transpose_mul, transpose_transpose],
      hU₁tW, hU₁, htr1, ← frobenius_norm_sq_eq_trace_transpose_mul_self]
    linarith
  open scoped Matrix.Norms.Frobenius in
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsub_sq (sq_nonneg _))))

open scoped Matrix.Norms.Frobenius in
/-- Uniqueness of semi-orthogonal Procrustes minimizer when `(Mᵀ * M).PosDef`. -/
theorem eq_rectPolar_of_frobenius_sub_sq_eq [DecidableEq k] {M W : Matrix d k ℝ}
    (hM : (Mᵀ * M).PosDef) (hW : Wᵀ * W = 1)
    (hmin : ‖M - W‖ ^ 2 = ‖M‖ ^ 2 + (Fintype.card k : ℝ) - 2 * nuclearNorm M) :
    W = rectPolar M := by
  rw [frobenius_sub_sq_eq_of_transpose_mul_self_eq_one M hW] at hmin
  exact eq_rectPolar_of_trace_transpose_mul_eq_nuclearNorm hM
    (l2_opNorm_le_one_of_transpose_mul_self_eq_one hW) (by linarith)

end SemiOrthogonalUniqueness

section SVDAlignment

open scoped Matrix.Norms.Frobenius

/-- **SVD polar alignment**: `svdPolarAlign X Y = rectPolar (Yᵀ * X)`. -/
def svdPolarAlign (X Y : Matrix d k ℝ) : Matrix k k ℝ := rectPolar (Yᵀ * X)

/-- Definitional expansion of `Matrix.svdPolarAlign`. -/
theorem svdPolarAlign_def (X Y : Matrix d k ℝ) : svdPolarAlign X Y = rectPolar (Yᵀ * X) := by
  rfl

variable [DecidableEq k]

/-- `Matrix.svdPolarAlign X Y` is always an orthogonal matrix: `Qᵀ * Q = 1`. -/
theorem transpose_svdPolarAlign_mul_self (X Y : Matrix d k ℝ) :
    (svdPolarAlign X Y)ᵀ * svdPolarAlign X Y = 1 :=
  transpose_rectPolar_mul_self_of_card_le le_rfl (Yᵀ * X)

/-- `Matrix.svdPolarAlign X Y` satisfies `Q * Qᵀ = 1`. -/
theorem svdPolarAlign_mul_transpose_self (X Y : Matrix d k ℝ) :
    svdPolarAlign X Y * (svdPolarAlign X Y)ᵀ = 1 :=
  rectPolar_mul_transpose_self_of_card_le le_rfl (Yᵀ * X)

/-- `Matrix.svdPolarAlign X Y` always belongs to `traceMaximizerSet (Xᵀ * Y)`. -/
theorem svdPolarAlign_mem_traceMaximizerSet (X Y : Matrix d k ℝ) :
    svdPolarAlign X Y ∈ traceMaximizerSet (Xᵀ * Y) := by
  let Q := svdPolarAlign X Y
  let H := CFC.sqrt ((Yᵀ * X)ᵀ * (Yᵀ * X))
  have hH_symm : Hᵀ = H := by
    simpa only [H, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp
        (CFC.sqrt_nonneg ((Yᵀ * X)ᵀ * (Yᵀ * X)))).isHermitian.eq
  have hQH : Q * H = Yᵀ * X := rectPolar_mul_cfcSqrt (Yᵀ * X)
  have ht : H * Qᵀ = Xᵀ * Y := by
    simpa only [transpose_mul, transpose_transpose, hH_symm] using congrArg transpose hQH
  have hXYQ : Xᵀ * Y * Q = H := by
    calc Xᵀ * Y * Q = H * (Qᵀ * Q) := by rw [← ht, Matrix.mul_assoc]
      _ = H := by rw [transpose_svdPolarAlign_mul_self X Y, Matrix.mul_one]
  refine ⟨l2_opNorm_rectPolar_le_one (Yᵀ * X), ?_⟩
  rw [hXYQ, ← nuclearNorm_eq_trace_sqrt_transpose_mul_self (Yᵀ * X),
    show Yᵀ * X = (Xᵀ * Y)ᵀ by rw [transpose_mul, transpose_transpose], nuclearNorm_transpose]

/-- Exact Procrustes residual attained by `Matrix.svdPolarAlign X Y`. -/
theorem frobenius_sub_mul_svdPolarAlign_sq (X Y : Matrix d k ℝ) :
    ‖X - Y * svdPolarAlign X Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * nuclearNorm (Xᵀ * Y) :=
  (frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet X Y
    (transpose_svdPolarAlign_mul_self X Y)).mpr (svdPolarAlign_mem_traceMaximizerSet X Y)

/-- **Orthogonal Procrustes optimality of `Matrix.svdPolarAlign`**. -/
theorem frobenius_sub_mul_svdPolarAlign_le (X Y : Matrix d k ℝ) {Q : Matrix k k ℝ}
    (hQ : Qᵀ * Q = 1) : ‖X - Y * svdPolarAlign X Y‖ ≤ ‖X - Y * Q‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_sub_mul_svdPolarAlign_sq]
  exact frobenius_sub_mul_sq_ge X Y hQ

/-- When `Xᵀ * Y` is invertible, `svdPolarAlign X Y = V * Uᵀ` for any real SVD. -/
theorem svdPolarAlign_eq_mul_transpose_of_svd {X Y : Matrix d k ℝ} {U V : Matrix k k ℝ}
    {σ : k → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hXY : Xᵀ * Y = U * diagonal σ * Vᵀ) (hdet : (Xᵀ * Y).det ≠ 0) :
    svdPolarAlign X Y = V * Uᵀ := by
  have hsub := traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero hU hV hσ hXY hdet
  have hmem := svdPolarAlign_mem_traceMaximizerSet X Y
  rw [hsub, Set.mem_singleton_iff] at hmem; exact hmem

/-- Exact alignment recovery when `Yᵀ * Y = 1`, `Q₀ᵀ * Q₀ = 1`, and `X = Y * Q₀`. -/
theorem svdPolarAlign_eq_self_of_eq_mul {X Y : Matrix d k ℝ} {Q₀ : Matrix k k ℝ}
    (hY : Yᵀ * Y = 1) (hQ₀ : Q₀ᵀ * Q₀ = 1) (hX : X = Y * Q₀) :
    svdPolarAlign X Y = Q₀ := by
  rw [svdPolarAlign_def, hX, ← Matrix.mul_assoc, hY, Matrix.one_mul]
  exact rectPolar_eq_self_of_transpose_mul_self_eq_one hQ₀

/-- When `Xᵀ * Y` is invertible, `svdPolarAlign X Y = (rectPolar (Xᵀ * Y))ᵀ`. -/
theorem svdPolarAlign_eq_transpose_rectPolar_of_det_ne_zero {X Y : Matrix d k ℝ}
    (hdet : (Xᵀ * Y).det ≠ 0) : svdPolarAlign X Y = (rectPolar (Xᵀ * Y))ᵀ := by
  obtain ⟨U, V, σ, hU, hV, hσ, hXY⟩ := exists_real_svd (Xᵀ * Y)
  have hPd := posDef_transpose_mul_self_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hW_orth : (U * Vᵀ)ᵀ * (U * Vᵀ) = 1 := by
    calc (U * Vᵀ)ᵀ * (U * Vᵀ) = V * (Uᵀ * U) * Vᵀ := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, mul_eq_one_comm.mp hV]
  have hP_psd : (V * diagonal σ * Vᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal hσ).mul_mul_conjTranspose_same V
  have hmul : (U * Vᵀ) * (V * diagonal σ * Vᵀ) = Xᵀ * Y := by
    calc (U * Vᵀ) * (V * diagonal σ * Vᵀ) = U * (Vᵀ * V) * diagonal σ * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Xᵀ * Y := by rw [hV, Matrix.mul_one, ← hXY]
  have hrect := (eq_rectPolar_and_eq_cfcSqrt_of_mul_eq hPd hW_orth hP_psd hmul).1
  rw [svdPolarAlign_eq_mul_transpose_of_svd hU hV hσ hXY hdet, ← hrect, transpose_mul,
    transpose_transpose]

end SVDAlignment

end SemiOrthogonalAndAlignment

/-! ### 2. Orthogonal Positive-Semidefinite Perturbation and Polar Stability -/

section PolarPerturbation

section OrthogonalAddPosSemidef

open scoped Matrix.Norms.L2Operator

private lemma norm_toEuclideanCLM_sq_eq_inner {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) (x : EuclideanSpace ℝ k) :
    ‖toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 = ⟪x, toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A) x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
    adjoint_toEuclideanCLM, conjTranspose_eq_transpose_of_trivial,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]

private lemma inner_toEuclideanCLM_transpose_self {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) (x : EuclideanSpace ℝ k) :
    ⟪x, toEuclideanCLM (𝕜 := ℝ) Aᵀ x⟫_ℝ = ⟪x, toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← adjoint_toEuclideanCLM,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- **Distance-to-identity bound for orthogonal matrices near the positive-semidefinite cone**:
if `O : Matrix k k ℝ` satisfies `Oᵀ * O = 1`, `‖F‖ ≤ ε ≤ 1 / 2`, and `(O + F).PosSemidef`, then
`‖O - 1‖ ≤ √2 * ε` in the `ℓ²` operator norm. -/
theorem l2_opNorm_sub_one_le_sqrt_two_mul_of_orthogonal_add_posSemidef
    {k : Type*} [Fintype k] [DecidableEq k] {O F : Matrix k k ℝ} {ε : ℝ}
    (hO : Oᵀ * O = 1) (hF : ‖F‖ ≤ ε) (hε : ε ≤ 1 / 2) (hOF : (O + F).PosSemidef) :
    ‖O - 1‖ ≤ Real.sqrt 2 * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg F).trans hF
  have hε_sq : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  let M : Matrix k k ℝ := (2⁻¹ : ℝ) • (O + Oᵀ)
  let K : Matrix k k ℝ := (2⁻¹ : ℝ) • (O - Oᵀ)
  have hM_herm : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [M, transpose_add, add_comm]
  have hOF_symm : Oᵀ + Fᵀ = O + F := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_add] using hOF.isHermitian.eq
  have hO_sub : O - Oᵀ = Fᵀ - F := by
    ext i j
    have hij := congrFun (congrFun hOF_symm i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
    linarith
  have hFt : ‖Fᵀ‖ = ‖F‖ := by
    simpa only [← conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose F
  have hK_norm : ‖K‖ ≤ ε := by
    rw [show K = (2⁻¹ : ℝ) • (Fᵀ - F) by rw [← hO_sub]]
    calc ‖(2⁻¹ : ℝ) • (Fᵀ - F)‖ = 2⁻¹ * ‖Fᵀ - F‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      _ ≤ 2⁻¹ * (‖Fᵀ‖ + ‖F‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ ≤ 2⁻¹ * (ε + ε) := by rw [hFt]; gcongr
      _ = ε := by ring
  have hMM_KK : 1 - M * M = Kᵀ * K := by
    have hquad_alg : (O + Oᵀ) * (O + Oᵀ) + (Oᵀ - O) * (O - Oᵀ) = (4 : ℝ) • 1 := by
      have hexp : (O + Oᵀ) * (O + Oᵀ) + (Oᵀ - O) * (O - Oᵀ) = (2 : ℝ) • (O * Oᵀ + Oᵀ * O) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, two_smul]
        abel
      rw [hexp, hOOt, hO, ← two_smul ℝ (1 : Matrix k k ℝ), smul_smul]; norm_num
    have hsum : M * M + Kᵀ * K = 1 := by
      simp only [M, K, transpose_smul, transpose_sub, transpose_transpose,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [show (2⁻¹ * 2⁻¹ : ℝ) = 4⁻¹ by norm_num, ← smul_add, hquad_alg, smul_smul]; norm_num
    rw [← hsum, add_sub_cancel_left]
  set s : ℝ := Real.sqrt (1 - ε ^ 2)
  have hs_sq : s ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_gt : ε < s := by nlinarith
  have hs_le_M : s • (1 : Matrix k k ℝ) ≤ M := by
    rw [hM_herm.smul_one_le_iff_le_spectrum, hM_herm.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    let v := hM_herm.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hM_herm.eigenvectorBasis.norm_eq_one i
    have heig : toEuclideanCLM (𝕜 := ℝ) M v = hM_herm.eigenvalues i • v := by
      apply WithLp.ofLp_injective 2
      simpa [v, toEuclideanCLM_apply] using hM_herm.mulVec_eigenvectorBasis i
    have hKv_le : ‖toEuclideanCLM (𝕜 := ℝ) K v‖ ≤ ε := by
      calc ‖toEuclideanCLM (𝕜 := ℝ) K v‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) K‖ * ‖v‖ :=
            (toEuclideanCLM (𝕜 := ℝ) K).le_opNorm v
        _ = ‖K‖ := by rw [l2_opNorm_toEuclideanCLM, hv, mul_one]
        _ ≤ ε := hK_norm
    have hsq_ge : 1 - ε ^ 2 ≤ hM_herm.eigenvalues i ^ 2 := by
      have hMMv : toEuclideanCLM (𝕜 := ℝ) (1 - M * M) v =
          v - (hM_herm.eigenvalues i ^ 2) • v := by
        rw [map_sub, map_one, map_mul, ContinuousLinearMap.mul_def]
        change v - toEuclideanCLM (𝕜 := ℝ) M (toEuclideanCLM (𝕜 := ℝ) M v) = _
        rw [heig, map_smul, heig, smul_smul, ← sq]
      have h1 : ⟪v, toEuclideanCLM (𝕜 := ℝ) (1 - M * M) v⟫_ℝ = 1 - hM_herm.eigenvalues i ^ 2 := by
        rw [hMMv, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow,
          mul_one]
      have h2 : ⟪v, toEuclideanCLM (𝕜 := ℝ) (1 - M * M) v⟫_ℝ ≤ ε ^ 2 := by
        rw [hMM_KK, ← norm_toEuclideanCLM_sq_eq_inner]
        exact pow_le_pow_left₀ (norm_nonneg _) hKv_le 2
      linarith
    have hlin_ge : -ε ≤ hM_herm.eigenvalues i := by
      have hMv : ⟪v, toEuclideanCLM (𝕜 := ℝ) M v⟫_ℝ = hM_herm.eigenvalues i := by
        rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
      have hMO : ⟪v, toEuclideanCLM (𝕜 := ℝ) M v⟫_ℝ = ⟪v, toEuclideanCLM (𝕜 := ℝ) O v⟫_ℝ := by
        rw [show M = (2⁻¹ : ℝ) • (O + Oᵀ) from rfl, map_smul, map_add]
        change ⟪v, (2⁻¹ : ℝ) • (toEuclideanCLM (𝕜 := ℝ) O v + toEuclideanCLM (𝕜 := ℝ) Oᵀ v)⟫_ℝ = _
        rw [inner_smul_right, inner_add_right, inner_toEuclideanCLM_transpose_self]
        ring
      have hOF_nn : 0 ≤ ⟪v, toEuclideanCLM (𝕜 := ℝ) (O + F) v⟫_ℝ := by
        rw [inner_toEuclideanCLM]
        simpa only [star_trivial] using hOF.dotProduct_mulVec_nonneg v.ofLp
      have hFv_le : ⟪v, toEuclideanCLM (𝕜 := ℝ) F v⟫_ℝ ≤ ε := by
        calc ⟪v, toEuclideanCLM (𝕜 := ℝ) F v⟫_ℝ
            ≤ ‖v‖ * ‖toEuclideanCLM (𝕜 := ℝ) F v‖ := real_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖toEuclideanCLM (𝕜 := ℝ) F‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℝ) F).le_opNorm v) (norm_nonneg v)
          _ = ‖F‖ := by rw [l2_opNorm_toEuclideanCLM, hv, one_mul, mul_one]
          _ ≤ ε := hF
      have hsplit : ⟪v, toEuclideanCLM (𝕜 := ℝ) O v⟫_ℝ =
          ⟪v, toEuclideanCLM (𝕜 := ℝ) (O + F) v⟫_ℝ - ⟪v, toEuclideanCLM (𝕜 := ℝ) F v⟫_ℝ := by
        rw [map_add]
        change _ = ⟪v, toEuclideanCLM (𝕜 := ℝ) O v + toEuclideanCLM (𝕜 := ℝ) F v⟫_ℝ - _
        rw [inner_add_right]; ring
      linarith
    have hpos_sum : 0 < s + hM_herm.eigenvalues i := by linarith
    nlinarith
  have hO1_eq : (O - 1)ᵀ * (O - 1) = (2 : ℝ) • (1 - M) := by
    have h1 : (O - 1)ᵀ * (O - 1) = 1 - Oᵀ - O + 1 := by
      rw [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hO, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [h1]
    ext i j
    simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hs_one_sub : 1 - s ≤ ε ^ 2 := by nlinarith [sq_nonneg (1 - s)]
  have hO1_le : (O - 1)ᵀ * (O - 1) ≤ (2 * ε ^ 2) • (1 : Matrix k k ℝ) := by
    have h1 : 1 - M ≤ (1 - s) • (1 : Matrix k k ℝ) := by
      rw [sub_smul, one_smul]
      exact sub_le_sub_left hs_le_M 1
    have h2 : (2 : ℝ) • (1 - M) ≤ (2 * (1 - s)) • (1 : Matrix k k ℝ) := by
      rw [mul_smul]
      exact smul_le_smul_of_nonneg_left h1 zero_le_two
    have h3 : (2 * (1 - s)) • (1 : Matrix k k ℝ) ≤ (2 * ε ^ 2) • (1 : Matrix k k ℝ) := by
      rw [← sub_nonneg, ← sub_smul]
      exact (PosSemidef.one.smul (by linarith)).nonneg
    exact hO1_eq ▸ h2.trans h3
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg 2) hε0) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hε0) (norm_nonneg x))).mp ?_
  rw [norm_toEuclideanCLM_sq_eq_inner]
  have hpsd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hO1_le)
  have hquad := hpsd.dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial] at hquad
  rw [← inner_toEuclideanCLM, map_sub, map_smul, map_one] at hquad
  change 0 ≤ ⟪x, (2 * ε ^ 2) • x - toEuclideanCLM (𝕜 := ℝ) ((O - 1)ᵀ * (O - 1)) x⟫_ℝ at hquad
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hquad
  calc ⟪x, toEuclideanCLM (𝕜 := ℝ) ((O - 1)ᵀ * (O - 1)) x⟫_ℝ
      ≤ 2 * ε ^ 2 * ‖x‖ ^ 2 := by linarith
    _ = (Real.sqrt 2 * ε * ‖x‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]

end OrthogonalAddPosSemidef

section FrobeniusLiBound

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_split_orth_cols {d k r : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [Fintype r] [DecidableEq r] {U : Matrix d r ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix d k ℝ) : ‖A‖ ^ 2 = ‖Uᵀ * A‖ ^ 2 + ‖(1 - U * Uᵀ) * A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self, frobenius_norm_sq_eq_trace_transpose_mul_self]
  let P := U * Uᵀ
  let Q := 1 - P
  have hPP : P * P = P := by
    calc P * P = U * (Uᵀ * U) * Uᵀ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hU, Matrix.mul_one]
  have hQQ : Qᵀ * Q = Q := by
    rw [show Qᵀ = Q by simp [Q, P, transpose_sub, transpose_mul]]
    simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPP]
  have hsum : (Aᵀ * (P * A)).trace + (Aᵀ * (Q * A)).trace = (Aᵀ * A).trace := by
    rw [← trace_add, ← Matrix.mul_add, ← Matrix.add_mul]; simp [Q, P]
  calc (Aᵀ * A).trace = (Aᵀ * (P * A)).trace + (Aᵀ * (Q * A)).trace := hsum.symm
    _ = ((Uᵀ * A)ᵀ * (Uᵀ * A)).trace + ((Q * A)ᵀ * (Q * A)).trace := by
        congr 1
        · simp only [P, transpose_mul, transpose_transpose, Matrix.mul_assoc]
        · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQQ]

private lemma trace_proj_orth_cols_sq {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    [DecidableEq r] {U₁ U₂ : Matrix d r ℝ} (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) :
    ‖(1 - U₁ * U₁ᵀ) * U₂‖ ^ 2 = (Fintype.card r : ℝ) - ‖U₁ᵀ * U₂‖ ^ 2 := by
  have h1 := frobenius_norm_sq_split_orth_cols hU₁ U₂
  have h2 : ‖U₂‖ ^ 2 = (Fintype.card r : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, hU₂]; simp [trace]
  linarith

private lemma frobenius_norm_sq_mul_diagonal_ge {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq r] (M : Matrix d r ℝ) {s : r → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hs : ∀ j, c ≤ s j) :
    c ^ 2 * ‖M‖ ^ 2 ≤ ‖-(M * diagonal s)‖ ^ 2 := by
  rw [norm_neg, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_diagonal, mul_pow, mul_comm (c ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 (hs j) 2) (sq_nonneg _)

variable {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]

/-- **R.-C. Li's sharp Frobenius polar-factor perturbation theorem** (general rectangular form,
valid even when one of `X, Y` is singular). -/
theorem frobenius_norm_sub_le_of_polar_bounds {X Y W₁ W₂ : Matrix d k ℝ}
    (hW₁ : W₁ᵀ * W₁ = 1) (hW₂ : W₂ᵀ * W₂ = 1)
    (hX : X = W₁ * CFC.sqrt (Xᵀ * X)) (hY : Y = W₂ * CFC.sqrt (Yᵀ * Y))
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : 0 < a + b)
    (ha : (a ^ 2) • (1 : Matrix k k ℝ) ≤ Xᵀ * X)
    (hb : (b ^ 2) • (1 : Matrix k k ℝ) ≤ Yᵀ * Y) :
    ‖W₁ - W₂‖ ≤ 2 / (a + b) * ‖X - Y‖ := by
  classical
  obtain ⟨V₁, σ, hV₁tV₁, hV₁V₁t, hH₁_spec, hσ_le, _⟩ :=
    spectral_orth_diag (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᵀ * X))).isHermitian
  obtain ⟨V₂, τ, hV₂tV₂, hV₂V₂t, hH₂_spec, hτ_le, _⟩ :=
    spectral_orth_diag (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Yᵀ * Y))).isHermitian
  have hσ_ge : ∀ i, a ≤ σ i :=
    hσ_le (by simpa only [Real.sqrt_sq ha0] using smul_one_le_cfcSqrt ha)
  have hτ_ge : ∀ j, b ≤ τ j :=
    hτ_le (by simpa only [Real.sqrt_sq hb0] using smul_one_le_cfcSqrt hb)
  let U₁ := W₁ * V₁
  let U₂ := W₂ * V₂
  have hU₁ : U₁ᵀ * U₁ = 1 := by
    simp only [U₁, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W₁ᵀ, hW₁, Matrix.one_mul, hV₁tV₁]
  have hU₂ : U₂ᵀ * U₂ = 1 := by
    simp only [U₂, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W₂ᵀ, hW₂, Matrix.one_mul, hV₂tV₂]
  have hW₁_eq : W₁ = U₁ * V₁ᵀ := by simp only [U₁, Matrix.mul_assoc, hV₁V₁t, Matrix.mul_one]
  have hW₂_eq : W₂ = U₂ * V₂ᵀ := by simp only [U₂, Matrix.mul_assoc, hV₂V₂t, Matrix.mul_one]
  have hX_eq : X = U₁ * diagonal σ * V₁ᵀ := by rw [hX, hH₁_spec]; simp only [U₁, Matrix.mul_assoc]
  have hY_eq : Y = U₂ * diagonal τ * V₂ᵀ := by rw [hY, hH₂_spec]; simp only [U₂, Matrix.mul_assoc]
  let C := U₁ᵀ * U₂
  let D := V₁ᵀ * V₂
  let Q₁ : Matrix d d ℝ := 1 - U₁ * U₁ᵀ
  let Q₂ : Matrix d d ℝ := 1 - U₂ * U₂ᵀ
  have hQ₁U₁ : Q₁ * U₁ = 0 := by
    simp only [Q₁, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU₁, Matrix.mul_one, sub_self]
  have hQ₂U₂ : Q₂ * U₂ = 0 := by
    simp only [Q₂, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU₂, Matrix.mul_one, sub_self]
  have hW_split : ‖W₁ - W₂‖ ^ 2 = ‖D - C‖ ^ 2 + ‖Q₁ * U₂‖ ^ 2 := by
    rw [← frobenius_norm_sq_mul_orthogonal (W₁ - W₂) hV₂tV₂,
      frobenius_norm_sq_split_orth_cols hU₁]
    rw [show U₁ᵀ * ((W₁ - W₂) * V₂) = D - C by
        rw [hW₁_eq, hW₂_eq]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U₁ᵀ U₁, hU₁, Matrix.one_mul, hV₂tV₂, Matrix.mul_one],
      show Q₁ * ((W₁ - W₂) * V₂) = -(Q₁ * U₂) by
        rw [hW₁_eq, hW₂_eq]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q₁ U₁, hQ₁U₁, Matrix.zero_mul, zero_sub, hV₂tV₂, Matrix.mul_one],
      norm_neg]
  have hS_eq : ‖Q₁ * U₂‖ ^ 2 = ‖Q₂ * U₁‖ ^ 2 := by
    rw [trace_proj_orth_cols_sq hU₁ hU₂, trace_proj_orth_cols_sq hU₂ hU₁,
      show U₂ᵀ * U₁ = Cᵀ by simp only [C, transpose_mul, transpose_transpose],
      frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_transpose, trace_mul_comm]
  let A₁ := U₁ᵀ * (X - Y) * V₂
  let A₂ := U₂ᵀ * (Y - X) * V₁
  let B₁ := Q₁ * (X - Y) * V₂
  let B₂ := Q₂ * (Y - X) * V₁
  have hA₁_eq : A₁ = diagonal σ * D - C * diagonal τ := by
    simp only [A₁, hX_eq, hY_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₁ᵀ U₁, hU₁, Matrix.one_mul, hV₂tV₂, Matrix.mul_one,
      ← Matrix.mul_assoc U₁ᵀ]
  have hA₂_eq : A₂ = diagonal τ * Dᵀ - Cᵀ * diagonal σ := by
    simp only [A₂, hX_eq, hY_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₂ᵀ U₂, hU₂, Matrix.one_mul, hV₁tV₁, Matrix.mul_one,
      ← Matrix.mul_assoc U₂ᵀ]
    simp only [C, D, transpose_mul, transpose_transpose]
  have hB₁_eq : B₁ = -(Q₁ * U₂ * diagonal τ) := by
    simp only [B₁, hX_eq, hY_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q₁ U₁, hQ₁U₁, Matrix.zero_mul, zero_sub, hV₂tV₂, Matrix.mul_one,
      ← Matrix.mul_assoc Q₁]
  have hB₂_eq : B₂ = -(Q₂ * U₁ * diagonal σ) := by
    simp only [B₂, hX_eq, hY_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q₂ U₂, hQ₂U₂, Matrix.zero_mul, zero_sub, hV₁tV₁, Matrix.mul_one,
      ← Matrix.mul_assoc Q₂]
  have hXY₁ : ‖X - Y‖ ^ 2 = ‖A₁‖ ^ 2 + ‖B₁‖ ^ 2 := by
    simpa only [A₁, B₁, Matrix.mul_assoc] using (frobenius_norm_sq_mul_orthogonal (X - Y)
      hV₂tV₂).symm.trans (frobenius_norm_sq_split_orth_cols hU₁ _)
  have hXY₂ : ‖X - Y‖ ^ 2 = ‖A₂‖ ^ 2 + ‖B₂‖ ^ 2 := by
    rw [norm_sub_rev X Y]
    simpa only [A₂, B₂, Matrix.mul_assoc] using (frobenius_norm_sq_mul_orthogonal (Y - X)
      hV₁tV₁).symm.trans (frobenius_norm_sq_split_orth_cols hU₂ _)
  have hDC_bound : (a + b) ^ 2 * ‖D - C‖ ^ 2 ≤ 2 * (‖A₁‖ ^ 2 + ‖A₂‖ ^ 2) := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    rw [show 2 * (∑ i, ∑ j, A₁ i j ^ 2 + ∑ i, ∑ j, A₂ i j ^ 2) =
        ∑ i, ∑ j, 2 * (A₁ i j ^ 2 + A₂ j i ^ 2) by
      rw [← (Finset.sum_comm : ∑ i : k, ∑ j : k, A₂ j i ^ 2 = ∑ i : k, ∑ j : k, A₂ i j ^ 2),
        ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_add_distrib, Finset.mul_sum]]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hsum_entry : A₁ i j + A₂ j i = (σ i + τ j) * (D i j - C i j) := by
      rw [hA₁_eq, hA₂_eq, Matrix.sub_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal,
        diagonal_mul, mul_diagonal, Matrix.transpose_apply, Matrix.transpose_apply]; ring
    have h1 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hab.le (add_le_add (hσ_ge i) (hτ_ge j)) 2) (sq_nonneg ((D - C) i j))
    nlinarith [sq_nonneg (A₁ i j - A₂ j i), show (σ i + τ j) ^ 2 * ((D - C) i j) ^ 2 =
      (A₁ i j + A₂ j i) ^ 2 by rw [← mul_pow, hsum_entry]; rfl]
  have hQ_bound : (a + b) ^ 2 * ‖Q₁ * U₂‖ ^ 2 ≤ 2 * (‖B₁‖ ^ 2 + ‖B₂‖ ^ 2) := by
    have hb1 := hB₁_eq ▸ frobenius_norm_sq_mul_diagonal_ge (Q₁ * U₂) hb0 hτ_ge
    have hb2 := hB₂_eq ▸ frobenius_norm_sq_mul_diagonal_ge (Q₂ * U₁) ha0 hσ_ge
    calc (a + b) ^ 2 * ‖Q₁ * U₂‖ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) * ‖Q₁ * U₂‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (a - b)]) (sq_nonneg _)
      _ = 2 * (b ^ 2 * ‖Q₁ * U₂‖ ^ 2 + a ^ 2 * ‖Q₂ * U₁‖ ^ 2) := by rw [hS_eq]; ring
      _ ≤ 2 * (‖B₁‖ ^ 2 + ‖B₂‖ ^ 2) := by linarith
  have htot : ((a + b) * ‖W₁ - W₂‖) ^ 2 ≤ (2 * ‖X - Y‖) ^ 2 := by
    rw [mul_pow, hW_split, mul_add]; linarith [hDC_bound, hQ_bound, hXY₁, hXY₂]
  rw [div_mul_eq_mul_div, le_div_iff₀' hab]
  exact (sq_le_sq₀ (mul_nonneg hab.le (norm_nonneg _))
    (mul_nonneg zero_le_two (norm_nonneg _))).mp htot

/-- **R.-C. Li's Frobenius perturbation bound for `Matrix.rectPolar`**. -/
theorem frobenius_norm_rectPolar_sub_le_of_bounds (hkd : Fintype.card k ≤ Fintype.card d)
    {X Y : Matrix d k ℝ} {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : 0 < a + b)
    (ha : (a ^ 2) • (1 : Matrix k k ℝ) ≤ Xᵀ * X)
    (hb : (b ^ 2) • (1 : Matrix k k ℝ) ≤ Yᵀ * Y) :
    ‖rectPolar X - rectPolar Y‖ ≤ 2 / (a + b) * ‖X - Y‖ :=
  frobenius_norm_sub_le_of_polar_bounds (transpose_rectPolar_mul_self_of_card_le hkd X)
    (transpose_rectPolar_mul_self_of_card_le hkd Y) (rectPolar_mul_cfcSqrt X).symm
    (rectPolar_mul_cfcSqrt Y).symm ha0 hb0 hab ha hb

/-- **R.-C. Li's Frobenius perturbation bound in terms of Gram `minEigenvalue`**. -/
theorem frobenius_norm_rectPolar_sub_le_minEigenvalue [Nonempty k]
    (hkd : Fintype.card k ≤ Fintype.card d) (X Y : Matrix d k ℝ)
    (hab : 0 < Real.sqrt (posSemidef_transpose_mul_self X).isHermitian.minEigenvalue +
      Real.sqrt (posSemidef_transpose_mul_self Y).isHermitian.minEigenvalue) :
    ‖rectPolar X - rectPolar Y‖ ≤
      2 / (Real.sqrt (posSemidef_transpose_mul_self X).isHermitian.minEigenvalue +
        Real.sqrt (posSemidef_transpose_mul_self Y).isHermitian.minEigenvalue) * ‖X - Y‖ := by
  have hX := posSemidef_transpose_mul_self X
  have hY := posSemidef_transpose_mul_self Y
  refine frobenius_norm_rectPolar_sub_le_of_bounds hkd
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hab ?_ ?_
  · rw [Real.sq_sqrt (hX.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hX)]
    exact hX.isHermitian.minEigenvalue_smul_one_le
  · rw [Real.sq_sqrt (hY.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hY)]
    exact hY.isHermitian.minEigenvalue_smul_one_le

/-- **Frobenius stability of `Matrix.svdPolarAlign`**. -/
theorem frobenius_norm_svdPolarAlign_sub_le {X₁ Y₁ X₂ Y₂ : Matrix d k ℝ} {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : 0 < a + b)
    (ha : (a ^ 2) • (1 : Matrix k k ℝ) ≤ (Y₁ᵀ * X₁)ᵀ * (Y₁ᵀ * X₁))
    (hb : (b ^ 2) • (1 : Matrix k k ℝ) ≤ (Y₂ᵀ * X₂)ᵀ * (Y₂ᵀ * X₂)) :
    ‖svdPolarAlign X₁ Y₁ - svdPolarAlign X₂ Y₂‖ ≤ 2 / (a + b) * ‖Y₁ᵀ * X₁ - Y₂ᵀ * X₂‖ :=
  frobenius_norm_rectPolar_sub_le_of_bounds le_rfl ha0 hb0 hab ha hb

end FrobeniusLiBound

section OpNormPolarPerturbation

variable {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]

open scoped Matrix.Norms.L2Operator

/-- **Operator-norm perturbation of `CFC.sqrt (Mᵀ * M)`** via Sylvester coercivity. -/
theorem l2_opNorm_cfcSqrt_transpose_mul_self_sub_le {X Y : Matrix d k ℝ} {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : 0 < a + b)
    (ha : (a ^ 2) • (1 : Matrix k k ℝ) ≤ Xᵀ * X)
    (hb : (b ^ 2) • (1 : Matrix k k ℝ) ≤ Yᵀ * Y) :
    ‖CFC.sqrt (Xᵀ * X) - CFC.sqrt (Yᵀ * Y)‖ ≤ ‖Xᵀ * X - Yᵀ * Y‖ / (a + b) ∧
      ‖CFC.sqrt (Xᵀ * X) - CFC.sqrt (Yᵀ * Y)‖ ≤ (‖X‖ + ‖Y‖) / (a + b) * ‖X - Y‖ := by
  classical
  have hsq_pos : 0 < a ^ 2 + b ^ 2 := by
    rcases eq_or_lt_of_le ha0 with rfl | _
    · have : 0 < b := by linarith
      positivity
    · positivity
  have h1 : ‖CFC.sqrt (Xᵀ * X) - CFC.sqrt (Yᵀ * Y)‖ ≤ ‖Xᵀ * X - Yᵀ * Y‖ / (a + b) := by
    have h := (posSemidef_transpose_mul_self X).l2_opNorm_cfcSqrt_sub_le_of_bounds
      (posSemidef_transpose_mul_self Y) (sq_nonneg a) (sq_nonneg b) hsq_pos ha hb
    rwa [Real.sqrt_sq ha0, Real.sqrt_sq hb0] at h
  have hXt : ‖Xᵀ‖ = ‖X‖ := by
    simpa only [← conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose X
  have hXYt : ‖(X - Y)ᵀ‖ = ‖X - Y‖ := by
    simpa only [← conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose (X - Y)
  have hgram_le : ‖Xᵀ * X - Yᵀ * Y‖ ≤ (‖X‖ + ‖Y‖) * ‖X - Y‖ := by
    rw [show Xᵀ * X - Yᵀ * Y = Xᵀ * (X - Y) + (X - Y)ᵀ * Y by
      simp only [Matrix.mul_sub, Matrix.sub_mul, transpose_sub]; abel]
    calc ‖Xᵀ * (X - Y) + (X - Y)ᵀ * Y‖ ≤ ‖Xᵀ‖ * ‖X - Y‖ + ‖(X - Y)ᵀ‖ * ‖Y‖ :=
          (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _))
      _ = (‖X‖ + ‖Y‖) * ‖X - Y‖ := by rw [hXt, hXYt]; ring
  refine ⟨h1, h1.trans ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hgram_le hab.le

/-- **Operator-norm polar-factor perturbation bound via Sylvester square-root perturbation**. -/
theorem l2_opNorm_rectPolar_sub_le_of_bounds {X Y : Matrix d k ℝ} {a b : ℝ}
    (ha0 : 0 < a) (hb0 : 0 ≤ b)
    (ha : (a ^ 2) • (1 : Matrix k k ℝ) ≤ Xᵀ * X)
    (hb : (b ^ 2) • (1 : Matrix k k ℝ) ≤ Yᵀ * Y) :
    ‖rectPolar X - rectPolar Y‖ ≤
        a⁻¹ * (‖X - Y‖ + ‖CFC.sqrt (Xᵀ * X) - CFC.sqrt (Yᵀ * Y)‖) ∧
      ‖rectPolar X - rectPolar Y‖ ≤
        a⁻¹ * (1 + (‖X‖ + ‖Y‖) / (a + b)) * ‖X - Y‖ := by
  let H₁ := CFC.sqrt (Xᵀ * X)
  let H₂ := CFC.sqrt (Yᵀ * Y)
  have hX_pd : (Xᵀ * X).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_transpose_mul_self X, fun x hx ↦ ?_⟩
    have hquad := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr ha)).dotProduct_mulVec_nonneg x
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos ha0) (dotProduct_self_pos hx)) hquad
  have hH₁_pd := posDef_cfcSqrt_transpose_mul_self hX_pd
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hH₁_pd.isUnit
  have hH₁_inv_norm : ‖H₁⁻¹‖ ≤ a⁻¹ := by
    by_cases hk : Nonempty k
    · have haH₁ : a • (1 : Matrix k k ℝ) ≤ H₁ := by
        simpa only [Real.sqrt_sq ha0.le] using smul_one_le_cfcSqrt ha
      have hmin : a ≤ hH₁_pd.isHermitian.minEigenvalue :=
        hH₁_pd.isHermitian.le_minEigenvalue_of_smul_one_le haH₁
      rw [hH₁_pd.l2_opNorm_inv_eq_inv_minEigenvalue]
      exact inv_anti₀ ha0 hmin
    · have : IsEmpty k := not_nonempty_iff.mp hk
      rw [show H₁⁻¹ = 0 from Matrix.ext fun i _ ↦ (IsEmpty.false i).elim, norm_zero]
      exact inv_nonneg.mpr ha0.le
  have hdiff : rectPolar X - rectPolar Y = ((X - Y) + rectPolar Y * (H₂ - H₁)) * H₁⁻¹ := by
    have hid : (rectPolar X - rectPolar Y) * H₁ = (X - Y) + rectPolar Y * (H₂ - H₁) := by
      rw [Matrix.sub_mul, rectPolar_mul_cfcSqrt X, Matrix.mul_sub, rectPolar_mul_cfcSqrt Y]; abel
    rw [← hid, Matrix.mul_assoc, mul_nonsing_inv _ hunit, Matrix.mul_one]
  have h1 : ‖rectPolar X - rectPolar Y‖ ≤ a⁻¹ * (‖X - Y‖ + ‖H₁ - H₂‖) := by
    rw [hdiff]
    calc ‖((X - Y) + rectPolar Y * (H₂ - H₁)) * H₁⁻¹‖
        ≤ (‖X - Y‖ + ‖rectPolar Y * (H₂ - H₁)‖) * a⁻¹ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul (norm_add_le _ _) hH₁_inv_norm (norm_nonneg _)
            (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ ≤ (‖X - Y‖ + 1 * ‖H₁ - H₂‖) * a⁻¹ := by
          have hmul := l2_opNorm_mul (rectPolar Y) (H₂ - H₁)
          rw [norm_sub_rev H₂ H₁] at hmul
          calc (‖X - Y‖ + ‖rectPolar Y * (H₂ - H₁)‖) * a⁻¹
              ≤ (‖X - Y‖ + ‖rectPolar Y‖ * ‖H₁ - H₂‖) * a⁻¹ := by gcongr
            _ ≤ (‖X - Y‖ + 1 * ‖H₁ - H₂‖) * a⁻¹ := by gcongr; exact l2_opNorm_rectPolar_le_one Y
      _ = a⁻¹ * (‖X - Y‖ + ‖H₁ - H₂‖) := by ring
  have h2 := (l2_opNorm_cfcSqrt_transpose_mul_self_sub_le ha0.le hb0 (by linarith) ha hb).2
  refine ⟨h1, h1.trans ?_⟩
  calc a⁻¹ * (‖X - Y‖ + ‖H₁ - H₂‖)
      ≤ a⁻¹ * (‖X - Y‖ + (‖X‖ + ‖Y‖) / (a + b) * ‖X - Y‖) := by gcongr
    _ = a⁻¹ * (1 + (‖X‖ + ‖Y‖) / (a + b)) * ‖X - Y‖ := by ring

end OpNormPolarPerturbation

end PolarPerturbation

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def finThreeTwoY₀ : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![(3 : ℝ) / 5, 0], ![(4 : ℝ) / 5, 0], ![0, 1]]

private lemma finThreeTwoY₀_ortho : finThreeTwoY₀ᵀ * finThreeTwoY₀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [finThreeTwoY₀, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- **Rectangular `3 × 2` Procrustes alignment witness** for `Matrix.svdPolarAlign`. -/
theorem svdPolarAlign_finThreeTwo_witness :
    let Y₀ : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![(3 : ℝ) / 5, 0], ![(4 : ℝ) / 5, 0], ![0, 1]]
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![1, 0]]
    let X₀ := Y₀ * Q₀
    svdPolarAlign X₀ Y₀ = Q₀ ∧
      @Norm.norm (Matrix (Fin 3) (Fin 2) ℝ) frobeniusSeminormedAddCommGroup.toNorm
        (X₀ - Y₀ * svdPolarAlign X₀ Y₀) = 0 ∧
      0 < @Norm.norm (Matrix (Fin 3) (Fin 2) ℝ) frobeniusSeminormedAddCommGroup.toNorm
        (X₀ - Y₀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  dsimp only
  let Y₀ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![(3 : ℝ) / 5, 0], ![(4 : ℝ) / 5, 0], ![0, 1]]
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![1, 0]]
  let X₀ := Y₀ * Q₀
  have hQ₀ : Q₀ᵀ * Q₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hY₀ : Y₀ᵀ * Y₀ = 1 := finThreeTwoY₀_ortho
  have halign := svdPolarAlign_eq_self_of_eq_mul hY₀ hQ₀ (rfl : X₀ = Y₀ * Q₀)
  open scoped Matrix.Norms.Frobenius in
  refine ⟨halign, by rw [halign, sub_self, norm_zero], norm_pos_iff.mpr fun h0 ↦ ?_⟩
  have h21 := congrFun (congrFun h0 2) 1
  norm_num [X₀, Y₀, Q₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h21

open scoped Matrix.Norms.L2Operator in
/-- **Non-symmetric planar rotation witness** for
`Matrix.l2_opNorm_sub_one_le_sqrt_two_mul_of_orthogonal_add_posSemidef`. -/
theorem orthogonal_add_posSemidef_finTwo_witness :
    let O₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![(24 : ℝ) / 25, -7 / 25], ![7 / 25, 24 / 25]]
    let F₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 7 / 25], ![-7 / 25, 0]]
    O₀ᵀ * O₀ = 1 ∧ O₀ ≠ 1 ∧ ‖F₀‖ ≤ 7 / 25 ∧ (O₀ + F₀).PosSemidef ∧
      ‖O₀ - 1‖ ≤ Real.sqrt 2 * (7 / 25) := by
  dsimp only
  let O₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(24 : ℝ) / 25, -7 / 25], ![7 / 25, 24 / 25]]
  let F₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 7 / 25], ![-7 / 25, 0]]
  have hO₀ : O₀ᵀ * O₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [O₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hO₀_ne : O₀ ≠ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    norm_num [O₀, Matrix.one_apply] at h01
  have hF₀ : ‖F₀‖ ≤ 7 / 25 := by
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]
    have hS : Sᵀ * S = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    have hS_norm : ‖S‖ ≤ 1 := by
      rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
        conjTranspose_eq_transpose_of_trivial, hS, sub_self]
      exact PosSemidef.zero
    have hFS : F₀ = ((7 : ℝ) / 25) • S := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [F₀, S]
    rw [hFS, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 25)]
    exact mul_le_of_le_one_right (by norm_num) hS_norm
  have hOF : (O₀ + F₀).PosSemidef := by
    rw [show O₀ + F₀ = ((24 : ℝ) / 25) • 1 by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [O₀, F₀, Matrix.one_apply]]
    exact PosSemidef.one.smul (by norm_num)
  exact ⟨hO₀, hO₀_ne, hF₀, hOF,
    l2_opNorm_sub_one_le_sqrt_two_mul_of_orthogonal_add_posSemidef hO₀ hF₀ (by norm_num) hOF⟩

/-- **Sharpness witness for R.-C. Li's Frobenius bound and singular non-uniqueness** on `Fin 2`. -/
theorem rectPolar_sharpness_and_singular_nonuniqueness_finTwo :
    let X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    rectPolar X = 1 ∧ rectPolar Y = diagonal ![-1, 1] ∧
      @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) frobeniusSeminormedAddCommGroup.toNorm
        (rectPolar X - rectPolar Y) =
        2 / (1 + 1) *
          @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) frobeniusSeminormedAddCommGroup.toNorm (X - Y) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * CFC.sqrt (Mᵀ * M) = M ∧
      diagonal (![1, -1] : Fin 2 → ℝ) * CFC.sqrt (Mᵀ * M) = M ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ diagonal (![1, -1] : Fin 2 → ℝ) := by
  dsimp only
  let X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 2]
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hX_pd : (Xᵀ * X).PosDef := (show Xᵀ * X = diagonal ![1, 4] by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [X, diagonal_transpose, diagonal_mul_diagonal]) ▸
    PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hY_pd : (Yᵀ * Y).PosDef := (show Yᵀ * Y = diagonal ![1, 4] by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Y, diagonal_transpose, diagonal_mul_diagonal]) ▸
    PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hX_psd : X.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hX_eq : rectPolar X = 1 := (eq_rectPolar_and_eq_cfcSqrt_of_mul_eq hX_pd (by simp) hX_psd
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [X])).1.symm
  have hY_eq : rectPolar Y = diagonal ![-1, 1] := (eq_rectPolar_and_eq_cfcSqrt_of_mul_eq hY_pd
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]) hX_psd
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y])).1.symm
  have hM_sqrt : CFC.sqrt (Mᵀ * M) = M := CFC.sqrt_unique
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [M])
    (PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num).nonneg
  have hFrob : @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) frobeniusSeminormedAddCommGroup.toNorm
      (rectPolar X - rectPolar Y) =
      2 / (1 + 1) *
        @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) frobeniusSeminormedAddCommGroup.toNorm (X - Y) := by
    open scoped Matrix.Norms.Frobenius in
    have h1 : ‖rectPolar X - rectPolar Y‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
      rw [hX_eq, hY_eq, frobenius_norm_sq_eq_sum_sq]; simp [Fin.sum_univ_two]; norm_num
    open scoped Matrix.Norms.Frobenius in
    have h2 : ‖X - Y‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
      rw [frobenius_norm_sq_eq_sum_sq]; simp [X, Y, Fin.sum_univ_two]; norm_num
    rw [h1, h2]; norm_num
  refine ⟨hX_eq, hY_eq, hFrob, by rw [hM_sqrt, Matrix.one_mul],
    by rw [hM_sqrt]; ext i j; fin_cases i <;> fin_cases j <;> simp [M],
    fun h ↦ by have h11 := congrFun (congrFun h 1) 1; norm_num at h11⟩

end Witnesses

end Matrix
