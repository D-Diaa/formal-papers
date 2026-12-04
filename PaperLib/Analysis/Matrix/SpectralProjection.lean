module

public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import PaperLib.Analysis.Matrix.PosSemidefProjection

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Threshold Projections, Top-`p` Truncations, and Perturbation Bounds

For Hermitian matrices `A : Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module develops
fixed-threshold spectral projectors `hA.spectralThresholdProj θ := cfc (Set.Ici θ).indicator 1 A`,
top-`p` eigenvector truncations `hA.topRankProj p`, Frobenius and `ℓ²`-operator-norm bounds for
`cfc`, and quantitative spectral-rounding estimates in terms of `‖A * A - A‖`.

## Main declarations

- **Threshold spectral projectors**:
  `Matrix.IsHermitian.spectralThresholdProj`, `Matrix.IsHermitian.spectralThresholdProj_def`,
  `Matrix.IsHermitian.spectralThresholdProj_eq_cfc`,
  `Matrix.IsHermitian.isStarProjection_spectralThresholdProj`,
  `Matrix.IsHermitian.isHermitian_spectralThresholdProj`,
  `Matrix.IsHermitian.posSemidef_spectralThresholdProj`,
  `Matrix.IsHermitian.trace_spectralThresholdProj`,
  `Matrix.IsHermitian.rank_spectralThresholdProj`.
- **Frobenius functional-calculus and spectral-rounding bounds** (under `Matrix.Norms.Frobenius`):
  `Matrix.IsHermitian.frobenius_norm_sq_cfc`,
  `Matrix.IsHermitian.frobenius_norm_sq_cfc_sub_cfc`,
  `Matrix.IsHermitian.frobenius_norm_cfc_le_mul_cfc`,
  `Matrix.IsHermitian.frobenius_norm_spectralThresholdProj_half_sub_le`,
  `Matrix.IsHermitian.norm_apply_spectralThresholdProj_half_sub_le_frobenius`,
  `Matrix.IsHermitian.re_trace_spectralThresholdProj_half_sub_le`.
- **`ℓ²`-operator-norm functional-calculus bounds** (under `Matrix.Norms.L2Operator`):
  `Matrix.IsHermitian.l2_opNorm_cfc`,
  `Matrix.IsHermitian.l2_opNorm_cfc_sub_cfc`,
  `Matrix.IsHermitian.l2_opNorm_cfc_le`,
  `Matrix.IsHermitian.abs_apply_eigenvalues_le_l2_opNorm_cfc`,
  `Matrix.IsHermitian.l2_opNorm_cfc_le_mul_cfc`,
  `Matrix.IsHermitian.l2_opNorm_spectralThresholdProj_half_sub_le`,
  `Matrix.IsHermitian.norm_apply_spectralThresholdProj_half_sub_le`,
  `Matrix.IsHermitian.card_eigenvalues_ge_half_eq_of_l2_opNorm_sub_proj_lt`.
- **Top-`p` rank truncation and identification**:
  `Matrix.IsHermitian.topEigenVec`, `Matrix.IsHermitian.topEigenVec_orthonormal`,
  `Matrix.IsHermitian.topRankProj`, `Matrix.IsHermitian.topRankProj_def`,
  `Matrix.IsHermitian.topRankProj_apply`, `Matrix.IsHermitian.isStarProjection_topRankProj`,
  `Matrix.IsHermitian.isHermitian_topRankProj`, `Matrix.IsHermitian.posSemidef_topRankProj`,
  `Matrix.IsHermitian.topRankProj_eq_conjStarAlgAut`, `Matrix.IsHermitian.rank_topRankProj`,
  `Matrix.IsHermitian.trace_topRankProj`,
  `Matrix.IsHermitian.topRankProj_eq_spectralThresholdProj`,
  `Matrix.IsHermitian.rank_spectralThresholdProj_half_eq_of_rank_le`,
  `Matrix.IsHermitian.topRankProj_eq_spectralThresholdProj_half_of_rank_le`,
  `Matrix.IsHermitian.frobenius_norm_topRankProj_sub_le_of_rank_le`,
  `Matrix.IsHermitian.norm_apply_topRankProj_sub_le_of_rank_le`.
- **Matrix diagonal reciprocal perturbation and concrete `Fin 2` witness**:
  `Matrix.abs_inv_sub_inv_eq`, `Matrix.abs_diag_inv_sub_inv_le_of_frobenius_le`,
  `Matrix.IsHermitian.abs_inv_diag_topRankProj_sub_le_of_rank_le`,
  `Matrix.exists_spectralThresholdProj_half_witness_fin_two`.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

private lemma isHermitian_cfc_real {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (_hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).IsHermitian := by
  rw [IsHermitian, ← Matrix.star_eq_conjTranspose, ← cfc_star f A]
  simp only [star_trivial]

/-! ### 1. Fixed-Threshold Spectral Projectors -/

section ThresholdProj

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Fixed-threshold spectral orthogonal projector `P_[θ, ∞)(A) = cfc (Set.Ici θ).indicator 1 A`
for a Hermitian matrix `A : Matrix n n 𝕜`. -/
@[expose] def IsHermitian.spectralThresholdProj {A : Matrix n n 𝕜} (_hA : A.IsHermitian)
    (θ : ℝ) : Matrix n n 𝕜 :=
  cfc ((Set.Ici θ).indicator (1 : ℝ → ℝ)) A

theorem IsHermitian.spectralThresholdProj_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) (θ : ℝ) :
    hA.spectralThresholdProj θ = cfc ((Set.Ici θ).indicator (1 : ℝ → ℝ)) A :=
  rfl

/-- `hA.spectralThresholdProj θ` coincides with `hA.cfc ((Set.Ici θ).indicator 1)`. -/
theorem IsHermitian.spectralThresholdProj_eq_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (θ : ℝ) :
    hA.spectralThresholdProj θ = hA.cfc ((Set.Ici θ).indicator (1 : ℝ → ℝ)) :=
  hA.cfc_eq _

/-- Every threshold spectral projector `hA.spectralThresholdProj θ` is an orthogonal projection
matrix (`IsStarProjection`). -/
theorem IsHermitian.isStarProjection_spectralThresholdProj {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (θ : ℝ) :
    IsStarProjection (hA.spectralThresholdProj θ) := by
  refine ⟨?_, ?_⟩
  · change hA.spectralThresholdProj θ * hA.spectralThresholdProj θ = hA.spectralThresholdProj θ
    rw [spectralThresholdProj_def,
      ← _root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : θ ≤ t <;> simp [ht]
  · change star (hA.spectralThresholdProj θ) = hA.spectralThresholdProj θ
    rw [spectralThresholdProj_def, Matrix.star_eq_conjTranspose]
    exact (isHermitian_cfc_real hA _).eq

theorem IsHermitian.isHermitian_spectralThresholdProj {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (θ : ℝ) :
    (hA.spectralThresholdProj θ).IsHermitian :=
  (hA.isStarProjection_spectralThresholdProj θ).isHermitian

theorem IsHermitian.posSemidef_spectralThresholdProj {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (θ : ℝ) :
    (hA.spectralThresholdProj θ).PosSemidef := by
  have hP := hA.isStarProjection_spectralThresholdProj θ
  have hmul : hA.spectralThresholdProj θ =
      (hA.spectralThresholdProj θ)ᴴ * hA.spectralThresholdProj θ := by
    rw [hP.isHermitian.eq, hP.isIdempotentElem.eq]
  rw [hmul]
  exact posSemidef_conjTranspose_mul_self (hA.spectralThresholdProj θ)

/-- The trace of `hA.spectralThresholdProj θ` counts eigenvalues of `A` in `[θ, ∞)`. -/
@[simp]
theorem IsHermitian.trace_spectralThresholdProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) (θ : ℝ) :
    (hA.spectralThresholdProj θ).trace =
      ((Finset.univ.filter fun i : n ↦ θ ≤ hA.eigenvalues i).card : 𝕜) := by
  rw [spectralThresholdProj_def, hA.trace_cfc, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : θ ≤ hA.eigenvalues i <;> simp [hi]

/-- The rank of `hA.spectralThresholdProj θ` equals the number of eigenvalues of `A` in `[θ, ∞)`. -/
@[simp]
theorem IsHermitian.rank_spectralThresholdProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) (θ : ℝ) :
    (hA.spectralThresholdProj θ).rank =
      (Finset.univ.filter fun i : n ↦ θ ≤ hA.eigenvalues i).card := by
  have htr : RCLike.re (hA.spectralThresholdProj θ).trace =
      ((hA.spectralThresholdProj θ).rank : ℝ) :=
    isStarProjection_re_trace_eq_rank (hA.isStarProjection_spectralThresholdProj θ)
  rw [hA.trace_spectralThresholdProj, RCLike.natCast_re, Nat.cast_inj] at htr
  exact htr.symm

end ThresholdProj

/-! ### 2. Frobenius Functional Calculus and Spectral Rounding Bounds -/

section FrobeniusSpectral

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius

/-- **Frobenius norm of Hermitian functional calculus**: for any `f : ℝ → ℝ`,
`‖cfc f A‖_F² = ∑ i, f (hA.eigenvalues i) ^ 2`. -/
theorem IsHermitian.frobenius_norm_sq_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ‖cfc f A‖ ^ 2 = ∑ i : n, f (hA.eigenvalues i) ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_trace_conjTranspose_mul]
  rw [(isHermitian_cfc_real hA f).eq,
    ← _root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    hA.trace_cfc, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

/-- **Frobenius difference of two functional calculi**:
`‖cfc f A - cfc g A‖_F² = ∑ i, (f (hA.eigenvalues i) - g (hA.eigenvalues i)) ^ 2`. -/
theorem IsHermitian.frobenius_norm_sq_cfc_sub_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f g : ℝ → ℝ) :
    ‖cfc f A - cfc g A‖ ^ 2 = ∑ i : n, (f (hA.eigenvalues i) - g (hA.eigenvalues i)) ^ 2 := by
  rw [← _root_.cfc_sub _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  exact hA.frobenius_norm_sq_cfc (fun t ↦ f t - g t)

/-- Pointwise spectral dominance `|f(λ_i)| ≤ C * |g(λ_i)|` (`0 ≤ C`) lifts to Frobenius norms
`‖cfc f A‖_F ≤ C * ‖cfc g A‖_F`. -/
theorem IsHermitian.frobenius_norm_cfc_le_mul_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {f g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ i : n, |f (hA.eigenvalues i)| ≤ C * |g (hA.eigenvalues i)|) :
    ‖cfc f A‖ ≤ C * ‖cfc g A‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  rw [hA.frobenius_norm_sq_cfc, mul_pow, hA.frobenius_norm_sq_cfc, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := hdom i
  rw [← sq_abs (f (hA.eigenvalues i)), ← sq_abs (g (hA.eigenvalues i)), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hi 2

private lemma abs_indicator_half_sub_le (t : ℝ) :
    |(Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) t - t| ≤ 2 * |t ^ 2 - t| := by
  by_cases ht : (1 / 2 : ℝ) ≤ t
  · rw [Set.indicator_of_mem ht, Pi.one_apply]
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonpos (by nlinarith)]
      nlinarith
    · rw [abs_of_neg (by linarith), abs_of_nonneg (by nlinarith)]
      nlinarith
  · rw [Set.indicator_of_notMem ht, zero_sub, abs_neg]
    have ht' : t < 1 / 2 := lt_of_not_ge ht
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonpos (by nlinarith)]
      nlinarith
    · rw [abs_of_neg ht0, abs_of_nonneg (by nlinarith)]
      nlinarith

private lemma spectralThresholdProj_half_sub_eq_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.spectralThresholdProj (1 / 2) - A =
      cfc (fun t : ℝ ↦ (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) t - t) A := by
  rw [IsHermitian.spectralThresholdProj_def,
    _root_.cfc_sub _ _ _ (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ A hA.isSelfAdjoint]

private lemma mul_self_sub_eq_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A * A - A = cfc (fun t : ℝ ↦ t ^ 2 - t) A := by
  rw [_root_.cfc_sub _ _ _ (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ A hA.isSelfAdjoint]
  have hsq : A * A = cfc (fun t : ℝ ↦ t ^ 2) A := by
    have hm := _root_.cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
    rw [cfc_id' ℝ A hA.isSelfAdjoint] at hm
    rw [← hm]
    exact cfc_congr fun t _ ↦ by ring
  rw [hsq]

/-- **Unconditional Frobenius spectral-rounding bound at threshold `1 / 2`**: for every Hermitian
matrix `A : Matrix n n 𝕜`, `‖P_[1/2, ∞)(A) - A‖_F ≤ 2 * ‖A * A - A‖_F`. -/
theorem IsHermitian.frobenius_norm_spectralThresholdProj_half_sub_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    ‖hA.spectralThresholdProj (1 / 2) - A‖ ≤ 2 * ‖A * A - A‖ := by
  rw [spectralThresholdProj_half_sub_eq_cfc hA, mul_self_sub_eq_cfc hA]
  exact hA.frobenius_norm_cfc_le_mul_cfc (by norm_num) fun i ↦
    abs_indicator_half_sub_le (hA.eigenvalues i)

/-- **Entrywise Frobenius rounding bound at threshold `1 / 2`**:
`‖(P_[1/2, ∞)(A) - A) i j‖ ≤ 2 * ‖A * A - A‖_F`. -/
theorem IsHermitian.norm_apply_spectralThresholdProj_half_sub_le_frobenius {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (i j : n) :
    ‖(hA.spectralThresholdProj (1 / 2) - A) i j‖ ≤ 2 * ‖A * A - A‖ :=
  (norm_apply_le_frobenius_norm _ i j).trans hA.frobenius_norm_spectralThresholdProj_half_sub_le

/-- **Trace discrepancy bound for `spectralThresholdProj (1 / 2)`**: summing only over the
`A.rank` nonzero eigenvalues yields
`|re Tr(P_[1/2, ∞)(A) - A)| ≤ 2 * √(A.rank) * ‖A * A - A‖_F`. -/
theorem IsHermitian.re_trace_spectralThresholdProj_half_sub_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    |RCLike.re (hA.spectralThresholdProj (1 / 2) - A).trace| ≤
      2 * Real.sqrt (A.rank : ℝ) * ‖A * A - A‖ := by
  classical
  let P := hA.spectralThresholdProj (1 / 2)
  let s : Finset n := Finset.univ.filter fun i : n ↦ hA.eigenvalues i ≠ 0
  let diff : n → ℝ := fun i ↦
    (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (hA.eigenvalues i) - hA.eigenvalues i
  have htr : RCLike.re (P - A).trace = ∑ i ∈ s, diff i := by
    rw [trace_sub, map_sub, hA.trace_spectralThresholdProj, hA.trace_eq_sum_eigenvalues,
      Finset.card_filter, Nat.cast_sum, map_sum, map_sum, ← Finset.sum_sub_distrib,
      Finset.sum_filter]
    simp only [RCLike.natCast_re, RCLike.ofReal_re]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi0 : hA.eigenvalues i = 0
    · simp only [hi0, ne_eq, not_true_eq_false, ↓reduceIte, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      norm_num
    · simp only [diff, ne_eq, hi0, not_false_eq_true, ↓reduceIte, Set.indicator_apply,
        Set.mem_Ici, Pi.one_apply, one_div, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hcs : |∑ i ∈ s, diff i| ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, diff i ^ 2) := by
    have h1 := Finset.abs_sum_le_sum_abs diff s
    have h2 : ∑ i ∈ s, (1 : ℝ) * |diff i| ≤
        Real.sqrt (∑ _i ∈ s, (1 : ℝ) ^ 2) * Real.sqrt (∑ i ∈ s, |diff i| ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s (fun _ ↦ 1) (fun i ↦ |diff i|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h2
    exact h1.trans h2
  have hsub_sq : ∑ i ∈ s, diff i ^ 2 ≤ ‖P - A‖ ^ 2 := by
    rw [spectralThresholdProj_half_sub_eq_cfc hA, hA.frobenius_norm_sq_cfc]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hsqrt_le : Real.sqrt (∑ i ∈ s, diff i ^ 2) ≤ ‖P - A‖ :=
    (Real.sqrt_le_sqrt hsub_sq).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hcard : s.card = A.rank := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [htr]
  calc |∑ i ∈ s, diff i|
      ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, diff i ^ 2) := hcs
    _ ≤ Real.sqrt (s.card : ℝ) * ‖P - A‖ :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (s.card : ℝ) * (2 * ‖A * A - A‖) :=
        mul_le_mul_of_nonneg_left hA.frobenius_norm_spectralThresholdProj_half_sub_le
          (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (A.rank : ℝ) * ‖A * A - A‖ := by rw [hcard]; ring

end FrobeniusSpectral

/-! ### 3. `ℓ²` Operator-Norm Functional Calculus and Spectral-Gap Bounds -/

section L2OpSpectral

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- **Euclidean operator norm of Hermitian functional calculus**: for any `f : ℝ → ℝ`,
`‖cfc f A‖_{2→2} = ‖fun i ↦ f (hA.eigenvalues i)‖`. -/
theorem IsHermitian.l2_opNorm_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ‖cfc f A‖ = ‖fun i : n ↦ f (hA.eigenvalues i)‖ := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  simp only [Pi.norm_def]
  congr 2
  funext i
  apply NNReal.eq
  simp

/-- Euclidean operator norm of the difference of two functional calculi. -/
theorem IsHermitian.l2_opNorm_cfc_sub_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f g : ℝ → ℝ) :
    ‖cfc f A - cfc g A‖ = ‖fun i : n ↦ f (hA.eigenvalues i) - g (hA.eigenvalues i)‖ := by
  rw [← _root_.cfc_sub _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  exact hA.l2_opNorm_cfc (fun t ↦ f t - g t)

/-- If `0 ≤ C` bounds `|f (hA.eigenvalues i)|` for every `i`, then `‖cfc f A‖_{2→2} ≤ C`. -/
theorem IsHermitian.l2_opNorm_cfc_le {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ i : n, |f (hA.eigenvalues i)| ≤ C) :
    ‖cfc f A‖ ≤ C := by
  rw [hA.l2_opNorm_cfc]
  exact (pi_norm_le_iff_of_nonneg hC).2 fun i ↦ by simpa only [Real.norm_eq_abs] using hbdd i

/-- Every spectral value `|f (hA.eigenvalues i)|` is bounded by `‖cfc f A‖_{2→2}`. -/
theorem IsHermitian.abs_apply_eigenvalues_le_l2_opNorm_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (i : n) :
    |f (hA.eigenvalues i)| ≤ ‖cfc f A‖ := by
  rw [hA.l2_opNorm_cfc]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun j : n ↦ f (hA.eigenvalues j)) i

/-- Pointwise spectral dominance `|f(λ_i)| ≤ C * |g(λ_i)|` (`0 ≤ C`) lifts to `ℓ²` operator norms
`‖cfc f A‖_{2→2} ≤ C * ‖cfc g A‖_{2→2}`. -/
theorem IsHermitian.l2_opNorm_cfc_le_mul_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {f g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ i : n, |f (hA.eigenvalues i)| ≤ C * |g (hA.eigenvalues i)|) :
    ‖cfc f A‖ ≤ C * ‖cfc g A‖ := by
  refine hA.l2_opNorm_cfc_le f (mul_nonneg hC (norm_nonneg _)) fun i ↦ ?_
  exact (hdom i).trans (mul_le_mul_of_nonneg_left
    (hA.abs_apply_eigenvalues_le_l2_opNorm_cfc g i) hC)

/-- **Unconditional `ℓ²` operator-norm spectral-rounding bound at threshold `1 / 2`**:
`‖P_[1/2, ∞)(A) - A‖_{2→2} ≤ 2 * ‖A * A - A‖_{2→2}`. -/
theorem IsHermitian.l2_opNorm_spectralThresholdProj_half_sub_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    ‖hA.spectralThresholdProj (1 / 2) - A‖ ≤ 2 * ‖A * A - A‖ := by
  rw [spectralThresholdProj_half_sub_eq_cfc hA, mul_self_sub_eq_cfc hA]
  exact hA.l2_opNorm_cfc_le_mul_cfc (by norm_num) fun i ↦
    abs_indicator_half_sub_le (hA.eigenvalues i)

/-- **Entrywise `ℓ²`-operator spectral-rounding bound at threshold `1 / 2`**:
`‖(P_[1/2, ∞)(A) - A) i j‖ ≤ 2 * ‖A * A - A‖_{2→2}`. -/
theorem IsHermitian.norm_apply_spectralThresholdProj_half_sub_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (i j : n) :
    ‖(hA.spectralThresholdProj (1 / 2) - A) i j‖ ≤ 2 * ‖A * A - A‖ :=
  (norm_apply_le_l2_opNorm _ i j).trans hA.l2_opNorm_spectralThresholdProj_half_sub_le

/-- **Weyl spectral-counting stability near a projection**: if `B` is an orthogonal projection
(`IsStarProjection B`) and `‖A - B‖_{2→2} < 1 / 2`, then `A` has exactly `B.rank` eigenvalues in
`[1 / 2, ∞)`. -/
theorem IsHermitian.card_eigenvalues_ge_half_eq_of_l2_opNorm_sub_proj_lt {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : IsStarProjection B) (hpert : ‖A - B‖ < (1 / 2 : ℝ)) :
    (Finset.univ.filter fun i : n ↦ (1 / 2 : ℝ) ≤ hA.eigenvalues i).card = B.rank := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hpert' : ‖B - A‖ < (1 / 2 : ℝ) := by simpa only [norm_sub_rev] using hpert
  have hgap : ∀ j : Fin (Fintype.card n),
      (1 / 2 : ℝ) ≤ |hB.isHermitian.eigenvalues₀ j - (1 / 2 : ℝ)| := fun j ↦ by
    have hj := isStarProjection_eigenvalues_eq_zero_or_one hB (e j)
    rw [hB.isHermitian.eigenvalues_apply_equivOfCardEq j] at hj
    rcases hj with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  have hcard_eq := hB.isHermitian.card_eigenvalues₀_ge_eq_of_norm_sub_lt hA hgap hpert'
  have hA_card : Nat.card {j : Fin (Fintype.card n) // (1 / 2 : ℝ) ≤ hA.eigenvalues₀ j} =
      (Finset.univ.filter fun i : n ↦ (1 / 2 : ℝ) ≤ hA.eigenvalues i).card := by
    rw [Nat.card_eq_fintype_card]
    have hcon : Fintype.card {j : Fin (Fintype.card n) // (1 / 2 : ℝ) ≤ hA.eigenvalues₀ j} =
        Fintype.card {i : n // (1 / 2 : ℝ) ≤ hA.eigenvalues i} := by
      refine Fintype.card_congr (e.subtypeEquiv fun j ↦ ?_)
      rw [hA.eigenvalues_apply_equivOfCardEq]
    simpa [Fintype.card_subtype] using hcon
  have hB_card :
      Nat.card {j : Fin (Fintype.card n) // (1 / 2 : ℝ) ≤ hB.isHermitian.eigenvalues₀ j} =
        B.rank := by
    rw [hB.isHermitian.rank_eq_card_non_zero_eigenvalues₀, Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
    have hj := isStarProjection_eigenvalues_eq_zero_or_one hB (e j)
    rw [hB.isHermitian.eigenvalues_apply_equivOfCardEq j] at hj
    rcases hj with h0 | h1 <;> [simp [h0]; norm_num [h1]]
  linarith [hcard_eq, hA_card, hB_card]

end L2OpSpectral

/-! ### 4. Top-`p` Eigenvector Truncations and Threshold Identification -/

section TopRankProj

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Orthonormal top-`p` eigenvector family of a Hermitian matrix `A`, ordered by decreasing
eigenvalues `hA.eigenvalues₀`. -/
@[expose] def IsHermitian.topEigenVec {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℕ)
    (k : Fin (min p (Fintype.card n))) : EuclideanSpace 𝕜 n :=
  hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    (Fin.castLE (min_le_right p (Fintype.card n)) k))

/-- `hA.topEigenVec p` is an orthonormal family in `EuclideanSpace 𝕜 n`. -/
theorem IsHermitian.topEigenVec_orthonormal {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℕ) :
    Orthonormal 𝕜 (hA.topEigenVec p) := by
  let f : Fin (min p (Fintype.card n)) → n := fun k ↦
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
      (Fin.castLE (min_le_right p (Fintype.card n)) k)
  have hf : Function.Injective f := by
    intro a b hab
    have h1 := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).injective hab
    exact Fin.ext (Fin.mk.inj h1)
  exact hA.eigenvectorBasis.orthonormal.comp f hf

/-- Top-`p` eigenvector orthogonal projection matrix of a Hermitian matrix `A`: sum of rank-one
outer products of the `min p (card n)` eigenvectors attached to the largest eigenvalues. -/
@[expose] def IsHermitian.topRankProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℕ) :
    Matrix n n 𝕜 :=
  ∑ k : Fin (min p (Fintype.card n)),
    vecMulVec (hA.topEigenVec p k).ofLp (star (hA.topEigenVec p k).ofLp)

theorem IsHermitian.topRankProj_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℕ) :
    hA.topRankProj p = ∑ k : Fin (min p (Fintype.card n)),
      vecMulVec (hA.topEigenVec p k).ofLp (star (hA.topEigenVec p k).ofLp) :=
  rfl

/-- Entrywise expansion of `hA.topRankProj p`. -/
theorem IsHermitian.topRankProj_apply {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℕ)
    (i j : n) :
    hA.topRankProj p i j =
      ∑ k : Fin (min p (Fintype.card n)),
        (hA.topEigenVec p k).ofLp i * star ((hA.topEigenVec p k).ofLp j) := by
  simp only [topRankProj_def, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, RCLike.star_def]

/-- `hA.topRankProj p` is an orthogonal projection matrix (`IsStarProjection`). -/
theorem IsHermitian.isStarProjection_topRankProj {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (p : ℕ) :
    IsStarProjection (hA.topRankProj p) :=
  isStarProjection_sum_vecMulVec (hA.topEigenVec_orthonormal p)

theorem IsHermitian.isHermitian_topRankProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℕ) :
    (hA.topRankProj p).IsHermitian :=
  (hA.isStarProjection_topRankProj p).isHermitian

theorem IsHermitian.posSemidef_topRankProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℕ) :
    (hA.topRankProj p).PosSemidef := by
  have hP := hA.isStarProjection_topRankProj p
  have hmul : hA.topRankProj p = (hA.topRankProj p)ᴴ * hA.topRankProj p := by
    rw [hP.isHermitian.eq, hP.isIdempotentElem.eq]
  rw [hmul]
  exact posSemidef_conjTranspose_mul_self (hA.topRankProj p)

/-- Spectral diagonalization of `hA.topRankProj p` in `hA.eigenvectorUnitary`. -/
theorem IsHermitian.topRankProj_eq_conjStarAlgAut {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (p : ℕ) :
    hA.topRankProj p =
      Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
        (diagonal fun i : n ↦
          if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < p
          then (1 : 𝕜) else 0) := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  ext a b
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    IsHermitian.eigenvectorUnitary_apply, topRankProj_apply, topEigenVec]
  have hsum_e :
      ∑ i : n, (hA.eigenvectorBasis i).ofLp a *
          (if (e.symm i : ℕ) < p then (1 : 𝕜) else 0) *
            star ((hA.eigenvectorBasis i).ofLp b) =
        ∑ j : Fin (Fintype.card n),
          if (j : ℕ) < p then
            (hA.eigenvectorBasis (e j)).ofLp a * star ((hA.eigenvectorBasis (e j)).ofLp b)
          else 0 := by
    refine (Fintype.sum_equiv e.symm _ _ fun i ↦ ?_)
    simp only [Equiv.apply_symm_apply]
    split_ifs <;> simp
  rw [hsum_e, ← Finset.sum_filter]
  have hfilt :
      Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < p) =
        Finset.univ.map (Fin.castLEEmb (min_le_right p (Fintype.card n))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    refine ⟨fun hj ↦ ⟨⟨j.1, lt_min hj j.2⟩, rfl⟩, ?_⟩
    rintro ⟨k, hk⟩
    exact hk ▸ lt_of_lt_of_le k.2 (min_le_left _ _)
  rw [hfilt, Finset.sum_map]
  rfl

/-- The trace of `hA.topRankProj p` equals `min p (Fintype.card n)`. -/
@[simp]
theorem IsHermitian.trace_topRankProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℕ) :
    (hA.topRankProj p).trace = ((min p (Fintype.card n) : ℕ) : 𝕜) := by
  rw [hA.topRankProj_eq_conjStarAlgAut, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [Fintype.sum_equiv e.symm _ (fun j : Fin (Fintype.card n) ↦
      if (j : ℕ) < p then (1 : 𝕜) else 0) (fun i ↦ rfl)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt :
      (Finset.univ.filter fun j : Fin (Fintype.card n) ↦ (j : ℕ) < p).card =
        min p (Fintype.card n) := by
    have hmap :
        Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < p) =
          Finset.univ.map (Fin.castLEEmb (min_le_right p (Fintype.card n))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun hj ↦ ⟨⟨j.1, lt_min hj j.2⟩, rfl⟩,
        fun ⟨k, hk⟩ ↦ hk ▸ lt_of_lt_of_le k.2 (min_le_left _ _)⟩
    rw [hmap, Finset.card_map, Finset.card_fin]
  rw [hfilt]

/-- The rank of `hA.topRankProj p` equals `min p (Fintype.card n)`. -/
@[simp]
theorem IsHermitian.rank_topRankProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℕ) :
    (hA.topRankProj p).rank = min p (Fintype.card n) := by
  have htr : RCLike.re (hA.topRankProj p).trace = ((hA.topRankProj p).rank : ℝ) :=
    isStarProjection_re_trace_eq_rank (hA.isStarProjection_topRankProj p)
  rw [hA.trace_topRankProj, RCLike.natCast_re, Nat.cast_inj] at htr
  exact htr.symm

private lemma antitone_le_iff_lt_card {N p : ℕ} {f : Fin N → ℝ} (hf : Antitone f) {θ : ℝ}
    (hcard : (Finset.univ.filter fun j : Fin N ↦ θ ≤ f j).card = p) (j : Fin N) :
    θ ≤ f j ↔ (j : ℕ) < p := by
  have hmem_le : ∀ {a b : Fin N}, a ≤ b → θ ≤ f b → θ ≤ f a := fun hab hb ↦ hb.trans (hf hab)
  constructor
  · intro hj
    by_contra hge
    have hpj : p ≤ (j : ℕ) := Nat.le_of_not_lt hge
    have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun i : Fin N ↦ θ ≤ f i) := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_le (Finset.mem_Iic.mp hi) hj⟩
    have hc := Finset.card_le_card hsub
    rw [hcard, Fin.card_Iic] at hc
    omega
  · intro hj
    by_contra hlt
    have hj' : f j < θ := lt_of_not_ge hlt
    have hsub : Finset.univ.filter (fun i : Fin N ↦ θ ≤ f i) ⊆ Finset.Iio j := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Iio]
      by_contra hij
      have hle : j ≤ i := le_of_not_gt hij
      exact not_le_of_gt hj' (hi.2.trans (hf hle))
    have hc := Finset.card_le_card hsub
    rw [hcard, Fin.card_Iio] at hc
    omega

/-- **Identification of top-`p` and threshold projections**: whenever `A` has exact eigenvalue
count `#{i | θ ≤ hA.eigenvalues i} = p` (even in the presence of repeated eigenvalues away from
the cutoff), `hA.topRankProj p = hA.spectralThresholdProj θ`. -/
theorem IsHermitian.topRankProj_eq_spectralThresholdProj {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {p : ℕ} {θ : ℝ}
    (hcard : (Finset.univ.filter fun i : n ↦ θ ≤ hA.eigenvalues i).card = p) :
    hA.topRankProj p = hA.spectralThresholdProj θ := by
  classical
  have hcard₀ :
      (Finset.univ.filter fun j : Fin (Fintype.card n) ↦ θ ≤ hA.eigenvalues₀ j).card = p := by
    rw [← hcard]
    refine Finset.card_bij
      (fun j _ ↦ Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j)
      (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).injective h)
      (fun i hi ↦
        ⟨(Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i, ?_,
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).apply_symm_apply i⟩)
    · rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, by simpa only [hA.eigenvalues_apply_equivOfCardEq] using hj.2⟩
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [← hA.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply] using hi.2
  rw [hA.topRankProj_eq_conjStarAlgAut, hA.spectralThresholdProj_eq_cfc, IsHermitian.cfc]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Function.comp_apply]
    have hiff :
        θ ≤ hA.eigenvalues i ↔
          ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < p := by
      have h0 := antitone_le_iff_lt_card hA.eigenvalues₀_antitone hcard₀
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i)
      simpa only [← hA.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply] using h0
    by_cases hi : θ ≤ hA.eigenvalues i
    · have hi' : ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < p :=
        hiff.mp hi
      simp [hi, hi']
    · have hi' :
          ¬ (((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < p) :=
        mt hiff.mpr hi
      simp [hi, hi']
  · simp [diagonal_apply_ne _ hij]

section RankIdentification

open scoped Matrix.Norms.Frobenius

/-- **Rank preservation for threshold `1 / 2` projection**: if `A.rank ≤ p` and the Frobenius
deviation from idempotence satisfies `|re Tr(A) - p| + 2 * √p * ‖A * A - A‖_F < 1`, then
`hA.spectralThresholdProj (1 / 2)` has rank `p`. -/
theorem IsHermitian.rank_spectralThresholdProj_half_eq_of_rank_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {p : ℕ} (hrank : A.rank ≤ p)
    (hclose : |RCLike.re A.trace - (p : ℝ)| + 2 * Real.sqrt (p : ℝ) * ‖A * A - A‖ < 1) :
    (hA.spectralThresholdProj (1 / 2)).rank = p := by
  let P := hA.spectralThresholdProj (1 / 2)
  have htr_diff : |RCLike.re P.trace - RCLike.re A.trace| ≤
      2 * Real.sqrt (p : ℝ) * ‖A * A - A‖ := by
    rw [← map_sub, ← trace_sub]
    refine hA.re_trace_spectralThresholdProj_half_sub_le.trans ?_
    have hsq : Real.sqrt (A.rank : ℝ) ≤ Real.sqrt (p : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hrank)
    gcongr
  have hP_rank : RCLike.re P.trace = (P.rank : ℝ) :=
    isStarProjection_re_trace_eq_rank (hA.isStarProjection_spectralThresholdProj (1 / 2))
  have hlt1 : |(P.rank : ℝ) - (p : ℝ)| < 1 := by
    calc |(P.rank : ℝ) - (p : ℝ)|
        = |RCLike.re P.trace - (p : ℝ)| := by rw [hP_rank]
      _ ≤ |RCLike.re P.trace - RCLike.re A.trace| + |RCLike.re A.trace - (p : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ 2 * Real.sqrt (p : ℝ) * ‖A * A - A‖ + |RCLike.re A.trace - (p : ℝ)| := by gcongr
      _ < 1 := by linarith
  have hint : |(P.rank : ℤ) - (p : ℤ)| < 1 := by exact_mod_cast hlt1
  have hz : (P.rank : ℤ) - (p : ℤ) = 0 := Int.abs_lt_one_iff.mp hint
  exact Nat.cast_injective (R := ℤ) (sub_eq_zero.mp hz)

/-- Under `A.rank ≤ p` and `|re Tr(A) - p| + 2 * √p * ‖A * A - A‖_F < 1`, the top-`p` truncation
`hA.topRankProj p` coincides with `hA.spectralThresholdProj (1 / 2)`. -/
theorem IsHermitian.topRankProj_eq_spectralThresholdProj_half_of_rank_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {p : ℕ} (hrank : A.rank ≤ p)
    (hclose : |RCLike.re A.trace - (p : ℝ)| + 2 * Real.sqrt (p : ℝ) * ‖A * A - A‖ < 1) :
    hA.topRankProj p = hA.spectralThresholdProj (1 / 2) := by
  apply hA.topRankProj_eq_spectralThresholdProj
  rw [← hA.rank_spectralThresholdProj]
  exact hA.rank_spectralThresholdProj_half_eq_of_rank_le hrank hclose

/-- **Frobenius spectral-rounding error for top-`p` truncation**: under `A.rank ≤ p` and
`|re Tr(A) - p| + 2 * √p * ‖A * A - A‖_F < 1`,
`‖hA.topRankProj p - A‖_F ≤ 2 * ‖A * A - A‖_F`. -/
theorem IsHermitian.frobenius_norm_topRankProj_sub_le_of_rank_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {p : ℕ} (hrank : A.rank ≤ p)
    (hclose : |RCLike.re A.trace - (p : ℝ)| + 2 * Real.sqrt (p : ℝ) * ‖A * A - A‖ < 1) :
    ‖hA.topRankProj p - A‖ ≤ 2 * ‖A * A - A‖ := by
  rw [hA.topRankProj_eq_spectralThresholdProj_half_of_rank_le hrank hclose]
  exact hA.frobenius_norm_spectralThresholdProj_half_sub_le

/-- **Entrywise Frobenius spectral-rounding error for top-`p` truncation**:
`‖(hA.topRankProj p - A) i j‖ ≤ 2 * ‖A * A - A‖_F`. -/
theorem IsHermitian.norm_apply_topRankProj_sub_le_of_rank_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {p : ℕ} (hrank : A.rank ≤ p)
    (hclose : |RCLike.re A.trace - (p : ℝ)| + 2 * Real.sqrt (p : ℝ) * ‖A * A - A‖ < 1)
    (i j : n) :
    ‖(hA.topRankProj p - A) i j‖ ≤ 2 * ‖A * A - A‖ :=
  (norm_apply_le_frobenius_norm _ i j).trans
    (hA.frobenius_norm_topRankProj_sub_le_of_rank_le hrank hclose)

end RankIdentification

end TopRankProj

/-! ### 5. Matrix Diagonal Reciprocal Perturbation and Concrete `Fin 2` Witness -/

section ReciprocalAndWitness

/-- Exact reciprocal perturbation identity for nonzero real numbers. -/
theorem abs_inv_sub_inv_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    |a⁻¹ - b⁻¹| = |a - b| / (|a| * |b|) := by
  rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ ha hb, one_mul, mul_one,
    abs_div, abs_mul, abs_sub_comm]

open scoped Matrix.Norms.Frobenius

/-- **Diagonal reciprocal perturbation for Frobenius-close matrices**: for real matrices `M` and
`N`, if `0 < N i i` and `‖M - N‖_F ≤ N i i / 2`, then
`|(M i i)⁻¹ - (N i i)⁻¹| ≤ 2 * |(M - N) i i| / (N i i) ^ 2`. -/
theorem abs_diag_inv_sub_inv_le_of_frobenius_le {n : Type*} [Fintype n]
    {M N : Matrix n n ℝ} (i : n) (hN : 0 < N i i) (hclose : ‖M - N‖ ≤ N i i / 2) :
    |(M i i)⁻¹ - (N i i)⁻¹| ≤ 2 * |(M - N) i i| / (N i i) ^ 2 := by
  have hsub : |M i i - N i i| ≤ N i i / 2 :=
    (abs_diag_le_frobenius_norm (M - N) i).trans hclose
  have hM_ge : N i i / 2 ≤ M i i := by linarith [(abs_le.mp hsub).1]
  have hM : 0 < M i i := lt_of_lt_of_le (half_pos hN) hM_ge
  rw [abs_inv_sub_inv_eq hM.ne' hN.ne', abs_of_pos hM, abs_of_pos hN,
    div_le_div_iff₀ (mul_pos hM hN) (sq_pos_of_pos hN)]
  have hprod : (N i i) ^ 2 ≤ 2 * (M i i * N i i) := by nlinarith
  have hmul : |M i i - N i i| * (N i i) ^ 2 ≤ |M i i - N i i| * (2 * (M i i * N i i)) :=
    mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
  change |M i i - N i i| * (N i i) ^ 2 ≤ 2 * |M i i - N i i| * (M i i * N i i)
  linarith

/-- **Diagonal reciprocal rounding error for top-`p` spectral truncation**: under `A.rank ≤ p`,
`|re Tr(A) - p| + 2 * √p * ‖A * A - A‖_F < 1`, `0 < A i i`, and `4 * ‖A * A - A‖_F ≤ A i i`,
`|((hA.topRankProj p) i i)⁻¹ - (A i i)⁻¹| ≤ 4 * ‖A * A - A‖_F / (A i i) ^ 2`. -/
theorem IsHermitian.abs_inv_diag_topRankProj_sub_le_of_rank_le {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {p : ℕ} (hrank : A.rank ≤ p)
    (hclose : |RCLike.re A.trace - (p : ℝ)| + 2 * Real.sqrt (p : ℝ) * ‖A * A - A‖ < 1)
    (i : n) (hAii : 0 < A i i) (hgap : 4 * ‖A * A - A‖ ≤ A i i) :
    |((hA.topRankProj p) i i)⁻¹ - (A i i)⁻¹| ≤ 4 * ‖A * A - A‖ / (A i i) ^ 2 := by
  have hfrob : ‖hA.topRankProj p - A‖ ≤ 2 * ‖A * A - A‖ :=
    hA.frobenius_norm_topRankProj_sub_le_of_rank_le hrank hclose
  have h1 := abs_diag_inv_sub_inv_le_of_frobenius_le i hAii (hfrob.trans (by linarith))
  have hdiag : |(hA.topRankProj p - A) i i| ≤ 2 * ‖A * A - A‖ := by
    simpa only [Real.norm_eq_abs] using
      hA.norm_apply_topRankProj_sub_le_of_rank_le hrank hclose i i
  refine h1.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Concrete `Fin 2` non-vacuity witness: `A = diag(9 / 10, 0)` has `A.rank = 1`,
`|re Tr(A) - 1| + 2 * √1 * ‖A * A - A‖_F = 7 / 25 < 1`,
`hA.topRankProj 1 = hA.spectralThresholdProj (1 / 2) = diag(1, 0) ≠ A`, and
`‖hA.topRankProj 1 - A‖_F = 1 / 10 ≤ 2 * ‖A * A - A‖_F = 9 / 50`. -/
theorem exists_spectralThresholdProj_half_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian),
      A.rank = 1 ∧
      |RCLike.re A.trace - (1 : ℝ)| + 2 * Real.sqrt (1 : ℝ) * ‖A * A - A‖ < 1 ∧
      hA.topRankProj 1 = hA.spectralThresholdProj (1 / 2) ∧
      hA.topRankProj 1 ≠ A ∧
      ‖hA.topRankProj 1 - A‖ = (1 / 10 : ℝ) ∧
      ‖hA.topRankProj 1 - A‖ ≤ 2 * ‖A * A - A‖ := by
  let d : Fin 2 → ℝ := ![9 / 10, 0]
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hA : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hA_sq : A * A - A = diagonal (fun i : Fin 2 ↦ d i ^ 2 - d i) := by
    rw [diagonal_mul_diagonal, diagonal_sub]
    congr 1; funext i; ring
  have hnorm_sq : ‖A * A - A‖ = (9 / 100 : ℝ) := by
    rw [hA_sq, frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin 2, ‖d i ^ 2 - d i‖ ^ 2 = (9 / 100 : ℝ) ^ 2 := by
      simp [d, Fin.sum_univ_two]; norm_num
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have htr : RCLike.re A.trace = (9 / 10 : ℝ) := by
    simp [A, d]
  have hclose :
      |RCLike.re A.trace - ((1 : ℕ) : ℝ)| + 2 * Real.sqrt ((1 : ℕ) : ℝ) * ‖A * A - A‖ < 1 := by
    rw [htr, hnorm_sq]
    norm_num
  have hrank : A.rank = 1 := by
    let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have he0 : e0 ≠ 0 := fun h0 ↦ by simpa [e0] using congrFun h0 0
    have hrange : LinearMap.range A.mulVecLin = Submodule.span ℝ {e0} := by
      refine le_antisymm ?_ ?_
      · rintro y ⟨v, rfl⟩
        have hv : A *ᵥ v = ((9 / 10 : ℝ) * v 0) • e0 := by
          ext i; fin_cases i <;> simp [A, d, e0, mulVec_diagonal]
        rw [Matrix.mulVecLin_apply, hv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨(10 / 9 : ℝ) • e0, ?_⟩
        ext i; fin_cases i <;> simp [A, d, e0, mulVec_diagonal]
    rw [Matrix.rank, hrange, finrank_span_singleton he0]
  have hid : hA.topRankProj 1 = hA.spectralThresholdProj (1 / 2) :=
    hA.topRankProj_eq_spectralThresholdProj_half_of_rank_le hrank.le hclose
  have hP_diag : hA.spectralThresholdProj (1 / 2) =
      diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
    rw [hA.spectralThresholdProj_def]
    refine toEuclideanLin.injective ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun k ↦ ?_)
    have heig (μ : ℝ) (hμ : d k = μ) :
        toEuclideanLin A (EuclideanSpace.basisFun (Fin 2) ℝ k) =
          μ • EuclideanSpace.basisFun (Fin 2) ℝ k := by
      subst hμ; ext j
      simp only [A, toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      by_cases hjk : j = k <;> simp [hjk]
    simp only [OrthonormalBasis.coe_toBasis]
    fin_cases k
    · rw [hA.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (heig (9 / 10 : ℝ) (by simp [d]))]
      have hmem : (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (9 / 10 : ℝ) = 1 :=
        Set.indicator_of_mem (show (1 / 2 : ℝ) ≤ 9 / 10 by norm_num) _
      erw [hmem]
      ext j
      fin_cases j <;> simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.basisFun_apply]
    · rw [hA.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (heig (0 : ℝ) (by simp [d]))]
      have hnot : (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (0 : ℝ) = 0 :=
        Set.indicator_of_notMem (show ¬ (1 / 2 : ℝ) ≤ 0 by norm_num) _
      erw [hnot]
      ext j
      fin_cases j <;> simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.basisFun_apply]
  have hne : hA.topRankProj 1 ≠ A := by
    rw [hid, hP_diag]
    intro heq
    have := congrFun (congrFun heq 0) 0
    dsimp [A, d] at this
    norm_num at this
  have hnorm_P : ‖hA.topRankProj 1 - A‖ = (1 / 10 : ℝ) := by
    rw [hid, hP_diag, diagonal_sub, frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin 2, ‖(if i = 0 then (1 : ℝ) else 0) - d i‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      simp [d, Fin.sum_univ_two]; norm_num
    rw [hsum, Real.sqrt_sq (by norm_num)]
  exact ⟨A, hA, hrank, by simpa using hclose, hid, hne, hnorm_P,
    by simpa using hA.frobenius_norm_topRankProj_sub_le_of_rank_le hrank.le hclose⟩

end ReciprocalAndWitness

end Matrix
