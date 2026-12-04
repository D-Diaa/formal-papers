module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.GaussianOSE
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.LinearAlgebra.Matrix.GramCauchySchwarz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Chebyshev

/-!
# Concentration for Gaussian and Leverage-Score Matrix Sketching

Non-asymptotic subspace-embedding sample complexity, approximate matrix multiplication (AMM)
second-moment and Chebyshev bounds, and Frobenius-norm preservation for Gaussian sketching
(`Matrix.scaledGaussianMatrixMeasure`) and leverage-score row-subsampling sketches
(`Matrix.rowSubsampleSketch` under `Matrix.leverageScoreProductMeasure`):

1. **Scaled Gaussian matrix distribution bridges (`namespace Matrix`)**: exact agreement
   `Matrix.scaledGaussianMatrixMeasure s m = TauCeti.Probability.scaledGaussianMatrix s m (√s)⁻¹`,
   zero-row Dirac evaluation `Matrix.scaledGaussianMatrixMeasure_zero`, and entrywise i.i.d.
   `N(0, s⁻¹)` pushforward `Matrix.measurePreserving_entry_scaledGaussianMatrixMeasure`.
2. **Gaussian subspace embedding (`O((d + log(2 / δ)) / ε²)`)**: deterministic single-net
   spectral-norm bound for symmetric matrices and high-probability `(1 ± ε)` subspace embedding on
   `range A` for any `A ∈ ℝ^{m × d}` and general `0 < δ` (`1 ≤ s`).
3. **Gaussian four-factor moments, AMM, and Frobenius norm preservation**: exact four-factor
   Gaussian inner-product moment identity, expected squared Frobenius AMM error
   `≤ (2 / s) ‖A‖_F² ‖B‖_F²`, Chebyshev bounds at `s ≥ 2 / (ε² δ)`, and Frobenius preservation.
4. **Leverage-score AMM and subspace-embedding lifting (`namespace Matrix`)**: expected squared
   Frobenius AMM error `≤ (1 / s) ‖Q‖_F² ‖B‖_F²` with `‖Q‖_F² = |r|`, Chebyshev bounds at
   `s ≥ 1 / (ε² δ)`, and lifting `probReal_leverageScore_subspaceEmbedding_of_ge_log_rank` to
   `Matrix.IsSubspaceEmbedding`.
5. **Concrete `Fin 2` witnesses**: positive non-vacuity and boundary witnesses.

## Main declarations

* `Matrix.scaledGaussianMatrixMeasure_eq_scaledGaussianMatrix`,
  `Matrix.scaledGaussianMatrixMeasure_zero`,
  `Matrix.measurePreserving_entry_scaledGaussianMatrixMeasure`.
* `Matrix.IsHermitian.opNorm_toEuclideanLin_le_of_isCover_sphere`,
  `Matrix.probReal_scaledGaussianMatrixMeasure_subspaceEmbedding`.
* `ProbabilityTheory.integral_sq_sum_mul_sq_sum_pi_gaussianReal`,
  `Matrix.integral_frobenius_norm_sq_scaledGaussianMatrixMeasure_amm_eq`,
  `Matrix.integral_frobenius_norm_sq_scaledGaussianMatrixMeasure_amm_le`,
  `Matrix.probReal_scaledGaussianMatrixMeasure_amm_gt_le`,
  `Matrix.probReal_scaledGaussianMatrixMeasure_amm_ge_le`,
  `Matrix.probReal_scaledGaussianMatrixMeasure_amm_le_ge`,
  `Matrix.probReal_scaledGaussianMatrixMeasure_amm_lt_ge`,
  `Matrix.integral_sq_frobenius_norm_sq_scaledGaussianMatrixMeasure_sub_eq`,
  `Matrix.integral_sq_frobenius_norm_sq_scaledGaussianMatrixMeasure_sub_le`,
  `Matrix.probReal_scaledGaussianMatrixMeasure_frobenius_norm_sq_ge`.
* `Matrix.frobenius_norm_sq_eq_card_of_conjTranspose_mul_self`,
  `Matrix.integral_frobenius_norm_sq_leverageScore_amm_le`,
  `Matrix.probReal_leverageScore_amm_gt_le`, `Matrix.probReal_leverageScore_amm_ge_le`,
  `Matrix.probReal_leverageScore_amm_le_ge`, `Matrix.probReal_leverageScore_amm_lt_ge`,
  `Matrix.probReal_leverageScore_subspaceEmbedding_of_ge_log_rank`,
  `Matrix.probReal_leverageScore_subspaceEmbedding_of_ge_log_of_rank`.
* `Matrix.exists_fin_two_scaledGaussianMatrixMeasure_amm_witness`,
  `Matrix.exists_fin_two_scaledGaussianMatrixMeasure_subspaceEmbedding_witness`,
  `Matrix.not_isSubspaceEmbedding_scaledGaussianMatrixMeasure_zero_rows`,
  `Matrix.exists_fin_two_leverageScore_amm_witness`,
  `Matrix.exists_fin_two_leverageScore_subspaceEmbedding_witness`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Scaled Gaussian Sketching Measure Bridges and Entrywise Characterization -/

namespace Matrix
section ScaledGaussianMatrixMeasure

private lemma measurePreserving_rows_stdGaussianMatrix (s m : ℕ) :
    MeasurePreserving (fun G : Matrix (Fin s) (Fin m) ℝ ↦ fun i j ↦ G i j)
      (TauCeti.Probability.stdGaussianMatrix s m) (jlGaussianMatrixMeasure s m) := by
  let e : (i : Fin s) × Fin m ≃ Fin s × Fin m := Equiv.sigmaEquivProd (Fin s) (Fin m)
  have h1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix s m
  have h2 := measurePreserving_piCongrLeft (fun _ : (i : Fin s) × Fin m ↦ gaussianReal 0 1) e.symm
  have h3 := TauCeti.measurePreserving_piCurry (fun (_ : Fin s) (_ : Fin m) ↦ gaussianReal 0 1)
  rw [jlGaussianMatrixMeasure_def]
  exact ((h3.comp h2).comp h1).congr (by fun_prop) (ae_of_all _ fun _ ↦ rfl)

/-- **Bridge between `Matrix.scaledGaussianMatrixMeasure` and
`TauCeti.Probability.scaledGaussianMatrix`**: pushing forward `jlGaussianMatrixMeasure s m` by
`Matrix.gaussianScaledMatrix s m` coincides with scaling `TauCeti.Probability.stdGaussianMatrix s m`
by `(√(s : ℝ))⁻¹`. -/
theorem scaledGaussianMatrixMeasure_eq_scaledGaussianMatrix (s m : ℕ) :
    scaledGaussianMatrixMeasure s m =
      TauCeti.Probability.scaledGaussianMatrix s m (√(s : ℝ))⁻¹ := by
  have hmp := measurePreserving_rows_stdGaussianMatrix s m
  rw [scaledGaussianMatrixMeasure_def, ← hmp.map_eq,
    Measure.map_map (measurable_gaussianScaledMatrix s m) hmp.measurable,
    TauCeti.Probability.scaledGaussianMatrix_def]
  congr 1
  ext G i j
  simp [gaussianScaledMatrix_apply]

/-- With `0` sketch rows, `Matrix.scaledGaussianMatrixMeasure 0 m` is the Dirac mass at `0`. -/
@[simp, grind =]
theorem scaledGaussianMatrixMeasure_zero (m : ℕ) :
    scaledGaussianMatrixMeasure 0 m = Measure.dirac 0 := by
  simp [scaledGaussianMatrixMeasure_eq_scaledGaussianMatrix]

/-- **Entrywise i.i.d. `N(0, s⁻¹)` characterization**: for `0 < s`, reading the entries of a
random matrix `S ~ Matrix.scaledGaussianMatrixMeasure s m` pushes forward to the product of `s * m`
i.i.d. `gaussianReal 0 (s : ℝ≥0)⁻¹` laws. -/
theorem measurePreserving_entry_scaledGaussianMatrixMeasure {s : ℕ} (hs : 0 < s) (m : ℕ) :
    MeasurePreserving (fun S : Matrix (Fin s) (Fin m) ℝ ↦ fun p : Fin s × Fin m ↦ S p.1 p.2)
      (scaledGaussianMatrixMeasure s m)
      (Measure.pi fun _ : Fin s × Fin m ↦ gaussianReal 0 (s : ℝ≥0)⁻¹) := by
  have hs_nn : 0 ≤ (s : ℝ) := (Nat.cast_pos.mpr hs).le
  have hvar : NNReal.mk (((√(s : ℝ))⁻¹) ^ 2) (sq_nonneg _) * 1 = (s : ℝ≥0)⁻¹ :=
    NNReal.coe_injective (by simp [inv_pow, Real.sq_sqrt hs_nn])
  have hcoord : MeasurePreserving (fun x : ℝ ↦ (√(s : ℝ))⁻¹ * x)
      (gaussianReal 0 1) (gaussianReal 0 (s : ℝ≥0)⁻¹) :=
    ⟨(continuous_const_mul _).measurable, by rw [gaussianReal_map_const_mul, mul_zero, hvar]⟩
  have hstd := (measurePreserving_pi (fun _ : Fin s × Fin m ↦ gaussianReal 0 1)
    (fun _ : Fin s × Fin m ↦ gaussianReal 0 (s : ℝ≥0)⁻¹) fun _ ↦ hcoord).comp
      (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix s m)
  rw [scaledGaussianMatrixMeasure_eq_scaledGaussianMatrix,
    TauCeti.Probability.scaledGaussianMatrix_def]
  have hmeas : Measurable (fun S : Matrix (Fin s) (Fin m) ℝ ↦ fun p : Fin s × Fin m ↦ S p.1 p.2) :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  refine ⟨hmeas, ?_⟩
  rw [Measure.map_map hmeas (continuous_const_smul _).measurable]
  simpa [Function.comp_def, smul_eq_mul] using hstd.map_eq

end ScaledGaussianMatrixMeasure

/-! ### 2. Symmetric Sphere-Net Helper and Gaussian Subspace Embeddings -/

section SymmetricNet
open scoped Matrix.Norms.L2Operator

private lemma isHermitian_opNorm_eq_norm_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    ‖B.toEuclideanLin.toContinuousLinearMap‖ = ‖hB.eigenvalues‖ := by
  have h1 : ‖B‖ = ‖B.toEuclideanLin.toContinuousLinearMap‖ := Matrix.l2_opNorm_def B
  rw [← h1, hB.l2_opNorm_eq_norm_eigenvalues]

/-- **Symmetric single-net operator-norm bound.** If `B : Matrix ι ι ℝ` is symmetric
(`B.IsHermitian`) and `N ⊆ sphere 0 1` is an `η`-net (`η < 1 / 2`) of the unit sphere on which
`|⟪u, B u⟫_ℝ| ≤ M` (`0 ≤ M`), then
`‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ (1 - 2 * η)⁻¹ * M`. -/
theorem IsHermitian.opNorm_toEuclideanLin_le_of_isCover_sphere {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {η : ℝ≥0} (hη : η < (1 / 2 : ℝ≥0))
    {N : Set (EuclideanSpace ℝ ι)} {M : ℝ} (hM0 : 0 ≤ M)
    (hN : N ⊆ Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
    (hcover : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) N)
    (hM : ∀ u ∈ N, |⟪u, B.toEuclideanLin u⟫_ℝ| ≤ M) :
    ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ (1 - 2 * (η : ℝ))⁻¹ * M := by
  have hη_lt : (η : ℝ) < 1 / 2 := by exact_mod_cast hη
  have hden : 0 < 1 - 2 * (η : ℝ) := by linarith
  rcases isEmpty_or_nonempty ι with _ | _
  · have hzero : B.toEuclideanLin.toContinuousLinearMap = 0 := by ext v i; exact isEmptyElim i
    rw [hzero, norm_zero]; positivity
  · set T := B.toEuclideanLin.toContinuousLinearMap
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : ι ↦ |hB.eigenvalues i|)
    have hnorm_att : ‖T‖ = |hB.eigenvalues i₀| := by
      rw [isHermitian_opNorm_eq_norm_eigenvalues hB]
      refine le_antisymm ?_ (by simpa [Real.norm_eq_abs] using norm_le_pi_norm hB.eigenvalues i₀)
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_
      simpa [Real.norm_eq_abs] using
        (Finset.le_sup' (fun j : ι ↦ |hB.eigenvalues j|) (Finset.mem_univ i)).trans_eq hi₀
    let v : EuclideanSpace ℝ ι := hB.eigenvectorBasis i₀
    have hv : ‖v‖ = 1 := hB.eigenvectorBasis.norm_eq_one i₀
    have hv_inner : |⟪v, T v⟫_ℝ| = ‖T‖ := by
      have hTv : T v = hB.eigenvalues i₀ • v := WithLp.ofLp_injective 2 <| by
        simpa only [T, LinearMap.coe_toContinuousLinearMap', toEuclideanLin, toLpLin_apply,
          WithLp.ofLp_smul, v] using hB.mulVec_eigenvectorBasis i₀
      rw [hTv, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, hnorm_att]
    obtain ⟨u, huN, hvu⟩ := hcover.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hv)
    have herr := T.abs_real_inner_sub_le hv.le (mem_sphere_zero_iff_norm.mp (hN huN)).le hvu hvu
    have htri : |⟪v, T v⟫_ℝ| ≤ |⟪u, T u⟫_ℝ| + |⟪v, T v⟫_ℝ - ⟪u, T u⟫_ℝ| := by
      linarith [abs_sub_abs_le_abs_sub ⟪v, T v⟫_ℝ ⟪u, T u⟫_ℝ]
    have hle_M : |⟪u, T u⟫_ℝ| ≤ M := hM u huN
    exact (le_inv_mul_iff₀ hden).mpr (by rw [hv_inner] at htri; linarith)

end SymmetricNet

section GaussianSubspaceEmbedding

private lemma norm_sq_toEuclideanLin_eq_of_transpose_mul_self {m ρ : ℕ}
    {U : Matrix (Fin m) (Fin ρ) ℝ} (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ (Fin ρ)) :
    ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h1 := U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) x
  rw [show Uᴴ * (1 : Matrix (Fin m) (Fin m) ℝ) * U = 1 by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU] at h1
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq] using h1

private lemma exists_orthonormalCols_range_ge_of_rank {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    ∃ U : Matrix (Fin m) (Fin A.rank) ℝ,
      Uᵀ * U = 1 ∧ LinearMap.range A.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin := by
  obtain ⟨D, hD⟩ := Matrix.exists_orderedThinSVD A
  have hr_min : A.rank ≤ min m d :=
    le_min (by simpa [Fintype.card_fin] using A.rank_le_card_height)
      (by simpa [Fintype.card_fin] using A.rank_le_card_width)
  let U : Matrix (Fin m) (Fin A.rank) ℝ := D.U.submatrix id (Fin.castLE hr_min)
  refine ⟨U, ?_, ?_⟩
  · ext a b
    simpa only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (Fin.castLE_injective hr_min).eq_iff] using
      congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hD.1.1)
        (Fin.castLE hr_min a)) (Fin.castLE hr_min b)
  · rintro _ ⟨x, rfl⟩
    let w : EuclideanSpace ℝ (Fin (min m d)) := (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin x
    refine ⟨WithLp.toLp 2 fun k : Fin A.rank ↦ w (Fin.castLE hr_min k),
      WithLp.ofLp_injective 2 <| by
        ext i
        have hA_eq : A = D.U * (Matrix.diagonal D.s * D.Vᵀ) := by
          rw [hD.1.2.2.2, Matrix.CompactSVD.eval_def, Matrix.mul_assoc]
        have hAx : (A.toEuclideanLin x).ofLp i = ∑ k : Fin (min m d), D.U i k * w.ofLp k := by
          rw [show A.toEuclideanLin x = D.U.toEuclideanLin w by
            simp [w, hA_eq, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]]
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        have hzero : ∀ k : Fin (min m d), A.rank ≤ (k : ℕ) → w.ofLp k = 0 := fun k hk ↦ by
          have hsk : D.s k = 0 := le_antisymm (le_of_not_gt fun hpos ↦
            (not_le_of_gt ((hD.singularValues_pos_iff_lt_rank k).mp hpos)) hk) (hD.1.2.2.1 k)
          simp [w, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hsk]
        rw [hAx]; symm
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hr_min))
            (Finset.subset_univ _) fun k _ hk ↦ by
          have hk_ge : A.rank ≤ (k : ℕ) := by
            by_contra hlt
            exact hk (Finset.mem_image.mpr ⟨⟨k.1, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hzero k hk_ge],
          Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hr_min h)]
        simp [U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]⟩

private lemma isSubspaceEmbedding_of_net_bound {s m ρ : ℕ}
    {U : Matrix (Fin m) (Fin ρ) ℝ} (hU : Uᵀ * U = 1)
    {N : Finset (EuclideanSpace ℝ (Fin ρ))}
    (hN_sub : (N : Set (EuclideanSpace ℝ (Fin ρ))) ⊆ Metric.sphere 0 1)
    (hN_cov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ (Fin ρ)) 1) N)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {S : Matrix (Fin s) (Fin m) ℝ}
    (hnet : ∀ u ∈ N, (1 - ε / 2) * ‖u‖ ^ 2 ≤ ‖(S * U).toEuclideanLin u‖ ^ 2 ∧
      ‖(S * U).toEuclideanLin u‖ ^ 2 ≤ (1 + ε / 2) * ‖u‖ ^ 2) :
    S.IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε := by
  let B : Matrix (Fin ρ) (Fin ρ) ℝ := (S * U)ᵀ * (S * U) - 1
  have hB_herm : B.IsHermitian :=
    (show ((S * U)ᵀ * (S * U)).IsHermitian by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self (S * U)).sub Matrix.isHermitian_one
  have hquad (v : EuclideanSpace ℝ (Fin ρ)) :
      ⟪v, B.toEuclideanLin v⟫_ℝ = ‖(S * U).toEuclideanLin v‖ ^ 2 - ‖v‖ ^ 2 := by
    have hinner := (S * U).inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin s) (Fin s) ℝ) v
    rw [Matrix.mul_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, Matrix.conjTranspose_eq_transpose_of_trivial] at hinner
    simp only [B, Matrix.toEuclideanLin, map_sub, Matrix.toLpLin_one, LinearMap.sub_apply,
      LinearMap.id_apply, inner_sub_right, real_inner_self_eq_norm_sq]
    exact congrArg (· - ‖v‖ ^ 2) hinner.symm
  have hB_op : ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ ε := by
    refine (hB_herm.opNorm_toEuclideanLin_le_of_isCover_sphere (η := (1 / 4 : ℝ≥0))
      (M := ε / 2) (by norm_num) (by positivity) hN_sub hN_cov fun u hu ↦ ?_).trans_eq
      (by norm_num; ring)
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub hu)
    obtain ⟨hlo, hhi⟩ := hnet u (Finset.mem_coe.mp hu)
    rw [hu_norm, one_pow, mul_one] at hlo hhi; rw [hquad u, hu_norm, one_pow]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Matrix.isSubspaceEmbedding_iff]; refine ⟨hε0.le, hε1, ?_⟩; rintro _ ⟨x, rfl⟩
  have hdiff : |‖(S * U).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2| ≤ ε * ‖x‖ ^ 2 := by
    rw [← hquad x]
    exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (B.toEuclideanLin.toContinuousLinearMap.le_opNorm x) (norm_nonneg x))).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB_op (norm_nonneg x))
        (norm_nonneg x)).trans_eq (by ring))
  rw [norm_sq_toEuclideanLin_eq_of_transpose_mul_self hU x,
    show S.toEuclideanLin (U.toEuclideanLin x) = (S * U).toEuclideanLin x by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]]
  exact ⟨by linarith [(abs_le.mp hdiff).1], by linarith [(abs_le.mp hdiff).2]⟩

private lemma continuous_norm_sq_mul_toEuclideanLin {s m ρ : ℕ}
    (U : Matrix (Fin m) (Fin ρ) ℝ) (u : EuclideanSpace ℝ (Fin ρ)) :
    Continuous (fun S : Matrix (Fin s) (Fin m) ℝ ↦ ‖(S * U).toEuclideanLin u‖ ^ 2) := by
  rw [show (fun S : Matrix (Fin s) (Fin m) ℝ ↦ ‖(S * U).toEuclideanLin u‖ ^ 2) =
      fun S ↦ ∑ i : Fin s, (∑ j : Fin ρ, (S * U) i j * u.ofLp j) ^ 2 by
    funext S; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  have hcont (i : Fin s) (j : Fin ρ) :
      Continuous (fun S : Matrix (Fin s) (Fin m) ℝ ↦ (S * U) i j) :=
    (continuous_id.matrix_mul continuous_const).matrix_elem i j
  fun_prop

/-- **Gaussian subspace embedding sample complexity (`O((d + log(2 / δ)) / ε²)`)**: for any
`A : Matrix (Fin m) (Fin d) ℝ`, `0 < ε < 1`, `0 < δ`, `1 ≤ s`, and
`24 * ((d : ℝ) * Real.log 9 + Real.log (2 / δ)) / ε ^ 2 ≤ s`, a random Gaussian sketching matrix
`S ~ Matrix.scaledGaussianMatrixMeasure s m` is an `ε`-subspace embedding of
`LinearMap.range A.toEuclideanLin` with probability at least `1 - δ`. -/
theorem probReal_scaledGaussianMatrixMeasure_subspaceEmbedding {m d s : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hs1 : 1 ≤ s)
    (hs_ge : 24 * ((d : ℝ) * Real.log 9 + Real.log (2 / δ)) / ε ^ 2 ≤ (s : ℝ)) :
    1 - δ ≤ (scaledGaussianMatrixMeasure s m).real
      {S : Matrix (Fin s) (Fin m) ℝ |
        S.IsSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε} := by
  classical
  by_cases hr0 : A.rank = 0
  · have hbot : LinearMap.range A.toEuclideanLin = ⊥ := by
      rw [← Submodule.finrank_eq_zero, ← A.rank_eq_finrank_range_toEuclideanLin]; exact hr0
    rw [show {S : Matrix (Fin s) (Fin m) ℝ |
        S.IsSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε} = Set.univ by
      ext S; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Matrix.isSubspaceEmbedding_iff,
        hbot, Submodule.mem_bot]
      exact ⟨hε0.le, hε1, fun y hy ↦ by rw [hy]; simp⟩, probReal_univ]; linarith
  · have hr_le_d : A.rank ≤ d := by simpa [Fintype.card_fin] using A.rank_le_card_width
    obtain ⟨U, hU_orth, hAU⟩ := exists_orthonormalCols_range_ge_of_rank A
    obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
      exists_finset_isCover_sphere_euclideanSpace A.rank (η := (1 / 4 : ℝ≥0)) (by norm_num)
    rw [show (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) = 9 by norm_num] at hN_card
    let η : ℝ := ε / 2
    have hη0 : 0 < η := by dsimp [η]; positivity
    have hη1 : η < 1 := by dsimp [η]; linarith
    let bad : EuclideanSpace ℝ (Fin A.rank) → Set (Matrix (Fin s) (Fin m) ℝ) := fun u ↦
      {S | ‖(S * U).toEuclideanLin u‖ ^ 2 < (1 - η) * ‖u‖ ^ 2 ∨
        (1 + η) * ‖u‖ ^ 2 < ‖(S * U).toEuclideanLin u‖ ^ 2}
    let G : Set (Matrix (Fin s) (Fin m) ℝ) :=
      ⋂ u ∈ N, {S | (1 - η) * ‖u‖ ^ 2 ≤ ‖(S * U).toEuclideanLin u‖ ^ 2 ∧
        ‖(S * U).toEuclideanLin u‖ ^ 2 ≤ (1 + η) * ‖u‖ ^ 2}
    have hG_meas : MeasurableSet G := Finset.measurableSet_biInter N fun u _ ↦
      (measurableSet_le measurable_const
        (continuous_norm_sq_mul_toEuclideanLin U u).measurable).inter
        (measurableSet_le (continuous_norm_sq_mul_toEuclideanLin U u).measurable measurable_const)
    have hG_sub : G ⊆ {S : Matrix (Fin s) (Fin m) ℝ |
        S.IsSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε} := fun S hS ↦ by
      simp only [G, Set.mem_iInter, Set.mem_ofPred_eq] at hS
      exact (isSubspaceEmbedding_of_net_bound hU_orth hN_sub hN_cov hε0 hε1
        (fun u hu ↦ hS u hu)).mono hAU
    let toRows : Matrix (Fin s) (Fin m) ℝ → (Fin s → Fin A.rank → ℝ) :=
      fun Gmat i j ↦ (Gmat * U) i j
    have hmp_rows : MeasurePreserving toRows
        (TauCeti.Probability.stdGaussianMatrix s m) (jlGaussianMatrixMeasure s A.rank) :=
      (measurePreserving_rows_stdGaussianMatrix s A.rank).comp
        (TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix hU_orth)
    have hbad_le (u : EuclideanSpace ℝ (Fin A.rank)) :
        (scaledGaussianMatrixMeasure s m).real (bad u) ≤
          2 * Real.exp (-(s : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
      let bad' : Set (Fin s → Fin A.rank → ℝ) :=
        {H | ‖gaussianProjectionLinearMap H u‖ ^ 2 < (1 - η) * ‖u‖ ^ 2 ∨
          (1 + η) * ‖u‖ ^ 2 < ‖gaussianProjectionLinearMap H u‖ ^ 2}
      have hcomm (Gmat : Matrix (Fin s) (Fin m) ℝ) :
          (((√(s : ℝ))⁻¹ • Gmat) * U).toEuclideanLin u =
            gaussianProjectionLinearMap (toRows Gmat) u := WithLp.ofLp_injective 2 <| by
        ext i; simp [Matrix.smul_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, toRows]
      have hbad'_meas : MeasurableSet bad' := by
        have hcont : Continuous (fun H : Fin s → Fin A.rank → ℝ ↦
            ‖gaussianProjectionLinearMap H u‖ ^ 2) := by
          rw [show (fun H : Fin s → Fin A.rank → ℝ ↦ ‖gaussianProjectionLinearMap H u‖ ^ 2) =
              fun H ↦ ∑ i : Fin s, ((1 / √(s : ℝ)) * ∑ j : Fin A.rank, H i j * u.ofLp j) ^ 2 by
            funext H; rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun i _ ↦ by
              simp [gaussianProjectionLinearMap_apply, mul_pow, sq_abs]]
          fun_prop
        exact (measurableSet_lt hcont.measurable measurable_const).union
          (measurableSet_lt measurable_const hcont.measurable)
      have hbad_meas : MeasurableSet (bad u) :=
        (measurableSet_lt (continuous_norm_sq_mul_toEuclideanLin U u).measurable
          measurable_const).union
          (measurableSet_lt measurable_const (continuous_norm_sq_mul_toEuclideanLin U u).measurable)
      rw [scaledGaussianMatrixMeasure_eq_scaledGaussianMatrix,
        TauCeti.Probability.scaledGaussianMatrix_def, Measure.real,
        Measure.map_apply (continuous_const_smul _).measurable hbad_meas,
        show (fun Gmat : Matrix (Fin s) (Fin m) ℝ ↦ (√(s : ℝ))⁻¹ • Gmat) ⁻¹' bad u =
          toRows ⁻¹' bad' by
          ext Gmat; simp only [Set.mem_preimage, bad, bad', Set.mem_ofPred_eq]; rw [hcomm Gmat],
        ← Measure.map_apply hmp_rows.measurable hbad'_meas, hmp_rows.map_eq]
      exact measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le hs1 hη0.le hη1 u
    have hexp_rate : ε ^ 2 / 24 ≤ (η ^ 2 / 2 - η ^ 3 / 3) / 2 := by
      dsimp [η]; linarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hε1.le)]
    have hGc_le : (scaledGaussianMatrixMeasure s m).real Gᶜ ≤ δ := by
      rw [show Gᶜ = ⋃ u ∈ N, bad u by
        ext S; simp only [G, bad, Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion,
          Set.mem_ofPred_eq, not_forall, not_and_or, not_le, exists_prop]]
      calc (scaledGaussianMatrixMeasure s m).real (⋃ u ∈ N, bad u)
          ≤ ∑ u ∈ N, (scaledGaussianMatrixMeasure s m).real (bad u) :=
            measureReal_biUnion_finset_le N bad
        _ ≤ ∑ _u ∈ N, (2 * Real.exp (-(s : ℝ) * ε ^ 2 / 24)) :=
            Finset.sum_le_sum fun u _ ↦ (hbad_le u).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (by nlinarith [show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s])) zero_le_two)
        _ = (N.card : ℝ) * (2 * Real.exp (-(s : ℝ) * ε ^ 2 / 24)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (9 : ℝ) ^ d * (2 * Real.exp (-(s : ℝ) * ε ^ 2 / 24)) :=
            mul_le_mul_of_nonneg_right (hN_card.trans
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hr_le_d)) (by positivity)
        _ = 2 * Real.exp ((d : ℝ) * Real.log 9 - (s : ℝ) * ε ^ 2 / 24) := by
            rw [show (9 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 9) by
              rw [mul_comm (d : ℝ) (Real.log 9), Real.exp_mul,
                Real.exp_log (by norm_num : (0 : ℝ) < 9), Real.rpow_natCast],
              mul_left_comm, ← Real.exp_add]
            congr 2; ring
        _ ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (by linarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp hs_ge])) zero_le_two
        _ = δ := by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]; ring
    have hG_prob : (scaledGaussianMatrixMeasure s m).real G =
        1 - (scaledGaussianMatrixMeasure s m).real Gᶜ := by
      rw [probReal_compl_eq_one_sub hG_meas]; ring
    exact (by linarith [hGc_le, hG_prob] : 1 - δ ≤ (scaledGaussianMatrixMeasure s m).real G).trans
      (measureReal_mono hG_sub)

end GaussianSubspaceEmbedding
end Matrix

/-! ### 3. Gaussian Four-Factor Moments, AMM, and Frobenius Preservation -/

namespace ProbabilityTheory
section GaussianMoments

private lemma chebyshev_norm_ge_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {Y : Ω → E}
    (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) {c_var M ε : ℝ}
    (hbound : ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ c_var * M ^ 2) (hM : 0 < M) (hε : 0 < ε) :
    μ.real {ω | ε * M ≤ ‖Y ω‖} ≤ c_var / ε ^ 2 := by
  have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hY (mul_pos hε hM)
  have hreal : μ.real {ω | ε * M ≤ ‖Y ω‖} ≤ (∫ ω, ‖Y ω‖ ^ 2 ∂μ) / (ε * M) ^ 2 := by
    rw [Measure.real]
    exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hcheb).trans
      (ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))).le
  exact hreal.trans <| (div_le_div_of_nonneg_right hbound (sq_nonneg _)).trans_eq
    (by field_simp [hM.ne', hε.ne'])

private lemma chebyshev_norm_gt_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {Y : Ω → E}
    (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) {c_var M ε : ℝ}
    (hbound : ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ c_var * M ^ 2)
    (hc : 0 ≤ c_var) (hM : 0 ≤ M) (hε : 0 < ε) :
    μ.real {ω | ε * M < ‖Y ω‖} ≤ c_var / ε ^ 2 := by
  rcases hM.eq_or_lt with rfl | hM_pos
  · simp only [zero_pow two_ne_zero, mul_zero] at hbound ⊢
    have hzero : (fun ω ↦ ‖Y ω‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hY).mp
        (le_antisymm hbound (integral_nonneg fun _ ↦ sq_nonneg _))
    rw [Filter.EventuallyEq, ae_iff] at hzero
    have hnull : μ {ω : Ω | 0 < ‖Y ω‖} = 0 :=
      measure_mono_null (fun ω hω ↦ pow_ne_zero 2 (Set.mem_ofPred_eq.mp hω).ne') hzero
    rw [Measure.real, hnull, ENNReal.toReal_zero]; positivity
  · exact (measureReal_mono fun _ hω ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hω)) :
      μ.real {ω | ε * M < ‖Y ω‖} ≤ μ.real {ω | ε * M ≤ ‖Y ω‖}).trans
      (chebyshev_norm_ge_le hY hbound hM_pos hε)

private lemma chebyshev_norm_le_ge {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {Y : Ω → E}
    (hYm : AEMeasurable (fun ω ↦ ‖Y ω‖) μ) (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ)
    {c_var M ε δ : ℝ} (hbound : ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ c_var * M ^ 2)
    (hc : 0 ≤ c_var) (hM : 0 ≤ M) (hε : 0 < ε) (hδ : c_var / ε ^ 2 ≤ δ) :
    1 - δ ≤ μ.real {ω | ‖Y ω‖ ≤ ε * M} := by
  rw [show {ω | ‖Y ω‖ ≤ ε * M} = {ω | ε * M < ‖Y ω‖}ᶜ by ext ω; simp [not_lt],
    probReal_compl_eq_one_sub₀ (nullMeasurableSet_lt aemeasurable_const hYm)]
  linarith [chebyshev_norm_gt_le hY hbound hc hM hε]

private lemma chebyshev_norm_lt_ge {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {Y : Ω → E}
    (hYm : AEMeasurable (fun ω ↦ ‖Y ω‖) μ) (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ)
    {c_var M ε δ : ℝ} (hbound : ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ c_var * M ^ 2)
    (hM : 0 < M) (hε : 0 < ε) (hδ : c_var / ε ^ 2 ≤ δ) :
    1 - δ ≤ μ.real {ω | ‖Y ω‖ < ε * M} := by
  rw [show {ω | ‖Y ω‖ < ε * M} = {ω | ε * M ≤ ‖Y ω‖}ᶜ by ext ω; simp [not_le],
    probReal_compl_eq_one_sub₀ (nullMeasurableSet_le aemeasurable_const hYm)]
  linarith [chebyshev_norm_ge_le hY hbound hM hε]

private lemma div_mul_sq_le_of_div_le {c ε δ : ℝ} {s : ℕ} (hc : 0 < c) (hε : 0 < ε)
    (hδ : 0 < δ) (hs : c / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    0 < s ∧ (c / (s : ℝ)) / ε ^ 2 ≤ δ := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs
  refine ⟨Nat.cast_pos.mp hs_pos, ?_⟩
  have h1 := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * δ)).mp hs
  rw [div_div, div_le_iff₀ (by positivity : 0 < (s : ℝ) * ε ^ 2)]; nlinarith

private lemma dotProduct_toLp_eq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ((‖WithLp.toLp 2 x‖₊ ^ 2 : ℝ≥0) : ℝ) = x ⬝ᵥ x := by
  push_cast; rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

private lemma integrable_pow_four_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    Integrable (fun g : ι → ℝ ↦ (∑ i : ι, g i * x i) ^ 4)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ∧
      ∫ g : ι → ℝ, (∑ i : ι, g i * x i) ^ 4 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
        3 * (x ⬝ᵥ x) ^ 2 := by
  let vx : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hlaw := hasLaw_dotProduct_pi_gaussianReal vx
  have h4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 (‖vx‖₊ ^ 2)) := memLp_id_gaussianReal 4
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have h2 : MemLp (fun t : ℝ ↦ t ^ 2) 2 (gaussianReal 0 (‖vx‖₊ ^ 2)) := by
    simpa [sq] using h4.fun_mul h4
  have hint_law : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 (‖vx‖₊ ^ 2)) :=
    h2.integrable_sq.congr (ae_of_all _ fun t ↦ by simp; ring)
  refine ⟨(integrable_map_measure ((continuous_pow 4).aestronglyMeasurable)
    hlaw.aemeasurable).mp (hlaw.map_eq.symm ▸ hint_law), ?_⟩
  rw [← integral_map hlaw.aemeasurable (continuous_pow 4).aestronglyMeasurable, hlaw.map_eq]
  have hmom := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 (‖vx‖₊ ^ 2)
  simp only [sub_zero] at hmom; rw [hmom, dotProduct_toLp_eq x]

private lemma integrable_sq_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    Integrable (fun g : ι → ℝ ↦ (∑ i : ι, g i * x i) ^ 2)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ∧
      ∫ g : ι → ℝ, (∑ i : ι, g i * x i) ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
        x ⬝ᵥ x := by
  let vx : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hlaw := hasLaw_dotProduct_pi_gaussianReal vx
  have hint_law : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 (‖vx‖₊ ^ 2)) := by
    simpa using (memLp_id_gaussianReal 2).integrable_sq
  refine ⟨(integrable_map_measure ((continuous_pow 2).aestronglyMeasurable)
    hlaw.aemeasurable).mp (hlaw.map_eq.symm ▸ hint_law), ?_⟩
  rw [← integral_map hlaw.aemeasurable (continuous_pow 2).aestronglyMeasurable, hlaw.map_eq]
  have hmom := TauCeti.Probability.integral_sq_gaussianReal 0 (‖vx‖₊ ^ 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hmom
  rw [hmom, dotProduct_toLp_eq x]

private lemma integrable_mul_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    Integrable (fun g : ι → ℝ ↦ (∑ i : ι, g i * u i) * (∑ j : ι, g j * v j))
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ∧
      ∫ g : ι → ℝ, (∑ i : ι, g i * u i) * (∑ j : ι, g j * v j)
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = u ⬝ᵥ v := by
  have hu_add := integrable_sq_linear_pi_gaussianReal (u + v)
  have hu_sub := integrable_sq_linear_pi_gaussianReal (u - v)
  have hpol (g : ι → ℝ) : (∑ i : ι, g i * u i) * (∑ j : ι, g j * v j) =
      ((∑ i : ι, g i * (u + v) i) ^ 2 - (∑ i : ι, g i * (u - v) i) ^ 2) / 4 := by
    have ha : ∑ i : ι, g i * (u + v) i = (∑ i, g i * u i) + ∑ i, g i * v i := by
      simp [mul_add, Finset.sum_add_distrib]
    have hs : ∑ i : ι, g i * (u - v) i = (∑ i, g i * u i) - ∑ i, g i * v i := by
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [ha, hs]; ring
  refine ⟨by simp_rw [hpol]; exact (hu_add.1.sub hu_sub.1).div_const 4, ?_⟩
  simp_rw [hpol]; rw [integral_div, integral_sub hu_add.1 hu_sub.1, hu_add.2, hu_sub.2]
  simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_comm v u]
  ring

private lemma four_factor_pol {ι : Type*} [Fintype ι] (u v g : ι → ℝ) :
    (∑ i : ι, g i * u i) ^ 2 * (∑ j : ι, g j * v j) ^ 2 =
      (((∑ i : ι, g i * (u + v) i) ^ 4 + (∑ i : ι, g i * (u - v) i) ^ 4) -
        (2 * (∑ i : ι, g i * u i) ^ 4 + 2 * (∑ i : ι, g i * v i) ^ 4)) / 12 := by
  have ha : ∑ i : ι, g i * (u + v) i = (∑ i, g i * u i) + ∑ i, g i * v i := by
    simp [mul_add, Finset.sum_add_distrib]
  have hs : ∑ i : ι, g i * (u - v) i = (∑ i, g i * u i) - ∑ i, g i * v i := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [ha, hs]; ring

private lemma integrable_sq_mul_sq_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    Integrable (fun g : ι → ℝ ↦ (∑ i : ι, g i * u i) ^ 2 * (∑ j : ι, g j * v j) ^ 2)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  simp_rw [four_factor_pol u v]
  exact (((integrable_pow_four_linear_pi_gaussianReal (u + v)).1.add
    (integrable_pow_four_linear_pi_gaussianReal (u - v)).1).sub
    (((integrable_pow_four_linear_pi_gaussianReal u).1.const_mul 2).add
      ((integrable_pow_four_linear_pi_gaussianReal v).1.const_mul 2))).div_const 12

/-- **Gaussian four-factor inner-product moment identity**: under standard i.i.d. Gaussians on
`ι → ℝ`, `𝔼[(g ⬝ᵥ u)² (g ⬝ᵥ v)²] = ‖u‖₂² ‖v‖₂² + 2 ⟨u, v⟩²`. -/
theorem integral_sq_sum_mul_sq_sum_pi_gaussianReal {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ∫ g : ι → ℝ, (∑ i : ι, g i * u i) ^ 2 * (∑ j : ι, g j * v j) ^ 2
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      (u ⬝ᵥ u) * (v ⬝ᵥ v) + 2 * (u ⬝ᵥ v) ^ 2 := by
  have hadd := integrable_pow_four_linear_pi_gaussianReal (u + v)
  have hsub := integrable_pow_four_linear_pi_gaussianReal (u - v)
  have hu := integrable_pow_four_linear_pi_gaussianReal u
  have hv := integrable_pow_four_linear_pi_gaussianReal v
  have h12 : Integrable (fun g : ι → ℝ ↦
      (∑ i : ι, g i * (u + v) i) ^ 4 + (∑ i : ι, g i * (u - v) i) ^ 4)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := hadd.1.add hsub.1
  have h34 : Integrable (fun g : ι → ℝ ↦
      2 * (∑ i : ι, g i * u i) ^ 4 + 2 * (∑ i : ι, g i * v i) ^ 4)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := (hu.1.const_mul 2).add (hv.1.const_mul 2)
  simp_rw [four_factor_pol u v]
  rw [integral_div, integral_sub h12 h34, integral_add hadd.1 hsub.1,
    integral_add (hu.1.const_mul 2) (hv.1.const_mul 2), integral_const_mul, integral_const_mul,
    hadd.2, hsub.2, hu.2, hv.2]
  simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_comm v u]
  ring

private lemma integral_sq_sum_pi_sub_mean {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (s : ℕ) {f : α → ℝ} (hf : MemLp f 2 ν) :
    Integrable (fun ω : Fin s → α ↦ (∑ t : Fin s, f (ω t) - (s : ℝ) * ∫ x, f x ∂ν) ^ 2)
        (Measure.pi fun _ : Fin s ↦ ν) ∧
      ∫ ω : Fin s → α, (∑ t : Fin s, f (ω t) - (s : ℝ) * ∫ x, f x ∂ν) ^ 2
          ∂(Measure.pi fun _ : Fin s ↦ ν) =
        (s : ℝ) * (∫ x, f x ^ 2 ∂ν - (∫ x, f x ∂ν) ^ 2) := by
  let μProd : Measure (Fin s → α) := Measure.pi fun _ : Fin s ↦ ν
  have hcomp (t : Fin s) : MemLp (fun ω : Fin s → α ↦ f (ω t)) 2 μProd :=
    hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin s ↦ ν) t)
  have hsum_mem : MemLp (fun ω : Fin s → α ↦ ∑ t : Fin s, f (ω t)) 2 μProd :=
    memLp_finsetSum Finset.univ fun t _ ↦ hcomp t
  have hmean : ∫ ω : Fin s → α, (∑ t : Fin s, f (ω t)) ∂μProd = (s : ℝ) * ∫ x, f x ∂ν := by
    rw [integral_finsetSum Finset.univ fun t _ ↦ (hcomp t).integrable one_le_two]
    have hterm (t : Fin s) : ∫ ω : Fin s → α, f (ω t) ∂μProd = ∫ x, f x ∂ν := by
      have hmp := measurePreserving_eval (fun _ : Fin s ↦ ν) t
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hf.aestronglyMeasurable)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨by
    simpa [Real.norm_eq_abs, sq_abs] using (hsum_mem.sub (memLp_const _)).integrable_sq, ?_⟩
  have hvar : Var[fun ω : Fin s → α ↦ ∑ t : Fin s, f (ω t); μProd] =
      ∫ ω : Fin s → α, (∑ t : Fin s, f (ω t) - (s : ℝ) * ∫ x, f x ∂ν) ^ 2 ∂μProd := by
    rw [variance_eq_integral hsum_mem.aemeasurable, hmean]
  rw [← hvar, show (fun ω : Fin s → α ↦ ∑ t : Fin s, f (ω t)) =
      ∑ t : Fin s, fun ω : Fin s → α ↦ f (ω t) by funext ω; simp,
    variance_sum_pi (X := fun (_ : Fin s) ↦ f) (fun _ ↦ hf), variance_eq_sub hf]
  simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma integral_sum_sum_sq_sum_pi_sub_mean {α ι₁ ι₂ : Type*} [MeasurableSpace α]
    [Fintype ι₁] [Fintype ι₂] (ν : Measure α) [IsProbabilityMeasure ν] (s : ℕ)
    (f : ι₁ → ι₂ → α → ℝ) (hf : ∀ a b, MemLp (f a b) 2 ν) :
    Integrable (fun ω : Fin s → α ↦
        ∑ a : ι₁, ∑ b : ι₂, (∑ t : Fin s, f a b (ω t) - (s : ℝ) * ∫ x, f a b x ∂ν) ^ 2)
        (Measure.pi fun _ : Fin s ↦ ν) ∧
      ∫ ω : Fin s → α,
          ∑ a : ι₁, ∑ b : ι₂, (∑ t : Fin s, f a b (ω t) - (s : ℝ) * ∫ x, f a b x ∂ν) ^ 2
          ∂(Measure.pi fun _ : Fin s ↦ ν) =
        ∑ a : ι₁, ∑ b : ι₂, (s : ℝ) * (∫ x, f a b x ^ 2 ∂ν - (∫ x, f a b x ∂ν) ^ 2) := by
  refine ⟨integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      (integral_sq_sum_pi_sub_mean ν s (hf a b)).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
    (integral_sq_sum_pi_sub_mean ν s (hf a b)).1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦ (integral_sq_sum_pi_sub_mean ν s (hf a b)).1]
  exact Finset.sum_congr rfl fun b _ ↦ (integral_sq_sum_pi_sub_mean ν s (hf a b)).2

end GaussianMoments
end ProbabilityTheory

namespace Matrix
section GaussianAMMAndFrobenius

private lemma integral_scaledGaussianMatrixMeasure_eq_pi {s m : ℕ}
    {F : (Fin s → Fin m → ℝ) → ℝ} {G : Matrix (Fin s) (Fin m) ℝ → ℝ}
    (hG : Continuous G) (hF : Continuous F)
    (hFG : ∀ M : Matrix (Fin s) (Fin m) ℝ, G ((√(s : ℝ))⁻¹ • M) = F fun t i ↦ M t i)
    (hInt : Integrable F (jlGaussianMatrixMeasure s m)) :
    Integrable G (scaledGaussianMatrixMeasure s m) ∧
      ∫ S, G S ∂(scaledGaussianMatrixMeasure s m) = ∫ H, F H ∂(jlGaussianMatrixMeasure s m) := by
  have hmap_scale : scaledGaussianMatrixMeasure s m =
      (TauCeti.Probability.stdGaussianMatrix s m).map
        (fun M : Matrix (Fin s) (Fin m) ℝ ↦ (√(s : ℝ))⁻¹ • M) := by
    rw [scaledGaussianMatrixMeasure_eq_scaledGaussianMatrix,
      TauCeti.Probability.scaledGaussianMatrix_def]
  have hmp := measurePreserving_rows_stdGaussianMatrix s m
  have hint_M : Integrable (fun M ↦ F fun t i ↦ M t i)
      (TauCeti.Probability.stdGaussianMatrix s m) :=
    (hmp.integrable_comp hF.aestronglyMeasurable).mpr hInt
  refine ⟨?_, ?_⟩
  · rw [hmap_scale, integrable_map_measure hG.aestronglyMeasurable
      (continuous_const_smul _).measurable.aemeasurable]
    simpa only [Function.comp_def, hFG] using hint_M
  · rw [hmap_scale, integral_map (continuous_const_smul _).measurable.aemeasurable
      hG.aestronglyMeasurable]
    simp_rw [hFG]
    have hFa : AEStronglyMeasurable F
        ((TauCeti.Probability.stdGaussianMatrix s m).map fun G i j ↦ G i j) := by
      rw [hmp.map_eq]; exact hF.aestronglyMeasurable
    have hmap := integral_map (μ := TauCeti.Probability.stdGaussianMatrix s m)
      hmp.measurable.aemeasurable hFa
    rw [hmp.map_eq] at hmap; exact hmap.symm

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_dotProduct {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin k, (fun i ↦ A i j) ⬝ᵥ (fun i ↦ A i j) := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]; rfl

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_transpose_mul_sq_eq_sum_dotProduct {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖Aᵀ * B‖ ^ 2 = ∑ j : Fin k, ∑ l : Fin n, ((fun i ↦ A i j) ⬝ᵥ (fun i ↦ B i l)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, sq]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_transpose_mul_le {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖Aᵀ * B‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [frobenius_norm_transpose_mul_sq_eq_sum_dotProduct,
    frobenius_norm_sq_eq_sum_dotProduct A, frobenius_norm_sq_eq_sum_dotProduct B, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
  simpa only [dotProduct, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin m ↦ A i j) (fun i : Fin m ↦ B i l)

private lemma scaled_matrix_mul_apply {s m k : ℕ} (c : ℝ) (M : Matrix (Fin s) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin k) ℝ) (t : Fin s) (j : Fin k) :
    ((c • M) * A) t j = c * ∑ i : Fin m, M t i * A i j := by
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inv_sqrt_mul_inv_sqrt (s : ℕ) : (√(s : ℝ))⁻¹ * (√(s : ℝ))⁻¹ = (s : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg s)]

open scoped Matrix.Norms.Frobenius in
private lemma integrable_scaledGaussian_amm_integrand {m k n s : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun S : Matrix (Fin s) (Fin m) ℝ ↦ ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ^ 2)
      (scaledGaussianMatrixMeasure s m) ∧
      ∫ S : Matrix (Fin s) (Fin m) ℝ, ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ^ 2
          ∂(scaledGaussianMatrixMeasure s m) =
        (s : ℝ)⁻¹ * (‖A‖ ^ 2 * ‖B‖ ^ 2 + ‖Aᵀ * B‖ ^ 2) := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  let μRow : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let f : Fin k → Fin n → (Fin m → ℝ) → ℝ := fun j l g ↦
    (s : ℝ)⁻¹ * (∑ i : Fin m, g i * A i j) * (∑ i' : Fin m, g i' * B i' l)
  have hf_cont (j : Fin k) (l : Fin n) : Continuous (f j l) := by dsimp [f]; fun_prop
  have hf_mem (j : Fin k) (l : Fin n) : MemLp (f j l) 2 μRow :=
    (memLp_two_iff_integrable_sq (hf_cont j l).aestronglyMeasurable).mpr <| by
      rw [show (fun g : Fin m → ℝ ↦ f j l g ^ 2) = fun g ↦ ((s : ℝ)⁻¹) ^ 2 *
          ((∑ i : Fin m, g i * A i j) ^ 2 * (∑ i' : Fin m, g i' * B i' l) ^ 2) from
        funext fun g ↦ by dsimp [f]; ring]
      exact (ProbabilityTheory.integrable_sq_mul_sq_linear_pi_gaussianReal _ _).const_mul _
  have hf_mean (j : Fin k) (l : Fin n) : (s : ℝ) * ∫ g, f j l g ∂μRow = (Aᵀ * B) j l := by
    have hm := ProbabilityTheory.integrable_mul_linear_pi_gaussianReal (fun i ↦ A i j)
      (fun i ↦ B i l)
    rw [show ∫ g, f j l g ∂μRow = (s : ℝ)⁻¹ *
        ∫ g, (∑ i, g i * A i j) * (∑ i', g i' * B i' l) ∂μRow by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun g ↦ by dsimp [f]; ring),
      hm.2, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
    simp [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  have hf_var (j : Fin k) (l : Fin n) :
      (s : ℝ) * (∫ g, f j l g ^ 2 ∂μRow - (∫ g, f j l g ∂μRow) ^ 2) =
        (s : ℝ)⁻¹ * (((fun i ↦ A i j) ⬝ᵥ (fun i ↦ A i j)) *
          ((fun i ↦ B i l) ⬝ᵥ (fun i ↦ B i l)) + ((fun i ↦ A i j) ⬝ᵥ (fun i ↦ B i l)) ^ 2) := by
    have hm2 : ∫ g, f j l g ^ 2 ∂μRow = ((s : ℝ)⁻¹) ^ 2 * (((fun i ↦ A i j) ⬝ᵥ (fun i ↦ A i j)) *
        ((fun i ↦ B i l) ⬝ᵥ (fun i ↦ B i l)) + 2 * ((fun i ↦ A i j) ⬝ᵥ (fun i ↦ B i l)) ^ 2) := by
      rw [← ProbabilityTheory.integral_sq_sum_mul_sq_sum_pi_gaussianReal, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by dsimp [f]; ring)
    have hm1 : ∫ g, f j l g ∂μRow = (s : ℝ)⁻¹ * ((fun i ↦ A i j) ⬝ᵥ (fun i ↦ B i l)) := by
      rw [← (ProbabilityTheory.integrable_mul_linear_pi_gaussianReal (fun i ↦ A i j)
        (fun i ↦ B i l)).2, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by dsimp [f]; ring)
    rw [hm2, hm1]; field_simp [hs0]; ring
  let Fmat : (Fin s → Fin m → ℝ) → ℝ := fun H ↦
    ∑ j : Fin k, ∑ l : Fin n, (∑ t : Fin s, f j l (H t) - (s : ℝ) * ∫ g, f j l g ∂μRow) ^ 2
  have hG_eq : ∀ M : Matrix (Fin s) (Fin m) ℝ,
      ‖Aᵀ * ((√(s : ℝ))⁻¹ • M)ᵀ * ((√(s : ℝ))⁻¹ • M) * B - Aᵀ * B‖ ^ 2 = Fmat fun t i ↦ M t i := by
    intro M; rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← sq, Matrix.sub_apply, hf_mean j l]; congr 2
    rw [show Aᵀ * ((√(s : ℝ))⁻¹ • M)ᵀ * ((√(s : ℝ))⁻¹ • M) * B =
        (((√(s : ℝ))⁻¹ • M) * A)ᵀ * (((√(s : ℝ))⁻¹ • M) * B) by
      rw [Matrix.transpose_mul, Matrix.mul_assoc], Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.transpose_apply, scaled_matrix_mul_apply, scaled_matrix_mul_apply,
      show ((√(s : ℝ))⁻¹ * ∑ i, M t i * A i j) * ((√(s : ℝ))⁻¹ * ∑ i', M t i' * B i' l) =
        ((√(s : ℝ))⁻¹ * (√(s : ℝ))⁻¹) * (∑ i, M t i * A i j) * (∑ i', M t i' * B i' l) by ring,
      inv_sqrt_mul_inv_sqrt s]
  have hF_cont : Continuous Fmat := by
    have ht (j : Fin k) (l : Fin n) (t : Fin s) :
        Continuous (fun H : Fin s → Fin m → ℝ ↦ f j l (H t)) :=
      (hf_cont j l).comp (continuous_apply t)
    dsimp only [Fmat]; fun_prop
  have hG_cont : Continuous (fun S : Matrix (Fin s) (Fin m) ℝ ↦ ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ^ 2) :=
    (continuous_norm.comp ((((continuous_const.matrix_mul continuous_id.matrix_transpose).matrix_mul
      continuous_id).matrix_mul continuous_const).sub continuous_const)).pow 2
  have hF_res := ProbabilityTheory.integral_sum_sum_sq_sum_pi_sub_mean μRow s f hf_mem
  have hres := integral_scaledGaussianMatrixMeasure_eq_pi hG_cont hF_cont hG_eq
    (by simpa [jlGaussianMatrixMeasure_def] using hF_res.1)
  refine ⟨hres.1, hres.2.trans ?_⟩
  rw [jlGaussianMatrixMeasure_def, hF_res.2]; simp_rw [hf_var, ← Finset.mul_sum]
  rw [frobenius_norm_sq_eq_sum_dotProduct A, frobenius_norm_sq_eq_sum_dotProduct B,
    frobenius_norm_transpose_mul_sq_eq_sum_dotProduct A B, Finset.sum_mul]
  congr 1
  trans ∑ j : Fin k, (∑ l : Fin n, ((fun i ↦ A i j) ⬝ᵥ (fun i ↦ A i j)) *
      ((fun i ↦ B i l) ⬝ᵥ (fun i ↦ B i l)) +
      ∑ l : Fin n, ((fun i ↦ A i j) ⬝ᵥ (fun i ↦ B i l)) ^ 2)
  · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib
  · rw [Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm) rfl

open scoped Matrix.Norms.Frobenius in
/-- **Exact expected squared Frobenius AMM error for Gaussian sketching**: for `0 < s`,
`𝔼[‖Aᵀ Sᵀ S B - Aᵀ B‖_F²] = s⁻¹ (‖A‖_F² ‖B‖_F² + ‖Aᵀ B‖_F²)`. -/
theorem integral_frobenius_norm_sq_scaledGaussianMatrixMeasure_amm_eq {m k n s : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ∫ S : Matrix (Fin s) (Fin m) ℝ, ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ^ 2
        ∂(scaledGaussianMatrixMeasure s m) =
      (s : ℝ)⁻¹ * (‖A‖ ^ 2 * ‖B‖ ^ 2 + ‖Aᵀ * B‖ ^ 2) :=
  (integrable_scaledGaussian_amm_integrand hs A B).2

open scoped Matrix.Norms.Frobenius in
/-- **Expected squared Frobenius AMM error bound for Gaussian sketching**: for `0 < s`,
`𝔼[‖Aᵀ Sᵀ S B - Aᵀ B‖_F²] ≤ (2 / s) ‖A‖_F² ‖B‖_F²`. -/
theorem integral_frobenius_norm_sq_scaledGaussianMatrixMeasure_amm_le {m k n s : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ∫ S : Matrix (Fin s) (Fin m) ℝ, ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ^ 2
        ∂(scaledGaussianMatrixMeasure s m) ≤
      (2 / (s : ℝ)) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [integral_frobenius_norm_sq_scaledGaussianMatrixMeasure_amm_eq hs A B]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add_right (frobenius_norm_transpose_mul_le A B) _) (by positivity)).trans_eq (by ring)

open scoped Matrix.Norms.Frobenius in
private lemma scaledGaussian_amm_chebyshev_setup {m k n s : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    let Y : Matrix (Fin s) (Fin m) ℝ → Matrix (Fin k) (Fin n) ℝ :=
      fun S ↦ Aᵀ * Sᵀ * S * B - Aᵀ * B
    AEMeasurable (fun S ↦ ‖Y S‖) (scaledGaussianMatrixMeasure s m) ∧
      Integrable (fun S ↦ ‖Y S‖ ^ 2) (scaledGaussianMatrixMeasure s m) ∧
      ∫ S, ‖Y S‖ ^ 2 ∂(scaledGaussianMatrixMeasure s m) ≤ (2 / (s : ℝ)) * (‖A‖ * ‖B‖) ^ 2 := by
  have hcont : Continuous (fun S : Matrix (Fin s) (Fin m) ℝ ↦ Aᵀ * Sᵀ * S * B - Aᵀ * B) :=
    (((continuous_const.matrix_mul continuous_id.matrix_transpose).matrix_mul
      continuous_id).matrix_mul continuous_const).sub continuous_const
  exact ⟨(continuous_norm.comp hcont).measurable.aemeasurable,
    (integrable_scaledGaussian_amm_integrand hs A B).1,
    (integral_frobenius_norm_sq_scaledGaussianMatrixMeasure_amm_le hs A B).trans_eq (by ring)⟩

open scoped Matrix.Norms.Frobenius in
/-- **Gaussian AMM strict tail bound**: for `0 < s` and `0 < ε`,
`ℙ[‖Aᵀ Sᵀ S B - Aᵀ B‖_F > ε ‖A‖_F ‖B‖_F] ≤ 2 / (s ε²)`. -/
theorem probReal_scaledGaussianMatrixMeasure_amm_gt_le {m k n s : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (scaledGaussianMatrixMeasure s m).real
        {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ * ‖B‖ < ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖} ≤
      2 / ((s : ℝ) * ε ^ 2) := by
  obtain ⟨_, hint, hbound⟩ := scaledGaussian_amm_chebyshev_setup hs A B
  simpa [mul_assoc, div_div] using ProbabilityTheory.chebyshev_norm_gt_le hint hbound
    (by positivity) (mul_nonneg (norm_nonneg A) (norm_nonneg B)) hε

open scoped Matrix.Norms.Frobenius in
/-- **Gaussian AMM weak tail bound**: for `0 < s`, `A ≠ 0`, `B ≠ 0`, and `0 < ε`,
`ℙ[‖Aᵀ Sᵀ S B - Aᵀ B‖_F ≥ ε ‖A‖_F ‖B‖_F] ≤ 2 / (s ε²)`. -/
theorem probReal_scaledGaussianMatrixMeasure_amm_ge_le {m k n s : ℕ} (hs : 0 < s)
    {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (scaledGaussianMatrixMeasure s m).real
        {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ * ‖B‖ ≤ ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖} ≤
      2 / ((s : ℝ) * ε ^ 2) := by
  obtain ⟨_, hint, hbound⟩ := scaledGaussian_amm_chebyshev_setup hs A B
  simpa [mul_assoc, div_div] using ProbabilityTheory.chebyshev_norm_ge_le hint hbound
    (mul_pos (norm_pos_iff.mpr hA) (norm_pos_iff.mpr hB)) hε

open scoped Matrix.Norms.Frobenius in
/-- **Gaussian AMM high-probability bound (weak error)**: for `0 < ε`, `0 < δ`, and
`2 / (ε² δ) ≤ s`, `1 - δ ≤ ℙ[‖Aᵀ Sᵀ S B - Aᵀ B‖_F ≤ ε ‖A‖_F ‖B‖_F]`. -/
theorem probReal_scaledGaussianMatrixMeasure_amm_le_ge {m k n s : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hs_ge : 2 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    1 - δ ≤ (scaledGaussianMatrixMeasure s m).real
      {S : Matrix (Fin s) (Fin m) ℝ | ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ≤ ε * ‖A‖ * ‖B‖} := by
  obtain ⟨hs, hle⟩ := ProbabilityTheory.div_mul_sq_le_of_div_le two_pos hε hδ hs_ge
  obtain ⟨hm, hint, hbound⟩ := scaledGaussian_amm_chebyshev_setup hs A B
  simpa [mul_assoc] using ProbabilityTheory.chebyshev_norm_le_ge hm hint hbound (by positivity)
    (mul_nonneg (norm_nonneg A) (norm_nonneg B)) hε hle

open scoped Matrix.Norms.Frobenius in
/-- **Gaussian AMM high-probability bound (strict error)**: for `A ≠ 0`, `B ≠ 0`, `0 < ε`, `0 < δ`,
and `2 / (ε² δ) ≤ s`, `1 - δ ≤ ℙ[‖Aᵀ Sᵀ S B - Aᵀ B‖_F < ε ‖A‖_F ‖B‖_F]`. -/
theorem probReal_scaledGaussianMatrixMeasure_amm_lt_ge {m k n s : ℕ}
    {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs_ge : 2 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    1 - δ ≤ (scaledGaussianMatrixMeasure s m).real
      {S : Matrix (Fin s) (Fin m) ℝ | ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ < ε * ‖A‖ * ‖B‖} := by
  obtain ⟨hs, hle⟩ := ProbabilityTheory.div_mul_sq_le_of_div_le two_pos hε hδ hs_ge
  obtain ⟨hm, hint, hbound⟩ := scaledGaussian_amm_chebyshev_setup hs A B
  simpa [mul_assoc] using ProbabilityTheory.chebyshev_norm_lt_ge hm hint hbound
    (mul_pos (norm_pos_iff.mpr hA) (norm_pos_iff.mpr hB)) hε hle

open scoped Matrix.Norms.Frobenius in
private lemma integrable_sq_frobenius_norm_sq_scaledGaussian_sub {m k s : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin k) ℝ) :
    Integrable (fun S : Matrix (Fin s) (Fin m) ℝ ↦ (‖S * A‖ ^ 2 - ‖A‖ ^ 2) ^ 2)
      (scaledGaussianMatrixMeasure s m) ∧
      ∫ S : Matrix (Fin s) (Fin m) ℝ, (‖S * A‖ ^ 2 - ‖A‖ ^ 2) ^ 2
          ∂(scaledGaussianMatrixMeasure s m) =
        (2 / (s : ℝ)) * ‖Aᵀ * A‖ ^ 2 := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  let μRow : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let q : Fin k → (Fin m → ℝ) → ℝ := fun j g ↦ (∑ i : Fin m, g i * A i j) ^ 2
  let f : (Fin m → ℝ) → ℝ := fun g ↦ (s : ℝ)⁻¹ * ∑ j : Fin k, q j g
  have hq_cont (j : Fin k) : Continuous (q j) := by dsimp [q]; fun_prop
  have hq_mem (j : Fin k) : MemLp (q j) 2 μRow :=
    (memLp_two_iff_integrable_sq (hq_cont j).aestronglyMeasurable).mpr <|
      (ProbabilityTheory.integrable_pow_four_linear_pi_gaussianReal (fun i ↦ A i j)).1.congr
        (ae_of_all _ fun g ↦ by dsimp [q]; ring)
  have hf_mem : MemLp f 2 μRow := (memLp_finsetSum Finset.univ fun j _ ↦ hq_mem j).const_mul _
  have hf_mean : (s : ℝ) * ∫ g : Fin m → ℝ, f g ∂μRow = ‖A‖ ^ 2 := by
    have hsum : ∫ g : Fin m → ℝ, (∑ j : Fin k, q j g) ∂μRow = ‖A‖ ^ 2 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦
        (ProbabilityTheory.integrable_sq_linear_pi_gaussianReal _).1]
      exact (Finset.sum_congr rfl fun j _ ↦
        (ProbabilityTheory.integrable_sq_linear_pi_gaussianReal _).2).trans
        (frobenius_norm_sq_eq_sum_dotProduct A).symm
    rw [show ∫ g, f g ∂μRow = (s : ℝ)⁻¹ * ∫ g, ∑ j, q j g ∂μRow from
      integral_const_mul _ _, hsum, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  have hf_var : (s : ℝ) * (∫ g, f g ^ 2 ∂μRow - (∫ g, f g ∂μRow) ^ 2) =
      (2 / (s : ℝ)) * ‖Aᵀ * A‖ ^ 2 := by
    have hint_prod (j j' : Fin k) :=
      ProbabilityTheory.integrable_sq_mul_sq_linear_pi_gaussianReal (fun i ↦ A i j) (fun i ↦ A i j')
    have hsum_eq : ∫ g : Fin m → ℝ, (∑ j : Fin k, q j g) ^ 2 ∂μRow =
        (‖A‖ ^ 2) ^ 2 + 2 * ‖Aᵀ * A‖ ^ 2 := by
      rw [show (fun g ↦ (∑ j, q j g) ^ 2) = fun g ↦ ∑ j, ∑ j', q j g * q j' g from
        funext fun g ↦ by rw [sq, Finset.sum_mul_sum],
        integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun j' _ ↦
          hint_prod j j']
      have hterm (j : Fin k) : ∫ g, ∑ j', q j g * q j' g ∂μRow =
          ∑ j', (((fun i ↦ A i j) ⬝ᵥ (fun i ↦ A i j)) *
            ((fun i ↦ A i j') ⬝ᵥ (fun i ↦ A i j')) +
            2 * ((fun i ↦ A i j) ⬝ᵥ (fun i ↦ A i j')) ^ 2) := by
        rw [integral_finsetSum Finset.univ fun j' _ ↦ hint_prod j j']
        exact Finset.sum_congr rfl fun j' _ ↦
          ProbabilityTheory.integral_sq_sum_mul_sq_sum_pi_gaussianReal
            (fun i ↦ A i j) (fun i ↦ A i j')
      trans ∑ j : Fin k, (∑ j' : Fin k, ((fun i ↦ A i j) ⬝ᵥ (fun i ↦ A i j)) *
          ((fun i ↦ A i j') ⬝ᵥ (fun i ↦ A i j')) +
          ∑ j' : Fin k, 2 * ((fun i ↦ A i j) ⬝ᵥ (fun i ↦ A i j')) ^ 2)
      · exact Finset.sum_congr rfl fun j _ ↦ (hterm j).trans Finset.sum_add_distrib
      · rw [Finset.sum_add_distrib, frobenius_norm_sq_eq_sum_dotProduct A,
          frobenius_norm_transpose_mul_sq_eq_sum_dotProduct A A, sq, Finset.sum_mul]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm) ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    have hm2 : ∫ g, f g ^ 2 ∂μRow = ((s : ℝ)⁻¹) ^ 2 * ((‖A‖ ^ 2) ^ 2 + 2 * ‖Aᵀ * A‖ ^ 2) := by
      rw [← hsum_eq, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by dsimp [f]; ring)
    have hm1 : ∫ g, f g ∂μRow = (s : ℝ)⁻¹ * ‖A‖ ^ 2 := by
      simpa [← mul_assoc, inv_mul_cancel₀ hs0] using congrArg ((s : ℝ)⁻¹ * ·) hf_mean
    rw [hm2, hm1]; field_simp [hs0]; ring
  let Fmat : (Fin s → Fin m → ℝ) → ℝ :=
    fun H ↦ (∑ t : Fin s, f (H t) - (s : ℝ) * ∫ g, f g ∂μRow) ^ 2
  have hG_eq : ∀ M : Matrix (Fin s) (Fin m) ℝ,
      (‖((√(s : ℝ))⁻¹ • M) * A‖ ^ 2 - ‖A‖ ^ 2) ^ 2 = Fmat fun t i ↦ M t i := by
    intro M; dsimp only [Fmat]; rw [hf_mean]; congr 2
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp [f, q]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [scaled_matrix_mul_apply, show ((√(s : ℝ))⁻¹ * ∑ i, M t i * A i j) *
        ((√(s : ℝ))⁻¹ * ∑ i, M t i * A i j) =
        ((√(s : ℝ))⁻¹ * (√(s : ℝ))⁻¹) * (∑ i, M t i * A i j) ^ 2 by ring, inv_sqrt_mul_inv_sqrt s]
  have hF_cont : Continuous Fmat := by
    have htf (t : Fin s) (j : Fin k) : Continuous (fun H : Fin s → Fin m → ℝ ↦ q j (H t)) :=
      (hq_cont j).comp (continuous_apply t)
    dsimp only [Fmat, f]; fun_prop
  have hG_cont : Continuous (fun S : Matrix (Fin s) (Fin m) ℝ ↦ (‖S * A‖ ^ 2 - ‖A‖ ^ 2) ^ 2) :=
    (((continuous_norm.comp (continuous_id.matrix_mul continuous_const)).pow 2).sub
      continuous_const).pow 2
  have hF_res := ProbabilityTheory.integral_sq_sum_pi_sub_mean μRow s hf_mem
  have hres := integral_scaledGaussianMatrixMeasure_eq_pi hG_cont hF_cont hG_eq
    (by simpa [jlGaussianMatrixMeasure_def] using hF_res.1)
  exact ⟨hres.1, hres.2.trans (by simpa [jlGaussianMatrixMeasure_def] using hF_res.2.trans hf_var)⟩

open scoped Matrix.Norms.Frobenius in
/-- **Exact squared Frobenius-norm deviation expectation for Gaussian sketching**: for `0 < s`,
`𝔼[(‖S A‖_F² - ‖A‖_F²)²] = (2 / s) ‖Aᵀ A‖_F²`. -/
theorem integral_sq_frobenius_norm_sq_scaledGaussianMatrixMeasure_sub_eq {m k s : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin k) ℝ) :
    ∫ S : Matrix (Fin s) (Fin m) ℝ, (‖S * A‖ ^ 2 - ‖A‖ ^ 2) ^ 2
        ∂(scaledGaussianMatrixMeasure s m) =
      (2 / (s : ℝ)) * ‖Aᵀ * A‖ ^ 2 :=
  (integrable_sq_frobenius_norm_sq_scaledGaussian_sub hs A).2

open scoped Matrix.Norms.Frobenius in
/-- **Squared Frobenius-norm deviation expectation bound for Gaussian sketching**: for `0 < s`,
`𝔼[(‖S A‖_F² - ‖A‖_F²)²] ≤ (2 / s) ‖A‖_F⁴`. -/
theorem integral_sq_frobenius_norm_sq_scaledGaussianMatrixMeasure_sub_le {m k s : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin k) ℝ) :
    ∫ S : Matrix (Fin s) (Fin m) ℝ, (‖S * A‖ ^ 2 - ‖A‖ ^ 2) ^ 2
        ∂(scaledGaussianMatrixMeasure s m) ≤
      (2 / (s : ℝ)) * ‖A‖ ^ 4 := by
  rw [integral_sq_frobenius_norm_sq_scaledGaussianMatrixMeasure_sub_eq hs A]
  exact mul_le_mul_of_nonneg_left ((frobenius_norm_transpose_mul_le A A).trans_eq (by ring))
    (by positivity)

open scoped Matrix.Norms.Frobenius in
/-- **High-probability Frobenius-norm preservation for Gaussian sketching**: for `0 < ε`, `0 < δ`,
and `2 / (ε² δ) ≤ s`, `1 - δ ≤ ℙ[(1 - ε) ‖A‖_F² ≤ ‖S A‖_F² ≤ (1 + ε) ‖A‖_F²]`. -/
theorem probReal_scaledGaussianMatrixMeasure_frobenius_norm_sq_ge {m k s : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs_ge : 2 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    1 - δ ≤ (scaledGaussianMatrixMeasure s m).real
      {S : Matrix (Fin s) (Fin m) ℝ |
        (1 - ε) * ‖A‖ ^ 2 ≤ ‖S * A‖ ^ 2 ∧ ‖S * A‖ ^ 2 ≤ (1 + ε) * ‖A‖ ^ 2} := by
  obtain ⟨hs, hle⟩ := ProbabilityTheory.div_mul_sq_le_of_div_le two_pos hε hδ hs_ge
  let Y : Matrix (Fin s) (Fin m) ℝ → ℝ := fun S ↦ ‖S * A‖ ^ 2 - ‖A‖ ^ 2
  have hYm : AEMeasurable (fun S ↦ ‖Y S‖) (scaledGaussianMatrixMeasure s m) :=
    (continuous_abs.comp (((continuous_norm.comp
      (continuous_id.matrix_mul continuous_const)).pow 2).sub
        continuous_const)).measurable.aemeasurable
  have hY_int : Integrable (fun S ↦ ‖Y S‖ ^ 2) (scaledGaussianMatrixMeasure s m) := by
    simpa [Y] using (integrable_sq_frobenius_norm_sq_scaledGaussian_sub hs A).1
  have hY_bound : ∫ S, ‖Y S‖ ^ 2 ∂(scaledGaussianMatrixMeasure s m) ≤
      (2 / (s : ℝ)) * (‖A‖ ^ 2) ^ 2 := by
    simpa [Y, show (‖A‖ ^ 2) ^ 2 = ‖A‖ ^ 4 by ring] using
      integral_sq_frobenius_norm_sq_scaledGaussianMatrixMeasure_sub_le hs A
  rw [show {S : Matrix (Fin s) (Fin m) ℝ |
      (1 - ε) * ‖A‖ ^ 2 ≤ ‖S * A‖ ^ 2 ∧ ‖S * A‖ ^ 2 ≤ (1 + ε) * ‖A‖ ^ 2} =
      {S : Matrix (Fin s) (Fin m) ℝ | ‖Y S‖ ≤ ε * ‖A‖ ^ 2} by
    ext S; simp only [Set.mem_ofPred_eq, Y, Real.norm_eq_abs, abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]
  exact ProbabilityTheory.chebyshev_norm_le_ge hYm hY_int hY_bound (by positivity) (sq_nonneg _)
    hε hle

end GaussianAMMAndFrobenius

/-! ### 4. Leverage-Score AMM and Subspace-Embedding Lifting -/
section LeverageScoreAMM
open scoped Matrix.Norms.Frobenius

/-- For any `Q : Matrix n r 𝕜` with `Qᴴ * Q = 1` over `𝕜 ∈ {ℝ, ℂ}`, its squared Frobenius norm
equals `Fintype.card r`. -/
theorem frobenius_norm_sq_eq_card_of_conjTranspose_mul_self {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n]
    [Fintype r] [DecidableEq r] {Q : Matrix n r 𝕜} (hQ : Qᴴ * Q = 1) :
    ‖Q‖ ^ 2 = (Fintype.card r : ℝ) := by
  have hcoe : ((‖Q‖ ^ 2 : ℝ) : 𝕜) = (Qᴴ * Q).trace := by
    rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  rw [hQ, Matrix.trace_one] at hcoe
  exact_mod_cast (congrArg RCLike.re hcoe).trans (by simp)

private lemma leverageScore_amm_norm_pos {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Nonempty r] {Q : Matrix n r ℝ} (hQ : Qᴴ * Q = 1) : 0 < ‖Q‖ := by
  have hsq : ‖Q‖ ^ 2 = (Fintype.card r : ℝ) :=
    frobenius_norm_sq_eq_card_of_conjTranspose_mul_self hQ
  by_contra hle0
  have h0 : ‖Q‖ = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg Q)
  rw [h0, zero_pow two_ne_zero] at hsq
  exact (Nat.cast_pos (α := ℝ).mpr Fintype.card_pos).ne hsq

private lemma rowSubsampleSketch_mul_apply {n m' : Type*} [Fintype n] [DecidableEq n]
    {s : ℕ} (p : n → ℝ) (ω : Fin s → n) (M : Matrix n m' ℝ) (t : Fin s) (c : m') :
    (rowSubsampleSketch (𝕜 := ℝ) p ω * M) t c = (1 / √((s : ℝ) * p (ω t))) * M (ω t) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (ω t)]
  · simp [rowSubsampleSketch_apply]
  · intro i _ hi; simp [rowSubsampleSketch_apply, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {n r k : Type*} [Fintype n] [Fintype r] [Fintype k] [DecidableEq n] [DecidableEq r]
  [Nonempty r] [MeasurableSpace n] [DiscreteMeasurableSpace n]

private lemma integrable_frobenius_norm_sq_leverageScore_amm {s : ℕ} (hs : 0 < s)
    {Q : Matrix n r ℝ} (hQ : Qᴴ * Q = 1) (B : Matrix n k ℝ) :
    Integrable (fun ω : Fin s → n ↦
        ‖Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hQ i).toReal) ω)ᵀ *
            (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hQ i).toReal) ω) * B -
          Qᵀ * B‖ ^ 2)
      (leverageScoreProductMeasure hQ s) ∧
      ∫ ω : Fin s → n,
          ‖Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hQ i).toReal) ω)ᵀ *
              (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hQ i).toReal) ω) * B -
            Qᵀ * B‖ ^ 2
        ∂(leverageScoreProductMeasure hQ s) ≤ (1 / (s : ℝ)) * ‖Q‖ ^ 2 * ‖B‖ ^ 2 := by
  let p : n → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hr0 : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let ν : Measure n := (leverageScorePMF hQ).toMeasure
  let f : r → k → n → ℝ := fun a b i ↦ ((s : ℝ) * p i)⁻¹ * Q i a * B i b
  have hf_mem (a : r) (b : k) : MemLp (f a b) 2 ν :=
    (memLp_two_iff_integrable_sq (Measurable.of_discrete (f := f a b)).aestronglyMeasurable).mpr
      Integrable.of_finite
  have hf_mean (a : r) (b : k) : (s : ℝ) * ∫ i : n, f a b i ∂ν = (Qᵀ * B) a b := by
    rw [PMF.integral_eq_sum]
    have hterm (i : n) : (leverageScorePMF hQ i).toReal • f a b i =
        (s : ℝ)⁻¹ * (Q i a * B i b) := by
      change p i * f a b i = _
      by_cases hpi : p i = 0
      · have hpi' : leverageScore Q i / (Fintype.card r : ℝ) = 0 :=
          (leverageScorePMF_toReal hQ i).symm.trans hpi
        simp [f, (leverageScore_eq_zero_iff Q i).mp ((div_eq_zero_iff.mp hpi').resolve_right hr0) a]
      · dsimp [f]; field_simp [hs0, hpi]
    simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hentry (ω : Fin s → n) (a : r) (b : k) :
      (Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω) * B -
        Qᵀ * B) a b = ∑ t : Fin s, f a b (ω t) - (s : ℝ) * ∫ i : n, f a b i ∂ν := by
    rw [hf_mean a b, Matrix.sub_apply]; congr 1
    rw [show Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω) * B =
        (rowSubsampleSketch (𝕜 := ℝ) p ω * Q)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω * B) by
      rw [Matrix.transpose_mul, Matrix.mul_assoc], Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hp_nn : 0 ≤ p (ω t) := by
      rw [show p (ω t) = leverageScore Q (ω t) / Fintype.card r from leverageScorePMF_toReal hQ _]
      exact div_nonneg (leverageScore_nonneg Q _) (Nat.cast_nonneg _)
    have hsq : (1 / √((s : ℝ) * p (ω t))) * (1 / √((s : ℝ) * p (ω t))) =
        ((s : ℝ) * p (ω t))⁻¹ := by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg s) hp_nn)]
    rw [Matrix.transpose_apply, rowSubsampleSketch_mul_apply p ω Q t a,
      rowSubsampleSketch_mul_apply p ω B t b]
    calc ((1 / √((s : ℝ) * p (ω t))) * Q (ω t) a) * ((1 / √((s : ℝ) * p (ω t))) * B (ω t) b)
        = ((1 / √((s : ℝ) * p (ω t))) * (1 / √((s : ℝ) * p (ω t)))) *
            Q (ω t) a * B (ω t) b := by ring
      _ = f a b (ω t) := by rw [hsq]
  have hnorm_sq (ω : Fin s → n) :
      ‖Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω) * B -
        Qᵀ * B‖ ^ 2 =
        ∑ a : r, ∑ b : k, (∑ t : Fin s, f a b (ω t) - (s : ℝ) * ∫ i : n, f a b i ∂ν) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [← sq, hentry ω a b]
  refine ⟨Integrable.of_finite, ?_⟩
  rw [integral_congr_ae (ae_of_all _ hnorm_sq), leverageScoreProductMeasure_def,
    (ProbabilityTheory.integral_sum_sum_sq_sum_pi_sub_mean ν s f hf_mem).2]
  calc ∑ a : r, ∑ b : k, (s : ℝ) * (∫ i : n, f a b i ^ 2 ∂ν - (∫ i : n, f a b i ∂ν) ^ 2)
      ≤ ∑ a : r, ∑ b : k, (s : ℝ) * ∫ i : n, f a b i ^ 2 ∂ν :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg s)
    _ = (s : ℝ) * ∑ i : n, p i * ∑ a : r, ∑ b : k, f a b i ^ 2 := by
        have heval (a : r) : ∑ b : k, (s : ℝ) * ∫ i : n, f a b i ^ 2 ∂ν =
            (s : ℝ) * ∑ i : n, ∑ b : k, p i * f a b i ^ 2 := by
          rw [← Finset.mul_sum]; congr 1
          have hb (b : k) : ∫ i : n, f a b i ^ 2 ∂ν = ∑ i : n, p i * f a b i ^ 2 :=
            PMF.integral_eq_sum _ _
          simp_rw [hb]; exact Finset.sum_comm
        trans ∑ a : r, (s : ℝ) * ∑ i : n, ∑ b : k, p i * f a b i ^ 2
        · exact Finset.sum_congr rfl fun a _ ↦ heval a
        · rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ (s : ℝ) * ∑ i : n, ((s : ℝ)⁻¹) ^ 2 * (Fintype.card r : ℝ) * ∑ b : k, B i b ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg s)
        by_cases hpi0 : p i = 0
        · simp only [hpi0, zero_mul]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        · have hlev_eq : ∑ a : r, Q i a ^ 2 = (Fintype.card r : ℝ) * p i := by
            have hl : leverageScore Q i = ∑ a : r, Q i a ^ 2 := by
              rw [leverageScore_def]; simp [Real.norm_eq_abs]
            have hpi_eq : p i = leverageScore Q i / (Fintype.card r : ℝ) :=
              leverageScorePMF_toReal hQ i
            rw [← hl, hpi_eq]; field_simp [hr0]
          have hsum_ab : ∑ a : r, ∑ b : k, f a b i ^ 2 =
              ((s : ℝ) * p i)⁻¹ ^ 2 * (∑ a : r, Q i a ^ 2) * (∑ b : k, B i b ^ 2) := by
            calc ∑ a : r, ∑ b : k, f a b i ^ 2
                = ∑ a : r, (((s : ℝ) * p i)⁻¹ ^ 2 * Q i a ^ 2) * ∑ b : k, B i b ^ 2 :=
                  Finset.sum_congr rfl fun a _ ↦ by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun b _ ↦ by dsimp [f]; ring
              _ = ((s : ℝ) * p i)⁻¹ ^ 2 * (∑ a : r, Q i a ^ 2) * ∑ b : k, B i b ^ 2 := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [hsum_ab, hlev_eq]; exact le_of_eq (by field_simp [hs0, hpi0])
    _ = (1 / (s : ℝ)) * (Fintype.card r : ℝ) * ∑ i : n, ∑ b : k, B i b ^ 2 := by
        simp_rw [← Finset.mul_sum]; field_simp [hs0]
    _ = (1 / (s : ℝ)) * ‖Q‖ ^ 2 * ‖B‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_card_of_conjTranspose_mul_self hQ, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul]
        exact congrArg ((1 / (s : ℝ)) * (Fintype.card r : ℝ) * ·)
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sq _)

/-- **Expected squared Frobenius AMM error bound for leverage-score sketching**: for `Qᴴ * Q = 1`
(`Q : Matrix n r ℝ`, `Nonempty r`) and `0 < s`,
`𝔼[‖Qᵀ S(ω)ᵀ S(ω) B - Qᵀ B‖_F²] ≤ (1 / s) ‖Q‖_F² ‖B‖_F²`. -/
theorem integral_frobenius_norm_sq_leverageScore_amm_le {s : ℕ} (hs : 0 < s)
    {Q : Matrix n r ℝ} (hQ : Qᴴ * Q = 1) (B : Matrix n k ℝ) :
    let p : n → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    ∫ ω : Fin s → n,
        ‖Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω) * B -
          Qᵀ * B‖ ^ 2
      ∂(leverageScoreProductMeasure hQ s) ≤ (1 / (s : ℝ)) * ‖Q‖ ^ 2 * ‖B‖ ^ 2 :=
  (integrable_frobenius_norm_sq_leverageScore_amm hs hQ B).2

/-- **Leverage-score AMM strict tail bound**: for `0 < s` and `0 < ε`,
`ℙ[‖Qᵀ S(ω)ᵀ S(ω) B - Qᵀ B‖_F > ε ‖Q‖_F ‖B‖_F] ≤ 1 / (s ε²)`. -/
theorem probReal_leverageScore_amm_gt_le {s : ℕ} (hs : 0 < s)
    {Q : Matrix n r ℝ} (hQ : Qᴴ * Q = 1) (B : Matrix n k ℝ) {ε : ℝ} (hε : 0 < ε) :
    let p : n → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    (leverageScoreProductMeasure hQ s).real
        {ω : Fin s → n | ε * ‖Q‖ * ‖B‖ <
          ‖Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω) * B -
            Qᵀ * B‖} ≤
      1 / ((s : ℝ) * ε ^ 2) := by
  intro p
  have hres := integrable_frobenius_norm_sq_leverageScore_amm hs hQ B
  have hbound : ∫ ω, _ ∂(leverageScoreProductMeasure hQ s) ≤ (1 / (s : ℝ)) * (‖Q‖ * ‖B‖) ^ 2 :=
    hres.2.trans_eq (by ring)
  simpa only [mul_assoc, div_div] using ProbabilityTheory.chebyshev_norm_gt_le hres.1 hbound
    (by positivity) (mul_nonneg (norm_nonneg Q) (norm_nonneg B)) hε

/-- **Leverage-score AMM weak tail bound**: for `0 < s`, `B ≠ 0`, and `0 < ε`,
`ℙ[‖Qᵀ S(ω)ᵀ S(ω) B - Qᵀ B‖_F ≥ ε ‖Q‖_F ‖B‖_F] ≤ 1 / (s ε²)`. -/
theorem probReal_leverageScore_amm_ge_le {s : ℕ} (hs : 0 < s)
    {Q : Matrix n r ℝ} (hQ : Qᴴ * Q = 1) {B : Matrix n k ℝ} (hB : B ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    let p : n → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    (leverageScoreProductMeasure hQ s).real
        {ω : Fin s → n | ε * ‖Q‖ * ‖B‖ ≤
          ‖Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω) * B -
            Qᵀ * B‖} ≤
      1 / ((s : ℝ) * ε ^ 2) := by
  intro p
  have hres := integrable_frobenius_norm_sq_leverageScore_amm hs hQ B
  have hbound : ∫ ω, _ ∂(leverageScoreProductMeasure hQ s) ≤ (1 / (s : ℝ)) * (‖Q‖ * ‖B‖) ^ 2 :=
    hres.2.trans_eq (by ring)
  simpa only [mul_assoc, div_div] using ProbabilityTheory.chebyshev_norm_ge_le hres.1 hbound
    (mul_pos (leverageScore_amm_norm_pos hQ) (norm_pos_iff.mpr hB)) hε

/-- **Leverage-score AMM high-probability bound (weak error)**: for `0 < ε`, `0 < δ`, and
`1 / (ε² δ) ≤ s`, `1 - δ ≤ ℙ[‖Qᵀ S(ω)ᵀ S(ω) B - Qᵀ B‖_F ≤ ε ‖Q‖_F ‖B‖_F]`. -/
theorem probReal_leverageScore_amm_le_ge {s : ℕ}
    {Q : Matrix n r ℝ} (hQ : Qᴴ * Q = 1) (B : Matrix n k ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hs_ge : 1 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    let p : n → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    1 - δ ≤ (leverageScoreProductMeasure hQ s).real
      {ω : Fin s → n |
        ‖Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω) * B -
          Qᵀ * B‖ ≤ ε * ‖Q‖ * ‖B‖} := by
  intro p
  obtain ⟨hs, hle⟩ := ProbabilityTheory.div_mul_sq_le_of_div_le one_pos hε hδ hs_ge
  have hres := integrable_frobenius_norm_sq_leverageScore_amm hs hQ B
  have hbound : ∫ ω, _ ∂(leverageScoreProductMeasure hQ s) ≤ (1 / (s : ℝ)) * (‖Q‖ * ‖B‖) ^ 2 :=
    hres.2.trans_eq (by ring)
  simpa only [mul_assoc] using ProbabilityTheory.chebyshev_norm_le_ge
    (Measurable.of_discrete).aemeasurable hres.1 hbound (by positivity)
    (mul_nonneg (norm_nonneg Q) (norm_nonneg B)) hε hle

/-- **Leverage-score AMM high-probability bound (strict error)**: for `B ≠ 0`, `0 < ε`, `0 < δ`,
and `1 / (ε² δ) ≤ s`, `1 - δ ≤ ℙ[‖Qᵀ S(ω)ᵀ S(ω) B - Qᵀ B‖_F < ε ‖Q‖_F ‖B‖_F]`. -/
theorem probReal_leverageScore_amm_lt_ge {s : ℕ}
    {Q : Matrix n r ℝ} (hQ : Qᴴ * Q = 1) {B : Matrix n k ℝ} (hB : B ≠ 0)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hs_ge : 1 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    let p : n → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    1 - δ ≤ (leverageScoreProductMeasure hQ s).real
      {ω : Fin s → n |
        ‖Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω) * B -
          Qᵀ * B‖ < ε * ‖Q‖ * ‖B‖} := by
  intro p
  obtain ⟨hs, hle⟩ := ProbabilityTheory.div_mul_sq_le_of_div_le one_pos hε hδ hs_ge
  have hres := integrable_frobenius_norm_sq_leverageScore_amm hs hQ B
  have hbound : ∫ ω, _ ∂(leverageScoreProductMeasure hQ s) ≤ (1 / (s : ℝ)) * (‖Q‖ * ‖B‖) ^ 2 :=
    hres.2.trans_eq (by ring)
  simpa only [mul_assoc] using ProbabilityTheory.chebyshev_norm_lt_ge
    (Measurable.of_discrete).aemeasurable hres.1 hbound
    (mul_pos (leverageScore_amm_norm_pos hQ) (norm_pos_iff.mpr hB)) hε hle

end LeverageScoreAMM

section LeverageScoreSubspaceEmbeddingLift

/-- **Leverage-score subspace embedding sample-complexity lift (`Matrix.IsSubspaceEmbedding`)**:
for any `Q : Matrix n r 𝕜` with `Qᴴ * Q = 1`, any `Z : Matrix n m 𝕜` with
`LinearMap.range Z.toEuclideanLin ≤ LinearMap.range Q.toEuclideanLin`, `0 < ε < 1`, `0 < δ`,
`0 < s`, and `3 * ε⁻¹ ^ 2 * Fintype.card r * Real.log (2 * Fintype.card r / δ) ≤ s`,
`(rowSubsampleSketch p ω).IsSubspaceEmbedding (LinearMap.range Z.toEuclideanLin) ε` holds with
probability at least `1 - δ`. -/
theorem probReal_leverageScore_subspaceEmbedding_of_ge_log_rank
    {𝕜 n r m : Type*} [RCLike 𝕜] [Fintype n] [Fintype r] [Fintype m]
    [DecidableEq n] [DecidableEq r] [DecidableEq m] [Nonempty r]
    [MeasurableSpace n] [DiscreteMeasurableSpace n]
    {Q : Matrix n r 𝕜} (hQ : Qᴴ * Q = 1) {Z : Matrix n m 𝕜}
    (hZQ : LinearMap.range Z.toEuclideanLin ≤ LinearMap.range Q.toEuclideanLin)
    {s : ℕ} (hs : 0 < s) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hs_log : 3 * ε⁻¹ ^ 2 * (Fintype.card r : ℝ) *
      Real.log (2 * (Fintype.card r : ℝ) / δ) ≤ s) :
    let p : n → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    1 - δ ≤ (leverageScoreProductMeasure hQ s).real
      {ω : Fin s → n | (rowSubsampleSketch (𝕜 := 𝕜) p ω).IsSubspaceEmbedding
        (LinearMap.range Z.toEuclideanLin) ε} := by
  intro p
  refine (probReal_leverageScore_subspaceEmbedding_of_ge_log hQ hZQ hs hε0 hε1 hδ0 hs_log).trans
    (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq, isSubspaceEmbedding_iff]
  refine ⟨hε0.le, hε1, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx := hω x
  have hcomp : Matrix.toEuclideanLin (rowSubsampleSketch (𝕜 := 𝕜) p ω * Z) x =
      Matrix.toEuclideanLin (rowSubsampleSketch (𝕜 := 𝕜) p ω) (Z.toEuclideanLin x) := by
    simp [toEuclideanLin, toLpLin_mul_same]
  change (1 - ε) * ‖Z.toEuclideanLin x‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (rowSubsampleSketch (𝕜 := 𝕜) p ω * Z) x‖ ^ 2 ∧
    ‖Matrix.toEuclideanLin (rowSubsampleSketch (𝕜 := 𝕜) p ω * Z) x‖ ^ 2 ≤
      (1 + ε) * ‖Z.toEuclideanLin x‖ ^ 2 at hx
  rwa [← hcomp]

/-- **Rank-indexed leverage-score subspace embedding sample-complexity lift**: identical to
`probReal_leverageScore_subspaceEmbedding_of_ge_log_rank` with `Fintype.card r` written as
`Q.rank`. -/
theorem probReal_leverageScore_subspaceEmbedding_of_ge_log_of_rank
    {𝕜 n r m : Type*} [RCLike 𝕜] [Fintype n] [Fintype r] [Fintype m]
    [DecidableEq n] [DecidableEq r] [DecidableEq m] [Nonempty r]
    [MeasurableSpace n] [DiscreteMeasurableSpace n]
    {Q : Matrix n r 𝕜} (hQ : Qᴴ * Q = 1) {Z : Matrix n m 𝕜}
    (hZQ : LinearMap.range Z.toEuclideanLin ≤ LinearMap.range Q.toEuclideanLin)
    {s : ℕ} (hs : 0 < s) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hs_log : 3 * ε⁻¹ ^ 2 * (Q.rank : ℝ) * Real.log (2 * (Q.rank : ℝ) / δ) ≤ s) :
    let p : n → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    1 - δ ≤ (leverageScoreProductMeasure hQ s).real
      {ω : Fin s → n | (rowSubsampleSketch (𝕜 := 𝕜) p ω).IsSubspaceEmbedding
        (LinearMap.range Z.toEuclideanLin) ε} := by
  rw [rank_eq_card_of_conjTranspose_mul_self hQ] at hs_log
  exact probReal_leverageScore_subspaceEmbedding_of_ge_log_rank hQ hZQ hs hε0 hε1 hδ0 hs_log

end LeverageScoreSubspaceEmbeddingLift
end Matrix

/-! ### 5. Concrete `Fin 2` Positive and Boundary Witnesses -/

namespace Matrix
section GaussianWitnesses
open scoped Matrix.Norms.Frobenius

private lemma log_lt_nat_of_lt_pow {x : ℝ} (hx : 0 < x) {k : ℕ} (hk0 : k ≠ 0)
    (hxk : x < (2.71 : ℝ) ^ k) : Real.log x < (k : ℝ) := by
  rw [Real.log_lt_iff_lt_exp hx]
  exact hxk.trans <| (pow_lt_pow_left₀
    (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) < Real.exp 1)
    (by norm_num) hk0).trans_eq (by rw [← Real.exp_nat_mul]; simp)

/-- **Positive `Fin 2` witness for Gaussian AMM and Frobenius preservation**: taking `A = B = I_2`,
`ε = δ = 1 / 2`, and `s = 16`, both the AMM expectation `≤ 1 / 2` and the `1 / 2` probability lower
bounds hold. -/
theorem exists_fin_two_scaledGaussianMatrixMeasure_amm_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    A ≠ 0 ∧ B ≠ 0 ∧
      ∫ S : Matrix (Fin 16) (Fin 2) ℝ, ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ^ 2
        ∂(scaledGaussianMatrixMeasure 16 2) ≤ 1 / 2 ∧
      1 / 2 ≤ (scaledGaussianMatrixMeasure 16 2).real
        {S : Matrix (Fin 16) (Fin 2) ℝ |
          ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ < (1 / 2 : ℝ) * ‖A‖ * ‖B‖} ∧
      1 / 2 ≤ (scaledGaussianMatrixMeasure 16 2).real
        {S : Matrix (Fin 16) (Fin 2) ℝ |
          (1 - (1 / 2 : ℝ)) * ‖A‖ ^ 2 ≤ ‖S * A‖ ^ 2 ∧
            ‖S * A‖ ^ 2 ≤ (1 + (1 / 2 : ℝ)) * ‖A‖ ^ 2} := by
  intro A B
  have hA0 : A ≠ 0 := one_ne_zero; have hB0 : B ≠ 0 := one_ne_zero
  have hnorm_sq : ‖A‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    norm_num [A, Fin.sum_univ_two]
  have hs_ge : (2 : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ)) ≤ ((16 : ℕ) : ℝ) := by norm_num
  refine ⟨hA0, hB0, ?_, ?_, ?_⟩
  · exact (integral_frobenius_norm_sq_scaledGaussianMatrixMeasure_amm_le (m := 2) (k := 2) (n := 2)
      (s := 16) (by decide) A B).trans_eq (by rw [hnorm_sq]; norm_num)
  · linarith [probReal_scaledGaussianMatrixMeasure_amm_lt_ge (m := 2) (k := 2) (n := 2) (s := 16)
      hA0 hB0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) hs_ge]
  · linarith [probReal_scaledGaussianMatrixMeasure_frobenius_norm_sq_ge (m := 2) (k := 2) (s := 16)
      A (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) hs_ge]

/-- **Positive `Fin 2` witness for Gaussian subspace embedding**: for `A = I_2` (`range A = ⊤`),
`ε = δ = 1 / 2`, and `s = 800`, `scaledGaussianMatrixMeasure 800 2` produces a `(1/2)`-subspace
embedding of `⊤` with probability at least `1 / 2`. -/
theorem exists_fin_two_scaledGaussianMatrixMeasure_subspaceEmbedding_witness :
    1 / 2 ≤ (scaledGaussianMatrixMeasure 800 2).real
      {S : Matrix (Fin 800) (Fin 2) ℝ | S.IsSubspaceEmbedding ⊤ (1 / 2)} := by
  have h9 : Real.log 9 < 3 :=
    log_lt_nat_of_lt_pow (by norm_num) (k := 3) (by decide) (by norm_num)
  have h4 : Real.log (2 / (1 / 2 : ℝ)) < 2 :=
    log_lt_nat_of_lt_pow (by norm_num) (k := 2) (by decide) (by norm_num)
  have hs_ge : 24 * (((2 : ℕ) : ℝ) * Real.log 9 + Real.log (2 / (1 / 2 : ℝ))) /
      (1 / 2 : ℝ) ^ 2 ≤ ((800 : ℕ) : ℝ) := by norm_num at *; linarith
  have hrange : LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = ⊤ := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.range_id]
  have h := probReal_scaledGaussianMatrixMeasure_subspaceEmbedding (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by decide : 1 ≤ 800) hs_ge
  rw [hrange] at h; linarith

/-- **Boundary witness (`s = 0`)**: with `0` rows, `scaledGaussianMatrixMeasure 0 2` assigns
probability `0` to being a subspace embedding of `⊤` for every `ε`. -/
theorem not_isSubspaceEmbedding_scaledGaussianMatrixMeasure_zero_rows (ε : ℝ) :
    (scaledGaussianMatrixMeasure 0 2).real
      {S : Matrix (Fin 0) (Fin 2) ℝ | S.IsSubspaceEmbedding ⊤ ε} = 0 := by
  have hnot : (0 : Matrix (Fin 0) (Fin 2) ℝ) ∉
      {S : Matrix (Fin 0) (Fin 2) ℝ | S.IsSubspaceEmbedding ⊤ ε} := fun h ↦ by
    have hy := h.eq_zero_of_apply_eq_zero Submodule.mem_top (y := EuclideanSpace.single 0 1)
      (by ext i; exact Fin.elim0 i)
    simpa [EuclideanSpace.single] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hy
  rw [scaledGaussianMatrixMeasure_zero, Measure.real, Measure.dirac_apply' _ .of_discrete,
    Set.indicator_of_notMem hnot]; simp

end GaussianWitnesses

section LeverageWitnesses
open scoped Matrix.Norms.Frobenius

/-- **Positive `Fin 2` witness for leverage-score AMM**: for `Q = B = I_2`, `ε = δ = 1 / 2`, and
`s = 8`, the expected squared Frobenius AMM error is at most `1 / 2`, and the strict `<` AMM event
holds with probability at least `1 / 2`. -/
theorem exists_fin_two_leverageScore_amm_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hQ : Qᴴ * Q = 1 := by rw [conjTranspose_one, Matrix.one_mul]
    let p : Fin 2 → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    B ≠ 0 ∧
      ∫ ω : Fin 8 → Fin 2,
          ‖Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω) * B -
            Qᵀ * B‖ ^ 2
        ∂(leverageScoreProductMeasure hQ 8) ≤ 1 / 2 ∧
      1 / 2 ≤ (leverageScoreProductMeasure hQ 8).real
        {ω : Fin 8 → Fin 2 |
          ‖Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω) * B -
            Qᵀ * B‖ < (1 / 2 : ℝ) * ‖Q‖ * ‖B‖} := by
  intro Q B hQ p
  have hB0 : B ≠ 0 := one_ne_zero
  have hQ_sq : ‖Q‖ ^ 2 = 2 := by
    simpa [Fintype.card_fin] using frobenius_norm_sq_eq_card_of_conjTranspose_mul_self hQ
  have hs_ge : (1 : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ)) ≤ ((8 : ℕ) : ℝ) := by norm_num
  refine ⟨hB0, ?_, ?_⟩
  · exact (integral_frobenius_norm_sq_leverageScore_amm_le (s := 8) (by decide) hQ B).trans_eq
      (by rw [hQ_sq]; norm_num)
  · have h := probReal_leverageScore_amm_lt_ge (s := 8) hQ hB0
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) hs_ge
    change 1 - (1 / 2 : ℝ) ≤ (leverageScoreProductMeasure hQ 8).real
      {ω : Fin 8 → Fin 2 |
        ‖Qᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω) * B -
          Qᵀ * B‖ < (1 / 2 : ℝ) * ‖Q‖ * ‖B‖} at h
    linarith

/-- **Positive `Fin 2` witness for leverage-score `Matrix.IsSubspaceEmbedding`**: for `Q = Z = I_2`,
`ε = δ = 1 / 2`, and `s = 80`, `(rowSubsampleSketch p ω).IsSubspaceEmbedding ⊤ (1 / 2)` holds with
probability at least `1 / 2`. -/
theorem exists_fin_two_leverageScore_subspaceEmbedding_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hQ : Qᴴ * Q = 1 := by rw [conjTranspose_one, Matrix.one_mul]
    let p : Fin 2 → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    1 / 2 ≤ (leverageScoreProductMeasure hQ 80).real
      {ω : Fin 80 → Fin 2 | (rowSubsampleSketch (𝕜 := ℝ) p ω).IsSubspaceEmbedding ⊤ (1 / 2)} := by
  intro Q hQ p
  have hlog8 : Real.log (2 * (Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ)) < 3 := by
    rw [Fintype.card_fin, Nat.cast_ofNat, show (2 * 2 / (1 / 2 : ℝ) : ℝ) = 8 by norm_num]
    exact log_lt_nat_of_lt_pow (by norm_num) (k := 3) (by decide) (by norm_num)
  have hs_log : 3 * (1 / 2 : ℝ)⁻¹ ^ 2 * (Fintype.card (Fin 2) : ℝ) *
      Real.log (2 * (Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ)) ≤ ((80 : ℕ) : ℝ) := by
    rw [Fintype.card_fin]; norm_num at *; linarith
  have hrange : LinearMap.range Q.toEuclideanLin = ⊤ := by
    simp only [Q, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.range_id]
  have h := probReal_leverageScore_subspaceEmbedding_of_ge_log_rank hQ le_rfl
    (s := 80) (by decide) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) hs_log
  change 1 - (1 / 2 : ℝ) ≤ (leverageScoreProductMeasure hQ 80).real
    {ω : Fin 80 → Fin 2 |
      (rowSubsampleSketch (𝕜 := ℝ) p ω).IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin)
        (1 / 2)} at h
  rw [hrange] at h; linarith

end LeverageWitnesses
end Matrix
