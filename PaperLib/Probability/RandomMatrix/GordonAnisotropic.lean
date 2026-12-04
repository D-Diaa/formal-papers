/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.GaussianNormMoments

import PaperLib.Probability.RandomMatrix.GordonMinMax
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Anisotropic Gordon Comparison and Tail Bounds

Expectation and concentration bounds for extreme values of `u ↦ ‖(R * G) u‖` over subsets `S`
of the Euclidean unit sphere, where `R : Matrix (Fin M) (Fin K) ℝ` is a fixed linear map and
`G ~ stdGaussianMatrix K N` is a standard real Gaussian matrix.

## Main declarations

* `ProbabilityTheory.integral_norm_toEuclideanLin_sq_stdGaussian`,
  `ProbabilityTheory.variance_norm_toEuclideanLin_stdGaussian_le`,
  `ProbabilityTheory.sqrt_frobenius_sq_sub_spectralNorm_sq_le_integral_norm_toEuclideanLin`,
  `ProbabilityTheory.integral_norm_toEuclideanLin_le_sqrt_frobenius_sq`,
  `ProbabilityTheory.integral_norm_toEuclideanLin_pos_of_ne_zero`:
  second moment, Poincaré variance bound, and Frobenius–spectral expectation bounds for `‖R g‖`.
* `ProbabilityTheory.integral_finsetInf_norm_mul_stdGaussianMatrix_ge`,
  `ProbabilityTheory.integral_sInf_norm_mul_stdGaussianMatrix_ge`,
  `ProbabilityTheory.anisotropic_gordon_escape_tail`,
  `ProbabilityTheory.anisotropic_gordon_escape_tail_frobenius`:
  anisotropic Gordon minimum-norm expectation lower bounds and escape tail bounds.
* `ProbabilityTheory.integral_finsetSup_norm_mul_stdGaussianMatrix_le`,
  `ProbabilityTheory.integral_sSup_norm_mul_stdGaussianMatrix_le`,
  `ProbabilityTheory.anisotropic_slepian_norm_upper_tail`:
  anisotropic Sudakov–Fernique / Slepian maximum-norm expectation and tail upper bounds.
* `ProbabilityTheory.anisotropic_gordon_zero_matrix_witness`,
  `ProbabilityTheory.anisotropic_gordon_finTwo_identity_witness`,
  `ProbabilityTheory.anisotropic_gordon_finTwo_diagonal_witness`:
  base-case and non-identity anisotropic witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Gaussian image Euclidean norm moments and Poincaré variance bound -/

section GaussianImageNorm

private lemma toEuclideanLin_apply_eq_inner {M K : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (g : EuclideanSpace ℝ (Fin K)) (i : Fin M) :
    (R.toEuclideanLin g) i = ⟪WithLp.toLp 2 (R i), g⟫ := by
  rw [PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma memLp_norm_toEuclideanLin_stdGaussian {M K : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ) :
    MemLp (fun g : EuclideanSpace ℝ (Fin K) ↦ ‖R.toEuclideanLin g‖) 2 (stdGaussian _) := by
  have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin K) ↦ ‖R.toEuclideanLin g‖) := by
    change Continuous fun g : EuclideanSpace ℝ (Fin K) ↦
      ‖LinearMap.toContinuousLinearMap R.toEuclideanLin g‖
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have hrow (i : Fin M) :
      Integrable (fun g : EuclideanSpace ℝ (Fin K) ↦ ⟪WithLp.toLp 2 (R i), g⟫ ^ 2)
        (stdGaussian _) :=
    (memLp_inner_stdGaussian (WithLp.toLp 2 (R i)) 2 (by simp)).integrable_sq
  refine (integrable_finsetSum Finset.univ fun i _ ↦ hrow i).congr (ae_of_all _ fun g ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [toEuclideanLin_apply_eq_inner]

private lemma integrable_norm_toEuclideanLin_stdGaussian {M K : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ) :
    Integrable (fun g : EuclideanSpace ℝ (Fin K) ↦ ‖R.toEuclideanLin g‖) (stdGaussian _) :=
  (memLp_norm_toEuclideanLin_stdGaussian R).integrable one_le_two

/-- **Second moment of a Gaussian image norm:** for `R : Matrix (Fin M) (Fin K) ℝ`,
`∫ g, ‖R g‖ ^ 2 ∂stdGaussian = ∑ i, ∑ k, R i k ^ 2`. -/
theorem integral_norm_toEuclideanLin_sq_stdGaussian {M K : ℕ} (R : Matrix (Fin M) (Fin K) ℝ) :
    ∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ^ 2 ∂stdGaussian _ =
      ∑ i : Fin M, ∑ k : Fin K, R i k ^ 2 := by
  have hsq (g : EuclideanSpace ℝ (Fin K)) :
      ‖R.toEuclideanLin g‖ ^ 2 = ∑ i : Fin M, ⟪WithLp.toLp 2 (R i), g⟫ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [toEuclideanLin_apply_eq_inner]
  simp_rw [hsq]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (memLp_inner_stdGaussian (WithLp.toLp 2 (R i)) 2 (by simp)).integrable_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sq_inner_stdGaussian, EuclideanSpace.real_norm_sq_eq]

/-- **Poincaré variance bound for a Gaussian image norm:**
`Var[fun g ↦ ‖R g‖; stdGaussian] ≤ Matrix.spectralNorm R ^ 2`. -/
theorem variance_norm_toEuclideanLin_stdGaussian_le {M K : ℕ} (R : Matrix (Fin M) (Fin K) ℝ) :
    Var[fun g : EuclideanSpace ℝ (Fin K) ↦ ‖R.toEuclideanLin g‖; stdGaussian _] ≤
      Matrix.spectralNorm R ^ 2 := by
  have hlip : LipschitzWith ⟨Matrix.spectralNorm R, Matrix.spectralNorm_nonneg R⟩
      (fun g : EuclideanSpace ℝ (Fin K) ↦ ‖R.toEuclideanLin g‖) := by
    refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    calc |‖R.toEuclideanLin g₁‖ - ‖R.toEuclideanLin g₂‖|
        ≤ ‖R.toEuclideanLin g₁ - R.toEuclideanLin g₂‖ := abs_norm_sub_norm_le _ _
      _ = ‖R.toEuclideanLin (g₁ - g₂)‖ := by rw [map_sub]
      _ ≤ Matrix.spectralNorm R * ‖g₁ - g₂‖ := Matrix.norm_toEuclideanLin_le_spectralNorm R _
  have hvar := (poincareInequality_stdGaussian
    (E := EuclideanSpace ℝ (Fin K))).variance_le_of_lipschitzWith zero_le_one hlip
    (memLp_norm_toEuclideanLin_stdGaussian R)
  rw [one_mul] at hvar
  change Var[fun g : EuclideanSpace ℝ (Fin K) ↦ ‖R.toEuclideanLin g‖; stdGaussian _] ≤
    Matrix.spectralNorm R ^ 2 at hvar
  exact hvar

/-- **Frobenius–spectral expectation lower bound:** for `R : Matrix (Fin M) (Fin K) ℝ`,
`√(‖R‖_F^2 - ‖R‖_2^2) ≤ ∫ g, ‖R g‖ ∂stdGaussian`. -/
theorem sqrt_frobenius_sq_sub_spectralNorm_sq_le_integral_norm_toEuclideanLin {M K : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ) :
    Real.sqrt ((∑ i : Fin M, ∑ k : Fin K, R i k ^ 2) - Matrix.spectralNorm R ^ 2) ≤
      ∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _ := by
  have hvar := variance_norm_toEuclideanLin_stdGaussian_le R
  rw [variance_eq_sub (memLp_norm_toEuclideanLin_stdGaussian R)] at hvar
  change (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ^ 2 ∂stdGaussian _) -
      (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 ≤
    Matrix.spectralNorm R ^ 2 at hvar
  rw [integral_norm_toEuclideanLin_sq_stdGaussian] at hvar
  exact Real.sqrt_le_iff.mpr ⟨integral_nonneg fun _ ↦ norm_nonneg _, by linarith⟩

/-- **Frobenius expectation upper bound:** for `R : Matrix (Fin M) (Fin K) ℝ`,
`∫ g, ‖R g‖ ∂stdGaussian ≤ √(‖R‖_F^2)`. -/
theorem integral_norm_toEuclideanLin_le_sqrt_frobenius_sq {M K : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ) :
    ∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _ ≤
      Real.sqrt (∑ i : Fin M, ∑ k : Fin K, R i k ^ 2) := by
  have hvar := variance_nonneg (fun g : EuclideanSpace ℝ (Fin K) ↦ ‖R.toEuclideanLin g‖)
    (stdGaussian _)
  rw [variance_eq_sub (memLp_norm_toEuclideanLin_stdGaussian R)] at hvar
  change 0 ≤ (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ^ 2 ∂stdGaussian _) -
    (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 at hvar
  rw [integral_norm_toEuclideanLin_sq_stdGaussian] at hvar
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **Strict positivity for nonzero matrices:** if `R ≠ 0`, then `0 < ∫ g, ‖R g‖ ∂stdGaussian`. -/
theorem integral_norm_toEuclideanLin_pos_of_ne_zero {M K : ℕ}
    {R : Matrix (Fin M) (Fin K) ℝ} (hR : R ≠ 0) :
    0 < ∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _ := by
  by_contra! hle
  have hzero : ∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _ = 0 :=
    le_antisymm hle (integral_nonneg fun _ ↦ norm_nonneg _)
  have hae : (fun g : EuclideanSpace ℝ (Fin K) ↦ ‖R.toEuclideanLin g‖) =ᵐ[stdGaussian _] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
      (integrable_norm_toEuclideanLin_stdGaussian R)).mp hzero
  have hae_sq :
      (fun g : EuclideanSpace ℝ (Fin K) ↦ ‖R.toEuclideanLin g‖ ^ 2) =ᵐ[stdGaussian _] 0 :=
    hae.mono fun g hg ↦ by simp [hg]
  have hsq_zero :
      ∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ^ 2 ∂stdGaussian _ = 0 := by
    simp [integral_congr_ae hae_sq]
  rw [integral_norm_toEuclideanLin_sq_stdGaussian] at hsq_zero
  have hzero_i : ∀ i ∈ Finset.univ, ∑ k : Fin K, R i k ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsq_zero
  apply hR; ext i k
  have hzero_k : ∀ k ∈ Finset.univ, R i k ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hzero_i i (Finset.mem_univ i))
  exact sq_eq_zero_iff.mp (hzero_k k (Finset.mem_univ k))

end GaussianImageNorm

/-! ### 2. Shared Euclidean matrix, net, measure-preserving, and comparison helpers -/

section SharedHelpers

private lemma finset_sup'_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (c : ℝ) : (s.sup' hs fun i ↦ f i + c) = s.sup' hs f + c :=
  le_antisymm (Finset.sup'_le hs _ fun _ hi ↦ by linarith [Finset.le_sup' f hi])
    (let ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
     hmax ▸ Finset.le_sup' (fun i ↦ f i + c) hi₀)

private lemma finset_inf'_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (c : ℝ) : (s.inf' hs fun i ↦ f i + c) = s.inf' hs f + c :=
  le_antisymm
    (let ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' hs f
     hmin ▸ Finset.inf'_le (fun i ↦ f i + c) hi₀)
    (Finset.le_inf' hs _ fun _ hi ↦ by linarith [Finset.inf'_le f hi])

private lemma min_div_mul_le {ε a b : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (1 / 2 : ℝ) (ε / (a + b + 1)) * a ≤ ε := by
  calc min (1 / 2 : ℝ) (ε / (a + b + 1)) * a
      ≤ (ε / (a + b + 1)) * a := mul_le_mul_of_nonneg_right (min_le_right _ _) ha
    _ = ε * (a / (a + b + 1)) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε
    _ = ε := mul_one _

private lemma two_mul_min_div_mul_le {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) :
    2 * min (1 / 2 : ℝ) (ε / (2 * C + 1)) * C ≤ ε := by
  have h := min_div_mul_le hε (by linarith : 0 ≤ 2 * C) le_rfl
  rw [add_zero] at h
  linarith

private def matOfEuclid (K N : ℕ) (g : EuclideanSpace ℝ (Fin K × Fin N)) :
    Matrix (Fin K) (Fin N) ℝ :=
  Matrix.of fun k j ↦ g (k, j)

private lemma mul_toEuclideanLin_apply {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (G : Matrix (Fin K) (Fin N) ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    (R * G).toEuclideanLin u = R.toEuclideanLin (G.toEuclideanLin u) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma norm_matOfEuclid_toEuclideanLin_le {K N : ℕ}
    (g : EuclideanSpace ℝ (Fin K × Fin N)) (u : EuclideanSpace ℝ (Fin N)) :
    ‖(matOfEuclid K N g).toEuclideanLin u‖ ≤ ‖g‖ * ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hrow (k : Fin K) : ((matOfEuclid K N g).toEuclideanLin u k) ^ 2 ≤
      (∑ j : Fin N, g (k, j) ^ 2) * ∑ j : Fin N, u j ^ 2 := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, matOfEuclid, Matrix.of_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ g (k, j)) (fun j ↦ u j)
  calc ∑ k : Fin K, ((matOfEuclid K N g).toEuclideanLin u k) ^ 2
      ≤ ∑ k : Fin K, (∑ j : Fin N, g (k, j) ^ 2) * ∑ j : Fin N, u j ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hrow k
    _ = (∑ p : Fin K × Fin N, g p ^ 2) * ∑ j : Fin N, u j ^ 2 := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type]

private lemma norm_mul_matOfEuclid_le {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (g : EuclideanSpace ℝ (Fin K × Fin N)) {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) :
    ‖(R * matOfEuclid K N g).toEuclideanLin u‖ ≤ Matrix.spectralNorm R * ‖g‖ := by
  rw [mul_toEuclideanLin_apply]
  calc ‖R.toEuclideanLin ((matOfEuclid K N g).toEuclideanLin u)‖
      ≤ Matrix.spectralNorm R * ‖(matOfEuclid K N g).toEuclideanLin u‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm R _
    _ ≤ Matrix.spectralNorm R * (‖g‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_matOfEuclid_toEuclideanLin_le g u)
          (Matrix.spectralNorm_nonneg R)
    _ = Matrix.spectralNorm R * ‖g‖ := by rw [hu, mul_one]

private lemma norm_toEuclideanLin_le_sum_abs {K N : ℕ} (G : Matrix (Fin K) (Fin N) ℝ)
    (u : EuclideanSpace ℝ (Fin N)) :
    ‖G.toEuclideanLin u‖ ≤ (∑ k : Fin K, ∑ j : Fin N, |G k j|) * ‖u‖ := by
  calc ‖G.toEuclideanLin u‖ = √(∑ k : Fin K, |(G *ᵥ u.ofLp) k| ^ 2) := by
        rw [EuclideanSpace.norm_eq]; simp [Matrix.toLpLin_apply]
    _ ≤ ∑ k : Fin K, |(G *ᵥ u.ofLp) k| :=
        (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    _ ≤ ∑ k : Fin K, ∑ j : Fin N, |G k j| * ‖u‖ := Finset.sum_le_sum fun k _ ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j) (abs_nonneg _)
    _ = (∑ k : Fin K, ∑ j : Fin N, |G k j|) * ‖u‖ := by simp_rw [← Finset.sum_mul]

private lemma norm_mul_toEuclideanLin_le_spectralNorm_sum_abs {M K N : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ) (G : Matrix (Fin K) (Fin N) ℝ)
    (u : EuclideanSpace ℝ (Fin N)) :
    ‖(R * G).toEuclideanLin u‖ ≤
      Matrix.spectralNorm R * (∑ k : Fin K, ∑ j : Fin N, |G k j|) * ‖u‖ := by
  rw [mul_toEuclideanLin_apply]
  calc ‖R.toEuclideanLin (G.toEuclideanLin u)‖
      ≤ Matrix.spectralNorm R * ‖G.toEuclideanLin u‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm R _
    _ ≤ Matrix.spectralNorm R * ((∑ k : Fin K, ∑ j : Fin N, |G k j|) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_sum_abs G u)
          (Matrix.spectralNorm_nonneg R)
    _ = Matrix.spectralNorm R * (∑ k : Fin K, ∑ j : Fin N, |G k j|) * ‖u‖ := by ring

private lemma norm_mul_sub_norm_mul_le {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (G : Matrix (Fin K) (Fin N) ℝ) {u v : EuclideanSpace ℝ (Fin N)} {d : ℝ}
    (hd : ‖u - v‖ ≤ d) :
    ‖(R * G).toEuclideanLin u‖ - ‖(R * G).toEuclideanLin v‖ ≤
      d * (Matrix.spectralNorm R * ∑ k : Fin K, ∑ j : Fin N, |G k j|) := by
  calc ‖(R * G).toEuclideanLin u‖ - ‖(R * G).toEuclideanLin v‖
      ≤ ‖(R * G).toEuclideanLin u - (R * G).toEuclideanLin v‖ := norm_sub_norm_le _ _
    _ = ‖(R * G).toEuclideanLin (u - v)‖ := by rw [map_sub]
    _ ≤ Matrix.spectralNorm R * (∑ k : Fin K, ∑ j : Fin N, |G k j|) * ‖u - v‖ :=
        norm_mul_toEuclideanLin_le_spectralNorm_sum_abs R G (u - v)
    _ ≤ Matrix.spectralNorm R * (∑ k : Fin K, ∑ j : Fin N, |G k j|) * d :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg (Matrix.spectralNorm_nonneg R)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    _ = d * (Matrix.spectralNorm R * ∑ k : Fin K, ∑ j : Fin N, |G k j|) := mul_comm _ _

private lemma abs_inner_mul_toEuclideanLin_le {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (G : Matrix (Fin K) (Fin N) ℝ) {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1)
    {v : EuclideanSpace ℝ (Fin M)} (hv : ‖v‖ = 1) :
    |⟪(R * G).toEuclideanLin u, v⟫| ≤
      Matrix.spectralNorm R * ∑ k : Fin K, ∑ j : Fin N, |G k j| := by
  calc |⟪(R * G).toEuclideanLin u, v⟫| ≤ ‖(R * G).toEuclideanLin u‖ * ‖v‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (Matrix.spectralNorm R * (∑ k : Fin K, ∑ j : Fin N, |G k j|) * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_toEuclideanLin_le_spectralNorm_sum_abs R G u)
          (norm_nonneg _)
    _ = Matrix.spectralNorm R * ∑ k : Fin K, ∑ j : Fin N, |G k j| := by
        rw [hu, hv, mul_one, mul_one]

private lemma integrable_sum_abs_stdGaussianMatrix (K N : ℕ) :
    Integrable (fun G : Matrix (Fin K) (Fin N) ℝ ↦ ∑ k : Fin K, ∑ j : Fin N, |G k j|)
      (stdGaussianMatrix K N) := by
  refine integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hmp := (measurePreserving_eval (fun _ : Fin K × Fin N ↦ gaussianReal 0 1) (k, j)).comp
    (measurePreserving_entry_stdGaussianMatrix K N)
  exact (hmp.integrable_comp (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr
    (integrable_abs_gaussianReal 0 1)

private lemma continuous_mul_toEuclideanLin_apply {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (u : EuclideanSpace ℝ (Fin N)) :
    Continuous (fun G : Matrix (Fin K) (Fin N) ℝ ↦ (R * G).toEuclideanLin u) := by
  have heq : (fun G : Matrix (Fin K) (Fin N) ℝ ↦ (R * G).toEuclideanLin u) =
      fun G ↦ WithLp.toLp 2 fun i : Fin M ↦
        ∑ j : Fin N, (∑ k : Fin K, R i k * G k j) * u j := by
    funext G; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [heq]; fun_prop

private lemma integrable_finset_norm_mul_stdGaussianMatrix {M K N : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ)
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hUne : U.Nonempty)
    (hU : ∀ u ∈ U, ‖u‖ = 1) :
    Integrable (fun G : Matrix (Fin K) (Fin N) ℝ ↦
        U.inf' hUne fun u ↦ ‖(R * G).toEuclideanLin u‖) (stdGaussianMatrix K N) ∧
      Integrable (fun G : Matrix (Fin K) (Fin N) ℝ ↦
        U.sup' hUne fun u ↦ ‖(R * G).toEuclideanLin u‖) (stdGaussianMatrix K N) := by
  have ⟨u₀, hu₀⟩ := hUne
  have hdom := (integrable_sum_abs_stdGaussianMatrix K N).const_mul (Matrix.spectralNorm R)
  refine ⟨hdom.mono' (Continuous.finset_inf'_apply hUne fun u _ ↦
      (continuous_mul_toEuclideanLin_apply R u).norm).aestronglyMeasurable
      (ae_of_all _ fun G ↦ ?_),
    hdom.mono' (Continuous.finset_sup'_apply hUne fun u _ ↦
      (continuous_mul_toEuclideanLin_apply R u).norm).aestronglyMeasurable
      (ae_of_all _ fun G ↦ ?_)⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.le_inf' hUne _ fun _ _ ↦ norm_nonneg _)]
    exact (Finset.inf'_le _ hu₀).trans
      ((norm_mul_toEuclideanLin_le_spectralNorm_sum_abs R G u₀).trans_eq
        (by rw [hU u₀ hu₀, mul_one]))
  · have hnn : 0 ≤ U.sup' hUne fun u ↦ ‖(R * G).toEuclideanLin u‖ :=
      (norm_nonneg _).trans (Finset.le_sup' (fun u ↦ ‖(R * G).toEuclideanLin u‖) hu₀)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact Finset.sup'_le hUne _ fun u hu ↦
      (norm_mul_toEuclideanLin_le_spectralNorm_sum_abs R G u).trans_eq (by rw [hU u hu, mul_one])

private lemma inner_mul_toEuclideanLin_eq_sum {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (G : Matrix (Fin K) (Fin N) ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin M)) :
    ⟪(R * G).toEuclideanLin u, v⟫ =
      ∑ k : Fin K, ∑ j : Fin N, (Rᵀ.toEuclideanLin v) k * u j * G k j := by
  have hadj : ⟪(R * G).toEuclideanLin u, v⟫ = ⟪G.toEuclideanLin u, Rᵀ.toEuclideanLin v⟫ := by
    rw [mul_toEuclideanLin_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial R,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hadj, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_transpose_toEuclideanLin_mul_eq_inner {M K : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ) (v : EuclideanSpace ℝ (Fin M))
    (g : EuclideanSpace ℝ (Fin K)) :
    ∑ k : Fin K, (Rᵀ.toEuclideanLin v) k * g k = ⟪R.toEuclideanLin g, v⟫ := by
  have hadj : ⟪g, Rᵀ.toEuclideanLin v⟫ = ⟪R.toEuclideanLin g, v⟫ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial R,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [← hadj, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

private lemma anisotropic_gordon_sq_sub_le {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin N)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    {v₁ v₂ : EuclideanSpace ℝ (Fin M)} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    ∑ k : Fin K, ∑ j : Fin N,
        ((Rᵀ.toEuclideanLin v₁) k * u₁ j - (Rᵀ.toEuclideanLin v₂) k * u₂ j) ^ 2 ≤
      (∑ k : Fin K, ((Rᵀ.toEuclideanLin v₁) k - (Rᵀ.toEuclideanLin v₂) k) ^ 2) +
        ∑ j : Fin N, (Matrix.spectralNorm R * u₁ j - Matrix.spectralNorm R * u₂ j) ^ 2 := by
  let w₁ : EuclideanSpace ℝ (Fin K) := Rᵀ.toEuclideanLin v₁
  let w₂ : EuclideanSpace ℝ (Fin K) := Rᵀ.toEuclideanLin v₂
  let s : ℝ := Matrix.spectralNorm R
  have hw₁ : ‖w₁‖ ≤ s := (Matrix.norm_toEuclideanLin_le_spectralNorm Rᵀ v₁).trans_eq
    (by rw [Matrix.spectralNorm_transpose, hv₁, mul_one])
  have hw₂ : ‖w₂‖ ≤ s := (Matrix.norm_toEuclideanLin_le_spectralNorm Rᵀ v₂).trans_eq
    (by rw [Matrix.spectralNorm_transpose, hv₂, mul_one])
  have hw₁_sq : ∑ k : Fin K, w₁ k ^ 2 = ‖w₁‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq w₁).symm
  have hw₂_sq : ∑ k : Fin K, w₂ k ^ 2 = ‖w₂‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq w₂).symm
  have hu₁_sq : ∑ j : Fin N, u₁ j ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu₁, one_pow]
  have hu₂_sq : ∑ j : Fin N, u₂ j ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu₂, one_pow]
  have hiw : ∑ k : Fin K, w₁ k * w₂ k = ⟪w₁, w₂⟫ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hiu : ∑ j : Fin N, u₁ j * u₂ j = ⟪u₁, u₂⟫ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hLHS : ∑ k : Fin K, ∑ j : Fin N, (w₁ k * u₁ j - w₂ k * u₂ j) ^ 2 =
      ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 - 2 * ⟪w₁, w₂⟫ * ⟪u₁, u₂⟫ := by
    have hterm (k : Fin K) (j : Fin N) : (w₁ k * u₁ j - w₂ k * u₂ j) ^ 2 =
        w₁ k ^ 2 * u₁ j ^ 2 + w₂ k ^ 2 * u₂ j ^ 2 - 2 * (w₁ k * w₂ k) * (u₁ j * u₂ j) := by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw₁_sq, hw₂_sq, hu₁_sq, hu₂_sq]
    rw [show ∑ k : Fin K, 2 * (w₁ k * w₂ k) = 2 * ⟪w₁, w₂⟫ from
      by rw [← Finset.mul_sum, hiw], hiu]
    ring
  have hRHS : (∑ k : Fin K, (w₁ k - w₂ k) ^ 2) + ∑ j : Fin N, (s * u₁ j - s * u₂ j) ^ 2 =
      ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 + 2 * s ^ 2 - 2 * ⟪w₁, w₂⟫ - 2 * s ^ 2 * ⟪u₁, u₂⟫ := by
    have htw (k : Fin K) : (w₁ k - w₂ k) ^ 2 = w₁ k ^ 2 + w₂ k ^ 2 - 2 * (w₁ k * w₂ k) := by ring
    have htu (j : Fin N) : (s * u₁ j - s * u₂ j) ^ 2 =
        s ^ 2 * u₁ j ^ 2 + s ^ 2 * u₂ j ^ 2 - 2 * s ^ 2 * (u₁ j * u₂ j) := by ring
    simp_rw [htw, htu, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw₁_sq, hw₂_sq, hu₁_sq, hu₂_sq, hiw, hiu]; ring
  have hcw : ⟪w₁, w₂⟫ ≤ s ^ 2 := (real_inner_le_norm w₁ w₂).trans
    ((mul_le_mul hw₁ hw₂ (norm_nonneg _) (Matrix.spectralNorm_nonneg R)).trans_eq (sq s).symm)
  have hcu : ⟪u₁, u₂⟫ ≤ 1 := by simpa [hu₁, hu₂] using real_inner_le_norm u₁ u₂
  change ∑ k : Fin K, ∑ j : Fin N, (w₁ k * u₁ j - w₂ k * u₂ j) ^ 2 ≤
    (∑ k : Fin K, (w₁ k - w₂ k) ^ 2) + ∑ j : Fin N, (s * u₁ j - s * u₂ j) ^ 2
  rw [hLHS, hRHS]; nlinarith

private lemma exists_sphere_net_inner_ge {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) :
    ∃ (V : Finset (EuclideanSpace ℝ (Fin M))) (hVne : V.Nonempty),
      (∀ v ∈ V, ‖v‖ = 1) ∧
      ∀ w : EuclideanSpace ℝ (Fin M), (1 - δ) * ‖w‖ ≤ V.sup' hVne fun v ↦ ⟪w, v⟫ := by
  classical
  let δnn : ℝ≥0 := ⟨δ, hδ0.le⟩
  obtain ⟨V, hVsub, hVcov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin M))
      (η := δnn) (NNReal.coe_ne_zero.mp hδ0.ne')
  rw [Metric.isCover_iff_subset_iUnion_closedBall] at hVcov
  have hVne : V.Nonempty := by
    have hv0 : (WithLp.toLp 2 (Pi.single ⟨0, hM⟩ (1 : ℝ)) : EuclideanSpace ℝ (Fin M)) ∈
        Metric.sphere 0 1 := by simp
    obtain ⟨v, hv, _⟩ := Set.mem_iUnion₂.mp (hVcov hv0)
    exact ⟨v, hv⟩
  have hVnorm : ∀ v ∈ V, ‖v‖ = 1 := fun v hv ↦ by simpa [Metric.mem_sphere] using hVsub hv
  refine ⟨V, hVne, hVnorm, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · subst hw; have ⟨v₀, hv₀⟩ := hVne
    simp only [norm_zero, mul_zero, inner_zero_left]
    exact Finset.le_sup' (fun _ ↦ (0 : ℝ)) hv₀
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hsph : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hw_pos.ne']
    obtain ⟨v, hvV, hball⟩ := Set.mem_iUnion₂.mp (hVcov hsph)
    have hdist : ‖‖w‖⁻¹ • w - v‖ ≤ δ := by
      change ‖‖w‖⁻¹ • w - v‖ ≤ (δnn : ℝ); simpa [dist_eq_norm] using hball
    have hv1 : ‖v‖ = 1 := hVnorm v hvV
    have hsq : ‖‖w‖⁻¹ • w - v‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hexp : ‖‖w‖⁻¹ • w - v‖ ^ 2 = 2 - 2 * ⟪‖w‖⁻¹ • w, v⟫ := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
        inv_mul_cancel₀ hw_pos.ne', hv1]; ring
    rw [hexp] at hsq
    have hinner1 : 1 - δ ≤ ⟪‖w‖⁻¹ • w, v⟫ := by nlinarith [sq_nonneg δ]
    have hinner2 : (1 - δ) * ‖w‖ ≤ ⟪w, v⟫ := by
      rw [inner_smul_left, RCLike.conj_to_real] at hinner1
      calc (1 - δ) * ‖w‖ ≤ (‖w‖⁻¹ * ⟪w, v⟫) * ‖w‖ := mul_le_mul_of_nonneg_right hinner1 hw_pos.le
        _ = (‖w‖⁻¹ * ‖w‖) * ⟪w, v⟫ := by ring
        _ = ⟪w, v⟫ := by rw [inv_mul_cancel₀ hw_pos.ne', one_mul]
    exact hinner2.trans (Finset.le_sup' (fun v' ↦ ⟪w, v'⟫) hvV)

private lemma exists_subset_sphere_net_dist_le {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {η : ℝ} (hη0 : 0 < η) :
    ∃ U_S : Finset (EuclideanSpace ℝ (Fin N)),
      U_S.Nonempty ∧ (U_S : Set (EuclideanSpace ℝ (Fin N))) ⊆ S ∧
      (∀ u ∈ U_S, ‖u‖ = 1) ∧
      ∀ u ∈ S, ∃ u' ∈ U_S, ‖u' - u‖ ≤ 2 * η := by
  classical
  let ηnn : ℝ≥0 := ⟨η, hη0.le⟩
  obtain ⟨W, _, hWcov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin N))
      (η := ηnn) (NNReal.coe_ne_zero.mp hη0.ne')
  rw [Metric.isCover_iff_subset_iUnion_closedBall] at hWcov
  let W_S : Finset (EuclideanSpace ℝ (Fin N)) := W.filter fun w ↦ ∃ u ∈ S, ‖u - w‖ ≤ η
  have hWSne : W_S.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hSne
    obtain ⟨w, hwW, hball⟩ := Set.mem_iUnion₂.mp (hWcov (hS hu₀))
    refine ⟨w, Finset.mem_filter.mpr ⟨hwW, u₀, hu₀, ?_⟩⟩
    change ‖u₀ - w‖ ≤ (ηnn : ℝ); simpa [dist_eq_norm] using hball
  have hw_ex (w : W_S) : ∃ u ∈ S, ‖u - w.1‖ ≤ η := (Finset.mem_filter.mp w.2).2
  let chooseU : W_S → EuclideanSpace ℝ (Fin N) := fun w ↦ Classical.choose (hw_ex w)
  have hchooseU_mem (w : W_S) : chooseU w ∈ S := (Classical.choose_spec (hw_ex w)).1
  have hchooseU_dist (w : W_S) : ‖chooseU w - w.1‖ ≤ η := (Classical.choose_spec (hw_ex w)).2
  let U_S : Finset (EuclideanSpace ℝ (Fin N)) := Finset.univ.image chooseU
  have hUSne : U_S.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hWSne
    exact ⟨chooseU ⟨w₀, hw₀⟩, Finset.mem_image.mpr ⟨⟨w₀, hw₀⟩, Finset.mem_univ _, rfl⟩⟩
  have hUS_sub : (U_S : Set (EuclideanSpace ℝ (Fin N))) ⊆ S := by
    intro u hu; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    exact hchooseU_mem w
  have hUS_sph : ∀ u ∈ U_S, ‖u‖ = 1 := fun u hu ↦ by
    simpa [Metric.mem_sphere] using hS (hUS_sub hu)
  refine ⟨U_S, hUSne, hUS_sub, hUS_sph, fun u hu ↦ ?_⟩
  obtain ⟨w, hwW, hball⟩ := Set.mem_iUnion₂.mp (hWcov (hS hu))
  have huw : ‖u - w‖ ≤ η := by change ‖u - w‖ ≤ (ηnn : ℝ); simpa [dist_eq_norm] using hball
  let w' : W_S := ⟨w, Finset.mem_filter.mpr ⟨hwW, u, hu, huw⟩⟩
  refine ⟨chooseU w', Finset.mem_image.mpr ⟨w', Finset.mem_univ w', rfl⟩, ?_⟩
  calc ‖chooseU w' - u‖ = ‖(chooseU w' - w) - (u - w)‖ := by congr 1; abel
    _ ≤ ‖chooseU w' - w‖ + ‖u - w‖ := norm_sub_le _ _
    _ ≤ η + η := add_le_add (hchooseU_dist w') huw
    _ = 2 * η := by ring

private lemma lipschitzWith_of_le_add_norm {E : Type*} [NormedAddCommGroup E]
    {c : ℝ} (hc : 0 ≤ c) {F : E → ℝ} (hF : ∀ x y, F x ≤ F y + c * ‖x - y‖) :
    LipschitzWith ⟨c, hc⟩ F := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |F x - F y| ≤ c * ‖x - y‖
  rw [abs_le]
  exact ⟨by have := hF y x; rw [norm_sub_rev] at this; linarith, by linarith [hF x y]⟩

private lemma norm_mul_matOfEuclid_sub_le {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (x y : EuclideanSpace ℝ (Fin K × Fin N)) {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) :
    ‖(R * matOfEuclid K N x).toEuclideanLin u‖ - ‖(R * matOfEuclid K N y).toEuclideanLin u‖ ≤
      Matrix.spectralNorm R * ‖x - y‖ := by
  have hlin_sub :
      (R * matOfEuclid K N x).toEuclideanLin u - (R * matOfEuclid K N y).toEuclideanLin u =
        (R * matOfEuclid K N (x - y)).toEuclideanLin u := by
    ext i; simp only [PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, matOfEuclid, Matrix.of_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  calc ‖(R * matOfEuclid K N x).toEuclideanLin u‖ -
          ‖(R * matOfEuclid K N y).toEuclideanLin u‖
      ≤ ‖(R * matOfEuclid K N x).toEuclideanLin u -
          (R * matOfEuclid K N y).toEuclideanLin u‖ := norm_sub_norm_le _ _
    _ = ‖(R * matOfEuclid K N (x - y)).toEuclideanLin u‖ := by rw [hlin_sub]
    _ ≤ Matrix.spectralNorm R * ‖x - y‖ := norm_mul_matOfEuclid_le R (x - y) hu

private lemma bddAbove_norm_mul_matOfEuclid_image {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (g : EuclideanSpace ℝ (Fin K × Fin N)) :
    BddAbove ((fun u ↦ ‖(R * matOfEuclid K N g).toEuclideanLin u‖) '' S) :=
  ⟨Matrix.spectralNorm R * ‖g‖, by
    rintro _ ⟨u, hu, rfl⟩
    exact norm_mul_matOfEuclid_le R g (by simpa [Metric.mem_sphere] using hS hu)⟩

private lemma lipschitzWith_sInf_sSup_norm_mul_matOfEuclid {M K N : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ) {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    LipschitzWith ⟨Matrix.spectralNorm R, Matrix.spectralNorm_nonneg R⟩
        (fun g : EuclideanSpace ℝ (Fin K × Fin N) ↦
          sInf ((fun u ↦ ‖(R * matOfEuclid K N g).toEuclideanLin u‖) '' S)) ∧
      LipschitzWith ⟨Matrix.spectralNorm R, Matrix.spectralNorm_nonneg R⟩
        (fun g : EuclideanSpace ℝ (Fin K × Fin N) ↦
          sSup ((fun u ↦ ‖(R * matOfEuclid K N g).toEuclideanLin u‖) '' S)) := by
  refine ⟨lipschitzWith_of_le_add_norm (Matrix.spectralNorm_nonneg R) fun x y ↦ ?_,
    lipschitzWith_of_le_add_norm (Matrix.spectralNorm_nonneg R) fun x y ↦ ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_csInf (hSne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hS hu
    have hbdd : BddBelow ((fun u' ↦ ‖(R * matOfEuclid K N x).toEuclideanLin u'‖) '' S) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
    linarith [csInf_le hbdd ⟨u, hu, rfl⟩, norm_mul_matOfEuclid_sub_le R x y hu1]
  · refine csSup_le (hSne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hS hu
    linarith [le_csSup (bddAbove_norm_mul_matOfEuclid_image R hS y) ⟨u, hu, rfl⟩,
      norm_mul_matOfEuclid_sub_le R x y hu1]

private lemma integrable_sInf_sSup_norm_mul_stdGaussianMatrix {M K N : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ) {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    Integrable (fun G : Matrix (Fin K) (Fin N) ℝ ↦
        sInf ((fun u ↦ ‖(R * G).toEuclideanLin u‖) '' S)) (stdGaussianMatrix K N) ∧
      Integrable (fun G : Matrix (Fin K) (Fin N) ℝ ↦
        sSup ((fun u ↦ ‖(R * G).toEuclideanLin u‖) '' S)) (stdGaussianMatrix K N) := by
  obtain ⟨hlip_inf, hlip_sup⟩ := lipschitzWith_sInf_sSup_norm_mul_matOfEuclid R hSne hS
  have hmp := measurePreserving_toEuclidean_stdGaussianMatrix K N
  have ⟨u₀, hu₀⟩ := hSne
  have hu₀1 : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hS hu₀
  have hdom := (integrable_norm_stdGaussian (E := EuclideanSpace ℝ (Fin K × Fin N))).const_mul
    (Matrix.spectralNorm R)
  refine ⟨(hmp.integrable_comp hlip_inf.continuous.aestronglyMeasurable).mpr
      (hdom.mono' hlip_inf.continuous.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)),
    (hmp.integrable_comp hlip_sup.continuous.aestronglyMeasurable).mpr
      (hdom.mono' hlip_sup.continuous.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_))⟩
  · have hbdd : BddBelow ((fun u ↦ ‖(R * matOfEuclid K N g).toEuclideanLin u‖) '' S) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
    have h0 : 0 ≤ sInf ((fun u ↦ ‖(R * matOfEuclid K N g).toEuclideanLin u‖) '' S) :=
      le_csInf (hSne.image _) (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact (csInf_le hbdd ⟨u₀, hu₀, rfl⟩).trans (norm_mul_matOfEuclid_le R g hu₀1)
  · have h0 : 0 ≤ sSup ((fun u ↦ ‖(R * matOfEuclid K N g).toEuclideanLin u‖) '' S) :=
      (norm_nonneg _).trans
        (le_csSup (bddAbove_norm_mul_matOfEuclid_image R hS g) ⟨u₀, hu₀, rfl⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact csSup_le (hSne.image _) (by
      rintro _ ⟨u, hu, rfl⟩
      exact norm_mul_matOfEuclid_le R g (by simpa [Metric.mem_sphere] using hS hu))

private lemma measurePreserving_sumInl_stdGaussian (K N : ℕ) :
    MeasurePreserving
      (fun y : Fin K ⊕ Fin N → ℝ ↦ WithLp.toLp 2 fun k : Fin K ↦ y (Sum.inl k))
      (Measure.pi fun _ : Fin K ⊕ Fin N ↦ gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin K))) := by
  refine MeasurePreserving.comp ⟨by fun_prop, map_pi_eq_stdGaussian⟩ ?_
  have h1 := measurePreserving_fst.comp
    (measurePreserving_sumPiEquivProdPi fun _ : Fin K ⊕ Fin N ↦ gaussianReal 0 1)
  have hfun : (Prod.fst ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin K ⊕ Fin N ↦ ℝ)) =
      fun y : Fin K ⊕ Fin N → ℝ ↦ fun k : Fin K ↦ y (Sum.inl k) := by
    ext y k; simp [MeasurableEquiv.sumPiEquivProdPi]
  rwa [hfun] at h1

private lemma measurePreserving_sumInr_stdGaussian (K N : ℕ) :
    MeasurePreserving
      (fun y : Fin K ⊕ Fin N → ℝ ↦ WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j))
      (Measure.pi fun _ : Fin K ⊕ Fin N ↦ gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
  refine MeasurePreserving.comp ⟨by fun_prop, map_pi_eq_stdGaussian⟩ ?_
  have h1 := measurePreserving_snd.comp
    (measurePreserving_sumPiEquivProdPi fun _ : Fin K ⊕ Fin N ↦ gaussianReal 0 1)
  have hfun : (Prod.snd ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin K ⊕ Fin N ↦ ℝ)) =
      fun y : Fin K ⊕ Fin N → ℝ ↦ fun j : Fin N ↦ y (Sum.inr j) := by
    ext y j; simp [MeasurableEquiv.sumPiEquivProdPi]
  rwa [hfun] at h1

private lemma measurePreserving_neg_stdGaussian (N : ℕ) :
    MeasurePreserving (fun z : EuclideanSpace ℝ (Fin N) ↦ -z)
      (stdGaussian (EuclideanSpace ℝ (Fin N))) (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
  ⟨continuous_neg.measurable, stdGaussian_map { __ := LinearEquiv.neg ℝ, norm_map' := norm_neg }⟩

private lemma measureReal_stdGaussianMatrix_ge_le_of_lipschitz {K N : ℕ} {c : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin K × Fin N) → ℝ} (hF : LipschitzWith c F)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussianMatrix K N).real
        {G : Matrix (Fin K) (Fin N) ℝ |
          ε ≤ F (WithLp.toLp 2 fun p : Fin K × Fin N ↦ G p.1 p.2) -
            ∫ y : EuclideanSpace ℝ (Fin K × Fin N), F y ∂stdGaussian _} ≤
      Real.exp (-ε ^ 2 / (2 * (c : ℝ) ^ 2)) := by
  have hmp := measurePreserving_toEuclidean_stdGaussianMatrix K N
  have hpre_meas : MeasurableSet
      {g : EuclideanSpace ℝ (Fin K × Fin N) |
        ε ≤ F g - ∫ y : EuclideanSpace ℝ (Fin K × Fin N), F y ∂stdGaussian _} :=
    isClosed_le continuous_const (hF.continuous.sub continuous_const) |>.measurableSet
  have heq : (stdGaussianMatrix K N).real
        {G : Matrix (Fin K) (Fin N) ℝ |
          ε ≤ F (WithLp.toLp 2 fun p : Fin K × Fin N ↦ G p.1 p.2) -
            ∫ y : EuclideanSpace ℝ (Fin K × Fin N), F y ∂stdGaussian _} =
      (stdGaussian (EuclideanSpace ℝ (Fin K × Fin N))).real
        {g : EuclideanSpace ℝ (Fin K × Fin N) |
          ε ≤ F g - ∫ y : EuclideanSpace ℝ (Fin K × Fin N), F y ∂stdGaussian _} := by
    have hmap : (stdGaussianMatrix K N)
        {G : Matrix (Fin K) (Fin N) ℝ |
          ε ≤ F (WithLp.toLp 2 fun p : Fin K × Fin N ↦ G p.1 p.2) -
            ∫ y : EuclideanSpace ℝ (Fin K × Fin N), F y ∂stdGaussian _} =
        (Measure.map (fun G : Matrix (Fin K) (Fin N) ℝ ↦
            WithLp.toLp 2 fun p : Fin K × Fin N ↦ G p.1 p.2) (stdGaussianMatrix K N))
          {g : EuclideanSpace ℝ (Fin K × Fin N) |
            ε ≤ F g - ∫ y : EuclideanSpace ℝ (Fin K × Fin N), F y ∂stdGaussian _} := by
      rw [Measure.map_apply hmp.measurable hpre_meas]; rfl
    simp only [Measure.real, hmap, hmp.map_eq]
  rw [heq]
  exact measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hF hε

private lemma integrable_sup'_inner_toEuclideanLin {M K : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin M))) (hV : ∀ v ∈ V, ‖v‖ = 1) [Nonempty V] :
    Continuous (fun g : EuclideanSpace ℝ (Fin K) ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪R.toEuclideanLin g, v.1⟫) ∧
      Integrable (fun g : EuclideanSpace ℝ (Fin K) ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪R.toEuclideanLin g, v.1⟫)
        (stdGaussian _) := by
  have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin K) ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪R.toEuclideanLin g, v.1⟫) := by
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦ ?_
    change Continuous fun g : EuclideanSpace ℝ (Fin K) ↦
      ⟪LinearMap.toContinuousLinearMap R.toEuclideanLin g, v.1⟫
    fun_prop
  refine ⟨hcont, (integrable_norm_toEuclideanLin_stdGaussian R).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  refine ⟨le_trans (by
      have hcs : |⟪R.toEuclideanLin g, v₀.1⟫| ≤ ‖R.toEuclideanLin g‖ := by
        simpa [hV v₀.1 v₀.2, mul_one] using abs_real_inner_le_norm (R.toEuclideanLin g) v₀.1
      linarith [(abs_le.mp hcs).1])
      (Finset.le_sup' (fun v : V ↦ ⟪R.toEuclideanLin g, v.1⟫) (Finset.mem_univ v₀)),
    Finset.sup'_le _ _ fun v _ ↦ by
      simpa [hV v.1 v.2, mul_one] using real_inner_le_norm (R.toEuclideanLin g) v.1⟩

private lemma integrable_finset_inner_mul_stdGaussianMatrix {M K N : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ)
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hU : ∀ u ∈ U, ‖u‖ = 1)
    (V : Finset (EuclideanSpace ℝ (Fin M))) (hV : ∀ v ∈ V, ‖v‖ = 1)
    [Nonempty U] [Nonempty V] :
    Integrable (fun G : Matrix (Fin K) (Fin N) ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
          Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪(R * G).toEuclideanLin u.1, v.1⟫)
      (stdGaussianMatrix K N) ∧
      Integrable (fun G : Matrix (Fin K) (Fin N) ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : U × V ↦
          ⟪(R * G).toEuclideanLin p.1.1, p.2.1⟫) (stdGaussianMatrix K N) := by
  have hdom := (integrable_sum_abs_stdGaussianMatrix K N).const_mul (Matrix.spectralNorm R)
  obtain ⟨u₀⟩ := (inferInstance : Nonempty U); obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  refine ⟨hdom.mono' (Continuous.finset_inf'_apply Finset.univ_nonempty fun u _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦
        (continuous_mul_toEuclideanLin_apply R u.1).inner continuous_const).aestronglyMeasurable
      (ae_of_all _ fun G ↦ ?_),
    hdom.mono' (Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ ↦
      (continuous_mul_toEuclideanLin_apply R p.1.1).inner continuous_const).aestronglyMeasurable
      (ae_of_all _ fun G ↦ ?_)⟩
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨Finset.le_inf' _ _ fun u _ ↦ le_trans (by linarith [(abs_le.mp
        (abs_inner_mul_toEuclideanLin_le R G (hU u.1 u.2) (hV v₀.1 v₀.2))).1])
        (Finset.le_sup' (fun v : V ↦ _) (Finset.mem_univ v₀)),
      (Finset.inf'_le _ (Finset.mem_univ u₀)).trans (Finset.sup'_le _ _ fun v _ ↦
        (le_abs_self _).trans (abs_inner_mul_toEuclideanLin_le R G (hU u₀.1 u₀.2) (hV v.1 v.2)))⟩
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by linarith [(abs_le.mp
        (abs_inner_mul_toEuclideanLin_le R G (hU u₀.1 u₀.2) (hV v₀.1 v₀.2))).1])
        (Finset.le_sup' (fun p : U × V ↦ _) (Finset.mem_univ (u₀, v₀))),
      Finset.sup'_le _ _ fun p _ ↦ (le_abs_self _).trans
        (abs_inner_mul_toEuclideanLin_le R G (hU p.1.1 p.1.2) (hV p.2.1 p.2.2))⟩

private lemma eval_B_sum_eq {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (y : Fin K ⊕ Fin N → ℝ) (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin M)) :
    (∑ b : Fin K ⊕ Fin N,
      (Sum.elim (fun k ↦ (Rᵀ.toEuclideanLin v) k)
        (fun j ↦ Matrix.spectralNorm R * u j) : Fin K ⊕ Fin N → ℝ) b * y b) =
      ⟪R.toEuclideanLin (WithLp.toLp 2 fun k : Fin K ↦ y (Sum.inl k)), v⟫ +
        Matrix.spectralNorm R * ⟪WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j), u⟫ := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  refine congrArg₂ (· + ·) ?_ ?_
  · change ∑ k : Fin K, (Rᵀ.toEuclideanLin v) k *
      (WithLp.toLp 2 fun k' : Fin K ↦ y (Sum.inl k')) k = _
    exact sum_transpose_toEuclideanLin_mul_eq_inner R v _
  · rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring

end SharedHelpers

/-! ### 3. Anisotropic Gordon minimum-norm lower bound and escape tails -/

section AnisotropicGordon

private lemma integral_anisotropic_gordon_rhs_le {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hUne : U.Nonempty) (hU : ∀ u ∈ U, ‖u‖ = 1)
    (V : Finset (EuclideanSpace ℝ (Fin M))) (hV : ∀ v ∈ V, ‖v‖ = 1)
    [Nonempty U] [Nonempty V] :
    (∫ x, (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ∑ a : (Fin K × Fin N) ⊕ Unit,
            (Sum.elim (fun p ↦ (Rᵀ.toEuclideanLin v.1) p.1 * u.1 p.2)
              (fun _ ↦ Matrix.spectralNorm R) :
                (Fin K × Fin N) ⊕ Unit → ℝ) a * x a)
        ∂Measure.pi fun _ : (Fin K × Fin N) ⊕ Unit ↦ gaussianReal 0 1) ≤
      ∫ G : Matrix (Fin K) (Fin N) ℝ,
        (U.inf' hUne fun u ↦ ‖(R * G).toEuclideanLin u‖) ∂stdGaussianMatrix K N := by
  let μ₁ := Measure.pi fun _ : (Fin K × Fin N) ⊕ Unit ↦ gaussianReal 0 1
  let Gof : ((Fin K × Fin N) ⊕ Unit → ℝ) → Matrix (Fin K) (Fin N) ℝ :=
    fun x ↦ Matrix.of fun k j ↦ x (Sum.inl (k, j))
  let fG : Matrix (Fin K) (Fin N) ℝ → ℝ := fun G ↦
    Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪(R * G).toEuclideanLin u.1, v.1⟫
  have hmpG : MeasurePreserving Gof μ₁ (stdGaussianMatrix K N) := by
    have h1 := (measurePreserving_of_pi_stdGaussianMatrix K N).comp (measurePreserving_fst.comp
      (measurePreserving_sumPiEquivProdPi fun _ : (Fin K × Fin N) ⊕ Unit ↦ gaussianReal 0 1))
    have hfun : ((fun z : Fin K × Fin N → ℝ ↦ Matrix.of fun k j ↦ z (k, j)) ∘ Prod.fst ∘
        (MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin K × Fin N) ⊕ Unit ↦ ℝ)) = Gof := by
      ext x k j; simp [Gof, MeasurableEquiv.sumPiEquivProdPi]
    rwa [hfun] at h1
  have hshift (x : (Fin K × Fin N) ⊕ Unit → ℝ) :
      (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ∑ a : (Fin K × Fin N) ⊕ Unit,
            (Sum.elim (fun p ↦ (Rᵀ.toEuclideanLin v.1) p.1 * u.1 p.2)
              (fun _ ↦ Matrix.spectralNorm R) :
                (Fin K × Fin N) ⊕ Unit → ℝ) a * x a) =
        fG (Gof x) + Matrix.spectralNorm R * x (Sum.inr ()) := by
    have heval (u : U) (v : V) :
        (∑ a : (Fin K × Fin N) ⊕ Unit,
          (Sum.elim (fun p ↦ (Rᵀ.toEuclideanLin v.1) p.1 * u.1 p.2)
            (fun _ ↦ Matrix.spectralNorm R) : (Fin K × Fin N) ⊕ Unit → ℝ) a * x a) =
          ⟪(R * Gof x).toEuclideanLin u.1, v.1⟫ + Matrix.spectralNorm R * x (Sum.inr ()) := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.univ_punit,
        Finset.sum_singleton, Fintype.sum_prod_type]
      congr 1; rw [inner_mul_toEuclideanLin_eq_sum]; rfl
    simp_rw [heval, finset_sup'_add_const, finset_inf'_add_const]; rfl
  have hmp_inr := measurePreserving_eval
    (fun _ : (Fin K × Fin N) ⊕ Unit ↦ gaussianReal 0 1) (Sum.inr ())
  have hξ0 : ∫ x : (Fin K × Fin N) ⊕ Unit → ℝ, x (Sum.inr ()) ∂μ₁ = 0 := by
    have h := integral_map (μ := μ₁) (f := fun t : ℝ ↦ t)
      hmp_inr.measurable.aemeasurable continuous_id.aestronglyMeasurable
    rw [hmp_inr.map_eq, integral_id_gaussianReal] at h; exact h.symm
  have hcont : Continuous fG :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun u _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦
        (continuous_mul_toEuclideanLin_apply R u.1).inner continuous_const
  have hintG := (integrable_finset_inner_mul_stdGaussianMatrix R U hU V hV).1
  have hmain_int : Integrable (fun x ↦ fG (Gof x)) μ₁ :=
    (hmpG.integrable_comp hcont.aestronglyMeasurable).mpr hintG
  have hξ_int : Integrable (fun x ↦ Matrix.spectralNorm R * x (Sum.inr ())) μ₁ :=
    ((hmp_inr.integrable_comp continuous_id.aestronglyMeasurable).mpr
      ((integrable_abs_gaussianReal 0 1).mono' continuous_id.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simp))).const_mul _
  change (∫ x, _ ∂μ₁) ≤ _
  simp_rw [hshift]
  rw [integral_add hmain_int hξ_int, integral_const_mul, hξ0, mul_zero, add_zero]
  have hLHS_eq : (∫ x, fG (Gof x) ∂μ₁) = ∫ G, fG G ∂stdGaussianMatrix K N := by
    rw [← hmpG.map_eq, integral_map hmpG.measurable.aemeasurable hcont.aestronglyMeasurable]
  rw [hLHS_eq]
  refine integral_mono hintG (integrable_finset_norm_mul_stdGaussianMatrix R U hUne hU).1
    fun G ↦ Finset.le_inf' _ _ fun u hu ↦
      (Finset.inf'_le _ (Finset.mem_univ (⟨u, hu⟩ : U))).trans
        (Finset.sup'_le _ _ fun v _ ↦
          (real_inner_le_norm _ _).trans_eq (by rw [hV v.1 v.2, mul_one]))

private lemma integral_anisotropic_gordon_lhs_ge {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hUne : U.Nonempty) (hU : ∀ u ∈ U, ‖u‖ = 1)
    (V : Finset (EuclideanSpace ℝ (Fin M))) (hV : ∀ v ∈ V, ‖v‖ = 1)
    [Nonempty U] [Nonempty V] :
    (∫ g : EuclideanSpace ℝ (Fin K),
        (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ⟪R.toEuclideanLin g, v.1⟫) ∂stdGaussian _) -
      Matrix.spectralNorm R * gaussianWidthSet (U : Set (EuclideanSpace ℝ (Fin N))) ≤
    ∫ y, (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
        ∑ b : Fin K ⊕ Fin N,
          (Sum.elim (fun k ↦ (Rᵀ.toEuclideanLin v.1) k)
            (fun j ↦ Matrix.spectralNorm R * u.1 j) : Fin K ⊕ Fin N → ℝ) b * y b)
      ∂Measure.pi fun _ : Fin K ⊕ Fin N ↦ gaussianReal 0 1 := by
  let μ₂ := Measure.pi fun _ : Fin K ⊕ Fin N ↦ gaussianReal 0 1
  let gOf : (Fin K ⊕ Fin N → ℝ) → EuclideanSpace ℝ (Fin K) :=
    fun y ↦ WithLp.toLp 2 fun k : Fin K ↦ y (Sum.inl k)
  let hOf : (Fin K ⊕ Fin N → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun y ↦ WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)
  have hinf_sup_split (y : Fin K ⊕ Fin N → ℝ) :
      (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ∑ b : Fin K ⊕ Fin N,
            (Sum.elim (fun k ↦ (Rᵀ.toEuclideanLin v.1) k)
              (fun j ↦ Matrix.spectralNorm R * u.1 j) : Fin K ⊕ Fin N → ℝ) b * y b) =
        (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ⟪R.toEuclideanLin (gOf y), v.1⟫) -
          Matrix.spectralNorm R *
            sSup ((fun u' ↦ ⟪-hOf y, u'⟫) '' (U : Set (EuclideanSpace ℝ (Fin N)))) := by
    simp_rw [eval_B_sum_eq, finset_sup'_add_const]
    have himg : (fun u' ↦ ⟪-hOf y, u'⟫) '' (U : Set (EuclideanSpace ℝ (Fin N))) =
        (fun u : U ↦ ⟪-hOf y, u.1⟫) '' ((Finset.univ : Finset U) : Set U) := by ext r; simp
    rw [himg, ← Finset.sup'_eq_csSup_image Finset.univ Finset.univ_nonempty]
    have hs0 : 0 ≤ Matrix.spectralNorm R := Matrix.spectralNorm_nonneg R
    apply le_antisymm
    · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun u : U ↦ ⟪-hOf y, u.1⟫)
      have hle := Finset.inf'_le (fun u : U ↦
        (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪R.toEuclideanLin (gOf y), v.1⟫) +
          Matrix.spectralNorm R * ⟪hOf y, u.1⟫) (Finset.mem_univ u₀)
      rw [inner_neg_left] at hu₀; nlinarith
    · refine Finset.le_inf' _ _ fun u _ ↦ ?_
      have hle := Finset.le_sup' (fun u' : U ↦ ⟪-hOf y, u'.1⟫) (Finset.mem_univ u)
      rw [inner_neg_left] at hle; nlinarith
  have hmpg := measurePreserving_sumInl_stdGaussian K N
  have hmph :=
    (measurePreserving_neg_stdGaussian N).comp (measurePreserving_sumInr_stdGaussian K N)
  obtain ⟨hsupV_cont, hsupV_int⟩ := integrable_sup'_inner_toEuclideanLin R V hV
  have hUbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin N))) :=
    Metric.isBounded_closedBall.subset fun u hu ↦ mem_closedBall_zero_iff.mpr (hU u hu).le
  have hsupU_cont := continuous_sSup_inner (Finset.coe_nonempty.mpr hUne) hUbdd
  have hsupU_int := integrable_sSup_inner_stdGaussian (E := EuclideanSpace ℝ (Fin N)) hUbdd
  have hint1 : Integrable (fun y : Fin K ⊕ Fin N → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪R.toEuclideanLin (gOf y), v.1⟫) μ₂ :=
    (hmpg.integrable_comp hsupV_cont.aestronglyMeasurable).mpr hsupV_int
  have hint2 : Integrable (fun y : Fin K ⊕ Fin N → ℝ ↦ Matrix.spectralNorm R *
      sSup ((fun u' ↦ ⟪-hOf y, u'⟫) '' (U : Set (EuclideanSpace ℝ (Fin N))))) μ₂ :=
    ((hmph.integrable_comp hsupU_cont.aestronglyMeasurable).mpr hsupU_int).const_mul _
  have hV_eq : (∫ g : EuclideanSpace ℝ (Fin K),
      (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪R.toEuclideanLin g, v.1⟫)
        ∂stdGaussian _) =
      ∫ y : Fin K ⊕ Fin N → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
        ⟪R.toEuclideanLin (gOf y), v.1⟫) ∂μ₂ := by
    rw [← hmpg.map_eq, integral_map hmpg.measurable.aemeasurable hsupV_cont.aestronglyMeasurable]
  have hU_eq : gaussianWidthSet (U : Set (EuclideanSpace ℝ (Fin N))) =
      ∫ y : Fin K ⊕ Fin N → ℝ, sSup ((fun u' ↦ ⟪-hOf y, u'⟫) ''
        (U : Set (EuclideanSpace ℝ (Fin N)))) ∂μ₂ := by
    rw [gaussianWidthSet_def, ← hmph.map_eq,
      integral_map hmph.measurable.aemeasurable hsupU_cont.aestronglyMeasurable]; rfl
  change _ ≤ ∫ y, _ ∂μ₂
  simp_rw [hinf_sup_split]
  rw [integral_sub hint1 hint2, integral_const_mul, hV_eq, hU_eq]

/-- **Anisotropic Gordon minimum-norm expectation lower bound (finite subsets of the sphere).**
For any `R : Matrix (Fin M) (Fin K) ℝ`, finite nonempty subset `U` of the unit sphere in
`EuclideanSpace ℝ (Fin N)`, and `G ~ stdGaussianMatrix K N`,
`𝔼‖R g‖ - ‖R‖₂ * ω(U) ≤ ∫ G, inf'_{u ∈ U} ‖(R * G) u‖`. -/
theorem integral_finsetInf_norm_mul_stdGaussianMatrix_ge {M K N : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ)
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hUne : U.Nonempty)
    (hU : ∀ u ∈ U, ‖u‖ = 1) :
    (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) -
        Matrix.spectralNorm R * gaussianWidthSet (U : Set (EuclideanSpace ℝ (Fin N))) ≤
      ∫ G : Matrix (Fin K) (Fin N) ℝ,
        (U.inf' hUne fun u ↦ ‖(R * G).toEuclideanLin u‖) ∂stdGaussianMatrix K N := by
  classical
  by_cases hM : M = 0
  · subst hM; have hR0 : R = 0 := by ext i; exact Fin.elim0 i
    subst hR0
    simp [Matrix.spectralNorm_zero]
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    have : Nonempty U := hUne.coe_sort
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set aR := ∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _
    set rhs := ∫ G : Matrix (Fin K) (Fin N) ℝ,
      (U.inf' hUne fun u ↦ ‖(R * G).toEuclideanLin u‖) ∂stdGaussianMatrix K N
    have haR_nonneg : 0 ≤ aR := integral_nonneg fun _ ↦ norm_nonneg _
    have hrhs_nonneg : 0 ≤ rhs :=
      integral_nonneg fun _ ↦ Finset.le_inf' hUne _ fun _ _ ↦ norm_nonneg _
    let δ : ℝ := min (1 / 2 : ℝ) (ε / (aR + rhs + 1))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    obtain ⟨V, hVne, hVnorm, hnet_norm⟩ := exists_sphere_net_inner_ge hMpos hδ0 (min_le_left _ _)
    have : Nonempty V := hVne.coe_sort
    let s : ℝ := Matrix.spectralNorm R
    let A : U → V → (Fin K × Fin N) ⊕ Unit → ℝ := fun u v ↦
      Sum.elim (fun p ↦ (Rᵀ.toEuclideanLin v.1) p.1 * u.1 p.2) (fun _ ↦ s)
    let B : U → V → Fin K ⊕ Fin N → ℝ := fun u v ↦
      Sum.elim (fun k ↦ (Rᵀ.toEuclideanLin v.1) k) (fun j ↦ s * u.1 j)
    have hdiag (u : U) (v : V) :
        ∑ a : (Fin K × Fin N) ⊕ Unit, A u v a ^ 2 = ∑ b : Fin K ⊕ Fin N, B u v b ^ 2 := by
      simp only [A, B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.univ_punit,
        Finset.sum_singleton, Fintype.sum_prod_type]
      have hu1 : ∑ j : Fin N, u.1 j ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hU u.1 u.2, one_pow]
      simp_rw [mul_pow, ← Finset.mul_sum, hu1, mul_one]
    have hsame (u : U) (v₁ v₂ : V) :
        ∑ b : Fin K ⊕ Fin N, (B u v₁ b - B u v₂ b) ^ 2 ≤
          ∑ a : (Fin K × Fin N) ⊕ Unit, (A u v₁ a - A u v₂ a) ^ 2 := by
      simp only [A, B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.univ_punit,
        Finset.sum_singleton, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Fintype.sum_prod_type]
      have hu1 : ∑ j : Fin N, u.1 j ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hU u.1 u.2, one_pow]
      have hterm (k : Fin K) (j : Fin N) :
          ((Rᵀ.toEuclideanLin v₁.1) k * u.1 j - (Rᵀ.toEuclideanLin v₂.1) k * u.1 j) ^ 2 =
            ((Rᵀ.toEuclideanLin v₁.1) k - (Rᵀ.toEuclideanLin v₂.1) k) ^ 2 * u.1 j ^ 2 := by ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hu1, mul_one]; simp
    have hdiff (u₁ u₂ : U) (v₁ v₂ : V) (_ : u₁ ≠ u₂) :
        ∑ a : (Fin K × Fin N) ⊕ Unit, (A u₁ v₁ a - A u₂ v₂ a) ^ 2 ≤
          ∑ b : Fin K ⊕ Fin N, (B u₁ v₁ b - B u₂ v₂ b) ^ 2 := by
      simp only [A, B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.univ_punit,
        Finset.sum_singleton, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Fintype.sum_prod_type]
      exact anisotropic_gordon_sq_sub_le R (hU u₁.1 u₁.2) (hU u₂.1 u₂.2)
        (hVnorm v₁.1 v₁.2) (hVnorm v₂.1 v₂.2)
    have hgordon := integral_inf'_sup'_ge_of_gordon_pi_gaussianReal A B hdiag hsame hdiff
    have hRHS_le := integral_anisotropic_gordon_rhs_le R U hUne hU V hVnorm
    have hterm1 : (1 - δ) * aR ≤
        ∫ g : EuclideanSpace ℝ (Fin K),
          (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪R.toEuclideanLin g, v.1⟫)
            ∂stdGaussian _ := by
      rw [← integral_const_mul]
      exact integral_mono ((integrable_norm_toEuclideanLin_stdGaussian R).const_mul _)
        (integrable_sup'_inner_toEuclideanLin R V hVnorm).2 fun g ↦
          (hnet_norm (R.toEuclideanLin g)).trans (Finset.sup'_le hVne _ fun v hv ↦
            Finset.le_sup' (fun v' : V ↦ ⟪R.toEuclideanLin g, v'.1⟫) (Finset.mem_univ ⟨v, hv⟩))
    have hLHS_ge := integral_anisotropic_gordon_lhs_ge R U hUne hU V hVnorm
    have hδ_err : δ * aR ≤ ε := min_div_mul_le hε.le haR_nonneg hrhs_nonneg
    linarith

/-- **Anisotropic Gordon minimum-norm expectation lower bound (arbitrary sphere subsets).**
For any `R : Matrix (Fin M) (Fin K) ℝ` and nonempty `S ⊆ Metric.sphere 0 1`,
`𝔼‖R g‖ - ‖R‖₂ * ω(S) ≤ ∫ G, sInf ((fun u ↦ ‖(R * G) u‖) '' S) ∂stdGaussianMatrix K N`. -/
theorem integral_sInf_norm_mul_stdGaussianMatrix_ge {M K N : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) -
        Matrix.spectralNorm R * gaussianWidthSet S ≤
      ∫ G : Matrix (Fin K) (Fin N) ℝ,
        sInf ((fun u ↦ ‖(R * G).toEuclideanLin u‖) '' S) ∂stdGaussianMatrix K N := by
  classical
  have hSbdd : Bornology.IsBounded S := Metric.isBounded_closedBall.subset fun u hu ↦
    mem_closedBall_zero_iff.mpr (by simpa [Metric.mem_sphere] using hS hu : ‖u‖ = 1).le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set Cabs := Matrix.spectralNorm R * ∫ G : Matrix (Fin K) (Fin N) ℝ,
    (∑ k : Fin K, ∑ j : Fin N, |G k j|) ∂stdGaussianMatrix K N
  have hCabs_nn : 0 ≤ Cabs := mul_nonneg (Matrix.spectralNorm_nonneg R)
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let η : ℝ := min (1 / 2 : ℝ) (ε / (2 * Cabs + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  obtain ⟨U_S, hUSne, hUS_sub, hUS_sph, hUS_cov⟩ := exists_subset_sphere_net_dist_le hSne hS hη0
  have hfin := integral_finsetInf_norm_mul_stdGaussianMatrix_ge R U_S hUSne hUS_sph
  have hw_mono := gaussianWidthSet_mono hUS_sub hSbdd
  have hpt (G : Matrix (Fin K) (Fin N) ℝ) :
      (U_S.inf' hUSne fun u ↦ ‖(R * G).toEuclideanLin u‖) ≤
        sInf ((fun u ↦ ‖(R * G).toEuclideanLin u‖) '' S) +
          2 * η * (Matrix.spectralNorm R * ∑ k : Fin K, ∑ j : Fin N, |G k j|) := by
    rw [← sub_le_iff_le_add]; refine le_csInf (hSne.image _) ?_; rintro _ ⟨u, hu, rfl⟩
    obtain ⟨u', hu', hu_close⟩ := hUS_cov u hu
    linarith [norm_mul_sub_norm_mul_le R G hu_close,
      Finset.inf'_le (fun u'' : EuclideanSpace ℝ (Fin N) ↦ ‖(R * G).toEuclideanLin u''‖) hu']
  have hint_sInf := (integrable_sInf_sSup_norm_mul_stdGaussianMatrix R hSne hS).1
  have hint_sum := ((integrable_sum_abs_stdGaussianMatrix K N).const_mul
    (Matrix.spectralNorm R)).const_mul (2 * η)
  have hint_mono :
      (∫ G, (U_S.inf' hUSne fun u ↦ ‖(R * G).toEuclideanLin u‖) ∂stdGaussianMatrix K N) ≤
      (∫ G, sInf ((fun u ↦ ‖(R * G).toEuclideanLin u‖) '' S) ∂stdGaussianMatrix K N) +
        2 * η * Cabs := by
    calc _ ≤ ∫ G, (sInf ((fun u ↦ ‖(R * G).toEuclideanLin u‖) '' S) +
          2 * η * (Matrix.spectralNorm R * ∑ k : Fin K, ∑ j : Fin N, |G k j|))
          ∂stdGaussianMatrix K N :=
          integral_mono (integrable_finset_norm_mul_stdGaussianMatrix R U_S hUSne hUS_sph).1
            (hint_sInf.add hint_sum) hpt
      _ = _ := by rw [integral_add hint_sInf hint_sum, integral_const_mul, integral_const_mul]
  have hη_err : 2 * η * Cabs ≤ ε := two_mul_min_div_mul_le hε.le hCabs_nn
  have hs_mul := mul_le_mul_of_nonneg_left hw_mono (Matrix.spectralNorm_nonneg R)
  linarith

private lemma anisotropic_tail_of_lipschitz_upper {M K N : ℕ} {R : Matrix (Fin M) (Fin K) ℝ}
    (hR : R ≠ 0) {F : EuclideanSpace ℝ (Fin K × Fin N) → ℝ}
    (hF : LipschitzWith ⟨Matrix.spectralNorm R, Matrix.spectralNorm_nonneg R⟩ F)
    {E : Set (Matrix (Fin K) (Fin N) ℝ)} {m t : ℝ} (hmt : m ≤ t)
    (hm : ∫ g : EuclideanSpace ℝ (Fin K × Fin N), F g ∂stdGaussian _ ≤ m)
    (hE : ∀ G ∈ E, t ≤ F (WithLp.toLp 2 fun p : Fin K × Fin N ↦ G p.1 p.2)) :
    (stdGaussianMatrix K N).real E ≤
      Real.exp (-(t - m) ^ 2 / (2 * Matrix.spectralNorm R ^ 2)) := by
  have _ := (Matrix.spectralNorm_nonneg R).lt_of_ne' (mt (Matrix.spectralNorm_eq_zero_iff R).mp hR)
  have hconc := measureReal_stdGaussianMatrix_ge_le_of_lipschitz hF (ε := t - m)
    (sub_nonneg.mpr hmt)
  have hsub : E ⊆ {G : Matrix (Fin K) (Fin N) ℝ |
      t - m ≤ F (WithLp.toLp 2 fun p : Fin K × Fin N ↦ G p.1 p.2) -
        ∫ y : EuclideanSpace ℝ (Fin K × Fin N), F y ∂stdGaussian _} := by
    intro G hG; simp only [Set.mem_ofPred]; linarith [hE G hG]
  exact (measureReal_mono hsub).trans hconc

/-- **Anisotropic Gordon's Escape Through a Mesh:** for `R ≠ 0`, nonempty `S ⊆ Metric.sphere 0 1`,
and `t ≤ 𝔼‖R g‖ - ‖R‖₂ * ω(S)`,
`(stdGaussianMatrix K N).real {G | ∃ u ∈ S, ‖(R * G) u‖ ≤ t} ≤
  exp (-(𝔼‖R g‖ - ‖R‖₂ * ω(S) - t) ^ 2 / (2 * ‖R‖₂ ^ 2))`. -/
theorem anisotropic_gordon_escape_tail {M K N : ℕ}
    {R : Matrix (Fin M) (Fin K) ℝ} (hR : R ≠ 0)
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    {t : ℝ}
    (ht : t ≤ (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) -
      Matrix.spectralNorm R * gaussianWidthSet S) :
    (stdGaussianMatrix K N).real
        {G : Matrix (Fin K) (Fin N) ℝ | ∃ u ∈ S, ‖(R * G).toEuclideanLin u‖ ≤ t} ≤
      Real.exp (-((∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) -
        Matrix.spectralNorm R * gaussianWidthSet S - t) ^ 2 /
          (2 * Matrix.spectralNorm R ^ 2)) := by
  let F : EuclideanSpace ℝ (Fin K × Fin N) → ℝ := fun g ↦
    sInf ((fun u ↦ ‖(R * matOfEuclid K N g).toEuclideanLin u‖) '' S)
  obtain ⟨hlip_inf, _⟩ := lipschitzWith_sInf_sSup_norm_mul_matOfEuclid R hSne hS
  have hlip_neg : LipschitzWith ⟨Matrix.spectralNorm R, Matrix.spectralNorm_nonneg R⟩ (-F) := by
    refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
    simp only [Pi.neg_apply, Real.dist_eq, neg_sub_neg]; rw [dist_comm g₁ g₂]
    simpa only [Real.dist_eq] using hlip_inf.dist_le_mul g₂ g₁
  have hmp := measurePreserving_toEuclidean_stdGaussianMatrix K N
  have hexp_ge : (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) -
      Matrix.spectralNorm R * gaussianWidthSet S ≤
      ∫ g : EuclideanSpace ℝ (Fin K × Fin N), F g ∂stdGaussian _ := by
    have heq : (∫ g : EuclideanSpace ℝ (Fin K × Fin N), F g ∂stdGaussian _) =
        ∫ G : Matrix (Fin K) (Fin N) ℝ,
          sInf ((fun u ↦ ‖(R * G).toEuclideanLin u‖) '' S) ∂stdGaussianMatrix K N := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        hlip_inf.continuous.aestronglyMeasurable]; rfl
    rw [heq]; exact integral_sInf_norm_mul_stdGaussianMatrix_ge R hSne hS
  have hneg : ∫ g : EuclideanSpace ℝ (Fin K × Fin N), (-F) g ∂stdGaussian _ =
      -∫ g : EuclideanSpace ℝ (Fin K × Fin N), F g ∂stdGaussian _ := integral_neg F
  have htail := anisotropic_tail_of_lipschitz_upper hR hlip_neg
    (E := {G : Matrix (Fin K) (Fin N) ℝ | ∃ u ∈ S, ‖(R * G).toEuclideanLin u‖ ≤ t})
    (m := -((∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) -
      Matrix.spectralNorm R * gaussianWidthSet S)) (t := -t) (neg_le_neg ht)
    (by rw [hneg]; linarith) (by
      rintro G ⟨u, hu, hGu⟩
      have hbdd : BddBelow ((fun u' ↦ ‖(R * G).toEuclideanLin u'‖) '' S) :=
        ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
      exact neg_le_neg ((csInf_le hbdd ⟨u, hu, rfl⟩).trans hGu))
  simpa only [neg_sub_neg] using htail

/-- **Explicit Frobenius–spectral anisotropic Gordon escape tail bound:** for `R ≠ 0`, nonempty
`S ⊆ Metric.sphere 0 1`, and `t ≤ √(‖R‖_F^2 - ‖R‖_2^2) - ‖R‖₂ * ω(S)`,
`(stdGaussianMatrix K N).real {G | ∃ u ∈ S, ‖(R * G) u‖ ≤ t} ≤
  exp (-(√(‖R‖_F^2 - ‖R‖_2^2) - ‖R‖₂ * ω(S) - t) ^ 2 / (2 * ‖R‖₂ ^ 2))`. -/
theorem anisotropic_gordon_escape_tail_frobenius {M K N : ℕ}
    {R : Matrix (Fin M) (Fin K) ℝ} (hR : R ≠ 0)
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    {t : ℝ}
    (ht : t ≤ Real.sqrt ((∑ i : Fin M, ∑ k : Fin K, R i k ^ 2) - Matrix.spectralNorm R ^ 2) -
      Matrix.spectralNorm R * gaussianWidthSet S) :
    (stdGaussianMatrix K N).real
        {G : Matrix (Fin K) (Fin N) ℝ | ∃ u ∈ S, ‖(R * G).toEuclideanLin u‖ ≤ t} ≤
      Real.exp (-(Real.sqrt ((∑ i : Fin M, ∑ k : Fin K, R i k ^ 2) -
        Matrix.spectralNorm R ^ 2) - Matrix.spectralNorm R * gaussianWidthSet S - t) ^ 2 /
          (2 * Matrix.spectralNorm R ^ 2)) := by
  have ha := sqrt_frobenius_sq_sub_spectralNorm_sq_le_integral_norm_toEuclideanLin R
  have htail := anisotropic_gordon_escape_tail hR hSne hS (t := t) (by linarith)
  refine htail.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity)))
  have hle1 : 0 ≤ Real.sqrt ((∑ i : Fin M, ∑ k : Fin K, R i k ^ 2) -
      Matrix.spectralNorm R ^ 2) - Matrix.spectralNorm R * gaussianWidthSet S - t := by linarith
  have hle2 : Real.sqrt ((∑ i : Fin M, ∑ k : Fin K, R i k ^ 2) -
      Matrix.spectralNorm R ^ 2) - Matrix.spectralNorm R * gaussianWidthSet S - t ≤
      (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) -
        Matrix.spectralNorm R * gaussianWidthSet S - t := by linarith
  nlinarith [pow_le_pow_left₀ hle1 hle2 2]

end AnisotropicGordon

/-! ### 4. Anisotropic Slepian maximum-norm upper bound and upper tail -/

section AnisotropicSlepian

private lemma integral_anisotropic_slepian_rhs_le {M K N : ℕ} (R : Matrix (Fin M) (Fin K) ℝ)
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hUne : U.Nonempty) (hU : ∀ u ∈ U, ‖u‖ = 1)
    (V : Finset (EuclideanSpace ℝ (Fin M))) (hV : ∀ v ∈ V, ‖v‖ = 1)
    [Nonempty U] [Nonempty V] :
    (∫ y, (Finset.univ.sup' Finset.univ_nonempty fun p : U × V ↦
        ∑ b : Fin K ⊕ Fin N,
          (Sum.elim (fun k ↦ (Rᵀ.toEuclideanLin p.2.1) k)
            (fun j ↦ Matrix.spectralNorm R * p.1.1 j) : Fin K ⊕ Fin N → ℝ) b * y b)
        ∂Measure.pi fun _ : Fin K ⊕ Fin N ↦ gaussianReal 0 1) ≤
      (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) +
        Matrix.spectralNorm R * gaussianWidthSet (U : Set (EuclideanSpace ℝ (Fin N))) := by
  let μ₂ := Measure.pi fun _ : Fin K ⊕ Fin N ↦ gaussianReal 0 1
  let B : (U × V) → Fin K ⊕ Fin N → ℝ := fun p b ↦
    Sum.elim (fun k ↦ (Rᵀ.toEuclideanLin p.2.1) k) (fun j ↦ Matrix.spectralNorm R * p.1.1 j) b
  let gOf : (Fin K ⊕ Fin N → ℝ) → EuclideanSpace ℝ (Fin K) :=
    fun y ↦ WithLp.toLp 2 fun k : Fin K ↦ y (Sum.inl k)
  let hOf : (Fin K ⊕ Fin N → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun y ↦ WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)
  have hmpg := measurePreserving_sumInl_stdGaussian K N
  have hmph := measurePreserving_sumInr_stdGaussian K N
  have hUbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin N))) :=
    Metric.isBounded_closedBall.subset fun u hu ↦ mem_closedBall_zero_iff.mpr (hU u hu).le
  have hY_pt (y : Fin K ⊕ Fin N → ℝ) :
      (Finset.univ.sup' Finset.univ_nonempty fun p : U × V ↦ ∑ b : Fin K ⊕ Fin N, B p b * y b) ≤
        ‖R.toEuclideanLin (gOf y)‖ + Matrix.spectralNorm R *
          sSup ((fun u ↦ ⟪hOf y, u⟫) '' (U : Set (EuclideanSpace ℝ (Fin N)))) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    rw [show ∑ b : Fin K ⊕ Fin N, B p b * y b =
        ⟪R.toEuclideanLin (gOf y), p.2.1⟫ + Matrix.spectralNorm R * ⟪hOf y, p.1.1⟫ from
      eval_B_sum_eq R y p.1.1 p.2.1]
    refine add_le_add ((real_inner_le_norm _ _).trans_eq (by rw [hV p.2.1 p.2.2, mul_one]))
      (mul_le_mul_of_nonneg_left (le_csSup ⟨‖hOf y‖, by
        rintro _ ⟨u, hu, rfl⟩; exact (real_inner_le_norm _ _).trans_eq (by rw [hU u hu, mul_one])⟩
        ⟨p.1.1, p.1.2, rfl⟩) (Matrix.spectralNorm_nonneg R))
  have hnormR_cont : Continuous (fun g : EuclideanSpace ℝ (Fin K) ↦ ‖R.toEuclideanLin g‖) := by
    change Continuous fun g : EuclideanSpace ℝ (Fin K) ↦
      ‖LinearMap.toContinuousLinearMap R.toEuclideanLin g‖
    fun_prop
  have hsupU_cont := continuous_sSup_inner (Finset.coe_nonempty.mpr hUne) hUbdd
  have hcomp1_int : Integrable (fun y ↦ ‖R.toEuclideanLin (gOf y)‖) μ₂ :=
    (hmpg.integrable_comp hnormR_cont.aestronglyMeasurable).mpr
      (integrable_norm_toEuclideanLin_stdGaussian R)
  have hcomp2_int : Integrable (fun y ↦ Matrix.spectralNorm R *
      sSup ((fun u ↦ ⟪hOf y, u⟫) '' (U : Set (EuclideanSpace ℝ (Fin N))))) μ₂ :=
    ((hmph.integrable_comp hsupU_cont.aestronglyMeasurable).mpr
      (integrable_sSup_inner_stdGaussian hUbdd)).const_mul _
  have hcomp_h_int : Integrable (fun y ↦ Matrix.spectralNorm R * ‖hOf y‖) μ₂ :=
    ((hmph.integrable_comp continuous_norm.aestronglyMeasurable).mpr
      (integrable_norm_stdGaussian (E := EuclideanSpace ℝ (Fin N)))).const_mul _
  have hB_int : Integrable (fun y : Fin K ⊕ Fin N → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun p : U × V ↦
        ∑ b : Fin K ⊕ Fin N, B p b * y b) μ₂ := by
    have hcontB : Continuous (fun y : Fin K ⊕ Fin N → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : U × V ↦
          ∑ b : Fin K ⊕ Fin N, B p b * y b) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ ↦ by fun_prop
    refine (hcomp1_int.add hcomp_h_int).mono' hcontB.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    obtain ⟨p₀⟩ := (inferInstance : Nonempty (U × V))
    have hbd (p : U × V) : |∑ b : Fin K ⊕ Fin N, B p b * y b| ≤
        ‖R.toEuclideanLin (gOf y)‖ + Matrix.spectralNorm R * ‖hOf y‖ := by
      rw [eval_B_sum_eq R y p.1.1 p.2.1]
      refine (abs_add_le _ _).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans_eq (by rw [hV p.2.1 p.2.2, mul_one])) ?_)
      rw [abs_mul, abs_of_nonneg (Matrix.spectralNorm_nonneg R)]
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans_eq (by rw [hU p.1.1 p.1.2, mul_one]))
        (Matrix.spectralNorm_nonneg R)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by linarith [(abs_le.mp (hbd p₀)).1])
        (Finset.le_sup' (fun p : U × V ↦ _) (Finset.mem_univ p₀)),
      Finset.sup'_le _ _ fun p _ ↦ (le_abs_self _).trans (hbd p)⟩
  calc _ ≤ ∫ y, (‖R.toEuclideanLin (gOf y)‖ + Matrix.spectralNorm R *
          sSup ((fun u ↦ ⟪hOf y, u⟫) '' (U : Set (EuclideanSpace ℝ (Fin N))))) ∂μ₂ :=
        integral_mono hB_int (hcomp1_int.add hcomp2_int) hY_pt
    _ = (∫ y, ‖R.toEuclideanLin (gOf y)‖ ∂μ₂) + Matrix.spectralNorm R *
          ∫ y, sSup ((fun u ↦ ⟪hOf y, u⟫) '' (U : Set (EuclideanSpace ℝ (Fin N)))) ∂μ₂ := by
        rw [integral_add hcomp1_int hcomp2_int, integral_const_mul]
    _ = _ := by
        congr 1
        · rw [← hmpg.map_eq,
            integral_map hmpg.measurable.aemeasurable hnormR_cont.aestronglyMeasurable]
        · congr 1
          rw [gaussianWidthSet_def, ← hmph.map_eq,
            integral_map hmph.measurable.aemeasurable hsupU_cont.aestronglyMeasurable]

/-- **Anisotropic Slepian maximum-norm expectation upper bound (finite subsets of the sphere).**
For any `R : Matrix (Fin M) (Fin K) ℝ` and finite nonempty `U ⊆ Metric.sphere 0 1`,
`∫ G, sup'_{u ∈ U} ‖(R * G) u‖ ≤ 𝔼‖R g‖ + ‖R‖₂ * ω(U)`. -/
theorem integral_finsetSup_norm_mul_stdGaussianMatrix_le {M K N : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ)
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hUne : U.Nonempty)
    (hU : ∀ u ∈ U, ‖u‖ = 1) :
    ∫ G : Matrix (Fin K) (Fin N) ℝ,
        (U.sup' hUne fun u ↦ ‖(R * G).toEuclideanLin u‖) ∂stdGaussianMatrix K N ≤
      (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) +
        Matrix.spectralNorm R * gaussianWidthSet (U : Set (EuclideanSpace ℝ (Fin N))) := by
  classical
  by_cases hM : M = 0
  · subst hM; have hR0 : R = 0 := by ext i; exact Fin.elim0 i
    subst hR0; simp [Matrix.spectralNorm_zero]
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    have : Nonempty U := hUne.coe_sort
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set lhs := ∫ G : Matrix (Fin K) (Fin N) ℝ,
      (U.sup' hUne fun u ↦ ‖(R * G).toEuclideanLin u‖) ∂stdGaussianMatrix K N
    have ⟨u₀, hu₀⟩ := hUne
    have hlhs_nonneg : 0 ≤ lhs := integral_nonneg fun G ↦
      (norm_nonneg _).trans (Finset.le_sup' (fun u ↦ ‖(R * G).toEuclideanLin u‖) hu₀)
    let δ : ℝ := min (1 / 2 : ℝ) (ε / (lhs + 1))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    obtain ⟨V, hVne, hVnorm, hnet_norm⟩ := exists_sphere_net_inner_ge hMpos hδ0 (min_le_left _ _)
    have : Nonempty V := hVne.coe_sort
    let A : (U × V) → (Fin K × Fin N) → ℝ := fun p q ↦ (Rᵀ.toEuclideanLin p.2.1) q.1 * p.1.1 q.2
    let B : (U × V) → (Fin K ⊕ Fin N) → ℝ := fun p b ↦
      Sum.elim (fun k ↦ (Rᵀ.toEuclideanLin p.2.1) k) (fun j ↦ Matrix.spectralNorm R * p.1.1 j) b
    have hcomp (p₁ p₂ : U × V) :
        ∑ q : Fin K × Fin N, (A p₁ q - A p₂ q) ^ 2 ≤
          ∑ b : Fin K ⊕ Fin N, (B p₁ b - B p₂ b) ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
      exact anisotropic_gordon_sq_sub_le R (hU p₁.1.1 p₁.1.2) (hU p₂.1.1 p₂.1.2)
        (hVnorm p₁.2.1 p₁.2.2) (hVnorm p₂.2.1 p₂.2.2)
    have hSF := integral_sup'_le_of_sq_sub_le_pi_gaussianReal A B hcomp
    have hmpG := measurePreserving_of_pi_stdGaussianMatrix K N
    have hcontG : Continuous (fun G : Matrix (Fin K) (Fin N) ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : U × V ↦
          ⟪(R * G).toEuclideanLin p.1.1, p.2.1⟫) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ ↦
        (continuous_mul_toEuclideanLin_apply R p.1.1).inner continuous_const
    have hintG_sup := (integrable_finset_inner_mul_stdGaussianMatrix R U hU V hVnorm).2
    have hstep1 : (1 - δ) * lhs ≤
        ∫ g : Fin K × Fin N → ℝ,
          (Finset.univ.sup' Finset.univ_nonempty fun p : U × V ↦ ∑ q : Fin K × Fin N, A p q * g q)
          ∂Measure.pi fun _ : Fin K × Fin N ↦ gaussianReal 0 1 := by
      have heq_A : (∫ g : Fin K × Fin N → ℝ,
          (Finset.univ.sup' Finset.univ_nonempty fun p : U × V ↦
            ∑ q : Fin K × Fin N, A p q * g q)
          ∂Measure.pi fun _ : Fin K × Fin N ↦ gaussianReal 0 1) =
          ∫ G : Matrix (Fin K) (Fin N) ℝ,
            (Finset.univ.sup' Finset.univ_nonempty fun p : U × V ↦
              ⟪(R * G).toEuclideanLin p.1.1, p.2.1⟫) ∂stdGaussianMatrix K N := by
        rw [← hmpG.map_eq, integral_map hmpG.measurable.aemeasurable hcontG.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
        dsimp only [A]
        exact congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun p ↦ by
          rw [Fintype.sum_prod_type]; dsimp only; rw [inner_mul_toEuclideanLin_eq_sum]; rfl)
      rw [heq_A, ← integral_const_mul]
      refine integral_mono
        ((integrable_finset_norm_mul_stdGaussianMatrix R U hUne hU).2.const_mul _)
        hintG_sup fun G ↦ ?_
      obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup' hUne
        fun u ↦ ‖(R * G).toEuclideanLin u‖
      have h1 : (1 - δ) * ‖(R * G).toEuclideanLin u‖ ≤
          V.sup' hVne fun v ↦ ⟪(R * G).toEuclideanLin u, v⟫ :=
        hnet_norm ((R * G).toEuclideanLin u)
      have h2 : (V.sup' hVne fun v ↦ ⟪(R * G).toEuclideanLin u, v⟫) ≤
          Finset.univ.sup' Finset.univ_nonempty fun p : U × V ↦
            ⟪(R * G).toEuclideanLin p.1.1, p.2.1⟫ :=
        Finset.sup'_le hVne _ fun v hv ↦
          Finset.le_sup' (fun p : U × V ↦ ⟪(R * G).toEuclideanLin p.1.1, p.2.1⟫)
            (Finset.mem_univ ((⟨u, hu⟩ : U), (⟨v, hv⟩ : V)))
      rw [hmax]
      exact h1.trans h2
    have hstep2 := integral_anisotropic_slepian_rhs_le R U hUne hU V hVnorm
    have hδ_err : δ * lhs ≤ ε := by
      have h := min_div_mul_le hε.le hlhs_nonneg le_rfl
      rwa [add_zero] at h
    linarith

/-- **Anisotropic Slepian maximum-norm expectation upper bound (arbitrary sphere subsets).**
For any `R : Matrix (Fin M) (Fin K) ℝ` and nonempty `S ⊆ Metric.sphere 0 1`,
`∫ G, sSup ((fun u ↦ ‖(R * G) u‖) '' S) ∂stdGaussianMatrix K N ≤ 𝔼‖R g‖ + ‖R‖₂ * ω(S)`. -/
theorem integral_sSup_norm_mul_stdGaussianMatrix_le {M K N : ℕ}
    (R : Matrix (Fin M) (Fin K) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ∫ G : Matrix (Fin K) (Fin N) ℝ,
        sSup ((fun u ↦ ‖(R * G).toEuclideanLin u‖) '' S) ∂stdGaussianMatrix K N ≤
      (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) +
        Matrix.spectralNorm R * gaussianWidthSet S := by
  classical
  have hSbdd : Bornology.IsBounded S :=
    Metric.isBounded_closedBall.subset fun u hu ↦
      mem_closedBall_zero_iff.mpr (by simpa [Metric.mem_sphere] using hS hu : ‖u‖ = 1).le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set Cabs := Matrix.spectralNorm R * ∫ G : Matrix (Fin K) (Fin N) ℝ,
    (∑ k : Fin K, ∑ j : Fin N, |G k j|) ∂stdGaussianMatrix K N
  have hCabs_nonneg : 0 ≤ Cabs := mul_nonneg (Matrix.spectralNorm_nonneg R)
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let η : ℝ := min (1 / 2 : ℝ) (ε / (2 * Cabs + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  obtain ⟨U_S, hUSne, hUS_sub, hUS_sph, hUS_cov⟩ := exists_subset_sphere_net_dist_le hSne hS hη0
  have hfin := integral_finsetSup_norm_mul_stdGaussianMatrix_le R U_S hUSne hUS_sph
  have hw_mono := gaussianWidthSet_mono hUS_sub hSbdd
  have hpt (G : Matrix (Fin K) (Fin N) ℝ) :
      sSup ((fun u ↦ ‖(R * G).toEuclideanLin u‖) '' S) ≤
        (U_S.sup' hUSne fun u ↦ ‖(R * G).toEuclideanLin u‖) +
          2 * η * (Matrix.spectralNorm R * ∑ k : Fin K, ∑ j : Fin N, |G k j|) := by
    refine csSup_le (hSne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨u', hu', hu_close⟩ := hUS_cov u hu
    rw [norm_sub_rev] at hu_close
    linarith [norm_mul_sub_norm_mul_le R G hu_close,
      Finset.le_sup' (fun u'' : EuclideanSpace ℝ (Fin N) ↦ ‖(R * G).toEuclideanLin u''‖) hu']
  have hint_sup := (integrable_finset_norm_mul_stdGaussianMatrix R U_S hUSne hUS_sph).2
  have hint_sum := ((integrable_sum_abs_stdGaussianMatrix K N).const_mul
    (Matrix.spectralNorm R)).const_mul (2 * η)
  have hint_mono :
      (∫ G : Matrix (Fin K) (Fin N) ℝ,
        sSup ((fun u ↦ ‖(R * G).toEuclideanLin u‖) '' S) ∂stdGaussianMatrix K N) ≤
      (∫ G : Matrix (Fin K) (Fin N) ℝ,
        (U_S.sup' hUSne fun u ↦ ‖(R * G).toEuclideanLin u‖) ∂stdGaussianMatrix K N) +
        2 * η * Cabs := by
    calc _ ≤ ∫ G : Matrix (Fin K) (Fin N) ℝ,
          ((U_S.sup' hUSne fun u ↦ ‖(R * G).toEuclideanLin u‖) +
            2 * η * (Matrix.spectralNorm R * ∑ k : Fin K, ∑ j : Fin N, |G k j|))
          ∂stdGaussianMatrix K N :=
          integral_mono (integrable_sInf_sSup_norm_mul_stdGaussianMatrix R hSne hS).2
            (hint_sup.add hint_sum) hpt
      _ = _ := by rw [integral_add hint_sup hint_sum, integral_const_mul, integral_const_mul]
  have hη_err : 2 * η * Cabs ≤ ε := two_mul_min_div_mul_le hε.le hCabs_nonneg
  have hs_mul := mul_le_mul_of_nonneg_left hw_mono (Matrix.spectralNorm_nonneg R)
  linarith

/-- **Anisotropic Slepian upper-tail concentration:** for `R ≠ 0`, nonempty
`S ⊆ Metric.sphere 0 1`, and `𝔼‖R g‖ + ‖R‖₂ * ω(S) ≤ t`,
`(stdGaussianMatrix K N).real {G | t ≤ sSup ((fun u ↦ ‖(R * G) u‖) '' S)} ≤
  exp (-(t - (𝔼‖R g‖ + ‖R‖₂ * ω(S))) ^ 2 / (2 * ‖R‖₂ ^ 2))`. -/
theorem anisotropic_slepian_norm_upper_tail {M K N : ℕ}
    {R : Matrix (Fin M) (Fin K) ℝ} (hR : R ≠ 0)
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    {t : ℝ}
    (ht : (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) +
      Matrix.spectralNorm R * gaussianWidthSet S ≤ t) :
    (stdGaussianMatrix K N).real
        {G : Matrix (Fin K) (Fin N) ℝ |
          t ≤ sSup ((fun u ↦ ‖(R * G).toEuclideanLin u‖) '' S)} ≤
      Real.exp (-(t - ((∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) +
        Matrix.spectralNorm R * gaussianWidthSet S)) ^ 2 /
          (2 * Matrix.spectralNorm R ^ 2)) := by
  let F : EuclideanSpace ℝ (Fin K × Fin N) → ℝ := fun g ↦
    sSup ((fun u ↦ ‖(R * matOfEuclid K N g).toEuclideanLin u‖) '' S)
  obtain ⟨_, hlip_sup⟩ := lipschitzWith_sInf_sSup_norm_mul_matOfEuclid R hSne hS
  have hmp := measurePreserving_toEuclidean_stdGaussianMatrix K N
  have hexp_le : ∫ g : EuclideanSpace ℝ (Fin K × Fin N), F g ∂stdGaussian _ ≤
      (∫ g : EuclideanSpace ℝ (Fin K), ‖R.toEuclideanLin g‖ ∂stdGaussian _) +
        Matrix.spectralNorm R * gaussianWidthSet S := by
    have heq : (∫ g : EuclideanSpace ℝ (Fin K × Fin N), F g ∂stdGaussian _) =
        ∫ G : Matrix (Fin K) (Fin N) ℝ,
          sSup ((fun u ↦ ‖(R * G).toEuclideanLin u‖) '' S) ∂stdGaussianMatrix K N := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        hlip_sup.continuous.aestronglyMeasurable]; rfl
    rw [heq]; exact integral_sSup_norm_mul_stdGaussianMatrix_le R hSne hS
  exact anisotropic_tail_of_lipschitz_upper hR hlip_sup ht hexp_le fun _ hG ↦ hG

end AnisotropicSlepian

/-! ### 5. Base-case and non-identity anisotropic witnesses -/

section Witnesses

/-- **Zero-matrix base-case witness:** for `R = 0` and any nonempty `S ⊆ Metric.sphere 0 1`,
all quantities in the anisotropic Gordon and Slepian bounds vanish identically. -/
theorem anisotropic_gordon_zero_matrix_witness {M K N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty) :
    (∫ g : EuclideanSpace ℝ (Fin K),
        ‖(0 : Matrix (Fin M) (Fin K) ℝ).toEuclideanLin g‖ ∂stdGaussian _) = 0 ∧
      Matrix.spectralNorm (0 : Matrix (Fin M) (Fin K) ℝ) = 0 ∧
      (∫ G : Matrix (Fin K) (Fin N) ℝ,
        sInf ((fun u ↦ ‖((0 : Matrix (Fin M) (Fin K) ℝ) * G).toEuclideanLin u‖) '' S)
          ∂stdGaussianMatrix K N) = 0 ∧
      (∫ G : Matrix (Fin K) (Fin N) ℝ,
        sSup ((fun u ↦ ‖((0 : Matrix (Fin M) (Fin K) ℝ) * G).toEuclideanLin u‖) '' S)
          ∂stdGaussianMatrix K N) = 0 := by
  have himg (G : Matrix (Fin K) (Fin N) ℝ) :
      ((fun u ↦ ‖((0 : Matrix (Fin M) (Fin K) ℝ) * G).toEuclideanLin u‖) '' S) = {(0 : ℝ)} := by
    ext r; simp only [Set.mem_image, Matrix.zero_mul, map_zero, LinearMap.zero_apply, norm_zero,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨u₀, hu₀⟩ := hSne; ⟨u₀, hu₀, h.symm⟩⟩
  refine ⟨by simp, Matrix.spectralNorm_zero, ?_, ?_⟩ <;> simp_rw [himg] <;> simp

/-- **Isotropic `2 × 2` identity witness:** for `R = 1 : Matrix (Fin 2) (Fin 2) ℝ`, we have
`‖R‖₂ = 1`, `‖R‖_F^2 = 2`, `1 ≤ 𝔼‖g‖ ≤ √2`, and the anisotropic escape tail on a singleton
gives `(stdGaussianMatrix 2 2).real {G | ‖(1 * G) e₀‖ ≤ 1 / 2} ≤ exp (-1 / 8)`. -/
theorem anisotropic_gordon_finTwo_identity_witness :
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    Matrix.spectralNorm R = 1 ∧
      (∑ i : Fin 2, ∑ k : Fin 2, R i k ^ 2) = 2 ∧
      1 ≤ (∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ∧
      (∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ≤ √2 ∧
      (stdGaussianMatrix 2 2).real
          {G : Matrix (Fin 2) (Fin 2) ℝ |
            ‖(R * G).toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))‖ ≤ 1 / 2} ≤
        Real.exp (-1 / 8) := by
  intro R
  have hR_ne : R ≠ 0 := one_ne_zero
  have hs : Matrix.spectralNorm R = 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.spectralNorm_eq_l2OpNorm, show R = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) from
      Matrix.diagonal_one.symm, Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num) (by simp)
  have hfrob : ∑ i : Fin 2, ∑ k : Fin 2, R i k ^ 2 = 2 := by simp [R, Fin.sum_univ_two]; norm_num
  have hlow : 1 ≤ ∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _ := by
    have h := sqrt_frobenius_sq_sub_spectralNorm_sq_le_integral_norm_toEuclideanLin R
    rw [hfrob, hs] at h; exact (by norm_num : (1 : ℝ) ≤ √(2 - 1 ^ 2)).trans h
  have hhigh : ∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _ ≤ √2 := by
    have h := integral_norm_toEuclideanLin_le_sqrt_frobenius_sq R; rw [hfrob] at h; exact h
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hS : ({u₀} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.sphere 0 1 := fun u hu ↦ by
    simp [Set.mem_singleton_iff.mp hu, u₀]
  have htail := anisotropic_gordon_escape_tail_frobenius hR_ne (Set.singleton_nonempty u₀) hS
    (t := 1 / 2) (by rw [hfrob, hs, gaussianWidthSet_singleton]; norm_num)
  have hset : {G : Matrix (Fin 2) (Fin 2) ℝ | ∃ u ∈ ({u₀} : Set _),
      ‖(R * G).toEuclideanLin u‖ ≤ 1 / 2} =
      {G : Matrix (Fin 2) (Fin 2) ℝ | ‖(R * G).toEuclideanLin u₀‖ ≤ 1 / 2} := by ext G; simp
  rw [hset, hfrob, hs, gaussianWidthSet_singleton] at htail
  have hexp :
      Real.exp (-(√(2 - 1 ^ 2) - 1 * 0 - 1 / 2) ^ 2 / (2 * 1 ^ 2)) = Real.exp (-1 / 8) := by
    congr 1; norm_num
  exact ⟨hs, hfrob, hlow, hhigh, htail.trans_eq hexp⟩

/-- **Anisotropic `2 × 2` diagonal witness:** for `R = Matrix.diagonal ![2, 1]`, we have
`R ≠ 0`, `‖R‖₂ = 2`, `‖R‖_F^2 = 5`, `Var[‖R g‖] ≤ 4`, and `1 ≤ 𝔼‖R g‖ ≤ √5`. -/
theorem anisotropic_gordon_finTwo_diagonal_witness :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    R ≠ 0 ∧
      Matrix.spectralNorm R = 2 ∧
      (∑ i : Fin 2, ∑ k : Fin 2, R i k ^ 2) = 5 ∧
      Var[fun g : EuclideanSpace ℝ (Fin 2) ↦ ‖R.toEuclideanLin g‖; stdGaussian _] ≤ 4 ∧
      1 ≤ (∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ∧
      (∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ≤ √5 := by
  intro R
  have hR_ne : R ≠ 0 := fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [R] at h0
  have hs : Matrix.spectralNorm R = 2 := by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.spectralNorm_eq_l2OpNorm]; change ‖Matrix.diagonal ![2, 1]‖ = 2
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_two).mpr
      (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)) ?_
    simpa using norm_le_pi_norm (![2, 1] : Fin 2 → ℝ) 0
  have hfrob : ∑ i : Fin 2, ∑ k : Fin 2, R i k ^ 2 = 5 := by simp [R, Fin.sum_univ_two]; norm_num
  have hvar : Var[fun g : EuclideanSpace ℝ (Fin 2) ↦ ‖R.toEuclideanLin g‖; stdGaussian _] ≤ 4 := by
    have h := variance_norm_toEuclideanLin_stdGaussian_le R; rw [hs] at h; norm_num at h; exact h
  have hlow : 1 ≤ ∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _ := by
    have h := sqrt_frobenius_sq_sub_spectralNorm_sq_le_integral_norm_toEuclideanLin R
    rw [hfrob, hs] at h; norm_num at h; exact h
  have hhigh : ∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _ ≤ √5 := by
    have h := integral_norm_toEuclideanLin_le_sqrt_frobenius_sq R; rw [hfrob] at h; exact h
  exact ⟨hR_ne, hs, hfrob, hvar, hlow, hhigh⟩

end Witnesses

end ProbabilityTheory
