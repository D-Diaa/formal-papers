/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Sub-Gaussian Sample Mean and Sample Covariance Spectral Concentration

Reusable high-dimensional statistics infrastructure connecting scalar and vector sub-Gaussian
moment-generating bounds (`ProbabilityTheory.HasSubgaussianMGF`,
`ProbabilityTheory.IsSubgaussianVec`) with exponential-power Orlicz norms, single-sphere-net
spectral-norm discretization for symmetric matrices, and non-asymptotic spectral-norm concentration
for uncentered empirical second-moment matrices and mean-centered empirical covariance matrices
around `ProbabilityTheory.secondMomentMatrix`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.empiricalSecondMoment`: uncentered empirical second-moment matrix
  $n^{-1} \sum_{i=1}^n z_i z_i^\top$ for a finite Euclidean sample.
* `PaperLib.ProbabilityTheory.centeredEmpiricalCov`: mean-centered empirical covariance matrix
  $n^{-1} \sum_{i=1}^n (X_i - \bar{X}_n)(X_i - \bar{X}_n)^\top$.

## Main results

* `PaperLib.ProbabilityTheory.HasSubgaussianMGF.integrable_sq`,
  `PaperLib.ProbabilityTheory.HasSubgaussianMGF.integral_sq_sub_integral`,
  `PaperLib.ProbabilityTheory.HasSubgaussianMGF.eLuxemburgNorm_expPowerYoung_two_le`,
  `PaperLib.ProbabilityTheory.HasSubgaussianMGF.orliczPsiNorm_two_le`,
  `PaperLib.ProbabilityTheory.HasSubgaussianMGF.eLuxemburgNorm_sq_sub_integral_le`: scalar
  sub-Gaussian MGF to $\psi_2$-Orlicz norm ($\sqrt{6 c}$) and centered-square $\psi_1$-Orlicz norm
  ($8 c$).
* `PaperLib.ProbabilityTheory.exists_mem_sphere_abs_inner_eq_spectralNorm`,
  `PaperLib.ProbabilityTheory.spectralNorm_le_of_isHermitian_isCover_sphere`,
  `PaperLib.ProbabilityTheory.spectralNorm_vecMulVec_self`: Rayleigh-quotient attainment and
  single sphere-net discretization for symmetric matrices, plus rank-one outer-product spectral
  norm.
* `PaperLib.ProbabilityTheory.inner_secondMomentMatrix_eq_integral_sq`,
  `PaperLib.ProbabilityTheory.IsSubgaussianVec.inner_secondMomentMatrix_eq_integral_sq`,
  `PaperLib.ProbabilityTheory.empiricalSecondMoment_def`,
  `PaperLib.ProbabilityTheory.empiricalSecondMoment_apply`,
  `PaperLib.ProbabilityTheory.isHermitian_empiricalSecondMoment`,
  `PaperLib.ProbabilityTheory.inner_empiricalSecondMoment`,
  `PaperLib.ProbabilityTheory.subgaussian_secondMoment_spectralNorm_tail`,
  `PaperLib.ProbabilityTheory.subgaussian_secondMoment_spectralNorm_prob_ge`: quadratic-form
  bridges and non-asymptotic spectral concentration for empirical second-moment matrices.
* `PaperLib.ProbabilityTheory.isSubgaussianVec_sampleMean`,
  `PaperLib.ProbabilityTheory.subgaussian_sampleMean_norm_ge_le`,
  `PaperLib.ProbabilityTheory.subgaussian_sampleMean_norm_gt_le`,
  `PaperLib.ProbabilityTheory.centeredEmpiricalCov_def`,
  `PaperLib.ProbabilityTheory.centeredEmpiricalCov_apply`,
  `PaperLib.ProbabilityTheory.isHermitian_centeredEmpiricalCov`,
  `PaperLib.ProbabilityTheory.centeredEmpiricalCov_eq_sub_mean`,
  `PaperLib.ProbabilityTheory.subgaussian_centeredEmpiricalCov_spectralNorm_tail`,
  `PaperLib.ProbabilityTheory.subgaussian_centeredEmpiricalCov_spectralNorm_prob_ge`: sample mean
  Euclidean norm concentration, centered empirical covariance algebraic decomposition, and
  centered sample covariance spectral concentration.
* `PaperLib.ProbabilityTheory.secondMomentMatrix_rademacherEuclideanVec`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_subgaussian_covariance_sample`: isotropic
  Rademacher population second moment ($I_d$) and multi-sample non-vacuity and mean-shift
  separation witness.

## References

* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge University
  Press, Cambridge, 2018, `doi:10.1017/9781108231596`.
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge Series in
  Statistical and Probabilistic Mathematics, vol. 48, Cambridge University Press, Cambridge, 2019,
  `doi:10.1017/9781108627771`.

## Tags

sub-Gaussian vector, Orlicz norm, empirical second moment, sample covariance,
spectral norm concentration, sphere net
-/

public section
noncomputable section

open MeasureTheory Metric Real Set
open _root_.ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal
  _root_.ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Sub-Gaussian MGF to $\psi_2$-Orlicz Norm and Centered Square $\psi_1$ Bound -/

namespace HasSubgaussianMGF

section OrliczBridges

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

/-- Every $c$-sub-Gaussian scalar random variable has an integrable square $X^2$. -/
theorem integrable_sq (hX : HasSubgaussianMGF X c μ) : Integrable (fun ω ↦ X ω ^ 2) μ :=
  (hX.memLp 2).integrable_sq

/-- On a probability space, the centered square $X^2 - \mathbb{E}[X^2]$ of a $c$-sub-Gaussian
random variable has expectation zero. -/
theorem integral_sq_sub_integral [IsProbabilityMeasure μ] (hX : HasSubgaussianMGF X c μ) :
    ∫ ω, (X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂μ) ∂μ = 0 := by
  rw [integral_sub (HasSubgaussianMGF.integrable_sq hX) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self]

/-- Scalar $c$-sub-Gaussian MGF control implies the extended $\psi_2$-Orlicz Luxemburg norm bound
$\|X\|_{\psi_2, \mu}^{\mathrm{ext}} \le \sqrt{6} \sqrt{c}$ on a probability space. -/
theorem eLuxemburgNorm_expPowerYoung_two_le [IsProbabilityMeasure μ]
    (hX : HasSubgaussianMGF X c μ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≤
      ENNReal.ofReal (Real.sqrt 6 * Real.sqrt c) := by
  have hY2 := isYoungFunction_expPowerYoung (p := 2) one_le_two
  rcases eq_zero_or_pos c with rfl | hc
  · rw [NNReal.coe_zero, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero]
    rw [MeasureTheory.eLuxemburgNorm_congr_ae hX.ae_eq_zero_of_hasSubgaussianMGF_zero,
      MeasureTheory.eLuxemburgNorm_zero_of_map_zero hY2.map_zero]
  · set s : ℝ := Real.sqrt (2 * c)
    have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
    have htail : ∀ t : ℝ, 0 ≤ t →
        μ {ω | t ≤ ‖X ω‖} ≤ ENNReal.ofReal (2 * Real.exp (-((t / s) ^ 2))) := fun t ht ↦ by
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : -t ^ 2 / (2 * (c : ℝ)) = -((t / s) ^ 2) := by
        rw [div_pow, Real.sq_sqrt (by positivity), neg_div]
      simpa only [Real.norm_eq_abs, heq] using hX.measure_abs_ge_le hc ht
    refine (eLuxemburgNorm_expPowerYoung_two_le_of_tail hX.aemeasurable.aestronglyMeasurable
      zero_lt_two hs htail).trans_eq ?_
    congr 1
    rw [show (1 + 2 : ℝ) = 3 by norm_num, show s = Real.sqrt 2 * Real.sqrt c from
      Real.sqrt_mul zero_le_two c, ← mul_assoc, ← Real.sqrt_mul (by norm_num)]
    norm_num

/-- Real-valued $\psi_2$-Orlicz norm bound $\|X\|_{\psi_2, \mu} \le \sqrt{6} \sqrt{c}$ for a
$c$-sub-Gaussian random variable on a probability space. -/
theorem orliczPsiNorm_two_le [IsProbabilityMeasure μ] (hX : HasSubgaussianMGF X c μ) :
    orliczPsiNorm 2 X μ ≤ Real.sqrt 6 * Real.sqrt c := by
  rw [orliczPsiNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (HasSubgaussianMGF.eLuxemburgNorm_expPowerYoung_two_le hX)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Centered-square $\psi_1$-Orlicz bound: on a probability space, if $X$ is $c$-sub-Gaussian,
then $\|X^2 - \mathbb{E}[X^2]\|_{\psi_1, \mu}^{\mathrm{ext}} \le 8 c$. -/
theorem eLuxemburgNorm_sq_sub_integral_le [IsProbabilityMeasure μ]
    (hX : HasSubgaussianMGF X c μ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
        (fun ω ↦ X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂μ) μ ≤ ENNReal.ofReal (8 * c) := by
  have hY1 := isYoungFunction_expPowerYoung (p := 1) le_rfl
  have hXm : AEStronglyMeasurable X μ := hX.aemeasurable.aestronglyMeasurable
  set m : ℝ := ∫ ω', X ω' ^ 2 ∂μ
  have hm0 : 0 ≤ m := integral_nonneg fun ω ↦ sq_nonneg (X ω)
  have hmc : m ≤ c := hX.integral_sq_le
  have hsq : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ X ω * X ω) μ ≤
      ENNReal.ofReal (6 * c) := by
    refine (eLuxemburgNorm_expPowerYoung_one_mul_le hXm hXm).trans ?_
    refine (mul_le_mul' (HasSubgaussianMGF.eLuxemburgNorm_expPowerYoung_two_le hX)
      (HasSubgaussianMGF.eLuxemburgNorm_expPowerYoung_two_le hX)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    have hc2 : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt c.coe_nonneg
    calc (Real.sqrt 6 * Real.sqrt c) * (Real.sqrt 6 * Real.sqrt c)
        = (Real.sqrt 6 * Real.sqrt 6) * (Real.sqrt c * Real.sqrt c) := by ring
      _ = 6 * c := by rw [h6, hc2]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hconst : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun _ : Ω ↦ -m) μ ≤
      ENNReal.ofReal (2 * c) := by
    refine (eLuxemburgNorm_expPowerYoung_one_const (μ := μ) (-m)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_neg, abs_of_nonneg hm0, div_le_iff₀ (Real.log_pos one_lt_two)]
    nlinarith
  have hfun : (fun ω ↦ X ω ^ 2 - m) = (fun ω ↦ X ω * X ω) + (fun _ ↦ -m) := by
    ext ω; simp [sq, sub_eq_add_neg]
  rw [hfun]
  refine (MeasureTheory.eLuxemburgNorm_add_le hY1 (hXm.mul hXm) aestronglyMeasurable_const).trans ?_
  exact (add_le_add hsq hconst).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)

end OrliczBridges

end HasSubgaussianMGF

/-! ### 2. Symmetric Matrix Spectral Norm via Single Sphere Net and Outer Products -/

section SymmetricSphereNet

private lemma toEuclideanLin_coord {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    (A.toEuclideanLin x).ofLp r = (A *ᵥ x.ofLp) r := rfl

private lemma norm_sq_sum_smul_orthonormalBasis {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (w : Fin d → ℝ) :
    ‖∑ j : Fin d, w j • b j‖ ^ 2 = ∑ j : Fin d, w j ^ 2 := by
  have horth : ∀ k₁ k₂ : Fin d, ⟪b k₁, b k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, horth, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sq]

/-- For any symmetric real matrix $D \in \mathbb{R}^{d \times d}$ in positive dimension $d \ge 1$,
there exists a unit vector $e \in \mathbb{S}^{d-1}$ attaining $|\langle e, D e \rangle| =
\|D\|_2$. -/
theorem exists_mem_sphere_abs_inner_eq_spectralNorm {d : ℕ} (hd : 1 ≤ d)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsHermitian) :
    ∃ e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      |⟪e, D.toEuclideanLin e⟫_ℝ| = Matrix.spectralNorm D := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin d ↦ |hD.eigenvalues j|) hne
  let e : EuclideanSpace ℝ (Fin d) := hD.eigenvectorBasis j₀
  have he_norm : ‖e‖ = 1 := hD.eigenvectorBasis.orthonormal.1 j₀
  have he_mem : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp [he_norm]
  have hDe : D.toEuclideanLin e = (hD.eigenvalues j₀) • e :=
    hD.toEuclideanLin_eigenvectorBasis j₀
  have hinner_e : ⟪e, D.toEuclideanLin e⟫_ℝ = hD.eigenvalues j₀ := by
    rw [hDe, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
  refine ⟨e, he_mem, le_antisymm ?_ ?_⟩
  · calc |⟪e, D.toEuclideanLin e⟫_ℝ|
        ≤ ‖e‖ * ‖D.toEuclideanLin e‖ := abs_real_inner_le_norm e _
      _ ≤ ‖e‖ * (Matrix.spectralNorm D * ‖e‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm D e) (norm_nonneg e)
      _ = Matrix.spectralNorm D := by rw [he_norm, one_mul, mul_one]
  · rw [hinner_e]
    refine (Matrix.spectralNorm_le_iff (abs_nonneg _)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hx_sum : x = ∑ j : Fin d, ⟪hD.eigenvectorBasis j, x⟫_ℝ • hD.eigenvectorBasis j :=
      (hD.eigenvectorBasis.sum_repr' x).symm
    have hDx : D.toEuclideanLin x = ∑ j : Fin d,
        (⟪hD.eigenvectorBasis j, x⟫_ℝ * hD.eigenvalues j) • hD.eigenvectorBasis j := by
      conv_lhs => rw [hx_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.map_smul, hD.toEuclideanLin_eigenvectorBasis j, smul_smul]; rfl
    have hnorm_Dx : ‖D.toEuclideanLin x‖ ^ 2 =
        ∑ j : Fin d, (⟪hD.eigenvectorBasis j, x⟫_ℝ * hD.eigenvalues j) ^ 2 := by
      rw [hDx, norm_sq_sum_smul_orthonormalBasis]
    have hnorm_x : ‖x‖ ^ 2 = ∑ j : Fin d, ⟪hD.eigenvectorBasis j, x⟫_ℝ ^ 2 := by
      conv_lhs => rw [hx_sum]
      exact norm_sq_sum_smul_orthonormalBasis _ _
    rw [hnorm_Dx, mul_pow, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle_j : (hD.eigenvalues j) ^ 2 ≤ |hD.eigenvalues j₀| ^ 2 := by
      rw [← sq_abs (hD.eigenvalues j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hj₀ j (Finset.mem_univ j)) 2
    calc (⟪hD.eigenvectorBasis j, x⟫_ℝ * hD.eigenvalues j) ^ 2
        = (hD.eigenvalues j) ^ 2 * ⟪hD.eigenvectorBasis j, x⟫_ℝ ^ 2 := by ring
      _ ≤ |hD.eigenvalues j₀| ^ 2 * ⟪hD.eigenvectorBasis j, x⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_right hle_j (sq_nonneg _)

/-- **Single sphere-net spectral-norm discretization for symmetric matrices**: if
$D \in \mathbb{R}^{d \times d}$ is symmetric (`D.IsHermitian`), $N \subseteq \overline{B}(0, 1)$
is an $\eta$-cover of the unit sphere $\mathbb{S}^{d-1}$ with $\eta < 1/2$, and
$|\langle u, D u \rangle| \le M$ on $N$ ($M \ge 0$), then $\|D\|_2 \le M / (1 - 2 \eta)$. -/
theorem spectralNorm_le_of_isHermitian_isCover_sphere {d : ℕ}
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsHermitian)
    {η : ℝ≥0} (hη : η < (1 / 2 : ℝ≥0))
    {N : Finset (EuclideanSpace ℝ (Fin d))} {M : ℝ} (hM0 : 0 ≤ M)
    (hN : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 1)
    (hcover : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      (N : Set (EuclideanSpace ℝ (Fin d))))
    (hM : ∀ u ∈ N, |⟪u, D.toEuclideanLin u⟫_ℝ| ≤ M) :
    Matrix.spectralNorm D ≤ M / (1 - 2 * (η : ℝ)) := by
  have h12 : 0 < 1 - 2 * (η : ℝ) := by
    have hη' : (η : ℝ) < 1 / 2 := mod_cast hη
    linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim D 0, Matrix.spectralNorm_zero]
    exact div_nonneg hM0 h12.le
  · obtain ⟨e, he_mem, he_eq⟩ := exists_mem_sphere_abs_inner_eq_spectralNorm hd hD
    have he_norm : ‖e‖ = 1 := by simpa using he_mem
    obtain ⟨u, hu_set, heu⟩ := hcover.exists_norm_sub_le he_mem
    have hu_mem : u ∈ N := Finset.mem_coe.mp hu_set
    have hu_norm : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp (hN hu_set)
    have hsum : ⟪e, D.toEuclideanLin e⟫_ℝ = ⟪u, D.toEuclideanLin u⟫_ℝ +
        (⟪e - u, D.toEuclideanLin e⟫_ℝ + ⟪u, D.toEuclideanLin (e - u)⟫_ℝ) := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    have hterm1 : |⟪e - u, D.toEuclideanLin e⟫_ℝ| ≤ (η : ℝ) * Matrix.spectralNorm D := calc
      |⟪e - u, D.toEuclideanLin e⟫_ℝ|
          ≤ ‖e - u‖ * ‖D.toEuclideanLin e‖ := abs_real_inner_le_norm _ _
      _ ≤ (η : ℝ) * (Matrix.spectralNorm D * ‖e‖) :=
          mul_le_mul heu (Matrix.norm_toEuclideanLin_le_spectralNorm D e)
            (norm_nonneg _) (NNReal.coe_nonneg η)
      _ = (η : ℝ) * Matrix.spectralNorm D := by rw [he_norm, mul_one]
    have hterm2 : |⟪u, D.toEuclideanLin (e - u)⟫_ℝ| ≤ (η : ℝ) * Matrix.spectralNorm D := calc
      |⟪u, D.toEuclideanLin (e - u)⟫_ℝ|
          ≤ ‖u‖ * ‖D.toEuclideanLin (e - u)‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (Matrix.spectralNorm D * ‖e - u‖) :=
          mul_le_mul hu_norm (Matrix.norm_toEuclideanLin_le_spectralNorm D (e - u))
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (Matrix.spectralNorm D * (η : ℝ)) := by
          gcongr; exact Matrix.spectralNorm_nonneg D
      _ = (η : ℝ) * Matrix.spectralNorm D := by ring
    have habs1 := abs_add_le (⟪u, D.toEuclideanLin u⟫_ℝ)
      (⟪e - u, D.toEuclideanLin e⟫_ℝ + ⟪u, D.toEuclideanLin (e - u)⟫_ℝ)
    have habs2 := abs_add_le (⟪e - u, D.toEuclideanLin e⟫_ℝ) (⟪u, D.toEuclideanLin (e - u)⟫_ℝ)
    have hbound : Matrix.spectralNorm D ≤ M + 2 * (η : ℝ) * Matrix.spectralNorm D := calc
      Matrix.spectralNorm D = |⟪e, D.toEuclideanLin e⟫_ℝ| := he_eq.symm
      _ ≤ |⟪u, D.toEuclideanLin u⟫_ℝ| +
            (|⟪e - u, D.toEuclideanLin e⟫_ℝ| + |⟪u, D.toEuclideanLin (e - u)⟫_ℝ|) := by
          rw [hsum]; linarith
      _ ≤ M + 2 * (η : ℝ) * Matrix.spectralNorm D := by linarith [hM u hu_mem]
    exact (le_div_iff₀ h12).mpr (by linarith)

private lemma toEuclideanLin_vecMulVec_self {d : ℕ} (m x : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec m.ofLp m.ofLp).toEuclideanLin x = ⟪m, x⟫_ℝ • m := by
  ext r
  rw [toEuclideanLin_coord]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- The spectral norm of a symmetric rank-one outer product $m m^\top$ equals $\|m\|_2^2$. -/
@[simp] theorem spectralNorm_vecMulVec_self {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) :
    Matrix.spectralNorm (Matrix.vecMulVec m.ofLp m.ofLp) = ‖m‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.spectralNorm_le_iff (sq_nonneg ‖m‖)).mpr fun x ↦ ?_
    rw [toEuclideanLin_vecMulVec_self, norm_smul, Real.norm_eq_abs]
    calc |⟪m, x⟫_ℝ| * ‖m‖
        ≤ (‖m‖ * ‖x‖) * ‖m‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm m x) (norm_nonneg m)
      _ = ‖m‖ ^ 2 * ‖x‖ := by ring
  · by_cases hm : m = 0
    · subst hm; simp
    · have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (Matrix.vecMulVec m.ofLp m.ofLp) m
      rw [toEuclideanLin_vecMulVec_self, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (sq_nonneg ‖m‖)] at hle
      exact le_of_mul_le_mul_right hle hm_pos

end SymmetricSphereNet

/-! ### 3. Empirical Second-Moment Matrices and Uncentered Spectral Concentration -/

section UncenteredSecondMoment

/-- Quadratic-form identity for `secondMomentMatrix` under coordinatewise square-integrability:
$\langle u, \Sigma u \rangle = \int \langle u, Z(\omega) \rangle^2\,d\mu(\omega)$. -/
theorem inner_secondMomentMatrix_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ r : Fin d, MemLp (fun ω ↦ Z ω r) 2 μ) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (secondMomentMatrix μ Z).toEuclideanLin u⟫_ℝ = ∫ ω, ⟪u, Z ω⟫_ℝ ^ 2 ∂μ := by
  have hint_prod : ∀ r s : Fin d,
      Integrable (fun ω ↦ (u r * u s) * (Z ω r * Z ω s)) μ := fun r s ↦
    ((hZ r).integrable_mul (hZ s)).const_mul (u r * u s)
  have hpt : ∀ ω, ⟪u, Z ω⟫_ℝ ^ 2 =
      ∑ r : Fin d, ∑ s : Fin d, (u r * u s) * (Z ω r * Z ω s) := fun ω ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun s _ ↦ hint_prod r s, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, toEuclideanLin_coord, Matrix.mulVec, dotProduct,
    integral_finsetSum Finset.univ fun s _ ↦ hint_prod r s, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [secondMomentMatrix_apply, integral_const_mul]; ring

/-- Quadratic-form identity for `secondMomentMatrix` of a $c$-sub-Gaussian random vector. -/
theorem IsSubgaussianVec.inner_secondMomentMatrix_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin d)} {c : ℝ≥0} {μ : Measure Ω}
    (hZ : IsSubgaussianVec Z c μ) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (secondMomentMatrix μ Z).toEuclideanLin u⟫_ℝ = ∫ ω, ⟪u, Z ω⟫_ℝ ^ 2 ∂μ :=
  PaperLib.ProbabilityTheory.inner_secondMomentMatrix_eq_integral_sq
    (fun r ↦ (hZ.hasSubgaussianMGF_coord_euclideanSpace r).memLp 2) u

/-- Uncentered empirical second-moment matrix
$\widehat{\Sigma}_n = n^{-1} \sum_{i=1}^n z_i z_i^\top$ of a finite sample
$z_1, \dots, z_n \in \mathbb{R}^d$. -/
def empiricalSecondMoment {d n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (z i).ofLp (z i).ofLp

/-- Definitional expansion of `empiricalSecondMoment`. -/
theorem empiricalSecondMoment_def {d n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    empiricalSecondMoment z =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (z i).ofLp (z i).ofLp := by rfl

/-- Entrywise evaluation of `empiricalSecondMoment`. -/
@[simp, grind =] theorem empiricalSecondMoment_apply {d n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin d)) (r s : Fin d) :
    empiricalSecondMoment z r s = (n : ℝ)⁻¹ * ∑ i : Fin n, z i r * z i s := by
  simp [empiricalSecondMoment, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Every empirical second-moment matrix is symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_empiricalSecondMoment {d n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    (empiricalSecondMoment z).IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, star_trivial, empiricalSecondMoment_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Quadratic-form identity for `empiricalSecondMoment`:
$\langle u, \widehat{\Sigma}_n u \rangle = n^{-1} \sum_{i=1}^n \langle u, z_i \rangle^2$. -/
theorem inner_empiricalSecondMoment {d n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (empiricalSecondMoment z).toEuclideanLin u⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u, z i⟫_ℝ ^ 2 := by
  rw [empiricalSecondMoment, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_vecMulVec_self, real_inner_smul_right, real_inner_comm (z i) u, sq]

private lemma aemeasurable_spectralNorm_of_entries {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ r s : Fin d, AEMeasurable (fun ω ↦ M ω r s) P) :
    AEMeasurable (fun ω ↦ Matrix.spectralNorm (M ω)) P := by
  have hM_pi : AEMeasurable M P :=
    aemeasurable_pi_iff.mpr fun r ↦ aemeasurable_pi_iff.mpr fun s ↦ hM r s
  let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap A.toEuclideanLin
      map_add' := fun A B ↦ by ext x; simp [map_add]
      map_smul' := fun c A ↦ by ext x; simp [map_smul] }
  have hcont : Continuous (Matrix.spectralNorm : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
    rw [funext Matrix.spectralNorm_def]
    exact continuous_norm.comp L.continuous_of_finiteDimensional
  exact hcont.measurable.comp_aemeasurable hM_pi

private lemma pow_mul_exp_neg_log_add {k : ℝ} (hk : 0 < k) (d : ℕ) (t : ℝ) :
    k ^ d * Real.exp (-((d : ℝ) * Real.log k + t)) = Real.exp (-t) := by
  have hpow : k ^ d = Real.exp ((d : ℝ) * Real.log k) := by
    rw [← Real.exp_log (pow_pos hk d), Real.log_pow]
  rw [hpow, ← Real.exp_add]
  congr 1; ring

/-- **Sub-Gaussian sample second-moment spectral concentration (tail bound)**: for $n \ge 1$,
$c > 0$, $t > 0$, and mutually independent $c$-sub-Gaussian random vectors
$Z_1, \dots, Z_n : \Omega \to \mathbb{R}^d$ sharing population second-moment matrix $S$,
\[
  \mathbb{P}\!\left(\|\widehat{\Sigma}_n - S\|_2 >
    192 c \left(\sqrt{\frac{d \log 9 + t}{n}} + \frac{d \log 9 + t}{n}\right)\right)
  \le 2 \exp(-t).
\] -/
theorem subgaussian_secondMoment_spectralNorm_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n)
    {c : ℝ≥0} (hc : 0 < c) {t : ℝ} (ht : 0 < t)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hindep : iIndepFun Z P) (hsubG : ∀ i, IsSubgaussianVec (Z i) c P)
    (hcov : ∀ i, secondMomentMatrix P (Z i) = S) :
    P.real {ω | 192 * (c : ℝ) *
        (Real.sqrt (((d : ℝ) * Real.log 9 + t) / n) + ((d : ℝ) * Real.log 9 + t) / n) <
        Matrix.spectralNorm (empiricalSecondMoment (fun i ↦ Z i ω) - S)} ≤
      2 * Real.exp (-t) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set x : ℝ := (d : ℝ) * Real.log 9 + t
  have hx : 0 < x := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))) ht
  set K : ℝ := 8 * c
  have hK : 0 < K := by positivity
  set M : ℝ := 12 * K * (Real.sqrt (x / n) + x / n)
  have hM0 : 0 ≤ M := by positivity
  -- Step 1: Discretize the symmetric error matrix on a (1/4)-net of the unit sphere.
  obtain ⟨N, hN_sphere, hcover, hcard⟩ :=
    exists_finset_isCover_sphere_euclideanSpace d (η := (1 / 4 : ℝ≥0)) (by norm_num)
  have hcard9 : (N.card : ℝ) ≤ 9 ^ d := by
    rwa [show (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) = 9 by norm_num] at hcard
  have hN_ball : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 1 :=
    hN_sphere.trans Metric.sphere_subset_closedBall
  let D : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ empiricalSecondMoment (fun i ↦ Z i ω) - S
  have hS_herm : S.IsHermitian := by
    rw [← hcov ⟨0, hn⟩]; exact isHermitian_secondMomentMatrix _ _
  have hD_herm : ∀ ω, (D ω).IsHermitian := fun ω ↦
    (isHermitian_empiricalSecondMoment (fun i ↦ Z i ω)).sub hS_herm
  have hsub_event : {ω | 192 * (c : ℝ) * (Real.sqrt (x / n) + x / n) <
      Matrix.spectralNorm (D ω)} ⊆
      ⋃ u ∈ N, {ω | M < |⟪u, (D ω).toEuclideanLin u⟫_ℝ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    have hspec := spectralNorm_le_of_isHermitian_isCover_sphere (hD_herm ω)
      (by norm_num : (1 / 4 : ℝ≥0) < 1 / 2) hM0 hN_ball hcover hnot
    have h2M : M / (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ)) =
        192 * (c : ℝ) * (Real.sqrt (x / n) + x / n) := by
      dsimp only [M, K]; push_cast; ring
    linarith
  -- Step 2: Bound each fixed net point u ∈ N by sub-exponential ψ₁ Bernstein concentration.
  have hu_tail : ∀ u ∈ N,
      P.real {ω | M < |⟪u, (D ω).toEuclideanLin u⟫_ℝ|} ≤ 2 * Real.exp (-x) := by
    intro u hu
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp (hN_ball (Finset.mem_coe.mpr hu))
    let q : ℝ := ⟪u, S.toEuclideanLin u⟫_ℝ
    let Y : Fin n → Ω → ℝ := fun i ω ↦ ⟪u, Z i ω⟫_ℝ ^ 2 - q
    have hY_indep : iIndepFun Y P := hindep.comp
      (fun _ z ↦ ⟪u, z⟫_ℝ ^ 2 - q)
      (fun _ ↦ (((continuous_const.inner continuous_id).pow 2).sub continuous_const).measurable)
    have hY_subG : ∀ i, HasSubgaussianMGF (fun ω ↦ ⟪u, Z i ω⟫_ℝ) c P :=
      fun i ↦ (hsubG i).hasSubgaussianMGF_inner_of_norm_le_one hu1
    have hY_int_eq : ∀ i, ∫ ω, ⟪u, Z i ω⟫_ℝ ^ 2 ∂P = q := fun i ↦ by
      rw [← IsSubgaussianVec.inner_secondMomentMatrix_eq_integral_sq (hsubG i) u, hcov i]
    have hY_meas : ∀ i, AEStronglyMeasurable (Y i) P := fun i ↦
      (((hY_subG i).aemeasurable.aestronglyMeasurable.pow 2).sub aestronglyMeasurable_const)
    have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
      dsimp only [Y]; rw [← hY_int_eq i]
      exact HasSubgaussianMGF.integral_sq_sub_integral (hY_subG i)
    have hY_norm : ∀ i,
        MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (Y i) P ≤ ENNReal.ofReal K := fun i ↦ by
      dsimp only [Y, K]; rw [← hY_int_eq i]
      exact HasSubgaussianMGF.eLuxemburgNorm_sq_sub_integral_le (hY_subG i)
    have hquad_eq : ∀ ω, ⟪u, (D ω).toEuclideanLin u⟫_ℝ = (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω := by
      intro ω
      rw [show D ω = empiricalSecondMoment (fun i ↦ Z i ω) - S from rfl, map_sub,
        LinearMap.sub_apply, inner_sub_right, inner_empiricalSecondMoment]
      simp only [Y, q, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn'.ne']
    simp_rw [hquad_eq]
    exact bernstein_orliczPsi1_tail hn hK hx hY_indep hY_meas hY_mean hY_norm
  -- Step 3: Union bound over the sphere net and cancel 9^d against exp(-d log 9).
  calc P.real {ω | 192 * (c : ℝ) * (Real.sqrt (x / n) + x / n) < Matrix.spectralNorm (D ω)}
      ≤ P.real (⋃ u ∈ N, {ω | M < |⟪u, (D ω).toEuclideanLin u⟫_ℝ|}) :=
        measureReal_mono hsub_event (measure_ne_top P _)
    _ ≤ ∑ u ∈ N, P.real {ω | M < |⟪u, (D ω).toEuclideanLin u⟫_ℝ|} :=
        measureReal_biUnion_finset_le N _
    _ ≤ ∑ _u ∈ N, 2 * Real.exp (-x) := Finset.sum_le_sum hu_tail
    _ = N.card * (2 * Real.exp (-x)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 ^ d * (2 * Real.exp (-x)) := mul_le_mul_of_nonneg_right hcard9 (by positivity)
    _ = 2 * Real.exp (-t) := by
        rw [mul_left_comm, pow_mul_exp_neg_log_add (by norm_num : (0 : ℝ) < 9) d t]

/-- High-probability event form of `subgaussian_secondMoment_spectralNorm_tail`: with probability
at least $1 - 2 \exp(-t)$, $\|\widehat{\Sigma}_n - S\|_2 \le 192 c (\sqrt{(d \log 9 + t)/n} +
(d \log 9 + t)/n)$. -/
theorem subgaussian_secondMoment_spectralNorm_prob_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n)
    {c : ℝ≥0} (hc : 0 < c) {t : ℝ} (ht : 0 < t)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hindep : iIndepFun Z P) (hsubG : ∀ i, IsSubgaussianVec (Z i) c P)
    (hcov : ∀ i, secondMomentMatrix P (Z i) = S) :
    1 - 2 * Real.exp (-t) ≤ P.real {ω |
      Matrix.spectralNorm (empiricalSecondMoment (fun i ↦ Z i ω) - S) ≤
        192 * (c : ℝ) *
          (Real.sqrt (((d : ℝ) * Real.log 9 + t) / n) + ((d : ℝ) * Real.log 9 + t) / n)} := by
  let τ : ℝ := 192 * (c : ℝ) *
    (Real.sqrt (((d : ℝ) * Real.log 9 + t) / n) + ((d : ℝ) * Real.log 9 + t) / n)
  let D : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ empiricalSecondMoment (fun i ↦ Z i ω) - S
  have hD_meas : AEMeasurable (fun ω ↦ Matrix.spectralNorm (D ω)) P :=
    aemeasurable_spectralNorm_of_entries fun r s ↦ by
      simp only [D, Matrix.sub_apply, empiricalSecondMoment_apply]
      refine ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (((hsubG i).hasSubgaussianMGF_coord_euclideanSpace r).aemeasurable.mul
          ((hsubG i).hasSubgaussianMGF_coord_euclideanSpace s).aemeasurable)).const_mul _).sub
        aemeasurable_const
  have hnm : NullMeasurableSet {ω | τ < Matrix.spectralNorm (D ω)} P :=
    hD_meas.nullMeasurable measurableSet_Ioi
  rw [show {ω | Matrix.spectralNorm (D ω) ≤ τ} = {ω | τ < Matrix.spectralNorm (D ω)}ᶜ by
    ext ω; simp [not_lt], probReal_compl_eq_one_sub₀ hnm]
  linarith [subgaussian_secondMoment_spectralNorm_tail hn hc ht hindep hsubG hcov]

end UncenteredSecondMoment

/-! ### 4. Sample Mean Norm Concentration and Centered Sample Covariance Concentration -/

section CenteredCovariance

private lemma ofLp_finset_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ i ∈ s, f i).ofLp k = ∑ i ∈ s, (f i).ofLp k := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

/-- The sample mean $n^{-1} \sum_{i=1}^n Z_i$ of mutually independent $c$-sub-Gaussian random
vectors ($n \ge 1$) is $(c / n)$-sub-Gaussian. -/
theorem isSubgaussianVec_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hn : 1 ≤ n) {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {c : ℝ≥0}
    (hindep : iIndepFun Z P) (hsubG : ∀ i, IsSubgaussianVec (Z i) c P) :
    IsSubgaussianVec (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω) (c / n) P := by
  have hsum : IsSubgaussianVec (fun ω ↦ ∑ i : Fin n, Z i ω) (∑ _i : Fin n, c) P :=
    IsSubgaussianVec.sum_of_iIndepFun hindep fun i _ ↦ hsubG i
  have hsmul := hsum.const_smul (n : ℝ)⁻¹
  have hproxy : ‖(n : ℝ)⁻¹‖₊ ^ 2 * (∑ _i : Fin n, c) = c / n := by
    ext
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_pow, coe_nnNorm, norm_inv, Real.norm_natCast, NNReal.coe_div, NNReal.coe_natCast]
    have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    field_simp [hn_r]
  rwa [hproxy] at hsmul

/-- **Sub-Gaussian sample mean Euclidean norm concentration (closed tail)**: for $n \ge 1$,
$c > 0$, $t \ge 0$, and mutually independent $c$-sub-Gaussian vectors $Z_1, \dots, Z_n$ in
$\mathbb{R}^d$,
\[
  P^{\mathrm{real}}\!\left\{\left\|\frac{1}{n}\sum_{i=1}^n Z_i\right\|_2 \ge
    2 \sqrt{\frac{2 c (d \log 5 + t)}{n}}\right\} \le \exp(-t).
\] -/
theorem subgaussian_sampleMean_norm_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hn : 1 ≤ n) {c : ℝ≥0} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun Z P) (hsubG : ∀ i, IsSubgaussianVec (Z i) c P) :
    P.real {ω | 2 * Real.sqrt (2 * c * ((d : ℝ) * Real.log 5 + t) / n) ≤
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω‖} ≤ Real.exp (-t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : (0 : ℝ) < c := mod_cast hc
  have hcn_pos : 0 < c / (n : ℝ≥0) := div_pos hc (Nat.cast_pos.mpr hn)
  have hmean := isSubgaussianVec_sampleMean hn hindep hsubG
  set τ : ℝ := 2 * Real.sqrt (2 * c * ((d : ℝ) * Real.log 5 + t) / n)
  have hrad : 0 ≤ 2 * (c : ℝ) * ((d : ℝ) * Real.log 5 + t) / n :=
    div_nonneg (mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))) ht)) hn_pos.le
  calc P.real {ω | τ ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω‖}
      ≤ 5 ^ d * Real.exp (-τ ^ 2 / (8 * ((c / n : ℝ≥0) : ℝ))) :=
        hmean.measure_norm_ge_le_five_pow_mul_exp hcn_pos (by positivity)
    _ = 5 ^ d * Real.exp (-((d : ℝ) * Real.log 5 + t)) := by
        congr 2
        dsimp only [τ]
        rw [mul_pow, Real.sq_sqrt hrad, NNReal.coe_div, NNReal.coe_natCast]
        field_simp [hc_pos.ne', hn_pos.ne']; ring
    _ = Real.exp (-t) := pow_mul_exp_neg_log_add (by norm_num : (0 : ℝ) < 5) d t

/-- Strict-inequality corollary of `subgaussian_sampleMean_norm_ge_le`. -/
theorem subgaussian_sampleMean_norm_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hn : 1 ≤ n) {c : ℝ≥0} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun Z P) (hsubG : ∀ i, IsSubgaussianVec (Z i) c P) :
    P.real {ω | 2 * Real.sqrt (2 * c * ((d : ℝ) * Real.log 5 + t) / n) <
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω‖} ≤ Real.exp (-t) := by
  have hfin : IsFiniteMeasure P := ((hsubG ⟨0, hn⟩) 0).isFiniteMeasure
  have hsub : {ω | 2 * Real.sqrt (2 * c * ((d : ℝ) * Real.log 5 + t) / n) <
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω‖} ⊆
      {ω | 2 * Real.sqrt (2 * c * ((d : ℝ) * Real.log 5 + t) / n) ≤
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω‖} := fun _ (hω : _ < _) ↦ hω.le
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (subgaussian_sampleMean_norm_ge_le hn hc ht hindep hsubG)

/-- Mean-centered empirical covariance matrix
$\widetilde{\Sigma}_n = n^{-1} \sum_{i=1}^n (X_i - \bar{X}_n)(X_i - \bar{X}_n)^\top$ of a finite
sample $X_1, \dots, X_n \in \mathbb{R}^d$, where $\bar{X}_n = n^{-1} \sum_{j=1}^n X_j$. -/
def centeredEmpiricalCov {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    Matrix.vecMulVec (X i - (n : ℝ)⁻¹ • ∑ j : Fin n, X j).ofLp
      (X i - (n : ℝ)⁻¹ • ∑ j : Fin n, X j).ofLp

/-- Definitional expansion of `centeredEmpiricalCov`. -/
theorem centeredEmpiricalCov_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    centeredEmpiricalCov X =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        Matrix.vecMulVec (X i - (n : ℝ)⁻¹ • ∑ j : Fin n, X j).ofLp
          (X i - (n : ℝ)⁻¹ • ∑ j : Fin n, X j).ofLp := by rfl

/-- Entrywise evaluation of `centeredEmpiricalCov`. -/
@[simp, grind =] theorem centeredEmpiricalCov_apply {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (r s : Fin d) :
    centeredEmpiricalCov X r s =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (X i r - (n : ℝ)⁻¹ * ∑ j : Fin n, X j r) *
          (X i s - (n : ℝ)⁻¹ * ∑ j : Fin n, X j s) := by
  simp [centeredEmpiricalCov, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Every centered empirical covariance matrix is symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_centeredEmpiricalCov {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (centeredEmpiricalCov X).IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, star_trivial, centeredEmpiricalCov_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Mean-shift invariance and rank-one decomposition of centered empirical covariance**: for any
$n \ge 1$ and any reference vector $\mu \in \mathbb{R}^d$, setting $Z_i := X_i - \mu$ and
$\bar{Z}_n := n^{-1} \sum_{i=1}^n Z_i$, one has
$\widetilde{\Sigma}_n(X) = \widehat{\Sigma}_n(Z) - \bar{Z}_n \bar{Z}_n^\top$. -/
theorem centeredEmpiricalCov_eq_sub_mean {d n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) :
    centeredEmpiricalCov X =
      empiricalSecondMoment (fun i ↦ X i - μ) -
        Matrix.vecMulVec ((n : ℝ)⁻¹ • ∑ i : Fin n, (X i - μ)).ofLp
          ((n : ℝ)⁻¹ • ∑ i : Fin n, (X i - μ)).ofLp := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  ext r s
  let z : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ X i - μ
  let m : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, z i
  have hdiff : ∀ i : Fin n, ∀ k : Fin d,
      X i k - (n : ℝ)⁻¹ * ∑ j : Fin n, X j k = z i k - m k := fun i k ↦ by
    simp only [z, m, PiLp.sub_apply, PiLp.smul_apply, ofLp_finset_sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]; ring
  simp only [centeredEmpiricalCov_apply, Matrix.sub_apply, empiricalSecondMoment_apply,
    Matrix.vecMulVec_apply]
  change (n : ℝ)⁻¹ * ∑ i : Fin n,
      (X i r - (n : ℝ)⁻¹ * ∑ j : Fin n, X j r) * (X i s - (n : ℝ)⁻¹ * ∑ j : Fin n, X j s) =
    (n : ℝ)⁻¹ * ∑ i : Fin n, z i r * z i s - m r * m s
  simp_rw [hdiff]
  have hm_coord : ∀ k : Fin d, (n : ℝ)⁻¹ * ∑ i : Fin n, z i k = m k := fun k ↦ by
    simp [m, PiLp.smul_apply, ofLp_finset_sum_apply]
  have hexpand : ∑ i : Fin n, (z i r - m r) * (z i s - m s) =
      (∑ i : Fin n, z i r * z i s) - (∑ i : Fin n, z i r) * m s -
        m r * (∑ i : Fin n, z i s) + (n : ℝ) * (m r * m s) := by
    have hpt : ∀ i : Fin n, (z i r - m r) * (z i s - m s) =
        z i r * z i s - z i r * m s - m r * z i s + m r * m s := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexpand]
  have hzr : ∑ i : Fin n, z i r = (n : ℝ) * m r := by
    have := hm_coord r; field_simp [hn0] at this; linarith
  have hzs : ∑ i : Fin n, z i s = (n : ℝ) * m s := by
    have := hm_coord s; field_simp [hn0] at this; linarith
  rw [hzr, hzs]; field_simp [hn0]; ring

private lemma log_nine_le_three : Real.log 9 ≤ 3 := by
  have h1 : (7 / 4 : ℝ) ≤ Real.exp (3 / 4) := by linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
  have h2 : (9 : ℝ) ≤ (7 / 4 : ℝ) ^ 4 := by norm_num
  have h3 : (7 / 4 : ℝ) ^ 4 ≤ Real.exp 3 :=
    (pow_le_pow_left₀ (by norm_num) h1 4).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  exact (Real.log_le_log (by norm_num) (h2.trans h3)).trans_eq (Real.log_exp 3)

/-- **Centered sample covariance spectral concentration (tail bound)**: let $X_1, \dots, X_n :
\Omega \to \mathbb{R}^d$ ($n \ge 1$) be mutually independent random vectors such that for a
vector $\mu \in \mathbb{R}^d$, matrix $S \in \mathbb{R}^{d \times d}$, and $c > 0$, each
centered observation $X_i - \mu$ is $c$-sub-Gaussian with population second-moment matrix $S$.
Then for every $t > 0$,
\[
  \mathbb{P}\!\left(\|\widetilde{\Sigma}_n(X) - S\|_2 >
    600 c \left(\sqrt{\frac{d + t}{n}} + \frac{d + t}{n}\right)\right)
  \le 3 \exp(-t).
\] -/
theorem subgaussian_centeredEmpiricalCov_spectralNorm_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n)
    {c : ℝ≥0} (hc : 0 < c) {t : ℝ} (ht : 0 < t)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ}
    (hindep : iIndepFun X P)
    (hsubG : ∀ i, IsSubgaussianVec (fun ω ↦ X i ω - μ) c P)
    (hcov : ∀ i, secondMomentMatrix P (fun ω ↦ X i ω - μ) = S) :
    P.real {ω | 600 * (c : ℝ) * (Real.sqrt (((d : ℝ) + t) / n) + ((d : ℝ) + t) / n) <
        Matrix.spectralNorm (centeredEmpiricalCov (fun i ↦ X i ω) - S)} ≤
      3 * Real.exp (-t) := by
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ X i ω - μ
  have hZ_indep : iIndepFun Z P := hindep.comp (fun _ x ↦ x - μ)
    fun _ ↦ measurable_id.sub measurable_const
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_nn : (0 : ℝ) ≤ c := c.coe_nonneg
  -- Step 1: Bound the rescaled deviation radii r9 and r5 by 3 * r.
  set r : ℝ := ((d : ℝ) + t) / n
  have hr_pos : 0 < r := div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) ht) hn_pos
  set r9 : ℝ := ((d : ℝ) * Real.log 9 + t) / n
  set r5 : ℝ := ((d : ℝ) * Real.log 5 + t) / n
  have hlog9 : Real.log 9 ≤ 3 := log_nine_le_three
  have hlog5 : Real.log 5 ≤ 3 := (Real.log_le_log (by norm_num) (by norm_num)).trans hlog9
  have hr9_le : r9 ≤ 3 * r := by
    dsimp only [r9, r]
    rw [show 3 * (((d : ℝ) + t) / n) = (3 * ((d : ℝ) + t)) / n by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) hn_pos.le
  have hr5_le : r5 ≤ 3 * r := by
    dsimp only [r5, r]
    rw [show 3 * (((d : ℝ) + t) / n) = (3 * ((d : ℝ) + t)) / n by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) hn_pos.le
  have hsqrt_r9 : Real.sqrt r9 ≤ 2 * Real.sqrt r := calc
    Real.sqrt r9 ≤ Real.sqrt (4 * r) := Real.sqrt_le_sqrt (by linarith)
    _ = 2 * Real.sqrt r := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two]
  -- Step 2: Reduce the centered deviation event to the union of the second-moment and mean tails.
  set τ₁ : ℝ := 192 * (c : ℝ) * (Real.sqrt r9 + r9)
  set τ₂ : ℝ := 2 * Real.sqrt (2 * c * ((d : ℝ) * Real.log 5 + t) / n)
  let E₁ : Set Ω := {ω | τ₁ < Matrix.spectralNorm (empiricalSecondMoment (fun i ↦ Z i ω) - S)}
  let E₂ : Set Ω := {ω | τ₂ < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω‖}
  have hsub : {ω | 600 * (c : ℝ) * (Real.sqrt r + r) <
      Matrix.spectralNorm (centeredEmpiricalCov (fun i ↦ X i ω) - S)} ⊆ E₁ ∪ E₂ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, E₁, E₂, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    rcases hnot with ⟨h1, h2⟩
    let m : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω
    have hdecomp : centeredEmpiricalCov (fun i ↦ X i ω) - S =
        (empiricalSecondMoment (fun i ↦ Z i ω) - S) - Matrix.vecMulVec m.ofLp m.ofLp := by
      rw [centeredEmpiricalCov_eq_sub_mean hn (fun i ↦ X i ω) μ]; abel
    have hspec_le : Matrix.spectralNorm (centeredEmpiricalCov (fun i ↦ X i ω) - S) ≤
        Matrix.spectralNorm (empiricalSecondMoment (fun i ↦ Z i ω) - S) + ‖m‖ ^ 2 := by
      rw [hdecomp]
      exact (Matrix.spectralNorm_sub_le _ _).trans_eq (by rw [spectralNorm_vecMulVec_self])
    have hm_sq : ‖m‖ ^ 2 ≤ 24 * (c : ℝ) * r := by
      have hrad5 : 0 ≤ 2 * (c : ℝ) * ((d : ℝ) * Real.log 5 + t) / n :=
        div_nonneg (mul_nonneg (by positivity)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))) ht.le))
          hn_pos.le
      have hsq2 : ‖m‖ ^ 2 ≤ τ₂ ^ 2 := pow_le_pow_left₀ (norm_nonneg m) h2 2
      have hτ2 : τ₂ ^ 2 = 8 * (c : ℝ) * r5 := by
        dsimp only [τ₂, r5]; rw [mul_pow, Real.sq_sqrt hrad5]; ring
      nlinarith
    have h1_bound : τ₁ ≤ (c : ℝ) * (384 * Real.sqrt r + 576 * r) := by
      dsimp only [τ₁]; nlinarith
    have htot : Matrix.spectralNorm (centeredEmpiricalCov (fun i ↦ X i ω) - S) ≤
        600 * (c : ℝ) * (Real.sqrt r + r) := by
      nlinarith [Real.sqrt_nonneg r]
    linarith
  -- Step 3: Apply the union bound and combine the uncentered covariance and sample-mean tails.
  calc P.real {ω | 600 * (c : ℝ) * (Real.sqrt r + r) <
          Matrix.spectralNorm (centeredEmpiricalCov (fun i ↦ X i ω) - S)}
      ≤ P.real (E₁ ∪ E₂) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real E₁ + P.real E₂ := measureReal_union_le E₁ E₂
    _ ≤ 2 * Real.exp (-t) + Real.exp (-t) :=
        add_le_add (subgaussian_secondMoment_spectralNorm_tail hn hc ht hZ_indep hsubG hcov)
          (subgaussian_sampleMean_norm_gt_le hn hc ht.le hZ_indep hsubG)
    _ = 3 * Real.exp (-t) := by ring

/-- High-probability event form of `subgaussian_centeredEmpiricalCov_spectralNorm_tail`: with
probability at least $1 - 3 \exp(-t)$, $\|\widetilde{\Sigma}_n(X) - S\|_2 \le
600 c (\sqrt{(d + t)/n} + (d + t)/n)$. -/
theorem subgaussian_centeredEmpiricalCov_spectralNorm_prob_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n)
    {c : ℝ≥0} (hc : 0 < c) {t : ℝ} (ht : 0 < t)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ}
    (hindep : iIndepFun X P)
    (hsubG : ∀ i, IsSubgaussianVec (fun ω ↦ X i ω - μ) c P)
    (hcov : ∀ i, secondMomentMatrix P (fun ω ↦ X i ω - μ) = S) :
    1 - 3 * Real.exp (-t) ≤ P.real {ω |
      Matrix.spectralNorm (centeredEmpiricalCov (fun i ↦ X i ω) - S) ≤
        600 * (c : ℝ) * (Real.sqrt (((d : ℝ) + t) / n) + ((d : ℝ) + t) / n)} := by
  let τ : ℝ := 600 * (c : ℝ) * (Real.sqrt (((d : ℝ) + t) / n) + ((d : ℝ) + t) / n)
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ X i ω - μ
  let C : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ centeredEmpiricalCov (fun i ↦ X i ω) - S
  have hX_coord : ∀ i : Fin n, ∀ r : Fin d, AEMeasurable (fun ω ↦ X i ω r) P := fun i r ↦ by
    have hZ_coord := ((hsubG i).hasSubgaussianMGF_coord_euclideanSpace r).aemeasurable
    simpa [Z] using hZ_coord.add_const (μ r)
  have hC_meas : AEMeasurable (fun ω ↦ Matrix.spectralNorm (C ω)) P :=
    aemeasurable_spectralNorm_of_entries fun r s ↦ by
      simp only [C, Matrix.sub_apply, centeredEmpiricalCov_apply]
      have hbar : ∀ k : Fin d, AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, X j ω k) P :=
        fun k ↦ (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hX_coord j k).const_mul _
      exact ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        ((hX_coord i r).sub (hbar r)).mul ((hX_coord i s).sub (hbar s))).const_mul _).sub
        aemeasurable_const
  have hnm : NullMeasurableSet {ω | τ < Matrix.spectralNorm (C ω)} P :=
    hC_meas.nullMeasurable measurableSet_Ioi
  rw [show {ω | Matrix.spectralNorm (C ω) ≤ τ} = {ω | τ < Matrix.spectralNorm (C ω)}ᶜ by
    ext ω; simp [not_lt], probReal_compl_eq_one_sub₀ hnm]
  linarith [subgaussian_centeredEmpiricalCov_spectralNorm_tail hn hc ht hindep hsubG hcov]

end CenteredCovariance

/-! ### 5. Constructive Rademacher Witnesses and Mean-Shift Separation -/

section RademacherWitnesses

private lemma integral_comp_eval_pi {α : Type*} [MeasurableSpace α]
    {Q : Measure α} [IsProbabilityMeasure Q] {n : ℕ} (i : Fin n)
    {g : α → ℝ} (hg : Measurable g) :
    ∫ ω, g (ω i) ∂(Measure.pi fun _ : Fin n ↦ Q) = ∫ b, g b ∂Q := by
  have h := MeasureTheory.integral_map (μ := Measure.pi fun _ : Fin n ↦ Q)
    (measurable_pi_apply i).aemeasurable (f := g) hg.aestronglyMeasurable
  rw [(measurePreserving_eval (fun _ : Fin n ↦ Q) i).map_eq] at h
  exact h.symm

/-- The population second-moment matrix of the canonical Rademacher sign vector
`rademacherEuclideanVec (Fin d)` under `rademacherProductMeasure (Fin d)` equals the $d \times d$
identity matrix $I_d$. -/
@[simp] theorem secondMomentMatrix_rademacherEuclideanVec (d : ℕ) :
    secondMomentMatrix (rademacherProductMeasure (Fin d)) (rademacherEuclideanVec (Fin d)) = 1 := by
  let P := rademacherProductMeasure (Fin d)
  have hprob : IsProbabilityMeasure P := instIsProbabilityMeasureRademacherProductMeasure (Fin d)
  have hsubG := isSubgaussianVec_rademacherEuclideanVec (Fin d)
  ext r s
  rw [secondMomentMatrix_apply, Matrix.one_apply]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte]
    have h1 : ∀ ω : Fin d → Bool,
        rademacherEuclideanVec (Fin d) ω r * rademacherEuclideanVec (Fin d) ω r = 1 := fun ω ↦ by
      rw [rademacherEuclideanVec_apply]; cases ω r <;> norm_num
    simp_rw [h1]
    simp [P]
  · simp only [hrs, ↓reduceIte]
    let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hφ : Measurable φ := Measurable.of_discrete
    have hindep_all : iIndepFun (fun (j : Fin d) (ω : Fin d → Bool) ↦ φ (ω j)) P := by
      rw [show P = rademacherProductMeasure (Fin d) from rfl, rademacherProductMeasure_def]
      exact iIndepFun_pi fun _ ↦ hφ.aemeasurable
    have hindep_rs := hindep_all.indepFun hrs
    have hint_mul := hindep_rs.integral_fun_mul_eq_mul_integral
      (hφ.comp (measurable_pi_apply r)).aestronglyMeasurable
      (hφ.comp (measurable_pi_apply s)).aestronglyMeasurable
    have hmean_r : ∫ ω, φ (ω r) ∂P = 0 :=
      (hsubG.hasSubgaussianMGF_coord_euclideanSpace r).integral_eq_zero
    simpa [φ, rademacherEuclideanVec_apply, hmean_r] using hint_mul

/-- Joint non-vacuity and mean-shift separation witness on the multi-sample coin space
`Fin n → Fin 2 → Bool` ($n \ge 1$): shifted Rademacher observations
$X_i(\omega) = \xi_i(\omega) + e_0$ satisfy all hypotheses of
`subgaussian_centeredEmpiricalCov_spectralNorm_tail` with $\mu = e_0$, $S = I_2 \ne 0$, and
$c = 1$, while the unshifted vectors $X_i$ fail `IsSubgaussianVec` for every variance proxy
$c' \ge 0$ and have shifted second moment $I_2 + e_0 e_0^\top \ne I_2$. -/
theorem exists_nontrivial_subgaussian_covariance_sample {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin n → Ω → EuclideanSpace ℝ (Fin 2)) (μ : EuclideanSpace ℝ (Fin 2))
      (S : Matrix (Fin 2) (Fin 2) ℝ),
      S = 1 ∧ S ≠ 0 ∧ μ ≠ 0 ∧
      iIndepFun X P ∧
      (∀ i, IsSubgaussianVec (fun ω ↦ X i ω - μ) 1 P) ∧
      (∀ i, secondMomentMatrix P (fun ω ↦ X i ω - μ) = S) ∧
      (∀ c' : ℝ≥0, ¬ IsSubgaussianVec (X ⟨0, hn⟩) c' P) ∧
      secondMomentMatrix P (X ⟨0, hn⟩) ≠ S := by
  let Q : Measure (Fin 2 → Bool) := rademacherProductMeasure (Fin 2)
  have hQ_prob : IsProbabilityMeasure Q := instIsProbabilityMeasureRademacherProductMeasure (Fin 2)
  let P : Measure (Fin n → Fin 2 → Bool) := Measure.pi fun _ : Fin n ↦ Q
  let μ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun r ↦ if r = 0 then 1 else 0
  let Z : Fin n → (Fin n → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun i ω ↦ rademacherEuclideanVec (Fin 2) (ω i)
  let X : Fin n → (Fin n → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ Z i ω + μ₀
  have hZ_meas : Measurable (rademacherEuclideanVec (Fin 2)) := Measurable.of_discrete
  have hX_indep : iIndepFun X P :=
    iIndepFun_pi fun _ ↦ (hZ_meas.add measurable_const).aemeasurable
  have hZ_subG : ∀ i : Fin n, IsSubgaussianVec (Z i) 1 P := by
    intro i u
    have hbase := isSubgaussianVec_rademacherEuclideanVec (Fin 2) u
    refine ⟨fun t ↦ Integrable.of_finite, fun t ↦ ?_⟩
    have heq : mgf (fun ω ↦ ⟪u, Z i ω⟫_ℝ) P t =
        mgf (fun b ↦ ⟪u, rademacherEuclideanVec (Fin 2) b⟫_ℝ) Q t := by
      simp only [mgf]
      exact integral_comp_eval_pi i (g := fun b ↦
        Real.exp (t * ⟪u, rademacherEuclideanVec (Fin 2) b⟫_ℝ)) Measurable.of_discrete
    rw [heq]; exact hbase.mgf_le t
  have hZ_cov : ∀ i : Fin n, secondMomentMatrix P (Z i) = 1 := by
    intro i; ext r s
    rw [secondMomentMatrix_apply, ← secondMomentMatrix_rademacherEuclideanVec 2,
      secondMomentMatrix_apply]
    let g : (Fin 2 → Bool) → ℝ := fun b ↦
      rademacherEuclideanVec (Fin 2) b r * rademacherEuclideanVec (Fin 2) b s
    exact integral_comp_eval_pi i (g := g) Measurable.of_discrete
  have h1_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h; simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  have hμ_ne : μ₀ ≠ 0 := by
    intro h; simpa [μ₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  let i₀ : Fin n := ⟨0, hn⟩
  have hX_not_subG : ∀ c' : ℝ≥0, ¬ IsSubgaussianVec (X i₀) c' P := by
    intro c' hc'
    have hc0 := (hc'.hasSubgaussianMGF_coord_euclideanSpace 0).integral_eq_zero
    have hintZ0 : Integrable (fun ω ↦ Z i₀ ω 0) P :=
      ((hZ_subG i₀).hasSubgaussianMGF_coord_euclideanSpace 0).integrable
    have hmeanZ0 : ∫ ω, Z i₀ ω 0 ∂P = 0 :=
      ((hZ_subG i₀).hasSubgaussianMGF_coord_euclideanSpace 0).integral_eq_zero
    have hval : ∫ ω, X i₀ ω 0 ∂P = 1 := by
      have hpt : (fun ω ↦ X i₀ ω 0) = fun ω ↦ Z i₀ ω 0 + 1 := by ext ω; simp [X, μ₀]
      rw [hpt, integral_add hintZ0 (integrable_const 1), hmeanZ0, integral_const, probReal_univ,
        one_smul, zero_add]
    linarith
  have hX_cov_ne : secondMomentMatrix P (X i₀) ≠ 1 := by
    intro hcov0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hcov0
    simp only [secondMomentMatrix_apply, Matrix.one_apply, ↓reduceIte] at h00
    have hpt : ∀ ω, X i₀ ω 0 * X i₀ ω 0 = (Z i₀ ω 0 * Z i₀ ω 0 + 2 * Z i₀ ω 0) + 1 := fun ω ↦ by
      change (Z i₀ ω 0 + 1) * (Z i₀ ω 0 + 1) = _; ring
    simp_rw [hpt] at h00
    have hintZ2 : Integrable (fun ω ↦ Z i₀ ω 0 * Z i₀ ω 0) P := by
      have := HasSubgaussianMGF.integrable_sq
        ((hZ_subG i₀).hasSubgaussianMGF_coord_euclideanSpace 0)
      simpa only [sq] using this
    have hintZ1 : Integrable (fun ω ↦ 2 * Z i₀ ω 0) P :=
      (((hZ_subG i₀).hasSubgaussianMGF_coord_euclideanSpace 0).integrable).const_mul 2
    have hZ2_val : ∫ ω, Z i₀ ω 0 * Z i₀ ω 0 ∂P = 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hZ_cov i₀)
      simpa [secondMomentMatrix_apply] using this
    have hZ1_val : ∫ ω, 2 * Z i₀ ω 0 ∂P = 0 := by
      rw [integral_const_mul,
        ((hZ_subG i₀).hasSubgaussianMGF_coord_euclideanSpace 0).integral_eq_zero, mul_zero]
    have hadd1 := integral_add (hintZ2.add hintZ1) (integrable_const (1 : ℝ))
    have hadd2 := integral_add hintZ2 hintZ1
    simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at hadd1 hadd2
    linarith
  refine ⟨Fin n → Fin 2 → Bool, inferInstance, P, inferInstance, X, μ₀, 1, rfl, h1_ne, hμ_ne,
    hX_indep, ?_, ?_, hX_not_subG, hX_cov_ne⟩
  · intro i; simpa [X] using hZ_subG i
  · intro i; simpa [X] using hZ_cov i

end RademacherWitnesses

end PaperLib.ProbabilityTheory
