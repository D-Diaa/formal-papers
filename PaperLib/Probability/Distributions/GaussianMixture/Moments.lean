/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

/-!
# Finite Gaussian Mixture Moments, Mahalanobis Gating Ellipsoids, and Association Weights

Probabilistic data-association foundations for finite multivariate Gaussian mixtures, Mahalanobis
validation gates, and normalized Gaussian observation-association weights on `EuclideanSpace ℝ ι`:

1. **Finite Gaussian mixtures and Bar-Shalom spread-of-the-means covariance**:
   `finiteGaussianMixture`, `gaussianMixtureMean`, and `gaussianMixtureCov`, probability-measure and
   Lebesgue-density representations, convex-hull containment of the mixture mean, the Bar-Shalom
   covariance theorem `TauCeti.covMatrix (finiteGaussianMixture w z R) = gaussianMixtureCov w z R`,
   parallel-axis raw-second-moment decomposition, Loewner dominance, strict positive definiteness,
   and Kullback–Leibler moment-projection optimality.
2. **Mahalanobis gating ellipsoids**: `mahalanobisEllipsoid x₀ S γ = {z | mahalanobisSq x₀ S z ≤ γ}`
   with row-vector quadratic-form characterization, central symmetry, closedness, convexity and
   closure under `gaussianMixtureMean` (`S.PosSemidef`), whitened closed-ball affine image,
   operator-norm radius bound `‖z - x₀‖ ≤ √(γ * ‖S‖)`, compactness, $d$-dimensional Lebesgue volume,
   and planar area `π * γ * √S.det` on `EuclideanSpace ℝ (Fin 2)`.
3. **Normalized Gaussian association weights and SNR asymptotics**: `gaussianAssocWeights`,
   translation invariance, strict positivity and `IsProbDist` simplex membership, shared-covariance
   cancellation, pairwise log-ratio, strict Mahalanobis and isotropic antitonicity, low-SNR
   uniformization (`r → ∞`), and high-SNR nearest-neighbor collapse (`r → 0⁺`).
4. **Concrete `Fin 2` witnesses**: private positive and negative witnesses for mixture covariance
   positive definiteness, anisotropic Mahalanobis gating and planar area, and association weight
   ordering.

## Main declarations
* `PaperLib.ProbabilityTheory.finiteGaussianMixture`,
  `PaperLib.ProbabilityTheory.gaussianMixtureMean`,
  `PaperLib.ProbabilityTheory.gaussianMixtureCov`,
  `PaperLib.ProbabilityTheory.covMatrix_finiteGaussianMixture`,
  `PaperLib.ProbabilityTheory.posDef_gaussianMixtureCov`,
  `PaperLib.ProbabilityTheory.klDiv_finiteGaussianMixture_eq_add`.
* `PaperLib.ProbabilityTheory.mahalanobisEllipsoid`,
  `PaperLib.ProbabilityTheory.convex_mahalanobisEllipsoid`,
  `PaperLib.ProbabilityTheory.norm_sub_le_sqrt_mul_of_mem_mahalanobisEllipsoid`,
  `PaperLib.ProbabilityTheory.volume_mahalanobisEllipsoid`,
  `PaperLib.ProbabilityTheory.toReal_volume_mahalanobisEllipsoid_fin_two`.
* `PaperLib.ProbabilityTheory.gaussianAssocWeights`,
  `PaperLib.ProbabilityTheory.isProbDist_gaussianAssocWeights`,
  `PaperLib.ProbabilityTheory.gaussianAssocWeights_const_cov`,
  `PaperLib.ProbabilityTheory.tendsto_gaussianAssocWeights_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_gaussianMixtureMean_gaussianAssocWeights_nhdsGT_zero`.

## References
* Andrew C. Harvey (1990), *Forecasting, Structural Time Series Models and the Kalman Filter*,
  Cambridge University Press, DOI: `10.1017/cbo9781107049994`.
* M. Sanjeev Arulampalam, Simon R. Maskell, Neil Gordon, and Tim C. Clapp (2002),
  "A tutorial on particle filters for online nonlinear/non-Gaussian Bayesian tracking",
  *IEEE Transactions on Signal Processing* 50(2), 174–188, DOI: `10.1109/78.978374`.
* Andreas S. Stordal, Hans Arnfinn Karlsen, Geir Nævdal, Hans Julius Skaug, and Brice Vallès
  (2010), "Bridging the ensemble Kalman filter and particle filters: the adaptive Gaussian
  mixture filter", *Computational Geosciences* 15(2), 293–305, DOI: `10.1007/s10596-010-9207-1`.
* Ba-Ngu Vo, Ba-Tuong Vo, and Dinh Phung (2014), "Labeled Random Finite Sets and the Bayes
  Multi-Target Tracking Filter", *IEEE Transactions on Signal Processing* 62(24), 6554–6567,
  DOI: `10.1109/tsp.2014.2364014`.
-/

public section

noncomputable section

open Convexity Filter MeasureTheory Metric _root_.ProbabilityTheory Real Set TauCeti
open TauCeti.Probability WithLp
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
open scoped RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite Multivariate Gaussian Mixtures, Spread-of-the-Means Covariance, and KL Projection
-/

section MixtureMeanAndCovAlgebra

variable {κ ι : Type*} [Fintype κ]

/-- Weighted mean vector $\bar{z} = \sum_{i \in \kappa} w_i z_i$ on `EuclideanSpace ℝ ι`. -/
def gaussianMixtureMean (w : κ → ℝ) (z : κ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ i : κ, w i • z i

theorem gaussianMixtureMean_def (w : κ → ℝ) (z : κ → EuclideanSpace ℝ ι) :
    gaussianMixtureMean w z = ∑ i : κ, w i • z i := by rfl

@[simp, grind =] theorem gaussianMixtureMean_apply (w : κ → ℝ) (z : κ → EuclideanSpace ℝ ι)
    (j : ι) : gaussianMixtureMean w z j = ∑ i : κ, w i * z i j := by simp [gaussianMixtureMean_def]

/-- For probability weights `hw : IsProbDist w`, `gaussianMixtureMean w z` belongs to the convex
hull of `Set.range z`. -/
theorem gaussianMixtureMean_mem_convexHull {w : κ → ℝ} (hw : IsProbDist w)
    (z : κ → EuclideanSpace ℝ ι) : gaussianMixtureMean w z ∈ convexHull ℝ (Set.range z) := by
  have hcm : Finset.univ.centerMass w z ∈ convexHull ℝ (Set.range z) :=
    Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ hw.nonneg i)
      (by rw [hw.sum_eq_one]; exact zero_lt_one) (fun i _ ↦ Set.mem_range_self i)
  have heq : Finset.univ.centerMass w z = gaussianMixtureMean w z := by
    simp [Finset.centerMass, hw.sum_eq_one, gaussianMixtureMean_def]
  rwa [heq] at hcm

/-- Translation covariance of `gaussianMixtureMean` when `∑ i, w i = 1`. -/
theorem gaussianMixtureMean_add_const {w : κ → ℝ} (hw : ∑ i : κ, w i = 1)
    (z : κ → EuclideanSpace ℝ ι) (a : EuclideanSpace ℝ ι) :
    gaussianMixtureMean w (fun i ↦ z i + a) = gaussianMixtureMean w z + a := by
  simp only [gaussianMixtureMean_def, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw,
    one_smul]

/-- **Bar-Shalom mixture covariance matrix**
$\sum_{i \in \kappa} w_i (R_i + (z_i - \bar{z})(z_i - \bar{z})^\top)$. -/
def gaussianMixtureCov (w : κ → ℝ) (z : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  ∑ i : κ, w i • (R i + Matrix.vecMulVec (z i - gaussianMixtureMean w z).ofLp
    (z i - gaussianMixtureMean w z).ofLp)

theorem gaussianMixtureCov_def (w : κ → ℝ) (z : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    gaussianMixtureCov w z R = ∑ i : κ, w i • (R i +
      Matrix.vecMulVec (z i - gaussianMixtureMean w z).ofLp
        (z i - gaussianMixtureMean w z).ofLp) := by rfl

@[simp, grind =] theorem gaussianMixtureCov_apply (w : κ → ℝ) (z : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) (j k : ι) :
    gaussianMixtureCov w z R j k = ∑ i : κ, w i * (R i j k +
      (z i j - ∑ l : κ, w l * z l j) * (z i k - ∑ l : κ, w l * z l k)) := by
  simp [gaussianMixtureCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_add]

/-- **Parallel-axis / raw-second-moment identity** for the spread-of-the-means matrix when
`hw : IsProbDist w`. -/
theorem sum_smul_vecMulVec_sub_gaussianMixtureMean {w : κ → ℝ} (hw : IsProbDist w)
    (z : κ → EuclideanSpace ℝ ι) :
    (∑ i : κ, w i • Matrix.vecMulVec (z i - gaussianMixtureMean w z).ofLp
        (z i - gaussianMixtureMean w z).ofLp) =
      (∑ i : κ, w i • Matrix.vecMulVec (z i).ofLp (z i).ofLp) -
        Matrix.vecMulVec (gaussianMixtureMean w z).ofLp (gaussianMixtureMean w z).ofLp := by
  ext j k
  set m := gaussianMixtureMean w z
  have hm_j : ∑ i : κ, w i * z i j = m j := (gaussianMixtureMean_apply w z j).symm
  have hm_k : ∑ i : κ, w i * z i k = m k := (gaussianMixtureMean_apply w z k).symm
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    WithLp.ofLp_sub, Pi.sub_apply, smul_eq_mul]
  have hexpand : ∀ i : κ, w i * ((z i j - m j) * (z i k - m k)) =
      w i * (z i j * z i k) - m k * (w i * z i j) - m j * (w i * z i k) +
        w i * (m j * m k) := fun _ ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hm_j, hm_k, hw.sum_eq_one]
  ring

/-- Raw-second-moment decomposition of `gaussianMixtureCov` for probability weights `hw`. -/
theorem gaussianMixtureCov_eq_sum_sub {w : κ → ℝ} (hw : IsProbDist w)
    (z : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    gaussianMixtureCov w z R =
      (∑ i : κ, w i • (R i + Matrix.vecMulVec (z i).ofLp (z i).ofLp)) -
        Matrix.vecMulVec (gaussianMixtureMean w z).ofLp (gaussianMixtureMean w z).ofLp := by
  simp only [gaussianMixtureCov_def, smul_add, Finset.sum_add_distrib,
    sum_smul_vecMulVec_sub_gaussianMixtureMean hw, add_sub_assoc]

/-- Symmetry of `gaussianMixtureCov w z R` whenever every component matrix `R i` is symmetric. -/
theorem isSymm_gaussianMixtureCov (w : κ → ℝ) (z : κ → EuclideanSpace ℝ ι)
    {R : κ → Matrix ι ι ℝ} (hR : ∀ i, (R i).IsSymm) : (gaussianMixtureCov w z R).IsSymm := by
  rw [gaussianMixtureCov_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_smul, Matrix.transpose_add, (hR i).eq, Matrix.transpose_vecMulVec]

private lemma posSemidef_vecMulVec_self (u : ι → ℝ) : (Matrix.vecMulVec u u).PosSemidef where
  left := by rw [Matrix.isHermitian_iff_isSymm]; exact Matrix.transpose_vecMulVec u u
  right x := by
    have heq : x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.vecMulVec u u i j * xj) =
        (∑ i ∈ x.support, x i * u i) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; exact sq_nonneg _

omit [Fintype κ] in
private lemma posSemidef_sum {α : Type*} (s : Finset α) {M : α → Matrix ι ι ℝ}
    (hM : ∀ a ∈ s, (M a).PosSemidef) : (∑ a ∈ s, M a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hM b (Finset.mem_insert_of_mem hb))

/-- **Loewner dominance of the mixture covariance**: for nonnegative weights `w`,
`gaussianMixtureCov w z R - ∑ i, w i • R i` is positive semidefinite. -/
theorem posSemidef_gaussianMixtureCov_sub_sum {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (z : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    (gaussianMixtureCov w z R - ∑ i : κ, w i • R i).PosSemidef := by
  have hsub : gaussianMixtureCov w z R - ∑ i : κ, w i • R i = ∑ i : κ, w i •
      Matrix.vecMulVec (z i - gaussianMixtureMean w z).ofLp
        (z i - gaussianMixtureMean w z).ofLp := by
    simp only [gaussianMixtureCov_def, smul_add, Finset.sum_add_distrib, add_sub_cancel_left]
  rw [hsub]; exact posSemidef_sum Finset.univ fun i _ ↦ (posSemidef_vecMulVec_self _).smul (hw i)

/-- **Positive semidefiniteness of `gaussianMixtureCov`** for `∀ i, 0 ≤ w i` and
`∀ i, (R i).PosSemidef`. -/
theorem posSemidef_gaussianMixtureCov {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (z : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ} (hR : ∀ i, (R i).PosSemidef) :
    (gaussianMixtureCov w z R).PosSemidef := by
  rw [gaussianMixtureCov_def]
  exact posSemidef_sum Finset.univ fun i _ ↦
    ((hR i).add (posSemidef_vecMulVec_self _)).smul (hw i)

/-- **Strict positive definiteness of `gaussianMixtureCov`** when `∃ i, 0 < w i ∧ (R i).PosDef`. -/
theorem posDef_gaussianMixtureCov {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (z : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hpos : ∃ i, 0 < w i ∧ (R i).PosDef) :
    (gaussianMixtureCov w z R).PosDef := by
  classical
  rcases hpos with ⟨i₀, hwi₀, hRi₀⟩
  rw [gaussianMixtureCov_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hi₀ : (w i₀ • (R i₀ + Matrix.vecMulVec (z i₀ - gaussianMixtureMean w z).ofLp
      (z i₀ - gaussianMixtureMean w z).ofLp)).PosDef := by
    rw [smul_add]
    exact (hRi₀.smul hwi₀).add_posSemidef ((posSemidef_vecMulVec_self _).smul hwi₀.le)
  exact hi₀.add_posSemidef (posSemidef_sum (Finset.univ.erase i₀) fun i _ ↦
    ((hR i).add (posSemidef_vecMulVec_self _)).smul (hw i))

/-- For `hw : IsProbDist w` and `∀ i, (R i).PosDef`, `(gaussianMixtureCov w z R).PosDef`. -/
theorem posDef_gaussianMixtureCov_of_posDef {w : κ → ℝ} (hw : IsProbDist w)
    (z : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ} (hR : ∀ i, (R i).PosDef) :
    (gaussianMixtureCov w z R).PosDef :=
  let ⟨i₀, hi₀⟩ := hw.exists_pos
  posDef_gaussianMixtureCov hw.nonneg z (fun i ↦ (hR i).posSemidef) ⟨i₀, hi₀, hR i₀⟩
end MixtureMeanAndCovAlgebra

section FiniteGaussianMixtureMeasure
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- Finite weighted mixture $\sum_{i \in \kappa} \mathrm{ofReal}(w_i)\,\mathcal{N}(z_i, R_i)$ of
multivariate Gaussian Borel measures on `EuclideanSpace ℝ ι`. -/
def finiteGaussianMixture (w : κ → ℝ) (z : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι) := ∑ i : κ, ENNReal.ofReal (w i) • multivariateGaussian (z i) (R i)

theorem finiteGaussianMixture_def (w : κ → ℝ) (z : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) : finiteGaussianMixture w z R =
      ∑ i : κ, ENNReal.ofReal (w i) • multivariateGaussian (z i) (R i) := by rfl

@[simp, grind =] theorem finiteGaussianMixture_apply (w : κ → ℝ) (z : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) (s : Set (EuclideanSpace ℝ ι)) : finiteGaussianMixture w z R s =
      ∑ i : κ, ENNReal.ofReal (w i) * multivariateGaussian (z i) (R i) s := by
  simp [finiteGaussianMixture_def]

omit [Fintype ι] [DecidableEq ι] in
private lemma exists_stdSimplex_nnreal_of_isProbDist {w : κ → ℝ} (hw : IsProbDist w) :
    ∃ p : StdSimplex ℝ≥0 κ, ∀ i : κ, (p.weights i : ℝ) = w i := by
  have hsum : ∑ i : κ, Real.toNNReal (w i) = 1 := by
    ext; simp only [NNReal.coe_sum, NNReal.coe_one, Real.coe_toNNReal _ (hw.nonneg _)]
    exact hw.sum_eq_one
  obtain ⟨p, hp⟩ := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff
    (x := fun i : κ ↦ Real.toNNReal (w i))).mpr ⟨fun _ ↦ by positivity, hsum⟩
  exact ⟨p, fun i ↦ (congrArg NNReal.toReal (congrFun hp i)).trans
    (Real.coe_toNNReal _ (hw.nonneg i))⟩

private lemma finiteGaussianMixture_eq_of_stdSimplex {w : κ → ℝ} {p : StdSimplex ℝ≥0 κ}
    (hp : ∀ i : κ, (p.weights i : ℝ) = w i) (z : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) :
    finiteGaussianMixture w z R = multivariateGaussianMixtureMeasure p z R := by
  rw [finiteGaussianMixture_def, multivariateGaussianMixtureMeasure_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← hp i, ENNReal.ofReal_coe_nnreal]

/-- When `hw : IsProbDist w`, `finiteGaussianMixture w z R` is a Borel probability measure. -/
theorem isProbabilityMeasure_finiteGaussianMixture {w : κ → ℝ} (hw : IsProbDist w)
    (z : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    IsProbabilityMeasure (finiteGaussianMixture w z R) := by
  obtain ⟨p, hp⟩ := exists_stdSimplex_nnreal_of_isProbDist hw
  rw [finiteGaussianMixture_eq_of_stdSimplex hp]; infer_instance

/-- **Lebesgue density of a nondegenerate finite Gaussian mixture**: when `hw : IsProbDist w` and
`∀ i, (R i).PosDef`, `finiteGaussianMixture w z R` has density
`∑ i, w i * multivariateGaussianPDFReal (z i) (R i) x` with respect to `volume`. -/
theorem finiteGaussianMixture_eq_withDensity {w : κ → ℝ} (hw : IsProbDist w)
    (z : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ} (hR : ∀ i, (R i).PosDef) :
    finiteGaussianMixture w z R = volume.withDensity (fun x ↦
      ENNReal.ofReal (∑ i : κ, w i * multivariateGaussianPDFReal (z i) (R i) x)) := by
  obtain ⟨p, hp⟩ := exists_stdSimplex_nnreal_of_isProbDist hw
  rw [finiteGaussianMixture_eq_of_stdSimplex hp,
    multivariateGaussianMixtureMeasure_eq_withDensity (fun i _ ↦ hR i)]
  congr 1; ext x
  rw [multivariateGaussianMixturePDF_eq_ofReal,
    multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun i _ ↦ hR i)]
  simp_rw [hp]

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
private lemma integrable_sum_measure {α β E : Type*} [MeasurableSpace β] [NormedAddCommGroup E]
    (s : Finset α) {f : β → E} {μ : α → Measure β} (h : ∀ a ∈ s, Integrable f (μ a)) :
    Integrable f (∑ a ∈ s, μ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add_measure
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- The identity map on `EuclideanSpace ℝ ι` satisfies `MemLp id 2` under every
`finiteGaussianMixture w z R`. -/
theorem memLp_two_id_finiteGaussianMixture (w : κ → ℝ) (z : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) : MemLp id 2 (finiteGaussianMixture w z R) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, finiteGaussianMixture_def]
  refine integrable_sum_measure Finset.univ fun i _ ↦ ?_
  have hi : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2)
      (multivariateGaussian (z i) (R i)) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
  exact hi.smul_measure ENNReal.ofReal_ne_top

/-- For `hw : IsProbDist w`, the Bochner mean of `finiteGaussianMixture w z R` is
`gaussianMixtureMean w z`. -/
theorem integral_id_finiteGaussianMixture {w : κ → ℝ} (hw : IsProbDist w)
    (z : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    ∫ x, x ∂finiteGaussianMixture w z R = gaussianMixtureMean w z := by
  obtain ⟨p, hp⟩ := exists_stdSimplex_nnreal_of_isProbDist hw
  rw [finiteGaussianMixture_eq_of_stdSimplex hp, integral_id_multivariateGaussianMixtureMeasure,
    gaussianMixtureMean_def]; simp_rw [hp]

/-- **Bar-Shalom Spread-of-the-Means Covariance Theorem**: for `hw : IsProbDist w` and
`∀ i, (R i).PosSemidef`, `TauCeti.covMatrix (finiteGaussianMixture w z R) =
gaussianMixtureCov w z R`. -/
theorem covMatrix_finiteGaussianMixture {w : κ → ℝ} (hw : IsProbDist w)
    (z : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ} (hR : ∀ i, (R i).PosSemidef) :
    TauCeti.covMatrix (finiteGaussianMixture w z R) = gaussianMixtureCov w z R := by
  obtain ⟨p, hp⟩ := exists_stdSimplex_nnreal_of_isProbDist hw
  rw [finiteGaussianMixture_eq_of_stdSimplex hp,
    covMatrix_multivariateGaussianMixtureMeasure (fun i _ ↦ hR i), gaussianMixtureCov_def,
    gaussianMixtureMean_def]; simp_rw [hp]

/-- **Pythagorean KL identity for finite Gaussian mixtures**: splits
`klDiv (finiteGaussianMixture w z R) (multivariateGaussian m₀ S₀)` through the moment-matched
Gaussian `multivariateGaussian (gaussianMixtureMean w z) (gaussianMixtureCov w z R)`. -/
theorem klDiv_finiteGaussianMixture_eq_add {w : κ → ℝ} (hw : IsProbDist w)
    {z : κ → EuclideanSpace ℝ ι} {R : κ → Matrix ι ι ℝ} (hR : ∀ i, (R i).PosSemidef)
    (hcov : (gaussianMixtureCov w z R).PosDef) (m₀ : EuclideanSpace ℝ ι)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    InformationTheory.klDiv (finiteGaussianMixture w z R) (multivariateGaussian m₀ S₀) =
      InformationTheory.klDiv (finiteGaussianMixture w z R)
          (multivariateGaussian (gaussianMixtureMean w z) (gaussianMixtureCov w z R)) +
        InformationTheory.klDiv
          (multivariateGaussian (gaussianMixtureMean w z) (gaussianMixtureCov w z R))
          (multivariateGaussian m₀ S₀) := by
  have : IsProbabilityMeasure (finiteGaussianMixture w z R) :=
    isProbabilityMeasure_finiteGaussianMixture hw z R
  exact InformationTheory.klDiv_eq_klDiv_multivariateGaussian_add
    (memLp_two_id_finiteGaussianMixture w z R) hcov
    (integral_id_finiteGaussianMixture hw z R) (covMatrix_finiteGaussianMixture hw z hR) m₀ hS₀

/-- **KL moment-projection optimality**: lower bound against any `multivariateGaussian m₀ S₀`
(`S₀.PosDef`). -/
theorem klDiv_multivariateGaussian_gaussianMixture_le {w : κ → ℝ} (hw : IsProbDist w)
    {z : κ → EuclideanSpace ℝ ι} {R : κ → Matrix ι ι ℝ} (hR : ∀ i, (R i).PosSemidef)
    (hcov : (gaussianMixtureCov w z R).PosDef) (m₀ : EuclideanSpace ℝ ι)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    InformationTheory.klDiv
        (multivariateGaussian (gaussianMixtureMean w z) (gaussianMixtureCov w z R))
        (multivariateGaussian m₀ S₀) ≤
      InformationTheory.klDiv (finiteGaussianMixture w z R) (multivariateGaussian m₀ S₀) := by
  rw [klDiv_finiteGaussianMixture_eq_add hw hR hcov m₀ hS₀]; exact le_add_self

/-- **Forward KL minimization over Gaussian approximations** (`S₀.PosDef`). -/
theorem klDiv_finiteGaussianMixture_momentProjection_le {w : κ → ℝ} (hw : IsProbDist w)
    {z : κ → EuclideanSpace ℝ ι} {R : κ → Matrix ι ι ℝ} (hR : ∀ i, (R i).PosSemidef)
    (hcov : (gaussianMixtureCov w z R).PosDef) (m₀ : EuclideanSpace ℝ ι)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    InformationTheory.klDiv (finiteGaussianMixture w z R)
        (multivariateGaussian (gaussianMixtureMean w z) (gaussianMixtureCov w z R)) ≤
      InformationTheory.klDiv (finiteGaussianMixture w z R) (multivariateGaussian m₀ S₀) := by
  rw [klDiv_finiteGaussianMixture_eq_add hw hR hcov m₀ hS₀]; exact le_self_add
end FiniteGaussianMixtureMeasure

/-! ### 2. Mahalanobis Gating Ellipsoids: Geometry, Operator-Norm Radius, and Lebesgue Volume -/

section MahalanobisEllipsoid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Mahalanobis validation gate (ellipsoid)** `{z | mahalanobisSq x₀ S z ≤ γ}`. -/
def mahalanobisEllipsoid (x₀ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (γ : ℝ) :
    Set (EuclideanSpace ℝ ι) := {z | mahalanobisSq x₀ S z ≤ γ}

theorem mahalanobisEllipsoid_def (x₀ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (γ : ℝ) :
    mahalanobisEllipsoid x₀ S γ = {z | mahalanobisSq x₀ S z ≤ γ} := by rfl

@[simp, grind =] theorem mem_mahalanobisEllipsoid_iff {x₀ z : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {γ : ℝ} :
    z ∈ mahalanobisEllipsoid x₀ S γ ↔ mahalanobisSq x₀ S z ≤ γ := Iff.rfl

/-- Row-vector coordinate representation of `mahalanobisSq x₀ S z`. -/
theorem mahalanobisSq_eq_dotProduct_mulVec (x₀ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ ι) :
    mahalanobisSq x₀ S z = dotProduct (z - x₀).ofLp (S⁻¹.mulVec (z - x₀).ofLp) := by
  rw [mahalanobisSq_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, mul_comm]

/-- Coordinate quadratic-form characterization of `mahalanobisEllipsoid x₀ S γ`. -/
theorem mem_mahalanobisEllipsoid_iff_dotProduct {x₀ z : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    {γ : ℝ} : z ∈ mahalanobisEllipsoid x₀ S γ ↔
      dotProduct (z - x₀).ofLp (S⁻¹.mulVec (z - x₀).ofLp) ≤ γ := by
  rw [mem_mahalanobisEllipsoid_iff, mahalanobisSq_eq_dotProduct_mulVec]

/-- The gate center `x₀` belongs to `mahalanobisEllipsoid x₀ S γ` if and only if `0 ≤ γ`. -/
theorem center_mem_mahalanobisEllipsoid_iff (x₀ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (γ : ℝ) : x₀ ∈ mahalanobisEllipsoid x₀ S γ ↔ 0 ≤ γ := by
  simp [mahalanobisEllipsoid_def]

/-- Monotonicity of `mahalanobisEllipsoid x₀ S γ` in the gate threshold `γ`. -/
theorem mahalanobisEllipsoid_mono {x₀ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) : mahalanobisEllipsoid x₀ S γ₁ ⊆ mahalanobisEllipsoid x₀ S γ₂ :=
  fun _ hz ↦ hz.trans hγ

/-- **Central symmetry** of `mahalanobisEllipsoid` with respect to `x₀`. -/
theorem sub_sub_mem_mahalanobisEllipsoid_iff {x₀ z : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {γ : ℝ} :
    x₀ - (z - x₀) ∈ mahalanobisEllipsoid x₀ S γ ↔ z ∈ mahalanobisEllipsoid x₀ S γ := by
  rw [mem_mahalanobisEllipsoid_iff, mem_mahalanobisEllipsoid_iff,
    mahalanobisSq_eq_mahalanobisForm, mahalanobisSq_eq_mahalanobisForm,
    show x₀ - (z - x₀) - x₀ = -(z - x₀) by abel, mahalanobisForm_neg]

/-- Every Mahalanobis gating ellipsoid `mahalanobisEllipsoid x₀ S γ` is closed. -/
theorem isClosed_mahalanobisEllipsoid (x₀ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (γ : ℝ) :
    IsClosed (mahalanobisEllipsoid x₀ S γ) := by
  have hlin : Continuous (fun z : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin (z - x₀)) :=
    S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have hcont : Continuous (fun z : EuclideanSpace ℝ ι ↦ mahalanobisSq x₀ S z) := by
    simp only [mahalanobisSq_def]; exact (continuous_id.sub continuous_const).inner hlin
  exact isClosed_Iic.preimage hcont

/-- Every Mahalanobis gating ellipsoid is Borel measurable. -/
theorem measurableSet_mahalanobisEllipsoid (x₀ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (γ : ℝ) :
    MeasurableSet (mahalanobisEllipsoid x₀ S γ) :=
  (isClosed_mahalanobisEllipsoid x₀ S γ).measurableSet

private lemma inner_toEuclideanLin_eq_norm_sq_cfcSqrt {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u : EuclideanSpace ℝ ι) : ⟪u, A.toEuclideanLin u⟫ = ‖(CFC.sqrt A).toEuclideanLin u‖ ^ 2 := by
  have hpsd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsq : (CFC.sqrt A)ᴴ * (1 : Matrix ι ι ℝ) * CFC.sqrt A = A := by
    rw [Matrix.mul_one, hpsd.isHermitian.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have h1 (y : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin y = y := by simp
  rw [← real_inner_self_eq_norm_sq]
  simpa only [h1, hsq] using
    (Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) (CFC.sqrt A) 1 u).symm

/-- **Convexity of `mahalanobisEllipsoid`** for positive semidefinite `S`. -/
theorem convex_mahalanobisEllipsoid {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (x₀ : EuclideanSpace ℝ ι) (γ : ℝ) : Convex ℝ (mahalanobisEllipsoid x₀ S γ) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_mahalanobisEllipsoid_iff, mahalanobisSq_def,
    inner_toEuclideanLin_eq_norm_sq_cfcSqrt hS.inv] at hz₁ hz₂ ⊢
  have haff : a • z₁ + b • z₂ - x₀ = a • (z₁ - x₀) + b • (z₂ - x₀) := by
    calc a • z₁ + b • z₂ - x₀ = a • z₁ + b • z₂ - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (z₁ - x₀) + b • (z₂ - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  set u₁ := (CFC.sqrt S⁻¹).toEuclideanLin (z₁ - x₀)
  set u₂ := (CFC.sqrt S⁻¹).toEuclideanLin (z₂ - x₀)
  have hnorm_id : ‖a • u₁ + b • u₂‖ ^ 2 =
      a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - a * b * ‖u₁ - u₂‖ ^ 2 := by
    rw [show b = 1 - a by linarith]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u₂ u₁]; ring
  rw [haff, map_add, map_smul, map_smul, hnorm_id]
  calc a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - a * b * ‖u₁ - u₂‖ ^ 2
      ≤ a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 := sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    _ ≤ a * γ + b * γ := add_le_add (mul_le_mul_of_nonneg_left hz₁ ha)
        (mul_le_mul_of_nonneg_left hz₂ hb)
    _ = γ := by rw [← add_mul, hab, one_mul]

/-- **Closure of `mahalanobisEllipsoid` under `gaussianMixtureMean`**. -/
theorem gaussianMixtureMean_mem_mahalanobisEllipsoid {κ : Type*} [Fintype κ]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {w : κ → ℝ} (hw : IsProbDist w)
    {x₀ : EuclideanSpace ℝ ι} {γ : ℝ} {z : κ → EuclideanSpace ℝ ι}
    (hz : ∀ i, z i ∈ mahalanobisEllipsoid x₀ S γ) :
    gaussianMixtureMean w z ∈ mahalanobisEllipsoid x₀ S γ :=
  (convex_mahalanobisEllipsoid hS x₀ γ).convexHull_subset_iff.mpr
    (by rintro _ ⟨i, rfl⟩; exact hz i) (gaussianMixtureMean_mem_convexHull hw z)

/-- For positive-definite `S`, `CFC.sqrt S` has nonzero determinant. -/
theorem det_cfcSqrt_ne_zero {S : Matrix ι ι ℝ} (hS : S.PosDef) : (CFC.sqrt S).det ≠ 0 := by
  rw [show (CFC.sqrt S).det = √S.det by simpa using hS.posSemidef.det_sqrt]
  exact (Real.sqrt_pos.mpr hS.det_pos).ne'

/-- **Whitened closed-ball affine image representation**: for `S.PosDef` and `0 ≤ γ`,
`mahalanobisEllipsoid x₀ S γ` is the image of `closedBall 0 √γ` under `u ↦ x₀ + (CFC.sqrt S) u`. -/
theorem mahalanobisEllipsoid_eq_image_closedBall {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x₀ : EuclideanSpace ℝ ι) {γ : ℝ} (hγ : 0 ≤ γ) :
    mahalanobisEllipsoid x₀ S γ =
      (fun u ↦ x₀ + Matrix.toEuclideanCLE (CFC.sqrt S) (det_cfcSqrt_ne_zero hS) u) ''
        Metric.closedBall (0 : EuclideanSpace ℝ ι) √γ := by
  set A := Matrix.toEuclideanCLE (CFC.sqrt S) (det_cfcSqrt_ne_zero hS)
  ext z
  rw [mem_mahalanobisEllipsoid_iff, mahalanobisSq_eq_mahalanobisForm,
    mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS,
    ← Matrix.toEuclideanCLE_symm_apply (CFC.sqrt S) (det_cfcSqrt_ne_zero hS) (z - x₀)]
  constructor
  · intro hz
    have hnorm : ‖A.symm (z - x₀)‖ ≤ √γ := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hz
    refine ⟨A.symm (z - x₀), by simpa [mem_closedBall_zero_iff] using hnorm, ?_⟩
    dsimp only; rw [A.apply_symm_apply, add_sub_cancel]
  · rintro ⟨u, hu, rfl⟩
    rw [add_sub_cancel_left, A.symm_apply_apply]
    rw [mem_closedBall_zero_iff] at hu
    exact ((sq_le_sq₀ (norm_nonneg u) (Real.sqrt_nonneg γ)).mpr hu).trans_eq (Real.sq_sqrt hγ)

/-- **Euclidean operator-norm radius bound**: for `S.PosDef`, `0 ≤ γ`, and
`z ∈ mahalanobisEllipsoid x₀ S γ`, `‖z - x₀‖ ≤ √(γ * ‖S‖)` (`Matrix.Norms.L2Operator`). -/
theorem norm_sub_le_sqrt_mul_of_mem_mahalanobisEllipsoid {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {x₀ z : EuclideanSpace ℝ ι} {γ : ℝ} (hγ : 0 ≤ γ)
    (hz : z ∈ mahalanobisEllipsoid x₀ S γ) : ‖z - x₀‖ ≤ √(γ * ‖S‖) := by
  rw [mahalanobisEllipsoid_eq_image_closedBall hS x₀ hγ] at hz
  rcases hz with ⟨u, hu, rfl⟩
  rw [mem_closedBall_zero_iff] at hu
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hnorm_sq : ‖CFC.sqrt S‖ ^ 2 = ‖S‖ := by
    calc ‖CFC.sqrt S‖ ^ 2 = ‖CFC.sqrt S‖ * ‖CFC.sqrt S‖ := sq _
      _ = ‖(CFC.sqrt S)ᴴ * CFC.sqrt S‖ := (Matrix.l2_opNorm_conjTranspose_mul_self _).symm
      _ = ‖S‖ := by rw [hpsd.isHermitian.eq, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  have hsqrt_norm : ‖CFC.sqrt S‖ = √‖S‖ := by rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  simp only [add_sub_cancel_left, Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
    _ = √‖S‖ * ‖u‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hsqrt_norm]
    _ ≤ √‖S‖ * √γ := mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)
    _ = √(γ * ‖S‖) := by rw [mul_comm, ← Real.sqrt_mul hγ]

/-- For positive-definite `S`, `mahalanobisEllipsoid x₀ S γ` is compact for every threshold `γ`. -/
theorem isCompact_mahalanobisEllipsoid {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x₀ : EuclideanSpace ℝ ι) (γ : ℝ) : IsCompact (mahalanobisEllipsoid x₀ S γ) := by
  rcases lt_or_ge γ 0 with hγ | hγ
  · have hempty : mahalanobisEllipsoid x₀ S γ = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦
        not_lt_of_ge (mahalanobisSq_nonneg hS.posSemidef x₀ z)
          ((mem_mahalanobisEllipsoid_iff.mp hz).trans_lt hγ)
    rw [hempty]; exact isCompact_empty
  · rw [mahalanobisEllipsoid_eq_image_closedBall hS x₀ hγ]
    exact (isCompact_closedBall _ _).image (by fun_prop)

/-- **Exact $d$-dimensional Lebesgue volume of a Mahalanobis gating ellipsoid** for `S.PosDef` and
`0 ≤ γ`. -/
theorem volume_mahalanobisEllipsoid {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x₀ : EuclideanSpace ℝ ι) {γ : ℝ} (hγ : 0 ≤ γ) :
    volume (mahalanobisEllipsoid x₀ S γ) =
      ENNReal.ofReal √S.det * volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) √γ) := by
  set A := Matrix.toEuclideanCLE (CFC.sqrt S) (det_cfcSqrt_ne_zero hS)
  have hdetA : LinearMap.det (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = √S.det := by
    rw [Matrix.det_toEuclideanCLE]; simpa using hS.posSemidef.det_sqrt
  have hsqrt_pos : 0 < √S.det := Real.sqrt_pos.mpr hS.det_pos
  have hinj : Function.Injective (fun u : EuclideanSpace ℝ ι ↦ x₀ + A u) :=
    (add_right_injective x₀).comp A.injective
  have hpre : (fun u : EuclideanSpace ℝ ι ↦ x₀ + A u) ⁻¹' mahalanobisEllipsoid x₀ S γ =
      Metric.closedBall (0 : EuclideanSpace ℝ ι) √γ := by
    rw [mahalanobisEllipsoid_eq_image_closedBall hS x₀ hγ, Set.preimage_image_eq _ hinj]
  have hmap := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦ μ (mahalanobisEllipsoid x₀ S γ))
    (Measure.map_affine_addHaar_eq_smul (volume : Measure (EuclideanSpace ℝ ι)) A x₀)
  rw [Measure.map_apply (by fun_prop) (measurableSet_mahalanobisEllipsoid x₀ S γ), hpre,
    smul_apply, smul_eq_mul, hdetA, abs_of_pos (inv_pos.mpr hsqrt_pos)] at hmap
  calc volume (mahalanobisEllipsoid x₀ S γ)
      = ENNReal.ofReal √S.det *
          (ENNReal.ofReal (√S.det)⁻¹ * volume (mahalanobisEllipsoid x₀ S γ)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hsqrt_pos.le,
          mul_inv_cancel₀ hsqrt_pos.ne', ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal √S.det * volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) √γ) := by
        rw [← hmap]

/-- Extended-nonnegative planar area of `mahalanobisEllipsoid` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_mahalanobisEllipsoid_fin_two {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {γ : ℝ} (hγ : 0 ≤ γ) :
    volume (mahalanobisEllipsoid x₀ S γ) = ENNReal.ofReal (Real.pi * γ * √S.det) := by
  rw [volume_mahalanobisEllipsoid hS x₀ hγ, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg γ), Real.sq_sqrt hγ,
    ← ENNReal.ofReal_mul hγ, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1; ring

/-- **Planar area formula for a 2D Mahalanobis gating ellipsoid**: on `EuclideanSpace ℝ (Fin 2)`,
for `S.PosDef` and `0 ≤ γ`, `(volume (mahalanobisEllipsoid x₀ S γ)).toReal = Real.pi * γ * √S.det`.
-/
theorem toReal_volume_mahalanobisEllipsoid_fin_two {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) (x₀ : EuclideanSpace ℝ (Fin 2)) {γ : ℝ} (hγ : 0 ≤ γ) :
    (volume (mahalanobisEllipsoid x₀ S γ)).toReal = Real.pi * γ * √S.det := by
  rw [volume_mahalanobisEllipsoid_fin_two hS x₀ hγ,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg Real.pi_pos.le hγ) (Real.sqrt_nonneg _))]

end MahalanobisEllipsoid

/-! ### 3. Normalized Gaussian Association Weights and Low/High-SNR Asymptotic Regimes -/

section GaussianAssocWeights

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- **Innovation-centered shift identity**:
`multivariateGaussianPDFReal x₀ R₀ z₀ = multivariateGaussianPDFReal 0 R₀ (z₀ - x₀)`. -/
theorem multivariateGaussianPDFReal_eq_zero_sub (x₀ : EuclideanSpace ℝ ι) (R₀ : Matrix ι ι ℝ)
    (z₀ : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal x₀ R₀ z₀ = multivariateGaussianPDFReal 0 R₀ (z₀ - x₀) := by
  have h1 := congrFun (multivariateGaussianPDFReal_def x₀ R₀) z₀
  have h2 := congrFun (multivariateGaussianPDFReal_def 0 R₀) (z₀ - x₀)
  simp only [sub_zero] at h2; exact h1.trans h2.symm

/-- Simultaneous translation invariance of `multivariateGaussianPDFReal`. -/
@[simp, grind =] theorem multivariateGaussianPDFReal_translate (x₀ a : EuclideanSpace ℝ ι)
    (R₀ : Matrix ι ι ℝ) (z₀ : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal (x₀ + a) R₀ (z₀ + a) = multivariateGaussianPDFReal x₀ R₀ z₀ := by
  rw [multivariateGaussianPDFReal_eq_zero_sub, multivariateGaussianPDFReal_eq_zero_sub x₀,
    add_sub_add_right_eq_sub]

/-- Expresses `multivariateGaussianPDFReal x₀ R₀ z₀` in terms of `mahalanobisSq x₀ R₀ z₀`. -/
theorem multivariateGaussianPDFReal_eq_mul_exp_mahalanobisSq (x₀ : EuclideanSpace ℝ ι)
    (R₀ : Matrix ι ι ℝ) (z₀ : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal x₀ R₀ z₀ =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * R₀.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-mahalanobisSq x₀ R₀ z₀ / 2) := by
  rw [congrFun (multivariateGaussianPDFReal_def x₀ R₀) z₀, mahalanobisSq_def]

/-- **Normalized Gaussian observation-association weights**
$\beta_i = \mathcal{N}(z_i; x_0, R_i) / \sum_{j \in \kappa} \mathcal{N}(z_j; x_0, R_j)$. -/
def gaussianAssocWeights (x₀ : EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (z : κ → EuclideanSpace ℝ ι) : κ → ℝ :=
  normalizeWeights (fun i ↦ multivariateGaussianPDFReal x₀ (R i) (z i))

theorem gaussianAssocWeights_def (x₀ : EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (z : κ → EuclideanSpace ℝ ι) : gaussianAssocWeights x₀ R z =
      normalizeWeights (fun i ↦ multivariateGaussianPDFReal x₀ (R i) (z i)) := by rfl

@[simp, grind =] theorem gaussianAssocWeights_apply (x₀ : EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) (z : κ → EuclideanSpace ℝ ι) (i : κ) :
    gaussianAssocWeights x₀ R z i = multivariateGaussianPDFReal x₀ (R i) (z i) /
      ∑ j : κ, multivariateGaussianPDFReal x₀ (R j) (z j) := by
  rw [gaussianAssocWeights_def, normalizeWeights_apply]

/-- **Translation invariance** of `gaussianAssocWeights` under simultaneous shift by `a`. -/
@[simp] theorem gaussianAssocWeights_translate (x₀ a : EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (z : κ → EuclideanSpace ℝ ι) :
    gaussianAssocWeights (x₀ + a) R (fun i ↦ z i + a) = gaussianAssocWeights x₀ R z := by
  ext i; simp only [gaussianAssocWeights_apply, multivariateGaussianPDFReal_translate]

/-- Strict positivity of `gaussianAssocWeights x₀ R z i` when `∀ j, (R j).PosDef`. -/
theorem gaussianAssocWeights_pos (x₀ : EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ j, (R j).PosDef) (z : κ → EuclideanSpace ℝ ι) (i : κ) :
    0 < gaussianAssocWeights x₀ R z i := by
  rw [gaussianAssocWeights_def]
  exact normalizeWeights_pos (fun j ↦ multivariateGaussianPDFReal_pos (hR j).det_pos x₀ (z j)) i

/-- On any nonempty `κ`, `gaussianAssocWeights x₀ R z` satisfies `IsProbDist` when
`∀ j, (R j).PosDef`. -/
theorem isProbDist_gaussianAssocWeights [Nonempty κ] (x₀ : EuclideanSpace ℝ ι)
    {R : κ → Matrix ι ι ℝ} (hR : ∀ j, (R j).PosDef) (z : κ → EuclideanSpace ℝ ι) :
    IsProbDist (gaussianAssocWeights x₀ R z) := by
  let ⟨i₀⟩ := ‹Nonempty κ›
  rw [gaussianAssocWeights_def]
  exact isProbDist_normalizeWeights (fun j ↦ multivariateGaussianPDFReal_nonneg x₀ (R j) (z j))
    ⟨i₀, multivariateGaussianPDFReal_pos (hR i₀).det_pos x₀ (z i₀)⟩

/-- **Shared-covariance softmax formula** when all candidates share positive-definite `R₀`. -/
theorem gaussianAssocWeights_const_cov {R₀ : Matrix ι ι ℝ} (hR₀ : R₀.PosDef)
    (x₀ : EuclideanSpace ℝ ι) (z : κ → EuclideanSpace ℝ ι) (i : κ) :
    gaussianAssocWeights x₀ (fun _ ↦ R₀) z i =
      Real.exp (-mahalanobisSq x₀ R₀ (z i) / 2) /
        ∑ j : κ, Real.exp (-mahalanobisSq x₀ R₀ (z j) / 2) := by
  have hc : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * R₀.det ^ (-(1 : ℝ) / 2) := by
    have hdet : 0 < R₀.det := hR₀.det_pos
    positivity
  rw [gaussianAssocWeights_apply]
  simp_rw [multivariateGaussianPDFReal_eq_mul_exp_mahalanobisSq, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

/-- Shared-covariance simplification when `∀ j, R j = R₀` with `R₀.PosDef`. -/
theorem gaussianAssocWeights_of_eq_cov {R : κ → Matrix ι ι ℝ} {R₀ : Matrix ι ι ℝ}
    (hR : ∀ j, R j = R₀) (hR₀ : R₀.PosDef) (x₀ : EuclideanSpace ℝ ι)
    (z : κ → EuclideanSpace ℝ ι) (i : κ) :
    gaussianAssocWeights x₀ R z i = Real.exp (-mahalanobisSq x₀ R₀ (z i) / 2) /
      ∑ j : κ, Real.exp (-mahalanobisSq x₀ R₀ (z j) / 2) := by
  rw [funext hR, gaussianAssocWeights_const_cov hR₀]

/-- **Pairwise log-association-weight ratio** under shared positive-definite covariance `R₀`. -/
theorem log_div_gaussianAssocWeights_const_cov {R₀ : Matrix ι ι ℝ} (hR₀ : R₀.PosDef)
    (x₀ : EuclideanSpace ℝ ι) (z : κ → EuclideanSpace ℝ ι) (i j : κ) :
    Real.log (gaussianAssocWeights x₀ (fun _ ↦ R₀) z i /
        gaussianAssocWeights x₀ (fun _ ↦ R₀) z j) =
      -(mahalanobisSq x₀ R₀ (z i) - mahalanobisSq x₀ R₀ (z j)) / 2 := by
  have hsum : 0 < ∑ k : κ, Real.exp (-mahalanobisSq x₀ R₀ (z k) / 2) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
  rw [gaussianAssocWeights_const_cov hR₀ x₀ z i, gaussianAssocWeights_const_cov hR₀ x₀ z j,
    div_div_div_cancel_right₀ hsum.ne', ← Real.exp_sub, Real.log_exp]; ring

/-- **Strict Mahalanobis antitonicity** of `gaussianAssocWeights` under shared `R₀.PosDef`. -/
theorem gaussianAssocWeights_const_cov_lt_iff {R₀ : Matrix ι ι ℝ} (hR₀ : R₀.PosDef)
    (x₀ : EuclideanSpace ℝ ι) (z : κ → EuclideanSpace ℝ ι) (i j : κ) :
    gaussianAssocWeights x₀ (fun _ ↦ R₀) z j < gaussianAssocWeights x₀ (fun _ ↦ R₀) z i ↔
      mahalanobisSq x₀ R₀ (z i) < mahalanobisSq x₀ R₀ (z j) := by
  have hsum : 0 < ∑ k : κ, Real.exp (-mahalanobisSq x₀ R₀ (z k) / 2) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
  rw [gaussianAssocWeights_const_cov hR₀ x₀ z j, gaussianAssocWeights_const_cov hR₀ x₀ z i,
    div_lt_div_iff_of_pos_right hsum, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- Closed-form isotropic Gaussian association weights for `R₀ = r ^ 2 • 1` (`r ≠ 0`). -/
theorem gaussianAssocWeights_smul_one {r : ℝ} (hr : r ≠ 0) (x₀ : EuclideanSpace ℝ ι)
    (z : κ → EuclideanSpace ℝ ι) (i : κ) :
    gaussianAssocWeights x₀ (fun _ ↦ r ^ 2 • (1 : Matrix ι ι ℝ)) z i =
      Real.exp (-‖z i - x₀‖ ^ 2 / (2 * r ^ 2)) /
        ∑ j : κ, Real.exp (-‖z j - x₀‖ ^ 2 / (2 * r ^ 2)) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hsq : ∀ k : κ, -mahalanobisSq x₀ (r ^ 2 • (1 : Matrix ι ι ℝ)) (z k) / 2 =
      -‖z k - x₀‖ ^ 2 / (2 * r ^ 2) := fun k ↦ by
    rw [mahalanobisSq_smul_left hr2, mahalanobisSq_one]; ring
  rw [gaussianAssocWeights_const_cov (Matrix.PosDef.one.smul hr2)]; simp_rw [hsq]

/-- **Isotropic Euclidean-distance antitonicity** for `R₀ = r ^ 2 • 1` (`r ≠ 0`). -/
theorem gaussianAssocWeights_smul_one_lt_iff {r : ℝ} (hr : r ≠ 0) (x₀ : EuclideanSpace ℝ ι)
    (z : κ → EuclideanSpace ℝ ι) (i j : κ) :
    gaussianAssocWeights x₀ (fun _ ↦ r ^ 2 • (1 : Matrix ι ι ℝ)) z j <
        gaussianAssocWeights x₀ (fun _ ↦ r ^ 2 • (1 : Matrix ι ι ℝ)) z i ↔
      ‖z i - x₀‖ < ‖z j - x₀‖ := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  rw [gaussianAssocWeights_const_cov_lt_iff (Matrix.PosDef.one.smul hr2),
    mahalanobisSq_smul_left hr2, mahalanobisSq_smul_left hr2, mahalanobisSq_one, mahalanobisSq_one,
    mul_lt_mul_iff_right₀ (inv_pos.mpr hr2), sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
private lemma tendsto_sum_finset {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset α) {f : α → β → M} {g : α → M} {l : Filter β}
    (h : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (g a))) :
    Filter.Tendsto (fun b ↦ ∑ a ∈ s, f a b) l (nhds (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))

/-- **Low-SNR uniformization limit (`r → ∞`)**: `gaussianAssocWeights` converges to
`1 / (Fintype.card κ : ℝ)`. -/
theorem tendsto_gaussianAssocWeights_atTop [Nonempty κ] (x₀ : EuclideanSpace ℝ ι)
    (z : κ → EuclideanSpace ℝ ι) (i : κ) :
    Filter.Tendsto (fun r : ℝ ↦ gaussianAssocWeights x₀ (fun _ ↦ r ^ 2 • (1 : Matrix ι ι ℝ)) z i)
      Filter.atTop (nhds (1 / (Fintype.card κ : ℝ))) := by
  have h2r2 : Filter.Tendsto (fun r : ℝ ↦ 2 * r ^ 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop zero_lt_two (Filter.tendsto_pow_atTop (by norm_num))
  have hexp : ∀ k : κ, Filter.Tendsto (fun r : ℝ ↦ Real.exp (-‖z k - x₀‖ ^ 2 / (2 * r ^ 2)))
      Filter.atTop (nhds 1) := fun k ↦ by
    rw [← Real.exp_zero]
    exact (Real.continuous_exp.tendsto 0).comp (tendsto_const_nhds.div_atTop h2r2)
  have hsum : Filter.Tendsto (fun r : ℝ ↦ ∑ j : κ, Real.exp (-‖z j - x₀‖ ^ 2 / (2 * r ^ 2)))
      Filter.atTop (nhds (Fintype.card κ : ℝ)) := by
    have h1 : (∑ _j : κ, (1 : ℝ)) = (Fintype.card κ : ℝ) := by simp
    rw [← h1]; exact tendsto_sum_finset Finset.univ fun j _ ↦ hexp j
  refine ((hexp i).div hsum (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  exact (gaussianAssocWeights_smul_one hr.ne' x₀ z i).symm

/-- **Low-SNR centroid limit (`r → ∞`)**: the association-weighted mixture mean converges to the
arithmetic centroid `(Fintype.card κ : ℝ)⁻¹ • ∑ i, z i`. -/
theorem tendsto_gaussianMixtureMean_gaussianAssocWeights_atTop [Nonempty κ]
    (x₀ : EuclideanSpace ℝ ι) (z : κ → EuclideanSpace ℝ ι) :
    Filter.Tendsto (fun r : ℝ ↦
        gaussianMixtureMean (gaussianAssocWeights x₀ (fun _ ↦ r ^ 2 • (1 : Matrix ι ι ℝ)) z) z)
      Filter.atTop (nhds ((Fintype.card κ : ℝ)⁻¹ • ∑ i : κ, z i)) := by
  have hlim : ∑ i : κ, (1 / (Fintype.card κ : ℝ)) • z i =
      (Fintype.card κ : ℝ)⁻¹ • ∑ i : κ, z i := by rw [Finset.smul_sum]; simp [one_div]
  rw [← hlim]
  exact tendsto_sum_finset Finset.univ fun i _ ↦
    (tendsto_gaussianAssocWeights_atTop x₀ z i).smul_const (z i)

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
private lemma tendsto_exp_neg_div_two_sq_nhdsGT_zero {Δ : ℝ} (hΔ : 0 < Δ) :
    Filter.Tendsto (fun r : ℝ ↦ Real.exp (-Δ / (2 * r ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hr0 : Filter.Tendsto (fun r : ℝ ↦ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h2r2_zero : Filter.Tendsto (fun r : ℝ ↦ 2 * r ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero] using (hr0.pow 2).const_mul (2 : ℝ)
  have h2r2_pos : Filter.Tendsto (fun r : ℝ ↦ 2 * r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h2r2_zero,
      eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ mul_pos zero_lt_two (sq_pos_of_pos hr)⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp h2r2_pos
  have hatBot : Filter.Tendsto (fun r : ℝ ↦ -Δ / (2 * r ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hΔ hinv)).congr fun _ ↦ by
      dsimp only [Function.comp_apply]; ring
  exact Real.tendsto_exp_atBot.comp hatBot

/-- **High-SNR nearest-neighbor weight collapse (`r → 0⁺`, winning hypothesis)**: if
`∀ j ≠ iStar, ‖z iStar - x₀‖ < ‖z j - x₀‖`, then `gaussianAssocWeights ... iStar → 1` as `r → 0⁺`.
-/
theorem tendsto_gaussianAssocWeights_nhdsGT_zero_eq_one (x₀ : EuclideanSpace ℝ ι)
    (z : κ → EuclideanSpace ℝ ι) {iStar : κ}
    (hStar : ∀ j : κ, j ≠ iStar → ‖z iStar - x₀‖ < ‖z j - x₀‖) :
    Filter.Tendsto
      (fun r : ℝ ↦ gaussianAssocWeights x₀ (fun _ ↦ r ^ 2 • (1 : Matrix ι ι ℝ)) z iStar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  classical
  set g : κ → ℝ → ℝ := fun j r ↦ Real.exp (-(‖z j - x₀‖ ^ 2 - ‖z iStar - x₀‖ ^ 2) / (2 * r ^ 2))
  have hterm : ∀ j ∈ Finset.univ.erase iStar,
      Filter.Tendsto (g j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := fun j hj ↦
    tendsto_exp_neg_div_two_sq_nhdsGT_zero (sub_pos.mpr
      ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hStar j (Finset.ne_of_mem_erase hj))))
  have hsum_erase : Filter.Tendsto (fun r : ℝ ↦ ∑ j ∈ Finset.univ.erase iStar, g j r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_sum_finset (Finset.univ.erase iStar) hterm
  have hdenom : Filter.Tendsto (fun r : ℝ ↦ 1 + ∑ j ∈ Finset.univ.erase iStar, g j r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hsum_erase
  have hdiv : Filter.Tendsto (fun r : ℝ ↦ (1 : ℝ) / (1 + ∑ j ∈ Finset.univ.erase iStar, g j r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hraw := (tendsto_const_nhds (x := (1 : ℝ))).div hdenom one_ne_zero
    rw [div_one] at hraw
    exact hraw.congr fun _ ↦ rfl
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [gaussianAssocWeights_smul_one hr.ne']
  set c := Real.exp (‖z iStar - x₀‖ ^ 2 / (2 * r ^ 2))
  have hmul_exp : ∀ j : κ, c * Real.exp (-‖z j - x₀‖ ^ 2 / (2 * r ^ 2)) = g j r := fun j ↦ by
    dsimp only [g, c]; rw [← Real.exp_add]; congr 1; ring
  calc 1 / (1 + ∑ j ∈ Finset.univ.erase iStar, g j r)
      = (c * Real.exp (-‖z iStar - x₀‖ ^ 2 / (2 * r ^ 2))) /
          (c * ∑ j : κ, Real.exp (-‖z j - x₀‖ ^ 2 / (2 * r ^ 2))) := by
        congr 1
        · rw [hmul_exp iStar]; simp only [g, sub_self, neg_zero, zero_div, Real.exp_zero]
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iStar), mul_add, Finset.mul_sum,
            hmul_exp iStar]
          simp only [g, sub_self, neg_zero, zero_div, Real.exp_zero]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ (hmul_exp j).symm
    _ = Real.exp (-‖z iStar - x₀‖ ^ 2 / (2 * r ^ 2)) /
          ∑ j : κ, Real.exp (-‖z j - x₀‖ ^ 2 / (2 * r ^ 2)) :=
        mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- **High-SNR sub-optimal weight suppression (`r → 0⁺`, non-nearest hypotheses)**: for `j ≠ iStar`,
`gaussianAssocWeights x₀ (fun _ ↦ r ^ 2 • 1) z j → 0` as `r → 0⁺`. -/
theorem tendsto_gaussianAssocWeights_nhdsGT_zero_eq_zero (x₀ : EuclideanSpace ℝ ι)
    (z : κ → EuclideanSpace ℝ ι) {iStar j : κ}
    (hStar : ∀ k : κ, k ≠ iStar → ‖z iStar - x₀‖ < ‖z k - x₀‖) (hj : j ≠ iStar) :
    Filter.Tendsto (fun r : ℝ ↦ gaussianAssocWeights x₀ (fun _ ↦ r ^ 2 • (1 : Matrix ι ι ℝ)) z j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsq : ‖z iStar - x₀‖ ^ 2 < ‖z j - x₀‖ ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hStar j hj)
  have hratio : Filter.Tendsto
      (fun r : ℝ ↦ Real.exp (-(‖z j - x₀‖ ^ 2 - ‖z iStar - x₀‖ ^ 2) / (2 * r ^ 2)) *
        gaussianAssocWeights x₀ (fun _ ↦ r ^ 2 • (1 : Matrix ι ι ℝ)) z iStar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [zero_mul] using (tendsto_exp_neg_div_two_sq_nhdsGT_zero (sub_pos.mpr hsq)).mul
      (tendsto_gaussianAssocWeights_nhdsGT_zero_eq_one x₀ z hStar)
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [gaussianAssocWeights_smul_one hr.ne' x₀ z iStar,
    gaussianAssocWeights_smul_one hr.ne' x₀ z j, ← mul_div_assoc, ← Real.exp_add]
  congr 2; ring

/-- **High-SNR nearest-neighbor mean collapse (`r → 0⁺`)**: if `z iStar` is the unique strict
Euclidean nearest neighbor of `x₀`, the association-weighted mixture mean converges to `z iStar`. -/
theorem tendsto_gaussianMixtureMean_gaussianAssocWeights_nhdsGT_zero
    (x₀ : EuclideanSpace ℝ ι) (z : κ → EuclideanSpace ℝ ι) {iStar : κ}
    (hStar : ∀ j : κ, j ≠ iStar → ‖z iStar - x₀‖ < ‖z j - x₀‖) :
    Filter.Tendsto (fun r : ℝ ↦
        gaussianMixtureMean (gaussianAssocWeights x₀ (fun _ ↦ r ^ 2 • (1 : Matrix ι ι ℝ)) z) z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (z iStar)) := by
  classical
  set β : ℝ → κ → ℝ := fun r ↦ gaussianAssocWeights x₀ (fun _ ↦ r ^ 2 • (1 : Matrix ι ι ℝ)) z
  change Filter.Tendsto (fun r : ℝ ↦ gaussianMixtureMean (β r) z)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (z iStar))
  have hsplit : ∀ r : ℝ, gaussianMixtureMean (β r) z =
      β r iStar • z iStar + ∑ j ∈ Finset.univ.erase iStar, β r j • z j :=
    fun _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ iStar)).symm
  simp_rw [hsplit]
  have h1 := (tendsto_gaussianAssocWeights_nhdsGT_zero_eq_one x₀ z hStar).smul_const (z iStar)
  have h0 : Filter.Tendsto (fun r : ℝ ↦ ∑ j ∈ Finset.univ.erase iStar, β r j • z j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hraw := tendsto_sum_finset (Finset.univ.erase iStar)
      (g := fun _ ↦ (0 : EuclideanSpace ℝ ι)) fun j hj ↦ by
        simpa only [zero_smul] using
          (tendsto_gaussianAssocWeights_nhdsGT_zero_eq_zero x₀ z hStar
            (Finset.ne_of_mem_erase hj)).smul_const (z j)
    simpa only [Finset.sum_const_zero] using hraw
  simpa only [one_smul, add_zero] using h1.add h0
end GaussianAssocWeights

/-! ### 4. Concrete Two-Dimensional (`Fin 2`) Positive and Negative Witnesses -/

section Fin2Witnesses
/-- Concrete `Fin 2` positive and negative witnesses for `gaussianMixtureCov` (`PosDef` for bimodal
mixture with unit covariances vs singular `PosSemidef` for collinear rank-1 components). -/
private theorem exists_fin2_gaussianMixtureCov_posDef_and_not_posDef_witness :
    (∃ (w : Fin 2 → ℝ) (z : Fin 2 → EuclideanSpace ℝ (Fin 2))
        (R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbDist w ∧ (∀ i, (R i).PosDef) ∧ gaussianMixtureMean w z = 0 ∧
        TauCeti.covMatrix (finiteGaussianMixture w z R) =
          Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (2 : ℝ) else 1) ∧
        (gaussianMixtureCov w z R).PosDef) ∧
    (∃ (w : Fin 2 → ℝ) (z : Fin 2 → EuclideanSpace ℝ (Fin 2))
        (R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbDist w ∧ (∀ i, (R i).PosSemidef) ∧
        (gaussianMixtureCov w z R).PosSemidef ∧ ¬ (gaussianMixtureCov w z R).PosDef) := by
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hw : IsProbDist w := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [w], by simp [w]⟩
  refine ⟨?_, ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then -e₀ else e₀
    let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    have hR : ∀ i, (R i).PosDef := fun _ ↦ Matrix.PosDef.one
    have hmean : gaussianMixtureMean w z = 0 := by
      ext k; fin_cases k <;> simp [w, z, e₀, Fin.sum_univ_two]
    have hcov_eq : gaussianMixtureCov w z R =
        Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (2 : ℝ) else 1) := by
      ext j k
      (fin_cases j <;> fin_cases k <;>
        simp [gaussianMixtureCov_apply, w, z, R, e₀, Fin.sum_univ_two]) <;> norm_num
    refine ⟨w, z, R, hw, hR, hmean, ?_, posDef_gaussianMixtureCov_of_posDef hw z hR⟩
    rw [covMatrix_finiteGaussianMixture hw z (fun i ↦ (hR i).posSemidef), hcov_eq]
  · let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then -e₁ else e₁
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (0 : ℝ) else 1)
    let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ R₀
    have hR : ∀ i, (R i).PosSemidef :=
      fun _ ↦ Matrix.PosSemidef.diagonal fun k ↦ by fin_cases k <;> norm_num
    have hnot_pd : ¬ (gaussianMixtureCov w z R).PosDef := by
      intro hpd; have hdet := hpd.det_pos
      have hcov_diag : gaussianMixtureCov w z R =
          Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (0 : ℝ) else 2) := by
        ext j k
        (fin_cases j <;> fin_cases k <;>
          simp [gaussianMixtureCov_apply, w, z, R, R₀, e₁, Fin.sum_univ_two]); norm_num
      rw [hcov_diag, Matrix.det_diagonal] at hdet; simp at hdet
    exact ⟨w, z, R, hw, hR, posSemidef_gaussianMixtureCov hw.nonneg z hR, hnot_pd⟩

/-- Concrete `Fin 2` anisotropic Mahalanobis gating witness (`S = diag(4, 1)`, equal-norm inside and
outside points `z₁ = (2, 0)` and `z₂ = (0, 2)`, and planar gate area `2 * π`). -/
private theorem exists_fin2_mahalanobisEllipsoid_anisotropic_and_area_witness :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (z₁ z₂ : EuclideanSpace ℝ (Fin 2)),
      S.PosDef ∧ ‖z₁‖ = ‖z₂‖ ∧ z₁ ∈ mahalanobisEllipsoid 0 S 1 ∧
        z₂ ∉ mahalanobisEllipsoid 0 S 1 ∧
        (volume (mahalanobisEllipsoid 0 S 1)).toReal = 2 * Real.pi := by
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (4 : ℝ) else 1)
  let z₁ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 1
  let z₂ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 1 1
  have hS : S.PosDef := Matrix.PosDef.diagonal fun k ↦ by fin_cases k <;> norm_num
  have hS_inv : S⁻¹ = Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (4⁻¹ : ℝ) else 1) := by
    refine Matrix.inv_eq_left_inv ?_; ext j k; fin_cases j <;> fin_cases k <;> simp [S]
  have hz₁ : z₁ ∈ mahalanobisEllipsoid 0 S 1 := by
    rw [mem_mahalanobisEllipsoid_iff_dotProduct, hS_inv]
    simp [z₁, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]; norm_num
  have hz₂ : z₂ ∉ mahalanobisEllipsoid 0 S 1 := by
    rw [mem_mahalanobisEllipsoid_iff_dotProduct, hS_inv]
    simp [z₂, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]; norm_num
  have harea : (volume (mahalanobisEllipsoid 0 S 1)).toReal = 2 * Real.pi := by
    rw [toReal_volume_mahalanobisEllipsoid_fin_two hS 0 zero_le_one,
      show S.det = 4 by simp [S, Matrix.det_diagonal], show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; ring
  exact ⟨S, z₁, z₂, hS, by simp [z₁, z₂, norm_smul], hz₁, hz₂, harea⟩

/-- Concrete `Fin 2` witness for `gaussianAssocWeights` (`z₀ = (1, 0)`, `z₁ = (3, 0)` around `0`).
-/
private theorem exists_fin2_gaussianAssocWeights_witness :
    ∃ z : Fin 2 → EuclideanSpace ℝ (Fin 2),
      z 0 ≠ z 1 ∧
      IsProbDist (gaussianAssocWeights 0 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) z) ∧
      gaussianAssocWeights 0 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) z 1 <
        gaussianAssocWeights 0 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) z 0 ∧
      Filter.Tendsto (fun r : ℝ ↦
          gaussianMixtureMean
            (gaussianAssocWeights 0 (fun _ ↦ r ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) z) z)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (z 0)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then e₀ else (3 : ℝ) • e₀
  have hne : z 0 ≠ z 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [z, e₀] at h0
  have hStar : ∀ j : Fin 2, j ≠ 0 → ‖z 0 - 0‖ < ‖z j - 0‖ := fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · change ‖z 0 - 0‖ < ‖z 1 - 0‖; simp [z, e₀, norm_smul]
  have hlt : gaussianAssocWeights 0 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) z 1 <
      gaussianAssocWeights 0 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) z 0 := by
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : ℝ) ^ 2 • 1 by simp,
      gaussianAssocWeights_smul_one_lt_iff one_ne_zero]
    exact hStar 1 (by decide)
  exact ⟨z, hne, isProbDist_gaussianAssocWeights 0 (fun _ ↦ Matrix.PosDef.one) z, hlt,
    tendsto_gaussianMixtureMean_gaussianAssocWeights_nhdsGT_zero 0 z hStar⟩
end Fin2Witnesses
end PaperLib.ProbabilityTheory
