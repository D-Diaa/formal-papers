module

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import PaperLib.Probability.EmpiricalProcess.MaximumMeanDiscrepancy.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Gaussian Radial Basis Function Kernels and Universality on Compact Euclidean Domains

This module develops positive semidefiniteness, uniform universality, and characteristicness for
Gaussian radial basis function (RBF) kernels `k_σ(x, y) = exp(-‖x - y‖² / (2σ))` on
`EuclideanSpace ℝ (Fin d)` and its compact subsets with nonempty interior, bridged directly to
`RadialBasis.gaussianKernel`
(`PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic`) and
`Matrix.posSemidef_rexp_neg_mul_sq_norm`
(`PaperLib.NumericalAnalysis.Approximation.ExponentialKernel`):

- **Gaussian RBF kernel and positive semidefiniteness**
  (`PaperLib.ProbabilityTheory.isotropicGaussianRBFKernel`,
  `PaperLib.ProbabilityTheory.isotropicGaussianRBFKernel_eq_radialGaussianKernel`,
  `PaperLib.ProbabilityTheory.isPSDContinuousKernel_gaussianRBF`,
  `PaperLib.ProbabilityTheory.gaussianRBFKernelOn`,
  `PaperLib.ProbabilityTheory.isPSDContinuousKernel_gaussianRBFOn`): for every bandwidth `σ > 0`,
  identifying `isotropicGaussianRBFKernel σ` with `RadialBasis.gaussianKernel (2 * σ)⁻¹` yields
  `IsPSDContinuousKernel` on all of `EuclideanSpace ℝ (Fin d)` and on any subset `K` directly
  from `Matrix.posSemidef_rexp_neg_mul_sq_norm`.
- **Universality and characteristicness on compact domains with nonempty interior**
  (`PaperLib.ProbabilityTheory.isUniversalFeatureMap_gaussianRBFOn`,
  `PaperLib.ProbabilityTheory.isCharacteristicFeatureMap_gaussianRBFOn`,
  `PaperLib.ProbabilityTheory.euclideanHypercube`,
  `PaperLib.ProbabilityTheory.isUniversalFeatureMap_gaussianRBF_hypercube`,
  `PaperLib.ProbabilityTheory.isCharacteristicFeatureMap_gaussianRBF_hypercube`): differentiating
  kernel sections `y ↦ k_σ(·, y)` under the uniform norm around an interior point `x₀ ∈ interior K`
  shows that every Gaussian-damped multivariate polynomial
  `x ↦ exp(-(2σ)⁻¹‖x - x₀‖²) P(x - x₀)` lies in the uniform closure of the RKHS;
  Stone–Weierstrass approximation of `g / exp(-(2σ)⁻¹‖· - x₀‖²)` then yields uniform density in
  `C(K, ℝ)` and injectivity of the kernel mean embedding on `ProbabilityMeasure K`, including
  explicit specialization to closed hypercubes `[0, T]^d`.
- **Negative bandwidth sharpness witness**
  (`PaperLib.ProbabilityTheory.not_isPSDContinuousKernel_gaussianRBF_neg`): for `d = 1` and
  `σ = -1`, a two-point configuration `{0, 1}` with weights `(1, -1)` yields quadratic form
  `2 - 2 exp(1/2) < 0`, demonstrating that positivity of the bandwidth `σ` is essential.

## Main definitions

- `PaperLib.ProbabilityTheory.isotropicGaussianRBFKernel`
- `PaperLib.ProbabilityTheory.gaussianRBFKernelOn`
- `PaperLib.ProbabilityTheory.euclideanHypercube`

## Main results

- `PaperLib.ProbabilityTheory.isotropicGaussianRBFKernel_eq_radialGaussianKernel`,
  `PaperLib.ProbabilityTheory.isPSDContinuousKernel_gaussianRBF`,
  `PaperLib.ProbabilityTheory.isPSDContinuousKernel_gaussianRBFOn`
- `PaperLib.ProbabilityTheory.isUniversalFeatureMap_gaussianRBFOn`,
  `PaperLib.ProbabilityTheory.isCharacteristicFeatureMap_gaussianRBFOn`,
  `PaperLib.ProbabilityTheory.isUniversalFeatureMap_gaussianRBF_hypercube`,
  `PaperLib.ProbabilityTheory.isCharacteristicFeatureMap_gaussianRBF_hypercube`
- `PaperLib.ProbabilityTheory.not_isPSDContinuousKernel_gaussianRBF_of_neg`,
  `PaperLib.ProbabilityTheory.not_isPSDContinuousKernel_gaussianRBF_neg`

## References

- A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Springer, 2004, DOI `10.1007/978-1-4419-9096-9`.
- B. K. Sriperumbudur et al., *Hilbert Space Embeddings and Metrics on Probability Measures*,
  JMLR 11 (2010), 1517–1561.
- B. K. Sriperumbudur, K. Fukumizu, and G. R. G. Lanckriet, *Universality, Characteristic Kernels
  and RKHS Embedding of Measures*, JMLR 12 (2011), 2389–2410.
- A. Gretton et al., *A kernel two-sample test*, JMLR 13 (2012), 723–773.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Submodule TopologicalSpace
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### Gaussian RBF kernel and positive semidefiniteness -/

/-- The isotropic Gaussian radial basis function (RBF) kernel
`k_σ(x, y) = exp(-‖x - y‖² / (2σ))` on `d`-dimensional Euclidean space
`EuclideanSpace ℝ (Fin d)`. -/
def isotropicGaussianRBFKernel {d : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * σ))

theorem isotropicGaussianRBFKernel_def {d : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianRBFKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ)) := by
  rfl

/-- Bridge to `RadialBasis.gaussianKernel`: `isotropicGaussianRBFKernel σ` coincides with
`RadialBasis.gaussianKernel (2 * σ)⁻¹`. -/
theorem isotropicGaussianRBFKernel_eq_radialGaussianKernel {d : ℕ} (σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianRBFKernel σ x y = RadialBasis.gaussianKernel (2 * σ)⁻¹ x y := by
  rw [isotropicGaussianRBFKernel_def, RadialBasis.gaussianKernel_def]
  ring_nf

/-- On the diagonal `x = y`, the Gaussian RBF kernel evaluates to `1`. -/
@[simp]
theorem isotropicGaussianRBFKernel_self {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianRBFKernel σ x x = 1 := by
  rw [isotropicGaussianRBFKernel_eq_radialGaussianKernel, RadialBasis.gaussianKernel_self]

/-- Symmetry of the Gaussian RBF kernel:
`isotropicGaussianRBFKernel σ x y = isotropicGaussianRBFKernel σ y x`. -/
theorem isotropicGaussianRBFKernel_symm {d : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianRBFKernel σ x y = isotropicGaussianRBFKernel σ y x := by
  rw [isotropicGaussianRBFKernel_eq_radialGaussianKernel,
    isotropicGaussianRBFKernel_eq_radialGaussianKernel, RadialBasis.gaussianKernel_symm]

/-- Joint continuity of the Gaussian RBF kernel on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_isotropicGaussianRBFKernel {d : ℕ} (σ : ℝ) :
    Continuous (isotropicGaussianRBFKernel (d := d) σ).uncurry := by
  change Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ)))
  exact Real.continuous_exp.comp
    (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const (2 * σ))

/-- For any positive bandwidth `σ > 0` and any dimension `d`,
`isotropicGaussianRBFKernel σ` is a continuous positive semidefinite kernel on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isPSDContinuousKernel_gaussianRBF {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    IsPSDContinuousKernel (isotropicGaussianRBFKernel (d := d) σ) := by
  rw [isPSDContinuousKernel_iff_continuous_posSemidef]
  refine ⟨continuous_isotropicGaussianRBFKernel σ, ?_⟩
  have hpsd := Matrix.posSemidef_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin d)) (c := (2 * σ)⁻¹) (by positivity)
  have heq :
      (isotropicGaussianRBFKernel (d := d) σ :
        Matrix (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ) =
      fun a b ↦ Real.exp (-((2 * σ)⁻¹ * ‖a - b‖ ^ 2)) :=
    Matrix.ext fun x y ↦ by
      rw [isotropicGaussianRBFKernel_def]
      ring_nf
  rw [heq]
  exact hpsd

/-- Restriction of the Gaussian RBF kernel `isotropicGaussianRBFKernel σ` to a subset
`K : Set (EuclideanSpace ℝ (Fin d))`. -/
def gaussianRBFKernelOn {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x y : K) : ℝ :=
  isotropicGaussianRBFKernel σ x.1 y.1

theorem gaussianRBFKernelOn_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x y : K) :
    gaussianRBFKernelOn K σ x y = isotropicGaussianRBFKernel σ x.1 y.1 := by
  rfl

/-- On the diagonal `x = y`, the restricted Gaussian RBF kernel evaluates to `1`. -/
@[simp]
theorem gaussianRBFKernelOn_self {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : K) :
    gaussianRBFKernelOn K σ x x = 1 :=
  isotropicGaussianRBFKernel_self σ x.1

/-- Symmetry of the restricted Gaussian RBF kernel on `K`. -/
theorem gaussianRBFKernelOn_symm {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x y : K) :
    gaussianRBFKernelOn K σ x y = gaussianRBFKernelOn K σ y x :=
  isotropicGaussianRBFKernel_symm σ x.1 y.1

/-- Joint continuity of the restricted Gaussian RBF kernel on `K × K`. -/
theorem continuous_gaussianRBFKernelOn {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (σ : ℝ) :
    Continuous (gaussianRBFKernelOn K σ).uncurry := by
  have h : (gaussianRBFKernelOn K σ).uncurry =
      (isotropicGaussianRBFKernel (d := d) σ).uncurry ∘ Prod.map Subtype.val Subtype.val := by
    ext ⟨x, y⟩
    rfl
  rw [h]
  exact (continuous_isotropicGaussianRBFKernel σ).comp
    (continuous_subtype_val.prodMap continuous_subtype_val)

/-- For any subset `K : Set (EuclideanSpace ℝ (Fin d))` and positive bandwidth `σ > 0`,
`gaussianRBFKernelOn K σ` is a continuous positive semidefinite kernel. -/
theorem isPSDContinuousKernel_gaussianRBFOn {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) {σ : ℝ} (hσ : 0 < σ) :
    IsPSDContinuousKernel (gaussianRBFKernelOn K σ) := by
  rw [isPSDContinuousKernel_iff]
  refine ⟨continuous_gaussianRBFKernelOn K σ, gaussianRBFKernelOn_symm K σ, fun n x c ↦ ?_⟩
  exact (isPSDContinuousKernel_gaussianRBF hσ).posSemidef n (fun i ↦ (x i).1) c

/-! ### Uniform differentiation in `C(X, ℝ)` and Gaussian-damped polynomials -/

private theorem mem_closure_deriv_of_mem {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (S : Submodule ℝ C(X, ℝ)) (hS : IsClosed (S : Set C(X, ℝ)))
    {δ M : ℝ} (hδ : 0 < δ) (hM_nonneg : 0 ≤ M)
    (F : ℝ → C(X, ℝ)) (G : C(X, ℝ)) (F' F'' : ℝ → X → ℝ)
    (hF_mem : ∀ t ∈ Metric.ball (0 : ℝ) δ, F t ∈ S)
    (hF' : ∀ x : X, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun s ↦ F s x) (F' t x) t)
    (hF'' : ∀ x : X, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun s ↦ F' s x) (F'' t x) t)
    (hG : ∀ x : X, G x = F' 0 x)
    (hM : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ x : X, |F'' t x| ≤ M) :
    G ∈ S := by
  have hnorm_bound : ∀ t ∈ Metric.ball (0 : ℝ) δ, t ≠ 0 →
      ‖t⁻¹ • (F t - F 0) - G‖ ≤ M * |t| := by
    intro t ht ht0
    rw [ContinuousMap.norm_le _ (mul_nonneg hM_nonneg (abs_nonneg t))]
    intro x
    have ht_lt : |t| < δ := by simpa [Real.dist_eq] using ht
    have hcb_sub : Metric.closedBall (0 : ℝ) |t| ⊆ Metric.ball (0 : ℝ) δ :=
      fun s hs ↦ lt_of_le_of_lt (by simpa [Real.dist_eq] using hs) ht_lt
    have hF'_bound : ∀ s ∈ Metric.closedBall (0 : ℝ) |t|, |F' s x - G x| ≤ M * |t| := by
      intro s hs
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u ↦ F' u x) (f' := fun u ↦ F'' u x)
        (fun u hu ↦ (hF'' x u hu).hasDerivWithinAt)
        (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hM u hu x)
        (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) (hcb_sub hs)
      rw [hG x]
      have hs_le : |s| ≤ |t| := by simpa [Real.dist_eq] using hs
      have hnorm_s : ‖F' s x - F' 0 x‖ ≤ M * ‖s - 0‖ := hmv
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hnorm_s
      exact hnorm_s.trans (mul_le_mul_of_nonneg_left hs_le hM_nonneg)
    have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ F s x - s * G x) (f' := fun s ↦ F' s x - G x)
      (fun s hs ↦ by
        have hd : HasDerivAt (fun u : ℝ ↦ F u x - u * G x) (F' s x - 1 * G x) s :=
          (hF' x s (hcb_sub hs)).sub ((hasDerivAt_id s).mul_const (G x))
        rw [one_mul] at hd
        exact hd.hasDerivWithinAt)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hF'_bound s hs)
      (convex_closedBall (0 : ℝ) |t|) (Metric.mem_closedBall_self (abs_nonneg t))
      (mem_closedBall_zero_iff.mpr le_rfl)
    have hsub_bound : |F t x - F 0 x - t * G x| ≤ M * |t| * |t| := by
      have h1 : ‖(F t x - t * G x) - (F 0 x - 0 * G x)‖ ≤ (M * |t|) * ‖t - 0‖ := hmv2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h1
      convert h1 using 2
      ring
    have hpt : (t⁻¹ • (F t - F 0) - G) x = t⁻¹ * (F t x - F 0 x - t * G x) := by
      simp only [ContinuousMap.coe_sub, ContinuousMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp [ht0]
    rw [Real.norm_eq_abs, hpt, abs_mul, abs_inv]
    have habs_pos : 0 < |t| := abs_pos.mpr ht0
    calc
      |t|⁻¹ * |F t x - F 0 x - t * G x| ≤ |t|⁻¹ * (M * |t| * |t|) :=
        mul_le_mul_of_nonneg_left hsub_bound (inv_nonneg.mpr habs_pos.le)
      _ = M * |t| := by field_simp [habs_pos.ne']
  let tseq : ℕ → ℝ := fun n ↦ (δ / 2) / ((n : ℝ) + 1)
  have htseq_mem : ∀ n : ℕ, tseq n ∈ Metric.ball (0 : ℝ) δ := by
    intro n
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      (δ / 2) / ((n : ℝ) + 1) ≤ (δ / 2) / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hn1
      _ = δ / 2 := div_one _
      _ < δ := half_lt_self hδ
  have htseq_ne : ∀ n : ℕ, tseq n ≠ 0 := fun n ↦ by positivity
  let useq : ℕ → C(X, ℝ) := fun n ↦ (tseq n)⁻¹ • (F (tseq n) - F 0)
  have huseq_mem : ∀ n : ℕ, useq n ∈ S := fun n ↦
    S.smul_mem _ (S.sub_mem (hF_mem _ (htseq_mem n)) (hF_mem _ (Metric.mem_ball_self hδ)))
  have huseq_tendsto : Filter.Tendsto useq Filter.atTop (𝓝 G) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ hnorm_bound (tseq n) (htseq_mem n) (htseq_ne n)) ?_
    have h_abs : (fun n : ℕ ↦ M * |tseq n|) =
        fun n : ℕ ↦ (M * (δ / 2)) * (1 / ((n : ℝ) + 1)) := by
      ext n
      rw [abs_of_nonneg (by positivity)]
      ring
    rw [h_abs]
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (M * (δ / 2)) * (1 / ((n : ℝ) + 1))) Filter.atTop
        (𝓝 ((M * (δ / 2)) * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M * (δ / 2))
    simpa only [mul_zero] using hlim
  exact hS.mem_of_tendsto huseq_tendsto (Filter.Eventually.of_forall huseq_mem)

private theorem continuous_eval_comp {d : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → Fin d → ℝ} (hf : Continuous f) (P : MvPolynomial (Fin d) ℝ) :
    Continuous (fun a ↦ MvPolynomial.eval (f a) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((continuous_apply j).comp hf)

private def dampedPoly {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (P : MvPolynomial (Fin d) ℝ) : C(K, ℝ) where
  toFun x := Real.exp (-γ * ‖x.1 - y‖ ^ 2) * MvPolynomial.eval (fun j ↦ x.1 j - y j) P
  continuous_toFun := by
    refine Continuous.mul ?_ ?_
    · exact Real.continuous_exp.comp
        (continuous_const.mul ((continuous_subtype_val.sub continuous_const).norm.pow 2))
    · exact continuous_eval_comp
        (continuous_pi fun j ↦ ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp
          continuous_subtype_val).sub continuous_const) P

private theorem dampedPoly_add {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (P Q : MvPolynomial (Fin d) ℝ) :
    dampedPoly K γ y (P + Q) = dampedPoly K γ y P + dampedPoly K γ y Q := by
  ext x
  simp [dampedPoly, mul_add]

private theorem dampedPoly_smul {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (c : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    dampedPoly K γ y (c • P) = c • dampedPoly K γ y P := by
  ext x
  change Real.exp (-γ * ‖x.1 - y‖ ^ 2) * MvPolynomial.eval (fun j ↦ x.1 j - y j) (c • P) =
    c * (Real.exp (-γ * ‖x.1 - y‖ ^ 2) * MvPolynomial.eval (fun j ↦ x.1 j - y j) P)
  rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  ring

private theorem dampedPoly_sum {d : ℕ} {ι : Type*} (K : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (I : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ) :
    dampedPoly K γ y (∑ s ∈ I, f s) = ∑ s ∈ I, dampedPoly K γ y (f s) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    ext x
    simp [dampedPoly]
  | insert a I ha ih =>
    rw [Finset.sum_insert ha, dampedPoly_add, ih, Finset.sum_insert ha]

private theorem norm_sub_add_smul_single_sq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℝ) :
    ‖x - (y + t • EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * (x i - y i) * t + t ^ 2 := by
  rw [sub_add_eq_sub_sub, norm_sub_sq_real, real_inner_smul_right,
    EuclideanSpace.inner_single_right, norm_smul, PiLp.norm_single, Real.norm_eq_abs,
    norm_one, mul_one, sq_abs, PiLp.sub_apply]
  dsimp only
  rw [conj_trivial]
  ring

private theorem sub_add_smul_single_apply {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) (t : ℝ) :
    x j - (y + t • EuclideanSpace.single i (1 : ℝ)) j =
      (x j - y j) - if j = i then t else 0 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply]
  split_ifs <;> ring

private theorem hasDerivAt_eval_sub_single {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (z : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (fun j ↦ z j - if j = i then s else 0) P)
      (-MvPolynomial.eval (fun j ↦ z j - if j = i then t else 0)
        (MvPolynomial.pderiv i P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, neg_zero]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add, neg_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.eval_X, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_apply, smul_eq_mul]
    have hcoord : HasDerivAt (fun s : ℝ ↦ z j - if j = i then s else 0)
        (if j = i then (-1 : ℝ) else 0) t := by
      by_cases hji : j = i
      · subst hji
        have h1 : HasDerivAt (fun s : ℝ ↦ z j - s) (0 - 1) t :=
          (hasDerivAt_const t (z j)).sub (hasDerivAt_id t)
        simpa using h1
      · simp only [hji, ↓reduceIte, sub_zero]
        exact hasDerivAt_const t (z j)
    have hmul := hp.mul hcoord
    convert hmul using 1
    by_cases hji : j = i
    · subst hji
      simp [MvPolynomial.eval_X]
      ring
    · simp [hji, MvPolynomial.eval_X]
      ring

private def polyDiffOp {d : ℕ} (γ : ℝ) (i : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (2 * γ) * MvPolynomial.X i * P - MvPolynomial.pderiv i P

private theorem hasDerivAt_dampedPoly {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) (P : MvPolynomial (Fin d) ℝ)
    (x : K) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ dampedPoly K γ (y + s • EuclideanSpace.single i (1 : ℝ)) P x)
      (dampedPoly K γ (y + t • EuclideanSpace.single i (1 : ℝ)) (polyDiffOp γ i P) x) t := by
  let z : Fin d → ℝ := fun j ↦ x.1 j - y j
  have hexp_eq :
      (fun s : ℝ ↦ Real.exp (-γ * ‖x.1 - (y + s • EuclideanSpace.single i (1 : ℝ))‖ ^ 2)) =
        fun s : ℝ ↦ Real.exp (-γ * (‖x.1 - y‖ ^ 2 - 2 * z i * s + s ^ 2)) := by
    ext s
    rw [norm_sub_add_smul_single_sq]
  have hexp_deriv : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-γ * ‖x.1 - (y + s • EuclideanSpace.single i (1 : ℝ))‖ ^ 2))
      (Real.exp (-γ * ‖x.1 - (y + t • EuclideanSpace.single i (1 : ℝ))‖ ^ 2) *
        (2 * γ * (z i - t))) t := by
    rw [hexp_eq]
    have hinner_d : HasDerivAt (fun s : ℝ ↦ -γ * (‖x.1 - y‖ ^ 2 - 2 * z i * s + s ^ 2))
        (2 * γ * (z i - t)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        have h := (hasDerivAt_id t).mul (hasDerivAt_id t)
        convert h using 1
        · ext s; simp [sq]
        · simp [id_eq, two_mul]
      have h1 : HasDerivAt (fun s : ℝ ↦ ‖x.1 - y‖ ^ 2 - 2 * z i * s + s ^ 2)
          (0 - 2 * z i * 1 + 2 * t) t :=
        ((hasDerivAt_const t (‖x.1 - y‖ ^ 2)).sub
          ((hasDerivAt_id t).const_mul (2 * z i))).add hsq
      convert h1.const_mul (-γ) using 1
      ring
    have hres := hinner_d.exp
    rwa [← norm_sub_add_smul_single_sq] at hres
  have heval_eq : (fun s : ℝ ↦
      MvPolynomial.eval (fun j ↦ x.1 j - (y + s • EuclideanSpace.single i (1 : ℝ)) j) P) =
      fun s : ℝ ↦ MvPolynomial.eval (fun j ↦ z j - if j = i then s else 0) P := by
    ext s
    refine congrArg (fun f ↦ MvPolynomial.eval f P) ?_
    ext j
    exact sub_add_smul_single_apply x.1 y i j s
  have heval_deriv : HasDerivAt
      (fun s : ℝ ↦
        MvPolynomial.eval (fun j ↦ x.1 j - (y + s • EuclideanSpace.single i (1 : ℝ)) j) P)
      (-MvPolynomial.eval (fun j ↦ x.1 j - (y + t • EuclideanSpace.single i (1 : ℝ)) j)
        (MvPolynomial.pderiv i P)) t := by
    have heq2 : (fun j ↦ x.1 j - (y + t • EuclideanSpace.single i (1 : ℝ)) j) =
        fun j ↦ z j - if j = i then t else 0 := by
      ext j
      exact sub_add_smul_single_apply x.1 y i j t
    have h := hasDerivAt_eval_sub_single P z i t
    rwa [heval_eq, heq2]
  have hfn_eq : (fun s : ℝ ↦ dampedPoly K γ (y + s • EuclideanSpace.single i (1 : ℝ)) P x) =
      fun s : ℝ ↦
        Real.exp (-γ * ‖x.1 - (y + s • EuclideanSpace.single i (1 : ℝ))‖ ^ 2) *
          MvPolynomial.eval (fun j ↦ x.1 j - (y + s • EuclideanSpace.single i (1 : ℝ)) j) P := by
    ext s
    rfl
  rw [hfn_eq]
  have hmul := hexp_deriv.mul heval_deriv
  convert hmul using 1
  simp only [dampedPoly, ContinuousMap.coe_mk, polyDiffOp, map_sub, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  rw [sub_add_smul_single_apply x.1 y i i t]
  simp only [↓reduceIte]
  ring

private theorem dampedPoly_mem_closure {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    {σ : ℝ} (hσ : 0 < σ) (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hball : Metric.ball x₀ r ⊆ K) :
    ∀ (n : ℕ) (s : Fin d →₀ ℕ), (s.sum fun _ e ↦ e) ≤ n →
      ∀ y ∈ Metric.ball x₀ r,
        dampedPoly K (2 * σ)⁻¹ y (MvPolynomial.monomial s (1 : ℝ)) ∈
          (Submodule.span ℝ {f : C(K, ℝ) |
            ∃ z : K, ∀ x : K,
              f x = isotropicGaussianRBFKernel σ z.1 x.1}).topologicalClosure := by
  set γ : ℝ := (2 * σ)⁻¹
  let S : Submodule ℝ C(K, ℝ) :=
    (Submodule.span ℝ {f : C(K, ℝ) |
      ∃ z : K, ∀ x : K, f x = isotropicGaussianRBFKernel σ z.1 x.1}).topologicalClosure
  have hS : IsClosed (S : Set C(K, ℝ)) := Submodule.isClosed_topologicalClosure _
  change ∀ (n : ℕ) (s : Fin d →₀ ℕ), (s.sum fun _ e ↦ e) ≤ n →
    ∀ y ∈ Metric.ball x₀ r, dampedPoly K γ y (MvPolynomial.monomial s (1 : ℝ)) ∈ S
  intro n
  induction n with
  | zero =>
    intro s hs y hy
    have hs0 : s = 0 := by
      ext j
      by_contra hj
      have hj' : s j ≠ 0 := hj
      have hj_pos : 0 < s j := Nat.pos_of_ne_zero hj'
      have hj_mem : j ∈ s.support := Finsupp.mem_support_iff.mpr hj'
      have hle : s j ≤ s.sum fun _ e ↦ e :=
        Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hj_mem
      omega
    subst hs0
    have hyK : y ∈ K := hball hy
    refine subset_closure (Submodule.subset_span ⟨⟨y, hyK⟩, fun x ↦ ?_⟩)
    simp only [dampedPoly, ContinuousMap.coe_mk, MvPolynomial.monomial_zero', map_one, mul_one,
      isotropicGaussianRBFKernel_def, γ]
    rw [norm_sub_rev]
    ring_nf
  | succ n ih =>
    intro s hs y hy
    by_cases hle : (s.sum fun _ e ↦ e) ≤ n
    · exact ih s hle y hy
    · have hsum_eq : (s.sum fun _ e ↦ e) = n + 1 := by omega
      have hs_ne : s ≠ 0 := by
        intro h0
        simp [h0] at hsum_eq
      obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr hs_ne
      have hi_pos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp)
      let s' : Fin d →₀ ℕ := s - Finsupp.single i 1
      have hs_eq : s' + Finsupp.single i 1 = s := by
        ext j
        simp only [s', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs with hji
        · subst hji; omega
        · omega
      have hs'_sum : (s'.sum fun _ e ↦ e) ≤ n := by
        have hadd : (s'.sum fun _ e ↦ e) + ((Finsupp.single i 1).sum fun _ e ↦ e) =
            s.sum fun _ e ↦ e := by
          conv_rhs => rw [← hs_eq]
          exact (Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)).symm
        simp only [Finsupp.sum_single_index] at hadd
        omega
      let δ : ℝ := r - dist y x₀
      have hδ : 0 < δ := sub_pos.mpr (Metric.mem_ball.mp hy)
      have hy_ball : ∀ t ∈ Metric.ball (0 : ℝ) δ,
          y + t • EuclideanSpace.single i (1 : ℝ) ∈ Metric.ball x₀ r := by
        intro t ht
        rw [Metric.mem_ball, dist_zero_right] at ht
        rw [Metric.mem_ball, dist_eq_norm]
        calc
          ‖(y + t • EuclideanSpace.single i (1 : ℝ)) - x₀‖
            = ‖(y - x₀) + t • EuclideanSpace.single i (1 : ℝ)‖ := by abel_nf
          _ ≤ ‖y - x₀‖ + ‖t • EuclideanSpace.single i (1 : ℝ)‖ := norm_add_le _ _
          _ = dist y x₀ + ‖t‖ * 1 := by
            rw [dist_eq_norm, norm_smul, PiLp.norm_single, norm_one]
          _ < dist y x₀ + δ := by linarith
          _ = r := by ring
      let m' : MvPolynomial (Fin d) ℝ := MvPolynomial.monomial s' (1 : ℝ)
      let F : ℝ → C(K, ℝ) :=
        fun t ↦ dampedPoly K γ (y + t • EuclideanSpace.single i (1 : ℝ)) m'
      let G : C(K, ℝ) := dampedPoly K γ y (polyDiffOp γ i m')
      let F' : ℝ → K → ℝ :=
        fun t x ↦ dampedPoly K γ (y + t • EuclideanSpace.single i (1 : ℝ)) (polyDiffOp γ i m') x
      let F'' : ℝ → K → ℝ :=
        fun t x ↦ dampedPoly K γ (y + t • EuclideanSpace.single i (1 : ℝ))
          (polyDiffOp γ i (polyDiffOp γ i m')) x
      have hF_mem : ∀ t ∈ Metric.ball (0 : ℝ) δ, F t ∈ S :=
        fun t ht ↦ ih s' hs'_sum _ (hy_ball t ht)
      have hF' : ∀ x : K, ∀ t ∈ Metric.ball (0 : ℝ) δ,
          HasDerivAt (fun s ↦ F s x) (F' t x) t :=
        fun x t _ ↦ hasDerivAt_dampedPoly K γ y i m' x t
      have hF'' : ∀ x : K, ∀ t ∈ Metric.ball (0 : ℝ) δ,
          HasDerivAt (fun s ↦ F' s x) (F'' t x) t :=
        fun x t _ ↦ hasDerivAt_dampedPoly K γ y i (polyDiffOp γ i m') x t
      have hG : ∀ x : K, G x = F' 0 x := fun x ↦ by simp [G, F']
      let _ : CompactSpace (Metric.closedBall (0 : ℝ) δ) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall 0 δ)
      let ψ : K × Metric.closedBall (0 : ℝ) δ → ℝ := fun p ↦
        |dampedPoly K γ (y + p.2.1 • EuclideanSpace.single i (1 : ℝ))
          (polyDiffOp γ i (polyDiffOp γ i m')) p.1|
      have hψ_cont : Continuous ψ := by
        let w : K × Metric.closedBall (0 : ℝ) δ → EuclideanSpace ℝ (Fin d) :=
          fun p ↦ p.1.1 - (y + p.2.1 • EuclideanSpace.single i (1 : ℝ))
        have hw : Continuous w :=
          (continuous_subtype_val.comp continuous_fst).sub
            (continuous_const.add
              ((continuous_subtype_val.comp continuous_snd).smul continuous_const))
        refine Continuous.abs (Continuous.mul ?_ ?_)
        · exact Real.continuous_exp.comp (continuous_const.mul (hw.norm.pow 2))
        · exact continuous_eval_comp
            (continuous_pi fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp hw) _
      obtain ⟨M₀, hM₀⟩ := (isCompact_range hψ_cont).bddAbove
      let M : ℝ := max M₀ 0
      have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
      have hM : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ x : K, |F'' t x| ≤ M := by
        intro t ht x
        have hmem : ψ (x, ⟨t, Metric.ball_subset_closedBall ht⟩) ∈ Set.range ψ :=
          Set.mem_range_self _
        exact (hM₀ hmem).trans (le_max_left M₀ 0)
      have hG_mem : G ∈ S :=
        mem_closure_deriv_of_mem S hS hδ hM_nonneg F G F' F'' hF_mem hF' hF'' hG hM
      have hpderiv_mem : dampedPoly K γ y (MvPolynomial.pderiv i m') ∈ S := by
        have hpderiv_eq : MvPolynomial.pderiv i m' =
            (s' i : ℝ) • MvPolynomial.monomial (s' - Finsupp.single i 1) (1 : ℝ) := by
          rw [MvPolynomial.pderiv_monomial, MvPolynomial.smul_monomial, smul_eq_mul, one_mul,
            mul_one]
        rw [hpderiv_eq, dampedPoly_smul]
        refine S.smul_mem _ (ih (s' - Finsupp.single i 1) ?_ y hy)
        have hsub_le : ((s' - Finsupp.single i 1).sum fun _ e ↦ e) ≤ s'.sum fun _ e ↦ e := by
          calc
            (s' - Finsupp.single i 1).sum (fun _ e ↦ e)
              ≤ (s' - Finsupp.single i 1).sum (fun j _ ↦ s' j) :=
                Finset.sum_le_sum fun j _ ↦ Nat.sub_le _ _
            _ ≤ s'.sum (fun j _ ↦ s' j) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
                  (fun _ _ _ ↦ Nat.zero_le _)
                rw [Finsupp.mem_support_iff] at hj ⊢
                simp only [Finsupp.coe_tsub, Pi.sub_apply] at hj
                omega
        exact hsub_le.trans hs'_sum
      have hX_mul : MvPolynomial.C (2 * γ) * MvPolynomial.X i * m' =
          (2 * γ) • MvPolynomial.monomial s (1 : ℝ) := by
        rw [mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm, hs_eq,
          Algebra.smul_def, MvPolynomial.algebraMap_eq]
      have hsum_mem : dampedPoly K γ y (MvPolynomial.C (2 * γ) * MvPolynomial.X i * m') ∈ S := by
        have hadd_eq : dampedPoly K γ y (MvPolynomial.C (2 * γ) * MvPolynomial.X i * m') =
            G + dampedPoly K γ y (MvPolynomial.pderiv i m') := by
          rw [← dampedPoly_add]
          congr 1
          simp [polyDiffOp]
        rw [hadd_eq]
        exact S.add_mem hG_mem hpderiv_mem
      rw [hX_mul, dampedPoly_smul] at hsum_mem
      have h2γ : 2 * γ ≠ 0 := by positivity
      have hfinal := S.smul_mem (2 * γ)⁻¹ hsum_mem
      rwa [smul_smul, inv_mul_cancel₀ h2γ, one_smul] at hfinal

/-! ### Universality and characteristicness on compact domains -/

/-- **Universality of the Gaussian RBF kernel**: for any compact subset
`K : Set (EuclideanSpace ℝ (Fin d))` with nonempty interior and any bandwidth `σ > 0`, the
canonical feature map of `gaussianRBFKernelOn K σ` into its scalar RKHS is universal (its RKHS is
uniformly dense in `C(K, ℝ)`). -/
theorem isUniversalFeatureMap_gaussianRBFOn {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (hK_int : (interior K).Nonempty) {σ : ℝ} (hσ : 0 < σ) :
    IsUniversalFeatureMap
      (ScalarRKHS.featureMap (isPSDContinuousKernel_gaussianRBFOn K hσ))
      (ScalarRKHS.continuous_featureMap _) := by
  obtain ⟨x₀, hx₀⟩ := hK_int
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  have hball_K : Metric.ball x₀ r ⊆ K := hball.trans interior_subset
  set γ : ℝ := (2 * σ)⁻¹
  have hγ : 0 < γ := by positivity
  let S : Submodule ℝ C(K, ℝ) :=
    (Submodule.span ℝ {f : C(K, ℝ) |
      ∃ z : K, ∀ x : K, f x = isotropicGaussianRBFKernel σ z.1 x.1}).topologicalClosure
  have hdamped_mem : ∀ P : MvPolynomial (Fin d) ℝ, dampedPoly K γ x₀ P ∈ S := by
    intro P
    rw [P.as_sum, dampedPoly_sum]
    refine S.sum_mem fun s hs ↦ ?_
    have hmon : MvPolynomial.monomial s (P.coeff s) =
        (P.coeff s) • MvPolynomial.monomial s (1 : ℝ) := by
      simp [MvPolynomial.smul_monomial]
    rw [hmon, dampedPoly_smul]
    exact S.smul_mem _ (dampedPoly_mem_closure K hσ x₀ hball_K P.totalDegree s
      (MvPolynomial.le_totalDegree hs) x₀ (Metric.mem_ball_self hr))
  let φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] C(K, ℝ) :=
    MvPolynomial.aeval fun j : Fin d ↦
      ⟨fun x : K ↦ x.1 j - x₀ j,
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp
          continuous_subtype_val).sub continuous_const⟩
  have hφ_eval : ∀ (Q : MvPolynomial (Fin d) ℝ) (x : K),
      φ Q x = MvPolynomial.eval (fun j ↦ x.1 j - x₀ j) Q := by
    intro Q x
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [φ, hp]
  let A : Subalgebra ℝ C(K, ℝ) := φ.range
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    have hxy' : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    have hcoord : ∃ j : Fin d, x.1 j ≠ y.1 j := by
      by_contra hforall
      push Not at hforall
      exact hxy' (PiLp.ext hforall)
    obtain ⟨j, hj⟩ := hcoord
    refine ⟨⇑(φ (MvPolynomial.X j)),
      ⟨φ (MvPolynomial.X j), AlgHom.mem_range_self φ (MvPolynomial.X j), rfl⟩, ?_⟩
    simp only [φ, MvPolynomial.aeval_X, ContinuousMap.coe_mk]
    intro heq
    apply hj
    linarith
  have hS_closed : IsClosed (S : Set C(K, ℝ)) := Submodule.isClosed_topologicalClosure _
  have hS_top : ∀ g : C(K, ℝ), g ∈ S := by
    intro g
    suffices g ∈ closure (S : Set C(K, ℝ)) by simpa [hS_closed.closure_eq] using this
    rw [Metric.mem_closure_iff]
    intro ε hε
    let w : C(K, ℝ) :=
      ⟨fun x : K ↦ Real.exp (-γ * ‖x.1 - x₀‖ ^ 2),
        Real.continuous_exp.comp
          (continuous_const.mul ((continuous_subtype_val.sub continuous_const).norm.pow 2))⟩
    let wInv : C(K, ℝ) :=
      ⟨fun x : K ↦ (Real.exp (-γ * ‖x.1 - x₀‖ ^ 2))⁻¹,
        Continuous.inv₀ w.continuous fun x ↦ (Real.exp_pos _).ne'⟩
    obtain ⟨⟨q, ⟨P, rfl⟩⟩, hq_dist⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        A hA_sep (wInv * g) ε hε
    have hwq_eq : w * φ P = dampedPoly K γ x₀ P := by
      ext x
      simp only [w, dampedPoly, ContinuousMap.coe_mul, ContinuousMap.coe_mk, Pi.mul_apply,
        hφ_eval P x]
    refine ⟨w * φ P, hwq_eq ▸ hdamped_mem P, ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hwg : w * (wInv * g) = g := by
      ext x
      simp only [w, wInv, ContinuousMap.coe_mul, ContinuousMap.coe_mk, Pi.mul_apply]
      rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro x
      simp only [w, ContinuousMap.coe_mk, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (sq_nonneg _)
    have hsub : w * φ P - g = w * (φ P - wInv * g) := by
      rw [mul_sub, hwg]
    calc
      ‖w * φ P - g‖ = ‖w * (φ P - wInv * g)‖ := by rw [hsub]
      _ ≤ ‖w‖ * ‖φ P - wInv * g‖ := norm_mul_le _ _
      _ ≤ 1 * ‖φ P - wInv * g‖ := mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _)
      _ = ‖φ P - wInv * g‖ := one_mul _
      _ < ε := hq_dist
  rw [isUniversalFeatureMap_iff]
  intro g ε hε
  have hg_mem : g ∈ (Submodule.span ℝ {f : C(K, ℝ) |
      ∃ z : K, ∀ x : K, f x = isotropicGaussianRBFKernel σ z.1 x.1} :
      Submodule ℝ C(K, ℝ)).closure :=
    hS_top g
  obtain ⟨f, hf_span, hf_dist⟩ := Metric.mem_closure_iff.mp hg_mem ε hε
  let hk := isPSDContinuousKernel_gaussianRBFOn K hσ
  let Φ := ScalarRKHS.featureMap hk
  have hspan_range : ∀ h ∈ Submodule.span ℝ {f : C(K, ℝ) |
      ∃ z : K, ∀ x : K, f x = isotropicGaussianRBFKernel σ z.1 x.1},
      ∃ v : ScalarRKHS hk, ∀ x : K, ⟪v, Φ x⟫_ℝ = h x := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨z, hz⟩ := hh
      refine ⟨Φ z, fun x ↦ ?_⟩
      rw [ScalarRKHS.inner_featureMap hk z x, gaussianRBFKernelOn_def, hz x]
    | zero => exact ⟨0, fun x ↦ by simp⟩
    | add h₁ h₂ _ _ ih₁ ih₂ =>
      obtain ⟨v₁, hv₁⟩ := ih₁
      obtain ⟨v₂, hv₂⟩ := ih₂
      exact ⟨v₁ + v₂, fun x ↦ by simp [inner_add_left, hv₁ x, hv₂ x]⟩
    | smul c h _ ih =>
      obtain ⟨v, hv⟩ := ih
      exact ⟨c • v, fun x ↦ by simp [real_inner_smul_left, hv x]⟩
  obtain ⟨v, hv⟩ := hspan_range f hf_span
  refine ⟨v, fun x ↦ ?_⟩
  rw [hv x]
  have hle := ContinuousMap.norm_coe_le_norm (f - g) x
  rw [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm, dist_comm] at hle
  exact hle.trans_lt hf_dist

/-- **Characteristicness of the Gaussian RBF kernel**: on any compact subset
`K : Set (EuclideanSpace ℝ (Fin d))` with nonempty interior and for any bandwidth `σ > 0`, the
canonical feature map of `gaussianRBFKernelOn K σ` is characteristic (its kernel mean embedding is
injective on `ProbabilityMeasure K`). -/
theorem isCharacteristicFeatureMap_gaussianRBFOn {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (hK_int : (interior K).Nonempty) {σ : ℝ} (hσ : 0 < σ) :
    IsCharacteristicFeatureMap
      (ScalarRKHS.featureMap (isPSDContinuousKernel_gaussianRBFOn K hσ)) :=
  (isUniversalFeatureMap_gaussianRBFOn K hK_int hσ).isCharacteristicFeatureMap
    (ScalarRKHS.continuous_featureMap _)

/-- Characteristicness of `gaussianRBFKernelOn K σ` stated directly from `IsCompact K`. -/
theorem isCharacteristicFeatureMap_gaussianRBFOn_of_isCompact {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hK_int : (interior K).Nonempty) {σ : ℝ} (hσ : 0 < σ) :
    IsCharacteristicFeatureMap
      (ScalarRKHS.featureMap (isPSDContinuousKernel_gaussianRBFOn K hσ)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact isCharacteristicFeatureMap_gaussianRBFOn K hK_int hσ

/-! ### Specialization to closed Euclidean hypercubes `[0, T]^d` -/

/-- The closed `d`-dimensional Euclidean hypercube `[0, T]^d` inside `EuclideanSpace ℝ (Fin d)`,
realized as the preimage of `Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) T)` under
`WithLp.equiv 2 (Fin d → ℝ)`. -/
def euclideanHypercube (d : ℕ) (T : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.equiv 2 (Fin d → ℝ) ⁻¹' Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) T)

theorem mem_euclideanHypercube_iff {d : ℕ} {T : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanHypercube d T ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) T := by
  simp only [euclideanHypercube, Set.mem_preimage, Set.mem_univ_pi, WithLp.equiv_apply]

theorem euclideanHypercube_eq_image (d : ℕ) (T : ℝ) :
    euclideanHypercube d T =
      (WithLp.equiv 2 (Fin d → ℝ)).symm ''
        Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) T) :=
  ((WithLp.equiv 2 (Fin d → ℝ)).image_symm_eq_preimage _).symm

theorem euclideanHypercube_eq_setOf (d : ℕ) (T : ℝ) :
    euclideanHypercube d T =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) T} := by
  ext x
  exact mem_euclideanHypercube_iff

/-- Compactness of `euclideanHypercube d T` as a `CompactSpace` instance. -/
instance instCompactSpaceEuclideanHypercube (d : ℕ) (T : ℝ) :
    CompactSpace (euclideanHypercube d T) :=
  isCompact_iff_compactSpace.mp <|
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The closed hypercube `euclideanHypercube d T` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_euclideanHypercube (d : ℕ) (T : ℝ) : IsCompact (euclideanHypercube d T) :=
  isCompact_iff_compactSpace.mpr (instCompactSpaceEuclideanHypercube d T)

/-- For `T > 0`, the closed hypercube `euclideanHypercube d T` has nonempty interior (containing the
midpoint `(T / 2, ..., T / 2)`). -/
theorem nonempty_interior_euclideanHypercube (d : ℕ) {T : ℝ} (hT : 0 < T) :
    (interior (euclideanHypercube d T)).Nonempty := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    e ⁻¹' Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) T)
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage e.continuous
  have hU_sub : U ⊆ euclideanHypercube d T :=
    Set.preimage_mono (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self)
  refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ T / 2), interior_maximal hU_sub hU_open ?_⟩
  simp only [U, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_true_left]
  intro _
  exact ⟨half_pos hT, half_lt_self hT⟩

/-- Universality of the Gaussian RBF kernel on the closed `d`-dimensional hypercube `[0, T]^d`
for any `T > 0` and `σ > 0` (including the planar domain `[0, T]^2` when `d = 2`). -/
theorem isUniversalFeatureMap_gaussianRBF_hypercube {d : ℕ} {T : ℝ} (hT : 0 < T)
    {σ : ℝ} (hσ : 0 < σ) :
    IsUniversalFeatureMap
      (ScalarRKHS.featureMap (isPSDContinuousKernel_gaussianRBFOn (euclideanHypercube d T) hσ))
      (ScalarRKHS.continuous_featureMap _) :=
  isUniversalFeatureMap_gaussianRBFOn (euclideanHypercube d T)
    (nonempty_interior_euclideanHypercube d hT) hσ

/-- Characteristicness of the Gaussian RBF kernel on the closed `d`-dimensional hypercube
`[0, T]^d` for any `T > 0` and `σ > 0` (including the planar domain `[0, T]^2` when `d = 2`). -/
theorem isCharacteristicFeatureMap_gaussianRBF_hypercube {d : ℕ} {T : ℝ} (hT : 0 < T)
    {σ : ℝ} (hσ : 0 < σ) :
    IsCharacteristicFeatureMap
      (ScalarRKHS.featureMap (isPSDContinuousKernel_gaussianRBFOn (euclideanHypercube d T) hσ)) :=
  isCharacteristicFeatureMap_gaussianRBFOn (euclideanHypercube d T)
    (nonempty_interior_euclideanHypercube d hT) hσ

/-! ### Negative bandwidth sharpness witness -/

/-- For any dimension `d ≥ 1` and any negative bandwidth `σ < 0`,
`isotropicGaussianRBFKernel σ` fails to be positive semidefinite: evaluating on `{0, e₀}` with
weights `(1, -1)` gives `2 - 2 exp(-1 / (2σ)) < 0`. -/
theorem not_isPSDContinuousKernel_gaussianRBF_of_neg {d : ℕ} (hd : 0 < d)
    {σ : ℝ} (hσ : σ < 0) :
    ¬ IsPSDContinuousKernel (isotropicGaussianRBFKernel (d := d) σ) := by
  intro hk
  let i₀ : Fin d := ⟨0, hd⟩
  let x : Fin 2 → EuclideanSpace ℝ (Fin d) := ![0, EuclideanSpace.single i₀ (1 : ℝ)]
  let c : Fin 2 → ℝ := ![1, -1]
  have hquad := hk.posSemidef 2 x c
  have hnorm00 : ‖(0 : EuclideanSpace ℝ (Fin d)) - 0‖ = 0 := by simp
  have hnorm11 : ‖EuclideanSpace.single i₀ (1 : ℝ) - EuclideanSpace.single i₀ (1 : ℝ)‖ = 0 := by
    simp
  have hnorm01 : ‖(0 : EuclideanSpace ℝ (Fin d)) - EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by
    rw [zero_sub, norm_neg, PiLp.norm_single, norm_one]
  have hnorm10 : ‖EuclideanSpace.single i₀ (1 : ℝ) - (0 : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    rw [sub_zero, PiLp.norm_single, norm_one]
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, c i * c j * isotropicGaussianRBFKernel σ (x i) (x j)) =
      2 - 2 * Real.exp (-1 / (2 * σ)) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, x, c, isotropicGaussianRBFKernel_def, hnorm00, hnorm11, hnorm01,
      hnorm10]
    norm_num
    ring
  rw [hsum] at hquad
  have harg_pos : 0 < -1 / (2 * σ) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hexp_gt : 1 < Real.exp (-1 / (2 * σ)) := by
    linarith [Real.add_one_lt_exp harg_pos.ne']
  linarith

/-- Sharpness witness for positive bandwidth: for `d = 1` and `σ = -1`,
`isotropicGaussianRBFKernel (-1)` is not a positive semidefinite kernel. -/
theorem not_isPSDContinuousKernel_gaussianRBF_neg :
    ¬ IsPSDContinuousKernel (isotropicGaussianRBFKernel (d := 1) (-1)) :=
  not_isPSDContinuousKernel_gaussianRBF_of_neg Nat.one_pos (by norm_num)

end PaperLib.ProbabilityTheory

end
