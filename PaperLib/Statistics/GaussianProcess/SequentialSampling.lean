module

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.GaussianProcess.Defs
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLawExists
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Canonical GP Posterior Path Laws, Sequential Conditioning, and Truncated Sampling

Canonical projective-limit Gaussian process posterior laws, finite-batch pushforwards, sequential
Markov-kernel Gaussian conditioning across finite batch sequences (including singular repeated query
collapse), zero-cross-covariance box factorization, full-support asymptotic coverage for symmetric
interval-truncated Gaussians, and correlated box-truncation non-factorization:

1. **Canonical posterior law & truncated Gaussian measures (`ProbabilityTheory.gpPosteriorLaw`,
   `ProbabilityTheory.truncatedGaussianReal`, `ProbabilityTheory.euclideanBox`,
   `ProbabilityTheory.boxTruncatedGaussian`)**: projective-limit realization of
   $\mathcal{GP}(\mu_{Z, \lambda, Y}, k_{Z, \lambda})$ on `X → ℝ` together with symmetric
   interval-truncated univariate Gaussian measures and box-truncated multivariate Gaussians.
2. **Sequential Gaussian conditioning & singular collapse**: finite-batch evaluation pushforwards,
   two-batch and inductive $L$-batch Markov-kernel conditioning via generalized Schur complements
   and Moore–Penrose pseudoinverses, Dirac collapse at repeated query batches $Z_2 = Z_1$, and
   product factorization of box-truncated Gaussians under vanishing cross-covariance.
3. **Truncated coverage & correlated non-factorization**: full interval support, strictly positive
   ball hitting probability $p_{\mathrm{in}} > 0$, asymptotic sample convergence to probability $1$,
   explicit i.i.d. infinite-product realization, and strict first-marginal elevation showing that
   joint box truncation of a correlated bivariate Gaussian never equals a Markov composition
   product of stepwise interval-truncated kernels.

## Main declarations

* `ProbabilityTheory.isCovarianceKernel_gpRegCov`, `ProbabilityTheory.gpPosteriorLaw`,
  `ProbabilityTheory.truncatedGaussianRealIcc`, `ProbabilityTheory.truncatedGaussianReal`,
  `ProbabilityTheory.euclideanBox`, `ProbabilityTheory.boxTruncatedGaussian`,
  `ProbabilityTheory.seqGaussianProcessBatchKernelStep`,
  `ProbabilityTheory.seqGaussianProcessBatchLaw`,
  `ProbabilityTheory.seqGaussianBatchKernelStep`, `ProbabilityTheory.seqGaussianBatchLaw`.
* `ProbabilityTheory.posSemidef_batchCov_of_isCovarianceKernel`,
  `ProbabilityTheory.map_batchEval_gaussianProcessLaw`,
  `ProbabilityTheory.map_batchEval_gpPosteriorLaw`,
  `ProbabilityTheory.map_twoBatch_gaussianProcessLaw_eq_compProd`,
  `ProbabilityTheory.map_twoBatch_gpPosteriorLaw_eq_compProd`,
  `ProbabilityTheory.condDistrib_twoBatch_gaussianProcessLaw`,
  `ProbabilityTheory.condDistrib_twoBatch_gpPosteriorLaw`,
  `ProbabilityTheory.map_seqBatch_gaussianProcessLaw_eq_seqGaussianProcessBatchLaw`,
  `ProbabilityTheory.map_seqBatch_gpPosteriorLaw_eq_seqGaussianBatchLaw`,
  `ProbabilityTheory.gaussianCondCov_fromBlocks_repeat_eq_zero`,
  `ProbabilityTheory.gaussianCondCov_repeat_eq_zero`,
  `ProbabilityTheory.gaussianCondKernel_fromBlocks_repeat_eq_dirac`,
  `ProbabilityTheory.gaussianCondKernel_repeat_eq_dirac`,
  `ProbabilityTheory.ae_gaussianCondKernel_fromBlocks_repeat_eq_dirac`,
  `ProbabilityTheory.ae_gaussianCondKernel_repeat_eq_dirac`,
  `ProbabilityTheory.map_boxTruncatedGaussian_sumEquivProd_of_submatrix_eq_zero`,
  `ProbabilityTheory.map_boxTruncatedGaussian_sumEquivProd_of_cov_eq_zero`.
* `ProbabilityTheory.isProbabilityMeasure_truncatedGaussianRealIcc`,
  `ProbabilityTheory.isProbabilityMeasure_truncatedGaussianReal`,
  `ProbabilityTheory.truncatedGaussianRealIcc_ball_pos`,
  `ProbabilityTheory.truncatedGaussianReal_ball_pos`,
  `ProbabilityTheory.tendsto_measureReal_exists_lt_truncatedGaussianRealIcc`,
  `ProbabilityTheory.tendsto_measureReal_exists_lt_truncatedGaussianReal`,
  `ProbabilityTheory.exists_iid_truncatedGaussianReal_tendsto`,
  `ProbabilityTheory.measureReal_fst_boxTruncatedGaussian_gt`,
  `ProbabilityTheory.not_boxTruncatedGaussian_eq_compProd`,
  `ProbabilityTheory.exists_nontrivial_boxTruncatedGaussian_nonfactorization`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Canonical GP posterior laws and truncated Gaussian measures -/

section CanonicalPosteriorAndTruncatedDefs

variable {X ι : Type*}

/-- Every GP posterior covariance kernel $k_{Z, \lambda}$ of a positive-semidefinite kernel $k$
with $\lambda \neq 0$ satisfies `IsCovarianceKernel`. -/
theorem isCovarianceKernel_gpRegCov [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0) :
    IsCovarianceKernel (gpRegCov k Z lam) := fun I ↦ by
  have heq : (Matrix.of fun i j : I ↦ gpRegCov k Z lam i j) =
      gpRegBatchCov k Z lam Subtype.val Subtype.val := rfl
  exact heq ▸ posSemidef_gpRegBatchCov hk Z hlam Subtype.val

/-- Canonical projective-limit Gaussian process posterior law on `X → ℝ` with mean
$\mu_{Z, \lambda, Y}$ and covariance kernel $k_{Z, \lambda}$. -/
@[expose]
noncomputable def gpPosteriorLaw [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (Y : ι → ℝ) : Measure (X → ℝ) :=
  gaussianProcessLaw (gpRegMean k Z lam Y) (gpRegCov k Z lam)
    (isCovarianceKernel_gpRegCov hk Z hlam)

/-- Unfolding identity for `ProbabilityTheory.gpPosteriorLaw`. -/
theorem gpPosteriorLaw_def [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (Y : ι → ℝ) :
    gpPosteriorLaw k hk Z hlam Y =
      gaussianProcessLaw (gpRegMean k Z lam Y) (gpRegCov k Z lam)
        (isCovarianceKernel_gpRegCov hk Z hlam) := rfl

/-- `gpPosteriorLaw` is a probability measure on `X → ℝ`. -/
instance instIsProbabilityMeasureGpPosteriorLaw [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (Y : ι → ℝ) : IsProbabilityMeasure (gpPosteriorLaw k hk Z hlam Y) :=
  instIsProbabilityMeasureGaussianProcessLaw _ _ _

/-- One-dimensional marginal pushforward of `gpPosteriorLaw` at `x : X`. -/
@[simp]
theorem map_eval_gpPosteriorLaw [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (Y : ι → ℝ) (x : X) :
    (gpPosteriorLaw k hk Z hlam Y).map (fun g : X → ℝ ↦ g x) =
      gaussianReal (gpRegMean k Z lam Y x) (gpRegVar k Z lam x).toNNReal := by
  rw [gpPosteriorLaw_def, map_eval_gaussianProcessLaw, gpRegVar_def]

/-- Coordinate expectation under `gpPosteriorLaw` equals `gpRegMean`. -/
@[simp]
theorem integral_eval_gpPosteriorLaw [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (Y : ι → ℝ) (x : X) :
    ∫ g : X → ℝ, g x ∂gpPosteriorLaw k hk Z hlam Y = gpRegMean k Z lam Y x := by
  rw [gpPosteriorLaw_def, integral_eval_gaussianProcessLaw]

/-- Coordinate covariance under `gpPosteriorLaw` equals `gpRegCov`. -/
@[simp]
theorem covariance_eval_gpPosteriorLaw [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (Y : ι → ℝ) (x x' : X) :
    cov[fun g : X → ℝ ↦ g x, fun g : X → ℝ ↦ g x'; gpPosteriorLaw k hk Z hlam Y] =
      gpRegCov k Z lam x x' := by
  rw [gpPosteriorLaw_def, covariance_eval_gaussianProcessLaw]

/-- Interval-truncated univariate Gaussian measure $\mathcal{N}(m, v)[\,\cdot \mid [a, b]]$.
When $[a, b]$ has positive $\mathcal{N}(m, v)$-measure (e.g. $a < b$ with $v \neq 0$, or
$m \in [a, b]$ with $v = 0$), this is a probability measure; otherwise it is the zero measure. -/
@[expose]
noncomputable def truncatedGaussianRealIcc (m : ℝ) (v : ℝ≥0) (a b : ℝ) : Measure ℝ :=
  (gaussianReal m v)[|Set.Icc a b]

/-- Unfolding identity for `ProbabilityTheory.truncatedGaussianRealIcc`. -/
theorem truncatedGaussianRealIcc_def (m : ℝ) (v : ℝ≥0) (a b : ℝ) :
    truncatedGaussianRealIcc m v a b = (gaussianReal m v)[|Set.Icc a b] := rfl

/-- At zero variance and `m ∈ [a, b]`, `truncatedGaussianRealIcc m 0 a b` collapses to
`Measure.dirac m`. -/
theorem truncatedGaussianRealIcc_zero_var {m a b : ℝ} (hm : m ∈ Set.Icc a b) :
    truncatedGaussianRealIcc m 0 a b = Measure.dirac m := by
  rw [truncatedGaussianRealIcc_def, gaussianReal_zero_var]
  ext s hs
  rw [cond_apply measurableSet_Icc]
  have h1 : Measure.dirac m (Set.Icc a b) = 1 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_of_mem hm, Pi.one_apply]
  rw [h1, inv_one, one_mul, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ (measurableSet_Icc.inter hs)]
  by_cases hsm : m ∈ s
  · simp [hm, hsm]
  · simp [hsm]

/-- Symmetric interval-truncated Gaussian measure
$\nu^{\mathrm{trunc}}_{m, s, r} = \mathcal{N}(m, s^2)[\,\cdot \mid [m - r, m + r]]$.
When $[m - r, m + r]$ has positive $\mathcal{N}(m, s^2)$-measure (e.g. $r > 0$, or $s = 0$ and
$r \ge 0$), this is a probability measure; otherwise it is the zero measure. -/
@[expose]
noncomputable def truncatedGaussianReal (m s r : ℝ) : Measure ℝ :=
  truncatedGaussianRealIcc m ⟨s ^ 2, sq_nonneg s⟩ (m - r) (m + r)

/-- Unfolding identity for `ProbabilityTheory.truncatedGaussianReal`. -/
theorem truncatedGaussianReal_def (m s r : ℝ) :
    truncatedGaussianReal m s r =
      (gaussianReal m ⟨s ^ 2, sq_nonneg s⟩)[|Set.Icc (m - r) (m + r)] := rfl

/-- Specialization identity expressing `truncatedGaussianReal` via `truncatedGaussianRealIcc`. -/
theorem truncatedGaussianReal_eq_truncatedGaussianRealIcc (m s r : ℝ) :
    truncatedGaussianReal m s r =
      truncatedGaussianRealIcc m ⟨s ^ 2, sq_nonneg s⟩ (m - r) (m + r) := rfl

/-- At zero standard deviation and nonnegative half-width, `truncatedGaussianReal` collapses to
the point mass `Measure.dirac m`. -/
@[simp, grind =]
theorem truncatedGaussianReal_zero_std (m : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    truncatedGaussianReal m 0 r = Measure.dirac m := by
  have hm : m ∈ Set.Icc (m - r) (m + r) := ⟨by linarith, by linarith⟩
  have hv : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = (0 : ℝ≥0) := by ext; simp
  rw [truncatedGaussianReal_eq_truncatedGaussianRealIcc, hv]
  exact truncatedGaussianRealIcc_zero_var hm

/-- Axis-aligned closed box $\prod_{i \in \kappa} [l_i, u_i]$ in `EuclideanSpace ℝ κ`. -/
@[expose]
def euclideanBox {κ : Type*} (l u : κ → ℝ) : Set (EuclideanSpace ℝ κ) :=
  {x : EuclideanSpace ℝ κ | ∀ i, l i ≤ x.ofLp i ∧ x.ofLp i ≤ u i}

/-- Unfolding identity for `ProbabilityTheory.euclideanBox`. -/
theorem euclideanBox_def {κ : Type*} (l u : κ → ℝ) :
    euclideanBox l u = {x : EuclideanSpace ℝ κ | ∀ i, l i ≤ x.ofLp i ∧ x.ofLp i ≤ u i} := rfl

/-- Coordinatewise membership characterization of `ProbabilityTheory.euclideanBox`. -/
@[simp]
lemma mem_euclideanBox_iff {κ : Type*} {l u : κ → ℝ} {x : EuclideanSpace ℝ κ} :
    x ∈ euclideanBox l u ↔ ∀ i, l i ≤ x.ofLp i ∧ x.ofLp i ≤ u i := Iff.rfl

/-- Measurability of `ProbabilityTheory.euclideanBox` for countable index types. -/
theorem measurableSet_euclideanBox {κ : Type*} [Countable κ] (l u : κ → ℝ) :
    MeasurableSet (euclideanBox l u) := by
  rw [show euclideanBox l u = ⋂ i : κ, {x : EuclideanSpace ℝ κ | l i ≤ x.ofLp i ∧ x.ofLp i ≤ u i}
    from by ext x; simp]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ κ ↦ x.ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact measurableSet_Icc.preimage hcont.measurable

/-- Splitting a sum-indexed `euclideanBox` across `EuclideanSpace.sumEquivProd`. -/
theorem preimage_sumEquivProd_euclideanBox {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (l₁ u₁ : κ₁ → ℝ) (l₂ u₂ : κ₂ → ℝ) :
    EuclideanSpace.sumEquivProd ⁻¹' (euclideanBox l₁ u₁ ×ˢ euclideanBox l₂ u₂) =
      euclideanBox (Sum.elim l₁ l₂) (Sum.elim u₁ u₂) := by
  refine Set.ext fun x ↦ ?_
  simp only [Set.mem_preimage, Set.mem_prod, mem_euclideanBox_iff, Sum.forall]
  rfl

/-- Box-truncated multivariate Gaussian measure
$\mathcal{N}_B(m, S) = \mathcal{N}(m, S)[\,\cdot \mid B]$ over `euclideanBox l u`.
This is a probability measure whenever the box has positive Gaussian measure, and the zero measure
otherwise. -/
@[expose]
noncomputable def boxTruncatedGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (l u : κ → ℝ) :
    Measure (EuclideanSpace ℝ κ) :=
  (multivariateGaussian m S)[|euclideanBox l u]

/-- Unfolding identity for `ProbabilityTheory.boxTruncatedGaussian`. -/
theorem boxTruncatedGaussian_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (l u : κ → ℝ) :
    boxTruncatedGaussian m S l u = (multivariateGaussian m S)[|euclideanBox l u] := rfl

/-- When `euclideanBox l u` has positive Gaussian measure, `boxTruncatedGaussian` is a probability
measure. -/
theorem isProbabilityMeasure_boxTruncatedGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : EuclideanSpace ℝ κ} {S : Matrix κ κ ℝ} {l u : κ → ℝ}
    (hc : multivariateGaussian m S (euclideanBox l u) ≠ 0) :
    IsProbabilityMeasure (boxTruncatedGaussian m S l u) :=
  cond_isProbabilityMeasure hc

/-- Every draw from `boxTruncatedGaussian` lies inside `euclideanBox l u` almost surely. -/
theorem ae_mem_euclideanBox_boxTruncatedGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (l u : κ → ℝ) :
    ∀ᵐ x ∂boxTruncatedGaussian m S l u, x ∈ euclideanBox l u :=
  ae_cond_mem (measurableSet_euclideanBox l u)

end CanonicalPosteriorAndTruncatedDefs

/-! ### Sequential conditioning equivalence, singular collapse, and box factorization -/

section SequentialConditioning

variable {X ι : Type*}

private lemma measurable_toLp_of_eval {α κ : Type*} [MeasurableSpace α] [Finite κ]
    {f : α → κ → ℝ} (hf : ∀ i, Measurable (fun a ↦ f a i)) :
    Measurable (fun a ↦ WithLp.toLp 2 (f a)) := by
  have : Fintype κ := Fintype.ofFinite κ
  exact (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hf)

private lemma cond_prod_eq_prod_cond {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : Set α) (t : Set β) :
    (μ.prod ν)[|s ×ˢ t] = (μ[|s]).prod (ν[|t]) := by
  by_cases hμs : μ s = 0
  · have hprod : (μ.prod ν) (s ×ˢ t) = 0 := by rw [Measure.prod_prod, hμs, zero_mul]
    rw [cond_eq_zero_of_meas_eq_zero hprod, cond_eq_zero_of_meas_eq_zero hμs, Measure.zero_prod]
  by_cases hνt : ν t = 0
  · have hprod : (μ.prod ν) (s ×ˢ t) = 0 := by rw [Measure.prod_prod, hνt, mul_zero]
    rw [cond_eq_zero_of_meas_eq_zero hprod, cond_eq_zero_of_meas_eq_zero hνt, Measure.prod_zero]
  rw [cond, cond, cond, Measure.prod_prod,
    ENNReal.mul_inv (Or.inl hμs) (Or.inl (measure_ne_top μ s)), ← Measure.prod_restrict,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

private lemma cond_map_of_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f)[|s] = (μ[|f ⁻¹' s]).map f := by
  ext t ht
  rw [cond_apply hs, Measure.map_apply hf hs, Measure.map_apply hf (hs.inter ht),
    Set.preimage_inter, ← cond_apply (hs.preimage hf), Measure.map_apply hf ht]

private lemma compProd_map_comap_equiv {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [SFinite μ] (κ : Kernel α γ) [IsSFiniteKernel κ]
    (e : α ≃ᵐ β) :
    (μ.map e) ⊗ₘ (κ.comap e.symm e.symm.measurable) = (μ ⊗ₘ κ).map (Prod.map e id) := by
  ext s hs
  have hmeas_prod : Measurable (Prod.map (e : α → β) (id : γ → γ)) :=
    e.measurable.prodMap measurable_id
  rw [Measure.compProd_apply hs, Measure.map_apply hmeas_prod hs,
    Measure.compProd_apply (hs.preimage hmeas_prod),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e.measurable]
  refine lintegral_congr fun a ↦ ?_
  simp only [Kernel.comap_apply, e.symm_apply_apply]
  congr 1

/-- **Finite-batch marginal pushforward**: for every finite test batch $Z_\star \in X^\kappa$
(possibly with repeated query locations), pushing `gpPosteriorLaw` forward along batch
evaluation recovers $\mathcal{N}(\mu_{Z, \lambda, Y}(Z_\star),
\Sigma_{Z, \lambda}(Z_\star, Z_\star))$. -/
theorem map_batchEval_gpPosteriorLaw [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ}
    (hlam : lam ≠ 0) (Y : ι → ℝ) (Z_star : κ → X) :
    (gpPosteriorLaw k hk Z hlam Y).map (fun g : X → ℝ ↦ WithLp.toLp 2 (fun i ↦ g (Z_star i))) =
      multivariateGaussian (WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z_star))
        (gpRegBatchCov k Z lam Z_star Z_star) := by
  classical
  let I : Finset X := Finset.univ.image Z_star
  let idx : κ → I := fun i ↦ ⟨Z_star i, Finset.mem_image_of_mem Z_star (Finset.mem_univ i)⟩
  let f₁ : (X → ℝ) → EuclideanSpace ℝ I := fun g ↦ WithLp.toLp 2 (I.restrict g)
  let f₂ : EuclideanSpace ℝ I → EuclideanSpace ℝ κ := fun u ↦ WithLp.toLp 2 (fun i ↦ u (idx i))
  have hm_toLp : Measurable (WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) :=
    (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable
  have hm₁ : Measurable f₁ := hm_toLp.comp (Finset.measurable_restrict I)
  have hm₂ : Measurable f₂ :=
    measurable_toLp_of_eval fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (idx i)).continuous.measurable
  have hcomp : (fun g : X → ℝ ↦ WithLp.toLp 2 (fun i ↦ g (Z_star i))) = f₂ ∘ f₁ := rfl
  rw [hcomp, ← Measure.map_map hm₂ hm₁]
  have hf₁_map : (gpPosteriorLaw k hk Z hlam Y).map f₁ =
      multivariateGaussian (WithLp.toLp 2 (I.restrict (gpRegMean k Z lam Y)))
        (Matrix.of fun a b : I ↦ gpRegCov k Z lam a b) := by
    have hf₁_split : f₁ = WithLp.toLp 2 ∘ I.restrict := rfl
    rw [hf₁_split, ← Measure.map_map hm_toLp (Finset.measurable_restrict I),
      gpPosteriorLaw_def, map_restrict_gaussianProcessLaw, gaussianProjectiveFamily_def,
      Measure.map_map hm_toLp (by fun_prop)]
    have hid : ((WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) ∘
        ⇑(MeasurableEquiv.toLp 2 (I → ℝ)).symm) = id := by
      ext u i; simp
    rw [hid, Measure.map_id]
  rw [hf₁_map]
  have hKI := isCovarianceKernel_gpRegCov hk Z hlam I
  have hmc := TauCeti.Probability.map_comp_multivariateGaussian
    (WithLp.toLp 2 (I.restrict (gpRegMean k Z lam Y))) hKI idx
  have hm_eq : (WithLp.toLp 2 fun i ↦ (WithLp.toLp 2 (I.restrict (gpRegMean k Z lam Y)))
      (idx i)) = WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z_star) := by
    ext i; simp [idx]
  have hcov_eq : (Matrix.of fun a b : I ↦ gpRegCov k Z lam a b).submatrix idx idx =
      gpRegBatchCov k Z lam Z_star Z_star := by
    ext i j; simp [idx]
  simpa only [f₂, hm_eq, hcov_eq] using hmc

/-- **Two-batch sequential conditioning factorization**: for any two batches $Z_1 \in X^{\kappa_1}$
and $Z_2 \in X^{\kappa_2}$, the joint pushforward of $(G_1, G_2)$ under `gpPosteriorLaw` equals the
Markov composition product of the marginal law $\mathcal{N}(\mu(Z_1), \Sigma(Z_1, Z_1))$ and the
generalized Schur-complement conditional Gaussian kernel `gaussianCondKernel`. -/
theorem map_twoBatch_gpPosteriorLaw_eq_compProd [Fintype ι] [DecidableEq ι]
    {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (Y : ι → ℝ) (Z₁ : κ₁ → X) (Z₂ : κ₂ → X) :
    let Z_rev : κ₂ ⊕ κ₁ → X := Sum.elim Z₂ Z₁
    let m_rev : EuclideanSpace ℝ (κ₂ ⊕ κ₁) := WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z_rev)
    let S_rev : Matrix (κ₂ ⊕ κ₁) (κ₂ ⊕ κ₁) ℝ := gpRegBatchCov k Z lam Z_rev Z_rev
    (gpPosteriorLaw k hk Z hlam Y).map
        (fun g : X → ℝ ↦
          (WithLp.toLp 2 (fun i ↦ g (Z₁ i)), WithLp.toLp 2 (fun j ↦ g (Z₂ j)))) =
      multivariateGaussian (WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z₁))
          (gpRegBatchCov k Z lam Z₁ Z₁) ⊗ₘ
        EuclideanSpace.gaussianCondKernel m_rev S_rev := by
  intro Z_rev m_rev S_rev
  let evalRev : (X → ℝ) → EuclideanSpace ℝ (κ₂ ⊕ κ₁) :=
    fun g ↦ WithLp.toLp 2 (fun p ↦ g (Z_rev p))
  let swapProd : EuclideanSpace ℝ (κ₂ ⊕ κ₁) → EuclideanSpace ℝ κ₁ × EuclideanSpace ℝ κ₂ :=
    fun u ↦ ((EuclideanSpace.sumEquivProd u).2, (EuclideanSpace.sumEquivProd u).1)
  have hm_eval : Measurable evalRev :=
    measurable_toLp_of_eval fun p ↦ measurable_pi_apply (Z_rev p)
  have hm_swap : Measurable swapProd := by fun_prop
  have hcomp : (fun g : X → ℝ ↦
      (WithLp.toLp 2 (fun i ↦ g (Z₁ i)), WithLp.toLp 2 (fun j ↦ g (Z₂ j)))) =
      swapProd ∘ evalRev := by
    ext g <;> simp [swapProd, evalRev, Z_rev]
  rw [hcomp, ← Measure.map_map hm_swap hm_eval, map_batchEval_gpPosteriorLaw]
  have hS_psd : S_rev.PosSemidef := posSemidef_gpRegBatchCov hk Z hlam Z_rev
  have hfact := EuclideanSpace.map_snd_fst_multivariateGaussian m_rev hS_psd
  have hm2 : (EuclideanSpace.sumEquivProd m_rev).2 =
      WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z₁) := by
    ext i; rfl
  have hS22 : S_rev.submatrix Sum.inr Sum.inr = gpRegBatchCov k Z lam Z₁ Z₁ := by
    ext i j; rfl
  simpa only [swapProd, hm2, hS22] using hfact

/-- **Regular conditional distribution identity**: under `gpPosteriorLaw`, the regular
conditional distribution of batch $G_2$ given batch $G_1$ agrees almost surely with
`EuclideanSpace.gaussianCondKernel`. -/
theorem condDistrib_twoBatch_gpPosteriorLaw [Fintype ι] [DecidableEq ι]
    {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (Y : ι → ℝ) (Z₁ : κ₁ → X) (Z₂ : κ₂ → X) :
    let Z_rev : κ₂ ⊕ κ₁ → X := Sum.elim Z₂ Z₁
    let m_rev : EuclideanSpace ℝ (κ₂ ⊕ κ₁) := WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z_rev)
    let S_rev : Matrix (κ₂ ⊕ κ₁) (κ₂ ⊕ κ₁) ℝ := gpRegBatchCov k Z lam Z_rev Z_rev
    let G₁ : (X → ℝ) → EuclideanSpace ℝ κ₁ := fun g ↦ WithLp.toLp 2 (fun i ↦ g (Z₁ i))
    let G₂ : (X → ℝ) → EuclideanSpace ℝ κ₂ := fun g ↦ WithLp.toLp 2 (fun j ↦ g (Z₂ j))
    condDistrib G₂ G₁ (gpPosteriorLaw k hk Z hlam Y) =ᵐ[(gpPosteriorLaw k hk Z hlam Y).map G₁]
      EuclideanSpace.gaussianCondKernel m_rev S_rev := by
  intro Z_rev m_rev S_rev G₁ G₂
  let evalRev : (X → ℝ) → EuclideanSpace ℝ (κ₂ ⊕ κ₁) :=
    fun g ↦ WithLp.toLp 2 (fun p ↦ g (Z_rev p))
  have hm_eval : Measurable evalRev :=
    measurable_toLp_of_eval fun p ↦ measurable_pi_apply (Z_rev p)
  have hLaw : HasLaw evalRev (multivariateGaussian m_rev S_rev) (gpPosteriorLaw k hk Z hlam Y) :=
    ⟨hm_eval.aemeasurable, map_batchEval_gpPosteriorLaw hk Z hlam Y Z_rev⟩
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian evalRev m_rev hLaw
    (posSemidef_gpRegBatchCov hk Z hlam Z_rev)
  have hG₁ : (fun g ↦ (EuclideanSpace.sumEquivProd (evalRev g)).2) = G₁ := by
    ext g i; rfl
  have hG₂ : (fun g ↦ (EuclideanSpace.sumEquivProd (evalRev g)).1) = G₂ := by
    ext g j; rfl
  simpa only [hG₁, hG₂] using hcd

/-- One-step conditional Gaussian Markov kernel from the first $n$ batches to batch $n$. -/
noncomputable def seqGaussianBatchKernelStep [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (k : X → X → ℝ) (Z : ι → X) (lam : ℝ)
    (Y : ι → ℝ) (n : ℕ) (Z_pref : Fin (n + 1) → κ → X) :
    Kernel (Fin n → EuclideanSpace ℝ κ) (EuclideanSpace ℝ κ) :=
  let Z_prev : (Fin n × κ) → X := fun p ↦ Z_pref p.1.castSucc p.2
  let Z_last : κ → X := Z_pref (Fin.last n)
  let Z_rev : (κ ⊕ (Fin n × κ)) → X := Sum.elim Z_last Z_prev
  let m : EuclideanSpace ℝ (κ ⊕ (Fin n × κ)) := WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z_rev)
  let S : Matrix (κ ⊕ (Fin n × κ)) (κ ⊕ (Fin n × κ)) ℝ := gpRegBatchCov k Z lam Z_rev Z_rev
  let e_inv : (Fin n → EuclideanSpace ℝ κ) → EuclideanSpace ℝ (Fin n × κ) :=
    fun f ↦ WithLp.toLp 2 (fun p ↦ (f p.1).ofLp p.2)
  have hm : Measurable e_inv :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n × κ ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun p ↦
        (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.measurable.comp (measurable_pi_apply p.1))
  (EuclideanSpace.gaussianCondKernel m S).comap e_inv hm

/-- `seqGaussianBatchKernelStep` is a Markov kernel. -/
instance instIsMarkovKernelSeqGaussianBatchKernelStep [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (k : X → X → ℝ) (Z : ι → X) (lam : ℝ)
    (Y : ι → ℝ) (n : ℕ) (Z_pref : Fin (n + 1) → κ → X) :
    IsMarkovKernel (seqGaussianBatchKernelStep k Z lam Y n Z_pref) := by
  dsimp only [seqGaussianBatchKernelStep]
  infer_instance

/-- Inductive Markov-chain Gaussian distribution on a sequence of $L$ finite batches
$Z_{\mathrm{seq}} : \mathrm{Fin}\, L \to \kappa \to X$. -/
noncomputable def seqGaussianBatchLaw [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (k : X → X → ℝ) (Z : ι → X) (lam : ℝ)
    (Y : ι → ℝ) : (L : ℕ) → (Fin L → κ → X) → Measure (Fin L → EuclideanSpace ℝ κ)
  | 0, _ => Measure.dirac Fin.elim0
  | n + 1, Z_pref =>
      let lawPrev := seqGaussianBatchLaw k Z lam Y n (fun j ↦ Z_pref j.castSucc)
      let kern := seqGaussianBatchKernelStep k Z lam Y n Z_pref
      (lawPrev ⊗ₘ kern).map (fun p ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ κ) p.1 p.2)

/-- `seqGaussianBatchLaw` is a probability measure for every sequence length $L$. -/
instance instIsProbabilityMeasureSeqGaussianBatchLaw [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (k : X → X → ℝ) (Z : ι → X) (lam : ℝ)
    (Y : ι → ℝ) : (L : ℕ) → (Z_seq : Fin L → κ → X) →
      IsProbabilityMeasure (seqGaussianBatchLaw k Z lam Y L Z_seq)
  | 0, _ => by dsimp only [seqGaussianBatchLaw]; infer_instance
  | n + 1, Z_seq => by
      dsimp only [seqGaussianBatchLaw]
      have : IsProbabilityMeasure
          (seqGaussianBatchLaw k Z lam Y n (fun j ↦ Z_seq j.castSucc)) :=
        instIsProbabilityMeasureSeqGaussianBatchLaw k Z lam Y n (fun j ↦ Z_seq j.castSucc)
      have hm_snoc : Measurable (fun p : (Fin n → EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ ↦
          Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ κ) p.1 p.2) := by
        refine (continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i).measurable
        · simp only [Fin.snoc_last]; exact continuous_snd
        · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst
      exact (Measure.isProbabilityMeasure_map_iff hm_snoc.aemeasurable).mpr inferInstance

private def flatSeqEquiv (n : ℕ) (κ : Type*) [Fintype κ] :
    EuclideanSpace ℝ (Fin n × κ) ≃ᵐ (Fin n → EuclideanSpace ℝ κ) where
  toFun u j := WithLp.toLp 2 (fun i ↦ u.ofLp (j, i))
  invFun f := WithLp.toLp 2 (fun p ↦ (f p.1).ofLp p.2)
  left_inv u := by ext ⟨j, i⟩; rfl
  right_inv f := by ext j i; rfl
  measurable_toFun := measurable_pi_iff.mpr fun j ↦
    measurable_toLp_of_eval fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (j, i)).continuous.measurable
  measurable_invFun := measurable_toLp_of_eval fun p ↦
    (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.measurable.comp (measurable_pi_apply p.1)

/-- **Inductive $L$-batch sequential conditioning equivalence**: for any sequence of $L$ finite
query batches $Z_{\mathrm{seq}} : \mathrm{Fin}\, L \to \kappa \to X$, the joint evaluation law
under `gpPosteriorLaw` coincides identically with `seqGaussianBatchLaw`. -/
theorem map_seqBatch_gpPosteriorLaw_eq_seqGaussianBatchLaw [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0) (Y : ι → ℝ) :
    ∀ (L : ℕ) (Z_seq : Fin L → κ → X),
      (gpPosteriorLaw k hk Z hlam Y).map
          (fun g : X → ℝ ↦ fun j : Fin L ↦ WithLp.toLp 2 (fun i ↦ g (Z_seq j i))) =
        seqGaussianBatchLaw k Z lam Y L Z_seq
  | 0, Z_seq => by
      have huniq : (fun g : X → ℝ ↦ fun j : Fin 0 ↦ WithLp.toLp 2 (fun i ↦ g (Z_seq j i))) =
          fun _ ↦ (Fin.elim0 : Fin 0 → EuclideanSpace ℝ κ) := by
        ext g j; exact Fin.elim0 j
      rw [huniq, Measure.map_const, measure_univ, one_smul]
      rfl
  | n + 1, Z_seq => by
      have ih := map_seqBatch_gpPosteriorLaw_eq_seqGaussianBatchLaw hk Z hlam Y n
        (fun j ↦ Z_seq j.castSucc)
      let e := flatSeqEquiv n κ
      let Z_prev : (Fin n × κ) → X := fun p ↦ Z_seq p.1.castSucc p.2
      let Z_last : κ → X := Z_seq (Fin.last n)
      let G_prev : (X → ℝ) → EuclideanSpace ℝ (Fin n × κ) :=
        fun g ↦ WithLp.toLp 2 (fun p ↦ g (Z_prev p))
      let G_last : (X → ℝ) → EuclideanSpace ℝ κ := fun g ↦ WithLp.toLp 2 (fun i ↦ g (Z_last i))
      have hG_prev_meas : Measurable G_prev :=
        measurable_toLp_of_eval fun p ↦ measurable_pi_apply (Z_prev p)
      have hG_last_meas : Measurable G_last :=
        measurable_toLp_of_eval fun i ↦ measurable_pi_apply (Z_last i)
      have hsnoc_meas : Measurable (fun p : (Fin n → EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ ↦
          Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ κ) p.1 p.2) := by
        refine (continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i).measurable
        · simp only [Fin.snoc_last]; exact continuous_snd
        · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst
      have he_eq :
          (fun g : X → ℝ ↦ fun j : Fin n ↦ WithLp.toLp 2 (fun i ↦ g (Z_seq j.castSucc i))) =
            e ∘ G_prev := by
        ext g j i; rfl
      have hprev_eq : (multivariateGaussian (WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z_prev))
          (gpRegBatchCov k Z lam Z_prev Z_prev)).map e =
          seqGaussianBatchLaw k Z lam Y n (fun j ↦ Z_seq j.castSucc) := by
        rw [← map_batchEval_gpPosteriorLaw hk Z hlam Y Z_prev,
          Measure.map_map e.measurable hG_prev_meas, ← he_eq, ih]
      have hcomp_full :
          (fun g : X → ℝ ↦ fun j : Fin (n + 1) ↦ WithLp.toLp 2 (fun i ↦ g (Z_seq j i))) =
            (fun p ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ κ) p.1 p.2) ∘ Prod.map e id ∘
              (fun g ↦ (G_prev g, G_last g)) := by
        ext g j i
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [Fin.snoc_last, G_last, Z_last]
        · simp [Fin.snoc_castSucc, G_prev, e, flatSeqEquiv, Z_prev]
      rw [hcomp_full, ← Measure.map_map hsnoc_meas ((e.measurable.prodMap measurable_id).comp
          (hG_prev_meas.prodMk hG_last_meas)),
        ← Measure.map_map (e.measurable.prodMap measurable_id) (hG_prev_meas.prodMk hG_last_meas),
        map_twoBatch_gpPosteriorLaw_eq_compProd hk Z hlam Y Z_prev Z_last,
        ← compProd_map_comap_equiv _ _ e, hprev_eq]
      rfl

/-- **Repeated-query conditional covariance collapse**: when $Z_2 = Z_1$, the generalized Schur
complement of `gpRegBatchCov k Z lam (Sum.elim Z₁ Z₁) (Sum.elim Z₁ Z₁)` vanishes identically. -/
theorem gaussianCondCov_repeat_eq_zero [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0) (Z₁ : κ → X) :
    (gpRegBatchCov k Z lam (Sum.elim Z₁ Z₁) (Sum.elim Z₁ Z₁)).gaussianCondCov = 0 := by
  let S₁ := gpRegBatchCov k Z lam Z₁ Z₁
  have hS₁ : S₁.PosSemidef := posSemidef_gpRegBatchCov hk Z hlam Z₁
  have h11 :
      (gpRegBatchCov k Z lam (Sum.elim Z₁ Z₁) (Sum.elim Z₁ Z₁)).submatrix Sum.inl Sum.inl = S₁ :=
    rfl
  have h12 :
      (gpRegBatchCov k Z lam (Sum.elim Z₁ Z₁) (Sum.elim Z₁ Z₁)).submatrix Sum.inl Sum.inr = S₁ :=
    rfl
  have h21 :
      (gpRegBatchCov k Z lam (Sum.elim Z₁ Z₁) (Sum.elim Z₁ Z₁)).submatrix Sum.inr Sum.inl = S₁ :=
    rfl
  have h22 :
      (gpRegBatchCov k Z lam (Sum.elim Z₁ Z₁) (Sum.elim Z₁ Z₁)).submatrix Sum.inr Sum.inr = S₁ :=
    rfl
  rw [Matrix.gaussianCondCov_def, h11, h12, h21, h22,
    Matrix.mul_covariancePseudoInverse_mul hS₁, sub_self]

/-- **Repeated-query Dirac collapse on the covariance range**: at $Z_2 = Z_1$, for any
$G_1 \in \mu_1 + \mathrm{im}(\Sigma_{Z, \lambda}(Z_1, Z_1))$, the conditional Gaussian kernel
collapses to `Measure.dirac G₁`. -/
theorem gaussianCondKernel_repeat_eq_dirac [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0) (Y : ι → ℝ) (Z₁ : κ → X)
    {G₁ : EuclideanSpace ℝ κ}
    (hG₁ : G₁ - WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z₁) ∈
      LinearMap.range (gpRegBatchCov k Z lam Z₁ Z₁).toEuclideanLin) :
    EuclideanSpace.gaussianCondKernel (WithLp.toLp 2 (gpRegBatchMean k Z lam Y (Sum.elim Z₁ Z₁)))
        (gpRegBatchCov k Z lam (Sum.elim Z₁ Z₁) (Sum.elim Z₁ Z₁)) G₁ =
      Measure.dirac G₁ := by
  let S₁ := gpRegBatchCov k Z lam Z₁ Z₁
  let μ₁ : EuclideanSpace ℝ κ := WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z₁)
  let μ₁₂ : EuclideanSpace ℝ (κ ⊕ κ) := WithLp.toLp 2 (gpRegBatchMean k Z lam Y (Sum.elim Z₁ Z₁))
  let S₁₂ := gpRegBatchCov k Z lam (Sum.elim Z₁ Z₁) (Sum.elim Z₁ Z₁)
  have hS₁ : S₁.PosSemidef := posSemidef_gpRegBatchCov hk Z hlam Z₁
  have hm_mean : EuclideanSpace.gaussianCondMean μ₁₂ S₁₂ G₁ = G₁ := by
    rw [EuclideanSpace.gaussianCondMean_def]
    have hm1 : (EuclideanSpace.sumEquivProd μ₁₂).1 = μ₁ := by ext i; rfl
    have hm2 : (EuclideanSpace.sumEquivProd μ₁₂).2 = μ₁ := by ext i; rfl
    have h12 : S₁₂.submatrix Sum.inl Sum.inr = S₁ := rfl
    have h22 : S₁₂.submatrix Sum.inr Sum.inr = S₁ := rfl
    have hG₁' : G₁ - μ₁ ∈ LinearMap.range S₁.toEuclideanLin := hG₁
    rw [hm1, hm2, h12, h22, Matrix.toEuclideanLin_mul_covariancePseudoInverse hS₁,
      ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff.mpr hG₁']
    abel
  rw [EuclideanSpace.gaussianCondKernel_apply, hm_mean,
    gaussianCondCov_repeat_eq_zero hk Z hlam Z₁,
    TauCeti.Probability.multivariateGaussian_zero_right]

/-- **Almost-sure repeated-query Dirac collapse**: under the marginal posterior law
$\mathcal{N}(\mu(Z_1), \Sigma(Z_1, Z_1))$, the conditional kernel at $Z_2 = Z_1$ is
almost everywhere equal to `Measure.dirac G₁`. -/
theorem ae_gaussianCondKernel_repeat_eq_dirac [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0) (Y : ι → ℝ) (Z₁ : κ → X) :
    ∀ᵐ G₁ ∂multivariateGaussian (WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z₁))
        (gpRegBatchCov k Z lam Z₁ Z₁),
      EuclideanSpace.gaussianCondKernel (WithLp.toLp 2 (gpRegBatchMean k Z lam Y (Sum.elim Z₁ Z₁)))
          (gpRegBatchCov k Z lam (Sum.elim Z₁ Z₁) (Sum.elim Z₁ Z₁)) G₁ =
        Measure.dirac G₁ := by
  let Z₁₂ := Sum.elim Z₁ Z₁
  let μ₁ : EuclideanSpace ℝ κ := WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z₁)
  let S₁ := gpRegBatchCov k Z lam Z₁ Z₁
  let μ₁₂ : EuclideanSpace ℝ (κ ⊕ κ) := WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z₁₂)
  let S₁₂ := gpRegBatchCov k Z lam Z₁₂ Z₁₂
  have hS₁₂ : S₁₂.PosSemidef := posSemidef_gpRegBatchCov hk Z hlam Z₁₂
  let L : Matrix κ (κ ⊕ κ) ℝ := Matrix.fromCols 1 (-1)
  have hL_apply : ∀ u : EuclideanSpace ℝ (κ ⊕ κ),
      L.toEuclideanLin u =
        (EuclideanSpace.sumEquivProd u).1 - (EuclideanSpace.sumEquivProd u).2 := by
    intro u
    ext i
    have hof : (L.toEuclideanLin u).ofLp = L *ᵥ u.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L u
    change (L.toEuclideanLin u).ofLp i = _
    rw [hof, show L = Matrix.fromCols (1 : Matrix κ κ ℝ) (-1) from rfl, Matrix.fromCols_mulVec,
      Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
    rfl
  have hcov0 : L * S₁₂ * Lᵀ = 0 := by
    have hblocks : Matrix.fromBlocks S₁ S₁ S₁ S₁ = S₁₂ := by
      ext (i | i) (j | j) <;> rfl
    have hzeroCols : Matrix.fromCols (0 : Matrix κ κ ℝ) (0 : Matrix κ κ ℝ) = 0 := by
      ext i (j | j) <;> rfl
    calc L * S₁₂ * Lᵀ
        = Matrix.fromCols (1 : Matrix κ κ ℝ) (-1) * Matrix.fromBlocks S₁ S₁ S₁ S₁ *
            (Matrix.fromCols (1 : Matrix κ κ ℝ) (-1))ᵀ := by rw [← hblocks]
      _ = 0 := by
          simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, hzeroCols]
  have hmean0 : L.toEuclideanLin μ₁₂ = 0 := by
    rw [hL_apply]
    ext i; simp [μ₁₂, Z₁₂]
  have hdiff_law : (multivariateGaussian μ₁₂ S₁₂).map
      (fun u ↦ (EuclideanSpace.sumEquivProd u).1 - (EuclideanSpace.sumEquivProd u).2) =
      Measure.dirac 0 := by
    have hfun : (fun u : EuclideanSpace ℝ (κ ⊕ κ) ↦
        (EuclideanSpace.sumEquivProd u).1 - (EuclideanSpace.sumEquivProd u).2) =
        fun u ↦ L.toEuclideanLin u + 0 := by
      ext u i; simp [hL_apply u]
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian μ₁₂ hS₁₂ L 0,
      hmean0, zero_add, hcov0, TauCeti.Probability.multivariateGaussian_zero_right]
  have hae_eq : ∀ᵐ u ∂multivariateGaussian μ₁₂ S₁₂,
      (EuclideanSpace.sumEquivProd u).1 = (EuclideanSpace.sumEquivProd u).2 := by
    have h0 : ∀ᵐ d ∂Measure.dirac (0 : EuclideanSpace ℝ κ), d = 0 := by
      simp
    rw [← hdiff_law] at h0
    have hmeas : Measurable (fun u : EuclideanSpace ℝ (κ ⊕ κ) ↦
        (EuclideanSpace.sumEquivProd u).1 - (EuclideanSpace.sumEquivProd u).2) := by fun_prop
    filter_upwards [ae_of_ae_map hmeas.aemeasurable h0] with u hu
    exact sub_eq_zero.mp hu
  have hae_swap : ∀ᵐ p ∂((multivariateGaussian μ₁ S₁) ⊗ₘ
      (EuclideanSpace.gaussianCondKernel μ₁₂ S₁₂)), p.2 = p.1 := by
    have hfact := EuclideanSpace.map_snd_fst_multivariateGaussian μ₁₂ hS₁₂
    have hm2 : (EuclideanSpace.sumEquivProd μ₁₂).2 = μ₁ := by ext i; rfl
    have h22 : S₁₂.submatrix Sum.inr Sum.inr = S₁ := rfl
    rw [hm2, h22] at hfact
    rw [← hfact]
    exact (ae_map_iff (by fun_prop) (MeasurableSet.preimage measurableSet_diagonal
      (measurable_snd.prodMk measurable_fst))).mpr hae_eq
  have hae_step := Measure.ae_ae_of_ae_compProd hae_swap
  filter_upwards [hae_step] with G₁ hG₁
  rw [EuclideanSpace.gaussianCondKernel_apply, gaussianCondCov_repeat_eq_zero hk Z hlam Z₁,
    TauCeti.Probability.multivariateGaussian_zero_right] at hG₁ ⊢
  rw [ae_dirac_iff (MeasurableSet.singleton _)] at hG₁
  rw [hG₁]

/-- **Zero-cross-covariance box-truncated factorization**: if two batches $Z_1$ and $Z_2$ have
vanishing posterior cross-covariance $\Sigma_{Z, \lambda}(Z_1, Z_2) = 0$, the joint box-truncated
Gaussian factors as the product of the marginal box-truncated Gaussians. -/
theorem map_boxTruncatedGaussian_sumEquivProd_of_cov_eq_zero [Fintype ι] [DecidableEq ι]
    {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (Y : ι → ℝ) (Z₁ : κ₁ → X) (Z₂ : κ₂ → X) (l₁ u₁ : κ₁ → ℝ) (l₂ u₂ : κ₂ → ℝ)
    (hcov : gpRegBatchCov k Z lam Z₁ Z₂ = 0) :
    (boxTruncatedGaussian (WithLp.toLp 2 (gpRegBatchMean k Z lam Y (Sum.elim Z₁ Z₂)))
        (gpRegBatchCov k Z lam (Sum.elim Z₁ Z₂) (Sum.elim Z₁ Z₂))
        (Sum.elim l₁ l₂) (Sum.elim u₁ u₂)).map EuclideanSpace.sumEquivProd =
      (boxTruncatedGaussian (WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z₁))
          (gpRegBatchCov k Z lam Z₁ Z₁) l₁ u₁).prod
        (boxTruncatedGaussian (WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z₂))
          (gpRegBatchCov k Z lam Z₂ Z₂) l₂ u₂) := by
  let Z₁₂ := Sum.elim Z₁ Z₂
  let μ₁₂ : EuclideanSpace ℝ (κ₁ ⊕ κ₂) := WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z₁₂)
  let S₁₂ := gpRegBatchCov k Z lam Z₁₂ Z₁₂
  let μ₁ : EuclideanSpace ℝ κ₁ := WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z₁)
  let S₁ := gpRegBatchCov k Z lam Z₁ Z₁
  let μ₂ : EuclideanSpace ℝ κ₂ := WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z₂)
  let S₂ := gpRegBatchCov k Z lam Z₂ Z₂
  have hS₁₂ : S₁₂.PosSemidef := posSemidef_gpRegBatchCov hk Z hlam Z₁₂
  have hsub : S₁₂.submatrix Sum.inl Sum.inr = 0 := by
    change gpRegBatchCov k Z lam Z₁ Z₂ = 0
    exact hcov
  have hind := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff μ₁₂ hS₁₂).mpr
    hsub
  have hm1 : (multivariateGaussian μ₁₂ S₁₂).map (fun x ↦ (EuclideanSpace.sumEquivProd x).1) =
      multivariateGaussian μ₁ S₁ := by
    have hL := TauCeti.Probability.map_comp_multivariateGaussian μ₁₂ hS₁₂ Sum.inl
    have hme : (WithLp.toLp 2 fun j ↦ μ₁₂ (Sum.inl j)) = μ₁ := by ext j; rfl
    have hce : S₁₂.submatrix Sum.inl Sum.inl = S₁ := rfl
    simpa [hme, hce] using hL
  have hm2 : (multivariateGaussian μ₁₂ S₁₂).map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
      multivariateGaussian μ₂ S₂ := by
    have hL := TauCeti.Probability.map_comp_multivariateGaussian μ₁₂ hS₁₂ Sum.inr
    have hme : (WithLp.toLp 2 fun j ↦ μ₁₂ (Sum.inr j)) = μ₂ := by ext j; rfl
    have hce : S₁₂.submatrix Sum.inr Sum.inr = S₂ := rfl
    simpa [hme, hce] using hL
  have hm_sum1 : Measurable (fun x : EuclideanSpace ℝ (κ₁ ⊕ κ₂) ↦
      (EuclideanSpace.sumEquivProd x).1) :=
    continuous_fst.comp EuclideanSpace.sumEquivProd.continuous |>.measurable
  have hm_sum2 : Measurable (fun x : EuclideanSpace ℝ (κ₁ ⊕ κ₂) ↦
      (EuclideanSpace.sumEquivProd x).2) :=
    continuous_snd.comp EuclideanSpace.sumEquivProd.continuous |>.measurable
  have hprod : (multivariateGaussian μ₁₂ S₁₂).map EuclideanSpace.sumEquivProd =
      (multivariateGaussian μ₁ S₁).prod (multivariateGaussian μ₂ S₂) := by
    rw [← hm1, ← hm2]
    exact hind.map_prod_eq_prod_map_map hm_sum1.aemeasurable hm_sum2.aemeasurable
  have hbox₁ : MeasurableSet (euclideanBox l₁ u₁) := measurableSet_euclideanBox l₁ u₁
  have hbox₂ : MeasurableSet (euclideanBox l₂ u₂) := measurableSet_euclideanBox l₂ u₂
  rw [boxTruncatedGaussian_def, ← preimage_sumEquivProd_euclideanBox,
    ← cond_map_of_measurable (multivariateGaussian μ₁₂ S₁₂)
      EuclideanSpace.sumEquivProd.continuous.measurable (hbox₁.prod hbox₂),
    hprod, cond_prod_eq_prod_cond _ _ _ _]
  rfl

end SequentialConditioning

/-! ### Truncated Gaussian coverage and correlated box-truncation non-factorization -/

section TruncatedCoverageAndNonfactorization

/-- For `s ≥ 0` and `c > 0`, the symmetric interval `[m - c * s, m + c * s]` has strictly positive
mass under `gaussianReal m s²`, making `truncatedGaussianReal m s (c * s)` a probability measure. -/
theorem isProbabilityMeasure_truncatedGaussianReal (m : ℝ) {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) :
    IsProbabilityMeasure (truncatedGaussianReal m s (c * s)) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [mul_zero, truncatedGaussianReal_zero_std m le_rfl]
    infer_instance
  · have hv : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) ≠ 0 := by
      intro h
      have h0 : s ^ 2 = 0 := congrArg NNReal.toReal h
      nlinarith
    have hr_pos : 0 < c * s := mul_pos hc hs_pos
    have hlt : ((m - c * s : ℝ) : EReal) < ((m + c * s : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith)
    have hpos : 0 < (gaussianReal m ⟨s ^ 2, sq_nonneg s⟩).real (Set.Icc (m - c * s) (m + c * s)) :=
      TauCeti.Probability.measureReal_gaussianReal_pos m hv hlt
        (by rw [EReal.preimage_coe_Ioo]; exact Set.Ioo_subset_Icc_self)
    have hne : gaussianReal m ⟨s ^ 2, sq_nonneg s⟩ (Set.Icc (m - c * s) (m + c * s)) ≠ 0 := by
      intro h0
      simp [measureReal_def, h0] at hpos
    have hprob_g := instIsProbabilityMeasureGaussianReal m (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0)
    have hlt_top : gaussianReal m ⟨s ^ 2, sq_nonneg s⟩ (Set.Icc (m - c * s) (m + c * s)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ _)).trans_eq hprob_g.measure_univ)
    exact cond_isProbabilityMeasure_of_finite hne hlt_top

/-- Every draw from `truncatedGaussianReal m s r` lies in `[m - r, m + r]` almost surely. -/
theorem ae_mem_Icc_truncatedGaussianReal (m s r : ℝ) :
    ∀ᵐ v ∂truncatedGaussianReal m s r, v ∈ Set.Icc (m - r) (m + r) :=
  ae_cond_mem measurableSet_Icc

/-- **Positive hitting probability inside the confidence interval**: for any $m \in \mathbb{R}$,
$s \ge 0$, $c > 0$, target $g_0 \in [m - c s, m + c s]$, and tolerance $\varepsilon > 0$,
$$p_{\mathrm{in}}(m, s, c, g_0, \varepsilon) :=
  \nu^{\mathrm{trunc}}_{m, s, c s}(\{v : |g_0 - v| < \varepsilon\}) > 0.$$ -/
theorem truncatedGaussianReal_ball_pos (m : ℝ) {s c g₀ eps : ℝ} (hs : 0 ≤ s) (hc : 0 < c)
    (hg₀ : g₀ ∈ Set.Icc (m - c * s) (m + c * s)) (heps : 0 < eps) :
    0 < (truncatedGaussianReal m s (c * s)).real {v : ℝ | |g₀ - v| < eps} := by
  let S : Set ℝ := {v : ℝ | |g₀ - v| < eps}
  have hS_meas : MeasurableSet S := measurableSet_lt
    ((continuous_const.sub continuous_id).abs.measurable) measurable_const
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hg_eq : g₀ = m := by linarith [hg₀.1, hg₀.2]
    rw [mul_zero, truncatedGaussianReal_zero_std m le_rfl, measureReal_def,
      Measure.dirac_apply' _ hS_meas, Set.indicator_of_mem (by simp [S, hg_eq, heps])]
    norm_num
  · have hv : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) ≠ 0 := by
      intro h
      have h0 : s ^ 2 = 0 := congrArg NNReal.toReal h
      nlinarith
    let r : ℝ := c * s
    have hr_pos : 0 < r := mul_pos hc hs_pos
    let a : ℝ := max (m - r) (g₀ - eps)
    let b : ℝ := min (m + r) (g₀ + eps)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      refine ⟨⟨by linarith, by linarith [hg₀.2]⟩, ⟨by linarith [hg₀.1], by linarith⟩⟩
    have hsub : Set.Ioo a b ⊆ Set.Icc (m - r) (m + r) ∩ S := fun v hv_mem ↦ by
      have ha1 : m - r < v := (le_max_left _ _).trans_lt hv_mem.1
      have ha2 : g₀ - eps < v := (le_max_right _ _).trans_lt hv_mem.1
      have hb1 : v < m + r := hv_mem.2.trans_le (min_le_left _ _)
      have hb2 : v < g₀ + eps := hv_mem.2.trans_le (min_le_right _ _)
      refine ⟨⟨ha1.le, hb1.le⟩, ?_⟩
      change |g₀ - v| < eps
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    have hinter_pos :
        0 < (gaussianReal m ⟨s ^ 2, sq_nonneg s⟩).real (Set.Icc (m - r) (m + r) ∩ S) :=
      TauCeti.Probability.measureReal_gaussianReal_pos m hv
        (EReal.coe_lt_coe_iff.mpr hab) (by rw [EReal.preimage_coe_Ioo]; exact hsub)
    have hinter_ne : gaussianReal m ⟨s ^ 2, sq_nonneg s⟩ (Set.Icc (m - r) (m + r) ∩ S) ≠ 0 := by
      intro h0
      simp [measureReal_def, h0] at hinter_pos
    have hprob_g := instIsProbabilityMeasureGaussianReal m (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0)
    have hfin_g : IsFiniteMeasure (gaussianReal m (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0)) :=
      ⟨lt_of_le_of_lt ((measure_mono (Set.subset_univ _)).trans_eq hprob_g.measure_univ)
        ENNReal.one_lt_top⟩
    have hcond_pos :
        0 < ((gaussianReal m (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0))[|Set.Icc (m - r) (m + r)]) S := by
      have : IsFiniteMeasure (gaussianReal m (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0)) := hfin_g
      exact cond_pos_of_inter_ne_zero measurableSet_Icc hinter_ne
    have hprob := isProbabilityMeasure_truncatedGaussianReal m hs hc
    exact ENNReal.toReal_pos hcond_pos.ne' (measure_ne_top _ _)

/-- **Asymptotic sample coverage**: for any sequence of independent draws $(V_n)_{n \in \mathbb{N}}$
distributed according to $\nu^{\mathrm{trunc}}_{m, s, c s}$ ($s \ge 0$, $c > 0$), for every
$g_0 \in [m - c s, m + c s]$ and $\varepsilon > 0$,
$$\lim_{N \to \infty} \mathbb{P}\bigl(\exists n < N,\ |g_0 - V_n| < \varepsilon\bigr) = 1.$$ -/
theorem tendsto_measureReal_exists_lt_truncatedGaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m s c g₀ eps : ℝ} (hs : 0 ≤ s) (hc : 0 < c)
    (hg₀ : g₀ ∈ Set.Icc (m - c * s) (m + c * s)) (heps : 0 < eps)
    {V : ℕ → Ω → ℝ} (hV_ind : iIndepFun V P)
    (hV_law : ∀ n, HasLaw (V n) (truncatedGaussianReal m s (c * s)) P) :
    Tendsto (fun N : ℕ ↦ P.real {ω | ∃ n < N, |g₀ - V n ω| < eps}) atTop (𝓝 1) := by
  let ν := truncatedGaussianReal m s (c * s)
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_truncatedGaussianReal m hs hc
  let A : Set ℝ := {v : ℝ | |g₀ - v| < eps}
  have hA_meas : MeasurableSet A := measurableSet_lt
    ((continuous_const.sub continuous_id).abs.measurable) measurable_const
  let p_in : ℝ := ν.real A
  have hp_pos : 0 < p_in := truncatedGaussianReal_ball_pos m hs hc hg₀ heps
  have hp_le1 : p_in ≤ 1 := measureReal_le_one
  have hq_nonneg : 0 ≤ 1 - p_in := by linarith
  have hq_lt1 : 1 - p_in < 1 := by linarith
  let V' : ℕ → Ω → ℝ := fun n ↦ (hV_law n).aemeasurable.mk (V n)
  have hV'_ae : ∀ n, V' n =ᵐ[P] V n := fun n ↦ (hV_law n).aemeasurable.ae_eq_mk.symm
  have hV'_meas : ∀ n, Measurable (V' n) := fun n ↦ (hV_law n).aemeasurable.measurable_mk
  have hV'_law : ∀ n, HasLaw (V' n) ν P := fun n ↦ (hV_law n).congr (hV'_ae n)
  have hV'_ind : iIndepFun V' P := hV_ind.congr fun n ↦ (hV'_ae n).symm
  have hcompl_eq : ∀ N : ℕ, {ω | ∃ n < N, |g₀ - V' n ω| < eps}ᶜ =
      ⋂ n ∈ Finset.range N, V' n ⁻¹' Aᶜ := fun N ↦ by
    ext ω; simp [A]
  have hmeas_ev : ∀ N : ℕ, MeasurableSet {ω | ∃ n < N, |g₀ - V' n ω| < eps} := fun N ↦ by
    have heq : {ω | ∃ n < N, |g₀ - V' n ω| < eps} = ⋃ n ∈ Finset.range N, V' n ⁻¹' A := by
      ext ω; simp [A]
    rw [heq]
    exact Finset.measurableSet_biUnion (Finset.range N) fun n _ ↦ hA_meas.preimage (hV'_meas n)
  have hval : ∀ N : ℕ, P.real {ω | ∃ n < N, |g₀ - V n ω| < eps} = 1 - (1 - p_in) ^ N := fun N ↦ by
    have hae_set : {ω | ∃ n < N, |g₀ - V n ω| < eps} =ᵐ[P]
        {ω | ∃ n < N, |g₀ - V' n ω| < eps} := by
      have hae_all : ∀ᵐ ω ∂P, ∀ n : ℕ, V' n ω = V n ω := ae_all_iff.mpr hV'_ae
      filter_upwards [hae_all] with ω hω
      exact exists_congr fun n ↦ and_congr_right fun _ ↦ by rw [hω n]
    have hP_congr : P.real {ω | ∃ n < N, |g₀ - V n ω| < eps} =
        P.real {ω | ∃ n < N, |g₀ - V' n ω| < eps} := by
      simp only [measureReal_def, measure_congr hae_set]
    have hc_prob := probReal_compl_eq_one_sub (μ := P) (hmeas_ev N)
    have hP_inter : P (⋂ n ∈ Finset.range N, V' n ⁻¹' Aᶜ) =
        ∏ n ∈ Finset.range N, P (V' n ⁻¹' Aᶜ) :=
      hV'_ind.meas_biInter fun n _ ↦ ⟨Aᶜ, hA_meas.compl, rfl⟩
    have hterm : ∀ n : ℕ, P.real (V' n ⁻¹' Aᶜ) = 1 - p_in := fun n ↦ by
      have hm1 : P.real (V' n ⁻¹' Aᶜ) = ν.real Aᶜ :=
        (hV'_law n).measureReal_eq (p := fun x ↦ x ∈ Aᶜ) hA_meas.compl
      rw [hm1, probReal_compl_eq_one_sub (μ := ν) hA_meas]
    have hcompl_real : P.real {ω | ∃ n < N, |g₀ - V' n ω| < eps}ᶜ = (1 - p_in) ^ N := by
      rw [hcompl_eq N, measureReal_def, hP_inter, ENNReal.toReal_prod]
      simp_rw [← measureReal_def, hterm, Finset.prod_const, Finset.card_range]
    linarith
  simp_rw [hval]
  have hpow : Tendsto (fun N : ℕ ↦ (1 - p_in) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1
  simpa using tendsto_const_nhds.sub hpow

/-- Concrete infinite-product realization witness for
`tendsto_measureReal_exists_lt_truncatedGaussianReal` via `ProbabilityTheory.exists_iid`. -/
theorem exists_iid_truncatedGaussianReal_tendsto (m : ℝ) {s c g₀ eps : ℝ} (hs : 0 ≤ s)
    (hc : 0 < c) (hg₀ : g₀ ∈ Set.Icc (m - c * s) (m + c * s)) (heps : 0 < eps) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (V : ℕ → Ω → ℝ),
      (∀ n, HasLaw (V n) (truncatedGaussianReal m s (c * s)) P) ∧
      iIndepFun V P ∧
      Tendsto (fun N : ℕ ↦ P.real {ω | ∃ n < N, |g₀ - V n ω| < eps}) atTop (𝓝 1) := by
  have hν := isProbabilityMeasure_truncatedGaussianReal m hs hc
  obtain ⟨Ω, mΩ, P, V, _, hV_law, hV_ind, hP_prob⟩ :=
    exists_iid ℕ (truncatedGaussianReal m s (c * s))
  exact ⟨Ω, mΩ, P, hP_prob, V, hV_law, hV_ind,
    tendsto_measureReal_exists_lt_truncatedGaussianReal hs hc hg₀ heps hV_ind hV_law⟩

private lemma bivariate_posDef_schur {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    0 < S 0 0 ∧ 0 < S 1 1 - S 0 1 ^ 2 / S 0 0 ∧ S 1 0 = S 0 1 := by
  have hS00 : 0 < S 0 0 := hS.diag_pos
  have hsymm : S 1 0 = S 0 1 := by simpa using hS.isHermitian.apply 0 1
  have hdet : 0 < S.det := hS.det_pos
  rw [Matrix.det_fin_two, hsymm] at hdet
  have hschur : 0 < S 1 1 - S 0 1 ^ 2 / S 0 0 := by
    have h1 : S 0 0 * (S 1 1 - S 0 1 ^ 2 / S 0 0) = S 0 0 * S 1 1 - S 0 1 * S 0 1 := by
      field_simp [hS00.ne']
    nlinarith [h1]
  exact ⟨hS00, hschur, hsymm⟩

private lemma gaussianReal_symm_Icc_neg (t : ℝ) (v : ℝ≥0) (b : ℝ) :
    (gaussianReal (-t) v).real (Set.Icc (-b) b) = (gaussianReal t v).real (Set.Icc (-b) b) := by
  have hmap := TauCeti.Probability.gaussianReal_map_const_add_const_mul t v 0 (-1)
  have h1 : (NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg (-1)) * v) = v := by
    ext; simp
  have h0t : (0 + (-1 : ℝ) * t) = -t := by ring
  have hneg : (gaussianReal t v).map (fun x : ℝ ↦ -x) = gaussianReal (-t) v := by
    simpa [h1, h0t] using hmap
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Icc (-b) b = Set.Icc (-b) b := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith⟩
  rw [← hneg, map_measureReal_apply measurable_neg measurableSet_Icc, hpre]

private lemma strictAntiOn_gaussianReal_Icc {v : ℝ≥0} (hv : v ≠ 0) {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (fun t : ℝ ↦ (gaussianReal t v).real (Set.Icc (-b) b)) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ)) ?_ ?_
  · intro t _
    exact (TauCeti.Probability.hasDerivAt_measureReal_gaussianReal hv (s := Set.Icc (-b) b)
      (EReal.coe_le_coe_iff.mpr (by linarith : -b ≤ b))
      (by rw [EReal.preimage_coe_Ioo]; exact Set.Ioo_subset_Icc_self)
      (by rw [EReal.preimage_coe_Icc]) t).continuousAt.continuousWithinAt
  · intro t ht
    have ht_pos : 0 < t := by simpa using ht
    have hd := TauCeti.Probability.hasDerivAt_measureReal_gaussianReal hv (s := Set.Icc (-b) b)
      (EReal.coe_le_coe_iff.mpr (by linarith : -b ≤ b))
      (by rw [EReal.preimage_coe_Ioo]; exact Set.Ioo_subset_Icc_self)
      (by rw [EReal.preimage_coe_Icc]) t
    rw [hd.deriv, TauCeti.Probability.gaussianPDFRealEReal_coe,
      TauCeti.Probability.gaussianPDFRealEReal_coe]
    have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hsq_lt : (b - t) ^ 2 < (-b - t) ^ 2 := by nlinarith
    have hexp_lt : Real.exp (-(-b - t) ^ 2 / (2 * (v : ℝ))) <
        Real.exp (-(b - t) ^ 2 / (2 * (v : ℝ))) := by
      refine Real.exp_lt_exp.mpr ?_
      exact div_lt_div_of_pos_right (neg_lt_neg hsq_lt) (by positivity)
    have hc_pos : 0 < (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
    simp only [gaussianPDFReal_def]
    have hlt := mul_lt_mul_of_pos_left hexp_lt hc_pos
    linarith

private lemma box_gaussian_eq_setIntegral {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {b₂ : ℝ} (hb₂ : 0 < b₂) {C : Set ℝ} (hC : MeasurableSet C) :
    let α : ℝ := S 0 1 / S 0 0
    let v₁ : ℝ≥0 := ⟨S 0 0, (bivariate_posDef_schur hS).1.le⟩
    let v₂ : ℝ≥0 := ⟨S 1 1 - S 0 1 ^ 2 / S 0 0, (bivariate_posDef_schur hS).2.1.le⟩
    (multivariateGaussian 0 S).real {x : EuclideanSpace ℝ (Fin 2) |
        x.ofLp 0 ∈ C ∧ x.ofLp 1 ∈ Set.Icc (-b₂) b₂} =
      ∫ g₁ in C, (gaussianReal (α * g₁) v₂).real (Set.Icc (-b₂) b₂) ∂(gaussianReal 0 v₁) := by
  intro α v₁ v₂
  obtain ⟨hS00, hv₂_pos, hsymm⟩ := bivariate_posDef_schur hS
  have hv₂_ne : v₂ ≠ 0 := by
    intro h0
    have hcoe : (v₂ : ℝ) = 0 := congrArg NNReal.toReal h0
    have hval : (v₂ : ℝ) = S 1 1 - S 0 1 ^ 2 / S 0 0 := rfl
    linarith
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -α else 1
  have hAB : A * S * Bᵀ = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      A, B, Matrix.zero_apply]
    have hmul : S 0 0 * α = S 0 1 := mul_div_cancel₀ _ hS00.ne'
    norm_num
    linarith [hmul, hsymm]
  have hind_mat := (TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff
    (0 : EuclideanSpace ℝ (Fin 2)) hS.posSemidef A B).mpr hAB
  let fA : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0
  let fB : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 1 - α * x.ofLp 0
  have hfA_eq : fA = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ∘ A.toEuclideanLin := by
    ext x
    have hof : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A x
    change _ = (A.toEuclideanLin x).ofLp 0
    rw [hof]
    simp [fA, A, Matrix.mulVec, dotProduct]
  have hfB_eq : fB = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ∘ B.toEuclideanLin := by
    ext x
    have hof : (B.toEuclideanLin x).ofLp = B *ᵥ x.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) B x
    change _ = (B.toEuclideanLin x).ofLp 0
    rw [hof]
    simp [fB, B, Matrix.mulVec, dotProduct]
    ring
  have hind_f : IndepFun fA fB (multivariateGaussian 0 S) := by
    rw [hfA_eq, hfB_eq]
    exact hind_mat.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hm_A : Measurable fA := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hLaw_A : HasLaw fA (gaussianReal 0 v₁) (multivariateGaussian 0 S) := by
    have hmap_aff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) hS.posSemidef A 0
    have h1 : A.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 2)) = 0 := map_zero _
    have hmap_A : (multivariateGaussian 0 S).map A.toEuclideanLin =
        multivariateGaussian 0 (A * S * Aᵀ) := by simpa [h1] using hmap_aff
    have hm_linA : Measurable A.toEuclideanLin :=
      A.toEuclideanLin.continuous_of_finiteDimensional.measurable
    have hmap_fA : (multivariateGaussian 0 S).map fA =
        (multivariateGaussian 0 (A * S * Aᵀ)).map (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
      rw [hfA_eq, ← Measure.map_map (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
          hm_linA, hmap_A]
    have hgauss : IsGaussian ((multivariateGaussian 0 S).map fA) := by
      rw [hmap_fA]; infer_instance
    have hm : ∫ x, fA x ∂multivariateGaussian 0 S = 0 := by
      change ∫ x, x.ofLp 0 ∂multivariateGaussian 0 S = 0
      exact TauCeti.Probability.integral_eval_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) S 0
    have hv : Var[fA; multivariateGaussian 0 S] = S 0 0 := by
      simpa [fA, ← covariance_self hm_A.aemeasurable]
        using covariance_eval_multivariateGaussian (μ := 0) hS.posSemidef 0 0
    refine ⟨hm_A.aemeasurable, ?_⟩
    rw [hgauss.eq_gaussianReal, integral_map hm_A.aemeasurable (by fun_prop),
      variance_map (by fun_prop) hm_A.aemeasurable]
    simp only [id_eq, Function.id_comp, hm, hv]
    congr 1
    ext; simp only [Real.coe_toNNReal']; exact max_eq_left hS00.le
  have hm_B : Measurable fB := by
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (h1.sub (continuous_const.mul h0)).measurable
  have hLaw_B : HasLaw fB (gaussianReal 0 v₂) (multivariateGaussian 0 S) := by
    have hmap_aff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) hS.posSemidef B 0
    have hcov_B : (B * S * Bᵀ) 0 0 = S 1 1 - S 0 1 ^ 2 / S 0 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, B]
      norm_num
      dsimp only [α]
      rw [hsymm]
      field_simp [hS00.ne']
      ring
    have h1 : B.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 2)) = 0 := map_zero _
    have hmap_B : (multivariateGaussian 0 S).map B.toEuclideanLin =
        multivariateGaussian 0 (B * S * Bᵀ) := by
      simpa [h1] using hmap_aff
    have hm_linB : Measurable B.toEuclideanLin :=
      B.toEuclideanLin.continuous_of_finiteDimensional.measurable
    have hm_proj0 : Measurable (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
    have hmap_fB : (multivariateGaussian 0 S).map fB =
        (multivariateGaussian 0 (B * S * Bᵀ)).map (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
      rw [hfB_eq, ← Measure.map_map hm_proj0 hm_linB, hmap_B]
    have hgauss : IsGaussian ((multivariateGaussian 0 S).map fB) := by
      rw [hmap_fB]; infer_instance
    have hm : ∫ x, fB x ∂multivariateGaussian 0 S = 0 := by
      rw [hfB_eq]
      dsimp only [Function.comp_def]
      rw [← integral_map hm_linB.aemeasurable hm_proj0.aestronglyMeasurable, hmap_B]
      simp [TauCeti.Probability.integral_eval_multivariateGaussian]
    have hv : Var[fB; multivariateGaussian 0 S] = S 1 1 - S 0 1 ^ 2 / S 0 0 := by
      have hcov_ev := covariance_eval_multivariateGaussian
        (hS.posSemidef.mul_mul_conjTranspose_same B) (μ := 0) 0 0
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hcov_ev
      rw [hfB_eq, ← variance_map hm_proj0.aemeasurable hm_linB.aemeasurable, hmap_B,
        ← covariance_self hm_proj0.aemeasurable]
      change cov[fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0,
        fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0; multivariateGaussian 0 (B * S * Bᵀ)] = _
      rw [hcov_ev, hcov_B]
    refine ⟨hm_B.aemeasurable, ?_⟩
    rw [hgauss.eq_gaussianReal, integral_map hm_B.aemeasurable (by fun_prop),
      variance_map (by fun_prop) hm_B.aemeasurable]
    simp only [id_eq, Function.id_comp, hm, hv]
    congr 1
    ext; simp only [Real.coe_toNNReal']; exact max_eq_left hv₂_pos.le
  have hprod_map : (multivariateGaussian 0 S).map (fun x ↦ (fA x, fB x)) =
      (gaussianReal 0 v₁).prod (gaussianReal 0 v₂) :=
    (hind_f.hasLaw_prod hLaw_A hLaw_B).map_eq
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ C ∧ α * p.1 + p.2 ∈ Set.Icc (-b₂) b₂}
  have hT_meas : MeasurableSet T :=
    (hC.preimage measurable_fst).inter (measurableSet_Icc.preimage
      ((continuous_const.mul continuous_fst).add continuous_snd).measurable)
  have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (fA x, fB x)) ⁻¹' T =
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 ∈ C ∧ x.ofLp 1 ∈ Set.Icc (-b₂) b₂} := by
    ext x; simp [T, fA, fB]
  let φ : ℝ → ℝ := fun g₁ ↦ (gaussianReal (α * g₁) v₂).real (Set.Icc (-b₂) b₂)
  have hφ_cont : Continuous φ := by
    have hψ_cont : Continuous (fun t : ℝ ↦ (gaussianReal t v₂).real (Set.Icc (-b₂) b₂)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (TauCeti.Probability.hasDerivAt_measureReal_gaussianReal hv₂_ne (s := Set.Icc (-b₂) b₂)
          (EReal.coe_le_coe_iff.mpr (by linarith : -b₂ ≤ b₂))
          (by rw [EReal.preimage_coe_Ioo]; exact Set.Ioo_subset_Icc_self)
          (by rw [EReal.preimage_coe_Icc]) t).continuousAt
    exact hψ_cont.comp (continuous_const.mul continuous_id)
  have hφ_int : Integrable φ ((gaussianReal 0 v₁).restrict C) :=
    Integrable.of_bound hφ_cont.aestronglyMeasurable 1
      (ae_of_all _ fun g₁ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hslice : ∀ g₁ : ℝ, (gaussianReal 0 v₂) (Prod.mk g₁ ⁻¹' T) =
      C.indicator (fun g ↦ ENNReal.ofReal (φ g)) g₁ := fun g₁ ↦ by
    by_cases hg₁ : g₁ ∈ C
    · rw [Set.indicator_of_mem hg₁]
      have hsec : Prod.mk g₁ ⁻¹' T = (fun r : ℝ ↦ r + α * g₁) ⁻¹' Set.Icc (-b₂) b₂ := by
        ext r; simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, hg₁, true_and, add_comm]
      have hgm : ((gaussianReal 0 v₂).map (fun r : ℝ ↦ r + α * g₁)) (Set.Icc (-b₂) b₂) =
          (gaussianReal (α * g₁) v₂) (Set.Icc (-b₂) b₂) := by
        rw [gaussianReal_map_add_const, zero_add]
      have hm_shift : Measurable (fun r : ℝ ↦ r + α * g₁) := by fun_prop
      rw [hsec, ← Measure.map_apply hm_shift measurableSet_Icc, hgm,
        ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
    · rw [Set.indicator_of_notMem hg₁]
      have hsec : Prod.mk g₁ ⁻¹' T = ∅ := by ext r; simp [T, hg₁]
      rw [hsec, measure_empty]
  have hlint : ∫⁻ g₁, (gaussianReal 0 v₂) (Prod.mk g₁ ⁻¹' T) ∂(gaussianReal 0 v₁) =
      ENNReal.ofReal (∫ g₁ in C, φ g₁ ∂(gaussianReal 0 v₁)) := by
    simp_rw [hslice]
    rw [lintegral_indicator hC, ← ofReal_integral_eq_lintegral_ofReal hφ_int
      (ae_of_all _ fun _ ↦ measureReal_nonneg)]
  rw [measureReal_def, ← hpre, ← Measure.map_apply (hm_A.prodMk hm_B) hT_meas, hprod_map,
    Measure.prod_apply hT_meas, hlint,
    ENNReal.toReal_ofReal (setIntegral_nonneg hC fun _ _ ↦ measureReal_nonneg)]

/-- **Strict first-marginal elevation under correlated box truncation**: for any centered
bivariate Gaussian with positive-definite covariance $\Sigma = \begin{bmatrix} s_1^2 & \rho \\
\rho & s_2^2 \end{bmatrix}$ ($\rho \neq 0$) and half-widths $b_1, b_2 > 0$, the first-coordinate
marginal of the joint box-truncated Gaussian
$\mathcal{N}_{[-b_1, b_1] \times [-b_2, b_2]}(0, \Sigma)$
assigns strictly larger probability to $[-b_1 / 2, b_1 / 2]$ than the single-step truncated
measure $\mathcal{N}_{[-b_1, b_1]}(0, s_1^2)$. -/
theorem measureReal_fst_boxTruncatedGaussian_gt {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (hS01 : S 0 1 ≠ 0) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (truncatedGaussianReal 0 (Real.sqrt (S 0 0)) b₁).real (Set.Icc (-(b₁ / 2)) (b₁ / 2)) <
      ((boxTruncatedGaussian 0 S ![-b₁, -b₂] ![b₁, b₂]).map (fun x ↦ x.ofLp 0)).real
        (Set.Icc (-(b₁ / 2)) (b₁ / 2)) := by
  obtain ⟨hS00, hv₂_pos, _⟩ := bivariate_posDef_schur hS
  let v₁ : ℝ≥0 := ⟨S 0 0, hS00.le⟩
  let v₂ : ℝ≥0 := ⟨S 1 1 - S 0 1 ^ 2 / S 0 0, hv₂_pos.le⟩
  let α : ℝ := S 0 1 / S 0 0
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hS00.ne' (congrArg NNReal.toReal h0)
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hv₂_pos.ne' (congrArg NNReal.toReal h0)
  have hα_pos : 0 < |α| := abs_pos.mpr (div_ne_zero hS01 hS00.ne')
  let I₁ : Set ℝ := Set.Icc (-b₁) b₁
  let A₁ : Set ℝ := Set.Icc (-(b₁ / 2)) (b₁ / 2)
  let B₁ : Set ℝ := I₁ \ A₁
  let P₁ : Measure ℝ := gaussianReal 0 v₁
  have hA₁_sub : A₁ ⊆ I₁ := fun g hg ↦ ⟨by linarith [hg.1], by linarith [hg.2]⟩
  have hmA_pos : 0 < P₁.real A₁ := TauCeti.Probability.measureReal_gaussianReal_pos 0 hv₁_ne
    (EReal.coe_lt_coe_iff.mpr (by linarith : -(b₁ / 2) < b₁ / 2))
    (by rw [EReal.preimage_coe_Ioo]; exact Set.Ioo_subset_Icc_self)
  have hmB_pos : 0 < P₁.real B₁ := by
    have hsub : Set.Ioo (b₁ / 2) b₁ ⊆ B₁ := fun g hg ↦
      ⟨⟨by linarith [hg.1], hg.2.le⟩, fun hA ↦ by linarith [hA.2, hg.1]⟩
    exact TauCeti.Probability.measureReal_gaussianReal_pos 0 hv₁_ne
      (EReal.coe_lt_coe_iff.mpr (by linarith : b₁ / 2 < b₁))
      (by rw [EReal.preimage_coe_Ioo]; exact hsub)
  have hmI_eq : P₁.real I₁ = P₁.real A₁ + P₁.real B₁ := by
    rw [show I₁ = A₁ ∪ B₁ from (Set.union_sdiff_cancel hA₁_sub).symm,
      measureReal_union disjoint_sdiff_self_right (measurableSet_Icc.diff measurableSet_Icc)]
  have hv₁_eq : (⟨(Real.sqrt (S 0 0)) ^ 2, sq_nonneg (Real.sqrt (S 0 0))⟩ : ℝ≥0) = v₁ := by
    ext; exact Real.sq_sqrt hS00.le
  have hlhs_eq :
      (truncatedGaussianReal 0 (Real.sqrt (S 0 0)) b₁).real A₁ = P₁.real A₁ / P₁.real I₁ := by
    rw [truncatedGaussianReal_def, zero_sub, zero_add, hv₁_eq,
      measureReal_def, cond_apply measurableSet_Icc, Set.inter_eq_right.mpr hA₁_sub,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
      inv_mul_eq_div]
  let ψ : ℝ → ℝ := fun t ↦ (gaussianReal t v₂).real (Set.Icc (-b₂) b₂)
  have hψ_even : ∀ t : ℝ, ψ |t| = ψ t := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht]; exact gaussianReal_symm_Icc_neg t v₂ b₂
  have hψ_anti := strictAntiOn_gaussianReal_Icc hv₂_ne hb₂
  have hψ_cont : Continuous (fun g₁ : ℝ ↦ ψ (α * g₁)) := by
    have hcont : Continuous ψ := continuous_iff_continuousAt.mpr fun t ↦
      (TauCeti.Probability.hasDerivAt_measureReal_gaussianReal hv₂_ne (s := Set.Icc (-b₂) b₂)
        (EReal.coe_le_coe_iff.mpr (by linarith : -b₂ ≤ b₂))
        (by rw [EReal.preimage_coe_Ioo]; exact Set.Ioo_subset_Icc_self)
        (by rw [EReal.preimage_coe_Icc]) t).continuousAt
    exact hcont.comp (continuous_const.mul continuous_id)
  have hψ_int : Integrable (fun g₁ ↦ ψ (α * g₁)) P₁ :=
    Integrable.of_bound hψ_cont.aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  let c₀ : ℝ := ψ (|α| * (b₁ / 2))
  have hc₀_nn : 0 ≤ c₀ := measureReal_nonneg
  let IA : ℝ := ∫ g₁ in A₁, ψ (α * g₁) ∂P₁
  let IB : ℝ := ∫ g₁ in B₁, ψ (α * g₁) ∂P₁
  have hIA_gt : c₀ * P₁.real A₁ < IA := by
    let fA : ℝ → ℝ := fun g₁ ↦ ψ (α * g₁) - c₀
    have hfA_int : IntegrableOn fA A₁ P₁ := (hψ_int.sub (integrable_const c₀)).integrableOn
    have hsub_pos : 0 < ∫ g₁ in A₁, fA g₁ ∂P₁ := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hfA_int).2 ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with g₁ hg₁
        have habs : |α * g₁| ≤ |α| * (b₁ / 2) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr hg₁) hα_pos.le
        change 0 ≤ ψ (α * g₁) - c₀
        rw [← hψ_even (α * g₁)]
        exact sub_nonneg.mpr (hψ_anti.antitoneOn (abs_nonneg _)
          (show (0 : ℝ) ≤ |α| * (b₁ / 2) from by positivity) habs)
      · have hsub_supp : Set.Ioo (-(b₁ / 2)) (b₁ / 2) ⊆ Function.support fA ∩ A₁ :=
          fun g₁ hg₁ ↦ by
            have habs : |α * g₁| < |α| * (b₁ / 2) := by
              rw [abs_mul]
              exact mul_lt_mul_of_pos_left (abs_lt.mpr hg₁) hα_pos
            have hgt : c₀ < ψ (α * g₁) := by
              change ψ (|α| * (b₁ / 2)) < ψ (α * g₁)
              rw [← hψ_even (α * g₁)]
              exact hψ_anti (abs_nonneg _) (show (0 : ℝ) ≤ |α| * (b₁ / 2) from by positivity) habs
            exact ⟨sub_ne_zero.mpr hgt.ne', Set.Ioo_subset_Icc_self hg₁⟩
        have ho_pos : 0 < P₁ (Set.Ioo (-(b₁ / 2)) (b₁ / 2)) := by
          have hr := TauCeti.Probability.measureReal_gaussianReal_pos 0 hv₁_ne
            (EReal.coe_lt_coe_iff.mpr (by linarith : -(b₁ / 2) < b₁ / 2))
            (by rw [EReal.preimage_coe_Ioo])
          by_contra h0
          have h0' : P₁ (Set.Ioo (-(b₁ / 2)) (b₁ / 2)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
          rw [measureReal_def, h0', ENNReal.toReal_zero] at hr
          exact lt_irrefl 0 hr
        exact ho_pos.trans_le (measure_mono hsub_supp)
    have hsplit : ∫ g₁ in A₁, fA g₁ ∂P₁ = IA - c₀ * P₁.real A₁ := by
      change ∫ g₁ in A₁, (ψ (α * g₁) - c₀) ∂P₁ = _
      rw [integral_sub hψ_int.integrableOn (integrable_const c₀).integrableOn, setIntegral_const,
        smul_eq_mul, mul_comm c₀ (P₁.real A₁)]
    linarith
  have hIB_lt : IB < c₀ * P₁.real B₁ := by
    let fB : ℝ → ℝ := fun g₁ ↦ c₀ - ψ (α * g₁)
    have hfB_int : IntegrableOn fB B₁ P₁ := ((integrable_const c₀).sub hψ_int).integrableOn
    have hsub_pos : 0 < ∫ g₁ in B₁, fB g₁ ∂P₁ := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hfB_int).2 ?_
      · filter_upwards [ae_restrict_mem (measurableSet_Icc.diff measurableSet_Icc)] with g₁ hg₁
        have hlt_abs : b₁ / 2 < |g₁| := by
          by_contra hle
          exact hg₁.2 (abs_le.mp (not_lt.mp hle))
        have habs : |α| * (b₁ / 2) < |α * g₁| := by
          rw [abs_mul]
          exact mul_lt_mul_of_pos_left hlt_abs hα_pos
        change 0 ≤ c₀ - ψ (α * g₁)
        rw [← hψ_even (α * g₁)]
        exact sub_nonneg.mpr (hψ_anti (show (0 : ℝ) ≤ |α| * (b₁ / 2) from by positivity)
          (abs_nonneg _) habs).le
      · have hsub_supp : B₁ ⊆ Function.support fB ∩ B₁ := fun g₁ hg₁ ↦ by
          have hlt_abs : b₁ / 2 < |g₁| := by
            by_contra hle
            exact hg₁.2 (abs_le.mp (not_lt.mp hle))
          have habs : |α| * (b₁ / 2) < |α * g₁| := by
            rw [abs_mul]
            exact mul_lt_mul_of_pos_left hlt_abs hα_pos
          have hlt : ψ (α * g₁) < c₀ := by
            change ψ (α * g₁) < ψ (|α| * (b₁ / 2))
            rw [← hψ_even (α * g₁)]
            exact hψ_anti (show (0 : ℝ) ≤ |α| * (b₁ / 2) from by positivity)
              (abs_nonneg _) habs
          exact ⟨sub_ne_zero.mpr hlt.ne', hg₁⟩
        have hB_pos : 0 < P₁ B₁ := by
          by_contra h0
          have h0' : P₁ B₁ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
          rw [measureReal_def, h0', ENNReal.toReal_zero] at hmB_pos
          exact lt_irrefl 0 hmB_pos
        exact hB_pos.trans_le (measure_mono hsub_supp)
    have hsplit : ∫ g₁ in B₁, fB g₁ ∂P₁ = c₀ * P₁.real B₁ - IB := by
      change ∫ g₁ in B₁, (c₀ - ψ (α * g₁)) ∂P₁ = _
      rw [integral_sub (integrable_const c₀).integrableOn hψ_int.integrableOn, setIntegral_const,
        smul_eq_mul, mul_comm c₀ (P₁.real B₁)]
    linarith
  have hI_int_eq : ∫ g₁ in I₁, ψ (α * g₁) ∂P₁ = IA + IB := by
    rw [show I₁ = A₁ ∪ B₁ from (Set.union_sdiff_cancel hA₁_sub).symm,
      setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff measurableSet_Icc)
        hψ_int.integrableOn hψ_int.integrableOn]
  let box : Set (EuclideanSpace ℝ (Fin 2)) := euclideanBox ![-b₁, -b₂] ![b₁, b₂]
  have hbox_eq :
      box = {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 ∈ I₁ ∧ x.ofLp 1 ∈ Set.Icc (-b₂) b₂} := by
    ext x
    simp only [box, mem_euclideanBox_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_ofPred_eq, Set.mem_Icc, I₁]
  have hboxA_eq : box ∩ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) ⁻¹' A₁ =
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 ∈ A₁ ∧ x.ofLp 1 ∈ Set.Icc (-b₂) b₂} := by
    ext x
    simp only [hbox_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hA₁_sub h1, h2⟩, h1⟩
  have hbox_meas_eq : (multivariateGaussian 0 S).real box = IA + IB := by
    rw [hbox_eq, box_gaussian_eq_setIntegral hS hb₂ measurableSet_Icc, ← hI_int_eq]
  have hboxA_meas_eq :
      (multivariateGaussian 0 S).real
          (box ∩ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) ⁻¹' A₁) = IA := by
    rw [hboxA_eq, box_gaussian_eq_setIntegral hS hb₂ measurableSet_Icc]
  have hIA_pos : 0 < IA := lt_of_le_of_lt (mul_nonneg hc₀_nn hmA_pos.le) hIA_gt
  have hIB_nn : 0 ≤ IB := setIntegral_nonneg (measurableSet_Icc.diff measurableSet_Icc)
    fun _ _ ↦ measureReal_nonneg
  have hbox_pos : 0 < (multivariateGaussian 0 S).real box := by
    rw [hbox_meas_eq]; linarith
  have hbox_ne : (multivariateGaussian 0 S) box ≠ 0 := by
    intro h0; simp [measureReal_def, h0] at hbox_pos
  have hbox_prob : IsProbabilityMeasure (boxTruncatedGaussian 0 S ![-b₁, -b₂] ![b₁, b₂]) :=
    isProbabilityMeasure_boxTruncatedGaussian hbox_ne
  have hm_proj : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hrhs_eq :
      ((boxTruncatedGaussian 0 S ![-b₁, -b₂] ![b₁, b₂]).map (fun x ↦ x.ofLp 0)).real A₁ =
        IA / (IA + IB) := by
    rw [map_measureReal_apply hm_proj measurableSet_Icc, boxTruncatedGaussian_def, measureReal_def,
      cond_apply (measurableSet_euclideanBox _ _), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def]
    change ((multivariateGaussian 0 S).real box)⁻¹ *
        (multivariateGaussian 0 S).real
          (box ∩ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) ⁻¹' A₁) = IA / (IA + IB)
    rw [hbox_meas_eq, hboxA_meas_eq, inv_mul_eq_div]
  rw [hlhs_eq, hrhs_eq, div_lt_div_iff₀ (by linarith : 0 < P₁.real I₁) (by linarith : 0 < IA + IB),
    hmI_eq]
  have hcross1 : P₁.real A₁ * (c₀ * P₁.real B₁) < IA * P₁.real B₁ := by
    have h1 := mul_lt_mul_of_pos_right hIA_gt hmB_pos
    linarith
  have hcross2 : P₁.real A₁ * IB < P₁.real A₁ * (c₀ * P₁.real B₁) :=
    mul_lt_mul_of_pos_left hIB_lt hmA_pos
  linarith

/-- **Correlated box-truncation non-factorization**: for any Markov kernel $K : \mathrm{Kernel}\,
\mathbb{R}\, \mathbb{R}$, the joint box-truncated bivariate Gaussian law on
$[-b_1, b_1] \times [-b_2, b_2]$ differs strictly from the Markov composition product
$\nu^{\mathrm{trunc}}_{0, \sqrt{\Sigma_{00}}, b_1} \otimes_m K$. -/
theorem not_boxTruncatedGaussian_eq_compProd {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (hS01 : S 0 1 ≠ 0) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (K : Kernel ℝ ℝ)
    [IsMarkovKernel K] :
    (boxTruncatedGaussian 0 S ![-b₁, -b₂] ![b₁, b₂]).map (fun x ↦ (x.ofLp 0, x.ofLp 1)) ≠
      truncatedGaussianReal 0 (Real.sqrt (S 0 0)) b₁ ⊗ₘ K := by
  intro heq
  have hgt := measureReal_fst_boxTruncatedGaussian_gt hS hS01 hb₁ hb₂
  have hfst : ((boxTruncatedGaussian 0 S ![-b₁, -b₂] ![b₁, b₂]).map
      (fun x ↦ (x.ofLp 0, x.ofLp 1))).map Prod.fst =
      (truncatedGaussianReal 0 (Real.sqrt (S 0 0)) b₁ ⊗ₘ K).map Prod.fst :=
    congrArg (Measure.map Prod.fst) heq
  have hmeas_pair : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x.ofLp 0, x.ofLp 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  rw [Measure.map_map measurable_fst hmeas_pair] at hfst
  have hν_prob : IsProbabilityMeasure (truncatedGaussianReal 0 (Real.sqrt (S 0 0)) b₁) := by
    have hs : 0 ≤ Real.sqrt (S 0 0) := Real.sqrt_nonneg _
    have hs_pos : 0 < Real.sqrt (S 0 0) := Real.sqrt_pos.mpr (bivariate_posDef_schur hS).1
    have hmul : b₁ = (b₁ / Real.sqrt (S 0 0)) * Real.sqrt (S 0 0) := by
      field_simp [hs_pos.ne']
    rw [hmul]
    exact isProbabilityMeasure_truncatedGaussianReal 0 hs (div_pos hb₁ hs_pos)
  have hrhs : (truncatedGaussianReal 0 (Real.sqrt (S 0 0)) b₁ ⊗ₘ K).map Prod.fst =
      truncatedGaussianReal 0 (Real.sqrt (S 0 0)) b₁ := by
    change (truncatedGaussianReal 0 (Real.sqrt (S 0 0)) b₁ ⊗ₘ K).fst = _
    exact Measure.fst_compProd _ _
  rw [hrhs] at hfst
  have hev := congrArg (fun μ : Measure ℝ ↦ μ.real (Set.Icc (-(b₁ / 2)) (b₁ / 2))) hfst
  dsimp only [Function.comp_def, Prod.fst] at hev
  linarith

/-- Non-vacuity witness for correlated box-truncation non-factorization with explicit covariance
$\Sigma = \begin{bmatrix} 1 & 1/2 \\ 1/2 & 1 \end{bmatrix}$ and $b_1 = b_2 = 1$. -/
theorem exists_nontrivial_boxTruncatedGaussian_nonfactorization :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ),
      S.PosDef ∧ S 0 1 ≠ 0 ∧
      ∀ (K : Kernel ℝ ℝ) [IsMarkovKernel K],
        (boxTruncatedGaussian 0 S ![-1, -1] ![1, 1]).map (fun x ↦ (x.ofLp 0, x.ofLp 1)) ≠
          truncatedGaussianReal 0 (Real.sqrt (S 0 0)) 1 ⊗ₘ K := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (1 : ℝ) else 1 / 2
  have hS_herm : S.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hS_herm, fun x hx ↦ ?_⟩
    have hcalc : star x ⬝ᵥ (S *ᵥ x) =
        (x 0 + (1 / 2 : ℝ) * x 1) ^ 2 + (3 / 4 : ℝ) * x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, S,
        Matrix.of_apply]
      norm_num
      ring
    rw [hcalc]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i; fin_cases i <;> assumption
      rw [hx1]
      norm_num
      exact sq_pos_of_ne_zero hx0
    · positivity
  refine ⟨S, hS_pd, by simp [S], fun K _ ↦
    not_boxTruncatedGaussian_eq_compProd hS_pd (by simp [S]) zero_lt_one zero_lt_one K⟩

end TruncatedCoverageAndNonfactorization

end ProbabilityTheory
